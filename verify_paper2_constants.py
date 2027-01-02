#!/usr/bin/env python3
"""
Standalone Zero-Dependency Constant & Table Verification Script for:
  "Sub-Entropic Bounds for Collatz Divergent Orbits and Cycles via
   Single-Shell Plunge Injections and an Elementary Ballot Closure"

Requirements: Python 3.10+ standard library ONLY (zero third-party packages).
Arithmetic discipline:
  - Every certified theorem constant, interval bound, DP recurrence, and
    assertion uses 100% exact `int` and `fractions.Fraction` interval arithmetic
    with strict outward rounding (`frac_to_dec_floor` for lower bounds,
    `frac_to_dec_ceil` for upper bounds).
  - Diagnostic complex DFT peak/L1 entries in Table 5 and floating-point FFT
    spot checks of the multi-block Holder inequality (Proposition 1.4;
    formally proved in Lean `ParsevalObstruction.lean`) are clearly separated
    from the certified exact-arithmetic Parseval and CRT assertions.
"""

from __future__ import annotations

import cmath
import math
import time
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, gcd, isqrt
from typing import Any, Sequence


# ===========================================================================
# 1. Exact Rational Interval Arithmetic (`Fraction` Only, Zero Floats)
# ===========================================================================


@dataclass(frozen=True)
class RIv:
    """Closed exact rational interval [lo, hi] with lo <= hi."""

    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        assert isinstance(self.lo, Fraction) and isinstance(self.hi, Fraction)
        assert self.lo <= self.hi, f"Invalid interval [{self.lo}, {self.hi}]"

    @staticmethod
    def point(v: int | Fraction) -> "RIv":
        f = Fraction(v)
        return RIv(f, f)

    def __add__(self, other: "RIv") -> "RIv":
        return RIv(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "RIv") -> "RIv":
        return RIv(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self) -> "RIv":
        return RIv(-self.hi, -self.lo)

    def __mul__(self, other: "RIv") -> "RIv":
        prods = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return RIv(min(prods), max(prods))

    def __truediv__(self, other: "RIv") -> "RIv":
        assert other.lo > 0 or other.hi < 0, "Interval division crosses zero"
        inv = RIv(Fraction(1, 1) / other.hi, Fraction(1, 1) / other.lo)
        return self * inv

    def compress(self, denom: int = 10**24) -> "RIv":
        """Outwardly round [lo, hi] to denominator `denom`."""
        assert denom >= 1
        lo_num = (self.lo.numerator * denom) // self.lo.denominator
        hi_num = -((-self.hi.numerator * denom) // self.hi.denominator)
        out = RIv(Fraction(lo_num, denom), Fraction(hi_num, denom))
        assert out.lo <= self.lo and self.hi <= out.hi
        return out


def ceil_div(a: int, b: int) -> int:
    assert b > 0
    return (a + b - 1) // b


def _ceil_frac(f: Fraction, denom: int = 10**6) -> Fraction:
    out = Fraction(ceil_div(f.numerator * denom, f.denominator), denom)
    assert f <= out
    return out


def _floor_frac(f: Fraction, denom: int = 10**6) -> Fraction:
    out = Fraction((f.numerator * denom) // f.denominator, denom)
    assert out <= f
    return out


def _format_scaled_int(scaled: int, digits: int) -> str:
    scale = 10**digits
    neg = scaled < 0
    ip, fp = divmod(-scaled if neg else scaled, scale)
    sign = "-" if neg else ""
    return f"{sign}{ip}" if digits == 0 else f"{sign}{ip}.{fp:0{digits}d}"


def frac_to_dec_floor(f: Fraction, digits: int = 6) -> str:
    scale = 10**digits
    scaled = (f.numerator * scale) // f.denominator
    assert Fraction(scaled, scale) <= f
    return _format_scaled_int(scaled, digits)


def frac_to_dec_ceil(f: Fraction, digits: int = 6) -> str:
    scale = 10**digits
    scaled = -((-f.numerator * scale) // f.denominator)
    assert f <= Fraction(scaled, scale)
    return _format_scaled_int(scaled, digits)


def sqrt_frac_iv(x: Fraction, prec: int = 10**24) -> RIv:
    assert x >= 0
    if x == 0:
        return RIv.point(0)
    num = x.numerator * prec * prec
    k_lo = isqrt(num // x.denominator)
    while (k_lo + 1) * (k_lo + 1) * x.denominator <= num:
        k_lo += 1
    while k_lo * k_lo * x.denominator > num:
        k_lo -= 1
    k_hi = k_lo if k_lo * k_lo * x.denominator == num else k_lo + 1
    lo, hi = Fraction(k_lo, prec), Fraction(k_hi, prec)
    assert lo * lo <= x <= hi * hi
    return RIv(lo, hi)


def sqrt_iv(iv: RIv, prec: int = 10**24) -> RIv:
    assert iv.lo >= 0
    return RIv(sqrt_frac_iv(iv.lo, prec).lo, sqrt_frac_iv(iv.hi, prec).hi)


def _ln_unit_iv(x: Fraction, terms: int = 26) -> RIv:
    assert Fraction(1, 2) <= x <= Fraction(2, 1)
    z = (x - 1) / (x + 1)
    if z == 0:
        return RIv.point(0)
    u = abs(z)
    u2 = u * u
    s = Fraction(0)
    p = u
    for j in range(terms):
        s += p / (2 * j + 1)
        p *= u2
    rem = p / ((2 * terms + 1) * (1 - u2))
    lo_abs, hi_abs = 2 * s, 2 * (s + rem)
    return (RIv(lo_abs, hi_abs) if z > 0 else RIv(-hi_abs, -lo_abs)).compress()


_LN2_IV: RIv = _ln_unit_iv(Fraction(2, 1), terms=28)


def ln_frac_iv(x: Fraction, terms: int = 26) -> RIv:
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / Fraction(1 << k, 1) if k >= 0 else x * Fraction(1 << (-k), 1)
    while y > Fraction(3, 2):
        y /= 2
        k += 1
    while y < Fraction(3, 4):
        y *= 2
        k -= 1
    return (_ln_unit_iv(y, terms=terms) + RIv.point(k) * _LN2_IV).compress()


def ln_iv(iv: RIv, terms: int = 26) -> RIv:
    assert iv.lo > 0
    return RIv(ln_frac_iv(iv.lo, terms).lo, ln_frac_iv(iv.hi, terms).hi)


def exp_frac_iv(x: Fraction, terms: int = 28) -> RIv:
    if x == 0:
        return RIv.point(1)
    m = 0
    u = x
    while abs(u) > Fraction(1, 2):
        u /= 2
        m += 1
    s = Fraction(1)
    term = Fraction(1)
    for k in range(1, terms):
        term = term * u / k
        s += term
    rem = 2 * abs(term * u / terms)
    cur = RIv(s - rem, s + rem).compress()
    assert cur.lo > 0
    for _ in range(m):
        cur = (cur * cur).compress()
    return cur


def exp_iv(iv: RIv, terms: int = 28) -> RIv:
    return RIv(exp_frac_iv(iv.lo, terms).lo, exp_frac_iv(iv.hi, terms).hi)


def pow_iv(base: RIv, exponent: RIv) -> RIv:
    assert base.lo > 0
    return exp_iv(exponent * ln_iv(base))


def pow2_iv(exponent: RIv) -> RIv:
    return exp_iv(exponent * _LN2_IV)


def log2_iv(iv: RIv) -> RIv:
    assert iv.lo > 0
    return (ln_iv(iv) / _LN2_IV).compress()


def _arctan_inv_iv(q: int, pairs: int = 16) -> RIv:
    s = Fraction(0)
    q2 = q * q
    denom = q
    lo, hi = Fraction(0), Fraction(1)
    for k in range(2 * pairs):
        term = Fraction(1, (2 * k + 1) * denom)
        if k % 2 == 0:
            s += term
            hi = s
        else:
            s -= term
            lo = s
        denom *= q2
    assert lo < hi
    return RIv(lo, hi).compress()


# ===========================================================================
# 2. Fundamental Certified Constants
# ===========================================================================


def build_constants() -> dict[str, Any]:
    ln2 = _LN2_IV
    ln3 = ln_frac_iv(Fraction(3, 1), terms=28)
    alpha = (ln2 / ln3).compress()
    assert pow(3, 6309) < (1 << 10000) < pow(3, 6310)
    assert Fraction(6309, 10000) < alpha.lo and alpha.hi < Fraction(6310, 10000)

    one = RIv.point(1)
    oma = one - alpha
    H2 = (-(alpha * log2_iv(alpha)) - (oma * log2_iv(oma))).compress()
    eta = (one - H2).compress()
    theta = (alpha / oma).compress()
    pL = (alpha * log2_iv(theta)).compress()
    pL_over_H2 = (pL / H2).compress()
    beta_exact = (RIv.point(Fraction(3, 2)) - pL_over_H2).compress()
    beta_star = Fraction(9862, 10000)
    beta_pure = Fraction(90, 100)
    assert beta_pure < beta_star < beta_exact.lo

    # Strict monotonicity of phi and psi: beta_star * 2 * ln 2 > 1
    mono_prod = (RIv.point(beta_star) * RIv.point(2) * ln2).compress()
    assert mono_prod.lo > Fraction(1, 1)

    inv_H2 = (one / H2).compress()
    grow_log_exp = (RIv.point(beta_star) / H2).compress()
    assert inv_H2.lo > Fraction(1052680, 1000000)
    assert inv_H2.hi < Fraction(1052681, 1000000)
    assert grow_log_exp.lo > Fraction(1038153, 1000000)

    theta_D_exact = (pL / (H2 * H2)).compress()
    theta_D_star = (RIv.point(Fraction(3, 2) - beta_star) / H2).compress()
    gamma_D_55 = (RIv.point(Fraction(55, 100)) * H2 - RIv.point(Fraction(3, 2) - beta_star)).compress()
    gamma_D_56 = (RIv.point(Fraction(56, 100)) * H2 - RIv.point(Fraction(3, 2) - beta_star)).compress()
    assert gamma_D_55.lo > Fraction(8675, 1000000)
    assert gamma_D_56.lo > Fraction(18175, 1000000)

    pi = (RIv.point(16) * _arctan_inv_iv(5, 16) - RIv.point(4) * _arctan_inv_iv(239, 8)).compress()
    e_const = exp_frac_iv(Fraction(1, 1), terms=28).compress()
    q_inv = (oma / alpha).compress()
    ln_theta = ln_iv(theta).compress()

    # Elementary Sigma_rev conditions: 1/(2 - alpha) > ln(theta) > 1/(3 - alpha)
    assert (one / (RIv.point(2) - alpha)).lo > ln_theta.hi
    assert ln_theta.lo > (one / (RIv.point(3) - alpha)).hi
    s_m0 = q_inv * (RIv.point(2) - alpha)
    s_m1 = pow_iv(theta, oma) / (e_const * ln_theta)
    one_minus_q = one - q_inv
    s_all = q_inv / (one_minus_q * one_minus_q) + oma / one_minus_q
    s_ge2 = s_all - oma - (RIv.point(2) - alpha) * q_inv
    assert s_m0.hi < Fraction(8008548, 10**7)
    assert s_m1.hi < Fraction(8362165, 10**7)
    assert s_ge2.hi < Fraction(31152085, 10**7)
    sigma_rev_iv = (s_m0 + s_m1 + s_ge2).compress()
    assert sigma_rev_iv.hi <= Fraction(4752280, 10**6)

    two_neg_H2 = pow2_iv(-H2)
    half_H2 = (H2 / RIv.point(2)).compress()
    assert half_H2.lo > Fraction(474977, 1000000)

    # Rhin linear-form exponents (effective uniform A=13.3 and asymptotic A=7.616)
    # and d-covariant jump-step log exponent 1 + 1/H2(alpha)
    rhin_unif_exp = (RIv.point(Fraction(133, 10)) * H2).compress()
    rhin_asym_exp = (RIv.point(Fraction(7616, 1000)) * H2).compress()
    dcov_log_exp = (one + inv_H2).compress()
    assert rhin_unif_exp.hi < Fraction(126345, 10000)
    assert rhin_asym_exp.hi < Fraction(72349, 10000)
    assert Fraction(205268, 100000) < dcov_log_exp.lo
    assert dcov_log_exp.hi < Fraction(205269, 100000)

    return {
        "ln2": ln2, "ln3": ln3, "pi": pi, "e_const": e_const,
        "alpha": alpha, "oma": oma, "H2": H2, "eta": eta,
        "theta": theta, "q_inv": q_inv, "ln_theta": ln_theta,
        "pL": pL, "pL_over_H2": pL_over_H2,
        "beta_exact": beta_exact, "beta_star": beta_star, "beta_pure": beta_pure,
        "inv_H2": inv_H2, "grow_log_exp": grow_log_exp,
        "theta_D_exact": theta_D_exact, "theta_D_star": theta_D_star,
        "gamma_D_55": gamma_D_55, "gamma_D_56": gamma_D_56,
        "sigma_rev_iv": sigma_rev_iv, "two_neg_H2": two_neg_H2, "half_H2": half_H2,
        "rhin_unif_exp": rhin_unif_exp, "rhin_asym_exp": rhin_asym_exp,
        "dcov_log_exp": dcov_log_exp,
    }


C: dict[str, Any] = build_constants()


def phi_iv(m: int | Fraction) -> RIv:
    mf = Fraction(m)
    assert mf >= 0
    if mf == 0:
        return RIv.point(Fraction(2, 1))
    return (log2_iv(RIv.point(mf + 4)) / pow_iv(RIv.point(mf + 1), RIv.point(C["beta_star"]))).compress()


def psi_iv(u: RIv) -> RIv:
    assert u.lo > 0

    def _pt(x: Fraction) -> RIv:
        return (log2_iv(RIv.point(x + 4)) / pow_iv(RIv.point(x), RIv.point(C["beta_star"]))).compress()

    return RIv(_pt(u.hi).lo, _pt(u.lo).hi)


def big_psi_iv(lam: Fraction) -> RIv:
    assert lam > 1
    return psi_iv(log2_iv(RIv.point(lam + 4)))


# ===========================================================================
# 3. Exact Shell Helpers & Ballot-Prefix DP
# ===========================================================================


def crt_nondiv3_mult(A_k: int, L_k: int) -> int:
    q = 1 << L_k
    m = (A_k + q - 1) // q
    return m - (m // 3)


def count_nondiv3_parity_in_shell(A_k: int, parity: int) -> int:
    lo, hi = A_k, 2 * A_k - 1
    residues = (1, 5) if parity == 1 else (2, 4)
    total = 0
    for r in residues:
        first = lo + ((r - lo) % 6)
        if first <= hi:
            total += (hi - first) // 6 + 1
    return total


@lru_cache(maxsize=None)
def _ballot_dp_from_rmins(r_mins: tuple[int, ...]) -> int:
    L = len(r_mins)
    if L == 0 or r_mins[0] > 1:
        return 0
    dp = [0, 1]
    for t in range(2, L + 1):
        rm = r_mins[t - 1]
        if rm > t:
            return 0
        r_start = 1 if rm < 1 else rm
        new_dp = [0] * (t + 1)
        for r in range(r_start, t):
            new_dp[r] = dp[r] + dp[r - 1]
        new_dp[t] = dp[t - 1]
        dp = new_dp
    return sum(dp)


def ballot_count_odd(L: int, B: int, A_low: int, d: int = 1) -> int:
    assert L >= 1 and B >= A_low >= 1
    if d >= 1:
        lhs_base = 3 * B
        rhs_base = 3 * A_low - d * L
        assert rhs_base > 0
    elif d == -1:
        lhs_base = B
        rhs_base = A_low
    else:
        raise ValueError(f"Unsupported d={d}")
    r_mins: list[int] = []
    r = 0
    pow3 = 1
    rhs = rhs_base
    for _ in range(1, L + 1):
        rhs <<= 1
        while lhs_base * pow3 < rhs:
            r += 1
            pow3 *= 3
        r_mins.append(r)
    return _ballot_dp_from_rmins(tuple(r_mins))


@lru_cache(maxsize=None)
def _jump_s_mu5(L_k: int) -> int:
    H2_lo = C["H2"].lo
    target = Fraction(5 * L_k, 1)
    s = 0
    while pow2_iv(RIv.point(H2_lo * (s + 1))).lo < target:
        s += 1
    return s


def run_exact_shell_dp(A1: int, K0: int, *, d: int = 1, zero_prefix_shells: int = 0) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    e_tot = [0] * (K0 + 1)
    for k in range(1, K0 + 1):
        A_k = A1 << (k - 1)
        m_k = A_k.bit_length() - 1
        if k <= zero_prefix_shells:
            rows.append({
                "k": k, "A_k": A_k, "m_k": m_k,
                "e_even": 0, "e_odd": 0, "e_tot": 0,
                "q_tot": Fraction(0), "q_odd": Fraction(0),
                "best_s": 0, "best_L": 0,
            })
            continue
        cap_even = count_nondiv3_parity_in_shell(A_k, 0)
        ev = min(e_tot[k - 1], cap_even)
        cap_odd = count_nondiv3_parity_in_shell(A_k, 1)
        best_odd, best_s, best_L = cap_odd, -1, 0

        L_cands: set[int] = set()
        offs = (-5, -4, -3, -2, -1, 0, 1) if k <= 50 else (-5, -4, -2, 0)
        for off in offs:
            if m_k + off >= 1:
                L_cands.add(m_k + off)
        if m_k <= 20:
            L_cands.update(range(1, min(m_k + 2, 22)))

        for L_k in sorted(L_cands):
            mult = crt_nondiv3_mult(A_k, L_k)
            s_tgt = _jump_s_mu5(L_k)
            s_cands: set[int] = {k - 1, 0}
            for ds in (range(-4, 5) if k <= 50 else range(-2, 4)):
                if 0 <= s_tgt + ds <= k - 1:
                    s_cands.add(s_tgt + ds)
            if k <= 25:
                s_cands.update(range(k))
            if zero_prefix_shells > 0 and 0 <= k - 1 - zero_prefix_shells <= k - 1:
                s_cands.add(k - 1 - zero_prefix_shells)
            for s in sorted(s_cands):
                A_low = A1 << (k - 1 - s)
                if d >= 1 and d * L_k >= 3 * A_low:
                    continue
                cand = mult * ballot_count_odd(L_k, 2 * A_k - 1, A_low, d=d) + L_k * e_tot[k - 1 - s]
                if cand < best_odd:
                    best_odd, best_s, best_L = cand, s, L_k

        tot = ev + best_odd
        e_tot[k] = tot
        rows.append({
            "k": k, "A_k": A_k, "m_k": m_k,
            "e_even": ev, "e_odd": best_odd, "e_tot": tot,
            "q_tot": Fraction(tot, 2 * A_k), "q_odd": Fraction(best_odd, 2 * A_k),
            "best_s": best_s, "best_L": best_L,
        })
    return rows


# ===========================================================================
# 4. Section 3: Non-Asymptotic Ballot Constants (Lemmas 3.1, 3.2, Prop 3.3)
# ===========================================================================


def certify_local_cap(N_loc: int = 200) -> Fraction:
    alpha, oma, pi = C["alpha"], C["oma"], C["pi"]
    n_iv = RIv.point(N_loc)
    two_a_m1 = RIv.point(2) * alpha - RIv.point(1)
    v_right = alpha * oma - (alpha * two_a_m1) / n_iv - (alpha * alpha) / (n_iv * n_iv)
    v_left = alpha * oma + (oma * two_a_m1) / n_iv - (oma * oma) / (n_iv * n_iv)
    v_min_lo = min(v_right.lo, v_left.lo)
    C_loc_tail = (RIv.point(1) / sqrt_iv(RIv.point(2) * pi * RIv.point(v_min_lo))).hi

    Q = 10**9
    A_hi = ceil_div(alpha.hi.numerator * Q, alpha.hi.denominator)
    B_hi = ceil_div(oma.hi.numerator * Q, oma.hi.denominator)
    A_pows, B_pows, Q_pows = [1] * N_loc, [1] * N_loc, [1] * N_loc
    for i in range(1, N_loc):
        A_pows[i] = A_pows[i - 1] * A_hi
        B_pows[i] = B_pows[i - 1] * B_hi
        Q_pows[i] = Q_pows[i - 1] * Q

    max_small_sq = Fraction(0)
    for n in range(1, N_loc):
        j_lo = int(((n + 1) * alpha.lo).numerator // ((n + 1) * alpha.lo).denominator)
        j_hi = int(((n + 1) * alpha.hi).numerator // ((n + 1) * alpha.hi).denominator)
        best_num = max(comb(n, j) * A_pows[j] * B_pows[n - j] for j in range(max(0, j_lo - 1), min(n, j_hi + 1) + 1))
        p_ub = Fraction(best_num, Q_pows[n])
        max_small_sq = max(max_small_sq, p_ub * p_ub * n)

    C_loc = _ceil_frac(max(C_loc_tail, sqrt_frac_iv(max_small_sq).hi), 10**6)
    assert C_loc == Fraction(828221, 10**6), f"Unexpected C_loc={C_loc}"
    return C_loc


def _verify_walk_base(M_base: int, C_B: Fraction, is_rev: bool, step_denom: int = 20) -> Fraction:
    alpha, oma = C["alpha"], C["oma"]
    kappa_lo = oma.lo if is_rev else alpha.lo
    Q = 10**6
    A_hi = ceil_div(alpha.hi.numerator * Q, alpha.hi.denominator)
    B_hi = ceil_div(oma.hi.numerator * Q, oma.hi.denominator)
    a_lo_q = Fraction((alpha.lo.numerator * Q) // alpha.lo.denominator, Q)
    a_hi_q = Fraction(A_hi, Q)
    A_pows, B_pows, Q_pows = [1] * M_base, [1] * M_base, [1] * M_base
    for i in range(1, M_base):
        A_pows[i] = A_pows[i - 1] * A_hi
        B_pows[i] = B_pows[i - 1] * B_hi
        Q_pows[i] = Q_pows[i - 1] * Q

    b_need = sqrt_frac_iv(Fraction(M_base - 1, 1)).hi / C_B - kappa_lo
    J = 0 if b_need <= 0 else ceil_div(b_need.numerator * step_denom, b_need.denominator)
    rhs_tail = C_B * (Fraction(J, step_denom) + kappa_lo)
    assert rhs_tail * rhs_tail >= Fraction(M_base - 1, 1)

    CB_sq = C_B * C_B
    worst_sq = Fraction(0)
    for j in range(J):
        b_lo, b_hi = Fraction(j, step_denom), Fraction(j + 1, step_denom)
        denom_sq = (b_lo + kappa_lo) * (b_lo + kappa_lo)
        rhs_mult = CB_sq * denom_sq
        dp = [1]
        for t in range(1, M_base):
            new_dp = [0] * (t + 1)
            new_dp[0] = dp[0]
            for r in range(1, t):
                new_dp[r] = dp[r] + dp[r - 1]
            new_dp[t] = dp[t - 1]
            if not is_rev:
                thr = a_lo_q * t - b_hi
                r_min = ceil_div(thr.numerator, thr.denominator) if thr > 0 else 0
                if r_min > t:
                    break
                for r in range(0, r_min):
                    new_dp[r] = 0
                r_lo, r_hi = r_min, t
            else:
                thr = a_hi_q * t + b_hi
                r_max = thr.numerator // thr.denominator
                if r_max < 0:
                    break
                for r in range(r_max + 1, t + 1):
                    new_dp[r] = 0
                r_lo, r_hi = 0, min(t, r_max)
            dp = new_dp
            P_num = sum(dp[r] * A_pows[r] * B_pows[t - r] for r in range(r_lo, r_hi + 1) if dp[r])
            Qt = Q_pows[t]
            assert P_num * P_num * t * rhs_mult.denominator <= rhs_mult.numerator * Qt * Qt
            r_sq = Fraction(ceil_div(P_num * P_num * t * denom_sq.denominator * 10**12, Qt * Qt * denom_sq.numerator), 10**12)
            if r_sq > worst_sq:
                worst_sq = r_sq
    worst = sqrt_frac_iv(worst_sq).hi
    assert worst <= C_B
    return worst


def certify_walk_survival(C_loc: Fraction) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    def _one(kappa_iv: RIv, M_base: int, is_rev: bool, lam: Fraction) -> tuple[Fraction, Fraction]:
        k0 = M_base // 2
        RM_hi = sqrt_frac_iv(Fraction(4, 1) + Fraction(1, k0 * (k0 + 1))).hi
        sqrt_Mb_lo = sqrt_frac_iv(Fraction(M_base, 1)).lo
        D_extra = kappa_iv.lo / lam - (C_loc * RM_hi) / 2 - (C_loc * RM_hi) / (8 * lam * sqrt_Mb_lo)
        delta_min = Fraction(0) if D_extra >= 0 else D_extra / sqrt_Mb_lo
        denom_lo = Fraction(1, 1) - (C_loc * RM_hi * lam) / 2 + delta_min
        assert denom_lo > 0
        C_B = _ceil_frac(Fraction(1, 1) / (lam * denom_lo), 10**6)
        assert Fraction(1, 1) <= C_B * lam * denom_lo
        worst = _verify_walk_base(M_base, C_B, is_rev=is_rev)
        return C_B, worst

    C_B_fwd, w_fwd = _one(C["alpha"], 80, False, Fraction(604, 1000))
    C_B_rev, w_rev = _one(C["oma"], 250, True, Fraction(574, 1000))
    assert C_B_fwd == Fraction(3313138, 10**6)
    assert C_B_rev == Fraction(3406394, 10**6)
    assert w_fwd <= Fraction(137922, 10**5)
    assert w_rev <= Fraction(154348, 10**5)
    return C_B_fwd, C_B_rev, w_fwd, w_rev


def certify_C_bal(L_min: int, C_loc: Fraction, C_B_fwd: Fraction, C_B_rev: Fraction) -> Fraction:
    seg_hi = sqrt_frac_iv(Fraction(27 * L_min, L_min - 3)).hi
    raw = seg_hi * C["alpha"].hi * C_B_fwd * C_loc * C_B_rev * C["sigma_rev_iv"].hi
    return _ceil_frac(raw, 10**6)


# ===========================================================================
# 5. Section 4: Coupled Negative-Log Geometric-Decay Closure
# ===========================================================================


def certify_ballot_tail(
    M0: int,
    C_loc: Fraction,
    C_B_fwd: Fraction,
    C_B_rev: Fraction,
    *,
    d: int = 1,
    pow2_A1: bool = False,
    delta_L: int = 4,
    mu: Fraction = Fraction(48, 10),
    n_sub: int = 40,
) -> dict[str, Any]:
    H2, alpha, pL, pL_over_H2 = C["H2"], C["alpha"], C["pL"], C["pL_over_H2"]
    beta_star, beta_exact, two_neg_H2 = C["beta_star"], C["beta_exact"], C["two_neg_H2"]
    two_H2 = pow2_iv(H2)
    L_min = M0 - delta_L
    C_bal = certify_C_bal(L_min, C_loc, C_B_fwd, C_B_rev)

    u0 = 1 << delta_L
    crt_cases = [(u0 - u0 // 3, u0)]
    if not pow2_A1:
        for u_lo in range(u0, 2 * u0):
            m_c = u_lo + 1
            crt_cases.append((m_c - m_c // 3, u_lo))
    crt_ub = max((RIv.point(n_c) / (RIv.point(2) * pow_iv(RIv.point(u_lo), H2))).hi for n_c, u_lo in crt_cases)

    M_hi = (two_H2 * RIv.point(mu)).hi
    assert ln_frac_iv(M_hi * L_min).lo > Fraction(1, 1) + Fraction(delta_L + 1, L_min)
    s_over_mp1 = (log2_iv(RIv.point(M_hi * L_min)) / H2).hi / (M0 + 1)
    assert s_over_mp1 < Fraction(1, 4), f"Theorem 4.1 (C1) failed: s_rat={s_over_mp1}"
    R_even = pow_iv(RIv.point(Fraction(M0 + 1, M0)), RIv.point(beta_star)).hi
    R_plunge = pow_iv(RIv.point(Fraction(1, 1) - s_over_mp1), RIv.point(-beta_star)).hi

    d_pos = d if d > 0 else 0
    if d_pos == 0:
        eps_r_ub, carry_ub = Fraction(0), Fraction(1)
    else:
        eps_d_ub = Fraction(d_pos * L_min, 6 * (1 << M0)) * pow_iv(RIv.point(M_hi * L_min), RIv.point(1) / H2).hi
        assert eps_d_ub < Fraction(1, 100)
        inv_1me = RIv.point(Fraction(1, 1) / (Fraction(1, 1) - eps_d_ub))
        eps_r_ub = (ln_iv(inv_1me) / C["ln3"]).hi
        carry_ub = pow_iv(inv_1me, pL).hi

    K_c_hi = (log2_iv(RIv.point(M_hi)) + (H2 / alpha) * RIv.point(Fraction(1, 1) + eps_r_ub)).hi
    c_ratio_ub = (alpha / H2).hi * (Fraction(1, 1) + K_c_hi / log2_iv(RIv.point(L_min)).lo)
    eps_beta_lo = beta_exact.lo - beta_star
    scale_align_ub = (
        pow_iv(RIv.point(Fraction(M0 + 1, L_min)), RIv.point(beta_star)).hi
        * pow_iv(RIv.point(L_min), RIv.point(-eps_beta_lo)).hi
    )

    base_stay = crt_ub * C_bal * carry_ub * c_ratio_ub * scale_align_ub
    even_fb = two_neg_H2.hi * R_even
    step_M = (M_hi - mu) / n_sub
    max_ratio = Fraction(0)
    for i in range(n_sub):
        M_lo_i, M_hi_i = mu + i * step_M, mu + (i + 1) * step_M
        denom_i = Fraction(1, 1) - even_fb - R_plunge / M_lo_i
        assert denom_i > 0
        max_ratio = max(max_ratio, pow_iv(RIv.point(M_hi_i), pL_over_H2).hi / denom_i)
    assert pow_iv(RIv.point(mu), pL_over_H2).hi / (Fraction(1, 1) - even_fb) <= max_ratio

    C_tail = _ceil_frac(base_stay * max_ratio, 10**6)
    odd_coeff = Fraction(1, 1) - even_fb
    for i in range(n_sub):
        M_lo_i, M_hi_i = mu + i * step_M, mu + (i + 1) * step_M
        assert base_stay * pow_iv(RIv.point(M_hi_i), pL_over_H2).hi + C_tail * (R_plunge / M_lo_i) <= odd_coeff * C_tail
    C_odd = _ceil_frac(odd_coeff * C_tail, 10**6)
    return {
        "C_bal": C_bal, "crt_ub": crt_ub, "C_tail": C_tail, "C_odd": C_odd, "odd_coeff": odd_coeff,
    }


def certified_tail_sum(K0: int, m1: int) -> Fraction:
    eta = C["eta"]
    return (phi_iv(m1 + K0) * pow2_iv(RIv.point(-K0) * eta) / (RIv.point(1) - pow2_iv(-eta))).hi


def _log2_over_pow_bound(eps: Fraction) -> Fraction:
    b_small = log2_iv(RIv.point(9)).hi
    b_large = (pow_iv(RIv.point(Fraction(9, 5)), RIv.point(eps)) / (C["e_const"] * RIv.point(eps) * C["ln2"])).hi
    return max(b_small, b_large)


# ===========================================================================
# 6. Section 5 & Section 6: Theorem 1.1 & Theorem 1.2 Certifications
# ===========================================================================


def verify_theorem_1_1(C_loc: Fraction, C_B_fwd: Fraction, C_B_rev: Fraction) -> dict[str, Any]:
    K0 = 320
    H2, eta, beta_star, beta_pure = C["H2"], C["eta"], C["beta_star"], C["beta_pure"]
    two_neg_H2, inv_H2 = C["two_neg_H2"], C["inv_H2"]

    dp_rows = run_exact_shell_dp(A1=1, K0=K0, d=1, zero_prefix_shells=0)
    tcert = certify_ballot_tail(K0, C_loc, C_B_fwd, C_B_rev, d=1, pow2_A1=True, delta_L=4, mu=Fraction(48, 10))
    max_base = max((r["q_tot"] * pow2_iv(RIv.point(r["k"] - 1) * eta).hi) / phi_iv(r["k"] - 1).lo for r in dp_rows)
    C_H1 = _ceil_frac(max(tcert["C_tail"], max_base), 10**6)

    # Reciprocal sum (unconditional + Barina 2^71)
    recip_dp = sum(2 * r["q_tot"] for r in dp_rows)
    recip_tail = 2 * C_H1 * certified_tail_sum(K0, 0)
    C_recip = _ceil_frac(recip_dp + recip_tail + Fraction(2, 3), 10**6)

    dp_bar = run_exact_shell_dp(A1=1, K0=K0, d=1, zero_prefix_shells=71)
    max_bar = max(
        (r["q_tot"] * pow2_iv(RIv.point(r["k"] - 1) * eta).hi) / phi_iv(r["k"] - 1).lo
        for r in dp_bar if r["q_tot"] > 0
    )
    C_H1_bar = _ceil_frac(max(tcert["C_tail"], max_bar), 10**6)
    C_recip_bar = _ceil_frac(
        sum(2 * r["q_tot"] for r in dp_bar) + 2 * C_H1_bar * certified_tail_sum(K0, 0) + Fraction(1, 1 << 70),
        10**6,
    )

    # 3-piece decreasing-phi geometric sum factor G_occ
    K1 = 20
    part1 = sum(
        pow_iv(RIv.point(Fraction(K0, K0 - j)), RIv.point(beta_star)).hi * pow2_iv(RIv.point(-j) * H2).hi
        for j in range(K1 + 1)
    )
    one_m = RIv.point(1) - two_neg_H2
    part2 = (RIv.point(2) * pow2_iv(RIv.point(-(K1 + 1)) * H2) / one_m).hi
    part3 = (RIv.point(2 * (K0 + 1)) * pow2_iv(RIv.point(-(K0 + 1)) * C["half_H2"]) / one_m).hi
    C_occ_tail = 2 * C_H1 * (part1 + part2 + part3)
    prefix_add = Fraction(K0 + 1, 1) / (phi_iv(K0).lo * pow2_iv(RIv.point(K0) * H2).lo)

    cum, max_full_base = 0, Fraction(0)
    for r in dp_rows:
        cum += r["e_tot"]
        if r["k"] >= 2:
            den = psi_iv(RIv.point(r["k"])).lo * pow2_iv(RIv.point(r["k"] - 1) * H2).lo
            max_full_base = max(max_full_base, Fraction(cum + r["k"] - 1, 1) / den)

    C_occ_full = _ceil_frac(max(C_occ_tail + prefix_add, max_full_base), 10**6)
    C_occ_pure90 = _ceil_frac(C_occ_full * _log2_over_pow_bound(beta_star - beta_pure), 10**4)
    c_grow_exact = _floor_frac(pow_iv(RIv.point(C_occ_full), -inv_H2).lo, 10**6)
    M_lin = _log2_over_pow_bound(beta_star - H2.hi)
    c_grow_lin = _floor_frac(pow_iv(RIv.point(C_occ_full * M_lin), -inv_H2).lo, 10**6)

    assert frac_to_dec_ceil(C_H1, 6) == "523.800516"
    assert frac_to_dec_ceil(C_H1, 4) == "523.8006"
    assert frac_to_dec_ceil(C_occ_full, 4) == "2179.1183"
    assert frac_to_dec_ceil(C_occ_pure90, 2) == "14114.26"
    assert frac_to_dec_floor(c_grow_exact, 6) == "0.000306"
    assert frac_to_dec_floor(c_grow_lin, 6) == "0.000017"
    assert frac_to_dec_ceil(C_recip, 6) == "44.097638"
    assert frac_to_dec_ceil(C_recip_bar, 6) == "3.956126"

    # Cross-check monotonicity |V_odd(..., d=-1)| <= |V_odd(..., d=1)| on sample shells
    for L_chk, k_chk, s_chk in ((10, 12, 3), (20, 24, 5), (30, 35, 7)):
        Ak = 1 << (k_chk - 1)
        Alow = 1 << (k_chk - 1 - s_chk)
        assert ballot_count_odd(L_chk, 2 * Ak - 1, Alow, d=-1) <= ballot_count_odd(L_chk, 2 * Ak - 1, Alow, d=1)

    return {
        "dp_rows": dp_rows, "C_H1": C_H1, "max_base": max_base,
        "C_occ_full": C_occ_full, "C_occ_pure90": C_occ_pure90,
        "c_grow_exact": c_grow_exact, "c_grow_lin": c_grow_lin,
        "C_recip": C_recip, "recip_dp": recip_dp, "recip_tail": recip_tail,
        "C_recip_bar": C_recip_bar,
    }


def verify_theorem_1_2(C_loc: Fraction, C_B_fwd: Fraction, C_B_rev: Fraction) -> dict[str, Any]:
    M0, m1_split = 134, 60
    H2, eta, beta_star, beta_pure = C["H2"], C["eta"], C["beta_star"], C["beta_pure"]

    tcert = certify_ballot_tail(M0, C_loc, C_B_fwd, C_B_rev, d=1, pow2_A1=False, delta_L=5, mu=Fraction(50, 10))
    C_tail, C_odd_tail = tcert["C_tail"], tcert["C_odd"]

    max_base_tot = max_base_odd = Fraction(0)
    for m in range(M0):
        A_eta = pow2_iv(RIv.point(m + 1) * eta).hi
        p_lo = phi_iv(m).lo
        qt = Fraction(1, 2) if m == 0 else Fraction(1, 3) + Fraction(1, 3 * (1 << m))
        qo = Fraction(1, 2) if m == 0 else Fraction(1, 6) + Fraction(1, 3 * (1 << m))
        max_base_tot = max(max_base_tot, (qt * A_eta) / p_lo)
        max_base_odd = max(max_base_odd, (qo * A_eta) / p_lo)
    assert max_base_tot <= C_tail and max_base_odd <= C_odd_tail

    inv_1mr = (RIv.point(1) / (RIv.point(1) - pow2_iv(-eta))).hi
    A1_fac = pow_iv(RIv.point(Fraction(3, 1) + Fraction(1, 1 << m1_split)), eta).hi
    log_shift = pow_iv(RIv.point(Fraction(m1_split + 4, m1_split + 1)), RIv.point(beta_star)).hi
    C_H2_ge = Fraction(2, 3) * A1_fac * C_odd_tail * inv_1mr * log_shift

    s_tail_M0 = C_odd_tail * phi_iv(M0).hi * pow2_iv(RIv.point(-M0) * eta).hi * inv_1mr
    max_small = Fraction(0)
    for m1 in range(m1_split):
        lam_hi = Fraction(3 * (1 << (m1 + 1)) + 1, 1)
        s_small = sum(Fraction(1, 2) if mk == 0 else Fraction(1, 6) + Fraction(1, 3 * (1 << mk)) for mk in range(m1, M0))
        val = Fraction(2, 3) * pow_iv(RIv.point(lam_hi), eta).hi * (s_small + s_tail_M0) / big_psi_iv(lam_hi).lo
        max_small = max(max_small, val)
    assert max_small <= C_H2_ge

    C_H2 = _ceil_frac(C_H2_ge, 10**4)
    C_H2_pure90 = _ceil_frac(C_H2 * _log2_over_pow_bound(beta_star - beta_pure), 10**2)
    C_rhin_unif = _ceil_frac(
        (RIv.point(C_H2) * pow2_iv(H2)
         / pow_iv(RIv.point(Fraction(133, 10)), RIv.point(beta_star))).hi,
        10**2,
    )
    assert C_rhin_unif == Fraction(100517, 100)

    # Two-regime density theorem (D >= N^0.55 and D >= N^0.56)
    assert (sqrt_iv(RIv.point(2) / C["pi"]) * exp_frac_iv(Fraction(-1, 12))).lo > Fraction(7, 10)
    C_dens_A = Fraction(10, 7) * pow2_iv(RIv.point(beta_star)).hi * C_H2
    C_dens_B = Fraction(10, 7) * psi_iv(RIv.point(2)).hi * C_H2
    g55_hi, g56_hi = C["gamma_D_55"].hi, C["gamma_D_56"].hi
    assert Fraction(3, 2) + g56_hi < Fraction(2, 1)
    assert (RIv.point(Fraction(49, 36)) * pow2_iv(-C["half_H2"])).hi < Fraction(1, 1)
    M_B_55 = max(
        pow_iv(RIv.point(N), RIv.point(Fraction(3, 2) + g55_hi)).hi
        / (log2_iv(RIv.point(N + 8)).lo * pow2_iv(RIv.point(N) * C["half_H2"]).lo)
        for N in range(2, 12)
    )
    M_B_56 = max(
        pow_iv(RIv.point(N), RIv.point(Fraction(3, 2) + g56_hi)).hi
        / (log2_iv(RIv.point(N + 8)).lo * pow2_iv(RIv.point(N) * C["half_H2"]).lo)
        for N in range(2, 12)
    )
    C_dens_55 = _ceil_frac(max(C_dens_A, C_dens_B * M_B_55), 10**2)
    C_dens_56 = _ceil_frac(max(C_dens_A, C_dens_B * M_B_56), 10**2)
    assert C_dens_B * M_B_55 < Fraction(7534, 1)
    assert C_dens_B * M_B_56 < Fraction(7634, 1)

    assert frac_to_dec_ceil(C_tail, 4) == "644.1954"
    assert frac_to_dec_ceil(C_odd_tail, 4) == "308.2746"
    assert frac_to_dec_ceil(C_H2, 4) == "6677.5203"
    assert frac_to_dec_ceil(C_H2_pure90, 2) == "43250.64"
    assert frac_to_dec_ceil(C_dens_55, 2) == "18897.01"
    assert frac_to_dec_ceil(C_dens_56, 2) == "18897.01"

    # Verify exact mod-6 shell density caps for ALL A_k in [1, 1000]
    for Ak in range(1, 1001):
        mk = Ak.bit_length() - 1
        e_odd = count_nondiv3_parity_in_shell(Ak, 1)
        e_tot = e_odd + count_nondiv3_parity_in_shell(Ak, 0)
        if mk == 0:
            assert Fraction(e_tot, 2 * Ak) <= Fraction(1, 2)
            assert Fraction(e_odd, 2 * Ak) <= Fraction(1, 2)
        else:
            assert e_tot <= (2 * Ak + 1) // 3
            assert e_odd <= (Ak + 2) // 3
            assert Fraction(e_tot, 2 * Ak) <= Fraction(1, 3) + Fraction(1, 6 * (1 << mk))
            assert Fraction(e_odd, 2 * Ak) <= Fraction(1, 6) + Fraction(1, 3 * (1 << mk))

    # Exhaustive check of the two-regime density bound & Robbins floor (6.4) on 4 <= N <= 400
    checked_pairs = 0
    for N_chk in range(4, 401):
        pow2_N = 1 << N_chk
        robbins_rhs_hi = (
            Fraction(7, 10)
            * pow2_iv(RIv.point(N_chk) * H2).hi
            / sqrt_frac_iv(Fraction(N_chk, 1)).lo
        )
        # Range of r with r >= 2, r/N >= 1/2, D = 2^N - 3^r > 0
        r_start = max(2, (N_chk + 1) // 2)
        pow3_r = pow(3, r_start)
        for r_chk in range(r_start, N_chk):
            if pow3_r >= pow2_N:
                break
            D_chk = pow2_N - pow3_r
            assert r_chk >= 2 and (N_chk - r_chk) >= 2
            assert Fraction(1, 12 * r_chk) + Fraction(1, 12 * (N_chk - r_chk)) <= Fraction(1, 12)
            assert Fraction(comb(N_chk, r_chk), 1) > robbins_rhs_hi
            checked_pairs += 1
            pow3_r *= 3
    assert checked_pairs > 10000

    # Pure Ballot-Closure Scale Table (Lambda = 2.5 .. 10^3000)
    lambdas = (
        ("2.5", Fraction(5, 2)),
        ("10", Fraction(10, 1)),
        ("10^2", Fraction(100, 1)),
        ("10^3", Fraction(10**3, 1)),
        ("10^6", Fraction(10**6, 1)),
        ("10^{12}", Fraction(10**12, 1)),
        ("10^{24}", Fraction(10**24, 1)),
        ("10^{42}", Fraction(10**42, 1)),
        ("10^{56}", Fraction(10**56, 1)),
        ("10^{70}", Fraction(10**70, 1)),
        ("10^{150}", Fraction(10**150, 1)),
        ("10^{300}", Fraction(10**300, 1)),
        ("10^{1000}", Fraction(10**1000, 1)),
        ("10^{3000}", Fraction(10**3000, 1)),
    )
    scale_rows = []
    for label, lam in lambdas:
        y_min = int((lam - 1) // 3) + 1
        m1 = y_min.bit_length() - 1
        K0 = max(75, 130 - m1)
        if m1 <= 250:
            dp = run_exact_shell_dp(A1=y_min, K0=K0, d=1)
            tc = certify_ballot_tail(m1 + K0, C_loc, C_B_fwd, C_B_rev, d=1, pow2_A1=False, delta_L=5, mu=Fraction(48, 10))
            max_r = max((r["q_tot"] * pow_iv(RIv.point(r["A_k"]), eta).hi) / phi_iv(r["m_k"]).lo for r in dp)
            C_loc_odd = max(tc["C_odd"], tc["odd_coeff"] * max(tc["C_tail"], max_r))
            tot_q_odd = sum(r["q_odd"] for r in dp) + C_loc_odd * pow_iv(RIv.point(y_min), -eta).hi * certified_tail_sum(K0, m1)
            series_lb = Fraction(1, 1) / lam + Fraction(1, 2) / (lam * lam)
            ln_lo = max(ln_frac_iv(lam / (lam - 1)).lo, series_lb) if lam <= 10**6 else series_lb
            K_ub = (Fraction(2, 3) * tot_q_odd) / ln_lo
            lam_H2_lo = pow_iv(RIv.point(lam), H2).lo
            ratio = K_ub / lam_H2_lo
            norm = ratio / big_psi_iv(lam).lo
            scale_rows.append((label, m1, K0, ratio, norm))
        else:
            tc = certify_ballot_tail(m1, C_loc, C_B_fwd, C_B_rev, d=1, pow2_A1=False, delta_L=5, mu=Fraction(48, 10))
            lam_y_eta = pow_iv(RIv.point(lam / y_min), eta).hi
            lam_ln_lo = Fraction(1, 1) + Fraction(1, 2) / lam
            ratio = (Fraction(2, 3) * tc["C_odd"] * lam_y_eta * certified_tail_sum(0, m1)) / lam_ln_lo
            norm = ratio / big_psi_iv(lam).lo
            scale_rows.append((label, m1, 0, ratio, norm))

    return {
        "C_tail": C_tail, "C_odd_tail": C_odd_tail,
        "C_H2": C_H2, "C_H2_pure90": C_H2_pure90, "C_rhin_unif": C_rhin_unif,
        "C_dens_55": C_dens_55, "C_dens_56": C_dens_56,
        "scale_rows": scale_rows,
    }


# ===========================================================================
# 7. Section 7: Proposition 1.3 (3x+D Sharpness) & Proposition 1.4 (Mod-q Parseval/CRT)
# ===========================================================================


def _carry_sum(word: tuple[int, ...]) -> int:
    c = 0
    rem = sum(word)
    for idx, b in enumerate(word):
        if b:
            rem -= 1
            c += pow(3, rem) << idx
    return c


def _is_primitive(word: tuple[int, ...]) -> bool:
    N = len(word)
    for p in range(1, N):
        if N % p == 0 and word == word[:p] * (N // p):
            return False
    return True


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def verify_proposition_1_3_sharpness() -> list[dict[str, Any]]:
    cases = ((5, 3), (7, 4), (8, 5), (10, 6), (12, 7), (16, 10))
    rows = []
    for N, r in cases:
        D = (1 << N) - pow(3, r)
        assert D > 0
        prime_D = _is_prime(D)
        seen_canon: set[tuple[int, ...]] = set()
        cycles: list[list[int]] = []
        all_states: set[int] = set()
        coprime_ok = True
        for ones in combinations(range(N), r):
            w = [0] * N
            for pos in ones:
                w[pos] = 1
            wt = tuple(w)
            if not _is_primitive(wt):
                continue
            rots = [wt[k:] + wt[:k] for k in range(N)]
            canon = min(rots)
            if canon in seen_canon:
                continue
            seen_canon.add(canon)
            x0 = _carry_sum(canon)
            # Verify exact T_D cycle closure
            x = x0
            orb = []
            for bit in canon:
                assert (x & 1) == bit and x % 3 != 0
                if prime_D and (x0 % D != 0):
                    if gcd(x, D) != 1:
                        coprime_ok = False
                orb.append(x)
                x = (x >> 1) if bit == 0 else (3 * x + D) >> 1
            assert x == x0 and len(set(orb)) == N
            cycles.append(orb)
            all_states.update(orb)

        # Verify zero single-shell plunge recurrence violations across all dyadic shells!
        A1 = min(all_states)
        max_st = max(all_states)
        K_sh = (max_st // A1).bit_length()
        shells_odd = [0] * (K_sh + 1)
        shells_even = [0] * (K_sh + 1)
        shells_tot = [0] * (K_sh + 1)
        for st in all_states:
            k = (st // A1).bit_length()
            assert (A1 << (k - 1)) <= st < (A1 << k)
            shells_tot[k] += 1
            if st & 1:
                shells_odd[k] += 1
            else:
                shells_even[k] += 1
        for k in range(1, K_sh + 1):
            assert shells_even[k] <= shells_tot[k - 1]
            A_k = A1 << (k - 1)
            for s in range(k):
                A_low = A1 << (k - 1 - s)
                for L_k in (1, 2, 3, 4):
                    if D * L_k < 3 * A_low:
                        rhs = crt_nondiv3_mult(A_k, L_k) * ballot_count_odd(L_k, 2 * A_k - 1, A_low, d=D) + L_k * shells_tot[k - 1 - s]
                        assert shells_odd[k] <= rhs

        assert coprime_ok
        rows.append({
            "N": N, "r": r, "D": D, "prime": prime_D,
            "cycles": len(cycles), "states": len(all_states), "shells": K_sh,
        })
    return rows


def verify_proposition_1_4_parseval() -> dict[str, Any]:
    # 1. Exact CRT decoupling on (10, 6), D = 295 = 5 * 59, all 1024 residues
    N_crt = 10
    D_crt = (1 << N_crt) - pow(3, 6)
    assert D_crt == 295
    affine_checked = 0
    crt_weight6_checked = 0
    for q in (5, 59, 295):
        for u in range(1 << N_crt):
            x = u
            w = []
            for _ in range(N_crt):
                bit = x & 1
                w.append(bit)
                x = (x >> 1) if bit == 0 else (3 * x + 1) >> 1
            c0 = _carry_sum(tuple(w))
            r_u = sum(w)
            # Only compare when (2^N - 3^r_u) == 0 mod q, or check exact identity 2^N x_N - 3^{r_u} u = c0
            assert ((1 << N_crt) * x - pow(3, r_u) * u) == c0
            affine_checked += 1
            if r_u == 6:
                assert ((x - u) % q == 0) == (c0 % q == 0)
                crt_weight6_checked += 1
    assert affine_checked == 1024 * 3
    assert crt_weight6_checked == comb(10, 6) * 3

    # 2. Exact Parseval identity & DFT metrics across prime, composite, and smooth D
    dft_cases = (
        (7, 4, (47,)),
        (9, 5, (269,)),
        (11, 6, (1319,)),
        (12, 6, (3367,)),          # 7 * 13 * 37
        (14, 8, (11, 19, 47, 209, 517, 893, 9823)),  # smooth D = 11 * 19 * 47
    )
    table_rows = []
    for N, r, qs in dft_cases:
        D = (1 << N) - pow(3, r)
        C_cnt = comb(N, r)
        vals = [_carry_sum(tuple(1 if i in ones else 0 for i in range(N))) for ones in combinations(range(N), r)]
        for q in qs:
            assert D % q == 0
            hist = [0] * q
            for v in vals:
                hist[v % q] += 1
            # Exact Parseval identity: sum_{h=1}^{q-1} |S_q(h)|^2 = q * sum_{r0} N_q(r0)^2 - C^2
            sum_sq = sum(h * h for h in hist)
            parseval_int = q * sum_sq - C_cnt * C_cnt
            # Verify exact Proposition 1.4 Parseval lower bound:
            #   sum_{h=1}^{q-1} |S_q(h)|^2 >= q * C - C^2  (when q > C, since sum_sq >= C)
            assert parseval_int >= 0
            if q > C_cnt:
                assert sum_sq >= C_cnt
                assert parseval_int >= C_cnt * (q - C_cnt)
            # Exact rational RMS over non-principal characters h = 1..q-1
            rms_sq = Fraction(parseval_int, q - 1)
            rms_iv = sqrt_frac_iv(rms_sq)
            sqrt_C_iv = sqrt_frac_iv(Fraction(C_cnt, 1))
            rms_ratio = (rms_iv / sqrt_C_iv).compress()

            # Diagnostic L^1/q and L^inf/sqrt(C) via direct DFT
            # (fast for q <= 9823 using non-zero histogram entries!)
            nz = [(r0, cnt) for r0, cnt in enumerate(hist) if cnt]
            l1_sum = 0.0
            linf = 0.0
            two_pi_over_q = -2.0 * math.pi / q
            # For q <= 1400 compute full DFT; for larger q (3367, 9823) compute via Bluestein/exact or direct
            # Wait: len(nz) <= 3003 for (14,8), q=9823 -> 3e7 ops in pure Python is slow!
            # Instead, use exact radix/mixed-radix Cooley-Tukey or only evaluate L^1/L^inf for q <= 900 + exact Parseval for all!
            # Better yet: 9823 = 11 * 19 * 47 -> 3-stage prime-factor FFT takes ONLY 9823*(11+19+47) = 7.5e5 ops (< 0.15s)!
            # And 3367 = 7 * 13 * 37 -> 3367*(7+13+37) = 1.9e5 ops (< 0.04s)!
            def _fft_general(arr: list[complex]) -> list[complex]:
                n = len(arr)
                # Factor small prime factors
                p = 2
                while p * p <= n and n % p != 0:
                    p += 1
                if p * p > n:
                    # Direct DFT of prime length n
                    out = [0j] * n
                    w0 = -2.0 * math.pi / n
                    for k in range(n):
                        acc = 0j
                        wk = w0 * k
                        for j, a in enumerate(arr):
                            if a:
                                acc += a * cmath.exp(1j * (wk * j))
                        out[k] = acc
                    return out
                m = n // p
                # Cooley-Tukey split n = p * m
                sub = [_fft_general([arr[j * p + r0] for j in range(m)]) for r0 in range(p)]
                out = [0j] * n
                tw_base = -2.0 * math.pi / n
                for k1 in range(p):
                    for k2 in range(m):
                        k = k1 * m + k2
                        acc = 0j
                        for r0 in range(p):
                            acc += sub[r0][k2] * cmath.exp(1j * (tw_base * r0 * k))
                        out[k] = acc
                return out

            spec = _fft_general([complex(c) for c in hist])
            mags = [abs(spec[h]) for h in range(1, q)]
            # Cross-check float DFT Parseval against exact integer parseval_int!
            assert abs(sum(m * m for m in mags) - parseval_int) < 1e-4 * max(1, parseval_int)
            l1_over_q = sum(mags) / q
            linf_over_sqrtC = max(mags) / math.sqrt(C_cnt)
            table_rows.append({
                "N": N, "r": r, "D": D, "q": q, "C": C_cnt,
                "N0": hist[0],
                "rms_ratio": frac_to_dec_floor(rms_ratio.lo, 3),
                "l1_over_q": f"{l1_over_q:.3f}",
                "linf_ratio": f"{linf_over_sqrtC:.3f}",
            })

    # 3. Diagnostic float64 FFT spot check of Proposition 1.4(ii) multi-block Holder floor (1.12)
    #    (exact symbolic proof formalized in Lean `ParsevalObstruction.lean`)
    # Test on (14, 8) mod q in {517, 9823} with k=2 blocks (7,4)+(7,4) at p=(2,2)
    # and k=3 blocks (5,3)+(5,3)+(4,2) at p=(3,3,3) and p=(2,4,4).
    multiblock_checked = 0
    for q_mb in (517, 9823):
        for blocks, p_list in (
            (((7, 4), (7, 4)), (2.0, 2.0)),
            (((5, 3), (5, 3), (4, 2)), (3.0, 3.0, 3.0)),
            (((5, 3), (5, 3), (4, 2)), (2.0, 4.0, 4.0)),
        ):
            H_val = 1.0 / q_mb
            rhs_exact = (q_mb - 1.0) / q_mb
            A_prod = 1
            max_A = 0
            for Nj, rj in blocks:
                Aj = comb(Nj, rj)
                A_prod *= Aj
                max_A = max(max_A, Aj)
            for (Nj, rj), pj in zip(blocks, p_list):
                Aj = comb(Nj, rj)
                bh = [0] * q_mb
                for ones in combinations(range(Nj), rj):
                    c = _carry_sum(tuple(1 if i in ones else 0 for i in range(Nj)))
                    bh[c % q_mb] += 1
                ssq = sum(x * x for x in bh)
                rhs_exact *= math.sqrt((q_mb * ssq - Aj * Aj) / (q_mb - 1.0))
                bspec = _fft_general([complex(x) for x in bh])
                H_val *= (sum(abs(bspec[u]) ** pj for u in range(1, q_mb))) ** (1.0 / pj)
            assert H_val >= rhs_exact * (1.0 - 1e-9)
            if max_A < q_mb:
                gamma = max_A / q_mb
                sparse_lb = ((q_mb - 1.0) / q_mb) * ((1.0 - gamma) ** (len(blocks) / 2.0)) * math.sqrt(A_prod)
                assert H_val >= sparse_lb * (1.0 - 1e-9)
            multiblock_checked += 1
    assert multiblock_checked == 6

    return {
        "affine_checked": affine_checked,
        "crt_weight6_checked": crt_weight6_checked,
        "multiblock_checked": multiblock_checked,
        "rows": table_rows,
    }


# ===========================================================================
# 8. Main Driver
# ===========================================================================


def main() -> None:
    t0 = time.perf_counter()
    print("=== Plunge-Ballot Standalone Referee Verification (Zero External Dependencies) ===")
    print(f"[Core] alpha  = {frac_to_dec_floor(C['alpha'].lo, 10)} .. {frac_to_dec_ceil(C['alpha'].hi, 10)}")
    print(f"[Core] H2     = {frac_to_dec_floor(C['H2'].lo, 10)} .. {frac_to_dec_ceil(C['H2'].hi, 10)}")
    print(f"[Core] p_L    = {frac_to_dec_floor(C['pL'].lo, 10)} .. {frac_to_dec_ceil(C['pL'].hi, 10)}")
    print(f"[Core] beta*  = {C['beta_star']} < {frac_to_dec_floor(C['beta_exact'].lo, 10)}")
    print(f"[Core] SigRev <= {frac_to_dec_ceil(C['sigma_rev_iv'].hi, 6)}")
    print(f"[Core] 13.3*H2 = {frac_to_dec_floor(C['rhin_unif_exp'].lo, 6)}..{frac_to_dec_ceil(C['rhin_unif_exp'].hi, 6)} < 12.6345, "
          f"7.616*H2 = {frac_to_dec_floor(C['rhin_asym_exp'].lo, 6)}..{frac_to_dec_ceil(C['rhin_asym_exp'].hi, 6)} < 7.2349")
    print(f"[Core] 1+1/H2  = {frac_to_dec_floor(C['dcov_log_exp'].lo, 6)}..{frac_to_dec_ceil(C['dcov_log_exp'].hi, 6)} (~2.0527)")

    C_loc = certify_local_cap()
    C_B_fwd, C_B_rev, w_fwd, w_rev = certify_walk_survival(C_loc)
    C_bal_316 = certify_C_bal(316, C_loc, C_B_fwd, C_B_rev)
    C_bal_129 = certify_C_bal(129, C_loc, C_B_fwd, C_B_rev)
    assert frac_to_dec_ceil(C_bal_316, 4) == "146.3245"
    assert frac_to_dec_ceil(C_bal_129, 4) == "147.3517"
    print(f"[Sec3] C_loc={C_loc}, C_B_fwd={C_B_fwd} (base max {frac_to_dec_ceil(w_fwd, 5)}), "
          f"C_B_rev={C_B_rev} (base max {frac_to_dec_ceil(w_rev, 5)})")
    print(f"[Sec3] C_bal(316)={frac_to_dec_ceil(C_bal_316, 4)}, C_bal(129)={frac_to_dec_ceil(C_bal_129, 4)}")

    # Table 1: Direct ballot cross-check vs exact DP
    print("\n--- Table 1: Three-Segment Ballot Bound vs Exact Integer Ballot DP ---")
    for L, s in ((60, 6), (100, 8), (150, 9), (200, 10), (300, 10)):
        cbal = certify_C_bal(L, C_loc, C_B_fwd, C_B_rev)
        A_k = 1 << (L + 2)
        A_low = A_k >> s
        exact = ballot_count_odd(L, 2 * A_k - 1, A_low, d=1)
        eps_d = Fraction(L, 3 * A_low)
        c_hi = C["alpha"].hi * (s + 1) + (ln_frac_iv(Fraction(1, 1) / (Fraction(1, 1) - eps_d)) / C["ln3"]).hi
        ub_hi = (
            cbal * ((c_hi + 1) / (Fraction(L, 1) * sqrt_frac_iv(Fraction(L, 1)).lo))
            * pow2_iv(RIv.point(L) * C["H2"]).hi * pow_iv(C["theta"], RIv.point(c_hi)).hi
        )
        assert Fraction(exact, 1) <= ub_hi
        print(f"  L={L:3d}, s={s:2d}: digits={len(str(exact)):2d}, C_bal={frac_to_dec_ceil(cbal, 4)}, "
              f"ratio={frac_to_dec_ceil(ub_hi / exact, 2)}x")

    # Theorem 1.1
    t1 = verify_theorem_1_1(C_loc, C_B_fwd, C_B_rev)
    print("\n--- Theorem 1.1 (Divergent Orbits) Certified Constants ---")
    print(f"  C_H1={frac_to_dec_ceil(t1['C_H1'], 6)} (base max {frac_to_dec_ceil(t1['max_base'], 4)})")
    print(f"  C_occ_full={frac_to_dec_ceil(t1['C_occ_full'], 4)}, C_occ_pure90={frac_to_dec_ceil(t1['C_occ_pure90'], 2)}")
    print(f"  c_grow_exact={frac_to_dec_floor(t1['c_grow_exact'], 6)}, c_grow_lin={frac_to_dec_floor(t1['c_grow_lin'], 6)}")
    print(f"  C_recip={frac_to_dec_ceil(t1['C_recip'], 6)} (DP {frac_to_dec_ceil(t1['recip_dp'], 6)} + tail {frac_to_dec_ceil(t1['recip_tail'], 6)} + 2/3)")
    print(f"  C_recip_barina={frac_to_dec_ceil(t1['C_recip_bar'], 6)}")
    print("  Table 2 (Shell Profile):")
    for k in (1, 29, 72, 84, 120, 200, 260, 300, 320):
        r = t1["dp_rows"][k - 1]
        norm_eta = r["q_tot"] * pow2_iv(RIv.point(k - 1) * C["eta"]).hi
        norm_phi = norm_eta / phi_iv(k - 1).lo
        print(f"    k={k:3d}: L={r['best_L']:3d}, s={r['best_s']:2d}, q_k={frac_to_dec_ceil(r['q_tot'], 8)}, "
              f"q_k*2^(eta(k-1))={frac_to_dec_ceil(norm_eta, 6)}, /phi={frac_to_dec_ceil(norm_phi, 4)}")

    # Theorem 1.2 (Lean archival `theorem_1_3_*`, plus `theorem_1_2_iii_rhin_*`)
    t2 = verify_theorem_1_2(C_loc, C_B_fwd, C_B_rev)
    print("\n--- Theorem 1.2 (Same-Type Cycles, Density & Rhin) Certified Constants ---")
    print(f"  C_tail={frac_to_dec_ceil(t2['C_tail'], 4)}, C_odd={frac_to_dec_ceil(t2['C_odd_tail'], 4)}")
    print(f"  C_H2={frac_to_dec_ceil(t2['C_H2'], 4)}, C_H2_pure90={frac_to_dec_ceil(t2['C_H2_pure90'], 2)}, C_rhin_unif={frac_to_dec_ceil(t2['C_rhin_unif'], 2)}")
    print(f"  C_dens_55={frac_to_dec_ceil(t2['C_dens_55'], 2)}, C_dens_56={frac_to_dec_ceil(t2['C_dens_56'], 2)}")
    print("  Table 3 (Pure Ballot-Closure Scale Profile):")
    for label, m1, K0, ratio, norm in t2["scale_rows"]:
        print(f"    Lam={label:9s} (m1={m1:4d}, K0={K0:3d}): K/Lam^H2 <= {frac_to_dec_ceil(ratio, 4)}, "
              f"/(Lam^H2*Psi) <= {frac_to_dec_ceil(norm, 2)}")

    # Proposition 1.3 (Lean archival `theorem_1_4_*`)
    t3 = verify_proposition_1_3_sharpness()
    print("\n--- Table 4: Proposition 1.3 (3x+D Sharpness & Prime-D Coprimality) ---")
    for r in t3:
        print(f"  ({r['N']:2d},{r['r']:2d}) D={r['D']:4d} (prime={str(r['prime']):5s}): "
              f"cycles={r['cycles']:3d}, states={r['states']:4d}, shells={r['shells']} [recurrence verified]")

    # Proposition 1.4 (Lean archival `theorem_1_5_*`)
    t4 = verify_proposition_1_4_parseval()
    print(f"\n--- Table 5: Proposition 1.4 (Mod-q Parseval & CRT; {t4['affine_checked']} affine pairs, {t4['crt_weight6_checked']} weight-6 CRT pairs, {t4['multiblock_checked']} multi-block Holder cases verified) ---")
    for r in t4["rows"]:
        print(f"  ({r['N']:2d},{r['r']:2d}) D={r['D']:4d}, q={r['q']:4d}, A_{{N,r}}={r['C']:4d}: "
              f"N_q(0)={r['N0']:3d}, L2_rms/sqrt(A)={r['rms_ratio']}, L1/q={r['l1_over_q']}, Linf/sqrt(A)={r['linf_ratio']}")

    print(f"\nALL ASSERTIONS PASSED IN {time.perf_counter() - t0:.2f}s (EXIT 0).")


if __name__ == "__main__":
    main()
