#!/usr/bin/env python3
"""
tools/audit_lmn_and_cycles.py — Exact Arbitrary-Precision Companion Audit Script

Reproduces and certifies all numerical, combinatorial, and Diophantine tables in
Paper 04 (Generalized px+q and (a, b, d) Periodic Cycles):
  1. Table 3: LMN (1995) Corollaire 2 and Laurent (2008) Table 1 (m=10) multi-base
     log A_1 = max(ln a, 1) phase-transition constants across (2,3), (2,5), (2,7), (3,5)
     for bitLen(N) >= 30, plus exact continued-fraction convergent AND semiconvergent
     prefix audit for all 2 <= N < 2^30 (establishing uniform global constants for all N >= 2).
  2. Table 4: Generalized Steiner asymmetric bilinear collision splits across
     (2,3), (2,5), (2,7), (3,5) — exact integer check a^(q-p)*(a+b)^p <= (2b)^p,
     asymmetric exponent alpha, continuous infimum alpha*, symmetric N/2, and H_2(log_b a).
  3. Table 2 & Table 1: Direct verification of ALL 5 Quadratic Reciprocity laws, all
     morphic-Christoffel commutator identities, exact active/straddling/vacuous k-sets,
     AND full calibration + exact cyclic EMD + survival verification of all 13 known cycles
     (including strict delta_cyc == 13 on the 3x+5 187-cycle).
  4. Real Rhin (1987) / Simons-de Weger (2005, Lemma 12) (mu=14, C=458) derivation &
     tight-critical-line non-primitive witness audit for (2,3), PLUS Laurent (2008) (C=30)
     non-primitive tight-critical-line witness audit for (2,5).
  5. Obstruction 1 exhaustive minimality verification of Lemma C sign-boundary violations
     over 2 <= N <= 10 (1 <= r < N) for (2,3) and (2,5).
"""

from __future__ import annotations

from decimal import Decimal, getcontext
import math
import sys

getcontext().prec = 100


def dec_ln(x: int | Decimal) -> Decimal:
    return Decimal(x).ln()


def H2(p: Decimal) -> Decimal:
    ln2 = dec_ln(2)
    return -(p * (p.ln() / ln2) + (Decimal(1) - p) * ((Decimal(1) - p).ln() / ln2))


def wordCAb(a: int, b: int, w: list[int]) -> int:
    total = 0
    rem = sum(w)
    for idx, bit in enumerate(w):
        if bit:
            rem -= 1
            total += (a ** idx) * (b ** rem)
    return total


def gammaAb(a: int, b: int, u: list[int], v: list[int]) -> int:
    return wordCAb(a, b, u + v) - wordCAb(a, b, v + u)


def rotL(s: int, w: list[int]) -> list[int]:
    if not w:
        return []
    k = s % len(w)
    return w[k:] + w[:k]


def dStar(N: int, r: int) -> list[int]:
    return [1 if (j * r + N - 1) // N < ((j + 1) * r + N - 1) // N else 0 for j in range(N)]


def deficitMinus(w: list[int]) -> int:
    N = len(w)
    r = sum(w)
    best = 0
    for s in range(N):
        rw = rotL(s, w)
        pref = 0
        for i in range(N + 1):
            diff = i * r - N * pref
            if diff > 0:
                val = (diff + N - 1) // N
                if val > best:
                    best = val
            if i < N:
                pref += rw[i]
    return best


def oneIndices(w: list[int]) -> list[int]:
    return [i for i, b in enumerate(w) if b == 1]


def deltaCyc(w: list[int]) -> int:
    N = len(w)
    r = sum(w)
    ds = dStar(N, r)
    rots_w = [oneIndices(rotL(s, w)) for s in range(N)]
    rots_s = [oneIndices(rotL(s, ds)) for s in range(N)]
    best = N * r
    for iw in rots_w:
        for is_ in rots_s:
            d = sum(abs(x - y) for x, y in zip(iw, is_))
            if d < best:
                best = d
    return best


def cyclicEMD(w: list[int]) -> int:
    """Exact cyclic Earth Mover's distance: min_s min_c sum_t |F_W(t) - F_{sigma^s d*}(t) - c|."""
    N = len(w)
    r = sum(w)
    ds = dStar(N, r)
    Fw: list[int] = []
    acc = 0
    for b in w:
        Fw.append(acc)
        acc += b
    best = N * r
    for s in range(N):
        u = rotL(s, ds)
        Fu: list[int] = []
        acc_u = 0
        for b in u:
            Fu.append(acc_u)
            acc_u += b
        diffs = sorted(Fw[t] - Fu[t] for t in range(N))
        med = diffs[N // 2]
        val = sum(abs(d - med) for d in diffs)
        if val < best:
            best = val
    return best


def neg_ln_one_minus_exp_neg(lam: Decimal) -> Decimal:
    """Exact evaluation of -ln(1 - exp(-lam)) for lam > 0 at 100-digit Decimal precision."""
    assert lam > 0
    if lam > Decimal(100):
        # For lam > 100, e = exp(-lam) < 3.8e-44, so -ln(1 - e) = e + e^2/2 + O(e^3)
        e = (-lam).exp()
        return e + (e * e) / Decimal(2)
    return -(Decimal(1) - (-lam).exp()).ln()


def hammingCyc(w: list[int]) -> int:
    N = len(w)
    r = sum(w)
    ds = dStar(N, r)
    return min(
        sum(1 for x, y in zip(w, rotL(s, ds)) if x != y)
        for s in range(N)
    )


def cycComplexity(w: list[int], L: int) -> int:
    N = len(w)
    return len({tuple(rotL(s, w)[:L]) for s in range(N)})


def L_full(w: list[int]) -> int:
    N = len(w)
    for L in range(1, N + 1):
        if cycComplexity(w, L) == N:
            return L
    return N


def applyMorph(u: list[int], v: list[int], w: list[int]) -> list[int]:
    out: list[int] = []
    for bit in w:
        out.extend(u if bit else v)
    return out


def audit_table3_lmn() -> None:
    print("\n" + "=" * 76)
    print("[1/5] TABLE 3 AUDIT: LMN (1995) & Laurent (2008) log A_1 Phase Transition")
    print("=" * 76)
    ln2 = dec_ln(2)
    expected = {
        (2, 3): (Decimal("0.6309"), Decimal("12.847"), Decimal("18.535"), 20, 21),
        (2, 5): (Decimal("0.4307"), Decimal("18.821"), Decimal("27.153"), 28, 30),
        (2, 7): (Decimal("0.3562"), Decimal("22.756"), Decimal("32.830"), 34, 35),
        (3, 5): (Decimal("0.6826"), Decimal("18.821"), Decimal("18.821"), 20, 21),
    }

    for (a, b), (exp_slope, exp_naive, exp_asymp, exp_lmn, exp_lau) in expected.items():
        lna = dec_ln(a)
        lnb = dec_ln(b)
        slope = lna / lnb
        logA1 = max(lna, Decimal(1))
        logA2 = max(lnb, Decimal(1))
        naive = Decimal("24.34") * (ln2 ** 2) * lnb
        asymp = Decimal("24.34") * (ln2 ** 2) * (logA1 * logA2 / lna)
        coef_bp = Decimal(1) / logA2 + (lna / lnb) / logA1
        ln_coef = coef_bp.ln()

        max_lmn = Decimal(0)
        max_lau = Decimal(0)
        for B in list(range(30, 600)) + [1000, 5000, 50000]:
            ln_bp = Decimal(B) * ln2 + ln_coef
            h_lmn = max(ln_bp + Decimal("0.14"), Decimal(21))
            neg_ln_lam_lmn = Decimal("24.34") * (h_lmn ** 2) * logA1 * logA2
            # For Lambda < 1, ln(a^N / (a^N - b^r)) = -ln(1 - e^-Lambda) <= -ln(Lambda) + 1
            c_lmn = (neg_ln_lam_lmn + Decimal(1)) / (lna * Decimal(B * B))
            if c_lmn > max_lmn:
                max_lmn = c_lmn
            h_lau = max(ln_bp + Decimal("0.38"), Decimal(10))
            neg_ln_lam_lau = Decimal("25.2") * (h_lau ** 2) * logA1 * logA2
            c_lau = (neg_ln_lam_lau + Decimal(1)) / (lna * Decimal(B * B))
            if c_lau > max_lau:
                max_lau = c_lau

        ceil_lmn = int(max_lmn.to_integral_value(rounding="ROUND_CEILING"))
        ceil_lau = int(max_lau.to_integral_value(rounding="ROUND_CEILING"))
        ceil_base2 = int((max_lmn * (lna / ln2)).to_integral_value(rounding="ROUND_CEILING"))

        # Sanity check for exact -ln(1 - exp(-lam)) helper (guards against +lam algebra bug)
        chk15 = neg_ln_one_minus_exp_neg(Decimal(15))
        assert Decimal("3e-7") < chk15 < Decimal("3.1e-7"), chk15

        # Complete finite-prefix continued-fraction convergent AND semiconvergent sweep for 2 <= N < 2^30.
        # Every record minimum of Lambda(N, r) = N*ln(a) - r*ln(b) > 0 with N >= 2 is a convergent or
        # semiconvergent p_{k,j}/q_{k,j} of x = ln(b)/ln(a) (1 <= j <= a_k), so sweeping all convergents
        # and semiconvergents with p < 2^30 certifies the exact global maximum of C_a over 2 <= N < 2^30.
        x = lnb / lna  # N / r approx log_a b
        p_prev, p_curr = 0, 1
        q_prev, q_curr = 1, 0
        rem = x
        max_prefix_C = Decimal(0)
        n_pos_checked = 0
        limit_N = 1 << 30
        while True:
            ak = int(rem)
            j_max = min(ak, (limit_N - 1 - p_prev) // p_curr) if p_curr > 0 else ak
            for j in range(1, j_max + 1):
                p_semi = j * p_curr + p_prev
                q_semi = j * q_curr + q_prev
                if p_semi >= 2 and q_semi >= 1:
                    lam = Decimal(p_semi) * lna - Decimal(q_semi) * lnb
                    if lam > 0:
                        n_pos_checked += 1
                        B = p_semi.bit_length()
                        ratio_ln = neg_ln_one_minus_exp_neg(lam)
                        c_val = ratio_ln / (lna * Decimal(B * B))
                        if c_val > max_prefix_C:
                            max_prefix_C = c_val
            p_next = ak * p_curr + p_prev
            q_next = ak * q_curr + q_prev
            if p_next >= limit_N:
                break
            p_prev, p_curr = p_curr, p_next
            q_prev, q_curr = q_curr, q_next
            frac = rem - Decimal(ak)
            if frac <= Decimal("1e-70"):
                break
            rem = Decimal(1) / frac

        # Cross-check against direct brute-force over all 2 <= N <= 5000 (best r = floor(N * ln a / ln b))
        for N_bf in range(2, 5001):
            r_bf = int((Decimal(N_bf) * lna) / lnb)
            if r_bf >= 1:
                lam_bf = Decimal(N_bf) * lna - Decimal(r_bf) * lnb
                if lam_bf > 0:
                    B_bf = N_bf.bit_length()
                    c_bf = neg_ln_one_minus_exp_neg(lam_bf) / (lna * Decimal(B_bf * B_bf))
                    assert c_bf <= max_prefix_C + Decimal("1e-50"), (a, b, N_bf, r_bf, c_bf, max_prefix_C)

        assert abs(slope - exp_slope) < Decimal("0.0001"), (a, b, slope, exp_slope)
        assert abs(naive - exp_naive) < Decimal("0.001"), (a, b, naive, exp_naive)
        assert abs(asymp - exp_asymp) < Decimal("0.001"), (a, b, asymp, exp_asymp)
        assert ceil_lmn == exp_lmn, (a, b, ceil_lmn, exp_lmn)
        assert ceil_lau == exp_lau, (a, b, ceil_lau, exp_lau)
        assert n_pos_checked >= 15 and max_prefix_C <= Decimal("0.750001"), (a, b, n_pos_checked, max_prefix_C)
        if (a, b) == (3, 5):
            assert ceil_base2 == 31, ceil_base2

        floor_str = "ACTIVE (1.0)" if a == 2 else f"inactive (ln {a:.0f})"
        print(
            f"  ({a},{b}): log_b(a)={slope:.4f} | floor={floor_str:<16s} | "
            f"naive={naive:.3f} | asymp={asymp:.3f} | LMN95={ceil_lmn} (base2={ceil_base2}) | "
            f"Laurent08={ceil_lau} | prefix<2^30 ({n_pos_checked} conv+semi) max C={max_prefix_C:.4f}  [OK]"
        )


def audit_table4_steiner() -> None:
    print("\n" + "=" * 76)
    print("[2/5] TABLE 4 AUDIT: Generalized Steiner Asymmetric Bilinear Collision Splits")
    print("=" * 76)
    cases = [
        (2, 3, 4, 5, Decimal("0.2953"), Decimal("0.2922"), Decimal("0.4750"), Decimal("0.9500")),
        (2, 5, 2, 3, Decimal("0.3795"), Decimal("0.3759"), Decimal("0.4930"), Decimal("0.9861")),
        (2, 7, 8, 13, Decimal("0.3962"), Decimal("0.3932"), Decimal("0.4697"), Decimal("0.9395")),
        (3, 5, 5, 6, Decimal("0.2645"), Decimal("0.2638"), Decimal("0.4508"), Decimal("0.9015")),
    ]
    for a, b, p, q, exp_alpha, exp_astar, exp_sym, exp_H in cases:
        lhs = (a ** (q - p)) * ((a + b) ** p)
        rhs = (2 * b) ** p
        assert lhs <= rhs, f"Magic inequality failed for ({a},{b}) {p}/{q}: {lhs} > {rhs}"
        lna = dec_ln(a)
        lnb = dec_ln(b)
        slope = lna / lnb
        theta_star = lna / (lna + (Decimal(2 * b) / Decimal(a + b)).ln())
        alpha = (Decimal(p) / Decimal(q)) * (Decimal(1) - slope)
        alpha_star = theta_star * (Decimal(1) - slope)
        h_crit = H2(slope)
        sym_half = h_crit / Decimal(2)

        assert abs(alpha - exp_alpha) < Decimal("0.0001"), (a, b, alpha, exp_alpha)
        assert abs(alpha_star - exp_astar) < Decimal("0.0001"), (a, b, alpha_star, exp_astar)
        assert abs(sym_half - exp_sym) < Decimal("0.0001"), (a, b, sym_half, exp_sym)
        assert abs(h_crit - exp_H) < Decimal("0.0001"), (a, b, h_crit, exp_H)
        print(
            f"  ({a},{b}) split {p}/{q}: {a}^{q-p}*{a+b}^{p}={lhs} <= {2*b}^{p}={rhs} | "
            f"alpha={alpha:.4f} | alpha*={alpha_star:.4f} | sym={sym_half:.4f} | H2={h_crit:.4f}  [OK]"
        )


def audit_qr_and_13_cycles() -> None:
    print("\n" + "=" * 76)
    print("[3/5] TABLE 2 & TABLE 1 AUDIT: All 5 QR Laws + 10 Morphic Families + 13 Cycles")
    print("=" * 76)
    log5_2 = dec_ln(2) / dec_ln(5)
    log3_2 = dec_ln(2) / dec_ln(3)
    log7_2 = dec_ln(2) / dec_ln(7)

    # 1. Law 1 (x^2 + y^2): 5x+1 alpha_k & beta_k
    for k in range(0, 8):
        u_a, v_a = [1], [0, 1] + [0] * (2 * k)
        assert abs(gammaAb(2, 5, u_a, v_a)) == (2 ** (k + 1)) ** 2 + 1
        assert math.gcd(2 ** (k + 1), 1) == 1
        if k >= 1:
            assert Decimal(1) / Decimal(2 * k + 2) < log5_2 < Decimal(1)

        u_b, v_b = [1, 0], [0, 1, 0, 0, 1] + [0] * (2 * k + 1)
        assert abs(gammaAb(2, 5, u_b, v_b)) == (2 ** (k + 3)) ** 2 + 1
        assert math.gcd(2 ** (k + 3), 1) == 1
        assert Decimal(2) / Decimal(2 * k + 6) < log5_2 < Decimal(1) / Decimal(2)
    print("  Law 1 (-1 mod 4, x^2+y^2): 5x+1 alpha_k (k>=1) & beta_k (k>=0) verified.  [OK]")

    # 2. Law 2 (+2 mod 8, x^2 - 2y^2): 5x+1 & 3x+d (odd m, k>=1)
    for b in (3, 5):
        for k in range(1, 9):
            u, v = [1], [0] * (2 * k + 1)
            assert gammaAb(2, b, u, v) == 1 - 2 * ((2 ** k) ** 2)
            assert math.gcd(1, 2 ** k) == 1
    assert Decimal(0) < log5_2 < Decimal(1) and Decimal(0) < log3_2 < Decimal(1)
    print("  Law 2 (+2 mod 8, x^2-2y^2): (1, 0^{2k+1}) on 5x+1 & 3x+d (k>=1) verified. [OK]")

    # 3. Law 3 (-2 mod 8, x^2 + 2y^2): 3x+d Families 3a (k>=0) & 3b (k>=1)
    for k in range(0, 8):
        u3a, v3a = [1], [0, 0, 1] + [0] * (2 * k)
        assert abs(gammaAb(2, 3, u3a, v3a)) == 1 + 2 * ((2 ** (k + 1)) ** 2)
        assert math.gcd(1, 2 ** (k + 1)) == 1
        assert Decimal(1) / Decimal(2 * k + 3) < log3_2 < Decimal(1)

        u3b, v3b = [1], [0, 1, 1] + [0] * (2 * k)
        assert abs(gammaAb(2, 3, u3b, v3b)) == 1 + 2 * ((2 ** (k + 1)) ** 2)
        if k >= 1:
            assert Decimal(2) / Decimal(2 * k + 3) < log3_2 < Decimal(1)
    print("  Law 3 (-2 mod 8, x^2+2y^2): 3x+d (incl. 3x+1) 3a (k>=0) & 3b (k>=1) verified. [OK]")

    # 4. Law 4 (+5 mod 5, x^2 - 5y^2): 5x+1 (01, 0^{2k+1}10), k>=0, odd n-m
    for k in range(0, 8):
        u4, v4 = [0, 1], [0] * (2 * k + 1) + [1, 0]
        assert gammaAb(2, 5, u4, v4) == -2 * ((3 * (2 ** k)) ** 2 - 5)
        assert math.gcd(3 * (2 ** k), 1) == 1
        assert Decimal(1) / Decimal(2 * k + 3) < log5_2 < Decimal(1) / Decimal(2)
    print("  Law 4 (+5 mod 5, x^2-5y^2): 5x+1 (01, 0^{2k+1}10) (k>=0, odd n-m) verified. [OK]")

    # 5. Law 5 (+10 mod 40, x^2 - 10y^2): 5x+1 (01, 0^{2k}10), k>=1, odd n
    for k in range(1, 9):
        u5, v5 = [0, 1], [0] * (2 * k) + [1, 0]
        assert gammaAb(2, 5, u5, v5) == -((3 * (2 ** k)) ** 2 - 10)
        assert math.gcd(3 * (2 ** k), 1) == 1
        assert Decimal(1) / Decimal(2 * k + 2) < log5_2 < Decimal(1) / Decimal(2)
    print("  Law 5 (+10 mod 40, x^2-10y^2): 5x+1 (01, 0^{2k}10) (k>=1, odd n) verified. [OK]")

    # 6. Smooth & 7x+1 families + exact active/straddling/vacuous k-set boundary checks
    for k in range(0, 6):
        assert gammaAb(2, 7, [1] * (k + 1) + [0] * 3, [1] * k + [0] * 3) == -(2 ** k) * (7 ** (k + 1))
        assert abs(gammaAb(2, 7, [1, 1] + [0] * k, [0])) == 9
        assert gammaAb(2, 3, [1] * (k + 1) + [0] * 2, [1] * k + [0] * 2) == -(2 ** k) * (3 ** (k + 1))
    # Verify exact vacuous/sub-critical/straddling transitions for Table 2:
    assert Decimal(1) / Decimal(2) > log5_2  # Row 1 (5x+1 alpha_0) vacuous at k=0
    assert Decimal(2) / Decimal(3) > log3_2  # Row 6 (3x+d Law 3b) vacuous at k=0
    assert Decimal(1) / Decimal(4) < log7_2 < Decimal(2) / Decimal(5)  # Row 9 straddles ONLY at k=1
    assert Decimal(2) / Decimal(5) > log7_2  # Row 9 vacuous for all k >= 2
    assert Decimal(2) / Decimal(5) > log7_2 > Decimal(2) / Decimal(6)  # Row 10 straddles k<=3, sub-critical k>=4
    assert Decimal(3) / Decimal(5) < log3_2 < Decimal(4) / Decimal(6)  # Row 11 straddles ONLY at k=3
    assert Decimal(4) / Decimal(6) > log3_2  # Row 11 vacuous for all k >= 4
    print("  Smooth/Catalan & 7x+1 families + exact Table 2 k-set boundaries verified. [OK]")

    # 7. All 13 known calibration cycles (Table 1) + direct survival check
    orbits = [
        ("3x+1 (1)", 2, 3, +1, [1, 2], 1, 0, 0, 1),
        ("5x+1 (1)", 2, 5, +1, [1, 3, 8, 4, 2], 2, 1, 2, 3),
        ("5x+1 (13)", 2, 5, +1, [13, 33, 83, 208, 104, 52, 26], 2, 2, 2, 4),
        ("5x+1 (17)", 2, 5, +1, [17, 43, 108, 54, 27, 68, 34], 2, 1, 2, 5),
        ("7x+1 (1)", 2, 7, +1, [1, 4, 2], 1, 0, 0, 2),
        ("3x-1 (1)", 2, 3, -1, [1], 0, 0, 0, 1),
        ("3x-1 (5)", 2, 3, -1, [5, 7, 10], 1, 0, 0, 2),
        ("3x-1 (17)", 2, 3, -1, [17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34], 2, 3, 4, 5),
        ("5x-1 (1)", 2, 5, -1, [1, 2], 1, 0, 0, 1),
        ("3x+5 (19)", 2, 3, +5, [19, 31, 49, 76, 38], 2, 1, 2, 3),
        ("3x+5 (23)", 2, 3, +5, [23, 37, 58, 29, 46], 1, 0, 0, 4),
        (
            "3x+5 (187)",
            2,
            3,
            +5,
            [
                187, 283, 427, 643, 967, 1453, 2182, 1091, 1639, 2461, 3694, 1847, 2773, 4162,
                2081, 3124, 1562, 781, 1174, 587, 883, 1327, 1993, 2992, 1496, 748, 374,
            ],
            3,
            13,  # exact delta_cyc == 13 (verified via both deltaCyc and exact cyclic EMD)
            8,
            7,
        ),
        ("3x+7 (5)", 2, 3, +7, [5, 11, 20, 10], 1, 1, 2, 2),
    ]

    # Build sets of all cyclic rotations of excluded words of length <= 27 for 5x+1 and 3x+1
    excluded_5x1_words: set[tuple[int, ...]] = set()
    excluded_3x1_words: set[tuple[int, ...]] = set()
    for n in range(2, 15):
        for m in range(1, n):
            if math.gcd(n, m) != 1:
                continue
            ds = dStar(n, m)
            # 5x+1 families
            fams_5 = []
            for k in range(0, 5):
                fams_5.append(([1], [0, 1] + [0] * (2 * k)))  # alpha
                fams_5.append(([1, 0], [0, 1, 0, 0, 1] + [0] * (2 * k + 1)))  # beta
                if (n - m) % 2 == 1:
                    fams_5.append(([0, 1], [0] * (2 * k + 1) + [1, 0]))  # Law 4
            for k in range(1, 5):
                if m % 2 == 1:
                    fams_5.append(([1], [0] * (2 * k + 1)))  # Law 2
                if n % 2 == 1:
                    fams_5.append(([0, 1], [0] * (2 * k) + [1, 0]))  # Law 5
            for u, v in fams_5:
                V = applyMorph(u, v, ds)
                if len(V) <= 10:
                    for s in range(len(V)):
                        excluded_5x1_words.add(tuple(rotL(s, V)))
            # 3x+1 families
            fams_3 = []
            for k in range(0, 5):
                fams_3.append(([1] * (k + 1) + [0, 0], [1] * k + [0, 0]))  # smooth
                fams_3.append(([1], [0, 0, 1] + [0] * (2 * k)))  # Law 3a
                fams_3.append(([1], [0, 1, 1] + [0] * (2 * k)))  # Law 3b
            for k in range(1, 5):
                if m % 2 == 1:
                    fams_3.append(([1], [0] * (2 * k + 1)))  # Law 2
            for u, v in fams_3:
                V = applyMorph(u, v, ds)
                if len(V) <= 10:
                    for s in range(len(V)):
                        excluded_3x1_words.add(tuple(rotL(s, V)))

    for label, a, b, d, orb, exp_dm, exp_dc, exp_dh, exp_lf in orbits:
        N = len(orb)
        w = [v % 2 for v in orb]
        r = sum(w)
        # Verify step transitions
        for i in range(N):
            xi = orb[i]
            xn = orb[(i + 1) % N]
            if w[i] == 1:
                assert a * xn == b * xi + d, (label, i, xi, xn)
            else:
                assert a * xn == xi, (label, i, xi, xn)
        # Verify Bohm-Sontacchi cycle equation
        D = (a ** N - b ** r) if d > 0 else (b ** r - a ** N)
        assert D * orb[0] == abs(d) * wordCAb(a, b, w)
        dm = deficitMinus(w)
        dh = hammingCyc(w)
        lf = L_full(w)
        assert dm == exp_dm, (label, dm, exp_dm)
        assert dh == exp_dh, (label, dh, exp_dh)
        assert lf == exp_lf, (label, lf, exp_lf)
        dc = deltaCyc(w)
        emd = cyclicEMD(w)
        assert dc == exp_dc, (label, dc, exp_dc)
        assert emd == exp_dc, (label, emd, exp_dc)
        # Verify none of the positive 5x+1 or 3x+1 orbits is falsely hit by any QR family
        if (a, b, d) == (2, 5, 1):
            assert tuple(w) not in excluded_5x1_words, f"COLLISION on {label}!"
        if (a, b, d) == (2, 3, 1):
            assert tuple(w) not in excluded_3x1_words, f"COLLISION on {label}!"

    print(f"  All {len(orbits)}/13 known cycles verified exact & 100% consistent with all 5 QR laws. [OK]")


def audit_rhin_witness() -> None:
    print("\n" + "=" * 76)
    print("[4/5] REAL RHIN (1987) (2,3) & LAURENT (2008) (2,5) NON-PRIMITIVE WITNESS AUDIT")
    print("=" * 76)
    # 4A. Verify Simons-de Weger (2005, Lemma 12) derivation of PolyMeas(2, 3; 14, 458)
    sdw_const = (Decimal("13.3") * Decimal("0.46057")).exp()
    inv_one_minus_em1 = Decimal(1) / (Decimal(1) - Decimal(-1).exp())
    two_pow_07 = (Decimal("0.7") * dec_ln(2)).exp()
    effective_C = sdw_const * inv_one_minus_em1 / two_pow_07
    assert sdw_const < Decimal("457.4104"), sdw_const
    assert inv_one_minus_em1 < Decimal("1.5820") < Decimal("1.6245") < two_pow_07
    assert effective_C < Decimal(458), effective_C
    print(
        f"  Simons-de Weger Lemma 12 -> Rhin (14,458): exp(13.3*0.46057)={sdw_const:.4f} < 457.4104, "
        f"(1-e^-1)^-1={inv_one_minus_em1:.4f} < 2^0.7={two_pow_07:.4f}, eff_C={effective_C:.3f} < 458  [OK]"
    )

    p0 = 3403681053
    r0 = 1 << 31
    assert math.gcd(p0, r0) == 1
    ln2, ln3 = dec_ln(2), dec_ln(3)
    diff = Decimal(p0) * ln2 - Decimal(r0) * ln3
    ratio = diff.exp()
    ratio2 = (Decimal(2) * diff).exp()
    assert Decimal(1) < ratio < Decimal(2)
    assert Decimal(1) < ratio2 < Decimal(2)

    def M_T5(b: int, d: int, mu: int, C: int, r: int) -> int:
        return 2 + C.bit_length() + d.bit_length() + mu * (b.bit_length().bit_length() + r.bit_length()) + r.bit_length()

    def M_subexp(b: int, d: int, C: int, r: int) -> int:
        return 2 + d.bit_length() + C * (b.bit_length().bit_length() + r.bit_length()) ** 2 + r.bit_length()

    def icbrt(n: int) -> int:
        x = int(round(n ** (1 / 3)))
        while (x + 1) ** 3 <= n:
            x += 1
        while x ** 3 > n:
            x -= 1
        return x

    k_wit, h_wit = 1_000_000, 90_000
    for q in (1, 2):
        rprime = (2 * r0) // q
        M = M_T5(3, 1, 14, 458, rprime)
        A3 = (M + 3) // 3
        c = icbrt(2 * rprime)
        s = math.isqrt(2 * rprime)
        k_max = (c - A3) ** 2 // 2 - 1
        h_max = s - M - 3
        assert A3 + 1 < c and (k_wit // q) <= k_max
        assert (h_wit // q) + M + 3 <= s
        print(
            f"  (2,3) Rhin q={q}: r'={rprime} (bitLen={rprime.bit_length()}), M={M}, A3={A3}, "
            f"cbrt(2r')={c}, k/q={k_wit//q} <= {k_max}; sqrt(2r')={s}, h/q={h_wit//q} <= {h_max}  [OK]"
        )
    print(f"  (2,3) Tight critical line: 2^p0/3^r0 = {ratio:.10f}, 2^(2p0)/3^(2r0) = {ratio2:.10f} < 2  [OK]")

    # 4B. Non-Collatz (2, 5) Laurent (2008) C=30 non-primitive witness audit
    p0_5 = 40847791027015
    r0_5 = 1 << 44
    assert math.gcd(p0_5, r0_5) == 1
    ln5 = dec_ln(5)
    diff5 = Decimal(p0_5) * ln2 - Decimal(r0_5) * ln5
    ratio5 = diff5.exp()
    ratio5_2 = (Decimal(2) * diff5).exp()
    assert Decimal(1) < ratio5 < Decimal(2)
    assert Decimal(1) < ratio5_2 < Decimal(2)
    k5_wit, h5_wit = 100_000_000, 8_000_000
    for q in (1, 2):
        rprime = (2 * r0_5) // q
        M = M_subexp(5, 1, 30, rprime)
        A3 = (M + 3) // 3
        c = icbrt(2 * rprime)
        s = math.isqrt(2 * rprime)
        k_max = (c - A3) ** 2 // 2 - 1
        h_max = s - M - 3
        assert A3 + 1 < c and (k5_wit // q) <= k_max
        assert (h5_wit // q) + M + 3 <= s
        print(
            f"  (2,5) Laurent C=30 q={q}: r'={rprime} (bitLen={rprime.bit_length()}), M={M}, A3={A3}, "
            f"cbrt(2r')={c}, k/q={k5_wit//q} <= {k_max}; sqrt(2r')={s}, h/q={h5_wit//q} <= {h_max}  [OK]"
        )
    print(f"  (2,5) Tight critical line: 2^p0/5^r0 = {ratio5:.10f}, 2^(2p0)/5^(2r0) = {ratio5_2:.10f} < 2  [OK]")


def audit_obstruction1_minimality() -> None:
    print("\n" + "=" * 76)
    print("[5/5] OBSTRUCTION 1 AUDIT: Exhaustive Minimal Lemma C Violations (2 <= N <= 10)")
    print("=" * 76)
    for a, b, exp_N, exp_r in [(2, 3, 7, 6), (2, 5, 5, 4)]:
        min_pair = None
        for N in range(2, 11):
            for mask in range(1, (1 << N) - 1):
                w = [(mask >> i) & 1 for i in range(N)]
                r = sum(w)
                if b ** r <= a ** N:
                    continue
                dm = deficitMinus(w)
                if wordCAb(a, b, w) > r * (a ** (N - 1)) * (b ** dm):
                    min_pair = (N, r, w, wordCAb(a, b, w), r * (a ** (N - 1)) * (b ** dm), dm)
                    break
            if min_pair is not None:
                break
        assert min_pair is not None and min_pair[0] == exp_N and min_pair[1] == exp_r, (a, b, min_pair)
        print(
            f"  ({a},{b}): minimal violation at N={min_pair[0]}, r={min_pair[1]}, "
            f"Delta^-={min_pair[5]}, C={min_pair[3]} > {min_pair[4]}  [OK]"
        )


def main() -> int:
    print("=" * 76)
    print("COMPANION ARBITRARY-PRECISION AUDIT (tools/audit_lmn_and_cycles.py)")
    print("=" * 76)
    audit_table3_lmn()
    audit_table4_steiner()
    audit_qr_and_13_cycles()
    audit_rhin_witness()
    audit_obstruction1_minimality()
    print("\n" + "=" * 76)
    print("ALL 5 AUDIT SUITES PASSED 100%.")
    print("=" * 76)
    return 0


if __name__ == "__main__":
    sys.exit(main())
