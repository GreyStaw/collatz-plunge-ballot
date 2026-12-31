"""
Adversarial Litmus Test & Z3 Falsification Harness for Collatz Research.

Every candidate invariant, Lyapunov function, or intermediate lemma MUST be
stress-tested here before spending Lean formalization effort.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Callable, Iterable
import z3


# Famous high-stopping-time positive integers (compressed steps)
RECORD_HOLDERS = [
    27,
    31,
    41,
    47,
    54,
    55,
    73,
    97,
    129,
    171,
    231,
    313,
    327,
    649,
    703,
    871,
    1161,
    2223,
    2463,
    2919,
    3711,
    6171,
    10971,
    13255,
    17647,
    23529,
    26623,
    34239,
    35655,
    52527,
    77031,
    106239,
    142587,
    156159,
    216367,
    230631,
    410011,
    511935,
    626331,
    837799,
]


def T_plus(n: int) -> int:
    """Compressed Collatz map on Z."""
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def T_minus(n: int) -> int:
    """Compressed 3n-1 map on Z_{>0} (isomorphic to T_plus on Z_{<0})."""
    return n // 2 if n % 2 == 0 else (3 * n - 1) // 2


def T_5n1(n: int) -> int:
    """Compressed 5n+1 map on Z_{>0} (known cycles at 1, 13, 17; presumed divergent at 7)."""
    return n // 2 if n % 2 == 0 else (5 * n + 1) // 2


def T_rat(q: Fraction) -> Fraction:
    """Compressed Collatz map on Z_{(2)} (rationals with odd denominator)."""
    assert q.denominator % 2 == 1, f"Denominator must be odd: {q}"
    if q.numerator % 2 == 0:
        return q / 2
    return (3 * q + 1) / 2


def orbit_cycle(step_fn: Callable, start, max_steps: int = 5000):
    """Detect cycle starting from `start` under `step_fn`."""
    seen = {}
    cur = start
    for idx in range(max_steps):
        if cur in seen:
            return idx - seen[cur], seen[cur], cur
        seen[cur] = idx
        cur = step_fn(cur)
    return None


def verify_control_cycles() -> None:
    """Verify all mandatory adversarial control cycles."""
    # 1. Negative integer cycles under T_plus
    neg_cycles = {
        -1: 1,
        -5: 3,
        -17: 11,
    }
    for x, expected_len in neg_cycles.items():
        res = orbit_cycle(T_plus, x)
        assert res is not None and res[0] == expected_len and res[1] == 0, (
            f"Unexpected negative cycle for {x}: {res}"
        )

    # 2. Positive 3n-1 cycles under T_minus
    for x, expected_len in [(1, 1), (5, 3), (17, 11)]:
        res = orbit_cycle(T_minus, x)
        assert res is not None and res[0] == expected_len and res[1] == 0, (
            f"Unexpected 3n-1 cycle for {x}: {res}"
        )

    # 3. Positive rational odd-denominator pure cycles under T_rat
    for q, expected_len in [(Fraction(1, 5), 3), (Fraction(5, 7), 4), (Fraction(1, 13), 4)]:
        res = orbit_cycle(T_rat, q)
        assert res is not None and res[0] == expected_len and res[1] == 0, (
            f"Unexpected rational cycle for {q}: {res}"
        )

    # 4. 5n+1 non-trivial positive cycles
    for x, expected_len in [(13, 7), (17, 7)]:
        res = orbit_cycle(T_5n1, x)
        assert res is not None and res[0] == expected_len and res[1] == 0, (
            f"Unexpected 5n+1 cycle for {x}: {res}"
        )


def test_candidate_descent(
    V: Callable[[int], float],
    name: str,
    step_horizon: int = 1,
    test_range: Iterable[int] = range(2, 10000),
) -> dict:
    """
    Test whether V(T^k(n)) < V(n) for some 1 <= k <= step_horizon holds on Z_{>1},
    and ALSO test whether it wrongly 'succeeds' on T_minus cycles (5, 17).
    """
    pos_failures = []
    for n in list(test_range) + RECORD_HOLDERS:
        cur = n
        dropped = False
        vn = V(n)
        for _ in range(step_horizon):
            cur = T_plus(cur)
            if V(cur) < vn:
                dropped = True
                break
        if not dropped:
            pos_failures.append(n)
            if len(pos_failures) >= 5:
                break

    neg_cycle_drops = []
    for n in (5, 17):
        cur = n
        vn = V(n)
        for _ in range(step_horizon):
            cur = T_minus(cur)
            if V(cur) < vn:
                neg_cycle_drops.append(n)
                break

    return {
        "name": name,
        "pos_failures_sample": pos_failures,
        "neg_cycle_false_drops": neg_cycle_drops,
    }


def z3_verify_affine_mod_obstruction(k: int = 3) -> str:
    """
    Use Z3 to prove [FALSIFIED-CLASSIC-03] for fixed modulus M = 2^k:
    There is NO residue-dependent affine Lyapunov function
      V(n) = a * n + c[n mod 2^k]  (with a > 0)
    satisfying V(T(n)) < V(n) for all odd n >= 3 with n ≡ 2^k - 1 (mod 2^k).
    """
    M = 1 << k
    s = z3.Solver()
    a = z3.Real("a")
    c_last = z3.Real("c_last")
    s.add(a > 0)
    # Consider n = M * t + (M - 1) for t >= 1.
    # For k >= 2, T(M*t + M - 1) = (3*(M*t + M - 1) + 1)/2 = (3*M/2)*t + (3*M/2 - 1).
    # Take two consecutive residues t = 2*u + 1 so (3*M/2)*t + (3*M/2 - 1) ≡ M - 1 (mod M)!
    # Check: (3*M/2)*(2u+1) + (3*M/2 - 1) = 3*M*u + 3*M - 1 ≡ M - 1 (mod M)!
    # Therefore BOTH n and T(n) lie in residue class M - 1 (mod M)!
    u = z3.Int("u")
    t = 2 * u + 1
    n = M * t + (M - 1)
    Tn = (3 * n + 1) / 2
    # Requiring V(Tn) < V(n) for u = 1 immediately reduces to a * Tn + c_last < a * n + c_last
    s.add(u == 1)
    s.add(a * Tn + c_last < a * n + c_last)
    res = s.check()
    return f"Z3 modulus 2^{k}={M} affine Lyapunov feasibility: {res} (unsat => proved impossible)"


if __name__ == "__main__":
    verify_control_cycles()
    print("[OK] All adversarial control cycles verified (Z<0, 3n-1, Z_(2), 5n+1).")
    print("[OK]", z3_verify_affine_mod_obstruction(k=4))
    sample = test_candidate_descent(lambda n: float(n), "trivial V(n)=n", step_horizon=1)
    print("[OK] Baseline litmus sample:", sample)
