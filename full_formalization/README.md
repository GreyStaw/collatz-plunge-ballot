# Full Lean 4 + Mathlib Formalization of Paper 2

Complete machine-checked Lean 4 (`v4.14.0`) + Mathlib (`v4.14.0`) formalization of:

> *Sub-Entropic Bounds for Collatz Divergent Orbits and Cycles via Single-Shell Plunge Injections and an Elementary Ballot Closure* (Ruibo Yang)

## Verification Summary

- **Toolchain**: Lean `v4.14.0` + Mathlib `v4.14.0` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).
- **Size**: 13 Lean files, 15,814 lines total; all 13 `.olean` artifacts freshly built (`EXIT 0`, 0 errors, 0 warnings).
- **Hygiene**:
  - **0** `sorry`, **0** `admit`, **0** `native_decide`, **0** custom axioms.
  - All 41 `#print axioms` checks in `Paper2Formalization.lean` depend strictly on standard Lean/Mathlib axioms:
    - `DivergentWitness.check_caps_uncond`, `DivergentWitness.check_caps_barina`: `[]` (no axioms; pure `Init` kernel `by decide`).
    - `affine_orbit_exact`: `[propext, Quot.sound]`.
    - All remaining 38 flagship theorems: `[propext, Classical.choice, Quot.sound]`.
  - External cited results (Rhin 1987 effective linear-form bound in Theorem 1.3(iii) and Barina 2025 `2^71` floor in eq. (1.7)) are parameterized as explicit theorem hypotheses rather than assumed as axioms.

## Module Structure

| Module | Lines | Paper Coverage |
| :--- | ---: | :--- |
| `Paper2Formalization/Basic.lean` | 383 | Section 1–2: `T_d`, `parityWord`, `carrySum`, `AdmissibleSet`, dyadic shells, `M_crt`, `V_odd` |
| `Paper2Formalization/PlungeInjection.lean` | 746 | Section 2: Lemma 2.2, Lemma 2.3, Proposition 2.4 (`single_shell_plunge_card_le`, `single_shell_density_le`) |
| `Paper2Formalization/DivergentWitness.lean` | 405 | Section 5 (Table 2): Pure-`Init` kernel-verified 320-shell shift-DP witness (unconditional & Barina) |
| `Paper2Formalization/Constants.lean` | 1,197 | Section 1–6: Certified rational brackets for `log 2`, `log 3`, `α`, `H_2(α)`, `η`, `β_*`, `φ`, `ψ`, `Ψ`, `F(Λ)` |
| `Paper2Formalization/LocalBinomial.lean` | 802 | Section 3.1: Robbins factorial bounds, Lemma 3.1 (`local_binomial_cap`, `C_loc = 0.828221`) |
| `Paper2Formalization/BallotSurvival.lean` | 1,644 | Section 3.2: Lemma 3.2 (`p_fwd_le`, `p_rev_le`; `C_B^fwd = 3.313138`, `C_B^rev = 3.406394`) |
| `Paper2Formalization/ThreeSegmentBallot.lean` | 940 | Section 3.3: Proposition 3.3 (`three_segment_ballot_bound`, `C_bal_raw_316_le`, `C_bal_raw_129_le`, `V_odd_ballot_bound`) |
| `Paper2Formalization/Closure.lean` | 2,092 | Section 4: Theorem 4.1 (`coupled_ballot_closure`), Remark 4.2 (`subinterval_sup_le`, `closure_H1_Ctail`, `closure_H2_Ctail`) |
| `Paper2Formalization/DivergentOrbits.lean` | 3,270 | Section 5: Theorem 1.1(i)–(iii), Corollary 1.2, eqs. (1.6)–(1.7) (`44.097638` & `3.956126`), Remark 5.1 |
| `Paper2Formalization/CycleCounting.lean` | 1,930 | Section 6: eq. (6.1) (`cycle_product_identity`), harmonic budget, Theorem 1.3(i)–(iii) (`6677.5203`, `43250.64`, `18897.01`, Rhin calibration) |
| `Paper2Formalization/Sharpness.lean` | 1,618 | Section 7.1: Theorem 1.4 (`theorem_1_4_exact_count`, `theorem_1_4_stirling_asymptotic`, `theorem_1_4_covariant_barrier`, `theorem_1_4_prime_coprime`) |
| `Paper2Formalization/ParsevalObstruction.lean` | 709 | Section 7.2: Theorem 1.5 (`theorem_1_5_single_block`, `multiblock`, `multiblock_sparse`, `large_block_vanish`, `crt_decoupling`) |
| `Paper2Formalization.lean` | 78 | Root aggregator importing all 12 modules and running `#print axioms` on all 41 flagship results |

## Re-Verification

To build and verify everything from a fresh checkout (fetching prebuilt Mathlib `v4.14.0` `.olean` cache first):

```bash
lake exe cache get
lake build Paper2Formalization
```

To re-run the root module check and reproduce all 41 `#print axioms` lines against built `.olean` artifacts:

```bash
lake env lean -Dpp.unicode.fun=true -DautoImplicit=false Paper2Formalization.lean
```
