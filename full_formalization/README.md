# Full Lean 4 + Mathlib Formalization of Paper 2

Complete machine-checked Lean 4 (`v4.14.0`) + Mathlib (`v4.14.0`) formalization of:

> *Sub-Entropic Bounds for Collatz Divergent Orbits and Cycles via Single-Shell Plunge Injections and an Elementary Ballot Closure* (Ruibo Yang)

## Verification Summary

- **Toolchain**: Lean `v4.14.0` + Mathlib `v4.14.0` (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).
- **Size**: 13 Lean files, 16,546 lines total; all 13 `.olean` artifacts freshly built (`EXIT 0`, 0 errors, 0 warnings).
- **Hygiene**:
  - **0** `sorry`, **0** `admit`, **0** `native_decide`, **0** custom axioms.
  - All 49 `#print axioms` checks in `Paper2Formalization.lean` depend strictly on standard Lean/Mathlib axioms:
    - `DivergentWitness.check_caps_uncond`, `DivergentWitness.check_caps_barina`: `[]` (no axioms; pure `Init` kernel `by decide`).
    - `affine_orbit_exact`: `[propext, Quot.sound]`.
    - All remaining 46 flagship theorems: `[propext, Classical.choice, Quot.sound]`.
  - External cited results (Rhin 1987 effective uniform and asymptotic linear-independence measures in Theorem 1.2(iii) and Bařina 2025 `2^71` floor in eq. (1.7)) are parameterized as explicit theorem hypotheses rather than assumed as axioms.
  - For archival continuity with the earlier draft numbering, several declarations for Theorem 1.2 and Propositions 1.3–1.4 retain internal names `theorem_1_3_*`, `theorem_1_4_*`, and `theorem_1_5_*`.

## Module Structure

| Module | Lines | Paper Coverage |
| :--- | ---: | :--- |
| `Paper2Formalization/Basic.lean` | 383 | Section 1–2: `T_d`, `parityWord`, `carrySum`, `AdmissibleSet`, dyadic shells, `M_crt`, `V_odd` |
| `Paper2Formalization/PlungeInjection.lean` | 746 | Section 2: Lemma 2.2, Lemma 2.3, Proposition 2.4 (`single_shell_plunge_card_le`, `single_shell_density_le`) |
| `Paper2Formalization/DivergentWitness.lean` | 405 | Section 5 (Table 2): Pure-`Init` kernel-verified 320-shell shift-DP witness (unconditional & Bařina) |
| `Paper2Formalization/Constants.lean` | 1,197 | Section 1–6: Certified rational brackets for `log 2`, `log 3`, `α`, `H_2(α)`, `η`, `β_*`, `φ`, `ψ`, `Ψ`, `F(Λ)` |
| `Paper2Formalization/LocalBinomial.lean` | 802 | Section 3.2: Robbins factorial bounds, Lemma 3.1 (`local_binomial_cap`, `C_loc = 0.828221`) |
| `Paper2Formalization/BallotSurvival.lean` | 1,644 | Section 3.3: Lemma 3.2 (`p_fwd_le`, `p_rev_le`; `C_B^fwd = 3.313138`, `C_B^rev = 3.406394`) |
| `Paper2Formalization/ThreeSegmentBallot.lean` | 940 | Section 3.4: Proposition 3.3 (`three_segment_ballot_bound`, `C_bal_raw_316_le`, `C_bal_raw_129_le`, `V_odd_ballot_bound`) |
| `Paper2Formalization/Closure.lean` | 2,092 | Section 4: Theorem 4.1 (`coupled_ballot_closure`), Remark 4.2 (`subinterval_sup_le`, `closure_H1_Ctail`, `closure_H2_Ctail`) |
| `Paper2Formalization/DivergentOrbits.lean` | 3,259 | Section 5: Theorem 1.1(i)–(iii), eqs. (1.4)–(1.7) (`44.097638` & `3.956126`), Remark 5.1 |
| `Paper2Formalization/CycleCounting.lean` | 2,168 | Section 6: eq. (6.1) (`cycle_product_identity`), harmonic budget, Theorem 1.2(i)–(iii) (`6677.5203`, `43250.64`, `18897.01`, eq. (1.10) `1005.17` / `13.3 H_2 < 12.6345`, eq. (1.11) `7.616 H_2 < 7.2349`) |
| `Paper2Formalization/Sharpness.lean` | 1,742 | Section 7.1: Proposition 1.3 (`theorem_1_4_exact_count`, `theorem_1_4_stirling_asymptotic`, `theorem_1_4_covariant_barrier`, `theorem_1_4_prime_coprime`, `theorem_1_4_prime_coprime_count`) |
| `Paper2Formalization/ParsevalObstruction.lean` | 1,082 | Section 7.2: Proposition 1.4 (`residueCount_zero_eq_expSum`, `prodWords_subset_and_card`, `expSum_prodWords`, `coprime_blockLambda_of_dvd_D`, `norm_nonprincipal_prodWords_le_holder`, `theorem_1_5_single_block`, `multiblock`, `multiblock_sparse`, `large_block_vanish`, `crt_decoupling`) |
| `Paper2Formalization.lean` | 86 | Root aggregator importing all 12 modules and running `#print axioms` on all 49 flagship results |

## Re-Verification

To build and verify everything from a fresh checkout (fetching prebuilt Mathlib `v4.14.0` `.olean` cache first):

```bash
lake exe cache get
lake build Paper2Formalization
```

To re-run the root module check and reproduce all 49 `#print axioms` lines against built `.olean` artifacts:

```bash
lake env lean -D "pp.unicode.fun=true" -D "autoImplicit=false" Paper2Formalization.lean
```
