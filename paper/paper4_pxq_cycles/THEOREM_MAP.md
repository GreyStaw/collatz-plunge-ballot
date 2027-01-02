# Theorem Map: `paper4_pxq_cycles` ↔ `PxqCycles` (Pure-`Init` Lean 4.14.0)

This map links every headline theorem, obstruction, and calibration in `main.tex` to its exact verified declaration in `E:\CollatzResearch\projects\lean_pxq_cycles\PxqCycles\MainResults.lean` and its underlying implementation module.

## Summary Statistics
- **Standalone Lean 4 Library**: `E:\CollatzResearch\projects\lean_pxq_cycles\` (public repository: `https://github.com/GreyStaw/collatz-plunge-ballot`, `projects/lean_pxq_cycles/`; Lean `v4.14.0`, zero Mathlib, 9 files, **17,520 LOC**)
- **Zero-Trust Kernel Replay (`tools/kernel_replay_report.json`)**: **21,051** safe constants replayed verbatim from `Lean.mkEmptyEnvironment` via `Lean.Environment.replay` (`strict_verbatim=true`; **1,159** project safe constants + 19,892 `Init` constants), **0** custom axioms, **0** opaques, **0** `sorry`, **0** `native_decide`, **0** `decide +kernel`, **0** `unsafe`/`partial`, `other=0`, **45/45** `MainResults` headlines type-verified (`type_match=true`), **5/5** QR laws live with active cycle-exclusion callers.
- **Zero-`Classical.choice` Modules**: `Core.lean` (1,328 LOC) and `QuadraticReciprocityMorphic.lean` (3,000 LOC) — strictly `{propext, Quot.sound}` only (23/45 headlines strictly constructive, including all 18 Pillar 1 headlines, Proposition 6.3, and all 4 Rhin `(2,3)` / Laurent `(2,5)` non-primitive witnesses).

## Headline Theorem Mapping (`PxqCycles/MainResults.lean`)

| Paper Result | `MainResults.lean` Headline (`file:line`) | Implementation Declaration | Axioms |
| :--- | :--- | :--- | :--- |
| Lemma 4.1(ii) (Generalized Lemma C) | `MainResults.lean:24` `main_lemma_C_deficit_bound_ab` | `GeneralizedCDEAndS4.lean:1032` `lemma_C_deficit_bound_ab` | `{propext, Classical.choice, Quot.sound}` |
| Proposition 2.2 (Obstruction 1) | `MainResults.lean:29` `main_lemma_C_minimal_violations_ab` | `GeneralizedCDEAndS4.lean:1103` `lemma_C_minimal_violations_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 4.2 (Generalized CDE) | `MainResults.lean:38` `main_theorem_CDE_param_ab` | `GeneralizedCDEAndS4.lean:1138` `theorem_CDE_param_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 4.3 (Quadratic Deficit S4) | `MainResults.lean:48` `main_theorem_S4_quadratic_deficit` | `GeneralizedCDEAndS4.lean:1766` `deficitMinus_sq_le_two_deltaCyc` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 4.4(i) (Generalized T5) | `MainResults.lean:53` `main_theorem_T5_irrationality_ab` | `MetricBallsAndSharpness.lean:668` `theorem_T5_irrationality_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 4.4(i) (T5 Non-Primitive) | `MainResults.lean:62` `main_theorem_T5_nonprimitive_ab` | `MetricBallsAndSharpness.lean:772` `theorem_T5_nonprimitive_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 4.4(ii) (Generalized T6) | `MainResults.lean:71` `main_theorem_T6_irrationality_ab` | `MetricBallsAndSharpness.lean:979` `theorem_T6_irrationality_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 4.4(ii) (T6 Non-Primitive) | `MainResults.lean:79` `main_theorem_T6_nonprimitive_ab` | `MetricBallsAndSharpness.lean:1037` `theorem_T6_nonprimitive_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 4.5(i) (Obstruction 2) | `MainResults.lean:87` `main_two_ball_incomparability_ab` | `MetricBallsAndSharpness.lean:1225` `two_ball_incomparability_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 4.5(ii) (Obstruction 3) | `MainResults.lean:97` `main_obstruction3_generalized_cde_sharpness_ab` | `MetricBallsAndSharpness.lean:3436` `obstruction3_generalized_cde_sharpness_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 3.1(i) ($b \equiv 1 \bmod 4$) | `MainResults.lean:116` `main_cycle_b_mod4_eq1_rot_diff_prime_3_mod4` | `QuadraticReciprocityMorphic.lean:1575` `cycle_b_mod4_eq1_rot_diff_has_prime_3_mod4` | **`{propext, Quot.sound}`** |
| Theorem 3.1(ii) ($5x+1$ Suite) | `MainResults.lean:124` `main_cycle_5x1_rot_diff_character_suite` | `QuadraticReciprocityMorphic.lean:1596` `cycle_5x1_rot_diff_character_suite` | **`{propext, Quot.sound}`** |
| Theorem 3.2 ($3x+d$ Rot-Diff) | `MainResults.lean:135` `main_cycle_3xd_rot_diff_prime_5_7_mod8` | `QuadraticReciprocityMorphic.lean:1627` `cycle_b_mod8_eq3_d_rot_diff_has_prime_5_7_mod8` | **`{propext, Quot.sound}`** |
| Corollary 3.4(i) ($b \equiv 1 \bmod 4$ Chr.) | `MainResults.lean:146` `main_christoffel_no_cycle_b_mod4_eq1` | `QuadraticReciprocityMorphic.lean:2190` `christoffel_no_cycle_b_mod4_eq1` | **`{propext, Quot.sound}`** |
| Corollary 3.4(ii) ($7x+1$ Chr.) | `MainResults.lean:152` `main_christoffel_only_trivial_7x1` | `QuadraticReciprocityMorphic.lean:2222` `christoffel_only_trivial_7x1` | **`{propext, Quot.sound}`** |
| Theorem 3.5(i) (Law 1 Master $5x+1$) | `MainResults.lean:158` `main_morphic_5x1_no_cycle_of_sq_add_sq` | `QuadraticReciprocityMorphic.lean:2244` `morphic_5x1_no_cycle_of_sq_add_sq` | **`{propext, Quot.sound}`** |
| Theorem 3.5(ii) (Law 1 $5x+1$ $\alpha_k$) | `MainResults.lean:167` `main_exclusion_5x1_family_alpha` | `QuadraticReciprocityMorphic.lean:2298` `exclusion_5x1_family_alpha` | **`{propext, Quot.sound}`** |
| Theorem 3.5(iii) (Law 1 $5x+1$ $\beta_k$) | `MainResults.lean:173` `main_exclusion_5x1_family_beta` | `QuadraticReciprocityMorphic.lean:2342` `exclusion_5x1_family_beta` | **`{propext, Quot.sound}`** |
| Theorem 3.8(ii) ($7x+1$ Mersenne) | `MainResults.lean:179` `main_exclusion_7x1_mersenne_smooth` | `QuadraticReciprocityMorphic.lean:2363` `exclusion_7x1_mersenne_smooth` | **`{propext, Quot.sound}`** |
| Theorem 3.8(iii) ($7x+1$ $110^k/0$) | `MainResults.lean:185` `main_exclusion_7x1_family_110k` | `QuadraticReciprocityMorphic.lean:2427` `exclusion_7x1_family_110k` | **`{propext, Quot.sound}`** |
| Theorem 3.8(iv) ($3x+d$ Smooth) | `MainResults.lean:191` `main_exclusion_3xd_smooth_family` | `QuadraticReciprocityMorphic.lean:2466` `exclusion_3xd_smooth_family` | **`{propext, Quot.sound}`** |
| Theorem 3.6(i)(a) (Law 2 $5x+1$) | `MainResults.lean:199` `main_exclusion_5x1_law2_sub2sq` | `QuadraticReciprocityMorphic.lean:2584` `exclusion_5x1_law2_sub2sq` | **`{propext, Quot.sound}`** |
| Theorem 3.6(i)(b) (Law 2 $3x+d$) | `MainResults.lean:206` `main_exclusion_3xd_law2_sub2sq` | `QuadraticReciprocityMorphic.lean:2625` `exclusion_3xd_law2_sub2sq` | **`{propext, Quot.sound}`** |
| Theorem 3.6(ii) (Law 3 Master $3x+d$) | `MainResults.lean:215` `main_morphic_3xd_no_cycle_of_a2_plus_2b2` | `QuadraticReciprocityMorphic.lean:2683` `morphic_3xd_no_cycle_of_a2_plus_2b2` | **`{propext, Quot.sound}`** |
| Theorem 3.6(ii) (Law 3a $3x+d$) | `MainResults.lean:226` `main_exclusion_3xd_law3a_plus2sq` | `QuadraticReciprocityMorphic.lean:2752` `exclusion_3xd_law3a_plus2sq` | **`{propext, Quot.sound}`** |
| Theorem 3.6(ii) (Law 3b $3x+d$) | `MainResults.lean:234` `main_exclusion_3xd_law3b_plus2sq` | `QuadraticReciprocityMorphic.lean:2798` `exclusion_3xd_law3b_plus2sq` | **`{propext, Quot.sound}`** |
| Theorem 3.6(iii) (Law 4 $5x+1$) | `MainResults.lean:242` `main_exclusion_5x1_law4_sub5sq` | `QuadraticReciprocityMorphic.lean:2863` `exclusion_5x1_law4_sub5sq` | **`{propext, Quot.sound}`** |
| Theorem 3.6(iv) (Law 5 $5x+1$) | `MainResults.lean:249` `main_exclusion_5x1_law5_sub10sq` | `QuadraticReciprocityMorphic.lean:2950` `exclusion_5x1_law5_sub10sq` | **`{propext, Quot.sound}`** |
| Theorem 5.2(i) ($\FCsharp$ Lower Bound) | `MainResults.lean:258` `main_familyCSharpGen_card_lower_bound` | `FullEntropyAndCeiling.lean:3014` `familyCSharpGen_card_lower_bound` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 5.2(ii) ($\FCsharp$ Poly Excl.) | `MainResults.lean:265` `main_familyCSharpGen_irrationality_ab` | `FullEntropyAndCeiling.lean:3562` `theorem_familyCSharpGen_irrationality_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 5.2(ii) ($\FCsharp$ Subexp Excl.) | `MainResults.lean:275` `main_familyCSharpGen_subexp_ab` | `FullEntropyAndCeiling.lean:3595` `theorem_familyCSharpGen_subexp_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 5.3(i) (Obstruction 4 Ceiling) | `MainResults.lean:285` `main_cde_cube_root_ceiling_ab` | `FullEntropyAndCeiling.lean:4386` `cde_cube_root_ceiling_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 5.3(ii) (Two-Sided Closure) | `MainResults.lean:293` `main_familyCSharpGen_two_sided_ceiling_ab` | `FullEntropyAndCeiling.lean:4494` `familyCSharpGen_two_sided_ceiling_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 6.1(ii) (T5 Subexp) | `MainResults.lean:305` `main_theorem_T5_subexp_ab` | `SubexpDowngradeAndSteinerG1.lean:120` `theorem_T5_subexp_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 6.1(iii) (T6 Subexp) | `MainResults.lean:314` `main_theorem_T6_subexp_ab` | `SubexpDowngradeAndSteinerG1.lean:173` `theorem_T6_subexp_ab` | `{propext, Classical.choice, Quot.sound}` |
| Proposition 6.3 (Obstruction 5A $\FA$) | `MainResults.lean:322` `main_theorem_familyA_subexp_breakdown_ab` | `SubexpDowngradeAndSteinerG1.lean:227` `theorem_familyA_subexp_breakdown_ab` | **`{propext, Quot.sound}`** |
| Theorem 6.4 (Steiner-Asymmetric Master) | `MainResults.lean:333` `main_theorem_G1_asymmetric_master_ab` | `SubexpDowngradeAndSteinerG1.lean:659` `theorem_G1_asymmetric_master_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 6.5 (Obstruction 5B Neg. Ctrl) | `MainResults.lean:342` `main_theorem_G1_asymmetric_negative_control_ab` | `SubexpDowngradeAndSteinerG1.lean:799` `theorem_G1_asymmetric_negative_control_ab` | `{propext, Classical.choice, Quot.sound}` |
| Table 1 (Known-Cycle Calibration Suite, 13 Orbits) | `MainResults.lean:353` `main_known_cycles_calibration_suite` | `KnownCyclesCalibration.lean:584` `known_cycles_calibration_suite` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 4.4(iii) (Rhin `(14,458)` T5 Non-Prim. Witness) | `MainResults.lean:395` `main_theorem_T5_nonprimitive_hsub_witness` | `MetricBallsAndSharpness.lean:855` `theorem_T5_nonprimitive_hsub_witness` | **`{propext, Quot.sound}`** |
| Theorem 4.4(iii) (Rhin `(14,458)` T6 Non-Prim. Witness) | `MainResults.lean:402` `main_theorem_T6_nonprimitive_hsub_witness` | `MetricBallsAndSharpness.lean:1105` `theorem_T6_nonprimitive_hsub_witness` | **`{propext, Quot.sound}`** |
| Theorem 6.1(ii) (T5 Subexp Non-Primitive) | `MainResults.lean:408` `main_theorem_T5_subexp_nonprimitive_ab` | `SubexpDowngradeAndSteinerG1.lean:878` `theorem_T5_subexp_nonprimitive_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 6.1(iii) (T6 Subexp Non-Primitive) | `MainResults.lean:417` `main_theorem_T6_subexp_nonprimitive_ab` | `SubexpDowngradeAndSteinerG1.lean:898` `theorem_T6_subexp_nonprimitive_ab` | `{propext, Classical.choice, Quot.sound}` |
| Theorem 6.1(iv) (Laurent `(2,5)` `C=30` T5 Witness) | `MainResults.lean:425` `main_theorem_T5_subexp_nonprimitive_witness_2_5` | `SubexpDowngradeAndSteinerG1.lean:952` `theorem_T5_subexp_nonprimitive_witness_2_5` | **`{propext, Quot.sound}`** |
| Theorem 6.1(iv) (Laurent `(2,5)` `C=30` T6 Witness) | `MainResults.lean:432` `main_theorem_T6_subexp_nonprimitive_witness_2_5` | `SubexpDowngradeAndSteinerG1.lean:1002` `theorem_T6_subexp_nonprimitive_witness_2_5` | **`{propext, Quot.sound}`** |
