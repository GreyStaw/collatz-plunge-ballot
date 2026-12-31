# Theorem-to-Lean Traceability Map (`THEOREM_MAP.md`)

> **Scope**: Complete one-to-one traceability between every formal definition, lemma, proposition, theorem, and obstruction in `main.tex` (sanitized AMS publication numbering) and the underlying Pure-`Init` Lean `v4.14.0` repository `E:\CollatzResearch\lean\CollatzResearch\` (`12` paper modules `#104–#113, #117, #119`, `Stages 19–27`), `lean/MainResults.lean` (`#49–#81, #90–#91`), `#print axioms`, and `theory/core/39_CLAIMS_LEDGER.md` (`C99`–`C137`, `C146`–`C151`).
> **Honesty Boundary**: The Collatz conjecture, Half I, and Half II remain unproven; this table records verified partial exclusions, counting-density bounds, and machine-checked obstructions.

---

## 1. Publication-to-Repository Numbering Crosswalk

To keep `main.tex` completely self-contained and free of jumping internal repository numbers, all internal tags were renamed to sequential mathematical labels in the manuscript. The table below preserves 100% bidirectional traceability:

| Publication Label (`main.tex`) | LaTeX Label | Internal Repository Tag / Stage | Authoritative Repository Location |
| :--- | :--- | :--- | :--- |
| **Theorem 3.1** (Christoffel/Steiner extremality) | `thm:R5` | `R5` (`Stage 19`, Module `#104`) | `Stage19ChristoffelExtremal.lean:1854` (`MainResults #49`) |
| **Obstruction 1** (Theorem 3.4) | `thm:nogo30` | `No-Go #30` (Pirillo boundary, `Stage 20`, Module `#106`) | `Stage20KnightReversal.lean:940` (`MainResults #59`) |
| **Obstruction 2(1)–(3)** (Theorem 4.4) | `thm:nogo-local` | `No-Go #28, #29, #31` (`Stages 19–20`, Modules `#105, #107`) | `Stage19Half2Results.lean:5222,5469`; `Stage20Half2Results.lean:2557` (`MainResults #55, #56, #60`) |
| **Obstruction 3** (Theorem 6.5) | `thm:nogo38` | `No-Go #38` (Metric-ball sharpness, `Stage 24`, Module `#113`) | `Stage24HammingBallAndSharpness.lean:2029` (`MainResults #81`) |
| **Obstruction 4** (Theorem 7.1) | `thm:nogo32` | `No-Go #32` (`CDE` ceiling, `Stage 21` + `Stage 27` Part IV, Modules `#109, #119`) | `Stage21HighEntropyFamilies.lean:11155` (`MainResults #72`); `Stage27SharpEntropyAndLMN.lean:5333,5512` |
| **Theorem G1** (Theorems 8.2 & 8.3) | `thm:G1v2`, `thm:G1-asym` | `G1 v2` (`Stage 23`, Module `#110`) + Steiner-asymmetric `G1` (`Stage 27` Part V, Module `#119`) | `Stage23GenericDensity.lean:886,1080,1178,1204` (`MainResults #73–#74`); `Stage27SharpEntropyAndLMN.lean:5931,5961,5984,6007` |
| **Obstruction 5** (Theorem 8.5) | `thm:nogo36` | `No-Go #36` (Low-valley closure, `Stage 23`, Module `#111`) | `Stage23GenericNoGo.lean:2008` (`MainResults #76`) |
| **Obstruction 6** (Theorem 8.6) | `thm:nogo34` | `No-Go #34` (Rank-1 & cyclotomic, `Stage 23`, Module `#111`) | `Stage23GenericNoGo.lean:1240` (`MainResults #75`) |
| **Remark 8.7** (Rational-gluing & experimental barriers) | `rem:freeze` | `No-Go #4`, `No-Go #33/#35/#37`, Archival `No-Go #40`, `51D_HALF2_GENERIC_FREEZE.md`, `GenericPool` | `MeasureZeroRationalBarrier.lean:283` (`MainResults #12`), `theory/half2_stages22_26/51D_HALF2_GENERIC_FREEZE.md` |
| **Section 9 / Table 3** (Exact-arithmetic subexponential audit) | `tab:subexp` | `54B_SUBEXP_MEASURE_AUDIT.md`, `Mode 1B` audit, `adv15` ($q_{21} \approx 6.59\times 10^9$) | `lab/half2_stages22_26/stage26_subexp_audit.py`, `theory/half2_stages22_26/54B_SUBEXP_MEASURE_AUDIT.md` |
| **Section 1.2 / §11** (Complementary morphic/peeling slices) | — | `Mode 1A` (`Stages 24–25`, Modules `#114–#116`, `MainResults #82–#89`) | `paper/HALF2_LEAN_MANUSCRIPT.md §12` |

---

## 2. Paper Section-by-Section Traceability Matrix

All `35` headlines in `MainResults.lean` (`#49–#81, #90–#91`) satisfy `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` Mathlib).

| Paper Item (`main.tex`) | LaTeX Label | Lean Module & Exact Line | Lean Declaration (`CollatzResearch.*`) | `MainResults` ID & Line | Ledger ID | Tier | Novelty | Effect on $R$ |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: | :---: | :--- |
| §2 Trajectory defs | — | `Core.lean:8,56,62,84` | `iterT`, `oddCount`, `correctionTerm`, `trajectory_identity` | `#1` (`:33`) | `C01` | T1 | `(d)` | Foundation |
| §2 Rhin measure | `eq:rhin-intro` | `Half1Reduction.lean:415` | `Log23IrrationalityMeasure` | — | `C14` | T2 def | `(d)` | Explicit T2 param |
| §2 Def. 2.1 | `def:wordC` | `Stage19ChristoffelExtremal.lean:77,114,118` | `wordC`, `wordCMin`, `wordCMax` | — | `C100` | T1 | `(d)` | Foundation |
| §2 Eqs. (2.1)--(2.3) | `eq:wordC-swap` | `Stage19ChristoffelExtremal.lean:271,289` | `wordC_swap`, `wordC_wrap_swap` | — | `C100` | T1 | `(d)` | Swap engine |
| §2 Def. 2.2 | `def:christoffel` | `Stage19ChristoffelExtremal.lean:96,105,152` | `dStar`, `dChrLo`, `IsInChristoffelOrbit` | — | `C100` | T1 | `(d)` | Christoffel locus |
| §2 Def. 2.3 | `def:metrics` | `Stage19Half2Results.lean:639,655`; `Stage24HammingBallAndSharpness.lean:129` | `deltaCyc`, `InSwapNeighborhood`, `InHammingBall` | — | `C107`, `C134` | T1 | `(d)` | $L^1$/$L^0$ metrics |
| §2 Def. 2.4 | `def:cde-prims` | `Stage21ComplexityDeficit.lean:361,469,483,634,752` | `cycComplexity`, `deficitMinus`, `deficitPlus`, `deficitPlus_eq_deficitMinus`, `deficit_dStar_eq_one` | — | `C116b` | T1 | `(d)` | Complexity & deficit |
| §2 Eq. (2.4) | `eq:tier1-farey` | `Stage21ComplexityDeficit.lean:805` | `tier1_denom_lower_623217985` | — | `C116b` | T1 | `(d)` | Tier-1 Farey floor |
| §2 Prop. 2.5 | `prop:ge2r` | `Stage19Half2Results.lean:1444` | `prop2_1_universal_ge_2r_exclusion` | `#52` (`:993`) | `C107` | T1 | `(d)` | Excludes $N \ge 2r$ |
| §3 Thm. 3.1 (Extremality) | `thm:R5` | `Stage19ChristoffelExtremal.lean:1854` | `christoffel_Cmin_max_unique` | `#49` (`:929`) | `C99` | T1 | `(a)` | Extremal structure |
| §3 Thm. 3.2 | `thm:single-swap` | `Stage20KnightReversal.lean:321` | `single_swap_rotation_obstruction` | `#57` (`:1101`) | `C110` | T1 | `(a)` | Single-swap exclusion |
| §3 Thm. 3.3 (Knight) | `thm:knight-uncond` | `Stage20KnightReversal.lean:660` | `knight_no_nontrivial_high_cycle_unconditional` | `#58` (`:1119`) | `C111` | T1 | `(a)` | Excludes $k=0$ (supersedes `#50`–`#51`) |
| §3 (Earlier Knight, superseded) | — | `Stage19ChristoffelExtremal.lean:4301,4352` | `knight_unconditional_below`, `knight_no_nontrivial_high_cycle` | `#50` (`:956`), `#51` (`:976`) | `C101`–`C102` | T1/T2 | `(a)` | Retained; superseded by `#58` |
| §3 Thm. 3.4 (**Obstruction 1**) | `thm:nogo30` | `Stage20KnightReversal.lean:940` | `pirillo_single_swap_iff_primitive_christoffel` | `#59` (`:1137`) | `C112` | T1 | `(c)` | Obstruction (Pirillo) |
| §4 Lem. 4.1 | `lem:local-swap` | `Stage19Half2Results.lean:1684,2043` | `lemma3_1_generalized_complexity`, `lemma3_2_swap_distortion` | — | `C107` | T1 | `(d)` | Swap engine |
| §4 Thm. 4.2(1) (`T3`) | `thm:T3` | `Stage19Half2Results.lean:4834,4797` | `theorem_T3_unconditional_below`, `theorem_T3_neighborhood_exclusion` | `#53` (`:1010`), `#54` (`:1032`) | `C103`–`C104` | T1/T2 | `(b)` | Shrinks $R$ ($0 \le k \le 10$) |
| §4 Thm. 4.2(2) (`T4`) | `thm:T4` | `Stage20Half2Results.lean:5721,5767` | `theorem_T4_unconditional_below`, `theorem_T4_growing_neighborhood_exclusion` | `#61` (`:1209`), `#62` (`:1230`) | `C114a`–`C114b` | T1/T2 | `(b)` | Shrinks $R$ ($\sim 1.26\sqrt{r}$) |
| §4 Thm. 4.4(1) (**Obstruction 2(1)**) | `thm:nogo-local` | `Stage19Half2Results.lean:5222` | `nogo28_modular_jacobi_obstruction` | `#55` (`:1051`) | `C105` | T1 | `(c)` | Obstruction (modular/Jacobi) |
| §4 Thm. 4.4(2) (**Obstruction 2(2)**) | `thm:nogo-local` | `Stage19Half2Results.lean:5469` | `nogo29_size_squeeze_rhin_breakdown` | `#56` (`:1078`) | `C106` | T1 | `(c)` | Obstruction (Size-Squeeze) |
| §4 Thm. 4.4(3) (**Obstruction 2(3)**) | `thm:nogo-local` | `Stage20Half2Results.lean:2557` | `nogo31_k1_sigma_nonvanishing_and_divisibility_obstruction` | `#60` (`:1157`) | `C113` | T1 | `(c)` | Obstruction ($k\ge 1$ $\Sigma_c$) |
| §5 Lem. 5.1 (`Lemma P`) | `lem:P` | `Stage21ComplexityDeficit.lean:1171` | `lemma_P_pigeonhole` | — | `C116` | T1 | `(a)/(d)` | Mod-$2^L$ pigeonhole |
| §5 Lem. 5.2 (`Lemma C`) | `lem:C` | `Stage21ComplexityDeficit.lean:1352` | `lemma_C_deficit_bound` | — | `C116b` | T1 | `(d)` | Deficit upper bound |
| §5 Thm. 5.4 (`CDE`) | `thm:CDE` | `Stage21ComplexityDeficit.lean:1436,1492,1562,1766` | `theorem_CDE_param`, `theorem_CDE_unconditional_below`, `theorem_CDE_exclusion`, `theorem_CDE_nonprimitive` | `#63` (`:1255`), `#64` (`:1277`), `#65` (`:1298`) | `C117a`–`C117b` | T1/T2 | `(b)` | Shrinks $R$ (CDE hyperbola) |
| §5 Thm. 5.5 (`S4`) | `thm:S4` | `Stage21ComplexityDeficit.lean:2560` | `deficitMinus_sq_le_two_deltaCyc` | — | `C116b` | T1 | `(d)` | Quadratic deficit bridge |
| §5 Thm. 5.6(1) ($\mathcal{F}_A(P_7)$) | `thm:FA` | `Stage21HighEntropyFamilies.lean:4466,4588` | `theorem_familyA_P7_unconditional_below`, `theorem_familyA_P7_exclusion` | `#66` (`:1326`), `#67` (`:1350`) | `C119a`–`C119b` | T1/T2 | `(b)` | Shrinks $R$ ($k = \Theta(r)$, primitive) |
| §5 Thm. 5.6(2) ($\mathcal{F}_A(Y_{16})$) | `thm:FA` | `Stage21HighEntropyFamilies.lean:5674,5817,5837` | `theorem_familyA_Y16_unconditional_below`, `theorem_familyA_Y16_exclusion`, `familyA_Y16_card_ge` | `#68` (`:1375`), `#69` (`:1399`) | `C119a`–`C119b`, `C121` | T1/T2 | `(b)` | Shrinks $R$ ($h = 1/16$, $2^{r/32}$, primitive) |
| §5 Thm. 5.7 ($\mathcal{F}_B / \mathcal{F}_B^{\mathrm{tri}}$) | `thm:FB` | `Stage21HighEntropyFamilies.lean:8288,8364,8926`; `Stage27SharpEntropyAndLMN.lean:461,732` | `theorem_familyB_tri_exclusion`, `triangleFamily_isPrimitiveWord`, `theorem_familyB_tri_all_nontrivial_exclusion` | `#70` (`:1423`), `#71` (`:1451`) + Mod. `#119` | `C120a`–`C120b` | T1/T2 | `(b)` | Shrinks $R$ ($k \ge r^{3/2}/50$, **all nontrivial cycles**) |
| §5 Rem. 5.8 (Non-primitive scope) | `rem:FA-FB-scope` | `Stage21ComplexityDeficit.lean:1766` | `theorem_CDE_nonprimitive` | `#65` (`:1298`) | `C117b` | T1/T2 | `(d)` | Reduction of non-primitive cycles to $(p, r')$ |
| §6 Thm. 6.1 (`T5`) | `thm:T5` | `Stage24SwapBallT5.lean:2074,2115` | `theorem_T5_unconditional_below`, `theorem_T5_r23_swap_exclusion` | `#77` (`:1733`), `#78` (`:1756`) | `C132`–`C133` | T1/T2 | `(b)` | Shrinks $R$ (natural $L^1$ ball $r^{2/3}$) |
| §6 Lem. 6.2 | `lem:hamming-engine` | `Stage24HammingBallAndSharpness.lean:180,237,271` | `deficitMinus_inHammingBall_le`, `cycComplexity_inHammingBall_le`, `hammingBall_minimal_period_reduction_scaled` | — | `C134` | T1 | `(d)` | $L^0$ Hamming engine |
| §6 Thm. 6.3 (`T6`) | `thm:T6` | `Stage24HammingBallAndSharpness.lean:276,289,826,843` | `M_T6_T1`, `M_T6_T2`, `theorem_T6_hamming_unconditional_below`, `theorem_T6_hamming_ball_exclusion` | `#79` (`:1778`), `#80` (`:1798`) | `C134`–`C135` | T1/T2 | `(b)` | Shrinks $R$ (natural $L^0$ ball $\sqrt{2r}$) |
| §6 Prop. 6.4 (Incomparability) | `prop:incomp` | `Stage24HammingBallAndSharpness.lean:2308,2345` | `inHammingBall_not_inSwapNeighborhood_family`, `inSwapNeighborhood_not_inHammingBall_family` | — (Mod. `#113`) | `C136` | T1 | `(c)/(d)` | Two-ball separation ($t \ge 4000$) |
| §6 Thm. 6.5 (**Obstruction 3**) | `thm:nogo38` | `Stage24HammingBallAndSharpness.lean:2029` | `nogo38_cde_metric_ball_exponent_sharpness` | `#81` (`:1820`) | `C136` | T1 | `(c)` | Obstruction (ball sharpness) |
| §7 Thm. 7.1 (**Obstruction 4**) | `thm:nogo32` | `Stage21HighEntropyFamilies.lean:11155`; `Stage27SharpEntropyAndLMN.lean:5333,5475,5481,5512` | `nogo32_cde_capability_ceiling_and_typical_obstruction`, `nogo32_small_deviation_corridor_bound`, `cdeReachableBool`, `cdeReachableBool_iff`, `nogo32_cde_cube_root_ceiling` | `#72` (`:1502`) + Mod. `#119` | `C122` | T1 | `(c)` | Obstruction (closed $2^{-\Theta(N^{1/3})}$ CDE ceiling) |
| §7 Lem. 7.2 (Corridor) | `lem:corridor` | `Stage26FullEntropyFamilyC.lean:797` | `corridor_words_card_ge_half` | — | `C146` | T1 | `(d)` | Pure-$\mathbb{N}/\mathbb{Z}$ martingale corridor |
| §7 Def. 7.3 & Thm. 7.4 ($\mathcal{F}_C$) | `def:FC`, `thm:FC` | `Stage26FullEntropyFamilyC.lean:992,1613,1939,1975` | `InFamilyC`, `familyC_card_lower_bound`, `theorem_familyC_unconditional_below`, `theorem_familyC_full_critical_entropy_exclusion` | `#90` (`:2217`), `#91` (`:2243`) | `C146`–`C148` | T1/T2 | `(b)` | Shrinks $R$ (achieves full entropy, $o(1)$ density) |
| §7 Def. 7.5 & Thm. 7.6 ($\mathcal{F}_C^{\mathrm{sharp}}$) | `def:FC-sharp`, `thm:FC-sharp` | `Stage27SharpEntropyAndLMN.lean:1015,1059,1287,3147,3853,3886` | `InFamilyCSharp`, `familyCSharp_deficitMinus_le`, `familyCSharp_cycComplexity_lt`, `familyCSharp_card_lower_bound`, `theorem_familyCSharp_unconditional_below`, `theorem_familyCSharp_full_critical_entropy_exclusion` | Mod. `#119` | — | T1/T2 | `(b)` | Shrinks $R$ ($2^{-28 N^{1/3}}$, **zero $O(\log N)$ gap**, $o(1)$ density) |
| §8 Lem. 8.1 | `lem:peeling` | `Stage23GenericDensity.lean:411,449,460,477` | `wordC_inj_fixed_weight`, `wordC_non_fixed_weight_L5_collision`, `wordC_add_pow2_le_pow3`, `D_coprime_two_and_three` | — | `C128` | T1 | `(d)` | Collision engine |
| §8 Thm. 8.2 (**Theorem G1**) | `thm:G1v2` | `Stage23GenericDensity.lean:886,1080,1178,1204` | `G1_v2_conditional_density`, `G1_v2_unconditional_17_to_681`, `G1_v2_rhin_all_N_ge_17`, `G1_v2_tminus_control_density` | `#73` (`:1554`), `#74` (`:1580`) | `C126`–`C128` | T1/T2 | `(b)/(c)` | Non-pointwise density $1 - o(1)$ ($2^{0.475N}$) |
| §8 Thm. 8.3 (**Steiner-Asym. G1**) | `thm:G1-asym` | `Stage27SharpEntropyAndLMN.lean:5931,5941,5961,5984,6007` | `theorem_G1_asymmetric_master`, `theorem_G1_asymmetric_offband`, `theorem_G1_asymmetric_rhin`, `theorem_G1_asymmetric_subexp`, `theorem_G1_asymmetric_tminus_control` | Mod. `#119` | — | T1/T2/LMN | `(b)/(c)` | Non-pointwise density ($2^{0.2953N}$, $\forall N\ge 2$, $3n-1$ control) |
| §8 Thm. 8.5 (**Obstruction 5**) | `thm:nogo36` | `Stage23GenericNoGo.lean:2008` | `nogo36_low_valley_closure_of_nogo32` | `#76` (`:1678`) | `C130` | T1 | `(c)` | Obstruction (low-valley closure) |
| §8 Thm. 8.6 (**Obstruction 6**) | `thm:nogo34` | `Stage23GenericNoGo.lean:1240` | `nogo34_multirot_nonlinear_and_cyclotomic_obstruction` | `#75` (`:1608`) | `C129` | T1 | `(c)` | Obstruction (rank-1 / cyclotomic) |
| §8 Rem. 8.7 (Rational-gluing barrier) | `rem:freeze` | `MeasureZeroRationalBarrier.lean:283` | `uniform_rational_glued_barrier_nogo4` | `#12` (`:252`) | `C28` | T1 | `(c)` | Obstruction (glued rational barrier) |
| §9 Table 3 & Thm. 9.1 (Subexp Downgrades) | `tab:subexp`, `thm:subexp-lean` | `Stage27SharpEntropyAndLMN.lean:3923,3946,3991,4060,4148,4299,4420,4788,4815` + `stage26_subexp_audit.py` | `Log23SubexpMeasure`, `theorem_CDE_subexp`, `theorem_G1_subexp_all_N_ge_17`, `theorem_T3_subexp`, `theorem_familyA_P7_subexp`, `H_T6_subexp_le_H_T6`, `H_T6_subexp_nonprimitive_scaling`, `theorem_T6_subexp`, `theorem_familyA_Y16_subexp_breakdown` | Mod. `#119` | `C149` | T1/LMN + Audit | `(b)/(c)` | Formal LMN/Laurent downgrade suite (all-nontrivial `T6`) & separation |

---

## 3. Complete Checklist of the 35 `MainResults` Headlines (`#49–#81, #90–#91`)

Every declaration below appears in `E:\CollatzResearch\lean\MainResults.lean` with a live `#print axioms` verification line at `:2303–:2345` confirming axiom dependencies strictly inside `[propext, Classical.choice, Quot.sound]`:

- **`#49`** (`:929`): `main_christoffel_Cmin_max_unique`
- **`#50`** (`:956`): `main_knight_unconditional_below` *(superseded by `#58`, preserved intact)*
- **`#51`** (`:976`): `main_knight_no_nontrivial_high_cycle` *(superseded by `#58`, preserved intact)*
- **`#52`** (`:993`): `main_prop2_1_universal_ge_2r_exclusion`
- **`#53`** (`:1010`): `main_theorem_T3_unconditional_below`
- **`#54`** (`:1032`): `main_theorem_T3_neighborhood_exclusion`
- **`#55`** (`:1051`): `main_nogo28_modular_jacobi_obstruction`
- **`#56`** (`:1078`): `main_nogo29_size_squeeze_rhin_breakdown`
- **`#57`** (`:1101`): `main_single_swap_rotation_obstruction`
- **`#58`** (`:1119`): `main_knight_no_nontrivial_high_cycle_unconditional`
- **`#59`** (`:1137`): `main_pirillo_single_swap_iff_primitive_christoffel`
- **`#60`** (`:1157`): `main_nogo31_k1_sigma_nonvanishing_and_divisibility_obstruction`
- **`#61`** (`:1209`): `main_theorem_T4_unconditional_below`
- **`#62`** (`:1230`): `main_theorem_T4_growing_neighborhood_exclusion`
- **`#63`** (`:1255`): `main_theorem_CDE_unconditional_below`
- **`#64`** (`:1277`): `main_theorem_CDE_exclusion`
- **`#65`** (`:1298`): `main_theorem_CDE_nonprimitive`
- **`#66`** (`:1326`): `main_theorem_familyA_P7_unconditional_below`
- **`#67`** (`:1350`): `main_theorem_familyA_P7_exclusion`
- **`#68`** (`:1375`): `main_theorem_familyA_Y16_unconditional_below`
- **`#69`** (`:1399`): `main_theorem_familyA_Y16_exclusion`
- **`#70`** (`:1423`): `main_theorem_familyB_cde_unconditional_below`
- **`#71`** (`:1451`): `main_theorem_familyB_cde_exclusion`
- **`#72`** (`:1502`): `main_nogo32_cde_capability_ceiling_and_typical_obstruction`
- **`#73`** (`:1554`): `main_G1_v2_conditional_and_bounded_density`
- **`#74`** (`:1580`): `main_G1_v2_rhin_all_N_ge_17`
- **`#75`** (`:1608`): `main_nogo34_multirot_and_cyclotomic_obstruction`
- **`#76`** (`:1678`): `main_nogo36_low_valley_closure_of_nogo32`
- **`#77`** (`:1733`): `main_theorem_T5_unconditional_below`
- **`#78`** (`:1756`): `main_theorem_T5_r23_swap_exclusion`
- **`#79`** (`:1778`): `main_theorem_T6_hamming_unconditional_below`
- **`#80`** (`:1798`): `main_theorem_T6_hamming_ball_exclusion`
- **`#81`** (`:1820`): `main_nogo38_cde_metric_ball_exponent_sharpness`
- **`#90`** (`:2217`): `main_theorem_familyC_unconditional_below`
- **`#91`** (`:2243`): `main_theorem_familyC_full_critical_entropy_exclusion`

*(Complementary Mode-1A constructive morphic/peeling headlines `#82–#89` in Modules `#114–#116` are explicitly out of scope for this paper and documented separately in `paper/HALF2_LEAN_MANUSCRIPT.md §12`.)*

---

## 4. Complete Checklist of Module `#119` Public Theorems (`Stage27SharpEntropyAndLMN.lean`)

All `25` public theorems in `E:\CollatzResearch\lean\CollatzResearch\Stage27SharpEntropyAndLMN.lean` compile in pure-`Init` Lean `v4.14.0` (`lake build CollatzResearch.Stage27SharpEntropyAndLMN`, exit `0`), satisfy `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, and replay cleanly from `mkEmptyEnvironment` in `kernel_replay_check.py`:

- `triangleFamily_isPrimitiveWord` (`:461`) — automatic primitivity of $\mathcal{F}_B^{\mathrm{tri}}$ (Thm. 5.7)
- `theorem_familyB_tri_all_nontrivial_exclusion` (`:732`) — all-nontrivial cycle exclusion for $\mathcal{F}_B^{\mathrm{tri}}$ (Thm. 5.7)
- `inFamilyCSharpBool_iff` (`:1046`) — decidable Bool mirror of $\mathcal{F}_C^{\mathrm{sharp}}$ (Def. 7.5)
- `familyCSharp_deficitMinus_le` (`:1059`) — $\Delta^-(W) \le 8K + 16$ via convex-combination identity (Thm. 7.6)
- `familyCSharp_cycComplexity_lt` (`:1287`) — $p_W(17K) < N$ (Thm. 7.6)
- `familyCSharp_card_lower_bound` (`:3147`) — exact $\binom{N}{r} \le |\mathcal{F}_C^{\mathrm{sharp}}(N,r)| \cdot 2^{28\lfloor N^{1/3}\rfloor}$ with zero $O(\log N)$ gap (Thm. 7.6)
- `theorem_familyCSharp_unconditional_below` (`:3853`) — Tier 1 unconditional exclusion (Thm. 7.6(1))
- `theorem_familyCSharp_full_critical_entropy_exclusion` (`:3886`) — Tier 2 global sharp exclusion & cardinality (Thm. 7.6(2))
- `pow2_pred_le_subexp_denom` (`:3928`) — denominator bridge under `Log23SubexpMeasure C` (§9)
- `theorem_CDE_subexp` (`:3946`) — Theorem CDE under `Log23SubexpMeasure C` (Thm. 9.1(1))
- `theorem_G1_subexp_all_N_ge_17` (`:3991`) — seamless symmetric Theorem G1 for all $N \ge 17$, $C \le 36$ (Thm. 9.1(2a))
- `theorem_T3_subexp` (`:4060`) — seamless Theorem T3 for all $0 \le k \le 10$, $C \le 36$ (Thm. 9.1(2b))
- `theorem_familyA_P7_subexp` (`:4148`) — seamless $\mathcal{F}_A(P_7)$ for all $r \ge 243$, $C \le 36$ (Thm. 9.1(2c))
- `H_T6_subexp_le_H_T6` (`:4299`) — dominance $H_{\textsf{T6}}^{\mathrm{sub}}(C, r) \le H_{\textsf{T6}}(r)$ for all $C \ge 1, r \ge 1$ (Thm. 9.1(2d))
- `H_T6_subexp_nonprimitive_scaling` (`:4420`) — non-primitive scaling $H_{\textsf{T6}}^{\mathrm{sub}}(C, q r') \le q H_{\textsf{T6}}^{\mathrm{sub}}(C, r')$ for all $1 \le C \le 36$ (Thm. 9.1(2d))
- `theorem_T6_subexp` (`:4788`) — seamless Theorem T6 $\sqrt{2r}$ Hamming ball excluding **all nontrivial cycles** (primitive & non-primitive) under `H_T6_subexp C r`, $C \le 36$ (Thm. 9.1(2d))
- `theorem_familyA_Y16_subexp_breakdown` (`:4815`) — unconditional Tier 1 separation proving $\mathcal{F}_A(Y_{16})$ complexity envelope exceeds $N$ for all $C \ge 1$ ($\mathrm{bitLen}\,N \ge 38$) and all $N \ge 2$ ($C \ge 18$) (Thm. 9.1(3))
- `nogo32_small_deviation_corridor_bound` (`:5333`) — pure-integer small-deviation upper bound $12^{\lfloor N/(9\Delta^2)\rfloor} |\{\Delta^- \le \Delta\}| \le 11^{\lfloor N/(9\Delta^2)\rfloor}(N+1)\binom{N}{r}$ (Thm. 7.1(5))
- `cdeReachableBool_iff` (`:5481`) — exact equivalence of decidable `cdeReachableBool N W` with unbounded $\exists L \ge 1,\; 3^{\Delta^-(W)} < 2^L \land p_W(L) < N$ (Thm. 7.1(5))
- `nogo32_cde_cube_root_ceiling` (`:5512`) — closed pure-$\mathbb{N}$ $2^{-\Theta(N^{1/3})}$ CDE capability ceiling $2^{\lfloor \mathrm{natCbrt}(N)/81\rfloor} |\mathcal{R}_{\textsf{CDE}}| \le (\binom{N}{2}+1)(N+1)\binom{N}{r}$ (Thm. 7.1(5))
- `theorem_G1_asymmetric_master` (`:5931`) — unconditional Steiner-asymmetric master bound $D |\mathcal{H}_{N,r}| \le (D + 16\cdot 3^r) 2^{4\lfloor(N-r)/5\rfloor}$ for all $N \ge 2$ (Thm. 8.3(1))
- `theorem_G1_asymmetric_offband` (`:5941`) — off-band Tier 1 corollary $|\mathcal{H}_{N,r}| \le 17\cdot 2^{4\lfloor(N-r)/5\rfloor}$ for $2\cdot 3^r \le 2^N$ (Thm. 8.3(1))
- `theorem_G1_asymmetric_rhin` (`:5961`) — Rhin Tier 2 corollary $|\mathcal{H}_{N,r}| \le (1 + 7328 N^{14}) 2^{4\lfloor(N-r)/5\rfloor}$ ($\approx 2^{0.2953N}$) for all $N \ge 2$ (Thm. 8.3(2))
- `theorem_G1_asymmetric_subexp` (`:5984`) — subexponential LMN/Laurent Tier 2 corollary for ALL $C \ge 1$ and ALL $N \ge 2$ (Thm. 8.3(2))
- `theorem_G1_asymmetric_tminus_control` (`:6007`) — exact $3n - 1$ control bound with $D^- = 3^r - 2^N$ (Thm. 8.3(3))
