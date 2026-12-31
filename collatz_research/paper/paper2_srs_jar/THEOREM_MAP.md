# Theorem Traceability Map & Provenance Crosswalk (`THEOREM_MAP.md`)

1-to-1 alignment between every formal theorem, proposition, lemma, and corollary in [`main.tex`](main.tex), its pure-`Init` Lean `v4.14.0` declaration (`15` SRS modules: `#84–#97` and `#118` under `lean/CollatzResearch/`, plus `SymmetryObstruction.lean` for modular symmetry), its `#print axioms` footprint, its Claims Ledger entry (`C41`–`C71` in `theory/core/39_CLAIMS_LEDGER.md`), and its legacy repository IDs.

> **Pure-`Init` Hygiene Invariant**: Every Lean declaration listed below compiles under `leanprover/lean4:v4.14.0` with **zero Mathlib**, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom axioms** (`#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).
> **Notation**: `STD` denotes `{propext, Classical.choice, Quot.sound}`; `CON` denotes constructive `{propext, Quot.sound}` (or `{propext}` only).

---

## 0. Paper `Barrier 1–5` ↔ Legacy Repository Provenance Crosswalk

To keep `main.tex` self-contained and free of internal working-log identifiers, paper terminology maps cleanly to the repository's historical stage reports and Claims Ledger as follows:

| Paper Identifier (`main.tex`) | Legacy Repository IDs | Repository Stage / Ledger | Epistemic Tag |
| :--- | :--- | :--- | :--- |
| `Barrier 1a` (Arctic linear ceiling & labelled swaps) | `No-Go #7a`, `No-Go #8a` | Stages 12–13 / `C51`, `C58` | `[THEOREM / LEAN]` |
| `Barrier 1b` (Unary $\N$-rational periodicity) | `No-Go #7b` | YAH23 Thms. 3.8, 3.10 | `[THEOREM / LIT]` |
| `Barrier 1c` (Control symmetry & rational lifting) | `No-Go #7c`, `No-Go #8b–c` | Stages 12–13 / `C03`, `C47`, `C59` | `[THEOREM / LEAN]` |
| `Barrier 2` (2-Adic / $\mathbb{Z}_{(6)}$ realization equiv.) | `No-Go #9`, `O1.3` | Stage 14 / `C61` | `[THEOREM / LEAN]` |
| `Barrier 3` (Left-infinite & $B$-weak shift-inv. walls) | `No-Go #10`, `O2.2` + `O1.3` | Stage 14 / `C64`, `C65` | `[THEOREM / LEAN]` |
| `Barrier 4a–c` (Shadowing & boundary-restricted walls) | `No-Go #11a–c` | Stage 15 / `C67`, `C68` | `[THEOREM / LEAN]` |
| `Barrier 5a` (`494` exact DRAT `UNSAT` proofs) | `No-Go #7d`, `No-Go #8d` | Stages 12–13 / `C52`, `C60` | `[EXACT UNSAT / DRAT]` |
| `Barrier 5b` (Deep `B1–B3` bounded boxes `TIMEOUT`) | `No-Go #11d` (R4 deep) | Stage 15 / `C71` | `[COMPUTATIONAL / BOUNDED]` |
| *Internal soundness audit & repair* | `Gate 2 Repair A` | Stage 15 R1 / `C71` | Methodology |
| *Elementary modular mechanism* vs. *non-elementary* | Triviality Gate `(d)` vs. `(b)` | Stages 12–15 / `00_MANIFESTO` | Epistemic Gate |

---

## 1. Module Inventory (`15` SRS Modules: Repo `#84–#97` & `#118`)

Verbatim statistics from `python lab/core/repo_stats.py` and declaration-level Core vs. Exported Certificate LOC split from `python paper/paper2_srs_jar/srs_loc_breakdown.py`:

| Repo # | File (`lean/CollatzResearch/`) | Total LOC | Core LOC | Cert LOC | PubThm | PrivThm | TotThm | PubDef | Role |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| 84 | `SRSCore.lean` | 1,111 | 1,111 | 0 | 56 | 11 | 67 | 22 | `SN`, `RelSN`, `RelTopSN`, `srsRev`, DP soundness |
| 85 | `MatrixInterpretation.lean` | 2,626 | 2,626 | 0 | 10 | 155 | 165 | 98 | Natural, arctic (`AN`), semantic-labelling soundness |
| 86 | `CollatzSRS.lean` | 2,574 | 2,574 | 0 | 44 | 44 | 88 | 44 | `T_rules`, `sn_T_iff_collatz`, `TMinus_SRS`, `FiveNPlus1_SRS` |
| 87 | `Stage12Certificates.lean` | 8,186 | 4,088 | 4,098 | 247 | 179 | 426 | 371 | `22` YAH Lean certs, alt. encodings, `Barrier 1a/1c` |
| 88 | `Stage13NewCerts.lean` | 2,915 | 2,915 | 0 | 14 | 137 | 151 | 64 | `AZ` (`ℤ`-arctic), sparse `BlockTri*`, `finStates_complete` |
| 89 | `Stage13Visitation.lean` | 3,894 | 3,894 | 0 | 21 | 49 | 70 | 12 | `sn_label_diff_iff_vt`, `sn_labelledT_diff_iff_orbit_vt`, controls |
| 90 | `Stage13HumanProofs.lean` | 1,568 | 1,568 | 0 | 34 | 31 | 65 | 13 | `vt_of_rank_no_3mod4_scc`, `Barrier 1a/1c` labelled/rational |
| 91 | `Stage13Certificates.lean` | 3,189 | 1,199 | 1,990 | 147 | 49 | 196 | 194 | `TOdd8_no1_7`, `S\{3}`, `S\{8}`, `z086`, `9/9` `VT(X)` certs |
| 92 | `Stage14RationalCycles.lean` | 2,865 | 2,865 | 0 | 65 | 25 | 90 | 27 | `OddDenRat`, `Barrier 2` (`VT_Q2` equiv., `1/5`, `ℤ_(6)` dichotomy) |
| 93 | `Stage14LeftFiniteness.lean` | 2,126 | 2,126 | 0 | 44 | 65 | 109 | 25 | `LeftInfConfig`, `-1`/`1/5` derivations, `lmark` necessity |
| 94 | `Stage14LadderCerts.lean` | 2,354 | 188 | 2,166 | 60 | 38 | 98 | 98 | `TOdd8_no1_5_7`, upgraded `C6/C7_L0`, `3` elementary `S_sys` rungs |
| 95 | `Stage14Obstructions.lean` | 2,602 | 2,602 | 0 | 53 | 39 | 92 | 26 | `TInt` `3 mod 4` theorem, `Barrier 2/3` synthesis |
| 96 | `Stage15BoundaryTheory.lean` | 2,709 | 2,709 | 0 | 41 | 55 | 96 | 9 | Approximants, shadowing, growth/`◁`-payment/`λ>1`, `Barrier 4` |
| 97 | `Stage15BoundaryCerts.lean` | 2,908 | 2,750 | 158 | 39 | 121 | 160 | 50 | `B1`–`B3` soundness & concrete escape witnesses (`X`, `F`, `S\{3}`) |
| 118 | `Stage15YAHClosure.lean` | 1,705 | 249 | 1,456 | 95 | 18 | 113 | 132 | Final `8` `S\{r}` certs (`34/34` closure) + universal `∀ k` B1/B3 bounds |
| **Total** | **`15` SRS Modules** | **43,332** | **33,464** | **9,868** | **970** | **1,016** | **1,986** | **1,185** | **77.2% Core / 22.8% Cert; Pure `Init`; `0` forbidden tokens** |

---

## 2. Theorem-by-Theorem Mapping (`main.tex` ↔ Lean ↔ Axioms ↔ Claims Ledger)

### §2. Pure-`Init` SRS Framework, Equivalence & `34/34` Lean Kernel Certification

| Paper Label & Title | Lean File:Line | Lean Declaration (`CollatzResearch.*`) | Axioms | Ledger | Class / Gate |
| :--- | :--- | :--- | :---: | :---: | :--- |
| Thm. `\ref{thm:srs-soundness}` (Rule Removal, Reversal & DP Soundness) | `SRSCore.lean:370` | `relSN_rule_removal` | `STD` | `C41` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:srs-soundness}` (cont.) | `SRSCore.lean:496` | `sn_rev_iff` | `STD` | `C41` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:srs-soundness}` (cont.) | `SRSCore.lean:954` | `dp_sound` | `STD` | `C41` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:matrix-soundness}` (Natural, Arctic, Semantic, AZ, BlockTri) | `MatrixInterpretation.lean:701` | `natural_matrix_rel_sound` | `STD` | `C41` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:matrix-soundness}` (cont.) | `MatrixInterpretation.lean:1601` | `arctic_matrix_rel_sound` | `STD` | `C41` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:matrix-soundness}` (cont.) | `MatrixInterpretation.lean:2585` | `relSN_of_semantic_label` | `STD` | `C41` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:matrix-soundness}` (cont.) | `Stage13NewCerts.lean:708` | `arctic_int_rel_sound` | `STD` | `C53` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:matrix-soundness}` (cont.) | `Stage13NewCerts.lean:773` | `arctic_int_full_sound` | `STD` | `C53` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:matrix-soundness}` (cont.) | `Stage13NewCerts.lean:800` | `finStates_complete` | `STD` | `C53` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:matrix-soundness}` (cont.) | `Stage13NewCerts.lean:812` | `allLabSyms_complete` | `STD` | `C53` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:matrix-soundness}` (cont.) | `Stage13NewCerts.lean:2020` | `blockTriNat_sound` | `STD` | `C53` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:matrix-soundness}` (cont.) | `Stage13NewCerts.lean:2426` | `blockTriArctic_sound` | `STD` | `C53` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:matrix-soundness}` (cont.) | `Stage13NewCerts.lean:2834` | `blockTriArcticInt_sound` | `STD` | `C53` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:sn-T-iff-collatz}` (Collatz Equivalence, YAH Thm. 3.17) | `CollatzSRS.lean:792` | `collatz_of_sn_T` | `STD` | `C42` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:sn-T-iff-collatz}` (cont.) | `CollatzSRS.lean:830` | `sn_T_minus_B` | `STD` | `C42` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:sn-T-iff-collatz}` (cont.) | `CollatzSRS.lean:1637` | `sn_T_iff_collatz` | `STD` | `C42` | `[THEOREM / LEAN]` `(a)` |
| Prop. `\ref{prop:alt-encodings}` (Alternative Encoding Bridges) | `Stage12Certificates.lean:4840` | `collatz_of_sn_T_base6` | `STD` | `C48` | `[THEOREM / LEAN]` `(d)` |
| Prop. `\ref{prop:alt-encodings}` (cont.) | `Stage12Certificates.lean:5421` | `collatz_of_sn_T_odd_mod16` | `STD` | `C49` | `[THEOREM / LEAN]` `(d)` |
| Prop. `\ref{prop:controls}` (Adversarial Non-Terminating Controls) | `CollatzSRS.lean:2429` | `tminus_cycle_5` | `CON` | `C43` | `[THEOREM / LEAN]` `(c)` |
| Prop. `\ref{prop:controls}` (cont.) | `CollatzSRS.lean:2447` | `not_sn_TMinus_SRS` | `CON` | `C43` | `[THEOREM / LEAN]` `(c)` |
| Prop. `\ref{prop:controls}` (cont.) | `CollatzSRS.lean:2513` | `fiveNPlus1_cycle_13` | `CON` | `C43` | `[THEOREM / LEAN]` `(c)` |
| Prop. `\ref{prop:controls}` (cont.) | `CollatzSRS.lean:2559` | `not_sn_FiveNPlus1_SRS` | `CON` | `C43` | `[THEOREM / LEAN]` `(c)` |
| Prop. `\ref{prop:controls}` (cont.) | `Stage13Visitation.lean:2990` | `tminus_cycle_17` | `STD` | `C54` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (`34/34` Lean-Certified YAH Targets: `W'`) | `Stage12Certificates.lean:669` | `sn_W'_certified` | `STD` | `C44` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (cont.) | `Stage12Certificates.lean:672` | `w_convergent_certified` | `STD` | `C44` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (Farkas `F`) | `Stage12Certificates.lean:766` | `sn_F_certified` | `STD` | `C45` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (cont.) | `Stage12Certificates.lean:770` | `farkas_convergent_certified` | `STD` | `C45` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (`11/11` `T \ {r}`) | `Stage12Certificates.lean:880` | `sn_T_without_0` .. `sn_T_without_10` (`:2272`) | `STD` | `C46` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (cont.) | `Stage12Certificates.lean:2286` | `avoiding_f1_convergent_certified` | `STD` | `C46` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (`CEven/4`, `TOdd/4`, `CEven/8`, `TOdd/8`) | `Stage12Certificates.lean:2411` | `sn_CEven4_no0` .. `sn_TOdd8_no1_5` (`:3515`) | `STD` | `C46`/`C52` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (`TOdd8_no1_7`, `S\{3}`, `S\{8}`, `z086`) | `Stage13Certificates.lean:330` | `sn_TOdd8_no1_7` / `todd8_no1_7_convergent_certified` (`:1131`) | `STD` | `C55` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (cont.) | `Stage13Certificates.lean:572` | `sn_S_without_3` / `s_without_3_avoiding_convergent` (`:1573`) | `STD` | `C55` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (cont.) | `Stage13Certificates.lean:817` | `sn_S_without_8` / `s_without_8_avoiding_convergent` (`:1586`) | `STD` | `C55` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (cont.) | `Stage13Certificates.lean:3143` | `r3_bt_arctic_z086_sn` & `r3_az_z086_sn` (`:3187`) | `STD` | `C53` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (Final `8/10` `S\{r}` closure) | `Stage15YAHClosure.lean:123` | `sn_S_without_2` | `STD` | `C55+` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (cont.) | `Stage15YAHClosure.lean:418` | `sn_S_without_4` | `STD` | `C55+` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (cont.) | `Stage15YAHClosure.lean:593` | `sn_S_without_5` | `STD` | `C55+` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (cont.) | `Stage15YAHClosure.lean:743` | `sn_S_without_6` | `STD` | `C55+` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (cont.) | `Stage15YAHClosure.lean:1027` | `sn_S_without_7` | `STD` | `C55+` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (cont.) | `Stage15YAHClosure.lean:1112` | `sn_S_without_9` | `STD` | `C55+` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (cont.) | `Stage15YAHClosure.lean:1323` | `sn_S_without_10` | `STD` | `C55+` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (cont.) | `Stage15YAHClosure.lean:1534` | `sn_S_without_11` | `STD` | `C55+` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:yah-certified}` (`10/10` `S\{r}` bundle) | `Stage15YAHClosure.lean:1539` | `yah_all_10_S_without_sn` | `STD` | `C55+` | `[THEOREM / LEAN]` `(a)` |
| Prop. `\ref{prop:visitation-and-d}` (Visitation Equiv. & Elementary Frontiers) | `Stage13Visitation.lean:743` | `sn_label_diff_iff_vt` | `STD` | `C54` | `[THEOREM / LEAN]` `(a)` |
| Prop. `\ref{prop:visitation-and-d}` (cont.) | `Stage13Visitation.lean:2673` | `sn_labelledT_diff_iff_orbit_vt` | `STD` | `C54` | `[THEOREM / LEAN]` `(a)` |
| Prop. `\ref{prop:visitation-and-d}` (cont.) | `Stage13Visitation.lean:3484` | `not_sn_TMinus_lab_diff` & `not_sn_FiveNPlus1_lab_diff` (`:3885`) | `STD` | `C54` | `[THEOREM / LEAN]` `(a)` |
| Prop. `\ref{prop:visitation-and-d}` (cont.) | `Stage13HumanProofs.lean:320` | `vt_6mod8_convergent` & `vt_of_rank_no_3mod4_scc` (`:1376`) | `STD` | `C56` | `[THEOREM / LEAN]` `(d)` |
| Prop. `\ref{prop:visitation-and-d}` (cont.) | `Stage13Certificates.lean:1624` | `vt_M8_orbit` .. `vt_M96_orbit` (`:2054`) | `STD` | `C56` | `[THEOREM / LEAN]` `(d)` |
| Prop. `\ref{prop:visitation-and-d}` (cont.) | `Stage14LadderCerts.lean:1005` | `s14_C6_L1_S_without_0_and_7m8_convergent_certified` | `STD` | `C63` | `[THEOREM / LEAN]` `(d)` |
| Prop. `\ref{prop:visitation-and-d}` (cont.) | `Stage14LadderCerts.lean:1483` | `s14_C6_L2_S_without_0_and_15m16_convergent_certified` | `STD` | `C63` | `[THEOREM / LEAN]` `(d)` |
| Prop. `\ref{prop:visitation-and-d}` (cont.) | `Stage14LadderCerts.lean:2328` | `s14_C7_L1b_S_without_1_and_3m8_15m16_convergent_certified` | `STD` | `C63` | `[THEOREM / LEAN]` `(d)` |
| Prop. `\ref{prop:visitation-and-d}` (Perturbed map `dist = 3/8`) | `Stage12Certificates.lean:6858` | `sn_G_m4_1_6_1_5` | `STD` | `C50b` | `[THEOREM / LEAN]` `(b)` *(away from `T`)* |

---

### §3. Structural Impossibility Hierarchy (`Barrier 1`–`Barrier 3`)

| Paper Label & Title | Lean File:Line | Lean Declaration (`CollatzResearch.*`) | Axioms | Ledger | Class / Gate |
| :--- | :--- | :--- | :---: | :---: | :--- |
| Thm. `\ref{thm:nogo7a}` (`Barrier 1a` / Legacy `No-Go #7a`: Arctic Linear Bound) | `Stage12Certificates.lean:7942` | `arctic_full_linear_derivational_bound` | `STD` | `C51` | `[THEOREM / LEAN]` `(c)` |
| Cor. `\ref{cor:nogo7a-stopping}` (Linear Collatz Stopping Bound) | `Stage12Certificates.lean:8118` | `collatz_linear_stopping_of_arctic_full` | `STD` | `C51` | `[THEOREM / LEAN]` `(c)` |
| Prop. `\ref{prop:nogo7c}` (`Barrier 1c` / Legacy `No-Go #7c`: Control & Mod-`M` Sym.) | `Stage12Certificates.lean:3571` | `collatzModModel_sound_T` | `STD` | `C47` | `[THEOREM / LEAN]` `(c)` |
| Prop. `\ref{prop:nogo7c}` (cont.) | `Stage12Certificates.lean:3588` | `collatzModModel_sound_TMinus` | `STD` | `C47` | `[THEOREM / LEAN]` `(c)` |
| Prop. `\ref{prop:nogo7c}` (cont.) | `Stage12Certificates.lean:3645` | `tminus_mod3_strict_4_relSN` | `STD` | `C47` | `[THEOREM / LEAN]` `(c)` |
| Prop. `\ref{prop:nogo7c}` (cont.) | `SymmetryObstruction.lean:44` | `modular_symmetry_no_go` | `CON` | `C03` | `[THEOREM / LEAN]` `(c)` |
| Cor. `\ref{cor:nogo7a-stopping}` (`Barrier 1a` / Legacy `No-Go #8a`: Labelled Swaps) | `Stage13HumanProofs.lean:1182` | `nogo8a_quad_deriv_labelledComplement` | `STD` | `C58` | `[THEOREM / LEAN]` `(c)` |
| Cor. `\ref{cor:nogo7a-stopping}` (cont.) | `Stage13HumanProofs.lean:1216` | `nogo8a_no_arctic_full_labelledComplement` | `STD` | `C58` | `[THEOREM / LEAN]` `(c)` |
| Prop. `\ref{prop:nogo7c}` (`Barrier 1c` / Legacy `No-Go #8b–c`: `ℤ` & `ℤ_{(2,3)}` Cycles) | `Stage13HumanProofs.lean:894` | `nogo8b_int_cycles` | `STD` | `C59` | `[THEOREM / LEAN]` `(c)` |
| Prop. `\ref{prop:nogo7c}` (cont.) | `Stage13HumanProofs.lean:908` | `nogo8b_rational_cycles_exact` | `STD` | `C59` | `[THEOREM / LEAN]` `(c)` |
| Prop. `\ref{prop:nogo7c}` (cont.) | `Stage13HumanProofs.lean:923` | `nogo8b_101_47_avoids_0_4_5_7_mod8` | `STD` | `C59` | `[THEOREM / LEAN]` `(c)` |
| Prop. `\ref{prop:nogo7c}` (cont.) | `Stage13HumanProofs.lean:1528` | `nogo8c_3mod4_rational_cycles` | `STD` | `C59` | `[THEOREM / LEAN]` `(c)` |
| Prop. `\ref{prop:nogo7c}` (cont.) | `Stage13HumanProofs.lean:1544` | `nogo8c_mod16_avoidance` | `STD` | `C59` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo9-realization}` (`Barrier 2` / Legacy `No-Go #9`: 2-Adic Realization) | `Stage14RationalCycles.lean:1573` | `rational_cycle_realization_pow2` | `STD` | `C61` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo9-realization}` (cont.) | `Stage14RationalCycles.lean:2007` | `vt_q2_iff_no_cycle_pow2` | `STD` | `C61` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo9-realization}` (cont.) | `Stage14RationalCycles.lean:2076` | `vt_q2_iff_validStrictModRank_pow2` | `STD` | `C61` | `[THEOREM / LEAN]` `(c)` |
| Cor. `\ref{cor:nogo9-dag}` (`SemanticModDAGCert` Impossibility & `1/5`) | `Stage14RationalCycles.lean:2101` | `nogo9_rank_dag_impossibility` | `STD` | `C61` | `[THEOREM / LEAN]` `(c)` |
| Cor. `\ref{cor:nogo9-dag}` (cont.) | `Stage14RationalCycles.lean:2155` | `nogo9_no_strict_mod_rank_pow2` | `STD` | `C61` | `[THEOREM / LEAN]` `(c)` |
| Cor. `\ref{cor:nogo9-dag}` (cont.) | `Stage14RationalCycles.lean:2228` | `one_fifth_avoids_stage13_M8` | `STD` | `C61` | `[THEOREM / LEAN]` `(c)` |
| Cor. `\ref{cor:nogo9-dag}` (cont.) | `Stage14RationalCycles.lean:2256` | `one_fifth_avoids_todd8_no1_7` | `STD` | `C61` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo9-z6}` (`ℤ_(6)` Lifting Dichotomy) | `Stage14RationalCycles.lean:2457` | `mod3_rigidity_counterexample` | `STD` | `C61` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo9-z6}` (cont.) | `Stage14RationalCycles.lean:2641` | `rational_cycle_realization_pow2_pow3_of_odd_step` | `STD` | `C61` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo9-z6}` (cont.) | `Stage14RationalCycles.lean:2825` | `pow2_pow3_cycle_realization_dichotomy` | `STD` | `C61` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:neg-cycle-3mod4}` (`Barrier 3`: `TInt` Negative Cycles Visit `3 mod 4`) | `Stage14Obstructions.lean:176` | `neg_cycle_pow3_gt_pow2` | `STD` | `C65` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:neg-cycle-3mod4}` (cont.) | `Stage14Obstructions.lean:359` | `neg_cycle_exists_three_mod_four` | `STD` | `C65` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:neg-cycle-3mod4}` (cont.) | `Stage14Obstructions.lean:559` | `no_checkNo3Mod4Rank_of_neg_cycle` | `STD` | `C65` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-leftinf}` (`Barrier 3` / Legacy `No-Go #10`: `LeftInfConfig` Def) | `Stage14LeftFiniteness.lean:1974` | `BWeakShiftInvariantCert` | `CON` | `C64` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-leftinf}` (cont.) | `Stage14LeftFiniteness.lean:764` | `negOne_leftInf_T` | `STD` | `C64` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-leftinf}` (cont.) | `Stage14LeftFiniteness.lean:805` | `negOne_leftInf_TOdd8_no1` | `STD` | `C64` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-leftinf}` (cont.) | `Stage14LeftFiniteness.lean:1163` | `oneFifth_leftInf_TOdd8_no1_7` | `STD` | `C64` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-leftinf}` (cont.) | `Stage14LeftFiniteness.lean:1191` | `not_leftInfInfinitelyManyDT_A_rules` | `STD` | `C64` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-leftinf}` (cont.) | `Stage14LeftFiniteness.lean:2019` | `lmark_necessity_of_left_inf` | `STD` | `C64` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-leftinf}` (cont.) | `Stage14LeftFiniteness.lean:2039` | `lmark_necessity_of_left_inf_matrix` | `STD` | `C64` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-leftinf}` (cont.) | `Stage14LeftFiniteness.lean:2070` | `no_shift_invariant_nat_cert_T` | `STD` | `C64` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-leftinf}` (cont.) | `Stage14LeftFiniteness.lean:2077` | `no_shift_invariant_nat_cert_TOdd8_no1` | `STD` | `C64` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-leftinf}` (cont.) | `Stage14LeftFiniteness.lean:2084` | `no_shift_invariant_nat_cert_TOdd8_no1_7` | `STD` | `C64` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-leftinf}` (cont.) | `Stage14LeftFiniteness.lean:2094` | `no_additive_1d_bweak_cert_TOdd8_no1_7` | `STD` | `C64` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-unified}` (Unified `Barrier 2` + `Barrier 3` Synthesis) | `Stage14Obstructions.lean:1032` | `not_sn_labelledT_stream_of_neg1` | `STD` | `C65` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-unified}` (cont.) | `Stage14Obstructions.lean:1304` | `not_sn_labelledT_stream_of_neg5` | `STD` | `C65` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-unified}` (cont.) | `Stage14Obstructions.lean:1916` | `no_shift_inv_nat_cert_of_neg1` | `STD` | `C65` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-unified}` (cont.) | `Stage14Obstructions.lean:1943` | `no_shift_inv_arctic_cert_of_neg1` | `STD` | `C65` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-unified}` (cont.) | `Stage14Obstructions.lean:2005` | `no_1d_b_weak_nat_cert_of_neg1` | `STD` | `C65` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-unified}` (cont.) | `Stage14Obstructions.lean:2213` | `no_shift_inv_nat_cert_of_neg_cycle` | `STD` | `C65` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-unified}` (cont.) | `Stage14Obstructions.lean:2387` | `nogo9_of_neg_cycle` | `STD` | `C65` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-unified}` (cont.) | `Stage14Obstructions.lean:2447` | `nogo9_o1_3_integrality_separation` | `STD` | `C65` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-unified}` (cont.) | `Stage14Obstructions.lean:2498` | `nogo10_open_targets_synthesis` | `STD` | `C65` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo10-unified}` (cont.) | `Stage14Obstructions.lean:2573` | `o1_3_o2_2_unified_obstruction_theorem` | `STD` | `C65` | `[THEOREM / LEAN]` `(c)` |

---

### §4. Shadowing, `Barrier 4`, & Certifiable Boundary Architectures (`B1`–`B3`)

| Paper Label & Title | Lean File:Line | Lean Declaration (`CollatzResearch.*`) | Axioms | Ledger | Class / Gate |
| :--- | :--- | :--- | :---: | :---: | :--- |
| Lem. `\ref{lem:shadowing}` (Finite-Approximant Shadowing) | `Stage15BoundaryTheory.lean:90` | `val_approxNeg1` | `STD` | `C67` | `[THEOREM / LEAN]` `(d)` |
| Lem. `\ref{lem:shadowing}` (cont.) | `Stage15BoundaryTheory.lean:96` | `canonical_val_approxNegCycle` | `STD` | `C67` | `[THEOREM / LEAN]` `(d)` |
| Lem. `\ref{lem:shadowing}` (cont.) | `Stage15BoundaryTheory.lean:190` | `val_approxOneFifth` | `STD` | `C67` | `[THEOREM / LEAN]` `(d)` |
| Lem. `\ref{lem:shadowing}` (cont.) | `Stage15BoundaryTheory.lean:200` | `neg1_arithmetic_shadowing` | `STD` | `C67` | `[THEOREM / LEAN]` `(d)` |
| Lem. `\ref{lem:shadowing}` (cont.) | `Stage15BoundaryTheory.lean:415` | `neg1_srs_shadowing_T_noB` | `STD` | `C67` | `[THEOREM / LEAN]` `(d)` |
| Lem. `\ref{lem:shadowing}` (cont.) | `Stage15BoundaryTheory.lean:480` | `neg1_srs_exact_steps_T_noB` | `STD` | `C67` | `[THEOREM / LEAN]` `(d)` |
| Lem. `\ref{lem:shadowing}` (cont.) | `Stage15BoundaryTheory.lean:636` | `neg1_srs_shadowing_TOdd8_no1` | `STD` | `C67` | `[THEOREM / LEAN]` `(d)` |
| Lem. `\ref{lem:shadowing}` (cont.) | `Stage15BoundaryTheory.lean:775` | `negCycle_shadowing` | `STD` | `C67` | `[THEOREM / LEAN]` `(d)` |
| Thm. `\ref{thm:growth-payment}` (Mandatory Growth, `◁`-Payment & `λ > 1` Branching) | `Stage15BoundaryTheory.lean:848` | `weight_growth_quadratic_of_strict_T` | `STD` | `C67` | `[THEOREM / LEAN]` `(d)` |
| Thm. `\ref{thm:growth-payment}` (cont.) | `Stage15BoundaryTheory.lean:862` | `weight_growth_linear_of_rel_DT` | `STD` | `C67` | `[THEOREM / LEAN]` `(d)` |
| Thm. `\ref{thm:growth-payment}` (cont.) | `Stage15BoundaryTheory.lean:882` | `nat_cert_growth_necessary_of_neg1` | `STD` | `C67` | `[THEOREM / LEAN]` `(d)` |
| Thm. `\ref{thm:growth-payment}` (cont.) | `Stage15BoundaryTheory.lean:1214` | `lmark_payment_lower_bound_of_approx` | `STD` | `C67` | `[THEOREM / LEAN]` `(d)` |
| Thm. `\ref{thm:growth-payment}` (cont.) | `Stage15BoundaryTheory.lean:1243` | `b_rule_payment_required_in_rel_B` | `STD` | `C67` | `[THEOREM / LEAN]` `(d)` |
| Thm. `\ref{thm:growth-payment}` (cont.) | `Stage15BoundaryTheory.lean:1547` | `sector_lambda_branching_count` | `STD` | `C67` | `[THEOREM / LEAN]` `(d)` |
| Thm. `\ref{thm:growth-payment}` (cont.) | `Stage15BoundaryTheory.lean:1609` | `sector_lambda_branching_requirement` | `STD` | `C67` | `[THEOREM / LEAN]` `(d)` |
| Thm. `\ref{thm:nogo11abc}` (`Barrier 4a` / Legacy `#11a`: Arbitrary-`d` Extended Arctic) | `Stage15BoundaryTheory.lean:1857` | `nogo11a_no_arctic_full` (`_T`:1718, `_TOdd8_no1`:1731, `_S_without_0`:1747, `_CEven8_no0`:1842) | `STD` | `C68` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo11abc}` (`Barrier 4b` / Legacy `#11b`: 1D Extended `NatRuleCert`) | `Stage15BoundaryTheory.lean:1903` | `nogo11b_no_1d_nat_strict_T_rules` | `STD` | `C68` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo11abc}` (cont.) | `Stage15BoundaryTheory.lean:1953` | `nogo11b_no_1d_nat_full_T` | `STD` | `C68` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo11abc}` (`Barrier 4c` / Legacy `#11c`: Position-Periodic `pos mod p`) | `Stage15BoundaryTheory.lean:1979` | `posPeriodicAct_not_semanticModel` | `STD` | `C68` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo11abc}` (cont.) | `Stage15BoundaryTheory.lean:2436` | `nogo11c_pos_periodic_of_leftInf` | `STD` | `C68` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:nogo11abc}` (cont.) | `Stage15BoundaryTheory.lean:2640` | `nogo11c_no_position_periodic_b_weak` | `STD` | `C68` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:b1-sound}` (Class `B1`: `TwoSidedAutoCert` Soundness & Universal Escape) | `Stage15BoundaryCerts.lean:1526` | `twoSided_relSN_sound` | `STD` | `C69` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:b1-sound}` (cont.) | `Stage15BoundaryCerts.lean:1559` | `twoSided_relTopSN_sound` | `STD` | `C69` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:b1-sound}` (cont.) | `Stage15BoundaryCerts.lean:1590` | `twoSided_sn_sound` | `STD` | `C69` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:b1-sound}` (cont.) | `Stage15BoundaryCerts.lean:1674` | `twoSided_nat_sn_sound` (`az`:1703, `btNat`:1721, `btAZ`:1750) | `STD` | `C69` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:b1-sound}` (`B1` Witness & Escape) | `Stage15BoundaryCerts.lean:2714` | `b1WitnessT0_sn_F` (`_sn_X`:2705) | `STD` | `C70` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:b1-sound}` (base escape) | `Stage15BoundaryCerts.lean:2722` | `b1WitnessT0_escapes_nogo10` | `CON` | `C70` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:b1-sound}` (universal `∀ k : Nat` lower bound) | `Stage15YAHClosure.lean:1650` | `b1WitnessT0_approxNeg1_lower_all` | `CON` | `C70+` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:b1-sound}` (upgraded universal escape) | `Stage15YAHClosure.lean:1677` | `b1WitnessT0_escapes_nogo10_all` | `CON` | `C70+` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:b2-sound}` (Class `B2`: `LexBoundaryCert` / `AZ` Soundness & Escape) | `Stage15BoundaryCerts.lean:1812` | `lexBoundary_relSN_sound` | `STD` | `C69` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:b2-sound}` (cont.) | `Stage15BoundaryCerts.lean:1899` | `lexBoundary_sn_sound` | `STD` | `C69` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:b2-sound}` (cont.) | `Stage15BoundaryCerts.lean:1940` | `lexBoundaryAZ_relSN_sound` | `STD` | `C69` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:b2-sound}` (cont.) | `Stage15BoundaryCerts.lean:2029` | `lexBoundaryAZ_sn_sound` | `STD` | `C69` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:b2-sound}` (`B2` Witnesses & Escapes) | `Stage15BoundaryCerts.lean:2781` | `b2Witness_escapes_nogo10` (`_sn_F`:2793) | `STD` | `C70` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:b2-sound}` (cont.) | `Stage15BoundaryCerts.lean:2830` | `b2AZWitness_escapes_nogo10` (`_sn_S_without_3`:2835) | `STD` | `C70` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:b3-sound}` (Class `B3`: `BoundaryVectorNatCert` Soundness & Universal Escape) | `Stage15BoundaryCerts.lean:2520` | `boundaryVec_relSN_singleLeftDelim_sound` | `STD` | `C69` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:b3-sound}` (cont.) | `Stage15BoundaryCerts.lean:2578` | `boundaryVec_terminatesOn_sound` | `STD` | `C69` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:b3-sound}` (cont.) | `Stage15BoundaryCerts.lean:2601` | `boundaryVec_sn_sound` (`_sn_full_sound`:2613) | `STD` | `C69` | `[THEOREM / LEAN]` `(a)` |
| Thm. `\ref{thm:b3-sound}` (base escape) | `Stage15BoundaryCerts.lean:2886` | `b3Witness_escapes_nogo10` (`_sn_X`:2895, `_sn_F`:2904) | `CON` | `C70` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:b3-sound}` (exact `∀ k : Nat` identity) | `Stage15YAHClosure.lean:1562` | `b3Witness_approxNeg1_eq` | `CON` | `C70+` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:b3-sound}` (universal `∀ k : Nat` lower bound) | `Stage15YAHClosure.lean:1570` | `b3Witness_approxNeg1_lower_all` | `CON` | `C70+` | `[THEOREM / LEAN]` `(c)` |
| Thm. `\ref{thm:b3-sound}` (upgraded universal escape) | `Stage15YAHClosure.lean:1577` | `b3Witness_escapes_nogo10_all` | `CON` | `C70+` | `[THEOREM / LEAN]` `(c)` |

---

### §5–§6. Empirical, Exact-DRAT, and Bounded-Search Artifacts (`Barrier 5`)

| Paper Section / Table | Primary Artifact File | Ledger | Epistemic Tag | Summary |
| :--- | :--- | :---: | :--- | :--- |
| §5 (`H5d` Post-Hoc Origin) | `lab/srs/proofs/s14_obstruction_spectra.json` | `C62` | `[COMPUTATIONAL / BOUNDED]` *(exact `Fraction`)* | `74` targets, `1,143` verified orbits; post-hoc `H5d` `7/0/33/0` on YAH-40 |
| §5 (`H5d` Pre-Registered Eval.) | `lab/srs/proofs/s15_r1_results.json`, `theory/srs_stages12_15/43P_PREREGISTRATION.md` | `C71` | `[COMPUTATIONAL / BOUNDED]` | `40` fresh targets (`79636105`); `TP=12, FP=0, TN=20, FN=8`, acc `80.0% < 90%`, `MCC=0.6547`, Fisher `p=4.510e-05` |
| §6 (`Barrier 5a` Core `T` DRAT) | `lab/srs/proofs/proof_*.drat` (`148` files) | `C52` | `[EXACT UNSAT / DRAT]` | `148/148` conflict-unbounded `Cadical195` proofs, `12,972,992` B, `5.9790 s`, empty clause `0` verified |
| §6 (`Barrier 5a` Open/VT DRAT) | `lab/srs/proofs/s13_drat/*.drat` (`346` files) | `C60` | `[EXACT UNSAT / DRAT]` | `346/346` conflict-unbounded `Cadical195` proofs, `8,516,310` B, `584,795` lines, `24.3735 s`, empty clause `0` verified |
| §6 (Deep Ladder & Ablation) | `lab/srs/proofs/s14_track_{c,d}_results.json` | `C66` | `[COMPUTATIONAL / BOUNDED]` | `3,934` calls, `53,633.327 s` CPU (`29,028.922 s` deep, `10 ≥ 1,800 s`, `2 ≥ 7,200 s`); `0/108` `rel_no_b` |
| §6 (`Barrier 5b` Deep `B1–B3`) | `lab/srs/proofs/s15_r4_results.json` | `C71` | `[COMPUTATIONAL / BOUNDED]` | `13` slots / `19` calls: `0 SAT / 4 UNSAT / 15 TIMEOUT / 0 ERROR`, `46,719.795 s` CPU, `13 ≥ 1,800 s`, `4 ≥ 7,200 s`, `proved_targets = []` |
