# Blind-Review Self-Audit & Verification Report (`REFEREE_SELF_AUDIT.md`)

**Target Paper**: [`main.tex`](main.tex) / [`main.pdf`](main.pdf) (*Pure-`Init` Lean 4 Certification, 2-Adic and Shadowing Barriers, Boundary-Aware Architectures, and Pre-Registered Evaluation for Collatz String Rewriting*)  
**Audit Scope**: `15` pure-`Init` Lean 4 SRS modules (`Modules #84–#97` plus `#118` `Stage15YAHClosure`), `lab/srs/` solver/checker/exporter stack, `494` DRAT `UNSAT` proofs, and pre-registered out-of-sample evaluation.  
**Target Venues**: *Journal of Automated Reasoning (JAR)* (primary), *ITP* / *CPP* / *CADE* / *FSCD* (adaptable).

---

## 1. LaTeX / BibTeX Compilation & Visual Layout Audit

Compiled in `E:\CollatzResearch\paper\paper2_srs_jar\` using **TeX Live 2026** (`pdflatex` + `bibtex` + `pdflatex` ×2, `-interaction=nonstopmode`):

| Metric | Measured Result | Status |
| :--- | :--- | :--- |
| Exit status (all 4 passes) | `0` | PASS |
| Output artifact | `main.pdf` (`23` pages, `804,591` bytes) | PASS |
| LaTeX / BibTeX errors | `0` | PASS |
| Undefined references or citations | `0` (`40` labels, `23` `\ref`/`\Cref`, `28/28` BibTeX cited) | PASS |
| `hyperref` / font / float warnings | `0` | PASS |
| `Overfull \hbox` / `Overfull \vbox` | `0` | PASS |
| Visual check: Figure 1 (Page 8) | `Barrier 1–5` boxes + rounded-corridor `escaped by` route; zero overlaps or crossings | PASS |
| Visual check: Page 2 & Page 7 | Clean hyphenated URL break, unbroken `\leanref` filenames, Table 3 `34/34` alignment | PASS |

---

## 2. Automated Cross-Audit (`verify_paper2_srs.py`)

Command executed from `E:\CollatzResearch`:
```powershell
python paper/paper2_srs_jar/verify_paper2_srs.py
```

Verbatim check outcomes:
- **`[CHECK 1]` (`main.tex` `\leanref` anchors)**: `141 / 141` anchors verified against exact declarations in `lean/CollatzResearch/*.lean` within `±2` lines (`errors=0`). Existing Modules `#84–#97` were never modified, preserving all prior line anchors; all new closure theorems reside in standalone `Stage15YAHClosure.lean`.
- **`[CHECK 2]` (`THEOREM_MAP.md` parity)**: `141 / 141` Lean file:line declarations and `141 / 141` LaTeX cross-references verified (`errors=0`).
- **`[CHECK 3]` (`refs.bib` & cross-references)**: `28 / 28` primary-verified BibTeX entries defined and cited (including Pirinen Dec 2026 *Left-Boundary Mark Languages* `Pirinen2026c`); `40` `\label`s and `23` `\ref`/`\Cref` calls all resolved (`errors=0`).
- **`[CHECK 4]` (JSON / DRAT / `repo_stats` / LOC-split exact parity)**: `errors=0`:
  - **Pre-Registered Out-of-Sample Evaluation (`lab/srs/proofs/s15_r1_results.json`)**: `40` fresh mod-`16/32/64` targets across 4 regimes; `TP=12, FP=0, TN=20, FN=8`; accuracy `80.0%`; `MCC=0.6547`; Fisher exact two-sided $p = 4.510 \times 10^{-5}$; `1,393` solver calls; `3,320.311 s` CPU; `515.749 s` wall; Table 5 strictly labelled `Unproved (120s)`.
  - **Deep `B1–B3` Campaign (`lab/srs/proofs/s15_r4_results.json`)**: `13` slots; `19` solver calls (`0 SAT`, `4 UNSAT`, `15 TIMEOUT`, `0 ERROR`); `46,719.795 s` CPU (`46,567.8 s` across 13 primary deep calls + `48.1 s` across 4 rapid `AZ UNSAT` calls + `104.0 s` across 2 `B1` warm-up calls, rounded to `0.1 s`); `10,816.0 s` wall; single-slot peak `7,690.937 s` CPU.
  - **Obstruction Spectra (`lab/srs/proofs/s14_obstruction_spectra.json`)**: `74` targets, `1,143` exact `Fraction` orbits.
  - **DRAT `UNSAT` Corpus (`lab/srs/proofs/`)**: `494` files (`148` core = `12,972,992` B + `346` open/VT/control = `8,516,310` B = `21,489,302` B / `21.49 MB`); `494 / 494` verified to contain the derived empty clause `0`.
  - **Pure-`Init` SRS Lean Modules (`15` modules: `#84–#97` + `#118` `Stage15YAHClosure`)**: `43,332` total LOC (**`33,464` Core Meta-Theory/Engine LOC (`77.2%`) + `9,868` Exported Certificate Data LOC (`22.8%`)** via `srs_loc_breakdown.py`), `970` `PubThm`, `1,016` `PrivThm`, `1,986` `TotThm`, `1,185` `PubDef`, `0` forbidden tokens across all `119` repository modules.
- **`[CHECK 5]` (Prose hygiene lint)**: `0` banned exaggeration terms across `main.tex`, `THEOREM_MAP.md`, `ARTIFACT_README.md`, and `REFEREE_SELF_AUDIT.md` (`errors=0`).
- **`[CHECK 6]` (De-jargonization lint)**: `0` leaked internal engineering log identifiers (`No-Go`, `Stage 12–15`, `O1.3`, `O2.2`, `Gate 2`, `Repair A`, `class (b)/(d)`, `Track A–E`) in `main.tex` prose (`errors=0`).

---

## 3. Live Lean Build, Axiom Audit, Environment Probe & Test Suite Verification

| Command | Outcome | Key Measured Evidence |
| :--- | :--- | :--- |
| `python lab/srs/export_s15_yah_closure.py` | **PASS** | Re-verified all `8` remaining `S \ {r}` proofs (`r ∈ {2,4,5,6,7,9,10,11}`) via `checker.verify_proof_chain` and generated `lean/CollatzResearch/Stage15YAHClosure.lean` (`1,705` LOC, `82,601` bytes). |
| `lake build` (in `lean/`) | **PASS** | `✔ [119/121] Built CollatzResearch.Stage15YAHClosure`, `✔ [120/121] Built CollatzResearch`, `Build completed successfully.` |
| `#print axioms` (`Stage15YAHClosure`) | **PASS** | All `8` `sn_S_without_{2,4,5,6,7,9,10,11}` + `yah_all_10_S_without_sn`: `[propext, Classical.choice, Quot.sound]`; `b1WitnessT0_approxNeg1_lower_all`, `b1WitnessT0_escapes_nogo10_all`, `b3Witness_escapes_nogo10_all`: `[propext, Quot.sound]`; `b3Witness_approxNeg1_eq`, `b3Witness_approxNeg1_lower_all`: `[propext]` only. |
| `python lab/core/repo_stats.py` | **PASS** | `118/118` modules imported, `0` missing/unimported, `0` forbidden tokens; `15` SRS modules = `43,332` LOC, `970` PubThm, `1,016` PrivThm, `1,986` TotThm, `1,185` PubDef. |
| `python paper/paper2_srs_jar/srs_loc_breakdown.py` | **PASS** | Exact declaration-level split: `33,464` Core LOC (`77.2%`) + `9,868` Cert LOC (`22.8%`) = `43,332` LOC. |
| `python lab/core/claims_ledger_check.py` | **PASS** | All `566/566` existing ledger theorems verified via `lake env lean`, `0` forbidden tokens, axioms within `{propext, Classical.choice, Quot.sound}`. |
| `python -m lab.srs.selftest` | **PASS** (`21.09 s`) | All simulation, adversarial control, exact-checker, forged-certificate rejection, and `TestRepairRegressions` checks passed. |
| External prover probe (`matchbox`, `aprove`, `ttt2`) | **NOT INSTALLED** | Confirmed absent locally (`java` present, no `aprove*.jar` found); no external tools downloaded or guessed; §5 explicitly scopes evaluation to our certifiable 5-step Lean-exportable portfolio and documents cross-prover benchmarking as future work. |
| `git status --short lean/` | **EXPECTED ONLY** | Only `M lean/CollatzResearch.lean` (+1 import line at EOF) and `?? lean/CollatzResearch/Stage15YAHClosure.lean`; all prior `117` Lean modules completely untouched. |

### Pre-Existing `test_acceptance_s15` Working-Tree Notes

As recorded previously, `test_acceptance` and `test_acceptance_s14` pass 100%, while `3` tests in `test_acceptance_s15` interact strictly with pre-existing repository state outside this paper:
1. `test_preregistration_commit_precedes_every_r1_start_ts` & `test_deep_30m_04_untouched_by_stage15`: reflect an uncommitted `git mv` relocating `theory/43P_PREREGISTRATION.md` and `theory/42L_LADDERS.md` into `theory/srs_stages12_15/`. Original immutable pre-registration commit independently verified via `git log --format="%H %cI" HEAD -- theory/43P_PREREGISTRATION.md` -> `796361050c2088cf3ec965575f83fe5b2786ca83` at `2026-12-07T06:26:03Z` (`< min(start_ts) 13:35:18Z`).
2. `test_r1_scored_verdict_matches_report_and_graveyard`: `test_acceptance_s15.py:474` slices `graveyard.md` from the Stage 15 heading to EOF and scans later Stages 16–26 entries containing a Chinese exaggeration token (`\u5f7b\u5e95`).

---

## 4. Adversarial Referee Self-Audit Checklist (*JAR* / *ITP* / *CPP*)

| Referee Concern | Audit Check & Resolution | Status |
| :--- | :--- | :--- |
| **1. Trusted Computing Base (`34/34` Kernel Closure)** | Eliminated the prior `26/34 Lean + 8/34 Python checker` split by exporting all `8` remaining `S \ {r}` targets into `Stage15YAHClosure.lean`. All **`34/34`** YAH23-proved subsystems now compile directly inside pure-`Init` Lean 4 with zero external checker gap. | PASS |
| **2. Universal Escape Proofs (`∀ k : Nat`)** | Replaced the finite `k ≤ 8` `decide` bounds on Class B1 (`b1WitnessT0_cert`) and Class B3 (`b3Witness_cert`) with constructive inductive proofs for **all `k : Nat`** (`b1WitnessT0_approxNeg1_lower_all`, `b3Witness_approxNeg1_eq`, `b3Witness_approxNeg1_lower_all`). | PASS |
| **3. Core Theory vs. Exported Data LOC Transparency** | Table 1 and `ARTIFACT_README.md` report exact `srs_loc_breakdown.py` figures (`33,464` Core LOC / `77.2%` vs. `9,868` Cert LOC / `22.8%`) under a deterministic, auditable declaration-level criterion. | PASS |
| **4. Positioning vs. Nashida (2026) & Pirinen (2026)** | Does not overclaim superiority over December 2026 dimension-free real matrix barriers; instead positions our three orthogonal pillars (34/34 zero-Mathlib Lean 4 kernel stack, 2-adic/$\mathbb{Z}_{(6)}$ + quantitative shadowing + certifiable B1–B3, and reproducible pre-registered methodology + 494 DRAT corpus). | PASS |
| **5. `Unproved (120s)` vs. Mathematical Openness & External Provers** | Table 5 and §5 label timeouts strictly as `Unproved (120s)` (never `OPEN`), define the evaluated tool as our certifiable 5-step Lean-exportable portfolio, and explicitly state benchmarking \textsc{Matchbox}/\textsc{AProVE}/\textsc{TTT2} as future work. | PASS |
| **6. Removal of Internal Engineering Jargon** | All body prose, headings, Figure 1, and Table 4 use self-contained `Barrier 1–5` terminology and plain academic phrasing (verified automatically by `verify_paper2_srs.py` `[CHECK 6]`, `0` leaks), with the full provenance crosswalk preserved in `THEOREM_MAP.md`. | PASS |
| **7. Bibliography Accuracy** | Verified all `28` primary BibTeX entries, including Pirinen (Dec 2026) *A Complexity Dichotomy for Collatz Left-Boundary Mark Languages* (`Pirinen2026c`), `DhimanPandey2026` latest Büchi-arithmetic title (noting earlier 2-adic Presburger title), `Stephanie Swiderski`, Farkas `$3N+1$` title, `BlanquiKoprowski2011CoLoR` DOI `10.1017/S0960129511000120`, and visible Zenodo DOIs on `Nashida2026a/b`. | PASS |
| **8. Compute & Epistemic Honesty** | Explicit non-claims on Collatz, `T_rules`, and `7/7` open targets; strict separation of `[THEOREM/LEAN]`, `[THEOREM/LIT]`, `[EXACT UNSAT/DRAT]`, and `[COMPUTATIONAL/BOUNDED]`; exact Table 8/9 CPU accounting (`46,567.8 + 48.1 + 104.0 = 46,719.8 s`); transparent internal soundness audit & repair disclosure. | PASS |
