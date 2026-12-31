# Collatz Research Workspace (`E:\CollatzResearch`)

> **Stage 26 Current Status**: **The Collatz conjecture remains unproven; Half I and Half II remain unproven; this repository does not prove them.**  
> **Repository Snapshot (Organized Stage-26 Tree, `python lab/core/repo_stats.py`)**: **`117` pure-`Init` Lean `v4.14.0` modules** (`117/117` imported in `lean/CollatzResearch.lean`, `118` `.lean` files total; **`215,409` module LOC** / **`215,526` total Lean LOC**; **`2,453` `PubThm` / `5,167` `PrivThm` / `7,620` `TotThm` / `1,830` `PubDef`**; incl. Stage 26 `#117` `Stage26FullEntropyFamilyC.lean` `2,011` LOC / `10` `PubThm` / `88` `PrivThm` / `98` `TotThm` / `8` `PubDef`); `lean/MainResults.lean` `#1`–`#91` (`#90`–`#91` at `:2217–:2252`, `#print axioms` `:2255–:2345`, `91/91 ⊆ {propext, Classical.choice, Quot.sound}`, `#82`–`#85` strictly `[propext, Quot.sound]`); `4` standalone benchmarks (`Steiner.lean`, `Simons2Cycle.lean`, `CoupledDescent/{CoupledDescentCert,CoupledDescentThreshold}.lean`); **`126` active Python scripts (`94,872` LOC)** across `7` thematic subpackages + `lab/srs/` (`40` scripts/logs + `578` proof artifacts incl. `494` `.drat` UNSAT proofs) + `lab/archive/` (`3`); **`186` theory documents** across `9` thematic subdirectories; **`0` forbidden tokens** (`340`-module `lab/core/kernel_replay_check.py` `0` axioms / `0` opaques); `theory/core/39_CLAIMS_LEDGER.md` **`185` lines** (`<= 200`, `C01`–`C151`, `566` Lean theorems verified).

## Primary Entry Points

0. **Complete File Catalog (All Tracked Files)**: [`FILE_CATALOG.md`](FILE_CATALOG.md) — full clickable directory & cross-reference matrix covering every Lean module (`#1`–`#117`), theory document (`186`), Python lab script (`126` active + `srs/` + `archive/`), manuscript (`5`), and benchmark (`4`).
1. **Stage 26 Closing Package (`#117` Full-Critical-Entropy $\mathcal{F}_C$, `MainResults #90–#91`, Subexp Audit, 2D Cylinder Probe / Archival `No-Go #40`)**: [`theory/half2_stages22_26/54_STAGE26_REPORT.md`](theory/half2_stages22_26/54_STAGE26_REPORT.md), [`theory/half2_stages22_26/54_0_STAGE26_SPEC.md`](theory/half2_stages22_26/54_0_STAGE26_SPEC.md), [`theory/half2_stages22_26/54B_SUBEXP_MEASURE_AUDIT.md`](theory/half2_stages22_26/54B_SUBEXP_MEASURE_AUDIT.md), [`theory/half2_stages22_26/54C_2D_CYLINDER_PROBE.md`](theory/half2_stages22_26/54C_2D_CYLINDER_PROBE.md), & [`theory/half2_stages22_26/54RT_ADMISSION_VERDICT.md`](theory/half2_stages22_26/54RT_ADMISSION_VERDICT.md) — pure-`Nat` discrete martingale corridor theorem & full-critical-entropy pointwise family $\mathcal{F}_C$ ($H_2(\log_3 2) \approx 0.949956$, $\ge \binom{N}{r} 2^{-O(N^{1/3}\log N)}$ matching `No-Go #32`, still `o(1)` zero density honoring `51D_HALF2_GENERIC_FREEZE.md`), zero-Lean `Log23SubexpMeasure` audit, and zero-Lean 2D periodic cylinder probe (Archival `No-Go #40`, `0/5` survival).
2. **Final Half-II Monograph (`Stages 1–26`, `Modules 104–117`) & Reproducibility Handbook**: [`paper/HALF2_LEAN_MANUSCRIPT.md`](paper/HALF2_LEAN_MANUSCRIPT.md) & [`REPRODUCE.md`](REPRODUCE.md) — complete Half-II synthesis (`MainResults #49`–`#91`, `No-Go #4`, `#28`–`#39`, Archival `#40`) and Stage 26 verification handbook.
3. **Stage 24–25 Milestones (`#112`–`#116`, `MainResults #77–#89`)**: [`theory/half2_stages22_26/53_STAGE25_REPORT.md`](theory/half2_stages22_26/53_STAGE25_REPORT.md) (constructive `[propext, Quot.sound]` `#114`–`#115`, `0.27 N`/`0.24 N` peeling, coprime $\mathcal{F}_D$, large-block chains, `No-Go #39`) & [`theory/half2_stages22_26/52_STAGE24_REPORT.md`](theory/half2_stages22_26/52_STAGE24_REPORT.md) (`Theorem T5` $r^{2/3}$, `Theorem T6` $\sqrt{r}$, incomparability, `No-Go #38`).
4. **Half-II Generic Pointwise Sweep Freeze**: [`theory/half2_stages22_26/51D_HALF2_GENERIC_FREEZE.md`](theory/half2_stages22_26/51D_HALF2_GENERIC_FREEZE.md) — formal freeze ruling on un-gated Half-II generic pointwise sweeps under `No-Go #4`, `No-Go #28`–`#39`, and Archival `No-Go #40` (`T5`/`T6`/`F_D`/`F_C` do NOT lift this freeze).
5. **Reopen Conditions & Mandatory Gates**: [`theory/core/39R_REOPEN_CONDITIONS.md`](theory/core/39R_REOPEN_CONDITIONS.md), [`lab/gates/reopen_gate.py`](lab/gates/reopen_gate.py), [`lab/gates/stage18_half1_gate.py`](lab/gates/stage18_half1_gate.py), [`lab/gates/stage19_half2_gate.py`](lab/gates/stage19_half2_gate.py), [`lab/gates/stage22_generic_gate.py`](lab/gates/stage22_generic_gate.py), & [`lab/core/kernel_replay_check.py`](lab/core/kernel_replay_check.py).
6. **Half-I Freeze & Manuscript (`Stages 16–18`)**: [`theory/half1_stages16_18/46D_HALF1_STRATEGIC_MEMO.md`](theory/half1_stages16_18/46D_HALF1_STRATEGIC_MEMO.md) & [`paper/HALF1_LEAN_MANUSCRIPT.md`](paper/HALF1_LEAN_MANUSCRIPT.md) (`Modules 98–103`, `No-Go #12`–`#27` + `Meta-No-Go (Track Q)`).
7. **SRS Line Closure & Manuscript (`Stages 12–15`)**: [`theory/srs_stages12_15/43C_SRS_LINE_CLOSURE.md`](theory/srs_stages12_15/43C_SRS_LINE_CLOSURE.md) & [`paper/SRS_LEAN_MANUSCRIPT.md`](paper/SRS_LEAN_MANUSCRIPT.md) (`Modules 84–97`, `34/34` YAH targets certified, `494` DRAT `UNSAT` proofs, `No-Go #7`–`#11`).
8. **Stage 1–11 Consolidated Report, Chinese Executive Summary, Handoff & Ledger**: [`paper/COLLATZ_RESEARCH_REPORT.md`](paper/COLLATZ_RESEARCH_REPORT.md), [`paper/SUMMARY_ZH.md`](paper/SUMMARY_ZH.md), [`AI_HANDOFF.md`](AI_HANDOFF.md), [`LONG_TERM_TASKS.md`](LONG_TERM_TASKS.md), [`theory/core/39_CLAIMS_LEDGER.md`](theory/core/39_CLAIMS_LEDGER.md), & [`theory/core/graveyard.md`](theory/core/graveyard.md).

---

## Directory Architecture (Organized Stage 26 Layout)

> `lean/` paths are preserved strictly untouched to maintain Lean kernel replay & `39_CLAIMS_LEDGER.md` line-number immutability. Both `theory/` and `lab/` follow a mirrored stage/research-line hierarchy.

```text
E:\CollatzResearch\
├── README.md                                  # Workspace overview & primary entry points
├── FILE_CATALOG.md                            # Complete clickable catalog of all 1,150+ tracked files
├── REPRODUCE.md                               # Stage 26 reproducibility & verification handbook
├── AI_HANDOFF.md                              # Cross-session self-contained research dossier
├── LONG_TERM_TASKS.md                         # Master milestone board & research task ledger
├── paper/                                     # 5 consolidated manuscripts & Chinese summary
│   ├── HALF2_LEAN_MANUSCRIPT.md               # Final Half-II Monograph (Stages 1–26, Modules 104–117)
│   ├── HALF1_LEAN_MANUSCRIPT.md               # Half-I Manuscript (Stages 16–18, Modules 98–103)
│   ├── SRS_LEAN_MANUSCRIPT.md                 # SRS Line Manuscript (Stages 12–15, Modules 84–97)
│   ├── COLLATZ_RESEARCH_REPORT.md             # Stages 1–11 Consolidated English Technical Report
│   └── SUMMARY_ZH.md                          # Chinese Executive Summary (Stages 1–26)
├── literature/                                # Primary external literature
│   └── Knight2023_HAL_high_cycles.pdf
├── lean/                                      # Pure-Init Lean 4.14.0 library (untouched layout)
│   ├── lean-toolchain                         # leanprover/lean4:v4.14.0
│   ├── lakefile.toml                          # Zero-Mathlib Lake configuration
│   ├── CollatzResearch.lean                   # Root aggregator importing all 117/117 modules
│   ├── MainResults.lean                       # Standalone 91-headline facade (#1–#91) + #print axioms
│   ├── CollatzResearch/                       # 117 official pure-Init modules (215,409 LOC)
│   ├── Benchmarks/                            # 4 standalone benchmarks (Steiner, Simons2Cycle, CoupledDescent/*)
│   └── Replay/ReplayCheck.lean                # Independent C++ kernel replay driver (trustLevel := 0)
├── theory/                                    # 186 research documents across 9 thematic directories
│   ├── core/                                  # 9 living governance docs (Manifesto, Ledger, Reopen, Graveyard, ...)
│   ├── audits/                                # 11 independent audits & Stage 11 review log
│   ├── phase1_rounds01_33/                    # 23 Phase-1 campaign reports (Rounds 1–33)
│   ├── stages02_10_barriers/                  # 20 Stages 2–10 reports (R-Shrinking, Measure-Zero, Set E)
│   ├── srs_stages12_15/                       # 19 Stages 12–15 SRS line docs (Closed)
│   ├── half1_stages16_18/                     # 34 Stages 16–18 Half-I tracks & verdicts (Frozen)
│   ├── half2_stages19_21/                     # 32 Stages 19–21 Half-II Christoffel, Knight, T4, CDE & F_A/F_B
│   ├── half2_stages22_26/                     # 24 Stages 22–26 Generic Freeze, T5/T6, F_D & Full-Entropy F_C
│   └── archive/                               # 14 archived Stage 16–21 drafts & applied patch files
└── lab/                                       # 126 active Python/Z3 scripts + srs/ + archive/
    ├── core/                                  # 4 core tools (repo_stats, claims_ledger_check, kernel_replay_check, litmus)
    ├── gates/                                 # 6 adversarial gates (reopen_gate, stage16–19, stage22_generic_gate)
    ├── phase1_rounds/                         # 28 Phase-1 probes (bernstein_lab, tool3_probe, round2–34)
    ├── stages02_10_barriers/                  # 22 Stages 2–10 red-team & barrier/set-E scripts
    ├── srs/                                   # 40 SRS scripts/runlogs + proofs/ (578 files incl. 494 .drat)
    ├── half1_stages16_18/                     # 26 Stages 16–18 Half-I track & red-team scripts
    ├── half2_stages19_21/                     # 22 Stages 19–21 Half-II track, CDE & red-team scripts
    ├── half2_stages22_26/                     # 18 Stages 22–26 generic, T5/T6, F_D, F_C & red-team scripts
    └── archive/                               # 3 archived historical scripts (stage8_redteam_audit, coupled_descent_*)
```

---

## Quick Verification Commands

In Windows PowerShell 5.1 (prepend `%USERPROFILE%\.elan\bin` to `PATH`):

```powershell
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
Set-Location E:\CollatzResearch\lean
lake build
lake env lean MainResults.lean

Set-Location E:\CollatzResearch
python lab/core/repo_stats.py
python lab/core/claims_ledger_check.py
python lab/gates/reopen_gate.py --selftest
python lab/gates/stage18_half1_gate.py --selftest
python lab/gates/stage19_half2_gate.py --selftest
python lab/gates/stage22_generic_gate.py --selftest
python lab/half2_stages22_26/stage26_redteam.py
```

Full commands, standalone benchmarks, C++ kernel replay (`lab/core/kernel_replay_check.py`), and measured serial telemetry are documented in [`REPRODUCE.md`](REPRODUCE.md).

---

## Core Research Principles

1. **Zero Self-Deception**: Every claimed theorem must compile under pure-`Init` **Lean 4 (`v4.14.0`)** with zero `sorry`, zero custom axioms (`#print axioms ⊆ {propext, Classical.choice, Quot.sound}`), zero `native_decide`, and zero Mathlib shortcuts.
2. **Confront Fundamental Obstructions**: Formalize exact No-Go barriers (`No-Go #1`–`#39`, Archival `#40`) alongside positive structural exclusions, distinguishing `缩小 R` (strictly narrowing remaining counterexamples), `描述 R` (necessary conditions / equivalences), and `No-Go` results.
3. **Falsify Before Formalizing**: Every new candidate mechanism must survive the adversarial witness suites and reopen gates (`lab/core/litmus.py`, `lab/gates/reopen_gate.py`, `lab/gates/stage18_half1_gate.py`, `lab/gates/stage19_half2_gate.py`, `lab/gates/stage22_generic_gate.py`) covering $3n-1$, $5n+1$, $\mathbb{Q} \cap \mathbb{Z}_{(2)}$, and `GenericPool` controls; refuted ideas are logged in [`theory/core/graveyard.md`](theory/core/graveyard.md).

## Toolchain Status

- **Lean 4**: `v4.14.0` (`elan 4.4.0` / `Lake 5.0.0`), zero errors / zero warnings across all `117` modules + `MainResults.lean` + `4` benchmarks.
- **Python 3.12**: Ready (`numpy`, `z3-solver`), all active scripts organized into `lab/<group>/` and runnable directly from `E:\CollatzResearch`.
- **Git**: Cleanly versioned on `master`.
