# Reproducibility Guide (`REPRODUCE.md` — Stage 26 Consolidated Edition)

> **Scope**: Exact toolchain setup, verification commands, expected outputs, and measured runtimes for `E:\CollatzResearch` at **Stage 26 completion** (`117` official pure-`Init` Lean `v4.14.0` modules, `4` standalone benchmark files, `lean/MainResults.lean` exporting `91` headline theorems, machine-checked `theory/core/39_CLAIMS_LEDGER.md`, independent C++ kernel replay `lab/core/kernel_replay_check.py`, `4` adversarial reopen/generic gates, and the Stage 26 Python/Z3 verification suite).  
> **Honesty Boundary**: **The Collatz conjecture remains unproven; Half I and Half II remain unproven; this repository does not prove them.** Every Lean check below runs in pure Lean 4 `Init` (zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).

---

## 1. Environment & Toolchain Versions

Verified on Windows 11 / Windows PowerShell 5.1 (`E:\CollatzResearch`):

| Component | Version / Output | Verification Command |
| :--- | :--- | :--- |
| **Lean 4** | `Lean (version 4.14.0, x86_64-w64-windows-gnu, commit 410fab728470, Release)` (`lean/lean-toolchain`: `leanprover/lean4:v4.14.0`) | `lean --version` |
| **Lake** | `Lake version 5.0.0-410fab7 (Lean version 4.14.0)` | `lake --version` |
| **Elan** | `elan 4.4.0` | `elan --version` |
| **Python** | `Python 3.12.9` | `python --version` |
| **Z3 Python** | `z3-solver` (`python -c "import z3; print(z3.get_version_string())"`) | `python -c "import z3; print(z3.get_version_string())"` |

### Windows PowerShell 5.1 PATH Setup

In a fresh PowerShell 5.1 session, prepend `%USERPROFILE%\.elan\bin` before invoking `lean`, `lake`, or scripts that shell out to `lake env lean` (`lab/core/claims_ledger_check.py`, `lab/core/kernel_replay_check.py`, `lab/half2_stages22_26/stage26_redteam.py`):

```powershell
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
```

*(Note: Windows PowerShell 5.1 does not support `&&` or `||`; chain commands with `;` and check `$LASTEXITCODE`.)*

---

## 2. Core Stage 26 Lean 4 Verification Commands

### 2.1 Full Pure-`Init` Lean Library Build (`lake build`)

```powershell
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
Set-Location E:\CollatzResearch\lean
lake build
```

- **Scope**: Compiles all **`117` official modules** (`lean/CollatzResearch/*.lean`, `#1` `Core.lean` through `#117` `Stage26FullEntropyFamilyC.lean`) imported via `lean/CollatzResearch.lean`.
- **Expected output**: `Build completed successfully.` (`0` errors, `0` warnings, exit `0`).
- **Measured runtime**: warm incremental `lake build` `< 1.0s` (clean build of `#117` `Stage26FullEntropyFamilyC.lean` alone: `~54s`; see Section 6 telemetry table for exact Stage 26 measurements).

### 2.2 Standalone Headline Entry Point (`lean/MainResults.lean`)

`lean/MainResults.lean` (`MainResults`) is a standalone facade (**not** imported into `lean/CollatzResearch.lean`) re-exporting all **`91` headline theorems (`#1`–`#91`)** across Stages 1–26 (Tier 1 unconditional and Tier 2 conditional on explicit `Log23IrrationalityMeasure 14 458`), ending with `#print axioms` for every headline (`:2255–:2345`).

```powershell
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
Set-Location E:\CollatzResearch\lean
lake env lean MainResults.lean
```

- **Expected output**: `91` axiom-audit lines (`'MainResults.main_...' depends on axioms: [...]`), `0` errors, `0` warnings, exit `0`.
  - Every headline lies strictly within `{propext, Classical.choice, Quot.sound}`;
  - Constructive `[propext, Quot.sound]` headlines include `#1`, `#2`, `#5`, `#32`, `#33`, `#36`, `#38`, and Stage 25 `#82`–`#85`;
  - Stage 26 `#90` (`main_theorem_familyC_unconditional_below`, Tier 1) and `#91` (`main_theorem_familyC_full_critical_entropy_exclusion`, Tier 2 `Log23IrrationalityMeasure 14 458`) both depend only on `[propext, Classical.choice, Quot.sound]`.
- **Measured runtime**: `~13–18s` (see Section 6).

### 2.3 Four Standalone Benchmark Formalizations (`lean/Benchmarks/`)

The `4` benchmark files under `lean/Benchmarks/` are intentionally standalone (not imported into `lean/CollatzResearch.lean` or `lean/MainResults.lean`):

```powershell
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
Set-Location E:\CollatzResearch\lean
lake env lean Benchmarks/Steiner.lean
lake env lean Benchmarks/Simons2Cycle.lean
lake env lean Benchmarks/CoupledDescent/CoupledDescentCert.lean
lake env lean Benchmarks/CoupledDescent/CoupledDescentThreshold.lean
```

- **Scope & Expected Output**: Silent exit `0` (`0` errors, `0` warnings):
  1. `Benchmarks/Steiner.lean` (`217` LOC): Steiner (1977) 1-block cycle exclusion (`CollatzBenchmarks`).
  2. `Benchmarks/Simons2Cycle.lean` (`901` LOC): Simons (2005) 2-block cycle exclusion (`CollatzBenchmarks`).
  3. `Benchmarks/CoupledDescent/CoupledDescentCert.lean` (`1,856` LOC): Terras mod-$2^N$ first-descent certificate benchmark (`[propext, Quot.sound]`, `不缩小 R`).
  4. `Benchmarks/CoupledDescent/CoupledDescentThreshold.lean` (`1,144` LOC): Coupled-descent threshold benchmark (`[propext, Quot.sound]`, `不缩小 R`).

---

## 3. Repository Statistics, Claims Ledger & Independent Kernel Replay

All commands in Sections 3–5 run from `E:\CollatzResearch` (with `$env:PATH` prepended as in Section 1).

### 3.1 Repository Statistics & Hygiene Scan (`lab/core/repo_stats.py`)

```powershell
Set-Location E:\CollatzResearch
python lab/core/repo_stats.py
```

- **Expected output (Stage 26 Final)**:
  - `Lean modules (lean/CollatzResearch/*.lean): 117` (`117/117` imported in `CollatzResearch.lean`, `118` `.lean` files incl. root, `Missing on disk: [] | Unimported: []`)
  - `Modules 1-117`: **`215,409` module LOC** (`215,526` total Lean LOC incl. `CollatzResearch.lean`), **`2,453` `PubThm`**, **`5,167` `PrivThm`**, **`7,620` `TotThm`**, **`1,830` `PubDef`**
  - `Python script count`: **`126`** active scripts across `lab/{core,gates,phase1_rounds,stages02_10_barriers,half1_stages16_18,half2_stages19_21,half2_stages22_26}/` (**`94,872` LOC**, excl. `lab/archive/` and `lab/srs/`)
  - `Forbidden token hits (sorry/admit/native_decide/axiom/sorryAx/ofReduceBool/Mathlib): 0`
  - Exit code `0`.

### 3.2 Machine-Checked Claims Ledger (`lab/core/claims_ledger_check.py`)

```powershell
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
Set-Location E:\CollatzResearch
python lab/core/claims_ledger_check.py
```

- **Scope**: Parses every row (`C01`–`C151`, total lines `<= 185 <= 200`) in `theory/core/39_CLAIMS_LEDGER.md`, validates `±3`-line declaration offsets, checks Tier-2 explicit `Log23IrrationalityMeasure 14 458` signatures, compiles temporary `.lean` check files outside the repo via `lake env lean`, and verifies exact `#print axioms` matches and `0` forbidden tokens.
- **Expected output**: `PASS: All <N> Lean theorems verified via lake env lean; 0 forbidden tokens; all axioms within ['Classical.choice', 'Quot.sound', 'propext'].` (exit `0`).

### 3.3 Full Independent Lean 4.14.0 C++ Kernel Replay (`lab/core/kernel_replay_check.py`)

```powershell
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
Set-Location E:\CollatzResearch
python lab/core/kernel_replay_check.py
```

- **Scope**: Runs the repo-wide static security/hygiene scan, compiles `MainResults.lean` and `lean/Replay/ReplayCheck.lean` in an isolated temp directory, and replays every safe constant from `mkEmptyEnvironment` through the Lean `v4.14.0` C++ kernel (`Environment.addDecl`, `debug.skipKernelTC := false`, `trustLevel := 0`, `maxHeartbeats := 0`), confirming `0` custom axioms, `0` `opaque`s, and all `91` `MainResults.main_*` headlines.
- **Approximate runtime**: `~16–22 minutes` (exact measured Stage 26 `wall_sec`, `cpu_sec`, module/constant counts in Section 6).

---

## 4. Mandatory Reopen & Adversarial Gates (`--selftest`)

| Command | Scope & Expected Pass Signal |
| :--- | :--- |
| `python lab/gates/reopen_gate.py --selftest` | `22` exact-arithmetic witness cases (`O1`/`O2`, `3n-1`, `5n+1`, `Q ∩ Z_(2)`, `Comp5Minus`, B3 sparse sets) + worked-example rejections (`REOPEN GATE SELFTEST PASSED`, exit `0`) |
| `python lab/gates/stage18_half1_gate.py --selftest` | Half-I freeze gate (`theory/half1_stages16_18/46D_HALF1_STRATEGIC_MEMO.md`, `W1`–`W6` obstructions & controls, exit `0`) |
| `python lab/gates/stage19_half2_gate.py --selftest` | Half-II `O1.x` + `H19.1`–`H19.5` + `21` Stage 19 control witnesses (exit `0`) |
| `python lab/gates/stage22_generic_gate.py --selftest` | Half-II generic freeze gate (`theory/half2_stages22_26/51D_HALF2_GENERIC_FREEZE.md`, `27` controls + `21` SHA-256 `GenericPool` + `O1.1`–`O1.4` + `9` ref evaluations, exit `0`) |

---

## 5. Stage 26 Verification & Audit Scripts (`workers <= 14`)

| Command | Track & Scope | Expected Pass Signal |
| :--- | :--- | :--- |
| `python lab/half2_stages22_26/stage26_spec_check.py` | Wave 0 (`#117` spec): exhaustive `M ∈ [2, 14]` discrete martingale & corridor theorem, `blockTargetWeight`, `deficitMinus <= 4K + 10`, `cycComplexity < N`, Tier-1/Tier-2 cutoffs (`N >= 27,000`), `Theorem Ω.2c` upper bound, `stage19` & `stage22` gates (`0` false hits) | All checks `[PASS]` + `S13-D3` telemetry (exit `0`) |
| `python lab/half2_stages22_26/stage26_subexp_audit.py` | Track 26-B1 (Zero-Lean): LMN (1995) / Laurent (2008) exact base-2 constant conversion (`log A_1 = 1` floor, `C ∈ {18, 20, 25, 36}`), `12` seamless / `3` finite-gap / `FewPeaks` & `F_A(Y_{16})` obstructions, read-only Lean inventory (`51` files, `179` decls, `20` `MainResults`) | `5/5` checks `[PASS]` + `TELEMETRY:` (exit `0`) |
| `python lab/half2_stages22_26/stage26_cylinder_probe.py` | Track 26-B2 (Zero-Lean): Z3 exact 2D cylinder conservation (`W ∈ {6, 8, 12}`), Regime A/B/C trichotomy, multi-scale `N ∈ {100, 200, 485, 500}` closed-top near-returning trajectories, `0/5` candidates surviving `stage22_generic_gate.py` (Archival `No-Go #40`) | `0/5 candidates survived` + `S13-D3` telemetry (exit `0`) |
| `python lab/half2_stages22_26/stage26_redteam.py` | Wave 2 Blind-Box Red-Team (`G1`–`G5`): pure-`Init`/axiom/zero-Lean-B1/B2 hygiene, independent martingale/`F_C`/`subexp`/`cylinder` re-verification, `§4.6` triviality gate, exaggeration-word lint, monograph/REPRODUCE/ledger cross-checks | `G1`–`G5` `ALL PASS` + `S13-D3` telemetry (exit `0`) |

---

## 6. Stage 26 Measured Serial Telemetry (`S13-D3`, `workers = 1 <= 14`)

*(Final serial measurements from Stage 26 Wave 3 — exact match with `theory/half2_stages22_26/54_STAGE26_REPORT.md`.)*

| Check / Script | Exit | `wall_sec` | `cpu_sec` | Key Verified Output |
| :--- | :---: | ---: | ---: | :--- |
| `lake build` (`lean/`) | `0` | `0.283527` | — | `Build completed successfully.` (`117/117` modules, `0` err/warn) |
| `lake env lean MainResults.lean` | `0` | `12.969281` | — | `91/91` `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` |
| `Benchmarks/Steiner.lean` | `0` | `1.490619` | — | Standalone Steiner 1-cycle benchmark PASS |
| `Benchmarks/Simons2Cycle.lean` | `0` | `8.821117` | — | Standalone Simons 2-cycle benchmark PASS |
| `Benchmarks/CoupledDescent/CoupledDescentCert.lean` | `0` | `10.790145` | — | Standalone CoupledDescent cert benchmark PASS |
| `Benchmarks/CoupledDescent/CoupledDescentThreshold.lean` | `0` | `6.652121` | — | Standalone CoupledDescent threshold benchmark PASS |
| `python lab/core/repo_stats.py` | `0` | `2.670256` | — | `117/117` mods (`215,409`/`215,526` LOC), `126` py, `0` forbidden |
| `python lab/core/claims_ledger_check.py` | `0` | `43.604422` | — | `158` rows (`185 <= 200` lines), `566` Lean thms clean |
| `python lab/gates/reopen_gate.py --selftest` | `0` | `2.081132` | — | `22` witness cases + worked examples PASS |
| `python lab/gates/stage18_half1_gate.py --selftest` | `0` | `4.131982` | `3.843750` | Half-I freeze gate (`W1`–`W6`, 7 errata) PASS |
| `python lab/gates/stage19_half2_gate.py --selftest` | `0` | `5.280249` | `5.046875` | Half-II Stage 19 gate (`O1.x`, `H19.1`–`H19.5`, `21` witnesses) PASS |
| `python lab/gates/stage22_generic_gate.py --selftest` | `0` | `5.825976` | `5.531250` | `27` controls + `21` `GenericPool` + `9` refs PASS |
| `python lab/half2_stages22_26/stage26_spec_check.py` | `0` | `2.593116` | `2.343750` | `#117` spec, corridor, cutoffs, `Ω.2c`, `s19`/`s22` gates PASS |
| `python lab/half2_stages22_26/stage26_subexp_audit.py` | `0` | `3.726945` | `1.421875` | LMN/Laurent audit + `51` files / `179` decls / `20` `MainResults` PASS |
| `python lab/half2_stages22_26/stage26_cylinder_probe.py` | `0` | `4.948458` | `4.656250` | `0/5` 2D cylinder candidates survived (Archival `No-Go #40`) PASS |
| `python lab/half2_stages22_26/stage26_redteam.py` | `0` | `30.917783` | `1.906250` | Blind-box `G1`–`G5` ALL PASS |
| `python lab/core/kernel_replay_check.py` | `0` | `983.451664` | `1055.390625` | `replay_ms=951115`, `340` mods (`119` proj.), `17,436` proj. safe (`37,328` tot), `0` axioms, `0` opaques, `91` headlines (`#117` `11.590 s`, `MainResults` `0.084 s`) |

---

## 7. Historical Scripts & Archived Audits (`Stages 1–25`)

- **Core Litmus & Phase 1 / Stage 8–10 Checks**: `lab/core/litmus.py`, `lab/phase1_rounds/*.py`, and `lab/stages02_10_barriers/{stage8_barrier_suite,stage8_track{1..4}_probe,stage9_gap_checks,audit_stage9_sanity,stage10_seed_checks}.py` remain active and runnable from `E:\CollatzResearch`.
- **Stage 12–15 SRS Suite**: `lab/srs/*.py` (with `lab/srs/proofs/`) remains intact as package `lab.srs`.
- **Stage 16–25 Track, Spec & Red-Team Suites**: Organized under `lab/half1_stages16_18/`, `lab/half2_stages19_21/`, and `lab/half2_stages22_26/` (including `unconditional_cycle_obstructions_check.py` and `cycle_prefix_obstructions_check.py`).
- **Archived Scripts (`lab/archive/`)**: `lab/archive/stage8_redteam_audit.py` (Stage 8 root-path hardcoded gate) and `lab/archive/coupled_descent_{cert,threshold}_check.py` (paired with `lean/Benchmarks/CoupledDescent/`) are preserved for historical traceability and excluded from `lab/core/repo_stats.py`'s active script count.

---

## 8. Epistemic Honesty & Calibration Lint

Verify zero banned exaggeration terms and report length budgets across `paper/COLLATZ_RESEARCH_REPORT.md`, `paper/SUMMARY_ZH.md`, `paper/HALF2_LEAN_MANUSCRIPT.md`, and `theory/half2_stages22_26/54_STAGE26_REPORT.md`:

```powershell
Set-Location E:\CollatzResearch
python -c "from pathlib import Path; r = Path('paper/COLLATZ_RESEARCH_REPORT.md').read_text(encoding='utf-8'); s = Path('paper/SUMMARY_ZH.md').read_text(encoding='utf-8'); m = Path('paper/HALF2_LEAN_MANUSCRIPT.md').read_text(encoding='utf-8'); r26 = Path('theory/half2_stages22_26/54_STAGE26_REPORT.md').read_text(encoding='utf-8'); main = r.split('\n## Appendix', 1)[0]; banned = ['\u5f7b\u5e95','\u51b3\u5b9a\u6027','\u7ec8\u6781','\u66b4\u6da8','\u7a7f\u900f','break'+'through','decis'+'ive','resolv'+'es']; hits = [(n, w) for n, t in [('report', r), ('summary_zh', s), ('half2', m), ('s26', r26)] for w in banned if w in t.lower()]; assert len(main) <= 60000 and len(r26) <= 12000 and not hits, (len(main), len(r26), hits); print(f'OK: report_main={len(main)}/60000, summary_zh={len(s)}, s26_report={len(r26)}/12000, banned_hits=0')"
```
