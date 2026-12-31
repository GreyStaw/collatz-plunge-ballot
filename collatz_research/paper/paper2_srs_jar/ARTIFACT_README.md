# Reviewer Reproduction Package (`ARTIFACT_README.md`)

One-click verification handbook for the formal paper [`main.tex`](main.tex) (*Pure-`Init` Lean 4 Certification, 2-Adic and Shadowing Barriers, Boundary-Aware Architectures, and Pre-Registered Evaluation for Collatz String Rewriting*).

> **Honesty Boundary**: The Collatz conjecture, `T_rules`, and all `7/7` YAH23-open subsystems remain unproven; this artifact does not prove them. All **`15`** SRS Lean modules (`Modules #84–#97` plus `#118` `Stage15YAHClosure`) compile strictly in **pure-`Init` Lean `v4.14.0`** with zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, and axioms strictly inside `{propext, Classical.choice, Quot.sound}`, certifying **all `34/34` YAH23-proved targets inside the Lean 4 kernel**.

---

## 1. Tested Environment & Prerequisites

| Component | Tested Version | Notes |
| :--- | :--- | :--- |
| **Lean 4 / Lake** | `leanprover/lean4:v4.14.0` (`Lake 5.0.0`, `elan 4.4.0`) | Zero Mathlib (`lean/lakefile.toml`) |
| **Python** | `Python 3.12.9` | Packages: `pysat`, `z3-solver`, `psutil` |
| **LaTeX** | `TeX Live 2026` (`pdflatex`, `bibtex`) | Compiles `main.tex` -> `main.pdf` cleanly with standard `article` class |
| **Optional DRAT Checker** | `drat-trim` (Wetzler–Heule–Hunt 2014) | Independent verification of the `494` `.drat` `UNSAT` proofs |

In Windows PowerShell 5.1, prepend `%USERPROFILE%\.elan\bin` before invoking `lean`, `lake`, or `claims_ledger_check.py`:

```powershell
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
```

---

## 2. Step-by-Step Verification Commands

All commands below execute from the repository root (`E:\CollatzResearch`) unless noted otherwise.

### Step A — Pure-`Init` Lean 4 Build & Axiom Audit (`15` SRS Modules)

To build the full repository (all `118` official pure-`Init` modules including the `15` SRS modules):

```powershell
Set-Location E:\CollatzResearch\lean
lake build
```

To verify only the `15` SRS modules directly:

```powershell
Set-Location E:\CollatzResearch\lean
lake build CollatzResearch.SRSCore CollatzResearch.MatrixInterpretation CollatzResearch.CollatzSRS CollatzResearch.Stage12Certificates CollatzResearch.Stage13NewCerts CollatzResearch.Stage13Visitation CollatzResearch.Stage13HumanProofs CollatzResearch.Stage13Certificates CollatzResearch.Stage14RationalCycles CollatzResearch.Stage14LeftFiniteness CollatzResearch.Stage14LadderCerts CollatzResearch.Stage14Obstructions CollatzResearch.Stage15BoundaryTheory CollatzResearch.Stage15BoundaryCerts CollatzResearch.Stage15YAHClosure
```

To regenerate `lean/CollatzResearch/Stage15YAHClosure.lean` from `lab/srs/proofs/track_c_results.json` (re-checking every exported proof step via `lab/srs/checker.py`):

```powershell
Set-Location E:\CollatzResearch
python lab/srs/export_s15_yah_closure.py
```

### Step B — Repository Statistics, Core vs. Certificate LOC Split & Claims Ledger

```powershell
Set-Location E:\CollatzResearch
python lab/core/repo_stats.py
python paper/paper2_srs_jar/srs_loc_breakdown.py
python lab/core/claims_ledger_check.py
```

Expected highlights:
- `repo_stats.py`: The `15` SRS modules (`#84–#97` and `#118`) sum to **`43,332` LOC, `970` `PubThm`, `1,016` `PrivThm`, `1,986` `TotThm`, `1,185` `PubDef`**, with **`0` forbidden tokens** (`sorry`, `admit`, `native_decide`, `axiom`, `sorryAx`, `ofReduceBool`, `Mathlib`) across all `118` repository modules.
- `srs_loc_breakdown.py`: Deterministic declaration-level split of the `15` SRS modules into **`33,464` Core Meta-Theory / Verification Engine LOC (`77.2%`)** vs. **`9,868` Exported Certificate Data & Chain Plumbing LOC (`22.8%`)**.
  - *Split criterion*: Ten modules (`SRSCore`, `MatrixInterpretation`, `CollatzSRS`, `Stage13NewCerts`, `Stage13Visitation`, `Stage13HumanProofs`, `Stage14RationalCycles`, `Stage14LeftFiniteness`, `Stage14Obstructions`, `Stage15BoundaryTheory`) are 100% hand-written meta-theory/engine (`24,990` LOC). Across the five certificate-carrying modules (`Stage12Certificates`, `Stage13Certificates`, `Stage14LadderCerts`, `Stage15BoundaryCerts`, `Stage15YAHClosure`), declarations encoding SAT/SMT-exported matrices, automata, modular rank tables, or automated chain-export steps are counted as *Cert LOC* (`9,868` LOC), whereas soundness checkers, arithmetic bridges, obstruction proofs, and universal escape proofs are counted as *Core LOC* (`8,474` LOC).
- `claims_ledger_check.py`: Verifies ledger entries (`C41`–`C71` covering Stages 12–15, plus all repository claims) via `lake env lean` and confirms `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`.

### Step C — SRS Self-Tests & Acceptance Suites

```powershell
Set-Location E:\CollatzResearch
python -m lab.srs.selftest
python -m unittest lab.srs.test_acceptance lab.srs.test_acceptance_s14 lab.srs.test_acceptance_s15
```

What these suites check:
- `lab.srs.selftest`: Exact SRS simulation, adversarial control rejection (`TMinus_SRS`, `FiveNPlus1_SRS`, `ThreeNPlus5_SRS`), independent exact-arithmetic re-checking (`checker.py`, `r3_checker.py`, `s15_checker.py`), forged-certificate rejection across `Nat`/`Arctic`/`AZ`/`BlockTri*`/`B1`/`B2`/`B3`, and `TestRepairRegressions`.
- `lab.srs.test_acceptance`, `test_acceptance_s14`, `test_acceptance_s15`: End-to-end verification of archived data schemas, DRAT proof headers/empty clauses, ladder/spectra/ablation telemetry, pre-registration commit (`796361050c2088cf3ec965575f83fe5b2786ca83`), boundary-theory Lean modules, and deep campaign JSON (`s15_r4_results.json`).

> **Note on Pre-Registration Git Timestamp Test**: If the repository has an uncommitted `git mv` moving `theory/43P_PREREGISTRATION.md` to `theory/srs_stages12_15/43P_PREREGISTRATION.md`, `test_preregistration_commit_precedes_every_r1_start_ts` in `test_acceptance_s15` queries the old path until committed. Reviewers can inspect the original immutable pre-registration commit directly with:
> ```powershell
> git log --format="%H %cI" HEAD -- theory/43P_PREREGISTRATION.md
> ```
> Expected output includes commit `796361050c2088cf3ec965575f83fe5b2786ca83` at `2026-12-07T06:26:03Z` (strictly before `min(start_ts) = 2026-12-07T13:35:18Z` in `lab/srs/proofs/s15_r1_results.json`).

### Step D — Independent Verification of the `494` Exact DRAT `UNSAT` Proofs (`21.49 MB`)

The `494` conflict-unbounded `Cadical195` DRAT `UNSAT` proofs (`Barrier 5a`) are stored at:
- **Core `T` / encodings / controls**: `lab/srs/proofs/proof_*.drat` (`148` files, `12,972,992` bytes), indexed in `lab/srs/proofs/track_ef_results.json`.
- **YAH-open / `VT(X)` / controls**: `lab/srs/proofs/s13_drat/*.drat` (`346` files, `8,516,310` bytes, `584,795` lines), indexed in `lab/srs/proofs/s13_track_e_results.json`.

To verify file counts, exact byte totals, and presence of the derived empty clause `0` on all `494/494` files:

```powershell
Set-Location E:\CollatzResearch
python paper/paper2_srs_jar/verify_paper2_srs.py
```

Each `.drat` proof is emitted in standard text DRAT format and can additionally be re-checked against its corresponding regenerated DIMACS CNF formula using `drat-trim` (`drat-trim formula.cnf proof.drat`).

### Step E — Paper Cross-Audit & PDF Compilation

```powershell
Set-Location E:\CollatzResearch
python paper/paper2_srs_jar/verify_paper2_srs.py

Set-Location E:\CollatzResearch\paper\paper2_srs_jar
pdflatex -interaction=nonstopmode main.tex
bibtex main
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

`verify_paper2_srs.py` checks:
1. Every `\leanref{File.lean:line}{decl}` in `main.tex` and every Lean anchor in `THEOREM_MAP.md` matches an exact Lean declaration on disk (within `±2` lines).
2. Every `\cite{...}` matches an entry in `refs.bib` (`28` entries) and every `\ref`/`\Cref` links to a defined `\label`.
3. Exact 1-to-1 numeric parity between `main.tex` and `s15_r1_results.json`, `s15_r4_results.json`, `s14_obstruction_spectra.json`, `repo_stats.py` (`15` SRS modules), `srs_loc_breakdown.py` (`33,464` Core / `9,868` Cert LOC), and the `494` `.drat` files on disk.
4. Zero banned exaggeration terms and zero leaked internal engineering log identifiers in `main.tex`.

---

## 3. File Manifest (`paper/paper2_srs_jar/`)

| File | Role |
| :--- | :--- |
| `main.tex` / `main.pdf` | Full *JAR*/arXiv-ready LaTeX manuscript and compiled PDF |
| `refs.bib` | `28` primary-verified BibTeX references |
| `THEOREM_MAP.md` | `Barrier 1–5` provenance crosswalk & 1-to-1 mapping: LaTeX ↔ Lean ↔ `#print axioms` ↔ Claims Ledger |
| `ARTIFACT_README.md` | This reviewer reproduction guide |
| `srs_loc_breakdown.py` | Reproducible declaration-level Core vs. Exported Certificate LOC analyzer (`15` SRS modules) |
| `verify_paper2_srs.py` | Automated cross-audit script checking `\leanref`, citations, JSON/DRAT/LOC parity, de-jargonization, and prose hygiene |
| `REFEREE_SELF_AUDIT.md` | Blind-review checklist, compilation report, and live test results |
