# Reviewer & Artifact Reproducibility Guide (`ARTIFACT_README.md`)

> **Paper Scope (`Mode = 1B`)**: *Beyond Christoffel High Cycles: Metric Balls, the Complexity--Deficit Full-Critical-Entropy Limit, Bilinear Counting Density, and an Obstruction Hierarchy for Collatz Cycles* (`main.tex` / `main.pdf`).
> **Honesty Boundary**: The Collatz conjecture, Half~I, and Half~II remain unproven; this artifact does not prove them.
> **Trusted Code Base**: Pure-`Init` Lean `v4.14.0` (`lean/lean-toolchain`: `leanprover/lean4:v4.14.0`), zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.

---

## 1. Prerequisites & Verified Environment

| Component | Verified Version | Check Command |
| :--- | :--- | :--- |
| **Lean 4** | `v4.14.0` (commit `410fab728470`, Release) | `lean --version` |
| **Lake** | `5.0.0-410fab7` | `lake --version` |
| **Python** | `3.12.9` | `python --version` |
| **Z3 Python** | `z3-solver` (optional; used by `stage26_redteam.py` & `stage26_cylinder_probe.py`) | `python -c "import z3; print(z3.get_version_string())"` |
| **TeX Engine** | TeX Live `2026` (`pdflatex` + `bibtex`, or `latexmk`) | `pdflatex --version` |

On Windows PowerShell 5.1, prepend `%USERPROFILE%\.elan\bin` to `PATH` in a fresh shell:

```powershell
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
```

*(Note: Windows PowerShell 5.1 does not support `&&`; separate sequential commands with `;` and inspect `$LASTEXITCODE`.)*

---

## 2. Minimal Verification Commands (Repository Root `E:\CollatzResearch`)

All commands below point directly to the Stage 26 hierarchical directory layout (`lean/`, `lab/core/`, `lab/gates/`, `lab/half2_stages22_26/`).

### 2.1 Compile Pure-`Init` Lean 4 Library & Verify Headline Axioms (~15 s warm)

```powershell
Set-Location E:\CollatzResearch\lean
lake build
lake env lean MainResults.lean
```

- **Expected `lake build`**: `Build completed successfully.` (`0` errors, `0` warnings, exit `0`, compiling all `119` modules including the `12` paper modules `#104–#113, #117, #119`).
- **Expected `lake env lean MainResults.lean`**: prints `91` `#print axioms` lines (`MainResults #49–#81, #90–#91` correspond to the `35` headline theorems in `MainResults.lean`, complemented by `25` public theorems in Module `#119` `Stage27SharpEntropyAndLMN.lean`), every one strictly within `[propext, Classical.choice, Quot.sound]`, exit `0`.

### 2.2 Repository Statistics, Zero-Forbidden-Token Scan & Claims Ledger (~45 s)

```powershell
Set-Location E:\CollatzResearch
python lab/core/repo_stats.py
python lab/core/claims_ledger_check.py
```

- **Expected `repo_stats.py`**: `119/119` imported modules (`223,129` module LOC / `223,248` total Lean LOC; 12-module paper subtotal `48,438` LOC, `325` `PubThm`, `1,223` `PrivThm`, `1,548` `TotThm`, `143` `PubDef`), `0` forbidden tokens (`sorry`, `admit`, `native_decide`, `axiom`, `sorryAx`, `ofReduceBool`, `Mathlib`), exit `0`.
- **Expected `claims_ledger_check.py`**: `PASS` across all `158` rows (`C01`–`C151`) and `566` Lean theorem declarations via live `lake env lean` checks, exit `0`.

### 2.3 Adversarial Generic Freeze Gate & Stage 26 Red-Team / Subexponential Audits (~40 s)

```powershell
Set-Location E:\CollatzResearch
python lab/gates/stage22_generic_gate.py --selftest
python lab/half2_stages22_26/stage26_subexp_audit.py
python lab/half2_stages22_26/stage26_redteam.py
```

- **`stage22_generic_gate.py --selftest`**: verifies the `27` control witnesses (`3n-1`, `5n+1`, $\mathbb{Q}\cap\mathbb{Z}_{(2)}$) and `21` SHA-256 high-entropy `GenericPool` witnesses enforcing the Half-II Generic Pointwise Sweep Freeze (`exit 0`).
- **`stage26_subexp_audit.py`** *(the companion exact-arithmetic audit script cited in Section 9)*: reproduces every exact integer cutoff in Section 9 / Table 3 (`LMN 1995 C=20`, `Laurent 2008 C=21/25/29`, sensitivity grid `C ∈ {18, 20, 25, 36}`, seamless vs. finite-gap vs. $\mathcal{F}_A(Y_{16})$ permanent breakdown, `5/5 PASS`, `exit 0`).
- **`stage26_redteam.py`**: independent blind-box `G1`–`G5` audit of `#117` ($\mathcal{F}_C$), `54B`, and repository consistency (`G1`–`G5 ALL PASS`, `exit 0`).

### 2.4 Full From-Scratch Lean 4.14.0 C++ Kernel Replay (~16–20 min, Optional Deep Audit)

```powershell
Set-Location E:\CollatzResearch
python lab/core/kernel_replay_check.py
```

- Replays all `342` modules (`121` project modules including Module `#119` `Stage27SharpEntropyAndLMN`'s `224` safe constants; `17,926` project-safe / `37,818` total safe constants) from `mkEmptyEnvironment` through Lean `v4.14.0`'s C++ kernel with `debug.skipKernelTC := false`, `trustLevel := 0`, and `maxHeartbeats := 0`, verifying `0` custom axioms, `0` opaques, `0` static hygiene hits across `125` proof/library files, and all `91` `MainResults` headlines (`wall_sec ≈ 1004 s`, `cpu_sec ≈ 1087 s`). *(Note: replays through Lean's official C++ kernel, distinct from third-party checkers such as `lean4lean` or `nanoda_lib`.)*

---

## 3. Rebuilding the Paper PDF & Checking Paper-to-Lean Consistency

From `E:\CollatzResearch\paper\paper1_half2_arxiv\`:

```powershell
Set-Location E:\CollatzResearch\paper\paper1_half2_arxiv
python verify_paper.py
pdflatex -interaction=nonstopmode -halt-on-error main.tex
bibtex main
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

- **`verify_paper.py`**: checks that every `\leanref{file:line}{decl}` in `main.tex` resolves to an actual Lean declaration within `±2` lines in `E:\CollatzResearch\lean\`, verifies `0` undefined/orphan BibTeX citations, `0` unresolved `\ref`/`\eqref`/`\cref` labels, `0` banned exaggeration words, `0` leaked internal repository tags outside `\leanref` and Table 4 module filenames, and exact constant alignment with `MainResults.lean`.
- **Expected PDF build**: generates `main.pdf` with `0` LaTeX errors, `0` BibTeX errors, `0` undefined citations/references, and `0` severe overfull boxes.
