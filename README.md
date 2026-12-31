# Reproducibility Package: Sub-Entropic Bounds for Collatz Orbits and Cycles

This folder contains the submission-ready AMS-LaTeX manuscript, compiled PDF,
standalone zero-dependency Python constant verification script, pure-`Init`
Lean 4 companion core, and full Lean 4 + Mathlib formalization for:

> **Sub-Entropic Bounds for Collatz Divergent Orbits and Cycles via
> Single-Shell Plunge Injections and an Elementary Ballot Closure**

- **Permanent Zenodo Archive (Concept DOI, all versions):** [https://doi.org/10.5281/zenodo.25672761](https://doi.org/10.5281/zenodo.25672761) (`v1.0.0`: [https://doi.org/10.5281/zenodo.25672762](https://doi.org/10.5281/zenodo.25672762))
- **GitHub Repository:** [https://github.com/GreyStaw/collatz-plunge-ballot](https://github.com/GreyStaw/collatz-plunge-ballot)
- **Author ORCID:** [https://orcid.org/0009-0000-6689-4332](https://orcid.org/0009-0000-6689-4332)

## Files

| File / Directory | Description |
| :--- | :--- |
| `paper2_plunge_ballot.tex` | Standard AMS-LaTeX (`amsart`) manuscript (pure ASCII TeX, 7 sections, Theorems 1.1, 1.3, 1.4, 1.5, 4.1, Corollary 1.2, Tables 1–5, 22 references). |
| `paper2_plunge_ballot.pdf` | Compiled PDF (TeX Live 2026 `pdflatex`, 0 errors, 0 undefined references, 0 overfull hboxes). |
| `verify_paper2_constants.py` | Zero-dependency Python 3.10+ verification script certifying every numerical constant, theorem bound, and Tables 1–4 + exact $\|S_q\|_{\mathrm{rms}}/\sqrt{C}$ in Table 5 using exact `int` and `fractions.Fraction` interval arithmetic (with floating-point DFT diagnostics for $L^1/q$ and $L^\infty/\sqrt{C}$ in Table 5 cross-checked against the exact integer Parseval identity). |
| `PlungeBijectionCore.lean` | Pure-`Init` Lean `v4.14.0` formalization (zero `Mathlib`, zero `sorry`, strictly `[propext, Quot.sound]`) checking the discrete positive-integer cores for odd $d \ge 1$: Lemma 2.2(i), forward Lemma 2.2(ii) + progression fiber bound, Lemma 2.3(i), Proposition 2.4 for general $T_d$-injective sets (divergent orbits and cycle unions), Theorem 1.4(i)–(ii) (period-$N$ realization/uniqueness & full-orbit coprimality under $D \nmid C(w)$), and Theorem 1.5(iii). |
| `full_formalization/` | Full Lean `v4.14.0` + Mathlib `v4.14.0` formalization of the entire paper (13 Lean files, 15,814 lines; 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms), covering every definition, lemma, proposition, theorem, corollary, remark, and explicit theorem constant across Sections 1–7 (with Rhin 1987 and Barina $2^{71}$ parameterized as explicit hypotheses). See [`full_formalization/README.md`](full_formalization/README.md). |

## Reproducing All Numerical Constants and Tables

No third-party Python packages are required (Python 3.10+ standard library only):

```bash
python verify_paper2_constants.py
```

Expected runtime: ~1–2 minutes, exiting with status `0` and certifying:

1. **Fundamental constants** ($\alpha = \log_3 2$, $H_2(\alpha)$, $\eta$, $\theta$, $p_L$, $\beta_* = 0.9862$, $\Sigma_{\mathrm{rev}} \le 4.752280$).
2. **Section 3 ballot constants** (Lemma 3.1 $C_{\mathrm{loc}} = 0.828221$, Lemma 3.2 $C_B^{\mathrm{fwd}} = 3.313138$, $C_B^{\mathrm{rev}} = 3.406394$ with full-grid base maxima $\le 1.37922$ and $\le 1.54348$, Proposition 3.3 $C_{\mathrm{bal}}(316) \le 146.3245$, $C_{\mathrm{bal}}(129) \le 147.3517$) and **Table 1** cross-check against exact integer ballot DP ($L \in [60, 300]$).
3. **Theorem 4.1 closure** (including explicit verification of `(C1)` $s_{\mathrm{rat}} < 1/4$, `(C2)` carry bound, and 40-subinterval supremum certification).
4. **Theorem 1.1 & Corollary 1.2** ($C_{\mathrm{H1}} = 523.800516 \le 523.8006$, $C_{\mathrm{occ}} \le 2179.1183$, pure-power $\le 14114.26$, super-$T^{1/H_2}$ growth prefactors $0.000306$ and $0.000017$, universal reciprocal sum $\le 44.097638$, Barina-conditioned $\le 3.956126 < 4$) and **Table 2** ($k = 1 \dots 320$).
5. **Theorem 1.3** ($C_{\mathrm{tail}} \le 644.1954$, $C_{\mathrm{odd}} \le 308.2746$, $C_{\mathrm{H2}} \le 6677.5203$, pure-power $\le 43250.64$, exact mod-$6$ shell density caps $e_k \le (2A_k+1)/3$ and $e_k^{\mathrm{odd}} \le (A_k+2)/3$ for $1 \le A_k \le 1000$, two-regime density constant $\le 18897.01$ with Regime-B bounds $< 7534$ / $< 7634$, exhaustive Robbins-floor verification on all $>10{,}000$ valid pairs $4 \le N \le 400$) and **Table 3** (representative scale parameters $\Lambda \in [2.5, 10^{3000}]$).
6. **Theorem 1.4** ($3x + D$ sharpness & prime-$D$ coprimality, zero recurrence violations across all cycles, shells, jumps $s$, and admissible horizons $L_k \in \{1, 2, 3, 4\}$) and **Table 4** (up to $(16, 10, D=6487)$, 497 primitive cycles).
7. **Theorem 1.5** (mod-$q$ Parseval--Hölder floor & exact CRT decoupling across 3,072 affine pairs and all 630 weight-6 CRT decoupling pairs) and **Table 5** (prime, composite $3367$, and smooth $9823 = 11 \cdot 19 \cdot 47$ divisors).

## Verifying the Pure-`Init` Lean 4 Companion File

Requires Lean `v4.14.0` (no `lake` dependencies or `Mathlib`):

```bash
lean PlungeBijectionCore.lean
```

Expected output: exits with code `0`, printing axioms strictly within `{propext, Quot.sound}` for all 16 flagship theorems (including reverse uniqueness `three_n_plus_D_cycle_unique` and full-orbit `∀ t` prime-$D$ coprimality `three_n_plus_D_cycle_coprime`).

## Verifying the Full Lean 4 + Mathlib Formalization

The `full_formalization/` directory contains a complete Lean `v4.14.0` + Mathlib `v4.14.0` Lake project formalizing the entire manuscript (Sections 1–7, 13 Lean modules, 15,814 lines, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms):

```bash
cd full_formalization
lake exe cache get
lake build Paper2Formalization
```

Running `lake env lean -Dpp.unicode.fun=true -DautoImplicit=false Paper2Formalization.lean` prints `#print axioms` for all 41 flagship theorems and checks, confirming strict membership in `{propext, Classical.choice, Quot.sound}` (with `[]` for the pure-`Init` 320-shell witness checks and `[propext, Quot.sound]` for `affine_orbit_exact`).

## Rebuilding the PDF

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper2_plunge_ballot.tex
pdflatex -interaction=nonstopmode -halt-on-error paper2_plunge_ballot.tex
```


---

## Companion Pure-`Init` Lean 4 Manuscripts & Reproducibility Package (`collatz_research/`)

The [`collatz_research/`](collatz_research/) directory archives the complete zero-`Mathlib` pure-`Init` Lean `v4.14.0` library (`119` modules, `223,248` Lean LOC, `0` `sorry`, `0` custom axioms, `0` `native_decide`, independently verified via from-scratch C++ kernel replay), all `494` exact conflict-unbounded DRAT `UNSAT` proofs, and two companion manuscripts by **Ruibo Yang** (Nanchang University; ORCID: [0009-0000-6689-4332](https://orcid.org/0009-0000-6689-4332)):

1. **Half II — Metric Balls, Full Critical Entropy, and Obstruction Hierarchy** ([`collatz_research/paper/paper1_half2_arxiv/main.pdf`](collatz_research/paper/paper1_half2_arxiv/main.pdf) | [LaTeX](collatz_research/paper/paper1_half2_arxiv/main.tex)):
   > *Beyond Christoffel High Cycles: Metric Balls, the Complexity–Deficit Full-Critical-Entropy Limit, Bilinear Counting Density, and an Obstruction Hierarchy for Collatz Cycles*
   - Verify all `194` `\leanref` anchors, BibTeX, and constants:
     ```bash
     python collatz_research/paper/paper1_half2_arxiv/verify_paper.py
     ```

2. **Collatz String Rewriting — Pure-`Init` Lean 4 Certification (34/34 YAH23), 2-Adic Barriers, and Pre-Registered Evaluation** ([`collatz_research/paper/paper2_srs_jar/main.pdf`](collatz_research/paper/paper2_srs_jar/main.pdf) | [LaTeX](collatz_research/paper/paper2_srs_jar/main.tex)):
   > *Pure-Init Lean 4 Certification, 2-Adic and Shadowing Barriers, Boundary-Aware Architectures, and Pre-Registered Evaluation for Collatz String Rewriting*
   - Verify all `141` `\leanref` anchors, JSON logs, `494` DRAT proofs, and LOC split:
     ```bash
     python collatz_research/paper/paper2_srs_jar/verify_paper2_srs.py
     ```

See [`collatz_research/REPRODUCE.md`](collatz_research/REPRODUCE.md) for full Lean build and zero-trust kernel replay instructions.
