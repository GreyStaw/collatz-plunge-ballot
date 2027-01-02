# Hostile Referee Self-Audit Report (`REFEREE_SELF_AUDIT.md`)

- **Target Venues**: *Discrete Mathematics* / *Acta Arithmetica* / *Journal of Number Theory* (with *Journal of Automated Reasoning* formalization artifact compliance)
- **Manuscript Audited**: `paper/paper1_half2_arxiv/main.tex` / `main.pdf` (AMS publication edition with Module `#119` sharp-entropy, automatic-primitivity, and Lean LMN-downgrade upgrades, `amsart` 11pt `reqno`)
- **Audit Verdict**: **PASS — Submission-Ready** (author metadata and static date `December 2026` populated in `main.tex`: Ruibo Yang, Nanchang University, `1781839326@qq.com`, ORCID `0009-0000-6689-4332`)

---

## Check ①: Mathematical Proof Rigor & Logical Completeness

| Section | Core Results Audited | Rigor Verdict & Specific Checks |
| :--- | :--- | :--- |
| **§2 Preliminaries** | Defs. 2.1–2.4, Eq. (2.4) Tier-1 Farey bound, Tier-2 Rhin calibration, Prop. 2.5 ($N \ge 2r$) | **PASS.** $C(d)$ concatenation (2.1), swap (2.2), and wraparound (2.3) identities are exact. §2.3 accurately distinguishes Rhin's (1987) effective threshold $H \ge H_0$ / $A = 13.3$ (via Simons–de Weger 2005 Lemmas 5 & 12, giving $|N\ln 2 - r\ln 3| > r^{-13.3}/458$) from the unconditional Tier-1 convergent stitch ($r < 623{,}217{,}985$, where $458\cdot 5^{14} > 9.45 \times 10^9$). Prop. 2.5 rules out $N \ge 2r$ for all $x \ge 2$. |
| **§3 Christoffel / Knight / Pirillo** | Thm. 3.1 (Extremality), Thm. 3.2, Thm. 3.3 (Knight), Thm. 3.4 (Obstruction 1) | **PASS (concise, self-contained).** Raney cumulative excess proof of Thm. 3.1 handles arbitrary $\gcd(N,r) \ge 1$ and both signs of $2^N - 3^r$ without real analysis. Thm. 3.2 uses $\gcd(2^N - 3^r, 6) = 1$ and $2^N - 3^r = 1 \iff (N,r) = (2,1)$. Thm. 3.3 reduces arbitrary $\gcd(N,r)$ via $g$-fold periodicity to the $1u0/0u1$ palindrome reversal. Thm. 3.4 (Obstruction 1) gives the orbit-generation argument for Pirillo's converse. |
| **§4 Local Swap Baseline** | Lem. 4.1, Thm. 4.2 (`thm:T34`: `T3`/`T4`), Rem. 4.3, Thm. 4.4 (Obstruction 2) | **PASS (complete, self-contained proofs).** Duplicate `\label{thm:T3}\label{thm:T4}` replaced by single `\label{thm:T34}`. Thm. 4.2 now carries a full 5-step human proof matching Lean 100%: minimal-period scaling, Tier-1 ceiling $p \le (k'+1)(2k'+64)$, Size-Squeeze & Tier-2 Rhin elimination, exact finite reduction of $r < 1{,}332$ via the $2{,}840$ surviving pairs forcing $2 \le x_{\min} \le 6{,}749$, asymptotic slope $\sqrt{1054/665} \approx 1.2590$, and branchwise sub-linearity $q\kappa_{\textsf{T4}}(r') \ge \kappa_{\textsf{T4}}(qr')$. Thm. 4.4 (Obstruction 2) now carries a full 3-part proof covering mod-8 / Jacobi invariance, component-closed residue-blindness via $2$ being a primitive root mod $3^K$ (`ResidueBlindnessBarrier.lean`), Size-Squeeze breakdown ($k_{\mathrm{fail}}(500)=4, k_{\mathrm{fail}}(1000)=8, k_{\mathrm{fail}}(5000)=32$, and $3^r \le 2^{(k+1)^2}$), $2$-adic non-vanishing of $\Sigma_c$ on untouched cuts for coprime $N > 3$, touched-wrap & $S$-unit witnesses, and all-rotation odd-prime divisibility witnesses. |
| **§5 CDE, S4, $\mathcal{F}_A, \mathcal{F}_B^{\mathrm{tri}}$** | Lem. 5.1 (`P`), Lem. 5.2 (`C`), Thm. 5.4 (`CDE`), Thm. 5.5 (`S4`), Thms. 5.6–5.7, Rem. 5.8 | **PASS (full proofs, zero sketches).** Lem. 5.2 explicitly enforces $3^r \le 2^N$ and notes its necessity via the $(7,6)$ counterexample $01^6$. Thm. 5.5 proves $(\Delta^- - 1)^2 \le 2\delta_{\mathrm{cyc}}$ via Abel summation + $1$-Lipschitz oscillation on $\mathbb{Z}/N\mathbb{Z}$. Thm. 5.6(1) explicitly justifies $N < 2r$ in the tight case ($2^N < 2\cdot 3^r < 4^r$ for $r \ge 3$) alongside the off-band $F=1$ case. Thm. 5.7 ($\mathcal{F}_B^{\mathrm{tri}}$) includes automatic primitivity (`triangleFamily_isPrimitiveWord`) and excludes **all nontrivial** positive-integer $T$-cycles. |
| **§6 Metric Balls T5/T6, Incomparability, Obstr. 3** | Thm. 6.1 (`T5`), Lem. 6.2, Thm. 6.3 (`T6`), Prop. 6.4, Thm. 6.5 (Obstruction 3), App. A | **PASS (full proofs + explicit $L \ge 1$ verification).** Thm. 6.1 includes the periodic-flow + discrete-median-shift bridge and explicit verification of $1 \le L \le p$ ($u \ge 5 \Rightarrow 2p > 15(k'+1)$); Thm. 6.3 explicitly verifies $1 \le L \le p$ via the linear cap $h' \le 1 + \lfloor r'/200 \rfloor$ and $3r' < 2p$; piecewise integer radii are collected in Appendix A (`app:radii`). |
| **§7 Achievability Witness $\mathcal{F}_C^{\mathrm{sharp}}$ & Obstr. 4** | Thm. 7.1 (Obstruction 4), Rem. 7.2 (low-valley closure), Lem. 7.3 (Corridor), Prop. 7.4 ($\mathcal{F}_C$), Def. 7.5 & Thm. 7.6 ($\mathcal{F}_C^{\mathrm{sharp}}$) | **PASS (full proofs, sharpened framing).** Thm. 7.1(1) is reframed cleanly as an idealized-floor scaling benchmark observation (not a necessity barrier); Thm. 7.1(4) is reframed accurately as concrete $\mathbb{Q}\cap\mathbb{Z}_{(2)}$ rational-cycle realizations (noting every $3^r < 2^N$ binary word realizes a rational cycle); Thm. 7.1(5) notes non-trivial decay activates at $N \ge 81^3 = 531{,}441$ (exponent constant ratio $28 \times 81 = 2{,}268$). Thm. 7.6 Step 1 now includes the explicit 2-line tail verification for $t \in [KM, N]$. |
| **§8 Counting Density G1 & Obstr. 5** | Lem. 8.1, Thm. 8.2 (sym. `G1`), Thm. 8.3 (Steiner-asym. `G1`), Rem. 8.4, Thm. 8.5 (Obstr. 5), Rem. 8.6 | **PASS.** Thm. 8.2 proves symmetric $|\mathcal{H}_{N,r}|^2 \le (r+1)\binom{N}{r}$ ($N \ge 17$). Thm. 8.3 proves unconditionally for all $N \ge 2$ that $D|\mathcal{H}_{N,r}| \le (D + 16\cdot 3^r) 2^{4\lfloor(N-r)/5\rfloor}$ ($\approx 2^{0.2953N}$), with Rem. 8.4 accurately distinguishing fixed-position fiber optimization ($\approx 0.292N$) from cyclic-rotation optimization ($0.2561N$). |
| **§9 Subexponential Audit & Formal Lean Downgrades** | Base-2 conversion, $\log A_1 = 1$ floor, Table 3 dichotomy, Thm. 9.1 (`Stage27SharpEntropyAndLMN`) | **PASS (primary-source-verified Laurent 2008).** Certifies $C = 20$ for LMN (1995) Corollaire 2 ($(24.34, 0.14, 21)$) and exact primary-source Laurent (2008) Corollary 2 / Table 1 rows: $(25.2, 0.38, 10) \Rightarrow C = 21$, $(18.8, 0.38, 24) \Rightarrow C = 20$, and $(17.9, 0.38, 30) \Rightarrow C = 29$ (replacing the old erroneous `(24.0, <=0.38, 24)` row). Reconciles the $2$-unit `T6` seam cushion (`23,132` vs. `23,134` at $C=20$; `13,424` vs. `13,426` at $C=36$) and consistently states permanent failure of the uniform factor-complexity upper-bound envelope $E_{\mathcal{F}_A}(L) > N$ for $\mathcal{F}_A(Y_{16})$. |

---

## Check ②: 100% Lean 4 Signature, Line-Number, and Constant Fidelity

Verified programmatically by `python verify_paper.py` from `paper/paper1_half2_arxiv/` (exit `0`):

1. **Strict `±2`-line `\leanref` audit**: All **`203`** `\leanref{file:line}{decl}` references in `main.tex` resolve to real Lean declarations across `lean/CollatzResearch/*.lean` and `lean/*.lean` with **`max |offset| = 0` lines** and **`0` errors**.
2. **`THEOREM_MAP.md` `MainResults` & Module `#119` audit**: All **`35`** headline declarations (`MainResults #49–#81, #90–#91`) verified against `lean/MainResults.lean` within `±2` lines (`0` errors), plus all **`25`** public theorems in `lean/CollatzResearch/Stage27SharpEntropyAndLMN.lean` built via `lake build`, checked by `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, and replayed from `mkEmptyEnvironment` in `lab/core/kernel_replay_check.py`.
3. **Exact Lean vs. analytic constant calibration & transitive closure accounting**:
   - Tier-1 seam: $R_{\mathrm{T1}} = 623{,}217{,}985$, $4{,}723{,}957{,}906\, D \ge 2^{N-1}$.
   - Tier-2 Rhin predicate: `Log23IrrationalityMeasure 14 458` (`458 N^{14} D \ge 3^r`, accurately distinguishing Rhin's effective $H \ge H_0$ / Simons–de Weger Lemmas 5 & 12 bound from the Tier-1 small-$r$ convergent stitch in §2.3).
   - Exact Lean-stitched seam radii in Table 2 & Table 3 footnote: $\kappa_{\textsf{T5}}(623{,}217{,}984) = 470{,}450$ and $H_{\textsf{T6}}(623{,}217{,}984) = 34{,}986$, explicitly distinguished from simplified un-cushioned analytic envelopes (`471,420` and `34,990`), and subexponential `T6` seam `23,132` (`H_T6_subexp` at $C=20$) reconciled with `23,134` (un-cushioned envelope).
   - Accurate Lean transitive closure metrics in §10.1 & Table 4: distinguishes the `12` primary paper modules (`48,438` LOC, `325` `PubThm`, `1,223` `PrivThm`, `1,548` `TotThm`, `143` `PubDef`) from their full **`66`-module pure-`Init` transitive import closure (`93,108` LOC; `54` upstream dependencies)** plus standalone cited `MeasureZeroRationalBarrier.lean` (`436` LOC, `67` modules total), linked directly to `https://github.com/GreyStaw/collatz-plunge-ballot` (`collatz_research/`).
   - Domain conditions: critical strip $3^r < 2^N \land N < 2r$ vs. tight critical line $3^r < 2^N < 2\cdot 3^r$ explicitly distinguished in Prop. 2.5, Prop. 7.4 / Thm. 7.6 ($\mathcal{F}_C, \mathcal{F}_C^{\mathrm{sharp}}$, $N \ge 27{,}000$), and Thm. 8.2 (`G1`, $N \ge 17$, citing all 7 small-$N$ tight exceptions for $N \le 16$).

---

## Check ③: Epistemic Honesty, Banned Words & Cross-Domain Attribution

- **Zero forbidden exaggeration words**: Automated substring scan of `main.tex` confirms **`0`** hits for `breakthrough`, `decisive`, `resolves`, `completely solves`, `ultimate` (and derivatives such as `ultimately`, plus Chinese equivalents `彻底`, `决定性`, `终极`, `穿透`).
- **Explicit openness declarations**: Abstract, Introduction (§1), and Conclusion (§11) all explicitly state that the Collatz conjecture, Half~I, and Half~II remain open and unproven by this paper.
- **Zero-density calibration of $\mathcal{F}_C$ / $\mathcal{F}_C^{\mathrm{sharp}}$**: Abstract, §1.2, Prop. 7.4, Thm. 7.6, Figure 1, and §11 all state explicitly that $|\mathcal{F}_C^{\mathrm{sharp}}(N,r)| / \binom{N}{r} = O(2^{-\Omega(N^{1/3})}) = o(1)$ has zero density and covers no typical balanced words.
- **Non-pointwise calibration of Theorem G1**: Abstract, §1.2, Thm. 8.2, Thm. 8.3, Rem. 8.4, Figure 1, and §11 all state the exact finite bound $1 - \sqrt{(r+1)/\binom{N}{r}}$ (explicitly warning against asserting the invalid finite bound $1 - D^{-0.474}$), note the $2^{0.2953N}$ gap to pointwise zero, and cite the verified $3n-1$ control theorems and $5n+1$ portability.
- **Accurate prior attribution**:
  - Christoffel extremality & high cycles credited explicitly to Halbeisen–Hungerbühler (1997), Knight (2026), and Velazco Fernández–Ibáñez (2026) — marked `Prior` in Table 1, never claimed as new theorems.
  - Single-swap conjugacy (Obstruction 1) credited explicitly to Pirillo (1999) and Berstel–Lauve–Reutenauer–Saliola (2009).
  - Mod-$2^L$ parity-prefix pigeonhole (Lemma 5.1) credited explicitly to Terras (1976), Eliahou (1993), Halbeisen–Hungerbühler (1997), and Simons–de Weger (2005).
  - Sampling-without-replacement corridor lemma (Lemma 7.3) explicitly positioned as finite-population concentration in the lineage of Doob (1953), Hoeffding (1963), and Serfling (1974), highlighting only the zero-$\mathbb{R}$, zero-Stirling pure-integer construction.
  - `xrchz/CollatzLean` (July 2026, `lean4#14576`) cited accurately alongside a candid trust-boundary disclosure distinguishing Lean 4.14.0's official C++ kernel replay from third-party checkers (`lean4lean`, `nanoda_lib`).
  - Zero Bařina ($2^{68}$/$2^{71}$) or Effective-ABC dependencies anywhere in the paper.

---

## Check ④: Bibliography Verification (`refs.bib`)

- **Completeness, acyclic citation hygiene & zero orphans**: `38` entries in `refs.bib` (retaining archived `Yang2026PlungeBallot` DOI `10.5281/zenodo.25672761`, with zero citations to Papers 03/04/05; `Velazco Fern{\'a}ndez, Carlos` preserved intact per arXiv `2607.24844` and `{$\Delta(w) = 2$}` preserved in `Pang2026`), `38` unique citations in `main.tex`, `0` BibTeX warnings (`warning$ -- 0` in `main.blg`), `0` `UNVERIFIED_SOURCE` markers.
- **Primary-source literature constants verified**: Rhin (1987, Prop. p. 160) & Simons–de Weger (2005, Lemmas 5 & 12) effective threshold vs. Tier-1 small-$r$ stitch verified in §2.3; LMN (1995, Corollaire 2: $(24.34, 0.14, 21) \Rightarrow C = 20$) and Laurent (2008, Corollary 2 / Table 1: $m = 10 \mapsto 25.2 \Rightarrow C = 21$, $m = 24 \mapsto 18.8 \Rightarrow C = 20$, $m = 30 \mapsto 17.9 \Rightarrow C = 29$) verified against primary sources and exact rational interval arithmetic in §9.1.
- **Withdrawn preprint removed**: Retracted Tong Niu (`arXiv:2605.13886`) is completely absent from both `main.tex` and `refs.bib`; Rozier & Terracol (2026, *Discrete Math.* **349**, 115167) is cited directly.
- **Metadata spot-checks verified against primary sources**:
  - Brox (2000): *Acta Arith.* **92**(2), 181–188.
  - Pirillo (1999): *Sém. Lothar. Combin.* **43**, Art. B43f, 4 pp.
  - Knight (2026): *Discrete Math.* **349**(3), 114812 (`hal-04261183`).
  - Hercher (2023): *J. Integer Seq.* **26**(3), Art. 23.3.5 + Corrigendum to Thm. 21 (June 14, 2026).
  - Bařina (2025): *J. Supercomput.* **81**, 810.
  - Gu (2026-12): Zenodo DOI `10.5281/zenodo.25217408` (visibly printed in `amsplain` output).
  - Preprints & GitHub `@misc` entries (`Justinalick2026`, `Gu2026`, `VelazcoFernandezIbanez2026`, `DhimanPandey2026`, `Carneiro2024`, `Nanoda2024`, `Kumar2026CollatzLean`): verified URLs/IDs placed in `note` so all DOIs, arXiv IDs, and GitHub links render visibly and clickably in `main.pdf`.

---

## Check ⑤: Compilation Quality, Visual PDF Inspection & Repository Non-Regression

| Verification Command / Inspection | Result |
| :--- | :--- |
| `pdflatex` + `bibtex` + `pdflatex` × 2 (`TeX Live 2026`) | **PASS** — `main.pdf`: **36 pages** (`1,097,522` bytes; `0` errors, `0` BibTeX warnings (`warning$ -- 0`), `0` undefined refs/cites, `0` hyperref PDF-string warnings, `0` overfull `\hbox`/`\vbox`es; clean `\hypersetup` PDF metadata). |
| `python verify_paper.py` | **PASS** — `203/203` `\leanref` (`max |offset| = 0`), `35/35` `MainResults`, `25/25` Module `#119`, `38/38` BibTeX, `81` labels / `249` cross-refs, **`0` leaked internal repo tags** (`Check 6`), `0` errors. |
| `python lab/core/repo_stats.py` | **PASS** — `119/119` modules, `223,129` module LOC (`223,248` total Lean LOC), `0` forbidden tokens. |
| `python lab/core/kernel_replay_check.py` (full 119-module replay) | **PASS** — `342` total / `121` project modules (incl. Module `#119`'s `224` safe constants), `17,926` project-safe / `37,818` total safe constants, `0` custom axioms, `0` opaques, `0` static hygiene hits (`125` files), `91/91` `MainResults` verified (`1004.4 s` wall / `1087.1 s` CPU). |
| `python lab/half2_stages22_26/stage26_redteam.py` | **PASS** — `G1–G5 ALL PASS` (`91` `MainResults` axioms clean, `0` exaggeration hits, ledger consistent). |
| `python lab/gates/stage22_generic_gate.py --selftest` | **PASS** — all `27` control witnesses + `21` `GenericPool` witnesses verified. |
| `python lab/half2_stages22_26/stage26_subexp_audit.py` | **PASS** — `5/5` exact `int`/`Fraction` checks matching Table 3. |
| `git status --short lean` & workspace isolation | **PASS** — `git status --short lean` shows ONLY `M lean/CollatzResearch.lean`, `?? lean/CollatzResearch/Stage15YAHClosure.lean`, and `?? lean/CollatzResearch/Stage27SharpEntropyAndLMN.lean`; all `118` pre-existing Lean modules completely untouched, zero `git commit` performed. |

---

## Pre-Submission Checklist for the Author

Before uploading to arXiv or submitting to *Discrete Mathematics* / *Acta Arithmetica*:
1. Author metadata and static date are populated in `main.tex` (zero placeholders remaining):
   - `\author{Ruibo Yang}`
   - `\address{Nanchang University, Nanchang 330031, China}`
   - `\email{1781839326@qq.com}`
   - `\urladdr{https://orcid.org/0009-0000-6689-4332}`
   - `\date{December 2026}`
   - Companion Lean 4 library: `lean/CollatzResearch/` (`119` pure-`Init` modules, audited by `lab/core/repo_stats.py`, `lab/core/kernel_replay_check.py`, and `Mod119AxiomAudit.lean`)
2. Upload `{main.tex, main.bbl, refs.bib}` together to arXiv (`main.bbl` is pre-generated cleanly by BibTeX 0.99e for TeX Live 2026 compatibility, with braced `{$\mathbb{Z}[a,b]$}` and `{$\Delta(w) = 2$}` preserved in `Pang2026`).
3. *(Optional)* Run `python lab/core/claims_ledger_check.py` and `python lab/core/kernel_replay_check.py` immediately before archiving the companion Lean 4 artifact tarball so the artifact checksums reflect the exact submission commit.
