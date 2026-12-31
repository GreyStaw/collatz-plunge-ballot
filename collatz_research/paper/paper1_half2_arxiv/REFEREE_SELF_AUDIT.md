# Hostile Referee Self-Audit Report (`REFEREE_SELF_AUDIT.md`)

- **Target Venues**: *Discrete Mathematics* / *Acta Arithmetica* / *Journal of Number Theory* (with *Journal of Automated Reasoning* formalization artifact compliance)
- **Manuscript Audited**: `E:\CollatzResearch\paper\paper1_half2_arxiv\main.tex` / `main.pdf` (sanitized AMS publication edition with Module `#119` sharp-entropy, automatic-primitivity, and Lean LMN-downgrade upgrades, `amsart` 11pt `reqno`)
- **Audit Verdict**: **PASS — Submission-Ready (pending author metadata placeholder replacement)**

---

## Check ①: Mathematical Proof Rigor & Logical Completeness

| Section | Core Results Audited | Rigor Verdict & Specific Checks |
| :--- | :--- | :--- |
| **§2 Preliminaries** | Defs. 2.1–2.4, Eq. (2.4) Tier-1 Farey bound, Prop. 2.5 ($N \ge 2r$) | **PASS.** $C(d)$ concatenation (2.1), swap (2.2), and wraparound (2.3) identities are exact. Prop. 2.5 proves $2^N C_{\min}(d)^r \le (3 C_{\min}(d) + D)^r$ and uses $C_{\min}(d) \ge 3^r - 2^r \ge 1$ cleanly to rule out $N \ge 2r$ for all $x \ge 2$, restricting all nontrivial cycles to the critical strip $3^r < 2^N$ and $N < 2r$. |
| **§3 Christoffel / Knight / Pirillo** | Thm. 3.1 (Extremality), Thm. 3.2, Thm. 3.3 (Knight), Thm. 3.4 (Obstruction 1) | **PASS (concise, self-contained).** Raney cumulative excess proof of Thm. 3.1 handles arbitrary $\gcd(N,r) \ge 1$ and both signs of $2^N - 3^r$ without real analysis. Thm. 3.2 uses $\gcd(2^N - 3^r, 6) = 1$ and $2^N - 3^r = 1 \iff (N,r) = (2,1)$. Thm. 3.3 reduces arbitrary $\gcd(N,r)$ via $g$-fold periodicity to the $1u0/0u1$ palindrome reversal. Thm. 3.4 (Obstruction 1) gives the orbit-generation argument for Pirillo's converse. |
| **§4 Local Swap Balls** | Lem. 4.1, Thm. 4.2 (`T3`/`T4`), Rem. 4.3, Thm. 4.4 (Obstruction 2) | **PASS (concise).** Complexity bound $(k+1)(L+1)$, swap distortion $2^{2k+2}$, minimal-period sub-linearity $q \kappa_{\textsf{T4}}(r') \ge \kappa_{\textsf{T4}}(qr')$, and all three local obstructions (Obstruction 2(1)–(3)) are stated with exact witnesses and cutoffs. §§3–4 combined occupy ~3.5 pages (pp. 7–10), within the 6–8 page pacing budget. |
| **§5 CDE, S4, $\mathcal{F}_A, \mathcal{F}_B^{\mathrm{tri}}$** | Lem. 5.1 (`P`), Lem. 5.2 (`C`), Thm. 5.4 (`CDE`), Thm. 5.5 (`S4`), Thms. 5.6–5.7, Rem. 5.8 | **PASS (full proofs, zero sketches).** Lem. 5.2 explicitly enforces $3^r \le 2^N$ and notes its necessity via the $(7,6)$ counterexample $01^6$. Thm. 5.5 proves $(\Delta^- - 1)^2 \le 2\delta_{\mathrm{cyc}}$ via Abel summation + $1$-Lipschitz oscillation on $\mathbb{Z}/N\mathbb{Z}$. Thm. 5.7 ($\mathcal{F}_B^{\mathrm{tri}}$) now includes automatic primitivity (`triangleFamily_isPrimitiveWord`) and excludes **all nontrivial** positive-integer $T$-cycles (`theorem_familyB_tri_all_nontrivial_exclusion`), with Rem. 5.8 accurately separating $\mathcal{F}_A$ (primitive-scoped) from $\mathcal{F}_B^{\mathrm{tri}}$ (all nontrivial cycles). |
| **§6 Metric Balls T5/T6, Incomparability, Obstr. 3** | Thm. 6.1 (`T5`), Lem. 6.2, Thm. 6.3 (`T6`), Prop. 6.4, Thm. 6.5 (Obstruction 3) | **PASS (full proofs, zero sketches).** Both Thm. 6.1 and Thm. 6.3 include explicit non-primitive minimal-period scaling, exact Lean exponent inequalities (`4 * 4,723,957,906 r' < 3^{40}`, `1,832 r' p^{14} <= 2^{25+15 bitLen(r')}`, piecewise $M_{\textsf{T6},\mathrm{T1}}(r')$, tight $p \le (h'+1)(L+1)+1$), and continuous stitching at $R_{\mathrm{T1}} = 623{,}217{,}985$. Prop. 6.4 constructs explicit $5t$-bit gadgets ($z_5, o_4, m_3, u_0$) proving bidirectional incomparability for all $t \ge 4{,}000$. Thm. 6.5 (Obstruction 3) gives the complete unified two-region block proof with $2^{45} < 3^{32}$, $k = 38{,}002 M^2$, and $h = 184 M^2$. |
| **§7 Achievability Witnesses $\mathcal{F}_C, \mathcal{F}_C^{\mathrm{sharp}}$ & Obstr. 4** | Thm. 7.1 (Obstruction 4, incl. part (5)), Lem. 7.2 (Corridor), Defs. 7.3/7.5, Thms. 7.4/7.6 ($\mathcal{F}_C$, $\mathcal{F}_C^{\mathrm{sharp}}$) | **PASS (full proofs, zero sketches).** Thm. 7.1(5) closes the $2^{-\Theta(N^{1/3})}$ CDE capability ceiling in pure-$\mathbb{N}$ Lean 4 via a 4th-moment Paley–Zygmund small-deviation upper bound (`nogo32_small_deviation_corridor_bound`) combined with component-graph sparsity (`nogo32_cde_cube_root_ceiling`, no independence assumption). $\mathcal{F}_C^{\mathrm{sharp}}$ eliminates the $O(\log N)$ gap (`familyCSharp_card_lower_bound`), with explicit terminology note clarifying finite-length exponential growth rate and cyclic-shift closure. |
| **§8 Counting Density G1 & Obstr. 5–6** | Lem. 8.1, Thm. 8.2 (sym. `G1`), Thm. 8.3 (Steiner-asym. `G1`), Rem. 8.4, Thm. 8.5 (Obstr. 5), Thm. 8.6 (Obstr. 6), Rem. 8.7 | **PASS.** Thm. 8.2 proves symmetric $|\mathcal{H}_{N,r}|^2 \le (r+1)\binom{N}{r}$ ($N \ge 17$, zero Diophantine factor in the hit count). Thm. 8.3 (`theorem_G1_asymmetric_master`, `rhin`, `subexp`, `tminus_control`) proves unconditionally for all $N \ge 2$ that $D|\mathcal{H}_{N,r}| \le (D + 16\cdot 3^r) 2^{4\lfloor(N-r)/5\rfloor}$, lowering the tight-critical-line hit exponent from $0.4750 N$ to $0.2953 N$ under either Rhin or any subexponential measure ($C \ge 1$), while preserving the identical $3n-1$ control. |
| **§9 Subexponential Audit & Formal Lean Downgrades** | Base-2 conversion, $\log A_1 = 1$ floor, Table 3 dichotomy, Thm. 9.1 (`Stage27SharpEntropyAndLMN`) | **PASS.** Correctly identifies the mandatory $\log A_1 = 1$ height floor for $\alpha_1 = 2$ under LMN (1995) Corollaire 2, certifies $C = 20$ (LMN 1995) and $C \in \{21, 25, 29\}$ (Laurent 2008), explicitly distinguishes formalizing the downgrade theorems parameterized by `Log23SubexpMeasure C` from formalizing LMN/Laurent themselves, and proves seamless downgrades of `CDE`, `G1`, `T3`, $\mathcal{F}_A(P_7)$, and **all-nontrivial** `T6` (`H_T6_subexp_nonprimitive_scaling`, `theorem_T6_subexp`, $C \le 36$) plus unconditional Tier-1 $\mathcal{F}_A(Y_{16})$ separation. |

---

## Check ②: 100% Lean 4 Signature, Line-Number, and Constant Fidelity

Verified programmatically by `python E:\CollatzResearch\paper\paper1_half2_arxiv\verify_paper.py` (exit `0`):

1. **Strict `±2`-line `\leanref` audit**: All **`194`** `\leanref{file:line}{decl}` references in `main.tex` resolve to real Lean declarations across `lean/CollatzResearch/*.lean` and `lean/*.lean` with **`max |offset| = 0` lines** and **`0` errors**.
2. **`THEOREM_MAP.md` `MainResults` & Module `#119` audit**: All **`35`** Mode-1B headline declarations (`MainResults #49–#81, #90–#91`) verified against `E:\CollatzResearch\lean\MainResults.lean` within `±2` lines (`0` errors), plus all **`25`** public theorems in `Stage27SharpEntropyAndLMN.lean` built via `lake build`, checked by `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, and replayed from `mkEmptyEnvironment` in `kernel_replay_check.py`.
3. **Exact Lean vs. `54B` constant calibration**:
   - Tier-1 seam: $R_{\mathrm{T1}} = 623{,}217{,}985$, $4{,}723{,}957{,}906\, D \ge 2^{N-1}$.
   - Tier-2 Rhin predicate: `Log23IrrationalityMeasure 14 458` (`458 N^{14} D \ge 3^r`, with Rhin's effective constant $\exp(-13.3 \times 0.46057) \approx 1/457.41$ stated explicitly in §2.3).
   - Exact Lean-stitched seam radii in Table 2 & Table 3 footnote: $\kappa_{\textsf{T5}}(623{,}217{,}984) = 470{,}450$ and $H_{\textsf{T6}}(623{,}217{,}984) = 34{,}986$, explicitly distinguished from the simplified un-cushioned analytic envelopes in `54B` (`471,420` and `34,990`).
   - Library metrics in §10.1 & Table 4: 12-module paper subtotal = `12` modules, `48,438` LOC, `325` `PubThm`, `1,223` `PrivThm`, `1,548` `TotThm`, `143` `PubDef` (`35` `MainResults` + `25` Mod. `#119` `PubThm`); full library = `119` modules (`223,129` module LOC + `119` lines in `CollatzResearch.lean` = `223,248` total Lean LOC), matching `lab/core/repo_stats.py` byte-for-byte.
   - Domain conditions: critical strip $3^r < 2^N \land N < 2r$ vs. tight critical line $3^r < 2^N < 2\cdot 3^r$ explicitly distinguished in Thm. 7.4 ($\mathcal{F}_C$, $N \ge 27{,}000$), Prop. 2.5, and Thm. 8.2 (`G1 v2`, $N \ge 17$, citing all 7 small-$N$ tight exceptions for $N \le 16$).

---

## Check ③: Epistemic Honesty, Banned Words & Cross-Domain Attribution

- **Zero forbidden exaggeration words**: Automated substring scan of `main.tex` confirms **`0`** hits for `breakthrough`, `decisive`, `resolves`, `completely solves`, `ultimate` (and derivatives such as `ultimately`, plus Chinese equivalents `彻底`, `决定性`, `终极`, `穿透`).
- **Explicit openness declarations**: Abstract, Introduction (§1), and Conclusion (§11) all explicitly state that the Collatz conjecture, Half~I, and Half~II remain open and unproven by this paper.
- **Zero-density calibration of $\mathcal{F}_C$**: Abstract, §1.2, Thm. 7.4, Figure 1, and §11 all state explicitly that $|\mathcal{F}_C(N,r)| / \binom{N}{r} = O(2^{-\Omega(N^{1/3})}) = o(1)$ has zero density, covers no typical balanced words, and does not bypass the generic pointwise freeze (`51D`).
- **Non-pointwise calibration of `G1 v2`**: Abstract, §1.2, Thm. 8.2, Rem. 8.3, Figure 1, and §11 all state the exact finite bound $1 - \sqrt{(r+1)/\binom{N}{r}}$ (explicitly warning against asserting the invalid finite bound $1 - D^{-0.474}$), note the $2^{0.475N}$ gap to pointwise zero, and cite the verified $3n-1$ control theorem (`G1_v2_tminus_control_density`) and $5n+1$ portability.
- **Accurate prior attribution**:
  - Christoffel extremality & high cycles credited explicitly to Halbeisen–Hungerbühler (1997), Knight (2026), and Velazco Fernández–Ibáñez (2026) — marked `Prior` in Table 1, never claimed as new theorems.
  - Single-swap conjugacy (`No-Go #30`) credited explicitly to Pirillo (1999) and Berstel–Lauve–Reutenauer–Saliola (2009).
  - Mod-$2^L$ parity-prefix pigeonhole (Lemma 5.1) credited explicitly to Terras (1976), Eliahou (1993), Halbeisen–Hungerbühler (1997), and Simons–de Weger (2005).
  - Sampling-without-replacement corridor lemma (Lemma 7.2) explicitly positioned as finite-population concentration in the lineage of Doob (1953), Hoeffding (1963), and Serfling (1974), highlighting only the zero-$\mathbb{R}$, zero-Stirling pure-integer construction.
  - `xrchz/CollatzLean` (July 2026, `lean4#14576`) cited accurately alongside a candid trust-boundary disclosure distinguishing Lean 4.14.0's official C++ kernel replay from third-party checkers (`lean4lean`, `nanoda_lib`).
  - Zero Tier 4 (Barina $2^{68}$/$2^{71}$) or Tier 5 (`EffectiveABC`) dependencies anywhere in the paper.

---

## Check ④: Primary-Source Bibliography Verification (`refs.bib`)

- **Completeness & zero orphans**: `37` entries in `refs.bib` (including newly added `Dubickas2009` and `Pang2026`), `37` unique citations in `main.tex`, `0` BibTeX warnings (`main.blg`), `0` `UNVERIFIED_SOURCE` markers.
- **Withdrawn preprint removed**: Retracted Tong Niu (`arXiv:2605.13886`) is completely absent from both `main.tex` and `refs.bib`; Rozier & Terracol (2026, *Discrete Math.* **349**, 115167) is cited directly.
- **Metadata spot-checks verified against primary sources**:
  - Brox (2000): corrected to *Acta Arith.* **92**(2), 181–188.
  - Pirillo (1999): verified as *Sém. Lothar. Combin.* **43**, Art. B43f, 4 pp.
  - Knight (2026): *Discrete Math.* **349**(3), 114812 (`hal-04261183`).
  - Hercher (2023): *J. Integer Seq.* **26**(3), Art. 23.3.5 + Corrigendum to Thm. 21 (June 14, 2026).
  - Bařina (2025): *J. Supercomput.* **81**, 810.
  - Gu (2026-12): Zenodo DOI `10.5281/zenodo.25217408` (visibly printed in `amsplain` output).
  - Preprints & GitHub `@misc` entries (`Justinalick2026`, `Gu2026`, `VelazcoFernandezIbanez2026`, `DhimanPandey2026`, `Carneiro2024`, `Nanoda2024`, `Kumar2026CollatzLean`): verified URLs/IDs placed in `note` so all DOIs, arXiv IDs, and GitHub links render visibly and clickably in `main.pdf` (visually verified on pp. 31–33).

---

## Check ⑤: Compilation Quality, Visual PDF Inspection & Repository Non-Regression

| Verification Command / Inspection | Result |
| :--- | :--- |
| `pdflatex` + `bibtex` + `pdflatex` × 2 (`TeX Live 2026`) | **PASS** — `main.pdf`: **39 pages** (`0` errors, `0` BibTeX warnings, `0` undefined refs/cites, `0` overfull `\hbox`es). |
| Visual PDF inspection (updated pages across `main.pdf`) | **PASS** — Title/Abstract/TOC, Table 1, §2.3 Rhin constant, §6.3 Obstruction 3 note, §7.1 Thm. 7.1(5) small-dev & closed ceiling, §7.4 terminology note, §8.1 Thm. 8.3 Steiner-asymmetric G1, §9.3 all-nontrivial `T6_subexp`, Table 4 (`12`/`119` modules), §10.2 full 119-module replay, and Figure 1 (`2^{0.295N}` gap) all render cleanly. |
| `python paper/paper1_half2_arxiv/verify_paper.py` | **PASS** — `194/194` `\leanref` (`max |offset| = 0`), `35/35` `MainResults`, `37/37` BibTeX, `79` labels / `214` refs, **`0` leaked internal repo tags** (`Check 6`), `0` errors. |
| `python lab/core/repo_stats.py` | **PASS** — `119/119` modules, `223,129` module LOC (`223,248` total Lean LOC), `0` forbidden tokens. |
| `python lab/core/kernel_replay_check.py` (full 119-module replay) | **PASS** — `342` total / `121` project modules (incl. Module `#119`'s `224` safe constants), `17,926` project-safe / `37,818` total safe constants, `0` custom axioms, `0` opaques, `0` static hygiene hits (`125` files), `91/91` `MainResults` verified (`1004.4 s` wall / `1087.1 s` CPU). |
| `python lab/half2_stages22_26/stage26_redteam.py` | **PASS** — `G1–G5 ALL PASS` (`91` `MainResults` axioms clean, `0` exaggeration hits, ledger consistent). |
| `python lab/gates/stage22_generic_gate.py --selftest` | **PASS** — all `27` control witnesses + `21` `GenericPool` witnesses verified. |
| `python lab/half2_stages22_26/stage26_subexp_audit.py` | **PASS** — `5/5` exact `int`/`Fraction` checks matching Table 3. |
| `git status --short lean` & workspace isolation | **PASS** — `git status --short lean` shows ONLY `M lean/CollatzResearch.lean`, `?? lean/CollatzResearch/Stage15YAHClosure.lean`, and `?? lean/CollatzResearch/Stage27SharpEntropyAndLMN.lean`; all `118` pre-existing Lean modules completely untouched, zero `git commit` performed. |

---

## Pre-Submission Checklist for the Author

Before uploading to arXiv or submitting to *Discrete Mathematics* / *Acta Arithmetica*:
1. Replace the four metadata placeholders in `main.tex`:
   - `\author{[Author Name]}`
   - `\address{[Department / Institution, City, Country]}`
   - `\email{[email@institution.edu]}`
   - `\texttt{[Repository URL]}` (Section 10.2)
2. Upload `{main.tex, main.bbl, refs.bib}` together to arXiv (`main.bbl` is pre-generated cleanly by BibTeX 0.99e for TeX Live 2026 compatibility).
3. *(Optional)* Run `python lab/core/claims_ledger_check.py` and `python lab/core/kernel_replay_check.py` immediately before archiving the companion Lean 4 artifact tarball so the artifact checksums reflect the exact submission commit.
