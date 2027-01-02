# Collatz Orbits, Beyond Christoffel Cycles, and Generalized px+q Cycles

Reproducibility archive for three companion manuscripts and Lean `v4.14.0` formalizations by **Ruibo Yang** (Nanchang University; ORCID: [0009-0000-6689-4332](https://orcid.org/0009-0000-6689-4332)):

1. **Sub-Entropic Bounds for Collatz Divergent Orbits and Cycles via Plunge Injections** (root directory & [`full_formalization/`](full_formalization/))
   - Manuscript: [`paper2_plunge_ballot.pdf`](paper2_plunge_ballot.pdf) | [`paper2_plunge_ballot.tex`](paper2_plunge_ballot.tex)
   - Zenodo Concept DOI: [https://doi.org/10.5281/zenodo.25672761](https://doi.org/10.5281/zenodo.25672761)
   - Exact rational-interval verifier: `python verify_paper2_constants.py`
   - Dual-track Lean 4: standalone pure-`Init` [`PlungeBijectionCore.lean`](PlungeBijectionCore.lean) + full Mathlib formalization in [`full_formalization/`](full_formalization/).

2. **Collatz Cycles Beyond Christoffel Words: Metric Balls, Entropy Limits, and Obstructions** ([`collatz_research/paper/paper1_half2_arxiv/`](collatz_research/paper/paper1_half2_arxiv/))
   - Manuscript: [`main.pdf`](collatz_research/paper/paper1_half2_arxiv/main.pdf) | [`main.tex`](collatz_research/paper/paper1_half2_arxiv/main.tex)
   - Pure-`Init` Lean 4 library under `collatz_research/lean/` (66-module transitive closure, 93,108 LOC).
   - Verify: `python collatz_research/paper/paper1_half2_arxiv/verify_paper.py`

3. **Periodic Cycles of Generalized px+q and (a,b,d) Maps: Reciprocity, Metric Balls, and Entropy** ([`paper/paper4_pxq_cycles/`](paper/paper4_pxq_cycles/) & [`projects/lean_pxq_cycles/`](projects/lean_pxq_cycles/))
   - Manuscript: [`main.pdf`](paper/paper4_pxq_cycles/main.pdf) | [`main.tex`](paper/paper4_pxq_cycles/main.tex)
   - Standalone pure-`Init` Lean 4 library `PxqCycles` (9 files, 17,520 LOC, zero Mathlib, 45 headline theorems, strict kernel replay).
   - Verify: `python paper/paper4_pxq_cycles/verify_paper.py`

## Related Standalone Repositories

- **Lean-SRS-Cert and Collatz String Rewriting**: [https://github.com/GreyStaw/collatz-srs-lean-cert](https://github.com/GreyStaw/collatz-srs-lean-cert)
- **Integer-Arithmetic Hypergeometric Bridge Corridors & Election Audits**: [https://github.com/GreyStaw/lean-hypergeom-corridor](https://github.com/GreyStaw/lean-hypergeom-corridor)
