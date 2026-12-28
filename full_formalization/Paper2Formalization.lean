import Paper2Formalization.Basic
import Paper2Formalization.PlungeInjection
import Paper2Formalization.DivergentWitness
import Paper2Formalization.Constants
import Paper2Formalization.LocalBinomial
import Paper2Formalization.BallotSurvival
import Paper2Formalization.ThreeSegmentBallot
import Paper2Formalization.Closure
import Paper2Formalization.ParsevalObstruction
import Paper2Formalization.Sharpness
import Paper2Formalization.DivergentOrbits
import Paper2Formalization.CycleCounting

/-!
# Complete Lean 4 + Mathlib Formalization of Paper 2

*Sub-Entropic Bounds for Collatz Divergent Orbits and Cycles via Single-Shell Plunge Injections
and an Elementary Ballot Closure* (Ruibo Yang).

This root module imports all 12 formalization modules covering every definition, lemma,
proposition, theorem, corollary, and remark in Sections 1–7, with zero `sorry`, zero `admit`,
zero `native_decide`, and zero custom axioms.
-/

-- Section 2: Single-shell plunge injection & exact 2-adic/mod-3 fiber bounds
#print axioms Paper2Formalization.affine_orbit_exact
#print axioms Paper2Formalization.parityWord_eq_iff_modEq
#print axioms Paper2Formalization.card_shell_parityWord_not_div3_le
#print axioms Paper2Formalization.slope_cone_pos
#print axioms Paper2Formalization.slope_cone_neg
#print axioms Paper2Formalization.single_shell_plunge_card_le
#print axioms Paper2Formalization.single_shell_density_le

-- Section 3: Robbins's bounds, local binomial cap, ballot survival, and 3-segment ballot theorem
#print axioms Paper2Formalization.robbins_factorial_bounds
#print axioms Paper2Formalization.local_binomial_cap
#print axioms Paper2Formalization.p_fwd_le
#print axioms Paper2Formalization.p_rev_le
#print axioms Paper2Formalization.three_segment_ballot_bound
#print axioms Paper2Formalization.C_bal_raw_316_le
#print axioms Paper2Formalization.C_bal_raw_129_le
#print axioms Paper2Formalization.V_odd_ballot_bound

-- Section 4: Coupled negative-log strong-induction closure & Remark 4.2
#print axioms Paper2Formalization.coupled_ballot_closure
#print axioms Paper2Formalization.subinterval_sup_le
#print axioms Paper2Formalization.closure_H1_Ctail
#print axioms Paper2Formalization.closure_H2_Ctail

-- Section 5: Theorem 1.1, Corollary 1.2, Remark 5.1, and pure-Init witness checks (Divergent Orbits)
#print axioms Paper2Formalization.DivergentWitness.check_caps_uncond
#print axioms Paper2Formalization.DivergentWitness.check_caps_barina
#print axioms Paper2Formalization.divergent_shell_bound
#print axioms Paper2Formalization.theorem_1_1_i
#print axioms Paper2Formalization.theorem_1_1_ii
#print axioms Paper2Formalization.theorem_1_1_iii_summable
#print axioms Paper2Formalization.theorem_1_1_iii_reciprocal_universal
#print axioms Paper2Formalization.theorem_1_1_iii_reciprocal_barina
#print axioms Paper2Formalization.remark_5_1_supercritical

-- Section 6: Theorem 1.3 (Cycle Counting, Sub-Linear Density, and Rhin Calibration)
#print axioms Paper2Formalization.cycle_product_identity
#print axioms Paper2Formalization.theorem_1_3_i
#print axioms Paper2Formalization.theorem_1_3_ii
#print axioms Paper2Formalization.theorem_1_3_iii

-- Section 7.1: Theorem 1.4 (3x + D Sharpness, Möbius Count, Stirling Asymptotic, Prime-D Coprimality)
#print axioms Paper2Formalization.theorem_1_4_exact_count
#print axioms Paper2Formalization.theorem_1_4_stirling_asymptotic
#print axioms Paper2Formalization.theorem_1_4_covariant_barrier
#print axioms Paper2Formalization.theorem_1_4_prime_coprime

-- Section 7.2: Theorem 1.5 (Universal Mod-q Parseval–Hölder Floor & CRT Decoupling)
#print axioms Paper2Formalization.theorem_1_5_single_block
#print axioms Paper2Formalization.theorem_1_5_multiblock
#print axioms Paper2Formalization.theorem_1_5_multiblock_sparse
#print axioms Paper2Formalization.theorem_1_5_large_block_vanish
#print axioms Paper2Formalization.theorem_1_5_crt_decoupling
