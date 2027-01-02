import PxqCycles.Core
import PxqCycles.QuadraticReciprocityMorphic
import PxqCycles.GeneralizedCDEAndS4
import PxqCycles.MetricBallsAndSharpness
import PxqCycles.KnownCyclesCalibration
import PxqCycles.SubexpDowngradeAndSteinerG1
import PxqCycles.FullEntropyAndCeiling

/-!
# `PxqCycles.MainResults` — Public Headline Theorem Interface

Unified entry point exporting all 45 headline theorems of the generalized `(a, b, d)` / `px + q`
periodic-cycle exclusion library across all four mathematical pillars (activating all 5 QR laws!)
plus the empirical known-cycle calibration suite (13 orbits) and non-primitive tight-critical-line
anti-vacuity witnesses for both Rhin (1987) on `(2, 3)` and Laurent (2008) on `(2, 5)`. Every
declaration is pure-`Init` Lean 4.14.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero
custom axioms; `Core` & Pillar 1 zero `Classical.choice`).
-/

namespace PxqCycles

/-! ## Pillar 2: Generalized `(a, b, d)` Lemma C, CDE, Quadratic Deficit S4, Metric Balls & Sharpness -/

theorem main_lemma_C_deficit_bound_ab {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (W : List Bool) (hN : 1 ≤ W.length) (hba : b ^ ones W ≤ a ^ W.length) (s : Nat) :
    wordCAb a b (rotL s W) ≤ ones W * a ^ (W.length - 1) * b ^ (deficitMinus W) :=
  lemma_C_deficit_bound_ab ha hb W hN hba s

theorem main_lemma_C_minimal_violations_ab :
    (let W := [false, true, true, true, true, true, true]
     W.length = 7 ∧ ones W = 6 ∧ 2 ^ 7 < 3 ^ 6 ∧ deficitMinus W = 1 ∧
     6 * 2 ^ 6 * 3 ^ 1 < wordCAb 2 3 W) ∧
    (let W := [false, true, true, true, true]
     W.length = 5 ∧ ones W = 4 ∧ 2 ^ 5 < 5 ^ 4 ∧ deficitMinus W = 1 ∧
     4 * 2 ^ 4 * 5 ^ 1 < wordCAb 2 5 W) :=
  lemma_C_minimal_violations_ab

theorem main_theorem_CDE_param_ab {a b d N r F L : Nat} {W : List Bool} {x : Nat → Nat}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 1 ≤ d) (hcop : Nat.gcd a b = 1)
    (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hF : a ^ (N - 1) ≤ F * (a ^ N - b ^ r))
    (hL : F * d * r * b ^ (deficitMinus W) < a ^ L) :
    cycComplexity W L = N :=
  theorem_CDE_param_ab ha hb hd hcop hr hrN hcyc hones hprim hF hL

theorem main_theorem_S4_quadratic_deficit (W : List Bool)
    (hr : 1 ≤ ones W) (hrN : ones W < W.length) :
    (deficitMinus W - 1) ^ 2 ≤ 2 * deltaCyc W.length (ones W) W :=
  deficitMinus_sq_le_two_deltaCyc W hr hrN

theorem main_theorem_T5_irrationality_ab {a b d μ C N r k : Nat} {W : List Bool} {x : Nat → Nat}
    (hlog : LogABIrrationalityMeasure a b μ C) (hab : a < b) (hd : 1 ≤ d)
    (hr8 : 8 ≤ r) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hA3 : (M_T5_gen b d μ C r + 3) / 3 + 1 < natCbrt (2 * r))
    (hk : k ≤ (natCbrt (2 * r) - (M_T5_gen b d μ C r + 3) / 3) ^ 2 / 2 - 1)
    (hnb : InSwapNeighborhood k N r W) : False :=
  theorem_T5_irrationality_ab hlog hab hd hr8 hcyc hones hprim hA3 hk hnb

theorem main_theorem_T5_nonprimitive_ab {a b d μ C N r k : Nat} {W : List Bool} {x : Nat → Nat}
    (hlog : LogABIrrationalityMeasure a b μ C) (hab : a < b) (hd : 1 ≤ d) (hnd_ad : ¬ (a ∣ d))
    (hr : 1 ≤ r) (hrN : r < N) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hsub : ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
      8 ≤ r' ∧ (M_T5_gen b d μ C r' + 3) / 3 + 1 < natCbrt (2 * r') ∧
      k / q ≤ (natCbrt (2 * r') - (M_T5_gen b d μ C r' + 3) / 3) ^ 2 / 2 - 1)
    (hnb : InSwapNeighborhood k N r W) : False :=
  theorem_T5_nonprimitive_ab hlog hab hd hnd_ad hr hrN hcyc hones hsub hnb

theorem main_theorem_T6_irrationality_ab {a b d μ C N r h : Nat} {W : List Bool} {x : Nat → Nat}
    (hlog : LogABIrrationalityMeasure a b μ C) (hab : a < b) (hd : 1 ≤ d)
    (hr4 : 4 ≤ r) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hh : h + M_T5_gen b d μ C r + 3 ≤ natSqrt (2 * r))
    (hnb : InHammingBall h N r W) : False :=
  theorem_T6_irrationality_ab hlog hab hd hr4 hcyc hones hprim hh hnb

theorem main_theorem_T6_nonprimitive_ab {a b d μ C N r h : Nat} {W : List Bool} {x : Nat → Nat}
    (hlog : LogABIrrationalityMeasure a b μ C) (hab : a < b) (hd : 1 ≤ d) (hnd_ad : ¬ (a ∣ d))
    (hr : 1 ≤ r) (hrN : r < N) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hsub : ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
      4 ≤ r' ∧ h / q + M_T5_gen b d μ C r' + 3 ≤ natSqrt (2 * r'))
    (hnb : InHammingBall h N r W) : False :=
  theorem_T6_nonprimitive_ab hlog hab hd hnd_ad hr hrN hcyc hones hsub hnb

theorem main_two_ball_incomparability_ab {B t k h m : Nat}
    (hB : 4 ≤ B) (ht : 4 ≤ t) (hk1 : 1 ≤ k) (h2kt : 2 * k ≤ t) (h2k : h < 2 * k)
    (hm2 : 2 ≤ m) (hmt : 2 * m ≤ t) (hmh : 2 * m ≤ h) (hS4 : 2 * k < (m - 1) ^ 2) :
    let N := B * t; let r := t
    (∃ W1 : List Bool, W1.length = N ∧ ones W1 = r ∧
        InSwapNeighborhood k N r W1 ∧ ¬ InHammingBall h N r W1) ∧
    (∃ W2 : List Bool, W2.length = N ∧ ones W2 = r ∧
        InHammingBall h N r W2 ∧ ¬ InSwapNeighborhood k N r W2) :=
  two_ball_incomparability_ab hB ht hk1 h2kt h2k hm2 hmt hmh hS4

theorem main_obstruction3_generalized_cde_sharpness_ab {a b d B M : Nat}
    (ha : 2 ≤ a) (hab : a < b) (hd : 1 ≤ d) (hB : 8 ≤ B) (hbB : b < a ^ B)
    (hM1 : 2 * bitLen B + 32 ≤ M) (hM2 : 4 * B ≤ M) :
    (∃ (W : List Bool) (N r k : Nat),
      W.length = N ∧ ones W = r ∧ b ^ r < a ^ N ∧
      2 * M ^ 3 ≤ r ∧ r ≤ 9 * M ^ 3 ∧
      k ≤ 4400 * B ^ 3 * M ^ 2 ∧
      InSwapNeighborhood k N r W ∧
      ∀ F L, 1 ≤ F → F * d * r * b ^ (deficitMinus W) < a ^ L → cycComplexity W L = N) ∧
    (∃ (W : List Bool) (N r h : Nat),
      W.length = N ∧ ones W = r ∧ b ^ r < a ^ N ∧
      2 * M ^ 4 ≤ r ∧ r ≤ 9 * M ^ 4 ∧
      h ≤ 140 * B * M ^ 2 ∧
      InHammingBall h N r W ∧
      ∀ F L, 1 ≤ F → F * d * r * b ^ (deficitMinus W) < a ^ L → cycComplexity W L = N) :=
  obstruction3_generalized_cde_sharpness_ab ha hab hd hB hbB hM1 hM2

/-! ## Pillar 1: Unconditional Quadratic Reciprocity & Morphic-Christoffel Commutator Obstructions -/

theorem main_cycle_b_mod4_eq1_rot_diff_prime_3_mod4 {b N : Nat} {W : List Bool} {x : Nat → Nat}
    (hb : b % 4 = 1) (hb3 : 3 ≤ b) (hN : 2 ≤ N) (hr : 1 ≤ ones W)
    (hcyc : IsAbCycle 2 b 1 N W x) (s₁ s₂ : Nat) :
    ∃ p : Nat, IsPrime p ∧ p % 4 = 3 ∧
      p ∣ (2 ^ N - b ^ ones W) ∧
      p ∣ natAbsDiff (wordCAb 2 b (rotL s₁ W)) (wordCAb 2 b (rotL s₂ W)) :=
  cycle_b_mod4_eq1_rot_diff_has_prime_3_mod4 hb hb3 hN hr hcyc s₁ s₂

theorem main_cycle_5x1_rot_diff_character_suite {N : Nat} {W : List Bool} {x : Nat → Nat}
    (hN : 3 ≤ N) (hr : 1 ≤ ones W) (hcyc : IsAbCycle 2 5 1 N W x) (s₁ s₂ : Nat) :
    let D := 2 ^ N - 5 ^ ones W
    let diff := natAbsDiff (wordCAb 2 5 (rotL s₁ W)) (wordCAb 2 5 (rotL s₂ W))
    (∃ p, IsPrime p ∧ p % 4 = 3 ∧ p ∣ D ∧ p ∣ diff) ∧
    (N % 2 = 1 → ∃ p, IsPrime p ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧ p ∣ D ∧ p ∣ diff) ∧
    (ones W % 2 = 1 → ∃ p, IsPrime p ∧ (p % 8 = 3 ∨ p % 8 = 5) ∧ p ∣ D ∧ p ∣ diff) ∧
    (ones W % 2 = 0 → ∃ p, IsPrime p ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ p ∣ D ∧ p ∣ diff) ∧
    (N % 2 ≠ ones W % 2 → ∃ p, IsPrime p ∧ chi10Minus p = true ∧ p ∣ D ∧ p ∣ diff) :=
  cycle_5x1_rot_diff_character_suite hN hr hcyc s₁ s₂

theorem main_cycle_3xd_rot_diff_prime_5_7_mod8 {b d N : Nat} {W : List Bool} {x : Nat → Nat}
    (hb : b % 8 = 3) (hb3 : 3 ≤ b) (hd : 1 ≤ d) (hd_odd : d % 2 = 1)
    (hd_no57 : ∀ p, IsPrime p → p ∣ d → ¬ (p % 8 = 5 ∨ p % 8 = 7))
    (hN : 3 ≤ N) (hr : 1 ≤ ones W) (hcyc : IsAbCycle 2 b d N W x) (s₁ s₂ : Nat) :
    let D := 2 ^ N - b ^ ones W
    let D' := D / Nat.gcd D d
    ∃ p : Nat, IsPrime p ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧
      p ∣ D' ∧
      p ∣ natAbsDiff (wordCAb 2 b (rotL s₁ W)) (wordCAb 2 b (rotL s₂ W)) :=
  cycle_b_mod8_eq3_d_rot_diff_has_prime_5_7_mod8 hb hb3 hd hd_odd hd_no57 hN hr hcyc s₁ s₂

theorem main_christoffel_no_cycle_b_mod4_eq1 {b N n m q s : Nat} {x : Nat → Nat}
    (hb : b % 4 = 1) (hb3 : 3 ≤ b) (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1)
    (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 b 1 N (rotL s (repeatWord q (dStar n m))) x) : False :=
  christoffel_no_cycle_b_mod4_eq1 hb hb3 hm hmn hcop_nm hq hcyc

theorem main_christoffel_only_trivial_7x1 {N n m q s : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 7 1 N (rotL s (repeatWord q (dStar n m))) x) :
    n = 3 ∧ m = 1 :=
  christoffel_only_trivial_7x1 hm hmn hcop_nm hq hcyc

theorem main_morphic_5x1_no_cycle_of_sq_add_sq {N n m q s i j a c : Nat} {u v : List Bool} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcop_ac : Nat.gcd a c = 1)
    (hgamma : (commutatorGammaAb 2 5 u v).natAbs = 2 ^ i * 5 ^ j * (a ^ 2 + c ^ 2))
    (hrV : 1 ≤ ones (applyMorph u v (dStar n m)))
    (hV2 : 2 ≤ (applyMorph u v (dStar n m)).length)
    (hcyc : IsAbCycle 2 5 1 N (rotL s (repeatWord q (applyMorph u v (dStar n m)))) x) : False :=
  morphic_5x1_no_cycle_of_sq_add_sq hm hmn hcop_nm hq hcop_ac hgamma hrV hV2 hcyc

theorem main_exclusion_5x1_family_alpha {N n m q s k : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 5 1 N (rotL s (repeatWord q (applyMorph fam5AlphaU (fam5AlphaV k) (dStar n m)))) x) :
    False :=
  exclusion_5x1_family_alpha hm hmn hcop_nm hq hcyc

theorem main_exclusion_5x1_family_beta {N n m q s k : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 5 1 N (rotL s (repeatWord q (applyMorph fam5BetaU (fam5BetaV k) (dStar n m)))) x) :
    False :=
  exclusion_5x1_family_beta hm hmn hcop_nm hq hcyc

theorem main_exclusion_7x1_mersenne_smooth {N n m q s k : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 7 1 N (rotL s (repeatWord q (applyMorph (fam7MersU k) (fam7MersV k) (dStar n m)))) x) :
    False :=
  exclusion_7x1_mersenne_smooth hm hmn hcop_nm hq hcyc

theorem main_exclusion_7x1_family_110k {N n m q s k : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 7 1 N (rotL s (repeatWord q (applyMorph ([true, true] ++ List.replicate k false) [false] (dStar n m)))) x) :
    False :=
  exclusion_7x1_family_110k hm hmn hcop_nm hq hcyc

theorem main_exclusion_3xd_smooth_family {d N n m q s k : Nat} {x : Nat → Nat}
    (hd : 1 ≤ d) (hd_odd : d % 2 = 1)
    (hd_no57 : ∀ p, IsPrime p → p ∣ d → ¬ (p % 8 = 5 ∨ p % 8 = 7))
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 3 d N (rotL s (repeatWord q (applyMorph (List.replicate (k + 1) true ++ List.replicate 2 false)
      (List.replicate k true ++ List.replicate 2 false) (dStar n m)))) x) : False :=
  exclusion_3xd_smooth_family hd hd_odd hd_no57 hm hmn hcop_nm hq hcyc

theorem main_exclusion_5x1_law2_sub2sq {N n m q s k : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hm_odd : m % 2 = 1)
    (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hcyc : IsAbCycle 2 5 1 N (rotL s (repeatWord q (applyMorph famLaw2U (famLaw2V k) (dStar n m)))) x) :
    False :=
  exclusion_5x1_law2_sub2sq hm hmn hcop_nm hm_odd hq hk hcyc

theorem main_exclusion_3xd_law2_sub2sq {d N n m q s k : Nat} {x : Nat → Nat}
    (hd : 1 ≤ d) (hd_odd : d % 2 = 1)
    (hd_no35 : ∀ p, IsPrime p → p ∣ d → ¬ (p % 8 = 3 ∨ p % 8 = 5))
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hm_odd : m % 2 = 1)
    (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hcyc : IsAbCycle 2 3 d N (rotL s (repeatWord q (applyMorph famLaw2U (famLaw2V k) (dStar n m)))) x) :
    False :=
  exclusion_3xd_law2_sub2sq hd hd_odd hd_no35 hm hmn hcop_nm hm_odd hq hk hcyc

theorem main_morphic_3xd_no_cycle_of_a2_plus_2b2 {d N n m q s i j a c : Nat} {u v : List Bool} {x : Nat → Nat}
    (hd : 1 ≤ d) (hd_odd : d % 2 = 1)
    (hd_no57 : ∀ p, IsPrime p → p ∣ d → ¬ (p % 8 = 5 ∨ p % 8 = 7))
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcop_ac : Nat.gcd a c = 1)
    (hgamma : (commutatorGammaAb 2 3 u v).natAbs = 2 ^ i * 3 ^ j * (a ^ 2 + 2 * c ^ 2))
    (hrV : 1 ≤ ones (applyMorph u v (dStar n m)))
    (hV3 : 3 ≤ (applyMorph u v (dStar n m)).length)
    (hcyc : IsAbCycle 2 3 d N (rotL s (repeatWord q (applyMorph u v (dStar n m)))) x) : False :=
  morphic_3xd_no_cycle_of_a2_plus_2b2 hd hd_odd hd_no57 hm hmn hcop_nm hq hcop_ac hgamma hrV hV3 hcyc

theorem main_exclusion_3xd_law3a_plus2sq {d N n m q s k : Nat} {x : Nat → Nat}
    (hd : 1 ≤ d) (hd_odd : d % 2 = 1)
    (hd_no57 : ∀ p, IsPrime p → p ∣ d → ¬ (p % 8 = 5 ∨ p % 8 = 7))
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 3 d N (rotL s (repeatWord q (applyMorph fam3xdLaw3aU (fam3xdLaw3aV k) (dStar n m)))) x) :
    False :=
  exclusion_3xd_law3a_plus2sq hd hd_odd hd_no57 hm hmn hcop_nm hq hcyc

theorem main_exclusion_3xd_law3b_plus2sq {d N n m q s k : Nat} {x : Nat → Nat}
    (hd : 1 ≤ d) (hd_odd : d % 2 = 1)
    (hd_no57 : ∀ p, IsPrime p → p ∣ d → ¬ (p % 8 = 5 ∨ p % 8 = 7))
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 3 d N (rotL s (repeatWord q (applyMorph fam3xdLaw3bU (fam3xdLaw3bV k) (dStar n m)))) x) :
    False :=
  exclusion_3xd_law3b_plus2sq hd hd_odd hd_no57 hm hmn hcop_nm hq hcyc

theorem main_exclusion_5x1_law4_sub5sq {N n m q s k : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hnm_odd : (n - m) % 2 = 1)
    (hq : 1 ≤ q)
    (hcyc : IsAbCycle 2 5 1 N (rotL s (repeatWord q (applyMorph fam5Law4U (fam5Law4V k) (dStar n m)))) x) :
    False :=
  exclusion_5x1_law4_sub5sq hm hmn hcop_nm hnm_odd hq hcyc

theorem main_exclusion_5x1_law5_sub10sq {N n m q s k : Nat} {x : Nat → Nat}
    (hm : 1 ≤ m) (hmn : m < n) (hcop_nm : Nat.gcd n m = 1) (hn_odd : n % 2 = 1)
    (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hcyc : IsAbCycle 2 5 1 N (rotL s (repeatWord q (applyMorph fam5Law5U (fam5Law5V k) (dStar n m)))) x) :
    False :=
  exclusion_5x1_law5_sub10sq hm hmn hcop_nm hn_odd hq hk hcyc

/-! ## Pillar 3: Generalized Full Critical Entropy `F_C^sharp` & Closed `2^(-Θ(N^(1/3)))` Ceiling -/

theorem main_familyCSharpGen_card_lower_bound (c N r : Nat) (hc : 1 ≤ c) (hN : 27000 ≤ N)
    (hcK : c ≤ natCbrt N) (hKc : 4 * (c + 15) ≤ (natCbrt N) ^ 2)
    (hr_lo : 2 * N ≤ 7 * r) (hr_hi : 7 * r ≤ 5 * N) :
    binCoeff N r ≤
      ((allBoolLists N).filter (inFamilyCSharpGenBool c N r)).length * 2 ^ ((c + 11) * natCbrt N) :=
  familyCSharpGen_card_lower_bound c N r hc hN hcK hKc hr_lo hr_hi

theorem main_familyCSharpGen_irrationality_ab {a b d μ C c N r : Nat} {W : List Bool} {x : Nat → Nat}
    (hlog : LogABIrrationalityMeasure a b μ C) (hab : a < b) (hd : 1 ≤ d)
    (hc : 1 ≤ c) (hbc : 2 * b ^ 8 ≤ a ^ c)
    (hK4 : 4 ≤ natCbrt N) (hcK : c + 1 ≤ natCbrt N)
    (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : IsAbCycle a b d N W x) (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hFC : InFamilyCSharpGen c N r W)
    (hN_thresh : C * N ^ μ * d * r * b ^ 16 < 2 ^ (natCbrt N)) : False :=
  theorem_familyCSharpGen_irrationality_ab hlog hab hd hc hbc hK4 hcK hr hrN hcyc hprim hFC hN_thresh

theorem main_familyCSharpGen_subexp_ab {a b d C c N r : Nat} {W : List Bool} {x : Nat → Nat}
    (hsub : LogABSubexpMeasure a b C) (hab : a < b) (hd : 1 ≤ d)
    (hc : 1 ≤ c) (hbc : 2 * b ^ 8 ≤ a ^ c)
    (hK4 : 4 ≤ natCbrt N) (hcK : c + 1 ≤ natCbrt N)
    (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : IsAbCycle a b d N W x) (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hFC : InFamilyCSharpGen c N r W)
    (hN_thresh : a ^ (C * (bitLen N) ^ 2) * d * r * b ^ 16 < 2 ^ (natCbrt N)) : False :=
  theorem_familyCSharpGen_subexp_ab hsub hab hd hc hbc hK4 hcK hr hrN hcyc hprim hFC hN_thresh

theorem main_cde_cube_root_ceiling_ab (a b N r : Nat)
    (ha : 2 ≤ a) (hab : a < b) (hN : 27 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hbal_lo : N ≤ 4 * r) (hbal_hi : 4 * r ≤ 3 * N) :
    let reachable := (fixedWeightWords N r).filter (cdeReachableBoolAb a b N)
    2 ^ (natCbrt N / 99) * reachable.length ≤
      (N * (N - 1) / 2 + 1) * (N + 1) * binCoeff N r :=
  cde_cube_root_ceiling_ab a b N r ha hab hN hr hrN hbal_lo hbal_hi

theorem main_familyCSharpGen_two_sided_ceiling_ab (a b c N r : Nat)
    (ha : 2 ≤ a) (hab : a < b) (hc : 1 ≤ c) (hbc : 2 * b ^ 8 ≤ a ^ c)
    (hN : 27000 ≤ N) (hcK : c + 1 ≤ natCbrt N) (hKc : 4 * (c + 15) ≤ (natCbrt N) ^ 2)
    (hb16 : b ^ 16 < 2 ^ (natCbrt N))
    (hr_lo : 2 * N ≤ 7 * r) (hr_hi : 7 * r ≤ 5 * N) :
    let FC := (allBoolLists N).filter (inFamilyCSharpGenBool c N r)
    binCoeff N r ≤ FC.length * 2 ^ ((c + 11) * natCbrt N) ∧
    2 ^ (natCbrt N / 99) * FC.length ≤ (N * (N - 1) / 2 + 1) * (N + 1) * binCoeff N r :=
  familyCSharpGen_two_sided_ceiling_ab a b c N r ha hab hc hbc hN hcK hKc hb16 hr_lo hr_hi

/-! ## Pillar 4: Multi-Base Subexponential Downgrade & Steiner-Asymmetric Bounds -/

theorem main_theorem_T5_subexp_ab {a b d C N r k : Nat} {W : List Bool} {x : Nat → Nat}
    (hsub : LogABSubexpMeasure a b C) (hab : a < b) (hd : 1 ≤ d)
    (hr8 : 8 ≤ r) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hA3 : (M_subexp_gen b d C r + 3) / 3 + 1 < natCbrt (2 * r))
    (hk : k ≤ (natCbrt (2 * r) - (M_subexp_gen b d C r + 3) / 3) ^ 2 / 2 - 1)
    (hnb : InSwapNeighborhood k N r W) : False :=
  theorem_T5_subexp_ab hsub hab hd hr8 hcyc hones hprim hA3 hk hnb

theorem main_theorem_T6_subexp_ab {a b d C N r h : Nat} {W : List Bool} {x : Nat → Nat}
    (hsub : LogABSubexpMeasure a b C) (hab : a < b) (hd : 1 ≤ d)
    (hr4 : 4 ≤ r) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hh : h + M_subexp_gen b d C r + 3 ≤ natSqrt (2 * r))
    (hnb : InHammingBall h N r W) : False :=
  theorem_T6_subexp_ab hsub hab hd hr4 hcyc hones hprim hh hnb

theorem main_theorem_familyA_subexp_breakdown_ab (a b d C m B_bal N r L : Nat)
    (ha : 2 ≤ a) (hab : a < b) (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hr : 1 ≤ r) (hrN : r < N)
    (hbal : N ≤ B_bal * Nat.min r (N - r))
    (hL_cde : a ^ (C * (bitLen N) ^ 2) * d * r * b ^ 2 < a ^ L)
    (hreg : m * B_bal ≤ C * bitLen N) :
    let minW := Nat.min r (N - r)
    let ell := (L * minW + N - 1) / N + 1
    N < (L + 3) * (m * 2 ^ ((ell + m - 1) / m) + ell + m) :=
  theorem_familyA_subexp_breakdown_ab a b d C m B_bal N r L ha hab hd hm hr hrN hbal hL_cde hreg

theorem main_theorem_G1_asymmetric_master_ab (a b d p q N r : Nat)
    (ha : 2 ≤ a) (hab : a < b) (hd : 1 ≤ d) (hcop : Nat.gcd a b = 1)
    (hp : 1 ≤ p) (hpq : p < q) (hmagic_base : a ^ (q - p) * (a + b) ^ p ≤ (2 * b) ^ p)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (hba : b ^ r < a ^ N) :
    let D := a ^ N - b ^ r
    let hits := (allBoolLists N).filter (fun W => decide (ones W = r ∧ D ∣ d * wordCAb a b W))
    D * hits.length ≤ (D + d * a ^ (q - 1) * b ^ r) * 2 ^ (p * ((N - r) / q)) :=
  theorem_G1_asymmetric_master_ab a b d p q N r ha hab hd hcop hp hpq hmagic_base hN hr hrN hba

theorem main_theorem_G1_asymmetric_negative_control_ab (a b d p q N r : Nat)
    (ha : 2 ≤ a) (hab : a < b) (hd : 1 ≤ d) (hcop : Nat.gcd a b = 1)
    (hp : 1 ≤ p) (hpq : p < q) (hmagic_base : a ^ (q - p) * (a + b) ^ p ≤ (2 * b) ^ p)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (hab_lt : a ^ N < b ^ r) :
    let Dm := b ^ r - a ^ N
    let hits := (allBoolLists N).filter (fun W => decide (ones W = r ∧ Dm ∣ d * wordCAb a b W))
    Dm * hits.length ≤ (Dm + d * a ^ (q - 1) * b ^ r) * 2 ^ (p * ((N - r) / q)) :=
  theorem_G1_asymmetric_negative_control_ab a b d p q N r ha hab hd hcop hp hpq hmagic_base hN hr hrN hab_lt

/-! ## Empirical Calibration: Known Positive & Signed Cycles Verification Suite -/

theorem main_known_cycles_calibration_suite :
    (IsAbCycle 2 3 1 2 (parityWordOf orb_3x1_1) (orbitFn orb_3x1_1) ∧
      cycComplexity (parityWordOf orb_3x1_1) 0 = 1 ∧ cycComplexity (parityWordOf orb_3x1_1) 1 = 2) ∧
    (IsAbCycle 2 5 1 5 (parityWordOf orb_5x1_1) (orbitFn orb_5x1_1) ∧
      cycComplexity (parityWordOf orb_5x1_1) 2 = 4 ∧ cycComplexity (parityWordOf orb_5x1_1) 3 = 5) ∧
    (IsAbCycle 2 5 1 7 (parityWordOf orb_5x1_13) (orbitFn orb_5x1_13) ∧
      deficitMinus (parityWordOf orb_5x1_13) = 2 ∧ deltaCyc 7 3 (parityWordOf orb_5x1_13) = 2 ∧
      cycComplexity (parityWordOf orb_5x1_13) 3 = 6 ∧ cycComplexity (parityWordOf orb_5x1_13) 4 = 7 ∧
      commutatorGammaAb 2 5 [true, true, true] [false, false, false, false] = -585) ∧
    (IsAbCycle 2 5 1 7 (parityWordOf orb_5x1_17) (orbitFn orb_5x1_17) ∧
      deficitMinus (parityWordOf orb_5x1_17) = 2 ∧ deltaCyc 7 3 (parityWordOf orb_5x1_17) = 1 ∧
      cycComplexity (parityWordOf orb_5x1_17) 4 = 6 ∧ cycComplexity (parityWordOf orb_5x1_17) 5 = 7 ∧
      commutatorGammaAb 2 5 [true, true, false, false] [true, false, false] = -30) ∧
    (IsAbCycle 2 7 1 3 (parityWordOf orb_7x1_1) (orbitFn orb_7x1_1) ∧
      parityWordOf orb_7x1_1 = dStar 3 1 ∧
      cycComplexity (parityWordOf orb_7x1_1) 1 = 2 ∧ cycComplexity (parityWordOf orb_7x1_1) 2 = 3) ∧
    (IsNegAbCycle 2 3 1 1 (parityWordOf orb_3xm1_1) (orbitFn orb_3xm1_1) ∧
      deficitMinus (parityWordOf orb_3xm1_1) = 0 ∧ deltaCyc 1 1 (parityWordOf orb_3xm1_1) = 0 ∧
      cycComplexity (parityWordOf orb_3xm1_1) 1 = 1) ∧
    (IsNegAbCycle 2 3 1 3 (parityWordOf orb_3xm1_5) (orbitFn orb_3xm1_5) ∧
      parityWordOf orb_3xm1_5 = dStar 3 2 ∧
      cycComplexity (parityWordOf orb_3xm1_5) 1 = 2 ∧ cycComplexity (parityWordOf orb_3xm1_5) 2 = 3) ∧
    (IsNegAbCycle 2 3 1 11 (parityWordOf orb_3xm1_17) (orbitFn orb_3xm1_17) ∧
      deficitMinus (parityWordOf orb_3xm1_17) = 2 ∧ deltaCyc 11 7 (parityWordOf orb_3xm1_17) = 3 ∧
      cycComplexity (parityWordOf orb_3xm1_17) 4 = 9 ∧ cycComplexity (parityWordOf orb_3xm1_17) 5 = 11) ∧
    (IsNegAbCycle 2 5 1 2 (parityWordOf orb_5xm1_1) (orbitFn orb_5xm1_1) ∧
      cycComplexity (parityWordOf orb_5xm1_1) 0 = 1 ∧ cycComplexity (parityWordOf orb_5xm1_1) 1 = 2) ∧
    (IsAbCycle 2 3 5 5 (parityWordOf orb_3x5_19) (orbitFn orb_3x5_19) ∧
      deficitMinus (parityWordOf orb_3x5_19) = 2 ∧ deltaCyc 5 3 (parityWordOf orb_3x5_19) = 1 ∧
      cycComplexity (parityWordOf orb_3x5_19) 2 = 4 ∧ cycComplexity (parityWordOf orb_3x5_19) 3 = 5) ∧
    (IsAbCycle 2 3 5 5 (parityWordOf orb_3x5_23) (orbitFn orb_3x5_23) ∧
      parityWordOf orb_3x5_23 = dStar 5 3 ∧
      cycComplexity (parityWordOf orb_3x5_23) 3 = 4 ∧ cycComplexity (parityWordOf orb_3x5_23) 4 = 5) ∧
    (IsAbCycle 2 3 5 27 (parityWordOf orb_3x5_187) (orbitFn orb_3x5_187) ∧
      deficitMinus (parityWordOf orb_3x5_187) = 3 ∧
      cycComplexity (parityWordOf orb_3x5_187) 6 < 27 ∧ cycComplexity (parityWordOf orb_3x5_187) 7 = 27) ∧
    (IsAbCycle 2 3 7 4 (parityWordOf orb_3x7_5) (orbitFn orb_3x7_5) ∧
      cycComplexity (parityWordOf orb_3x7_5) 1 = 2 ∧ cycComplexity (parityWordOf orb_3x7_5) 2 = 4) :=
  known_cycles_calibration_suite

/-! ## Audited Non-Primitive Tight-Critical-Line Anti-Vacuity Witnesses & Subexp Non-Primitive Downgrades -/

theorem main_theorem_T5_nonprimitive_hsub_witness :
    ∃ N r k : Nat, 1 ≤ r ∧ r < N ∧ 2 ∣ N ∧ 2 ∣ r ∧ 1 ≤ k ∧
      ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
        8 ≤ r' ∧ (M_T5_gen 3 1 14 458 r' + 3) / 3 + 1 < natCbrt (2 * r') ∧
        k / q ≤ (natCbrt (2 * r') - (M_T5_gen 3 1 14 458 r' + 3) / 3) ^ 2 / 2 - 1 :=
  theorem_T5_nonprimitive_hsub_witness

theorem main_theorem_T6_nonprimitive_hsub_witness :
    ∃ N r h : Nat, 1 ≤ r ∧ r < N ∧ 2 ∣ N ∧ 2 ∣ r ∧ 1 ≤ h ∧
      ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
        4 ≤ r' ∧ h / q + M_T5_gen 3 1 14 458 r' + 3 ≤ natSqrt (2 * r') :=
  theorem_T6_nonprimitive_hsub_witness

theorem main_theorem_T5_subexp_nonprimitive_ab {a b d C N r k : Nat} {W : List Bool} {x : Nat → Nat}
    (hsub_m : LogABSubexpMeasure a b C) (hab : a < b) (hd : 1 ≤ d) (hnd_ad : ¬ (a ∣ d))
    (hr : 1 ≤ r) (hrN : r < N) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hsub : ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
      8 ≤ r' ∧ (M_subexp_gen b d C r' + 3) / 3 + 1 < natCbrt (2 * r') ∧
      k / q ≤ (natCbrt (2 * r') - (M_subexp_gen b d C r' + 3) / 3) ^ 2 / 2 - 1)
    (hnb : InSwapNeighborhood k N r W) : False :=
  theorem_T5_subexp_nonprimitive_ab hsub_m hab hd hnd_ad hr hrN hcyc hones hsub hnb

theorem main_theorem_T6_subexp_nonprimitive_ab {a b d C N r h : Nat} {W : List Bool} {x : Nat → Nat}
    (hsub_m : LogABSubexpMeasure a b C) (hab : a < b) (hd : 1 ≤ d) (hnd_ad : ¬ (a ∣ d))
    (hr : 1 ≤ r) (hrN : r < N) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hsub : ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
      4 ≤ r' ∧ h / q + M_subexp_gen b d C r' + 3 ≤ natSqrt (2 * r'))
    (hnb : InHammingBall h N r W) : False :=
  theorem_T6_subexp_nonprimitive_ab hsub_m hab hd hnd_ad hr hrN hcyc hones hsub hnb

theorem main_theorem_T5_subexp_nonprimitive_witness_2_5 :
    ∃ N r k : Nat, 1 ≤ r ∧ r < N ∧ 2 ∣ N ∧ 2 ∣ r ∧ 1 ≤ k ∧
      ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
        8 ≤ r' ∧ (M_subexp_gen 5 1 30 r' + 3) / 3 + 1 < natCbrt (2 * r') ∧
        k / q ≤ (natCbrt (2 * r') - (M_subexp_gen 5 1 30 r' + 3) / 3) ^ 2 / 2 - 1 :=
  theorem_T5_subexp_nonprimitive_witness_2_5

theorem main_theorem_T6_subexp_nonprimitive_witness_2_5 :
    ∃ N r h : Nat, 1 ≤ r ∧ r < N ∧ 2 ∣ N ∧ 2 ∣ r ∧ 1 ≤ h ∧
      ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
        4 ≤ r' ∧ h / q + M_subexp_gen 5 1 30 r' + 3 ≤ natSqrt (2 * r') :=
  theorem_T6_subexp_nonprimitive_witness_2_5

end PxqCycles
