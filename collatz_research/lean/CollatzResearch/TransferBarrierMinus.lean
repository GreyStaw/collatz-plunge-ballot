import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.CarryConservationAndHalf1Flow
import CollatzResearch.WaveCocycleLTE
import CollatzResearch.ExceptionalSetStructure
import CollatzResearch.ResidueBlindnessBarrier
import CollatzResearch.SeedLocalization

/-!
# Stage 10 — Track C: Transfer Barrier for `TMinus` (`TransferBarrierMinus.lean`)

Pure `Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorryAx`, zero `native_decide`,
zero large-range enumeration):
1. **Component Closed & Component of 5 / 1 for `TMinus`**:
   `ComponentClosedMinus`, `Comp5Minus`, `Comp1Minus`, `comp5Minus_nonempty`,
   `componentClosedMinus_comp5Minus`, `not_comp5Minus_one`, `comp1Minus_nonempty`,
   `componentClosedMinus_comp1Minus`.
2. **F3 Analogues for `TMinus`**:
   `iterTMinus_add_mul_pow2`, `TMinus_mod3_ne_zero_of_odd`,
   `iterTMinus_mod3_ne_zero_of_oddCountMinus_pos`, `oddCountMinus_eq_zero_imp_pow2_dvd`,
   `componentClosedMinus_pow3_unit_dense`, `componentClosedMinus_pow2_dense`,
   `componentClosedMinus_mod_pow2_mul_pow3_dense`.
3. **A3–A5 Analogues for `Comp5Minus` (minimum `c = 5`)**:
   `comp5Minus_min_constraints`, `survivingResiduesMinus`, `comp5Minus_residue_localized`,
   `solve3xAdd1EqMod`, `bitPackMinus`, `unbitPackMinus`, `bitPackMinus_zero_bijection_lt_pow2`,
   `survivingResiduesMinus_length_eq_heavyWords`, `survivingResiduesMinus_markov_bound`,
   `survivingResiduesMinus_geometric_bound`.
4. **Transfer Theorem (`No-Go #6（集合层转移，Lean 定理级）`)**:
   `ComponentBarrierSchemas`, `exceptionalSet_models_schemas`,
   `comp5Minus_models_schemas`, `transfer_barrier_minus_nogo6`.
-/

namespace CollatzResearch

/-! ## Local Helpers (Pure `Init`) -/

private theorem le_of_mul_le_mul_right_tm {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b :=
  Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm c a, Nat.mul_comm c b]; exact h) hc

private theorem lt_pow2_tm (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow_lt_pow_left_tm {a b q : Nat} (hab : a < b) (hq : 1 ≤ q) : a ^ q < b ^ q := by
  by_cases ha0 : a = 0
  · subst ha0
    have hq_eq : q = (q - 1) + 1 := by omega
    rw [hq_eq, Nat.pow_succ 0, Nat.mul_zero]
    exact Nat.pow_pos (Nat.zero_lt_of_lt hab)
  · induction q with
    | zero => omega
    | succ q ih =>
      cases q with
      | zero => simpa using hab
      | succ q' =>
        have hih := ih (by omega)
        rw [Nat.pow_succ a (q' + 1), Nat.pow_succ b (q' + 1)]
        have hpos : 0 < b ^ (q' + 1) := Nat.pow_pos (by omega)
        have h1 : a ^ (q' + 1) * a < b ^ (q' + 1) * a :=
          Nat.mul_lt_mul_of_pos_right hih (by omega)
        have h2 : b ^ (q' + 1) * a < b ^ (q' + 1) * b :=
          Nat.mul_lt_mul_of_pos_left hab hpos
        exact Nat.lt_trans h1 h2

private theorem pow_lt_pow_right_tm {x a b : Nat} (hx : 1 < x) (hab : a < b) : x ^ a < x ^ b := by
  have hxpos : 0 < x := by omega
  have hle : a + 1 ≤ b := hab
  have h1 : x ^ a < x ^ (a + 1) := by
    rw [Nat.pow_succ]
    have hpow : 0 < x ^ a := Nat.pow_pos hxpos
    have hmul : x ^ a * 1 < x ^ a * x := Nat.mul_lt_mul_of_pos_left hx hpow
    simpa [Nat.mul_one] using hmul
  have h2 : x ^ (a + 1) ≤ x ^ b := Nat.pow_le_pow_right hxpos hle
  exact Nat.lt_of_lt_of_le h1 h2

private theorem pow_mod_eq_one_tm {a m : Nat} (hm : 1 < m) (ha : a % m = 1) (t : Nat) :
    a ^ t % m = 1 := by
  induction t with
  | zero => exact Nat.mod_eq_of_lt hm
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, ha, Nat.one_mul, Nat.mod_eq_of_lt hm]

private theorem dvd_sub_of_mod_eq_tm {a b M : Nat} (hM : 0 < M) (ha : a ≤ b)
    (hmod : a % M = b % M) : M ∣ b - a := by
  have ha_eq : a = M * (a / M) + a % M := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod a M).symm
  have hb_eq : b = M * (b / M) + b % M := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod b M).symm
  have hdiv_le : a / M ≤ b / M := by
    have hmul_le : M * (a / M) ≤ M * (b / M) := by omega
    exact Nat.le_of_mul_le_mul_left hmul_le hM
  refine ⟨b / M - a / M, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem pow3_dvd_of_dvd_mul_coprime3_tm {q : Nat} (hq : q % 3 ≠ 0) :
    ∀ (v y : Nat), 3 ^ v ∣ y * q → 3 ^ v ∣ y := by
  intro v
  induction v with
  | zero => intro y _; exact Nat.one_dvd y
  | succ v ih =>
    intro y h
    have hy3 : y % 3 = 0 := by
      rcases h with ⟨k, hk⟩
      have h0 : (y * q) % 3 = 0 := by
        rw [hk, Nat.pow_succ]
        have : 3 ^ v * 3 * k = 3 * (3 ^ v * k) := by ac_rfl
        rw [this]; omega
      have hmod : (y * q) % 3 = ((y % 3) * (q % 3)) % 3 := Nat.mul_mod y q 3
      have hqc : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hqc with h1 | h2
      · rw [h1] at hmod; omega
      · rw [h2] at hmod; omega
    have hy_eq : y = 3 * (y / 3) := by omega
    have hnext : 3 ^ v ∣ (y / 3) * q := by
      rcases h with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hy_eq, Nat.pow_succ] at hk
      have hL : 3 * (y / 3) * q = 3 * ((y / 3) * q) := by ac_rfl
      have hR : 3 ^ v * 3 * k = 3 * (3 ^ v * k) := by ac_rfl
      rw [hL, hR] at hk
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hk
    rcases ih (y / 3) hnext with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hy_eq, ht, Nat.pow_succ]
    ac_rfl

private theorem pow2_mul_pow3_dvd_of_dvd_and_dvd_tm :
    ∀ k K d : Nat, 2 ^ k ∣ d → 3 ^ K ∣ d → 2 ^ k * 3 ^ K ∣ d := by
  intro k
  induction k with
  | zero =>
    intro K d _ h3
    simpa using h3
  | succ k ih =>
    intro K d h2 h3
    have h2_even : d % 2 = 0 := by
      rcases h2 with ⟨q, hq⟩
      have h1 : d = 2 * (2 ^ k * q) := by
        rw [hq, Nat.pow_succ]
        ac_rfl
      rw [h1]
      omega
    have hd_eq : d = (d / 2) * 2 := by omega
    have h2_half : 2 ^ k ∣ d / 2 := by
      rcases h2 with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.pow_succ] at hq
      have h2d : 2 * (d / 2) = d := by omega
      have h1 : 2 * (d / 2) = 2 * (2 ^ k * q) := by
        rw [h2d, hq]
        ac_rfl
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h1
    have h3_half : 3 ^ K ∣ d / 2 := by
      rw [hd_eq] at h3
      exact pow3_dvd_of_dvd_mul_coprime3_tm (by decide : 2 % 3 ≠ 0) K (d / 2) h3
    rcases ih K (d / 2) h2_half h3_half with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [Nat.pow_succ]
    have h_assoc : 2 ^ k * 2 * 3 ^ K * q = (2 ^ k * 3 ^ K * q) * 2 := by ac_rfl
    rw [h_assoc, ← hq]
    exact hd_eq

private theorem pow3_odd_tm (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem euclid_pow2_dvd_tm : ∀ (L S z : Nat), 2 ^ L ∣ 3 ^ S * z → 2 ^ L ∣ z := by
  intro L
  induction L with
  | zero => intro _ z _; exact Nat.one_dvd z
  | succ L ih =>
    intro S z hdvd
    rcases hdvd with ⟨q, hq⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ L) 2] at hq
    have hmod : (3 ^ S * z) % 2 = 0 := by rw [hq, Nat.mul_assoc]; omega
    have h3odd := pow3_odd_tm S
    have hz_even : z % 2 = 0 := by
      have hm := Nat.mul_mod (3 ^ S) z 2
      rw [hmod, h3odd, Nat.one_mul] at hm
      omega
    have hz2 : z = 2 * (z / 2) := by omega
    rw [hz2, Nat.mul_left_comm (3 ^ S) 2 (z / 2), Nat.mul_assoc 2 (2 ^ L) q] at hq
    have hL_eq : 2 ^ L * q = 3 ^ S * (z / 2) := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq.symm
    obtain ⟨r, hr⟩ := ih S (z / 2) ⟨q, hL_eq.symm⟩
    refine ⟨r, ?_⟩
    rw [hz2, hr, Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc]

/-! ## Section 1: `TMinus` Basic Algebra, `ComponentClosedMinus`, `Comp5Minus` & `Comp1Minus` -/

private theorem TMinus_pos_tm {n : Nat} (hn : 1 ≤ n) : 1 ≤ TMinus n := by
  unfold TMinus
  split <;> omega

private theorem iterTMinus_pos_tm (k : Nat) {n : Nat} (hn : 1 ≤ n) : 1 ≤ iterTMinus k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (TMinus_pos_tm hn)

private theorem TMinus_even_tm (m : Nat) : TMinus (2 * m) = m := by
  unfold TMinus
  have h : (2 * m) % 2 = 0 := by omega
  simp [h]

private theorem TMinus_odd_tm (m : Nat) : TMinus (2 * m + 1) = 3 * m + 1 := by
  unfold TMinus
  have h : (2 * m + 1) % 2 ≠ 0 := by omega
  simp [h]
  omega

private theorem iterTMinus_add_tm (a b n : Nat) :
    iterTMinus (a + b) n = iterTMinus b (iterTMinus a n) := by
  induction a generalizing n with
  | zero => simp [iterTMinus]
  | succ a ih => rw [Nat.succ_add, iterTMinus, iterTMinus, ih]

private theorem iterTMinus_one_tm (t : Nat) : iterTMinus t 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterTMinus_succ_right, ih]
    decide

private theorem oddCountMinus_succ_left (k x : Nat) :
    oddCountMinus (k + 1) x = x % 2 + oddCountMinus k (TMinus x) := by
  induction k generalizing x with
  | zero => simp [oddCountMinus, parityMinus, iterTMinus]
  | succ k ih =>
    have hpar_shift : parityMinus (k + 1) x = parityMinus k (TMinus x) := rfl
    unfold oddCountMinus
    rw [ih x, hpar_shift, Nat.add_assoc]

private theorem oddCountMinus_add_tm (a b n : Nat) :
    oddCountMinus (a + b) n = oddCountMinus a n + oddCountMinus b (iterTMinus a n) := by
  induction b with
  | zero => simp [oddCountMinus]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    simp only [oddCountMinus, ih]
    have hp : parityMinus (a + b) n = parityMinus b (iterTMinus a n) := by
      unfold parityMinus
      rw [iterTMinus_add_tm]
    rw [hp]
    omega

private theorem oddCountMinus_le_tm (k n : Nat) : oddCountMinus k n ≤ k := by
  induction k with
  | zero => simp [oddCountMinus]
  | succ k ih =>
    simp only [oddCountMinus]
    have hp : parityMinus k n ≤ 1 := by unfold parityMinus; omega
    omega

private theorem oddCountMinus_and_correction_eq_of_parity_eq (k x y : Nat)
    (hpar : ∀ j : Nat, j < k → parityMinus j x = parityMinus j y) :
    oddCountMinus k x = oddCountMinus k y ∧
    correctionTermMinus k x = correctionTermMinus k y := by
  induction k with
  | zero => simp [oddCountMinus, correctionTermMinus]
  | succ k ih =>
    have hprev := ih (fun j hj => hpar j (by omega))
    have hpk := hpar k (by omega)
    simp only [oddCountMinus, correctionTermMinus]
    rw [hprev.1, hprev.2, hpk]
    exact ⟨rfl, rfl⟩

private theorem tminus_trajectory_identity_all (k n : Nat) :
    2 ^ k * iterTMinus k n + correctionTermMinus k n = 3 ^ oddCountMinus k n * n := by
  cases n with
  | zero =>
    have h0 : ∀ t : Nat,
        iterTMinus t 0 = 0 ∧ oddCountMinus t 0 = 0 ∧ correctionTermMinus t 0 = 0 := by
      intro t
      induction t with
      | zero => simp [iterTMinus, oddCountMinus, correctionTermMinus]
      | succ t ih =>
        have hT0 : TMinus 0 = 0 := by decide
        have hp0 : parityMinus t 0 = 0 := by unfold parityMinus; rw [ih.1]
        have hit : iterTMinus (t + 1) 0 = 0 := by
          rw [iterTMinus_succ_right, ih.1, hT0]
        simp only [oddCountMinus, correctionTermMinus, hp0, ↓reduceIte, Nat.add_zero]
        exact ⟨hit, ih.2.1, ih.2.2⟩
    rcases h0 k with ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    simp
  | succ n' =>
    exact tminus_trajectory_identity k (Nat.succ_pos n')

/-- A predicate on `Nat` is `TMinus`-component-closed if it consists of positive integers
    closed under `TMinus`, doubling `2 * n`, and the odd predecessor `(2 * n + 1) / 3` when
    `n % 3 = 1`. -/
def ComponentClosedMinus (S : Nat → Prop) : Prop :=
  (∀ n : Nat, S n → 1 ≤ n) ∧
  (∀ n : Nat, S n → S (TMinus n)) ∧
  (∀ n : Nat, S n → S (2 * n)) ∧
  (∀ n : Nat, S n → n % 3 = 1 → S ((2 * n + 1) / 3))

/-- The `TMinus`-component of `5`: positive integers reaching `5` under `iterTMinus`. -/
def Comp5Minus (n : Nat) : Prop :=
  1 ≤ n ∧ ∃ t : Nat, iterTMinus t n = 5

/-- The `TMinus`-component of `1`: positive integers reaching `1` under `iterTMinus`. -/
def Comp1Minus (n : Nat) : Prop :=
  1 ≤ n ∧ ∃ t : Nat, iterTMinus t n = 1

theorem comp5Minus_nonempty : ∃ n : Nat, Comp5Minus n :=
  ⟨5, by decide, 0, rfl⟩

theorem comp1Minus_nonempty : ∃ n : Nat, Comp1Minus n :=
  ⟨1, by decide, 0, rfl⟩

theorem componentClosedMinus_comp5Minus : ComponentClosedMinus Comp5Minus := by
  refine ⟨fun _ h => h.1, ?_, ?_, ?_⟩
  · rintro n ⟨hn, t, ht⟩
    refine ⟨TMinus_pos_tm hn, ?_⟩
    cases t with
    | zero =>
      simp [iterTMinus] at ht
      subst ht
      refine ⟨2, ?_⟩
      have h3 : iterTMinus 3 5 = 5 := TMinus_cycle_5
      simpa [iterTMinus] using h3
    | succ t' =>
      exact ⟨t', ht⟩
  · rintro n ⟨hn, t, ht⟩
    refine ⟨by omega, t + 1, ?_⟩
    rw [iterTMinus, TMinus_even_tm]
    exact ht
  · rintro n ⟨hn, t, ht⟩ hmod
    let q := (2 * n + 1) / 3
    have h3q : 3 * q = 2 * n + 1 := by dsimp only [q]; omega
    have hq_pos : 1 ≤ q := by dsimp only [q]; omega
    have hq_odd : q % 2 = 1 := by omega
    have hTq : TMinus q = n := by
      unfold TMinus
      have hne : q % 2 ≠ 0 := by omega
      simp [hne]
      omega
    refine ⟨hq_pos, t + 1, ?_⟩
    rw [iterTMinus, hTq]
    exact ht

theorem componentClosedMinus_comp1Minus : ComponentClosedMinus Comp1Minus := by
  refine ⟨fun _ h => h.1, ?_, ?_, ?_⟩
  · rintro n ⟨hn, t, ht⟩
    refine ⟨TMinus_pos_tm hn, ?_⟩
    cases t with
    | zero =>
      simp [iterTMinus] at ht
      subst ht
      exact ⟨0, by decide⟩
    | succ t' =>
      exact ⟨t', ht⟩
  · rintro n ⟨hn, t, ht⟩
    refine ⟨by omega, t + 1, ?_⟩
    rw [iterTMinus, TMinus_even_tm]
    exact ht
  · rintro n ⟨hn, t, ht⟩ hmod
    let q := (2 * n + 1) / 3
    have h3q : 3 * q = 2 * n + 1 := by dsimp only [q]; omega
    have hq_pos : 1 ≤ q := by dsimp only [q]; omega
    have hq_odd : q % 2 = 1 := by omega
    have hTq : TMinus q = n := by
      unfold TMinus
      have hne : q % 2 ≠ 0 := by omega
      simp [hne]
      omega
    refine ⟨hq_pos, t + 1, ?_⟩
    rw [iterTMinus, hTq]
    exact ht

theorem not_comp5Minus_one : ¬ Comp5Minus 1 := by
  rintro ⟨_, t, ht⟩
  rw [iterTMinus_one_tm t] at ht
  omega

theorem componentClosedMinus_iff_TMinus {S : Nat → Prop} (hS : ComponentClosedMinus S)
    {n : Nat} (hn : 1 ≤ n) : S n ↔ S (TMinus n) := by
  constructor
  · exact hS.2.1 n
  · intro hTn
    by_cases hev : n % 2 = 0
    · have hTeq : TMinus n = n / 2 := by
        unfold TMinus
        simp [hev]
      have hmul : 2 * TMinus n = n := by rw [hTeq]; omega
      rw [← hmul]
      exact hS.2.2.1 (TMinus n) hTn
    · have hodd : n % 2 = 1 := by omega
      have hTeq : TMinus n = 3 * (n / 2) + 1 := by
        unfold TMinus
        have hne : n % 2 ≠ 0 := by omega
        simp [hne]
        omega
      have hmod3 : TMinus n % 3 = 1 := by omega
      have hpred : (2 * TMinus n + 1) / 3 = n := by omega
      rw [← hpred]
      exact hS.2.2.2 (TMinus n) hTn hmod3

theorem componentClosedMinus_iterTMinus_iff {S : Nat → Prop} (hS : ComponentClosedMinus S)
    (k : Nat) {n : Nat} (hn : 1 ≤ n) : S n ↔ S (iterTMinus k n) := by
  induction k generalizing n with
  | zero => simp [iterTMinus]
  | succ k ih =>
    rw [iterTMinus]
    exact (componentClosedMinus_iff_TMinus hS hn).trans (ih (TMinus_pos_tm hn))

/-! ## Section 2: F3 Analogues for `TMinus` -/

theorem iterTMinus_add_mul_pow2 (d : Nat) :
    ∀ (m x : Nat),
      (∀ j, j < d → parityMinus j (x + m * 2 ^ d) = parityMinus j x) ∧
      iterTMinus d (x + m * 2 ^ d) = iterTMinus d x + m * 3 ^ (oddCountMinus d x) := by
  induction d with
  | zero =>
    intro m x
    exact ⟨fun _ hj => by omega, by simp [iterTMinus, oddCountMinus]⟩
  | succ d ihd =>
    intro m x
    have h2 : m * 2 ^ (d + 1) = 2 * (m * 2 ^ d) := by
      rw [Nat.pow_succ]; ac_rfl
    have hmod : (x + m * 2 ^ (d + 1)) % 2 = x % 2 := by
      rw [h2]; omega
    have hTstep : TMinus (x + m * 2 ^ (d + 1)) = TMinus x + (m * 3 ^ (x % 2)) * 2 ^ d := by
      unfold TMinus
      rw [hmod]
      by_cases hx : x % 2 = 0
      · simp only [hx, ite_true, Nat.pow_zero, Nat.mul_one]
        rw [h2]; omega
      · have hx1 : x % 2 = 1 := by omega
        simp only [hx, ite_false]
        rw [hx1, Nat.pow_one]
        have h3 : 3 * (x + m * 2 ^ (d + 1)) - 1 = (3 * x - 1) + 2 * (m * 3 * 2 ^ d) := by
          rw [h2, Nat.mul_add]
          have : 3 * (2 * (m * 2 ^ d)) = 2 * (m * 3 * 2 ^ d) := by ac_rfl
          rw [this]
          omega
        rw [h3]
        omega
    have htail := ihd (m * 3 ^ (x % 2)) (TMinus x)
    have hodd_shift : oddCountMinus (d + 1) x = x % 2 + oddCountMinus d (TMinus x) :=
      oddCountMinus_succ_left d x
    constructor
    · intro j hj
      cases j with
      | zero => exact hmod
      | succ j' =>
        have hp1 :
            parityMinus (j' + 1) (x + m * 2 ^ (d + 1)) =
            parityMinus j' (TMinus (x + m * 2 ^ (d + 1))) := rfl
        have hp2 : parityMinus (j' + 1) x = parityMinus j' (TMinus x) := rfl
        rw [hp1, hp2, hTstep]
        exact htail.1 j' (by omega)
    · rw [iterTMinus, hTstep, htail.2, iterTMinus, hodd_shift, Nat.pow_add]
      have : m * 3 ^ (x % 2) * 3 ^ oddCountMinus d (TMinus x) =
          m * (3 ^ (x % 2) * 3 ^ oddCountMinus d (TMinus x)) := by ac_rfl
      rw [this]

theorem TMinus_mod3_ne_zero_of_odd {x : Nat} (hx : x % 2 = 1) : TMinus x % 3 ≠ 0 := by
  have h2T : 2 * TMinus x + 1 = 3 * x := by
    unfold TMinus
    have hne : x % 2 ≠ 0 := by omega
    simp [hne]
    omega
  omega

theorem TMinus_mod3_ne_zero_of_mod3_ne_zero {x : Nat} (hx : x % 3 ≠ 0) :
    TMinus x % 3 ≠ 0 := by
  by_cases hev : x % 2 = 0
  · have h2T : 2 * TMinus x = x := by
      unfold TMinus; simp [hev]; omega
    omega
  · exact TMinus_mod3_ne_zero_of_odd (by omega)

private theorem iterTMinus_mod3_ne_zero_of_mod3_ne_zero (k x : Nat) (hx : x % 3 ≠ 0) :
    iterTMinus k x % 3 ≠ 0 := by
  induction k generalizing x with
  | zero => simpa [iterTMinus] using hx
  | succ k ih =>
    rw [iterTMinus]
    exact ih (TMinus x) (TMinus_mod3_ne_zero_of_mod3_ne_zero hx)

theorem iterTMinus_mod3_ne_zero_of_oddCountMinus_pos (k x : Nat) (hS : 1 ≤ oddCountMinus k x) :
    iterTMinus k x % 3 ≠ 0 := by
  induction k generalizing x with
  | zero => simp [oddCountMinus] at hS
  | succ k ih =>
    rw [iterTMinus]
    rw [oddCountMinus_succ_left] at hS
    by_cases htail : oddCountMinus k (TMinus x) = 0
    · have hx_odd : x % 2 = 1 := by omega
      exact iterTMinus_mod3_ne_zero_of_mod3_ne_zero k (TMinus x)
        (TMinus_mod3_ne_zero_of_odd hx_odd)
    · exact ih (TMinus x) (by omega)

theorem oddCountMinus_eq_zero_imp_pow2_dvd (k x : Nat) (hS : oddCountMinus k x = 0) :
    2 ^ k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [oddCountMinus_succ_left] at hS
    have hx_even : x % 2 = 0 := by omega
    have htail : oddCountMinus k (TMinus x) = 0 := by omega
    have hTx : TMinus x = x / 2 := by
      unfold TMinus
      simp [hx_even]
    rw [hTx] at htail
    rcases ih (x / 2) htail with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hx_eq : x = 2 * (x / 2) := by omega
    rw [hx_eq, hq, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]

private theorem componentClosedMinus_pow2_mul {S : Nat → Prop} (hS : ComponentClosedMinus S)
    {n : Nat} (j : Nat) (hn : S n) : S (2 ^ j * n) := by
  induction j with
  | zero => simpa using hn
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
    exact hS.2.2.1 (2 ^ j * n) ih

private theorem componentClosedMinus_exists_coprime3 {S : Nat → Prop}
    (hS : ComponentClosedMinus S) (hSne : ∃ n : Nat, S n) :
    ∃ a : Nat, S a ∧ a % 3 ≠ 0 := by
  have h_odd : ∀ n : Nat, S n → ∃ m : Nat, S m ∧ m % 2 = 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hpar : n % 2 = 1
      · exact ⟨n, hn, hpar⟩
      · have hn_pos : 1 ≤ n := hS.1 n hn
        have hn_even : n % 2 = 0 := by omega
        have hlt : n / 2 < n := by omega
        have hTeq : TMinus n = n / 2 := by
          unfold TMinus
          simp [hn_even]
        have hST : S (n / 2) := by
          rw [← hTeq]
          exact hS.2.1 n hn
        exact ih (n / 2) hlt hST
  obtain ⟨n₀, hn₀⟩ := hSne
  obtain ⟨m, hmS, hm_odd⟩ := h_odd n₀ hn₀
  exact ⟨TMinus m, hS.2.1 m hmS, TMinus_mod3_ne_zero_of_odd hm_odd⟩

private theorem oddCountMinus_pow2 (k : Nat) : oddCountMinus (k + 1) (2 ^ k) = 1 := by
  induction k with
  | zero => simp [oddCountMinus, parityMinus, iterTMinus]
  | succ k ih =>
    rw [oddCountMinus_succ_left]
    have hpar : 2 ^ (k + 1) % 2 = 0 := by
      rw [Nat.pow_succ]
      omega
    have hT : TMinus (2 ^ (k + 1)) = 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
      exact TMinus_even_tm (2 ^ k)
    rw [hpar, hT, ih]

theorem componentClosedMinus_pow3_unit_dense {S : Nat → Prop}
    (hS : ComponentClosedMinus S) (hSne : ∃ n : Nat, S n) :
    ∀ K u N : Nat, u % 3 ≠ 0 → ∃ n : Nat, N ≤ n ∧ S n ∧ n % 3 ^ K = u % 3 ^ K := by
  obtain ⟨a, haS, ha3⟩ := componentClosedMinus_exists_coprime3 hS hSne
  have ha_pos : 1 ≤ a := hS.1 a haS
  intro K u N hu
  cases K with
  | zero =>
    refine ⟨2 ^ N * a, ?_, componentClosedMinus_pow2_mul hS N haS, ?_⟩
    · have hN : N < 2 ^ N := lt_pow2_tm N
      have ha_le : 2 ^ N ≤ 2 ^ N * a := Nat.le_mul_of_pos_right _ ha_pos
      omega
    · simp [Nat.pow_zero, Nat.mod_one]
  | succ K' =>
    let K := K' + 1
    let P := 2 * 3 ^ K'
    have hP_ge2 : 2 ≤ P := by
      have : 1 ≤ 3 ^ K' := Nat.pow_pos (by decide)
      dsimp only [P]; omega
    have h3K_gt1 : 1 < 3 ^ K := by
      have : 1 ≤ 3 ^ K' := Nat.pow_pos (by decide)
      change 1 < 3 ^ (K' + 1)
      rw [Nat.pow_succ]
      omega
    have hlte : 3 ^ K ∣ 2 ^ P - 1 :=
      (lte_3_pow2_even_iff K' (3 ^ K') (Nat.pow_pos (by decide))).mpr (Nat.dvd_refl _)
    have h2P_mod : 2 ^ P % 3 ^ K = 1 := by
      rcases hlte with ⟨q, hq⟩
      have hpos : 1 ≤ 2 ^ P := Nat.pow_pos (by decide)
      have h2P : 2 ^ P = 3 ^ K * q + 1 := by omega
      rw [h2P, Nat.mul_add_mod, Nat.mod_eq_of_lt h3K_gt1]
    obtain ⟨j₁, hj₁_lt, hj₁_mod⟩ := two_primitive_root_pow3 K (by omega) a ha3
    obtain ⟨j₂, hj₂_lt, hj₂_mod⟩ := two_primitive_root_pow3 K (by omega) u hu
    have hj₁_ltP : j₁ < P := by simpa [K, P] using hj₁_lt
    have hj₂_ltP : j₂ < P := by simpa [K, P] using hj₂_lt
    let t := N + 1
    let j := t * P + j₂ - j₁
    have hj₁_le_tP : j₁ ≤ t * P := by
      have h1 : P ≤ t * P := Nat.le_mul_of_pos_left P (by omega)
      omega
    have hj_add : j + j₁ = t * P + j₂ := by
      dsimp only [j]; omega
    have hN_le_j : N ≤ j := by
      have h1 : N * P ≤ t * P - P := by
        dsimp only [t]
        rw [Nat.succ_mul]
        omega
      have h2 : N * 2 ≤ N * P := Nat.mul_le_mul_left N hP_ge2
      dsimp only [j]
      omega
    let n := 2 ^ j * a
    refine ⟨n, ?_, componentClosedMinus_pow2_mul hS j haS, ?_⟩
    · have hj_lt_pow : j < 2 ^ j := lt_pow2_tm j
      have hpow_le : 2 ^ j ≤ 2 ^ j * a := Nat.le_mul_of_pos_right _ ha_pos
      dsimp only [n]
      omega
    · have hmod_mul : n % 3 ^ K = ((2 ^ j % 3 ^ K) * (a % 3 ^ K)) % 3 ^ K :=
        Nat.mul_mod (2 ^ j) a (3 ^ K)
      rw [hmod_mul, ← hj₁_mod, ← Nat.mul_mod, ← Nat.pow_add, hj_add, Nat.pow_add,
          Nat.mul_comm t P, Nat.pow_mul]
      rw [Nat.mul_mod, pow_mod_eq_one_tm h3K_gt1 h2P_mod t, Nat.one_mul, Nat.mod_mod, hj₂_mod]

theorem componentClosedMinus_pow2_dense {S : Nat → Prop}
    (hS : ComponentClosedMinus S) (hSne : ∃ n : Nat, S n) :
    ∀ k r N : Nat, ∃ n : Nat, N ≤ n ∧ S n ∧ n % 2 ^ k = r % 2 ^ k := by
  intro k r N
  let r₀ := r % 2 ^ k
  let x₀ := iterTMinus k r₀
  let S' := oddCountMinus k r₀
  by_cases hS0 : S' = 0
  · obtain ⟨a, haS, _⟩ := componentClosedMinus_exists_coprime3 hS hSne
    have ha_pos : 1 ≤ a := hS.1 a haS
    have hdvd : 2 ^ k ∣ r₀ := oddCountMinus_eq_zero_imp_pow2_dvd k r₀ hS0
    have hr₀_lt : r₀ < 2 ^ k := Nat.mod_lt r (Nat.pow_pos (by decide))
    have hr₀_zero : r₀ = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have : 2 ^ k ≤ 2 ^ k * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
    let y := 2 ^ N * a
    have hyS : S y := componentClosedMinus_pow2_mul hS N haS
    let n := 2 ^ k * y
    refine ⟨n, ?_, componentClosedMinus_pow2_mul hS k hyS, ?_⟩
    · have hN : N < 2 ^ N := lt_pow2_tm N
      have hy_ge : N ≤ y := by
        have : 2 ^ N ≤ 2 ^ N * a := Nat.le_mul_of_pos_right _ ha_pos
        dsimp only [y]; omega
      have h2k_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      have hn_ge : y ≤ n := Nat.le_mul_of_pos_left y h2k_pos
      omega
    · have hr_mod : r % 2 ^ k = 0 := hr₀_zero
      rw [hr_mod]
      exact Nat.mul_mod_right (2 ^ k) y
  · have hS_pos : 1 ≤ S' := by omega
    have hx₀3 : x₀ % 3 ≠ 0 := iterTMinus_mod3_ne_zero_of_oddCountMinus_pos k r₀ hS_pos
    let B := x₀ + (N + 1) * 3 ^ S'
    obtain ⟨y, hy_ge, hyS, hy_mod⟩ :=
      componentClosedMinus_pow3_unit_dense hS hSne S' x₀ B hx₀3
    have hx₀_le_y : x₀ ≤ y := by dsimp only [B] at hy_ge; omega
    have hdvd : 3 ^ S' ∣ y - x₀ :=
      dvd_sub_of_mod_eq_tm (Nat.pow_pos (by decide)) hx₀_le_y hy_mod.symm
    let m := (y - x₀) / 3 ^ S'
    have hmul_eq : m * 3 ^ S' = y - x₀ := Nat.div_mul_cancel hdvd
    have hm_ge : N + 1 ≤ m := by
      have hmul_le : 3 ^ S' * (N + 1) ≤ 3 ^ S' * m := by
        rw [Nat.mul_comm (3 ^ S') (N + 1), Nat.mul_comm (3 ^ S') m, hmul_eq]
        dsimp only [B] at hy_ge
        omega
      exact Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos (by decide))
    let n := r₀ + m * 2 ^ k
    have h2k_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
    have hm_le : m ≤ m * 2 ^ k := Nat.le_mul_of_pos_right m h2k_pos
    have hn_ge : N ≤ n := by dsimp only [n]; omega
    have hn_pos : 1 ≤ n := by dsimp only [n]; omega
    have hiter : iterTMinus k n = y := by
      have hid := (iterTMinus_add_mul_pow2 k m r₀).2
      dsimp only [n]
      rw [hid]
      change x₀ + m * 3 ^ S' = y
      rw [hmul_eq]
      omega
    have hnS : S n :=
      (componentClosedMinus_iterTMinus_iff hS k hn_pos).mpr (by rw [hiter]; exact hyS)
    refine ⟨n, hn_ge, hnS, ?_⟩
    dsimp only [n, r₀]
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod]

private theorem mod_eq_of_add_mul_mod_mul_tm {x₀ m m₀ A B : Nat}
    (hA : 0 < A) (hB : 0 < B)
    (heq : (x₀ + m * A) % (B * A) = (x₀ + m₀ * A) % (B * A)) :
    m % B = m₀ % B := by
  have hBA : 0 < B * A := Nat.mul_pos hB hA
  by_cases hle : m ≤ m₀
  · have hleA : m * A ≤ m₀ * A := Nat.mul_le_mul_right A hle
    have hdvd : B * A ∣ (x₀ + m₀ * A) - (x₀ + m * A) :=
      dvd_sub_of_mod_eq_tm hBA (by omega) heq
    have hsub : (x₀ + m₀ * A) - (x₀ + m * A) = (m₀ - m) * A := by
      rw [Nat.mul_sub_right_distrib]
      omega
    rw [hsub] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have hq' : (m₀ - m) * A = (B * q) * A := by
      rw [hq]
      ac_rfl
    have hdiv : m₀ - m = B * q := Nat.eq_of_mul_eq_mul_right hA hq'
    have hm₀_eq : m₀ = m + B * q := by omega
    rw [hm₀_eq, Nat.add_mul_mod_self_left]
  · have hle' : m₀ ≤ m := by omega
    have hleA : m₀ * A ≤ m * A := Nat.mul_le_mul_right A hle'
    have hdvd : B * A ∣ (x₀ + m * A) - (x₀ + m₀ * A) :=
      dvd_sub_of_mod_eq_tm hBA (by omega) heq.symm
    have hsub : (x₀ + m * A) - (x₀ + m₀ * A) = (m - m₀) * A := by
      rw [Nat.mul_sub_right_distrib]
      omega
    rw [hsub] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have hq' : (m - m₀) * A = (B * q) * A := by
      rw [hq]
      ac_rfl
    have hdiv : m - m₀ = B * q := Nat.eq_of_mul_eq_mul_right hA hq'
    have hm_eq : m = m₀ + B * q := by omega
    rw [hm_eq, Nat.add_mul_mod_self_left]

private theorem componentClosedMinus_joint_congruence_normalized
    {S : Nat → Prop} (hS : ComponentClosedMinus S) (hSne : ∃ n : Nat, S n)
    (k' K r' u N : Nat) (hS'_pos : 1 ≤ oddCountMinus k' r') :
    ∃ n : Nat, N ≤ n ∧ S n ∧ n % 2 ^ k' = r' % 2 ^ k' ∧ n % 3 ^ K = u % 3 ^ K := by
  let S' := oddCountMinus k' r'
  let x₀ := iterTMinus k' r'
  have hx₀3 : x₀ % 3 ≠ 0 := iterTMinus_mod3_ne_zero_of_oddCountMinus_pos k' r' hS'_pos
  cases K with
  | zero =>
    let B := x₀ + (N + 1) * 3 ^ S'
    obtain ⟨y, hy_ge, hyS, hy_mod⟩ :=
      componentClosedMinus_pow3_unit_dense hS hSne S' x₀ B hx₀3
    have hx₀_le_y : x₀ ≤ y := by dsimp only [B] at hy_ge; omega
    have hdvd : 3 ^ S' ∣ y - x₀ :=
      dvd_sub_of_mod_eq_tm (Nat.pow_pos (by decide)) hx₀_le_y hy_mod.symm
    let m := (y - x₀) / 3 ^ S'
    have hmul_eq : m * 3 ^ S' = y - x₀ := Nat.div_mul_cancel hdvd
    have hm_ge : N + 1 ≤ m := by
      have hmul_le : 3 ^ S' * (N + 1) ≤ 3 ^ S' * m := by
        rw [Nat.mul_comm (3 ^ S') (N + 1), Nat.mul_comm (3 ^ S') m, hmul_eq]
        dsimp only [B] at hy_ge
        omega
      exact Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos (by decide))
    let n := r' + m * 2 ^ k'
    have h2k_pos : 1 ≤ 2 ^ k' := Nat.pow_pos (by decide)
    have hm_le : m ≤ m * 2 ^ k' := Nat.le_mul_of_pos_right m h2k_pos
    have hn_ge : N ≤ n := by dsimp only [n]; omega
    have hn_pos : 1 ≤ n := by dsimp only [n]; omega
    have hiter : iterTMinus k' n = y := by
      have hid := (iterTMinus_add_mul_pow2 k' m r').2
      dsimp only [n]
      rw [hid]
      change x₀ + m * 3 ^ S' = y
      rw [hmul_eq]
      omega
    have hnS : S n :=
      (componentClosedMinus_iterTMinus_iff hS k' hn_pos).mpr (by rw [hiter]; exact hyS)
    refine ⟨n, hn_ge, hnS, ?_, ?_⟩
    · dsimp only [n]; rw [Nat.add_mul_mod_self_right]
    · simp [Nat.pow_zero, Nat.mod_one]
  | succ K' =>
    let K := K' + 1
    let P := 2 * 3 ^ K'
    have hP_pos : 1 ≤ P := by
      have : 1 ≤ 3 ^ K' := Nat.pow_pos (by decide)
      dsimp only [P]; omega
    have h3K_pos : 0 < 3 ^ K := Nat.pow_pos (by decide)
    have h3K_gt1 : 1 < 3 ^ K := by
      have : 1 ≤ 3 ^ K' := Nat.pow_pos (by decide)
      change 1 < 3 ^ (K' + 1)
      rw [Nat.pow_succ]
      omega
    have hlte : 3 ^ K ∣ 2 ^ P - 1 :=
      (lte_3_pow2_even_iff K' (3 ^ K') (Nat.pow_pos (by decide))).mpr (Nat.dvd_refl _)
    have h2P_mod : 2 ^ P % 3 ^ K = 1 := by
      rcases hlte with ⟨q, hq⟩
      have hpos : 1 ≤ 2 ^ P := Nat.pow_pos (by decide)
      have h2P : 2 ^ P = 3 ^ K * q + 1 := by omega
      rw [h2P, Nat.mul_add_mod, Nat.mod_eq_of_lt h3K_gt1]
    let t := k' + 1
    have hk_le_tP : k' ≤ t * P := by
      have ht_le : t ≤ t * P := Nat.le_mul_of_pos_right t hP_pos
      dsimp only [t] at *
      omega
    let inv2k := 2 ^ (t * P - k')
    have hinv_mod : (inv2k * 2 ^ k') % 3 ^ K = 1 := by
      have hexp : t * P - k' + k' = t * P := Nat.sub_add_cancel hk_le_tP
      dsimp only [inv2k]
      rw [← Nat.pow_add, hexp, Nat.mul_comm t P, Nat.pow_mul]
      exact pow_mod_eq_one_tm h3K_gt1 h2P_mod t
    let d := u % 3 ^ K + 3 ^ K - r' % 3 ^ K
    have hr_lt : r' % 3 ^ K < 3 ^ K := Nat.mod_lt r' h3K_pos
    have hd_add : r' % 3 ^ K + d = u % 3 ^ K + 3 ^ K := by
      dsimp only [d]; omega
    let m₀ := (d * inv2k) % 3 ^ K
    have hm₀_mod : (r' + m₀ * 2 ^ k') % 3 ^ K = u % 3 ^ K := by
      have hstep1 : (m₀ * 2 ^ k') % 3 ^ K = d % 3 ^ K := by
        dsimp only [m₀]
        rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod d (inv2k * 2 ^ k') (3 ^ K),
            hinv_mod, Nat.mul_one, Nat.mod_mod]
      rw [Nat.add_mod, hstep1, Nat.add_mod_mod, hd_add, Nat.add_mod_right, Nat.mod_mod]
    let v := x₀ + m₀ * 3 ^ S'
    have hv3 : v % 3 ≠ 0 := by
      have h3_dvd : 3 ∣ 3 ^ S' := by
        refine ⟨3 ^ (S' - 1), ?_⟩
        cases hS'_eq : S' with
        | zero => omega
        | succ s => simp [Nat.pow_succ, Nat.mul_comm]
      rcases h3_dvd with ⟨q, hq⟩
      have hv_eq : v = x₀ + (m₀ * q) * 3 := by
        dsimp only [v]
        rw [hq]
        ac_rfl
      rw [hv_eq, Nat.add_mul_mod_self_right]
      exact hx₀3
    let B := x₀ + (N + 1) * 3 ^ S'
    obtain ⟨y, hy_ge, hyS, hy_mod⟩ :=
      componentClosedMinus_pow3_unit_dense hS hSne (K + S') v B hv3
    have h3S_dvd_3KS : 3 ^ S' ∣ 3 ^ (K + S') := by
      refine ⟨3 ^ K, ?_⟩
      rw [Nat.pow_add, Nat.mul_comm]
    have hy_mod_S : y % 3 ^ S' = v % 3 ^ S' := by
      have h1 := Nat.mod_mod_of_dvd y h3S_dvd_3KS
      have h2 := Nat.mod_mod_of_dvd v h3S_dvd_3KS
      rw [← h1, ← h2, hy_mod]
    have hv_mod_S : v % 3 ^ S' = x₀ % 3 ^ S' := by
      dsimp only [v]
      exact Nat.add_mul_mod_self_right x₀ m₀ (3 ^ S')
    have hx₀_le_y : x₀ ≤ y := by dsimp only [B] at hy_ge; omega
    have hdvd_y : 3 ^ S' ∣ y - x₀ :=
      dvd_sub_of_mod_eq_tm (Nat.pow_pos (by decide)) hx₀_le_y (by rw [hy_mod_S, hv_mod_S])
    let m := (y - x₀) / 3 ^ S'
    have hmul_eq : m * 3 ^ S' = y - x₀ := Nat.div_mul_cancel hdvd_y
    have hy_eq : y = x₀ + m * 3 ^ S' := by omega
    have hm_ge : N + 1 ≤ m := by
      have hmul_le : 3 ^ S' * (N + 1) ≤ 3 ^ S' * m := by
        rw [Nat.mul_comm (3 ^ S') (N + 1), Nat.mul_comm (3 ^ S') m, hmul_eq]
        dsimp only [B] at hy_ge
        omega
      exact Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos (by decide))
    have hm_mod : m % 3 ^ K = m₀ % 3 ^ K := by
      rw [hy_eq, Nat.pow_add] at hy_mod
      exact mod_eq_of_add_mul_mod_mul_tm (Nat.pow_pos (by decide)) h3K_pos hy_mod
    let n := r' + m * 2 ^ k'
    have h2k_pos : 1 ≤ 2 ^ k' := Nat.pow_pos (by decide)
    have hm_le : m ≤ m * 2 ^ k' := Nat.le_mul_of_pos_right m h2k_pos
    have hn_ge : N ≤ n := by dsimp only [n]; omega
    have hn_pos : 1 ≤ n := by dsimp only [n]; omega
    have hiter : iterTMinus k' n = y := by
      have hid := (iterTMinus_add_mul_pow2 k' m r').2
      dsimp only [n]
      rw [hid]
      exact hy_eq.symm
    have hnS : S n :=
      (componentClosedMinus_iterTMinus_iff hS k' hn_pos).mpr (by rw [hiter]; exact hyS)
    refine ⟨n, hn_ge, hnS, ?_, ?_⟩
    · dsimp only [n]; rw [Nat.add_mul_mod_self_right]
    · dsimp only [n]
      rw [Nat.add_mod, Nat.mul_mod m (2 ^ k') (3 ^ K), hm_mod,
          ← Nat.mul_mod m₀ (2 ^ k') (3 ^ K), ← Nat.add_mod, hm₀_mod]

theorem componentClosedMinus_joint_congruence_dense {S : Nat → Prop}
    (hS : ComponentClosedMinus S) (hSne : ∃ n : Nat, S n) :
    ∀ k K r u N : Nat,
      ∃ n : Nat, N ≤ n ∧ S n ∧ n % 2 ^ k = r % 2 ^ k ∧ n % 3 ^ K = u % 3 ^ K := by
  intro k K r u N
  let r₀ := r % 2 ^ k
  by_cases hS0 : oddCountMinus k r₀ = 0
  · have hdvd : 2 ^ k ∣ r₀ := oddCountMinus_eq_zero_imp_pow2_dvd k r₀ hS0
    have hr₀_lt : r₀ < 2 ^ k := Nat.mod_lt r (Nat.pow_pos (by decide))
    have hr₀_zero : r₀ = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have : 2 ^ k ≤ 2 ^ k * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
    have hodd_pow : 1 ≤ oddCountMinus (k + 1) (2 ^ k) := by
      rw [oddCountMinus_pow2]
      exact Nat.le_refl 1
    obtain ⟨n, hn_ge, hnS, hn2, hn3⟩ :=
      componentClosedMinus_joint_congruence_normalized hS hSne (k + 1) K (2 ^ k) u N hodd_pow
    refine ⟨n, hn_ge, hnS, ?_, hn3⟩
    have hdvd2 : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, Nat.pow_succ 2 k⟩
    have hn_mod_k : n % 2 ^ k = (2 ^ k) % 2 ^ k := by
      have h1 := Nat.mod_mod_of_dvd n hdvd2
      have h2 := Nat.mod_mod_of_dvd (2 ^ k) hdvd2
      rw [← h1, ← h2, hn2]
    rw [hn_mod_k, Nat.mod_self]
    exact hr₀_zero.symm
  · have hS'_pos : 1 ≤ oddCountMinus k r₀ := by omega
    obtain ⟨n, hn_ge, hnS, hn2, hn3⟩ :=
      componentClosedMinus_joint_congruence_normalized hS hSne k K r₀ u N hS'_pos
    refine ⟨n, hn_ge, hnS, ?_, hn3⟩
    dsimp only [r₀] at hn2
    rw [hn2, Nat.mod_mod]

theorem componentClosedMinus_mod_pow2_mul_pow3_dense {S : Nat → Prop}
    (hS : ComponentClosedMinus S) (hSne : ∃ n : Nat, S n) :
    ∀ k K target N : Nat,
      ∃ n : Nat, N ≤ n ∧ S n ∧ n % (2 ^ k * 3 ^ K) = target % (2 ^ k * 3 ^ K) := by
  intro k K target N
  obtain ⟨n, hn_ge, hnS, hn2, hn3⟩ :=
    componentClosedMinus_joint_congruence_dense hS hSne k K target target (max N target)
  have hN_le : N ≤ n := Nat.le_trans (Nat.le_max_left N target) hn_ge
  have ht_le : target ≤ n := Nat.le_trans (Nat.le_max_right N target) hn_ge
  have hdvd2 : 2 ^ k ∣ n - target :=
    dvd_sub_of_mod_eq_tm (Nat.pow_pos (by decide)) ht_le hn2.symm
  have hdvd3 : 3 ^ K ∣ n - target :=
    dvd_sub_of_mod_eq_tm (Nat.pow_pos (by decide)) ht_le hn3.symm
  have hdvd_prod : 2 ^ k * 3 ^ K ∣ n - target :=
    pow2_mul_pow3_dvd_of_dvd_and_dvd_tm k K (n - target) hdvd2 hdvd3
  rcases hdvd_prod with ⟨q, hq⟩
  have hn_eq : n = target + q * (2 ^ k * 3 ^ K) := by
    rw [Nat.mul_comm] at hq
    omega
  refine ⟨n, hN_le, hnS, ?_⟩
  rw [hn_eq, Nat.add_mul_mod_self_right]

/-! ## Section 3: A3–A5 Analogues for `Comp5Minus` (`c = 5`) -/

private theorem not_comp5Minus_lt_five {m : Nat} (hm : m < 5) : ¬ Comp5Minus m := by
  rintro ⟨hm_pos, t, ht⟩
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  have h3_one : iterTMinus 3 m = 1 := by
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have h_le2 : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t := by omega
  rcases h_le2 with rfl | rfl | rfl | ht3
  · rcases hcases with rfl | rfl | rfl | rfl <;> simp [iterTMinus] at ht
  · rcases hcases with rfl | rfl | rfl | rfl <;> simp [iterTMinus, TMinus] at ht
  · rcases hcases with rfl | rfl | rfl | rfl <;> simp [iterTMinus, TMinus] at ht
  · have ht_eq : t = 3 + (t - 3) := by omega
    rw [ht_eq, iterTMinus_add_tm, h3_one, iterTMinus_one_tm] at ht
    omega

private theorem comp5Minus_five_neverBelow (t : Nat) : 5 ≤ iterTMinus t 5 := by
  have hcyc_mul : ∀ q : Nat, iterTMinus (q * 3) 5 = 5 := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      have hq : (q + 1) * 3 = q * 3 + 3 := by rw [Nat.add_mul, Nat.one_mul]
      rw [hq, iterTMinus_add_tm, ih, TMinus_cycle_5]
  have ht_eq : t = (t / 3) * 3 + t % 3 := by omega
  rw [ht_eq, iterTMinus_add_tm, hcyc_mul (t / 3)]
  have hrem : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hrem with h0 | h1 | h2
  · rw [h0]; decide
  · rw [h1]; decide
  · rw [h2]; decide

/-- **A3 analogue for `Comp5Minus`**: `c = 5` is the minimum element of `Comp5Minus`
    and satisfies `NeverBelow` (`5 ≤ iterTMinus t 5`), `5 % 2 = 1`, `5 % 4 = 1`, `5 % 3 ≠ 1`,
    and predecessor lower bound `5 ≤ (2 * y + 1) / 3` for every `y ∈ Comp5Minus` with `y % 3 = 1`. -/
theorem comp5Minus_min_constraints :
    Comp5Minus 5 ∧
    (∀ m : Nat, m < 5 → ¬ Comp5Minus m) ∧
    (∀ t : Nat, 5 ≤ iterTMinus t 5) ∧
    5 % 2 = 1 ∧
    5 % 4 = 1 ∧
    5 % 3 ≠ 1 ∧
    ∀ y : Nat, Comp5Minus y → y % 3 = 1 → 5 ≤ (2 * y + 1) / 3 := by
  refine ⟨⟨by decide, 0, rfl⟩, fun m hm => not_comp5Minus_lt_five hm,
    comp5Minus_five_neverBelow, by decide, by decide, by decide, ?_⟩
  intro y hy hy_mod
  have hpred : Comp5Minus ((2 * y + 1) / 3) :=
    componentClosedMinus_comp5Minus.2.2.2 y hy hy_mod
  apply Classical.byContradiction
  intro hlt
  exact not_comp5Minus_lt_five (by omega) hpred

/-- Surviving residues modulo `2^k` for `TMinus`: `{r < 2^k | 5 * (k - 1) ≤ 8 * oddCountMinus k r}`. -/
def survivingResiduesMinus (k : Nat) : List Nat :=
  (List.range (2 ^ k)).filter (fun r => decide (5 * (k - 1) ≤ 8 * oddCountMinus k r))

/-- **A4 analogue for `Comp5Minus`**: `5 % 2^k ∈ survivingResiduesMinus k` for all `k : Nat`. -/
theorem comp5Minus_residue_localized (k : Nat) :
    5 % 2 ^ k ∈ survivingResiduesMinus k := by
  have hid := tminus_trajectory_identity k (by decide : 1 ≤ 5)
  have h5_le : 5 ≤ iterTMinus k 5 := comp5Minus_five_neverBelow k
  have hmul_le : 2 ^ k * 5 ≤ 2 ^ k * iterTMinus k 5 := Nat.mul_le_mul_left (2 ^ k) h5_le
  have h3_le : 2 ^ k * 5 ≤ 3 ^ oddCountMinus k 5 * 5 := by omega
  have hpow_le : 2 ^ k ≤ 3 ^ oddCountMinus k 5 := le_of_mul_le_mul_right_tm h3_le (by decide)
  have hcount : 5 * (k - 1) ≤ 8 * oddCountMinus k 5 := by
    by_cases hk1 : k ≤ 1
    · have hk0 : k - 1 = 0 := by omega
      rw [hk0]
      omega
    · have hk_sub_pos : 1 ≤ k - 1 := by omega
      have h2k_le : 2 ^ (k - 1) ≤ 3 ^ oddCountMinus k 5 :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : k - 1 ≤ k)) hpow_le
      have h8pow : 2 ^ (8 * (k - 1)) ≤ 3 ^ (8 * oddCountMinus k 5) := by
        have hpow := Nat.pow_le_pow_left h2k_le 8
        rwa [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (k - 1) 8,
          Nat.mul_comm (oddCountMinus k 5) 8] at hpow
      apply Classical.byContradiction
      intro hlt_not
      have hlt : 8 * oddCountMinus k 5 < 5 * (k - 1) := by omega
      have h3lt : 3 ^ (8 * oddCountMinus k 5) < 3 ^ (5 * (k - 1)) :=
        pow_lt_pow_right_tm (by decide : 1 < 3) hlt
      have h35 : 3 ^ (5 * (k - 1)) = 243 ^ (k - 1) := by rw [Nat.pow_mul]
      have h28 : 2 ^ (8 * (k - 1)) = 256 ^ (k - 1) := by rw [Nat.pow_mul]
      have h243_256 : 243 ^ (k - 1) < 256 ^ (k - 1) :=
        pow_lt_pow_left_tm (by decide : 243 < 256) hk_sub_pos
      omega
  have h5_decomp : 5 = 5 % 2 ^ k + (5 / 2 ^ k) * 2 ^ k := by
    have hdiv := Nat.div_add_mod 5 (2 ^ k)
    rw [Nat.mul_comm] at hdiv
    omega
  have hpar : ∀ j, j < k → parityMinus j 5 = parityMinus j (5 % 2 ^ k) := by
    intro j hj
    have hadd := (iterTMinus_add_mul_pow2 k (5 / 2 ^ k) (5 % 2 ^ k)).1 j hj
    rwa [← h5_decomp] at hadd
  have hodd_eq : oddCountMinus k 5 = oddCountMinus k (5 % 2 ^ k) :=
    (oddCountMinus_and_correction_eq_of_parity_eq k 5 (5 % 2 ^ k) hpar).1
  have hmod_lt : 5 % 2 ^ k < 2 ^ k := Nat.mod_lt 5 (Nat.pow_pos (by decide))
  unfold survivingResiduesMinus
  rw [List.mem_filter, List.mem_range]
  refine ⟨hmod_lt, ?_⟩
  rw [← hodd_eq]
  exact decide_eq_true hcount

/-! ## Section 4: `bitPackMinus` / `unbitPackMinus` Bijection & A5 Decay for `TMinus` -/

/-- Pure-`Nat` Hensel solver finding unique `x < 2^M` with `(3 * x + 1) % 2^M = m % 2^M`. -/
def solve3xAdd1EqMod (M m : Nat) : Nat :=
  match M with
  | 0 => 0
  | M + 1 =>
    let x0 := solve3xAdd1EqMod M m
    if (3 * x0 + 1) % 2 ^ (M + 1) = m % 2 ^ (M + 1) then x0 else x0 + 2 ^ M

/-- `L`-bit window packing of `TMinus` parity bits starting at step `t` from `n`. -/
def bitPackMinus (L t n : Nat) : Nat :=
  match L with
  | 0 => 0
  | L + 1 => parityMinus t n + 2 * bitPackMinus L (t + 1) n

/-- Explicit constructive inverse of `bitPackMinus L 0` on `{0 .. 2^L - 1}`. -/
def unbitPackMinus (L w : Nat) : Nat :=
  match L with
  | 0 => 0
  | L + 1 =>
    let m := unbitPackMinus L (w / 2)
    if w % 2 = 0 then 2 * m else 2 * solve3xAdd1EqMod L m + 1

theorem bitPackMinus_lt_pow2 (L t n : Nat) : bitPackMinus L t n < 2 ^ L := by
  induction L generalizing t with
  | zero => simp [bitPackMinus]
  | succ L ih =>
    simp only [bitPackMinus]
    have hp : parityMinus t n ≤ 1 := by unfold parityMinus; omega
    have hih := ih (t + 1)
    rw [Nat.pow_succ]
    omega

theorem hammingWeight_bitPackMinus_eq_oddCountMinus (L t n : Nat) :
    hammingWeight (bitPackMinus L t n) = oddCountMinus L (iterTMinus t n) := by
  induction L generalizing t with
  | zero => simp [bitPackMinus, hammingWeight_zero, oddCountMinus]
  | succ L ih =>
    simp only [bitPackMinus]
    have hadd := oddCountMinus_add_tm 1 L (iterTMinus t n)
    have h1L : 1 + L = L + 1 := Nat.add_comm 1 L
    rw [h1L, ← iterTMinus_add_tm t 1 n] at hadd
    have hoc1 : oddCountMinus 1 (iterTMinus t n) = parityMinus t n := by
      simp [oddCountMinus, parityMinus, iterTMinus]
    rw [hoc1] at hadd
    rw [hadd]
    have hih := ih (t + 1)
    by_cases hp0 : parityMinus t n = 0
    · rw [hp0, Nat.zero_add, hammingWeight_two_mul, hih, Nat.zero_add]
    · have hp1 : parityMinus t n = 1 := by unfold parityMinus at hp0 ⊢; omega
      rw [hp1, Nat.add_comm 1 (2 * bitPackMinus L (t + 1) n),
        hammingWeight_two_mul_add_one, hih, Nat.add_comm]

private theorem bitPackMinus_shift (L t n : Nat) :
    bitPackMinus L (t + 1) n = bitPackMinus L t (TMinus n) := by
  induction L generalizing t n with
  | zero => simp [bitPackMinus]
  | succ L ih =>
    simp only [bitPackMinus]
    have hp : parityMinus (t + 1) n = parityMinus t (TMinus n) := by
      unfold parityMinus
      have heq : iterTMinus (t + 1) n = iterTMinus t (TMinus n) := by
        rw [Nat.add_comm t 1, iterTMinus_add_tm 1 t n]
        rfl
      rw [heq]
    rw [hp, ih (t + 1) n]

private theorem bitPackMinus_zero_periodic (L n m : Nat) :
    bitPackMinus L 0 (n + m * 2 ^ L) = bitPackMinus L 0 n := by
  induction L generalizing n m with
  | zero => simp [bitPackMinus]
  | succ L ih =>
    simp only [bitPackMinus]
    have h2L : 2 ^ (L + 1) = 2 ^ L * 2 := by rw [Nat.pow_succ]
    have hp : parityMinus 0 (n + m * 2 ^ (L + 1)) = parityMinus 0 n := by
      unfold parityMinus
      simp only [iterTMinus]
      rw [h2L]
      have hmul : m * (2 ^ L * 2) = (m * 2 ^ L) * 2 := by ac_rfl
      omega
    have hstep :
        TMinus (n + m * 2 ^ (L + 1)) = TMinus n + (m * 3 ^ oddCountMinus 1 n) * 2 ^ L := by
      have hid := (iterTMinus_add_mul_pow2 1 (m * 2 ^ L) n).2
      have heq1 : ∀ x : Nat, iterTMinus 1 x = TMinus x := fun x => rfl
      have h2eq : (m * 2 ^ L) * 2 ^ 1 = m * 2 ^ (L + 1) := by
        rw [Nat.pow_one, Nat.pow_succ]; ac_rfl
      rw [heq1, heq1, h2eq] at hid
      have hR : m * 2 ^ L * 3 ^ oddCountMinus 1 n = m * 3 ^ oddCountMinus 1 n * 2 ^ L := by ac_rfl
      rwa [hR] at hid
    rw [hp, bitPackMinus_shift L 0 (n + m * 2 ^ (L + 1)), bitPackMinus_shift L 0 n, hstep, ih]

private theorem bitPackMinus_zero_mod_pow2 (L a b : Nat) (hmod : a % 2 ^ L = b % 2 ^ L) :
    bitPackMinus L 0 a = bitPackMinus L 0 b := by
  have ha : a = a % 2 ^ L + (a / 2 ^ L) * 2 ^ L := by
    have h := Nat.div_add_mod a (2 ^ L); rw [Nat.mul_comm] at h; omega
  have hb : b = b % 2 ^ L + (b / 2 ^ L) * 2 ^ L := by
    have h := Nat.div_add_mod b (2 ^ L); rw [Nat.mul_comm] at h; omega
  have ha_bp : bitPackMinus L 0 a = bitPackMinus L 0 (a % 2 ^ L) := by
    have h := bitPackMinus_zero_periodic L (a % 2 ^ L) (a / 2 ^ L)
    rwa [← ha] at h
  have hb_bp : bitPackMinus L 0 b = bitPackMinus L 0 (b % 2 ^ L) := by
    have h := bitPackMinus_zero_periodic L (b % 2 ^ L) (b / 2 ^ L)
    rwa [← hb] at h
  rw [ha_bp, hb_bp, hmod]

private theorem mod_two_mul_pow2_split_tm (r q P : Nat) (hr : r < P) :
    (r + q * P) % (2 * P) = r + (q % 2) * P := by
  have hq : q = 2 * (q / 2) + q % 2 := by omega
  have hsplit : r + q * P = (r + (q % 2) * P) + (q / 2) * (2 * P) := by
    calc r + q * P
        = r + (2 * (q / 2) + q % 2) * P := congrArg (fun t => r + t * P) hq
      _ = r + ((q / 2) * (2 * P) + (q % 2) * P) := by rw [Nat.add_mul]; ac_rfl
      _ = (r + (q % 2) * P) + (q / 2) * (2 * P) := by omega
  have hlt : r + (q % 2) * P < 2 * P := by
    rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private theorem solve3xAdd1EqMod_spec (M m : Nat) :
    solve3xAdd1EqMod M m < 2 ^ M ∧ (3 * solve3xAdd1EqMod M m + 1) % 2 ^ M = m % 2 ^ M := by
  induction M with
  | zero => simp [solve3xAdd1EqMod, Nat.mod_one]
  | succ M ih =>
    rcases ih with ⟨hlt, hmod⟩
    let x0 := solve3xAdd1EqMod M m
    have hx0_lt : x0 < 2 ^ M := hlt
    have hx0_mod : (3 * x0 + 1) % 2 ^ M = m % 2 ^ M := hmod
    simp only [solve3xAdd1EqMod]
    change (if (3 * x0 + 1) % 2 ^ (M + 1) = m % 2 ^ (M + 1) then x0 else x0 + 2 ^ M) < 2 ^ (M + 1) ∧
      (3 * (if (3 * x0 + 1) % 2 ^ (M + 1) = m % 2 ^ (M + 1) then x0 else x0 + 2 ^ M) + 1) %
        2 ^ (M + 1) = m % 2 ^ (M + 1)
    by_cases heq : (3 * x0 + 1) % 2 ^ (M + 1) = m % 2 ^ (M + 1)
    · rw [if_pos heq]
      refine ⟨by rw [Nat.pow_succ]; omega, heq⟩
    · rw [if_neg heq]
      refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
      have hpow_pos : 0 < 2 ^ M := Nat.pow_pos (by decide)
      have h2M1 : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [Nat.pow_succ, Nat.mul_comm]
      let a := 3 * x0 + 1
      have ha_eq : a = a % 2 ^ M + (a / 2 ^ M) * 2 ^ M := by
        have h := Nat.div_add_mod a (2 ^ M); rw [Nat.mul_comm] at h; omega
      have hm_eq : m = m % 2 ^ M + (m / 2 ^ M) * 2 ^ M := by
        have h := Nat.div_add_mod m (2 ^ M); rw [Nat.mul_comm] at h; omega
      have ha_mod : a % (2 * 2 ^ M) = a % 2 ^ M + ((a / 2 ^ M) % 2) * 2 ^ M := by
        have h := mod_two_mul_pow2_split_tm (a % 2 ^ M) (a / 2 ^ M) (2 ^ M) (Nat.mod_lt a hpow_pos)
        rwa [← ha_eq] at h
      have hm_mod : m % (2 * 2 ^ M) = m % 2 ^ M + ((m / 2 ^ M) % 2) * 2 ^ M := by
        have h := mod_two_mul_pow2_split_tm (m % 2 ^ M) (m / 2 ^ M) (2 ^ M) (Nat.mod_lt m hpow_pos)
        rwa [← hm_eq] at h
      have hbit_ne : (a / 2 ^ M) % 2 ≠ (m / 2 ^ M) % 2 := by
        intro hbit_eq
        apply heq
        rw [h2M1, ha_mod, hm_mod, hx0_mod, hbit_eq]
      have ha3_eq : 3 * (x0 + 2 ^ M) + 1 = a % 2 ^ M + (a / 2 ^ M + 3) * 2 ^ M := by
        dsimp [a]
        calc 3 * (x0 + 2 ^ M) + 1
            = (3 * x0 + 1) + 3 * 2 ^ M := by omega
          _ = ((3 * x0 + 1) % 2 ^ M + ((3 * x0 + 1) / 2 ^ M) * 2 ^ M) + 3 * 2 ^ M := by
              rw [← ha_eq]
          _ = (3 * x0 + 1) % 2 ^ M + ((3 * x0 + 1) / 2 ^ M + 3) * 2 ^ M := by
              rw [Nat.add_mul]; omega
      have ha3_mod : (3 * (x0 + 2 ^ M) + 1) % (2 * 2 ^ M) =
          a % 2 ^ M + ((a / 2 ^ M + 3) % 2) * 2 ^ M := by
        rw [ha3_eq]
        exact mod_two_mul_pow2_split_tm (a % 2 ^ M) (a / 2 ^ M + 3) (2 ^ M) (Nat.mod_lt a hpow_pos)
      have hbit_flip : (a / 2 ^ M + 3) % 2 = (m / 2 ^ M) % 2 := by omega
      rw [h2M1, ha3_mod, hm_mod, hx0_mod, hbit_flip]

private theorem unbitPackMinus_spec (L w : Nat) (hw : w < 2 ^ L) :
    unbitPackMinus L w < 2 ^ L ∧ bitPackMinus L 0 (unbitPackMinus L w) = w := by
  induction L generalizing w with
  | zero =>
    have hw0 : w = 0 := by simp at hw; omega
    subst hw0
    simp [unbitPackMinus, bitPackMinus]
  | succ L ih =>
    have hdiv_lt : w / 2 < 2 ^ L := by
      rw [Nat.pow_succ] at hw
      omega
    obtain ⟨hm_lt, hm_bp⟩ := ih (w / 2) hdiv_lt
    let m := unbitPackMinus L (w / 2)
    simp only [unbitPackMinus]
    change (if w % 2 = 0 then 2 * m else 2 * solve3xAdd1EqMod L m + 1) < 2 ^ (L + 1) ∧
      bitPackMinus (L + 1) 0 (if w % 2 = 0 then 2 * m else 2 * solve3xAdd1EqMod L m + 1) = w
    by_cases hmod : w % 2 = 0
    · rw [if_pos hmod]
      have hlt : 2 * m < 2 ^ (L + 1) := by rw [Nat.pow_succ]; omega
      refine ⟨hlt, ?_⟩
      simp only [bitPackMinus]
      have hp0 : parityMinus 0 (2 * m) = 0 := by
        unfold parityMinus; simp [iterTMinus]
      have hT : TMinus (2 * m) = m := TMinus_even_tm m
      rw [hp0, bitPackMinus_shift L 0 (2 * m), hT, hm_bp]
      omega
    · rw [if_neg hmod]
      have hsol := solve3xAdd1EqMod_spec L m
      have hlt : 2 * solve3xAdd1EqMod L m + 1 < 2 ^ (L + 1) := by
        rw [Nat.pow_succ]; omega
      refine ⟨hlt, ?_⟩
      simp only [bitPackMinus]
      have hp1 : parityMinus 0 (2 * solve3xAdd1EqMod L m + 1) = 1 := by
        unfold parityMinus; simp [iterTMinus]; omega
      have hT : TMinus (2 * solve3xAdd1EqMod L m + 1) = 3 * solve3xAdd1EqMod L m + 1 :=
        TMinus_odd_tm (solve3xAdd1EqMod L m)
      rw [hp1, bitPackMinus_shift L 0 (2 * solve3xAdd1EqMod L m + 1), hT]
      rw [bitPackMinus_zero_mod_pow2 L (3 * solve3xAdd1EqMod L m + 1) m hsol.2, hm_bp]
      omega

private theorem bitPackMinus_eq_imp_parity_eq_two :
    ∀ L t₁ n₁ t₂ n₂ : Nat,
      bitPackMinus L t₁ n₁ = bitPackMinus L t₂ n₂ →
      ∀ j : Nat, j < L → parityMinus (t₁ + j) n₁ = parityMinus (t₂ + j) n₂ := by
  intro L
  induction L with
  | zero => intro _ _ _ _ _ j hj; omega
  | succ L ih =>
    intro t₁ n₁ t₂ n₂ hpack j hj
    simp only [bitPackMinus] at hpack
    have hp1 : parityMinus t₁ n₁ < 2 := by unfold parityMinus; omega
    have hp2 : parityMinus t₂ n₂ < 2 := by unfold parityMinus; omega
    have hp_eq : parityMinus t₁ n₁ = parityMinus t₂ n₂ := by omega
    have htail_eq : bitPackMinus L (t₁ + 1) n₁ = bitPackMinus L (t₂ + 1) n₂ := by omega
    cases j with
    | zero => simpa using hp_eq
    | succ j' =>
      have hj' : j' < L := by omega
      have h1 : t₁ + (j' + 1) = (t₁ + 1) + j' := by omega
      have h2 : t₂ + (j' + 1) = (t₂ + 1) + j' := by omega
      rw [h1, h2]
      exact ih (t₁ + 1) n₁ (t₂ + 1) n₂ htail_eq j' hj'

private theorem iterTMinus_eq_of_parity_window {n₁ n₂ t₁ t₂ L : Nat}
    (hlt1 : iterTMinus t₁ n₁ < 2 ^ L) (hlt2 : iterTMinus t₂ n₂ < 2 ^ L)
    (hpar : ∀ j : Nat, j < L → parityMinus (t₁ + j) n₁ = parityMinus (t₂ + j) n₂) :
    iterTMinus t₂ n₂ = iterTMinus t₁ n₁ := by
  let x := iterTMinus t₁ n₁
  let y := iterTMinus t₂ n₂
  have hpar_xy : ∀ j : Nat, j < L → parityMinus j x = parityMinus j y := by
    intro j hj
    dsimp only [x, y]
    unfold parityMinus
    rw [← iterTMinus_add_tm t₁ j n₁, ← iterTMinus_add_tm t₂ j n₂]
    exact hpar j hj
  obtain ⟨hS, hC⟩ := oddCountMinus_and_correction_eq_of_parity_eq L x y hpar_xy
  have hid1 := tminus_trajectory_identity_all L x
  have hid2 := tminus_trajectory_identity_all L y
  rw [hS, hC] at hid1
  have h2L_pos : 0 < 2 ^ L := Nat.pow_pos (by decide)
  rcases Nat.lt_or_ge x y with hxy | hyx
  · have h2le : 2 ^ L * iterTMinus L x ≤ 2 ^ L * iterTMinus L y := by
      have hmul : 3 ^ oddCountMinus L y * x ≤ 3 ^ oddCountMinus L y * y :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hxy)
      omega
    have hL_le : iterTMinus L x ≤ iterTMinus L y := Nat.le_of_mul_le_mul_left h2le h2L_pos
    have hdiff_eq : 2 ^ L * (iterTMinus L y - iterTMinus L x) = 3 ^ oddCountMinus L y * (y - x) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      omega
    have hdvd : 2 ^ L ∣ y - x :=
      euclid_pow2_dvd_tm L (oddCountMinus L y) (y - x) ⟨iterTMinus L y - iterTMinus L x, hdiff_eq.symm⟩
    have hsub_zero : y - x = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have h1 : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right (2 ^ L) (by omega)
        omega
    dsimp only [x, y] at hxy hsub_zero
    omega
  · have h2le : 2 ^ L * iterTMinus L y ≤ 2 ^ L * iterTMinus L x := by
      have hmul : 3 ^ oddCountMinus L y * y ≤ 3 ^ oddCountMinus L y * x :=
        Nat.mul_le_mul_left _ hyx
      omega
    have hL_le : iterTMinus L y ≤ iterTMinus L x := Nat.le_of_mul_le_mul_left h2le h2L_pos
    have hdiff_eq : 2 ^ L * (iterTMinus L x - iterTMinus L y) = 3 ^ oddCountMinus L y * (x - y) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      omega
    have hdvd : 2 ^ L ∣ x - y :=
      euclid_pow2_dvd_tm L (oddCountMinus L y) (x - y) ⟨iterTMinus L x - iterTMinus L y, hdiff_eq.symm⟩
    have hsub_zero : x - y = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have h1 : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right (2 ^ L) (by omega)
        omega
    dsimp only [x, y] at hyx hsub_zero
    omega

private theorem bitPackMinus_zero_inj (L n₁ n₂ : Nat)
    (hn1 : n₁ < 2 ^ L) (hn2 : n₂ < 2 ^ L)
    (heq : bitPackMinus L 0 n₁ = bitPackMinus L 0 n₂) :
    n₁ = n₂ := by
  have h1 : iterTMinus 0 n₁ < 2 ^ L := by simpa [iterTMinus] using hn1
  have h2 : iterTMinus 0 n₂ < 2 ^ L := by simpa [iterTMinus] using hn2
  have hpar : ∀ j : Nat, j < L → parityMinus (0 + j) n₁ = parityMinus (0 + j) n₂ :=
    bitPackMinus_eq_imp_parity_eq_two L 0 n₁ 0 n₂ heq
  have hres := iterTMinus_eq_of_parity_window h1 h2 hpar
  simpa [iterTMinus] using hres.symm

private theorem bitPackMinus_zero_zero (L : Nat) : bitPackMinus L 0 0 = 0 := by
  induction L with
  | zero => simp [bitPackMinus]
  | succ L ih =>
    simp only [bitPackMinus]
    have hp : parityMinus 0 0 = 0 := by decide
    have hT : TMinus 0 = 0 := by decide
    rw [hp, bitPackMinus_shift L 0 0, hT, ih]

/-- **2-Adic Local Surjectivity & Bijection for `TMinus`**:
    `bitPackMinus L 0` and `unbitPackMinus L` give an explicit bijection on `{0 .. 2^L - 1}`. -/
theorem bitPackMinus_zero_bijection_lt_pow2 (L : Nat) :
    (∀ n m : Nat, bitPackMinus L 0 (n + m * 2 ^ L) = bitPackMinus L 0 n) ∧
    (∀ w : Nat, w < 2 ^ L → unbitPackMinus L w < 2 ^ L ∧ bitPackMinus L 0 (unbitPackMinus L w) = w) ∧
    (∀ n : Nat, n < 2 ^ L → unbitPackMinus L (bitPackMinus L 0 n) = n) ∧
    (∀ n₁ n₂ : Nat, n₁ < 2 ^ L → n₂ < 2 ^ L →
      bitPackMinus L 0 n₁ = bitPackMinus L 0 n₂ → n₁ = n₂) ∧
    (∀ s w : Nat, 1 ≤ s → w ∈ HeavyWords L s →
      ∃ n : Nat, 1 ≤ n ∧ n < 2 ^ L ∧ bitPackMinus L 0 n = w) := by
  refine ⟨bitPackMinus_zero_periodic L, unbitPackMinus_spec L, ?_, bitPackMinus_zero_inj L, ?_⟩
  · intro n hn
    have hbp_lt : bitPackMinus L 0 n < 2 ^ L := bitPackMinus_lt_pow2 L 0 n
    have hsp := unbitPackMinus_spec L (bitPackMinus L 0 n) hbp_lt
    exact bitPackMinus_zero_inj L (unbitPackMinus L (bitPackMinus L 0 n)) n hsp.1 hn hsp.2
  · intro s w hs hw
    unfold HeavyWords at hw
    rw [List.mem_filter, List.mem_range] at hw
    have hw_lt : w < 2 ^ L := hw.1
    have hw_wt : s ≤ hammingWeight w := by simpa using hw.2
    have hsp := unbitPackMinus_spec L w hw_lt
    have hw_ne0 : w ≠ 0 := by
      intro hw0
      subst hw0
      simp [hammingWeight_zero] at hw_wt
      omega
    have hn_ne0 : unbitPackMinus L w ≠ 0 := by
      intro hn0
      have hbp := hsp.2
      rw [hn0, bitPackMinus_zero_zero] at hbp
      exact hw_ne0 hbp.symm
    exact ⟨unbitPackMinus L w, by omega, hsp.1, hsp.2⟩

private theorem le_mul_eight_iff_ceil5Div8_le_tm (k s : Nat) :
    5 * (k - 1) ≤ 8 * s ↔ ceil5Div8 k ≤ s := by
  unfold ceil5Div8
  omega

private theorem mem_heavyWords_iff_tm (L s w : Nat) :
    w ∈ HeavyWords L s ↔ w < 2 ^ L ∧ s ≤ hammingWeight w := by
  unfold HeavyWords
  rw [List.mem_filter, List.mem_range]
  simp

private theorem mem_survivingResiduesMinus_iff (k r : Nat) :
    r ∈ survivingResiduesMinus k ↔ r < 2 ^ k ∧ 5 * (k - 1) ≤ 8 * oddCountMinus k r := by
  unfold survivingResiduesMinus
  rw [List.mem_filter, List.mem_range]
  simp

private theorem nodup_filter_tm {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup := by
  intro xs hnd
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd
    have htl := ih hnd.2
    simp only [List.filter_cons]
    cases hpx : p x
    · simp only [hpx, Bool.false_eq_true, ↓reduceIte]; exact htl
    · simp only [hpx, ↓reduceIte]
      rw [List.Nodup, List.pairwise_cons]
      refine ⟨fun y hy heq => ?_, htl⟩
      rw [List.mem_filter] at hy
      exact hnd.1 y hy.1 heq

private theorem nodup_map_of_inj_on_tm {α β : Type} (f : α → β) :
    ∀ {xs : List α}, xs.Nodup →
      (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) →
      (xs.map f).Nodup := by
  intro xs hnd hinj
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup] at *
    rw [List.pairwise_cons] at hnd
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun y hy heq => ?_, ih hnd.2 (fun a ha b hb =>
      hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    rcases List.mem_map.mp hy with ⟨x', hx', rfl⟩
    exact hnd.1 x' hx' (hinj x (List.mem_cons_self _ _) x' (List.mem_cons_of_mem _ hx') heq)

private theorem filter_length_lt_of_mem_tm {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (a : α), a ∈ xs → p a = false → (xs.filter p).length < xs.length := by
  intro xs
  induction xs with
  | nil => intro _ hmem _; simp at hmem
  | cons x xs ih =>
    intro a hmem hpa
    have hle : (xs.filter p).length ≤ xs.length := by
      clear ih hmem hpa a
      induction xs with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.filter_cons]
        cases hpy : p y
        · simp only [hpy, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · simp only [hpy, ↓reduceIte, List.length_cons]; omega
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have hlt := ih a htl hpa
      simp only [List.filter_cons]
      cases hpx : p x
      · simp only [hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [hpx, ↓reduceIte, List.length_cons]; omega

private theorem mem_filter_of_mem_tm {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (a : α), a ∈ xs → p a = true → a ∈ xs.filter p := by
  intro xs
  induction xs with
  | nil => intro _ hmem _; simp at hmem
  | cons x xs ih =>
    intro a hmem hpa
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.filter_cons, hpa]
    · simp only [List.filter_cons]
      cases p x
      · exact ih a htl hpa
      · exact List.mem_cons_of_mem _ (ih a htl hpa)

private theorem nodup_subset_length_le_tm :
    ∀ (xs ys : List Nat), xs.Nodup → (∀ x : Nat, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro ys _ _; simp
  | cons x xs ih =>
    intro ys hnd hsub
    rw [List.Nodup, List.pairwise_cons] at hnd
    have hx_mem : x ∈ ys := hsub x (List.mem_cons_self _ _)
    let p : Nat → Bool := fun y => !decide (y = x)
    let ys' := ys.filter p
    have hlt_len : ys'.length < ys.length :=
      filter_length_lt_of_mem_tm p ys x hx_mem (by simp [p])
    have hsub' : ∀ z : Nat, z ∈ xs → z ∈ ys' := by
      intro z hz
      have hne : x ≠ z := hnd.1 z hz
      have hpt : p z = true := by simp [p, Ne.symm hne]
      exact mem_filter_of_mem_tm p ys z (hsub z (List.mem_cons_of_mem _ hz)) hpt
    have hle := ih ys' hnd.2 hsub'
    simp only [List.length_cons]
    omega

/-- **A5b analogue for `TMinus`**: `bitPackMinus k 0` / `unbitPackMinus k` identifies
    `survivingResiduesMinus k` bijectively with `HeavyWords k (ceil5Div8 k)`. -/
theorem survivingResiduesMinus_length_eq_heavyWords (k : Nat) :
    (survivingResiduesMinus k).length = (HeavyWords k (ceil5Div8 k)).length := by
  have hbij := bitPackMinus_zero_bijection_lt_pow2 k
  have hnodup_range : (List.range (2 ^ k)).Nodup := List.nodup_range (2 ^ k)
  have hnodup_surv : (survivingResiduesMinus k).Nodup := nodup_filter_tm _ hnodup_range
  have hnodup_heavy : (HeavyWords k (ceil5Div8 k)).Nodup := nodup_filter_tm _ hnodup_range
  have hle1 : (survivingResiduesMinus k).length ≤ (HeavyWords k (ceil5Div8 k)).length := by
    let mapped := (survivingResiduesMinus k).map (bitPackMinus k 0)
    have hnodup_map : mapped.Nodup := by
      apply nodup_map_of_inj_on_tm (bitPackMinus k 0) hnodup_surv
      intro x hx y hy hxy
      rw [mem_survivingResiduesMinus_iff] at hx hy
      exact hbij.2.2.2.1 x y hx.1 hy.1 hxy
    have hsub : ∀ w, w ∈ mapped → w ∈ HeavyWords k (ceil5Div8 k) := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨r, hr, rfl⟩
      rw [mem_survivingResiduesMinus_iff] at hr
      rw [mem_heavyWords_iff_tm]
      refine ⟨bitPackMinus_lt_pow2 k 0 r, ?_⟩
      have hhw : hammingWeight (bitPackMinus k 0 r) = oddCountMinus k r := by
        simpa [iterTMinus] using hammingWeight_bitPackMinus_eq_oddCountMinus k 0 r
      rw [hhw]
      exact (le_mul_eight_iff_ceil5Div8_le_tm k (oddCountMinus k r)).mp hr.2
    have hlen := nodup_subset_length_le_tm mapped (HeavyWords k (ceil5Div8 k)) hnodup_map hsub
    simpa [mapped, List.length_map] using hlen
  have hle2 : (HeavyWords k (ceil5Div8 k)).length ≤ (survivingResiduesMinus k).length := by
    let mapped := (HeavyWords k (ceil5Div8 k)).map (unbitPackMinus k)
    have hnodup_map : mapped.Nodup := by
      apply nodup_map_of_inj_on_tm (unbitPackMinus k) hnodup_heavy
      intro w₁ hw1 w₂ hw2 heq
      rw [mem_heavyWords_iff_tm] at hw1 hw2
      have hs1 := (hbij.2.1 w₁ hw1.1).2
      have hs2 := (hbij.2.1 w₂ hw2.1).2
      rw [← hs1, ← hs2, heq]
    have hsub : ∀ r, r ∈ mapped → r ∈ survivingResiduesMinus k := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨w, hw, rfl⟩
      rw [mem_heavyWords_iff_tm] at hw
      have hspec := hbij.2.1 w hw.1
      rw [mem_survivingResiduesMinus_iff]
      refine ⟨hspec.1, ?_⟩
      have hhw : oddCountMinus k (unbitPackMinus k w) = hammingWeight w := by
        have h1 : hammingWeight (bitPackMinus k 0 (unbitPackMinus k w)) =
            oddCountMinus k (unbitPackMinus k w) := by
          simpa [iterTMinus] using hammingWeight_bitPackMinus_eq_oddCountMinus k 0 (unbitPackMinus k w)
        rw [hspec.2] at h1
        exact h1.symm
      rw [hhw]
      exact (le_mul_eight_iff_ceil5Div8_le_tm k (hammingWeight w)).mpr hw.2
    have hlen := nodup_subset_length_le_tm mapped (survivingResiduesMinus k) hnodup_map hsub
    simpa [mapped, List.length_map] using hlen
  omega

/-- **A5c analogue for `TMinus`**: Markov bound on `survivingResiduesMinus k`. -/
theorem survivingResiduesMinus_markov_bound (k : Nat) :
    (survivingResiduesMinus k).length * 5 ^ (ceil5Div8 k) * 3 ^ (k - ceil5Div8 k) ≤ 8 ^ k := by
  rw [survivingResiduesMinus_length_eq_heavyWords k, ← survivingResidues_length_eq_heavyWords k]
  exact survivingResidues_markov_bound k

/-- **A5d analogue for `TMinus`**: Exact geometric density decay (`C = 2`, all `k : Nat`):
    `#R_k^- · 21600000^{k / 8} ≤ 2 · 2^k · 16777216^{k / 8}`. -/
theorem survivingResiduesMinus_geometric_bound (k : Nat) :
    (survivingResiduesMinus k).length * 21600000 ^ (k / 8) ≤ 2 * 2 ^ k * 16777216 ^ (k / 8) := by
  rw [survivingResiduesMinus_length_eq_heavyWords k, ← survivingResidues_length_eq_heavyWords k]
  exact survivingResidues_geometric_bound k

/-! ## Section 5: Transfer Theorem (`No-Go #6`) -/

/-- Abstract bundle of all Stage 9–10 component-level barrier schemas (F1 closure, F3 + CRT
    `2^k * 3^K` density, identical `HasPow2Pow3Profile` as `S_one`, A3–A4 minimum localization
    with parameters `(goodMod4, badMod3)`, and A5 geometric `R_k` decay). -/
structure ComponentBarrierSchemas
    (step : Nat → Nat)
    (iter : Nat → Nat → Nat)
    (oddPred : Nat → Nat)
    (predCond : Nat → Prop)
    (oddCnt : Nat → Nat → Nat)
    (goodMod4 badMod3 : Nat)
    (S S_one : Nat → Prop) : Prop where
  S_nonempty : ∃ n : Nat, S n
  S_one_nonempty : ∃ n : Nat, S_one n
  S_one_1 : S_one 1
  S_closed :
    (∀ n : Nat, S n → 1 ≤ n) ∧
    (∀ n : Nat, S n → S (step n)) ∧
    (∀ n : Nat, S n → S (2 * n)) ∧
    (∀ n : Nat, S n → predCond n → S (oddPred n))
  S_one_closed :
    (∀ n : Nat, S_one n → 1 ≤ n) ∧
    (∀ n : Nat, S_one n → S_one (step n)) ∧
    (∀ n : Nat, S_one n → S_one (2 * n)) ∧
    (∀ n : Nat, S_one n → predCond n → S_one (oddPred n))
  pow3_unit_dense :
    ∀ K u N : Nat, u % 3 ≠ 0 → ∃ n : Nat, N ≤ n ∧ S n ∧ n % 3 ^ K = u % 3 ^ K
  pow2_dense :
    ∀ k r N : Nat, ∃ n : Nat, N ≤ n ∧ S n ∧ n % 2 ^ k = r % 2 ^ k
  joint_congruence_dense :
    ∀ k K target N : Nat,
      ∃ n : Nat, N ≤ n ∧ S n ∧ n % (2 ^ k * 3 ^ K) = target % (2 ^ k * 3 ^ K)
  same_profile_as_one :
    ∀ k K r : Nat, HasPow2Pow3Profile S k K r ↔ HasPow2Pow3Profile S_one k K r
  min_localized :
    ∃ c : Nat,
      S c ∧
      (∀ m : Nat, m < c → ¬ S m) ∧
      (∀ t : Nat, c ≤ iter t c) ∧
      c % 2 = 1 ∧
      c % 4 = goodMod4 ∧
      c % 3 ≠ badMod3 ∧
      (∀ y : Nat, S y → predCond y → c ≤ oddPred y) ∧
      (∀ k : Nat, 1 ≤ k → k ≤ c → 5 * (k - 1) ≤ 8 * oddCnt k (c % 2 ^ k))
  rk_decay :
    ∀ k : Nat,
      ((List.range (2 ^ k)).filter (fun r => decide (5 * (k - 1) ≤ 8 * oddCnt k r))).length *
        21600000 ^ (k / 8) ≤
      2 * 2 ^ k * 16777216 ^ (k / 8)

/-- Any nonempty `ExceptionalSet` together with `ComponentOfOne` models `ComponentBarrierSchemas`
    with `(goodMod4 = 3, badMod3 = 2)`. -/
theorem exceptionalSet_models_schemas (hE : ∃ n : Nat, ExceptionalSet n) :
    ComponentBarrierSchemas
      T iterT (fun n => (2 * n - 1) / 3) (fun n => n % 3 = 2)
      oddCount 3 2 ExceptionalSet ComponentOfOne := by
  obtain ⟨c, hc_min, hnb, hm2, hm4, hm3, hpred, hloc, _, hgeom⟩ :=
    exceptional_min_localized hE
  refine
    { S_nonempty := hE
      S_one_nonempty := componentOfOne_nonempty
      S_one_1 := ⟨Nat.le_refl 1, 0, rfl⟩
      S_closed := componentClosed_exceptionalSet
      S_one_closed := componentClosed_componentOfOne
      pow3_unit_dense := componentClosed_pow3_unit_dense componentClosed_exceptionalSet hE
      pow2_dense := componentClosed_pow2_dense componentClosed_exceptionalSet hE
      joint_congruence_dense :=
        componentClosed_mod_pow2_mul_pow3_dense componentClosed_exceptionalSet hE
      same_profile_as_one := exceptionalSet_pow2_pow3_profile_iff_componentOfOne hE
      min_localized := ⟨c, hc_min.1, hc_min.2, hnb, hm2, hm4, hm3, ?_, ?_⟩
      rk_decay := hgeom }
  · intro y hy hy_mod
    have h3c := hpred y hy hy_mod
    have hy1 : 1 ≤ y := hy.1
    omega
  · intro k hk1 hkc
    have hmem := hloc k hk1 hkc
    unfold survivingResidues at hmem
    rw [List.mem_filter, List.mem_range] at hmem
    simpa using hmem.2

private theorem comp5Minus_pow2_pow3_profile_iff_comp1Minus :
    ∀ k K r : Nat,
      HasPow2Pow3Profile Comp5Minus k K r ↔ HasPow2Pow3Profile Comp1Minus k K r := by
  intro k K r
  constructor
  · intro _
    obtain ⟨n, _, hn, hmod⟩ :=
      componentClosedMinus_mod_pow2_mul_pow3_dense
        componentClosedMinus_comp1Minus comp1Minus_nonempty k K r 0
    exact ⟨n, hn, hmod⟩
  · intro _
    obtain ⟨n, _, hn, hmod⟩ :=
      componentClosedMinus_mod_pow2_mul_pow3_dense
        componentClosedMinus_comp5Minus comp5Minus_nonempty k K r 0
    exact ⟨n, hn, hmod⟩

/-- `Comp5Minus` together with `Comp1Minus` unconditionally models `ComponentBarrierSchemas`
    with `(goodMod4 = 1, badMod3 = 1)`. -/
theorem comp5Minus_models_schemas :
    ComponentBarrierSchemas
      TMinus iterTMinus (fun n => (2 * n + 1) / 3) (fun n => n % 3 = 1)
      oddCountMinus 1 1 Comp5Minus Comp1Minus := by
  obtain ⟨hc5, hmin5, hnb5, hm2, hm4, hm3, hpred5⟩ := comp5Minus_min_constraints
  refine
    { S_nonempty := comp5Minus_nonempty
      S_one_nonempty := comp1Minus_nonempty
      S_one_1 := ⟨Nat.le_refl 1, 0, rfl⟩
      S_closed := componentClosedMinus_comp5Minus
      S_one_closed := componentClosedMinus_comp1Minus
      pow3_unit_dense :=
        componentClosedMinus_pow3_unit_dense componentClosedMinus_comp5Minus comp5Minus_nonempty
      pow2_dense :=
        componentClosedMinus_pow2_dense componentClosedMinus_comp5Minus comp5Minus_nonempty
      joint_congruence_dense :=
        componentClosedMinus_mod_pow2_mul_pow3_dense
          componentClosedMinus_comp5Minus comp5Minus_nonempty
      same_profile_as_one := comp5Minus_pow2_pow3_profile_iff_comp1Minus
      min_localized := ⟨5, hc5, hmin5, hnb5, hm2, hm4, hm3, hpred5, ?_⟩
      rk_decay := survivingResiduesMinus_geometric_bound }
  · intro k _ _
    have hmem := comp5Minus_residue_localized k
    unfold survivingResiduesMinus at hmem
    rw [List.mem_filter, List.mem_range] at hmem
    simpa using hmem.2

/-- **No-Go #6（集合层转移，Lean 定理级）**:
    The full Stage 9–10 component-barrier schema package (`ComponentBarrierSchemas`) does NOT
    entail `S 1`, because `(TMinus, Comp5Minus, Comp1Minus)` models every schema unconditionally
    while `¬ Comp5Minus 1`. -/
theorem transfer_barrier_minus_nogo6 :
    ¬ (∀ step iter oddPred predCond oddCnt goodMod4 badMod3 S S_one,
      ComponentBarrierSchemas step iter oddPred predCond oddCnt goodMod4 badMod3 S S_one →
      S 1) := by
  intro h
  have h1 : Comp5Minus 1 :=
    h TMinus iterTMinus (fun n => (2 * n + 1) / 3) (fun n => n % 3 = 1)
      oddCountMinus 1 1 Comp5Minus Comp1Minus comp5Minus_models_schemas
  exact not_comp5Minus_one h1

end CollatzResearch
