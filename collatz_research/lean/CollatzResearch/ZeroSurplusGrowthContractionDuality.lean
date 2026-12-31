import CollatzResearch.SupercriticalAndPolylogShannonExclusion
import CollatzResearch.MultiEpochInEKTowerAndSharpCorrectionEnvelope

/-!
# Stage 5 — Module 70 (`S5-C1`): Zero-Surplus Trajectory Growth–Exponential Contraction Duality

Pure `Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorryAx`, zero `native_decide`):
Completely strips away `InEK` and `3^{S_k} ≤ f(k) * 2^k` surplus assumptions from Modules 65–66,
acting directly on raw trajectory growth bounds `iterT t n ≤ G(t)`:

1. **`S5-C1.1`**: `raw_prefix_shannon_contraction_duality` and `raw_monotone_growth_contraction_duality`
   (including the `3`-factor sharpening for `1 ≤ q`).
2. **`S5-C1.2`**: `linear_growth_all_scale_contraction_duality` (`O(t)`) and
   `pow23_22_growth_all_scale_contraction_duality` (`O(t^{23/22})`, reusing M66's exact `2^376 ≤ 84375^23`).
3. **`S5-C1.3`**: `general_ratio_shannon_heavyWords_bound` and `universal_growth_contraction_duality`
   for arbitrary rational slope `r/s` (`1 ≤ r < s ≤ 2*r`) and growth exponent `u/v` (`u/v < 1/H₂(r/s)`).
4. **`S5-C1.4`**: `s5_c1_touchstone_separations` verifying `n = 1, q = 1`, `TMinus` on `1, 5, 17`,
   and the `T5` (`5n + 1`) phase transition (`5^r < 2^s → 2*r < s` and complement lower bound).
-/

namespace CollatzResearch

-- ============================================================================
-- Section 1: Shared Pure-Nat List / Pigeonhole / Parity-Window Helpers
-- ============================================================================

private theorem mem_heavyWords_iff_s5c1 (L s w : Nat) :
    w ∈ HeavyWords L s ↔ w < 2 ^ L ∧ s ≤ hammingWeight w := by
  unfold HeavyWords
  rw [List.mem_filter, List.mem_range]
  simp

private theorem filter_length_lt_of_mem_s5c1 {α : Type} (p : α → Bool) :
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

private theorem mem_filter_of_mem_s5c1 {α : Type} (p : α → Bool) :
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

private theorem list_pigeonhole_nat_s5c1 :
    ∀ P : Nat, ∀ (S : List Nat) (f : Nat → Nat),
      S.length ≤ P → (∀ t : Nat, t ≤ P → f t ∈ S) →
      ∃ t₁ t₂ : Nat, t₁ < t₂ ∧ t₂ ≤ P ∧ f t₁ = f t₂ := by
  intro P
  induction P with
  | zero =>
    intro S f hlen hmem
    have hnil : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hm := hmem 0 (by omega)
    rw [hnil] at hm
    simp at hm
  | succ P ih =>
    intro S f hlen hmem
    by_cases hhit : ∃ t : Nat, t ≤ P ∧ f t = f (P + 1)
    · rcases hhit with ⟨t, htP, hfeq⟩
      exact ⟨t, P + 1, by omega, by omega, hfeq⟩
    · let p : Nat → Bool := fun x => !decide (x = f (P + 1))
      let S' := S.filter p
      have hm_end : f (P + 1) ∈ S := hmem (P + 1) (by omega)
      have hp_false : p (f (P + 1)) = false := by simp [p]
      have hlt_len : S'.length < S.length :=
        filter_length_lt_of_mem_s5c1 p S (f (P + 1)) hm_end hp_false
      have hlen' : S'.length ≤ P := by omega
      have hmem' : ∀ t : Nat, t ≤ P → f t ∈ S' := by
        intro t htP
        have hne : f t ≠ f (P + 1) := fun heq => hhit ⟨t, htP, heq⟩
        have hpt : p (f t) = true := by simp [p, hne]
        exact mem_filter_of_mem_s5c1 p S (f t) (hmem t (by omega)) hpt
      obtain ⟨t₁, t₂, hlt, hle, heq⟩ := ih S' f hlen' hmem'
      exact ⟨t₁, t₂, hlt, by omega, heq⟩

private theorem pow3_odd_s5c1 (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem euclid_pow2_dvd_s5c1 : ∀ (L S z : Nat), 2 ^ L ∣ 3 ^ S * z → 2 ^ L ∣ z := by
  intro L
  induction L with
  | zero => intro _ z _; exact Nat.one_dvd z
  | succ L ih =>
    intro S z hdvd
    rcases hdvd with ⟨q, hq⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ L) 2] at hq
    have hmod : (3 ^ S * z) % 2 = 0 := by rw [hq, Nat.mul_assoc]; omega
    have h3odd := pow3_odd_s5c1 S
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

private theorem bitPack_eq_imp_parity_eq_s5c1 :
    ∀ L t₁ t₂ n : Nat,
      bitPack L t₁ n = bitPack L t₂ n →
      ∀ j : Nat, j < L → parity (t₁ + j) n = parity (t₂ + j) n := by
  intro L
  induction L with
  | zero => intro _ _ _ _ j hj; omega
  | succ L ih =>
    intro t₁ t₂ n hpack j hj
    simp only [bitPack] at hpack
    have hp1 : parity t₁ n < 2 := by unfold parity; omega
    have hp2 : parity t₂ n < 2 := by unfold parity; omega
    have hp_eq : parity t₁ n = parity t₂ n := by omega
    have htail_eq : bitPack L (t₁ + 1) n = bitPack L (t₂ + 1) n := by omega
    cases j with
    | zero => simpa using hp_eq
    | succ j' =>
      have hj' : j' < L := by omega
      have h1 : t₁ + (j' + 1) = (t₁ + 1) + j' := by omega
      have h2 : t₂ + (j' + 1) = (t₂ + 1) + j' := by omega
      rw [h1, h2]
      exact ih (t₁ + 1) (t₂ + 1) n htail_eq j' hj'

private theorem iterT_eq_of_parity_window_s5c1 {n t₁ t₂ L : Nat}
    (hlt1 : iterT t₁ n < 2 ^ L) (hlt2 : iterT t₂ n < 2 ^ L)
    (hpar : ∀ j : Nat, j < L → parity (t₁ + j) n = parity (t₂ + j) n) :
    iterT t₂ n = iterT t₁ n := by
  let x := iterT t₁ n
  let y := iterT t₂ n
  have hpar_xy : ∀ j : Nat, j < L → parity j x = parity j y := by
    intro j hj
    dsimp only [x, y]
    unfold parity
    rw [← iterT_add t₁ j n, ← iterT_add t₂ j n]
    exact hpar j hj
  obtain ⟨hS, hC⟩ := oddCount_and_correction_eq_of_parity_eq L x y hpar_xy
  have hid1 := trajectory_identity L x
  have hid2 := trajectory_identity L y
  rw [hS, hC] at hid1
  have h2L_pos : 0 < 2 ^ L := Nat.pow_pos (by decide)
  rcases Nat.lt_or_ge x y with hxy | hyx
  · have h2le : 2 ^ L * iterT L x ≤ 2 ^ L * iterT L y := by
      have hmul : 3 ^ oddCount L y * x ≤ 3 ^ oddCount L y * y :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hxy)
      omega
    have hL_le : iterT L x ≤ iterT L y := Nat.le_of_mul_le_mul_left h2le h2L_pos
    have hdiff_eq : 2 ^ L * (iterT L y - iterT L x) = 3 ^ oddCount L y * (y - x) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      omega
    have hdvd : 2 ^ L ∣ y - x :=
      euclid_pow2_dvd_s5c1 L (oddCount L y) (y - x) ⟨iterT L y - iterT L x, hdiff_eq.symm⟩
    have hsub_zero : y - x = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have h1 : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right (2 ^ L) (by omega)
        omega
    dsimp only [x, y] at hxy hsub_zero
    omega
  · have h2le : 2 ^ L * iterT L y ≤ 2 ^ L * iterT L x := by
      have hmul : 3 ^ oddCount L y * y ≤ 3 ^ oddCount L y * x :=
        Nat.mul_le_mul_left _ hyx
      omega
    have hL_le : iterT L y ≤ iterT L x := Nat.le_of_mul_le_mul_left h2le h2L_pos
    have hdiff_eq : 2 ^ L * (iterT L x - iterT L y) = 3 ^ oddCount L y * (x - y) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      omega
    have hdvd : 2 ^ L ∣ x - y :=
      euclid_pow2_dvd_s5c1 L (oddCount L y) (x - y) ⟨iterT L x - iterT L y, hdiff_eq.symm⟩
    have hsub_zero : x - y = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have h1 : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right (2 ^ L) (by omega)
        omega
    dsimp only [x, y] at hyx hsub_zero
    omega

private theorem evPer_of_bitPack_collision_s5c1 {n L t₁ t₂ : Nat}
    (ht12 : t₁ < t₂) (hlt1 : iterT t₁ n < 2 ^ L) (hlt2 : iterT t₂ n < 2 ^ L)
    (hpack : bitPack L t₁ n = bitPack L t₂ n) : EventuallyPeriodicParity n := by
  have heq : iterT t₂ n = iterT t₁ n :=
    iterT_eq_of_parity_window_s5c1 hlt1 hlt2 (bitPack_eq_imp_parity_eq_s5c1 L t₁ t₂ n hpack)
  have hp_eq : t₁ + (t₂ - t₁) = t₂ := by omega
  exact (evPer_parity_iff_evPer_orbit n).mpr ⟨t₁, t₂ - t₁, by omega, by rw [hp_eq]; exact heq⟩

private theorem pow2_le_pow3_s5c1 (m : Nat) : 2 ^ m ≤ 3 ^ m :=
  Nat.pow_le_pow_left (by decide : 2 ≤ 3) m

private theorem pow_lt_pow_left_s5c1 {a b q : Nat} (hab : a < b) (hq : 1 ≤ q) : a ^ q < b ^ q := by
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

private theorem lt_of_pow_lt_pow_left_s5c1 {x y q : Nat} (hpow : x ^ q < y ^ q) : x < y := by
  rcases Nat.lt_or_ge x y with hlt | hge
  · exact hlt
  · have hle : y ^ q ≤ x ^ q := Nat.pow_le_pow_left hge q
    omega

-- ============================================================================
-- Section 2: S5-C1.1 — Zero-Surplus Raw Trajectory Contraction Duality
-- ============================================================================

private theorem contraction_window_of_oddCount_lt
    {n q t : Nat} (hn : 1 ≤ n) (hlt : oddCount (8 * q) (iterT t n) < 5 * q) :
    256 ^ q * (iterT (t + 8 * q) n + 1) ≤ 243 ^ q * (iterT t n + 8 ^ q) ∧
    (1 ≤ q → 3 * 256 ^ q * (iterT (t + 8 * q) n + 1) ≤ 243 ^ q * (iterT t n + 2 * 8 ^ q)) := by
  let S := oddCount (8 * q) (iterT t n)
  have hS_le : S ≤ 5 * q := by dsimp [S]; omega
  have hS_lt : S < 5 * q := hlt
  have hpos_t : 1 ≤ iterT t n := iterT_pos t hn
  have henv := (iterT_sharp_pow32_envelope (8 * q) hpos_t).2.1
  have hstep_eq : iterT (8 * q) (iterT t n) = iterT (t + 8 * q) n := by
    rw [← iterT_add t (8 * q) n]
  rw [hstep_eq] at henv
  have h256 : 2 ^ (8 * q) = 256 ^ q := by
    have h : 2 ^ 8 = 256 := by decide
    rw [Nat.pow_mul, h]
  have h243 : 3 ^ (5 * q) = 243 ^ q := by
    have h : 3 ^ 5 = 243 := by decide
    rw [Nat.pow_mul, h]
  have h8 : 2 ^ (3 * q) = 8 ^ q := by
    have h : 2 ^ 3 = 8 := by decide
    rw [Nat.pow_mul, h]
  have h3S_le : 3 ^ S ≤ 243 ^ q := by
    rw [← h243]
    exact Nat.pow_le_pow_right (by decide : 0 < 3) hS_le
  have hcorr_le : 3 ^ S * 2 ^ (8 * q - S) ≤ 243 ^ q * 8 ^ q := by
    have hexp : 8 * q - S = (5 * q - S) + 3 * q := by omega
    rw [hexp, Nat.pow_add 2 (5 * q - S) (3 * q), h8]
    have h2le3 : 2 ^ (5 * q - S) ≤ 3 ^ (5 * q - S) := pow2_le_pow3_s5c1 (5 * q - S)
    have hmul : 3 ^ S * (2 ^ (5 * q - S) * 8 ^ q) ≤ 3 ^ S * (3 ^ (5 * q - S) * 8 ^ q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2le3)
    have hR : 3 ^ S * (3 ^ (5 * q - S) * 8 ^ q) = 243 ^ q * 8 ^ q := by
      have hadd : S + (5 * q - S) = 5 * q := by omega
      rw [← Nat.mul_assoc, ← Nat.pow_add 3 S (5 * q - S), hadd, h243]
    exact Nat.le_trans hmul (by rw [hR]; exact Nat.le_refl _)
  have hmain : 256 ^ q * (iterT (t + 8 * q) n + 1) ≤ 243 ^ q * (iterT t n + 8 ^ q) := by
    rw [← h256]
    have h1 : 2 ^ (8 * q) * (iterT (t + 8 * q) n + 1) ≤
        3 ^ S * iterT t n + 3 ^ S * 2 ^ (8 * q - S) := by
      calc 2 ^ (8 * q) * (iterT (t + 8 * q) n + 1)
          ≤ 3 ^ S * (iterT t n + 2 ^ (8 * q - S)) := henv
        _ = 3 ^ S * iterT t n + 3 ^ S * 2 ^ (8 * q - S) := Nat.mul_add _ _ _
    have h2 : 3 ^ S * iterT t n + 3 ^ S * 2 ^ (8 * q - S) ≤
        243 ^ q * iterT t n + 243 ^ q * 8 ^ q :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h3S_le) hcorr_le
    calc 2 ^ (8 * q) * (iterT (t + 8 * q) n + 1)
        ≤ 243 ^ q * iterT t n + 243 ^ q * 8 ^ q := Nat.le_trans h1 h2
      _ = 243 ^ q * (iterT t n + 8 ^ q) := (Nat.mul_add _ _ _).symm
  refine ⟨hmain, fun hq => ?_⟩
  have hS1_le : S + 1 ≤ 5 * q := by omega
  have h3S1_le : 3 * 3 ^ S ≤ 243 ^ q := by
    have hpow : 3 ^ (S + 1) ≤ 3 ^ (5 * q) := Nat.pow_le_pow_right (by decide : 0 < 3) hS1_le
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ S) 3] at hpow
    rwa [← h243]
  have hcorr3_le : 3 * (3 ^ S * 2 ^ (8 * q - S)) ≤ 243 ^ q * (2 * 8 ^ q) := by
    have hexp : 8 * q - S = (5 * q - (S + 1)) + 1 + 3 * q := by omega
    rw [hexp, Nat.pow_add 2 ((5 * q - (S + 1)) + 1) (3 * q), Nat.pow_succ 2 (5 * q - (S + 1)), h8]
    have h2le3 : 2 ^ (5 * q - (S + 1)) ≤ 3 ^ (5 * q - (S + 1)) := pow2_le_pow3_s5c1 _
    have hL : 3 * (3 ^ S * (2 ^ (5 * q - (S + 1)) * 2 * 8 ^ q)) =
        (3 ^ (S + 1) * 2 ^ (5 * q - (S + 1))) * (2 * 8 ^ q) := by
      rw [Nat.pow_succ 3 S]; ac_rfl
    have hR : 3 ^ (S + 1) * 2 ^ (5 * q - (S + 1)) ≤ 243 ^ q := by
      have h1 : 3 ^ (S + 1) * 2 ^ (5 * q - (S + 1)) ≤ 3 ^ (S + 1) * 3 ^ (5 * q - (S + 1)) :=
        Nat.mul_le_mul_left _ h2le3
      have hadd : (S + 1) + (5 * q - (S + 1)) = 5 * q := by omega
      rw [← Nat.pow_add 3 (S + 1) (5 * q - (S + 1)), hadd, h243] at h1
      exact h1
    rw [hL]
    exact Nat.mul_le_mul_right (2 * 8 ^ q) hR
  have h1 : 3 * 256 ^ q * (iterT (t + 8 * q) n + 1) ≤
      3 * (3 ^ S * iterT t n + 3 ^ S * 2 ^ (8 * q - S)) := by
    have hL : 3 * 256 ^ q * (iterT (t + 8 * q) n + 1) =
        3 * (2 ^ (8 * q) * (iterT (t + 8 * q) n + 1)) := by
      rw [h256]; ac_rfl
    rw [hL]
    apply Nat.mul_le_mul_left 3
    calc 2 ^ (8 * q) * (iterT (t + 8 * q) n + 1)
        ≤ 3 ^ S * (iterT t n + 2 ^ (8 * q - S)) := henv
      _ = 3 ^ S * iterT t n + 3 ^ S * 2 ^ (8 * q - S) := Nat.mul_add _ _ _
  have h2 : 3 * (3 ^ S * iterT t n + 3 ^ S * 2 ^ (8 * q - S)) ≤
      243 ^ q * iterT t n + 243 ^ q * (2 * 8 ^ q) := by
    rw [Nat.mul_add]
    have hterm1 : 3 * (3 ^ S * iterT t n) ≤ 243 ^ q * iterT t n := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right (iterT t n) h3S1_le
    exact Nat.add_le_add hterm1 hcorr3_le
  calc 3 * 256 ^ q * (iterT (t + 8 * q) n + 1)
      ≤ 243 ^ q * iterT t n + 243 ^ q * (2 * 8 ^ q) := Nat.le_trans h1 h2
    _ = 243 ^ q * (iterT t n + 2 * 8 ^ q) := (Nat.mul_add _ _ _).symm

/-- **S5-C1.1a (Raw Prefix Contraction Duality — Zero Surplus, Zero `InEK`)**:
    For all `n ≥ 1` and `q : Nat`, letting `P := (HeavyWords (8 * q) (5 * q)).length`,
    if `∀ t ≤ P, iterT t n < 2 ^ (8 * q)`, then EITHER `EventuallyPeriodicParity n`,
    OR there exists `t ≤ P` with `oddCount (8 * q) (iterT t n) < 5 * q` and
    `256 ^ q * (iterT (t + 8 * q) n + 1) ≤ 243 ^ q * (iterT t n + 8 ^ q)`
    (and for `1 ≤ q`, `3 * 256 ^ q * (iterT (t + 8 * q) n + 1) ≤ 243 ^ q * (iterT t n + 2 * 8 ^ q)`). -/
theorem raw_prefix_shannon_contraction_duality
    {n q : Nat} (hn : 1 ≤ n)
    (hlt : ∀ t : Nat, t ≤ (HeavyWords (8 * q) (5 * q)).length → iterT t n < 2 ^ (8 * q)) :
    EventuallyPeriodicParity n ∨
      ∃ t : Nat, t ≤ (HeavyWords (8 * q) (5 * q)).length ∧
        oddCount (8 * q) (iterT t n) < 5 * q ∧
        256 ^ q * (iterT (t + 8 * q) n + 1) ≤ 243 ^ q * (iterT t n + 8 ^ q) ∧
        (1 ≤ q → 3 * 256 ^ q * (iterT (t + 8 * q) n + 1) ≤ 243 ^ q * (iterT t n + 2 * 8 ^ q)) := by
  let S := HeavyWords (8 * q) (5 * q)
  by_cases hall : ∀ t : Nat, t ≤ S.length → bitPack (8 * q) t n ∈ S
  · left
    obtain ⟨t₁, t₂, ht12, ht2_le, hpack⟩ :=
      list_pigeonhole_nat_s5c1 S.length S (fun t => bitPack (8 * q) t n) (Nat.le_refl _) hall
    have ht1_le : t₁ ≤ (HeavyWords (8 * q) (5 * q)).length := by
      change t₁ ≤ S.length; omega
    have ht2_le' : t₂ ≤ (HeavyWords (8 * q) (5 * q)).length := ht2_le
    exact evPer_of_bitPack_collision_s5c1 ht12 (hlt t₁ ht1_le) (hlt t₂ ht2_le') hpack
  · right
    have hex : ∃ t : Nat, t ≤ S.length ∧ bitPack (8 * q) t n ∉ S := by
      exact Classical.byContradiction fun hne => hall fun t ht =>
        Classical.byContradiction fun hmem => hne ⟨t, ht, hmem⟩
    rcases hex with ⟨t, ht_le, hnotmem⟩
    have hoc_lt : oddCount (8 * q) (iterT t n) < 5 * q := by
      by_cases hge : 5 * q ≤ oddCount (8 * q) (iterT t n)
      · exfalso
        apply hnotmem
        dsimp only [S]
        rw [mem_heavyWords_iff_s5c1]
        refine ⟨bitPack_lt_pow2 (8 * q) t n, ?_⟩
        rw [hammingWeight_bitPack_eq_oddCount]
        exact hge
      · omega
    have hwin := contraction_window_of_oddCount_lt hn hoc_lt
    exact ⟨t, ht_le, hoc_lt, hwin.1, hwin.2⟩

/-- **S5-C1.1b (Monotone Growth Envelope `G(t)` Form)**:
    If `G : Nat → Nat` is monotone, `∀ t ≤ P, iterT t n ≤ G t`, and `G P < 2 ^ (8 * q)`,
    the same dichotomy holds. -/
theorem raw_monotone_growth_contraction_duality
    {n q : Nat} (hn : 1 ≤ n) (G : Nat → Nat)
    (hG_mono : ∀ a b : Nat, a ≤ b → G a ≤ G b)
    (hG_bound : ∀ t : Nat, t ≤ (HeavyWords (8 * q) (5 * q)).length → iterT t n ≤ G t)
    (hG_lt : G (HeavyWords (8 * q) (5 * q)).length < 2 ^ (8 * q)) :
    EventuallyPeriodicParity n ∨
      ∃ t : Nat, t ≤ (HeavyWords (8 * q) (5 * q)).length ∧
        oddCount (8 * q) (iterT t n) < 5 * q ∧
        256 ^ q * (iterT (t + 8 * q) n + 1) ≤ 243 ^ q * (iterT t n + 8 ^ q) ∧
        (1 ≤ q → 3 * 256 ^ q * (iterT (t + 8 * q) n + 1) ≤ 243 ^ q * (iterT t n + 2 * 8 ^ q)) := by
  apply raw_prefix_shannon_contraction_duality hn
  intro t ht
  exact Nat.lt_of_le_of_lt (Nat.le_trans (hG_bound t ht) (hG_mono t _ ht)) hG_lt

-- ============================================================================
-- Section 3: S5-C1.2 — Linear `O(t)` and Superlinear `O(t^{23/22})` Growth Duality
-- ============================================================================

private theorem pow2_mul_pow243_le_pow256_s5c1 (r : Nat) :
    2 ^ r * 243 ^ (14 * r) ≤ 256 ^ (14 * r) := by
  have hbase : 2 * 243 ^ 14 ≤ 256 ^ 14 := by
    have h7 : 10 * 243 ^ 7 ≤ 7 * 256 ^ 7 := by decide
    have hsq : (10 * 243 ^ 7) * (10 * 243 ^ 7) ≤ (7 * 256 ^ 7) * (7 * 256 ^ 7) :=
      Nat.mul_le_mul h7 h7
    have h100 : 100 * 243 ^ 14 = (10 * 243 ^ 7) * (10 * 243 ^ 7) := by
      change (10 * 10) * 243 ^ (7 + 7) = (10 * 243 ^ 7) * (10 * 243 ^ 7)
      rw [Nat.pow_add]
    have h49 : 49 * 256 ^ 14 = (7 * 256 ^ 7) * (7 * 256 ^ 7) := by
      change (7 * 7) * 256 ^ (7 + 7) = (7 * 256 ^ 7) * (7 * 256 ^ 7)
      rw [Nat.pow_add]
    rw [← h100, ← h49] at hsq
    have h2 : 2 * 243 ^ 14 ≤ 100 * 243 ^ 14 := Nat.mul_le_mul_right _ (by decide)
    have hdiv : 2 * 243 ^ 14 ≤ 49 * 256 ^ 14 := Nat.le_trans h2 hsq
    omega
  have hpow := Nat.pow_le_pow_left hbase r
  rw [Nat.mul_pow, ← Nat.pow_mul 243 14 r, ← Nat.pow_mul 256 14 r] at hpow
  exact hpow

private theorem heavyWords_nonempty_of_pos_s5c1 {q : Nat} (hq : 1 ≤ q) :
    1 ≤ (HeavyWords (8 * q) (5 * q)).length := by
  have h8pos : 1 ≤ 2 ^ (8 * q) := Nat.pow_pos (by decide)
  let w := 2 ^ (8 * q) - 1
  have hw_lt : w < 2 ^ (8 * q) := by dsimp [w]; omega
  have hwt_all : ∀ k : Nat, hammingWeight (2 ^ k - 1) = k := by
    intro k
    induction k with
    | zero => simp [hammingWeight_zero]
    | succ k ih =>
      have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      have heq : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
        rw [Nat.pow_succ]; omega
      rw [heq, hammingWeight_two_mul_add_one, ih]
  have hw_mem : w ∈ HeavyWords (8 * q) (5 * q) := by
    rw [mem_heavyWords_iff_s5c1]
    refine ⟨hw_lt, ?_⟩
    dsimp [w]
    rw [hwt_all (8 * q)]
    omega
  cases hlist : HeavyWords (8 * q) (5 * q) with
  | nil => rw [hlist] at hw_mem; simp at hw_mem
  | cons _ _ => simp

/-- **S5-C1.2a (Linear Trajectory Growth `iterT t n ≤ M₁ * (t + 1)`)**:
    For every `1 ≤ n`, `1 ≤ M₁` with `∀ t : Nat, iterT t n ≤ M₁ * (t + 1)`,
    and EVERY `q ≥ 14 * len2 (2 * M₁)`:
    either `EventuallyPeriodicParity n`, or there exists `t ≤ (HeavyWords (8 * q) (5 * q)).length`
    with `oddCount (8 * q) (iterT t n) < 5 * q` and
    `256 ^ q * (iterT (t + 8 * q) n + 1) ≤ 243 ^ q * (iterT t n + 8 ^ q)`. -/
theorem linear_growth_all_scale_contraction_duality
    {n M₁ : Nat} (hn : 1 ≤ n) (hM1 : 1 ≤ M₁)
    (hlin : ∀ t : Nat, iterT t n ≤ M₁ * (t + 1)) :
    ∀ q : Nat, 14 * len2 (2 * M₁) ≤ q →
      EventuallyPeriodicParity n ∨
        ∃ t : Nat, t ≤ (HeavyWords (8 * q) (5 * q)).length ∧
          oddCount (8 * q) (iterT t n) < 5 * q ∧
          256 ^ q * (iterT (t + 8 * q) n + 1) ≤ 243 ^ q * (iterT t n + 8 ^ q) := by
  intro q hq_ge
  let e := len2 (2 * M₁)
  have h2M1_pos : 1 ≤ 2 * M₁ := by omega
  have he_bounds := pow2_len2_bounds h2M1_pos
  have he_pos : 1 ≤ e := he_bounds.1
  have hq1 : 1 ≤ q := by
    have h14 : 14 ≤ 14 * e := by omega
    have hge' : 14 * e ≤ q := hq_ge
    omega
  have h2M1_le : 2 * M₁ ≤ 2 ^ e := Nat.le_of_lt he_bounds.2.2
  have hq_eq : q = 14 * e + (q - 14 * e) := by
    have hge' : 14 * e ≤ q := hq_ge
    omega
  have h243_256 : 2 * M₁ * 243 ^ q ≤ 256 ^ q := by
    have h1 := pow2_mul_pow243_le_pow256_s5c1 e
    have h2 : 2 ^ e * 243 ^ q ≤ 256 ^ q := by
      rw [hq_eq, Nat.pow_add 243, Nat.pow_add 256]
      have hrest : 243 ^ (q - 14 * e) ≤ 256 ^ (q - 14 * e) :=
        Nat.pow_le_pow_left (by decide) _
      have hm := Nat.mul_le_mul h1 hrest
      have hL : (2 ^ e * 243 ^ (14 * e)) * 243 ^ (q - 14 * e) =
          2 ^ e * (243 ^ (14 * e) * 243 ^ (q - 14 * e)) := by ac_rfl
      rwa [← hL]
    exact Nat.le_trans (Nat.mul_le_mul_right (243 ^ q) h2M1_le) h2
  have hmul_lt := mul_heavyWords_lt_pow2 h2M1_pos hq1 h243_256
  let P := (HeavyWords (8 * q) (5 * q)).length
  have hP_pos : 1 ≤ P := heavyWords_nonempty_of_pos_s5c1 hq1
  have hGP_lt : M₁ * (P + 1) < 2 ^ (8 * q) := by
    have h1 : M₁ * (P + 1) ≤ (2 * M₁) * P := by
      have hP1 : P + 1 ≤ 2 * P := by omega
      have hm := Nat.mul_le_mul_left M₁ hP1
      have hR : M₁ * (2 * P) = (2 * M₁) * P := by ac_rfl
      rwa [hR] at hm
    exact Nat.lt_of_le_of_lt h1 hmul_lt
  have hdu := raw_monotone_growth_contraction_duality hn (fun t => M₁ * (t + 1))
    (fun a b hab => Nat.mul_le_mul_left M₁ (by omega)) (fun t _ => hlin t) hGP_lt
  rcases hdu with hev | ⟨t, ht, hoc, hcon, _⟩
  · exact Or.inl hev
  · exact Or.inr ⟨t, ht, hoc, hcon⟩

private theorem pow2_1128_helper_s5c1 {A B C D : Nat}
    (h1 : 13 * A ≤ 8 * C) (h2 : 14 * B ≤ 9 * D) :
    2 * (2 * A * B) ^ 3 ≤ (C * D) ^ 3 := by
  have h12 : (13 * A) * (14 * B) ≤ (8 * C) * (9 * D) := Nat.mul_le_mul h1 h2
  have h182 : 182 * (A * B) ≤ 72 * (C * D) := by
    have hL : (13 * A) * (14 * B) = 182 * (A * B) := by ac_rfl
    have hR : (8 * C) * (9 * D) = 72 * (C * D) := by ac_rfl
    rwa [hL, hR] at h12
  have h91 : 91 * (A * B) ≤ 36 * (C * D) := by omega
  have hcub := Nat.pow_le_pow_left h91 3
  rw [Nat.mul_pow 91, Nat.mul_pow 36] at hcub
  have h91_3 : 91 ^ 3 = 753571 := by decide
  have h36_3 : 36 ^ 3 = 46656 := by decide
  rw [h91_3, h36_3] at hcub
  have h2_8 : 2 * (2 * A * B) ^ 3 = 16 * (A * B) ^ 3 := by
    have h16 : (2 * A * B) ^ 3 = 8 * (A * B) ^ 3 := by
      have heq : 2 * A * B = 2 * (A * B) := by ac_rfl
      rw [heq, Nat.mul_pow]
    rw [h16]
    omega
  rw [h2_8]
  have hcmp1 : 46656 * 16 ≤ 753571 := by decide
  have hmul : 16 * (46656 * (C * D) ^ 3) ≤ 753571 * (C * D) ^ 3 := by
    have hL : 16 * (46656 * (C * D) ^ 3) = (46656 * 16) * (C * D) ^ 3 := by ac_rfl
    rw [hL]
    exact Nat.mul_le_mul_right ((C * D) ^ 3) hcmp1
  have hlt : 16 * (753571 * (A * B) ^ 3) ≤ 753571 * (C * D) ^ 3 :=
    Nat.le_trans (Nat.mul_le_mul_left 16 hcub) hmul
  have hL2 : 16 * (753571 * (A * B) ^ 3) = 753571 * (16 * (A * B) ^ 3) := by ac_rfl
  rw [hL2] at hlt
  exact Nat.le_of_mul_le_mul_left hlt (by decide : 0 < 753571)

private theorem heavyWords_23_base_helper_s5c1 {A B C D E F G : Nat}
    (hcore : 2 * (2 * A * B) ^ 3 ≤ (C * D) ^ 3)
    (hL_eq : (2 * A * B) ^ 3 * E = F)
    (hR_eq : (C * D) ^ 3 = G) :
    2 * F ≤ G * E := by
  have hm := Nat.mul_le_mul_left E hcore
  have hL1 : E * (2 * (2 * A * B) ^ 3) = 2 * ((2 * A * B) ^ 3 * E) := by ac_rfl
  rw [hL1, hL_eq, hR_eq, Nat.mul_comm E G] at hm
  exact hm

private theorem pow_2_376_528_helper_s5c1 (x : Nat) :
    (x * x ^ 212 * x ^ 163) ^ 3 * (x ^ 24) ^ 22 = (x ^ 24) ^ 69 := by
  have h212 : x ^ 212 = x ^ 188 * x ^ 24 := by
    rw [← Nat.pow_add x 188 24]
  have h188 : x * x ^ 24 * x ^ 163 = x ^ 188 := by
    rw [Nat.mul_assoc x (x ^ 24) (x ^ 163), ← Nat.pow_add x 24 163,
      Nat.mul_comm x (x ^ (24 + 163)), ← Nat.pow_succ x (24 + 163)]
  have hprod : x * x ^ 212 * x ^ 163 = (x ^ 47) ^ 4 * (x ^ 47) ^ 4 := by
    have h1 : x * x ^ 212 * x ^ 163 = x ^ 188 * x ^ 188 := by
      calc x * x ^ 212 * x ^ 163
          = x * (x ^ 188 * x ^ 24) * x ^ 163 := by rw [h212]
        _ = x ^ 188 * (x * x ^ 24 * x ^ 163) := by ac_rfl
        _ = x ^ 188 * x ^ 188 := by rw [h188]
    have h47 : x ^ 188 = (x ^ 47) ^ 4 := by rw [← Nat.pow_mul x 47 4]
    rw [h1, h47]
  have hcube : (x * x ^ 212 * x ^ 163) ^ 3 = (x ^ 24) ^ 47 := by
    rw [hprod, Nat.mul_pow, ← Nat.pow_mul (x ^ 47) 4 3,
      ← Nat.pow_add (x ^ 47) (4 * 3) (4 * 3), ← Nat.pow_mul x 47 (4 * 3 + 4 * 3),
      Nat.mul_comm 47 24, Nat.pow_mul x 24 47]
  rw [hcube, ← Nat.pow_add (x ^ 24) 47 22]

private theorem pow_256_69_split_s5c1 :
    (16777216 : Nat) ^ 23 = (2 ^ 212 * 2 ^ 163 * 2) * 2 ^ 176 := by
  have h16_256 : (16777216 : Nat) = 256 ^ 3 := by decide
  have h256 : (256 : Nat) = 2 ^ 8 := by decide
  have h212 : 2 ^ 212 = 16 * 256 ^ 26 := by
    have h4 : (16 : Nat) = 2 ^ 4 := by decide
    rw [h4, h256, ← Nat.pow_mul 2 8 26, ← Nat.pow_add 2 4 (8 * 26)]
  have h163 : 2 ^ 163 = 8 * 256 ^ 20 := by
    have h3 : (8 : Nat) = 2 ^ 3 := by decide
    rw [h3, h256, ← Nat.pow_mul 2 8 20, ← Nat.pow_add 2 3 (8 * 20)]
  have h176 : 2 ^ 176 = 256 ^ 22 := by
    rw [h256, ← Nat.pow_mul 2 8 22]
  have h256_1 : (16 * 8 * 2 : Nat) = 256 := by decide
  rw [h16_256, ← Nat.pow_mul 256 3 23, h212, h163, h176]

private theorem heavyWords_23_pow_bound_all_ge (k q : Nat) (hq : 3 * k ≤ q) :
    2 ^ k * 16777216 ^ (23 * q) ≤ 84375 ^ (23 * q) * 2 ^ (176 * q) := by
  have h13 : 13 * 2 ^ 212 ≤ 8 * 84375 ^ 13 := by decide
  have h14 : 14 * 2 ^ 163 ≤ 9 * 84375 ^ 10 := by decide
  have hcore := pow2_1128_helper_s5c1 h13 h14
  have h16 : (16777216 : Nat) = 2 ^ 24 := by decide
  have hL_eq : (2 * 2 ^ 212 * 2 ^ 163) ^ 3 * (2 ^ 24) ^ 22 = 16777216 ^ 69 := by
    rw [pow_2_376_528_helper_s5c1 2, ← h16]
  have hR_eq : (84375 ^ 13 * 84375 ^ 10) ^ 3 = 84375 ^ 69 := by
    rw [← Nat.pow_add 84375 13 10, ← Nat.pow_mul 84375 (13 + 10) 3]
  have hbase_3k : 2 ^ k * 16777216 ^ (23 * (3 * k)) ≤ 84375 ^ (23 * (3 * k)) * 2 ^ (176 * (3 * k)) := by
    have hbase : 2 * 16777216 ^ 69 ≤ 84375 ^ 69 * (2 ^ 24) ^ 22 :=
      heavyWords_23_base_helper_s5c1 hcore hL_eq hR_eq
    have hpow := Nat.pow_le_pow_left hbase k
    rw [Nat.mul_pow, Nat.mul_pow,
      ← Nat.pow_mul 16777216 69 k, ← Nat.pow_mul 84375 69 k,
      ← Nat.pow_mul (2 ^ 24) 22 k, ← Nat.pow_mul 2 24 (22 * k)] at hpow
    have h1 : 69 * k = 23 * (3 * k) := by omega
    have h2 : 24 * (22 * k) = 176 * (3 * k) := by omega
    rwa [h1, h2] at hpow
  have hstep1 : 16777216 ^ 23 ≤ 84375 ^ 23 * 2 ^ 176 := by
    have hmul12 := Nat.mul_le_mul h13 h14
    have hL_eq : (13 * 2 ^ 212) * (14 * 2 ^ 163) = 91 * (2 ^ 212 * 2 ^ 163 * 2) := by
      have h182 : 13 * 14 = 91 * 2 := by decide
      calc (13 * 2 ^ 212) * (14 * 2 ^ 163)
          = (13 * 14) * (2 ^ 212 * 2 ^ 163) := by ac_rfl
        _ = (91 * 2) * (2 ^ 212 * 2 ^ 163) := by rw [h182]
        _ = 91 * (2 ^ 212 * 2 ^ 163 * 2) := by ac_rfl
    have hR_eq : (8 * 84375 ^ 13) * (9 * 84375 ^ 10) = 72 * 84375 ^ 23 := by
      have h84p : 84375 ^ 13 * 84375 ^ 10 = 84375 ^ 23 := by rw [← Nat.pow_add]
      calc (8 * 84375 ^ 13) * (9 * 84375 ^ 10)
          = 72 * (84375 ^ 13 * 84375 ^ 10) := by ac_rfl
        _ = 72 * 84375 ^ 23 := by rw [h84p]
    rw [hL_eq, hR_eq] at hmul12
    have h72 : 72 * (2 ^ 212 * 2 ^ 163 * 2) ≤ 72 * 84375 ^ 23 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 72 ≤ 91)) hmul12
    have h376 : 2 ^ 212 * 2 ^ 163 * 2 ≤ 84375 ^ 23 :=
      Nat.le_of_mul_le_mul_left h72 (by decide : 0 < 72)
    have h16_23 : 16777216 ^ 23 = (2 ^ 212 * 2 ^ 163 * 2) * 2 ^ 176 :=
      pow_256_69_split_s5c1
    rw [h16_23]
    exact Nat.mul_le_mul_right (2 ^ 176) h376
  let rem := q - 3 * k
  have hq_eq : q = 3 * k + rem := by dsimp [rem]; omega
  have hrem := Nat.pow_le_pow_left hstep1 rem
  rw [Nat.mul_pow, ← Nat.pow_mul 16777216 23 rem, ← Nat.pow_mul 84375 23 rem,
    ← Nat.pow_mul 2 176 rem] at hrem
  have hmul := Nat.mul_le_mul hbase_3k hrem
  have hL : (2 ^ k * 16777216 ^ (23 * (3 * k))) * 16777216 ^ (23 * rem) =
      2 ^ k * 16777216 ^ (23 * q) := by
    have hsum : 23 * (3 * k) + 23 * rem = 23 * q := by rw [hq_eq]; omega
    rw [Nat.mul_assoc, ← Nat.pow_add 16777216 (23 * (3 * k)) (23 * rem), hsum]
  have hR : (84375 ^ (23 * (3 * k)) * 2 ^ (176 * (3 * k))) * (84375 ^ (23 * rem) * 2 ^ (176 * rem)) =
      84375 ^ (23 * q) * 2 ^ (176 * q) := by
    have hsum1 : 23 * (3 * k) + 23 * rem = 23 * q := by rw [hq_eq]; omega
    have hsum2 : 176 * (3 * k) + 176 * rem = 176 * q := by rw [hq_eq]; omega
    calc (84375 ^ (23 * (3 * k)) * 2 ^ (176 * (3 * k))) * (84375 ^ (23 * rem) * 2 ^ (176 * rem))
        = (84375 ^ (23 * (3 * k)) * 84375 ^ (23 * rem)) * (2 ^ (176 * (3 * k)) * 2 ^ (176 * rem)) := by ac_rfl
      _ = 84375 ^ (23 * q) * 2 ^ (176 * q) := by
          rw [← Nat.pow_add 84375, ← Nat.pow_add 2, hsum1, hsum2]
  rwa [hL, hR] at hmul

/-- **S5-C1.2b (`O(t^{23/22})` Superlinear Growth Duality)**:
    Since `23 / 22 ≈ 1.04545 < 1 / H₂(5/8) ≈ 1.04774` (pure `Nat`: `2^376 ≤ 84375^23`),
    for every `1 ≤ n`, `1 ≤ M₁` with `∀ t : Nat, (iterT t n) ^ 22 ≤ M₁ ^ 22 * (t + 1) ^ 23`,
    and EVERY `q ≥ 42 * max 1 (len2 (2 ^ 23 * M₁ ^ 22))`:
    either `EventuallyPeriodicParity n`, or there exists `t ≤ (HeavyWords (8 * q) (5 * q)).length`
    with `oddCount (8 * q) (iterT t n) < 5 * q` and
    `256 ^ q * (iterT (t + 8 * q) n + 1) ≤ 243 ^ q * (iterT t n + 8 ^ q)`. -/
theorem pow23_22_growth_all_scale_contraction_duality
    {n M₁ : Nat} (hn : 1 ≤ n) (hM1 : 1 ≤ M₁)
    (hgrow : ∀ t : Nat, (iterT t n) ^ 22 ≤ M₁ ^ 22 * (t + 1) ^ 23) :
    ∀ q : Nat, 42 * max 1 (len2 (2 ^ 23 * M₁ ^ 22)) ≤ q →
      EventuallyPeriodicParity n ∨
        ∃ t : Nat, t ≤ (HeavyWords (8 * q) (5 * q)).length ∧
          oddCount (8 * q) (iterT t n) < 5 * q ∧
          256 ^ q * (iterT (t + 8 * q) n + 1) ≤ 243 ^ q * (iterT t n + 8 ^ q) := by
  intro q hq_ge
  let r₀ := max 1 (len2 (2 ^ 23 * M₁ ^ 22))
  let k := 14 * r₀
  have hr0_1 : 1 ≤ r₀ := Nat.le_max_left _ _
  have hk_3q : 3 * k ≤ q := by dsimp [k, r₀] at hq_ge ⊢; omega
  have hq1 : 1 ≤ q := by dsimp [k] at hk_3q; omega
  let P := (HeavyWords (8 * q) (5 * q)).length
  have hP_pos : 1 ≤ P := heavyWords_nonempty_of_pos_s5c1 hq1
  have hC_pos : 1 ≤ 2 ^ 23 * M₁ ^ 22 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hC_lt : 2 ^ 23 * M₁ ^ 22 < 2 ^ k := by
    have hlt := (pow2_len2_bounds hC_pos).2.2
    have hle : len2 (2 ^ 23 * M₁ ^ 22) ≤ k := by
      have h1 : len2 (2 ^ 23 * M₁ ^ 22) ≤ r₀ := Nat.le_max_right 1 (len2 (2 ^ 23 * M₁ ^ 22))
      dsimp [k]; exact Nat.le_trans h1 (by omega)
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle)
  have hP23_lt : M₁ ^ 22 * (P + 1) ^ 23 < 2 ^ k * P ^ 23 := by
    have hP1 : P + 1 ≤ 2 * P := by omega
    have h1 : M₁ ^ 22 * (P + 1) ^ 23 ≤ (2 ^ 23 * M₁ ^ 22) * P ^ 23 := by
      have hp := Nat.pow_le_pow_left hP1 23
      rw [Nat.mul_pow] at hp
      have hm := Nat.mul_le_mul_left (M₁ ^ 22) hp
      have hR : M₁ ^ 22 * (2 ^ 23 * P ^ 23) = (2 ^ 23 * M₁ ^ 22) * P ^ 23 := by ac_rfl
      rwa [hR] at hm
    have h2 : (2 ^ 23 * M₁ ^ 22) * P ^ 23 < 2 ^ k * P ^ 23 :=
      Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos hP_pos)
    exact Nat.lt_of_le_of_lt h1 h2
  have h84_pos : 0 < 84375 ^ (23 * q) := Nat.pow_pos (by decide)
  have hmul := Nat.mul_lt_mul_of_pos_left hP23_lt h84_pos
  have hhw23 : 84375 ^ (23 * q) * P ^ 23 ≤ 16777216 ^ (23 * q) := by
    have h1 := Nat.pow_le_pow_left (heavyWords_35_bound q) 23
    rw [Nat.mul_pow, ← Nat.pow_mul 84375 q 23, ← Nat.pow_mul 16777216 q 23, Nat.mul_comm q 23] at h1
    exact h1
  have hgap := heavyWords_23_pow_bound_all_ge k q hk_3q
  have hL_eq : 84375 ^ (23 * q) * (2 ^ k * P ^ 23) = 2 ^ k * (84375 ^ (23 * q) * P ^ 23) := by ac_rfl
  have h1 : 2 ^ k * (84375 ^ (23 * q) * P ^ 23) ≤ 2 ^ k * 16777216 ^ (23 * q) :=
    Nat.mul_le_mul_left (2 ^ k) hhw23
  have hR_eq : 84375 ^ (23 * q) * 2 ^ (176 * q) = 84375 ^ (23 * q) * (2 ^ (8 * q)) ^ 22 := by
    rw [← Nat.pow_mul 2 (8 * q) 22]
    have heq : 8 * q * 22 = 176 * q := by omega
    rw [heq]
  have hfull : 84375 ^ (23 * q) * (M₁ ^ 22 * (P + 1) ^ 23) <
      84375 ^ (23 * q) * (2 ^ (8 * q)) ^ 22 := by
    refine Nat.lt_of_lt_of_le hmul ?_
    rw [hL_eq, ← hR_eq]
    exact Nat.le_trans h1 hgap
  have hpow_lt : M₁ ^ 22 * (P + 1) ^ 23 < (2 ^ (8 * q)) ^ 22 :=
    Nat.lt_of_mul_lt_mul_left hfull
  have hlt : ∀ t : Nat, t ≤ P → iterT t n < 2 ^ (8 * q) := by
    intro t ht
    have h1 := hgrow t
    have h2 : M₁ ^ 22 * (t + 1) ^ 23 ≤ M₁ ^ 22 * (P + 1) ^ 23 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 23)
    exact lt_of_pow_lt_pow_left_s5c1 (Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hpow_lt)
  rcases raw_prefix_shannon_contraction_duality hn hlt with hev | ⟨t, ht, hoc, hcon, _⟩
  · exact Or.inl hev
  · exact Or.inr ⟨t, ht, hoc, hcon⟩

-- ============================================================================
-- Section 4: S5-C1.3 — Universal `(r/s, u/v)` Growth–Slope Duality Law
-- ============================================================================

private theorem filter_length_mul_le_sumUpTo_s5c1 (p : Nat → Bool) (f : Nat → Nat) (C N : Nat)
    (h : ∀ w : Nat, w < N → p w = true → C ≤ f w) :
    C * ((List.range N).filter p).length ≤ sumUpTo f N := by
  induction N with
  | zero => simp [sumUpTo]
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    have ih' := ih (fun w hw => h w (by omega))
    simp only [sumUpTo]
    cases hp : p N
    · have hlen0 : ([N].filter p).length = 0 := by simp [List.filter_cons, hp]
      rw [hlen0, Nat.add_zero]
      omega
    · have hlen1 : ([N].filter p).length = 1 := by simp [List.filter_cons, hp]
      rw [hlen1, Nat.mul_add, Nat.mul_one]
      have hN := h N (by omega) hp
      omega

/-- **S5-C1.3a (General `(r, s)` Pure-`Nat` Shannon Upper Bound)**:
    For all `1 ≤ r`, `r < s`, `s ≤ 2 * r`, and `q : Nat`:
    `((s - r) ^ (s - r) * r ^ r) ^ q * (HeavyWords (s * q) (r * q)).length ≤ (s ^ s) ^ q`. -/
theorem general_ratio_shannon_heavyWords_bound
    (r s q : Nat) (hr : 1 ≤ r) (hrs : r < s) (hs2r : s ≤ 2 * r) :
    ((s - r) ^ (s - r) * r ^ r) ^ q * (HeavyWords (s * q) (r * q)).length ≤ (s ^ s) ^ q := by
  have _ := hr
  let a := s - r
  let b := r
  have hab_sum : a + b = s := by dsimp [a, b]; omega
  have hab_le : a ≤ b := by dsimp [a, b]; omega
  have hC_eq : (a ^ a * b ^ b) ^ q = a ^ (a * q) * b ^ (b * q) := by
    rw [Nat.mul_pow, ← Nat.pow_mul a a q, ← Nat.pow_mul b b q]
  have hS_eq : (s ^ s) ^ q = (a + b) ^ (s * q) := by
    rw [hab_sum, ← Nat.pow_mul s s q]
  change (a ^ a * b ^ b) ^ q * (HeavyWords (s * q) (r * q)).length ≤ (s ^ s) ^ q
  rw [hC_eq, hS_eq, ← binomial_weight_sum a b (s * q)]
  unfold HeavyWords
  apply filter_length_mul_le_sumUpTo_s5c1
  intro w hw hp
  have hs : r * q ≤ hammingWeight w := by simpa using hp
  have hle : hammingWeight w ≤ s * q := hammingWeight_le_of_lt_pow2 (s * q) w hw
  let d := hammingWeight w - r * q
  have ha_eq : a * q = (s * q - hammingWeight w) + d := by
    have hmul_sub : a * q = s * q - r * q := by
      dsimp [a]
      rw [Nat.mul_sub_right_distrib]
    dsimp [d]
    omega
  have hb_eq : hammingWeight w = b * q + d := by dsimp [b, d]; omega
  rw [ha_eq, Nat.pow_add a (s * q - hammingWeight w) d, hb_eq, Nat.pow_add b (b * q) d]
  have hd_le : a ^ d ≤ b ^ d := Nat.pow_le_pow_left hab_le d
  have hmul : a ^ (s * q - (b * q + d)) * a ^ d * b ^ (b * q) ≤
      a ^ (s * q - (b * q + d)) * b ^ d * b ^ (b * q) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd_le)
  have hR : a ^ (s * q - (b * q + d)) * b ^ d * b ^ (b * q) =
      a ^ (s * q - (b * q + d)) * (b ^ (b * q) * b ^ d) := by ac_rfl
  exact Nat.le_trans hmul (by rw [hR]; exact Nat.le_refl _)

private theorem heavyWords_general_nonempty {r s q : Nat} (hrs : r ≤ s) :
    1 ≤ (HeavyWords (s * q) (r * q)).length := by
  let L := s * q
  let w := 2 ^ L - 1
  have hL_pos : 1 ≤ 2 ^ L := Nat.pow_pos (by decide)
  have hw_lt : w < 2 ^ L := by dsimp [w]; omega
  have hwt_all : ∀ k : Nat, hammingWeight (2 ^ k - 1) = k := by
    intro k
    induction k with
    | zero => simp [hammingWeight_zero]
    | succ k ih =>
      have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      have heq : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
        rw [Nat.pow_succ]; omega
      rw [heq, hammingWeight_two_mul_add_one, ih]
  have hw_mem : w ∈ HeavyWords L (r * q) := by
    rw [mem_heavyWords_iff_s5c1]
    refine ⟨hw_lt, ?_⟩
    dsimp [w]
    rw [hwt_all L]
    exact Nat.mul_le_mul_right q hrs
  cases hlist : HeavyWords L (r * q) with
  | nil => rw [hlist] at hw_mem; simp at hw_mem
  | cons _ _ => simp

/-- **S5-C1.3b (Universal Growth–Contraction Duality Law for Arbitrary `r/s` and `u/v`)**:
    Suppose `1 ≤ r < s ≤ 2 * r`, `1 ≤ u`, `1 ≤ v`, and the Shannon duality condition holds:
      `(s ^ s) ^ u < ((s - r) ^ (s - r) * r ^ r) ^ u * 2 ^ (s * v)` (i.e. `u / v < 1 / H₂(r / s)`).
    Then for every `1 ≤ n`, `1 ≤ M₁` with `∀ t : Nat, (iterT t n) ^ v ≤ M₁ ^ v * (t + 1) ^ u`,
    setting `q₀ := M₁ ^ v * 2 ^ u * (s ^ s) ^ u + 1`, for EVERY `q ≥ q₀`:
    either `EventuallyPeriodicParity n`, or there exists `t ≤ (HeavyWords (s * q) (r * q)).length`
    with `oddCount (s * q) (iterT t n) < r * q` and
      `2 ^ (s * q) * (iterT (t + s * q) n + 1) ≤ 3 ^ (r * q) * (iterT t n + 2 ^ ((s - r) * q))`. -/
theorem universal_growth_contraction_duality
    {n M₁ r s u v : Nat} (hn : 1 ≤ n) (hM1 : 1 ≤ M₁)
    (hr : 1 ≤ r) (hrs : r < s) (hs2r : s ≤ 2 * r) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hdual : (s ^ s) ^ u < ((s - r) ^ (s - r) * r ^ r) ^ u * 2 ^ (s * v))
    (hgrow : ∀ t : Nat, (iterT t n) ^ v ≤ M₁ ^ v * (t + 1) ^ u) :
    ∀ q : Nat, M₁ ^ v * 2 ^ u * (s ^ s) ^ u + 1 ≤ q →
      EventuallyPeriodicParity n ∨
        ∃ t : Nat, t ≤ (HeavyWords (s * q) (r * q)).length ∧
          oddCount (s * q) (iterT t n) < r * q ∧
          2 ^ (s * q) * (iterT (t + s * q) n + 1) ≤
            3 ^ (r * q) * (iterT t n + 2 ^ ((s - r) * q)) := by
  intro q hq_ge
  have _ := hu
  have _ := hv
  let A0 := (s - r) ^ (s - r) * r ^ r
  let B := (s ^ s) ^ u
  let D := A0 ^ u * 2 ^ (s * v)
  let K := M₁ ^ v * 2 ^ u
  have hA0_pos : 1 ≤ A0 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hB_pos : 1 ≤ B := Nat.pow_pos (Nat.pow_pos (by omega))
  have hK_pos : 1 ≤ K := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide))
  have hBD : B + 1 ≤ D := by dsimp [B, D, A0]; exact hdual
  have hKB_lt_q : K * B < q := by dsimp [K, B]; omega
  have hKB_pow : K * B ^ q < D ^ q := by
    have h1 : (K * B) * B ^ q < q * B ^ q :=
      Nat.mul_lt_mul_of_pos_right hKB_lt_q (Nat.pow_pos hB_pos)
    have h2 : q * B ^ q ≤ B * (B + 1) ^ q := pow_succ_linear_dominates B q
    have h3 : B * (B + 1) ^ q ≤ B * D ^ q :=
      Nat.mul_le_mul_left B (Nat.pow_le_pow_left hBD q)
    have hL : (K * B) * B ^ q = B * (K * B ^ q) := by ac_rfl
    have hfull : B * (K * B ^ q) < B * D ^ q :=
      Nat.lt_of_lt_of_le (by rwa [← hL]) (Nat.le_trans h2 h3)
    exact Nat.lt_of_mul_lt_mul_left hfull
  let S := HeavyWords (s * q) (r * q)
  let P := S.length
  have hP_pos : 1 ≤ P := heavyWords_general_nonempty (by omega : r ≤ s)
  have hP1 : P + 1 ≤ 2 * P := by omega
  have hMP_le : M₁ ^ v * (P + 1) ^ u ≤ K * P ^ u := by
    have hp := Nat.pow_le_pow_left hP1 u
    rw [Nat.mul_pow] at hp
    have hm := Nat.mul_le_mul_left (M₁ ^ v) hp
    have hR : M₁ ^ v * (2 ^ u * P ^ u) = K * P ^ u := by dsimp [K]; ac_rfl
    rwa [hR] at hm
  have hsh := general_ratio_shannon_heavyWords_bound r s q hr hrs hs2r
  have hsh_u : (A0 ^ u) ^ q * P ^ u ≤ B ^ q := by
    have hp := Nat.pow_le_pow_left hsh u
    rw [Nat.mul_pow, ← Nat.pow_mul A0 q u, Nat.mul_comm q u, Nat.pow_mul A0 u q,
      ← Nat.pow_mul (s ^ s) q u, Nat.mul_comm q u, Nat.pow_mul (s ^ s) u q] at hp
    exact hp
  have hAu_pos : 0 < (A0 ^ u) ^ q := Nat.pow_pos (Nat.pow_pos hA0_pos)
  have hpow_lt : M₁ ^ v * (P + 1) ^ u < (2 ^ (s * q)) ^ v := by
    have hm1 : (A0 ^ u) ^ q * (M₁ ^ v * (P + 1) ^ u) ≤ (A0 ^ u) ^ q * (K * P ^ u) :=
      Nat.mul_le_mul_left _ hMP_le
    have hm2 : (A0 ^ u) ^ q * (K * P ^ u) ≤ K * B ^ q := by
      have hL : (A0 ^ u) ^ q * (K * P ^ u) = K * ((A0 ^ u) ^ q * P ^ u) := by ac_rfl
      rw [hL]
      exact Nat.mul_le_mul_left K hsh_u
    have hD_eq : D ^ q = (A0 ^ u) ^ q * (2 ^ (s * q)) ^ v := by
      dsimp [D]
      rw [Nat.mul_pow, ← Nat.pow_mul 2 (s * v) q, ← Nat.pow_mul 2 (s * q) v]
      have hexp : s * v * q = s * q * v := by ac_rfl
      rw [hexp]
    have hfull : (A0 ^ u) ^ q * (M₁ ^ v * (P + 1) ^ u) < (A0 ^ u) ^ q * (2 ^ (s * q)) ^ v := by
      rw [← hD_eq]
      exact Nat.lt_of_le_of_lt (Nat.le_trans hm1 hm2) hKB_pow
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hlt : ∀ t : Nat, t ≤ P → iterT t n < 2 ^ (s * q) := by
    intro t ht
    have h1 := hgrow t
    have h2 : M₁ ^ v * (t + 1) ^ u ≤ M₁ ^ v * (P + 1) ^ u :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) u)
    exact lt_of_pow_lt_pow_left_s5c1 (Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hpow_lt)
  by_cases hall : ∀ t : Nat, t ≤ P → bitPack (s * q) t n ∈ S
  · left
    obtain ⟨t₁, t₂, ht12, ht2_le, hpack⟩ :=
      list_pigeonhole_nat_s5c1 P S (fun t => bitPack (s * q) t n) (Nat.le_refl _) hall
    exact evPer_of_bitPack_collision_s5c1 ht12 (hlt t₁ (by omega)) (hlt t₂ ht2_le) hpack
  · right
    have hex : ∃ t : Nat, t ≤ P ∧ bitPack (s * q) t n ∉ S := by
      exact Classical.byContradiction fun hne => hall fun t ht =>
        Classical.byContradiction fun hmem => hne ⟨t, ht, hmem⟩
    rcases hex with ⟨t, ht_le, hnotmem⟩
    have hoc_lt : oddCount (s * q) (iterT t n) < r * q := by
      by_cases hge : r * q ≤ oddCount (s * q) (iterT t n)
      · exfalso
        apply hnotmem
        dsimp only [S]
        rw [mem_heavyWords_iff_s5c1]
        refine ⟨bitPack_lt_pow2 (s * q) t n, ?_⟩
        rw [hammingWeight_bitPack_eq_oddCount]
        exact hge
      · omega
    let Sodd := oddCount (s * q) (iterT t n)
    have hSodd_le : Sodd ≤ r * q := by dsimp [Sodd]; omega
    have henv := (iterT_sharp_pow32_envelope (s * q) (iterT_pos t hn)).2.1
    have hstep_eq : iterT (s * q) (iterT t n) = iterT (t + s * q) n := by
      rw [← iterT_add t (s * q) n]
    rw [hstep_eq] at henv
    have h3_le : 3 ^ Sodd ≤ 3 ^ (r * q) :=
      Nat.pow_le_pow_right (by decide : 0 < 3) hSodd_le
    have hcorr_le : 3 ^ Sodd * 2 ^ (s * q - Sodd) ≤ 3 ^ (r * q) * 2 ^ ((s - r) * q) := by
      have hexp : s * q - Sodd = (r * q - Sodd) + (s - r) * q := by
        have hsr : s * q - r * q = (s - r) * q := by rw [Nat.mul_sub_right_distrib]
        have hr_le_s : r * q ≤ s * q := Nat.mul_le_mul_right q (by omega)
        omega
      rw [hexp, Nat.pow_add 2 (r * q - Sodd) ((s - r) * q)]
      have h2le3 : 2 ^ (r * q - Sodd) ≤ 3 ^ (r * q - Sodd) := pow2_le_pow3_s5c1 _
      have hmul : 3 ^ Sodd * (2 ^ (r * q - Sodd) * 2 ^ ((s - r) * q)) ≤
          3 ^ Sodd * (3 ^ (r * q - Sodd) * 2 ^ ((s - r) * q)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2le3)
      have hR : 3 ^ Sodd * (3 ^ (r * q - Sodd) * 2 ^ ((s - r) * q)) =
          3 ^ (r * q) * 2 ^ ((s - r) * q) := by
        have hadd : Sodd + (r * q - Sodd) = r * q := by omega
        rw [← Nat.mul_assoc, ← Nat.pow_add 3 Sodd (r * q - Sodd), hadd]
      exact Nat.le_trans hmul (by rw [hR]; exact Nat.le_refl _)
    refine ⟨t, ht_le, hoc_lt, ?_⟩
    have h1 : 2 ^ (s * q) * (iterT (t + s * q) n + 1) ≤
        3 ^ Sodd * iterT t n + 3 ^ Sodd * 2 ^ (s * q - Sodd) := by
      calc 2 ^ (s * q) * (iterT (t + s * q) n + 1)
          ≤ 3 ^ Sodd * (iterT t n + 2 ^ (s * q - Sodd)) := henv
        _ = 3 ^ Sodd * iterT t n + 3 ^ Sodd * 2 ^ (s * q - Sodd) := Nat.mul_add _ _ _
    have h2 : 3 ^ Sodd * iterT t n + 3 ^ Sodd * 2 ^ (s * q - Sodd) ≤
        3 ^ (r * q) * iterT t n + 3 ^ (r * q) * 2 ^ ((s - r) * q) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h3_le) hcorr_le
    calc 2 ^ (s * q) * (iterT (t + s * q) n + 1)
        ≤ 3 ^ (r * q) * iterT t n + 3 ^ (r * q) * 2 ^ ((s - r) * q) := Nat.le_trans h1 h2
      _ = 3 ^ (r * q) * (iterT t n + 2 ^ ((s - r) * q)) := (Nat.mul_add _ _ _).symm

-- ============================================================================
-- Section 5: S5-C1.4 — Touchstone Validations & Phase-Transition Verification
-- ============================================================================

private theorem hammingWeight_bit_complement (L w : Nat) (hw : w < 2 ^ L) :
    hammingWeight (2 ^ L - 1 - w) = L - hammingWeight w := by
  induction L generalizing w with
  | zero =>
    have hw0 : w = 0 := by simp at hw; omega
    subst hw0
    simp [hammingWeight_zero]
  | succ L ih =>
    have hpow : 1 ≤ 2 ^ L := Nat.pow_pos (by decide)
    have hdiv : w / 2 < 2 ^ L := by
      rw [Nat.pow_succ] at hw
      omega
    have hih := ih (w / 2) hdiv
    have hwt_le : hammingWeight (w / 2) ≤ L := hammingWeight_le_of_lt_pow2 L (w / 2) hdiv
    have h2L : 2 ^ (L + 1) - 1 = 2 * (2 ^ L - 1) + 1 := by
      rw [Nat.pow_succ]; omega
    by_cases hmod : w % 2 = 0
    · have hw2 : w = 2 * (w / 2) := by omega
      have hcomp : 2 ^ (L + 1) - 1 - w = 2 * (2 ^ L - 1 - w / 2) + 1 := by
        rw [h2L, hw2]; omega
      have hwt_w : hammingWeight w = hammingWeight (w / 2) := by
        have h := hammingWeight_two_mul (w / 2)
        rwa [← hw2] at h
      rw [hcomp, hammingWeight_two_mul_add_one, hih, hwt_w]
      omega
    · have hw2 : w = 2 * (w / 2) + 1 := by omega
      have hcomp : 2 ^ (L + 1) - 1 - w = 2 * (2 ^ L - 1 - w / 2) := by
        rw [h2L, hw2]; omega
      have hwt_w : hammingWeight w = hammingWeight (w / 2) + 1 := by
        have h := hammingWeight_two_mul_add_one (w / 2)
        rwa [← hw2] at h
      rw [hcomp, hammingWeight_two_mul, hih, hwt_w]
      omega

private theorem nodup_filter_s5c1 {α : Type} (p : α → Bool) :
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

private theorem nodup_map_s5c1 {α β : Type} (f : α → β)
    (hinj : ∀ x y : α, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup := by
  intro xs hnd
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd
    rw [List.map_cons, List.Nodup, List.pairwise_cons]
    refine ⟨fun y hy heq => ?_, ih hnd.2⟩
    rcases List.mem_map.mp hy with ⟨x', hx', rfl⟩
    exact hnd.1 x' hx' (hinj x x' heq)

private theorem nodup_subset_length_le_s5c1 :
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
      filter_length_lt_of_mem_s5c1 p ys x hx_mem (by simp [p])
    have hsub' : ∀ z : Nat, z ∈ xs → z ∈ ys' := by
      intro z hz
      have hne : x ≠ z := hnd.1 z hz
      have hpt : p z = true := by simp [p, Ne.symm hne]
      exact mem_filter_of_mem_s5c1 p ys z (hsub z (List.mem_cons_of_mem _ hz)) hpt
    have hle := ih ys' hnd.2 hsub'
    simp only [List.length_cons]
    omega

private theorem filter_split_length_s5c1 (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hpx : p x <;> simp [hpx] <;> omega

private theorem filter_comp_nodup_s5c1 {L : Nat} {xs : List Nat}
    (hnd : xs.Nodup) (hlt : ∀ w ∈ xs, w < 2 ^ L) :
    (xs.map (fun w => 2 ^ L - 1 - w)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd
    rw [List.map_cons, List.Nodup, List.pairwise_cons]
    have hx_lt : x < 2 ^ L := hlt x (List.mem_cons_self _ _)
    refine ⟨fun y hy heq => ?_, ih hnd.2 (fun z hz => hlt z (List.mem_cons_of_mem _ hz))⟩
    rcases List.mem_map.mp hy with ⟨x', hx', rfl⟩
    have hx'_lt : x' < 2 ^ L := hlt x' (List.mem_cons_of_mem _ hx')
    have hxx' : x = x' := by omega
    exact hnd.1 x' hx' hxx'

/-- **S5-C1.4 (Touchstone Separations & Phase-Transition Verification)**:
    1. `n = 1, q = 1`: `oddCount 8 1 < 5` and `256 * (iterT 8 1 + 1) ≤ 243 * (1 + 8)`.
    2. `TMinus` on `1, 5, 17`: periodic cycles with `5 ≤ oddCountMinus 8 (iterTMinus t 5)`
       for all `t < 3` (proving the `EventuallyPeriodicParity` disjunct is indispensable).
    3. `T5` (`5n+1`) phase transition: contraction `5^r < 2^s` forces `2*r < s`,
       where bit-complement covering proves `2 ^ (s * q - 1) ≤ (HeavyWords (s * q) (r * q)).length`.
    4. `2 ^ 8 < 5 ^ 5`, `oddCount5 50 7 = 29`, and `100000 * 2 ^ 50 < 5 ^ 29`. -/
theorem s5_c1_touchstone_separations :
    (oddCount 8 1 < 5 ∧ 256 * (iterT 8 1 + 1) ≤ 243 * (1 + 8)) ∧
    (iterTMinus 1 1 = 1 ∧ iterTMinus 3 5 = 5 ∧ iterTMinus 11 17 = 17 ∧
      (∀ t : Nat, t < 3 → 5 ≤ oddCountMinus 8 (iterTMinus t 5))) ∧
    (∀ r s q : Nat, 1 ≤ q → 5 ^ r < 2 ^ s → 2 * r < s ∧
      2 ^ (s * q - 1) ≤ (HeavyWords (s * q) (r * q)).length) ∧
    (2 ^ 8 < 5 ^ 5 ∧ oddCount5 50 7 = 29 ∧ 100000 * 2 ^ 50 < 5 ^ 29) := by
  refine ⟨by decide, ⟨by decide, TMinus_cycle_5, TMinus_cycle_17, ?_⟩, ?_,
    ⟨by decide, five_n_plus_1_seven_growth_witness.1, five_n_plus_1_seven_growth_witness.2⟩⟩
  · intro t ht
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> decide
  · intro r s q hq h52
    have h4le5 : 2 ^ (2 * r) ≤ 5 ^ r := by
      have h4 : 2 ^ 2 ≤ 5 := by decide
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left h4 r
    have h2lt : 2 ^ (2 * r) < 2 ^ s := Nat.lt_of_le_of_lt h4le5 h52
    have hrs : 2 * r < s := by
      by_cases hge : s ≤ 2 * r
      · exfalso
        have hpow : 2 ^ s ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by decide : 0 < 2) hge
        omega
      · omega
    refine ⟨hrs, ?_⟩
    let L := s * q
    let t := r * q
    have hL_pos : 1 ≤ L := by
      have hs1 : 1 ≤ s := by omega
      dsimp [L]
      exact Nat.mul_pos hs1 hq
    have h2t_le_L : 2 * t ≤ L := by
      dsimp [L, t]
      have h1 : 2 * (r * q) = (2 * r) * q := by ac_rfl
      rw [h1]
      exact Nat.mul_le_mul_right q (by omega)
    let p : Nat → Bool := fun w => decide (t ≤ hammingWeight w)
    let xs := List.range (2 ^ L)
    let xsHeavy := xs.filter p
    let xsLight := xs.filter (fun w => !p w)
    have hsplit : xsHeavy.length + xsLight.length = 2 ^ L := by
      dsimp [xsHeavy, xsLight]
      rw [filter_split_length_s5c1 p xs]
      simp [xs]
    have hlight_nd : xsLight.Nodup :=
      nodup_filter_s5c1 (fun w => !p w) (List.nodup_range (n := 2 ^ L))
    have hlight_lt : ∀ w ∈ xsLight, w < 2 ^ L := by
      intro w hw
      dsimp [xsLight, xs] at hw
      rw [List.mem_filter, List.mem_range] at hw
      exact hw.1
    let mapped := xsLight.map (fun w => 2 ^ L - 1 - w)
    have hmap_nd : mapped.Nodup := filter_comp_nodup_s5c1 hlight_nd hlight_lt
    have hmap_sub : ∀ y : Nat, y ∈ mapped → y ∈ xsHeavy := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨w, hw, rfl⟩
      have hw_lt : w < 2 ^ L := hlight_lt w hw
      have hwp : p w = false := by
        dsimp [xsLight] at hw
        rw [List.mem_filter] at hw
        simpa using hw.2
      have hwt_lt : hammingWeight w < t := by
        dsimp [p] at hwp
        by_cases hge : t ≤ hammingWeight w
        · have htrue : decide (t ≤ hammingWeight w) = true := decide_eq_true hge
          rw [htrue] at hwp
          contradiction
        · omega
      have hcomp_wt : t ≤ hammingWeight (2 ^ L - 1 - w) := by
        rw [hammingWeight_bit_complement L w hw_lt]
        omega
      dsimp [xsHeavy, xs]
      rw [List.mem_filter, List.mem_range]
      refine ⟨by omega, ?_⟩
      dsimp [p]
      exact decide_eq_true hcomp_wt
    have hlight_le_heavy : xsLight.length ≤ xsHeavy.length := by
      have hlen : mapped.length = xsLight.length := List.length_map _ _
      rw [← hlen]
      exact nodup_subset_length_le_s5c1 mapped xsHeavy hmap_nd hmap_sub
    have h2L_le : 2 ^ L ≤ 2 * xsHeavy.length := by omega
    have hL_eq : L = (L - 1) + 1 := by omega
    have h2L_eq : 2 ^ L = 2 * 2 ^ (L - 1) := by
      have h : 2 * 2 ^ (L - 1) = 2 ^ ((L - 1) + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [h, ← hL_eq]
    rw [h2L_eq] at h2L_le
    change 2 ^ (L - 1) ≤ (HeavyWords L t).length
    have heq_heavy : HeavyWords L t = xsHeavy := rfl
    rw [heq_heavy]
    omega

end CollatzResearch
