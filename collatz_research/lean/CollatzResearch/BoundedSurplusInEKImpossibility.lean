import CollatzResearch.BernsteinCriticalSlopeExclusion
import CollatzResearch.StewartSparsityRepulsionAndOrbitMinimumInEK
import CollatzResearch.CarryConservationAndHalf1Flow

/-!
# Stage 4 — Module 65 (`S4-C1`): Shannon Binomial Entropy × `bitPack` 2-Adic Collision

Pure `Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorryAx`, zero `native_decide`):
1. **Shared Shannon / `bitPack` Pure-`Nat` Infrastructure**:
   - `HeavyWords`, `sumUpTo`, `shannonQ`, `KCol`, `KBreak`
   - `bitPack_lt_pow2`, `hammingWeight_bitPack_eq_oddCount`, `hammingWeight_le_of_lt_pow2`
   - `binomial_weight_sum`, `heavyWords_35_bound`, `heavyWords_5_lt_4_pow2`, `mul_heavyWords_lt_pow2`
   - `pow_succ_linear_dominates`
2. **S4-C1a (Bounded-Surplus `InEK` Impossibility & No-Go #3 Bypass)**:
   - `bounded_surplus_InEK_impossible`
   - `bounded_surplus_InEK_finite_collision`
   - `bounded_surplus_InEK_breakthrough`
   - `orbit_minimum_InEK_breakthrough`
   - `half1_nogo3_violates_bounded_surplus`
3. **S4-C1b (Unconditional Critical-Slope Bounded-Deviation Exclusion & Five-Fold Litmus)**:
   - `unconditional_bounded_deviation_evPer_and_bounded`
   - `unconditional_origin_bounded_deviation_evPer`
   - `five_fold_litmus_S4_C1`
   - `T5`, `iterT5`, `parity5`, `oddCount5`, `five_n_plus_1_seven_growth_witness`
-/

namespace CollatzResearch

-- ============================================================================
-- Section 1: Shared Pure-Nat Shannon / bitPack Infrastructure
-- ============================================================================

/-- All `L`-bit words `< 2^L` with Hamming weight `≥ s`. -/
def HeavyWords (L s : Nat) : List Nat :=
  (List.range (2 ^ L)).filter (fun w => decide (s ≤ hammingWeight w))

/-- Pure-`Nat` finite prefix sum `∑_{u < N} f u`. -/
def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

/-- Explicit Shannon parameter `q ≥ 14` (and `≥ 1` unconditionally) from `(n, M₁, M₂)`. -/
def shannonQ (n M₁ M₂ : Nat) : Nat :=
  max (14 * len2 (max M₁ M₂)) ((len2 M₁ + len2 n + 8) / 8)

/-- Collision horizon `KCol(n₀, M₁) = P + 8*q`. -/
def KCol (n₀ M₁ : Nat) : Nat :=
  let q := shannonQ n₀ M₁ M₁
  (HeavyWords (8 * q) (5 * q)).length + 8 * q

/-- Unconditional `InEK`-exit breakthrough bound `KBreak(n₀, M₁)`. -/
def KBreak (n₀ M₁ : Nat) : Nat :=
  let q := shannonQ n₀ M₁ M₁
  let P := (HeavyWords (8 * q) (5 * q)).length
  max (P + 8 * q) (P + M₁ * P * 2 ^ P)

theorem bitPack_lt_pow2 (L t n : Nat) : bitPack L t n < 2 ^ L := by
  induction L generalizing t with
  | zero =>
    simp [bitPack]
  | succ L ih =>
    simp only [bitPack]
    have hp : parity t n ≤ 1 := by unfold parity; omega
    have hih := ih (t + 1)
    rw [Nat.pow_succ]
    omega

theorem hammingWeight_bitPack_eq_oddCount (L t n : Nat) :
    hammingWeight (bitPack L t n) = oddCount L (iterT t n) := by
  induction L generalizing t with
  | zero =>
    simp [bitPack, hammingWeight_zero, oddCount]
  | succ L ih =>
    simp only [bitPack]
    have hadd := oddCount_add 1 L (iterT t n)
    have h1L : 1 + L = L + 1 := Nat.add_comm 1 L
    rw [h1L, ← iterT_add t 1 n] at hadd
    have hoc1 : oddCount 1 (iterT t n) = parity t n := by
      simp [oddCount, parity, iterT]
    rw [hoc1] at hadd
    rw [hadd]
    have hih := ih (t + 1)
    by_cases hp0 : parity t n = 0
    · rw [hp0, Nat.zero_add, hammingWeight_two_mul, hih, Nat.zero_add]
    · have hp1 : parity t n = 1 := by unfold parity at hp0 ⊢; omega
      rw [hp1, Nat.add_comm 1 (2 * bitPack L (t + 1) n),
        hammingWeight_two_mul_add_one, hih, Nat.add_comm]

theorem hammingWeight_le_of_lt_pow2 (L w : Nat) (hw : w < 2 ^ L) :
    hammingWeight w ≤ L := by
  induction L generalizing w with
  | zero =>
    have hw0 : w = 0 := by simp at hw; omega
    subst hw0
    simp [hammingWeight_zero]
  | succ L ih =>
    have hdiv : w / 2 < 2 ^ L := by
      rw [Nat.pow_succ] at hw
      omega
    have hih := ih (w / 2) hdiv
    by_cases hmod : w % 2 = 0
    · have hw2 : w = 2 * (w / 2) := by omega
      rw [hw2, hammingWeight_two_mul]
      omega
    · have hw2 : w = 2 * (w / 2) + 1 := by omega
      rw [hw2, hammingWeight_two_mul_add_one]
      omega

private theorem sumUpTo_double (g : Nat → Nat) (N : Nat) :
    sumUpTo g (2 * N) = sumUpTo (fun u => g (2 * u) + g (2 * u + 1)) N := by
  induction N with
  | zero => simp [sumUpTo]
  | succ N ih =>
    have h2 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
    rw [h2, sumUpTo, sumUpTo, sumUpTo, ih]
    omega

private theorem sumUpTo_congr (f g : Nat → Nat) (N : Nat)
    (h : ∀ u : Nat, u < N → f u = g u) : sumUpTo f N = sumUpTo g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumUpTo]
    rw [ih (fun u hu => h u (by omega)), h N (by omega)]

private theorem sumUpTo_mul_left (c : Nat) (f : Nat → Nat) (N : Nat) :
    c * sumUpTo f N = sumUpTo (fun u => c * f u) N := by
  induction N with
  | zero => simp [sumUpTo]
  | succ N ih =>
    simp only [sumUpTo, Nat.mul_add, ih]

theorem binomial_weight_sum (a b L : Nat) :
    sumUpTo (fun w => a ^ (L - hammingWeight w) * b ^ hammingWeight w) (2 ^ L) = (a + b) ^ L := by
  induction L with
  | zero =>
    simp [sumUpTo, hammingWeight_zero]
  | succ L ih =>
    rw [Nat.pow_succ 2 L, Nat.mul_comm (2 ^ L) 2, sumUpTo_double]
    have hcongr :
        sumUpTo (fun u =>
          a ^ (L + 1 - hammingWeight (2 * u)) * b ^ hammingWeight (2 * u) +
          a ^ (L + 1 - hammingWeight (2 * u + 1)) * b ^ hammingWeight (2 * u + 1)) (2 ^ L) =
        sumUpTo (fun u => (a + b) * (a ^ (L - hammingWeight u) * b ^ hammingWeight u)) (2 ^ L) := by
      apply sumUpTo_congr
      intro u hu
      have hwt : hammingWeight u ≤ L := hammingWeight_le_of_lt_pow2 L u hu
      rw [hammingWeight_two_mul, hammingWeight_two_mul_add_one]
      have hsub1 : L + 1 - hammingWeight u = (L - hammingWeight u) + 1 := by omega
      have hsub2 : L + 1 - (hammingWeight u + 1) = L - hammingWeight u := by omega
      rw [hsub1, hsub2, Nat.pow_succ a (L - hammingWeight u), Nat.pow_succ b (hammingWeight u)]
      have h1 : a ^ (L - hammingWeight u) * a * b ^ hammingWeight u =
          a * (a ^ (L - hammingWeight u) * b ^ hammingWeight u) := by ac_rfl
      have h2 : a ^ (L - hammingWeight u) * (b ^ hammingWeight u * b) =
          b * (a ^ (L - hammingWeight u) * b ^ hammingWeight u) := by ac_rfl
      rw [h1, h2, ← Nat.add_mul]
    rw [hcongr, ← sumUpTo_mul_left, ih, Nat.pow_succ, Nat.mul_comm]

private theorem filter_length_mul_le_sumUpTo (p : Nat → Bool) (f : Nat → Nat) (C N : Nat)
    (h : ∀ w : Nat, w < N → p w = true → C ≤ f w) :
    C * ((List.range N).filter p).length ≤ sumUpTo f N := by
  induction N with
  | zero =>
    simp [sumUpTo]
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

theorem heavyWords_35_bound (q : Nat) :
    84375 ^ q * (HeavyWords (8 * q) (5 * q)).length ≤ 16777216 ^ q := by
  unfold HeavyWords
  have hC_eq : 84375 ^ q = 3 ^ (3 * q) * 5 ^ (5 * q) := by
    have h84 : 84375 = 3 ^ 3 * 5 ^ 5 := by decide
    rw [h84, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  have h16_eq : 16777216 ^ q = (3 + 5) ^ (8 * q) := by
    have h16 : 16777216 = (3 + 5) ^ 8 := by decide
    rw [h16, ← Nat.pow_mul]
  rw [hC_eq, h16_eq, ← binomial_weight_sum 3 5 (8 * q)]
  apply filter_length_mul_le_sumUpTo
  intro w hw hp
  have hs : 5 * q ≤ hammingWeight w := by simpa using hp
  have hle : hammingWeight w ≤ 8 * q := hammingWeight_le_of_lt_pow2 (8 * q) w hw
  let d := hammingWeight w - 5 * q
  have h3_eq : 3 * q = (8 * q - hammingWeight w) + d := by dsimp [d]; omega
  have h5_eq : hammingWeight w = 5 * q + d := by dsimp [d]; omega
  rw [h3_eq, Nat.pow_add 3 (8 * q - hammingWeight w) d]
  have h5_pow : 5 ^ hammingWeight w = 5 ^ (5 * q) * 5 ^ d := by
    rw [h5_eq, Nat.pow_add]
  rw [h5_pow]
  have h35 : 3 ^ d ≤ 5 ^ d := Nat.pow_le_pow_left (by decide) d
  have hmul : 3 ^ (8 * q - hammingWeight w) * 3 ^ d * 5 ^ (5 * q) ≤
      3 ^ (8 * q - hammingWeight w) * 5 ^ d * 5 ^ (5 * q) := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h35)
  have hR : 3 ^ (8 * q - hammingWeight w) * 5 ^ d * 5 ^ (5 * q) =
      3 ^ (8 * q - hammingWeight w) * (5 ^ (5 * q) * 5 ^ d) := by ac_rfl
  omega

private theorem pow_lt_pow_left {a b q : Nat} (hab : a < b) (hq : 1 ≤ q) : a ^ q < b ^ q := by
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

theorem heavyWords_5_lt_4_pow2 (q : Nat) (hq : 1 ≤ q) :
    5 ^ q * (HeavyWords (8 * q) (5 * q)).length < 4 ^ q * 2 ^ (8 * q) := by
  have hb := heavyWords_35_bound q
  have hm : 5 ^ q * (84375 ^ q * (HeavyWords (8 * q) (5 * q)).length) ≤ 5 ^ q * 16777216 ^ q :=
    Nat.mul_le_mul_left (5 ^ q) hb
  have hL : 5 ^ q * (84375 ^ q * (HeavyWords (8 * q) (5 * q)).length) =
      84375 ^ q * (5 ^ q * (HeavyWords (8 * q) (5 * q)).length) := by ac_rfl
  have hR1 : 5 ^ q * 16777216 ^ q = 83886080 ^ q := by
    rw [← Nat.mul_pow]
  have hlt : 83886080 ^ q < 86400000 ^ q :=
    pow_lt_pow_left (by decide : 83886080 < 86400000) hq
  have hR2 : 86400000 ^ q = 84375 ^ q * (4 ^ q * 2 ^ (8 * q)) := by
    have h1 : 86400000 = 84375 * (4 * 2 ^ 8) := by decide
    rw [h1, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
  have hfull : 84375 ^ q * (5 ^ q * (HeavyWords (8 * q) (5 * q)).length) <
      84375 ^ q * (4 ^ q * 2 ^ (8 * q)) := by
    rw [← hL, ← hR2]
    exact Nat.lt_of_le_of_lt (by rw [← hR1]; exact hm) hlt
  exact Nat.lt_of_mul_lt_mul_left hfull

theorem mul_heavyWords_lt_pow2 {M₁ q : Nat} (hM1 : 1 ≤ M₁) (hq : 1 ≤ q)
    (hM_le : M₁ * 243 ^ q ≤ 256 ^ q) :
    M₁ * (HeavyWords (8 * q) (5 * q)).length < 2 ^ (8 * q) := by
  have h1024 : 1024 ^ q < 1215 ^ q := pow_lt_pow_left (by decide : 1024 < 1215) hq
  have h4_256 : 4 ^ q * 256 ^ q = 1024 ^ q := by
    rw [← Nat.mul_pow]
  have h5_243 : 5 ^ q * 243 ^ q = 1215 ^ q := by
    rw [← Nat.mul_pow]
  have h4M_lt : 4 ^ q * M₁ < 5 ^ q := by
    have hmul : (4 ^ q * M₁) * 243 ^ q ≤ 4 ^ q * 256 ^ q := by
      have hL : (4 ^ q * M₁) * 243 ^ q = 4 ^ q * (M₁ * 243 ^ q) := by ac_rfl
      rw [hL]
      exact Nat.mul_le_mul_left (4 ^ q) hM_le
    have hlt : (4 ^ q * M₁) * 243 ^ q < 5 ^ q * 243 ^ q := by
      rw [h4_256] at hmul
      rw [h5_243]
      exact Nat.lt_of_le_of_lt hmul h1024
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hw := heavyWords_5_lt_4_pow2 q hq
  have hwM : M₁ * (5 ^ q * (HeavyWords (8 * q) (5 * q)).length) <
      M₁ * (4 ^ q * 2 ^ (8 * q)) :=
    Nat.mul_lt_mul_of_pos_left hw (by omega)
  have hL : M₁ * (5 ^ q * (HeavyWords (8 * q) (5 * q)).length) =
      5 ^ q * (M₁ * (HeavyWords (8 * q) (5 * q)).length) := by ac_rfl
  have hM_right : M₁ * (4 ^ q * 2 ^ (8 * q)) = (4 ^ q * M₁) * 2 ^ (8 * q) := by ac_rfl
  have hR_lt : (4 ^ q * M₁) * 2 ^ (8 * q) < 5 ^ q * 2 ^ (8 * q) :=
    Nat.mul_lt_mul_of_pos_right h4M_lt (Nat.pow_pos (by decide))
  have hfull : 5 ^ q * (M₁ * (HeavyWords (8 * q) (5 * q)).length) < 5 ^ q * 2 ^ (8 * q) := by
    rw [← hL]
    exact Nat.lt_trans hwM (by rw [hM_right]; exact hR_lt)
  exact Nat.lt_of_mul_lt_mul_left hfull

theorem pow_succ_linear_dominates (a m : Nat) : m * a ^ m ≤ a * (a + 1) ^ m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hpow : a * (a + 1) ^ (m + 1) = a * (a + 1) ^ m * a + a * (a + 1) ^ m := by
      rw [Nat.pow_succ (a + 1) m, Nat.mul_add, Nat.mul_one, Nat.mul_add]
      ac_rfl
    have hterm1 : m * a ^ (m + 1) ≤ a * (a + 1) ^ m * a := by
      rw [Nat.pow_succ a m, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right a ih
    have hterm2 : a ^ (m + 1) ≤ a * (a + 1) ^ m := by
      rw [Nat.pow_succ a m, Nat.mul_comm (a ^ m) a]
      exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) m)
    rw [hpow, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hterm1 hterm2

-- ============================================================================
-- Section 2: shannonQ Helper Lemmas & Finitary Prefix Engine
-- ============================================================================

private theorem shannonQ_ge_14 (n M₁ M₂ : Nat) (hM1 : 1 ≤ M₁) :
    14 ≤ shannonQ n M₁ M₂ := by
  unfold shannonQ
  have hmax : 1 ≤ max M₁ M₂ := by omega
  have hlen := (pow2_len2_bounds hmax).1
  have h1 : 14 ≤ 14 * len2 (max M₁ M₂) := by omega
  exact Nat.le_trans h1 (Nat.le_max_left _ _)

private theorem shannonQ_pow243_le_pow256 (n M₁ M₂ : Nat) (hM1 : 1 ≤ M₁) (hM2 : 1 ≤ M₂) :
    let q := shannonQ n M₁ M₂
    M₁ * 243 ^ q ≤ 256 ^ q ∧ M₂ * 243 ^ q ≤ 256 ^ q := by
  intro q
  let e := len2 (max M₁ M₂)
  have hmax_pos : 1 ≤ max M₁ M₂ := by omega
  have he_lt : max M₁ M₂ < 2 ^ e := (pow2_len2_bounds hmax_pos).2.2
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
    have h1 : 49 * 256 ^ 14 ≤ 100 * 256 ^ 14 := Nat.mul_le_mul_right _ (by decide)
    have hdiv : 2 * 243 ^ 14 ≤ 49 * 256 ^ 14 := Nat.le_trans h2 hsq
    omega
  have he_pow : 2 ^ e * 243 ^ (14 * e) ≤ 256 ^ (14 * e) := by
    have hpow := Nat.pow_le_pow_left hbase e
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
    exact hpow
  have h14e_le : 14 * e ≤ q := Nat.le_max_left _ _
  have hq_eq : q = 14 * e + (q - 14 * e) := by omega
  have hq_pow : 2 ^ e * 243 ^ q ≤ 256 ^ q := by
    rw [hq_eq, Nat.pow_add 243, Nat.pow_add 256]
    have hrest : 243 ^ (q - 14 * e) ≤ 256 ^ (q - 14 * e) :=
      Nat.pow_le_pow_left (by decide) (q - 14 * e)
    have hmul : (2 ^ e * 243 ^ (14 * e)) * 243 ^ (q - 14 * e) ≤
        256 ^ (14 * e) * 256 ^ (q - 14 * e) := Nat.mul_le_mul he_pow hrest
    have hL : (2 ^ e * 243 ^ (14 * e)) * 243 ^ (q - 14 * e) =
        2 ^ e * (243 ^ (14 * e) * 243 ^ (q - 14 * e)) := by ac_rfl
    rw [← hL]
    exact hmul
  have hM1_le : M₁ ≤ 2 ^ e := by omega
  have hM2_le : M₂ ≤ 2 ^ e := by omega
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ hM1_le) hq_pow,
         Nat.le_trans (Nat.mul_le_mul_right _ hM2_le) hq_pow⟩

private theorem shannonQ_mul_2n_plus_P_lt (n M₁ M₂ : Nat)
    (hn : 1 ≤ n) (hM1 : 1 ≤ M₁) (hM2 : 1 ≤ M₂) :
    let q := shannonQ n M₁ M₂
    let P := (HeavyWords (8 * q) (5 * q)).length
    M₁ * (2 * n + P) < 2 ^ (8 * q + 1) := by
  intro q P
  have hq14 : 14 ≤ q := shannonQ_ge_14 n M₁ M₂ hM1
  have hq1 : 1 ≤ q := by omega
  have hM_le := (shannonQ_pow243_le_pow256 n M₁ M₂ hM1 hM2).1
  have hP_lt : M₁ * P < 2 ^ (8 * q) := mul_heavyWords_lt_pow2 hM1 hq1 hM_le
  have hM1_lt : M₁ < 2 ^ len2 M₁ := (pow2_len2_bounds hM1).2.2
  have hn_lt : n < 2 ^ len2 n := (pow2_len2_bounds hn).2.2
  have hMn_lt : M₁ * n < 2 ^ len2 M₁ * 2 ^ len2 n := by
    have h1 : M₁ * n < 2 ^ len2 M₁ * n := Nat.mul_lt_mul_of_pos_right hM1_lt (by omega)
    have h2 : 2 ^ len2 M₁ * n < 2 ^ len2 M₁ * 2 ^ len2 n :=
      Nat.mul_lt_mul_of_pos_left hn_lt (Nat.pow_pos (by decide))
    exact Nat.lt_trans h1 h2
  have h2Mn_lt : M₁ * (2 * n) < 2 ^ (len2 M₁ + len2 n + 1) := by
    have hL : M₁ * (2 * n) = 2 * (M₁ * n) := by ac_rfl
    have hR : 2 ^ (len2 M₁ + len2 n + 1) = 2 * (2 ^ len2 M₁ * 2 ^ len2 n) := by
      rw [Nat.pow_succ, Nat.pow_add]; ac_rfl
    rw [hL, hR]
    omega
  have hdiv : len2 M₁ + len2 n + 1 ≤ 8 * ((len2 M₁ + len2 n + 8) / 8) := by omega
  have hle_q : (len2 M₁ + len2 n + 8) / 8 ≤ q := Nat.le_max_right _ _
  have hexp : len2 M₁ + len2 n + 1 ≤ 8 * q := by omega
  have hpow_le : 2 ^ (len2 M₁ + len2 n + 1) ≤ 2 ^ (8 * q) :=
    Nat.pow_le_pow_right (by decide) hexp
  have h2n_lt : M₁ * (2 * n) < 2 ^ (8 * q) := Nat.lt_of_lt_of_le h2Mn_lt hpow_le
  rw [Nat.mul_add, Nat.pow_succ, Nat.mul_comm (2 ^ (8 * q)) 2]
  omega

private theorem mem_heavyWords_iff (L s w : Nat) :
    w ∈ HeavyWords L s ↔ w < 2 ^ L ∧ s ≤ hammingWeight w := by
  unfold HeavyWords
  rw [List.mem_filter, List.mem_range]
  simp

private theorem prefix_correctionTerm_bound {n M₁ P : Nat}
    (hUp : ∀ t m : Nat, t + m ≤ P → 3 ^ oddCount m (iterT t n) ≤ M₁ * 2 ^ m) :
    ∀ m t : Nat, t + m ≤ P → 2 * correctionTerm m (iterT t n) ≤ m * M₁ * 2 ^ m := by
  intro m
  induction m with
  | zero =>
    intro t _
    simp [correctionTerm]
  | succ m ih =>
    intro t htm
    have hadd := correctionTerm_add 1 m (iterT t n)
    have h1m : 1 + m = m + 1 := Nat.add_comm 1 m
    rw [h1m] at hadd
    have hT1 : iterT 1 (iterT t n) = iterT (t + 1) n := by rw [iterT_add t 1 n]
    rw [hT1] at hadd
    have hih := ih (t + 1) (by omega)
    have hp_up := hUp (t + 1) m (by omega)
    by_cases hp0 : parity 0 (iterT t n) = 0
    · have hC1 : correctionTerm 1 (iterT t n) = 0 := by simp [correctionTerm, hp0]
      rw [hC1, Nat.mul_zero, Nat.zero_add, Nat.pow_one] at hadd
      have h2m : 2 * correctionTerm (m + 1) (iterT t n) =
          2 * (2 * correctionTerm m (iterT (t + 1) n)) := by rw [hadd]
      have hstep : 2 * (2 * correctionTerm m (iterT (t + 1) n)) ≤ m * M₁ * 2 ^ (m + 1) := by
        have h2pow : 2 * (m * M₁ * 2 ^ m) = m * M₁ * 2 ^ (m + 1) := by
          rw [Nat.pow_succ 2 m]; ac_rfl
        omega
      have hmono : m * M₁ * 2 ^ (m + 1) ≤ (m + 1) * M₁ * 2 ^ (m + 1) :=
        Nat.mul_le_mul_right (2 ^ (m + 1)) (Nat.mul_le_mul_right M₁ (by omega))
      exact Nat.le_trans (by rw [h2m]; exact hstep) hmono
    · have hp1 : parity 0 (iterT t n) = 1 := by unfold parity at hp0 ⊢; omega
      have hC1 : correctionTerm 1 (iterT t n) = 1 := by simp [correctionTerm, hp1]
      rw [hC1, Nat.mul_one, Nat.pow_one] at hadd
      have h2m : 2 * correctionTerm (m + 1) (iterT t n) =
          2 * 3 ^ oddCount m (iterT (t + 1) n) + 2 * (2 * correctionTerm m (iterT (t + 1) n)) := by
        rw [hadd]; omega
      have hterm1 : 2 * 3 ^ oddCount m (iterT (t + 1) n) ≤ M₁ * 2 ^ (m + 1) := by
        have h2pow : 2 * (M₁ * 2 ^ m) = M₁ * 2 ^ (m + 1) := by
          rw [Nat.pow_succ 2 m]; ac_rfl
        omega
      have hterm2 : 2 * (2 * correctionTerm m (iterT (t + 1) n)) ≤ m * M₁ * 2 ^ (m + 1) := by
        have h2pow : 2 * (m * M₁ * 2 ^ m) = m * M₁ * 2 ^ (m + 1) := by
          rw [Nat.pow_succ 2 m]; ac_rfl
        omega
      have hsum_eq : M₁ * 2 ^ (m + 1) + m * M₁ * 2 ^ (m + 1) = (m + 1) * M₁ * 2 ^ (m + 1) := by
        have h1 : m * M₁ * 2 ^ (m + 1) = m * (M₁ * 2 ^ (m + 1)) := by ac_rfl
        have h2 : (m + 1) * M₁ * 2 ^ (m + 1) = (m + 1) * (M₁ * 2 ^ (m + 1)) := by ac_rfl
        rw [h1, h2, Nat.add_mul, Nat.one_mul]
        omega
      rw [h2m]
      exact Nat.le_trans (Nat.add_le_add hterm1 hterm2) (Nat.le_of_eq hsum_eq)

private theorem prefix_orbit_bound {n M₁ P : Nat}
    (hUp : ∀ t m : Nat, t + m ≤ P → 3 ^ oddCount m (iterT t n) ≤ M₁ * 2 ^ m) :
    ∀ k : Nat, k ≤ P → 2 * iterT k n ≤ M₁ * (2 * n + k) := by
  intro k hk
  have hid := trajectory_identity k n
  have hS := hUp 0 k (by omega)
  simp only [iterT] at hS
  have hC := prefix_correctionTerm_bound hUp k 0 (by omega)
  simp only [iterT] at hC
  have hmul2 : 2 ^ k * (2 * iterT k n) = 2 * 3 ^ oddCount k n * n + 2 * correctionTerm k n := by
    have hL : 2 ^ k * (2 * iterT k n) = 2 * (2 ^ k * iterT k n) := by ac_rfl
    rw [hL, hid, Nat.mul_add, ← Nat.mul_assoc 2 (3 ^ oddCount k n) n]
  have hterm1 : 2 * 3 ^ oddCount k n * n ≤ M₁ * (2 * n) * 2 ^ k := by
    have h1 : 2 * n * 3 ^ oddCount k n ≤ 2 * n * (M₁ * 2 ^ k) :=
      Nat.mul_le_mul_left (2 * n) hS
    have hL : 2 * 3 ^ oddCount k n * n = 2 * n * 3 ^ oddCount k n := by ac_rfl
    have hR : M₁ * (2 * n) * 2 ^ k = 2 * n * (M₁ * 2 ^ k) := by ac_rfl
    rw [hL, hR]
    exact h1
  have hterm2 : 2 * correctionTerm k n ≤ M₁ * k * 2 ^ k := by
    have hR : M₁ * k * 2 ^ k = k * M₁ * 2 ^ k := by ac_rfl
    rw [hR]
    exact hC
  have hsum : 2 ^ k * (2 * iterT k n) ≤ 2 ^ k * (M₁ * (2 * n + k)) := by
    have hR : 2 ^ k * (M₁ * (2 * n + k)) = M₁ * (2 * n) * 2 ^ k + M₁ * k * 2 ^ k := by
      rw [Nat.mul_add M₁ (2 * n) k, Nat.mul_add (2 ^ k),
        Nat.mul_comm (2 ^ k) (M₁ * (2 * n)), Nat.mul_comm (2 ^ k) (M₁ * k)]
    rw [hR, hmul2]
    exact Nat.add_le_add hterm1 hterm2
  exact Nat.le_of_mul_le_mul_left hsum (Nat.pow_pos (by decide : 0 < 2))

private theorem pow3_odd_local (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem euclid_pow2_dvd_local : ∀ (L S z : Nat), 2 ^ L ∣ 3 ^ S * z → 2 ^ L ∣ z := by
  intro L
  induction L with
  | zero => intro _ z _; exact Nat.one_dvd z
  | succ L ih =>
    intro S z hdvd
    rcases hdvd with ⟨q, hq⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ L) 2] at hq
    have hmod : (3 ^ S * z) % 2 = 0 := by rw [hq, Nat.mul_assoc]; omega
    have h3odd := pow3_odd_local S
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

private theorem iterT_eq_of_parity_window_local {n t₁ t₂ L : Nat}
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
      euclid_pow2_dvd_local L (oddCount L y) (y - x) ⟨iterT L y - iterT L x, hdiff_eq.symm⟩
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
      euclid_pow2_dvd_local L (oddCount L y) (x - y) ⟨iterT L x - iterT L y, hdiff_eq.symm⟩
    have hsub_zero : x - y = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have h1 : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right (2 ^ L) (by omega)
        omega
    dsimp only [x, y] at hyx hsub_zero
    omega

private theorem filter_length_lt_of_mem_local {α : Type} (p : α → Bool) :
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

private theorem mem_filter_of_mem_local {α : Type} (p : α → Bool) :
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

private theorem list_pigeonhole_nat_local :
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
        filter_length_lt_of_mem_local p S (f (P + 1)) hm_end hp_false
      have hlen' : S'.length ≤ P := by omega
      have hmem' : ∀ t : Nat, t ≤ P → f t ∈ S' := by
        intro t htP
        have hne : f t ≠ f (P + 1) := fun heq => hhit ⟨t, htP, heq⟩
        have hpt : p (f t) = true := by simp [p, hne]
        exact mem_filter_of_mem_local p S (f t) (hmem t (by omega)) hpt
      obtain ⟨t₁, t₂, hlt, hle, heq⟩ := ih S' f hlen' hmem'
      exact ⟨t₁, t₂, hlt, by omega, heq⟩

private theorem bitPack_eq_imp_parity_eq_local :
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

private theorem heavyWords_mem_of_window_lower {n M₂ q t : Nat}
    (hM_le : M₂ * 243 ^ q ≤ 256 ^ q)
    (hlo : 2 ^ (8 * q) ≤ M₂ * 3 ^ oddCount (8 * q) (iterT t n)) :
    bitPack (8 * q) t n ∈ HeavyWords (8 * q) (5 * q) := by
  rw [mem_heavyWords_iff]
  refine ⟨bitPack_lt_pow2 (8 * q) t n, ?_⟩
  rw [hammingWeight_bitPack_eq_oddCount]
  by_cases hlt : oddCount (8 * q) (iterT t n) < 5 * q
  · exfalso
    have h3_lt : 3 ^ oddCount (8 * q) (iterT t n) < 3 ^ (5 * q) := by
      let m := oddCount (8 * q) (iterT t n)
      let d := 5 * q - m
      have hm_eq : 5 * q = m + d := by dsimp [m, d]; omega
      have hd1 : 1 ≤ d := by dsimp [m, d]; omega
      have h3d : 1 < 3 ^ d := by
        have h31 : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd1
        omega
      rw [hm_eq, Nat.pow_add 3 m d]
      have hm_pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
      have hmul := Nat.mul_lt_mul_of_pos_left h3d hm_pos
      simpa using hmul
    have h243 : 3 ^ (5 * q) = 243 ^ q := by
      have h : 3 ^ 5 = 243 := by decide
      rw [Nat.pow_mul, h]
    have h256 : 2 ^ (8 * q) = 256 ^ q := by
      have h : 2 ^ 8 = 256 := by decide
      rw [Nat.pow_mul, h]
    cases M₂ with
    | zero =>
      simp only [Nat.zero_mul] at hlo
      have hpos : 0 < 2 ^ (8 * q) := Nat.pow_pos (by decide)
      omega
    | succ M₂' =>
      have hmul : (M₂' + 1) * 3 ^ oddCount (8 * q) (iterT t n) < (M₂' + 1) * 243 ^ q :=
        Nat.mul_lt_mul_of_pos_left (by rw [← h243]; exact h3_lt) (by omega)
      have hfull : 2 ^ (8 * q) < 2 ^ (8 * q) := by
        rw [h256]
        exact Nat.lt_of_le_of_lt (by rw [← h256]; exact hlo) (Nat.lt_of_lt_of_le hmul hM_le)
      omega
  · omega

-- ============================================================================
-- Section 3: S4-C1a — Bounded-Surplus InEK Impossibility & Breakthrough
-- ============================================================================

/-- **S4-C1a (Part 2 — Finite Collision Bound `KCol(n₀, M₁)`)**:
    On any finite prefix `[1, KCol n₀ M₁]`, simultaneously remaining in `InEK` and under
    the `M₁`-surplus envelope forces an exact orbit cycle `iterT t₂ n₀ = iterT t₁ n₀`
    with `t₁ < t₂ ≤ (HeavyWords (8 * shannonQ n₀ M₁ M₁) (5 * shannonQ n₀ M₁ M₁)).length`. -/
theorem bounded_surplus_InEK_finite_collision {n₀ M₁ : Nat}
    (hn : 1 ≤ n₀) (hM : 1 ≤ M₁)
    (hInEK : InEK (KCol n₀ M₁) n₀)
    (hUp : ∀ k : Nat, 1 ≤ k → k ≤ KCol n₀ M₁ → 3 ^ oddCount k n₀ ≤ M₁ * 2 ^ k) :
    (∃ t₁ t₂ : Nat, t₁ < t₂ ∧
      t₂ ≤ (HeavyWords (8 * shannonQ n₀ M₁ M₁) (5 * shannonQ n₀ M₁ M₁)).length ∧
      iterT t₂ n₀ = iterT t₁ n₀) ∧
    EventuallyPeriodicParity n₀ ∧ BoundedOrbit n₀ := by
  let q := shannonQ n₀ M₁ M₁
  let L := 8 * q
  let S := HeavyWords L (5 * q)
  let P := S.length
  have hKCol_eq : KCol n₀ M₁ = P + L := rfl
  have hUp_prefix : ∀ t m : Nat, t + m ≤ P → 3 ^ oddCount m (iterT t n₀) ≤ M₁ * 2 ^ m := by
    intro t m htm
    cases m with
    | zero =>
      simp only [oddCount, Nat.pow_zero, Nat.mul_one]
      exact hM
    | succ m' =>
      have htm_le : t + (m' + 1) ≤ KCol n₀ M₁ := by rw [hKCol_eq]; omega
      have hUp_tm := hUp (t + (m' + 1)) (by omega) htm_le
      have hIn_t : 2 ^ t ≤ 3 ^ oddCount t n₀ := by
        cases t with
        | zero => simp [oddCount]
        | succ t' =>
          have ht_le : t' + 1 ≤ KCol n₀ M₁ := by rw [hKCol_eq]; omega
          exact Nat.le_of_lt (hInEK (t' + 1) (by omega) ht_le)
      have hadd := oddCount_add t (m' + 1) n₀
      have hmul : 2 ^ t * 3 ^ oddCount (m' + 1) (iterT t n₀) ≤ 2 ^ t * (M₁ * 2 ^ (m' + 1)) := by
        have h1 : 2 ^ t * 3 ^ oddCount (m' + 1) (iterT t n₀) ≤
            3 ^ oddCount t n₀ * 3 ^ oddCount (m' + 1) (iterT t n₀) :=
          Nat.mul_le_mul_right _ hIn_t
        have h2 : 3 ^ oddCount t n₀ * 3 ^ oddCount (m' + 1) (iterT t n₀) =
            3 ^ oddCount (t + (m' + 1)) n₀ := by
          rw [hadd, Nat.pow_add]
        have h3 : M₁ * 2 ^ (t + (m' + 1)) = 2 ^ t * (M₁ * 2 ^ (m' + 1)) := by
          rw [Nat.pow_add]; ac_rfl
        rw [h2] at h1
        rw [← h3]
        exact Nat.le_trans h1 hUp_tm
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
  have hM_le := (shannonQ_pow243_le_pow256 n₀ M₁ M₁ hM hM).1
  have hlo_prefix : ∀ t : Nat, t ≤ P → 2 ^ L ≤ M₁ * 3 ^ oddCount L (iterT t n₀) := by
    intro t htP
    have hq14 : 14 ≤ q := shannonQ_ge_14 n₀ M₁ M₁ hM
    have hL1 : 1 ≤ L := by dsimp [L]; omega
    have htL_le : t + L ≤ KCol n₀ M₁ := by rw [hKCol_eq]; omega
    have hIn_tL := hInEK (t + L) (by omega) htL_le
    have hUp_t : 3 ^ oddCount t n₀ ≤ M₁ * 2 ^ t := by
      cases t with
      | zero => simp [oddCount]; exact hM
      | succ t' =>
        have ht_le : t' + 1 ≤ KCol n₀ M₁ := by rw [hKCol_eq]; omega
        exact hUp (t' + 1) (by omega) ht_le
    have hadd := oddCount_add t L n₀
    have hmul : 2 ^ t * 2 ^ L < 2 ^ t * (M₁ * 3 ^ oddCount L (iterT t n₀)) := by
      have h1 : 2 ^ t * 2 ^ L = 2 ^ (t + L) := by rw [Nat.pow_add]
      have h2 : 3 ^ oddCount (t + L) n₀ = 3 ^ oddCount t n₀ * 3 ^ oddCount L (iterT t n₀) := by
        rw [hadd, Nat.pow_add]
      have h3 : 3 ^ oddCount t n₀ * 3 ^ oddCount L (iterT t n₀) ≤
          (M₁ * 2 ^ t) * 3 ^ oddCount L (iterT t n₀) :=
        Nat.mul_le_mul_right _ hUp_t
      have h4 : (M₁ * 2 ^ t) * 3 ^ oddCount L (iterT t n₀) =
          2 ^ t * (M₁ * 3 ^ oddCount L (iterT t n₀)) := by ac_rfl
      rw [h1]
      rw [h2] at hIn_tL
      rw [h4] at h3
      exact Nat.lt_of_lt_of_le hIn_tL h3
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hmul)
  have hmem : ∀ t : Nat, t ≤ P → bitPack L t n₀ ∈ S := fun t ht =>
    heavyWords_mem_of_window_lower hM_le (hlo_prefix t ht)
  obtain ⟨t₁, t₂, ht12, ht2P, hpack⟩ :=
    list_pigeonhole_nat_local P S (fun t => bitPack L t n₀) (Nat.le_refl P) hmem
  have hpar := bitPack_eq_imp_parity_eq_local L t₁ t₂ n₀ hpack
  have hbound_all := shannonQ_mul_2n_plus_P_lt n₀ M₁ M₁ hn hM hM
  have hlt_k : ∀ k : Nat, k ≤ P → iterT k n₀ < 2 ^ L := by
    intro k hkP
    have hbk := prefix_orbit_bound hUp_prefix k hkP
    have hmono : M₁ * (2 * n₀ + k) ≤ M₁ * (2 * n₀ + P) :=
      Nat.mul_le_mul_left M₁ (by omega)
    have h2lt : 2 * iterT k n₀ < 2 * 2 ^ L := by
      have hL1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [← hL1]
      exact Nat.lt_of_le_of_lt (Nat.le_trans hbk hmono) hbound_all
    omega
  have heq := iterT_eq_of_parity_window_local (hlt_k t₁ (by omega)) (hlt_k t₂ ht2P) hpar
  have hp_eq : t₁ + (t₂ - t₁) = t₂ := by omega
  have hev_orb : EventuallyPeriodicOrbit n₀ :=
    ⟨t₁, t₂ - t₁, by omega, by rw [hp_eq]; exact heq⟩
  have hev_par : EventuallyPeriodicParity n₀ := (evPer_parity_iff_evPer_orbit n₀).mpr hev_orb
  have hbdd : BoundedOrbit n₀ := (bounded_iff_evPer_orbit n₀).mpr hev_orb
  exact ⟨⟨t₁, t₂, ht12, ht2P, heq⟩, hev_par, hbdd⟩

/-- **S4-C1a (Part 1 — Global Bounded-Surplus `InEK` Impossibility)**:
    No positive integer `n ≥ 1` and constant `M₁ ≥ 1` can simultaneously satisfy
    `∀ k ≥ 1, 2^k < 3^{S_k(n)} ≤ M₁ * 2^k`. -/
theorem bounded_surplus_InEK_impossible :
    ¬ ∃ (n M₁ : Nat), 1 ≤ n ∧ 1 ≤ M₁ ∧
      ∀ k : Nat, 1 ≤ k → 2 ^ k < 3 ^ oddCount k n ∧ 3 ^ oddCount k n ≤ M₁ * 2 ^ k := by
  rintro ⟨n, M₁, hn, hM, hband⟩
  have hInEK : InEK (KCol n M₁) n := fun k hk1 _ => (hband k hk1).1
  have hUp : ∀ k : Nat, 1 ≤ k → k ≤ KCol n M₁ → 3 ^ oddCount k n ≤ M₁ * 2 ^ k :=
    fun k hk1 _ => (hband k hk1).2
  obtain ⟨⟨t₁, t₂, ht12, _, heq⟩, _, _⟩ :=
    bounded_surplus_InEK_finite_collision hn hM hInEK hUp
  let p := t₂ - t₁
  have hp : 1 ≤ p := by dsimp [p]; omega
  let x := iterT t₁ n
  have hx_pos : 1 ≤ x := iterT_pos t₁ hn
  have hcyc : iterT p x = x := by
    dsimp [x, p]
    rw [← iterT_add t₁ (t₂ - t₁) n]
    have hp_eq : t₁ + (t₂ - t₁) = t₂ := by omega
    rw [hp_eq]
    exact heq
  let sp := oddCount p x
  have hsp_lt : 3 ^ sp < 2 ^ p := by
    by_cases h0 : sp = 0
    · rw [h0, Nat.pow_zero]
      have h2p : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
      omega
    · exact cycle_growth_bound hcyc (by omega)
  have hcycm : ∀ m : Nat, iterT (m * p) x = x ∧ oddCount (m * p) x = m * sp := by
    intro m
    induction m with
    | zero => simp [iterT, oddCount]
    | succ m ih =>
      have hm_eq : (m + 1) * p = m * p + p := by rw [Nat.add_mul, Nat.one_mul]
      rw [hm_eq, iterT_add, oddCount_add, ih.1, ih.2, hcyc]
      refine ⟨rfl, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]
  let a := 3 ^ sp
  let m := M₁ * a + 1
  have ha_pos : 1 ≤ a := Nat.pow_pos (by decide)
  have ha1_le : a + 1 ≤ 2 ^ p := by omega
  have hm_dom := pow_succ_linear_dominates a m
  have hm_ge : M₁ * a ≤ m := by dsimp [m]; omega
  have ha_M : a * (M₁ * a ^ m) ≤ a * (2 ^ p) ^ m := by
    have h1 : a * (M₁ * a ^ m) = (M₁ * a) * a ^ m := by ac_rfl
    have h2 : (M₁ * a) * a ^ m ≤ m * a ^ m := Nat.mul_le_mul_right (a ^ m) hm_ge
    have h3 : a * (a + 1) ^ m ≤ a * (2 ^ p) ^ m :=
      Nat.mul_le_mul_left a (Nat.pow_le_pow_left ha1_le m)
    rw [h1]
    exact Nat.le_trans h2 (Nat.le_trans hm_dom h3)
  have hM_kill : M₁ * a ^ m ≤ (2 ^ p) ^ m := Nat.le_of_mul_le_mul_left ha_M ha_pos
  let kStar := t₁ + m * p
  have hkStar_pos : 1 ≤ kStar := by
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hmp : 1 ≤ m * p := Nat.mul_le_mul hm1 hp
    dsimp [kStar]; omega
  have hS_kStar : oddCount kStar n = oddCount t₁ n + m * sp := by
    dsimp [kStar]
    rw [oddCount_add t₁ (m * p) n, (hcycm m).2]
  have hUp_t1 : 3 ^ oddCount t₁ n ≤ M₁ * 2 ^ t₁ := by
    cases t₁ with
    | zero => simp [oddCount]; exact hM
    | succ t₁' => exact (hband (t₁' + 1) (by omega)).2
  have h3_le_2 : 3 ^ oddCount kStar n ≤ 2 ^ kStar := by
    rw [hS_kStar, Nat.pow_add 3, Nat.mul_comm m sp, Nat.pow_mul 3 sp m]
    have hpow_a : (3 ^ sp) ^ m = a ^ m := rfl
    rw [hpow_a]
    have h1 : 3 ^ oddCount t₁ n * a ^ m ≤ (M₁ * 2 ^ t₁) * a ^ m :=
      Nat.mul_le_mul_right (a ^ m) hUp_t1
    have h2 : (M₁ * 2 ^ t₁) * a ^ m = 2 ^ t₁ * (M₁ * a ^ m) := by ac_rfl
    have h3 : 2 ^ t₁ * (M₁ * a ^ m) ≤ 2 ^ t₁ * (2 ^ p) ^ m :=
      Nat.mul_le_mul_left (2 ^ t₁) hM_kill
    have h4 : 2 ^ t₁ * (2 ^ p) ^ m = 2 ^ kStar := by
      rw [← Nat.pow_mul 2 p m, Nat.mul_comm p m, ← Nat.pow_add 2]
    exact Nat.le_trans h1 (by rw [h2]; exact Nat.le_trans h3 (by rw [h4]; exact Nat.le_refl _))
  have hIn_kStar := (hband kStar hkStar_pos).1
  omega

/-- **S4-C1a (Part 3 — Explicit Finite Breakthrough Bound `KBreak(n₀, M₁)`)**:
    Any `n₀ ≥ 1` satisfying `InEK (KBreak n₀ M₁) n₀` MUST exceed the `M₁`-surplus envelope
    within `k ≤ KCol n₀ M₁` steps. -/
theorem bounded_surplus_InEK_breakthrough {n₀ M₁ : Nat}
    (hn : 1 ≤ n₀) (hM : 1 ≤ M₁)
    (hInEK : InEK (KBreak n₀ M₁) n₀) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ KCol n₀ M₁ ∧ M₁ * 2 ^ k < 3 ^ oddCount k n₀ := by
  by_cases hhit : ∃ k : Nat, 1 ≤ k ∧ k ≤ KCol n₀ M₁ ∧ M₁ * 2 ^ k < 3 ^ oddCount k n₀
  · exact hhit
  · exfalso
    have hUp : ∀ k : Nat, 1 ≤ k → k ≤ KCol n₀ M₁ → 3 ^ oddCount k n₀ ≤ M₁ * 2 ^ k := by
      intro k hk1 hk2
      by_cases hgt : M₁ * 2 ^ k < 3 ^ oddCount k n₀
      · exact False.elim (hhit ⟨k, hk1, hk2, hgt⟩)
      · omega
    have hKCol_le_KBreak : KCol n₀ M₁ ≤ KBreak n₀ M₁ := Nat.le_max_left _ _
    have hIn_KCol : InEK (KCol n₀ M₁) n₀ := fun k hk1 hk2 =>
      hInEK k hk1 (Nat.le_trans hk2 hKCol_le_KBreak)
    obtain ⟨⟨t₁, t₂, ht12, ht2P, heq⟩, _, _⟩ :=
      bounded_surplus_InEK_finite_collision hn hM hIn_KCol hUp
    let q := shannonQ n₀ M₁ M₁
    let P := (HeavyWords (8 * q) (5 * q)).length
    let p := t₂ - t₁
    have hp : 1 ≤ p := by dsimp [p]; omega
    have hp_le_P : p ≤ P := by dsimp [p]; exact Nat.le_trans (Nat.sub_le t₂ t₁) ht2P
    let x := iterT t₁ n₀
    have hcyc : iterT p x = x := by
      dsimp [x, p]
      rw [← iterT_add t₁ (t₂ - t₁) n₀]
      have hp_eq : t₁ + (t₂ - t₁) = t₂ := by omega
      rw [hp_eq]
      exact heq
    let sp := oddCount p x
    have hsp_lt : 3 ^ sp < 2 ^ p := by
      by_cases h0 : sp = 0
      · rw [h0, Nat.pow_zero]
        have h2p : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
        omega
      · exact cycle_growth_bound hcyc (by omega)
    have hcycm : ∀ m : Nat, iterT (m * p) x = x ∧ oddCount (m * p) x = m * sp := by
      intro m
      induction m with
      | zero => simp [iterT, oddCount]
      | succ m ih =>
        have hm_eq : (m + 1) * p = m * p + p := by rw [Nat.add_mul, Nat.one_mul]
        rw [hm_eq, iterT_add, oddCount_add, ih.1, ih.2, hcyc]
        refine ⟨rfl, ?_⟩
        rw [Nat.add_mul, Nat.one_mul]
    let a := 3 ^ sp
    let m := M₁ * a + 1
    have ha_pos : 1 ≤ a := Nat.pow_pos (by decide)
    have ha1_le : a + 1 ≤ 2 ^ p := by omega
    have hm_dom := pow_succ_linear_dominates a m
    have hm_ge : M₁ * a ≤ m := by dsimp [m]; omega
    have ha_M : a * (M₁ * a ^ m) ≤ a * (2 ^ p) ^ m := by
      have h1 : a * (M₁ * a ^ m) = (M₁ * a) * a ^ m := by ac_rfl
      have h2 : (M₁ * a) * a ^ m ≤ m * a ^ m := Nat.mul_le_mul_right (a ^ m) hm_ge
      have h3 : a * (a + 1) ^ m ≤ a * (2 ^ p) ^ m :=
        Nat.mul_le_mul_left a (Nat.pow_le_pow_left ha1_le m)
      rw [h1]
      exact Nat.le_trans h2 (Nat.le_trans hm_dom h3)
    have hM_kill : M₁ * a ^ m ≤ (2 ^ p) ^ m := Nat.le_of_mul_le_mul_left ha_M ha_pos
    have hm_le_Mp : m ≤ M₁ * 2 ^ p := by
      have h1 : M₁ * a + 1 ≤ M₁ * a + M₁ := by omega
      have h2 : M₁ * a + M₁ = M₁ * (a + 1) := by rw [Nat.mul_add, Nat.mul_one]
      have h3 : M₁ * (a + 1) ≤ M₁ * 2 ^ p := Nat.mul_le_mul_left M₁ ha1_le
      exact Nat.le_trans h1 (by rw [h2]; exact h3)
    have hm_le_MP : m ≤ M₁ * 2 ^ P :=
      Nat.le_trans hm_le_Mp (Nat.mul_le_mul_left M₁ (Nat.pow_le_pow_right (by decide) hp_le_P))
    let kStar := t₁ + m * p
    have hkStar_pos : 1 ≤ kStar := by
      have hm1 : 1 ≤ m := by dsimp [m]; omega
      have hmp : 1 ≤ m * p := Nat.mul_le_mul hm1 hp
      dsimp [kStar]; omega
    have ht2P' : t₂ ≤ P := ht2P
    have ht1_le_P : t₁ ≤ P := by omega
    have hkStar_le_KBreak : kStar ≤ KBreak n₀ M₁ := by
      have hmp_le : m * p ≤ M₁ * 2 ^ P * P := Nat.mul_le_mul hm_le_MP hp_le_P
      have hcomm : M₁ * 2 ^ P * P = M₁ * P * 2 ^ P := by ac_rfl
      have hsum_le : t₁ + m * p ≤ P + M₁ * P * 2 ^ P := by rw [← hcomm]; omega
      exact Nat.le_trans hsum_le (Nat.le_max_right _ _)
    have hS_kStar : oddCount kStar n₀ = oddCount t₁ n₀ + m * sp := by
      dsimp [kStar]
      rw [oddCount_add t₁ (m * p) n₀, (hcycm m).2]
    have hUp_t1 : 3 ^ oddCount t₁ n₀ ≤ M₁ * 2 ^ t₁ := by
      cases t₁ with
      | zero => simp [oddCount]; exact hM
      | succ t₁' =>
        have hP_le_KCol : P ≤ KCol n₀ M₁ := Nat.le_add_right P (8 * q)
        have ht1_le_KCol : t₁' + 1 ≤ KCol n₀ M₁ := by omega
        exact hUp (t₁' + 1) (by omega) ht1_le_KCol
    have h3_le_2 : 3 ^ oddCount kStar n₀ ≤ 2 ^ kStar := by
      rw [hS_kStar, Nat.pow_add 3, Nat.mul_comm m sp, Nat.pow_mul 3 sp m]
      have hpow_a : (3 ^ sp) ^ m = a ^ m := rfl
      rw [hpow_a]
      have h1 : 3 ^ oddCount t₁ n₀ * a ^ m ≤ (M₁ * 2 ^ t₁) * a ^ m :=
        Nat.mul_le_mul_right (a ^ m) hUp_t1
      have h2 : (M₁ * 2 ^ t₁) * a ^ m = 2 ^ t₁ * (M₁ * a ^ m) := by ac_rfl
      have h3 : 2 ^ t₁ * (M₁ * a ^ m) ≤ 2 ^ t₁ * (2 ^ p) ^ m :=
        Nat.mul_le_mul_left (2 ^ t₁) hM_kill
      have h4 : 2 ^ t₁ * (2 ^ p) ^ m = 2 ^ kStar := by
        rw [← Nat.pow_mul 2 p m, Nat.mul_comm p m, ← Nat.pow_add 2]
      exact Nat.le_trans h1 (by rw [h2]; exact Nat.le_trans h3 (by rw [h4]; exact Nat.le_refl _))
    have hIn_kStar := hInEK kStar hkStar_pos hkStar_le_KBreak
    omega

/-- **S4-C1a (Part 4 — `IsOrbitMinimum` Specialization & No-Cycle `KCol` Sharpening)**:
    For any `IsOrbitMinimum n₀`, `InEK (KBreak n₀ M₁) n₀` forces
    `M₁ * 2^k < 3^{S_k(n₀)}` for some `1 ≤ k ≤ KCol n₀ M₁`; and under
    `NoNonTrivialPositiveCycles`, `InEK (KCol n₀ M₁) n₀` alone already suffices. -/
theorem orbit_minimum_InEK_breakthrough {n₀ M₁ : Nat}
    (hmin : IsOrbitMinimum n₀) (hM : 1 ≤ M₁) :
    (InEK (KBreak n₀ M₁) n₀ →
      ∃ k : Nat, 1 ≤ k ∧ k ≤ KCol n₀ M₁ ∧ M₁ * 2 ^ k < 3 ^ oddCount k n₀) ∧
    (NoNonTrivialPositiveCycles → InEK (KCol n₀ M₁) n₀ →
      ∃ k : Nat, 1 ≤ k ∧ k ≤ KCol n₀ M₁ ∧ M₁ * 2 ^ k < 3 ^ oddCount k n₀) := by
  have hn : 1 ≤ n₀ := by have := hmin.1; omega
  constructor
  · intro hInEK
    exact bounded_surplus_InEK_breakthrough hn hM hInEK
  · intro hNoCyc hInCol
    by_cases hhit : ∃ k : Nat, 1 ≤ k ∧ k ≤ KCol n₀ M₁ ∧ M₁ * 2 ^ k < 3 ^ oddCount k n₀
    · exact hhit
    · exfalso
      have hUp : ∀ k : Nat, 1 ≤ k → k ≤ KCol n₀ M₁ → 3 ^ oddCount k n₀ ≤ M₁ * 2 ^ k := by
        intro k hk1 hk2
        by_cases hgt : M₁ * 2 ^ k < 3 ^ oddCount k n₀
        · exact False.elim (hhit ⟨k, hk1, hk2, hgt⟩)
        · omega
      obtain ⟨⟨t₁, t₂, ht12, _, heq⟩, _, _⟩ :=
        bounded_surplus_InEK_finite_collision hn hM hInCol hUp
      let x := iterT t₁ n₀
      let p := t₂ - t₁
      have hp : 1 ≤ p := by dsimp [p]; omega
      have hx_pos : 1 ≤ x := iterT_pos t₁ hn
      have hcyc : iterT p x = x := by
        dsimp [x, p]
        rw [← iterT_add t₁ (t₂ - t₁) n₀]
        have hp_eq : t₁ + (t₂ - t₁) = t₂ := by omega
        rw [hp_eq]
        exact heq
      rcases hNoCyc x p hx_pos hp hcyc with hx1 | hx2
      · have hge := hmin.2 t₁
        have h2 := hmin.1
        dsimp [x] at hx1
        omega
      · have hge1 := hmin.2 (t₁ + 1)
        have hstep : iterT (t₁ + 1) n₀ = 1 := by
          rw [iterT_add t₁ 1 n₀]
          change T x = 1
          rw [hx2]
          exact T_two
        have h2 := hmin.1
        omega

/-- **S4-C1a (Part 5 — Explicit Bypass of Module 61 No-Go #3)**:
    Any epoch-tuple sequence `(K, S)` satisfying Module 61's `half1WitnessStep`
    ratio `7 * K j ≤ 10 * S j` and growth `20 * j ≤ K j` violates bounded surplus
    for EVERY `M₁ ≥ 1`. -/
theorem half1_nogo3_violates_bounded_surplus
    (K S : Nat → Nat)
    (h7_10 : ∀ j : Nat, 7 * K j ≤ 10 * S j)
    (hgrow : ∀ j : Nat, 20 * j ≤ K j) :
    ∀ M₁ : Nat, ∃ j : Nat, M₁ * 2 ^ K j < 3 ^ S j := by
  intro M₁
  let j := M₁ + 1
  refine ⟨j, ?_⟩
  have hlt_pow : ∀ n : Nat, n < 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
      omega
  have hM_lt_2j : M₁ < 2 ^ j := by
    have h1 : M₁ < j := by dsimp [j]; omega
    exact Nat.lt_trans h1 (hlt_pow j)
  have hM10_lt : M₁ ^ 10 < (2 ^ j) ^ 10 := pow_lt_pow_left hM_lt_2j (by decide)
  have h10j_le : 10 * j ≤ K j := by
    have hg := hgrow j
    omega
  have h2j_le_2K : (2 ^ j) ^ 10 ≤ 2 ^ K j := by
    rw [← Nat.pow_mul 2 j 10, Nat.mul_comm j 10]
    exact Nat.pow_le_pow_right (by decide) h10j_le
  have hM10_lt_2K : M₁ ^ 10 < 2 ^ K j := Nat.lt_of_lt_of_le hM10_lt h2j_le_2K
  have hLHS_lt : (M₁ * 2 ^ K j) ^ 10 < 2 ^ K j * 2 ^ (10 * K j) := by
    rw [Nat.mul_pow, ← Nat.pow_mul 2 (K j) 10, Nat.mul_comm (K j) 10]
    exact Nat.mul_lt_mul_of_pos_right hM10_lt_2K (Nat.pow_pos (by decide))
  have h2048 : 2 ^ K j * 2 ^ (10 * K j) = (2 * 2 ^ 10) ^ K j := by
    rw [Nat.mul_pow, ← Nat.pow_mul 2 10 (K j)]
  have h2187 : (2 * 2 ^ 10) ^ K j ≤ (3 ^ 7) ^ K j :=
    Nat.pow_le_pow_left (by decide : 2 * 2 ^ 10 ≤ 3 ^ 7) (K j)
  have h7_10_pow : (3 ^ 7) ^ K j ≤ (3 ^ S j) ^ 10 := by
    rw [← Nat.pow_mul 3 7 (K j), ← Nat.pow_mul 3 (S j) 10, Nat.mul_comm (S j) 10]
    exact Nat.pow_le_pow_right (by decide) (h7_10 j)
  have hpow10_lt : (M₁ * 2 ^ K j) ^ 10 < (3 ^ S j) ^ 10 :=
    Nat.lt_of_lt_of_le hLHS_lt (by rw [h2048]; exact Nat.le_trans h2187 h7_10_pow)
  by_cases hbad : 3 ^ S j ≤ M₁ * 2 ^ K j
  · have hpow_bad : (3 ^ S j) ^ 10 ≤ (M₁ * 2 ^ K j) ^ 10 := Nat.pow_le_pow_left hbad 10
    omega
  · omega

-- ============================================================================
-- Section 4: S4-C1b — Unconditional Critical-Slope Bounded-Deviation Exclusion
-- ============================================================================

/-- **S4-C1b (Part 1 — Unconditional Critical-Slope Bounded-Deviation Exclusion)**:
    With ZERO `InEK`, ZERO Rhin, and ZERO subword-complexity hypotheses,
    any `n ≥ 1` satisfying two-sided bounded deviation across windows
    `∀ t m, 2^m ≤ M₂ * 3^{S_m(T^t n)} ∧ 3^{S_m(T^t n)} ≤ M₁ * 2^m`
    is unconditionally `EventuallyPeriodicParity n` and `BoundedOrbit n`. -/
theorem unconditional_bounded_deviation_evPer_and_bounded
    {n M₁ M₂ : Nat} (hn : 1 ≤ n) (hM1 : 1 ≤ M₁) (hM2 : 1 ≤ M₂)
    (hlo : ∀ t m : Nat, 2 ^ m ≤ M₂ * 3 ^ oddCount m (iterT t n))
    (hhi : ∀ t m : Nat, 3 ^ oddCount m (iterT t n) ≤ M₁ * 2 ^ m) :
    EventuallyPeriodicParity n ∧ BoundedOrbit n := by
  let q := shannonQ n M₁ M₂
  let L := 8 * q
  let S := HeavyWords L (5 * q)
  let P := S.length
  have hM2_le := (shannonQ_pow243_le_pow256 n M₁ M₂ hM1 hM2).2
  have hmem : ∀ t : Nat, t ≤ P → bitPack L t n ∈ S := fun t _ =>
    heavyWords_mem_of_window_lower hM2_le (hlo t L)
  have hbound := shannonQ_mul_2n_plus_P_lt n M₁ M₂ hn hM1 hM2
  have hpoly : ∀ t m : Nat, 3 ^ oddCount m (iterT t n) ≤ M₁ * (m + 1) ^ 0 * 2 ^ m := by
    intro t m
    simpa [Nat.pow_zero, Nat.mul_one] using hhi t m
  have hbound' : M₁ * (P + 1) ^ 0 * (2 * n + P) < 2 ^ (L + 1) := by
    simpa [Nat.pow_zero, Nat.mul_one] using hbound
  have hev : EventuallyPeriodicParity n :=
    ((bernstein_critical_and_supercritical_parity_exclusion hn).2 M₁ 0 hM1 hpoly).2.2
      S L P (Nat.le_refl P) hmem hbound'
  have hbdd : BoundedOrbit n :=
    (bounded_iff_evPer_orbit n).mpr ((evPer_parity_iff_evPer_orbit n).mp hev)
  exact ⟨hev, hbdd⟩

/-- **S4-C1b (Part 2 — Single-Origin Bounded-Deviation Corollary)**:
    Assuming two-sided bounded deviation ONLY from `t = 0`, bidirectional division yields
    all-window bounded deviation with `M₁ = M₂ = A * B`, forcing
    `EventuallyPeriodicParity n ∧ BoundedOrbit n`. -/
theorem unconditional_origin_bounded_deviation_evPer
    {n A B : Nat} (hn : 1 ≤ n) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hlo : ∀ k : Nat, 2 ^ k ≤ A * 3 ^ oddCount k n)
    (hhi : ∀ k : Nat, 3 ^ oddCount k n ≤ B * 2 ^ k) :
    EventuallyPeriodicParity n ∧ BoundedOrbit n := by
  have hAB : 1 ≤ A * B := Nat.mul_le_mul hA hB
  have hlo_all : ∀ t m : Nat, 2 ^ m ≤ (A * B) * 3 ^ oddCount m (iterT t n) := by
    intro t m
    have h1 := hlo (t + m)
    have h2 := hhi t
    have hadd := oddCount_add t m n
    have hmul : 2 ^ t * 2 ^ m ≤ 2 ^ t * (A * B * 3 ^ oddCount m (iterT t n)) := by
      have hL : 2 ^ t * 2 ^ m = 2 ^ (t + m) := by rw [Nat.pow_add]
      have h3 : A * 3 ^ oddCount (t + m) n = A * 3 ^ oddCount t n * 3 ^ oddCount m (iterT t n) := by
        rw [hadd, Nat.pow_add]; ac_rfl
      have h4 : A * 3 ^ oddCount t n * 3 ^ oddCount m (iterT t n) ≤
          A * (B * 2 ^ t) * 3 ^ oddCount m (iterT t n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A h2)
      have h5 : A * (B * 2 ^ t) * 3 ^ oddCount m (iterT t n) =
          2 ^ t * (A * B * 3 ^ oddCount m (iterT t n)) := by ac_rfl
      rw [hL, ← h5]
      exact Nat.le_trans h1 (by rw [h3]; exact h4)
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
  have hhi_all : ∀ t m : Nat, 3 ^ oddCount m (iterT t n) ≤ (A * B) * 2 ^ m := by
    intro t m
    have h1 := hhi (t + m)
    have h2 := hlo t
    have hadd := oddCount_add t m n
    have hmul : 2 ^ t * 3 ^ oddCount m (iterT t n) ≤ 2 ^ t * (A * B * 2 ^ m) := by
      have h3 : 2 ^ t * 3 ^ oddCount m (iterT t n) ≤
          (A * 3 ^ oddCount t n) * 3 ^ oddCount m (iterT t n) :=
        Nat.mul_le_mul_right _ h2
      have h4 : (A * 3 ^ oddCount t n) * 3 ^ oddCount m (iterT t n) =
          A * 3 ^ oddCount (t + m) n := by
        rw [hadd, Nat.pow_add]; ac_rfl
      have h5 : A * 3 ^ oddCount (t + m) n ≤ A * (B * 2 ^ (t + m)) :=
        Nat.mul_le_mul_left A h1
      have h6 : A * (B * 2 ^ (t + m)) = 2 ^ t * (A * B * 2 ^ m) := by
        rw [Nat.pow_add]; ac_rfl
      rw [← h6]
      exact Nat.le_trans h3 (by rw [h4]; exact h5)
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
  exact unconditional_bounded_deviation_evPer_and_bounded hn hAB hAB hlo_all hhi_all

-- ============================================================================
-- Section 5: Five-Fold Litmus (TMinus 1, 5, 17; ℤ_{(2)}; 5n+1 at n=7)
-- ============================================================================

private theorem iterTMinus_add (a b n : Nat) :
    iterTMinus (a + b) n = iterTMinus b (iterTMinus a n) := by
  induction a generalizing n with
  | zero => simp [iterTMinus]
  | succ a ih => rw [Nat.succ_add, iterTMinus, iterTMinus, ih]

private theorem oddCountMinus_add (a b n : Nat) :
    oddCountMinus (a + b) n = oddCountMinus a n + oddCountMinus b (iterTMinus a n) := by
  induction b with
  | zero => simp [oddCountMinus]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    simp only [oddCountMinus, ih]
    have hp : parityMinus (a + b) n = parityMinus b (iterTMinus a n) := by
      unfold parityMinus
      rw [iterTMinus_add]
    rw [hp]
    omega

private theorem iterTMinus_cycle_1 : iterTMinus 1 1 = 1 := by decide

private theorem iterTMinus_cycle_mul {p n : Nat} (hcyc : iterTMinus p n = n) :
    ∀ q : Nat, iterTMinus (q * p) n = n ∧ oddCountMinus (q * p) n = q * oddCountMinus p n := by
  intro q
  induction q with
  | zero => simp [iterTMinus, oddCountMinus]
  | succ q ih =>
    have hq : (q + 1) * p = q * p + p := by rw [Nat.add_mul, Nat.one_mul]
    rw [hq, iterTMinus_add, oddCountMinus_add, ih.1, ih.2, hcyc]
    refine ⟨rfl, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]

private theorem inEKMinus_1 (K : Nat) : InEKMinus K 1 := by
  have hall : ∀ k : Nat, iterTMinus k 1 = 1 ∧ oddCountMinus k 1 = k := by
    intro k
    induction k with
    | zero => simp [iterTMinus, oddCountMinus]
    | succ k ih =>
      have hT1 : iterTMinus (k + 1) 1 = 1 := by
        rw [iterTMinus_succ_right, ih.1]; decide
      have hp : parityMinus k 1 = 1 := by unfold parityMinus; rw [ih.1]
      have ho : oddCountMinus (k + 1) 1 = k + 1 := by
        simp only [oddCountMinus, hp, ih.2]
      exact ⟨hT1, ho⟩
  intro j hj _
  rw [(hall j).2]
  exact pow_lt_pow_left (by decide : 2 < 3) hj

private theorem inEKMinus_5 (K : Nat) : InEKMinus K 5 := by
  have hoc3 : oddCountMinus 3 5 = 2 := by decide
  have hrem_le : ∀ r : Nat, r < 3 → 2 ^ r ≤ 3 ^ oddCountMinus r 5 := by
    intro r hr
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> decide
  have hrem_lt : ∀ r : Nat, 1 ≤ r → r < 3 → 2 ^ r < 3 ^ oddCountMinus r 5 := by
    intro r hr1 hr3
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl <;> decide
  intro j hj _
  let q := j / 3
  let r := j % 3
  have hj_eq : j = q * 3 + r := by
    have h := Nat.div_add_mod j 3
    rw [Nat.mul_comm 3 (j / 3)] at h
    exact h.symm
  have hr_lt : r < 3 := Nat.mod_lt j (by decide)
  have hcyc := iterTMinus_cycle_mul TMinus_cycle_5 q
  have hS : oddCountMinus j 5 = q * 2 + oddCountMinus r 5 := by
    rw [hj_eq, oddCountMinus_add, hcyc.1, hcyc.2, hoc3]
  have hj2 : 2 ^ j = 2 ^ (q * 3 + r) := by rw [hj_eq]
  rw [hj2, hS, Nat.pow_add 2, Nat.pow_add 3, Nat.pow_mul 2 q 3, Nat.pow_mul 3 q 2]
  have h23 : 2 ^ 3 = 8 := by decide
  have h32 : 3 ^ 2 = 9 := by decide
  have hbase : 8 ^ q * 2 ^ r < 9 ^ q * 3 ^ oddCountMinus r 5 := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.pow_zero]
      simp only [Nat.one_mul]
      have hr1 : 1 ≤ r := by
        rw [hq0, Nat.zero_mul, Nat.zero_add] at hj_eq
        omega
      exact hrem_lt r hr1 hr_lt
    · have h89 : 8 ^ q < 9 ^ q := pow_lt_pow_left (by decide : 8 < 9) (by omega)
      have h1 : 8 ^ q * 2 ^ r < 9 ^ q * 2 ^ r :=
        Nat.mul_lt_mul_of_pos_right h89 (Nat.pow_pos (by decide))
      have h2 : 9 ^ q * 2 ^ r ≤ 9 ^ q * 3 ^ oddCountMinus r 5 :=
        Nat.mul_le_mul_left _ (hrem_le r hr_lt)
      exact Nat.lt_of_lt_of_le h1 h2
  have hL : (2 ^ q) ^ 3 = 8 ^ q := by
    rw [← Nat.pow_mul 2 q 3, Nat.mul_comm q 3, Nat.pow_mul 2 3 q, h23]
  have hR : (3 ^ q) ^ 2 = 9 ^ q := by
    rw [← Nat.pow_mul 3 q 2, Nat.mul_comm q 2, Nat.pow_mul 3 2 q, h32]
  rw [hL, hR]
  exact hbase

private theorem inEKMinus_17 (K : Nat) : InEKMinus K 17 := by
  have hoc11 : oddCountMinus 11 17 = 7 := by decide
  have hrem_le : ∀ r : Nat, r < 11 → 2 ^ r ≤ 3 ^ oddCountMinus r 17 := by
    intro r hr
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
        r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrem_lt : ∀ r : Nat, 1 ≤ r → r < 11 → 2 ^ r < 3 ^ oddCountMinus r 17 := by
    intro r hr1 hr11
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
        r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro j hj _
  let q := j / 11
  let r := j % 11
  have hj_eq : j = q * 11 + r := by
    have h := Nat.div_add_mod j 11
    rw [Nat.mul_comm 11 (j / 11)] at h
    exact h.symm
  have hr_lt : r < 11 := Nat.mod_lt j (by decide)
  have hcyc := iterTMinus_cycle_mul TMinus_cycle_17 q
  have hS : oddCountMinus j 17 = q * 7 + oddCountMinus r 17 := by
    rw [hj_eq, oddCountMinus_add, hcyc.1, hcyc.2, hoc11]
  have hj2 : 2 ^ j = 2 ^ (q * 11 + r) := by rw [hj_eq]
  rw [hj2, hS, Nat.pow_add 2, Nat.pow_add 3, Nat.pow_mul 2 q 11, Nat.pow_mul 3 q 7]
  have h211 : 2 ^ 11 = 2048 := by decide
  have h37 : 3 ^ 7 = 2187 := by decide
  have hbase : 2048 ^ q * 2 ^ r < 2187 ^ q * 3 ^ oddCountMinus r 17 := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.pow_zero]
      simp only [Nat.one_mul]
      have hr1 : 1 ≤ r := by
        rw [hq0, Nat.zero_mul, Nat.zero_add] at hj_eq
        omega
      exact hrem_lt r hr1 hr_lt
    · have hlt : 2048 ^ q < 2187 ^ q :=
        pow_lt_pow_left (by decide : 2048 < 2187) (by omega)
      have h1 : 2048 ^ q * 2 ^ r < 2187 ^ q * 2 ^ r :=
        Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))
      have h2 : 2187 ^ q * 2 ^ r ≤ 2187 ^ q * 3 ^ oddCountMinus r 17 :=
        Nat.mul_le_mul_left _ (hrem_le r hr_lt)
      exact Nat.lt_of_lt_of_le h1 h2
  have hL : (2 ^ q) ^ 11 = 2048 ^ q := by
    rw [← Nat.pow_mul 2 q 11, Nat.mul_comm q 11, Nat.pow_mul 2 11 q, h211]
  have hR : (3 ^ q) ^ 7 = 2187 ^ q := by
    rw [← Nat.pow_mul 3 q 7, Nat.mul_comm q 7, Nat.pow_mul 3 7 q, h37]
  rw [hL, hR]
  exact hbase

/-- **S4-C1b (Part 3 — Five-Fold Litmus Separations)**:
    Formalizes the exact behavior on `TMinus` (`1, 5, 17`) and `ℤ_{(2)}` separation failure. -/
theorem five_fold_litmus_S4_C1 :
    (∀ K : Nat, InEKMinus K 1 ∧ InEKMinus K 5 ∧ InEKMinus K 17) ∧
    (iterTMinus 1 1 = 1 ∧ iterTMinus 3 5 = 5 ∧ iterTMinus 11 17 = 17) ∧
    (∀ M₁ : Nat, ∃ k : Nat, M₁ * 2 ^ k < 3 ^ oddCountMinus k 5) ∧
    (∀ M₁ : Nat, ∃ k : Nat, M₁ * 2 ^ k < 3 ^ oddCountMinus k 17) ∧
    (1 < 3 * 2 ^ 3 ∧ 9 < 3 * 2 ^ 3 ∧ 2 ^ 3 ∣ (9 - 1) ∧ 1 ≠ 9) := by
  refine ⟨fun K => ⟨inEKMinus_1 K, inEKMinus_5 K, inEKMinus_17 K⟩,
    ⟨iterTMinus_cycle_1, TMinus_cycle_5, TMinus_cycle_17⟩, ?_, ?_, by decide⟩
  · intro M₁
    let m := 8 * M₁ + 1
    refine ⟨3 * m, ?_⟩
    have hoc3 : oddCountMinus 3 5 = 2 := by decide
    have hcyc := iterTMinus_cycle_mul TMinus_cycle_5 m
    have hS : oddCountMinus (3 * m) 5 = 2 * m := by
      rw [Nat.mul_comm 3 m, hcyc.2, hoc3, Nat.mul_comm]
    rw [hS, Nat.pow_mul 2 3 m, Nat.pow_mul 3 2 m]
    have h23 : 2 ^ 3 = 8 := by decide
    have h32 : 3 ^ 2 = 9 := by decide
    rw [h23, h32]
    have hdom := pow_succ_linear_dominates 8 m
    have hlt : 8 * (M₁ * 8 ^ m) < 8 * 9 ^ m := by
      have h1 : 8 * (M₁ * 8 ^ m) < m * 8 ^ m := by
        have hlt_m : 8 * M₁ < m := by dsimp [m]; omega
        have hL : 8 * (M₁ * 8 ^ m) = (8 * M₁) * 8 ^ m := by ac_rfl
        rw [hL]
        exact Nat.mul_lt_mul_of_pos_right hlt_m (Nat.pow_pos (by decide))
      exact Nat.lt_of_lt_of_le h1 hdom
    exact Nat.lt_of_mul_lt_mul_left hlt
  · intro M₁
    let m := 2048 * M₁ + 1
    refine ⟨11 * m, ?_⟩
    have hoc11 : oddCountMinus 11 17 = 7 := by decide
    have hcyc := iterTMinus_cycle_mul TMinus_cycle_17 m
    have hS : oddCountMinus (11 * m) 17 = 7 * m := by
      rw [Nat.mul_comm 11 m, hcyc.2, hoc11, Nat.mul_comm]
    rw [hS, Nat.pow_mul 2 11 m, Nat.pow_mul 3 7 m]
    have h211 : 2 ^ 11 = 2048 := by decide
    have h37 : 3 ^ 7 = 2187 := by decide
    rw [h211, h37]
    have hdom := pow_succ_linear_dominates 2048 m
    have hstep : 2048 * 2049 ^ m ≤ 2048 * 2187 ^ m :=
      Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left (by decide : 2049 ≤ 2187) m)
    have hlt : 2048 * (M₁ * 2048 ^ m) < 2048 * 2187 ^ m := by
      have h1 : 2048 * (M₁ * 2048 ^ m) < m * 2048 ^ m := by
        have hlt_m : 2048 * M₁ < m := by dsimp [m]; omega
        have hL : 2048 * (M₁ * 2048 ^ m) = (2048 * M₁) * 2048 ^ m := by ac_rfl
        rw [hL]
        exact Nat.mul_lt_mul_of_pos_right hlt_m (Nat.pow_pos (by decide))
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans hdom hstep)
    exact Nat.lt_of_mul_lt_mul_left hlt

/-- Compressed `5n+1` map `T₅`, iterate `iterT5`, parity `parity5`, and odd-step counter `oddCount5`. -/
def T5 (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (5 * n + 1) / 2

def iterT5 : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterT5 k (T5 n)

def parity5 (k n : Nat) : Nat :=
  (iterT5 k n) % 2

def oddCount5 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => oddCount5 k n + parity5 k n

/-- Concrete `5n+1` growth witness at `n = 7` over 50 compressed steps:
    `S_50^{(5)}(7) = 29` with `5^29 > 10^5 * 2^50` (surplus > 165,000). -/
theorem five_n_plus_1_seven_growth_witness :
    oddCount5 50 7 = 29 ∧ 100000 * 2 ^ 50 < 5 ^ 29 := by decide

end CollatzResearch
