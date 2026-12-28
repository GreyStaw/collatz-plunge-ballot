import Paper2Formalization.Basic
import Paper2Formalization.Constants
import Paper2Formalization.LocalBinomial

/-!
# Section 3.3: Flat-Tent Halving-Bootstrap Survival Bounds (Lemma 3.2)

Formalizes Lemma 3.2 (`lem:survival`) in full:
- Finite Bernoulli(`α`) product measure `wordWeight`, `probA`, `expA` on `{0, 1}^M`.
- Unified forward (`Z_t = S_t - α t`, `κ = α`) and reversed (`\widetilde{Z}_t = α t - S_t`,
  `κ = 1 - α`) random walks and survival probabilities `p_fwd(M, b)` and `p_rev(M, b)`.
- Step 1: Finite-sum Doob optional stopping overshoot inequality (3.5).
- Step 2: Triangular tent inequality and half-horizon conditioning (3.6).
- Step 3: Exact algebraic shifted-lattice tent sum `≤ H/2 + 1/2 + 1/(8H)` and halving
  recurrence (3.7).
- Step 4: Halving strong induction for `M ≥ 80` (forward) and `M ≥ 250` (reversed)
  closing with `C_B^fwd = 3.313138` and `C_B^rev = 3.406394`.
- Step 5: Kernel-verified fixed-precision coarse-bin Pascal DP certificates (zero `native_decide`)
  covering all `1 ≤ M < M_base` and all `b ≥ 0`.
-/

namespace Paper2Formalization

open scoped Classical BigOperators
open Real Finset

/-! ### Finite Product Bernoulli(`α`) Measure on `{0, 1}^M` -/

/-- Exact Bernoulli(`α`) product weight of a binary word `w`. -/
noncomputable def wordWeight (w : List Bool) : ℝ :=
  α ^ oddCount w * (1 - α) ^ (w.length - oddCount w)

theorem wordWeight_pos (w : List Bool) : 0 < wordWeight w := by
  unfold wordWeight
  exact mul_pos (pow_pos α_pos _) (pow_pos one_sub_α_pos _)

theorem wordWeight_nonneg (w : List Bool) : 0 ≤ wordWeight w := (wordWeight_pos w).le

@[simp] theorem wordWeight_nil : wordWeight [] = 1 := by
  simp [wordWeight]

@[simp] theorem wordWeight_cons_false (w : List Bool) :
    wordWeight (false :: w) = (1 - α) * wordWeight w := by
  unfold wordWeight
  have hle := oddCount_le_length w
  have hsub : (false :: w).length - oddCount (false :: w) = (w.length - oddCount w) + 1 := by
    simp; omega
  rw [hsub, oddCount_cons_false, pow_succ]
  ring

@[simp] theorem wordWeight_cons_true (w : List Bool) :
    wordWeight (true :: w) = α * wordWeight w := by
  unfold wordWeight
  have hsub : (true :: w).length - oddCount (true :: w) = w.length - oddCount w := by
    simp
  rw [hsub, oddCount_cons_true, pow_succ]
  ring

theorem wordWeight_append (u v : List Bool) :
    wordWeight (u ++ v) = wordWeight u * wordWeight v := by
  unfold wordWeight
  have hu := oddCount_le_length u
  have hv := oddCount_le_length v
  have hsub : (u ++ v).length - oddCount (u ++ v) =
      (u.length - oddCount u) + (v.length - oddCount v) := by
    rw [List.length_append, oddCount_append]; omega
  rw [hsub, oddCount_append, pow_add, pow_add]
  ring

theorem oddCount_reverse (w : List Bool) : oddCount w.reverse = oddCount w := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    rw [List.reverse_cons, oddCount_append, ih]
    cases b <;> simp [oddCount_cons_false, oddCount_cons_true, oddCount_nil]

theorem wordWeight_reverse (w : List Bool) : wordWeight w.reverse = wordWeight w := by
  unfold wordWeight
  rw [oddCount_reverse, List.length_reverse]

/-- Exact sum decomposition over `allWords (M₁ + M₂)` into prefix `allWords M₁` and suffix `allWords M₂`. -/
theorem sum_allWords_add {β : Type*} [AddCommMonoid β] (M₁ M₂ : ℕ) (f : List Bool → β) :
    ∑ w ∈ allWords (M₁ + M₂), f w =
      ∑ u ∈ allWords M₁, ∑ v ∈ allWords M₂, f (u ++ v) := by
  have heq : allWords (M₁ + M₂) =
      ((allWords M₁) ×ˢ (allWords M₂)).image (fun p => p.1 ++ p.2) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_product, mem_allWords_iff]
    constructor
    · intro hlen
      refine ⟨(w.take M₁, w.drop M₁), ⟨?_, ?_⟩, List.take_append_drop M₁ w⟩
      · rw [List.length_take, hlen]; omega
      · rw [List.length_drop, hlen]; omega
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      rw [List.length_append, hu, hv]
  have hinj : Set.InjOn (fun p : List Bool × List Bool => p.1 ++ p.2)
      (((allWords M₁) ×ˢ (allWords M₂) : Finset _) : Set _) := by
    intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
    simp only [Finset.mem_coe, Finset.mem_product, mem_allWords_iff] at h₁ h₂
    have hlen : u₁.length = u₂.length := by rw [h₁.1, h₂.1]
    have ⟨hu, hv⟩ := List.append_inj hEq hlen
    exact Prod.ext hu hv
  rw [heq, Finset.sum_image hinj, Finset.sum_product]

theorem sum_allWords_one {β : Type*} [AddCommMonoid β] (f : List Bool → β) :
    ∑ w ∈ allWords 1, f w = f [false] + f [true] := by
  have h1 : allWords 1 = {[false], [true]} := by decide
  rw [h1, Finset.sum_pair (by decide : ([false] : List Bool) ≠ [true])]

theorem sum_allWords_succ_right (M : ℕ) (f : List Bool → ℝ) :
    ∑ w ∈ allWords (M + 1), wordWeight w * f w =
      ∑ u ∈ allWords M, wordWeight u * ((1 - α) * f (u ++ [false]) + α * f (u ++ [true])) := by
  rw [sum_allWords_add M 1]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_allWords_one]
  rw [wordWeight_append, wordWeight_append, wordWeight_cons_false, wordWeight_cons_true, wordWeight_nil]
  ring

theorem sum_wordWeight_allWords (M : ℕ) :
    ∑ w ∈ allWords M, wordWeight w = 1 := by
  induction M with
  | zero =>
    have h0 : allWords 0 = {[]} := by decide
    rw [h0, Finset.sum_singleton, wordWeight_nil]
  | succ M ih =>
    have h := sum_allWords_succ_right M (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [h]
    have h1 : ∀ u ∈ allWords M, wordWeight u * ((1 - α) + α) = wordWeight u := fun u _ => by ring
    rw [Finset.sum_congr rfl h1, ih]

/-- Product Bernoulli(`α`) probability of a predicate `P` on `{0, 1}^M`. -/
noncomputable def probA (M : ℕ) (P : List Bool → Prop) : ℝ :=
  ∑ w ∈ (allWords M).filter P, wordWeight w

/-- Product Bernoulli(`α`) expectation of `f` on `{0, 1}^M`. -/
noncomputable def expA (M : ℕ) (f : List Bool → ℝ) : ℝ :=
  ∑ w ∈ allWords M, wordWeight w * f w

theorem probA_nonneg (M : ℕ) (P : List Bool → Prop) : 0 ≤ probA M P :=
  Finset.sum_nonneg fun w _ => wordWeight_nonneg w

theorem probA_le_one (M : ℕ) (P : List Bool → Prop) : probA M P ≤ 1 := by
  unfold probA
  calc
    ∑ w ∈ (allWords M).filter P, wordWeight w
        ≤ ∑ w ∈ allWords M, wordWeight w :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun w _ _ => wordWeight_nonneg w)
    _ = 1 := sum_wordWeight_allWords M

theorem probA_mono (M : ℕ) {P Q : List Bool → Prop} (h : ∀ w ∈ allWords M, P w → Q w) :
    probA M P ≤ probA M Q := by
  unfold probA
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => wordWeight_nonneg w)
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, h w hw.1 hw.2⟩

theorem probA_eq_sum_filter (M : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    probA M P = ∑ w ∈ (allWords M).filter P, wordWeight w := by
  unfold probA
  congr 1
  ext w
  simp

/-- Exact cardinality of length-`M` words of weight `r` is `Nat.choose M r`. -/
theorem card_allWords_oddCount (M r : ℕ) :
    ((allWords M).filter (fun w => oddCount w = r)).card = Nat.choose M r := by
  induction M generalizing r with
  | zero =>
    have h0 : allWords 0 = {[]} := by decide
    rw [h0]
    cases r with
    | zero => decide
    | succ r => simp [Finset.filter_singleton, oddCount_nil]
  | succ M ih =>
    have hsplit : (allWords (M + 1)).filter (fun w => oddCount w = r) =
        ((allWords M).filter (fun w => oddCount w = r)).image (List.cons false) ∪
        (if r = 0 then ∅ else ((allWords M).filter (fun w => oddCount w = r - 1)).image (List.cons true)) := by
      ext w
      cases w with
      | nil =>
        simp only [Finset.mem_filter, mem_allWords_iff, List.length_nil, Nat.zero_ne_add_one,
          false_and, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false,
          exists_false, false_or]
        split_ifs <;> simp
      | cons b ws =>
        cases b
        · simp only [Finset.mem_filter, mem_allWords_iff, List.length_cons, Nat.add_right_cancel_iff,
            oddCount_cons_false, Finset.mem_union, Finset.mem_image, List.cons.injEq, true_and,
            exists_eq_right, Bool.true_eq_false, Bool.false_eq_true, false_and, and_false,
            exists_false]
          split_ifs <;> simp
        · simp only [Finset.mem_filter, mem_allWords_iff, List.length_cons, Nat.add_right_cancel_iff,
            oddCount_cons_true, Finset.mem_union, Finset.mem_image, List.cons.injEq,
            Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, exists_false, false_or]
          split_ifs with hr
          · subst hr; simp
          · simp only [Finset.mem_image, Finset.mem_filter, mem_allWords_iff, List.cons.injEq,
              true_and, exists_eq_right]
            constructor
            · rintro ⟨hlen, hodd⟩; exact ⟨hlen, by omega⟩
            · rintro ⟨hlen, hodd⟩; exact ⟨hlen, by omega⟩
    rw [hsplit, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih r]
      cases r with
      | zero => simp
      | succ r' =>
        simp only [Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih r',
            Nat.choose_succ_succ, add_comm]
    · rw [Finset.disjoint_left]
      intro w h1 h2
      rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
      split_ifs at h2 with hr
      · exact Finset.not_mem_empty _ h2
      · rcases Finset.mem_image.mp h2 with ⟨v, _, hv⟩
        cases hv

/-- Point-mass upper bound for `oddCount w = r` on `{0, 1}^M` from Lemma 3.1. -/
theorem probA_oddCount_eq_le (M : ℕ) (hM : 1 ≤ M) (r : ℕ) :
    probA M (fun w => oddCount w = r) ≤ C_loc / Real.sqrt (M : ℝ) := by
  by_cases hr : r ≤ M
  · rw [probA_eq_sum_filter]
    have hconst : ∀ w ∈ (allWords M).filter (fun w => oddCount w = r),
        wordWeight w = α ^ r * (1 - α) ^ (M - r) := by
      intro w hw
      simp only [Finset.mem_filter, mem_allWords_iff] at hw
      unfold wordWeight
      rw [hw.1, hw.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_allWords_oddCount M r, nsmul_eq_mul]
    have hmul : (Nat.choose M r : ℝ) * (α ^ r * (1 - α) ^ (M - r)) = binomPMF M r := by
      unfold binomPMF; ring
    rw [hmul]
    exact local_binomial_cap M r hM hr
  · have hemp : (allWords M).filter (fun w => oddCount w = r) = ∅ := by
      ext w
      simp only [Finset.mem_filter, mem_allWords_iff, Finset.not_mem_empty, iff_false, not_and]
      intro hlen hodd
      have := oddCount_le_length w
      omega
    rw [probA_eq_sum_filter, hemp, Finset.sum_empty]
    unfold C_loc
    positivity

/-! ### Unified Forward (`isRev = false`) and Reversed (`isRev = true`) Random Walks -/

/-- Unified zero-mean walk:
- `isRev = false` (forward): `Z_t(w) = S_t(w) - α t`, downward step `-α`.
- `isRev = true` (reversed): `\widetilde{Z}_t(w) = α t - S_t(w)`, downward step `-(1 - α)`. -/
noncomputable def Z_walk (isRev : Bool) (t : ℕ) (w : List Bool) : ℝ :=
  if isRev then α * (t : ℝ) - (oddCount (w.take t) : ℝ)
  else (oddCount (w.take t) : ℝ) - α * (t : ℝ)

/-- Downward step magnitude `κ ∈ {α, 1 - α}`. -/
noncomputable def κ_walk (isRev : Bool) : ℝ :=
  if isRev then 1 - α else α

/-- Single-step increment of `Z_walk`. -/
noncomputable def stepVal (isRev : Bool) (bit : Bool) : ℝ :=
  if isRev then (if bit then -(1 - α) else α) else (if bit then 1 - α else -α)

theorem κ_walk_pos (isRev : Bool) : 0 < κ_walk isRev := by
  cases isRev
  · exact α_pos
  · exact one_sub_α_pos

theorem stepVal_ge_neg_κ (isRev bit : Bool) : -κ_walk isRev ≤ stepVal isRev bit := by
  cases isRev <;> cases bit <;> simp only [κ_walk, stepVal, Bool.false_eq_true, ↓reduceIte]
  · exact le_rfl
  · linarith only [α_pos, one_sub_α_pos]
  · linarith only [α_pos, one_sub_α_pos]
  · exact le_rfl

theorem stepVal_mean_zero (isRev : Bool) :
    (1 - α) * stepVal isRev false + α * stepVal isRev true = 0 := by
  cases isRev <;> simp [stepVal] <;> ring

@[simp] theorem Z_walk_zero (isRev : Bool) (w : List Bool) : Z_walk isRev 0 w = 0 := by
  cases isRev <;> simp [Z_walk, oddCount_nil]

theorem Z_walk_snoc (isRev : Bool) (m : ℕ) (u : List Bool) (hu : u.length = m) (bit : Bool) :
    Z_walk isRev (m + 1) (u ++ [bit]) = Z_walk isRev m u + stepVal isRev bit := by
  have htake : (u ++ [bit]).take (m + 1) = u ++ [bit] := by
    rw [List.take_of_length_le]; simp [hu]
  have htake_u : u.take m = u := List.take_of_length_le hu.le
  unfold Z_walk
  rw [htake, htake_u, oddCount_append]
  cases isRev <;> cases bit <;>
    simp [stepVal, oddCount_cons_false, oddCount_cons_true, oddCount_nil] <;> ring

theorem Z_walk_append_of_le (isRev : Bool) {t : ℕ} (u v : List Bool) (ht : t ≤ u.length) :
    Z_walk isRev t (u ++ v) = Z_walk isRev t u := by
  unfold Z_walk
  rw [List.take_append_of_le_length ht]

/-- Survival event `τ_b > M`: `Z_walk isRev t w ≥ -b` for all `1 ≤ t ≤ M`. -/
def survWalk (isRev : Bool) (b : ℝ) (M : ℕ) (w : List Bool) : Prop :=
  ∀ t, 1 ≤ t → t ≤ M → -b ≤ Z_walk isRev t w

/-- Survival probability `p(M, b) = P_α(τ_b > M)`. -/
noncomputable def p_walk (isRev : Bool) (M : ℕ) (b : ℝ) : ℝ :=
  probA M (survWalk isRev b M)

noncomputable abbrev p_fwd (M : ℕ) (b : ℝ) : ℝ := p_walk false M b
noncomputable abbrev p_rev (M : ℕ) (b : ℝ) : ℝ := p_walk true M b

noncomputable def C_B_fwd : ℝ := 3313138 / 10 ^ 6
noncomputable def C_B_rev : ℝ := 3406394 / 10 ^ 6

noncomputable def C_B_walk (isRev : Bool) : ℝ := if isRev then C_B_rev else C_B_fwd

theorem survWalk_append_iff (isRev : Bool) (b : ℝ) (m : ℕ) (u v : List Bool) (hu : u.length = m) :
    survWalk isRev b m (u ++ v) ↔ survWalk isRev b m u := by
  constructor <;> intro h t ht1 htm
  · have := h t ht1 htm; rwa [Z_walk_append_of_le isRev u v (by omega)] at this
  · rw [Z_walk_append_of_le isRev u v (by omega)]; exact h t ht1 htm

theorem survWalk_mono_b (isRev : Bool) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (M : ℕ) (w : List Bool) :
    survWalk isRev b₁ M w → survWalk isRev b₂ M w := by
  intro h t ht1 htM
  linarith [h t ht1 htM]

theorem p_walk_mono_b (isRev : Bool) (M : ℕ) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    p_walk isRev M b₁ ≤ p_walk isRev M b₂ :=
  probA_mono M fun w _ hw => survWalk_mono_b isRev hb M w hw

/-! ### Step 1: Finite-Sum Doob Optional Stopping Overshoot (eq. (3.5)) -/

/-- Value of the stopped walk `W_{τ_b ∧ m}(w)` defined recursively on `m`. -/
noncomputable def stopVal (isRev : Bool) (b : ℝ) : ℕ → List Bool → ℝ
  | 0, _ => 0
  | m + 1, w => if survWalk isRev b m w then Z_walk isRev (m + 1) w else stopVal isRev b m w

private theorem stopVal_append_of_le (isRev : Bool) (b : ℝ) (m : ℕ) (u v : List Bool)
    (hu : m ≤ u.length) :
    stopVal isRev b m (u ++ v) = stopVal isRev b m u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [stopVal]
    have hsurv : survWalk isRev b m (u ++ v) ↔ survWalk isRev b m u := by
      constructor <;> intro h t ht1 htm
      · have := h t ht1 htm; rwa [Z_walk_append_of_le isRev u v (by omega)] at this
      · rw [Z_walk_append_of_le isRev u v (by omega)]; exact h t ht1 htm
    rw [hsurv, Z_walk_append_of_le isRev u v hu, ih (by omega)]

private theorem stopVal_eq_Z_of_surv (isRev : Bool) (b : ℝ) (m : ℕ) (w : List Bool)
    (hsurv : survWalk isRev b m w) :
    stopVal isRev b m w = Z_walk isRev m w := by
  cases m with
  | zero => simp [stopVal]
  | succ m =>
    have hprev : survWalk isRev b m w := fun t ht1 htm => hsurv t ht1 (by omega)
    simp [stopVal, hprev]

private theorem stopVal_ge_neg_barrier (isRev : Bool) {b : ℝ} (hb : 0 ≤ b) (m : ℕ)
    (w : List Bool) (hw : w.length = m) :
    -(b + κ_walk isRev) ≤ stopVal isRev b m w := by
  induction m generalizing w with
  | zero =>
    simp only [stopVal]
    linarith [κ_walk_pos isRev]
  | succ m ih =>
    have hne : w ≠ [] := by intro h; simp [h] at hw
    set u := w.dropLast
    set bit := w.getLast hne
    have hweq : w = u ++ [bit] := (List.dropLast_append_getLast hne).symm
    have hu : u.length = m := by simp [u, hw]
    rw [hweq]
    simp only [stopVal]
    rw [survWalk_append_iff isRev b m u [bit] hu]
    split_ifs with hsurv
    · rw [Z_walk_snoc isRev m u hu bit]
      have hZu : -b ≤ Z_walk isRev m u := by
        cases m with
        | zero => simp; linarith
        | succ m' => exact hsurv (m' + 1) (by omega) le_rfl
      linarith [stepVal_ge_neg_κ isRev bit]
    · rw [stopVal_append_of_le isRev b m u [bit] hu.ge]
      exact ih u hu

private theorem expA_stopVal_eq_zero (isRev : Bool) (b : ℝ) (M : ℕ) :
    expA M (stopVal isRev b M) = 0 := by
  induction M with
  | zero =>
    unfold expA
    have h0 : allWords 0 = {[]} := by decide
    rw [h0, Finset.sum_singleton, stopVal, mul_zero]
  | succ M ih =>
    unfold expA at ih ⊢
    rw [sum_allWords_succ_right M (stopVal isRev b (M + 1))]
    have hinner : ∀ u ∈ allWords M,
        wordWeight u * ((1 - α) * stopVal isRev b (M + 1) (u ++ [false]) +
          α * stopVal isRev b (M + 1) (u ++ [true])) =
        wordWeight u * stopVal isRev b M u := by
      intro u hu
      have hlen : u.length = M := (mem_allWords_iff _ _).mp hu
      simp only [stopVal, survWalk_append_iff isRev b M u _ hlen]
      split_ifs with hsurv
      · rw [Z_walk_snoc isRev M u hlen false, Z_walk_snoc isRev M u hlen true,
            stopVal_eq_Z_of_surv isRev b M u hsurv]
        have hmz := stepVal_mean_zero isRev
        calc
          wordWeight u * ((1 - α) * (Z_walk isRev M u + stepVal isRev false) +
              α * (Z_walk isRev M u + stepVal isRev true))
              = wordWeight u * (Z_walk isRev M u +
                  ((1 - α) * stepVal isRev false + α * stepVal isRev true)) := by ring
          _ = wordWeight u * Z_walk isRev M u := by rw [hmz, add_zero]
      · rw [stopVal_append_of_le isRev b M u [false] hlen.ge,
            stopVal_append_of_le isRev b M u [true] hlen.ge]
        ring
    rw [Finset.sum_congr rfl hinner, ih]

/-- Step 1 (eq. (3.5)): Doob overshoot inequality retaining `-κ * p(M, b)`. -/
theorem doob_overshoot (isRev : Bool) (M : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∑ w ∈ (allWords M).filter (survWalk isRev b M),
        wordWeight w * (Z_walk isRev M w + b) ≤
      b + κ_walk isRev - κ_walk isRev * p_walk isRev M b := by
  have hnonneg : ∀ w ∈ allWords M, 0 ≤ wordWeight w * (stopVal isRev b M w + b + κ_walk isRev) := by
    intro w hw
    have hlen := (mem_allWords_iff _ _).mp hw
    have hge := stopVal_ge_neg_barrier isRev hb M w hlen
    exact mul_nonneg (wordWeight_nonneg w) (by linarith)
  have hsub :
      ∑ w ∈ (allWords M).filter (survWalk isRev b M),
        wordWeight w * (Z_walk isRev M w + b + κ_walk isRev) ≤
      ∑ w ∈ allWords M, wordWeight w * (stopVal isRev b M w + b + κ_walk isRev) := by
    have heq : ∑ w ∈ (allWords M).filter (survWalk isRev b M),
          wordWeight w * (Z_walk isRev M w + b + κ_walk isRev) =
        ∑ w ∈ (allWords M).filter (survWalk isRev b M),
          wordWeight w * (stopVal isRev b M w + b + κ_walk isRev) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [stopVal_eq_Z_of_surv isRev b M w (Finset.mem_filter.mp hw).2]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun w hw _ => hnonneg w hw)
  have hrhs : ∑ w ∈ allWords M, wordWeight w * (stopVal isRev b M w + b + κ_walk isRev) =
      b + κ_walk isRev := by
    have hsplit : ∀ w ∈ allWords M,
        wordWeight w * (stopVal isRev b M w + b + κ_walk isRev) =
        wordWeight w * stopVal isRev b M w + (b + κ_walk isRev) * wordWeight w := fun w _ => by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_wordWeight_allWords M]
    have h0 : ∑ w ∈ allWords M, wordWeight w * stopVal isRev b M w = 0 := expA_stopVal_eq_zero isRev b M
    rw [h0, zero_add, mul_one]
  have hlhs : ∑ w ∈ (allWords M).filter (survWalk isRev b M),
        wordWeight w * (Z_walk isRev M w + b + κ_walk isRev) =
      (∑ w ∈ (allWords M).filter (survWalk isRev b M), wordWeight w * (Z_walk isRev M w + b)) +
        κ_walk isRev * p_walk isRev M b := by
    unfold p_walk probA
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  linarith

/-! ### Steps 2 & 3: Triangular Tent Inequality and Exact Shifted-Lattice Tent Sum -/

/-- Exact shifted-lattice tent sum:
`∑_{j ∈ S, a ≤ j < a + H} (1 - (j - a)/H) ≤ H/2 + 1/2 + 1/(8H)`. -/
theorem tent_lattice_sum_le (S : Finset ℤ) (a : ℝ) {H : ℝ} (hH : 0 < H) :
    ∑ j ∈ S.filter (fun j : ℤ => a ≤ (j : ℝ) ∧ (j : ℝ) < a + H),
        (1 - ((j : ℝ) - a) / H) ≤
      H / 2 + 1 / 2 + 1 / (8 * H) := by
  set j₀ : ℤ := Int.ceil a
  set y₀ : ℝ := (j₀ : ℝ) - a
  have hy₀_ge : 0 ≤ y₀ := sub_nonneg.mpr (Int.le_ceil a)
  have hy₀_lt : y₀ < 1 := by
    have := Int.ceil_lt_add_one a
    dsimp only [y₀, j₀]; linarith
  by_cases hHy : H ≤ y₀
  · have hemp : S.filter (fun j : ℤ => a ≤ (j : ℝ) ∧ (j : ℝ) < a + H) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.not_mem_empty, iff_false, not_and]
      intro _ h1 h2
      have hceil : j₀ ≤ j := Int.ceil_le.mpr h1
      have hceilR : (j₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hceil
      dsimp only [y₀] at hHy
      linarith
    rw [hemp, Finset.sum_empty]
    positivity
  · push_neg at hHy
    have hdiff_pos : 0 < H - y₀ := sub_pos.mpr hHy
    set K : ℕ := Nat.floor (H - y₀)
    set δ : ℝ := (H - y₀) - (K : ℝ)
    have hδ_ge : 0 ≤ δ := sub_nonneg.mpr (Nat.floor_le hdiff_pos.le)
    have hδ_lt : δ < 1 := by
      have := Nat.lt_floor_add_one (H - y₀)
      dsimp only [δ, K]; linarith
    have hsub : S.filter (fun j : ℤ => a ≤ (j : ℝ) ∧ (j : ℝ) < a + H) ⊆
        (Finset.range (K + 1)).image (fun i : ℕ => j₀ + (i : ℤ)) := by
      intro j hj
      simp only [Finset.mem_filter] at hj
      have hceil : j₀ ≤ j := Int.ceil_le.mpr hj.2.1
      set i : ℕ := (j - j₀).toNat
      have hi_eq : j₀ + (i : ℤ) = j := by
        dsimp only [i]; rw [Int.toNat_of_nonneg (by omega)]; ring
      have hi_lt : (i : ℝ) < H - y₀ := by
        have : (j : ℝ) = (j₀ : ℝ) + (i : ℝ) := by exact_mod_cast hi_eq.symm
        dsimp only [y₀] at *; linarith [hj.2.2]
      have hi_le_K : i ≤ K := Nat.le_floor hi_lt.le
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hi_eq⟩
    have hterm_nonneg : ∀ j ∈ (Finset.range (K + 1)).image (fun i : ℕ => j₀ + (i : ℤ)),
        0 ≤ 1 - ((j : ℝ) - a) / H := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      have hi_le : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hiR : (i : ℝ) ≤ (K : ℝ) := by exact_mod_cast hi_le
      have hle_H : ((j₀ + (i : ℤ) : ℤ) : ℝ) - a ≤ H := by
        push_cast; dsimp only [y₀, δ] at *; linarith
      rw [sub_nonneg, div_le_one hH]
      exact hle_H
    have h1 : ∑ j ∈ S.filter (fun j : ℤ => a ≤ (j : ℝ) ∧ (j : ℝ) < a + H),
          (1 - ((j : ℝ) - a) / H) ≤
        ∑ j ∈ (Finset.range (K + 1)).image (fun i : ℕ => j₀ + (i : ℤ)),
          (1 - ((j : ℝ) - a) / H) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hterm_nonneg j hj)
    have hinj : Function.Injective (fun i : ℕ => j₀ + (i : ℤ)) :=
      fun _ _ h => Int.ofNat.inj (add_left_cancel h)
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)] at h1
    have hsum_eval :
        ∑ i ∈ Finset.range (K + 1), (1 - (((j₀ + (i : ℤ) : ℤ) : ℝ) - a) / H) =
          (((K : ℝ) + δ) ^ 2 + ((K : ℝ) + δ) + δ * (1 - δ)) / (2 * H) := by
      have hterm : ∀ i ∈ Finset.range (K + 1),
          1 - (((j₀ + (i : ℤ) : ℤ) : ℝ) - a) / H = ((K : ℝ) + δ - (i : ℝ)) / H := by
        intro i _
        push_cast
        have hKd : (K : ℝ) + δ = H - y₀ := by dsimp only [δ]; ring
        rw [hKd]
        dsimp only [y₀]
        field_simp [hH.ne']
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsum_nat : (∑ i ∈ Finset.range (K + 1), (i : ℝ)) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
        have hnat : 2 * ∑ i ∈ Finset.range (K + 1), i = K * (K + 1) := by
          have := Finset.sum_range_id (K + 1)
          have hmul := Nat.mul_div_cancel' (Nat.even_mul_succ_self K).two_dvd
          have h2 : ∑ i ∈ Finset.range (K + 1), i = (K + 1) * K / 2 := by
            simpa [Nat.add_sub_cancel] using this
          rw [h2, mul_comm (K + 1) K]
          exact hmul
        have hR : (2 : ℝ) * ∑ i ∈ Finset.range (K + 1), (i : ℝ) = (K : ℝ) * ((K : ℝ) + 1) := by
          have hcast := congrArg (Nat.cast (R := ℝ)) hnat
          push_cast at hcast
          exact hcast
        linarith
      rw [hsum_nat]
      push_cast
      field_simp [hH.ne']
      ring
    rw [hsum_eval] at h1
    refine le_trans h1 ?_
    have hKd : (K : ℝ) + δ = H - y₀ := by dsimp only [δ]; ring
    have hKd_le : (K : ℝ) + δ ≤ H := by linarith
    have hKd_nn : 0 ≤ (K : ℝ) + δ := by linarith
    have hδ_quad : δ * (1 - δ) ≤ 1 / 4 := by nlinarith only [sq_nonneg (δ - 1 / 2)]
    have hsq : ((K : ℝ) + δ) ^ 2 ≤ H ^ 2 := by nlinarith only [hKd_le, hKd_nn, hH]
    have hnum : ((K : ℝ) + δ) ^ 2 + ((K : ℝ) + δ) + δ * (1 - δ) ≤ H ^ 2 + H + 1 / 4 :=
      add_le_add (add_le_add hsq hKd_le) hδ_quad
    have hdiv : (((K : ℝ) + δ) ^ 2 + ((K : ℝ) + δ) + δ * (1 - δ)) / (2 * H) ≤
        (H ^ 2 + H + 1 / 4) / (2 * H) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    refine le_trans hdiv ?_
    have heq : (H ^ 2 + H + 1 / 4) / (2 * H) = H / 2 + 1 / 2 + 1 / (8 * H) := by
      field_simp [hH.ne']; ring
    exact heq.le

/-- Helper: conditional tent expectation over the second half `v ∈ allWords M₂`. -/
private theorem cond_tent_sum_le (isRev : Bool) (M₁ M₂ : ℕ) (hM₂ : 1 ≤ M₂)
    (b H : ℝ) (hH : 0 < H) (u : List Bool) (hu : u.length = M₁) :
    ∑ v ∈ (allWords M₂).filter (fun v =>
        0 ≤ Z_walk isRev (M₁ + M₂) (u ++ v) + b ∧ Z_walk isRev (M₁ + M₂) (u ++ v) + b < H),
      wordWeight v * (1 - (Z_walk isRev (M₁ + M₂) (u ++ v) + b) / H) ≤
    (C_loc / Real.sqrt (M₂ : ℝ)) * (H / 2 + 1 / 2 + 1 / (8 * H)) := by
  -- Express `Z_walk isRev (M₁ + M₂) (u ++ v) + b` as `(j(v) : ℝ) - a` where `j(v) ∈ ℤ`
  -- is either `oddCount v` (`isRev = false`) or `M₂ - oddCount v` (`isRev = true`).
  let jfun : List Bool → ℤ := fun v =>
    if isRev then ((M₂ - oddCount v : ℕ) : ℤ) else (oddCount v : ℤ)
  set a : ℝ :=
    if isRev then (M₂ : ℝ) - (α * ((M₁ + M₂ : ℕ) : ℝ) - (oddCount u : ℝ) + b)
    else α * ((M₁ + M₂ : ℕ) : ℝ) - (oddCount u : ℝ) - b
  have hZ_eq : ∀ v ∈ allWords M₂,
      Z_walk isRev (M₁ + M₂) (u ++ v) + b = (jfun v : ℝ) - a := by
    intro v hv
    have hvlen : v.length = M₂ := (mem_allWords_iff _ _).mp hv
    have htake : (u ++ v).take (M₁ + M₂) = u ++ v := by
      rw [List.take_of_length_le]; rw [List.length_append, hu, hvlen]
    have hodd_le : oddCount v ≤ M₂ := by rw [← hvlen]; exact oddCount_le_length v
    unfold Z_walk
    rw [htake, oddCount_append]
    cases isRev
    · simp only [Bool.false_eq_true, ↓reduceIte, jfun, a]; push_cast; ring
    · simp only [↓reduceIte, jfun, a]
      push_cast [Nat.cast_sub hodd_le]
      ring
  set S : Finset ℤ := (Finset.range (M₂ + 1)).image (fun r : ℕ => (r : ℤ))
  set F := (allWords M₂).filter (fun v =>
    0 ≤ Z_walk isRev (M₁ + M₂) (u ++ v) + b ∧ Z_walk isRev (M₁ + M₂) (u ++ v) + b < H)
  set S_act := S.filter (fun j : ℤ => a ≤ (j : ℝ) ∧ (j : ℝ) < a + H)
  have hmaps : ∀ v ∈ F, jfun v ∈ S_act := by
    intro v hv
    simp only [F, Finset.mem_filter] at hv
    have hvlen : v.length = M₂ := (mem_allWords_iff _ _).mp hv.1
    have hodd_le : oddCount v ≤ M₂ := by rw [← hvlen]; exact oddCount_le_length v
    have hEq := hZ_eq v hv.1
    simp only [S_act, S, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    refine ⟨?_, by linarith, by linarith⟩
    cases isRev
    · exact ⟨oddCount v, by omega, rfl⟩
    · exact ⟨M₂ - oddCount v, by omega, rfl⟩
  have hfiber_wt : ∀ j ∈ S_act,
      ∑ v ∈ F.filter (fun v => jfun v = j), wordWeight v ≤ C_loc / Real.sqrt (M₂ : ℝ) := by
    intro j hj
    have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
    rcases Finset.mem_image.mp hjS with ⟨r, hr, rfl⟩
    have hrle : r ≤ M₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    let r' : ℕ := if isRev then M₂ - r else r
    have hsub : F.filter (fun v => jfun v = (r : ℤ)) ⊆
        (allWords M₂).filter (fun v => oddCount v = r') := by
      intro v hv
      simp only [F, Finset.mem_filter] at hv ⊢
      have hvlen : v.length = M₂ := (mem_allWords_iff _ _).mp hv.1.1
      have hodd_le : oddCount v ≤ M₂ := by rw [← hvlen]; exact oddCount_le_length v
      refine ⟨hv.1.1, ?_⟩
      cases isRev
      · simp only [Bool.false_eq_true, ↓reduceIte, jfun, r'] at hv ⊢
        exact_mod_cast hv.2
      · simp only [↓reduceIte, jfun, r'] at hv ⊢
        have hnat : M₂ - oddCount v = r := by exact_mod_cast hv.2
        omega
    calc
      ∑ v ∈ F.filter (fun v => jfun v = (r : ℤ)), wordWeight v
          ≤ ∑ v ∈ (allWords M₂).filter (fun v => oddCount v = r'), wordWeight v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => wordWeight_nonneg v)
      _ = probA M₂ (fun v => oddCount v = r') := (probA_eq_sum_filter _ _).symm
      _ ≤ C_loc / Real.sqrt (M₂ : ℝ) := probA_oddCount_eq_le M₂ hM₂ r'
  calc
    ∑ v ∈ F, wordWeight v * (1 - (Z_walk isRev (M₁ + M₂) (u ++ v) + b) / H)
        = ∑ j ∈ S_act, ∑ v ∈ F.filter (fun v => jfun v = j),
            wordWeight v * (1 - (Z_walk isRev (M₁ + M₂) (u ++ v) + b) / H) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ j ∈ S_act, (∑ v ∈ F.filter (fun v => jfun v = j), wordWeight v) *
          (1 - ((j : ℝ) - a) / H) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hvF := (Finset.mem_filter.mp hv).1
          have hvj := (Finset.mem_filter.mp hv).2
          rw [hZ_eq v (Finset.mem_filter.mp hvF).1, hvj]
    _ ≤ ∑ j ∈ S_act, (C_loc / Real.sqrt (M₂ : ℝ)) * (1 - ((j : ℝ) - a) / H) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_bounds := (Finset.mem_filter.mp hj).2
          have h1m_nn : 0 ≤ 1 - ((j : ℝ) - a) / H := by
            rw [sub_nonneg, div_le_one hH]; linarith
          exact mul_le_mul_of_nonneg_right (hfiber_wt j hj) h1m_nn
    _ = (C_loc / Real.sqrt (M₂ : ℝ)) * ∑ j ∈ S_act, (1 - ((j : ℝ) - a) / H) := by
          rw [Finset.mul_sum]
    _ ≤ (C_loc / Real.sqrt (M₂ : ℝ)) * (H / 2 + 1 / 2 + 1 / (8 * H)) := by
          refine mul_le_mul_of_nonneg_left (tent_lattice_sum_le S a hH) ?_
          unfold C_loc; positivity

/-- Steps 2 & 3 combined (eq. (3.7)): Exact halving recurrence for any `M ≥ 2`, `b ≥ 0`, `H > 0`. -/
theorem halving_recurrence (isRev : Bool) (M : ℕ) (hM : 2 ≤ M) {b H : ℝ} (hb : 0 ≤ b) (hH : 0 < H) :
    (1 + κ_walk isRev / H) * p_walk isRev M b ≤
      (b + κ_walk isRev) / H +
      (C_loc / Real.sqrt ((M - M / 2 : ℕ) : ℝ)) *
        (H / 2 + 1 / 2 + 1 / (8 * H)) * p_walk isRev (M / 2) b := by
  set M₁ : ℕ := M / 2
  set M₂ : ℕ := M - M₁
  have hMsum : M₁ + M₂ = M := Nat.add_sub_of_le (Nat.div_le_self M 2)
  have hM₂ : 1 ≤ M₂ := by omega
  -- Pointwise tent bound on surviving words
  set S_surv := (allWords M).filter (survWalk isRev b M)
  let tent : ℝ → ℝ := fun y => if 0 ≤ y ∧ y < H then 1 - y / H else 0
  have htent_nn : ∀ y, 0 ≤ tent y := by
    intro y; dsimp only [tent]; split_ifs with h
    · rw [sub_nonneg, div_le_one hH]; exact h.2.le
    · exact le_rfl
  have hpw : ∀ w ∈ S_surv,
      wordWeight w ≤ wordWeight w * ((Z_walk isRev M w + b) / H) +
        wordWeight w * tent (Z_walk isRev M w + b) := by
    intro w hw
    have hsurv := (Finset.mem_filter.mp hw).2
    have hy : 0 ≤ Z_walk isRev M w + b := by
      have := hsurv M (by omega) le_rfl; linarith
    have h1 : 1 ≤ (Z_walk isRev M w + b) / H + tent (Z_walk isRev M w + b) := by
      dsimp only [tent]
      split_ifs with hlt
      · linarith
      · have hge : H ≤ Z_walk isRev M w + b := by
          by_contra hlt'; exact hlt ⟨hy, lt_of_not_ge hlt'⟩
        have : 1 ≤ (Z_walk isRev M w + b) / H := (one_le_div hH).mpr hge
        linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (wordWeight_nonneg w)
    linarith
  have hsum1 : p_walk isRev M b ≤
      (∑ w ∈ S_surv, wordWeight w * (Z_walk isRev M w + b)) / H +
      ∑ w ∈ S_surv, wordWeight w * tent (Z_walk isRev M w + b) := by
    have h := Finset.sum_le_sum hpw
    rw [Finset.sum_add_distrib] at h
    have hdiv_eq : ∑ w ∈ S_surv, wordWeight w * ((Z_walk isRev M w + b) / H) =
        (∑ w ∈ S_surv, wordWeight w * (Z_walk isRev M w + b)) / H := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hdiv_eq] at h
    exact h
  have hdoob := div_le_div_of_nonneg_right (doob_overshoot isRev M hb) hH.le
  -- Relax `S_surv` to prefix survival `survWalk M₁` in the tent sum
  have htent_relax : ∑ w ∈ S_surv, wordWeight w * tent (Z_walk isRev M w + b) ≤
      (C_loc / Real.sqrt (M₂ : ℝ)) * (H / 2 + 1 / 2 + 1 / (8 * H)) * p_walk isRev M₁ b := by
    set S_pre := (allWords M).filter (fun w => survWalk isRev b M₁ w)
    have hsub : S_surv ⊆ S_pre := by
      intro w hw
      simp only [S_surv, S_pre, Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, fun t ht1 htm => hw.2 t ht1 (by omega)⟩
    have hle1 : ∑ w ∈ S_surv, wordWeight w * tent (Z_walk isRev M w + b) ≤
        ∑ w ∈ S_pre, wordWeight w * tent (Z_walk isRev M w + b) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun w _ _ => mul_nonneg (wordWeight_nonneg w) (htent_nn _))
    -- Rewrite `S_pre` sum via `sum_allWords_add M₁ M₂`
    have hsplit : ∑ w ∈ S_pre, wordWeight w * tent (Z_walk isRev M w + b) =
        ∑ u ∈ (allWords M₁).filter (survWalk isRev b M₁),
          wordWeight u * ∑ v ∈ allWords M₂, wordWeight v * tent (Z_walk isRev (M₁ + M₂) (u ++ v) + b) := by
      simp only [S_pre, Finset.sum_filter]
      rw [show allWords M = allWords (M₁ + M₂) by rw [hMsum],
          show Z_walk isRev M = Z_walk isRev (M₁ + M₂) by rw [hMsum],
          sum_allWords_add M₁ M₂]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hulen : u.length = M₁ := (mem_allWords_iff _ _).mp hu
      by_cases hsu : survWalk isRev b M₁ u
      · rw [if_pos hsu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [survWalk_append_iff isRev b M₁ u v hulen, if_pos hsu, wordWeight_append, mul_assoc]
      · rw [if_neg hsu]
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [survWalk_append_iff isRev b M₁ u v hulen, if_neg hsu]
    refine le_trans hle1 ?_
    rw [hsplit]
    have hinner : ∀ u ∈ (allWords M₁).filter (survWalk isRev b M₁),
        wordWeight u * ∑ v ∈ allWords M₂, wordWeight v * tent (Z_walk isRev (M₁ + M₂) (u ++ v) + b) ≤
        wordWeight u * ((C_loc / Real.sqrt (M₂ : ℝ)) * (H / 2 + 1 / 2 + 1 / (8 * H))) := by
      intro u hu
      have hulen : u.length = M₁ := (mem_allWords_iff _ _).mp (Finset.mem_filter.mp hu).1
      refine mul_le_mul_of_nonneg_left ?_ (wordWeight_nonneg u)
      have hfilt : ∑ v ∈ allWords M₂, wordWeight v * tent (Z_walk isRev (M₁ + M₂) (u ++ v) + b) =
          ∑ v ∈ (allWords M₂).filter (fun v =>
            0 ≤ Z_walk isRev (M₁ + M₂) (u ++ v) + b ∧ Z_walk isRev (M₁ + M₂) (u ++ v) + b < H),
            wordWeight v * (1 - (Z_walk isRev (M₁ + M₂) (u ++ v) + b) / H) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [tent]
        split_ifs <;> simp
      rw [hfilt]
      exact cond_tent_sum_le isRev M₁ M₂ hM₂ b H hH u hulen
    calc
      ∑ u ∈ (allWords M₁).filter (survWalk isRev b M₁),
          wordWeight u * ∑ v ∈ allWords M₂, wordWeight v * tent (Z_walk isRev (M₁ + M₂) (u ++ v) + b)
          ≤ ∑ u ∈ (allWords M₁).filter (survWalk isRev b M₁),
              wordWeight u * ((C_loc / Real.sqrt (M₂ : ℝ)) * (H / 2 + 1 / 2 + 1 / (8 * H))) :=
            Finset.sum_le_sum hinner
      _ = (C_loc / Real.sqrt (M₂ : ℝ)) * (H / 2 + 1 / 2 + 1 / (8 * H)) * p_walk isRev M₁ b := by
            unfold p_walk probA
            rw [← Finset.sum_mul, mul_comm]
  have hcomb : p_walk isRev M b ≤
      (b + κ_walk isRev - κ_walk isRev * p_walk isRev M b) / H +
      (C_loc / Real.sqrt (M₂ : ℝ)) * (H / 2 + 1 / 2 + 1 / (8 * H)) * p_walk isRev M₁ b :=
    le_trans hsum1 (add_le_add hdoob htent_relax)
  have hrearr : (b + κ_walk isRev - κ_walk isRev * p_walk isRev M b) / H =
      (b + κ_walk isRev) / H - (κ_walk isRev / H) * p_walk isRev M b := by ring
  rw [hrearr] at hcomb
  linarith

/-! ### Step 4: Halving Strong Induction Contraction for `M ≥ M_base` -/

private theorem halving_ratio_le (M k₀ : ℕ) (hk₀ : 1 ≤ k₀) (hM : 2 * k₀ ≤ M) :
    (M : ℝ) / Real.sqrt (((M / 2 : ℕ) : ℝ) * ((M - M / 2 : ℕ) : ℝ)) ≤
      Real.sqrt (4 + 1 / ((k₀ : ℝ) * ((k₀ : ℝ) + 1))) := by
  set k : ℕ := M / 2
  have hk_ge : k₀ ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hM2_pos : (0 : ℝ) < ((M - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - k)
  have hprod_pos : 0 < (k : ℝ) * ((M - k : ℕ) : ℝ) := mul_pos hk_pos hM2_pos
  have hsq : ((M : ℝ) / Real.sqrt ((k : ℝ) * ((M - k : ℕ) : ℝ))) ^ 2 ≤
      4 + 1 / ((k₀ : ℝ) * ((k₀ : ℝ) + 1)) := by
    rw [div_pow, Real.sq_sqrt hprod_pos.le, div_le_iff₀ hprod_pos]
    rcases Nat.even_or_odd M with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hkm : k = m := by omega
      have hMk : M - k = m := by omega
      have hMR : (M : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : M = 2 * m)
      rw [hMk, hkm, hMR]
      have hnn : 0 ≤ 1 / ((k₀ : ℝ) * ((k₀ : ℝ) + 1)) * ((m : ℝ) * (m : ℝ)) := by positivity
      linarith [show (2 * (m : ℝ)) ^ 2 = 4 * ((m : ℝ) * (m : ℝ)) by ring]
    · have hkm : k = m := by omega
      have hMk : M - k = m + 1 := by omega
      have hMR : (M : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
      rw [hMk, hkm, hMR]
      push_cast
      have hle_prod : (k₀ : ℝ) * ((k₀ : ℝ) + 1) ≤ (m : ℝ) * ((m : ℝ) + 1) := by
        have hm_ge : (k₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k₀ ≤ m)
        nlinarith
      have hdiv : 1 ≤ 1 / ((k₀ : ℝ) * ((k₀ : ℝ) + 1)) * ((m : ℝ) * ((m : ℝ) + 1)) := by
        rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
        exact hle_prod
      nlinarith
  have hrhs_nn : 0 ≤ 4 + 1 / ((k₀ : ℝ) * ((k₀ : ℝ) + 1)) := by positivity
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (M : ℝ) / Real.sqrt ((k : ℝ) * ((M - k : ℕ) : ℝ)))]
  exact Real.sqrt_le_sqrt hsq

/-- General halving-transfer step (Step 4): transfers a survival constant `C_in` at `M / 2`
to `C_out` at `M ≥ 2 * k₀` via the convex-quadratic endpoint check on `1 / √M ∈ [0, inv_hi]`. -/
private theorem halving_transfer (isRev : Bool) (M k₀ : ℕ) (hk₀ : 1 ≤ k₀) (hM : 2 * k₀ ≤ M)
    {b lam C_in C_out RM_hi inv_hi kap_lo : ℝ} (hb : 0 ≤ b)
    (hlam : 0 < lam) (hCin : 0 < C_in) (hCout : 0 < C_out)
    (hRM_nn : 0 ≤ RM_hi) (hinv_pos : 0 < inv_hi) (hkap_le : kap_lo ≤ κ_walk isRev)
    (hRM_num : 4 + 1 / ((k₀ : ℝ) * ((k₀ : ℝ) + 1)) ≤ RM_hi ^ 2)
    (hinv_num : 1 ≤ (2 * (k₀ : ℝ)) * inv_hi ^ 2)
    (hf0 : 1 / lam + C_in * (C_loc * RM_hi * (lam / 2)) ≤ C_out)
    (hfH : 1 / lam + C_in * (C_loc * RM_hi * (lam / 2 + inv_hi / 2 + inv_hi ^ 2 / (8 * lam))) ≤
      C_out * (1 + kap_lo * inv_hi / lam))
    (ih : p_walk isRev (M / 2) b ≤ C_in * (b + κ_walk isRev) / Real.sqrt ((M / 2 : ℕ) : ℝ)) :
    p_walk isRev M b ≤ C_out * (b + κ_walk isRev) / Real.sqrt (M : ℝ) := by
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hH_pos : 0 < lam * Real.sqrt (M : ℝ) := mul_pos hlam hsqM_pos
  have hrec := halving_recurrence isRev M hM2 hb hH_pos
  set M₁ : ℕ := M / 2
  set M₂ : ℕ := M - M₁
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast (by omega : 0 < M₂)
  have hRM : (M : ℝ) / Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ)) ≤ RM_hi := by
    refine le_trans (halving_ratio_le M k₀ hk₀ hM) ?_
    rw [Real.sqrt_le_iff]; exact ⟨hRM_nn, hRM_num⟩
  have hsqrt_prod : Real.sqrt (M₂ : ℝ) * Real.sqrt (M₁ : ℝ) = Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ)) := by
    rw [mul_comm, ← Real.sqrt_mul hM₁_pos.le]
  have hbp : 0 < b + κ_walk isRev := add_pos_of_nonneg_of_pos hb (κ_walk_pos isRev)
  have hCloc_pos : 0 < C_loc := by norm_num [C_loc]
  have hstep1 : (1 + κ_walk isRev / (lam * Real.sqrt (M : ℝ))) * p_walk isRev M b ≤
      (b + κ_walk isRev) / (lam * Real.sqrt (M : ℝ)) +
      (C_loc / Real.sqrt (M₂ : ℝ)) *
        (lam * Real.sqrt (M : ℝ) / 2 + 1 / 2 + 1 / (8 * lam * Real.sqrt (M : ℝ))) *
        (C_in * (b + κ_walk isRev) / Real.sqrt (M₁ : ℝ)) := by
    rw [← mul_assoc (8 : ℝ) lam] at hrec
    refine le_trans hrec (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left ih (by positivity)
  set invSq : ℝ := 1 / Real.sqrt (M : ℝ)
  have hinv_sq_pos : 0 < invSq := by positivity
  have hM_inv : 1 / (M : ℝ) = invSq ^ 2 := by
    dsimp only [invSq]; rw [div_pow, one_pow, Real.sq_sqrt hMpos.le]
  have hmul_sqM : (1 + κ_walk isRev / (lam * Real.sqrt (M : ℝ))) * (Real.sqrt (M : ℝ) * p_walk isRev M b) ≤
      (b + κ_walk isRev) * (1 / lam +
        C_in * (C_loc * ((M : ℝ) / Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ))) *
          (lam / 2 + invSq / 2 + invSq ^ 2 / (8 * lam)))) := by
    have h := mul_le_mul_of_nonneg_left hstep1 hsqM_pos.le
    have hlhs : Real.sqrt (M : ℝ) * ((1 + κ_walk isRev / (lam * Real.sqrt (M : ℝ))) * p_walk isRev M b) =
        (1 + κ_walk isRev / (lam * Real.sqrt (M : ℝ))) * (Real.sqrt (M : ℝ) * p_walk isRev M b) := by ring
    have hA : Real.sqrt (M : ℝ) * (lam * Real.sqrt (M : ℝ) / 2) = (M : ℝ) * (lam / 2) := by
      calc Real.sqrt (M : ℝ) * (lam * Real.sqrt (M : ℝ) / 2)
          = (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) * (lam / 2) := by ring
        _ = (M : ℝ) * (lam / 2) := by rw [Real.mul_self_sqrt hMpos.le]
    have hB : Real.sqrt (M : ℝ) * (1 / 2 : ℝ) = (M : ℝ) * (invSq / 2) := by
      dsimp only [invSq]
      field_simp [hsqM_pos.ne']
      rw [← mul_assoc, Real.mul_self_sqrt hMpos.le]
    have hC : Real.sqrt (M : ℝ) * (1 / (8 * lam * Real.sqrt (M : ℝ))) = (M : ℝ) * (invSq ^ 2 / (8 * lam)) := by
      rw [← hM_inv]
      field_simp [hsqM_pos.ne', hlam.ne', hMpos.ne']; ring
    have hmid : Real.sqrt (M : ℝ) * (lam * Real.sqrt (M : ℝ) / 2 + 1 / 2 + 1 / (8 * lam * Real.sqrt (M : ℝ))) =
        (M : ℝ) * (lam / 2 + invSq / 2 + invSq ^ 2 / (8 * lam)) := by
      rw [mul_add, mul_add, hA, hB, hC]; ring
    have ht1 : Real.sqrt (M : ℝ) * ((b + κ_walk isRev) / (lam * Real.sqrt (M : ℝ))) =
        (b + κ_walk isRev) * (1 / lam) := by
      field_simp [hsqM_pos.ne', hlam.ne']; ring
    have hrhs : Real.sqrt (M : ℝ) * ((b + κ_walk isRev) / (lam * Real.sqrt (M : ℝ)) +
          (C_loc / Real.sqrt (M₂ : ℝ)) *
            (lam * Real.sqrt (M : ℝ) / 2 + 1 / 2 + 1 / (8 * lam * Real.sqrt (M : ℝ))) *
            (C_in * (b + κ_walk isRev) / Real.sqrt (M₁ : ℝ))) =
        (b + κ_walk isRev) * (1 / lam +
          C_in * (C_loc * ((M : ℝ) / Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ))) *
            (lam / 2 + invSq / 2 + invSq ^ 2 / (8 * lam)))) := by
      rw [mul_add, ht1, ← hsqrt_prod]
      have h2 : Real.sqrt (M : ℝ) * ((C_loc / Real.sqrt (M₂ : ℝ)) *
            (lam * Real.sqrt (M : ℝ) / 2 + 1 / 2 + 1 / (8 * lam * Real.sqrt (M : ℝ))) *
            (C_in * (b + κ_walk isRev) / Real.sqrt (M₁ : ℝ))) =
          (C_loc / Real.sqrt (M₂ : ℝ)) *
            (Real.sqrt (M : ℝ) * (lam * Real.sqrt (M : ℝ) / 2 + 1 / 2 + 1 / (8 * lam * Real.sqrt (M : ℝ)))) *
            (C_in * (b + κ_walk isRev) / Real.sqrt (M₁ : ℝ)) := by ring
      rw [h2, hmid]
      have h1ne : Real.sqrt (M₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₁_pos).ne'
      have h2ne : Real.sqrt (M₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₂_pos).ne'
      field_simp [h1ne, h2ne]; ring
    rw [hlhs, hrhs] at h
    exact h
  have hinv_le : invSq ≤ inv_hi := by
    dsimp only [invSq]
    rw [div_le_iff₀ hsqM_pos]
    have h2k_le : (2 * (k₀ : ℝ)) ≤ (M : ℝ) := by exact_mod_cast hM
    have hsq_ge : 1 ≤ (inv_hi * Real.sqrt (M : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hMpos.le]
      have hmul := mul_le_mul_of_nonneg_left h2k_le (sq_nonneg inv_hi)
      linarith only [hinv_num, hmul]
    have hnn : 0 ≤ inv_hi * Real.sqrt (M : ℝ) := mul_nonneg hinv_pos.le hsqM_pos.le
    nlinarith only [hsq_ge, hnn]
  have hcore : 1 / lam +
      C_in * (C_loc * RM_hi * (lam / 2 + invSq / 2 + invSq ^ 2 / (8 * lam))) ≤
      C_out * (1 + κ_walk isRev / (lam * Real.sqrt (M : ℝ))) := by
    let g : ℝ → ℝ := fun x =>
      1 / lam + C_in * (C_loc * RM_hi * (lam / 2 + x / 2 + x ^ 2 / (8 * lam))) -
        C_out * (1 + kap_lo * x / lam)
    have hg0 : g 0 ≤ 0 := by
      dsimp only [g]
      have hsimp : 1 / lam + C_in * (C_loc * RM_hi * (lam / 2 + 0 / 2 + 0 ^ 2 / (8 * lam))) -
          C_out * (1 + kap_lo * 0 / lam) = 1 / lam + C_in * (C_loc * RM_hi * (lam / 2)) - C_out := by ring
      rw [hsimp]; linarith only [hf0]
    have hgH : g inv_hi ≤ 0 := by dsimp only [g]; linarith only [hfH]
    have hconv : (1 - invSq / inv_hi) * g 0 + (invSq / inv_hi) * g inv_hi - g invSq =
        (C_in * C_loc * RM_hi / (8 * lam)) * invSq * (inv_hi - invSq) := by
      dsimp only [g]; field_simp [hinv_pos.ne', hlam.ne']; ring
    have hgap_nn : 0 ≤ (C_in * C_loc * RM_hi / (8 * lam)) * invSq * (inv_hi - invSq) :=
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hCin.le hCloc_pos.le) hRM_nn) (by positivity))
        hinv_sq_pos.le) (sub_nonneg.mpr hinv_le)
    have hcomb_np : (1 - invSq / inv_hi) * g 0 + (invSq / inv_hi) * g inv_hi ≤ 0 := by
      have hw1 : 0 ≤ 1 - invSq / inv_hi := sub_nonneg.mpr ((div_le_one hinv_pos).mpr hinv_le)
      have hw2 : 0 ≤ invSq / inv_hi := div_nonneg hinv_sq_pos.le hinv_pos.le
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hw1 hg0) (mul_nonpos_of_nonneg_of_nonpos hw2 hgH)
    have hgx : g invSq ≤ 0 := by
      have hle : g invSq ≤ (1 - invSq / inv_hi) * g 0 + (invSq / inv_hi) * g inv_hi :=
        sub_nonneg.mp (hconv ▸ hgap_nn)
      exact le_trans hle hcomb_np
    have hkap_step : C_out * (1 + kap_lo * invSq / lam) ≤
        C_out * (1 + κ_walk isRev / (lam * Real.sqrt (M : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ hCout.le
      have heq : κ_walk isRev / (lam * Real.sqrt (M : ℝ)) = κ_walk isRev * invSq / lam := by
        dsimp only [invSq]; ring
      rw [heq]
      have h1 := mul_le_mul_of_nonneg_right hkap_le hinv_sq_pos.le
      have h2 := div_le_div_of_nonneg_right h1 hlam.le
      linarith only [h2]
    dsimp only [g] at hgx
    linarith only [hgx, hkap_step]
  have hfin : (1 + κ_walk isRev / (lam * Real.sqrt (M : ℝ))) * (Real.sqrt (M : ℝ) * p_walk isRev M b) ≤
      (1 + κ_walk isRev / (lam * Real.sqrt (M : ℝ))) * (C_out * (b + κ_walk isRev)) := by
    have hRM_step : C_loc * ((M : ℝ) / Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ))) *
          (lam / 2 + invSq / 2 + invSq ^ 2 / (8 * lam)) ≤
        C_loc * RM_hi * (lam / 2 + invSq / 2 + invSq ^ 2 / (8 * lam)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRM hCloc_pos.le) (by positivity)
    have h1 := le_trans hmul_sqM (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hRM_step hCin.le)) hbp.le)
    have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hcore hbp.le)
    exact le_trans h2 (le_of_eq (by ring))
  have hfac_pos : 0 < 1 + κ_walk isRev / (lam * Real.sqrt (M : ℝ)) := by
    have hκp := κ_walk_pos isRev; positivity
  have hcancel : Real.sqrt (M : ℝ) * p_walk isRev M b ≤ C_out * (b + κ_walk isRev) :=
    le_of_mul_le_mul_left hfin hfac_pos
  rw [le_div_iff₀ hsqM_pos, mul_comm]
  exact hcancel

/-! ### Step 5: Kernel-Verified Fixed-Precision Coarse-Bin DP Base Certificates (Zero `native_decide`) -/

private def walkQ : ℕ := 1000
private def walkS : ℕ := 2 ^ 20
private def walkA_lo : ℕ := 630
private def walkA_hi : ℕ := 631
private def walkB_lo : ℕ := 369
private def walkB_hi : ℕ := 370

private def walkKeep (isRev : Bool) (bhi_n bhi_d t r : ℕ) : Bool :=
  if isRev then decide (r * walkQ * bhi_d ≤ walkA_hi * t * bhi_d + bhi_n * walkQ)
  else decide (walkA_lo * t * bhi_d ≤ r * walkQ * bhi_d + bhi_n * walkQ)

private def walkRLim (isRev : Bool) (bhi_n bhi_d t : ℕ) : ℕ :=
  if isRev then (walkA_hi * t * bhi_d + bhi_n * walkQ) / (walkQ * bhi_d)
  else if walkA_lo * t * bhi_d ≤ bhi_n * walkQ then 0
  else (walkA_lo * t * bhi_d - bhi_n * walkQ + walkQ * bhi_d - 1) / (walkQ * bhi_d)

private def walkKeepFast (isRev : Bool) (rLim r : ℕ) : Bool :=
  if isRev then Nat.ble r rLim else Nat.ble rLim r

private theorem walkKeepFast_eq_walkKeep (isRev : Bool) (bhi_n bhi_d t r : ℕ) (hd : 0 < bhi_d) :
    walkKeepFast isRev (walkRLim isRev bhi_n bhi_d t) r = walkKeep isRev bhi_n bhi_d t r := by
  have hQd : 0 < walkQ * bhi_d := Nat.mul_pos (by decide) hd
  cases isRev
  · simp only [walkKeepFast, walkRLim, walkKeep, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hle
    · have h1 : Nat.ble 0 r = true := Nat.ble_eq.mpr (Nat.zero_le r)
      have h2 : decide (walkA_lo * t * bhi_d ≤ r * walkQ * bhi_d + bhi_n * walkQ) = true := by
        rw [decide_eq_true_eq]; omega
      rw [h1, h2]
    · rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]
      set D := walkA_lo * t * bhi_d - bhi_n * walkQ
      have hDpos : 0 < D := by omega
      have hsub : D + walkQ * bhi_d - 1 = (D - 1) + walkQ * bhi_d := by omega
      rw [hsub, Nat.add_div_right _ hQd, Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hQd]
      have hmul : r * (walkQ * bhi_d) = r * walkQ * bhi_d := by ring
      omega
  · simp only [walkKeepFast, walkRLim, walkKeep, ↓reduceIte]
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq, Nat.le_div_iff_mul_le hQd]
    simp only [mul_assoc]

private def walkStepAux (isRev : Bool) (rLim : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], prev, r =>
    if isRev && Nat.ble (rLim + 1) r then []
    else
      [if walkKeepFast isRev rLim r then
        match prev with
        | 0 => 0
        | _ => (prev * walkA_hi + walkQ - 1) / walkQ
       else 0]
  | cur :: rest, prev, r =>
    if isRev && Nat.ble (rLim + 1) r then []
    else
      (if walkKeepFast isRev rLim r then
        match cur, prev with
        | 0, 0 => 0
        | _, _ => (cur * walkB_hi + prev * walkA_hi + walkQ - 1) / walkQ
       else 0) :: walkStepAux isRev rLim rest cur (r + 1)

private def walkStep (isRev : Bool) (bhi_n bhi_d t : ℕ) (row : List ℕ) : List ℕ :=
  walkStepAux isRev (walkRLim isRev bhi_n bhi_d t) row 0 0

private def walkRow (isRev : Bool) (bhi_n bhi_d : ℕ) : ℕ → List ℕ
  | 0 => [walkS]
  | t + 1 => walkStep isRev bhi_n bhi_d (t + 1) (walkRow isRev bhi_n bhi_d t)

private theorem walkStepAux_length_le (isRev : Bool) (rLim : ℕ) (l : List ℕ) (prev r : ℕ) :
    (walkStepAux isRev rLim l prev r).length ≤ l.length + 1 := by
  induction l generalizing prev r with
  | nil =>
    unfold walkStepAux
    by_cases hcut : (isRev && Nat.ble (rLim + 1) r) = true
    · rw [if_pos hcut]; simp
    · rw [if_neg hcut]; simp
  | cons a as ih =>
    unfold walkStepAux
    by_cases hcut : (isRev && Nat.ble (rLim + 1) r) = true
    · rw [if_pos hcut]; simp
    · rw [if_neg hcut]; simp only [List.length_cons]; exact Nat.succ_le_succ (ih a (r + 1))

private theorem walkRow_length_le (isRev : Bool) (bhi_n bhi_d t : ℕ) :
    (walkRow isRev bhi_n bhi_d t).length ≤ t + 1 := by
  induction t with
  | zero => simp [walkRow]
  | succ t ih =>
    calc (walkRow isRev bhi_n bhi_d (t + 1)).length
        ≤ (walkRow isRev bhi_n bhi_d t).length + 1 := walkStepAux_length_le _ _ _ _ _
      _ ≤ t + 1 + 1 := Nat.add_le_add_right ih 1

private theorem walkStepAux_getD (isRev : Bool) (rLim : ℕ) (l : List ℕ) (prev r₀ j : ℕ) :
    (walkStepAux isRev rLim l prev r₀).getD j 0 =
      if walkKeepFast isRev rLim (r₀ + j) then
        (l.getD j 0 * walkB_hi + (if j = 0 then prev else l.getD (j - 1) 0) * walkA_hi + walkQ - 1) / walkQ
      else 0 := by
  have hzero : (0 * walkB_hi + 0 * walkA_hi + walkQ - 1) / walkQ = 0 := by decide
  induction l generalizing prev r₀ j with
  | nil =>
    unfold walkStepAux
    by_cases hcut : (isRev && Nat.ble (rLim + 1) r₀) = true
    · rw [if_pos hcut]
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcut
      have hkf : walkKeepFast isRev rLim (r₀ + j) = false := by
        rw [hcut.1]; simp only [walkKeepFast, ↓reduceIte, Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
      simp [hkf]
    · rw [if_neg hcut]
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_nil, Nat.add_zero, zero_mul, zero_add, ↓reduceIte]
        by_cases hkf : walkKeepFast isRev rLim r₀ = true
        · rw [if_pos hkf, if_pos hkf]
          cases prev with
          | zero => simp only [zero_mul, zero_add]; decide
          | succ p' => rfl
        · rw [if_neg hkf, if_neg hkf]
      | succ j' =>
        simp only [List.getD_cons_succ, List.getD_nil, Nat.add_eq_zero, one_ne_zero,
          and_false, ↓reduceIte, hzero, ite_self]
  | cons cur rest ih =>
    unfold walkStepAux
    by_cases hcut : (isRev && Nat.ble (rLim + 1) r₀) = true
    · rw [if_pos hcut]
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcut
      have hkf : walkKeepFast isRev rLim (r₀ + j) = false := by
        rw [hcut.1]; simp only [walkKeepFast, ↓reduceIte, Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
      simp [hkf]
    · rw [if_neg hcut]
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero, ↓reduceIte]
        by_cases hkf : walkKeepFast isRev rLim r₀ = true
        · rw [if_pos hkf, if_pos hkf]
          cases cur <;> cases prev
          · exact hzero.symm
          · rfl
          · rfl
          · rfl
        · rw [if_neg hkf, if_neg hkf]
      | succ j' =>
        simp only [List.getD_cons_succ, Nat.add_eq_zero, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel]
        rw [ih cur (r₀ + 1) j']
        have hidx : r₀ + 1 + j' = r₀ + (j' + 1) := by omega
        rw [hidx]
        cases j' with
        | zero => simp
        | succ j'' => simp

private def listSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + listSum xs

private theorem list_getD_of_le (l : List ℕ) (r : ℕ) (hr : l.length ≤ r) : l.getD r 0 = 0 := by
  induction l generalizing r with
  | nil => simp
  | cons _ xs ih =>
    cases r with
    | zero => simp at hr
    | succ r' => simp only [List.getD_cons_succ]; exact ih r' (by simpa using hr)

private theorem sum_range_getD_eq_listSum (l : List ℕ) :
    ∑ r ∈ Finset.range l.length, l.getD r 0 = listSum l := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, listSum]
    rw [ih, add_comm]

private theorem sum_range_getD_eq_listSum_of_le (l : List ℕ) (n : ℕ) (hn : l.length ≤ n) :
    ∑ r ∈ Finset.range n, l.getD r 0 = listSum l := by
  rw [← sum_range_getD_eq_listSum l]
  refine (Finset.sum_subset (Finset.range_mono hn) fun r _ hnot => ?_).symm
  rw [Finset.mem_range, not_lt] at hnot
  exact list_getD_of_le l r hnot

/-- Soundness of fixed-precision survival DP: for `0 ≤ b ≤ bhi_n / bhi_d`,
every weight fiber `oddCount w = r` of surviving words is bounded by `(walkRow ... t).getD r 0 / walkS`. -/
private theorem probA_survWalk_oddCount_le_walkRow (isRev : Bool) (bhi_n bhi_d : ℕ) (hd : 0 < bhi_d)
    {b : ℝ} (hb_hi : b ≤ (bhi_n : ℝ) / (bhi_d : ℝ)) (t r : ℕ) (hr : r ≤ t) :
    probA t (fun w => survWalk isRev b t w ∧ oddCount w = r) ≤
      ((walkRow isRev bhi_n bhi_d t).getD r 0 : ℝ) / (walkS : ℝ) := by
  have hSpos : (0 : ℝ) < (walkS : ℝ) := by unfold walkS; positivity
  have hQpos : (0 : ℝ) < (walkQ : ℝ) := by unfold walkQ; positivity
  have hd_pos : (0 : ℝ) < (bhi_d : ℝ) := by exact_mod_cast hd
  have hα_lo : (walkA_lo : ℝ) / (walkQ : ℝ) ≤ α := by
    unfold walkA_lo walkQ; linarith [α_bounds.1]
  have hα_hi : α ≤ (walkA_hi : ℝ) / (walkQ : ℝ) := by
    unfold walkA_hi walkQ; linarith [α_bounds.2]
  have homa_hi : 1 - α ≤ (walkB_hi : ℝ) / (walkQ : ℝ) := by
    unfold walkB_hi walkQ; linarith [one_sub_α_bounds.2]
  have hceil : ∀ m : ℕ, (m : ℝ) / (walkQ : ℝ) ≤ (((m + walkQ - 1) / walkQ : ℕ) : ℝ) := by
    intro m
    rw [div_le_iff₀ hQpos]
    have hnat : m ≤ ((m + walkQ - 1) / walkQ) * walkQ := by
      have hdiv := Nat.div_add_mod (m + walkQ - 1) walkQ
      have hmod := Nat.mod_lt (m + walkQ - 1) (by decide : 0 < walkQ)
      rw [mul_comm] at hdiv; omega
    exact_mod_cast hnat
  induction t generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    calc
      probA 0 (fun w => survWalk isRev b 0 w ∧ oddCount w = 0) ≤ 1 := probA_le_one 0 _
      _ = ((walkRow isRev bhi_n bhi_d 0).getD 0 0 : ℝ) / (walkS : ℝ) := by
        simp [walkRow, hSpos.ne']
  | succ t ih =>
    have hget : (walkRow isRev bhi_n bhi_d (t + 1)).getD r 0 =
        if walkKeep isRev bhi_n bhi_d (t + 1) r then
          ((walkRow isRev bhi_n bhi_d t).getD r 0 * walkB_hi +
            (if r = 0 then 0 else (walkRow isRev bhi_n bhi_d t).getD (r - 1) 0) * walkA_hi +
            walkQ - 1) / walkQ
        else 0 := by
      conv_lhs => unfold walkRow walkStep
      have hstep_g := walkStepAux_getD isRev (walkRLim isRev bhi_n bhi_d (t + 1))
        (walkRow isRev bhi_n bhi_d t) 0 0 r
      simp only [Nat.zero_add] at hstep_g
      rw [hstep_g, walkKeepFast_eq_walkKeep isRev bhi_n bhi_d (t + 1) r hd]
    rw [hget]
    by_cases hkeep : walkKeep isRev bhi_n bhi_d (t + 1) r = true
    · rw [if_pos hkeep]
      -- Split `w ∈ allWords (t + 1)` into `u ++ [false]` and `u ++ [true]`
      have hsplit : probA (t + 1) (fun w => survWalk isRev b (t + 1) w ∧ oddCount w = r) ≤
          (1 - α) * probA t (fun u => survWalk isRev b t u ∧ oddCount u = r) +
          (if r = 0 then 0 else α * probA t (fun u => survWalk isRev b t u ∧ oddCount u = r - 1)) := by
        rw [probA_eq_sum_filter, probA_eq_sum_filter, probA_eq_sum_filter]
        have hstep_sum := sum_allWords_succ_right t
          (fun w => if survWalk isRev b (t + 1) w ∧ oddCount w = r then (1 : ℝ) else 0)
        have hlhs_eq : ∑ w ∈ (allWords (t + 1)).filter (fun w => survWalk isRev b (t + 1) w ∧ oddCount w = r),
            wordWeight w = ∑ w ∈ allWords (t + 1), wordWeight w *
              (if survWalk isRev b (t + 1) w ∧ oddCount w = r then (1 : ℝ) else 0) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
        rw [hlhs_eq, hstep_sum]
        have hterm : ∀ u ∈ allWords t,
            wordWeight u * ((1 - α) * (if survWalk isRev b (t + 1) (u ++ [false]) ∧ oddCount (u ++ [false]) = r then (1 : ℝ) else 0) +
              α * (if survWalk isRev b (t + 1) (u ++ [true]) ∧ oddCount (u ++ [true]) = r then (1 : ℝ) else 0)) ≤
            (1 - α) * (if survWalk isRev b t u ∧ oddCount u = r then wordWeight u else 0) +
              (if r = 0 then 0 else α * (if survWalk isRev b t u ∧ oddCount u = r - 1 then wordWeight u else 0)) := by
          intro u hu
          have hlen : u.length = t := (mem_allWords_iff _ _).mp hu
          have hsurv_impl : ∀ bit, survWalk isRev b (t + 1) (u ++ [bit]) → survWalk isRev b t u := by
            intro bit h
            exact (survWalk_append_iff isRev b t u [bit] hlen).mp (fun k hk1 hkt => h k hk1 (by omega))
          have h0 : (if survWalk isRev b (t + 1) (u ++ [false]) ∧ oddCount (u ++ [false]) = r then (1 : ℝ) else 0) ≤
              (if survWalk isRev b t u ∧ oddCount u = r then 1 else 0) := by
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; apply h2
              exact ⟨hsurv_impl false h1.1, by simpa [oddCount_append, oddCount_cons_false, oddCount_nil] using h1.2⟩
            · norm_num
            · exact le_rfl
          have h1 : α * (wordWeight u * (if survWalk isRev b (t + 1) (u ++ [true]) ∧ oddCount (u ++ [true]) = r then (1 : ℝ) else 0)) ≤
              (if r = 0 then 0 else α * (if survWalk isRev b t u ∧ oddCount u = r - 1 then wordWeight u else 0)) := by
            by_cases hr0 : r = 0
            · subst hr0
              rw [if_pos rfl]
              have hne : ¬ (oddCount (u ++ [true]) = 0) := by
                simp [oddCount_append, oddCount_cons_true, oddCount_nil]
              simp [hne]
            · rw [if_neg hr0]
              split_ifs with h1' h2'
              · rw [mul_one]
              · exfalso; apply h2'
                have hodd : oddCount u + 1 = r := by
                  simpa [oddCount_append, oddCount_cons_true, oddCount_nil] using h1'.2
                exact ⟨hsurv_impl true h1'.1, by omega⟩
              · rw [mul_zero, mul_zero]; exact mul_nonneg α_pos.le (wordWeight_nonneg u)
              · simp
          have h0mul : wordWeight u * ((1 - α) * (if survWalk isRev b (t + 1) (u ++ [false]) ∧ oddCount (u ++ [false]) = r then (1 : ℝ) else 0)) ≤
              (1 - α) * (if survWalk isRev b t u ∧ oddCount u = r then wordWeight u else 0) := by
            have := mul_le_mul_of_nonneg_left h0 (mul_nonneg (wordWeight_nonneg u) one_sub_α_pos.le)
            split_ifs at this ⊢ <;> linarith
          linarith
        calc
          _ ≤ ∑ u ∈ allWords t,
                ((1 - α) * (if survWalk isRev b t u ∧ oddCount u = r then wordWeight u else 0) +
                 (if r = 0 then 0 else α * (if survWalk isRev b t u ∧ oddCount u = r - 1 then wordWeight u else 0))) :=
            Finset.sum_le_sum hterm
          _ = (1 - α) * ∑ u ∈ (allWords t).filter (fun u => survWalk isRev b t u ∧ oddCount u = r), wordWeight u +
              (if r = 0 then 0 else α * ∑ u ∈ (allWords t).filter (fun u => survWalk isRev b t u ∧ oddCount u = r - 1), wordWeight u) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
            congr 1
            by_cases hr0 : r = 0
            · simp [hr0]
            · simp only [hr0, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_filter]
      refine le_trans hsplit ?_
      have hterm_even : (1 - α) * probA t (fun u => survWalk isRev b t u ∧ oddCount u = r) ≤
          ((walkB_hi : ℝ) / (walkQ : ℝ)) * (((walkRow isRev bhi_n bhi_d t).getD r 0 : ℝ) / (walkS : ℝ)) := by
        by_cases hrt : r ≤ t
        · exact mul_le_mul homa_hi (ih r hrt) (probA_nonneg _ _) (by positivity)
        · have hemp : (allWords t).filter (fun u => survWalk isRev b t u ∧ oddCount u = r) = ∅ := by
            ext u; simp only [Finset.mem_filter, mem_allWords_iff, Finset.not_mem_empty, iff_false, not_and]
            intro hl _ ho; have := oddCount_le_length u; omega
          rw [probA_eq_sum_filter, hemp, Finset.sum_empty, mul_zero]; positivity
      have hterm_odd : (if r = 0 then 0 else α * probA t (fun u => survWalk isRev b t u ∧ oddCount u = r - 1)) ≤
          ((walkA_hi : ℝ) / (walkQ : ℝ)) *
            (((if r = 0 then 0 else (walkRow isRev bhi_n bhi_d t).getD (r - 1) 0 : ℕ) : ℝ) / (walkS : ℝ)) := by
        by_cases hr0 : r = 0
        · simp [hr0]
        · simp only [hr0, ↓reduceIte]
          exact mul_le_mul hα_hi (ih (r - 1) (by omega)) (probA_nonneg _ _) (by positivity)
      have hsum_le := add_le_add hterm_even hterm_odd
      refine le_trans hsum_le ?_
      set prev_r : ℕ := if r = 0 then 0 else (walkRow isRev bhi_n bhi_d t).getD (r - 1) 0
      have hstep := hceil ((walkRow isRev bhi_n bhi_d t).getD r 0 * walkB_hi + prev_r * walkA_hi)
      push_cast at hstep
      have hdiv := div_le_div_of_nonneg_right hstep hSpos.le
      calc
        ((walkB_hi : ℝ) / (walkQ : ℝ)) * (((walkRow isRev bhi_n bhi_d t).getD r 0 : ℝ) / (walkS : ℝ)) +
          ((walkA_hi : ℝ) / (walkQ : ℝ)) * ((prev_r : ℝ) / (walkS : ℝ))
            = (((walkRow isRev bhi_n bhi_d t).getD r 0 : ℝ) * (walkB_hi : ℝ) +
                (prev_r : ℝ) * (walkA_hi : ℝ)) / (walkQ : ℝ) / (walkS : ℝ) := by ring
        _ ≤ _ := hdiv
    · -- `walkKeep = false`: no word in `allWords (t + 1)` of weight `r` can survive at step `t + 1`!
      rw [if_neg hkeep, Nat.cast_zero, zero_div]
      have hemp : (allWords (t + 1)).filter (fun w => survWalk isRev b (t + 1) w ∧ oddCount w = r) = ∅ := by
        ext w
        simp only [Finset.mem_filter, mem_allWords_iff, Finset.not_mem_empty, iff_false, not_and]
        intro hlen hsurv hodd
        have hstep := hsurv (t + 1) (by omega) le_rfl
        have htake : w.take (t + 1) = w := List.take_of_length_le hlen.le
        unfold Z_walk at hstep
        rw [htake, hodd] at hstep
        cases isRev
        · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
          simp only [walkKeep, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hkeep
          have hstrict : (r : ℝ) * (walkQ : ℝ) * (bhi_d : ℝ) + (bhi_n : ℝ) * (walkQ : ℝ) <
              (walkA_lo : ℝ) * ((t + 1 : ℕ) : ℝ) * (bhi_d : ℝ) := by
            have hlt : r * walkQ * bhi_d + bhi_n * walkQ < walkA_lo * (t + 1) * bhi_d := by omega
            exact_mod_cast hlt
          have h1 : (walkA_lo : ℝ) / (walkQ : ℝ) * ((t + 1 : ℕ) : ℝ) - (bhi_n : ℝ) / (bhi_d : ℝ) ≤ (r : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_right hα_lo (by positivity : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ))
            linarith
          have h2 : (walkA_lo : ℝ) * ((t + 1 : ℕ) : ℝ) * (bhi_d : ℝ) ≤
              (r : ℝ) * (walkQ : ℝ) * (bhi_d : ℝ) + (bhi_n : ℝ) * (walkQ : ℝ) := by
            have h3 : (walkA_lo : ℝ) / (walkQ : ℝ) * ((t + 1 : ℕ) : ℝ) ≤ (r : ℝ) + (bhi_n : ℝ) / (bhi_d : ℝ) := by linarith
            have hmul := mul_le_mul_of_nonneg_right h3 (mul_pos hQpos hd_pos).le
            have hL : (walkA_lo : ℝ) / (walkQ : ℝ) * ((t + 1 : ℕ) : ℝ) * ((walkQ : ℝ) * (bhi_d : ℝ)) =
                (walkA_lo : ℝ) * ((t + 1 : ℕ) : ℝ) * (bhi_d : ℝ) := by field_simp [hQpos.ne']; ring
            have hR : ((r : ℝ) + (bhi_n : ℝ) / (bhi_d : ℝ)) * ((walkQ : ℝ) * (bhi_d : ℝ)) =
                (r : ℝ) * (walkQ : ℝ) * (bhi_d : ℝ) + (bhi_n : ℝ) * (walkQ : ℝ) := by field_simp [hd_pos.ne']; ring
            linarith
          linarith
        · simp only [↓reduceIte] at hstep
          simp only [walkKeep, ↓reduceIte, decide_eq_true_eq] at hkeep
          have hstrict : (walkA_hi : ℝ) * ((t + 1 : ℕ) : ℝ) * (bhi_d : ℝ) + (bhi_n : ℝ) * (walkQ : ℝ) <
              (r : ℝ) * (walkQ : ℝ) * (bhi_d : ℝ) := by
            have hlt : walkA_hi * (t + 1) * bhi_d + bhi_n * walkQ < r * walkQ * bhi_d := by omega
            exact_mod_cast hlt
          have h1 : (r : ℝ) ≤ (walkA_hi : ℝ) / (walkQ : ℝ) * ((t + 1 : ℕ) : ℝ) + (bhi_n : ℝ) / (bhi_d : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_right hα_hi (by positivity : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ))
            linarith
          have h2 : (r : ℝ) * (walkQ : ℝ) * (bhi_d : ℝ) ≤
              (walkA_hi : ℝ) * ((t + 1 : ℕ) : ℝ) * (bhi_d : ℝ) + (bhi_n : ℝ) * (walkQ : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_right h1 (mul_pos hQpos hd_pos).le
            have hR : ((walkA_hi : ℝ) / (walkQ : ℝ) * ((t + 1 : ℕ) : ℝ) + (bhi_n : ℝ) / (bhi_d : ℝ)) *
                ((walkQ : ℝ) * (bhi_d : ℝ)) =
                (walkA_hi : ℝ) * ((t + 1 : ℕ) : ℝ) * (bhi_d : ℝ) + (bhi_n : ℝ) * (walkQ : ℝ) := by
              field_simp [hQpos.ne', hd_pos.ne']
            linarith
          linarith
      rw [probA_eq_sum_filter, hemp, Finset.sum_empty]

private theorem p_walk_le_walkRow_sum (isRev : Bool) (bhi_n bhi_d : ℕ) (hd : 0 < bhi_d)
    {b : ℝ} (hb_hi : b ≤ (bhi_n : ℝ) / (bhi_d : ℝ)) (t : ℕ) :
    p_walk isRev t b ≤ (listSum (walkRow isRev bhi_n bhi_d t) : ℝ) / (walkS : ℝ) := by
  have hSpos : (0 : ℝ) < (walkS : ℝ) := by unfold walkS; positivity
  have hpart : p_walk isRev t b =
      ∑ r ∈ Finset.range (t + 1), probA t (fun w => survWalk isRev b t w ∧ oddCount w = r) := by
    unfold p_walk probA
    have hmaps : ∀ w ∈ (allWords t).filter (survWalk isRev b t), oddCount w ∈ Finset.range (t + 1) := by
      intro w hw
      have hlen := (mem_allWords_iff _ _).mp (Finset.mem_filter.mp hw).1
      have := oddCount_le_length w
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1; ext w; simp [and_assoc]
  rw [hpart]
  calc
    ∑ r ∈ Finset.range (t + 1), probA t (fun w => survWalk isRev b t w ∧ oddCount w = r)
        ≤ ∑ r ∈ Finset.range (t + 1),
            ((walkRow isRev bhi_n bhi_d t).getD r 0 : ℝ) / (walkS : ℝ) :=
          Finset.sum_le_sum fun r hr =>
            probA_survWalk_oddCount_le_walkRow isRev bhi_n bhi_d hd hb_hi t r
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    _ = ((∑ r ∈ Finset.range (t + 1),
            (walkRow isRev bhi_n bhi_d t).getD r 0 : ℕ) : ℝ) / (walkS : ℝ) := by
          rw [← Finset.sum_div]; push_cast; rfl
    _ = (listSum (walkRow isRev bhi_n bhi_d t) : ℝ) / (walkS : ℝ) := by
          rw [sum_range_getD_eq_listSum_of_le _ (t + 1) (walkRow_length_le isRev bhi_n bhi_d t)]

/-- Executable checker for one coarse bin `[blo_n/blo_d, bhi_n/bhi_d]` over `1 ≤ t ≤ rem`. -/
private def checkWalkBin (isRev : Bool) (blo_n blo_d bhi_n bhi_d cb_num : ℕ)
    (row : List ℕ) (t rem : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    let row' := walkStep isRev bhi_n bhi_d (t + 1) row
    let tot := listSum row'
    let kap := if isRev then walkB_lo else walkA_lo
    let lhs := tot * tot * (t + 1) * (10 ^ 12) * blo_d * blo_d * walkQ * walkQ
    let base := blo_n * walkQ + kap * blo_d
    let rhs := cb_num * cb_num * walkS * walkS * base * base
    decide (lhs ≤ rhs) && checkWalkBin isRev blo_n blo_d bhi_n bhi_d cb_num row' (t + 1) rem'

private theorem checkWalkBin_sound (isRev : Bool) (blo_n blo_d bhi_n bhi_d cb_num t rem : ℕ)
    (hok : checkWalkBin isRev blo_n blo_d bhi_n bhi_d cb_num (walkRow isRev bhi_n bhi_d t) t rem = true) :
    ∀ k, t < k → k ≤ t + rem →
      let tot := listSum (walkRow isRev bhi_n bhi_d k)
      let kap := if isRev then walkB_lo else walkA_lo
      let base := blo_n * walkQ + kap * blo_d
      tot ^ 2 * k * (10 ^ 12) * blo_d ^ 2 * walkQ ^ 2 ≤ cb_num ^ 2 * walkS ^ 2 * base ^ 2 := by
  induction rem generalizing t with
  | zero => intro k h1 h2; omega
  | succ rem' ih =>
    simp only [checkWalkBin, Bool.and_eq_true, decide_eq_true_eq] at hok
    intro k hk1 hk2
    by_cases hkt : k = t + 1
    · subst hkt
      have h1 := hok.1
      dsimp only at h1 ⊢
      have hl : (listSum (walkRow isRev bhi_n bhi_d (t + 1))) ^ 2 * (t + 1) * 10 ^ 12 * blo_d ^ 2 * walkQ ^ 2 =
          listSum (walkRow isRev bhi_n bhi_d (t + 1)) * listSum (walkRow isRev bhi_n bhi_d (t + 1)) *
            (t + 1) * 10 ^ 12 * blo_d * blo_d * walkQ * walkQ := by ring
      have hr : cb_num ^ 2 * walkS ^ 2 * (blo_n * walkQ + (if isRev then walkB_lo else walkA_lo) * blo_d) ^ 2 =
          cb_num * cb_num * walkS * walkS *
            (blo_n * walkQ + (if isRev then walkB_lo else walkA_lo) * blo_d) *
            (blo_n * walkQ + (if isRev then walkB_lo else walkA_lo) * blo_d) := by ring
      rw [hl, hr]
      exact h1
    · exact ih (t + 1) hok.2 k (by omega) (by omega)

/-- From one verified coarse bin check with constant `cb_num / 10^6`,
deduce the survival bound on `b ∈ [blo_n/blo_d, bhi_n/bhi_d]`. -/
private theorem walk_bin_bound (isRev : Bool) (blo_n blo_d bhi_n bhi_d cb_num M_max : ℕ)
    (hbd1 : 0 < blo_d) (hbd2 : 0 < bhi_d) (hcb : 0 < cb_num)
    (hok : checkWalkBin isRev blo_n blo_d bhi_n bhi_d cb_num (walkRow isRev bhi_n bhi_d 0) 0 M_max = true)
    (M : ℕ) (hM1 : 1 ≤ M) (hMle : M ≤ M_max)
    {b : ℝ} (hb_lo : (blo_n : ℝ) / (blo_d : ℝ) ≤ b) (hb_hi : b ≤ (bhi_n : ℝ) / (bhi_d : ℝ)) :
    p_walk isRev M b ≤ ((cb_num : ℝ) / 10 ^ 6) * (b + κ_walk isRev) / Real.sqrt (M : ℝ) := by
  have hdp := p_walk_le_walkRow_sum isRev bhi_n bhi_d hbd2 hb_hi M
  have hnat := checkWalkBin_sound isRev blo_n blo_d bhi_n bhi_d cb_num 0 M_max hok M (by omega) (by omega)
  set kap : ℕ := if isRev then walkB_lo else walkA_lo
  set tot : ℕ := listSum (walkRow isRev bhi_n bhi_d M)
  have hkap_le : (kap : ℝ) / (walkQ : ℝ) ≤ κ_walk isRev := by
    cases isRev
    · simp only [Bool.false_eq_true, ↓reduceIte, kap, walkA_lo, walkQ, κ_walk]; linarith [α_bounds.1]
    · simp only [↓reduceIte, kap, walkB_lo, walkQ, κ_walk]; linarith [one_sub_α_bounds.1]
  have hbase_le : ((blo_n * walkQ + kap * blo_d : ℕ) : ℝ) / ((blo_d : ℝ) * (walkQ : ℝ)) ≤ b + κ_walk isRev := by
    have hbd1R : (0 : ℝ) < (blo_d : ℝ) := by exact_mod_cast hbd1
    have hQR : (0 : ℝ) < (walkQ : ℝ) := by unfold walkQ; positivity
    push_cast
    have heq : ((blo_n : ℝ) * (walkQ : ℝ) + (kap : ℝ) * (blo_d : ℝ)) / ((blo_d : ℝ) * (walkQ : ℝ)) =
        (blo_n : ℝ) / (blo_d : ℝ) + (kap : ℝ) / (walkQ : ℝ) := by
      field_simp [hbd1R.ne', hQR.ne']
    rw [heq]; linarith
  have hnatR : ((tot : ℝ) ^ 2) * (M : ℝ) * (10 ^ 12 : ℝ) * ((blo_d : ℝ) ^ 2) * ((walkQ : ℝ) ^ 2) ≤
      ((cb_num : ℝ) ^ 2) * ((walkS : ℝ) ^ 2) * (((blo_n * walkQ + kap * blo_d : ℕ) : ℝ) ^ 2) := by
    dsimp only at hnat
    exact_mod_cast hnat
  have hSpos : (0 : ℝ) < (walkS : ℝ) := by unfold walkS; positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hbd1R : (0 : ℝ) < (blo_d : ℝ) := by exact_mod_cast hbd1
  have hQR : (0 : ℝ) < (walkQ : ℝ) := by unfold walkQ; positivity
  have hCB_pos : (0 : ℝ) < (cb_num : ℝ) / 10 ^ 6 := by
    have : (0 : ℝ) < (cb_num : ℝ) := by exact_mod_cast hcb
    positivity
  have hsq : ((tot : ℝ) / (walkS : ℝ)) ^ 2 ≤
      (((cb_num : ℝ) / 10 ^ 6) * (((blo_n * walkQ + kap * blo_d : ℕ) : ℝ) / ((blo_d : ℝ) * (walkQ : ℝ))) /
        Real.sqrt (M : ℝ)) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt hMpos.le]
    have hden1 : 0 < (walkS : ℝ) ^ 2 := by positivity
    have hden2 : 0 < (M : ℝ) := hMpos
    rw [div_le_div_iff₀ hden1 hden2]
    have hden3 : (0 : ℝ) < (10 ^ 12 : ℝ) * ((blo_d : ℝ) ^ 2) * ((walkQ : ℝ) ^ 2) := by positivity
    have hrew : ((cb_num : ℝ) ^ 2 / (10 ^ 6 : ℝ) ^ 2 *
        (((blo_n * walkQ + kap * blo_d : ℕ) : ℝ) ^ 2 / ((blo_d : ℝ) * (walkQ : ℝ)) ^ 2)) *
        (walkS : ℝ) ^ 2 =
        ((cb_num : ℝ) ^ 2 * (walkS : ℝ) ^ 2 * ((blo_n * walkQ + kap * blo_d : ℕ) : ℝ) ^ 2) /
          ((10 ^ 12 : ℝ) * (blo_d : ℝ) ^ 2 * (walkQ : ℝ) ^ 2) := by
      have : (10 ^ 6 : ℝ) ^ 2 = (10 ^ 12 : ℝ) := by norm_num
      rw [this]; ring
    rw [hrew, le_div_iff₀ hden3]
    linarith only [hnatR]
  have hrt : (tot : ℝ) / (walkS : ℝ) ≤
      ((cb_num : ℝ) / 10 ^ 6) * (((blo_n * walkQ + kap * blo_d : ℕ) : ℝ) / ((blo_d : ℝ) * (walkQ : ℝ))) /
        Real.sqrt (M : ℝ) := by
    have hLnn : 0 ≤ (tot : ℝ) / (walkS : ℝ) := by positivity
    have hRnn : 0 ≤ ((cb_num : ℝ) / 10 ^ 6) * (((blo_n * walkQ + kap * blo_d : ℕ) : ℝ) / ((blo_d : ℝ) * (walkQ : ℝ))) /
        Real.sqrt (M : ℝ) := by positivity
    nlinarith only [hsq, hLnn, hRnn]
  have hmono : ((cb_num : ℝ) / 10 ^ 6) * (((blo_n * walkQ + kap * blo_d : ℕ) : ℝ) / ((blo_d : ℝ) * (walkQ : ℝ))) /
        Real.sqrt (M : ℝ) ≤
      ((cb_num : ℝ) / 10 ^ 6) * (b + κ_walk isRev) / Real.sqrt (M : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbase_le hCB_pos.le) (Real.sqrt_nonneg _)
  exact le_trans hdp (le_trans hrt hmono)

-- Ultra-fast small-horizon kernel base certificates (`M ≤ 20` forward, `M ≤ 32` reversed; zero `native_decide`)
section BaseCertificates
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
private theorem fwd_bin_0 : checkWalkBin false 0 1 1 2 2500000 (walkRow false 1 2 0) 0 20 = true := by decide
private theorem fwd_bin_1 : checkWalkBin false 1 2 3 2 2500000 (walkRow false 3 2 0) 0 20 = true := by decide

private theorem rev_bin_0 : checkWalkBin true 0 1 1 8 2150000 (walkRow true 1 8 0) 0 32 = true := by decide
private theorem rev_bin_1 : checkWalkBin true 1 8 1 4 2150000 (walkRow true 1 4 0) 0 32 = true := by decide
private theorem rev_bin_2 : checkWalkBin true 1 4 1 2 2150000 (walkRow true 1 2 0) 0 32 = true := by decide
private theorem rev_bin_3 : checkWalkBin true 1 2 4 5 2150000 (walkRow true 4 5 0) 0 32 = true := by decide
private theorem rev_bin_4 : checkWalkBin true 4 5 6 5 2150000 (walkRow true 6 5 0) 0 32 = true := by decide
private theorem rev_bin_5 : checkWalkBin true 6 5 7 4 2150000 (walkRow true 7 4 0) 0 32 = true := by decide
private theorem rev_bin_6 : checkWalkBin true 7 4 5 2 2150000 (walkRow true 5 2 0) 0 32 = true := by decide
end BaseCertificates

private theorem walk_base_fwd_20 (M : ℕ) (hM1 : 1 ≤ M) (hMle : M ≤ 20) {b : ℝ} (hb : 0 ≤ b) :
    p_walk false M b ≤ (25 / 10 : ℝ) * (b + κ_walk false) / Real.sqrt (M : ℝ) := by
  have h25 : ((2500000 : ℕ) : ℝ) / 10 ^ 6 = 25 / 10 := by norm_num
  by_cases h1 : b ≤ 1 / 2
  · simpa only [h25] using walk_bin_bound false 0 1 1 2 2500000 20 (by decide) (by decide) (by decide)
      fwd_bin_0 M hM1 hMle (by norm_num; linarith) (by norm_num; linarith)
  · by_cases h2 : b ≤ 3 / 2
    · simpa only [h25] using walk_bin_bound false 1 2 3 2 2500000 20 (by decide) (by decide) (by decide)
        fwd_bin_1 M hM1 hMle (by norm_num; linarith) (by norm_num; linarith)
    · refine le_trans (probA_le_one M _) ?_
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      rw [one_le_div (Real.sqrt_pos.mpr hMpos)]
      have hsq : Real.sqrt (M : ℝ) ≤ 5 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        have hMR : (M : ℝ) ≤ 20 := by exact_mod_cast hMle
        linarith [show (20 : ℝ) ≤ 5 ^ 2 by norm_num]
      have hα := α_bounds.1
      unfold κ_walk; simp only [Bool.false_eq_true, ↓reduceIte]; linarith

private theorem walk_base_fwd_41 (M : ℕ) (hM1 : 1 ≤ M) (hMle : M ≤ 41) {b : ℝ} (hb : 0 ≤ b) :
    p_walk false M b ≤ (29 / 10 : ℝ) * (b + κ_walk false) / Real.sqrt (M : ℝ) := by
  by_cases h20 : M ≤ 20
  · refine le_trans (walk_base_fwd_20 M hM1 h20 hb) ?_
    have hbp : 0 ≤ b + κ_walk false := add_nonneg hb (κ_walk_pos false).le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hbp) (Real.sqrt_nonneg _)
  · exact halving_transfer false M 10 (by decide) (by omega) hb
      (lam := 695 / 1000) (C_in := 25 / 10) (C_out := 29 / 10)
      (RM_hi := 62571 / 31250) (inv_hi := 223607 / 10 ^ 6) (kap_lo := 630929753 / 10 ^ 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [κ_walk, Bool.false_eq_true, ↓reduceIte]; exact α_bounds.1.le)
      (by norm_num) (by norm_num) (by unfold C_loc; norm_num) (by unfold C_loc; norm_num)
      (walk_base_fwd_20 (M / 2) (by omega) (by omega) hb)

private theorem walk_base_fwd (M : ℕ) (hM1 : 1 ≤ M) (hMlt : M < 80) {b : ℝ} (hb : 0 ≤ b) :
    p_walk false M b ≤ C_B_walk false * (b + κ_walk false) / Real.sqrt (M : ℝ) := by
  by_cases h41 : M ≤ 41
  · refine le_trans (walk_base_fwd_41 M hM1 h41 hb) ?_
    have hbp : 0 ≤ b + κ_walk false := add_nonneg hb (κ_walk_pos false).le
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold C_B_walk C_B_fwd; norm_num) hbp) (Real.sqrt_nonneg _)
  · exact halving_transfer false M 21 (by decide) (by omega) hb
      (lam := 647 / 1000) (C_in := 29 / 10) (C_out := C_B_walk false)
      (RM_hi := 1000271 / 500000) (inv_hi := 2411 / 15625) (kap_lo := 630929753 / 10 ^ 9)
      (by norm_num) (by norm_num) (by unfold C_B_walk C_B_fwd; norm_num) (by norm_num) (by norm_num)
      (by simp only [κ_walk, Bool.false_eq_true, ↓reduceIte]; exact α_bounds.1.le)
      (by norm_num) (by norm_num)
      (by unfold C_loc C_B_walk C_B_fwd; norm_num) (by unfold C_loc C_B_walk C_B_fwd; norm_num)
      (walk_base_fwd_41 (M / 2) (by omega) (by omega) hb)

private theorem walk_base_rev_32 (M : ℕ) (hM1 : 1 ≤ M) (hMle : M ≤ 32) {b : ℝ} (hb : 0 ≤ b) :
    p_walk true M b ≤ (215 / 100 : ℝ) * (b + κ_walk true) / Real.sqrt (M : ℝ) := by
  have h215 : ((2150000 : ℕ) : ℝ) / 10 ^ 6 = 215 / 100 := by norm_num
  by_cases h1 : b ≤ 1 / 8
  · simpa only [h215] using walk_bin_bound true 0 1 1 8 2150000 32 (by decide) (by decide) (by decide)
      rev_bin_0 M hM1 hMle (by norm_num; linarith) (by norm_num; linarith)
  · by_cases h2 : b ≤ 1 / 4
    · simpa only [h215] using walk_bin_bound true 1 8 1 4 2150000 32 (by decide) (by decide) (by decide)
        rev_bin_1 M hM1 hMle (by norm_num; linarith) (by norm_num; linarith)
    · by_cases h3 : b ≤ 1 / 2
      · simpa only [h215] using walk_bin_bound true 1 4 1 2 2150000 32 (by decide) (by decide) (by decide)
          rev_bin_2 M hM1 hMle (by norm_num; linarith) (by norm_num; linarith)
      · by_cases h4 : b ≤ 4 / 5
        · simpa only [h215] using walk_bin_bound true 1 2 4 5 2150000 32 (by decide) (by decide) (by decide)
            rev_bin_3 M hM1 hMle (by norm_num; linarith) (by norm_num; linarith)
        · by_cases h5 : b ≤ 6 / 5
          · simpa only [h215] using walk_bin_bound true 4 5 6 5 2150000 32 (by decide) (by decide) (by decide)
              rev_bin_4 M hM1 hMle (by norm_num; linarith) (by norm_num; linarith)
          · by_cases h6 : b ≤ 7 / 4
            · simpa only [h215] using walk_bin_bound true 6 5 7 4 2150000 32 (by decide) (by decide) (by decide)
                rev_bin_5 M hM1 hMle (by norm_num; linarith) (by norm_num; linarith)
            · by_cases h7 : b ≤ 5 / 2
              · simpa only [h215] using walk_bin_bound true 7 4 5 2 2150000 32 (by decide) (by decide) (by decide)
                  rev_bin_6 M hM1 hMle (by norm_num; linarith) (by norm_num; linarith)
              · refine le_trans (probA_le_one M _) ?_
                have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
                rw [one_le_div (Real.sqrt_pos.mpr hMpos)]
                have hsq : Real.sqrt (M : ℝ) ≤ 6 := by
                  rw [Real.sqrt_le_iff]
                  refine ⟨by norm_num, ?_⟩
                  have hMR : (M : ℝ) ≤ 32 := by exact_mod_cast hMle
                  linarith [show (32 : ℝ) ≤ 6 ^ 2 by norm_num]
                have homa := one_sub_α_bounds.1
                unfold κ_walk; simp only [↓reduceIte]; linarith

private theorem walk_base_rev_65 (M : ℕ) (hM1 : 1 ≤ M) (hMle : M ≤ 65) {b : ℝ} (hb : 0 ≤ b) :
    p_walk true M b ≤ (28 / 10 : ℝ) * (b + κ_walk true) / Real.sqrt (M : ℝ) := by
  by_cases h32 : M ≤ 32
  · refine le_trans (walk_base_rev_32 M hM1 h32 hb) ?_
    have hbp : 0 ≤ b + κ_walk true := add_nonneg hb (κ_walk_pos true).le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hbp) (Real.sqrt_nonneg _)
  · exact halving_transfer true M 16 (by decide) (by omega) hb
      (lam := 684 / 1000) (C_in := 215 / 100) (C_out := 28 / 10)
      (RM_hi := 2000919 / 10 ^ 6) (inv_hi := 176777 / 10 ^ 6) (kap_lo := 369070246 / 10 ^ 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [κ_walk, ↓reduceIte]; exact one_sub_α_bounds.1.le)
      (by norm_num) (by norm_num) (by unfold C_loc; norm_num) (by unfold C_loc; norm_num)
      (walk_base_rev_32 (M / 2) (by omega) (by omega) hb)

private theorem walk_base_rev_131 (M : ℕ) (hM1 : 1 ≤ M) (hMle : M ≤ 131) {b : ℝ} (hb : 0 ≤ b) :
    p_walk true M b ≤ (315 / 100 : ℝ) * (b + κ_walk true) / Real.sqrt (M : ℝ) := by
  by_cases h65 : M ≤ 65
  · refine le_trans (walk_base_rev_65 M hM1 h65 hb) ?_
    have hbp : 0 ≤ b + κ_walk true := add_nonneg hb (κ_walk_pos true).le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hbp) (Real.sqrt_nonneg _)
  · exact halving_transfer true M 33 (by decide) (by omega) hb
      (lam := 617 / 1000) (C_in := 28 / 10) (C_out := 315 / 100)
      (RM_hi := 2000223 / 10 ^ 6) (inv_hi := 30773 / 250000) (kap_lo := 369070246 / 10 ^ 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [κ_walk, ↓reduceIte]; exact one_sub_α_bounds.1.le)
      (by norm_num) (by norm_num) (by unfold C_loc; norm_num) (by unfold C_loc; norm_num)
      (walk_base_rev_65 (M / 2) (by omega) (by omega) hb)

private theorem walk_base_rev (M : ℕ) (hM1 : 1 ≤ M) (hMlt : M < 250) {b : ℝ} (hb : 0 ≤ b) :
    p_walk true M b ≤ C_B_walk true * (b + κ_walk true) / Real.sqrt (M : ℝ) := by
  by_cases h131 : M ≤ 131
  · refine le_trans (walk_base_rev_131 M hM1 h131 hb) ?_
    have hbp : 0 ≤ b + κ_walk true := add_nonneg hb (κ_walk_pos true).le
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold C_B_walk C_B_rev; norm_num) hbp) (Real.sqrt_nonneg _)
  · exact halving_transfer true M 66 (by decide) (by omega) hb
      (lam := 593 / 1000) (C_in := 315 / 100) (C_out := C_B_walk true)
      (RM_hi := 2000057 / 10 ^ 6) (inv_hi := 87039 / 10 ^ 6) (kap_lo := 369070246 / 10 ^ 9)
      (by norm_num) (by norm_num) (by unfold C_B_walk C_B_rev; norm_num) (by norm_num) (by norm_num)
      (by simp only [κ_walk, ↓reduceIte]; exact one_sub_α_bounds.1.le)
      (by norm_num) (by norm_num)
      (by unfold C_loc C_B_walk C_B_rev; norm_num) (by unfold C_loc C_B_walk C_B_rev; norm_num)
      (walk_base_rev_131 (M / 2) (by omega) (by omega) hb)

/-- Unified Lemma 3.2: strong induction over all `M ≥ 1` and `b ≥ 0`. -/
theorem walk_survival_bound (isRev : Bool) (M : ℕ) (hM : 1 ≤ M) {b : ℝ} (hb : 0 ≤ b) :
    p_walk isRev M b ≤ C_B_walk isRev * (b + κ_walk isRev) / Real.sqrt (M : ℝ) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    cases isRev
    · by_cases hge : 80 ≤ M
      · have hhalf_lt : M / 2 < M := Nat.div_lt_self (by omega) (by decide)
        exact halving_transfer false M 40 (by decide) (by omega) hb
          (lam := 604 / 1000) (C_in := C_B_walk false) (C_out := C_B_walk false)
          (RM_hi := 20001525 / 10 ^ 7) (inv_hi := 1118034 / 10 ^ 7) (kap_lo := 630929753 / 10 ^ 9)
          (by norm_num) (by unfold C_B_walk C_B_fwd; norm_num) (by unfold C_B_walk C_B_fwd; norm_num)
          (by norm_num) (by norm_num)
          (by simp only [κ_walk, Bool.false_eq_true, ↓reduceIte]; exact α_bounds.1.le)
          (by norm_num) (by norm_num)
          (by unfold C_loc C_B_walk C_B_fwd; norm_num) (by unfold C_loc C_B_walk C_B_fwd; norm_num)
          (ih (M / 2) hhalf_lt (by omega))
      · exact walk_base_fwd M hM (by omega) hb
    · by_cases hge : 250 ≤ M
      · have hhalf_lt : M / 2 < M := Nat.div_lt_self (by omega) (by decide)
        exact halving_transfer true M 125 (by decide) (by omega) hb
          (lam := 574 / 1000) (C_in := C_B_walk true) (C_out := C_B_walk true)
          (RM_hi := 20000159 / 10 ^ 7) (inv_hi := 632456 / 10 ^ 7) (kap_lo := 369070246 / 10 ^ 9)
          (by norm_num) (by unfold C_B_walk C_B_rev; norm_num) (by unfold C_B_walk C_B_rev; norm_num)
          (by norm_num) (by norm_num)
          (by simp only [κ_walk, ↓reduceIte]; exact one_sub_α_bounds.1.le)
          (by norm_num) (by norm_num)
          (by unfold C_loc C_B_walk C_B_rev; norm_num) (by unfold C_loc C_B_walk C_B_rev; norm_num)
          (ih (M / 2) hhalf_lt (by omega))
      · exact walk_base_rev M hM (by omega) hb

/-- Lemma 3.2 (`lem:survival`, forward): `p_fwd(M, b) ≤ 3.313138 * (b + α) / √M`. -/
theorem p_fwd_le (M : ℕ) (hM : 1 ≤ M) {b : ℝ} (hb : 0 ≤ b) :
    p_fwd M b ≤ C_B_fwd * (b + α) / Real.sqrt (M : ℝ) :=
  walk_survival_bound false M hM hb

/-- Lemma 3.2 (`lem:survival`, reversed): `p_rev(M, b) ≤ 3.406394 * (b + 1 - α) / √M`. -/
theorem p_rev_le (M : ℕ) (hM : 1 ≤ M) {b : ℝ} (hb : 0 ≤ b) :
    p_rev M b ≤ C_B_rev * (b + (1 - α)) / Real.sqrt (M : ℝ) :=
  walk_survival_bound true M hM hb

end Paper2Formalization
