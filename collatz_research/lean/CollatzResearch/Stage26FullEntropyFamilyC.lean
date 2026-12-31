import CollatzResearch.Stage19ChristoffelExtremal
import CollatzResearch.Stage20Half2Results
import CollatzResearch.Stage21ComplexityDeficit
import CollatzResearch.Stage21HighEntropyFamilies
import CollatzResearch.Stage23GenericDensity
import CollatzResearch.Stage23GenericNoGo
import CollatzResearch.Stage24SwapBallT5

/-!
# Stage 26 Module #117: Full-Critical-Entropy Pointwise Family `F_C`

Honesty Notice:
- The Collatz conjecture, Half I, and Half II remain unproven.
- The family `InFamilyC N r` constructed here achieves full critical topological entropy rate
  `H_2(log_3 2) ≈ 0.949956` and stretched-exponential cardinality
  `>= binCoeff N r * 2^(-O(N^(1/3) log N))` across the critical strip `3^r < 2^N ∧ N < 2 * r`
  (strictly containing the tight critical line `3^r < 2^N < 2 * 3^r`), yet has proportion
  `o(1)` (zero density) in `D_{N,r}` — matching `No-Go #32` (`Stage21HighEntropyFamilies`,
  `MainResults #72`) and `Theorem Omega.2c`'s `2^(-Theta(N^(1/3)))` boundary (verified in
  `lab/stage26_spec_check.py`).
- All pointwise exclusions belong strictly to the non-generic structured `缩小 R` slice permitted
  by `theory/51D_HALF2_GENERIC_FREEZE.md` and do NOT lift the Half-II generic pointwise freeze.

## Structure
- **Part I (`corridor_words_card_ge_half`)**: Pure-`Nat`/`Int` sampling-without-replacement
  discrete martingale + Kolmogorov `L^2` maximal inequality + reversal union bound, proving
  `2 * |Corr(M, s)| >= binCoeff M s` for all `M >= 2`, `0 <= s <= M`.
- **Part II (`InFamilyC`, `familyC_card_lower_bound`)**: Computable multi-block balanced
  corridor + shared-prefix primitive family with `deficitMinus W <= 4 * natCbrt N + 10`,
  `cycComplexity W (9 * natCbrt N) < N`, and stretched-exponential cardinality lower bound.
- **Part III (`theorem_familyC_unconditional_below`, `theorem_familyC_full_critical_entropy_exclusion`)**:
  Tier-1 (zero Rhin, zero Barina) and Tier-2 (`Log23IrrationalityMeasure 14 458`) pointwise `= 0`
  cycle exclusions (all cycles, `gcd(N, r) >= 1`), exported as `MainResults #90`–`#91`.
-/

namespace CollatzResearch

-- ============================================================
-- Section 0: Pure-Init List, Binomial, and Counting Helpers
-- ============================================================

private theorem allBoolLists_length_s26 (n : Nat) : (allBoolLists n).length = 2 ^ n := by
  induction n with | zero => rfl | succ n ih => simp only [allBoolLists, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

private theorem allBoolLists_mem_iff_s26 (n : Nat) (w : List Bool) : w ∈ allBoolLists n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp only [allBoolLists, List.mem_singleton, List.length_eq_zero]
  | succ n ih =>
    simp only [allBoolLists, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
    · intro hlen; cases w with
      | nil => simp at hlen
      | cons b u =>
        have hu : u.length = n := by simpa using hlen
        cases b
        · exact Or.inl ⟨u, (ih u).mpr hu, rfl⟩
        · exact Or.inr ⟨u, (ih u).mpr hu, rfl⟩

private theorem nodup_append_s26 {α : Type _} {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons a rest ih =>
    rw [List.nodup_cons] at h1; simp only [List.cons_append, List.nodup_cons]
    refine ⟨fun hm => (List.mem_append.mp hm).elim h1.1 (hdisj a (by simp)), ih h1.2 (fun x hx => hdisj x (by simp [hx]))⟩

private theorem nat_sum_append_s26 (l1 l2 : List Nat) : (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with | nil => simp | cons a rest ih => simp [List.cons_append, List.sum_cons, ih]; omega

private theorem int_sum_append_s26 (l1 l2 : List Int) : (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with | nil => simp | cons a rest ih => simp [List.cons_append, List.sum_cons, ih]; omega

private theorem take_append_of_le_s26 {α : Type _} (v w : List α) {t : Nat} (ht : t ≤ v.length) : (v ++ w).take t = v.take t := by
  induction v generalizing t with
  | nil => have ht0 : t = 0 := (by simp at ht; omega); subst ht0; rfl
  | cons a rest ih => cases t with | zero => rfl | succ t' => simp only [List.cons_append, List.take_succ_cons]; congr 1; exact ih (by simpa using ht)

private theorem take_append_of_ge_s26 {α : Type _} (v w : List α) {t : Nat} (ht : v.length ≤ t) : (v ++ w).take t = v ++ w.take (t - v.length) := by
  induction v generalizing t with
  | nil => simp
  | cons a rest ih =>
    cases t with
    | zero => simp at ht
    | succ t' => simp only [List.cons_append, List.take_succ_cons, List.length_cons, show t' + 1 - (rest.length + 1) = t' - rest.length by omega]; congr 1; exact ih (by simpa using ht)

private theorem drop_append_of_le_s26 {α : Type _} (v w : List α) {t : Nat} (ht : t ≤ v.length) : (v ++ w).drop t = v.drop t ++ w := by
  induction v generalizing t with
  | nil => have ht0 : t = 0 := (by simp at ht; exact ht); subst ht0; rfl
  | cons a rest ih => cases t with | zero => rfl | succ t' => simp only [List.cons_append, List.drop_succ_cons]; exact ih (by simpa using ht)

private theorem drop_append_of_ge_s26 {α : Type _} (v w : List α) {t : Nat} (ht : v.length ≤ t) : (v ++ w).drop t = w.drop (t - v.length) := by
  induction v generalizing t with
  | nil => simp
  | cons a rest ih =>
    cases t with
    | zero => simp at ht
    | succ t' => simp only [List.cons_append, List.drop_succ_cons, List.length_cons, show t' + 1 - (rest.length + 1) = t' - rest.length by omega]; exact ih (by simpa using ht)

private def natProd_s26 : List Nat → Nat | [] => 1 | a :: rest => a * natProd_s26 rest

private theorem natProd_append_s26 (l1 l2 : List Nat) : natProd_s26 (l1 ++ l2) = natProd_s26 l1 * natProd_s26 l2 := by
  induction l1 with | nil => simp [natProd_s26] | cons a rest ih => simp [List.cons_append, natProd_s26, ih, Nat.mul_assoc]

private theorem nat_pow_lt_pow_left_s26 {a b n : Nat} (hab : a < b) (hn : 1 ≤ n) : a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simpa using hab
    · rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_lt_mul_of_lt_of_lt (ih (by omega)) hab

private theorem getD_eq_getElem_s26 {α : Type _} (l : List α) (i : Nat) (d : α) (hi : i < l.length) : l.getD i d = l[i] := by
  induction l generalizing i with | nil => simp at hi | cons a rest ih => cases i with | zero => rfl | succ i' => exact ih i' (by simpa using hi)

private theorem nodup_map_inj_s26 {α β : Type _} (f : α → β) (l : List α) (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2 (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩; exact hnd.1 ((hinj b (by simp [hb]) a (by simp) hfb) ▸ hb)

private theorem allBoolLists_nodup_s26 (n : Nat) : (allBoolLists n).Nodup := by
  induction n with
  | zero => simp [allBoolLists]
  | succ n ih =>
    simp only [allBoolLists]
    refine nodup_append_s26 (nodup_map_inj_s26 (false :: ·) _ ih (fun _ _ _ _ h => (List.cons.inj h).2))
      (nodup_map_inj_s26 (true :: ·) _ ih (fun _ _ _ _ h => (List.cons.inj h).2)) (fun x hx hy => ?_)
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rcases List.mem_map.mp hy with ⟨_, _, hxy⟩; exact Bool.noConfusion (List.cons.inj hxy).1

private theorem list_filter_map_len_s26 {α β : Type _} (g : α → β) (p : β → Bool) (xs : List α) :
    ((xs.map g).filter p).length = (xs.filter (fun x => p (g x))).length := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.map_cons, List.filter_cons]; cases p (g x) <;> simp [ih]

private theorem nodup_length_le_of_subset_s26 {α : Type _} (l1 l2 : List α) (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd; rcases List.append_of_mem (hsub a (by simp)) with ⟨l2a, l2b, rfl⟩
    have hih := ih (l2a ++ l2b) hnd.2 (fun x hx => by
      have hx2 := hsub x (by simp [hx]); simp only [List.mem_append, List.mem_cons] at hx2 ⊢
      exact hx2.elim Or.inl (fun h => h.elim (fun heq => absurd (heq ▸ hx) hnd.1) Or.inr))
    simp only [List.length_cons, List.length_append] at hih ⊢; omega

private theorem nodup_flatMap_s26 {α β : Type _} (l : List α) (f : α → List β)
    (hnd_l : l.Nodup) (hnd_f : ∀ a ∈ l, (f a).Nodup) (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd_l; simp only [List.flatMap_cons]
    refine nodup_append_s26 (hnd_f a (by simp)) (ih hnd_l.2 (fun b hb => hnd_f b (by simp [hb]))
      (fun b hb c hc hbc => hdisj b (by simp [hb]) c (by simp [hc]) hbc)) (fun x hx hy => ?_)
    rcases List.mem_flatMap.mp hy with ⟨b, hb, hxb⟩; exact hdisj a (by simp) b (by simp [hb]) (fun h => hnd_l.1 (h ▸ hb)) x hx hxb

private theorem length_flatMap_s26 {α β : Type _} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by
  induction l with | nil => rfl | cons a rest ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem binCoeff_zero_s26 (n : Nat) : binCoeff n 0 = 1 := by cases n <;> rfl

private theorem binCoeff_of_lt_s26 (n k : Nat) (h : n < k) : binCoeff n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih => cases k with | zero => omega | succ k' => simp only [binCoeff]; rw [ih k' (by omega), ih (k' + 1) (by omega)]

private theorem binCoeff_self_s26 (n : Nat) : binCoeff n n = 1 := by
  induction n with | zero => rfl | succ n ih => simp only [binCoeff, ih, binCoeff_of_lt_s26 n (n + 1) (by omega)]

private theorem binCoeff_mul_succ_s26 (n k : Nat) : (k + 1) * binCoeff (n + 1) (k + 1) = (n + 1) * binCoeff n k := by
  induction n generalizing k with
  | zero => cases k with | zero => rfl | succ k' => rw [binCoeff_of_lt_s26 1 (k' + 2) (by omega), binCoeff_of_lt_s26 0 (k' + 1) (by omega)]; simp
  | succ n ih =>
    cases k with
    | zero =>
      have h1 : binCoeff (n + 1) 1 = n + 1 := by have h0 := ih 0; rw [binCoeff_zero_s26] at h0; simpa using h0
      change 1 * (binCoeff (n + 1) 0 + binCoeff (n + 1) 1) = (n + 2) * binCoeff (n + 1) 0; rw [binCoeff_zero_s26, h1]; omega
    | succ k' =>
      have hA := ih k'; have hB := ih (k' + 1); have hC : binCoeff (n + 1) (k' + 1) = binCoeff n k' + binCoeff n (k' + 1) := rfl
      change (k' + 2) * (binCoeff (n + 1) (k' + 1) + binCoeff (n + 1) (k' + 2)) = (n + 2) * (binCoeff n k' + binCoeff n (k' + 1))
      calc (k' + 2) * (binCoeff (n + 1) (k' + 1) + binCoeff (n + 1) (k' + 2))
          = (k' + 1) * binCoeff (n + 1) (k' + 1) + binCoeff (n + 1) (k' + 1) + (k' + 2) * binCoeff (n + 1) (k' + 2) := by
              rw [Nat.mul_add, show k' + 2 = (k' + 1) + 1 by omega, Nat.add_mul (k' + 1) 1, Nat.one_mul]
        _ = (n + 1) * binCoeff n k' + (binCoeff n k' + binCoeff n (k' + 1)) + (n + 1) * binCoeff n (k' + 1) := by rw [hA, hB, ← hC]
        _ = (n + 2) * (binCoeff n k' + binCoeff n (k' + 1)) := by
              rw [Nat.mul_add, show n + 2 = (n + 1) + 1 by omega, Nat.add_mul (n + 1) 1, Nat.add_mul (n + 1) 1, Nat.one_mul, Nat.one_mul]; omega

private theorem binCoeff_step_s26 (n k : Nat) (hkn : k < n) : (k + 1) * binCoeff n (k + 1) = (n - k) * binCoeff n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => have h1 := binCoeff_mul_succ_s26 n 0; rw [binCoeff_zero_s26] at h1 ⊢; omega
    | succ k' =>
      have h1 := binCoeff_mul_succ_s26 n (k' + 1); have h2 := binCoeff_mul_succ_s26 n k'
      have hmul : (k' + 1) * ((k' + 2) * binCoeff (n + 1) (k' + 2)) = (k' + 1) * ((n - k') * binCoeff (n + 1) (k' + 1)) := by
        calc (k' + 1) * ((k' + 2) * binCoeff (n + 1) (k' + 2)) = (n + 1) * ((k' + 1) * binCoeff n (k' + 1)) := by rw [h1]; ac_rfl
          _ = (n - k') * ((n + 1) * binCoeff n k') := by rw [ih k' (by omega)]; ac_rfl
          _ = (k' + 1) * ((n - k') * binCoeff (n + 1) (k' + 1)) := by rw [← h2]; ac_rfl
      rw [show n + 1 - (k' + 1) = n - k' by omega]; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k' + 1) hmul

private theorem binCoeff_compl_mul_s26 (n k : Nat) (hk : k ≤ n + 1) : (n + 1 - k) * binCoeff (n + 1) k = (n + 1) * binCoeff n k := by
  cases k with
  | zero => simp [binCoeff_zero_s26]
  | succ k' =>
    by_cases hlt : k' + 1 ≤ n
    · have := binCoeff_step_s26 (n + 1) (k' + 1) (by omega); have := binCoeff_mul_succ_s26 n (k' + 1); omega
    · rw [show k' + 1 = n + 1 by omega, binCoeff_of_lt_s26 n (n + 1) (by omega)]; simp

private theorem list_sum_map_le_s26 {α : Type _} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with | nil => simp | cons a rest ih => simp only [List.map_cons, List.sum_cons]; have := h a (by simp); have := ih (fun x hx => h x (by simp [hx])); omega

private theorem list_sum_map_mul_left_s26 {α : Type _} (c : Nat) (l : List α) (f : α → Nat) : c * (l.map f).sum = (l.map (fun x => c * f x)).sum := by
  induction l with | nil => simp | cons a rest ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

private theorem list_sum_map_add_s26 {α : Type _} (l : List α) (f g : α → Nat) : (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_map_const_s26 {α : Type _} (c : Nat) (l : List α) : (l.map (fun _ => c)).sum = l.length * c := by
  induction l with | nil => simp | cons a rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

private theorem int_sum_map_add_s26 {α : Type _} (l : List α) (f g : α → Int) : (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem int_sum_map_mul_left_s26 {α : Type _} (c : Int) (l : List α) (f : α → Int) : c * (l.map f).sum = (l.map (fun x => c * f x)).sum := by
  induction l with | nil => simp | cons a rest ih => simp only [List.map_cons, List.sum_cons, Int.mul_add, ih]

private theorem int_sum_map_le_s26 {α : Type _} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with | nil => simp | cons a rest ih => simp only [List.map_cons, List.sum_cons]; have := h a (by simp); have := ih (fun x hx => h x (by simp [hx])); omega

private theorem int_sum_map_const_s26 {α : Type _} (c : Int) (l : List α) : (l.map (fun _ => c)).sum = (l.length : Int) * c := by
  induction l with | nil => simp | cons a rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega

private theorem int_sum_map_natCast_s26 {α : Type _} (l : List α) (f : α → Nat) : ((l.map f).sum : Int) = (l.map (fun x => (f x : Int))).sum := by
  induction l with | nil => simp | cons a rest ih => simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]

private theorem int_sq_nonneg_s26 (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have := Int.mul_nonneg (by omega : 0 ≤ -x) (by omega : 0 ≤ -x); rwa [Int.neg_mul_neg] at this

private theorem int_sum_sublist_le_s26 {α : Type _} (l1 l2 : List α) (f : α → Int)
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) (hnn : ∀ x ∈ l2, 0 ≤ f x) : (l1.map f).sum ≤ (l2.map f).sum := by
  induction l1 generalizing l2 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have h0 : (l2.map (fun _ => (0 : Int))).sum = 0 := by rw [int_sum_map_const_s26]; simp
    rw [← h0]; exact int_sum_map_le_s26 l2 _ f hnn
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd; rcases List.append_of_mem (hsub a (by simp)) with ⟨l2a, l2b, rfl⟩
    have hih := ih (l2a ++ l2b) hnd.2
      (fun x hx => by have hx2 := hsub x (by simp [hx]); simp only [List.mem_append, List.mem_cons] at hx2 ⊢; exact hx2.elim Or.inl (fun h => h.elim (fun heq => absurd (heq ▸ hx) hnd.1) Or.inr))
      (fun x hx => hnn x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; exact hx.elim Or.inl (fun h2 => Or.inr (Or.inr h2))))
    simp only [List.map_cons, List.sum_cons, List.map_append] at hih ⊢; rw [int_sum_append_s26] at hih ⊢; simp only [List.sum_cons]; omega

private theorem int_sum_flatMap_s26 {α β : Type _} (l : List α) (g : α → List β) (f : β → Int) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with | nil => simp | cons a rest ih => simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons]; rw [int_sum_append_s26, ih]

private theorem ones_reverse_s26 (w : List Bool) : ones w.reverse = ones w := by
  induction w with | nil => rfl | cons b rest ih => simp only [List.reverse_cons, ones_append, ih]; cases b <;> simp [ones] <;> omega

private theorem ones_take_add_drop_s26 (w : List Bool) (t : Nat) : ones (w.take t) + ones (w.drop t) = ones w := by
  rw [← ones_append, List.take_append_drop]

private theorem ones_take_reverse_s26 (w : List Bool) (t : Nat) (ht : t ≤ w.length) :
    ones (w.reverse.take t) + ones (w.take (w.length - t)) = ones w := by
  have h1 : w.reverse.take t = (w.drop (w.length - t)).reverse := by
    apply List.ext_getElem; · simp; omega
    · intro i hi1 hi2; simp only [List.length_take, List.length_reverse] at hi1
      simp only [List.getElem_take, List.getElem_reverse, List.getElem_drop, List.length_drop]; congr 1; omega
  rw [h1, ones_reverse_s26, Nat.add_comm, ones_take_add_drop_s26]

-- ============================================================
-- Part I: Discrete Martingale & Kolmogorov L^2 Corridor Theorem
-- ============================================================

def fixedWeightWords (M s : Nat) : List (List Bool) := (allBoolLists M).filter (fun u => decide (ones u = s))
private theorem fixedWeightWords_nodup_s26 (M s : Nat) : (fixedWeightWords M s).Nodup := (allBoolLists_nodup_s26 M).filter _
private theorem fixedWeightWords_mem_iff_s26 (M s : Nat) (u : List Bool) : u ∈ fixedWeightWords M s ↔ u.length = M ∧ ones u = s := by
  simp [fixedWeightWords, allBoolLists_mem_iff_s26]

theorem fixedWeightWords_length (M s : Nat) : (fixedWeightWords M s).length = binCoeff M s := by
  induction M generalizing s with
  | zero => cases s with | zero => rfl | succ _ => simp [fixedWeightWords, allBoolLists, ones, binCoeff]
  | succ M ih =>
    cases s with
    | zero =>
      simp only [fixedWeightWords, allBoolLists, List.filter_append, List.length_append, list_filter_map_len_s26, binCoeff_zero_s26]
      have hT : ((allBoolLists M).filter (fun d => decide (ones (true :: d) = 0))).length = 0 := by
        rw [List.length_eq_zero]; apply List.eq_nil_iff_forall_not_mem.mpr; intro d hd; simp only [List.mem_filter, ones, decide_eq_true_eq] at hd; omega
      change (fixedWeightWords M 0).length + _ = _; rw [hT, ih 0, binCoeff_zero_s26]
    | succ s' =>
      simp only [fixedWeightWords, allBoolLists, List.filter_append, List.length_append, list_filter_map_len_s26, binCoeff]
      have hT : ((allBoolLists M).filter (fun d => decide (ones (true :: d) = s' + 1))).length = (fixedWeightWords M s').length := by
        dsimp [fixedWeightWords]; congr 1; apply List.filter_congr; intro d _; simp only [ones, decide_eq_decide]; omega
      change (fixedWeightWords M (s' + 1)).length + _ = _; rw [hT, ih (s' + 1), ih s', Nat.add_comm]

private theorem fixedWeightWords_succ_eq_s26 (M s : Nat) :
    fixedWeightWords (M + 1) (s + 1) = (fixedWeightWords M (s + 1)).map (false :: ·) ++ (fixedWeightWords M s).map (true :: ·) := by
  simp only [fixedWeightWords, allBoolLists, List.filter_append]; congr 1
  · rw [List.filter_map]; rfl
  · rw [List.filter_map]; congr 1; apply List.filter_congr; intro d _; simp only [Function.comp_def, ones, decide_eq_decide]; omega

private theorem fixedWeightWords_succ_zero_s26 (M : Nat) : fixedWeightWords (M + 1) 0 = (fixedWeightWords M 0).map (false :: ·) := by
  simp only [fixedWeightWords, allBoolLists, List.filter_append]
  have hT : (((allBoolLists M).map (true :: ·)).filter (fun u => decide (ones u = 0))) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr; intro u hu; simp only [List.mem_filter, List.mem_map, decide_eq_true_eq] at hu
    rcases hu with ⟨⟨_, _, rfl⟩, h1⟩; simp [ones] at h1
  rw [hT, List.append_nil, List.filter_map]; rfl

private theorem sum_ones_take_fixedWeight_s26 (m k d : Nat) (hd : d ≤ m) :
    m * ((fixedWeightWords m k).map (fun u => ones (u.take d))).sum = d * k * binCoeff m k := by
  induction m generalizing k d with
  | zero => have hd0 : d = 0 := (by omega); subst hd0; simp
  | succ m ih =>
    cases d with
    | zero =>
      have : (fixedWeightWords (m + 1) k).map (fun u => ones (u.take 0)) = (fixedWeightWords (m + 1) k).map (fun _ => 0) :=
        List.map_congr_left (fun _ _ => rfl)
      rw [this, list_sum_map_const_s26]; simp
    | succ d' =>
      cases k with
      | zero =>
        rw [fixedWeightWords_succ_zero_s26, List.map_map]
        have hF : (fixedWeightWords m 0).map ((fun u => ones (u.take (d' + 1))) ∘ (false :: ·)) = (fixedWeightWords m 0).map (fun u => ones (u.take d')) :=
          List.map_congr_left (fun u _ => by simp [ones])
        have h0 : ((fixedWeightWords m 0).map (fun u => ones (u.take d'))).sum = 0 := by
          by_cases hm0 : m = 0
          · subst hm0; have hd0 : d' = 0 := (by omega); subst hd0; simp [fixedWeightWords, allBoolLists, ones]
          · have hih := ih 0 d' (by omega); simp at hih; exact (Nat.mul_eq_zero.mp hih).resolve_left hm0
        rw [hF, h0]; simp
      | succ k' =>
        by_cases hk : k' + 1 > m + 1
        · have hnil : fixedWeightWords (m + 1) (k' + 1) = [] := by rw [← List.length_eq_zero, fixedWeightWords_length, binCoeff_of_lt_s26 _ _ hk]
          rw [hnil, binCoeff_of_lt_s26 _ _ hk]; simp
        · by_cases hm0 : m = 0
          · subst hm0; have hd0 : d' = 0 := (by omega); have hk0 : k' = 0 := (by omega); subst hd0; subst hk0; decide
          · rw [fixedWeightWords_succ_eq_s26, List.map_append, nat_sum_append_s26, List.map_map, List.map_map]
            have hT : ((fixedWeightWords m k').map ((fun u => ones (u.take (d' + 1))) ∘ (true :: ·))).sum =
                binCoeff m k' + ((fixedWeightWords m k').map (fun u => ones (u.take d'))).sum := by
              have hmap : (fixedWeightWords m k').map ((fun u => ones (u.take (d' + 1))) ∘ (true :: ·)) =
                  (fixedWeightWords m k').map (fun u => 1 + ones (u.take d')) :=
                List.map_congr_left (fun u _ => by simp only [Function.comp_def, List.take_succ_cons, ones]; omega)
              rw [hmap, list_sum_map_add_s26, list_sum_map_const_s26, fixedWeightWords_length, Nat.mul_one]
            change (m + 1) * (((fixedWeightWords m (k' + 1)).map (fun u => ones (u.take d'))).sum + _) = _; rw [hT]
            have hih1 := ih (k' + 1) d' (by omega); have hih2 := ih k' d' (by omega)
            have hcm := binCoeff_mul_succ_s26 m k'; have hcc := binCoeff_compl_mul_s26 m (k' + 1) (by omega)
            let A1 := ((fixedWeightWords m (k' + 1)).map (fun u => ones (u.take d'))).sum
            let A2 := ((fixedWeightWords m k').map (fun u => ones (u.take d'))).sum
            apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m)
            change m * ((m + 1) * (A1 + (binCoeff m k' + A2))) = _
            calc m * ((m + 1) * (A1 + (binCoeff m k' + A2)))
                = (m + 1) * (m * A1 + m * binCoeff m k' + m * A2) := by
                    rw [Nat.mul_add (m + 1), Nat.mul_add (m + 1), Nat.mul_add (m + 1), Nat.mul_add (m + 1), Nat.mul_add m, Nat.mul_add m]
                    have s1 : m * ((m + 1) * A1) = (m + 1) * (m * A1) := by ac_rfl
                    have s2 : m * ((m + 1) * binCoeff m k') = (m + 1) * (m * binCoeff m k') := by ac_rfl
                    have s3 : m * ((m + 1) * A2) = (m + 1) * (m * A2) := by ac_rfl
                    rw [s1, s2, s3]; omega
              _ = (m + 1) * (d' * (k' + 1) * binCoeff m (k' + 1) + m * binCoeff m k' + d' * k' * binCoeff m k') := by rw [hih1, hih2]
              _ = d' * (k' + 1) * ((m + 1) * binCoeff m (k' + 1)) + (m + d' * k') * ((m + 1) * binCoeff m k') := by
                    rw [Nat.mul_add (m + 1), Nat.mul_add (m + 1), Nat.add_mul m (d' * k')]
                    have s1 : (m + 1) * (d' * (k' + 1) * binCoeff m (k' + 1)) = d' * (k' + 1) * ((m + 1) * binCoeff m (k' + 1)) := by ac_rfl
                    have s2 : (m + 1) * (m * binCoeff m k') = m * ((m + 1) * binCoeff m k') := by ac_rfl
                    have s3 : (m + 1) * (d' * k' * binCoeff m k') = d' * k' * ((m + 1) * binCoeff m k') := by ac_rfl
                    rw [s1, s2, s3]; omega
              _ = d' * (k' + 1) * ((m + 1 - (k' + 1)) * binCoeff (m + 1) (k' + 1)) + (m + d' * k') * ((k' + 1) * binCoeff (m + 1) (k' + 1)) := by rw [← hcc, ← hcm]
              _ = (d' * (m - k') + (m + d' * k')) * ((k' + 1) * binCoeff (m + 1) (k' + 1)) := by
                    rw [show m + 1 - (k' + 1) = m - k' by omega, Nat.add_mul (d' * (m - k'))]
                    have h1 : d' * (k' + 1) * ((m - k') * binCoeff (m + 1) (k' + 1)) = d' * (m - k') * ((k' + 1) * binCoeff (m + 1) (k' + 1)) := by ac_rfl
                    rw [h1]
              _ = (m * (d' + 1)) * ((k' + 1) * binCoeff (m + 1) (k' + 1)) := by
                    congr 1; have hdist : d' * (m - k') + d' * k' = d' * m := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : k' ≤ m)]
                    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m d']; omega
              _ = m * ((d' + 1) * (k' + 1) * binCoeff (m + 1) (k' + 1)) := by ac_rfl

private theorem sum_falling_sq_fixedWeight_s26 (m k d : Nat) (hm : 2 ≤ m) (hd : d ≤ m) :
    m * (m - 1) * ((fixedWeightWords m k).map (fun u => ones (u.take d) * (ones (u.take d) - 1))).sum =
      d * (d - 1) * k * (k - 1) * binCoeff m k := by
  induction m generalizing k d with
  | zero => omega
  | succ m ih =>
    cases d with
    | zero =>
      have : (fixedWeightWords (m + 1) k).map (fun u => ones (u.take 0) * (ones (u.take 0) - 1)) = (fixedWeightWords (m + 1) k).map (fun _ => 0) :=
        List.map_congr_left (fun _ _ => rfl)
      rw [this, list_sum_map_const_s26]; simp
    | succ d' =>
      cases d' with
      | zero =>
        have : (fixedWeightWords (m + 1) k).map (fun u => ones (u.take 1) * (ones (u.take 1) - 1)) = (fixedWeightWords (m + 1) k).map (fun _ => 0) := by
          apply List.map_congr_left; intro u _
          have hle : ones (u.take 1) ≤ 1 := by have := ones_le_length (u.take 1); simp at this; omega
          cases h1 : ones (u.take 1) with | zero => simp | succ x => rw [show x = 0 by omega]
        rw [this, list_sum_map_const_s26]; simp
      | succ d'' =>
        by_cases hk1 : k ≤ 1
        · have : (fixedWeightWords (m + 1) k).map (fun u => ones (u.take (d'' + 2)) * (ones (u.take (d'' + 2)) - 1)) = (fixedWeightWords (m + 1) k).map (fun _ => 0) := by
            apply List.map_congr_left; intro u hu
            have hu_ones : ones u = k := ((fixedWeightWords_mem_iff_s26 _ _ _).mp hu).2
            have hle : ones (u.take (d'' + 2)) ≤ 1 := by have := ones_take_add_drop_s26 u (d'' + 2); omega
            cases h1 : ones (u.take (d'' + 2)) with | zero => simp | succ x => rw [show x = 0 by omega]
          rw [this, list_sum_map_const_s26]; cases k with | zero => simp | succ k0 => rw [show k0 = 0 by omega]; simp
        · by_cases hkgt : k > m + 1
          · have hnil : fixedWeightWords (m + 1) k = [] := by rw [← List.length_eq_zero, fixedWeightWords_length, binCoeff_of_lt_s26 _ _ hkgt]
            rw [hnil, binCoeff_of_lt_s26 _ _ hkgt]; simp
          · by_cases hm1 : m = 1
            · subst hm1; have hd0 : d'' = 0 := (by omega); have hk2 : k = 2 := (by omega); subst hd0; subst hk2; decide
            · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
              rw [fixedWeightWords_succ_eq_s26, List.map_append, nat_sum_append_s26, List.map_map, List.map_map]
              have hT : ((fixedWeightWords m k').map ((fun u => ones (u.take (d'' + 2)) * (ones (u.take (d'' + 2)) - 1)) ∘ (true :: ·))).sum =
                  ((fixedWeightWords m k').map (fun u => ones (u.take (d'' + 1)) * (ones (u.take (d'' + 1)) - 1))).sum +
                  2 * ((fixedWeightWords m k').map (fun u => ones (u.take (d'' + 1)))).sum := by
                have hmap : (fixedWeightWords m k').map ((fun u => ones (u.take (d'' + 2)) * (ones (u.take (d'' + 2)) - 1)) ∘ (true :: ·)) =
                    (fixedWeightWords m k').map (fun u => ones (u.take (d'' + 1)) * (ones (u.take (d'' + 1)) - 1) + 2 * ones (u.take (d'' + 1))) := by
                  apply List.map_congr_left; intro u _; simp only [Function.comp_def, List.take_succ_cons, ones]
                  generalize ones (u.take (d'' + 1)) = x; cases x with
                  | zero => simp
                  | succ y => rw [show y + 1 + 1 - 1 = y + 1 by omega, show y + 1 - 1 = y by omega, Nat.add_mul, Nat.mul_add]; omega
                rw [hmap, list_sum_map_add_s26, ← list_sum_map_mul_left_s26]
              have hih1 := ih (k' + 1) (d'' + 1) (by omega) (by omega); have hih2 := ih k' (d'' + 1) (by omega) (by omega)
              have hs2 := sum_ones_take_fixedWeight_s26 m k' (d'' + 1) (by omega)
              have hcm := binCoeff_mul_succ_s26 m k'; have hcc := binCoeff_compl_mul_s26 m (k' + 1) (by omega)
              apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m - 1)
              have hsub_d' : d'' + 1 - 1 = d'' := (by omega); have hsub_k : k' + 1 - 1 = k' := (by omega)
              rw [show m + 1 - 1 = m by omega, show d'' + 2 - 1 = d'' + 1 by omega, hsub_k]
              rw [hsub_d', hsub_k] at hih1; rw [hsub_d'] at hih2
              let F1 := ((fixedWeightWords m (k' + 1)).map (fun u => ones (u.take (d'' + 1)) * (ones (u.take (d'' + 1)) - 1))).sum
              let F2 := ((fixedWeightWords m k').map (fun u => ones (u.take (d'' + 1)) * (ones (u.take (d'' + 1)) - 1))).sum
              let S2 := ((fixedWeightWords m k').map (fun u => ones (u.take (d'' + 1)))).sum
              change (m - 1) * ((m + 1) * m * (F1 + _)) = _; rw [hT]
              calc (m - 1) * ((m + 1) * m * (F1 + (F2 + 2 * S2)))
                  = (m + 1) * (m * (m - 1) * F1 + m * (m - 1) * F2 + 2 * (m - 1) * (m * S2)) := by
                    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]; ac_rfl
                _ = (m + 1) * ((d'' + 1) * d'' * (k' + 1) * k' * binCoeff m (k' + 1) + (d'' + 1) * d'' * k' * (k' - 1) * binCoeff m k' +
                      2 * (m - 1) * ((d'' + 1) * k' * binCoeff m k')) := by rw [hih1, hih2, hs2]
                _ = (d'' + 1) * d'' * k' * (k' + 1) * ((m + 1) * binCoeff m (k' + 1)) +
                      ((d'' + 1) * k' * (d'' * (k' - 1) + 2 * (m - 1))) * ((m + 1) * binCoeff m k') := by
                    rw [Nat.mul_add (m + 1), Nat.mul_add (m + 1), Nat.mul_add ((d'' + 1) * k'), Nat.add_mul ((d'' + 1) * k' * (d'' * (k' - 1)))]
                    have s1 : (m + 1) * ((d'' + 1) * d'' * (k' + 1) * k' * binCoeff m (k' + 1)) = (d'' + 1) * d'' * k' * (k' + 1) * ((m + 1) * binCoeff m (k' + 1)) := by ac_rfl
                    have s2 : (m + 1) * ((d'' + 1) * d'' * k' * (k' - 1) * binCoeff m k') = (d'' + 1) * k' * (d'' * (k' - 1)) * ((m + 1) * binCoeff m k') := by ac_rfl
                    have s3 : (m + 1) * (2 * (m - 1) * ((d'' + 1) * k' * binCoeff m k')) = (d'' + 1) * k' * (2 * (m - 1)) * ((m + 1) * binCoeff m k') := by ac_rfl
                    rw [s1, s2, s3]; omega
                _ = (d'' + 1) * d'' * k' * (k' + 1) * ((m + 1 - (k' + 1)) * binCoeff (m + 1) (k' + 1)) +
                      ((d'' + 1) * k' * (d'' * (k' - 1) + 2 * (m - 1))) * ((k' + 1) * binCoeff (m + 1) (k' + 1)) := by rw [← hcc, ← hcm]
                _ = (d'' * (m - k') + d'' * (k' - 1) + 2 * (m - 1)) * ((d'' + 1) * (k' + 1) * k' * binCoeff (m + 1) (k' + 1)) := by
                    rw [show m + 1 - (k' + 1) = m - k' by omega, Nat.mul_add ((d'' + 1) * k'), Nat.add_mul ((d'' + 1) * k' * (d'' * (k' - 1))),
                      Nat.add_mul (d'' * (m - k') + d'' * (k' - 1)), Nat.add_mul (d'' * (m - k'))]
                    have t1 : (d'' + 1) * d'' * k' * (k' + 1) * ((m - k') * binCoeff (m + 1) (k' + 1)) = d'' * (m - k') * ((d'' + 1) * (k' + 1) * k' * binCoeff (m + 1) (k' + 1)) := by ac_rfl
                    have t2 : (d'' + 1) * k' * (d'' * (k' - 1)) * ((k' + 1) * binCoeff (m + 1) (k' + 1)) = d'' * (k' - 1) * ((d'' + 1) * (k' + 1) * k' * binCoeff (m + 1) (k' + 1)) := by ac_rfl
                    have t3 : (d'' + 1) * k' * (2 * (m - 1)) * ((k' + 1) * binCoeff (m + 1) (k' + 1)) = 2 * (m - 1) * ((d'' + 1) * (k' + 1) * k' * binCoeff (m + 1) (k' + 1)) := by ac_rfl
                    rw [t1, t2, t3]; omega
                _ = ((m - 1) * (d'' + 2)) * ((d'' + 1) * (k' + 1) * k' * binCoeff (m + 1) (k' + 1)) := by
                    congr 1; have hdist : d'' * (m - k') + d'' * (k' - 1) = d'' * (m - 1) := by rw [← Nat.mul_add, show (m - k') + (k' - 1) = m - 1 by omega]
                    rw [hdist, Nat.mul_add, Nat.mul_comm d'' (m - 1)]; omega
                _ = (m - 1) * ((d'' + 2) * (d'' + 1) * (k' + 1) * k' * binCoeff (m + 1) (k' + 1)) := by ac_rfl

private theorem int_mul_pred_s26 (n : Nat) : (n : Int) * ((n - 1 : Nat) : Int) = (n : Int) * (n : Int) - (n : Int) := by
  cases n with
  | zero => simp
  | succ a =>
    rw [show a + 1 - 1 = a by omega]
    have hI : ((a + 1 : Nat) : Int) * (a : Int) + ((a + 1 : Nat) : Int) = ((a + 1 : Nat) : Int) * ((a + 1 : Nat) : Int) := by
      exact_mod_cast (show (a + 1) * a + (a + 1) = (a + 1) * (a + 1) by rw [Nat.mul_add, Nat.mul_one])
    omega

private theorem sum_Y_sq_fixedWeight_s26 (M s h : Nat) (hM : 2 ≤ M) (hs : s ≤ M) (hh : h ≤ M) :
    ((M - 1 : Nat) : Int) * ((fixedWeightWords M s).map (fun u =>
        let y : Int := (M : Int) * (ones (u.take h) : Int) - (s : Int) * (h : Int); y * y)).sum =
      (s : Int) * ((M - s : Nat) : Int) * (h : Int) * ((M - h : Nat) : Int) * (binCoeff M s : Int) := by
  let L := fixedWeightWords M s; let S1 : Nat := (L.map (fun u => ones (u.take h))).sum
  let F2 : Nat := (L.map (fun u => ones (u.take h) * (ones (u.take h) - 1))).sum; let C : Nat := binCoeff M s
  have hLlen : L.length = C := fixedWeightWords_length M s
  have hS1 : (M : Int) * (S1 : Int) = (h : Int) * (s : Int) * (C : Int) := by exact_mod_cast sum_ones_take_fixedWeight_s26 M s h hh
  have hF2 : (M : Int) * ((M - 1 : Nat) : Int) * (F2 : Int) = (h : Int) * ((h - 1 : Nat) : Int) * (s : Int) * ((s - 1 : Nat) : Int) * (C : Int) := by
    exact_mod_cast sum_falling_sq_fixedWeight_s26 M s h hM hh
  have hexpand : (L.map (fun u => let y : Int := (M : Int) * (ones (u.take h) : Int) - (s : Int) * (h : Int); y * y)).sum =
      (M : Int) * (M : Int) * ((F2 : Int) + (S1 : Int)) - 2 * (M : Int) * (s : Int) * (h : Int) * (S1 : Int) + (s : Int) * (s : Int) * (h : Int) * (h : Int) * (C : Int) := by
    have hmap : L.map (fun u => let y : Int := (M : Int) * (ones (u.take h) : Int) - (s : Int) * (h : Int); y * y) =
      L.map (fun u => (M : Int) * (M : Int) * (((ones (u.take h) * (ones (u.take h) - 1) : Nat) : Int) + (ones (u.take h) : Int)) +
        ((-(2 * (M : Int) * (s : Int) * (h : Int))) * (ones (u.take h) : Int) + (s : Int) * (s : Int) * (h : Int) * (h : Int))) := by
      apply List.map_congr_left; intro u _
      have hx2 : ((ones (u.take h) * (ones (u.take h) - 1) : Nat) : Int) + (ones (u.take h) : Int) = (ones (u.take h) : Int) * (ones (u.take h) : Int) := by
        have := int_mul_pred_s26 (ones (u.take h)); push_cast; omega
      dsimp only; rw [hx2]; generalize (ones (u.take h) : Int) = x; generalize (M : Int) = mI; generalize (s : Int) = sI; generalize (h : Int) = hI
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.neg_mul]
      have a1 : mI * x * (mI * x) = mI * mI * (x * x) := by ac_rfl
      have a2 : mI * x * (sI * hI) = mI * sI * hI * x := by ac_rfl
      have a3 : sI * hI * (mI * x) = mI * sI * hI * x := by ac_rfl
      have a4 : sI * hI * (sI * hI) = sI * sI * hI * hI := by ac_rfl
      have a5 : 2 * mI * sI * hI * x = mI * sI * hI * x + mI * sI * hI * x := by rw [show (2 : Int) = 1 + 1 by decide, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
      rw [a1, a2, a3, a4, a5]; omega
    rw [hmap, int_sum_map_add_s26, int_sum_map_add_s26, ← int_sum_map_mul_left_s26, int_sum_map_add_s26, ← int_sum_map_mul_left_s26,
      int_sum_map_const_s26, hLlen, ← int_sum_map_natCast_s26, ← int_sum_map_natCast_s26]
    change (M : Int) * (M : Int) * ((F2 : Int) + (S1 : Int)) + ((-(2 * (M : Int) * (s : Int) * (h : Int))) * (S1 : Int) + (C : Int) * ((s : Int) * (s : Int) * (h : Int) * (h : Int))) = _
    rw [Int.neg_mul, Int.mul_comm (C : Int)]; omega
  rw [hexpand]
  have hM1 : ((M - 1 : Nat) : Int) = (M : Int) - 1 := by omega
  have hMs : ((M - s : Nat) : Int) = (M : Int) - (s : Int) := by omega
  have hMh : ((M - h : Nat) : Int) = (M : Int) - (h : Int) := by omega
  have h1 : ((M - 1 : Nat) : Int) * ((M : Int) * (M : Int) * (F2 : Int)) = (M : Int) * ((h : Int) * ((h - 1 : Nat) : Int) * (s : Int) * ((s - 1 : Nat) : Int) * (C : Int)) := by
    calc _ = (M : Int) * ((M : Int) * ((M - 1 : Nat) : Int) * (F2 : Int)) := by ac_rfl
      _ = _ := by rw [hF2]
  have h2 : ((M - 1 : Nat) : Int) * ((M : Int) * (M : Int) * (S1 : Int)) = ((M - 1 : Nat) : Int) * (M : Int) * ((h : Int) * (s : Int) * (C : Int)) := by
    calc _ = ((M - 1 : Nat) : Int) * (M : Int) * ((M : Int) * (S1 : Int)) := by ac_rfl
      _ = _ := by rw [hS1]
  have h3 : ((M - 1 : Nat) : Int) * (2 * (M : Int) * (s : Int) * (h : Int) * (S1 : Int)) = 2 * ((M - 1 : Nat) : Int) * (s : Int) * (h : Int) * ((h : Int) * (s : Int) * (C : Int)) := by
    calc _ = 2 * ((M - 1 : Nat) : Int) * (s : Int) * (h : Int) * ((M : Int) * (S1 : Int)) := by ac_rfl
      _ = _ := by rw [hS1]
  rw [Int.mul_add, Int.mul_sub, Int.mul_add ((M : Int) * (M : Int)), Int.mul_add, h1, h2, h3]
  have hpoly : ∀ (mI sI hI : Int), mI * ((hI * hI - hI) * (sI * sI - sI)) + (mI - 1) * mI * (hI * sI) -
      2 * (mI - 1) * sI * hI * (hI * sI) + (mI - 1) * (sI * sI * hI * hI) = sI * (mI - sI) * hI * (mI - hI) := by
    intro mI sI hI
    have e1 : mI * ((hI * hI - hI) * (sI * sI - sI)) = mI * sI * sI * hI * hI - mI * sI * hI * hI - mI * sI * sI * hI + mI * sI * hI := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a1 : mI * (hI * hI * (sI * sI)) = mI * sI * sI * hI * hI := by ac_rfl
      have a2 : mI * (hI * hI * sI) = mI * sI * hI * hI := by ac_rfl
      have a3 : mI * (hI * (sI * sI)) = mI * sI * sI * hI := by ac_rfl
      have a4 : mI * (hI * sI) = mI * sI * hI := by ac_rfl
      rw [a1, a2, a3, a4]; omega
    have e2 : (mI - 1) * mI * (hI * sI) = mI * mI * sI * hI - mI * sI * hI := by
      rw [Int.sub_mul, Int.one_mul, Int.sub_mul]; have a1 : mI * mI * (hI * sI) = mI * mI * sI * hI := by ac_rfl
      have a2 : mI * (hI * sI) = mI * sI * hI := (by ac_rfl); rw [a1, a2]
    have e3 : 2 * (mI - 1) * sI * hI * (hI * sI) = 2 * (mI * sI * sI * hI * hI) - 2 * (sI * sI * hI * hI) := by
      rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.sub_mul, Int.sub_mul]
      have a1 : 2 * mI * sI * hI * (hI * sI) = 2 * (mI * sI * sI * hI * hI) := by ac_rfl
      have a2 : 2 * sI * hI * (hI * sI) = 2 * (sI * sI * hI * hI) := (by ac_rfl); rw [a1, a2]
    have e4 : (mI - 1) * (sI * sI * hI * hI) = mI * sI * sI * hI * hI - sI * sI * hI * hI := by
      rw [Int.sub_mul, Int.one_mul]; have a1 : mI * (sI * sI * hI * hI) = mI * sI * sI * hI * hI := (by ac_rfl); rw [a1]
    have e5 : sI * (mI - sI) * hI * (mI - hI) = mI * mI * sI * hI - mI * sI * sI * hI - mI * sI * hI * hI + sI * sI * hI * hI := by
      rw [Int.mul_sub sI mI sI, Int.sub_mul, Int.mul_sub, Int.sub_mul, Int.sub_mul]
      have a1 : sI * mI * hI * mI = mI * mI * sI * hI := by ac_rfl
      have a2 : sI * sI * hI * mI = mI * sI * sI * hI := by ac_rfl
      have a3 : sI * mI * hI * hI = mI * sI * hI * hI := (by ac_rfl); rw [a1, a2, a3]; omega
    rw [e1, e2, e3, e4, e5]; omega
  have hre : (h : Int) * ((h - 1 : Nat) : Int) * (s : Int) * ((s - 1 : Nat) : Int) = ((h : Int) * (h : Int) - (h : Int)) * ((s : Int) * (s : Int) - (s : Int)) := by
    rw [← int_mul_pred_s26 h, ← int_mul_pred_s26 s]; ac_rfl
  calc _ = ((M : Int) * (((h : Int) * (h : Int) - (h : Int)) * ((s : Int) * (s : Int) - (s : Int))) + ((M : Int) - 1) * (M : Int) * ((h : Int) * (s : Int)) -
          2 * ((M : Int) - 1) * (s : Int) * (h : Int) * ((h : Int) * (s : Int)) + ((M : Int) - 1) * ((s : Int) * (s : Int) * (h : Int) * (h : Int))) * (C : Int) := by
        rw [hM1, hre]
        let P1 := (M : Int) * (((h : Int) * (h : Int) - (h : Int)) * ((s : Int) * (s : Int) - (s : Int)))
        let P2 := ((M : Int) - 1) * (M : Int) * ((h : Int) * (s : Int))
        let P3 := 2 * ((M : Int) - 1) * (s : Int) * (h : Int) * ((h : Int) * (s : Int))
        let P4 := ((M : Int) - 1) * ((s : Int) * (s : Int) * (h : Int) * (h : Int))
        have q1 : (M : Int) * ((((h : Int) * (h : Int) - (h : Int)) * ((s : Int) * (s : Int) - (s : Int))) * (C : Int)) = P1 * (C : Int) := by dsimp [P1]; ac_rfl
        have q2 : ((M : Int) - 1) * (M : Int) * ((h : Int) * (s : Int) * (C : Int)) = P2 * (C : Int) := by dsimp [P2]; ac_rfl
        have q3 : 2 * ((M : Int) - 1) * (s : Int) * (h : Int) * ((h : Int) * (s : Int) * (C : Int)) = P3 * (C : Int) := by dsimp [P3]; ac_rfl
        have q4 : ((M : Int) - 1) * ((s : Int) * (s : Int) * (h : Int) * (h : Int) * (C : Int)) = P4 * (C : Int) := by dsimp [P4]; ac_rfl
        rw [q1, q2, q3, q4]; change P1 * (C : Int) + P2 * (C : Int) - P3 * (C : Int) + P4 * (C : Int) = (P1 + P2 - P3 + P4) * (C : Int)
        rw [Int.add_mul, Int.sub_mul, Int.add_mul]
    _ = ((s : Int) * ((M : Int) - (s : Int)) * (h : Int) * ((M : Int) - (h : Int))) * (C : Int) := by rw [hpoly]
    _ = (s : Int) * ((M - s : Nat) : Int) * (h : Int) * ((M - h : Nat) : Int) * (C : Int) := by rw [hMs, hMh]

private theorem martingale_fiber_sq_ge_s26 (M s h t : Nat) (v : List Bool)
    (ht : t ≤ h) (hh : h < M) (hvlen : v.length = t) (hva : ones v ≤ s) :
    let m := M - t; let k := s - ones v; let yt : Int := (M : Int) * (ones v : Int) - (s : Int) * (t : Int)
    ((m : Int) * (m : Int)) * ((fixedWeightWords m k).map (fun w =>
        let yh : Int := (M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int); yh * yh)).sum ≥
    (((M - h : Nat) : Int) * ((M - h : Nat) : Int)) * (yt * yt) * (binCoeff m k : Int) := by
  intro m k yt; let d := h - t; have hdm : d ≤ m := by omega
  have htake : ∀ w : List Bool, ones ((v ++ w).take h) = ones v + ones (w.take d) := fun w => by
    rw [take_append_of_ge_s26 v w (by omega : v.length ≤ h), hvlen, ones_append]
  have hident : ∀ w : List Bool, let yh : Int := (M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int)
      let z : Int := (M : Int) * ((m : Int) * (ones (w.take d) : Int) - (d : Int) * (k : Int))
      (m : Int) * yh = ((M - h : Nat) : Int) * yt + z := by
    intro w; dsimp only; rw [htake w]
    have hmI : (m : Int) = (M : Int) - (t : Int) := by omega
    have hMhI : ((M - h : Nat) : Int) = (M : Int) - (h : Int) := by omega
    have hdI : (d : Int) = (h : Int) - (t : Int) := by omega
    have hkI : (k : Int) = (s : Int) - (ones v : Int) := by omega
    dsimp only [yt]; push_cast; rw [hmI, hMhI, hdI, hkI]
    generalize (M : Int) = MI; generalize (s : Int) = sI; generalize (h : Int) = hI
    generalize (t : Int) = tI; generalize (ones v : Int) = aI; generalize (ones (w.take d) : Int) = xI
    have eL : (MI - tI) * (MI * (aI + xI) - sI * hI) = MI * MI * aI + MI * MI * xI - MI * tI * aI - MI * tI * xI - MI * sI * hI + sI * hI * tI := by
      rw [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
      have a1 : MI * (MI * aI) = MI * MI * aI := by ac_rfl
      have a2 : MI * (MI * xI) = MI * MI * xI := by ac_rfl
      have a3 : tI * (MI * aI) = MI * tI * aI := by ac_rfl
      have a4 : tI * (MI * xI) = MI * tI * xI := by ac_rfl
      have a5 : MI * (sI * hI) = MI * sI * hI := by ac_rfl
      have a6 : tI * (sI * hI) = sI * hI * tI := (by ac_rfl); rw [a1, a2, a3, a4, a5, a6]; omega
    have eR1 : (MI - hI) * (MI * aI - sI * tI) = MI * MI * aI - MI * hI * aI - MI * sI * tI + sI * hI * tI := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : MI * (MI * aI) = MI * MI * aI := by ac_rfl
      have a2 : hI * (MI * aI) = MI * hI * aI := by ac_rfl
      have a3 : MI * (sI * tI) = MI * sI * tI := by ac_rfl
      have a4 : hI * (sI * tI) = sI * hI * tI := (by ac_rfl); rw [a1, a2, a3, a4]; omega
    have eR2 : MI * ((MI - tI) * xI - (hI - tI) * (sI - aI)) = MI * MI * xI - MI * tI * xI - MI * sI * hI + MI * hI * aI + MI * sI * tI - MI * tI * aI := by
      rw [Int.sub_mul MI tI xI, Int.sub_mul hI tI, Int.mul_sub hI sI aI, Int.mul_sub tI sI aI, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a1 : MI * (MI * xI) = MI * MI * xI := by ac_rfl
      have a2 : MI * (tI * xI) = MI * tI * xI := by ac_rfl
      have a3 : MI * (hI * sI) = MI * sI * hI := by ac_rfl
      have a4 : MI * (hI * aI) = MI * hI * aI := by ac_rfl
      have a5 : MI * (tI * sI) = MI * sI * tI := by ac_rfl
      have a6 : MI * (tI * aI) = MI * tI * aI := (by ac_rfl); rw [a1, a2, a3, a4, a5, a6]; omega
    rw [eL, eR1, eR2]; omega
  have hsum_z : ((fixedWeightWords m k).map (fun w => (M : Int) * ((m : Int) * (ones (w.take d) : Int) - (d : Int) * (k : Int)))).sum = 0 := by
    rw [← int_sum_map_mul_left_s26]
    have hcongr : (fixedWeightWords m k).map (fun w => (m : Int) * (ones (w.take d) : Int) - (d : Int) * (k : Int)) =
        (fixedWeightWords m k).map (fun w => (m : Int) * (ones (w.take d) : Int) + (-(d : Int) * (k : Int))) :=
      List.map_congr_left (fun _ _ => by rw [Int.neg_mul]; omega)
    rw [hcongr, int_sum_map_add_s26, ← int_sum_map_mul_left_s26, ← int_sum_map_natCast_s26, int_sum_map_const_s26, fixedWeightWords_length]
    have hsI : (m : Int) * (((fixedWeightWords m k).map (fun u => ones (u.take d))).sum : Int) = (d : Int) * (k : Int) * (binCoeff m k : Int) := by
      exact_mod_cast sum_ones_take_fixedWeight_s26 m k d hdm
    rw [hsI, Int.neg_mul, Int.mul_neg, Int.mul_comm (binCoeff m k : Int)]; omega
  let A : Int := ((M - h : Nat) : Int) * yt
  have hge_pt : ∀ w ∈ fixedWeightWords m k, let yh : Int := (M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int)
      let z : Int := (M : Int) * ((m : Int) * (ones (w.take d) : Int) - (d : Int) * (k : Int))
      A * A + (2 * A) * z ≤ (m : Int) * (m : Int) * (yh * yh) := by
    intro w _; dsimp only
    have hsq : (m : Int) * (m : Int) * (((M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int)) * ((M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int))) =
        ((m : Int) * ((M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int))) * ((m : Int) * ((M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int))) := by ac_rfl
    rw [hsq, hident w]; generalize (M : Int) * ((m : Int) * (ones (w.take d) : Int) - (d : Int) * (k : Int)) = z
    have hz2 := int_sq_nonneg_s26 z
    have hexp : (A + z) * (A + z) = A * A + (2 * A) * z + z * z := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm z A, show (2 : Int) = 1 + 1 by decide, Int.add_mul, Int.one_mul, Int.add_mul]; omega
    change A * A + 2 * A * z ≤ (A + z) * (A + z); omega
  have hsum_le := int_sum_map_le_s26 (fixedWeightWords m k)
    (fun w => A * A + (2 * A) * ((M : Int) * ((m : Int) * (ones (w.take d) : Int) - (d : Int) * (k : Int))))
    (fun w => (m : Int) * (m : Int) * (((M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int)) * ((M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int)))) hge_pt
  rw [int_sum_map_add_s26, int_sum_map_const_s26, fixedWeightWords_length, ← int_sum_map_mul_left_s26, hsum_z, Int.mul_zero, Int.add_zero, ← int_sum_map_mul_left_s26] at hsum_le
  have hAA : (binCoeff m k : Int) * (A * A) = (((M - h : Nat) : Int) * ((M - h : Nat) : Int)) * (yt * yt) * (binCoeff m k : Int) := by dsimp only [A]; ac_rfl
  rwa [hAA] at hsum_le

private def exitAtBool_s26 (M s c t : Nat) (u : List Bool) : Bool :=
  decide (s * t + c * (M - t) ≤ M * ones (u.take t) ∨ M * ones (u.take t) + c * (M - t) ≤ s * t)

private theorem exitAtBool_sq_ge_s26 (M s c t : Nat) (u : List Bool) (hex : exitAtBool_s26 M s c t u = true) :
    let yt : Int := (M : Int) * (ones (u.take t) : Int) - (s : Int) * (t : Int)
    ((c : Int) * (c : Int)) * (((M - t : Nat) : Int) * ((M - t : Nat) : Int)) ≤ yt * yt := by
  intro yt; simp only [exitAtBool_s26, decide_eq_true_eq] at hex
  let thr : Int := (c : Int) * ((M - t : Nat) : Int)
  have hthr_nn : 0 ≤ thr := Int.mul_nonneg (Int.ofNat_nonneg c) (Int.ofNat_nonneg (M - t))
  have hre : ((c : Int) * (c : Int)) * (((M - t : Nat) : Int) * ((M - t : Nat) : Int)) = thr * thr := by dsimp only [thr]; ac_rfl
  rw [hre]; rcases hex with hpos | hneg
  · have hp : thr ≤ yt := by dsimp [thr, yt]; omega
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hp hthr_nn) (Int.mul_le_mul_of_nonneg_right hp (by omega))
  · have hn : thr ≤ -yt := by dsimp [thr, yt]; omega
    have h2 := Int.mul_le_mul_of_nonneg_right hn (by omega : 0 ≤ -yt); rw [Int.neg_mul_neg] at h2
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hn hthr_nn) h2

private def isFirstExitPrefix_s26 (M s c t : Nat) (v : List Bool) : Bool :=
  exitAtBool_s26 M s c t v && (List.range t).all (fun t' => !exitAtBool_s26 M s c t' v)
private def hasHalfExit_s26 (M s c h : Nat) (u : List Bool) : Bool := (List.range (h + 1)).any (fun t => exitAtBool_s26 M s c t u)
private theorem exitAtBool_take_eq_s26 (M s c t' t : Nat) (u : List Bool) (hle : t' ≤ t) : exitAtBool_s26 M s c t' (u.take t) = exitAtBool_s26 M s c t' u := by
  simp only [exitAtBool_s26, List.take_take, Nat.min_eq_left hle]
private theorem exitAtBool_append_eq_s26 (M s c t' : Nat) (v w : List Bool) (hle : t' ≤ v.length) : exitAtBool_s26 M s c t' (v ++ w) = exitAtBool_s26 M s c t' v := by
  simp only [exitAtBool_s26, take_append_of_le_s26 v w hle]

private theorem exists_min_exit_s26 (M s c h : Nat) (u : List Bool) (hex : hasHalfExit_s26 M s c h u = true) :
    ∃ t ≤ h, exitAtBool_s26 M s c t u = true ∧ ∀ t' < t, exitAtBool_s26 M s c t' u = false := by
  have hex' : ∃ t ≤ h, exitAtBool_s26 M s c t u = true := by
    simp only [hasHalfExit_s26, List.any_eq_true, List.mem_range] at hex; rcases hex with ⟨t, ht, hok⟩; exact ⟨t, by omega, hok⟩
  suffices ∀ n, (∃ t ≤ n, exitAtBool_s26 M s c t u = true) → ∃ t ≤ n, exitAtBool_s26 M s c t u = true ∧ ∀ t' < t, exitAtBool_s26 M s c t' u = false from this h hex'
  intro n; induction n with
  | zero => rintro ⟨t, ht, hok⟩; have ht0 : t = 0 := (by omega); subst ht0; exact ⟨0, Nat.le_refl 0, hok, fun _ ht' => by omega⟩
  | succ n ih =>
    intro hex_n; by_cases hprev : ∃ t ≤ n, exitAtBool_s26 M s c t u = true
    · rcases ih hprev with ⟨t, ht, hok, hmin⟩; exact ⟨t, by omega, hok, hmin⟩
    · rcases hex_n with ⟨t, ht, hok⟩
      have hteq : t = n + 1 := Classical.byContradiction (fun hne => hprev ⟨t, by omega, hok⟩); subst hteq
      refine ⟨n + 1, Nat.le_refl _, hok, fun t' ht' => ?_⟩
      cases hval : exitAtBool_s26 M s c t' u with | false => rfl | true => exact absurd ⟨t', by omega, hval⟩ hprev

private theorem kolmogorov_half_bad_le_s26 (M s : Nat) (hM : 2 ≤ M) (hs : s ≤ M) :
    let h := M / 2; let c := natSqrt M + 2
    4 * ((fixedWeightWords M s).filter (hasHalfExit_s26 M s c h)).length ≤ binCoeff M s := by
  intro h c; have hh_lt : h < M := (by dsimp [h]; omega)
  have hh_le_Mh : h ≤ M - h := (by dsimp [h]; omega); have hMh_pos : 0 < M - h := (by omega)
  let fiberOf : Nat × List Bool → List (List Bool) := fun p => (fixedWeightWords (M - p.1) (s - ones p.2)).map (p.2 ++ ·)
  let exitPairs : List (Nat × List Bool) := (List.range (h + 1)).flatMap fun t =>
    ((allBoolLists t).filter (fun v => decide (ones v ≤ s) && isFirstExitPrefix_s26 M s c t v)).map (fun v => (t, v))
  have hexitPairs_nd : exitPairs.Nodup := nodup_flatMap_s26 _ _ (List.nodup_range _)
    (fun t _ => nodup_map_inj_s26 (fun v => (t, v)) _ ((allBoolLists_nodup_s26 t).filter _) (fun _ _ _ _ h => (Prod.mk.inj h).2))
    (fun _ _ _ _ hne _ hx1 hx2 => by rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp hx2 with ⟨_, _, h⟩; exact hne (Prod.mk.inj h).1.symm)
  have hpair_props : ∀ p ∈ exitPairs, p.1 ≤ h ∧ p.2.length = p.1 ∧ ones p.2 ≤ s ∧ exitAtBool_s26 M s c p.1 p.2 = true ∧ ∀ t' < p.1, exitAtBool_s26 M s c t' p.2 = false := by
    intro p hp; rcases List.mem_flatMap.mp hp with ⟨t, ht_mem, hp_t⟩; rcases List.mem_map.mp hp_t with ⟨v, hv_f, rfl⟩
    have ht : t ≤ h := by have := List.mem_range.mp ht_mem; omega
    simp only [List.mem_filter, allBoolLists_mem_iff_s26, Bool.and_eq_true, decide_eq_true_eq, isFirstExitPrefix_s26, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hv_f
    exact ⟨ht, hv_f.1, hv_f.2.1, hv_f.2.2.1, fun t' ht' => hv_f.2.2.2 t' ht'⟩
  let badUnion := exitPairs.flatMap fiberOf
  have hbadUnion_nd : badUnion.Nodup := nodup_flatMap_s26 exitPairs fiberOf hexitPairs_nd
    (fun p _ => nodup_map_inj_s26 (p.2 ++ ·) _ (fixedWeightWords_nodup_s26 _ _) (fun _ _ _ _ h => List.append_cancel_left h))
    (fun p1 hp1 p2 hp2 hne _ hu1 hu2 => by
      obtain ⟨_, hv1, _, hex1, hmin1⟩ := hpair_props p1 hp1; obtain ⟨_, hv2, _, hex2, hmin2⟩ := hpair_props p2 hp2
      rcases List.mem_map.mp hu1 with ⟨w1, _, rfl⟩; rcases List.mem_map.mp hu2 with ⟨w2, _, hEq⟩
      have ht_eq : p1.1 = p2.1 := by
        by_cases hlt : p1.1 < p2.1
        · have h1 := exitAtBool_append_eq_s26 M s c p1.1 p1.2 w1 (by omega); rw [← hEq] at h1
          have h12 := h1.symm.trans (exitAtBool_append_eq_s26 M s c p1.1 p2.2 w2 (by omega)); rw [hex1, hmin2 p1.1 hlt] at h12; exact Bool.noConfusion h12
        · by_cases hgt : p2.1 < p1.1
          · have h1 := exitAtBool_append_eq_s26 M s c p2.1 p1.2 w1 (by omega); rw [← hEq] at h1
            have h12 := h1.symm.trans (exitAtBool_append_eq_s26 M s c p2.1 p2.2 w2 (by omega)); rw [hmin1 p2.1 hgt, hex2] at h12; exact Bool.noConfusion h12
          · omega
      have htake := congrArg (List.take p1.1) hEq
      rw [take_append_of_le_s26 p2.2 w2 (by omega), take_append_of_le_s26 p1.2 w1 (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htake
      exact hne (Prod.ext ht_eq htake.symm))
  have hbadUnion_sub : ∀ u ∈ badUnion, u ∈ fixedWeightWords M s := by
    intro u hu; rcases List.mem_flatMap.mp hu with ⟨p, hp, hu_p⟩; obtain ⟨ht, hv_len, hva, _, _⟩ := hpair_props p hp
    rcases List.mem_map.mp hu_p with ⟨w, hw, rfl⟩; obtain ⟨hw_len, hw_ones⟩ := (fixedWeightWords_mem_iff_s26 _ _ _).mp hw
    exact (fixedWeightWords_mem_iff_s26 M s _).mpr ⟨by simp [hv_len, hw_len]; omega, by simp [ones_append, hw_ones]; omega⟩
  let halfBad := (fixedWeightWords M s).filter (hasHalfExit_s26 M s c h)
  have hcard_le : halfBad.length ≤ badUnion.length := nodup_length_le_of_subset_s26 halfBad badUnion ((fixedWeightWords_nodup_s26 M s).filter _) (fun u hu => by
    simp only [halfBad, List.mem_filter, fixedWeightWords_mem_iff_s26] at hu; obtain ⟨⟨hu_len, hu_ones⟩, hex⟩ := hu
    obtain ⟨t, ht, hok, hmin⟩ := exists_min_exit_s26 M s c h u hex; let v := u.take t; let w := u.drop t
    have hv_len : v.length = t := by simp [v, hu_len]; omega
    have hva : ones v ≤ s := by dsimp [v]; have := ones_take_add_drop_s26 u t; omega
    have hp_mem : (t, v) ∈ exitPairs := List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨v, by
      simp only [List.mem_filter, allBoolLists_mem_iff_s26, Bool.and_eq_true, decide_eq_true_eq, isFirstExitPrefix_s26, List.all_eq_true, List.mem_range, Bool.not_eq_true']
      exact ⟨hv_len, hva, by rwa [exitAtBool_take_eq_s26 M s c t t u (Nat.le_refl t)], fun t' ht' => by rw [exitAtBool_take_eq_s26 M s c t' t u (by omega)]; exact hmin t' ht'⟩, rfl⟩⟩
    exact List.mem_flatMap.mpr ⟨(t, v), hp_mem, List.mem_map.mpr ⟨w, (fixedWeightWords_mem_iff_s26 _ _ _).mpr ⟨by simp [w, hu_len], by have := ones_take_add_drop_s26 u t; dsimp [v, w]; omega⟩, List.take_append_drop t u⟩⟩)
  let sqY : List Bool → Int := fun u => let yh : Int := (M : Int) * (ones (u.take h) : Int) - (s : Int) * (h : Int); yh * yh
  have hfiber_lb : ∀ p ∈ exitPairs, (((M - h : Nat) : Int) * ((M - h : Nat) : Int)) * ((c : Int) * (c : Int)) * ((fiberOf p).length : Int) ≤ ((fiberOf p).map sqY).sum := by
    intro p hp; obtain ⟨ht, hv_len, hva, hex, _⟩ := hpair_props p hp
    have hfib := martingale_fiber_sq_ge_s26 M s h p.1 p.2 ht hh_lt hv_len hva
    have hex_sq := exitAtBool_sq_ge_s26 M s c p.1 p.2 hex; rw [List.take_of_length_le (by omega : p.2.length ≤ p.1)] at hex_sq
    let mI : Int := ((M - p.1 : Nat) : Int); have hmI2_pos : 0 < mI * mI := Int.mul_pos (by dsimp [mI]; omega) (by dsimp [mI]; omega)
    rw [show (fiberOf p).length = binCoeff (M - p.1) (s - ones p.2) by simp [fiberOf, fixedWeightWords_length]]
    have hmap_fib : ((fiberOf p).map sqY).sum = ((fixedWeightWords (M - p.1) (s - ones p.2)).map (fun w => let yh : Int := (M : Int) * (ones ((p.2 ++ w).take h) : Int) - (s : Int) * (h : Int); yh * yh)).sum := by
      simp [fiberOf, List.map_map, sqY, Function.comp_def]
    rw [hmap_fib]
    have hstep1 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hex_sq (int_sq_nonneg_s26 ((M - h : Nat) : Int))) (Int.ofNat_nonneg (binCoeff (M - p.1) (s - ones p.2)))
    have hre : (mI * mI) * ((((M - h : Nat) : Int) * ((M - h : Nat) : Int)) * ((c : Int) * (c : Int)) * (binCoeff (M - p.1) (s - ones p.2) : Int)) =
        (((M - h : Nat) : Int) * ((M - h : Nat) : Int)) * (((c : Int) * (c : Int)) * (mI * mI)) * (binCoeff (M - p.1) (s - ones p.2) : Int) := by ac_rfl
    exact Int.le_of_mul_le_mul_left (by rw [hre]; exact Int.le_trans hstep1 hfib) hmI2_pos
  have hsum_bad : (((M - h : Nat) : Int) * ((M - h : Nat) : Int)) * ((c : Int) * (c : Int)) * (badUnion.length : Int) ≤ ((fixedWeightWords M s).map sqY).sum := by
    have h1 := int_sum_map_le_s26 exitPairs _ _ hfiber_lb
    rw [← int_sum_map_mul_left_s26, ← int_sum_map_natCast_s26, ← length_flatMap_s26, ← int_sum_flatMap_s26] at h1
    exact Int.le_trans h1 (int_sum_sublist_le_s26 badUnion (fixedWeightWords M s) sqY hbadUnion_nd hbadUnion_sub (fun _ _ => int_sq_nonneg_s26 _))
  have hmul_var : ((M - 1 : Nat) : Int) * ((((M - h : Nat) : Int) * ((M - h : Nat) : Int)) * ((c : Int) * (c : Int)) * (halfBad.length : Int)) ≤
      (s : Int) * ((M - s : Nat) : Int) * (h : Int) * ((M - h : Nat) : Int) * (binCoeff M s : Int) := by
    have hle1 := Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hcard_le) (Int.mul_nonneg (int_sq_nonneg_s26 _) (int_sq_nonneg_s26 _))) hsum_bad
    have hle2 := Int.mul_le_mul_of_nonneg_left hle1 (Int.ofNat_nonneg (M - 1))
    rwa [sum_Y_sq_fixedWeight_s26 M s h hM hs (by omega)] at hle2
  have hnat : (M - 1) * (M - h) * (M - h) * (c * c) * halfBad.length ≤ s * (M - s) * h * (M - h) * binCoeff M s := by
    have hre_l : ((M - 1 : Nat) : Int) * ((((M - h : Nat) : Int) * ((M - h : Nat) : Int)) * ((c : Int) * (c : Int)) * (halfBad.length : Int)) = (((M - 1) * (M - h) * (M - h) * (c * c) * halfBad.length : Nat) : Int) := by push_cast; ac_rfl
    have hre_r : (s : Int) * ((M - s : Nat) : Int) * (h : Int) * ((M - h : Nat) : Int) * (binCoeff M s : Int) = ((s * (M - s) * h * (M - h) * binCoeff M s : Nat) : Int) := by push_cast; ac_rfl
    rw [hre_l, hre_r] at hmul_var; exact Int.ofNat_le.mp hmul_var
  have hstep_cancel : (M - 1) * (M - h) * (c * c) * halfBad.length ≤ s * (M - s) * h * binCoeff M s :=
    Nat.le_of_mul_le_mul_left (by
      have hl : (M - h) * ((M - 1) * (M - h) * (c * c) * halfBad.length) = (M - 1) * (M - h) * (M - h) * (c * c) * halfBad.length := by ac_rfl
      have hr : (M - h) * (s * (M - s) * h * binCoeff M s) = s * (M - s) * h * (M - h) * binCoeff M s := by ac_rfl
      rw [hl, hr]; exact hnat) hMh_pos
  have h4sMs : 4 * (s * (M - s)) ≤ M * M := by
    have hnn := int_sq_nonneg_s26 ((2 * s : Int) - (M : Int))
    have hsq : (2 * s : Int) * (2 * s) - 4 * (s : Int) * (M : Int) + (M : Int) * (M : Int) = ((2 * s : Int) - (M : Int)) * ((2 * s : Int) - (M : Int)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : (2 * s : Int) * (M : Int) = 2 * ((s : Int) * (M : Int)) := by ac_rfl
      have a2 : (M : Int) * (2 * s : Int) = 2 * ((s : Int) * (M : Int)) := by ac_rfl
      have a3 : 4 * (s : Int) * (M : Int) = 2 * ((s : Int) * (M : Int)) + 2 * ((s : Int) * (M : Int)) := by rw [show (4 : Int) = 2 + 2 by decide, Int.add_mul, Int.add_mul]; ac_rfl
      rw [a1, a2, a3]; omega
    rw [← hsq] at hnn
    apply Int.ofNat_le.mp; push_cast; rw [show ((M - s : Nat) : Int) = (M : Int) - (s : Int) by omega, Int.mul_sub]
    have b1 : (4 : Int) * ((s : Int) * (M : Int) - (s : Int) * (s : Int)) = 4 * (s : Int) * (M : Int) - (2 * s : Int) * (2 * s) := by
      rw [Int.mul_sub, show (4 : Int) * ((s : Int) * (s : Int)) = (2 * s : Int) * (2 * s) by rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl]; ac_rfl
    omega
  have hc2 : M * M ≤ (M - 1) * (c * c) := by
    have hsq_gt : M < (natSqrt M + 1) * (natSqrt M + 1) := by have := (natSqrt_spec M).2; rwa [Nat.pow_two] at this
    have hc_ge : M + 4 ≤ c * c := by
      dsimp [c]; have hexp : (natSqrt M + 2) * (natSqrt M + 2) = (natSqrt M + 1) * (natSqrt M + 1) + 2 * (natSqrt M + 1) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [hexp]; omega
    by_cases hM2 : M = 2
    · subst hM2; have := Nat.mul_le_mul_left 1 hc_ge; omega
    · by_cases hM3 : M = 3
      · subst hM3; have := Nat.mul_le_mul_left 2 hc_ge; omega
      · calc M * M ≤ (M - 1) * (M + 4) := by
              have h1 : M * M = (M - 1) * M + M := by calc M * M = ((M - 1) + 1) * M := by congr 1; omega
                _ = (M - 1) * M + M := by rw [Nat.add_mul, Nat.one_mul]
              rw [h1, Nat.mul_add]; omega
          _ ≤ (M - 1) * (c * c) := Nat.mul_le_mul_left (M - 1) hc_ge
  have hfinal_mul : (M * M * (M - h)) * (4 * halfBad.length) ≤ (M * M * (M - h)) * binCoeff M s := by
    calc (M * M * (M - h)) * (4 * halfBad.length) = 4 * ((M * M) * (M - h) * halfBad.length) := by ac_rfl
      _ ≤ 4 * (((M - 1) * (c * c)) * (M - h) * halfBad.length) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right halfBad.length (Nat.mul_le_mul_right (M - h) hc2))
      _ = 4 * ((M - 1) * (M - h) * (c * c) * halfBad.length) := by ac_rfl
      _ ≤ 4 * (s * (M - s) * h * binCoeff M s) := Nat.mul_le_mul_left 4 hstep_cancel
      _ = (4 * (s * (M - s))) * h * binCoeff M s := by ac_rfl
      _ ≤ (M * M) * (M - h) * binCoeff M s := Nat.mul_le_mul_right (binCoeff M s) (Nat.mul_le_mul h4sMs hh_le_Mh)
  exact Nat.le_of_mul_le_mul_left hfinal_mul (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hMh_pos)

/-- Pure-`Nat` corridor word predicate (`|M * ones(u.take t) - s * t| ≤ (natSqrt M + 2) * M` for all `t ≤ M`). -/
def IsCorridorWord (M s : Nat) (u : List Bool) : Prop :=
  u.length = M ∧ ones u = s ∧ ∀ t ≤ M, M * ones (u.take t) ≤ s * t + (natSqrt M + 2) * M ∧ s * t ≤ M * ones (u.take t) + (natSqrt M + 2) * M

/-- Computable `Bool` mirror of `IsCorridorWord`. -/
def isCorridorWordBool (M s : Nat) (u : List Bool) : Bool :=
  let thr := (natSqrt M + 2) * M
  decide (u.length = M) && decide (ones u = s) && (List.range (M + 1)).all (fun t => decide (M * ones (u.take t) ≤ s * t + thr ∧ s * t ≤ M * ones (u.take t) + thr))

theorem isCorridorWordBool_eq_true_iff (M s : Nat) (u : List Bool) : isCorridorWordBool M s u = true ↔ IsCorridorWord M s u := by
  simp only [isCorridorWordBool, IsCorridorWord, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun t ht => h3 t (by omega)⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun t ht => h3 t (by omega)⟩⟩

/-- **Part I Theorem (`corridor_words_card_ge_half`, Tier 1, `(d)` infrastructure)**:
    For every block length `M ≥ 2` and Hamming weight `0 ≤ s ≤ M`, at least half of all
    fixed-weight binary words in `D_{M, s}` stay within the `(natSqrt M + 2)` prefix corridor. -/
theorem corridor_words_card_ge_half (M s : Nat) (hM : 2 ≤ M) (hs : s ≤ M) :
    binCoeff M s ≤ 2 * ((fixedWeightWords M s).filter (isCorridorWordBool M s)).length := by
  let h := M / 2; let c := natSqrt M + 2; let D := fixedWeightWords M s
  let bad1 := D.filter (hasHalfExit_s26 M s c h); let bad2 := D.filter (fun u => hasHalfExit_s26 M s c h u.reverse)
  let good := D.filter (isCorridorWordBool M s)
  have hbad1_le : 4 * bad1.length ≤ binCoeff M s := kolmogorov_half_bad_le_s26 M s hM hs
  have hbad2_le : bad2.length ≤ bad1.length := by
    have hle := nodup_length_le_of_subset_s26 (bad2.map List.reverse) bad1
      (nodup_map_inj_s26 List.reverse bad2 ((fixedWeightWords_nodup_s26 M s).filter _) (fun _ _ _ _ hxy => List.reverse_inj.mp hxy))
      (fun u hu => by
        rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
        simp only [bad2, bad1, D, List.mem_filter, fixedWeightWords_mem_iff_s26] at hv ⊢
        exact ⟨⟨by simp [hv.1.1], by rw [ones_reverse_s26]; exact hv.1.2⟩, hv.2⟩)
    rwa [List.length_map] at hle
  have hcover : ∀ u ∈ D, u ∈ good ++ bad1 ++ bad2 := by
    intro u hu; obtain ⟨hu_len, hu_ones⟩ := (fixedWeightWords_mem_iff_s26 M s u).mp hu
    by_cases h1 : hasHalfExit_s26 M s c h u = true
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hu, h1⟩))
    · by_cases h2 : hasHalfExit_s26 M s c h u.reverse = true
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu, h2⟩)
      · apply List.mem_append_left _; apply List.mem_append_left _; apply List.mem_filter.mpr
        refine ⟨hu, (isCorridorWordBool_eq_true_iff M s u).mpr ⟨hu_len, hu_ones, fun t ht => ?_⟩⟩
        by_cases hth : t ≤ h
        · have hno : exitAtBool_s26 M s c t u = false := by
            cases hv : exitAtBool_s26 M s c t u; · rfl
            · exact absurd (by simp only [hasHalfExit_s26, List.any_eq_true, List.mem_range]; exact ⟨t, by omega, hv⟩) h1
          simp only [exitAtBool_s26, decide_eq_false_iff_not] at hno
          have hthr_le : c * (M - t) ≤ c * M := Nat.mul_le_mul_left c (by omega); dsimp only [c] at hno hthr_le; omega
        · let t' := M - t; have ht'_le : t' ≤ h := by dsimp [t', h]; omega
          have hno : exitAtBool_s26 M s c t' u.reverse = false := by
            cases hv : exitAtBool_s26 M s c t' u.reverse; · rfl
            · exact absurd (by simp only [hasHalfExit_s26, List.any_eq_true, List.mem_range]; exact ⟨t', by omega, hv⟩) h2
          simp only [exitAtBool_s26, decide_eq_false_iff_not] at hno
          have hrev := ones_take_reverse_s26 u t' (by omega); rw [hu_len, hu_ones, show M - t' = t by omega] at hrev
          have hthr_le : c * (M - t') ≤ c * M := Nat.mul_le_mul_left c (by omega)
          have hsum_eq : M * ones (u.reverse.take t') + M * ones (u.take t) = M * s := by rw [← Nat.mul_add, hrev]
          have hst_eq : s * t' + s * t = M * s := by rw [← Nat.mul_add, show t' + t = M by omega, Nat.mul_comm]
          dsimp only [c] at hno hthr_le; omega
  have hle_sum := nodup_length_le_of_subset_s26 D (good ++ bad1 ++ bad2) (fixedWeightWords_nodup_s26 M s) hcover
  simp only [List.length_append, D, fixedWeightWords_length] at hle_sum; dsimp only [good, D] at hle_sum; omega

-- ============================================================
-- Part II: Full-Critical-Entropy Multi-Block Family `InFamilyC`
-- ============================================================

/-- Telescoping balanced block-weight schedule (`K ≥ 4`, `0 ≤ j < K`):
    `a_j ∈ {r_main / K, r_main / K + 1}`, `a_0 = a_1`, `∑_{j < K} a_j = r_main`,
    and cumulative prefix error `|K * ∑_{i < j} a_i - j * r_main| ≤ 2 * K`. -/
def blockTargetWeight (K r_main j : Nat) : Nat :=
  let q := r_main / K
  let rem := r_main % K
  if 2 * rem ≤ K then
    if j < 2 then q
    else q + (((j - 1) * rem) / (K - 2) - ((j - 2) * rem) / (K - 2))
  else
    let rem' := K - rem
    if j < 2 then q + 1
    else q + (1 - (((j - 1) * rem') / (K - 2) - ((j - 2) * rem') / (K - 2)))

private theorem blockTargetWeight_eq_01_s26 (K r_main : Nat) :
    blockTargetWeight K r_main 0 = blockTargetWeight K r_main 1 := by
  unfold blockTargetWeight; by_cases h : 2 * (r_main % K) ≤ K <;> simp [h]

private theorem nat_div_le_s26 {a b c : Nat} (h : a ≤ b) : a / c ≤ b / c := by
  by_cases hc : c = 0
  · subst hc; simp
  · exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_trans (Nat.div_mul_le_self a c) h)

private theorem floor_step_le_one_s26 (a b j : Nat) (hab : a ≤ b) (hb : 1 ≤ b) :
    ((j + 1) * a) / b - (j * a) / b ≤ 1 ∧ (j * a) / b ≤ ((j + 1) * a) / b := by
  have h1 : (j * a) / b ≤ ((j + 1) * a) / b := nat_div_le_s26 (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have h2 : ((j + 1) * a) / b ≤ (j * a) / b + 1 := by
    have := Nat.div_add_mod (j * a) b; have := Nat.mod_lt (j * a) (by omega : 0 < b)
    have hlt : (j + 1) * a < b * ((j * a) / b + 2) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_comm b 2]; omega
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by rw [Nat.mul_comm]; exact hlt); omega
  exact ⟨by omega, h1⟩

private theorem blockTargetWeight_bounds_s26 (K r_main j : Nat) (hK : 4 ≤ K) :
    r_main / K ≤ blockTargetWeight K r_main j ∧ blockTargetWeight K r_main j ≤ r_main / K + 1 := by
  unfold blockTargetWeight
  by_cases h : 2 * (r_main % K) ≤ K <;> simp only [h, ↓reduceIte] <;> by_cases hj : j < 2
  · simp [hj]
  · simp only [hj, ↓reduceIte]; have hst := floor_step_le_one_s26 (r_main % K) (K - 2) (j - 2) (by omega) (by omega)
    rw [show j - 2 + 1 = j - 1 by omega] at hst; omega
  · simp [hj]
  · simp only [hj, ↓reduceIte]; have hst := floor_step_le_one_s26 (K - r_main % K) (K - 2) (j - 2) (by omega) (by omega)
    rw [show j - 2 + 1 = j - 1 by omega] at hst; omega

private theorem blockTargetWeight_pref_sum_s26 (K r_main : Nat) (hK : 4 ≤ K) :
    ∀ j ≤ K, ((List.range j).map (blockTargetWeight K r_main)).sum =
      if 2 * (r_main % K) ≤ K then j * (r_main / K) + (if j ≤ 2 then 0 else ((j - 2) * (r_main % K)) / (K - 2))
      else j * (r_main / K) + j - (if j ≤ 2 then 0 else ((j - 2) * (K - r_main % K)) / (K - 2)) := by
  intro j hj; induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.map_append, nat_sum_append_s26, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases h : 2 * (r_main % K) ≤ K
    · simp only [h, ↓reduceIte]; unfold blockTargetWeight; simp only [h, ↓reduceIte]
      by_cases hj2 : j < 2
      · simp only [hj2, show j ≤ 2 by omega, show j + 1 ≤ 2 by omega, ↓reduceIte, Nat.add_mul, Nat.one_mul]; omega
      · have hstep := floor_step_le_one_s26 (r_main % K) (K - 2) (j - 2) (by omega) (by omega)
        rw [show j - 2 + 1 = j - 1 by omega] at hstep
        simp only [hj2, show ¬ j + 1 ≤ 2 by omega, ↓reduceIte, show j + 1 - 2 = j - 1 by omega, Nat.add_mul, Nat.one_mul]
        by_cases hj_eq2 : j = 2
        · subst hj_eq2; simp; omega
        · simp only [show ¬ j ≤ 2 by omega, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; unfold blockTargetWeight; simp only [h, ↓reduceIte]
      have hrem_lt : r_main % K < K := Nat.mod_lt r_main (by omega)
      by_cases hj2 : j < 2
      · simp only [hj2, show j ≤ 2 by omega, show j + 1 ≤ 2 by omega, ↓reduceIte, Nat.add_mul, Nat.one_mul, Nat.sub_zero]; omega
      · have hstep := floor_step_le_one_s26 (K - r_main % K) (K - 2) (j - 2) (by omega) (by omega)
        rw [show j - 2 + 1 = j - 1 by omega] at hstep
        simp only [hj2, show ¬ j + 1 ≤ 2 by omega, ↓reduceIte, show j + 1 - 2 = j - 1 by omega, Nat.add_mul, Nat.one_mul]
        have hdiv_le : ((j - 2) * (K - r_main % K)) / (K - 2) ≤ j := by
          have h2 := nat_div_le_s26 (c := K - 2) (Nat.mul_le_mul_left (j - 2) (by omega : K - r_main % K ≤ K - 2))
          rw [Nat.mul_div_cancel _ (by omega : 0 < K - 2)] at h2; omega
        by_cases hj_eq2 : j = 2
        · subst hj_eq2; rw [Nat.div_eq_of_lt (by omega : (2 - 1) * (K - r_main % K) < K - 2)]; simp; omega
        · simp only [show ¬ j ≤ 2 by omega, ↓reduceIte]
          have hdiv_le2 : ((j - 1) * (K - r_main % K)) / (K - 2) ≤ j + 1 := by
            have h2 := nat_div_le_s26 (c := K - 2) (Nat.mul_le_mul_left (j - 1) (by omega : K - r_main % K ≤ K - 2))
            rw [Nat.mul_div_cancel _ (by omega : 0 < K - 2)] at h2; omega
          generalize ((j - 2) * (K - r_main % K)) / (K - 2) = a0 at hstep hdiv_le ⊢
          generalize ((j - 1) * (K - r_main % K)) / (K - 2) = b0 at hstep hdiv_le2 ⊢
          generalize r_main / K = q0; generalize j * q0 = jq0; omega

private theorem blockTargetWeight_total_sum_s26 (K r_main : Nat) (hK : 4 ≤ K) :
    ((List.range K).map (blockTargetWeight K r_main)).sum = r_main := by
  rw [blockTargetWeight_pref_sum_s26 K r_main hK K (Nat.le_refl K)]
  have hK2 : ¬ K ≤ 2 := (by omega); have hKpos : 0 < K - 2 := (by omega)
  have := Nat.div_add_mod r_main K; have := Nat.mod_lt r_main (by omega : 0 < K)
  by_cases h : 2 * (r_main % K) ≤ K <;> (simp only [h, hK2, ↓reduceIte, Nat.mul_div_cancel_left _ hKpos]; omega)

private theorem blockTargetWeight_cum_dev_s26 (K r_main j : Nat) (hK : 4 ≤ K) (hj : j ≤ K) :
    let S := ((List.range j).map (blockTargetWeight K r_main)).sum
    K * S ≤ j * r_main + 2 * K ∧ j * r_main ≤ K * S + 2 * K := by
  intro S; have hS := blockTargetWeight_pref_sum_s26 K r_main hK j hj
  have hdiv := Nat.div_add_mod r_main K; have hmod := Nat.mod_lt r_main (by omega : 0 < K); have hK2 : 0 < K - 2 := (by omega)
  have hjr : j * r_main = K * (j * (r_main / K)) + j * (r_main % K) := by
    calc j * r_main = j * (K * (r_main / K) + r_main % K) := by rw [hdiv]
      _ = K * (j * (r_main / K)) + j * (r_main % K) := by rw [Nat.mul_add]; ac_rfl
  by_cases h : 2 * (r_main % K) ≤ K
  · simp only [h, ↓reduceIte] at hS
    by_cases hj2 : j ≤ 2
    · simp only [hj2, ↓reduceIte, Nat.add_zero] at hS
      have := Nat.mul_le_mul hj2 (Nat.le_of_lt hmod); dsimp only [S]; rw [hS, hjr]; omega
    · simp only [hj2, ↓reduceIte] at hS; let f := ((j - 2) * (r_main % K)) / (K - 2)
      have := Nat.div_add_mod ((j - 2) * (r_main % K)) (K - 2); have := Nat.mod_lt ((j - 2) * (r_main % K)) hK2
      have hKf : (K - 2) * f ≤ (j - 2) * (r_main % K) ∧ (j - 2) * (r_main % K) < (K - 2) * f + (K - 2) := (by dsimp [f]; omega)
      have hKf_e : K * f = (K - 2) * f + 2 * f := by conv => lhs; rw [show K = (K - 2) + 2 by omega, Nat.add_mul]
      have hf_le : f ≤ r_main % K := by
        have h2 := nat_div_le_s26 (c := K - 2) (Nat.mul_le_mul_right (r_main % K) (by omega : j - 2 ≤ K - 2))
        rwa [Nat.mul_div_cancel_left _ hK2] at h2
      have hjm_e : j * (r_main % K) = (j - 2) * (r_main % K) + 2 * (r_main % K) := by conv => lhs; rw [show j = (j - 2) + 2 by omega, Nat.add_mul]
      dsimp only [S]; rw [hS, Nat.mul_add, hjr]; change K * (j * (r_main / K)) + K * f ≤ _ ∧ _; dsimp only [f] at hf_le hKf hKf_e ⊢; omega
  · simp only [h, ↓reduceIte] at hS; let rem' := K - r_main % K
    have hjr' : j * (r_main % K) + j * rem' = K * j := by rw [← Nat.mul_add, show r_main % K + rem' = K by dsimp [rem']; omega, Nat.mul_comm]
    by_cases hj2 : j ≤ 2
    · simp only [hj2, ↓reduceIte, Nat.sub_zero] at hS
      have := Nat.mul_le_mul hj2 (by omega : rem' ≤ K); dsimp only [S]; rw [hS, Nat.mul_add, hjr]; omega
    · simp only [hj2, ↓reduceIte] at hS; let f := ((j - 2) * rem') / (K - 2)
      have := Nat.div_add_mod ((j - 2) * rem') (K - 2); have := Nat.mod_lt ((j - 2) * rem') hK2
      have hKf : (K - 2) * f ≤ (j - 2) * rem' ∧ (j - 2) * rem' < (K - 2) * f + (K - 2) := (by dsimp [f]; omega)
      have hKf_e : K * f = (K - 2) * f + 2 * f := by conv => lhs; rw [show K = (K - 2) + 2 by omega, Nat.add_mul]
      have hf_le : f ≤ rem' := by
        have h2 := nat_div_le_s26 (c := K - 2) (Nat.mul_le_mul_right rem' (by omega : j - 2 ≤ K - 2))
        rwa [Nat.mul_div_cancel_left _ hK2] at h2
      have hf_j : f ≤ j := by
        have h2 := nat_div_le_s26 (c := K - 2) (Nat.mul_le_mul_left (j - 2) (by omega : rem' ≤ K - 2))
        rw [Nat.mul_div_cancel _ hK2] at h2; omega
      have hjm_e : j * rem' = (j - 2) * rem' + 2 * rem' := by conv => lhs; rw [show j = (j - 2) + 2 by omega, Nat.add_mul]
      have hKS : K * S + K * f = K * (j * (r_main / K)) + K * j := by
        dsimp only [S]; rw [hS, ← Nat.mul_add, Nat.sub_add_cancel (by omega : f ≤ j * (r_main / K) + j), Nat.mul_add]
      rw [hjr]; omega

/-- Primitive word predicate: no proper rotation `1 ≤ p < W.length` fixes `W`. -/
def IsPrimitiveWord (W : List Bool) : Prop :=
  ∀ p, 1 ≤ p → p < W.length → rotL p W ≠ W

/-- Computable `Bool` mirror of `IsPrimitiveWord`. -/
def isPrimitiveWordBool (W : List Bool) : Bool :=
  (List.range W.length).all (fun p => decide (p = 0) || decide (rotL p W ≠ W))

theorem isPrimitiveWordBool_iff (W : List Bool) : isPrimitiveWordBool W = true ↔ IsPrimitiveWord W := by
  simp only [isPrimitiveWordBool, IsPrimitiveWord, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨fun h p hp1 hpN => (h p hpN).elim (fun h0 => by omega) id,
    fun h p hpN => if hp0 : p = 0 then Or.inl hp0 else Or.inr (h p (by omega) hpN)⟩

/-- **Full-Critical-Entropy Multi-Block Family `InFamilyC N r W`**:
    With `K := natCbrt N`, `M := N / K`, `L := 9 * K`:
    (1) `W.length = N ∧ ones W = r`; (2) `IsPrimitiveWord W`;
    (3) every block `u_j = (W.drop (j * M)).take M` (`j < K`) stays in the corridor with weight
        `blockTargetWeight K (r - ones (W.drop (K * M))) j`;
    (4) block `0` and block `1` share their length-`L` prefix (`W.take L = (W.drop M).take L`). -/
def InFamilyC (N r : Nat) (W : List Bool) : Prop :=
  let K := natCbrt N; let M := N / K; let L := 9 * K; let r_main := r - ones (W.drop (K * M))
  W.length = N ∧ ones W = r ∧ IsPrimitiveWord W ∧
  (∀ j < K, IsCorridorWord M (blockTargetWeight K r_main j) ((W.drop (j * M)).take M)) ∧ W.take L = (W.drop M).take L

/-- Computable `Bool` mirror of `InFamilyC`. -/
def inFamilyCBool (N r : Nat) (W : List Bool) : Bool :=
  let K := natCbrt N; let M := N / K; let L := 9 * K; let r_main := r - ones (W.drop (K * M))
  decide (W.length = N) && decide (ones W = r) && isPrimitiveWordBool W &&
  (List.range K).all (fun j => isCorridorWordBool M (blockTargetWeight K r_main j) ((W.drop (j * M)).take M)) &&
  decide (W.take L = (W.drop M).take L)

theorem inFamilyCBool_iff (N r : Nat) (W : List Bool) : inFamilyCBool N r W = true ↔ InFamilyC N r W := by
  simp only [inFamilyCBool, InFamilyC, Bool.and_eq_true, decide_eq_true_eq, isPrimitiveWordBool_iff, List.all_eq_true, List.mem_range, isCorridorWordBool_eq_true_iff]
  exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩

private theorem natSqrt_div_cbrt_le_s26 (N : Nat) (hK : 1 ≤ natCbrt N) : natSqrt (N / natCbrt N) ≤ natCbrt N + 1 := by
  let K := natCbrt N; have hlt : N < (K + 1) ^ 3 := (natCbrt_spec N).2
  have hcub : (K + 1) ^ 3 ≤ K * (K + 2) ^ 2 := by
    have e1 : (K + 1) ^ 3 = K * K * K + 3 * (K * K) + 3 * K + 1 := by
      rw [Nat.pow_succ, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    have e2 : K * (K + 2) ^ 2 = K * K * K + 4 * (K * K) + 4 * K := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have a1 : K * (K * K) = K * K * K := by ac_rfl
      have a2 : K * (K * 2) = 2 * (K * K) := by ac_rfl
      have a3 : K * (2 * K) = 2 * (K * K) := by ac_rfl
      have a4 : K * (2 * 2) = 4 * K := (by ac_rfl); rw [a1, a2, a3, a4]; omega
    have := Nat.mul_pos hK hK; omega
  have hdiv_lt : N / K < (K + 2) ^ 2 := Nat.lt_of_mul_lt_mul_left (a := K) (by have := Nat.mul_div_le N K; omega)
  have hsq := (natSqrt_spec (N / K)).1
  apply Classical.byContradiction; intro hgt; have hge : K + 2 ≤ natSqrt (N / K) := (by dsimp [K] at hgt ⊢; omega)
  have hpow : (K + 2) ^ 2 ≤ (natSqrt (N / K)) ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hge hge
  omega

private theorem ones_take_blocks_s26 (W : List Bool) (M : Nat) :
    ∀ j, j * M ≤ W.length → ones (W.take (j * M)) = ((List.range j).map (fun i => ones ((W.drop (i * M)).take M))).sum := by
  intro j; induction j with
  | zero => intro _; simp [ones]
  | succ j ih =>
    intro hj; rw [List.range_succ, List.map_append, nat_sum_append_s26]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [← ih (by rw [Nat.succ_mul] at hj; omega)]
    have hsplit : W.take ((j + 1) * M) = W.take (j * M) ++ (W.drop (j * M)).take M := by
      have hlen : (W.take (j * M)).length = j * M := (by simp; rw [Nat.succ_mul] at hj; omega)
      rw [Nat.succ_mul]; conv => lhs; rw [(List.take_append_drop (j * M) W).symm]
      rw [take_append_of_ge_s26 _ _ (by omega : (W.take (j * M)).length ≤ j * M + M), hlen, show j * M + M - j * M = M by omega]
    rw [hsplit, ones_append]

private theorem ones_take_block_split_s26 (W : List Bool) (M j t' : Nat) (hjm : j * M + t' ≤ W.length) (ht' : t' ≤ M) :
    ones (W.take (j * M + t')) = ones (W.take (j * M)) + ones (((W.drop (j * M)).take M).take t') := by
  have hlen : (W.take (j * M)).length = j * M := (by simp; omega)
  have hsp : W.take (j * M + t') = W.take (j * M) ++ (W.drop (j * M)).take t' := by
    conv => lhs; rw [(List.take_append_drop (j * M) W).symm]
    rw [take_append_of_ge_s26 _ _ (by omega : (W.take (j * M)).length ≤ j * M + t'), hlen, show j * M + t' - j * M = t' by omega]
  rw [hsp, ones_append, List.take_take, Nat.min_eq_left ht']

private theorem deficitMinus_le_two_mul_unrot_s26 (W : List Bool) (Δ : Nat) (hN : 1 ≤ W.length)
    (hunrot : ∀ t ≤ W.length, W.length * ones (W.take t) ≤ t * ones W + W.length * Δ ∧ t * ones W ≤ W.length * ones (W.take t) + W.length * Δ) :
    deficitMinus W ≤ 2 * Δ := by
  apply deficitMinus_le_of_spec W hN (2 * Δ); intro s hs i hi; let N := W.length; let r := ones W
  have hrot_eq : rotL s W = W.drop s ++ W.take s := by unfold rotL; simp [show W.length ≠ 0 by omega, Nat.mod_eq_of_lt hs]
  by_cases hsi : s + i ≤ N
  · have htake : (rotL s W).take i = (W.drop s).take i := by rw [hrot_eq, take_append_of_le_s26]; simp [N]; omega
    have hones_si : ones (W.take (s + i)) = ones (W.take s) + ones ((W.drop s).take i) := by
      have hlen : (W.take s).length = s := (by simp [N]; omega)
      have hsp : W.take (s + i) = W.take s ++ (W.drop s).take i := by
        conv => lhs; rw [(List.take_append_drop s W).symm]
        rw [take_append_of_ge_s26 _ _ (by omega : (W.take s).length ≤ s + i), hlen, show s + i - s = i by omega]
      rw [hsp, ones_append]
    have h1 := (hunrot (s + i) hsi).2; have h2 := (hunrot s (by omega)).1; rw [htake]
    have hmul_eq : (s + i) * r = s * r + i * r := Nat.add_mul s i r
    have hmul_o : N * ones (W.take (s + i)) = N * ones (W.take s) + N * ones ((W.drop s).take i) := by rw [hones_si, Nat.mul_add]
    have hmul_d : N * (ones ((W.drop s).take i) + 2 * Δ) = N * ones ((W.drop s).take i) + 2 * (N * Δ) := by rw [Nat.mul_add]; ac_rfl
    change i * r ≤ N * (ones ((W.drop s).take i) + 2 * Δ); rw [hmul_d]; dsimp only [N, r] at h1 h2 hmul_eq hmul_o ⊢; omega
  · have hlen_drop : (W.drop s).length = N - s := by simp [N]
    have htake : (rotL s W).take i = W.drop s ++ W.take (s + i - N) := by
      rw [hrot_eq, take_append_of_ge_s26 _ _ (by rw [hlen_drop]; dsimp only [N] at hs hi hsi ⊢; omega),
        hlen_drop, List.take_take, Nat.min_eq_left (by dsimp only [N] at hs hi hsi ⊢; omega), show i - (N - s) = s + i - N by dsimp only [N] at hs hi hsi ⊢; omega]
    have h1 := (hunrot (s + i - N) (by omega)).2; have h2 := (hunrot s (by omega)).1
    have hmul_i : s * r + i * r = N * r + (s + i - N) * r := by rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
    have hmul_s : N * ones (W.take s) + N * ones (W.drop s) = N * r := by rw [← Nat.mul_add, ones_take_add_drop_s26]
    have hmul_rot : N * (ones ((rotL s W).take i) + 2 * Δ) = N * ones (W.drop s) + N * ones (W.take (s + i - N)) + 2 * (N * Δ) := by
      rw [htake, ones_append, Nat.mul_add, Nat.mul_add]; ac_rfl
    change i * r ≤ N * (ones ((rotL s W).take i) + 2 * Δ); rw [hmul_rot]; dsimp only [N, r] at h1 h2 hmul_i hmul_s ⊢; omega

private theorem int_mul_bounds_s26 {c x b : Int} (hc : 0 ≤ c) (hx : -b ≤ x ∧ x ≤ b) : -(c * b) ≤ c * x ∧ c * x ≤ c * b := by
  have h1 := Int.mul_le_mul_of_nonneg_left hx.1 hc; rw [Int.mul_neg] at h1; exact ⟨h1, Int.mul_le_mul_of_nonneg_left hx.2 hc⟩

/-- **Global Deficit Bound (`familyC_deficitMinus_le`, `(d)`)**:
    Every word `W ∈ InFamilyC N r` (`N ≥ 64`, `K = natCbrt N ≥ 4`) satisfies `deficitMinus W ≤ 4 * natCbrt N + 10`. -/
theorem familyC_deficitMinus_le (N r : Nat) (W : List Bool) (hK : 4 ≤ natCbrt N) (hFC : InFamilyC N r W) :
    deficitMinus W ≤ 4 * natCbrt N + 10 := by
  let K := natCbrt N; let M := N / K; let R := N % K; obtain ⟨hWlen, hWones, _, hblks, _⟩ := hFC
  have hN_eq : K * M + R = N := Nat.div_add_mod N K; have hR_lt : R < K := Nat.mod_lt N (by omega)
  have hK3_le : K ^ 3 ≤ N := (natCbrt_spec N).1
  have hM_ge : K * K ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (by rw [Nat.mul_comm]; have : K ^ 3 = K * (K * K) := (by rw [Nat.pow_succ, Nat.pow_two]; ac_rfl); omega)
  have hM_pos : 0 < M := (by have := Nat.mul_pos (by omega : 0 < K) (by omega : 0 < K); omega)
  have hKM_pos : 0 < K * M := Nat.mul_pos (by omega) hM_pos; have hN_pos : 1 ≤ W.length := (by rw [hWlen]; omega)
  let r_tail := ones (W.drop (K * M)); let r_main := r - r_tail
  have hr_split : r_main + r_tail = r := (by have := ones_take_add_drop_s26 W (K * M); dsimp [r_main, r_tail]; omega)
  have hr_tail_le : r_tail ≤ R := (by have h1 := ones_le_length (W.drop (K * M)); simp [hWlen] at h1; dsimp [r_tail]; omega)
  have hr_le_N : r ≤ N := (by rw [← hWones, ← hWlen]; exact ones_le_length W)
  have hsqrt_le : natSqrt M ≤ K + 1 := natSqrt_div_cbrt_le_s26 N (by omega)
  have hNr_diff : ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) ≤ (R : Int) * (N : Int) ∧
      -((R : Int) * (N : Int)) ≤ ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) := by
    have hid : (N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int) = (R : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r_tail : Int) := by
      have hNI : (N : Int) = ((K * M : Nat) : Int) + (R : Int) := by exact_mod_cast hN_eq.symm
      have hrI : (r : Int) = (r_main : Int) + (r_tail : Int) := by exact_mod_cast hr_split.symm
      rw [hNI, hrI, Int.add_mul, Int.mul_add]; omega
    have h1 := Int.mul_le_mul_of_nonneg_left (by omega : (r_main : Int) ≤ (N : Int)) (Int.ofNat_nonneg R)
    have h2 := Int.mul_le_mul (by omega : ((K * M : Nat) : Int) ≤ (N : Int)) (by omega : (r_tail : Int) ≤ (R : Int)) (Int.ofNat_nonneg r_tail) (Int.ofNat_nonneg N)
    have h3 := Int.mul_nonneg (Int.ofNat_nonneg R) (Int.ofNat_nonneg r_main); have h4 := Int.mul_nonneg (Int.ofNat_nonneg (K * M)) (Int.ofNat_nonneg r_tail)
    rw [Int.mul_comm (N : Int) (R : Int)] at h2; rw [hid]; omega
  rw [show 4 * K + 10 = 2 * (2 * K + 5) by omega]
  apply deficitMinus_le_two_mul_unrot_s26 W (2 * K + 5) hN_pos; intro t ht; rw [hWlen] at ht ⊢; rw [hWones]
  by_cases htKM : t < K * M
  · let j := t / M; let t' := t % M
    have hjK : j < K := (Nat.div_lt_iff_lt_mul hM_pos).mpr (Nat.mul_comm K M ▸ htKM); have ht'_lt : t' < M := Nat.mod_lt t hM_pos
    have ht_eq : j * M + t' = t := (by have := Nat.div_add_mod t M; rw [Nat.mul_comm] at this; exact this)
    have hones_t := ones_take_block_split_s26 W M j t' (by omega) (by omega); rw [ht_eq] at hones_t
    have hones_j := ones_take_blocks_s26 W M j (by have := Nat.mul_le_mul_right M (Nat.le_of_lt hjK); omega)
    rw [List.map_congr_left (fun i hi => (hblks i (by have := List.mem_range.mp hi; omega)).2.1)] at hones_j
    let Sj := ((List.range j).map (blockTargetWeight K r_main)).sum; let aj := blockTargetWeight K r_main j; let x := ones (((W.drop (j * M)).take M).take t')
    have hcorr_j : M * x ≤ aj * t' + (natSqrt M + 2) * M ∧ aj * t' ≤ M * x + (natSqrt M + 2) * M := (hblks j hjK).2.2 t' (Nat.le_of_lt ht'_lt)
    have hcum_j : K * Sj ≤ j * r_main + 2 * K ∧ j * r_main ≤ K * Sj + 2 * K := blockTargetWeight_cum_dev_s26 K r_main j hK (by omega)
    have hab_j : r_main / K ≤ aj ∧ aj ≤ r_main / K + 1 := blockTargetWeight_bounds_s26 K r_main j hK
    have hD1 : -(((K * M : Nat) : Int) * (N : Int) * ((K + 3 : Nat) : Int)) ≤ (K : Int) * (N : Int) * ((M : Int) * (x : Int) - (aj : Int) * (t' : Int)) ∧
        (K : Int) * (N : Int) * ((M : Int) * (x : Int) - (aj : Int) * (t' : Int)) ≤ ((K * M : Nat) : Int) * (N : Int) * ((K + 3 : Nat) : Int) := by
      have hle := Nat.mul_le_mul_right M (by omega : natSqrt M + 2 ≤ K + 3)
      have hb := int_mul_bounds_s26 (Int.mul_nonneg (Int.ofNat_nonneg K) (Int.ofNat_nonneg N)) (x := (M : Int) * (x : Int) - (aj : Int) * (t' : Int)) (b := ((K + 3 : Nat) : Int) * (M : Int)) ⟨by omega, by omega⟩
      rwa [show (K : Int) * (N : Int) * (((K + 3 : Nat) : Int) * (M : Int)) = ((K * M : Nat) : Int) * (N : Int) * ((K + 3 : Nat) : Int) by push_cast; ac_rfl] at hb
    have hKa_diff : -(K : Int) ≤ (K : Int) * (aj : Int) - (r_main : Int) ∧ (K : Int) * (aj : Int) - (r_main : Int) ≤ (K : Int) := by
      have := Nat.div_add_mod r_main K; have := Nat.mod_lt r_main (by omega : 0 < K)
      have h1 : K * (r_main / K) ≤ K * aj := Nat.mul_le_mul_left K hab_j.1; have h2 : K * aj ≤ K * (r_main / K + 1) := Nat.mul_le_mul_left K hab_j.2
      rw [Nat.mul_add, Nat.mul_one] at h2; omega
    have hD2 : -(((K * M : Nat) : Int) * (N : Int) * 1) ≤ (N : Int) * (t' : Int) * ((K : Int) * (aj : Int) - (r_main : Int)) ∧
        (N : Int) * (t' : Int) * ((K : Int) * (aj : Int) - (r_main : Int)) ≤ ((K * M : Nat) : Int) * (N : Int) * 1 := by
      have hb := int_mul_bounds_s26 (Int.mul_nonneg (Int.ofNat_nonneg N) (Int.ofNat_nonneg t')) hKa_diff
      have hle := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left (by omega : (t' : Int) ≤ (M : Int)) (Int.ofNat_nonneg N)) (Int.ofNat_nonneg K)
      have hre : (N : Int) * (M : Int) * (K : Int) = ((K * M : Nat) : Int) * (N : Int) * 1 := (by push_cast; rw [Int.mul_one]; ac_rfl); omega
    have hD3 : -(((K * M : Nat) : Int) * (N : Int) * 2) ≤ (M : Int) * (N : Int) * ((K : Int) * (Sj : Int) - (j : Int) * (r_main : Int)) ∧
        (M : Int) * (N : Int) * ((K : Int) * (Sj : Int) - (j : Int) * (r_main : Int)) ≤ ((K * M : Nat) : Int) * (N : Int) * 2 := by
      have hb := int_mul_bounds_s26 (Int.mul_nonneg (Int.ofNat_nonneg M) (Int.ofNat_nonneg N)) (x := (K : Int) * (Sj : Int) - (j : Int) * (r_main : Int)) (b := 2 * (K : Int)) ⟨by omega, by omega⟩
      rwa [show (M : Int) * (N : Int) * (2 * (K : Int)) = ((K * M : Nat) : Int) * (N : Int) * 2 by push_cast; ac_rfl] at hb
    have hD4 : -(((K * M : Nat) : Int) * (N : Int) * (R : Int)) ≤ (t : Int) * ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) ∧
        (t : Int) * ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) ≤ ((K * M : Nat) : Int) * (N : Int) * (R : Int) := by
      have hb := int_mul_bounds_s26 (Int.ofNat_nonneg t) ⟨hNr_diff.2, hNr_diff.1⟩
      have hle := Int.mul_le_mul_of_nonneg_right (by omega : (t : Int) ≤ ((K * M : Nat) : Int)) (Int.mul_nonneg (Int.ofNat_nonneg R) (Int.ofNat_nonneg N))
      have hre : ((K * M : Nat) : Int) * ((R : Int) * (N : Int)) = ((K * M : Nat) : Int) * (N : Int) * (R : Int) := (by ac_rfl); omega
    have hsum_id : ((K * M : Nat) : Int) * ((N : Int) * (ones (W.take t) : Int) - (t : Int) * (r : Int)) =
        (K : Int) * (N : Int) * ((M : Int) * (x : Int) - (aj : Int) * (t' : Int)) + (N : Int) * (t' : Int) * ((K : Int) * (aj : Int) - (r_main : Int)) +
        (M : Int) * (N : Int) * ((K : Int) * (Sj : Int) - (j : Int) * (r_main : Int)) + (t : Int) * ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) := by
      have hoI : (ones (W.take t) : Int) = (Sj : Int) + (x : Int) := by rw [hones_t, hones_j]; exact_mod_cast rfl
      have htI : (t : Int) = (j : Int) * (M : Int) + (t' : Int) := by exact_mod_cast ht_eq.symm
      rw [hoI]; push_cast; rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have s1 : (K : Int) * (M : Int) * ((N : Int) * (Sj : Int)) = (M : Int) * (N : Int) * ((K : Int) * (Sj : Int)) := by ac_rfl
      have s2 : (K : Int) * (M : Int) * ((N : Int) * (x : Int)) = (K : Int) * (N : Int) * ((M : Int) * (x : Int)) := by ac_rfl
      have s3 : (K : Int) * (N : Int) * ((aj : Int) * (t' : Int)) = (N : Int) * (t' : Int) * ((K : Int) * (aj : Int)) := by ac_rfl
      have s4 : (t : Int) * ((N : Int) * (r_main : Int)) = (M : Int) * (N : Int) * ((j : Int) * (r_main : Int)) + (N : Int) * (t' : Int) * (r_main : Int) := by
        rw [htI, Int.add_mul, show (j : Int) * (M : Int) * ((N : Int) * (r_main : Int)) = (M : Int) * (N : Int) * ((j : Int) * (r_main : Int)) by ac_rfl,
          show (t' : Int) * ((N : Int) * (r_main : Int)) = (N : Int) * (t' : Int) * (r_main : Int) by ac_rfl]
      have s5 : (K : Int) * (M : Int) * ((t : Int) * (r : Int)) = (t : Int) * ((K : Int) * (M : Int) * (r : Int)) := (by ac_rfl); rw [s1, s2, s3, s4, s5]; omega
    have hcoeff_sum : ((K * M : Nat) : Int) * (N : Int) * ((K + 3 : Nat) : Int) + ((K * M : Nat) : Int) * (N : Int) * 1 +
        ((K * M : Nat) : Int) * (N : Int) * 2 + ((K * M : Nat) : Int) * (N : Int) * (R : Int) ≤ ((K * M : Nat) : Int) * ((N : Int) * ((2 * K + 5 : Nat) : Int)) := by
      have h2 := Int.mul_le_mul_of_nonneg_left (by omega : ((K + 3 : Nat) : Int) + 1 + 2 + (R : Int) ≤ ((2 * K + 5 : Nat) : Int)) (Int.mul_nonneg (Int.ofNat_nonneg (K * M)) (Int.ofNat_nonneg N))
      rw [Int.mul_add, Int.mul_add, Int.mul_add] at h2
      have hre : ((K * M : Nat) : Int) * (N : Int) * ((2 * K + 5 : Nat) : Int) = ((K * M : Nat) : Int) * ((N : Int) * ((2 * K + 5 : Nat) : Int)) := (by ac_rfl); omega
    have hKM_Ipos : (0 : Int) < ((K * M : Nat) : Int) := (by omega)
    have hhi' := Int.le_of_mul_le_mul_left (by omega : ((K * M : Nat) : Int) * ((N : Int) * (ones (W.take t) : Int) - (t : Int) * (r : Int)) ≤ ((K * M : Nat) : Int) * ((N : Int) * ((2 * K + 5 : Nat) : Int))) hKM_Ipos
    have hlo' := Int.le_of_mul_le_mul_left (by rw [Int.mul_neg]; omega : ((K * M : Nat) : Int) * (-((N : Int) * ((2 * K + 5 : Nat) : Int))) ≤ ((K * M : Nat) : Int) * ((N : Int) * (ones (W.take t) : Int) - (t : Int) * (r : Int))) hKM_Ipos
    constructor <;> omega
  · let t'' := t - K * M; have ht''_le : t'' ≤ R := (by omega); have ht_eq : t = K * M + t'' := (by omega)
    have hones_t : ones (W.take t) = r_main + ones ((W.drop (K * M)).take t'') := by
      have hlen : (W.take (K * M)).length = K * M := (by simp [hWlen]; omega)
      have hsp : W.take t = W.take (K * M) ++ (W.drop (K * M)).take t'' := by
        conv => lhs; rw [(List.take_append_drop (K * M) W).symm]
        rw [take_append_of_ge_s26 _ _ (by omega : (W.take (K * M)).length ≤ t), hlen]
      have hmain : ones (W.take (K * M)) = r_main := (by have := ones_take_add_drop_s26 W (K * M); dsimp [r_main, r_tail]; omega)
      rw [hsp, ones_append, hmain]
    let x := ones ((W.drop (K * M)).take t'')
    have hx_le : x ≤ R := (by have := ones_le_length ((W.drop (K * M)).take t''); simp at this; omega)
    have hsplit_I : (N : Int) * (ones (W.take t) : Int) - (t : Int) * (r : Int) = ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) + ((N : Int) * (x : Int) - (t'' : Int) * (r : Int)) := by
      have hoI : (ones (W.take t) : Int) = (r_main : Int) + (x : Int) := by exact_mod_cast hones_t
      have htI : (t : Int) = ((K * M : Nat) : Int) + (t'' : Int) := by exact_mod_cast ht_eq
      rw [hoI, htI, Int.mul_add, Int.add_mul]; omega
    have hNx_le : (N : Int) * (x : Int) ≤ (R : Int) * (N : Int) := by rw [Int.mul_comm (R : Int) (N : Int)]; exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.ofNat_nonneg N)
    have htr_le : (t'' : Int) * (r : Int) ≤ (R : Int) * (N : Int) := Int.mul_le_mul (by omega) (by omega) (Int.ofNat_nonneg r) (Int.ofNat_nonneg R)
    have h2RN : 2 * ((R : Int) * (N : Int)) ≤ (N : Int) * ((2 * K + 5 : Nat) : Int) := by
      have h2 := Int.mul_le_mul_of_nonneg_right (by omega : 2 * (R : Int) ≤ ((2 * K + 5 : Nat) : Int)) (Int.ofNat_nonneg N)
      have hre1 : 2 * (R : Int) * (N : Int) = 2 * ((R : Int) * (N : Int)) := by ac_rfl
      have hre2 : ((2 * K + 5 : Nat) : Int) * (N : Int) = (N : Int) * ((2 * K + 5 : Nat) : Int) := (by ac_rfl); omega
    have := Int.mul_nonneg (Int.ofNat_nonneg N) (Int.ofNat_nonneg x); have := Int.mul_nonneg (Int.ofNat_nonneg t'') (Int.ofNat_nonneg r)
    constructor <;> omega

/-- **Cyclic Complexity Drop (`familyC_cycComplexity_lt`, `(d)`)**:
    Every word `W ∈ InFamilyC N r` (`natCbrt N ≥ 10`) has `cycComplexity W (9 * natCbrt N) < N`. -/
theorem familyC_cycComplexity_lt (N r : Nat) (W : List Bool) (hK : 10 ≤ natCbrt N) (hFC : InFamilyC N r W) :
    cycComplexity W (9 * natCbrt N) < N := by
  let K := natCbrt N; let M := N / K; let L := 9 * K; obtain ⟨hWlen, _, _, _, hpref⟩ := hFC
  have hM_ge : K * K ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (by rw [Nat.mul_comm]; have hsp := (natCbrt_spec N).1; rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc] at hsp; exact hsp)
  have hLM : L ≤ M := (by have := Nat.mul_le_mul_right K (by omega : 9 ≤ K); dsimp [L]; omega)
  have h2M_le : 2 * M ≤ N := Nat.le_trans (Nat.mul_le_mul_right M (by omega : 2 ≤ K)) (Nat.mul_div_le N K)
  have hM_pos : 1 ≤ M := (by have := Nat.mul_pos (by omega : 0 < K) (by omega : 0 < K); omega)
  have hwin_eq : cyclicWindow W L 0 = cyclicWindow W L M := by
    unfold cyclicWindow; rw [rotL_zero]
    have hrotM : (rotL M W).take L = (W.drop M).take L := by
      unfold rotL; simp only [show W.length ≠ 0 by omega, ↓reduceIte, Nat.mod_eq_of_lt (by omega : M < W.length)]
      rw [take_append_of_le_s26]; simp [hWlen]; omega
    rw [hrotM]; exact hpref
  have hsub : ∀ z ∈ dedupWords (cyclicWindows W L), z ∈ ((List.range N).filter (fun i => decide (i ≠ M))).map (cyclicWindow W L) := by
    intro z hz; rcases List.mem_map.mp ((dedupWords_invariants (cyclicWindows W L)).2 z |>.mp hz) with ⟨i, hi_mem, rfl⟩
    have hiN : i < N := by rw [hWlen] at hi_mem; exact List.mem_range.mp hi_mem
    apply List.mem_map.mpr
    by_cases hiM : i = M
    · subst hiM; exact ⟨0, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true (by omega)⟩, hwin_eq⟩
    · exact ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hiN, decide_eq_true hiM⟩, rfl⟩
  have hle := nodup_length_le_of_subset_s26 (dedupWords (cyclicWindows W L)) _ (dedupWords_invariants _).1 hsub; rw [List.length_map] at hle
  have hfilt_lt_gen : ∀ (l : List Nat) (p : Nat → Bool), (∃ x ∈ l, p x = false) → (l.filter p).length < l.length := by
    intro l p; induction l with
    | nil => rintro ⟨_, hx, _⟩; cases hx
    | cons a rest ih =>
      rintro ⟨x, hx, hpx⟩; simp only [List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp hx with rfl | hxr
      · rw [hpx]; simp only [Bool.false_eq_true, ↓reduceIte]; have := List.length_filter_le p rest; omega
      · cases p a
        · simp only [Bool.false_eq_true, ↓reduceIte]; have := List.length_filter_le p rest; omega
        · simp only [↓reduceIte, List.length_cons]; have := ih ⟨x, hxr, hpx⟩; omega
  have hfilt_lt := hfilt_lt_gen (List.range N) (fun i => decide (i ≠ M)) ⟨M, List.mem_range.mpr (by omega), decide_eq_false (by omega)⟩
  rw [List.length_range] at hfilt_lt; change (dedupWords (cyclicWindows W L)).length < N; omega

-- ============================================================
-- Part II-C: Stretched-Exponential Cardinality Lower Bound
-- ============================================================

private theorem binCoeff_log_concave_s26 (M a b : Nat) (hba : b + 2 ≤ a) (haM : a ≤ M) :
    binCoeff M a * binCoeff M b ≤ binCoeff M (a - 1) * binCoeff M (b + 1) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩; rw [show a' + 1 - 1 = a' by omega]
  have h1 := binCoeff_step_s26 M a' (by omega); have h2 := binCoeff_step_s26 M b (by omega)
  have hcmp : (M - a') * (b + 1) ≤ (a' + 1) * (M - b) := by
    apply Int.ofNat_le.mp; push_cast
    rw [show ((M - a' : Nat) : Int) = (M : Int) - (a' : Int) by omega, show ((M - b : Nat) : Int) = (M : Int) - (b : Int) by omega]
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
    have := Int.mul_le_mul_of_nonneg_left (by omega : (b : Int) ≤ (a' : Int)) (Int.ofNat_nonneg M)
    have hMa' : (M : Int) * (a' : Int) = (a' : Int) * (M : Int) := Int.mul_comm _ _
    have hab : (a' : Int) * (b : Int) = (b : Int) * (a' : Int) := Int.mul_comm _ _; omega
  have hmul : ((a' + 1) * (M - b)) * (binCoeff M (a' + 1) * binCoeff M b) ≤ ((a' + 1) * (M - b)) * (binCoeff M a' * binCoeff M (b + 1)) := by
    calc ((a' + 1) * (M - b)) * (binCoeff M (a' + 1) * binCoeff M b) = ((a' + 1) * binCoeff M (a' + 1)) * ((M - b) * binCoeff M b) := by ac_rfl
      _ = ((M - a') * binCoeff M a') * ((b + 1) * binCoeff M (b + 1)) := by rw [h1, ← h2]
      _ = ((M - a') * (b + 1)) * (binCoeff M a' * binCoeff M (b + 1)) := by ac_rfl
      _ ≤ ((a' + 1) * (M - b)) * (binCoeff M a' * binCoeff M (b + 1)) := Nat.mul_le_mul_right _ hcmp
  exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (by omega))

private theorem sum_filter_ge_of_zero_s26 (l : List Nat) (p : Nat → Bool) (f : Nat → Nat)
    (hz : ∀ x ∈ l, p x = false → f x = 0) : (l.map f).sum ≤ ((l.filter p).map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; have := hz a (by simp) hp; have := ih (fun x hx => hz x (by simp [hx])); omega
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]; have := ih (fun x hx => hz x (by simp [hx])); omega

private def balProd_s26 (K M r : Nat) : Nat :=
  binCoeff M (r / K + 1) ^ (r % K) * binCoeff M (r / K) ^ (K - r % K)

private theorem balProd_mul_le_succ_s26 (K M : Nat) (hK : 1 ≤ K) :
    ∀ d r a, (a - r / K) + (r / K - a) ≤ d → r ≤ K * M → a ≤ M →
      balProd_s26 K M r * binCoeff M a ≤ balProd_s26 (K + 1) M (r + a) := by
  intro d; induction d with
  | zero =>
    intro r a hd hr ha; have haq : a = r / K := (by omega); subst haq; unfold balProd_s26
    have := Nat.div_add_mod r K; have := Nat.mod_lt r (by omega : 0 < K)
    have hsum : r + r / K = (K + 1) * (r / K) + r % K := (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hq' : (r + r / K) / (K + 1) = r / K := by rw [hsum, Nat.mul_add_div (by omega : 0 < K + 1), Nat.div_eq_of_lt (by omega : r % K < K + 1), Nat.add_zero]
    have hr' : (r + r / K) % (K + 1) = r % K := by rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hq', hr', show K + 1 - r % K = (K - r % K) + 1 by omega, Nat.pow_succ]; exact Nat.le_of_eq (by ac_rfl)
  | succ d ih =>
    intro r a hd hr ha; let q := r / K; let rem := r % K
    have hdiv : K * q + rem = r := Nat.div_add_mod r K; have hmod : rem < K := Nat.mod_lt r (by omega : 0 < K)
    by_cases haq : a = q
    · exact ih r a (by omega) hr ha
    · by_cases haq1 : a = q + 1
      · subst haq1; unfold balProd_s26
        have hsum : r + (q + 1) = (K + 1) * q + (rem + 1) := (by rw [Nat.add_mul, Nat.one_mul]; omega)
        have hq' : (r + (q + 1)) / (K + 1) = q := by rw [hsum, Nat.mul_add_div (by omega : 0 < K + 1), Nat.div_eq_of_lt (by omega : rem + 1 < K + 1), Nat.add_zero]
        have hr' : (r + (q + 1)) % (K + 1) = rem + 1 := by rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hq', hr', show K + 1 - (rem + 1) = K - rem by omega, Nat.pow_succ]; dsimp only [q, rem]; exact Nat.le_of_eq (by ac_rfl)
      · by_cases hgt : q + 2 ≤ a
        · have hlc := binCoeff_log_concave_s26 M a q hgt ha
          have hstep : balProd_s26 K M r * binCoeff M a ≤ balProd_s26 K M (r + 1) * binCoeff M (a - 1) := by
            have hpow : binCoeff M q ^ (K - rem) = binCoeff M q ^ (K - rem - 1) * binCoeff M q := by conv => lhs; rw [show K - rem = (K - rem - 1) + 1 by omega, Nat.pow_succ]
            have hbal_r1 : balProd_s26 K M (r + 1) = binCoeff M (q + 1) ^ (rem + 1) * binCoeff M q ^ (K - rem - 1) := by
              unfold balProd_s26
              by_cases hremK : rem + 1 < K
              · have h1 : r + 1 = K * q + (rem + 1) := (by omega)
                rw [show (r + 1) / K = q by rw [h1, Nat.mul_add_div (by omega : 0 < K), Nat.div_eq_of_lt hremK, Nat.add_zero],
                  show (r + 1) % K = rem + 1 by rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hremK], show K - (rem + 1) = K - rem - 1 by omega]
              · have h1 : r + 1 = K * (q + 1) := (by rw [Nat.mul_add, Nat.mul_one]; omega)
                rw [show (r + 1) / K = q + 1 by rw [h1, Nat.mul_div_cancel_left _ (by omega : 0 < K)],
                  show (r + 1) % K = 0 by rw [h1, Nat.mul_mod_right], Nat.pow_zero, Nat.one_mul, Nat.sub_zero,
                  show rem + 1 = K by omega, show K - rem - 1 = 0 by omega, Nat.pow_zero, Nat.mul_one]
            calc balProd_s26 K M r * binCoeff M a = binCoeff M (q + 1) ^ rem * binCoeff M q ^ (K - rem - 1) * (binCoeff M a * binCoeff M q) := by unfold balProd_s26; dsimp only [q, rem] at hpow ⊢; rw [hpow]; ac_rfl
              _ ≤ binCoeff M (q + 1) ^ rem * binCoeff M q ^ (K - rem - 1) * (binCoeff M (a - 1) * binCoeff M (q + 1)) := Nat.mul_le_mul_left _ hlc
              _ = balProd_s26 K M (r + 1) * binCoeff M (a - 1) := by rw [hbal_r1, Nat.pow_succ]; ac_rfl
          have hq_r1 : (r + 1) / K = q ∨ (r + 1) / K = q + 1 := by
            by_cases hremK : rem + 1 < K
            · exact Or.inl (by rw [show r + 1 = K * q + (rem + 1) by omega, Nat.mul_add_div (by omega : 0 < K), Nat.div_eq_of_lt hremK, Nat.add_zero])
            · exact Or.inr (by rw [show r + 1 = K * (q + 1) by rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_div_cancel_left _ (by omega : 0 < K)])
          have hr1_le : r + 1 ≤ K * M := (by have h := Nat.mul_le_mul_left K (by omega : q + 1 ≤ M); rw [Nat.mul_add, Nat.mul_one] at h; omega)
          have hd' : (a - 1 - (r + 1) / K) + ((r + 1) / K - (a - 1)) ≤ d := by rcases hq_r1 with hq1 | hq1 <;> (rw [hq1]; dsimp only [q] at hd hgt ⊢; omega)
          have hih := ih (r + 1) (a - 1) hd' hr1_le (by omega)
          have ha1 : 1 ≤ a := Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans (Nat.le_add_left 2 q) hgt)
          rw [show r + 1 + (a - 1) = r + a by omega] at hih; exact Nat.le_trans hstep hih
        · by_cases hrem0 : rem = 0
          · by_cases haq_m1 : a + 1 = q
            · unfold balProd_s26
              have hsum : r + a = (K + 1) * a + K := by rw [show r = K * q by omega, ← haq_m1, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
              rw [show (r + a) / (K + 1) = a by rw [hsum, Nat.mul_add_div (by omega : 0 < K + 1), Nat.div_eq_of_lt (by omega : K < K + 1), Nat.add_zero],
                show (r + a) % (K + 1) = K by rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)],
                show r % K = 0 from hrem0, Nat.pow_zero, Nat.one_mul, Nat.sub_zero, show K + 1 - K = 1 by omega, Nat.pow_one, show a + 1 = r / K from haq_m1]
              exact Nat.le_of_eq (by ac_rfl)
            · have hqM : q ≤ M := Nat.le_of_mul_le_mul_left (by omega : K * q ≤ K * M) (by omega)
              have hlc := binCoeff_log_concave_s26 M q a (by omega) hqM
              have hr_pos : 1 ≤ r := (by have := Nat.mul_le_mul_left K (by omega : 1 ≤ q); omega)
              have h1_rm1 : r - 1 = K * (q - 1) + (K - 1) := by
                have : K * q = K * (q - 1) + K := by calc K * q = K * ((q - 1) + 1) := by congr 1; omega
                  _ = K * (q - 1) + K := by rw [Nat.mul_add, Nat.mul_one]
                omega
              have hq1 : (r - 1) / K = q - 1 := by rw [h1_rm1, Nat.mul_add_div (by omega : 0 < K), Nat.div_eq_of_lt (by omega : K - 1 < K), Nat.add_zero]
              have hbal_rm1 : balProd_s26 K M (r - 1) = binCoeff M q ^ (K - 1) * binCoeff M (q - 1) ^ 1 := by
                unfold balProd_s26; rw [hq1, show (r - 1) % K = K - 1 by rw [h1_rm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)], show q - 1 + 1 = q by omega, show K - (K - 1) = 1 by omega]
              have hstep : balProd_s26 K M r * binCoeff M a ≤ balProd_s26 K M (r - 1) * binCoeff M (a + 1) := by
                have hpow : binCoeff M q ^ K = binCoeff M q ^ (K - 1) * binCoeff M q := by conv => lhs; rw [show K = (K - 1) + 1 by omega, Nat.pow_succ]
                calc balProd_s26 K M r * binCoeff M a = binCoeff M q ^ (K - 1) * (binCoeff M q * binCoeff M a) := by unfold balProd_s26; rw [show r % K = 0 from hrem0, Nat.pow_zero, Nat.one_mul, Nat.sub_zero]; dsimp only [q] at hpow ⊢; rw [hpow]; ac_rfl
                  _ ≤ binCoeff M q ^ (K - 1) * (binCoeff M (q - 1) * binCoeff M (a + 1)) := Nat.mul_le_mul_left _ hlc
                  _ = balProd_s26 K M (r - 1) * binCoeff M (a + 1) := by rw [hbal_rm1, Nat.pow_one]; ac_rfl
              have hih := ih (r - 1) (a + 1) (by rw [hq1]; dsimp only [q] at hd hgt haq haq_m1 ⊢; omega) (by omega) (by omega)
              rw [show r - 1 + (a + 1) = r + a by omega] at hih; exact Nat.le_trans hstep hih
          · have hq1M : q + 1 ≤ M := Classical.byContradiction (fun hgtM => by have := Nat.mul_le_mul_left K (by omega : M ≤ q); omega)
            have hlc := binCoeff_log_concave_s26 M (q + 1) a (by omega) hq1M; have h1_rm1 : r - 1 = K * q + (rem - 1) := (by omega)
            have hq1 : (r - 1) / K = q := by rw [h1_rm1, Nat.mul_add_div (by omega : 0 < K), Nat.div_eq_of_lt (by omega : rem - 1 < K), Nat.add_zero]
            have hbal_rm1 : balProd_s26 K M (r - 1) = binCoeff M (q + 1) ^ (rem - 1) * binCoeff M q ^ (K - rem + 1) := by
              unfold balProd_s26; rw [hq1, show (r - 1) % K = rem - 1 by rw [h1_rm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)], show K - (rem - 1) = K - rem + 1 by omega]
            have hstep : balProd_s26 K M r * binCoeff M a ≤ balProd_s26 K M (r - 1) * binCoeff M (a + 1) := by
              have hpow : binCoeff M (q + 1) ^ rem = binCoeff M (q + 1) ^ (rem - 1) * binCoeff M (q + 1) := by conv => lhs; rw [show rem = (rem - 1) + 1 by omega, Nat.pow_succ]
              calc balProd_s26 K M r * binCoeff M a = binCoeff M (q + 1) ^ (rem - 1) * binCoeff M q ^ (K - rem) * (binCoeff M (q + 1) * binCoeff M a) := by unfold balProd_s26; dsimp only [q, rem] at hpow ⊢; rw [hpow]; ac_rfl
                _ ≤ binCoeff M (q + 1) ^ (rem - 1) * binCoeff M q ^ (K - rem) * (binCoeff M q * binCoeff M (a + 1)) := by rw [show q + 1 - 1 = q by omega] at hlc; exact Nat.mul_le_mul_left _ hlc
                _ = balProd_s26 K M (r - 1) * binCoeff M (a + 1) := by rw [hbal_rm1, Nat.pow_succ]; ac_rfl
            have hih := ih (r - 1) (a + 1) (by rw [hq1]; dsimp only [q] at hd hgt haq ⊢; omega) (by omega) (by omega)
            rw [show r - 1 + (a + 1) = r + a by omega] at hih; exact Nat.le_trans hstep hih

private theorem kblock_vandermonde_pigeonhole_s26 (K M : Nat) (hK : 1 ≤ K) :
    ∀ r ≤ K * M, binCoeff (K * M) r ≤ (M + 1) ^ K * balProd_s26 K M r := by
  induction K with
  | zero => omega
  | succ K ih =>
    intro r hr
    by_cases hK0 : K = 0
    · subst hK0; simp only [Nat.zero_add, Nat.one_mul, Nat.pow_one, balProd_s26, Nat.div_one, Nat.mod_one, Nat.pow_zero, Nat.sub_zero]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos M)
    · have hK1 : 1 ≤ K := (by omega); have hv := vandermonde_binCoeff (K * M) M r
      rw [show K * M + M = (K + 1) * M by rw [Nat.add_mul, Nat.one_mul]] at hv; rw [← hv]
      have hterm_le : ∀ r1 ≤ r, binCoeff (K * M) r1 * binCoeff M (r - r1) ≤ (M + 1) ^ K * balProd_s26 (K + 1) M r := by
        intro r1 hr1
        by_cases h1 : r1 ≤ K * M ∧ r - r1 ≤ M
        · have habs := balProd_mul_le_succ_s26 K M hK1 ((r - r1 - r1 / K) + (r1 / K - (r - r1))) r1 (r - r1) (Nat.le_refl _) h1.1 h1.2
          rw [show r1 + (r - r1) = r by omega] at habs
          calc binCoeff (K * M) r1 * binCoeff M (r - r1) ≤ ((M + 1) ^ K * balProd_s26 K M r1) * binCoeff M (r - r1) := Nat.mul_le_mul_right _ (ih hK1 r1 h1.1)
            _ = (M + 1) ^ K * (balProd_s26 K M r1 * binCoeff M (r - r1)) := by ac_rfl
            _ ≤ (M + 1) ^ K * balProd_s26 (K + 1) M r := Nat.mul_le_mul_left _ habs
        · by_cases hgt1 : K * M < r1
          · rw [binCoeff_of_lt_s26 (K * M) r1 hgt1]; simp
          · rw [binCoeff_of_lt_s26 M (r - r1) (by omega)]; simp
      let f : Nat → Nat := fun r1 => binCoeff (K * M) r1 * binCoeff M (r - r1)
      have hsum_le_filt := sum_filter_ge_of_zero_s26 (List.range (r + 1)) (fun r1 => decide (r - M ≤ r1)) f (fun x hx hnot => by
        have hxle : x ≤ r := (by have := List.mem_range.mp hx; omega); simp only [decide_eq_false_iff_not] at hnot
        dsimp [f]; rw [binCoeff_of_lt_s26 M (r - x) (by omega)]; simp)
      have hfilt_len : ((List.range (r + 1)).filter (fun r1 => decide (r - M ≤ r1))).length ≤ M + 1 := by
        have hle := nodup_length_le_of_subset_s26 ((List.range (r + 1)).filter (fun r1 => decide (r - M ≤ r1))) ((List.range (M + 1)).map (fun j => r - M + j)) ((List.nodup_range _).filter _) (fun x hx => by
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx; exact List.mem_map.mpr ⟨x - (r - M), List.mem_range.mpr (by omega), by omega⟩)
        simpa using hle
      have hle_const := list_sum_map_le_s26 ((List.range (r + 1)).filter (fun r1 => decide (r - M ≤ r1))) f (fun _ => (M + 1) ^ K * balProd_s26 (K + 1) M r) (fun x hx => hterm_le x (by have := List.mem_range.mp (List.mem_filter.mp hx).1; omega))
      rw [list_sum_map_const_s26] at hle_const
      calc ((List.range (r + 1)).map f).sum ≤ ((List.range (r + 1)).filter (fun r1 => decide (r - M ≤ r1))).length * ((M + 1) ^ K * balProd_s26 (K + 1) M r) := Nat.le_trans hsum_le_filt hle_const
        _ ≤ (M + 1) * ((M + 1) ^ K * balProd_s26 (K + 1) M r) := Nat.mul_le_mul_right _ hfilt_len
        _ = (M + 1) ^ (K + 1) * balProd_s26 (K + 1) M r := by rw [Nat.pow_succ]; ac_rfl

private theorem blockTargetWeight_prod_eq_balProd_s26 (K M r_main : Nat) (hK : 4 ≤ K) :
    natProd_s26 ((List.range K).map (fun j => binCoeff M (blockTargetWeight K r_main j))) = balProd_s26 K M r_main := by
  let q := r_main / K; let rem := r_main % K
  have hgen : ∀ (l : List Nat), (∀ j ∈ l, blockTargetWeight K r_main j = q ∨ blockTargetWeight K r_main j = q + 1) →
      let c1 := (l.filter (fun j => decide (blockTargetWeight K r_main j = q + 1))).length
      natProd_s26 (l.map (fun j => binCoeff M (blockTargetWeight K r_main j))) = binCoeff M (q + 1) ^ c1 * binCoeff M q ^ (l.length - c1) ∧
      (l.map (blockTargetWeight K r_main)).sum = l.length * q + c1 := by
    intro l; induction l with
    | nil => intro _; simp [natProd_s26]
    | cons a rest ih =>
      intro hall; have hih := ih (fun j hj => hall j (by simp [hj]))
      have hc1_le := List.length_filter_le (fun j => decide (blockTargetWeight K r_main j = q + 1)) rest
      let c1 := (rest.filter (fun j => decide (blockTargetWeight K r_main j = q + 1))).length
      rcases hall a (by simp) with ha0 | ha1
      · simp only [List.map_cons, natProd_s26, List.sum_cons, List.filter_cons, List.length_cons, decide_eq_false (by rw [ha0]; omega : blockTargetWeight K r_main a ≠ q + 1), Bool.false_eq_true, ↓reduceIte]
        rw [ha0, hih.1, hih.2]; change binCoeff M q * (binCoeff M (q + 1) ^ c1 * binCoeff M q ^ (rest.length - c1)) = _ ∧ q + (rest.length * q + c1) = _
        rw [show rest.length + 1 - c1 = (rest.length - c1) + 1 by omega, Nat.pow_succ, Nat.add_mul, Nat.one_mul]; exact ⟨by ac_rfl, by omega⟩
      · simp only [List.map_cons, natProd_s26, List.sum_cons, List.filter_cons, List.length_cons, decide_eq_true ha1, ↓reduceIte]
        rw [ha1, hih.1, hih.2]; change binCoeff M (q + 1) * (binCoeff M (q + 1) ^ c1 * binCoeff M q ^ (rest.length - c1)) = _ ∧ q + 1 + (rest.length * q + c1) = _
        rw [show rest.length + 1 - (c1 + 1) = rest.length - c1 by omega, Nat.pow_succ, Nat.add_mul, Nat.one_mul]; exact ⟨by ac_rfl, by omega⟩
  have hg := hgen (List.range K) (fun j _ => by have := blockTargetWeight_bounds_s26 K r_main j hK; dsimp [q]; omega)
  have hsum := blockTargetWeight_total_sum_s26 K r_main hK; have hdiv := Nat.div_add_mod r_main K; rw [List.length_range] at hg
  rw [hg.1, show ((List.range K).filter (fun j => decide (blockTargetWeight K r_main j = q + 1))).length = rem by dsimp [q, rem] at hg ⊢; omega]; rfl

private theorem cauchy_schwarz_nat_s26 {α : Type _} (l : List α) (f : α → Nat) :
    (l.map f).sum * (l.map f).sum ≤ l.length * (l.map (fun x => f x * f x)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]; let S := (rest.map f).sum; let Q := (rest.map (fun x => f x * f x)).sum
    have hcross : 2 * (f a * S) ≤ rest.length * (f a * f a) + Q := by
      have hgen : ∀ (xs : List α), 2 * (f a * (xs.map f).sum) ≤ xs.length * (f a * f a) + (xs.map (fun x => f x * f x)).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h2ab : 2 * (f a * f b) ≤ f a * f a + f b * f b := by
            have hsq := int_sq_nonneg_s26 ((f a : Int) - (f b : Int)); rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (f b : Int) (f a : Int)] at hsq
            exact Int.ofNat_le.mp (by push_cast; omega)
          rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
      exact hgen rest
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    change f a * f a + f a * S + (S * f a + S * S) ≤ (rest.length * (f a * f a) + rest.length * Q) + (f a * f a + Q)
    rw [Nat.mul_comm S (f a)]; dsimp only [S, Q] at hcross ⊢; omega

private def cartesianConcat_s26 : List (List (List Bool)) → List (List Bool)
  | [] => [[]]
  | B :: rest => B.flatMap (fun u => (cartesianConcat_s26 rest).map (u ++ ·))

private theorem cartesianConcat_length_s26 (Bs : List (List (List Bool))) :
    (cartesianConcat_s26 Bs).length = natProd_s26 (Bs.map List.length) := by
  induction Bs with
  | nil => rfl
  | cons B rest ih =>
    simp only [cartesianConcat_s26, length_flatMap_s26, List.map_cons, natProd_s26]
    rw [List.map_congr_left (fun _ _ => by simp : ∀ u ∈ B, ((cartesianConcat_s26 rest).map (u ++ ·)).length = (cartesianConcat_s26 rest).length), list_sum_map_const_s26, ih]

private theorem cartesianConcat_nodup_s26 (Bs : List (List (List Bool))) (lens : List Nat)
    (hlen : Bs.length = lens.length) (hnd : ∀ B ∈ Bs, B.Nodup)
    (hunif : ∀ i (hi : i < Bs.length), ∀ u ∈ Bs[i], u.length = lens[i]'(by omega)) : (cartesianConcat_s26 Bs).Nodup := by
  induction Bs generalizing lens with
  | nil => simp [cartesianConcat_s26]
  | cons B rest ih =>
    cases lens with
    | nil => simp at hlen
    | cons m lrest =>
      simp only [cartesianConcat_s26]
      have hnd_rest := ih lrest (by simpa using hlen) (fun B' hB' => hnd B' (by simp [hB'])) (fun i hi u hu => hunif (i + 1) (by simpa using hi) u (by simpa using hu))
      apply nodup_flatMap_s26 B _ (hnd B (by simp)) (fun u _ => nodup_map_inj_s26 (u ++ ·) _ hnd_rest (fun _ _ _ _ h => List.append_cancel_left h))
      intro u hu v hv hne x hx hy; rcases List.mem_map.mp hx with ⟨r1, _, rfl⟩; rcases List.mem_map.mp hy with ⟨r2, _, heq⟩
      have hul : u.length = m := hunif 0 (by simp) u (by simpa using hu); have hvl : v.length = m := hunif 0 (by simp) v (by simpa using hv)
      have htake := congrArg (List.take m) heq
      rw [take_append_of_le_s26 v r2 (by omega), take_append_of_le_s26 u r1 (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htake
      exact hne htake.symm

private theorem cartesianConcat_mem_extract_s26 (Bs : List (List (List Bool))) (M : Nat) :
    ∀ W ∈ cartesianConcat_s26 Bs, (∀ B ∈ Bs, ∀ u ∈ B, u.length = M) →
      W.length = Bs.length * M ∧ (∀ j (hj : j < Bs.length), (W.drop (j * M)).take M ∈ Bs[j]) := by
  induction Bs with
  | nil => intro W hW _; simp only [cartesianConcat_s26, List.mem_singleton] at hW; subst hW; exact ⟨by simp, fun j hj => by simp at hj⟩
  | cons B rest ih =>
    intro W hW hunif; rcases List.mem_flatMap.mp hW with ⟨u, hu, hW'⟩; rcases List.mem_map.mp hW' with ⟨Wrest, hWrest, rfl⟩
    have hul : u.length = M := hunif B (by simp) u hu
    obtain ⟨hWrest_len, hWrest_blk⟩ := ih Wrest hWrest (fun B' hB' => hunif B' (by simp [hB']))
    refine ⟨by simp [List.length_append, hul, hWrest_len, Nat.succ_mul]; omega, fun j hj => ?_⟩
    cases j with
    | zero => rw [Nat.zero_mul, List.drop_zero, take_append_of_le_s26 u Wrest (by omega), List.take_of_length_le (by omega)]; exact hu
    | succ j' =>
      rw [drop_append_of_ge_s26 u Wrest (by rw [Nat.succ_mul]; omega), hul, show (j' + 1) * M - M = j' * M by rw [Nat.succ_mul]; omega]
      simpa using hWrest_blk j' (by simpa using hj)

private theorem periodic_words_card_le_s26 (N : Nat) :
    ((allBoolLists N).filter (fun W => !isPrimitiveWordBool W)).length ≤ N * 2 ^ (N / 2) := by
  let recWord : Nat → List Bool → List Bool := fun p u => (List.range N).map (fun i => u.getD (i % p) false)
  let cand : List (List Bool) := (List.range (N / 2)).flatMap fun k => (allBoolLists (k + 1)).map (recWord (k + 1))
  have hsub : ∀ W ∈ (allBoolLists N).filter (fun W => !isPrimitiveWordBool W), W ∈ cand := by
    intro W hW; simp only [List.mem_filter, allBoolLists_mem_iff_s26, Bool.not_eq_true'] at hW; obtain ⟨hWlen, hnotp⟩ := hW
    have hex : ∃ p, 1 ≤ p ∧ p < N ∧ rotL p W = W := Classical.byContradiction fun hno =>
      Bool.noConfusion (hnotp ▸ (isPrimitiveWordBool_iff W).mpr (fun p hp1 hpN hEq => hno ⟨p, hp1, by omega, hEq⟩))
    obtain ⟨p0, hp01, hp0N, hrot0⟩ := hex
    obtain ⟨p, hp1, hp_half, hrot⟩ : ∃ p, 1 ≤ p ∧ p ≤ N / 2 ∧ rotL p W = W := by
      by_cases hle : 2 * p0 ≤ N
      · exact ⟨p0, hp01, by omega, hrot0⟩
      · refine ⟨N - p0, by omega, by omega, ?_⟩
        have hadd := rotL_add (N - p0) p0 W; rw [hrot0, show p0 + (N - p0) = W.length by omega] at hadd
        have hfull : rotL W.length W = W := by rw [← rotL_mod, Nat.mod_self, rotL_zero]
        rwa [hfull] at hadd
    have hper : ∀ n i, i ≤ n → (hiN : i < N) → W[i]'(by omega) = W[i % p]'(by have := Nat.mod_lt i (by omega : 0 < p); omega) := by
      intro n; induction n with
      | zero => intro i hin _; have hi0 : i = 0 := (by omega); subst hi0; simp
      | succ n ih =>
        intro i hin hiN
        by_cases hip : i < p
        · congr 1; exact (Nat.mod_eq_of_lt hip).symm
        · have hge := rotL_getElem p W (i - p) (by rw [rotL_length]; omega)
          have h1 : W[i - p]'(by omega) = W[i]'(by omega) := by
            rw [show W[i - p]'(by omega) = (rotL p W)[i - p]'(by rw [rotL_length]; omega) by simp [hrot], hge]
            congr 1; rw [show p + (i - p) = i by omega]; exact Nat.mod_eq_of_lt (by omega)
          have hmodp : (i - p) % p = i % p := by have := Nat.add_mod_right (i - p) p; rw [show i - p + p = i by omega] at this; exact this.symm
          rw [← h1, ih (i - p) (by omega) (by omega)]; congr 1
    apply List.mem_flatMap.mpr; refine ⟨p - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨W.take p, (allBoolLists_mem_iff_s26 (p - 1 + 1) _).mpr (by simp [hWlen]; omega), ?_⟩⟩
    apply List.ext_getElem
    · simp [recWord, hWlen]
    · intro i hi1 _; have hiN : i < N := (by omega); have hmod_lt : i % p < p := Nat.mod_lt i (by omega)
      simp only [recWord, show p - 1 + 1 = p by omega, List.getElem_map, List.getElem_range]
      rw [getD_eq_getElem_s26 _ _ _ (by simp [hWlen]; omega), List.getElem_take, ← hper i i (Nat.le_refl i) hiN]
  have hle := nodup_length_le_of_subset_s26 _ cand ((allBoolLists_nodup_s26 N).filter _) hsub
  have hcand_le : cand.length ≤ N * 2 ^ (N / 2) := by
    rw [length_flatMap_s26]
    have hmap_le := list_sum_map_le_s26 (List.range (N / 2)) (fun k => ((allBoolLists (k + 1)).map (recWord (k + 1))).length) (fun _ => 2 ^ (N / 2))
      (fun k hk => by dsimp only; rw [List.length_map, allBoolLists_length_s26]; exact Nat.pow_le_pow_right (by decide) (by have := List.mem_range.mp hk; omega))
    rw [list_sum_map_const_s26, List.length_range] at hmap_le; have := Nat.mul_le_mul_right (2 ^ (N / 2)) (by omega : N / 2 ≤ N); omega
  exact Nat.le_trans hle hcand_le

private theorem binCoeff_crit_lb_s26 (N r : Nat) (hlo : N < 2 * r) (hhi : 3 * r < 2 * N) :
    3 ^ N ≤ (N + 1) * 2 ^ ((2 * N + 1) / 3) * binCoeff N r := by
  have hrange_succ : ∀ m, List.range (m + 1) = 0 :: (List.range m).map (· + 1) := fun m => List.ext_getElem (by simp) (fun i _ _ => by cases i <;> simp)
  have hbinom3 : ∀ n, ((List.range (n + 1)).map (fun k => binCoeff n k * 2 ^ k)).sum = 3 ^ n := by
    intro n; induction n with
    | zero => decide
    | succ n ih =>
      have hsplit : ((List.range (n + 2)).map (fun k => binCoeff (n + 1) k * 2 ^ k)).sum =
          ((List.range (n + 1)).map (fun k => binCoeff n k * 2 ^ k)).sum + 2 * ((List.range (n + 1)).map (fun k => binCoeff n k * 2 ^ k)).sum := by
        rw [hrange_succ (n + 1), List.map_cons, List.sum_cons, List.map_map]
        rw [List.map_congr_left (fun k _ => by simp only [Function.comp_def, binCoeff, Nat.add_mul, Nat.pow_succ]; ac_rfl : ∀ k ∈ List.range (n + 1), ((fun k => binCoeff (n + 1) k * 2 ^ k) ∘ (· + 1)) k = 2 * (binCoeff n k * 2 ^ k) + binCoeff n (k + 1) * 2 ^ (k + 1))]
        rw [list_sum_map_add_s26, ← list_sum_map_mul_left_s26]
        have hshift : 1 + ((List.range (n + 1)).map (fun k => binCoeff n (k + 1) * 2 ^ (k + 1))).sum = ((List.range (n + 1)).map (fun k => binCoeff n k * 2 ^ k)).sum := by
          conv => lhs; rw [List.range_succ, List.map_append, nat_sum_append_s26]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, binCoeff_of_lt_s26 n (n + 1) (by omega), Nat.zero_mul]
          conv => rhs; rw [hrange_succ n, List.map_cons, List.sum_cons, List.map_map]
          simp only [binCoeff_zero_s26, Nat.pow_zero, Nat.mul_one, Function.comp_def]
        rw [binCoeff_zero_s26, Nat.pow_zero, Nat.mul_one]; omega
      rw [hsplit, ih, Nat.pow_succ]; omega
  let T : Nat → Nat := fun k => binCoeff N k * 2 ^ k; let ks := (2 * N + 1) / 3
  have hT_inc : ∀ k < ks, T k ≤ T (k + 1) := by
    intro k hk; have hmul : (k + 1) * T k ≤ (k + 1) * T (k + 1) := by
      calc (k + 1) * (binCoeff N k * 2 ^ k) ≤ (2 * (N - k)) * (binCoeff N k * 2 ^ k) := Nat.mul_le_mul_right _ (by dsimp [ks] at hk; omega)
        _ = ((N - k) * binCoeff N k) * (2 ^ k * 2) := by ac_rfl
        _ = ((k + 1) * binCoeff N (k + 1)) * 2 ^ (k + 1) := by rw [← binCoeff_step_s26 N k (by dsimp [ks] at hk; omega), Nat.pow_succ]
        _ = (k + 1) * (binCoeff N (k + 1) * 2 ^ (k + 1)) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hT_dec : ∀ k, ks ≤ k → k < N → T (k + 1) ≤ T k := by
    intro k hk hkN; have hmul : (k + 1) * T (k + 1) ≤ (k + 1) * T k := by
      calc (k + 1) * (binCoeff N (k + 1) * 2 ^ (k + 1)) = ((k + 1) * binCoeff N (k + 1)) * (2 ^ k * 2) := by rw [Nat.pow_succ]; ac_rfl
        _ = (2 * (N - k)) * (binCoeff N k * 2 ^ k) := by rw [binCoeff_step_s26 N k hkN]; ac_rfl
        _ ≤ (k + 1) * (binCoeff N k * 2 ^ k) := Nat.mul_le_mul_right _ (by dsimp [ks] at hk; omega)
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hT_max : ∀ k ≤ N, T k ≤ T ks := by
    intro k hkN; by_cases hle : k ≤ ks
    · have hup : ∀ d, k + d ≤ ks → T k ≤ T (k + d) := fun d => by induction d with | zero => intro _; exact Nat.le_refl _ | succ d ihd => intro hd; exact Nat.le_trans (ihd (by omega)) (hT_inc (k + d) (by omega))
      have := hup (ks - k) (by omega); rwa [show k + (ks - k) = ks by omega] at this
    · have hdn : ∀ d, ks + d ≤ N → T (ks + d) ≤ T ks := fun d => by induction d with | zero => intro _; exact Nat.le_refl _ | succ d ihd => intro hd; exact Nat.le_trans (hT_dec (ks + d) (by omega) (by omega)) (ihd (by omega))
      have := hdn (k - ks) (by omega); rwa [show ks + (k - ks) = k by omega] at this
  have hsum_le : 3 ^ N ≤ (N + 1) * T ks := by
    rw [← hbinom3 N]; have hle := list_sum_map_le_s26 (List.range (N + 1)) T (fun _ => T ks) (fun k hk => hT_max k (by have := List.mem_range.mp hk; omega))
    rwa [list_sum_map_const_s26, List.length_range] at hle
  have hC_dec : ∀ k, N < 2 * k → k < N → binCoeff N (k + 1) ≤ binCoeff N k := fun k hk hkN =>
    Nat.le_of_mul_le_mul_left (by rw [binCoeff_step_s26 N k hkN]; exact Nat.mul_le_mul_right _ (by omega) : (k + 1) * binCoeff N (k + 1) ≤ (k + 1) * binCoeff N k) (by omega)
  have hC_le : binCoeff N ks ≤ binCoeff N r := by
    have hdn : ∀ d, r + d ≤ N → binCoeff N (r + d) ≤ binCoeff N r := fun d => by induction d with | zero => intro _; exact Nat.le_refl _ | succ d ihd => intro hd; exact Nat.le_trans (hC_dec (r + d) (by omega) (by omega)) (ihd (by omega))
    have := hdn (ks - r) (by dsimp [ks]; omega); rwa [show r + (ks - r) = ks by dsimp [ks]; omega] at this
  calc 3 ^ N ≤ (N + 1) * (binCoeff N ks * 2 ^ ks) := hsum_le
    _ = (N + 1) * 2 ^ ks * binCoeff N ks := by ac_rfl
    _ ≤ (N + 1) * 2 ^ ks * binCoeff N r := Nat.mul_le_mul_left _ hC_le

private theorem pow2_19_le_pow3_12_s26 (q : Nat) : 2 ^ (19 * q) ≤ 3 ^ (12 * q) := by
  rw [Nat.pow_mul, Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide : 2 ^ 19 ≤ 3 ^ 12) q

private theorem bitLen_le_cbrt_s26 (N : Nat) (hK : 30 ≤ natCbrt N) : bitLen N ≤ natCbrt N := by
  let K := natCbrt N; have hcub_lt : ∀ k, 14 ≤ k → (k + 1) ^ 3 < 2 ^ k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk14 : k = 13
      · subst hk14; decide
      · have hih := ih (by omega)
        have hstep : (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
          have h1 : (k + 2) ^ 3 = (k + 1) ^ 3 + 3 * (k + 1) ^ 2 + 3 * (k + 1) + 1 := by
            rw [show k + 2 = (k + 1) + 1 by omega]; generalize k + 1 = m
            rw [Nat.pow_succ, Nat.pow_two, Nat.pow_succ, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.mul_one, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
          have h2 : 4 * (k + 1) ^ 2 ≤ (k + 1) ^ 3 := by rw [Nat.pow_succ (k + 1) 2, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
          have h3 : 3 * (k + 1) + 1 ≤ (k + 1) ^ 2 := by rw [Nat.pow_two]; have := Nat.mul_le_mul_right (k + 1) (by omega : 4 ≤ k + 1); omega
          omega
        rw [show k + 1 + 1 = k + 2 by omega, Nat.pow_succ 2 k]; omega
  have hN_lt_pow : N < 2 ^ K := Nat.lt_trans (natCbrt_spec N).2 (hcub_lt K (by omega))
  have hN1 : 1 ≤ N := (by have hsp : K ^ 3 ≤ N := (natCbrt_spec N).1; have : 0 < K ^ 3 := Nat.pow_pos (by dsimp [K]; omega); omega)
  have hbl := (bitLen_spec N).2 hN1
  apply Classical.byContradiction; intro hgt; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp [K] at hgt ⊢; omega : K ≤ bitLen N - 1); omega

private theorem sum_group_by_take_s26 (L : Nat) (w : List Bool → Nat) (xs : List (List Bool))
    (hall : ∀ u ∈ xs, u.take L ∈ allBoolLists L) :
    (xs.map (fun u => w (u.take L))).sum = ((allBoolLists L).map (fun p => (xs.filter (fun u => decide (u.take L = p))).length * w p)).sum := by
  induction xs with
  | nil => simp [list_sum_map_const_s26]
  | cons u rest ih =>
    have hih := ih (fun v hv => hall v (by simp [hv]))
    have hmap : (allBoolLists L).map (fun p => ((u :: rest).filter (fun v => decide (v.take L = p))).length * w p) =
        (allBoolLists L).map (fun p => (if u.take L = p then w p else 0) + (rest.filter (fun v => decide (v.take L = p))).length * w p) :=
      List.map_congr_left fun p _ => by simp only [List.filter_cons]; by_cases heq : u.take L = p <;> simp [heq, Nat.add_mul] <;> omega
    rw [hmap, list_sum_map_add_s26, ← hih, List.map_cons, List.sum_cons]
    have hind : ∀ (ps : List (List Bool)), ps.Nodup → u.take L ∈ ps → (ps.map (fun p => if u.take L = p then w p else 0)).sum = w (u.take L) := by
      intro ps; induction ps with
      | nil => intro _ h; cases h
      | cons p restp ihp =>
        intro hnd hmem; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with hEq | hIn
        · rw [hEq]; simp only [↓reduceIte]
          rw [List.map_congr_left (fun q hq => by simp [show p ≠ q from fun h => hnd.1 (h ▸ hq)] : ∀ q ∈ restp, (if p = q then w q else 0) = 0), list_sum_map_const_s26]; simp
        · simp only [show u.take L ≠ p from fun h => hnd.1 (h ▸ hIn), ↓reduceIte, Nat.zero_add]; exact ihp hnd.2 hIn
    rw [hind (allBoolLists L) (allBoolLists_nodup_s26 L) (hall u (by simp))]

/-- **Stretched-Exponential Cardinality Lower Bound (`familyC_card_lower_bound`, Tier 1, `(d)`/`(b)` pillar)**:
    For all `N ≥ 27,000` (`natCbrt N ≥ 30`) and all `r` on the critical strip
    `3^r < 2^N ∧ N < 2 * r` (covering the tight critical line `3^r < 2^N < 2 * 3^r`),
    `binCoeff N r ≤ ((allBoolLists N).filter (inFamilyCBool N r)).length * 2 ^ ((natCbrt N + 1) * bitLen N + 11 * natCbrt N)`. -/
theorem familyC_card_lower_bound (N r : Nat) (hN : 27000 ≤ N)
    (h3lt2 : 3 ^ r < 2 ^ N) (h2r : N < 2 * r) :
    binCoeff N r ≤
      ((allBoolLists N).filter (inFamilyCBool N r)).length *
        2 ^ ((natCbrt N + 1) * bitLen N + 11 * natCbrt N) := by
  let K := natCbrt N; let M := N / K; let R := N % K; let L := 9 * K
  have hK30 : 30 ≤ K := Classical.byContradiction fun hlt => by
    have hsp := natCbrt_spec N; have hcub := Nat.pow_le_pow_left (by omega : K + 1 ≤ 30) 3
    have h27 : 30 ^ 3 = 27000 := (by decide); dsimp only [K] at hcub ⊢; omega
  have hN_eq : K * M + R = N := Nat.div_add_mod N K; have hR_lt : R < K := Nat.mod_lt N (by omega)
  have hM_ge : K * K ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (by rw [Nat.mul_comm]; have hsp := (natCbrt_spec N).1; rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc] at hsp; exact hsp)
  have hLM : L ≤ M := (by have := Nat.mul_le_mul_right K (by omega : 9 ≤ K); dsimp [L]; omega)
  have hM2 : 2 ≤ M := (by have := Nat.mul_le_mul hK30 hK30; omega)
  have hr3_lt_2N : 3 * r < 2 * N := Classical.byContradiction fun hge => by
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 * N ≤ 3 * r)
    have h2 : 2 ^ (3 * r) < 3 ^ (2 * r) := by rw [Nat.pow_mul, Nat.pow_mul]; exact nat_pow_lt_pow_left_s26 (by decide : 2 ^ 3 < 3 ^ 2) (by omega)
    have h3 : 3 ^ (2 * r) < 2 ^ (2 * N) := by rw [Nat.mul_comm 2 r, Nat.pow_mul, Nat.mul_comm 2 N, Nat.pow_mul, Nat.pow_two, Nat.pow_two]; exact Nat.mul_lt_mul_of_lt_of_lt h3lt2 h3lt2
    omega
  have hex_tail : ∃ r_tail ≤ R, r_tail ≤ r ∧ r - r_tail ≤ K * M ∧ binCoeff N r ≤ (R + 1) * (binCoeff (K * M) (r - r_tail) * binCoeff R r_tail) := by
    have hv := vandermonde_binCoeff (K * M) R r; rw [hN_eq] at hv; let g : Nat → Nat := fun rt => binCoeff (K * M) (r - rt) * binCoeff R rt
    have hmax_ex : ∀ (l : List Nat), l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, g x ≤ g m := by
      intro l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons a rest ih =>
        intro _; cases rest with
        | nil => exact ⟨a, by simp, fun x hx => by simp at hx; subst hx; exact Nat.le_refl _⟩
        | cons b bs =>
          obtain ⟨m, hm, hmax⟩ := ih (by simp)
          by_cases hga : g m ≤ g a
          · exact ⟨a, by simp, fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ Nat.le_refl _) (fun hxr => Nat.le_trans (hmax x hxr) hga)⟩
          · exact ⟨m, by simp [hm], fun x hx => (List.mem_cons.mp hx).elim (fun h => by subst h; omega) (fun hxr => hmax x hxr)⟩
    let m_lim := if r ≤ R then r else R
    obtain ⟨rt0, hrt0_mem, hrt0_max⟩ := hmax_ex (List.range (m_lim + 1)) (by simp)
    have hrt0_le : rt0 ≤ R ∧ rt0 ≤ r := (by have := List.mem_range.mp hrt0_mem; dsimp only [m_lim] at this; split at this <;> omega)
    have hbound : binCoeff N r ≤ (R + 1) * g rt0 := by
      rw [← hv]
      have hfilt := sum_filter_ge_of_zero_s26 (List.range (r + 1)) (fun r1 => decide (r - R ≤ r1)) (fun r1 => binCoeff (K * M) r1 * binCoeff R (r - r1))
        (fun x hx hnot => by have hxle : x ≤ r := (by have := List.mem_range.mp hx; omega); simp only [decide_eq_false_iff_not] at hnot; dsimp only; rw [binCoeff_of_lt_s26 R (r - x) (by omega)]; simp)
      have hterm : ∀ r1 ∈ (List.range (r + 1)).filter (fun r1 => decide (r - R ≤ r1)), binCoeff (K * M) r1 * binCoeff R (r - r1) ≤ g rt0 := by
        intro r1 hr1; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hr1
        have hm := hrt0_max (r - r1) (List.mem_range.mpr (by dsimp only [m_lim]; split <;> omega))
        dsimp [g] at hm; rwa [show r - (r - r1) = r1 by omega] at hm
      have hlen_le : ((List.range (r + 1)).filter (fun r1 => decide (r - R ≤ r1))).length ≤ R + 1 := by
        have hle := nodup_length_le_of_subset_s26 ((List.range (r + 1)).filter (fun r1 => decide (r - R ≤ r1))) ((List.range (R + 1)).map (fun j => r - R + j)) ((List.nodup_range _).filter _) (fun x hx => by
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx; exact List.mem_map.mpr ⟨x - (r - R), List.mem_range.mpr (by omega), by omega⟩)
        simpa using hle
      have hle_c := list_sum_map_le_s26 _ _ (fun _ => g rt0) hterm; rw [list_sum_map_const_s26] at hle_c
      exact Nat.le_trans (Nat.le_trans hfilt hle_c) (Nat.mul_le_mul_right _ hlen_le)
    by_cases hrm_le : r - rt0 ≤ K * M
    · exact ⟨rt0, hrt0_le.1, hrt0_le.2, hrm_le, hbound⟩
    · have hg0 : g rt0 = 0 := by dsimp [g]; rw [binCoeff_of_lt_s26 (K * M) (r - rt0) (by omega)]; simp
      have hpos : 0 < binCoeff N r := Classical.byContradiction fun h0 => by
        have hlb := binCoeff_crit_lb_s26 N r h2r hr3_lt_2N; have := Nat.pow_pos (a := 3) (n := N) (by decide)
        rw [show binCoeff N r = 0 by omega, Nat.mul_zero] at hlb; omega
      rw [hg0, Nat.mul_zero] at hbound; omega
  obtain ⟨r_tail, hrt_R, hrt_r, hrm_KM, hvand_tail⟩ := hex_tail; let r_main := r - r_tail
  let a : Nat → Nat := blockTargetWeight K r_main; let C : Nat → List (List Bool) := fun j => (fixedWeightWords M (a j)).filter (isCorridorWordBool M (a j))
  have ha01 : a 0 = a 1 := blockTargetWeight_eq_01_s26 K r_main
  have ha_le_M : ∀ j < K, a j ≤ M := fun j _ => by
    have hb := blockTargetWeight_bounds_s26 K r_main j (by omega)
    by_cases hfull : r_main = K * M
    · dsimp [a, blockTargetWeight]; rw [hfull, Nat.mul_div_cancel_left _ (by omega : 0 < K), Nat.mul_mod_right]; simp
    · have := (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr (by rw [Nat.mul_comm]; omega : r_main < M * K); dsimp only [a]; omega
  have hC_ge : ∀ j < K, binCoeff M (a j) ≤ 2 * (C j).length := fun j hj => corridor_words_card_ge_half M (a j) hM2 (ha_le_M j hj)
  let sharedPairs : List (List Bool) := (C 0).flatMap fun u0 => ((C 0).filter (fun u1 => decide (u0.take L = u1.take L))).map (fun u1 => u0 ++ u1)
  have hshared_len : ∀ p ∈ sharedPairs, p.length = 2 * M := by
    intro p hp; rcases List.mem_flatMap.mp hp with ⟨u0, hu0, hp'⟩; rcases List.mem_map.mp hp' with ⟨u1, hu1, rfl⟩
    have h0 := ((fixedWeightWords_mem_iff_s26 _ _ _).mp (List.mem_filter.mp hu0).1).1
    have h1 := ((fixedWeightWords_mem_iff_s26 _ _ _).mp (List.mem_filter.mp (List.mem_filter.mp hu1).1).1).1; simp [List.length_append, h0, h1]; omega
  have hshared_nd : sharedPairs.Nodup := nodup_flatMap_s26 (C 0) _ ((fixedWeightWords_nodup_s26 _ _).filter _)
    (fun u0 _ => nodup_map_inj_s26 (u0 ++ ·) _ (((fixedWeightWords_nodup_s26 _ _).filter _).filter _) (fun _ _ _ _ h => List.append_cancel_left h))
    (fun u0 hu0 v0 hv0 hne _ hx hy => by
      rcases List.mem_map.mp hx with ⟨u1, _, rfl⟩; rcases List.mem_map.mp hy with ⟨v1, _, heq⟩
      have hu0l := ((fixedWeightWords_mem_iff_s26 _ _ _).mp (List.mem_filter.mp hu0).1).1
      have hv0l := ((fixedWeightWords_mem_iff_s26 _ _ _).mp (List.mem_filter.mp hv0).1).1
      have htake := congrArg (List.take M) heq
      rw [take_append_of_le_s26 v0 v1 (by omega), take_append_of_le_s26 u0 u1 (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htake
      exact hne htake.symm)
  have hshared_cs : (C 0).length * (C 0).length ≤ 2 ^ L * sharedPairs.length := by
    let cnt : List Bool → Nat := fun p => ((C 0).filter (fun u => decide (u.take L = p))).length
    have hallL : ∀ u ∈ C 0, u.take L ∈ allBoolLists L := fun u hu => (allBoolLists_mem_iff_s26 L _).mpr (by simp [((fixedWeightWords_mem_iff_s26 _ _ _).mp (List.mem_filter.mp hu).1).1]; omega)
    have hsum_cnt : ((allBoolLists L).map cnt).sum = (C 0).length := by
      have h1 := sum_group_by_take_s26 L (fun _ => 1) (C 0) hallL; rw [list_sum_map_const_s26, Nat.mul_one] at h1
      rw [h1]; exact congrArg List.sum (List.map_congr_left fun p _ => by simp [cnt])
    have hsum_sq : sharedPairs.length = ((allBoolLists L).map (fun p => cnt p * cnt p)).sum := by
      rw [length_flatMap_s26, show ((C 0).map (fun u0 => (((C 0).filter (fun u1 => decide (u0.take L = u1.take L))).map (u0 ++ ·)).length)).sum =
        ((C 0).map (fun u0 => cnt (u0.take L))).sum from congrArg List.sum (List.map_congr_left fun u0 _ => by rw [List.length_map]; dsimp [cnt]; congr 1; exact List.filter_congr (fun _ _ => by simp [eq_comm]))]
      exact sum_group_by_take_s26 L cnt (C 0) hallL
    have hcs := cauchy_schwarz_nat_s26 (allBoolLists L) cnt; rwa [hsum_cnt, allBoolLists_length_s26, ← hsum_sq] at hcs
  let restBlocks := (List.range (K - 2)).map (fun i => C (i + 2))
  let preMain := sharedPairs.flatMap (fun p => (cartesianConcat_s26 restBlocks).map (p ++ ·))
  let preFamily := preMain.flatMap (fun u => (fixedWeightWords R r_tail).map (u ++ ·))
  have hrest_nd : (cartesianConcat_s26 restBlocks).Nodup := cartesianConcat_nodup_s26 restBlocks (List.replicate (K - 2) M) (by simp [restBlocks])
    (fun B hB => by rcases List.mem_map.mp hB with ⟨i, _, rfl⟩; exact (fixedWeightWords_nodup_s26 _ _).filter _)
    (fun i hi u hu => by simp only [restBlocks, List.getElem_map, List.getElem_range] at hu; simp only [List.getElem_replicate]; exact ((fixedWeightWords_mem_iff_s26 _ _ _).mp (List.mem_filter.mp hu).1).1)
  have hpreMain_nd : preMain.Nodup := nodup_flatMap_s26 sharedPairs _ hshared_nd
    (fun p _ => nodup_map_inj_s26 (p ++ ·) _ hrest_nd (fun _ _ _ _ h => List.append_cancel_left h))
    (fun p hp q hq hne _ hx hy => by
      rcases List.mem_map.mp hx with ⟨r1, _, rfl⟩; rcases List.mem_map.mp hy with ⟨r2, _, heq⟩
      have hpl := hshared_len p hp; have hql := hshared_len q hq; have htake := congrArg (List.take (2 * M)) heq
      rw [take_append_of_le_s26 q r2 (by omega), take_append_of_le_s26 p r1 (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htake; exact hne htake.symm)
  have hpreMain_len_mem : ∀ u ∈ preMain, u.length = K * M := by
    intro u hu; rcases List.mem_flatMap.mp hu with ⟨p, hp, hu'⟩; rcases List.mem_map.mp hu' with ⟨w, hw, rfl⟩
    have hwl := (cartesianConcat_mem_extract_s26 restBlocks M w hw (fun B hB v hv => by rcases List.mem_map.mp hB with ⟨i, _, rfl⟩; exact ((fixedWeightWords_mem_iff_s26 _ _ _).mp (List.mem_filter.mp hv).1).1)).1
    simp only [restBlocks, List.length_map, List.length_range] at hwl; rw [List.length_append, hshared_len p hp, hwl, ← Nat.add_mul, show 2 + (K - 2) = K by omega]
  have hpreFamily_nd : preFamily.Nodup := nodup_flatMap_s26 preMain _ hpreMain_nd
    (fun u _ => nodup_map_inj_s26 (u ++ ·) _ (fixedWeightWords_nodup_s26 R r_tail) (fun _ _ _ _ h => List.append_cancel_left h))
    (fun u hu v hv hne _ hx hy => by
      rcases List.mem_map.mp hx with ⟨t1, _, rfl⟩; rcases List.mem_map.mp hy with ⟨t2, _, heq⟩
      have hul := hpreMain_len_mem u hu; have hvl := hpreMain_len_mem v hv; have htake := congrArg (List.take (K * M)) heq
      rw [take_append_of_le_s26 v t2 (by omega), take_append_of_le_s26 u t1 (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htake; exact hne htake.symm)
  have hpreFamily_len : preFamily.length = sharedPairs.length * (natProd_s26 ((List.range (K - 2)).map (fun i => (C (i + 2)).length))) * binCoeff R r_tail := by
    have hpm : preMain.length = sharedPairs.length * natProd_s26 ((List.range (K - 2)).map (fun i => (C (i + 2)).length)) := by
      rw [length_flatMap_s26, List.map_congr_left (fun _ _ => by simp : ∀ p ∈ sharedPairs, ((cartesianConcat_s26 restBlocks).map (p ++ ·)).length = (cartesianConcat_s26 restBlocks).length), list_sum_map_const_s26, cartesianConcat_length_s26]
      simp [restBlocks, List.map_map, Function.comp_def]
    rw [length_flatMap_s26, List.map_congr_left (fun _ _ => by simp [fixedWeightWords_length] : ∀ u ∈ preMain, ((fixedWeightWords R r_tail).map (u ++ ·)).length = binCoeff R r_tail), list_sum_map_const_s26, hpm]
  have hprod_C : natProd_s26 ((List.range K).map (fun j => binCoeff M (a j))) ≤ 2 ^ K * ((C 0).length * (C 0).length * natProd_s26 ((List.range (K - 2)).map (fun i => (C (i + 2)).length))) := by
    have hrangeK : List.range K = 0 :: 1 :: (List.range (K - 2)).map (· + 2) := List.ext_getElem (by simp; omega) (fun i _ _ => by cases i with | zero => simp | succ i' => cases i' <;> simp)
    rw [hrangeK, List.map_cons, List.map_cons, natProd_s26, natProd_s26, List.map_map]
    have h0 := hC_ge 0 (by omega); have h1 := hC_ge 1 (by omega); rw [← ha01] at h1
    have hrest_le : ∀ n, n ≤ K - 2 → natProd_s26 ((List.range n).map (fun i => binCoeff M (a (i + 2)))) ≤ 2 ^ n * natProd_s26 ((List.range n).map (fun i => (C (i + 2)).length)) := by
      intro n; induction n with
      | zero => intro _; simp [natProd_s26]
      | succ n ihn =>
        intro hn; rw [List.range_succ, List.map_append, natProd_append_s26, List.map_append, natProd_append_s26]; simp only [List.map_cons, List.map_nil, natProd_s26, Nat.mul_one]
        calc _ ≤ (2 ^ n * natProd_s26 ((List.range n).map (fun i => (C (i + 2)).length))) * (2 * (C (n + 2)).length) := Nat.mul_le_mul (ihn (by omega)) (hC_ge (n + 2) (by omega))
          _ = 2 ^ (n + 1) * (natProd_s26 ((List.range n).map (fun i => (C (i + 2)).length)) * (C (n + 2)).length) := by rw [Nat.pow_succ]; ac_rfl
    have hK_eq : 2 ^ K = 2 * 2 * 2 ^ (K - 2) := by
      conv => lhs; rw [show K = (K - 2) + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
      ac_rfl
    calc binCoeff M (a 0) * (binCoeff M (a 1) * natProd_s26 ((List.range (K - 2)).map (fun i => binCoeff M (a (i + 2)))))
        ≤ (2 * (C 0).length) * ((2 * (C 0).length) * (2 ^ (K - 2) * natProd_s26 ((List.range (K - 2)).map (fun i => (C (i + 2)).length)))) := by rw [← ha01]; exact Nat.mul_le_mul h0 (Nat.mul_le_mul h1 (hrest_le (K - 2) (Nat.le_refl _)))
      _ = 2 ^ K * ((C 0).length * (C 0).length * natProd_s26 ((List.range (K - 2)).map (fun i => (C (i + 2)).length))) := by rw [hK_eq]; ac_rfl
  have hpre_lb : binCoeff N r ≤ preFamily.length * ((R + 1) * (M + 1) ^ K * 2 ^ K * 2 ^ L) := by
    have hkv := kblock_vandermonde_pigeonhole_s26 K M (by omega) r_main hrm_KM; rw [← blockTargetWeight_prod_eq_balProd_s26 K M r_main (by omega)] at hkv
    calc binCoeff N r ≤ (R + 1) * (binCoeff (K * M) r_main * binCoeff R r_tail) := hvand_tail
      _ ≤ (R + 1) * (((M + 1) ^ K * natProd_s26 ((List.range K).map (fun j => binCoeff M (a j)))) * binCoeff R r_tail) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hkv)
      _ ≤ (R + 1) * (((M + 1) ^ K * (2 ^ K * ((C 0).length * (C 0).length * natProd_s26 ((List.range (K - 2)).map (fun i => (C (i + 2)).length))))) * binCoeff R r_tail) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hprod_C))
      _ ≤ (R + 1) * (((M + 1) ^ K * (2 ^ K * ((2 ^ L * sharedPairs.length) * natProd_s26 ((List.range (K - 2)).map (fun i => (C (i + 2)).length))))) * binCoeff R r_tail) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hshared_cs))))
      _ = preFamily.length * ((R + 1) * (M + 1) ^ K * 2 ^ K * 2 ^ L) := by rw [hpreFamily_len]; ac_rfl
  have hpre_in_FC : ∀ W ∈ preFamily, isPrimitiveWordBool W = true → W ∈ (allBoolLists N).filter (inFamilyCBool N r) := by
    intro W hW hprimB
    rcases List.mem_flatMap.mp hW with ⟨u, hu, hW'⟩; rcases List.mem_map.mp hW' with ⟨tailW, htailW, rfl⟩
    rcases List.mem_flatMap.mp hu with ⟨p, hp, hu'⟩; rcases List.mem_map.mp hu' with ⟨wrest, hwrest, rfl⟩
    rcases List.mem_flatMap.mp hp with ⟨u0, hu0, hp'⟩; rcases List.mem_map.mp hp' with ⟨u1, hu1, rfl⟩
    have hu0l : u0.length = M := ((isCorridorWordBool_eq_true_iff _ _ _).mp (List.mem_filter.mp hu0).2).1
    have hu1_f := List.mem_filter.mp hu1; have hu1l : u1.length = M := ((isCorridorWordBool_eq_true_iff _ _ _).mp (List.mem_filter.mp hu1_f.1).2).1
    have htakeL : u0.take L = u1.take L := decide_eq_true_eq.mp hu1_f.2; have htail_p := (fixedWeightWords_mem_iff_s26 R r_tail tailW).mp htailW
    obtain ⟨hwrest_len, hwrest_blk⟩ := cartesianConcat_mem_extract_s26 restBlocks M wrest hwrest (fun B hB v hv => by rcases List.mem_map.mp hB with ⟨i, _, rfl⟩; exact ((fixedWeightWords_mem_iff_s26 _ _ _).mp (List.mem_filter.mp hv).1).1)
    simp only [restBlocks, List.length_map, List.length_range] at hwrest_len hwrest_blk
    have hmain_len : (u0 ++ u1 ++ wrest).length = K * M := by simp only [List.length_append, hu0l, hu1l, hwrest_len]; rw [show M + M + (K - 2) * M = (1 + 1 + (K - 2)) * M by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul], show 1 + 1 + (K - 2) = K by omega]
    have hfull_len : (u0 ++ u1 ++ wrest ++ tailW).length = N := by rw [List.length_append, hmain_len, htail_p.1, hN_eq]
    have hdropKM : (u0 ++ u1 ++ wrest ++ tailW).drop (K * M) = tailW := by rw [drop_append_of_ge_s26 _ _ (by omega), hmain_len, Nat.sub_self, List.drop_zero]
    have hblk_extract : ∀ j < K, ((u0 ++ u1 ++ wrest ++ tailW).drop (j * M)).take M ∈ C j := by
      intro j hj; have hjm : j * M + M ≤ K * M := by have := Nat.mul_le_mul_right M (by omega : j + 1 ≤ K); rwa [Nat.succ_mul] at this
      rw [drop_append_of_le_s26 _ _ (by omega), take_append_of_le_s26 _ _ (by rw [List.length_drop, hmain_len]; omega)]
      cases j with
      | zero => rw [Nat.zero_mul, List.drop_zero, List.append_assoc, take_append_of_le_s26 u0 _ (by omega), List.take_of_length_le (by omega)]; exact hu0
      | succ j' =>
        cases j' with
        | zero =>
          rw [Nat.one_mul, List.append_assoc, drop_append_of_ge_s26 u0 _ (by omega), hu0l, Nat.sub_self, List.drop_zero, take_append_of_le_s26 u1 _ (by omega), List.take_of_length_le (by omega)]
          rw [show C 1 = C 0 by dsimp [C]; rw [ha01]]; exact hu1_f.1
        | succ j'' =>
          have hlen01 : (u0 ++ u1).length = 2 * M := (by simp [hu0l, hu1l]; omega)
          have hmul2 : (j'' + 1 + 1) * M = j'' * M + 2 * M := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
          rw [drop_append_of_ge_s26 (u0 ++ u1) wrest (by rw [hlen01, hmul2]; omega), hlen01, hmul2, Nat.add_sub_cancel]
          simpa [restBlocks] using hwrest_blk j'' (by omega)
    have hmain_ones : ones (u0 ++ u1 ++ wrest) = r_main := by
      have hb_sum := ones_take_blocks_s26 (u0 ++ u1 ++ wrest ++ tailW) M K (by omega)
      rw [take_append_of_le_s26 _ _ (by omega), List.take_of_length_le (by omega)] at hb_sum
      rw [hb_sum, List.map_congr_left (fun i hi => ((fixedWeightWords_mem_iff_s26 _ _ _).mp (List.mem_filter.mp (hblk_extract i (List.mem_range.mp hi))).1).2)]
      exact blockTargetWeight_total_sum_s26 K r_main (by omega)
    have hfull_ones : ones (u0 ++ u1 ++ wrest ++ tailW) = r := (by rw [ones_append, hmain_ones, htail_p.2]; dsimp [r_main]; omega)
    refine List.mem_filter.mpr ⟨(allBoolLists_mem_iff_s26 N _).mpr hfull_len, (inFamilyCBool_iff N r _).mpr ⟨hfull_len, hfull_ones, (isPrimitiveWordBool_iff _).mp hprimB, ?_, ?_⟩⟩
    · intro j hj; change IsCorridorWord M (blockTargetWeight K (r - ones ((u0 ++ u1 ++ wrest ++ tailW).drop (K * M))) j) _
      rw [hdropKM, htail_p.2]; exact (isCorridorWordBool_eq_true_iff _ _ _).mp (List.mem_filter.mp (hblk_extract j hj)).2
    · change (u0 ++ u1 ++ wrest ++ tailW).take L = ((u0 ++ u1 ++ wrest ++ tailW).drop M).take L
      rw [List.append_assoc, List.append_assoc, take_append_of_le_s26 u0 _ (by omega), drop_append_of_ge_s26 u0 _ (by omega), hu0l, Nat.sub_self, List.drop_zero, take_append_of_le_s26 u1 _ (by omega), htakeL]
  let FC := (allBoolLists N).filter (inFamilyCBool N r); let nonPrim := (allBoolLists N).filter (fun W => !isPrimitiveWordBool W)
  have hsub_len := nodup_length_le_of_subset_s26 preFamily (FC ++ nonPrim) hpreFamily_nd (fun W hW => by
    by_cases hp : isPrimitiveWordBool W = true
    · exact List.mem_append_left _ (hpre_in_FC W hW hp)
    · apply List.mem_append_right _; rcases List.mem_flatMap.mp hW with ⟨u, hu, hW'⟩; rcases List.mem_map.mp hW' with ⟨tW, htW, rfl⟩
      have hWlen : (u ++ tW).length = N := by rw [List.length_append, hpreMain_len_mem u hu, ((fixedWeightWords_mem_iff_s26 _ _ _).mp htW).1, hN_eq]
      exact List.mem_filter.mpr ⟨(allBoolLists_mem_iff_s26 N _).mpr hWlen, by cases hb : isPrimitiveWordBool (u ++ tW) <;> simp_all⟩)
  rw [List.length_append] at hsub_len
  have hloss_le : 2 * ((R + 1) * (M + 1) ^ K * 2 ^ K * 2 ^ L) ≤ 2 ^ ((K + 1) * bitLen N + 11 * K) := by
    have hbl := (bitLen_spec N).2 (by omega)
    have hpowM : (M + 1) ^ K ≤ 2 ^ (K * bitLen N) := by rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left (by have := Nat.div_le_self N K; omega) K
    have h2K : 2 * (2 ^ K * 2 ^ L) ≤ 2 ^ (11 * K) := by rw [← Nat.pow_add, ← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
    calc 2 * ((R + 1) * (M + 1) ^ K * 2 ^ K * 2 ^ L) = (R + 1) * (M + 1) ^ K * (2 * (2 ^ K * 2 ^ L)) := by ac_rfl
      _ ≤ 2 ^ bitLen N * 2 ^ (K * bitLen N) * 2 ^ (11 * K) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hpowM) h2K
      _ = 2 ^ ((K + 1) * bitLen N + 11 * K) := by rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_mul, Nat.one_mul]; congr 1; omega
  have hnonPrim_small : nonPrim.length * (2 * ((R + 1) * (M + 1) ^ K * 2 ^ K * 2 ^ L)) ≤ binCoeff N r := by
    have hnp := periodic_words_card_le_s26 N; have hcrit := binCoeff_crit_lb_s26 N r h2r hr3_lt_2N
    have hbl_le_K : bitLen N ≤ K := bitLen_le_cbrt_s26 N hK30; have hbl := (bitLen_spec N).2 (by omega)
    have hE_margin : N / 2 + (2 * N + 1) / 3 + ((K + 1) * bitLen N + 11 * K) + 2 * bitLen N ≤ 19 * (N / 12) := by
      have hK3 : K * (K * K) ≤ N := by have hsp := (natCbrt_spec N).1; rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc] at hsp; exact hsp
      have hK2 : (K + 3) * bitLen N + 11 * K ≤ K * (K + 14) := by
        have h1 := Nat.mul_le_mul_left (K + 3) hbl_le_K; rw [Nat.add_mul, Nat.add_mul] at h1; rw [Nat.add_mul, Nat.mul_add]; have := Nat.mul_comm 3 K; omega
      have h5N : 12 * (K * (K + 14) + 25) ≤ 5 * N := by
        have h1 : 12 * (K + 14) + 12 ≤ 5 * (K * K) := (by have := Nat.mul_le_mul_right K hK30; omega)
        have h2 : K * (12 * (K + 14) + 12) ≤ 5 * (K * (K * K)) := by calc _ ≤ K * (5 * (K * K)) := Nat.mul_le_mul_left K h1
          _ = 5 * (K * (K * K)) := by ac_rfl
        rw [Nat.mul_add] at h2
        have h12 : 12 * (K * (K + 14)) + 12 * 25 ≤ K * (12 * (K + 14)) + K * 12 := by
          have := Nat.mul_le_mul_right 12 hK30; have : 12 * (K * (K + 14)) = K * (12 * (K + 14)) := (by ac_rfl); omega
        rw [Nat.mul_add]; omega
      have := Nat.div_add_mod N 12; have := Nat.mod_lt N (by decide : 0 < 12)
      have h19 : 12 * (19 * (N / 12)) = 19 * (12 * (N / 12)) := by ac_rfl
      have hK_bl : (K + 1) * bitLen N + 2 * bitLen N = (K + 3) * bitLen N := (by rw [Nat.add_mul, Nat.add_mul]; omega); omega
    have hmul_big : ((N + 1) * 2 ^ ((2 * N + 1) / 3)) * (nonPrim.length * (2 * ((R + 1) * (M + 1) ^ K * 2 ^ K * 2 ^ L))) ≤ ((N + 1) * 2 ^ ((2 * N + 1) / 3)) * binCoeff N r := by
      calc _ ≤ ((N + 1) * 2 ^ ((2 * N + 1) / 3)) * ((N * 2 ^ (N / 2)) * 2 ^ ((K + 1) * bitLen N + 11 * K)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hnp hloss_le)
        _ ≤ (2 ^ bitLen N * 2 ^ ((2 * N + 1) / 3)) * ((2 ^ bitLen N * 2 ^ (N / 2)) * 2 ^ ((K + 1) * bitLen N + 11 * K)) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
        _ = 2 ^ (N / 2 + (2 * N + 1) / 3 + ((K + 1) * bitLen N + 11 * K) + 2 * bitLen N) := by rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ (19 * (N / 12)) := Nat.pow_le_pow_right (by decide) hE_margin
        _ ≤ 3 ^ (12 * (N / 12)) := pow2_19_le_pow3_12_s26 (N / 12)
        _ ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le N 12)
        _ ≤ (N + 1) * 2 ^ ((2 * N + 1) / 3) * binCoeff N r := hcrit
    exact Nat.le_of_mul_le_mul_left hmul_big (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))
  have hcomb : 2 * binCoeff N r ≤ FC.length * (2 * ((R + 1) * (M + 1) ^ K * 2 ^ K * 2 ^ L)) + binCoeff N r := by
    calc 2 * binCoeff N r ≤ 2 * (preFamily.length * ((R + 1) * (M + 1) ^ K * 2 ^ K * 2 ^ L)) := Nat.mul_le_mul_left 2 hpre_lb
      _ = preFamily.length * (2 * ((R + 1) * (M + 1) ^ K * 2 ^ K * 2 ^ L)) := by ac_rfl
      _ ≤ (FC.length + nonPrim.length) * (2 * ((R + 1) * (M + 1) ^ K * 2 ^ K * 2 ^ L)) := Nat.mul_le_mul_right _ hsub_len
      _ = FC.length * (2 * ((R + 1) * (M + 1) ^ K * 2 ^ K * 2 ^ L)) + nonPrim.length * (2 * ((R + 1) * (M + 1) ^ K * 2 ^ K * 2 ^ L)) := Nat.add_mul _ _ _
      _ ≤ FC.length * (2 * ((R + 1) * (M + 1) ^ K * 2 ^ K * 2 ^ L)) + binCoeff N r := Nat.add_le_add_left hnonPrim_small _
  exact Nat.le_trans (by omega : binCoeff N r ≤ FC.length * (2 * ((R + 1) * (M + 1) ^ K * 2 ^ K * 2 ^ L))) (Nat.mul_le_mul_left FC.length hloss_le)

-- ============================================================
-- Part III: Flagship Pointwise Exclusions (`#90` & `#91`)
-- ============================================================

private theorem iterT_comm_T_s26 (n x : Nat) : iterT n (T x) = T (iterT n x) := by
  induction n generalizing x with | zero => rfl | succ n ih => simp only [iterT, ih]

private theorem iterT_add_s26 (a b x : Nat) : iterT (a + b) x = iterT a (iterT b x) := by
  induction a generalizing x with | zero => simp [iterT] | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega]; simp only [iterT, ih, iterT_comm_T_s26]

private theorem iterT_mul_cycle_s26 (N x0 : Nat) (hcyc : iterT N x0 = x0) : ∀ q, iterT (q * N) x0 = x0 := by
  intro q; induction q with | zero => simp [iterT] | succ q ih => rw [Nat.succ_mul, iterT_add_s26, hcyc, ih]

private theorem iterT_mod_cycle_s26 (N x0 k : Nat) (hcyc : iterT N x0 = x0) : iterT (k % N) x0 = iterT k x0 := by
  have hdiv : k = k % N + (k / N) * N := (by have := Nat.div_add_mod k N; rw [Nat.mul_comm] at this; omega)
  conv => rhs; rw [hdiv]; rw [iterT_add_s26, iterT_mul_cycle_s26 N x0 hcyc]

private theorem parityWord_getElem_s26 (n y m : Nat) (hm : m < n) :
    (parityWord n y)[m]'(by rw [parityWord_length]; exact hm) = decide (iterT m y % 2 = 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hlt : m < n
    · simp only [parityWord]; rw [List.getElem_append_left (by rw [parityWord_length]; exact hlt)]; exact ih hlt
    · have hmeq : m = n := (by omega); subst hmeq; simp only [parityWord]
      rw [List.getElem_append_right (by rw [parityWord_length]; exact Nat.le_refl m)]; simp [parityWord_length, parity]

private theorem cycle_prim_of_isPrimitiveWord_s26 (N x0 : Nat) (hN : 1 ≤ N)
    (hcyc : iterT N x0 = x0) (hprimW : IsPrimitiveWord (parityWord N x0)) :
    ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0 := by
  intro i j hij hjN hEq; let d := j - i
  have hcycd : iterT d x0 = x0 := by
    have h1 := congrArg (iterT (N - i)) hEq.symm
    rwa [← iterT_add_s26, ← iterT_add_s26, show N - i + i = N by omega, hcyc, show N - i + j = d + N by omega, iterT_add_s26, hcyc] at h1
  have hrot : rotL d (parityWord N x0) = parityWord N x0 := by
    apply List.ext_getElem
    · simp [rotL_length]
    · intro t ht1 ht2; have htN : t < N := (by rw [parityWord_length] at ht2; exact ht2)
      rw [rotL_getElem d (parityWord N x0) t ht1]
      simp only [show (d + t) % (parityWord N x0).length = (d + t) % N by rw [parityWord_length]]
      rw [parityWord_getElem_s26 N x0 ((d + t) % N) (Nat.mod_lt _ (by omega)), parityWord_getElem_s26 N x0 t htN]
      rw [iterT_mod_cycle_s26 N x0 (d + t) hcyc, show d + t = t + d by omega, iterT_add_s26, hcycd]
  exact hprimW d (by omega) (by rw [parityWord_length]; omega) hrot

private theorem pow3_17_lt_pow2_27_s26 (e : Nat) : 3 ^ (17 * e) ≤ 2 ^ (27 * e) := by
  rw [Nat.pow_mul, Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ^ 17 ≤ 2 ^ 27) e

private theorem cde_ineq_tier1_s26 (K r : Nat) (hK : 30 ≤ K) (hr : r < 623217985) :
    4723957906 * r * 3 ^ (4 * K + 10) < 2 ^ (9 * K) := by
  have h1 : 4723957906 * r < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) (by decide : 4723957906 * 623217985 < 2 ^ 63)
  have hpow17 : (4723957906 * r * 3 ^ (4 * K + 10)) ^ 17 < (2 ^ (9 * K)) ^ 17 := by
    have h3p : (3 ^ (4 * K + 10)) ^ 17 ≤ (2 ^ (9 * K - 63)) ^ 17 := by
      calc (3 ^ (4 * K + 10)) ^ 17 = 3 ^ (17 * (4 * K + 10)) := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ (27 * (4 * K + 10)) := pow3_17_lt_pow2_27_s26 (4 * K + 10)
        _ ≤ 2 ^ ((9 * K - 63) * 17) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        _ = (2 ^ (9 * K - 63)) ^ 17 := Nat.pow_mul 2 (9 * K - 63) 17
    calc _ = (4723957906 * r) ^ 17 * (3 ^ (4 * K + 10)) ^ 17 := Nat.mul_pow _ _ 17
      _ < (2 ^ 63) ^ 17 * (2 ^ (9 * K - 63)) ^ 17 := Nat.mul_lt_mul_of_lt_of_le' (nat_pow_lt_pow_left_s26 h1 (by decide)) h3p (Nat.pow_pos (Nat.pow_pos (by decide)))
      _ = (2 ^ (9 * K)) ^ 17 := by rw [← Nat.mul_pow, ← Nat.pow_add, show 63 + (9 * K - 63) = 9 * K by omega]
  exact Classical.byContradiction fun hge => Nat.not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 17) hpow17

private theorem cde_ineq_tier2_s26 (K N r : Nat) (hK : 854 ≤ K) (hrN : r < N) (hN : N < (K + 1) ^ 3) :
    458 * r * N ^ 14 * 3 ^ (4 * K + 10) < 2 ^ (9 * K) := by
  have hq_pow : ∀ q, 10 ≤ q → 25 * (q + 1) ≤ 2 ^ q := by
    intro q hq; induction q with
    | zero => omega
    | succ q ih =>
      by_cases hq10 : q = 9
      · subst hq10; decide
      · have := ih (by omega); rw [Nat.pow_succ]; omega
  have hKp : K + 1 ≤ 2 ^ (K / 25) := (by have := hq_pow (K / 25) (by omega); have := Nat.div_add_mod K 25; have := Nat.mod_lt K (by decide : 0 < 25); omega)
  have hmul_N : 458 * r * N ^ 14 < 2 ^ (9 + 45 * (K / 25)) := by
    have hN3 : N ≤ 2 ^ (3 * (K / 25)) := by rw [Nat.mul_comm 3, Nat.pow_mul]; exact Nat.le_trans (Nat.le_of_lt hN) (Nat.pow_le_pow_left hKp 3)
    have hN14 : N ^ 14 ≤ 2 ^ (3 * (K / 25) * 14) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hN3 14
    have hprod : r * N ^ 14 ≤ 2 ^ (45 * (K / 25)) := by
      have hle := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hrN) hN3) hN14
      rwa [← Nat.pow_add, show 3 * (K / 25) + 3 * (K / 25) * 14 = 45 * (K / 25) by omega] at hle
    calc 458 * r * N ^ 14 = 458 * (r * N ^ 14) := by ac_rfl
      _ ≤ 458 * 2 ^ (45 * (K / 25)) := Nat.mul_le_mul_left 458 hprod
      _ < 2 ^ 9 * 2 ^ (45 * (K / 25)) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
      _ = 2 ^ (9 + 45 * (K / 25)) := (Nat.pow_add 2 _ _).symm
  have hpow17 : (458 * r * N ^ 14 * 3 ^ (4 * K + 10)) ^ 17 < (2 ^ (9 * K)) ^ 17 := by
    have h1 : (458 * r * N ^ 14) ^ 17 < 2 ^ ((9 + 45 * (K / 25)) * 17) := by have := nat_pow_lt_pow_left_s26 hmul_N (by decide : 1 ≤ 17); rwa [← Nat.pow_mul] at this
    have h3p : (3 ^ (4 * K + 10)) ^ 17 ≤ 2 ^ (27 * (4 * K + 10)) := by rw [← Nat.pow_mul, Nat.mul_comm (4 * K + 10) 17]; exact pow3_17_lt_pow2_27_s26 (4 * K + 10)
    calc _ = (458 * r * N ^ 14) ^ 17 * (3 ^ (4 * K + 10)) ^ 17 := Nat.mul_pow _ _ 17
      _ < 2 ^ ((9 + 45 * (K / 25)) * 17) * 2 ^ (27 * (4 * K + 10)) := Nat.mul_lt_mul_of_lt_of_le' h1 h3p (Nat.pow_pos (Nat.pow_pos (by decide)))
      _ = 2 ^ ((9 + 45 * (K / 25)) * 17 + 27 * (4 * K + 10)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (9 * K * 17) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ (9 * K)) ^ 17 := Nat.pow_mul 2 (9 * K) 17
  exact Classical.byContradiction fun hge => Nat.not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 17) hpow17

/-- **Theorem F_C Tier 1 (`theorem_familyC_unconditional_below`, Tier 1, `(b)`, `缩小 R`)**:
    Unconditionally (zero `Log23IrrationalityMeasure`, zero Barina `< 2^68`), for all
    `1 ≤ r < N` (covering both `gcd(N, r) = 1` and `gcd(N, r) > 1`), there exists NO nontrivial
    positive-integer `T`-cycle (`∀ j < N, 2 ≤ iterT j x0`) whenever
    `2 * r ≤ N ∨ (r < 623,217,985 ∧ 27,000 ≤ N ∧ InFamilyC N r (parityWord N x0))`.
    Strict non-generic structured `缩小 R` slice inside `No-Go #32` / `51D_HALF2_GENERIC_FREEZE.md`. -/
theorem theorem_familyC_unconditional_below
    (N r x0 : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hprem : 2 * r ≤ N ∨ (r < 623217985 ∧ 27000 ≤ N ∧ InFamilyC N r (parityWord N x0))) :
    False := by
  rcases hprem with h2r | ⟨hr_lt, hN27, hFC⟩
  · exact cycle_ge_2r_exclusion N r x0 hr hrN h2r hcyc hodd hmin
  · have hK30 : 30 ≤ natCbrt N := by
      have hsp := natCbrt_spec N
      apply Classical.byContradiction; intro hlt
      have hcub : (natCbrt N + 1) ^ 3 ≤ 30 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h27 : 30 ^ 3 = 27000 := by decide
      omega
    have hprim := cycle_prim_of_isPrimitiveWord_s26 N x0 (by omega) hcyc hFC.2.2.1
    have hdef := familyC_deficitMinus_le N r (parityWord N x0) (by omega) hFC
    have hcyc_lt := familyC_cycComplexity_lt N r (parityWord N x0) (by omega) hFC
    have hL : 4723957906 * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (9 * natCbrt N) := by
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hdef
      have hmul := Nat.mul_le_mul_left (4723957906 * r) hpow
      exact Nat.lt_of_le_of_lt hmul (cde_ineq_tier1_s26 (natCbrt N) r hK30 hr_lt)
    have heq := theorem_CDE_unconditional_below N r x0 (9 * natCbrt N) (by omega) hr hrN hcyc hodd hprim
      (Or.inr hr_lt) hL
    omega

/-- **Theorem F_C Global Full-Critical-Entropy Exclusion (`theorem_familyC_full_critical_entropy_exclusion`,
    Tier 2 under `Log23IrrationalityMeasure 14 458`, `(b)`, `缩小 R`)**:
    Globally across all `N ≥ 27,000` and all `r` on the critical strip `3^r < 2^N ∧ N < 2 * r`
    (strictly containing the tight critical line `3^r < 2^N < 2 * 3^r`, zero Barina `< 2^68`),
    (1) there exists NO nontrivial positive-integer `T`-cycle (`gcd(N, r) ≥ 1`) with parity word in
    `InFamilyC N r`, AND
    (2) `InFamilyC N r` satisfies the stretched-exponential cardinality lower bound
    `binCoeff N r ≤ ((allBoolLists N).filter (inFamilyCBool N r)).length * 2 ^ ((natCbrt N + 1) * bitLen N + 11 * natCbrt N)`,
    achieving full critical topological entropy rate `H_2(log_3 2) ≈ 0.949956` matching `No-Go #32` /
    `Theorem Ω.2c`'s `2^(-Theta(N^(1/3)))` scale while remaining `o(1)` zero density inside `D_{N,r}`
    (does NOT lift `51D_HALF2_GENERIC_FREEZE.md`). -/
theorem theorem_familyC_full_critical_entropy_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (N r : Nat) (hN : 27000 ≤ N) (h3lt2 : 3 ^ r < 2 ^ N) (h2r : N < 2 * r) :
    (∀ x0 : Nat, iterT N x0 = x0 → oddCount N x0 = r → (∀ j < N, 2 ≤ iterT j x0) →
      ¬ InFamilyC N r (parityWord N x0)) ∧
    binCoeff N r ≤
      ((allBoolLists N).filter (inFamilyCBool N r)).length *
        2 ^ ((natCbrt N + 1) * bitLen N + 11 * natCbrt N) := by
  refine ⟨?_, familyC_card_lower_bound N r hN h3lt2 h2r⟩
  intro x0 hcyc hodd hmin hFC
  have hr : 1 ≤ r := by omega
  have hrN : r < N := by
    apply Classical.byContradiction; intro hge
    have h1 : 2 ^ N ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ r < 3 ^ r := nat_pow_lt_pow_left_s26 (by decide : 2 < 3) hr
    omega
  by_cases hr_lt : r < 623217985
  · exact theorem_familyC_unconditional_below N r x0 hr hrN hcyc hodd hmin (Or.inr ⟨hr_lt, hN, hFC⟩)
  · have hK854 : 854 ≤ natCbrt N := by
      have hsp := natCbrt_spec N
      apply Classical.byContradiction; intro hlt
      have hcub : (natCbrt N + 1) ^ 3 ≤ 854 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h854 : 854 ^ 3 = 622835864 := by decide
      omega
    have hprim := cycle_prim_of_isPrimitiveWord_s26 N x0 (by omega) hcyc hFC.2.2.1
    have hdef := familyC_deficitMinus_le N r (parityWord N x0) (by omega) hFC
    have hcyc_lt := familyC_cycComplexity_lt N r (parityWord N x0) (by omega) hFC
    have hL : 458 * r * N ^ 14 * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (9 * natCbrt N) := by
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hdef
      have hmul := Nat.mul_le_mul_left (458 * r * N ^ 14) hpow
      exact Nat.lt_of_le_of_lt hmul (cde_ineq_tier2_s26 (natCbrt N) N r hK854 hrN (natCbrt_spec N).2)
    have heq := theorem_CDE_exclusion hlog N r x0 (9 * natCbrt N) (by omega) hr hrN hcyc hodd hprim hL
    omega

end CollatzResearch


