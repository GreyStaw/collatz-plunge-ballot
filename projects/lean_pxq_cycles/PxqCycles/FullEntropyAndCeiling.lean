import PxqCycles.Core
import PxqCycles.GeneralizedCDEAndS4
import PxqCycles.MetricBallsAndSharpness
import PxqCycles.SubexpDowngradeAndSteinerG1

/-!
# PxqCycles.FullEntropyAndCeiling — Pillar 3: Full Critical Entropy & Closed Cube-Root Ceiling

This module establishes the two-sided `2^(-Θ(N^(1/3)))` capability characterization of
generalized Complexity–Deficit Exclusion (CDE) for **arbitrary coprime base pairs `2 ≤ a < b`**
and **arbitrary odd offsets `d ≥ 1`** across the unified balanced weight band `[1/4, 3/4]`
(and `[2/7, 5/7]` for the multi-block construction), simultaneously covering the critical slopes
of `(2, 3)` (`0.6309`), `(2, 5)` (`0.4307`), `(2, 7)` (`0.3562`), and `(3, 5)` (`0.6826`):

1. **Part I (`corridor_words_card_ge_half`)**:
   Pure-integer sampling-without-replacement martingale corridor theorem showing that for every
   `M ≥ 2` and `0 ≤ s ≤ M`, at least half of `D_{M, s}` stays within `±(√M + 2)` of the diagonal.
2. **Part II (`binomW_two_sided_mass_p3`, `binomW_mode_and_ratio_p3`, `dpRev_mass_lb_p3`)**:
   Unnormalized integer binomial 0th/1st/2nd/4th central moments, two-sided 4th-moment mass bounds,
   and sign-guided dynamic programming on the widened `[1/4, 3/4]` band (`3 * D^2 ≤ 16 * P * Q0`).
3. **Part III (`InFamilyCSharpGen`, `familyCSharpGen_card_lower_bound`,
   `theorem_familyCSharpGen_irrationality_ab`, `theorem_familyCSharpGen_subexp_ab`)**:
   Generalized sharp full-critical-entropy family achieving cardinality
   `≥ binCoeff N r / 2^((c + 11) * natCbrt N)` (eliminating the `O(log N)` gap) and excluded
   globally under BOTH polynomial irrationality measures AND subexponential LMN/Laurent bounds,
   instantiated explicitly for `(2, 3)`, `(2, 5)`, `(2, 7)`, and `(3, 5)`.
4. **Part IV (`small_deviation_corridor_bound_ab`, `cde_cube_root_ceiling_ab`,
   `familyCSharpGen_two_sided_ceiling_ab`)**:
   Pure-integer 4th-moment small-deviation upper bound (`M = 11 * Δ^2`) and the **closed**
   `2^(-Ω(N^(1/3)))` generalized CDE capability ceiling (`natCbrt N / 99`) for ALL `2 ≤ a < b`,
   proving formally that `InFamilyCSharpGen` has density `2^(-Θ(N^(1/3))) = o(1)` in `D_{N, r}`.

**Hygiene**: Pure `Init` Lean 4 (`v4.14.0`), zero Mathlib, zero `sorry`,
zero `native_decide`, zero custom axioms.
-/

namespace PxqCycles

-- ============================================================================
-- SECTION 0: Pure-Nat/Int List, Binomial, and Primitivity Infrastructure
-- ============================================================================

private theorem binCoeff_zero_p3 (n : Nat) : binCoeff n 0 = 1 := by
  cases n <;> rfl

private theorem binCoeff_of_lt_p3 (n k : Nat) (h : n < k) : binCoeff n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' => simp only [binCoeff, ih k' (by omega), ih (k' + 1) (by omega)]

private theorem binCoeff_self_p3 (n : Nat) : binCoeff n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binCoeff, ih, binCoeff_of_lt_p3 n (n + 1) (by omega)]

private theorem binCoeff_step_p3 (n k : Nat) (hk : k < n) :
    (k + 1) * binCoeff n (k + 1) = (n - k) * binCoeff n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      have h1 : ∀ m, binCoeff (m + 1) 1 = m + 1 := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          change binCoeff (m + 1) 0 + binCoeff (m + 1) 1 = m + 1 + 1
          rw [binCoeff_zero_p3, ihm]; omega
      rw [h1 n, binCoeff_zero_p3]; simp
    | succ k' =>
      by_cases hlt : k' + 1 < n
      · have ih1 := ih k' (by omega)
        have ih2 := ih (k' + 1) hlt
        simp only [binCoeff, Nat.mul_add]
        have hstep1 : (k' + 1 + 1) * binCoeff n (k' + 1) = (k' + 1) * binCoeff n (k' + 1) + binCoeff n (k' + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have hstep2 : (n + 1 - (k' + 1)) * binCoeff n k' = (n - k') * binCoeff n k' := by congr 1; omega
        have hstep3 : (n + 1 - (k' + 1)) * binCoeff n (k' + 1) =
            (n - (k' + 1)) * binCoeff n (k' + 1) + binCoeff n (k' + 1) := by
          rw [show n + 1 - (k' + 1) = (n - (k' + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      · have heq : n = k' + 1 := by omega
        subst heq
        have hc1 : binCoeff (k' + 1 + 1) (k' + 1 + 1) = 1 := binCoeff_self_p3 (k' + 2)
        have hc2 : binCoeff (k' + 1 + 1) (k' + 1) = binCoeff (k' + 1) k' + 1 := by
          change binCoeff (k' + 1) k' + binCoeff (k' + 1) (k' + 1) = _
          rw [binCoeff_self_p3]
        have ih1 := ih k' (by omega)
        rw [binCoeff_self_p3, show k' + 1 - k' = 1 by omega, Nat.one_mul, Nat.mul_one] at ih1
        rw [hc1, hc2, show k' + 1 + 1 - (k' + 1) = 1 by omega]; omega

private theorem binCoeff_mul_succ_p3 (n k : Nat) :
    (k + 1) * binCoeff (n + 1) (k + 1) = (n + 1) * binCoeff n k := by
  by_cases h : k < n + 1
  · have hstep := binCoeff_step_p3 (n + 1) k h
    by_cases hk : k = 0
    · subst hk; rw [binCoeff_zero_p3, Nat.mul_one, Nat.sub_zero] at hstep; simpa [binCoeff_zero_p3] using hstep
    · by_cases hkn : k < n
      · have h1 := binCoeff_step_p3 n k hkn
        simp only [binCoeff, Nat.mul_add]
        have e1 : (n + 1) * binCoeff n k = (k + 1) * binCoeff n k + (n - k) * binCoeff n k := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      · have heq : k = n := by omega
        subst heq
        simp [binCoeff_self_p3]
  · rw [binCoeff_of_lt_p3 (n + 1) (k + 1) (by omega), binCoeff_of_lt_p3 n k (by omega)]; simp

private theorem binCoeff_compl_mul_p3 (n k : Nat) (hk : k ≤ n) :
    (n + 1 - k) * binCoeff (n + 1) k = (n + 1) * binCoeff n k := by
  cases k with
  | zero => simp [binCoeff_zero_p3]
  | succ k' =>
    have h1 := binCoeff_mul_succ_p3 n k'
    have h2 := binCoeff_step_p3 (n + 1) k' (by omega)
    have h3 : (n + 1 - (k' + 1)) * binCoeff (n + 1) (k' + 1) =
        (n + 1 - (k' + 1)) * binCoeff n k' + (n + 1 - (k' + 1)) * binCoeff n (k' + 1) := by
      simp [binCoeff, Nat.mul_add]
    by_cases hkn : k' + 1 ≤ n
    · have h4 : (k' + 1) * binCoeff n (k' + 1) = (n - k') * binCoeff n k' := binCoeff_step_p3 n k' (by omega)
      have hmul : (k' + 1) * ((n + 1 - (k' + 1)) * binCoeff (n + 1) (k' + 1)) =
          (k' + 1) * ((n + 1) * binCoeff n (k' + 1)) := by
        have eL : (k' + 1) * ((n + 1 - (k' + 1)) * binCoeff (n + 1) (k' + 1)) =
            (n + 1 - (k' + 1)) * ((k' + 1) * binCoeff (n + 1) (k' + 1)) := by ac_rfl
        have eR : (k' + 1) * ((n + 1) * binCoeff n (k' + 1)) = (n + 1) * ((k' + 1) * binCoeff n (k' + 1)) := by ac_rfl
        rw [eL, eR, h1, h4]
        have e : n + 1 - (k' + 1) = n - k' := by omega
        rw [e]; ac_rfl
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    · omega

private theorem binCoeff_symm_p3 (n k : Nat) (hk : k ≤ n) : binCoeff n (n - k) = binCoeff n k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n ih =>
    cases k with
    | zero => simp [binCoeff_zero_p3, binCoeff_self_p3]
    | succ k' =>
      by_cases hkn : k' + 1 = n + 1
      · rw [hkn, Nat.sub_self, binCoeff_zero_p3, binCoeff_self_p3]
      · have hsub : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
        rw [hsub, binCoeff, binCoeff, ih (k' + 1) (by omega), show n - (k' + 1) + 1 = n - k' by omega,
            ih k' (by omega), Nat.add_comm]

private theorem nat_sum_append_p3 (l1 l2 : List Nat) : (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with | nil => simp | cons a r ih => simp [ih]; omega

private theorem int_sum_append_p3 (l1 l2 : List Int) : (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with | nil => simp | cons a r ih => simp [ih]; omega

private theorem list_sum_map_add_nat_p3 {α : Type _} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons a r ih => simp [ih]; omega

private theorem list_sum_map_add_int_p3 {α : Type _} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons a r ih => simp [ih]; omega

private theorem list_sum_map_mul_left_nat_p3 {α : Type _} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with | nil => simp | cons a r ih => simp [ih, Nat.mul_add]

private theorem list_sum_map_mul_left_int_p3 {α : Type _} (c : Int) (l : List α) (f : α → Int) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with | nil => simp | cons a r ih => simp [ih, Int.mul_add]

private theorem list_sum_map_const_nat_p3 {α : Type _} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with | nil => simp | cons a r ih => simp [ih, Nat.succ_mul]; omega

private theorem list_sum_map_const_int_p3 {α : Type _} (l : List α) (c : Int) :
    (l.map (fun _ => c)).sum = (l.length : Int) * c := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega

private theorem list_sum_map_le_nat_p3 {α : Type _} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem list_sum_map_le_int_p3 {α : Type _} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp); have hr := ih (fun x hx => h x (by simp [hx])); omega

private theorem list_sum_map_nonneg_int_p3 {α : Type _} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp); have hr := ih (fun x hx => h x (by simp [hx])); omega

private theorem int_sum_map_natCast_p3 {α : Type _} (l : List α) (f : α → Nat) :
    ((l.map f).sum : Int) = (l.map (fun x => (f x : Int))).sum := by
  induction l with | nil => simp | cons a r ih => simp [ih]

private theorem int_sq_nonneg_p3 (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'; rwa [Int.neg_mul_neg] at this

private theorem int_pow_zero_p3 (x : Int) : x ^ 0 = 1 := rfl
private theorem int_pow_one_p3 (x : Int) : x ^ 1 = x := by
  change 1 * x = x; rw [Int.one_mul]
private theorem int_pow_succ_p3 (x : Int) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
private theorem int_pow_two_p3 (x : Int) : x ^ 2 = x * x := by
  change (1 * x) * x = x * x; rw [Int.one_mul]
private theorem int_pow_three_p3 (x : Int) : x ^ 3 = x * x * x := by
  rw [int_pow_succ_p3, int_pow_two_p3]
private theorem int_pow_four_p3 (x : Int) : x ^ 4 = x * x * (x * x) := by
  rw [int_pow_succ_p3, int_pow_three_p3]; ac_rfl

private theorem int_pow_add_p3 (x : Int) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => simp [int_pow_zero_p3]
  | succ n ih => rw [← Nat.add_assoc, int_pow_succ_p3, ih, int_pow_succ_p3, Int.mul_assoc]

private theorem int_pow_mul_p3 (x : Int) (m n : Nat) : x ^ (m * n) = (x ^ m) ^ n := by
  induction n with
  | zero => simp [int_pow_zero_p3]
  | succ n ih => rw [Nat.mul_succ, int_pow_add_p3, ih, int_pow_succ_p3]

private theorem int_mul_pow_p3 (x y : Int) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => simp [int_pow_zero_p3]
  | succ n ih => rw [int_pow_succ_p3, int_pow_succ_p3, int_pow_succ_p3, ih]; ac_rfl

private theorem int_pow_nonneg_p3 {x : Int} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact Int.le_of_lt (by decide : (0 : Int) < 1)
  | succ n ih => rw [int_pow_succ_p3]; exact Int.mul_nonneg ih hx

private theorem int_pow_pos_p3 {x : Int} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact (by decide : (0 : Int) < 1)
  | succ n ih => rw [int_pow_succ_p3]; exact Int.mul_pos ih hx

private theorem int_mul_le_mul_nonneg_p3 {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : a * c ≤ b * d :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right hab hc) (Int.mul_le_mul_of_nonneg_left hcd (by omega))

private theorem nodup_append_p3 {α : Type _} {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hdisj : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons a rest ih =>
    rw [List.nodup_cons] at h1; simp only [List.cons_append, List.nodup_cons]
    refine ⟨fun hm => (List.mem_append.mp hm).elim h1.1 (hdisj a (by simp)),
      ih h1.2 (fun x hx => hdisj x (by simp [hx]))⟩

private theorem nodup_map_inj_p3 {α β : Type _} (f : α → β) (l : List α) (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2 (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    exact hnd.1 ((hinj b (by simp [hb]) a (by simp) hfb) ▸ hb)

private theorem nodup_flatMap_p3 {α β : Type _} (l : List α) (f : α → List β)
    (hnd_l : l.Nodup) (hnd_f : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd_l; simp only [List.flatMap_cons]
    refine nodup_append_p3 (hnd_f a (by simp))
      (ih hnd_l.2 (fun b hb => hnd_f b (by simp [hb]))
        (fun b hb c hc hbc => hdisj b (by simp [hb]) c (by simp [hc]) hbc)) (fun x hx hy => ?_)
    rcases List.mem_flatMap.mp hy with ⟨b, hb, hxb⟩
    exact hdisj a (by simp) b (by simp [hb]) (fun h => hnd_l.1 (h ▸ hb)) x hx hxb

private theorem nodup_length_le_of_subset_p3 {α : Type _} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; simp
  | cons a rest ih =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha_mem : a ∈ l2 := hsub a (by simp)
    let l2' := l2.erase a
    have hsub' : ∀ x ∈ rest, x ∈ l2' := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (by simp [hx]))
    have hlen' : l2'.length + 1 = l2.length := by
      have := List.length_erase_of_mem ha_mem
      have hpos : 0 < l2.length := List.length_pos_of_mem ha_mem
      dsimp [l2']; omega
    have hih := ih l2' hnd.2 hsub'
    simp only [List.length_cons]; omega

private theorem list_sum_map_le_of_nodup_subset_p3 {α : Type _} [DecidableEq α]
    (l1 l2 : List α) (f : α → Nat) (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    (l1.map f).sum ≤ (l2.map f).sum := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha_mem : a ∈ l2 := hsub a (by simp)
    have hsub' : ∀ x ∈ rest, x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (show x ≠ a from fun h => hnd.1 (h ▸ hx))).mpr (hsub x (by simp [hx]))
    have hsum_er : (l2.map f).sum = f a + ((l2.erase a).map f).sum := by
      clear ih hnd hsub hsub'
      induction l2 with
      | nil => cases ha_mem
      | cons b bs ihb =>
        simp only [List.erase_cons]
        by_cases hab : b == a
        · have heq : b = a := beq_iff_eq.mp hab
          subst heq; simp [hab]
        · have hne : a ≠ b := fun h => hab (beq_iff_eq.mpr h.symm)
          have hmem' : a ∈ bs := (List.mem_cons.mp ha_mem).resolve_left hne
          simp only [show (b == a) = false from Bool.eq_false_iff.mpr hab, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ihb hmem']; omega
    simp only [List.map_cons, List.sum_cons]
    have hih := ih (l2.erase a) hnd.2 hsub'
    omega

private theorem int_sum_sublist_le_p3 {α : Type _} [DecidableEq α]
    (l1 l2 : List α) (f : α → Int) (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2)
    (hnn : ∀ x ∈ l2, 0 ≤ f x) : (l1.map f).sum ≤ (l2.map f).sum := by
  induction l1 generalizing l2 with
  | nil => simp [list_sum_map_nonneg_int_p3 l2 f hnn]
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha_mem : a ∈ l2 := hsub a (by simp)
    have hsub' : ∀ x ∈ rest, x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (show x ≠ a from fun h => hnd.1 (h ▸ hx))).mpr (hsub x (by simp [hx]))
    have hnn' : ∀ x ∈ l2.erase a, 0 ≤ f x := fun x hx => hnn x (List.mem_of_mem_erase hx)
    have hsum_er : (l2.map f).sum = f a + ((l2.erase a).map f).sum := by
      clear ih hnd hsub hsub' hnn hnn'
      induction l2 with
      | nil => cases ha_mem
      | cons b bs ihb =>
        simp only [List.erase_cons]
        by_cases hab : b == a
        · have heq : b = a := beq_iff_eq.mp hab
          subst heq; simp [hab]
        · have hne : a ≠ b := fun h => hab (beq_iff_eq.mpr h.symm)
          have hmem' : a ∈ bs := (List.mem_cons.mp ha_mem).resolve_left hne
          simp only [show (b == a) = false from Bool.eq_false_iff.mpr hab, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ihb hmem']; omega
    simp only [List.map_cons, List.sum_cons]
    have hih := ih (l2.erase a) hnd.2 hsub' hnn'
    omega

private theorem length_flatMap_p3 {α β : Type _} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by
  induction l with | nil => rfl | cons a r ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem sum_flatMap_nat_p3 {α β : Type _} (l : List α) (g : α → List β) (f : β → Nat) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with | nil => simp | cons a r ih => simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons]; rw [nat_sum_append_p3, ih]

private theorem sum_flatMap_int_p3 {α β : Type _} (l : List α) (g : α → List β) (f : β → Int) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with | nil => simp | cons a r ih => simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons]; rw [int_sum_append_p3, ih]

private theorem list_filter_map_len_p3 {α β : Type _} (xs : List α) (g : α → β) (p : β → Bool) :
    ((xs.map g).filter p).length = (xs.filter (fun x => p (g x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.filter_cons]; cases h : p (g x) <;> simp [ih]

private theorem take_append_of_le_p3 {α : Type _} (u v : List α) {k : Nat} (hk : k ≤ u.length) :
    (u ++ v).take k = u.take k := List.take_append_of_le_length hk

private theorem take_append_of_ge_p3 {α : Type _} (u v : List α) {k : Nat} (hk : u.length ≤ k) :
    (u ++ v).take k = u ++ v.take (k - u.length) := by
  rw [List.take_append_eq_append_take, List.take_of_length_le hk]

private theorem drop_append_of_ge_p3 {α : Type _} (u v : List α) {k : Nat} (hk : u.length ≤ k) :
    (u ++ v).drop k = v.drop (k - u.length) := by
  rw [List.drop_append_eq_append_drop, List.drop_of_length_le hk, List.nil_append]

private theorem drop_append_of_le_p3 {α : Type _} (u v : List α) {k : Nat} (hk : k ≤ u.length) :
    (u ++ v).drop k = u.drop k ++ v := List.drop_append_of_le_length hk

private theorem ones_take_add_drop_p3 (u : List Bool) (k : Nat) :
    ones (u.take k) + ones (u.drop k) = ones u := by
  rw [← ones_append, List.take_append_drop]

private theorem ones_reverse_p3 (u : List Bool) : ones u.reverse = ones u := by
  induction u with
  | nil => rfl
  | cons b r ih =>
    simp only [List.reverse_cons, ones_append, ih, ones]
    cases b <;> simp [ones] <;> omega

private theorem ones_take_reverse_p3 (u : List Bool) (t : Nat) (ht : t ≤ u.length) :
    ones (u.reverse.take t) + ones (u.take (u.length - t)) = ones u := by
  have h1 : u.reverse.take t = (u.drop (u.length - t)).reverse := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 _
      simp only [List.length_take, List.length_reverse] at hi1
      simp only [List.getElem_take, List.getElem_reverse, List.getElem_drop, List.length_drop]
      congr 1; omega
  rw [h1, ones_reverse_p3, Nat.add_comm, ones_take_add_drop_p3]

private theorem getD_eq_getElem_p3 {α : Type _} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a r ih => cases i with | zero => rfl | succ i' => exact ih i' (by simpa using hi)

/-- Pure-`Nat` Vandermonde identity `∑_{r1=0}^r C(M, r1) * C(R, r - r1) = C(M + R, r)`. -/
theorem vandermonde_binCoeff (M R r : Nat) :
    ((List.range (r + 1)).map fun r1 => binCoeff M r1 * binCoeff R (r - r1)).sum =
      binCoeff (M + R) r := by
  have hrange0 : ∀ m, List.range (m + 1) = 0 :: (List.range m).map (· + 1) := fun m =>
    List.ext_getElem (by simp) (fun i _ _ => by cases i <;> simp)
  induction M generalizing R r with
  | zero =>
    rw [hrange0 r, List.map_cons, List.sum_cons, binCoeff_zero_p3, Nat.one_mul, Nat.sub_zero, Nat.zero_add, List.map_map]
    have hzero : ((List.range r).map ((fun r1 => binCoeff 0 r1 * binCoeff R (r - r1)) ∘ (· + 1))).sum = 0 := by
      have hm : (List.range r).map ((fun r1 => binCoeff 0 r1 * binCoeff R (r - r1)) ∘ (· + 1)) =
          (List.range r).map (fun _ => 0) :=
        List.map_congr_left fun k _ => by simp [Function.comp_def, binCoeff]
      rw [hm, list_sum_map_const_nat_p3]; simp
    omega
  | succ M ih =>
    cases r with
    | zero => rw [show List.range 1 = [0] from rfl]; simp [binCoeff_zero_p3]
    | succ r' =>
      rw [hrange0 (r' + 1), List.map_cons, List.sum_cons, List.map_map]
      have h0 : binCoeff (M + 1) 0 * binCoeff R (r' + 1 - 0) = binCoeff M 0 * binCoeff R (r' + 1) := by
        simp [binCoeff_zero_p3]
      have hsplit : ((List.range (r' + 1)).map ((fun r1 => binCoeff (M + 1) r1 * binCoeff R (r' + 1 - r1)) ∘ (· + 1))).sum =
          ((List.range (r' + 1)).map fun k => binCoeff M k * binCoeff R (r' - k)).sum +
          ((List.range (r' + 1)).map fun k => binCoeff M (k + 1) * binCoeff R (r' + 1 - (k + 1))).sum := by
        rw [← list_sum_map_add_nat_p3]
        congr 1; apply List.map_congr_left; intro k _
        simp only [Function.comp_def, binCoeff, Nat.add_mul, show r' + 1 - (k + 1) = r' - k by omega]
      rw [h0, hsplit]
      have ih1 := ih R r'
      have ih2 := ih R (r' + 1)
      rw [hrange0 (r' + 1), List.map_cons, List.sum_cons, List.map_map] at ih2
      simp only [Nat.sub_zero, Function.comp_def] at ih2
      conv => rhs; rw [show M + 1 + R = (M + R) + 1 by omega, binCoeff]
      omega

-- `fixedWeightWords`, `fixedWeightWords_nodup`, `fixedWeightWords_mem_iff`, `fixedWeightWords_length` imported from `Core.lean`.

private theorem fixedWeightWords_succ_eq_p3 (M s : Nat) :
    fixedWeightWords (M + 1) (s + 1) = (fixedWeightWords M (s + 1)).map (false :: ·) ++ (fixedWeightWords M s).map (true :: ·) := by
  simp only [fixedWeightWords, allBoolLists, List.filter_append]; congr 1
  · rw [List.filter_map]; congr 1; apply List.filter_congr; intro d _; simp only [Function.comp_def, ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  · rw [List.filter_map]; congr 1; apply List.filter_congr; intro d _; simp only [Function.comp_def, ones, ↓reduceIte, decide_eq_decide]; omega

private theorem fixedWeightWords_succ_zero_p3 (M : Nat) :
    fixedWeightWords (M + 1) 0 = (fixedWeightWords M 0).map (false :: ·) := by
  simp only [fixedWeightWords, allBoolLists, List.filter_append]
  have hT : (((allBoolLists M).map (true :: ·)).filter (fun u => decide (ones u = 0))) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr; intro u hu; simp only [List.mem_filter, List.mem_map, decide_eq_true_eq] at hu
    rcases hu with ⟨⟨_, _, rfl⟩, h1⟩; simp [ones] at h1
  rw [hT, List.append_nil, List.filter_map]; congr 1; apply List.filter_congr; intro d _; simp only [Function.comp_def, ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

private theorem sum_allBoolLists_by_ones_p3 (M : Nat) (f : Nat → Nat) :
    ((allBoolLists M).map (fun u => f (ones u))).sum =
      ((List.range (M + 1)).map (fun s => binCoeff M s * f s)).sum := by
  have hsub : ∀ s ≤ M, ((fixedWeightWords M s).map (fun u => f (ones u))).sum = binCoeff M s * f s := by
    intro s _
    have hconst : (fixedWeightWords M s).map (fun u => f (ones u)) = (fixedWeightWords M s).map (fun _ => f s) :=
      List.map_congr_left fun u hu => by rw [((fixedWeightWords_mem_iff M s u).mp hu).2]
    rw [hconst, list_sum_map_const_nat_p3, fixedWeightWords_length]
  have hpart : ∀ (xs : List (List Bool)), (∀ u ∈ xs, ones u ≤ M) →
      (xs.map (fun u => f (ones u))).sum =
      ((List.range (M + 1)).map (fun s => ((xs.filter (fun u => decide (ones u = s))).map (fun u => f (ones u))).sum)).sum := by
    intro xs; induction xs with
    | nil => intro _; simp [list_sum_map_const_nat_p3]
    | cons u rest ih =>
      intro hall
      have huM := hall u (by simp)
      have hih := ih (fun v hv => hall v (by simp [hv]))
      have hmap : (List.range (M + 1)).map (fun s => (((u :: rest).filter (fun v => decide (ones v = s))).map (fun v => f (ones v))).sum) =
          (List.range (M + 1)).map (fun s => (if ones u = s then f (ones u) else 0) +
            ((rest.filter (fun v => decide (ones v = s))).map (fun v => f (ones v))).sum) :=
        List.map_congr_left fun s _ => by
          simp only [List.filter_cons]
          by_cases heq : ones u = s <;> simp [heq]
      rw [hmap, list_sum_map_add_nat_p3, ← hih, List.map_cons, List.sum_cons]
      have hind : ∀ (ps : List Nat), ps.Nodup → ones u ∈ ps →
          (ps.map (fun s => if ones u = s then f (ones u) else 0)).sum = f (ones u) := by
        intro ps; induction ps with
        | nil => intro _ h; cases h
        | cons p rp ihp =>
          intro hnd hmem; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmem with hEq | hIn
          · rw [hEq]; simp only [↓reduceIte]
            rw [List.map_congr_left (fun q hq => by simp [show p ≠ q from fun h => hnd.1 (h ▸ hq)] :
              ∀ q ∈ rp, (if p = q then f p else 0) = 0), list_sum_map_const_nat_p3]; simp
          · simp only [show ones u ≠ p from fun h => hnd.1 (h ▸ hIn), ↓reduceIte, Nat.zero_add]; exact ihp hnd.2 hIn
      rw [hind (List.range (M + 1)) (List.nodup_range _) (List.mem_range.mpr (by omega))]
  rw [hpart (allBoolLists M) (fun u hu => by rw [← (allBoolLists_mem_iff M u).mp hu]; exact ones_le_length u)]
  congr 1; apply List.map_congr_left; intro s hs
  exact hsub s (by have := List.mem_range.mp hs; omega)

/-- Primitivity of a binary word (no nontrivial rotational symmetry `1 ≤ p < W.length`). -/
def IsPrimitiveWord (W : List Bool) : Prop :=
  ∀ p, 1 ≤ p → p < W.length → rotL p W ≠ W

/-- Computable `Bool` mirror of `IsPrimitiveWord`. -/
def isPrimitiveWordBool (W : List Bool) : Bool :=
  (List.range W.length).all (fun p => decide (p = 0 ∨ rotL p W ≠ W))

theorem isPrimitiveWordBool_iff (W : List Bool) : isPrimitiveWordBool W = true ↔ IsPrimitiveWord W := by
  simp only [isPrimitiveWordBool, IsPrimitiveWord, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h p hp1 hpN
    rcases h p hpN with h0 | hne
    · omega
    · exact hne
  · intro h p hpN
    by_cases hp0 : p = 0
    · exact Or.inl hp0
    · exact Or.inr (h p (by omega) hpN)

private theorem periodic_words_card_le_p3 (N : Nat) :
    ((allBoolLists N).filter (fun W => !isPrimitiveWordBool W)).length ≤ N * 2 ^ (N / 2) := by
  let recWord : Nat → List Bool → List Bool := fun p u => (List.range N).map (fun i => u.getD (i % p) false)
  let cand : List (List Bool) := (List.range (N / 2)).flatMap fun k => (allBoolLists (k + 1)).map (recWord (k + 1))
  have hsub : ∀ W ∈ (allBoolLists N).filter (fun W => !isPrimitiveWordBool W), W ∈ cand := by
    intro W hW; simp only [List.mem_filter, allBoolLists_mem_iff, Bool.not_eq_true'] at hW
    obtain ⟨hWlen, hnotp⟩ := hW
    have hex : ∃ p, 1 ≤ p ∧ p < N ∧ rotL p W = W := by
      have hany : (List.range W.length).any (fun p => decide (1 ≤ p ∧ rotL p W = W)) = true := by
        cases h : (List.range W.length).any (fun p => decide (1 ≤ p ∧ rotL p W = W))
        · exfalso
          have hall : isPrimitiveWordBool W = true := by
            apply (isPrimitiveWordBool_iff W).mpr
            intro p hp1 hpN hEq
            have ht : (List.range W.length).any (fun q => decide (1 ≤ q ∧ rotL q W = W)) = true :=
              List.any_eq_true.mpr ⟨p, List.mem_range.mpr hpN, decide_eq_true_eq.mpr ⟨hp1, hEq⟩⟩
            rw [h] at ht; exact Bool.noConfusion ht
          rw [hall] at hnotp; exact Bool.noConfusion hnotp
        · rfl
      rcases List.any_eq_true.mp hany with ⟨p, hp_mem, hp_ok⟩
      obtain ⟨hp1, hrot⟩ := decide_eq_true_eq.mp hp_ok
      exact ⟨p, hp1, by have := List.mem_range.mp hp_mem; omega, hrot⟩
    obtain ⟨p0, hp01, hp0N, hrot0⟩ := hex
    obtain ⟨p, hp1, hp_half, hrot⟩ : ∃ p, 1 ≤ p ∧ p ≤ N / 2 ∧ rotL p W = W := by
      by_cases hle : 2 * p0 ≤ N
      · exact ⟨p0, hp01, by omega, hrot0⟩
      · refine ⟨N - p0, by omega, by omega, ?_⟩
        have hadd := rotL_add p0 (N - p0) W
        rw [hrot0, show p0 + (N - p0) = W.length by omega] at hadd
        have hfull : rotL W.length W = W := by rw [← rotL_mod, Nat.mod_self, rotL_zero]
        rwa [hfull] at hadd
    have hper : ∀ n i, i ≤ n → (hiN : i < N) → W[i]'(by omega) = W[i % p]'(by have := Nat.mod_lt i (by omega : 0 < p); omega) := by
      intro n; induction n with
      | zero =>
        intro i hin _
        have hi0 : i = 0 := by omega
        subst hi0
        simp
      | succ n ih =>
        intro i hin hiN
        by_cases hip : i < p
        · congr 1; exact (Nat.mod_eq_of_lt hip).symm
        · have hge := rotL_getElem p W (i - p) (by rw [rotL_length]; omega)
          have h1 : W[i - p]'(by omega) = W[i]'(by omega) := by
            rw [show W[i - p]'(by omega) = (rotL p W)[i - p]'(by rw [rotL_length]; omega) by simp [hrot], hge]
            congr 1; rw [show p + (i - p) = i by omega]; exact Nat.mod_eq_of_lt (by omega)
          have hmodp : (i - p) % p = i % p := by
            have := Nat.add_mod_right (i - p) p; rw [show i - p + p = i by omega] at this; exact this.symm
          rw [← h1, ih (i - p) (by omega) (by omega)]; congr 1
    apply List.mem_flatMap.mpr
    refine ⟨p - 1, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨W.take p, (allBoolLists_mem_iff (p - 1 + 1) _).mpr (by simp [hWlen]; omega), ?_⟩⟩
    apply List.ext_getElem
    · simp [recWord, hWlen]
    · intro i hi1 _
      have hiN : i < N := by omega
      have hmod_lt : i % p < p := Nat.mod_lt i (by omega)
      simp only [recWord, show p - 1 + 1 = p by omega, List.getElem_map, List.getElem_range]
      rw [getD_eq_getElem_p3 _ _ _ (by simp [hWlen]; omega), List.getElem_take, ← hper i i (Nat.le_refl i) hiN]
  have hle := nodup_length_le_of_subset_p3 _ cand ((allBoolLists_nodup N).filter _) hsub
  have hcand_le : cand.length ≤ N * 2 ^ (N / 2) := by
    rw [length_flatMap_p3]
    have hmap_le := list_sum_map_le_nat_p3 (List.range (N / 2))
      (fun k => ((allBoolLists (k + 1)).map (recWord (k + 1))).length) (fun _ => 2 ^ (N / 2))
      (fun k hk => by dsimp only; rw [List.length_map, allBoolLists_length]; exact Nat.pow_le_pow_right (by decide) (by have := List.mem_range.mp hk; omega))
    rw [list_sum_map_const_nat_p3, List.length_range] at hmap_le
    have := Nat.mul_le_mul_right (2 ^ (N / 2)) (by omega : N / 2 ≤ N); omega
  exact Nat.le_trans hle hcand_le

/-- Universal binomial lower bound on the widened `[1/4, 3/4]` band:
    `4^N ≤ (N + 1) * 3^((3*N + 2)/4) * binCoeff N r` whenever `N ≤ 4*r ∧ 4*r ≤ 3*N`. -/
private theorem binCoeff_band_lb_p3 (N r : Nat) (hlo : N ≤ 4 * r) (hhi : 4 * r ≤ 3 * N) :
    4 ^ N ≤ (N + 1) * 3 ^ ((3 * N + 2) / 4) * binCoeff N r := by
  have hrange0 : ∀ m, List.range (m + 1) = 0 :: (List.range m).map (· + 1) :=
    fun m => List.ext_getElem (by simp) (fun i _ _ => by cases i <;> simp)
  have hbinom4 : ∀ n, ((List.range (n + 1)).map (fun k => binCoeff n k * 3 ^ k)).sum = 4 ^ n := by
    intro n; induction n with
    | zero => decide
    | succ n ih =>
      have hsplit : ((List.range (n + 2)).map (fun k => binCoeff (n + 1) k * 3 ^ k)).sum =
          ((List.range (n + 1)).map (fun k => binCoeff n k * 3 ^ k)).sum +
          3 * ((List.range (n + 1)).map (fun k => binCoeff n k * 3 ^ k)).sum := by
        rw [hrange0 (n + 1), List.map_cons, List.sum_cons, List.map_map]
        rw [List.map_congr_left (fun k _ => by
          simp only [Function.comp_def, binCoeff, Nat.add_mul, Nat.pow_succ]; ac_rfl :
          ∀ k ∈ List.range (n + 1), ((fun k => binCoeff (n + 1) k * 3 ^ k) ∘ (· + 1)) k =
            3 * (binCoeff n k * 3 ^ k) + binCoeff n (k + 1) * 3 ^ (k + 1))]
        rw [list_sum_map_add_nat_p3, list_sum_map_mul_left_nat_p3]
        have hshift : 1 + ((List.range (n + 1)).map (fun k => binCoeff n (k + 1) * 3 ^ (k + 1))).sum =
            ((List.range (n + 1)).map (fun k => binCoeff n k * 3 ^ k)).sum := by
          conv => lhs; rw [List.range_succ, List.map_append, nat_sum_append_p3]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
            binCoeff_of_lt_p3 n (n + 1) (by omega), Nat.zero_mul]
          conv => rhs; rw [hrange0 n, List.map_cons, List.sum_cons, List.map_map]
          simp only [binCoeff_zero_p3, Nat.pow_zero, Nat.mul_one, Function.comp_def]
        rw [binCoeff_zero_p3, Nat.pow_zero, Nat.mul_one]; omega
      rw [hsplit, ih, Nat.pow_succ]; omega
  let T : Nat → Nat := fun k => binCoeff N k * 3 ^ k
  let ks := (3 * N + 2) / 4
  have hT_inc : ∀ k < ks, T k ≤ T (k + 1) := by
    intro k hk; have hmul : (k + 1) * T k ≤ (k + 1) * T (k + 1) := by
      calc (k + 1) * (binCoeff N k * 3 ^ k) ≤ (3 * (N - k)) * (binCoeff N k * 3 ^ k) :=
            Nat.mul_le_mul_right _ (by dsimp [ks] at hk; omega)
        _ = ((N - k) * binCoeff N k) * (3 ^ k * 3) := by ac_rfl
        _ = ((k + 1) * binCoeff N (k + 1)) * 3 ^ (k + 1) := by
            rw [← binCoeff_step_p3 N k (by dsimp [ks] at hk; omega), Nat.pow_succ]
        _ = (k + 1) * (binCoeff N (k + 1) * 3 ^ (k + 1)) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hT_dec : ∀ k, ks ≤ k → k < N → T (k + 1) ≤ T k := by
    intro k hk hkN; have hmul : (k + 1) * T (k + 1) ≤ (k + 1) * T k := by
      calc (k + 1) * (binCoeff N (k + 1) * 3 ^ (k + 1)) = ((k + 1) * binCoeff N (k + 1)) * (3 ^ k * 3) := by rw [Nat.pow_succ]; ac_rfl
        _ = (3 * (N - k)) * (binCoeff N k * 3 ^ k) := by rw [binCoeff_step_p3 N k hkN]; ac_rfl
        _ ≤ (k + 1) * (binCoeff N k * 3 ^ k) := Nat.mul_le_mul_right _ (by dsimp [ks] at hk; omega)
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hT_max : ∀ k ≤ N, T k ≤ T ks := by
    intro k hkN; by_cases hle : k ≤ ks
    · have hup : ∀ d, k + d ≤ ks → T k ≤ T (k + d) := fun d => by
        induction d with | zero => intro _; exact Nat.le_refl _ | succ d ihd => intro hd; exact Nat.le_trans (ihd (by omega)) (hT_inc (k + d) (by omega))
      have := hup (ks - k) (by omega); rwa [show k + (ks - k) = ks by omega] at this
    · have hdn : ∀ d, ks + d ≤ N → T (ks + d) ≤ T ks := fun d => by
        induction d with | zero => intro _; exact Nat.le_refl _ | succ d ihd => intro hd; exact Nat.le_trans (hT_dec (ks + d) (by omega) (by omega)) (ihd (by omega))
      have := hdn (k - ks) (by omega); rwa [show ks + (k - ks) = k by omega] at this
  have hsum_le : 4 ^ N ≤ (N + 1) * T ks := by
    rw [← hbinom4 N]
    have hle := list_sum_map_le_nat_p3 (List.range (N + 1)) T (fun _ => T ks)
      (fun k hk => hT_max k (by have := List.mem_range.mp hk; omega))
    rwa [list_sum_map_const_nat_p3, List.length_range] at hle
  let r' := if N ≤ 2 * r then r else N - r
  have hr'_eq : binCoeff N r' = binCoeff N r := by
    dsimp [r']; split
    · rfl
    · exact binCoeff_symm_p3 N r (by omega)
  have hr'_lo : N ≤ 2 * r' := by dsimp [r']; split <;> omega
  have hr'_hi : r' ≤ ks := by dsimp [r', ks]; split <;> omega
  have hC_dec : ∀ k, N ≤ 2 * k → k < N → binCoeff N (k + 1) ≤ binCoeff N k := fun k hk hkN =>
    Nat.le_of_mul_le_mul_left (by rw [binCoeff_step_p3 N k hkN]; exact Nat.mul_le_mul_right _ (by omega) :
      (k + 1) * binCoeff N (k + 1) ≤ (k + 1) * binCoeff N k) (by omega)
  have hC_le : binCoeff N ks ≤ binCoeff N r := by
    rw [← hr'_eq]
    have hdn : ∀ d, r' + d ≤ N → binCoeff N (r' + d) ≤ binCoeff N r' := fun d => by
      induction d with | zero => intro _; exact Nat.le_refl _ | succ d ihd => intro hd; exact Nat.le_trans (hC_dec (r' + d) (by omega) (by omega)) (ihd (by omega))
    by_cases hN0 : N = 0
    · subst hN0
      have hks0 : ks = 0 := rfl
      have hr'0 : r' = 0 := by dsimp [r']; split <;> omega
      rw [hks0, hr'0]; exact Nat.le_refl _
    · have hks_le_N : ks ≤ N := by dsimp [ks]; omega
      have := hdn (ks - r') (by omega); rwa [show r' + (ks - r') = ks by omega] at this
  calc 4 ^ N ≤ (N + 1) * (binCoeff N ks * 3 ^ ks) := hsum_le
    _ = (N + 1) * 3 ^ ks * binCoeff N ks := by ac_rfl
    _ ≤ (N + 1) * 3 ^ ks * binCoeff N r := Nat.mul_le_mul_left _ hC_le

private theorem natSqrt_le_iff_p3 {a n : Nat} : a ≤ natSqrt n ↔ a * a ≤ n := by
  constructor
  · intro h; have hsp := (natSqrt_spec n).1; rw [Nat.pow_two] at hsp; exact Nat.le_trans (Nat.mul_le_mul h h) hsp
  · intro h
    by_cases hle : a ≤ natSqrt n
    · exact hle
    · exfalso; have hsp := (natSqrt_spec n).2; rw [Nat.pow_two] at hsp
      have := Nat.mul_le_mul (by omega : natSqrt n + 1 ≤ a) (by omega : natSqrt n + 1 ≤ a); omega

private theorem natSqrt_div_cbrt_le_p3 (N : Nat) (hK : 4 ≤ natCbrt N) :
    natSqrt (N / natCbrt N) ≤ natCbrt N + 1 := by
  let K := natCbrt N
  have hlt : N < (K + 1) ^ 3 := (natCbrt_spec N).2
  have hcub : (K + 1) ^ 3 ≤ K * (K + 2) ^ 2 := by
    have e1 : (K + 1) ^ 3 = K * K * K + 3 * (K * K) + 3 * K + 1 := by
      rw [Nat.pow_succ, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul,
          Nat.one_mul, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    have e2 : K * (K + 2) ^ 2 = K * K * K + 4 * (K * K) + 4 * K := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have a1 : K * (K * K) = K * K * K := by ac_rfl
      have a2 : K * (2 * K) = 2 * (K * K) := by ac_rfl
      have a3 : K * (K * 2) = 2 * (K * K) := by ac_rfl
      have a4 : K * (2 * 2) = 4 * K := by ac_rfl
      rw [a1, a2, a3, a4]; omega
    have hK2 : 1 ≤ K * K := Nat.mul_pos (by omega) (by omega)
    omega
  have hdiv : N / K < (K + 2) ^ 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr (by rw [Nat.mul_comm]; omega)
  by_cases hle : natSqrt (N / K) ≤ K + 1
  · exact hle
  · exfalso
    have hsq := (natSqrt_spec (N / K)).1
    have := Nat.pow_le_pow_left (by omega : K + 2 ≤ natSqrt (N / K)) 2
    omega

private theorem bitLen_le_cbrt_p3 (N : Nat) (hK : 30 ≤ natCbrt N) : bitLen N ≤ natCbrt N := by
  let K := natCbrt N
  have hcub_lt : ∀ k, 14 ≤ k → (k + 1) ^ 3 < 2 ^ k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk14 : k = 13
      · subst hk14; decide
      · have hih := ih (by omega)
        have hstep : (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
          have h1 : (k + 2) ^ 3 = (k + 1) ^ 3 + 3 * (k + 1) ^ 2 + 3 * (k + 1) + 1 := by
            rw [show k + 2 = (k + 1) + 1 by omega]; generalize k + 1 = m
            rw [Nat.pow_succ, Nat.pow_two, Nat.pow_succ, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add,
              Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.mul_one, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
          have h2 : 4 * (k + 1) ^ 2 ≤ (k + 1) ^ 3 := by rw [Nat.pow_succ (k + 1) 2, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
          have h3 : 3 * (k + 1) + 1 ≤ (k + 1) ^ 2 := by rw [Nat.pow_two]; have := Nat.mul_le_mul_right (k + 1) (by omega : 4 ≤ k + 1); omega
          omega
        rw [show k + 1 + 1 = k + 2 by omega, Nat.pow_succ 2 k]; omega
  have hN_lt_pow : N < 2 ^ K := Nat.lt_trans (natCbrt_spec N).2 (hcub_lt K (by omega))
  have hN1 : 1 ≤ N := by
    have hsp : K ^ 3 ≤ N := (natCbrt_spec N).1; have : 0 < K ^ 3 := Nat.pow_pos (by dsimp [K]; omega); omega
  have hbl := (bitLen_spec N).2 hN1
  by_cases hle : bitLen N ≤ K
  · exact hle
  · exfalso
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp [K] at hle ⊢; omega : K ≤ bitLen N - 1); omega

-- ============================================================================
-- SECTION 1: Pure-Integer Sampling-Without-Replacement Martingale Corridor
-- ============================================================================

private theorem sum_ones_take_fixedWeight_p3 (m k d : Nat) (hd : d ≤ m) :
    m * ((fixedWeightWords m k).map (fun u => ones (u.take d))).sum = d * k * binCoeff m k := by
  induction m generalizing k d with
  | zero =>
    have hd0 : d = 0 := by omega
    subst hd0
    simp
  | succ m ih =>
    cases d with
    | zero =>
      have : (fixedWeightWords (m + 1) k).map (fun u => ones (u.take 0)) = (fixedWeightWords (m + 1) k).map (fun _ => 0) :=
        List.map_congr_left (fun _ _ => rfl)
      rw [this, list_sum_map_const_nat_p3]; simp
    | succ d' =>
      cases k with
      | zero =>
        rw [fixedWeightWords_succ_zero_p3, List.map_map]
        have hF : (fixedWeightWords m 0).map ((fun u => ones (u.take (d' + 1))) ∘ (false :: ·)) =
            (fixedWeightWords m 0).map (fun u => ones (u.take d')) :=
          List.map_congr_left (fun u _ => by simp [ones])
        have h0 : ((fixedWeightWords m 0).map (fun u => ones (u.take d'))).sum = 0 := by
          by_cases hm0 : m = 0
          · subst hm0
            have hd0 : d' = 0 := by omega
            subst hd0
            simp [fixedWeightWords, allBoolLists, ones]
          · have hih := ih 0 d' (by omega); simp at hih; exact (Nat.mul_eq_zero.mp hih).resolve_left hm0
        rw [hF, h0]; simp
      | succ k' =>
        by_cases hk : k' + 1 > m + 1
        · have hnil : fixedWeightWords (m + 1) (k' + 1) = [] := by
            rw [← List.length_eq_zero, fixedWeightWords_length, binCoeff_of_lt_p3 _ _ hk]
          rw [hnil, binCoeff_of_lt_p3 _ _ hk]; simp
        · by_cases hm0 : m = 0
          · subst hm0
            have hd0 : d' = 0 := by omega
            have hk0 : k' = 0 := by omega
            subst hd0
            subst hk0
            decide
          · rw [fixedWeightWords_succ_eq_p3, List.map_append, nat_sum_append_p3, List.map_map, List.map_map]
            have hF : (fixedWeightWords m (k' + 1)).map ((fun u => ones (u.take (d' + 1))) ∘ (false :: ·)) =
                (fixedWeightWords m (k' + 1)).map (fun u => ones (u.take d')) :=
              List.map_congr_left (fun u _ => by simp only [Function.comp_def, List.take_succ_cons, ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add])
            have hT : ((fixedWeightWords m k').map ((fun u => ones (u.take (d' + 1))) ∘ (true :: ·))).sum =
                binCoeff m k' + ((fixedWeightWords m k').map (fun u => ones (u.take d'))).sum := by
              have hmap : (fixedWeightWords m k').map ((fun u => ones (u.take (d' + 1))) ∘ (true :: ·)) =
                  (fixedWeightWords m k').map (fun u => 1 + ones (u.take d')) :=
                List.map_congr_left (fun u _ => by simp only [Function.comp_def, List.take_succ_cons, ones, ↓reduceIte])
              rw [hmap, list_sum_map_add_nat_p3, list_sum_map_const_nat_p3, fixedWeightWords_length, Nat.mul_one]
            rw [hF, hT]
            have hih1 := ih (k' + 1) d' (by omega); have hih2 := ih k' d' (by omega)
            have hcm := binCoeff_mul_succ_p3 m k'
            have hcc : (m + 1 - (k' + 1)) * binCoeff (m + 1) (k' + 1) = (m + 1) * binCoeff m (k' + 1) := by
              by_cases hkm : k' + 1 ≤ m
              · exact binCoeff_compl_mul_p3 m (k' + 1) hkm
              · rw [show m + 1 - (k' + 1) = 0 by omega, binCoeff_of_lt_p3 m (k' + 1) (by omega)]; simp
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
                    congr 1
                    have hdist : d' * (m - k') + d' * k' = d' * m := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : k' ≤ m)]
                    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m d']; omega
              _ = m * ((d' + 1) * (k' + 1) * binCoeff (m + 1) (k' + 1)) := by ac_rfl

private theorem sum_falling_sq_fixedWeight_p3 (m k d : Nat) (hm : 2 ≤ m) (hd : d ≤ m) :
    m * (m - 1) * ((fixedWeightWords m k).map (fun u => ones (u.take d) * (ones (u.take d) - 1))).sum =
      d * (d - 1) * k * (k - 1) * binCoeff m k := by
  induction m generalizing k d with
  | zero => omega
  | succ m ih =>
    cases d with
    | zero =>
      have : (fixedWeightWords (m + 1) k).map (fun u => ones (u.take 0) * (ones (u.take 0) - 1)) =
          (fixedWeightWords (m + 1) k).map (fun _ => 0) := List.map_congr_left (fun _ _ => rfl)
      rw [this, list_sum_map_const_nat_p3]; simp
    | succ d' =>
      cases d' with
      | zero =>
        have : (fixedWeightWords (m + 1) k).map (fun u => ones (u.take 1) * (ones (u.take 1) - 1)) =
            (fixedWeightWords (m + 1) k).map (fun _ => 0) := by
          apply List.map_congr_left; intro u _
          have hle : ones (u.take 1) ≤ 1 := by have := ones_le_length (u.take 1); simp at this; omega
          cases h1 : ones (u.take 1) with | zero => simp | succ x => rw [show x = 0 by omega]
        rw [this, list_sum_map_const_nat_p3]; simp
      | succ d'' =>
        by_cases hk1 : k ≤ 1
        · have : (fixedWeightWords (m + 1) k).map (fun u => ones (u.take (d'' + 2)) * (ones (u.take (d'' + 2)) - 1)) =
              (fixedWeightWords (m + 1) k).map (fun _ => 0) := by
            apply List.map_congr_left; intro u hu
            have hu_ones : ones u = k := ((fixedWeightWords_mem_iff _ _ _).mp hu).2
            have hle : ones (u.take (d'' + 2)) ≤ 1 := by have := ones_take_add_drop_p3 u (d'' + 2); omega
            cases h1 : ones (u.take (d'' + 2)) with | zero => simp | succ x => rw [show x = 0 by omega]
          rw [this, list_sum_map_const_nat_p3]; cases k with | zero => simp | succ k0 => rw [show k0 = 0 by omega]; simp
        · by_cases hkgt : k > m + 1
          · have hnil : fixedWeightWords (m + 1) k = [] := by
              rw [← List.length_eq_zero, fixedWeightWords_length, binCoeff_of_lt_p3 _ _ hkgt]
            rw [hnil, binCoeff_of_lt_p3 _ _ hkgt]; simp
          · by_cases hm1 : m = 1
            · subst hm1
              have hd0 : d'' = 0 := by omega
              have hk2 : k = 2 := by omega
              subst hd0
              subst hk2
              decide
            · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
              rw [fixedWeightWords_succ_eq_p3, List.map_append, nat_sum_append_p3, List.map_map, List.map_map]
              have hF : (fixedWeightWords m (k' + 1)).map ((fun u => ones (u.take (d'' + 2)) * (ones (u.take (d'' + 2)) - 1)) ∘ (false :: ·)) =
                  (fixedWeightWords m (k' + 1)).map (fun u => ones (u.take (d'' + 1)) * (ones (u.take (d'' + 1)) - 1)) :=
                List.map_congr_left (fun u _ => by simp only [Function.comp_def, List.take_succ_cons, ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add])
              have hT : ((fixedWeightWords m k').map ((fun u => ones (u.take (d'' + 2)) * (ones (u.take (d'' + 2)) - 1)) ∘ (true :: ·))).sum =
                  ((fixedWeightWords m k').map (fun u => ones (u.take (d'' + 1)) * (ones (u.take (d'' + 1)) - 1))).sum +
                  2 * ((fixedWeightWords m k').map (fun u => ones (u.take (d'' + 1)))).sum := by
                have hmap : (fixedWeightWords m k').map ((fun u => ones (u.take (d'' + 2)) * (ones (u.take (d'' + 2)) - 1)) ∘ (true :: ·)) =
                    (fixedWeightWords m k').map (fun u => ones (u.take (d'' + 1)) * (ones (u.take (d'' + 1)) - 1) + 2 * ones (u.take (d'' + 1))) := by
                  apply List.map_congr_left; intro u _; simp only [Function.comp_def, List.take_succ_cons, ones, ↓reduceIte]
                  generalize ones (u.take (d'' + 1)) = x; cases x with
                  | zero => simp
                  | succ y => rw [show 1 + (y + 1) - 1 = y + 1 by omega, show y + 1 - 1 = y by omega,
                      Nat.add_mul 1 (y + 1) (y + 1), Nat.one_mul, Nat.mul_add (y + 1) y 1, Nat.mul_one]; omega
                rw [hmap, list_sum_map_add_nat_p3, ← list_sum_map_mul_left_nat_p3]
              have hih1 := ih (k' + 1) (d'' + 1) (by omega) (by omega); have hih2 := ih k' (d'' + 1) (by omega) (by omega)
              have hs2 := sum_ones_take_fixedWeight_p3 m k' (d'' + 1) (by omega)
              have hcm := binCoeff_mul_succ_p3 m k'
              have hcc : (m + 1 - (k' + 1)) * binCoeff (m + 1) (k' + 1) = (m + 1) * binCoeff m (k' + 1) := by
                by_cases hkm : k' + 1 ≤ m
                · exact binCoeff_compl_mul_p3 m (k' + 1) hkm
                · rw [show m + 1 - (k' + 1) = 0 by omega, binCoeff_of_lt_p3 m (k' + 1) (by omega)]; simp
              apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m - 1)
              have hsub_d' : d'' + 1 - 1 = d'' := by omega
              have hsub_k : k' + 1 - 1 = k' := by omega
              rw [show m + 1 - 1 = m by omega, show d'' + 2 - 1 = d'' + 1 by omega, hsub_k]
              rw [hsub_d', hsub_k] at hih1; rw [hsub_d'] at hih2
              rw [hF, hT]
              let F1 := ((fixedWeightWords m (k' + 1)).map (fun u => ones (u.take (d'' + 1)) * (ones (u.take (d'' + 1)) - 1))).sum
              let F2 := ((fixedWeightWords m k').map (fun u => ones (u.take (d'' + 1)) * (ones (u.take (d'' + 1)) - 1))).sum
              let S2 := ((fixedWeightWords m k').map (fun u => ones (u.take (d'' + 1)))).sum
              change (m - 1) * ((m + 1) * m * (F1 + (F2 + 2 * S2))) = _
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
                    congr 1
                    have hdist : d'' * (m - k') + d'' * (k' - 1) = d'' * (m - 1) := by rw [← Nat.mul_add, show (m - k') + (k' - 1) = m - 1 by omega]
                    rw [hdist, Nat.mul_add, Nat.mul_comm d'' (m - 1)]; omega
                _ = (m - 1) * ((d'' + 2) * (d'' + 1) * (k' + 1) * k' * binCoeff (m + 1) (k' + 1)) := by ac_rfl

private theorem int_mul_pred_p3 (n : Nat) : (n : Int) * ((n - 1 : Nat) : Int) = (n : Int) * (n : Int) - (n : Int) := by
  cases n with
  | zero => simp
  | succ a =>
    rw [show a + 1 - 1 = a by omega]
    have hI : ((a + 1 : Nat) : Int) * (a : Int) + ((a + 1 : Nat) : Int) = ((a + 1 : Nat) : Int) * ((a + 1 : Nat) : Int) := by
      exact_mod_cast (show (a + 1) * a + (a + 1) = (a + 1) * (a + 1) by rw [Nat.mul_add, Nat.mul_one])
    omega

private theorem sum_Y_sq_fixedWeight_p3 (M s h : Nat) (hM : 2 ≤ M) (hs : s ≤ M) (hh : h ≤ M) :
    ((M - 1 : Nat) : Int) * ((fixedWeightWords M s).map (fun u =>
        let y : Int := (M : Int) * (ones (u.take h) : Int) - (s : Int) * (h : Int); y * y)).sum =
      (s : Int) * ((M - s : Nat) : Int) * (h : Int) * ((M - h : Nat) : Int) * (binCoeff M s : Int) := by
  let L := fixedWeightWords M s; let S1 : Nat := (L.map (fun u => ones (u.take h))).sum
  let F2 : Nat := (L.map (fun u => ones (u.take h) * (ones (u.take h) - 1))).sum; let C : Nat := binCoeff M s
  have hLlen : L.length = C := fixedWeightWords_length M s
  have hS1 : (M : Int) * (S1 : Int) = (h : Int) * (s : Int) * (C : Int) := by exact_mod_cast sum_ones_take_fixedWeight_p3 M s h hh
  have hF2 : (M : Int) * ((M - 1 : Nat) : Int) * (F2 : Int) = (h : Int) * ((h - 1 : Nat) : Int) * (s : Int) * ((s - 1 : Nat) : Int) * (C : Int) := by
    exact_mod_cast sum_falling_sq_fixedWeight_p3 M s h hM hh
  have hexpand : (L.map (fun u => let y : Int := (M : Int) * (ones (u.take h) : Int) - (s : Int) * (h : Int); y * y)).sum =
      (M : Int) * (M : Int) * ((F2 : Int) + (S1 : Int)) - 2 * (M : Int) * (s : Int) * (h : Int) * (S1 : Int) + (s : Int) * (s : Int) * (h : Int) * (h : Int) * (C : Int) := by
    have hmap : L.map (fun u => let y : Int := (M : Int) * (ones (u.take h) : Int) - (s : Int) * (h : Int); y * y) =
      L.map (fun u => (M : Int) * (M : Int) * (((ones (u.take h) * (ones (u.take h) - 1) : Nat) : Int) + (ones (u.take h) : Int)) +
        ((-(2 * (M : Int) * (s : Int) * (h : Int))) * (ones (u.take h) : Int) + (s : Int) * (s : Int) * (h : Int) * (h : Int))) := by
      apply List.map_congr_left; intro u _
      have hx2 : ((ones (u.take h) * (ones (u.take h) - 1) : Nat) : Int) + (ones (u.take h) : Int) = (ones (u.take h) : Int) * (ones (u.take h) : Int) := by
        have := int_mul_pred_p3 (ones (u.take h)); push_cast; omega
      dsimp only; rw [hx2]; generalize (ones (u.take h) : Int) = x; generalize (M : Int) = mI; generalize (s : Int) = sI; generalize (h : Int) = hI
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.neg_mul]
      have a1 : mI * x * (mI * x) = mI * mI * (x * x) := by ac_rfl
      have a2 : mI * x * (sI * hI) = mI * sI * hI * x := by ac_rfl
      have a3 : sI * hI * (mI * x) = mI * sI * hI * x := by ac_rfl
      have a4 : sI * hI * (sI * hI) = sI * sI * hI * hI := by ac_rfl
      have a5 : 2 * mI * sI * hI * x = mI * sI * hI * x + mI * sI * hI * x := by rw [show (2 : Int) = 1 + 1 by decide, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
      rw [a1, a2, a3, a4, a5]; omega
    rw [hmap, list_sum_map_add_int_p3, list_sum_map_add_int_p3, list_sum_map_mul_left_int_p3, list_sum_map_add_int_p3,
        list_sum_map_mul_left_int_p3, list_sum_map_const_int_p3, hLlen, ← int_sum_map_natCast_p3, ← int_sum_map_natCast_p3]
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
      rw [Int.sub_mul, Int.one_mul, Int.sub_mul]
      have a1 : mI * mI * (hI * sI) = mI * mI * sI * hI := by ac_rfl
      have a2 : mI * (hI * sI) = mI * sI * hI := by ac_rfl
      rw [a1, a2]
    have e3 : 2 * (mI - 1) * sI * hI * (hI * sI) = 2 * (mI * sI * sI * hI * hI) - 2 * (sI * sI * hI * hI) := by
      rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.sub_mul, Int.sub_mul]
      have a1 : 2 * mI * sI * hI * (hI * sI) = 2 * (mI * sI * sI * hI * hI) := by ac_rfl
      have a2 : 2 * sI * hI * (hI * sI) = 2 * (sI * sI * hI * hI) := by ac_rfl
      rw [a1, a2]
    have e4 : (mI - 1) * (sI * sI * hI * hI) = mI * sI * sI * hI * hI - sI * sI * hI * hI := by
      rw [Int.sub_mul, Int.one_mul]
      have a1 : mI * (sI * sI * hI * hI) = mI * sI * sI * hI * hI := by ac_rfl
      rw [a1]
    have e5 : sI * (mI - sI) * hI * (mI - hI) = mI * mI * sI * hI - mI * sI * sI * hI - mI * sI * hI * hI + sI * sI * hI * hI := by
      rw [Int.mul_sub sI mI sI, Int.sub_mul, Int.mul_sub, Int.sub_mul, Int.sub_mul]
      have a1 : sI * mI * hI * mI = mI * mI * sI * hI := by ac_rfl
      have a2 : sI * sI * hI * mI = mI * sI * sI * hI := by ac_rfl
      have a3 : sI * mI * hI * hI = mI * sI * hI * hI := by ac_rfl
      rw [a1, a2, a3]
      omega
    rw [e1, e2, e3, e4, e5]; omega
  have hre : (h : Int) * ((h - 1 : Nat) : Int) * (s : Int) * ((s - 1 : Nat) : Int) = ((h : Int) * (h : Int) - (h : Int)) * ((s : Int) * (s : Int) - (s : Int)) := by
    rw [← int_mul_pred_p3 h, ← int_mul_pred_p3 s]; ac_rfl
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

private theorem martingale_fiber_sq_ge_p3 (M s h t : Nat) (v : List Bool)
    (ht : t ≤ h) (hh : h < M) (hvlen : v.length = t) (hva : ones v ≤ s) :
    let m := M - t; let k := s - ones v; let yt : Int := (M : Int) * (ones v : Int) - (s : Int) * (t : Int)
    ((m : Int) * (m : Int)) * ((fixedWeightWords m k).map (fun w =>
        let yh : Int := (M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int); yh * yh)).sum ≥
    (((M - h : Nat) : Int) * ((M - h : Nat) : Int)) * (yt * yt) * (binCoeff m k : Int) := by
  intro m k yt
  let d := h - t
  have hdm : d ≤ m := by omega
  have htake : ∀ w : List Bool, ones ((v ++ w).take h) = ones v + ones (w.take d) := fun w => by
    rw [take_append_of_ge_p3 v w (by omega : v.length ≤ h), hvlen, ones_append]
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
      have a6 : tI * (sI * hI) = sI * hI * tI := by ac_rfl
      rw [a1, a2, a3, a4, a5, a6]
      omega
    have eR1 : (MI - hI) * (MI * aI - sI * tI) = MI * MI * aI - MI * hI * aI - MI * sI * tI + sI * hI * tI := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : MI * (MI * aI) = MI * MI * aI := by ac_rfl
      have a2 : hI * (MI * aI) = MI * hI * aI := by ac_rfl
      have a3 : MI * (sI * tI) = MI * sI * tI := by ac_rfl
      have a4 : hI * (sI * tI) = sI * hI * tI := by ac_rfl
      rw [a1, a2, a3, a4]
      omega
    have eR2 : MI * ((MI - tI) * xI - (hI - tI) * (sI - aI)) = MI * MI * xI - MI * tI * xI - MI * sI * hI + MI * hI * aI + MI * sI * tI - MI * tI * aI := by
      rw [Int.sub_mul MI tI xI, Int.sub_mul hI tI, Int.mul_sub hI sI aI, Int.mul_sub tI sI aI, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a1 : MI * (MI * xI) = MI * MI * xI := by ac_rfl
      have a2 : MI * (tI * xI) = MI * tI * xI := by ac_rfl
      have a3 : MI * (hI * sI) = MI * sI * hI := by ac_rfl
      have a4 : MI * (hI * aI) = MI * hI * aI := by ac_rfl
      have a5 : MI * (tI * sI) = MI * sI * tI := by ac_rfl
      have a6 : MI * (tI * aI) = MI * tI * aI := by ac_rfl
      rw [a1, a2, a3, a4, a5, a6]
      omega
    rw [eL, eR1, eR2]; omega
  have hsum_z : ((fixedWeightWords m k).map (fun w => (M : Int) * ((m : Int) * (ones (w.take d) : Int) - (d : Int) * (k : Int)))).sum = 0 := by
    rw [list_sum_map_mul_left_int_p3]
    have hcongr : (fixedWeightWords m k).map (fun w => (m : Int) * (ones (w.take d) : Int) - (d : Int) * (k : Int)) =
        (fixedWeightWords m k).map (fun w => (m : Int) * (ones (w.take d) : Int) + (-(d : Int) * (k : Int))) :=
      List.map_congr_left (fun _ _ => by rw [Int.neg_mul]; omega)
    rw [hcongr, list_sum_map_add_int_p3, list_sum_map_mul_left_int_p3, ← int_sum_map_natCast_p3, list_sum_map_const_int_p3, fixedWeightWords_length]
    have hsI : (m : Int) * (((fixedWeightWords m k).map (fun u => ones (u.take d))).sum : Int) = (d : Int) * (k : Int) * (binCoeff m k : Int) := by
      exact_mod_cast sum_ones_take_fixedWeight_p3 m k d hdm
    rw [hsI, Int.neg_mul, Int.mul_neg, Int.mul_comm (binCoeff m k : Int)]; omega
  let A : Int := ((M - h : Nat) : Int) * yt
  have hge_pt : ∀ w ∈ fixedWeightWords m k, let yh : Int := (M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int)
      let z : Int := (M : Int) * ((m : Int) * (ones (w.take d) : Int) - (d : Int) * (k : Int))
      A * A + (2 * A) * z ≤ (m : Int) * (m : Int) * (yh * yh) := by
    intro w _; dsimp only
    have hsq : (m : Int) * (m : Int) * (((M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int)) * ((M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int))) =
        ((m : Int) * ((M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int))) * ((m : Int) * ((M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int))) := by ac_rfl
    rw [hsq, hident w]; generalize (M : Int) * ((m : Int) * (ones (w.take d) : Int) - (d : Int) * (k : Int)) = z
    have hz2 := int_sq_nonneg_p3 z
    have hexp : (A + z) * (A + z) = A * A + (2 * A) * z + z * z := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm z A, show (2 : Int) = 1 + 1 by decide, Int.add_mul, Int.one_mul, Int.add_mul]; omega
    change A * A + 2 * A * z ≤ (A + z) * (A + z); omega
  have hsum_le := list_sum_map_le_int_p3 (fixedWeightWords m k)
    (fun w => A * A + (2 * A) * ((M : Int) * ((m : Int) * (ones (w.take d) : Int) - (d : Int) * (k : Int))))
    (fun w => (m : Int) * (m : Int) * (((M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int)) * ((M : Int) * (ones ((v ++ w).take h) : Int) - (s : Int) * (h : Int)))) hge_pt
  rw [list_sum_map_add_int_p3, list_sum_map_const_int_p3, fixedWeightWords_length, list_sum_map_mul_left_int_p3,
      hsum_z, Int.mul_zero, Int.add_zero, list_sum_map_mul_left_int_p3] at hsum_le
  have hAA : (binCoeff m k : Int) * (A * A) = (((M - h : Nat) : Int) * ((M - h : Nat) : Int)) * (yt * yt) * (binCoeff m k : Int) := by dsimp only [A]; ac_rfl
  rwa [hAA] at hsum_le

private def exitAtBool_p3 (M s c t : Nat) (u : List Bool) : Bool :=
  decide (s * t + c * (M - t) ≤ M * ones (u.take t) ∨ M * ones (u.take t) + c * (M - t) ≤ s * t)

private theorem exitAtBool_sq_ge_p3 (M s c t : Nat) (u : List Bool) (hex : exitAtBool_p3 M s c t u = true) :
    let yt : Int := (M : Int) * (ones (u.take t) : Int) - (s : Int) * (t : Int)
    ((c : Int) * (c : Int)) * (((M - t : Nat) : Int) * ((M - t : Nat) : Int)) ≤ yt * yt := by
  intro yt; simp only [exitAtBool_p3, decide_eq_true_eq] at hex
  let thr : Int := (c : Int) * ((M - t : Nat) : Int)
  have hthr_nn : 0 ≤ thr := Int.mul_nonneg (Int.ofNat_nonneg c) (Int.ofNat_nonneg (M - t))
  have hre : ((c : Int) * (c : Int)) * (((M - t : Nat) : Int) * ((M - t : Nat) : Int)) = thr * thr := by dsimp only [thr]; ac_rfl
  rw [hre]; rcases hex with hpos | hneg
  · have hp : thr ≤ yt := by dsimp [thr, yt]; omega
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hp hthr_nn) (Int.mul_le_mul_of_nonneg_right hp (by omega))
  · have hn : thr ≤ -yt := by dsimp [thr, yt]; omega
    have h2 := Int.mul_le_mul_of_nonneg_right hn (by omega : 0 ≤ -yt); rw [Int.neg_mul_neg] at h2
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hn hthr_nn) h2

private def isFirstExitPrefix_p3 (M s c t : Nat) (v : List Bool) : Bool :=
  exitAtBool_p3 M s c t v && (List.range t).all (fun t' => !exitAtBool_p3 M s c t' v)

private def hasHalfExit_p3 (M s c h : Nat) (u : List Bool) : Bool :=
  (List.range (h + 1)).any (fun t => exitAtBool_p3 M s c t u)

private theorem exitAtBool_take_eq_p3 (M s c t' t : Nat) (u : List Bool) (hle : t' ≤ t) :
    exitAtBool_p3 M s c t' (u.take t) = exitAtBool_p3 M s c t' u := by
  simp only [exitAtBool_p3, List.take_take, Nat.min_eq_left hle]

private theorem exitAtBool_append_eq_p3 (M s c t' : Nat) (v w : List Bool) (hle : t' ≤ v.length) :
    exitAtBool_p3 M s c t' (v ++ w) = exitAtBool_p3 M s c t' v := by
  simp only [exitAtBool_p3, take_append_of_le_p3 v w hle]

/-- Minimum exit time on the finite prefix `0 .. h`. -/
private theorem exists_min_exit_p3 (M s c h : Nat) (u : List Bool) (hex : hasHalfExit_p3 M s c h u = true) :
    ∃ t ≤ h, exitAtBool_p3 M s c t u = true ∧ ∀ t' < t, exitAtBool_p3 M s c t' u = false := by
  induction h with
  | zero =>
    simp only [hasHalfExit_p3, List.any_eq_true, List.mem_range] at hex
    rcases hex with ⟨t, ht, hok⟩
    have ht0 : t = 0 := by omega
    subst ht0; exact ⟨0, Nat.le_refl 0, hok, fun _ ht' => by omega⟩
  | succ n ih =>
    by_cases hprev : hasHalfExit_p3 M s c n u = true
    · rcases ih hprev with ⟨t, ht, hok, hmin⟩; exact ⟨t, by omega, hok, hmin⟩
    · simp only [hasHalfExit_p3, List.any_eq_true, List.mem_range] at hex
      rcases hex with ⟨t, ht, hok⟩
      have hnone : ∀ t' ≤ n, exitAtBool_p3 M s c t' u = false := by
        intro t' ht'
        cases hv : exitAtBool_p3 M s c t' u
        · rfl
        · exfalso
          exact hprev (List.any_eq_true.mpr ⟨t', List.mem_range.mpr (by omega), hv⟩)
      have hteq : t = n + 1 := by
        by_cases hle : t ≤ n
        · have := hnone t hle; rw [this] at hok; exact Bool.noConfusion hok
        · omega
      subst hteq
      exact ⟨n + 1, Nat.le_refl _, hok, fun t' ht' => hnone t' (by omega)⟩

private theorem kolmogorov_half_bad_le_p3 (M s : Nat) (hM : 2 ≤ M) (hs : s ≤ M) :
    let h := M / 2; let c := natSqrt M + 2
    4 * ((fixedWeightWords M s).filter (hasHalfExit_p3 M s c h)).length ≤ binCoeff M s := by
  intro h c
  have hh_lt : h < M := by dsimp [h]; omega
  have hh_le_Mh : h ≤ M - h := by dsimp [h]; omega
  have hMh_pos : 0 < M - h := by omega
  let fiberOf : Nat × List Bool → List (List Bool) := fun p => (fixedWeightWords (M - p.1) (s - ones p.2)).map (p.2 ++ ·)
  let exitPairs : List (Nat × List Bool) := (List.range (h + 1)).flatMap fun t =>
    ((allBoolLists t).filter (fun v => decide (ones v ≤ s) && isFirstExitPrefix_p3 M s c t v)).map (fun v => (t, v))
  have hexitPairs_nd : exitPairs.Nodup := nodup_flatMap_p3 _ _ (List.nodup_range _)
    (fun t _ => nodup_map_inj_p3 (fun v => (t, v)) _ ((allBoolLists_nodup t).filter _) (fun _ _ _ _ h => (Prod.mk.inj h).2))
    (fun _ _ _ _ hne _ hx1 hx2 => by rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp hx2 with ⟨_, _, h⟩; exact hne (Prod.mk.inj h).1.symm)
  have hpair_props : ∀ p ∈ exitPairs, p.1 ≤ h ∧ p.2.length = p.1 ∧ ones p.2 ≤ s ∧ exitAtBool_p3 M s c p.1 p.2 = true ∧ ∀ t' < p.1, exitAtBool_p3 M s c t' p.2 = false := by
    intro p hp; rcases List.mem_flatMap.mp hp with ⟨t, ht_mem, hp_t⟩; rcases List.mem_map.mp hp_t with ⟨v, hv_f, rfl⟩
    have ht : t ≤ h := by have := List.mem_range.mp ht_mem; omega
    simp only [List.mem_filter, allBoolLists_mem_iff, Bool.and_eq_true, decide_eq_true_eq, isFirstExitPrefix_p3, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hv_f
    exact ⟨ht, hv_f.1, hv_f.2.1, hv_f.2.2.1, fun t' ht' => hv_f.2.2.2 t' ht'⟩
  let badUnion := exitPairs.flatMap fiberOf
  have hbadUnion_nd : badUnion.Nodup := nodup_flatMap_p3 exitPairs fiberOf hexitPairs_nd
    (fun p _ => nodup_map_inj_p3 (p.2 ++ ·) _ (fixedWeightWords_nodup _ _) (fun _ _ _ _ h => List.append_cancel_left h))
    (fun p1 hp1 p2 hp2 hne _ hu1 hu2 => by
      obtain ⟨_, hv1, _, hex1, hmin1⟩ := hpair_props p1 hp1; obtain ⟨_, hv2, _, hex2, hmin2⟩ := hpair_props p2 hp2
      rcases List.mem_map.mp hu1 with ⟨w1, _, rfl⟩; rcases List.mem_map.mp hu2 with ⟨w2, _, hEq⟩
      have ht_eq : p1.1 = p2.1 := by
        by_cases hlt : p1.1 < p2.1
        · have h1 := exitAtBool_append_eq_p3 M s c p1.1 p1.2 w1 (by omega); rw [← hEq] at h1
          have h12 := h1.symm.trans (exitAtBool_append_eq_p3 M s c p1.1 p2.2 w2 (by omega)); rw [hex1, hmin2 p1.1 hlt] at h12; exact Bool.noConfusion h12
        · by_cases hgt : p2.1 < p1.1
          · have h1 := exitAtBool_append_eq_p3 M s c p2.1 p1.2 w1 (by omega); rw [← hEq] at h1
            have h12 := h1.symm.trans (exitAtBool_append_eq_p3 M s c p2.1 p2.2 w2 (by omega)); rw [hmin1 p2.1 hgt, hex2] at h12; exact Bool.noConfusion h12
          · omega
      have htake := congrArg (List.take p1.1) hEq
      rw [take_append_of_le_p3 p2.2 w2 (by omega), take_append_of_le_p3 p1.2 w1 (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htake
      exact hne (Prod.ext ht_eq htake.symm))
  have hbadUnion_sub : ∀ u ∈ badUnion, u ∈ fixedWeightWords M s := by
    intro u hu; rcases List.mem_flatMap.mp hu with ⟨p, hp, hu_p⟩; obtain ⟨ht, hv_len, hva, _, _⟩ := hpair_props p hp
    rcases List.mem_map.mp hu_p with ⟨w, hw, rfl⟩; obtain ⟨hw_len, hw_ones⟩ := (fixedWeightWords_mem_iff _ _ _).mp hw
    exact (fixedWeightWords_mem_iff M s _).mpr ⟨by simp [hv_len, hw_len]; omega, by simp [ones_append, hw_ones]; omega⟩
  let halfBad := (fixedWeightWords M s).filter (hasHalfExit_p3 M s c h)
  have hcard_le : halfBad.length ≤ badUnion.length := nodup_length_le_of_subset_p3 halfBad badUnion ((fixedWeightWords_nodup M s).filter _) (fun u hu => by
    simp only [halfBad, List.mem_filter, fixedWeightWords_mem_iff] at hu; obtain ⟨⟨hu_len, hu_ones⟩, hex⟩ := hu
    obtain ⟨t, ht, hok, hmin⟩ := exists_min_exit_p3 M s c h u hex; let v := u.take t; let w := u.drop t
    have hv_len : v.length = t := by simp [v, hu_len]; omega
    have hva : ones v ≤ s := by dsimp [v]; have := ones_take_add_drop_p3 u t; omega
    have hp_mem : (t, v) ∈ exitPairs := List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨v, by
      simp only [List.mem_filter, allBoolLists_mem_iff, Bool.and_eq_true, decide_eq_true_eq, isFirstExitPrefix_p3, List.all_eq_true, List.mem_range, Bool.not_eq_true']
      exact ⟨hv_len, hva, by rwa [exitAtBool_take_eq_p3 M s c t t u (Nat.le_refl t)], fun t' ht' => by rw [exitAtBool_take_eq_p3 M s c t' t u (by omega)]; exact hmin t' ht'⟩, rfl⟩⟩
    exact List.mem_flatMap.mpr ⟨(t, v), hp_mem, List.mem_map.mpr ⟨w, (fixedWeightWords_mem_iff _ _ _).mpr ⟨by simp [w, hu_len], by have := ones_take_add_drop_p3 u t; dsimp [v, w]; omega⟩, List.take_append_drop t u⟩⟩)
  let sqY : List Bool → Int := fun u => let yh : Int := (M : Int) * (ones (u.take h) : Int) - (s : Int) * (h : Int); yh * yh
  have hfiber_lb : ∀ p ∈ exitPairs, (((M - h : Nat) : Int) * ((M - h : Nat) : Int)) * ((c : Int) * (c : Int)) * ((fiberOf p).length : Int) ≤ ((fiberOf p).map sqY).sum := by
    intro p hp; obtain ⟨ht, hv_len, hva, hex, _⟩ := hpair_props p hp
    have hfib := martingale_fiber_sq_ge_p3 M s h p.1 p.2 ht hh_lt hv_len hva
    have hex_sq := exitAtBool_sq_ge_p3 M s c p.1 p.2 hex; rw [List.take_of_length_le (by omega : p.2.length ≤ p.1)] at hex_sq
    let mI : Int := ((M - p.1 : Nat) : Int); have hmI2_pos : 0 < mI * mI := Int.mul_pos (by dsimp [mI]; omega) (by dsimp [mI]; omega)
    rw [show (fiberOf p).length = binCoeff (M - p.1) (s - ones p.2) by simp [fiberOf, fixedWeightWords_length]]
    have hmap_fib : ((fiberOf p).map sqY).sum = ((fixedWeightWords (M - p.1) (s - ones p.2)).map (fun w => let yh : Int := (M : Int) * (ones ((p.2 ++ w).take h) : Int) - (s : Int) * (h : Int); yh * yh)).sum := by
      simp [fiberOf, List.map_map, sqY, Function.comp_def]
    rw [hmap_fib]
    have hstep1 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hex_sq (int_sq_nonneg_p3 ((M - h : Nat) : Int))) (Int.ofNat_nonneg (binCoeff (M - p.1) (s - ones p.2)))
    have hre : (mI * mI) * ((((M - h : Nat) : Int) * ((M - h : Nat) : Int)) * ((c : Int) * (c : Int)) * (binCoeff (M - p.1) (s - ones p.2) : Int)) =
        (((M - h : Nat) : Int) * ((M - h : Nat) : Int)) * (((c : Int) * (c : Int)) * (mI * mI)) * (binCoeff (M - p.1) (s - ones p.2) : Int) := by ac_rfl
    exact Int.le_of_mul_le_mul_left (by rw [hre]; exact Int.le_trans hstep1 hfib) hmI2_pos
  have hsum_bad : (((M - h : Nat) : Int) * ((M - h : Nat) : Int)) * ((c : Int) * (c : Int)) * (badUnion.length : Int) ≤ ((fixedWeightWords M s).map sqY).sum := by
    have h1 := list_sum_map_le_int_p3 exitPairs _ _ hfiber_lb
    rw [list_sum_map_mul_left_int_p3, ← int_sum_map_natCast_p3, ← length_flatMap_p3, ← sum_flatMap_int_p3] at h1
    exact Int.le_trans h1 (int_sum_sublist_le_p3 badUnion (fixedWeightWords M s) sqY hbadUnion_nd hbadUnion_sub (fun _ _ => int_sq_nonneg_p3 _))
  have hmul_var : ((M - 1 : Nat) : Int) * ((((M - h : Nat) : Int) * ((M - h : Nat) : Int)) * ((c : Int) * (c : Int)) * (halfBad.length : Int)) ≤
      (s : Int) * ((M - s : Nat) : Int) * (h : Int) * ((M - h : Nat) : Int) * (binCoeff M s : Int) := by
    have hle1 := Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hcard_le) (Int.mul_nonneg (int_sq_nonneg_p3 _) (int_sq_nonneg_p3 _))) hsum_bad
    have hle2 := Int.mul_le_mul_of_nonneg_left hle1 (Int.ofNat_nonneg (M - 1))
    rwa [sum_Y_sq_fixedWeight_p3 M s h hM hs (by omega)] at hle2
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
    have hnn := int_sq_nonneg_p3 ((2 * s : Int) - (M : Int))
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

theorem isCorridorWordBool_eq_true_iff (M s : Nat) (u : List Bool) :
    isCorridorWordBool M s u = true ↔ IsCorridorWord M s u := by
  simp only [isCorridorWordBool, IsCorridorWord, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun t ht => h3 t (by omega)⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun t ht => h3 t (by omega)⟩⟩

/-- **Part I Theorem (`corridor_words_card_ge_half`)**:
    For every `M ≥ 2` and `0 ≤ s ≤ M`, at least half of `D_{M, s}` stays within the `(natSqrt M + 2)` corridor. -/
theorem corridor_words_card_ge_half (M s : Nat) (hM : 2 ≤ M) (hs : s ≤ M) :
    binCoeff M s ≤ 2 * ((fixedWeightWords M s).filter (isCorridorWordBool M s)).length := by
  let h := M / 2; let c := natSqrt M + 2; let D := fixedWeightWords M s
  let bad1 := D.filter (hasHalfExit_p3 M s c h); let bad2 := D.filter (fun u => hasHalfExit_p3 M s c h u.reverse)
  let good := D.filter (isCorridorWordBool M s)
  have hbad1_le : 4 * bad1.length ≤ binCoeff M s := kolmogorov_half_bad_le_p3 M s hM hs
  have hbad2_le : bad2.length ≤ bad1.length := by
    have hle := nodup_length_le_of_subset_p3 (bad2.map List.reverse) bad1
      (nodup_map_inj_p3 List.reverse bad2 ((fixedWeightWords_nodup M s).filter _) (fun _ _ _ _ hxy => List.reverse_inj.mp hxy))
      (fun u hu => by
        rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
        simp only [bad2, bad1, D, List.mem_filter, fixedWeightWords_mem_iff] at hv ⊢
        exact ⟨⟨by simp [hv.1.1], by rw [ones_reverse_p3]; exact hv.1.2⟩, hv.2⟩)
    rwa [List.length_map] at hle
  have hcover : ∀ u ∈ D, u ∈ good ++ bad1 ++ bad2 := by
    intro u hu; obtain ⟨hu_len, hu_ones⟩ := (fixedWeightWords_mem_iff M s u).mp hu
    by_cases h1 : hasHalfExit_p3 M s c h u = true
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hu, h1⟩))
    · by_cases h2 : hasHalfExit_p3 M s c h u.reverse = true
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu, h2⟩)
      · apply List.mem_append_left _; apply List.mem_append_left _; apply List.mem_filter.mpr
        refine ⟨hu, (isCorridorWordBool_eq_true_iff M s u).mpr ⟨hu_len, hu_ones, fun t ht => ?_⟩⟩
        by_cases hth : t ≤ h
        · have hno : exitAtBool_p3 M s c t u = false := by
            cases hv : exitAtBool_p3 M s c t u
            · rfl
            · exact absurd (by simp only [hasHalfExit_p3, List.any_eq_true, List.mem_range]; exact ⟨t, by omega, hv⟩) h1
          simp only [exitAtBool_p3, decide_eq_false_iff_not] at hno
          have hthr_le : c * (M - t) ≤ c * M := Nat.mul_le_mul_left c (by omega); dsimp only [c] at hno hthr_le; omega
        · let t' := M - t
          have ht'_le : t' ≤ h := by dsimp [t', h]; omega
          have hno : exitAtBool_p3 M s c t' u.reverse = false := by
            cases hv : exitAtBool_p3 M s c t' u.reverse
            · rfl
            · exact absurd (by simp only [hasHalfExit_p3, List.any_eq_true, List.mem_range]; exact ⟨t', by omega, hv⟩) h2
          simp only [exitAtBool_p3, decide_eq_false_iff_not] at hno
          have hrev := ones_take_reverse_p3 u t' (by omega); rw [hu_len, hu_ones, show M - t' = t by omega] at hrev
          have hthr_le : c * (M - t') ≤ c * M := Nat.mul_le_mul_left c (by omega)
          have hsum_eq : M * ones (u.reverse.take t') + M * ones (u.take t) = M * s := by rw [← Nat.mul_add, hrev]
          have hst_eq : s * t' + s * t = M * s := by rw [← Nat.mul_add, show t' + t = M by omega, Nat.mul_comm]
          dsimp only [c] at hno hthr_le; omega
  have hle_sum := nodup_length_le_of_subset_p3 D (good ++ bad1 ++ bad2) (fixedWeightWords_nodup M s) hcover
  simp only [List.length_append, D, fixedWeightWords_length] at hle_sum; dsimp only [good, D] at hle_sum; omega

-- ============================================================================
-- SECTION 2: Unnormalized Binomial Moments, Two-Sided Mass & DP on [1/4, 3/4]
-- ============================================================================

private def binomW_p3 (M P Q0 s : Nat) : Nat := binCoeff M s * P ^ s * Q0 ^ (M - s)

private theorem binomW_succ_sum_p3 (M P Q0 : Nat) (f : Nat → Int) :
    ((List.range (M + 2)).map (fun s => (binomW_p3 (M + 1) P Q0 s : Int) * f s)).sum =
      (Q0 : Int) * ((List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * f s)).sum +
      (P : Int) * ((List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * f (s + 1))).sum := by
  have hrange0 : ∀ m, List.range (m + 1) = 0 :: (List.range m).map (· + 1) := fun m =>
    List.ext_getElem (by simp) (fun i _ _ => by cases i <;> simp)
  conv => lhs; rw [hrange0 (M + 1), List.map_cons, List.sum_cons, List.map_map]
  have hstep_map : (List.range (M + 1)).map ((fun s => (binomW_p3 (M + 1) P Q0 s : Int) * f s) ∘ (· + 1)) =
      (List.range (M + 1)).map (fun s =>
        (P : Int) * ((binomW_p3 M P Q0 s : Int) * f (s + 1)) +
        (Q0 : Int) * ((binomW_p3 M P Q0 (s + 1) : Int) * f (s + 1))) := by
    apply List.map_congr_left; intro s hs
    have hsM : s ≤ M := by have := List.mem_range.mp hs; omega
    simp only [Function.comp_def, binomW_p3, binCoeff]
    by_cases hlt : s < M
    · have hpowQ : Q0 ^ (M - s) = Q0 * Q0 ^ (M - (s + 1)) := by
        conv => lhs; rw [show M - s = (M - (s + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hpowP : P ^ (s + 1) = P * P ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
      have hnat : (binCoeff M s + binCoeff M (s + 1)) * P ^ (s + 1) * Q0 ^ (M + 1 - (s + 1)) =
          P * (binCoeff M s * P ^ s * Q0 ^ (M - s)) + Q0 * (binCoeff M (s + 1) * P ^ (s + 1) * Q0 ^ (M - (s + 1))) := by
        rw [show M + 1 - (s + 1) = M - s by omega, Nat.add_mul, Nat.add_mul]
        have a1 : binCoeff M s * P ^ (s + 1) * Q0 ^ (M - s) = P * (binCoeff M s * P ^ s * Q0 ^ (M - s)) := by rw [hpowP]; ac_rfl
        have a2 : binCoeff M (s + 1) * P ^ (s + 1) * Q0 ^ (M - s) = Q0 * (binCoeff M (s + 1) * P ^ (s + 1) * Q0 ^ (M - (s + 1))) := by rw [hpowQ]; ac_rfl
        rw [a1, a2]
      have hint : (((binCoeff M s + binCoeff M (s + 1)) * P ^ (s + 1) * Q0 ^ (M + 1 - (s + 1)) : Nat) : Int) =
          (P : Int) * ((binCoeff M s * P ^ s * Q0 ^ (M - s) : Nat) : Int) +
          (Q0 : Int) * ((binCoeff M (s + 1) * P ^ (s + 1) * Q0 ^ (M - (s + 1)) : Nat) : Int) := by exact_mod_cast hnat
      rw [hint, Int.add_mul, Int.mul_assoc, Int.mul_assoc]
    · have hs_eq : s = M := by omega
      subst s
      rw [binCoeff_of_lt_p3 M (M + 1) (Nat.lt_succ_self M), Nat.add_zero, Nat.zero_mul, Nat.zero_mul]
      simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Int.natCast_zero, Int.zero_mul, Int.mul_zero, Int.add_zero]
      have h1 : binCoeff M M * P ^ (M + 1) = P * (binCoeff M M * P ^ M) := by rw [Nat.pow_succ]; ac_rfl
      have h2 : ((binCoeff M M * P ^ (M + 1) : Nat) : Int) = (P : Int) * ((binCoeff M M * P ^ M : Nat) : Int) := by exact_mod_cast h1
      rw [h2, Int.mul_assoc]
  rw [hstep_map, list_sum_map_add_int_p3, list_sum_map_mul_left_int_p3, list_sum_map_mul_left_int_p3]
  have hQ_shift : (binomW_p3 (M + 1) P Q0 0 : Int) * f 0 +
      (Q0 : Int) * ((List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 (s + 1) : Int) * f (s + 1))).sum =
      (Q0 : Int) * ((List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * f s)).sum := by
    conv => rhs; rw [hrange0 M, List.map_cons, List.sum_cons, List.map_map, Int.mul_add]
    have h0 : (binomW_p3 (M + 1) P Q0 0 : Int) = (Q0 : Int) * (binomW_p3 M P Q0 0 : Int) := by
      simp only [binomW_p3, binCoeff_zero_p3, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.sub_zero, Nat.pow_succ]
      have : Q0 ^ M * Q0 = Q0 * Q0 ^ M := Nat.mul_comm _ _
      exact_mod_cast this
    have hlast : ((List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 (s + 1) : Int) * f (s + 1))).sum =
        ((List.range M).map ((fun s => (binomW_p3 M P Q0 s : Int) * f s) ∘ (· + 1))).sum := by
      rw [List.range_succ, List.map_append, int_sum_append_p3]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero,
        binomW_p3, binCoeff_of_lt_p3 M (M + 1) (Nat.lt_succ_self M), Nat.zero_mul,
        Int.natCast_zero, Int.zero_mul, List.map_map, Function.comp_def]
    rw [h0, Int.mul_assoc, hlast]
  omega

private theorem binomW_central_moments_p3 (M P Q0 : Nat) :
    let D : Int := (P : Int) + (Q0 : Int)
    let y : Nat → Int := fun s => D * (s : Int) - (M : Int) * (P : Int)
    ((List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int))).sum = D ^ M ∧
    ((List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * y s)).sum = 0 ∧
    ((List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 2)).sum =
      (M : Int) * (P : Int) * (Q0 : Int) * D ^ M ∧
    ((List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 4)).sum =
      (M : Int) * (P : Int) * (Q0 : Int) * ((3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) + D ^ 2) * D ^ M := by
  intro D
  induction M with
  | zero =>
    rw [show List.range (0 + 1) = [0] by rfl]
    simp [binomW_p3, binCoeff_zero_p3, int_pow_zero_p3, int_pow_two_p3, int_pow_four_p3]
  | succ M ih =>
    obtain ⟨ih0, ih1, ih2, ih4⟩ := ih
    let yM : Nat → Int := fun s => D * (s : Int) - (M : Int) * (P : Int)
    let yS : Nat → Int := fun s => D * (s : Int) - ((M + 1 : Nat) : Int) * (P : Int)
    have hy0 : ∀ s, yS s = yM s - (P : Int) := fun s => by
      dsimp [yS, yM]; rw [Int.natCast_add M 1, Int.natCast_one, Int.add_mul (M : Int) 1 (P : Int), Int.one_mul]; omega
    have hy1 : ∀ s, yS (s + 1) = yM s + (Q0 : Int) := fun s => by
      dsimp [yS, yM, D]; rw [Int.natCast_add M 1, Int.natCast_add s 1, Int.natCast_one,
          Int.mul_add ((P : Int) + (Q0 : Int)) (s : Int) 1, Int.add_mul (M : Int) 1 (P : Int), Int.mul_one, Int.one_mul]; omega
    have hstep : ∀ (g : Int → Int),
        ((List.range (M + 2)).map (fun s => (binomW_p3 (M + 1) P Q0 s : Int) * g (yS s))).sum =
        ((List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) *
          ((Q0 : Int) * g (yM s - (P : Int)) + (P : Int) * g (yM s + (Q0 : Int))))).sum := by
      intro g
      rw [binomW_succ_sum_p3 M P Q0 (fun s => g (yS s)),
          ← list_sum_map_mul_left_int_p3 (Q0 : Int), ← list_sum_map_mul_left_int_p3 (P : Int), ← list_sum_map_add_int_p3]
      apply congrArg List.sum; apply List.map_congr_left; intro s _
      rw [hy0 s, hy1 s, Int.mul_add]; congr 1 <;> ac_rfl
    have h0 : ((List.range (M + 2)).map (fun s => (binomW_p3 (M + 1) P Q0 s : Int))).sum = D ^ (M + 1) := by
      have h1 := hstep (fun _ => 1); simp only [Int.mul_one] at h1; rw [h1]
      have hmap : (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * ((Q0 : Int) + (P : Int))) =
          (List.range (M + 1)).map (fun s => D * (binomW_p3 M P Q0 s : Int)) :=
        List.map_congr_left fun s _ => by dsimp [D]; rw [Int.mul_comm, Int.add_comm]
      rw [hmap, list_sum_map_mul_left_int_p3, ih0, int_pow_succ_p3, Int.mul_comm]
    have h1 : ((List.range (M + 2)).map (fun s => (binomW_p3 (M + 1) P Q0 s : Int) * yS s)).sum = 0 := by
      have hs := hstep id; dsimp only [id] at hs; rw [hs]
      have hmap : (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) *
          ((Q0 : Int) * (yM s - (P : Int)) + (P : Int) * (yM s + (Q0 : Int)))) =
          (List.range (M + 1)).map (fun s => D * ((binomW_p3 M P Q0 s : Int) * yM s)) :=
        List.map_congr_left fun s _ => by
          have hid : (Q0 : Int) * (yM s - (P : Int)) + (P : Int) * (yM s + (Q0 : Int)) = D * yM s := by
            dsimp [D]; rw [Int.mul_sub, Int.mul_add, Int.add_mul, Int.mul_comm (Q0 : Int) (P : Int)]; omega
          rw [hid]; ac_rfl
      rw [hmap, list_sum_map_mul_left_int_p3, ih1, Int.mul_zero]
    have h2 : ((List.range (M + 2)).map (fun s => (binomW_p3 (M + 1) P Q0 s : Int) * (yS s) ^ 2)).sum =
        ((M + 1 : Nat) : Int) * (P : Int) * (Q0 : Int) * D ^ (M + 1) := by
      have hs := hstep (fun z => z ^ 2); dsimp only at hs; rw [hs]
      have halg : ∀ z : Int, (Q0 : Int) * (z - (P : Int)) ^ 2 + (P : Int) * (z + (Q0 : Int)) ^ 2 =
          D * z ^ 2 + (P : Int) * (Q0 : Int) * D := by
        intro z
        have e1 : (z - (P : Int)) ^ 2 = z ^ 2 - 2 * (P : Int) * z + (P : Int) * (P : Int) := by
          rw [int_pow_two_p3 (z - (P : Int)), int_pow_two_p3 z, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm z (P : Int)]
          have h2p : 2 * (P : Int) * z = 2 * ((P : Int) * z) := by ac_rfl
          omega
        have e2 : (z + (Q0 : Int)) ^ 2 = z ^ 2 + 2 * (Q0 : Int) * z + (Q0 : Int) * (Q0 : Int) := by
          rw [int_pow_two_p3 (z + (Q0 : Int)), int_pow_two_p3 z, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm z (Q0 : Int)]
          have h2q : 2 * (Q0 : Int) * z = 2 * ((Q0 : Int) * z) := by ac_rfl
          omega
        rw [e1, e2]; dsimp [D]; rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add]
        have c1 : (Q0 : Int) * (2 * (P : Int) * z) = (P : Int) * (2 * (Q0 : Int) * z) := by ac_rfl
        have c2 : (Q0 : Int) * ((P : Int) * (P : Int)) = (P : Int) * (Q0 : Int) * (P : Int) := by ac_rfl
        have c3 : (P : Int) * ((Q0 : Int) * (Q0 : Int)) = (P : Int) * (Q0 : Int) * (Q0 : Int) := by ac_rfl
        rw [c1, c2, c3]; omega
      have hmap : (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) *
          ((Q0 : Int) * (yM s - (P : Int)) ^ 2 + (P : Int) * (yM s + (Q0 : Int)) ^ 2)) =
          (List.range (M + 1)).map (fun s =>
            D * ((binomW_p3 M P Q0 s : Int) * (yM s) ^ 2) +
            ((P : Int) * (Q0 : Int) * D) * (binomW_p3 M P Q0 s : Int)) :=
        List.map_congr_left fun s _ => by rw [halg (yM s), Int.mul_add]; congr 1 <;> ac_rfl
      rw [hmap, list_sum_map_add_int_p3, list_sum_map_mul_left_int_p3, list_sum_map_mul_left_int_p3, ih2, ih0]
      rw [Int.natCast_add M 1, Int.natCast_one, int_pow_succ_p3 D M, Int.add_mul (M : Int) 1 (P : Int), Int.one_mul,
          Int.add_mul ((M : Int) * (P : Int)) (P : Int) (Q0 : Int),
          Int.add_mul ((M : Int) * (P : Int) * (Q0 : Int)) ((P : Int) * (Q0 : Int)) (D ^ M * D)]
      have a1 : D * ((M : Int) * (P : Int) * (Q0 : Int) * D ^ M) = (M : Int) * (P : Int) * (Q0 : Int) * (D ^ M * D) := by ac_rfl
      have a2 : (P : Int) * (Q0 : Int) * D * D ^ M = (P : Int) * (Q0 : Int) * (D ^ M * D) := by ac_rfl
      rw [a1, a2]
    have h4 : ((List.range (M + 2)).map (fun s => (binomW_p3 (M + 1) P Q0 s : Int) * (yS s) ^ 4)).sum =
        ((M + 1 : Nat) : Int) * (P : Int) * (Q0 : Int) *
          ((3 * ((M + 1 : Nat) : Int) - 6) * (P : Int) * (Q0 : Int) + D ^ 2) * D ^ (M + 1) := by
      have hs := hstep (fun z => z ^ 4); dsimp only at hs; rw [hs]
      have halg4 : ∀ z : Int, (Q0 : Int) * (z - (P : Int)) ^ 4 + (P : Int) * (z + (Q0 : Int)) ^ 4 =
          D * z ^ 4 + (6 * (P : Int) * (Q0 : Int) * D) * z ^ 2 +
          (4 * (P : Int) * (Q0 : Int) * ((Q0 : Int) - (P : Int)) * D) * z +
          (P : Int) * (Q0 : Int) * D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int)) := by
        intro z
        have hp4 : ∀ a b : Int, (a + b) ^ 4 = a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 + b ^ 4 := by
          intro a b
          have h2a : (a + b) ^ 2 = a * a + 2 * (a * b) + b * b := by
            rw [int_pow_two_p3 (a + b), Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
          have h4a : (a + b) ^ 4 = (a + b) ^ 2 * (a + b) ^ 2 := by
            rw [show (4 : Nat) = 2 + 2 by rfl, int_pow_add_p3 (a + b) 2 2]
          rw [h4a, h2a]
          have p4a : a ^ 4 = a * a * (a * a) := int_pow_four_p3 a
          have p4b : b ^ 4 = b * b * (b * b) := int_pow_four_p3 b
          have p3a : 4 * a ^ 3 * b = 4 * (a * a * (a * b)) := by rw [int_pow_three_p3]; ac_rfl
          have p3b : 4 * a * b ^ 3 = 4 * (a * b * (b * b)) := by rw [int_pow_three_p3]; ac_rfl
          have p22 : 6 * a ^ 2 * b ^ 2 = 6 * (a * a * (b * b)) := by rw [int_pow_two_p3 a, int_pow_two_p3 b]; ac_rfl
          have p2ab : (a * b) * (a * b) = a * a * (b * b) := by ac_rfl
          rw [p4a, p4b, p3a, p3b, p22, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
          have c1 : a * a * (2 * (a * b)) = 2 * (a * a * (a * b)) := by ac_rfl
          have c2 : 2 * (a * b) * (a * a) = 2 * (a * a * (a * b)) := by ac_rfl
          have c3 : 2 * (a * b) * (2 * (a * b)) = 4 * (a * a * (b * b)) := by
            calc 2 * (a * b) * (2 * (a * b)) = 4 * ((a * b) * (a * b)) := by rw [show (4 : Int) = 2 * 2 by rfl]; ac_rfl
              _ = 4 * (a * a * (b * b)) := by rw [p2ab]
          have c4 : b * b * (a * a) = a * a * (b * b) := by ac_rfl
          have c5 : 2 * (a * b) * (b * b) = 2 * (a * b * (b * b)) := by ac_rfl
          have c6 : b * b * (2 * (a * b)) = 2 * (a * b * (b * b)) := by ac_rfl
          rw [c1, c2, c3, c4, c5, c6]; omega
        have e1 : (z - (P : Int)) ^ 4 = z ^ 4 - 4 * z ^ 3 * (P : Int) + 6 * z ^ 2 * (P : Int) ^ 2 -
            4 * z * (P : Int) ^ 3 + (P : Int) ^ 4 := by
          have := hp4 z (-(P : Int)); rw [show z + -(P : Int) = z - (P : Int) by omega] at this; rw [this]
          have n2 : (-(P : Int)) ^ 2 = (P : Int) ^ 2 := by rw [int_pow_two_p3 (-(P : Int)), int_pow_two_p3 (P : Int), Int.neg_mul_neg]
          have n3 : (-(P : Int)) ^ 3 = -((P : Int) ^ 3) := by rw [int_pow_succ_p3 (-(P : Int)) 2, int_pow_succ_p3 (P : Int) 2, n2, Int.mul_neg]
          have n4 : (-(P : Int)) ^ 4 = (P : Int) ^ 4 := by rw [int_pow_succ_p3 (-(P : Int)) 3, int_pow_succ_p3 (P : Int) 3, n3, Int.neg_mul_neg]
          rw [n2, n3, n4, Int.mul_neg, Int.mul_neg]; omega
        have e2 := hp4 z (Q0 : Int); rw [e1, e2]
        have hDsq : D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int)) = (P : Int) ^ 3 + (Q0 : Int) ^ 3 := by
          have hd2 : D ^ 2 = (P : Int) ^ 2 + 2 * (P : Int) * (Q0 : Int) + (Q0 : Int) ^ 2 := by
            dsimp [D]; rw [int_pow_two_p3 ((P : Int) + (Q0 : Int)), int_pow_two_p3 (P : Int), int_pow_two_p3 (Q0 : Int),
              Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (Q0 : Int) (P : Int)]
            have : 2 * (P : Int) * (Q0 : Int) = 2 * ((P : Int) * (Q0 : Int)) := by ac_rfl
            omega
          rw [hd2]; dsimp [D]
          have h2pq : 2 * (P : Int) * (Q0 : Int) = 2 * ((P : Int) * (Q0 : Int)) := by ac_rfl
          have h3pq : 3 * (P : Int) * (Q0 : Int) = 3 * ((P : Int) * (Q0 : Int)) := by ac_rfl
          rw [show (P : Int) ^ 2 + 2 * (P : Int) * (Q0 : Int) + (Q0 : Int) ^ 2 - 3 * (P : Int) * (Q0 : Int) =
            (P : Int) ^ 2 - (P : Int) * (Q0 : Int) + (Q0 : Int) ^ 2 by omega]
          rw [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
          have q1 : (P : Int) * (P : Int) ^ 2 = (P : Int) ^ 3 := by rw [int_pow_succ_p3 (P : Int) 2, Int.mul_comm]
          have q2 : (Q0 : Int) * (Q0 : Int) ^ 2 = (Q0 : Int) ^ 3 := by rw [int_pow_succ_p3 (Q0 : Int) 2, Int.mul_comm]
          have q3 : (P : Int) * ((P : Int) * (Q0 : Int)) = (Q0 : Int) * (P : Int) ^ 2 := by rw [int_pow_two_p3 (P : Int)]; ac_rfl
          have q4 : (P : Int) * (Q0 : Int) ^ 2 = (Q0 : Int) * ((P : Int) * (Q0 : Int)) := by rw [int_pow_two_p3 (Q0 : Int)]; ac_rfl
          rw [q1, q2, q3, q4]; omega
        have hdiff : ((Q0 : Int) - (P : Int)) * D = (Q0 : Int) ^ 2 - (P : Int) ^ 2 := by
          dsimp [D]; rw [Int.sub_mul, Int.mul_add, Int.mul_add, int_pow_two_p3 (Q0 : Int), int_pow_two_p3 (P : Int), Int.mul_comm (Q0 : Int) (P : Int)]; omega
        have hPQD4 : (P : Int) * (Q0 : Int) * D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int)) = (Q0 : Int) * (P : Int) ^ 4 + (P : Int) * (Q0 : Int) ^ 4 := by
          rw [Int.mul_assoc ((P : Int) * (Q0 : Int)), hDsq, Int.mul_add]
          have a1 : (P : Int) * (Q0 : Int) * (P : Int) ^ 3 = (Q0 : Int) * (P : Int) ^ 4 := by rw [int_pow_succ_p3 (P : Int) 3]; ac_rfl
          have a2 : (P : Int) * (Q0 : Int) * (Q0 : Int) ^ 3 = (P : Int) * (Q0 : Int) ^ 4 := by rw [int_pow_succ_p3 (Q0 : Int) 3]; ac_rfl
          rw [a1, a2]
        have hPQD2 : 6 * (P : Int) * (Q0 : Int) * D * z ^ 2 = (Q0 : Int) * (6 * z ^ 2 * (P : Int) ^ 2) + (P : Int) * (6 * z ^ 2 * (Q0 : Int) ^ 2) := by
          dsimp [D]; rw [Int.mul_add, Int.add_mul, int_pow_two_p3 (P : Int), int_pow_two_p3 (Q0 : Int)]
          have a1 : 6 * (P : Int) * (Q0 : Int) * (P : Int) * z ^ 2 = (Q0 : Int) * (6 * z ^ 2 * ((P : Int) * (P : Int))) := by ac_rfl
          have a2 : 6 * (P : Int) * (Q0 : Int) * (Q0 : Int) * z ^ 2 = (P : Int) * (6 * z ^ 2 * ((Q0 : Int) * (Q0 : Int))) := by ac_rfl
          rw [a1, a2]
        have hPQD1 : 4 * (P : Int) * (Q0 : Int) * ((Q0 : Int) - (P : Int)) * D * z = (P : Int) * (4 * z * (Q0 : Int) ^ 3) - (Q0 : Int) * (4 * z * (P : Int) ^ 3) := by
          rw [show 4 * (P : Int) * (Q0 : Int) * ((Q0 : Int) - (P : Int)) * D * z =
            4 * (P : Int) * (Q0 : Int) * (((Q0 : Int) - (P : Int)) * D) * z by ac_rfl, hdiff, Int.mul_sub, Int.sub_mul]
          have a1 : 4 * (P : Int) * (Q0 : Int) * (Q0 : Int) ^ 2 * z = (P : Int) * (4 * z * (Q0 : Int) ^ 3) := by rw [int_pow_succ_p3 (Q0 : Int) 2]; ac_rfl
          have a2 : 4 * (P : Int) * (Q0 : Int) * (P : Int) ^ 2 * z = (Q0 : Int) * (4 * z * (P : Int) ^ 3) := by rw [int_pow_succ_p3 (P : Int) 2]; ac_rfl
          rw [a1, a2]
        rw [hPQD4, hPQD2, hPQD1]; dsimp [D]
        rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul]
        have c3 : (Q0 : Int) * (4 * z ^ 3 * (P : Int)) = (P : Int) * (4 * z ^ 3 * (Q0 : Int)) := by ac_rfl
        rw [c3]; omega
      have hmap4 : (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) *
          ((Q0 : Int) * (yM s - (P : Int)) ^ 4 + (P : Int) * (yM s + (Q0 : Int)) ^ 4)) =
          (List.range (M + 1)).map (fun s =>
            (D * ((binomW_p3 M P Q0 s : Int) * (yM s) ^ 4) +
             (6 * (P : Int) * (Q0 : Int) * D) * ((binomW_p3 M P Q0 s : Int) * (yM s) ^ 2)) +
            ((4 * (P : Int) * (Q0 : Int) * ((Q0 : Int) - (P : Int)) * D) * ((binomW_p3 M P Q0 s : Int) * yM s) +
             ((P : Int) * (Q0 : Int) * D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int))) * (binomW_p3 M P Q0 s : Int))) :=
        List.map_congr_left fun s _ => by
          rw [halg4 (yM s), Int.mul_add, Int.mul_add, Int.mul_add]
          have a1 : (binomW_p3 M P Q0 s : Int) * (D * yM s ^ 4) = D * ((binomW_p3 M P Q0 s : Int) * yM s ^ 4) := by ac_rfl
          have a2 : (binomW_p3 M P Q0 s : Int) * (6 * (P : Int) * (Q0 : Int) * D * yM s ^ 2) = 6 * (P : Int) * (Q0 : Int) * D * ((binomW_p3 M P Q0 s : Int) * yM s ^ 2) := by ac_rfl
          have a3 : (binomW_p3 M P Q0 s : Int) * (4 * (P : Int) * (Q0 : Int) * ((Q0 : Int) - (P : Int)) * D * yM s) = 4 * (P : Int) * (Q0 : Int) * ((Q0 : Int) - (P : Int)) * D * ((binomW_p3 M P Q0 s : Int) * yM s) := by ac_rfl
          have a4 : (binomW_p3 M P Q0 s : Int) * ((P : Int) * (Q0 : Int) * D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int))) = (P : Int) * (Q0 : Int) * D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int)) * (binomW_p3 M P Q0 s : Int) := by ac_rfl
          rw [a1, a2, a3, a4]; omega
      rw [hmap4, list_sum_map_add_int_p3, list_sum_map_add_int_p3, list_sum_map_add_int_p3,
          list_sum_map_mul_left_int_p3, list_sum_map_mul_left_int_p3, list_sum_map_mul_left_int_p3, list_sum_map_mul_left_int_p3,
          ih4, ih2, ih1, ih0, Int.mul_zero, Int.zero_add]
      let PQ := (P : Int) * (Q0 : Int)
      have hLHS : D * ((M : Int) * (P : Int) * (Q0 : Int) * ((3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) + D ^ 2) * D ^ M) +
          6 * (P : Int) * (Q0 : Int) * D * ((M : Int) * (P : Int) * (Q0 : Int) * D ^ M) +
          (P : Int) * (Q0 : Int) * D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int)) * D ^ M =
          PQ * D ^ (M + 1) * (((M : Int) * ((3 * (M : Int) - 6) * PQ + D ^ 2) + 6 * (M : Int) * PQ) + (D ^ 2 - 3 * PQ)) := by
        rw [int_pow_succ_p3 D M]; dsimp [PQ]
        rw [Int.mul_add ((P : Int) * (Q0 : Int) * (D ^ M * D)), Int.mul_add ((P : Int) * (Q0 : Int) * (D ^ M * D))]
        have t1 : D * ((M : Int) * (P : Int) * (Q0 : Int) * ((3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) + D ^ 2) * D ^ M) =
            (P : Int) * (Q0 : Int) * (D ^ M * D) * ((M : Int) * ((3 * (M : Int) - 6) * ((P : Int) * (Q0 : Int)) + D ^ 2)) := by
          have : (3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) = (3 * (M : Int) - 6) * ((P : Int) * (Q0 : Int)) := by ac_rfl
          rw [this]
          ac_rfl
        have t2 : 6 * (P : Int) * (Q0 : Int) * D * ((M : Int) * (P : Int) * (Q0 : Int) * D ^ M) =
            (P : Int) * (Q0 : Int) * (D ^ M * D) * (6 * (M : Int) * ((P : Int) * (Q0 : Int))) := by ac_rfl
        have t3 : (P : Int) * (Q0 : Int) * D * (D ^ 2 - 3 * (P : Int) * (Q0 : Int)) * D ^ M =
            (P : Int) * (Q0 : Int) * (D ^ M * D) * (D ^ 2 - 3 * ((P : Int) * (Q0 : Int))) := by
          have : 3 * (P : Int) * (Q0 : Int) = 3 * ((P : Int) * (Q0 : Int)) := by ac_rfl
          rw [this]
          ac_rfl
        rw [t1, t2, t3]
      rw [hLHS]
      have hmid : ((M : Int) * ((3 * (M : Int) - 6) * PQ + D ^ 2) + 6 * (M : Int) * PQ) + (D ^ 2 - 3 * PQ) =
          ((M + 1 : Nat) : Int) * ((3 * ((M + 1 : Nat) : Int) - 6) * PQ + D ^ 2) := by
        rw [Int.natCast_add M 1, Int.natCast_one]
        have hL1 : (M : Int) * ((3 * (M : Int) - 6) * PQ + D ^ 2) = 3 * ((M : Int) * (M : Int) * PQ) - 6 * ((M : Int) * PQ) + (M : Int) * D ^ 2 := by
          rw [Int.mul_add, Int.sub_mul, Int.mul_sub]
          have a1 : (M : Int) * (3 * (M : Int) * PQ) = 3 * ((M : Int) * (M : Int) * PQ) := by ac_rfl
          have a2 : (M : Int) * (6 * PQ) = 6 * ((M : Int) * PQ) := by ac_rfl
          rw [a1, a2]
        have hR1 : ((M : Int) + 1) * ((3 * ((M : Int) + 1) - 6) * PQ + D ^ 2) = 3 * ((M : Int) * (M : Int) * PQ) - 3 * PQ + (M : Int) * D ^ 2 + D ^ 2 := by
          rw [show 3 * ((M : Int) + 1) - 6 = 3 * (M : Int) - 3 by omega, Int.add_mul (M : Int) 1, Int.one_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
          have a1 : (M : Int) * (3 * (M : Int) * PQ) = 3 * ((M : Int) * (M : Int) * PQ) := by ac_rfl
          have a2 : (M : Int) * (3 * PQ) = 3 * ((M : Int) * PQ) := by ac_rfl
          have a3 : 3 * (M : Int) * PQ = 3 * ((M : Int) * PQ) := by ac_rfl
          rw [a1, a2, a3]
          omega
        have h6 : 6 * (M : Int) * PQ = 6 * ((M : Int) * PQ) := by ac_rfl
        rw [hL1, hR1, h6]; omega
      rw [hmid]; dsimp [PQ]
      have hfin : (P : Int) * (Q0 : Int) * D ^ (M + 1) *
          (((M + 1 : Nat) : Int) * ((3 * ((M + 1 : Nat) : Int) - 6) * ((P : Int) * (Q0 : Int)) + D ^ 2)) =
          ((M + 1 : Nat) : Int) * (P : Int) * (Q0 : Int) * ((3 * ((M + 1 : Nat) : Int) - 6) * (P : Int) * (Q0 : Int) + D ^ 2) * D ^ (M + 1) := by
        have : (3 * ((M + 1 : Nat) : Int) - 6) * ((P : Int) * (Q0 : Int)) = (3 * ((M + 1 : Nat) : Int) - 6) * (P : Int) * (Q0 : Int) := by ac_rfl
        rw [this]; ac_rfl
      exact hfin
    exact ⟨h0, h1, h2, h4⟩

private theorem weighted_cs_int_p3 {α : Type _} (l : List α) (w a b : α → Int)
    (hw : ∀ x ∈ l, 0 ≤ w x) :
    ((l.map (fun x => w x * a x * b x)).sum) ^ 2 ≤
      (l.map (fun x => w x * (a x) ^ 2)).sum * (l.map (fun x => w x * (b x) ^ 2)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hwx : 0 ≤ w x := hw x (by simp)
    have hih := ih (fun y hy => hw y (by simp [hy]))
    let S := (xs.map (fun y => w y * a y * b y)).sum
    let A := (xs.map (fun y => w y * (a y) ^ 2)).sum
    let B := (xs.map (fun y => w y * (b y) ^ 2)).sum
    have hcross : 2 * ((w x * a x * b x) * S) ≤ (w x * (a x) ^ 2) * B + (w x * (b x) ^ 2) * A := by
      have hterm : ∀ y ∈ xs,
          2 * (w x * a x * b x * (w y * a y * b y)) ≤
            w x * (a x) ^ 2 * (w y * (b y) ^ 2) + w x * (b x) ^ 2 * (w y * (a y) ^ 2) := by
        intro y hy
        have hwy : 0 ≤ w y := hw y (by simp [hy])
        have hsq : 0 ≤ (a x * b y - b x * a y) ^ 2 := by rw [int_pow_two_p3]; exact int_sq_nonneg_p3 _
        have hmul := Int.mul_nonneg (Int.mul_nonneg hwx hwy) hsq
        have hid : w x * w y * (a x * b y - b x * a y) ^ 2 =
            w x * (a x) ^ 2 * (w y * (b y) ^ 2) + w x * (b x) ^ 2 * (w y * (a y) ^ 2) -
            2 * (w x * a x * b x * (w y * a y * b y)) := by
          have hdiff_sq : ∀ u v : Int, (u - v) ^ 2 = u * u + v * v - 2 * (u * v) := fun u v => by
            rw [int_pow_two_p3 (u - v), Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]; omega
          rw [hdiff_sq, int_pow_two_p3 (a x), int_pow_two_p3 (b y), int_pow_two_p3 (b x), int_pow_two_p3 (a y), Int.mul_sub, Int.mul_add]
          have t1 : w x * w y * (a x * b y * (a x * b y)) = w x * (a x * a x) * (w y * (b y * b y)) := by ac_rfl
          have t2 : w x * w y * (b x * a y * (b x * a y)) = w x * (b x * b x) * (w y * (a y * a y)) := by ac_rfl
          have t3 : w x * w y * (2 * (a x * b y * (b x * a y))) = 2 * (w x * a x * b x * (w y * a y * b y)) := by ac_rfl
          rw [t1, t2, t3]
        omega
      have hsum := list_sum_map_le_int_p3 xs
        (fun y => 2 * (w x * a x * b x * (w y * a y * b y)))
        (fun y => w x * (a x) ^ 2 * (w y * (b y) ^ 2) + w x * (b x) ^ 2 * (w y * (a y) ^ 2)) hterm
      rw [list_sum_map_mul_left_int_p3 2, list_sum_map_mul_left_int_p3 (w x * a x * b x),
          list_sum_map_add_int_p3, list_sum_map_mul_left_int_p3 (w x * (a x) ^ 2),
          list_sum_map_mul_left_int_p3 (w x * (b x) ^ 2)] at hsum
      exact hsum
    have hdiag : (w x * a x * b x) ^ 2 = (w x * (a x) ^ 2) * (w x * (b x) ^ 2) := by
      rw [int_pow_two_p3 (w x * a x * b x), int_pow_two_p3 (a x), int_pow_two_p3 (b x)]; ac_rfl
    simp only [List.map_cons, List.sum_cons]
    change (w x * a x * b x + S) ^ 2 ≤ (w x * (a x) ^ 2 + A) * (w x * (b x) ^ 2 + B)
    change S ^ 2 ≤ A * B at hih
    rw [int_pow_two_p3, Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
    have hS2 : S * S = S ^ 2 := (int_pow_two_p3 S).symm
    have hwx2 : w x * a x * b x * (w x * a x * b x) = (w x * a x * b x) ^ 2 := (int_pow_two_p3 _).symm
    have hcomm : S * (w x * a x * b x) = w x * a x * b x * S := Int.mul_comm _ _
    have hcomm2 : A * (w x * (b x) ^ 2) = w x * (b x) ^ 2 * A := Int.mul_comm _ _
    rw [hS2, hwx2, hdiag, hcomm, hcomm2]; omega

/-- Helper: on the `[1/4, 3/4]` band (`D ≤ 4*P ∧ 4*P ≤ 3*D`, `D = P + Q0`),
    `3 * D^2 ≤ 16 * P * Q0` and hence `D^2 ≤ 6 * P * Q0`. -/
private theorem band_quarter_PQ_p3 (P Q0 : Nat)
    (hP_lo : P + Q0 ≤ 4 * P) (hP_hi : 4 * P ≤ 3 * (P + Q0)) :
    let D : Int := (P : Int) + (Q0 : Int)
    3 * D ^ 2 ≤ 16 * (P : Int) * (Q0 : Int) ∧ D ^ 2 ≤ 6 * (P : Int) * (Q0 : Int) := by
  intro D
  have hfac : 0 ≤ (3 * D - 4 * (P : Int)) * (4 * (P : Int) - D) :=
    Int.mul_nonneg (by dsimp [D]; omega) (by dsimp [D]; omega)
  have hexp : (3 * D - 4 * (P : Int)) * (4 * (P : Int) - D) =
      16 * (P : Int) * (Q0 : Int) - 3 * D ^ 2 := by
    have hQ : (Q0 : Int) = D - (P : Int) := by dsimp [D]; omega
    rw [hQ, int_pow_two_p3, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have a1 : 3 * D * (4 * (P : Int)) = 12 * ((P : Int) * D) := by ac_rfl
    have a2 : 3 * D * D = 3 * (D * D) := by ac_rfl
    have a3 : 4 * (P : Int) * (4 * (P : Int)) = 16 * ((P : Int) * (P : Int)) := by ac_rfl
    have a4 : 4 * (P : Int) * D = 4 * ((P : Int) * D) := by ac_rfl
    have a5 : 16 * (P : Int) * D = 16 * ((P : Int) * D) := by ac_rfl
    have a6 : 16 * (P : Int) * (P : Int) = 16 * ((P : Int) * (P : Int)) := by ac_rfl
    rw [a1, a2, a3, a4, a5, a6]; omega
  have h3 : 3 * D ^ 2 ≤ 16 * (P : Int) * (Q0 : Int) := by omega
  have hnn : 0 ≤ (P : Int) * (Q0 : Int) := Int.mul_nonneg (Int.ofNat_nonneg P) (Int.ofNat_nonneg Q0)
  have e16 : 16 * (P : Int) * (Q0 : Int) = 16 * ((P : Int) * (Q0 : Int)) := by ac_rfl
  have e6 : 6 * (P : Int) * (Q0 : Int) = 6 * ((P : Int) * (Q0 : Int)) := by ac_rfl
  exact ⟨h3, by omega⟩

/-- **Two-Sided 4th-Moment Binomial Mass on `[1/4, 3/4]` (`binomW_two_sided_mass_p3`)**:
    For `M ≥ 900`, `D ≤ 4 * P`, `4 * P ≤ 3 * D` (`D = P + Q0 ≥ 1`), and `B := 2 * (natSqrt M + 1)`,
    BOTH one-sided corridor slices carry at least `1/24` of `D ^ M`. -/
private theorem binomW_two_sided_mass_p3 (M P Q0 : Nat)
    (hM : 900 ≤ M) (hD_pos : 1 ≤ P + Q0)
    (hP_lo : P + Q0 ≤ 4 * P) (hP_hi : 4 * P ≤ 3 * (P + Q0)) :
    let D := P + Q0
    let B := 2 * (natSqrt M + 1)
    let Wpos := ((List.range (M + 1)).filter (fun s => decide (M * P ≤ D * s ∧ D * s ≤ M * P + D * B))).map
      (binomW_p3 M P Q0) |>.sum
    let Wneg := ((List.range (M + 1)).filter (fun s => decide (D * s ≤ M * P ∧ M * P ≤ D * s + D * B))).map
      (binomW_p3 M P Q0) |>.sum
    D ^ M ≤ 24 * Wpos ∧ D ^ M ≤ 24 * Wneg := by
  intro D B Wpos Wneg
  have hQ0_pos : 1 ≤ Q0 := by omega
  have hP_pos : 1 ≤ P := by omega
  let DI : Int := (P : Int) + (Q0 : Int)
  have hDI_eq : DI = (D : Int) := by dsimp [DI, D]; omega
  let y : Nat → Int := fun s => DI * (s : Int) - (M : Int) * (P : Int)
  let ay : Nat → Int := fun s => if 0 ≤ y s then y s else -(y s)
  have hay_nn : ∀ s, 0 ≤ ay s := fun s => by dsimp [ay]; split <;> omega
  have hay_sq : ∀ s, (ay s) ^ 2 = (y s) ^ 2 := fun s => by
    dsimp [ay]
    split
    · rfl
    · rw [int_pow_two_p3, int_pow_two_p3, Int.neg_mul_neg]
  have h6PQ : (D : Int) ^ 2 ≤ 6 * (P : Int) * (Q0 : Int) := by
    have h1 := (band_quarter_PQ_p3 P Q0 hP_lo hP_hi).2
    have hDI' : (P : Int) + (Q0 : Int) = (D : Int) := hDI_eq
    rwa [hDI'] at h1
  have h4PQ : 4 * (P : Int) * (Q0 : Int) ≤ (D : Int) ^ 2 := by
    have hsq : 0 ≤ ((P : Int) - (Q0 : Int)) ^ 2 := by rw [int_pow_two_p3]; exact int_sq_nonneg_p3 _
    have hid : (D : Int) ^ 2 - 4 * (P : Int) * (Q0 : Int) = ((P : Int) - (Q0 : Int)) ^ 2 := by
      have hDI : (D : Int) = (P : Int) + (Q0 : Int) := by dsimp [D]; omega
      rw [hDI, int_pow_two_p3, int_pow_two_p3, Int.add_mul, Int.mul_add, Int.mul_add,
          Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (Q0 : Int) (P : Int)]
      have h4e : 4 * (P : Int) * (Q0 : Int) = 4 * ((P : Int) * (Q0 : Int)) := by ac_rfl
      omega
    omega
  obtain ⟨_, hm1, hm2, hm4⟩ := binomW_central_moments_p3 M P Q0
  let V : Int := (M : Int) * (P : Int) * (Q0 : Int)
  have hV_pos : 0 < V := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have hDM_pos : 0 < DI ^ M := by rw [hDI_eq]; exact int_pow_pos_p3 (by dsimp [D]; omega) M
  let M1 := ((List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * ay s)).sum
  let M2 := ((List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 2)).sum
  let M3 := ((List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * (ay s) ^ 3)).sum
  let M4 := ((List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 4)).sum
  have hM2_eq : M2 = V * DI ^ M := hm2
  have hM4_le : M4 ≤ 3 * V ^ 2 * DI ^ M := by
    have hM4_eq : M4 = V * ((3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) + DI ^ 2) * DI ^ M := hm4
    rw [hM4_eq]
    have h6PQ' : DI ^ 2 ≤ 6 * (P : Int) * (Q0 : Int) := by rwa [hDI_eq]
    have hinner : (3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) + DI ^ 2 ≤ 3 * V := by
      dsimp [V]; rw [Int.sub_mul, Int.sub_mul]
      have e1 : 3 * (M : Int) * (P : Int) * (Q0 : Int) = 3 * ((M : Int) * (P : Int) * (Q0 : Int)) := by ac_rfl
      omega
    have hfac := Int.mul_le_mul_of_nonneg_left hinner (Int.le_of_lt hV_pos)
    have hmul := Int.mul_le_mul_of_nonneg_right hfac (Int.le_of_lt hDM_pos)
    have hre : V * (3 * V) * DI ^ M = 3 * V ^ 2 * DI ^ M := by rw [int_pow_two_p3]; ac_rfl
    omega
  have hcs1 : M2 ^ 2 ≤ M1 * M3 := by
    have h := weighted_cs_int_p3 (List.range (M + 1)) (fun s => (binomW_p3 M P Q0 s : Int) * ay s) (fun _ => 1) ay
      (fun s _ => Int.mul_nonneg (Int.ofNat_nonneg _) (hay_nn s))
    have eL : (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * ay s * 1 * ay s) =
        (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 2) :=
      List.map_congr_left fun s _ => by rw [Int.mul_one, Int.mul_assoc, ← int_pow_two_p3, hay_sq]
    have eR1 : (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * ay s * (1 : Int) ^ 2) =
        (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * ay s) :=
      List.map_congr_left fun s _ => by rw [int_pow_two_p3, Int.mul_one, Int.mul_one]
    have eR2 : (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * ay s * (ay s) ^ 2) =
        (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * (ay s) ^ 3) :=
      List.map_congr_left fun s _ => by rw [Int.mul_assoc, show (ay s) * (ay s) ^ 2 = (ay s) ^ 3 by rw [int_pow_succ_p3 (ay s) 2, Int.mul_comm]]
    rw [eL, eR1, eR2] at h; exact h
  have hcs2 : M3 ^ 2 ≤ M2 * M4 := by
    have h := weighted_cs_int_p3 (List.range (M + 1)) (fun s => (binomW_p3 M P Q0 s : Int)) ay (fun s => (y s) ^ 2)
      (fun s _ => Int.ofNat_nonneg _)
    have eL : (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * ay s * (y s) ^ 2) =
        (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * (ay s) ^ 3) :=
      List.map_congr_left fun s _ => by rw [← hay_sq s, Int.mul_assoc, show ay s * (ay s) ^ 2 = (ay s) ^ 3 by rw [int_pow_succ_p3 (ay s) 2, Int.mul_comm]]
    have eR1 : (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * (ay s) ^ 2) =
        (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 2) :=
      List.map_congr_left fun s _ => by rw [hay_sq]
    have eR2 : (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * ((y s) ^ 2) ^ 2) =
        (List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 4) :=
      List.map_congr_left fun s _ => by rw [← int_pow_mul_p3]
    rw [eL, eR1, eR2] at h; exact h
  have hM1_nn : 0 ≤ M1 := list_sum_map_nonneg_int_p3 _ _ (fun s _ => Int.mul_nonneg (Int.ofNat_nonneg _) (hay_nn s))
  have hM2_pos : 0 < M2 := by rw [hM2_eq]; exact Int.mul_pos hV_pos hDM_pos
  have hM1_sq : V * (DI ^ M) ^ 2 ≤ 3 * M1 ^ 2 := by
    have h4 : (M2 ^ 2) ^ 2 ≤ (M1 * M3) ^ 2 := by
      rw [int_pow_two_p3 (M2 ^ 2), int_pow_two_p3 (M1 * M3)]
      exact int_mul_le_mul_nonneg_p3 hcs1 hcs1 (int_pow_nonneg_p3 (Int.le_of_lt hM2_pos) 2) (int_pow_nonneg_p3 (Int.le_of_lt hM2_pos) 2)
    have h5 : (M1 * M3) ^ 2 ≤ M1 ^ 2 * (M2 * M4) := by
      rw [int_mul_pow_p3]; exact Int.mul_le_mul_of_nonneg_left hcs2 (int_pow_nonneg_p3 hM1_nn 2)
    have h6 : M2 * M2 ^ 3 ≤ M2 * (M1 ^ 2 * M4) := by
      have e1 : (M2 ^ 2) ^ 2 = M2 * M2 ^ 3 := by
        rw [← int_pow_mul_p3, show (2 * 2 : Nat) = 1 + 3 by rfl, int_pow_add_p3, int_pow_one_p3]
      have e2 : M1 ^ 2 * (M2 * M4) = M2 * (M1 ^ 2 * M4) := by ac_rfl
      omega
    have h7 : M2 ^ 3 ≤ M1 ^ 2 * M4 := Int.le_of_mul_le_mul_left h6 hM2_pos
    have h8 : M1 ^ 2 * M4 ≤ M1 ^ 2 * (3 * V ^ 2 * DI ^ M) :=
      Int.mul_le_mul_of_nonneg_left hM4_le (int_pow_nonneg_p3 hM1_nn 2)
    have h9 : (V ^ 2 * DI ^ M) * (V * (DI ^ M) ^ 2) ≤ (V ^ 2 * DI ^ M) * (3 * M1 ^ 2) := by
      have eL : (V ^ 2 * DI ^ M) * (V * (DI ^ M) ^ 2) = M2 ^ 3 := by
        rw [hM2_eq, int_mul_pow_p3 V (DI ^ M) 3, int_pow_succ_p3 V 2, int_pow_succ_p3 (DI ^ M) 2]; ac_rfl
      have eR : (V ^ 2 * DI ^ M) * (3 * M1 ^ 2) = M1 ^ 2 * (3 * V ^ 2 * DI ^ M) := by ac_rfl
      omega
    exact Int.le_of_mul_le_mul_left h9 (Int.mul_pos (int_pow_pos_p3 hV_pos 2) hDM_pos)
  let Spos := ((List.range (M + 1)).map (fun s => if 0 ≤ y s then (binomW_p3 M P Q0 s : Int) * y s else 0)).sum
  let Sneg := ((List.range (M + 1)).map (fun s => if y s < 0 then (binomW_p3 M P Q0 s : Int) * (-(y s)) else 0)).sum
  have hS_eq : Spos = Sneg ∧ M1 = 2 * Spos := by
    have hsum_add : Spos + Sneg = M1 := by
      dsimp [Spos, Sneg, M1]; rw [← list_sum_map_add_int_p3]
      apply congrArg List.sum; apply List.map_congr_left; intro s _; dsimp [ay]; split <;> split <;> omega
    have hsum_sub : Spos - Sneg = 0 := by
      rw [← hm1]; dsimp [Spos, Sneg]
      have hneg : -Sneg = ((List.range (M + 1)).map (fun s => if y s < 0 then (binomW_p3 M P Q0 s : Int) * y s else 0)).sum := by
        dsimp [Sneg]
        have := list_sum_map_mul_left_int_p3 (-1) (List.range (M + 1))
          (fun s => if y s < 0 then (binomW_p3 M P Q0 s : Int) * (-(y s)) else 0)
        have hneg1 : (-1 : Int) * ((List.range (M + 1)).map (fun s => if y s < 0 then (binomW_p3 M P Q0 s : Int) * (-(y s)) else 0)).sum =
            -((List.range (M + 1)).map (fun s => if y s < 0 then (binomW_p3 M P Q0 s : Int) * (-(y s)) else 0)).sum := by omega
        rw [hneg1] at this; rw [← this]; apply congrArg List.sum; apply List.map_congr_left; intro s _
        split
        · rw [Int.mul_neg, Int.neg_mul, Int.one_mul, Int.neg_neg]
        · omega
      rw [show Spos - Sneg = Spos + -Sneg by omega, hneg, ← list_sum_map_add_int_p3]
      apply congrArg List.sum; apply List.map_congr_left; intro s _
      dsimp only [y, DI]; split <;> split <;> omega
    omega
  have hSpos_sq : V * (DI ^ M) ^ 2 ≤ 12 * Spos ^ 2 := by
    rw [hS_eq.2, int_mul_pow_p3] at hM1_sq
    have e12 : 3 * ((2 : Int) ^ 2 * Spos ^ 2) = 12 * Spos ^ 2 := by
      rw [show (2 : Int) ^ 2 = 4 by decide, show (12 : Int) = 3 * 4 by rfl]; ac_rfl
    omega
  let T : Int := (D : Int) * (B : Int)
  have hT_pos : 0 < T := Int.mul_pos (by omega) (by dsimp [B]; omega)
  have hB_sq_lo : 4 * M ≤ B * B := by
    have hsp := (natSqrt_spec M).2
    have h1 : M ≤ (natSqrt M + 1) * (natSqrt M + 1) := by rw [Nat.pow_two] at hsp; omega
    dsimp [B]
    have h2 : 2 * (natSqrt M + 1) * (2 * (natSqrt M + 1)) = 4 * ((natSqrt M + 1) * (natSqrt M + 1)) := by
      rw [show (4 : Nat) = 2 * 2 by rfl]; ac_rfl
    omega
  have hB_sq_hi : B * B ≤ 5 * M := by
    have hs30 : 30 ≤ natSqrt M := natSqrt_le_iff_p3.mpr (by omega)
    have hsp := (natSqrt_spec M).1; rw [Nat.pow_two] at hsp
    have h30 : 30 * (natSqrt M + 1) ≤ 31 * natSqrt M := by omega
    have hsq := Nat.mul_le_mul h30 h30
    have h900 : 900 * ((natSqrt M + 1) * (natSqrt M + 1)) ≤ 961 * (natSqrt M * natSqrt M) := by
      have e1 : 30 * (natSqrt M + 1) * (30 * (natSqrt M + 1)) = 900 * ((natSqrt M + 1) * (natSqrt M + 1)) := by
        rw [show (900 : Nat) = 30 * 30 by rfl]; ac_rfl
      have e2 : 31 * natSqrt M * (31 * natSqrt M) = 961 * (natSqrt M * natSqrt M) := by
        rw [show (961 : Nat) = 31 * 31 by rfl]; ac_rfl
      omega
    have hB4 : B * B = 4 * ((natSqrt M + 1) * (natSqrt M + 1)) := by
      dsimp [B]; rw [show (4 : Nat) = 2 * 2 by rfl]; ac_rfl
    omega
  have hT2_lo : 16 * V ≤ T ^ 2 := by
    have h1 : 4 * V ≤ (M : Int) * (D : Int) ^ 2 := by
      have := Int.mul_le_mul_of_nonneg_left h4PQ (Int.ofNat_nonneg M)
      dsimp [V]
      have e : (M : Int) * (4 * (P : Int) * (Q0 : Int)) = 4 * ((M : Int) * (P : Int) * (Q0 : Int)) := by ac_rfl
      omega
    have h2 : 4 * ((M : Int) * (D : Int) ^ 2) ≤ T ^ 2 := by
      dsimp [T]; rw [int_mul_pow_p3]
      have hB2I : 4 * (M : Int) ≤ (B : Int) ^ 2 := by rw [int_pow_two_p3]; exact_mod_cast hB_sq_lo
      have := Int.mul_le_mul_of_nonneg_right hB2I (int_pow_nonneg_p3 (Int.ofNat_nonneg D) 2)
      have e : 4 * (M : Int) * (D : Int) ^ 2 = 4 * ((M : Int) * (D : Int) ^ 2) := by ac_rfl
      have e2 : (B : Int) ^ 2 * (D : Int) ^ 2 = (D : Int) ^ 2 * (B : Int) ^ 2 := Int.mul_comm _ _; omega
    omega
  have hT2_hi : T ^ 2 ≤ 30 * V := by
    have h1 : (M : Int) * (D : Int) ^ 2 ≤ 6 * V := by
      have := Int.mul_le_mul_of_nonneg_left h6PQ (Int.ofNat_nonneg M)
      dsimp [V]
      have e : (M : Int) * (6 * (P : Int) * (Q0 : Int)) = 6 * ((M : Int) * (P : Int) * (Q0 : Int)) := by ac_rfl
      omega
    have h2 : T ^ 2 ≤ 5 * ((M : Int) * (D : Int) ^ 2) := by
      dsimp [T]; rw [int_mul_pow_p3]
      have hB2I : (B : Int) ^ 2 ≤ 5 * (M : Int) := by rw [int_pow_two_p3]; exact_mod_cast hB_sq_hi
      have := Int.mul_le_mul_of_nonneg_right hB2I (int_pow_nonneg_p3 (Int.ofNat_nonneg D) 2)
      have e : 5 * (M : Int) * (D : Int) ^ 2 = 5 * ((M : Int) * (D : Int) ^ 2) := by ac_rfl
      have e2 : (B : Int) ^ 2 * (D : Int) ^ 2 = (D : Int) ^ 2 * (B : Int) ^ 2 := Int.mul_comm _ _; omega
    omega
  have h48_ineq : (T ^ 4 + 72 * V ^ 2) ^ 2 ≤ 48 * V * T ^ 6 := by
    have hT4 : T ^ 4 = (T ^ 2) ^ 2 := by rw [← int_pow_mul_p3]
    have hT6 : T ^ 6 = (T ^ 2) ^ 3 := by rw [← int_pow_mul_p3]
    rw [hT4, hT6]
    let X := T ^ 2
    change (X ^ 2 + 72 * V ^ 2) ^ 2 ≤ 48 * V * X ^ 3
    have hXlo : 16 * V ≤ X := hT2_lo
    have hXhi : X ≤ 30 * V := hT2_hi
    have hXpos : 0 < X := by omega
    have h1 : 18 * V * X ^ 3 ≤ 48 * V * X ^ 3 - X ^ 4 := by
      have hm := Int.mul_le_mul_of_nonneg_right hXhi (int_pow_nonneg_p3 (Int.le_of_lt hXpos) 3)
      have e1 : X * X ^ 3 = X ^ 4 := by rw [int_pow_succ_p3 X 3, Int.mul_comm]
      have e2 : 30 * V * X ^ 3 = 30 * (V * X ^ 3) := by ac_rfl
      have e3 : 48 * V * X ^ 3 = 48 * (V * X ^ 3) := by ac_rfl
      have e4 : 18 * V * X ^ 3 = 18 * (V * X ^ 3) := by ac_rfl
      omega
    have h2 : 144 * V ^ 2 * X ^ 2 ≤ 9 * V * X ^ 3 := by
      have hm := Int.mul_le_mul_of_nonneg_right hXlo (Int.mul_nonneg (Int.le_of_lt hV_pos) (int_pow_nonneg_p3 (Int.le_of_lt hXpos) 2))
      have e1 : 16 * V * (V * X ^ 2) = 16 * (V ^ 2 * X ^ 2) := by rw [int_pow_two_p3 V]; ac_rfl
      have e2 : X * (V * X ^ 2) = V * X ^ 3 := by rw [int_pow_succ_p3 X 2]; ac_rfl
      have hm9 := Int.mul_le_mul_of_nonneg_left (by omega : 16 * (V ^ 2 * X ^ 2) ≤ V * X ^ 3) (by decide : (0 : Int) ≤ 9)
      have e3 : 9 * (16 * (V ^ 2 * X ^ 2)) = 144 * V ^ 2 * X ^ 2 := by rw [show (144 : Int) = 9 * 16 by rfl]; ac_rfl
      have e4 : 9 * (V * X ^ 3) = 9 * V * X ^ 3 := by ac_rfl
      omega
    have h3 : 5184 * V ^ 4 ≤ 2 * V * X ^ 3 := by
      have hc : (16 * V) ^ 3 ≤ X ^ 3 := by
        rw [int_pow_succ_p3 (16 * V) 2, int_pow_two_p3 (16 * V), int_pow_succ_p3 X 2, int_pow_two_p3 X]
        have hsq := int_mul_le_mul_nonneg_p3 hXlo hXlo (by omega) (by omega)
        exact int_mul_le_mul_nonneg_p3 hsq hXlo (Int.mul_nonneg (by omega) (by omega)) (by omega)
      have hc' : 4096 * V ^ 3 ≤ X ^ 3 := by rw [int_mul_pow_p3, show (16 : Int) ^ 3 = 4096 by decide] at hc; exact hc
      have hm := Int.mul_le_mul_of_nonneg_left hc' (Int.le_of_lt hV_pos)
      have e1 : V * (4096 * V ^ 3) = 4096 * V ^ 4 := by rw [int_pow_succ_p3 V 3]; ac_rfl
      have e2 : 2 * V * X ^ 3 = 2 * (V * X ^ 3) := by ac_rfl
      have hV4_nn : 0 ≤ V ^ 4 := int_pow_nonneg_p3 (Int.le_of_lt hV_pos) 4; omega
    have hexp : (X ^ 2 + 72 * V ^ 2) ^ 2 = X ^ 4 + 144 * V ^ 2 * X ^ 2 + 5184 * V ^ 4 := by
      rw [int_pow_two_p3 (X ^ 2 + 72 * V ^ 2), Int.add_mul, Int.mul_add, Int.mul_add]
      have a1 : X ^ 2 * X ^ 2 = X ^ 4 := by rw [← int_pow_add_p3]
      have a2 : X ^ 2 * (72 * V ^ 2) = 72 * V ^ 2 * X ^ 2 := by ac_rfl
      have a2b : 144 * V ^ 2 * X ^ 2 = 2 * (72 * V ^ 2 * X ^ 2) := by rw [show (144 : Int) = 2 * 72 by rfl]; ac_rfl
      have a3 : 72 * V ^ 2 * (72 * V ^ 2) = 5184 * V ^ 4 := by
        rw [show (4 : Nat) = 2 + 2 by rfl, int_pow_add_p3 V 2 2, show (5184 : Int) = 72 * 72 by decide]; ac_rfl
      omega
    have hV_X3_nn : 0 ≤ V * X ^ 3 := Int.mul_nonneg (Int.le_of_lt hV_pos) (int_pow_nonneg_p3 (Int.le_of_lt hXpos) 3)
    have hsum_coef : 9 * V * X ^ 3 + 2 * V * X ^ 3 ≤ 18 * V * X ^ 3 := by
      have c9 : 9 * V * X ^ 3 = 9 * (V * X ^ 3) := by ac_rfl
      have c2 : 2 * V * X ^ 3 = 2 * (V * X ^ 3) := by ac_rfl
      have c18 : 18 * V * X ^ 3 = 18 * (V * X ^ 3) := by ac_rfl
      omega
    omega
  have h24_Spos : (T ^ 4 + 72 * V ^ 2) * DI ^ M ≤ 24 * T ^ 3 * Spos := by
    have hSpos_nn : 0 ≤ Spos := list_sum_map_nonneg_int_p3 _ _ (fun s _ => by
      split
      · exact Int.mul_nonneg (Int.ofNat_nonneg _) (by omega)
      · omega)
    have hsq_le : ((T ^ 4 + 72 * V ^ 2) * DI ^ M) ^ 2 ≤ (24 * T ^ 3 * Spos) ^ 2 := by
      calc ((T ^ 4 + 72 * V ^ 2) * DI ^ M) ^ 2 = (T ^ 4 + 72 * V ^ 2) ^ 2 * (DI ^ M) ^ 2 := int_mul_pow_p3 _ _ 2
        _ ≤ (48 * V * T ^ 6) * (DI ^ M) ^ 2 := Int.mul_le_mul_of_nonneg_right h48_ineq (int_pow_nonneg_p3 (Int.le_of_lt hDM_pos) 2)
        _ = 48 * T ^ 6 * (V * (DI ^ M) ^ 2) := by ac_rfl
        _ ≤ 48 * T ^ 6 * (12 * Spos ^ 2) := Int.mul_le_mul_of_nonneg_left hSpos_sq (Int.mul_nonneg (by decide) (int_pow_nonneg_p3 (Int.le_of_lt hT_pos) 6))
        _ = (24 * T ^ 3 * Spos) ^ 2 := by
          rw [int_mul_pow_p3 (24 * T ^ 3) Spos 2, int_mul_pow_p3 24 (T ^ 3) 2, ← int_pow_mul_p3 T 3 2, show (24 : Int) ^ 2 = 48 * 12 by decide]; ac_rfl
    by_cases hle : (T ^ 4 + 72 * V ^ 2) * DI ^ M ≤ 24 * T ^ 3 * Spos
    · exact hle
    · exfalso
      have h1 : 24 * T ^ 3 * Spos < (T ^ 4 + 72 * V ^ 2) * DI ^ M := by omega
      have h2 : 0 ≤ 24 * T ^ 3 * Spos := Int.mul_nonneg (Int.mul_nonneg (by decide) (int_pow_nonneg_p3 (Int.le_of_lt hT_pos) 3)) hSpos_nn
      have hsq_lt : (24 * T ^ 3 * Spos) ^ 2 < ((T ^ 4 + 72 * V ^ 2) * DI ^ M) ^ 2 := by
        rw [int_pow_two_p3, int_pow_two_p3]
        exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h1) h2) (Int.mul_lt_mul_of_pos_right h1 (by omega))
      omega
  have hsum_filter_int : ∀ (p : Nat → Bool),
      (((List.range (M + 1)).filter p).map (binomW_p3 M P Q0)).sum =
      ((List.range (M + 1)).map (fun s => if p s then (binomW_p3 M P Q0 s : Int) else 0)).sum := by
    intro p
    suffices hgen : ∀ l : List Nat, (((l.filter p).map (binomW_p3 M P Q0)).sum : Int) =
        (l.map (fun s => if p s then (binomW_p3 M P Q0 s : Int) else 0)).sum from hgen (List.range (M + 1))
    intro l; induction l with
    | nil => simp
    | cons a rest ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases hp : p a <;> simp [ih]
  have hy4_nn : ∀ s, 0 ≤ (binomW_p3 M P Q0 s : Int) * (y s) ^ 4 := fun s =>
    Int.mul_nonneg (Int.ofNat_nonneg _)
      (by rw [show (4 : Nat) = 2 * 2 by rfl, int_pow_mul_p3]; exact int_pow_nonneg_p3 (by rw [int_pow_two_p3]; exact int_sq_nonneg_p3 _) 2)
  have hpos_split : T ^ 3 * Spos ≤ T ^ 4 * (Wpos : Int) + M4 := by
    have hterm : ∀ s ∈ List.range (M + 1),
        T ^ 3 * (if 0 ≤ y s then (binomW_p3 M P Q0 s : Int) * y s else 0) ≤
        T ^ 4 * (if decide (M * P ≤ D * s ∧ D * s ≤ M * P + D * B) then (binomW_p3 M P Q0 s : Int) else 0) +
        (binomW_p3 M P Q0 s : Int) * (y s) ^ 4 := by
      intro s _
      have h4nn := hy4_nn s
      have hT4_if_nn : 0 ≤ T ^ 4 * (if decide (M * P ≤ D * s ∧ D * s ≤ M * P + D * B) then (binomW_p3 M P Q0 s : Int) else 0) :=
        Int.mul_nonneg (int_pow_nonneg_p3 (Int.le_of_lt hT_pos) 4) (by split; exact Int.ofNat_nonneg _; omega)
      by_cases hy0 : 0 ≤ y s
      · by_cases hyT : y s ≤ T
        · have hdec : decide (M * P ≤ D * s ∧ D * s ≤ M * P + D * B) = true := by
            apply decide_eq_true
            dsimp only [y, T] at hy0 hyT; rw [hDI_eq] at hy0 hyT
            have h1 : ((M * P : Nat) : Int) ≤ ((D * s : Nat) : Int) := by push_cast; omega
            have h2 : ((D * s : Nat) : Int) ≤ ((M * P + D * B : Nat) : Int) := by push_cast; omega
            exact ⟨Int.ofNat_le.mp h1, Int.ofNat_le.mp h2⟩
          simp only [hy0, hdec, ↓reduceIte]
          have h1 : T ^ 3 * ((binomW_p3 M P Q0 s : Int) * y s) ≤ T ^ 3 * ((binomW_p3 M P Q0 s : Int) * T) :=
            Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hyT (Int.ofNat_nonneg _)) (int_pow_nonneg_p3 (Int.le_of_lt hT_pos) 3)
          have h2 : T ^ 3 * ((binomW_p3 M P Q0 s : Int) * T) = T ^ 4 * (binomW_p3 M P Q0 s : Int) := by rw [int_pow_succ_p3 T 3]; ac_rfl
          omega
        · simp only [hy0, ↓reduceIte]
          have hTy : T ^ 3 ≤ (y s) ^ 3 := by
            rw [int_pow_three_p3, int_pow_three_p3]
            have hsq := int_mul_le_mul_nonneg_p3 (by omega : T ≤ y s) (by omega : T ≤ y s) (Int.le_of_lt hT_pos) (Int.le_of_lt hT_pos)
            exact int_mul_le_mul_nonneg_p3 hsq (by omega : T ≤ y s) (Int.mul_nonneg (Int.le_of_lt hT_pos) (Int.le_of_lt hT_pos)) (Int.le_of_lt hT_pos)
          have h1 : T ^ 3 * ((binomW_p3 M P Q0 s : Int) * y s) ≤ (y s) ^ 3 * ((binomW_p3 M P Q0 s : Int) * y s) :=
            Int.mul_le_mul_of_nonneg_right hTy (Int.mul_nonneg (Int.ofNat_nonneg _) hy0)
          have h2 : (y s) ^ 3 * ((binomW_p3 M P Q0 s : Int) * y s) = (binomW_p3 M P Q0 s : Int) * (y s) ^ 4 := by
            rw [int_pow_succ_p3 (y s) 3]; ac_rfl
          omega
      · simp only [hy0, ↓reduceIte, Int.mul_zero]; omega
    have hsum := list_sum_map_le_int_p3 _ _ _ hterm
    rw [list_sum_map_mul_left_int_p3, list_sum_map_add_int_p3, list_sum_map_mul_left_int_p3, ← hsum_filter_int] at hsum
    exact hsum
  have hneg_split : T ^ 3 * Sneg ≤ T ^ 4 * (Wneg : Int) + M4 := by
    have hterm : ∀ s ∈ List.range (M + 1),
        T ^ 3 * (if y s < 0 then (binomW_p3 M P Q0 s : Int) * (-(y s)) else 0) ≤
        T ^ 4 * (if decide (D * s ≤ M * P ∧ M * P ≤ D * s + D * B) then (binomW_p3 M P Q0 s : Int) else 0) +
        (binomW_p3 M P Q0 s : Int) * (y s) ^ 4 := by
      intro s _
      have h4nn := hy4_nn s
      have hT4_if_nn : 0 ≤ T ^ 4 * (if decide (D * s ≤ M * P ∧ M * P ≤ D * s + D * B) then (binomW_p3 M P Q0 s : Int) else 0) :=
        Int.mul_nonneg (int_pow_nonneg_p3 (Int.le_of_lt hT_pos) 4) (by split; exact Int.ofNat_nonneg _; omega)
      by_cases hy0 : y s < 0
      · by_cases hyT : -(y s) ≤ T
        · have hdec : decide (D * s ≤ M * P ∧ M * P ≤ D * s + D * B) = true := by
            apply decide_eq_true
            dsimp only [y, T] at hy0 hyT; rw [hDI_eq] at hy0 hyT
            have h1 : ((D * s : Nat) : Int) ≤ ((M * P : Nat) : Int) := by push_cast; omega
            have h2 : ((M * P : Nat) : Int) ≤ ((D * s + D * B : Nat) : Int) := by push_cast; omega
            exact ⟨Int.ofNat_le.mp h1, Int.ofNat_le.mp h2⟩
          simp only [hy0, hdec, ↓reduceIte]
          have h1 : T ^ 3 * ((binomW_p3 M P Q0 s : Int) * (-(y s))) ≤ T ^ 3 * ((binomW_p3 M P Q0 s : Int) * T) :=
            Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hyT (Int.ofNat_nonneg _)) (int_pow_nonneg_p3 (Int.le_of_lt hT_pos) 3)
          have h2 : T ^ 3 * ((binomW_p3 M P Q0 s : Int) * T) = T ^ 4 * (binomW_p3 M P Q0 s : Int) := by rw [int_pow_succ_p3 T 3]; ac_rfl
          omega
        · simp only [hy0, ↓reduceIte]
          have hTy : T ^ 3 ≤ (-(y s)) ^ 3 := by
            rw [int_pow_three_p3, int_pow_three_p3]
            have hsq := int_mul_le_mul_nonneg_p3 (by omega : T ≤ -(y s)) (by omega : T ≤ -(y s)) (Int.le_of_lt hT_pos) (Int.le_of_lt hT_pos)
            exact int_mul_le_mul_nonneg_p3 hsq (by omega : T ≤ -(y s)) (Int.mul_nonneg (Int.le_of_lt hT_pos) (Int.le_of_lt hT_pos)) (Int.le_of_lt hT_pos)
          have h1 : T ^ 3 * ((binomW_p3 M P Q0 s : Int) * (-(y s))) ≤ (-(y s)) ^ 3 * ((binomW_p3 M P Q0 s : Int) * (-(y s))) :=
            Int.mul_le_mul_of_nonneg_right hTy (Int.mul_nonneg (Int.ofNat_nonneg _) (by omega))
          have h2 : (-(y s)) ^ 3 * ((binomW_p3 M P Q0 s : Int) * (-(y s))) = (binomW_p3 M P Q0 s : Int) * (y s) ^ 4 := by
            have hneg4 : (-(y s)) ^ 4 = (y s) ^ 4 := by rw [int_pow_four_p3, int_pow_four_p3, Int.neg_mul_neg]
            rw [← hneg4, int_pow_succ_p3 (-(y s)) 3]; ac_rfl
          omega
      · simp only [hy0, ↓reduceIte, Int.mul_zero]; omega
    have hsum := list_sum_map_le_int_p3 _ _ _ hterm
    rw [list_sum_map_mul_left_int_p3, list_sum_map_add_int_p3, list_sum_map_mul_left_int_p3, ← hsum_filter_int] at hsum
    exact hsum
  have hT4_pos : 0 < T ^ 4 := int_pow_pos_p3 hT_pos 4
  have hDI_cast : DI ^ M = ((D ^ M : Nat) : Int) := by rw [hDI_eq]; exact_mod_cast rfl
  have hpos_fin : T ^ 4 * DI ^ M ≤ T ^ 4 * (24 * (Wpos : Int)) := by
    have h24m : 24 * M4 ≤ 72 * V ^ 2 * DI ^ M := by
      have := Int.mul_le_mul_of_nonneg_left hM4_le (by decide : (0 : Int) ≤ 24)
      have e : 24 * (3 * V ^ 2 * DI ^ M) = 72 * V ^ 2 * DI ^ M := by rw [show (72 : Int) = 24 * 3 by rfl]; ac_rfl
      omega
    have h24s : 24 * (T ^ 3 * Spos) ≤ 24 * (T ^ 4 * (Wpos : Int)) + 24 * M4 := by
      have := Int.mul_le_mul_of_nonneg_left hpos_split (by decide : (0 : Int) ≤ 24); rw [Int.mul_add] at this; exact this
    have e1 : (T ^ 4 + 72 * V ^ 2) * DI ^ M = T ^ 4 * DI ^ M + 72 * V ^ 2 * DI ^ M := Int.add_mul _ _ _
    have e2 : 24 * (T ^ 3 * Spos) = 24 * T ^ 3 * Spos := by ac_rfl
    have e3 : 24 * (T ^ 4 * (Wpos : Int)) = T ^ 4 * (24 * (Wpos : Int)) := by ac_rfl
    omega
  have hneg_fin : T ^ 4 * DI ^ M ≤ T ^ 4 * (24 * (Wneg : Int)) := by
    have h24m : 24 * M4 ≤ 72 * V ^ 2 * DI ^ M := by
      have := Int.mul_le_mul_of_nonneg_left hM4_le (by decide : (0 : Int) ≤ 24)
      have e : 24 * (3 * V ^ 2 * DI ^ M) = 72 * V ^ 2 * DI ^ M := by rw [show (72 : Int) = 24 * 3 by rfl]; ac_rfl
      omega
    have h24s : 24 * (T ^ 3 * Sneg) ≤ 24 * (T ^ 4 * (Wneg : Int)) + 24 * M4 := by
      have := Int.mul_le_mul_of_nonneg_left hneg_split (by decide : (0 : Int) ≤ 24); rw [Int.mul_add] at this; exact this
    have e1 : (T ^ 4 + 72 * V ^ 2) * DI ^ M = T ^ 4 * DI ^ M + 72 * V ^ 2 * DI ^ M := Int.add_mul _ _ _
    have e2 : 24 * (T ^ 3 * Sneg) = 24 * T ^ 3 * Spos := by rw [← hS_eq.1]; ac_rfl
    have e3 : 24 * (T ^ 4 * (Wneg : Int)) = T ^ 4 * (24 * (Wneg : Int)) := by ac_rfl
    omega
  have hposI : DI ^ M ≤ 24 * (Wpos : Int) := Int.le_of_mul_le_mul_left hpos_fin hT4_pos
  have hnegI : DI ^ M ≤ 24 * (Wneg : Int) := Int.le_of_mul_le_mul_left hneg_fin hT4_pos
  rw [hDI_cast] at hposI hnegI
  exact ⟨by exact_mod_cast hposI, by exact_mod_cast hnegI⟩

/-- Mode lower bound & local `≤ 2` step-ratio bound on `[1/4, 3/4]` (`M ≥ 900`). -/
private theorem binomW_mode_and_ratio_p3 (M P Q0 : Nat)
    (hM : 900 ≤ M) (hD_pos : 1 ≤ P + Q0)
    (hP_lo : P + Q0 ≤ 4 * P) (hP_hi : 4 * P ≤ 3 * (P + Q0)) :
    let D := P + Q0
    let B := 2 * (natSqrt M + 1)
    let sm := ((M + 1) * P) / D
    (∀ s ≤ M, binomW_p3 M P Q0 s ≤ binomW_p3 M P Q0 sm) ∧
    D ^ M ≤ (M + 1) * binomW_p3 M P Q0 sm ∧
    (∀ s < M, M * P ≤ D * s + D * (B + 3) → D * s ≤ M * P + D * (B + 3) →
      binomW_p3 M P Q0 s ≤ 2 * binomW_p3 M P Q0 (s + 1) ∧
      binomW_p3 M P Q0 (s + 1) ≤ 2 * binomW_p3 M P Q0 s) := by
  intro D B sm
  have hP_pos : 1 ≤ P := by omega
  have hQ0_pos : 1 ≤ Q0 := by omega
  have hstep_rel : ∀ s < M,
      (s + 1) * Q0 * binomW_p3 M P Q0 (s + 1) = (M - s) * P * binomW_p3 M P Q0 s := by
    intro s hsM
    unfold binomW_p3
    have h1 := binCoeff_step_p3 M s hsM
    have hpP : P ^ (s + 1) = P * P ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpQ : Q0 ^ (M - s) = Q0 * Q0 ^ (M - (s + 1)) := by
      conv => lhs; rw [show M - s = (M - (s + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    calc (s + 1) * Q0 * (binCoeff M (s + 1) * P ^ (s + 1) * Q0 ^ (M - (s + 1)))
        = ((s + 1) * binCoeff M (s + 1)) * P * P ^ s * (Q0 * Q0 ^ (M - (s + 1))) := by rw [hpP]; ac_rfl
      _ = ((M - s) * binCoeff M s) * P * P ^ s * Q0 ^ (M - s) := by rw [h1, ← hpQ]
      _ = (M - s) * P * (binCoeff M s * P ^ s * Q0 ^ (M - s)) := by ac_rfl
  have hsm_le_M : sm ≤ M := by
    have hlt : (M + 1) * P < (M + 1) * D := Nat.mul_lt_mul_of_pos_left (by dsimp [D]; omega) (by omega)
    have hdiv := (Nat.div_lt_iff_lt_mul (by dsimp [D]; exact hD_pos : 0 < D)).mpr hlt
    dsimp [sm]; omega
  have hinc : ∀ s < sm, binomW_p3 M P Q0 s ≤ binomW_p3 M P Q0 (s + 1) := by
    intro s hsm
    have hcmp : (s + 1) * Q0 ≤ (M - s) * P := by
      have h1 : (s + 1) * D ≤ (M + 1) * P := by
        have hdm := Nat.mul_div_le ((M + 1) * P) D
        have hmul := Nat.mul_le_mul_right D (by omega : s + 1 ≤ sm)
        rw [Nat.mul_comm D sm] at hdm; dsimp [sm] at hmul hdm; omega
      have e1 : (s + 1) * D = (s + 1) * P + (s + 1) * Q0 := by dsimp [D]; rw [Nat.mul_add]
      have e2 : (M + 1) * P = (s + 1) * P + (M - s) * P := by rw [← Nat.add_mul]; congr 1; omega
      omega
    have hmul : (s + 1) * Q0 * binomW_p3 M P Q0 s ≤ (s + 1) * Q0 * binomW_p3 M P Q0 (s + 1) := by
      rw [hstep_rel s (by omega)]; exact Nat.mul_le_mul_right _ hcmp
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) hQ0_pos)
  have hdec : ∀ s, sm ≤ s → s < M → binomW_p3 M P Q0 (s + 1) ≤ binomW_p3 M P Q0 s := by
    intro s hsm hsM
    have hcmp : (M - s) * P ≤ (s + 1) * Q0 := by
      have h1 : (M + 1) * P < (s + 1) * D := by
        have hdiv := Nat.div_add_mod ((M + 1) * P) D
        have hmod := Nat.mod_lt ((M + 1) * P) (by dsimp [D]; exact hD_pos : 0 < D)
        have h2 : (sm + 1) * D ≤ (s + 1) * D := Nat.mul_le_mul_right D (by omega)
        have e : (sm + 1) * D = D * sm + D := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm sm D]
        dsimp [sm] at hdiv h2 e; omega
      have e1 : (s + 1) * D = (s + 1) * P + (s + 1) * Q0 := by dsimp [D]; rw [Nat.mul_add]
      have e2 : (M + 1) * P = (s + 1) * P + (M - s) * P := by rw [← Nat.add_mul]; congr 1; omega
      omega
    have hmul : (s + 1) * Q0 * binomW_p3 M P Q0 (s + 1) ≤ (s + 1) * Q0 * binomW_p3 M P Q0 s := by
      rw [hstep_rel s hsM]; exact Nat.mul_le_mul_right _ hcmp
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) hQ0_pos)
  have hmode : ∀ s ≤ M, binomW_p3 M P Q0 s ≤ binomW_p3 M P Q0 sm := by
    intro s hsM
    by_cases hle : s ≤ sm
    · suffices ∀ d, s + d ≤ sm → binomW_p3 M P Q0 s ≤ binomW_p3 M P Q0 (s + d) by
        simpa [show s + (sm - s) = sm by omega] using this (sm - s) (by omega)
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih => intro hd; exact Nat.le_trans (ih (by omega)) (hinc (s + d) (by omega))
    · suffices ∀ d, sm + d ≤ M → binomW_p3 M P Q0 (sm + d) ≤ binomW_p3 M P Q0 sm by
        simpa [show sm + (s - sm) = s by omega] using this (s - sm) (by omega)
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih => intro hd; exact Nat.le_trans (hdec (sm + d) (by omega) (by omega)) (ih (by omega))
  have hmode_lb : D ^ M ≤ (M + 1) * binomW_p3 M P Q0 sm := by
    have hsum : ((List.range (M + 1)).map (binomW_p3 M P Q0)).sum = D ^ M := by
      have hI := (binomW_central_moments_p3 M P Q0).1
      rw [← int_sum_map_natCast_p3] at hI
      have hDcast : ((P : Int) + (Q0 : Int)) ^ M = ((D ^ M : Nat) : Int) := by dsimp [D]; exact_mod_cast rfl
      rw [hDcast] at hI; exact_mod_cast hI
    rw [← hsum]
    have hle := list_sum_map_le_nat_p3 (List.range (M + 1)) (binomW_p3 M P Q0) (fun _ => binomW_p3 M P Q0 sm)
      (fun s hs => hmode s (by have := List.mem_range.mp hs; omega))
    rwa [list_sum_map_const_nat_p3, List.length_range] at hle
  have hratio : ∀ s < M, M * P ≤ D * s + D * (B + 3) → D * s ≤ M * P + D * (B + 3) →
      binomW_p3 M P Q0 s ≤ 2 * binomW_p3 M P Q0 (s + 1) ∧
      binomW_p3 M P Q0 (s + 1) ≤ 2 * binomW_p3 M P Q0 s := by
    intro s hsM hlo hhi
    have hB_small : 12 * (B + 4) ≤ M := by
      have hs30 : 30 ≤ natSqrt M := natSqrt_le_iff_p3.mpr (by omega)
      have hsp := (natSqrt_spec M).1; rw [Nat.pow_two] at hsp
      have h1 : 24 * natSqrt M + 72 ≤ 30 * natSqrt M := by omega
      have h2 : 30 * natSqrt M ≤ natSqrt M * natSqrt M := Nat.mul_le_mul_right _ hs30
      dsimp [B]; omega
    have h6PQ : D * D ≤ 6 * (P * Q0) := by
      have hI := (band_quarter_PQ_p3 P Q0 hP_lo hP_hi).2
      rw [int_pow_two_p3] at hI
      have hI' : (((P + Q0) * (P + Q0) : Nat) : Int) ≤ ((6 * (P * Q0) : Nat) : Int) := by
        push_cast
        have : 6 * (P : Int) * (Q0 : Int) = 6 * ((P : Int) * (Q0 : Int)) := by ac_rfl
        omega
      exact_mod_cast hI'
    have hbudget : 2 * (D * (B + 4) * D) ≤ M * P * Q0 := by
      have h1 : 12 * (D * (B + 4) * D) ≤ M * (D * D) := by
        have := Nat.mul_le_mul_right (D * D) hB_small
        have e : 12 * (B + 4) * (D * D) = 12 * (D * (B + 4) * D) := by ac_rfl
        omega
      have h2 : M * (D * D) ≤ 6 * (M * P * Q0) := by
        have := Nat.mul_le_mul_left M h6PQ
        have e : M * (6 * (P * Q0)) = 6 * (M * P * Q0) := by ac_rfl
        omega
      omega
    have hMD : D * M = M * P + M * Q0 := by dsimp [D]; rw [Nat.mul_comm, Nat.mul_add]
    have hDs_add : D * (M - s) + D * s = D * M := by rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hsM)]
    constructor
    · have hcmp : (s + 1) * Q0 ≤ 2 * ((M - s) * P) := by
        have h1 : D * ((s + 1) * Q0) ≤ M * P * Q0 + D * (B + 4) * Q0 := by
          have hDs1 : D * (s + 1) ≤ M * P + D * (B + 4) := by
            have e1 : D * (s + 1) = D * s + D := by rw [Nat.mul_add, Nat.mul_one]
            have e2 : D * (B + 4) = D * (B + 3) + D := by rw [show B + 4 = (B + 3) + 1 by omega, Nat.mul_add, Nat.mul_one]
            omega
          have hmul := Nat.mul_le_mul_right Q0 hDs1; rw [Nat.add_mul (M * P)] at hmul
          have e : D * (s + 1) * Q0 = D * ((s + 1) * Q0) := by ac_rfl
          rwa [e] at hmul
        have h2 : M * P * Q0 ≤ D * ((M - s) * P) + D * (B + 3) * P := by
          have hsub : M * Q0 ≤ D * (M - s) + D * (B + 3) := by omega
          have hmul := Nat.mul_le_mul_right P hsub; rw [Nat.add_mul (D * (M - s))] at hmul
          have e1 : M * Q0 * P = M * P * Q0 := by ac_rfl
          have e2 : D * (M - s) * P = D * ((M - s) * P) := by ac_rfl
          rwa [e1, e2] at hmul
        have h3 : D * (B + 4) * Q0 + 2 * (D * (B + 3) * P) ≤ M * P * Q0 := by
          have hB34 : D * (B + 3) * P ≤ D * (B + 4) * P := Nat.mul_le_mul_right P (Nat.mul_le_mul_left D (by omega))
          have hPQ2D : Q0 + 2 * P ≤ 2 * D := by dsimp [D]; omega
          have hmul := Nat.mul_le_mul_left (D * (B + 4)) hPQ2D; rw [Nat.mul_add] at hmul
          have e1 : D * (B + 4) * (2 * P) = 2 * (D * (B + 4) * P) := by ac_rfl
          have e2 : D * (B + 4) * (2 * D) = 2 * (D * (B + 4) * D) := by ac_rfl
          rw [e1, e2] at hmul
          omega
        have hD_fin : D * ((s + 1) * Q0) ≤ D * (2 * ((M - s) * P)) := by
          have e : D * (2 * ((M - s) * P)) = 2 * (D * ((M - s) * P)) := by ac_rfl
          omega
        exact Nat.le_of_mul_le_mul_left hD_fin (by dsimp [D]; exact hD_pos)
      have hmul : (s + 1) * Q0 * binomW_p3 M P Q0 s ≤ (s + 1) * Q0 * (2 * binomW_p3 M P Q0 (s + 1)) := by
        have e : (s + 1) * Q0 * (2 * binomW_p3 M P Q0 (s + 1)) = 2 * ((s + 1) * Q0 * binomW_p3 M P Q0 (s + 1)) := by ac_rfl
        rw [e, hstep_rel s hsM, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hcmp
      exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) hQ0_pos)
    · have hcmp : (M - s) * P ≤ 2 * ((s + 1) * Q0) := by
        have h1 : D * ((M - s) * P) ≤ M * P * Q0 + D * (B + 3) * P := by
          have hsub : D * (M - s) ≤ M * Q0 + D * (B + 3) := by omega
          have hmul := Nat.mul_le_mul_right P hsub; rw [Nat.add_mul (M * Q0)] at hmul
          have e1 : D * (M - s) * P = D * ((M - s) * P) := by ac_rfl
          have e2 : M * Q0 * P = M * P * Q0 := by ac_rfl
          rwa [e1, e2] at hmul
        have h2 : M * P * Q0 ≤ D * ((s + 1) * Q0) + D * (B + 3) * Q0 := by
          have hlo1 : M * P ≤ D * (s + 1) + D * (B + 3) := by have : D * s ≤ D * (s + 1) := Nat.mul_le_mul_left D (by omega); omega
          have hmul := Nat.mul_le_mul_right Q0 hlo1; rw [Nat.add_mul (D * (s + 1))] at hmul
          have e : D * (s + 1) * Q0 = D * ((s + 1) * Q0) := by ac_rfl
          rwa [e] at hmul
        have h3 : D * (B + 3) * P + 2 * (D * (B + 3) * Q0) ≤ M * P * Q0 := by
          have hB34P : D * (B + 3) * P ≤ D * (B + 4) * P := Nat.mul_le_mul_right P (Nat.mul_le_mul_left D (by omega))
          have hB34Q : D * (B + 3) * Q0 ≤ D * (B + 4) * Q0 := Nat.mul_le_mul_right Q0 (Nat.mul_le_mul_left D (by omega))
          have hPQ2D : P + 2 * Q0 ≤ 2 * D := by dsimp [D]; omega
          have hmul := Nat.mul_le_mul_left (D * (B + 4)) hPQ2D; rw [Nat.mul_add] at hmul
          have e1 : D * (B + 4) * (2 * Q0) = 2 * (D * (B + 4) * Q0) := by ac_rfl
          have e2 : D * (B + 4) * (2 * D) = 2 * (D * (B + 4) * D) := by ac_rfl
          rw [e1, e2] at hmul
          omega
        have hD_fin : D * ((M - s) * P) ≤ D * (2 * ((s + 1) * Q0)) := by
          have e : D * (2 * ((s + 1) * Q0)) = 2 * (D * ((s + 1) * Q0)) := by ac_rfl
          omega
        exact Nat.le_of_mul_le_mul_left hD_fin (by dsimp [D]; exact hD_pos)
      have hmul : (s + 1) * Q0 * binomW_p3 M P Q0 (s + 1) ≤ (s + 1) * Q0 * (2 * binomW_p3 M P Q0 s) := by
        rw [hstep_rel s hsM]
        have e : (s + 1) * Q0 * (2 * binomW_p3 M P Q0 s) = (2 * ((s + 1) * Q0)) * binomW_p3 M P Q0 s := by ac_rfl
        rw [e]; exact Nat.mul_le_mul_right _ hcmp
      exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) hQ0_pos)
  exact ⟨hmode, hmode_lb, hratio⟩

private theorem binomW_dist_ratio_p3 (M P Q0 : Nat)
    (hM : 900 ≤ M) (hD_pos : 1 ≤ P + Q0)
    (hP_lo : P + Q0 ≤ 4 * P) (hP_hi : 4 * P ≤ 3 * (P + Q0)) :
    let D := P + Q0; let B := 2 * (natSqrt M + 1)
    ∀ (d s : Nat), s + d ≤ M →
      M * P ≤ D * s + D * (B + 3) → D * (s + d) ≤ M * P + D * (B + 3) →
      binomW_p3 M P Q0 s ≤ 2 ^ d * binomW_p3 M P Q0 (s + d) ∧
      binomW_p3 M P Q0 (s + d) ≤ 2 ^ d * binomW_p3 M P Q0 s := by
  intro D B d
  have hrat := (binomW_mode_and_ratio_p3 M P Q0 hM hD_pos hP_lo hP_hi).2.2
  induction d with
  | zero => intro s _ _ _; simp
  | succ d ih =>
    intro s hsd hlo hhi
    have hhi_d : D * (s + d) ≤ M * P + D * (B + 3) := Nat.le_trans (Nat.mul_le_mul_left D (by omega)) hhi
    have hih := ih s (by omega) hlo hhi_d
    have hlo_sd : M * P ≤ D * (s + d) + D * (B + 3) := Nat.le_trans hlo (Nat.add_le_add_right (Nat.mul_le_mul_left D (by omega)) _)
    have hstep := hrat (s + d) (by omega) hlo_sd hhi_d
    rw [show s + (d + 1) = (s + d) + 1 by omega]
    constructor
    · calc binomW_p3 M P Q0 s ≤ 2 ^ d * binomW_p3 M P Q0 (s + d) := hih.1
        _ ≤ 2 ^ d * (2 * binomW_p3 M P Q0 (s + d + 1)) := Nat.mul_le_mul_left _ hstep.1
        _ = 2 ^ (d + 1) * binomW_p3 M P Q0 (s + d + 1) := by rw [Nat.pow_succ]; ac_rfl
    · calc binomW_p3 M P Q0 (s + d + 1) ≤ 2 * binomW_p3 M P Q0 (s + d) := hstep.2
        _ ≤ 2 * (2 ^ d * binomW_p3 M P Q0 s) := Nat.mul_le_mul_left 2 hih.2
        _ = 2 ^ (d + 1) * binomW_p3 M P Q0 s := by rw [Nat.pow_succ]; ac_rfl

private theorem binomW_corridor_point_lb_p3 (M P Q0 s : Nat)
    (hM : 900 ≤ M) (hD_pos : 1 ≤ P + Q0)
    (hP_lo : P + Q0 ≤ 4 * P) (hP_hi : 4 * P ≤ 3 * (P + Q0)) (hsM : s ≤ M)
    (hlo : M * P ≤ (P + Q0) * s + (P + Q0) * (2 * (natSqrt M + 1)))
    (hhi : (P + Q0) * s ≤ M * P + (P + Q0) * (2 * (natSqrt M + 1))) :
    (P + Q0) ^ M ≤ (M + 1) * 2 ^ (2 * (natSqrt M + 1) + 1) * binomW_p3 M P Q0 s := by
  let D := P + Q0; let B := 2 * (natSqrt M + 1); let sm := ((M + 1) * P) / D
  have hlo' : M * P ≤ D * s + D * B := hlo; have hhi' : D * s ≤ M * P + D * B := hhi
  have hmode_lb := (binomW_mode_and_ratio_p3 M P Q0 hM hD_pos hP_lo hP_hi).2.1
  have hdist := binomW_dist_ratio_p3 M P Q0 hM hD_pos hP_lo hP_hi
  have hsm_le_M : sm ≤ M := by
    have hlt : (M + 1) * P < (M + 1) * D := Nat.mul_lt_mul_of_pos_left (by dsimp [D]; omega) (by omega)
    have hdiv := (Nat.div_lt_iff_lt_mul (by dsimp [D]; exact hD_pos : 0 < D)).mpr hlt; dsimp [sm]; omega
  have hsm_hi : D * sm ≤ M * P + D := by
    have h1 : D * sm ≤ (M + 1) * P := by dsimp [sm]; exact Nat.mul_div_le ((M + 1) * P) D
    have h2 : (M + 1) * P = M * P + P := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : P ≤ D := by dsimp [D]; omega
    omega
  have hsm_lo : M * P ≤ D * sm + D := by
    have h1 : (M + 1) * P < D * (sm + 1) := by
      have hdiv := Nat.div_add_mod ((M + 1) * P) D
      have hmod := Nat.mod_lt ((M + 1) * P) (by dsimp [D]; exact hD_pos : 0 < D)
      have e : D * (sm + 1) = D * sm + D := by rw [Nat.mul_add, Nat.mul_one]
      dsimp [sm] at hdiv e ⊢; omega
    have h2 : M * P ≤ (M + 1) * P := Nat.mul_le_mul_right P (by omega)
    have e : D * (sm + 1) = D * sm + D := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hB3_ge : D * B ≤ D * (B + 3) := Nat.mul_le_mul_left D (by omega)
  have h1_le_B3 : D ≤ D * (B + 3) := by
    have := Nat.mul_le_mul_left D (by dsimp [B]; omega : 1 ≤ B + 3); rwa [Nat.mul_one] at this
  have hDB1 : D * B + D = D * (B + 1) := by rw [Nat.mul_add, Nat.mul_one]
  have hratio_sm : binomW_p3 M P Q0 sm ≤ 2 ^ (B + 1) * binomW_p3 M P Q0 s := by
    by_cases hle : s ≤ sm
    · have hd : sm - s ≤ B + 1 := by
        have hmul : D * (sm - s) ≤ D * (B + 1) := by
          have : D * s + D * (sm - s) = D * sm := by rw [← Nat.mul_add, Nat.add_sub_of_le hle]
          omega
        exact Nat.le_of_mul_le_mul_left hmul (by dsimp [D]; exact hD_pos)
      have hlo_s : M * P ≤ (P + Q0) * s + (P + Q0) * (2 * (natSqrt M + 1) + 3) := by change M * P ≤ D * s + D * (B + 3); omega
      have hhi_sm : (P + Q0) * (s + (sm - s)) ≤ M * P + (P + Q0) * (2 * (natSqrt M + 1) + 3) := by
        rw [Nat.add_sub_of_le hle]; change D * sm ≤ M * P + D * (B + 3); omega
      have hr := (hdist (sm - s) s (by omega) hlo_s hhi_sm).2; rw [Nat.add_sub_of_le hle] at hr
      exact Nat.le_trans hr (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd))
    · have hd : s - sm ≤ B + 1 := by
        have hmul : D * (s - sm) ≤ D * (B + 1) := by
          have : D * sm + D * (s - sm) = D * s := by rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : sm ≤ s)]
          omega
        exact Nat.le_of_mul_le_mul_left hmul (by dsimp [D]; exact hD_pos)
      have hlo_sm : M * P ≤ (P + Q0) * sm + (P + Q0) * (2 * (natSqrt M + 1) + 3) := by change M * P ≤ D * sm + D * (B + 3); omega
      have hhi_s : (P + Q0) * (sm + (s - sm)) ≤ M * P + (P + Q0) * (2 * (natSqrt M + 1) + 3) := by
        rw [Nat.add_sub_of_le (by omega : sm ≤ s)]; change D * s ≤ M * P + D * (B + 3); omega
      have hr := (hdist (s - sm) sm (by omega) hlo_sm hhi_s).1; rw [Nat.add_sub_of_le (by omega : sm ≤ s)] at hr
      exact Nat.le_trans hr (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd))
  calc D ^ M ≤ (M + 1) * binomW_p3 M P Q0 sm := hmode_lb
    _ ≤ (M + 1) * (2 ^ (B + 1) * binomW_p3 M P Q0 s) := Nat.mul_le_mul_left _ hratio_sm
    _ = (M + 1) * 2 ^ (B + 1) * binomW_p3 M P Q0 s := by ac_rfl

private theorem binomW_a0_lb_p3 (K M P Q0 : Nat)
    (hK : 1 ≤ K) (hM : 900 ≤ M) (hDKM : P + Q0 = K * M)
    (hP_lo : P + Q0 ≤ 4 * P) (hP_hi : 4 * P ≤ 3 * (P + Q0)) :
    (P + Q0) ^ M ≤ 2 * (M + 1) * binomW_p3 M P Q0 (P / K) := by
  let D := P + Q0; let B := 2 * (natSqrt M + 1); let a0 := P / K; let sm := ((M + 1) * P) / D
  have hD_pos : 1 ≤ D := by have := Nat.mul_pos hK (by omega : 0 < M); dsimp [D]; omega
  have hmode_lb := (binomW_mode_and_ratio_p3 M P Q0 hM hD_pos hP_lo hP_hi).2.1
  have hrat := (binomW_mode_and_ratio_p3 M P Q0 hM hD_pos hP_lo hP_hi).2.2
  have hdivP := Nat.div_add_mod P K; have hmodP := Nat.mod_lt P (by omega : 0 < K)
  have hDa0_le : D * a0 ≤ M * P := by
    dsimp [D, a0]
    rw [hDKM]
    have e : K * M * (P / K) = M * (K * (P / K)) := by ac_rfl
    rw [e]; exact Nat.mul_le_mul_left M (by omega)
  have hMP_lt : M * P < D * (a0 + 1) := by
    dsimp [D, a0]; rw [hDKM]
    have e : K * M * (P / K + 1) = M * (K * (P / K) + K) := by
      rw [Nat.mul_add (K * M) (P / K) 1, Nat.mul_one, Nat.mul_add M (K * (P / K)) K]
      have t1 : K * M * (P / K) = M * (K * (P / K)) := by ac_rfl
      have t2 : K * M = M * K := Nat.mul_comm K M; rw [t1, t2]
    rw [e]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have ha0_le_sm : a0 ≤ sm :=
    (Nat.le_div_iff_mul_le hD_pos).mpr (Nat.le_trans (by rw [Nat.mul_comm]; exact hDa0_le) (Nat.mul_le_mul_right P (by omega)))
  have hsm_le_a01 : sm ≤ a0 + 1 := by
    have hlt : (M + 1) * P < (a0 + 2) * D := by
      have e1 : (M + 1) * P = M * P + P := by rw [Nat.add_mul, Nat.one_mul]
      have e2 : (a0 + 2) * D = D * (a0 + 1) + D := by
        rw [show a0 + 2 = (a0 + 1) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.mul_comm (a0 + 1) D]
      have hPD : P ≤ D := by dsimp [D]; omega
      omega
    have hdiv := (Nat.div_lt_iff_lt_mul hD_pos).mpr hlt; dsimp [sm]; omega
  have ha0_lt_M : a0 < M := by
    have h1 : 4 * (K * a0) ≤ 3 * (K * M) := by dsimp [a0]; omega
    have e1 : 4 * (K * a0) = K * (4 * a0) := by ac_rfl
    have e2 : 3 * (K * M) = K * (3 * M) := by ac_rfl
    rw [e1, e2] at h1
    have h2 := Nat.le_of_mul_le_mul_left h1 (by omega : 0 < K); omega
  have hsm_le_2a0 : binomW_p3 M P Q0 sm ≤ 2 * binomW_p3 M P Q0 a0 := by
    by_cases heq : sm = a0
    · rw [heq]; omega
    · have hsm1 : sm = a0 + 1 := by omega
      rw [hsm1]
      have h1_le_B3 : D ≤ D * (B + 3) := by
        have := Nat.mul_le_mul_left D (by dsimp [B]; omega : 1 ≤ B + 3); rwa [Nat.mul_one] at this
      have hDa01 : D * (a0 + 1) = D * a0 + D := by rw [Nat.mul_add, Nat.mul_one]
      have hlo_a0 : M * P ≤ (P + Q0) * a0 + (P + Q0) * (2 * (natSqrt M + 1) + 3) := by change M * P ≤ D * a0 + D * (B + 3); omega
      have hhi_a0 : (P + Q0) * a0 ≤ M * P + (P + Q0) * (2 * (natSqrt M + 1) + 3) := by change D * a0 ≤ M * P + D * (B + 3); omega
      exact (hrat a0 ha0_lt_M hlo_a0 hhi_a0).2
  calc D ^ M ≤ (M + 1) * binomW_p3 M P Q0 sm := hmode_lb
    _ ≤ (M + 1) * (2 * binomW_p3 M P Q0 a0) := Nat.mul_le_mul_left _ hsm_le_2a0
    _ = 2 * (M + 1) * binomW_p3 M P Q0 a0 := by ac_rfl

-- ============================================================================
-- SECTION 3: Generalized Sharp Full-Critical-Entropy Family InFamilyCSharpGen
-- ============================================================================

private def natProd_p3 : List Nat → Nat
  | [] => 1
  | a :: rest => a * natProd_p3 rest

private theorem natProd_append_p3 (l1 l2 : List Nat) : natProd_p3 (l1 ++ l2) = natProd_p3 l1 * natProd_p3 l2 := by
  induction l1 with | nil => simp [natProd_p3] | cons a r ih => simp [natProd_p3, ih, Nat.mul_assoc]

private theorem natProd_reverse_p3 (l : List Nat) : natProd_p3 l.reverse = natProd_p3 l := by
  induction l with | nil => rfl | cons a r ih => simp [natProd_p3, natProd_append_p3, ih, Nat.mul_comm]

private theorem nat_sum_reverse_p3 (l : List Nat) : l.reverse.sum = l.sum := by
  induction l with | nil => rfl | cons a r ih => simp [nat_sum_append_p3, ih, Nat.add_comm]

private theorem sum_filter_ge_of_zero_p3 (l : List Nat) (p : Nat → Bool) (f : Nat → Nat)
    (hz : ∀ x ∈ l, p x = false → f x = 0) : (l.map f).sum ≤ ((l.filter p).map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; have := hz a (by simp) hp; have := ih (fun x hx => hz x (by simp [hx])); omega
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]; have := ih (fun x hx => hz x (by simp [hx])); omega

private theorem cauchy_schwarz_nat_p3 {α : Type _} (l : List α) (f : α → Nat) :
    (l.map f).sum * (l.map f).sum ≤ l.length * (l.map (fun x => f x * f x)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    let S := (rest.map f).sum; let Q := (rest.map (fun x => f x * f x)).sum
    have hcross : 2 * (f a * S) ≤ rest.length * (f a * f a) + Q := by
      have hgen : ∀ (xs : List α), 2 * (f a * (xs.map f).sum) ≤ xs.length * (f a * f a) + (xs.map (fun x => f x * f x)).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h2ab : 2 * (f a * f b) ≤ f a * f a + f b * f b := by
            have hsq := int_sq_nonneg_p3 ((f a : Int) - (f b : Int))
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (f b : Int) (f a : Int)] at hsq
            exact Int.ofNat_le.mp (by push_cast; omega)
          rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
      exact hgen rest
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    change f a * f a + f a * S + (S * f a + S * S) ≤ (rest.length * (f a * f a) + rest.length * Q) + (f a * f a + Q)
    rw [Nat.mul_comm S (f a)]; dsimp only [S, Q] at hcross ⊢; omega

private theorem sum_group_by_take_p3 (L : Nat) (w : List Bool → Nat) (xs : List (List Bool))
    (hall : ∀ u ∈ xs, u.take L ∈ allBoolLists L) :
    (xs.map (fun u => w (u.take L))).sum =
      ((allBoolLists L).map (fun p => (xs.filter (fun u => decide (u.take L = p))).length * w p)).sum := by
  induction xs with
  | nil => simp [list_sum_map_const_nat_p3]
  | cons u rest ih =>
    have hih := ih (fun v hv => hall v (by simp [hv]))
    have hmap : (allBoolLists L).map (fun p => ((u :: rest).filter (fun v => decide (v.take L = p))).length * w p) =
        (allBoolLists L).map (fun p => (if u.take L = p then w p else 0) + (rest.filter (fun v => decide (v.take L = p))).length * w p) :=
      List.map_congr_left fun p _ => by
        simp only [List.filter_cons]; by_cases heq : u.take L = p <;> simp [heq, Nat.add_mul] <;> omega
    rw [hmap, list_sum_map_add_nat_p3, ← hih, List.map_cons, List.sum_cons]
    have hind : ∀ (ps : List (List Bool)), ps.Nodup → u.take L ∈ ps →
        (ps.map (fun p => if u.take L = p then w p else 0)).sum = w (u.take L) := by
      intro ps; induction ps with
      | nil => intro _ h; cases h
      | cons p restp ihp =>
        intro hnd hmem; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with hEq | hIn
        · rw [hEq]; simp only [↓reduceIte]
          rw [List.map_congr_left (fun q hq => by simp [show p ≠ q from fun h => hnd.1 (h ▸ hq)] :
            ∀ q ∈ restp, (if p = q then w q else 0) = 0), list_sum_map_const_nat_p3]; simp
        · simp only [show u.take L ≠ p from fun h => hnd.1 (h ▸ hIn), ↓reduceIte, Nat.zero_add]; exact ihp hnd.2 hIn
    rw [hind (allBoolLists L) (allBoolLists_nodup L) (hall u (by simp))]

private def cartesianConcat_p3 : List (List (List Bool)) → List (List Bool)
  | [] => [[]]
  | B :: rest => B.flatMap (fun u => (cartesianConcat_p3 rest).map (u ++ ·))

private theorem cartesianConcat_length_p3 (Bs : List (List (List Bool))) :
    (cartesianConcat_p3 Bs).length = natProd_p3 (Bs.map List.length) := by
  induction Bs with
  | nil => rfl
  | cons B rest ih =>
    simp only [cartesianConcat_p3, length_flatMap_p3, List.map_cons, natProd_p3]
    rw [List.map_congr_left (fun _ _ => by simp : ∀ u ∈ B, ((cartesianConcat_p3 rest).map (u ++ ·)).length = (cartesianConcat_p3 rest).length),
      list_sum_map_const_nat_p3, ih]

private theorem cartesianConcat_nodup_p3 (Bs : List (List (List Bool))) (M : Nat)
    (hnd : ∀ B ∈ Bs, B.Nodup) (hunif : ∀ B ∈ Bs, ∀ u ∈ B, u.length = M) :
    (cartesianConcat_p3 Bs).Nodup := by
  induction Bs with
  | nil => simp [cartesianConcat_p3]
  | cons B rest ih =>
    simp only [cartesianConcat_p3]
    have hnd_rest := ih (fun B' hB' => hnd B' (by simp [hB'])) (fun B' hB' => hunif B' (by simp [hB']))
    apply nodup_flatMap_p3 B _ (hnd B (by simp))
      (fun u _ => nodup_map_inj_p3 (u ++ ·) _ hnd_rest (fun _ _ _ _ h => List.append_cancel_left h))
    intro u hu v hv hne x hx hy
    rcases List.mem_map.mp hx with ⟨r1, _, rfl⟩; rcases List.mem_map.mp hy with ⟨r2, _, heq⟩
    have hul : u.length = M := hunif B (by simp) u hu; have hvl : v.length = M := hunif B (by simp) v hv
    have htake := congrArg (List.take M) heq
    rw [take_append_of_le_p3 v r2 (by omega), take_append_of_le_p3 u r1 (by omega),
      List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htake
    exact hne htake.symm

private theorem cartesianConcat_mem_extract_p3 (Bs : List (List (List Bool))) (M : Nat) :
    ∀ W ∈ cartesianConcat_p3 Bs, (∀ B ∈ Bs, ∀ u ∈ B, u.length = M) →
      W.length = Bs.length * M ∧ (∀ j (hj : j < Bs.length), (W.drop (j * M)).take M ∈ Bs[j]) := by
  induction Bs with
  | nil => intro W hW _; simp only [cartesianConcat_p3, List.mem_singleton] at hW; subst hW; exact ⟨by simp, fun j hj => by simp at hj⟩
  | cons B rest ih =>
    intro W hW hunif; rcases List.mem_flatMap.mp hW with ⟨u, hu, hW'⟩; rcases List.mem_map.mp hW' with ⟨Wrest, hWrest, rfl⟩
    have hul : u.length = M := hunif B (by simp) u hu
    obtain ⟨hWrest_len, hWrest_blk⟩ := ih Wrest hWrest (fun B' hB' => hunif B' (by simp [hB']))
    refine ⟨by simp [List.length_append, hul, hWrest_len, Nat.succ_mul]; omega, fun j hj => ?_⟩
    cases j with
    | zero => rw [Nat.zero_mul, List.drop_zero, take_append_of_le_p3 u Wrest (by omega), List.take_of_length_le (by omega)]; exact hu
    | succ j' =>
      rw [drop_append_of_ge_p3 u Wrest (by rw [Nat.succ_mul]; omega), hul,
        show (j' + 1) * M - M = j' * M by rw [Nat.succ_mul]; omega]
      simpa using hWrest_blk j' (by simpa using hj)

private theorem binom_term_le_pow_p3 (n P Q0 k : Nat) (hk : k ≤ n) :
    binCoeff n k * P ^ k * Q0 ^ (n - k) ≤ (P + Q0) ^ n := by
  have hsum : ((List.range (n + 1)).map (binomW_p3 n P Q0)).sum = (P + Q0) ^ n := by
    have hI := (binomW_central_moments_p3 n P Q0).1
    rw [← int_sum_map_natCast_p3] at hI
    have hDcast : ((P : Int) + (Q0 : Int)) ^ n = (((P + Q0) ^ n : Nat) : Int) := by exact_mod_cast rfl
    rw [hDcast] at hI; exact_mod_cast hI
  rw [← hsum]
  have hmem : k ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
  rcases List.append_of_mem hmem with ⟨l1, l2, hl⟩
  rw [hl, List.map_append, nat_sum_append_p3, List.map_cons, List.sum_cons]
  unfold binomW_p3; omega

private theorem list_sum_le_length_mul_p3 (l : List Nat) (M : Nat) (h : ∀ x ∈ l, x ≤ M) :
    l.sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a r ih => simp only [List.sum_cons, List.length_cons, Nat.succ_mul]; have := h a (by simp); have := ih (fun x hx => h x (by simp [hx])); omega

private theorem natProd_binomW_eq_p3 (M P Q0 : Nat) :
    ∀ (ts : List Nat), (∀ s ∈ ts, s ≤ M) →
      natProd_p3 (ts.map (binomW_p3 M P Q0)) =
        natProd_p3 (ts.map (binCoeff M)) * P ^ ts.sum * Q0 ^ (ts.length * M - ts.sum) := by
  intro ts; induction ts with
  | nil => intro _; simp [natProd_p3]
  | cons s rest ih =>
    intro hall
    have hsM : s ≤ M := hall s (by simp)
    have hrest := ih (fun x hx => hall x (by simp [hx]))
    have hrest_sum_le : rest.sum ≤ rest.length * M := list_sum_le_length_mul_p3 rest M (fun x hx => hall x (by simp [hx]))
    simp only [List.map_cons, natProd_p3, List.sum_cons, List.length_cons, Nat.succ_mul]; rw [hrest]; unfold binomW_p3
    have hsub : rest.length * M + M - (s + rest.sum) = (M - s) + (rest.length * M - rest.sum) := by omega
    rw [hsub, Nat.pow_add P s rest.sum, Nat.pow_add Q0 (M - s) (rest.length * M - rest.sum)]; ac_rfl

private def dpRev_p3 (K M r_main B a0 : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
    let posStep := (List.range (M + 1)).filter (fun s => decide (r_main ≤ K * s ∧ K * s ≤ r_main + K * B))
    let negStep := (List.range (M + 1)).filter (fun s => decide (K * s ≤ r_main ∧ r_main ≤ K * s + K * B))
    (dpRev_p3 K M r_main B a0 n).flatMap (fun xs =>
      let S := 2 * a0 + xs.sum
      let steps := if (n + 2) * r_main ≤ K * S then negStep else posStep
      steps.map (fun s => s :: xs))

private theorem dpRev_nodup_p3 (K M r_main B a0 : Nat) : ∀ n, (dpRev_p3 K M r_main B a0 n).Nodup := by
  intro n; induction n with
  | zero => simp [dpRev_p3]
  | succ n ih =>
    simp only [dpRev_p3]
    apply nodup_flatMap_p3 _ _ ih
    · intro xs _
      have hst_nd : (if (n + 2) * r_main ≤ K * (2 * a0 + xs.sum) then
          (List.range (M + 1)).filter (fun s => decide (K * s ≤ r_main ∧ r_main ≤ K * s + K * B))
        else
          (List.range (M + 1)).filter (fun s => decide (r_main ≤ K * s ∧ K * s ≤ r_main + K * B))).Nodup := by
        split <;> exact (List.nodup_range (M + 1)).filter _
      exact nodup_map_inj_p3 (fun s => s :: xs) _ hst_nd (fun _ _ _ _ h => (List.cons.inj h).1)
    · intro xs _ ys _ hne z hx hy
      rcases List.mem_map.mp hx with ⟨s1, _, rfl⟩; rcases List.mem_map.mp hy with ⟨s2, _, heq⟩
      exact hne (List.cons.inj heq).2.symm

private theorem dpRev_invariants_p3 (K M r_main B a0 : Nat)
    (hinit : K * (2 * a0) ≤ 2 * r_main + K * B ∧ 2 * r_main ≤ K * (2 * a0) + K * B) :
    ∀ n, ∀ xs ∈ dpRev_p3 K M r_main B a0 n,
      xs.length = n ∧ (∀ s ∈ xs, s ≤ M) ∧
      (∀ k ≤ n,
        K * (2 * a0 + (xs.reverse.take k).sum) ≤ (k + 2) * r_main + K * B ∧
        (k + 2) * r_main ≤ K * (2 * a0 + (xs.reverse.take k).sum) + K * B) := by
  intro n; induction n with
  | zero =>
    intro xs hxs; simp only [dpRev_p3, List.mem_singleton] at hxs; subst hxs
    refine ⟨rfl, (fun _ h => by cases h), fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    simpa using hinit
  | succ n ih =>
    intro ys hys; simp only [dpRev_p3, List.mem_flatMap, List.mem_map] at hys
    rcases hys with ⟨xs, hxs, s, hs, rfl⟩
    obtain ⟨hxlen, hxM, hxdr⟩ := ih xs hxs
    have hcur := hxdr n (Nat.le_refl n)
    have hrev_n : xs.reverse.take n = xs.reverse := List.take_of_length_le (by simp [hxlen])
    rw [hrev_n, nat_sum_reverse_p3] at hcur
    have hsM_and_step : s ≤ M ∧
        K * (2 * a0 + (s + xs.sum)) ≤ (n + 3) * r_main + K * B ∧
        (n + 3) * r_main ≤ K * (2 * a0 + (s + xs.sum)) + K * B := by
      have hmul_sum : K * (2 * a0 + (s + xs.sum)) = K * (2 * a0 + xs.sum) + K * s := by
        rw [show 2 * a0 + (s + xs.sum) = (2 * a0 + xs.sum) + s by omega, Nat.mul_add]
      have hmul_n3 : (n + 3) * r_main = (n + 2) * r_main + r_main := by
        rw [show n + 3 = (n + 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
      by_cases hge : (n + 2) * r_main ≤ K * (2 * a0 + xs.sum)
      · simp only [hge, ↓reduceIte, List.mem_filter, List.mem_range, decide_eq_true_eq] at hs; exact ⟨by omega, by omega, by omega⟩
      · simp only [hge, ↓reduceIte, List.mem_filter, List.mem_range, decide_eq_true_eq] at hs; exact ⟨by omega, by omega, by omega⟩
    refine ⟨by simp [hxlen], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxin
      · exact hsM_and_step.1
      · exact hxM x hxin
    · intro k hk
      by_cases hkn : k ≤ n
      · rw [List.reverse_cons, take_append_of_le_p3 xs.reverse [s] (by simp [hxlen]; exact hkn)]; exact hxdr k hkn
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        have htk : (s :: xs).reverse.take (n + 1) = (s :: xs).reverse := List.take_of_length_le (by simp [hxlen])
        rw [htk, nat_sum_reverse_p3, List.sum_cons]; exact ⟨hsM_and_step.2.1, hsM_and_step.2.2⟩

private theorem dpRev_mass_lb_p3 (K M r_main Q0 a0 : Nat)
    (hK : 1 ≤ K) (hM : 900 ≤ M) (hDKM : r_main + Q0 = K * M)
    (hP_lo : r_main + Q0 ≤ 4 * r_main) (hP_hi : 4 * r_main ≤ 3 * (r_main + Q0)) :
    let D := r_main + Q0; let B := 2 * (natSqrt M + 1)
    ∀ n, (D ^ M) ^ n ≤ 24 ^ n * ((dpRev_p3 K M r_main B a0 n).map (fun xs => natProd_p3 (xs.map (binomW_p3 M r_main Q0)))).sum := by
  intro D B n
  have hD_pos : 1 ≤ D := by have := Nat.mul_pos hK (by omega : 0 < M); dsimp [D]; omega
  have htw := binomW_two_sided_mass_p3 M r_main Q0 hM hD_pos hP_lo hP_hi
  have hpos_eq : (List.range (M + 1)).filter (fun s => decide (r_main ≤ K * s ∧ K * s ≤ r_main + K * B)) =
      (List.range (M + 1)).filter (fun s => decide (M * r_main ≤ D * s ∧ D * s ≤ M * r_main + D * B)) := by
    apply List.filter_congr; intro s _; simp only [decide_eq_decide]
    have e1 : D * s = M * (K * s) := by dsimp [D]; rw [hDKM]; ac_rfl
    have e2 : D * B = M * (K * B) := by dsimp [D]; rw [hDKM]; ac_rfl
    rw [e1, e2, ← Nat.mul_add M r_main (K * B)]
    exact ⟨fun ⟨h1, h2⟩ => ⟨Nat.mul_le_mul_left M h1, Nat.mul_le_mul_left M h2⟩,
           fun ⟨h1, h2⟩ => ⟨Nat.le_of_mul_le_mul_left h1 (by omega), Nat.le_of_mul_le_mul_left h2 (by omega)⟩⟩
  have hneg_eq : (List.range (M + 1)).filter (fun s => decide (K * s ≤ r_main ∧ r_main ≤ K * s + K * B)) =
      (List.range (M + 1)).filter (fun s => decide (D * s ≤ M * r_main ∧ M * r_main ≤ D * s + D * B)) := by
    apply List.filter_congr; intro s _; simp only [decide_eq_decide]
    have e1 : D * s = M * (K * s) := by dsimp [D]; rw [hDKM]; ac_rfl
    have e2 : D * B = M * (K * B) := by dsimp [D]; rw [hDKM]; ac_rfl
    rw [e1, e2, ← Nat.mul_add M (K * s) (K * B)]
    exact ⟨fun ⟨h1, h2⟩ => ⟨Nat.mul_le_mul_left M h1, Nat.mul_le_mul_left M h2⟩,
           fun ⟨h1, h2⟩ => ⟨Nat.le_of_mul_le_mul_left h1 (by omega), Nat.le_of_mul_le_mul_left h2 (by omega)⟩⟩
  let wProd : List Nat → Nat := fun xs => natProd_p3 (xs.map (binomW_p3 M r_main Q0))
  induction n with
  | zero => simp [dpRev_p3, wProd, natProd_p3]
  | succ n ih =>
    have hstep_sum : ((dpRev_p3 K M r_main B a0 (n + 1)).map wProd).sum =
        ((dpRev_p3 K M r_main B a0 n).map (fun xs =>
          let steps := if (n + 2) * r_main ≤ K * (2 * a0 + xs.sum) then
            (List.range (M + 1)).filter (fun s => decide (K * s ≤ r_main ∧ r_main ≤ K * s + K * B))
          else
            (List.range (M + 1)).filter (fun s => decide (r_main ≤ K * s ∧ K * s ≤ r_main + K * B))
          (steps.map (binomW_p3 M r_main Q0)).sum * wProd xs)).sum := by
      simp only [dpRev_p3]; rw [sum_flatMap_nat_p3]
      congr 1; apply List.map_congr_left; intro xs _; rw [List.map_map]
      have hfm : ∀ (st : List Nat), (st.map (wProd ∘ (fun s => s :: xs))).sum = (st.map (binomW_p3 M r_main Q0)).sum * wProd xs := by
        intro st
        have h1 : st.map (wProd ∘ (fun s => s :: xs)) = st.map (fun s => wProd xs * binomW_p3 M r_main Q0 s) :=
          List.map_congr_left (fun s _ => by simp only [Function.comp_def, wProd, List.map_cons, natProd_p3]; ac_rfl)
        rw [h1, list_sum_map_mul_left_nat_p3, Nat.mul_comm]
      exact hfm _
    have hstep_lb : D ^ M * ((dpRev_p3 K M r_main B a0 n).map wProd).sum ≤ 24 * ((dpRev_p3 K M r_main B a0 (n + 1)).map wProd).sum := by
      rw [hstep_sum, ← list_sum_map_mul_left_nat_p3, ← list_sum_map_mul_left_nat_p3]
      apply list_sum_map_le_nat_p3; intro xs _; dsimp only
      have h24 : D ^ M ≤ 24 * ((if (n + 2) * r_main ≤ K * (2 * a0 + xs.sum) then
            (List.range (M + 1)).filter (fun s => decide (K * s ≤ r_main ∧ r_main ≤ K * s + K * B))
          else
            (List.range (M + 1)).filter (fun s => decide (r_main ≤ K * s ∧ K * s ≤ r_main + K * B))).map (binomW_p3 M r_main Q0)).sum := by
        split
        · rw [hneg_eq]
          exact htw.2
        · rw [hpos_eq]
          exact htw.1
      have hmul := Nat.mul_le_mul_right (wProd xs) h24; rwa [Nat.mul_assoc] at hmul
    calc (D ^ M) ^ (n + 1) = D ^ M * (D ^ M) ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ D ^ M * (24 ^ n * ((dpRev_p3 K M r_main B a0 n).map wProd).sum) := Nat.mul_le_mul_left _ ih
      _ = 24 ^ n * (D ^ M * ((dpRev_p3 K M r_main B a0 n).map wProd).sum) := by ac_rfl
      _ ≤ 24 ^ n * (24 * ((dpRev_p3 K M r_main B a0 (n + 1)).map wProd).sum) := Nat.mul_le_mul_left _ hstep_lb
      _ = 24 ^ (n + 1) * ((dpRev_p3 K M r_main B a0 (n + 1)).map wProd).sum := by rw [Nat.pow_succ]; ac_rfl

private theorem ones_take_block_split_p3 (W : List Bool) (M j t' : Nat)
    (hj : j * M + t' ≤ W.length) (ht' : t' ≤ M) :
    ones (W.take (j * M + t')) = ones (W.take (j * M)) + ones (((W.drop (j * M)).take M).take t') := by
  have hlen : (W.take (j * M)).length = j * M := by simp; omega
  have hsp : W.take (j * M + t') = W.take (j * M) ++ (W.drop (j * M)).take t' := by
    conv => lhs; rw [(List.take_append_drop (j * M) W).symm]
    rw [take_append_of_ge_p3 _ _ (by omega : (W.take (j * M)).length ≤ j * M + t'), hlen, Nat.add_sub_cancel_left]
  rw [hsp, ones_append, List.take_take, Nat.min_eq_left ht']

private theorem ones_take_succ_block_p3 (W : List Bool) (M j : Nat) (hj : (j + 1) * M ≤ W.length) :
    ones (W.take ((j + 1) * M)) = ones (W.take (j * M)) + ones ((W.drop (j * M)).take M) := by
  have h1 := ones_take_block_split_p3 W M j M (by rw [Nat.succ_mul] at hj; exact hj) (Nat.le_refl M)
  rw [Nat.succ_mul]
  have htk : ((W.drop (j * M)).take M).take M = (W.drop (j * M)).take M := by rw [List.take_take, Nat.min_self]
  rwa [htk] at h1

private theorem list_sum_take_succ_p3 (l : List Nat) (k : Nat) (hk : k < l.length) :
    (l.take (k + 1)).sum = (l.take k).sum + l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a r ih =>
    cases k with
    | zero => simp
    | succ k' => simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ, ih k' (by simpa using hk)]; omega

private theorem deficitMinus_le_two_mul_unrot_p3 (W : List Bool) (Δ : Nat) (hN : 1 ≤ W.length)
    (hunrot : ∀ t ≤ W.length, W.length * ones (W.take t) ≤ t * ones W + W.length * Δ ∧
      t * ones W ≤ W.length * ones (W.take t) + W.length * Δ) :
    deficitMinus W ≤ 2 * Δ := by
  apply deficitMinus_le_of_spec W hN (2 * Δ); intro s hs i hi; let N := W.length; let r := ones W
  have hrot_eq : rotL s W = W.drop s ++ W.take s := by
    rw [rotL_eq_drop_append_take s W hN, Nat.mod_eq_of_lt hs]
  by_cases hsi : s + i ≤ N
  · have htake : (rotL s W).take i = (W.drop s).take i := by rw [hrot_eq, take_append_of_le_p3]; simp [N]; omega
    have hones_si : ones (W.take (s + i)) = ones (W.take s) + ones ((W.drop s).take i) := by
      have hlen : (W.take s).length = s := by simp [N]; omega
      have hsp : W.take (s + i) = W.take s ++ (W.drop s).take i := by
        conv => lhs; rw [(List.take_append_drop s W).symm]
        rw [take_append_of_ge_p3 _ _ (by omega : (W.take s).length ≤ s + i), hlen, show s + i - s = i by omega]
      rw [hsp, ones_append]
    have h1 := (hunrot (s + i) hsi).2; have h2 := (hunrot s (by omega)).1; rw [htake]
    have hmul_eq : (s + i) * r = s * r + i * r := Nat.add_mul s i r
    have hmul_o : N * ones (W.take (s + i)) = N * ones (W.take s) + N * ones ((W.drop s).take i) := by rw [hones_si, Nat.mul_add]
    have hmul_d : N * (ones ((W.drop s).take i) + 2 * Δ) = N * ones ((W.drop s).take i) + 2 * (N * Δ) := by rw [Nat.mul_add]; ac_rfl
    change i * r ≤ N * (ones ((W.drop s).take i) + 2 * Δ); rw [hmul_d]; dsimp only [N, r] at h1 h2 hmul_eq hmul_o ⊢; omega
  · have hlen_drop : (W.drop s).length = N - s := by simp [N]
    have htake : (rotL s W).take i = W.drop s ++ W.take (s + i - N) := by
      rw [hrot_eq, take_append_of_ge_p3 _ _ (by rw [hlen_drop]; dsimp only [N] at hs hi hsi ⊢; omega),
        hlen_drop, List.take_take, Nat.min_eq_left (by dsimp only [N] at hs hi hsi ⊢; omega),
        show i - (N - s) = s + i - N by dsimp only [N] at hs hi hsi ⊢; omega]
    have h1 := (hunrot (s + i - N) (by omega)).2; have h2 := (hunrot s (by omega)).1
    have hmul_i : s * r + i * r = N * r + (s + i - N) * r := by rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
    have hmul_s : N * ones (W.take s) + N * ones (W.drop s) = N * r := by rw [← Nat.mul_add, ones_take_add_drop_p3]
    have hmul_rot : N * (ones ((rotL s W).take i) + 2 * Δ) = N * ones (W.drop s) + N * ones (W.take (s + i - N)) + 2 * (N * Δ) := by
      rw [htake, ones_append, Nat.mul_add, Nat.mul_add]; ac_rfl
    change i * r ≤ N * (ones ((rotL s W).take i) + 2 * Δ); rw [hmul_rot]; dsimp only [N, r] at h1 h2 hmul_i hmul_s ⊢; omega

private theorem int_mul_bounds_p3 {c x b : Int} (hc : 0 ≤ c) (hx : -b ≤ x ∧ x ≤ b) :
    -(c * b) ≤ c * x ∧ c * x ≤ c * b := by
  have h1 := Int.mul_le_mul_of_nonneg_left hx.1 hc; rw [Int.mul_neg] at h1; exact ⟨h1, Int.mul_le_mul_of_nonneg_left hx.2 hc⟩

/-- **Generalized Sharp Full-Critical-Entropy Family `InFamilyCSharpGen c N r W`**:
    Parameterized by the prefix-match multiplier `c ≥ 1` (`L = c * K` where `K = natCbrt N`,
    `M = N / K`, `B = 2 * (natSqrt M + 1)`):
    - `c = 14` for `(2, 3)`, `c = 20` for `(2, 5)`, `c = 24` for `(2, 7)`, `c = 13` for `(3, 5)`. -/
def InFamilyCSharpGen (c N r : Nat) (W : List Bool) : Prop :=
  let K := natCbrt N
  let M := N / K
  let L := c * K
  let B := 2 * (natSqrt M + 1)
  let r_main := r - ones (W.drop (K * M))
  W.length = N ∧ ones W = r ∧ IsPrimitiveWord W ∧
  (∀ j < K,
    let u := (W.drop (j * M)).take M
    IsCorridorWord M (ones u) u) ∧
  (∀ j ≤ K,
    K * ones (W.take (j * M)) ≤ j * r_main + K * (B + 2) ∧
    j * r_main ≤ K * ones (W.take (j * M)) + K * (B + 2)) ∧
  W.take L = (W.drop M).take L

/-- Computable `Bool` mirror of `InFamilyCSharpGen`. -/
def inFamilyCSharpGenBool (c N r : Nat) (W : List Bool) : Bool :=
  let K := natCbrt N
  let M := N / K
  let L := c * K
  let B := 2 * (natSqrt M + 1)
  let r_main := r - ones (W.drop (K * M))
  decide (W.length = N) && decide (ones W = r) && isPrimitiveWordBool W &&
  (List.range K).all (fun j =>
    let u := (W.drop (j * M)).take M
    isCorridorWordBool M (ones u) u) &&
  (List.range (K + 1)).all (fun j =>
    decide (K * ones (W.take (j * M)) ≤ j * r_main + K * (B + 2) ∧
            j * r_main ≤ K * ones (W.take (j * M)) + K * (B + 2))) &&
  decide (W.take L = (W.drop M).take L)

theorem inFamilyCSharpGenBool_iff (c N r : Nat) (W : List Bool) :
    inFamilyCSharpGenBool c N r W = true ↔ InFamilyCSharpGen c N r W := by
  simp only [inFamilyCSharpGenBool, InFamilyCSharpGen, Bool.and_eq_true, decide_eq_true_eq,
    isPrimitiveWordBool_iff, List.all_eq_true, List.mem_range, isCorridorWordBool_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩; exact ⟨h1, h2, h3, h4, fun j hj => h5 j (by omega), h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun j hj => h5 j (by omega)⟩, h6⟩

/-- **Universal Deficit Bound (`familyCSharpGen_deficitMinus_le`)**:
    Every `W ∈ InFamilyCSharpGen c N r` (`natCbrt N ≥ 4`) satisfies `deficitMinus W ≤ 8 * natCbrt N + 16`. -/
theorem familyCSharpGen_deficitMinus_le (c N r : Nat) (W : List Bool)
    (hK : 4 ≤ natCbrt N) (hFC : InFamilyCSharpGen c N r W) :
    deficitMinus W ≤ 8 * natCbrt N + 16 := by
  let K := natCbrt N; let M := N / K; let R := N % K; let B := 2 * (natSqrt M + 1)
  obtain ⟨hWlen, hWones, _, hblks, hcum, _⟩ := hFC
  have hN_eq : K * M + R = N := Nat.div_add_mod N K
  have hR_lt : R < K := Nat.mod_lt N (by omega)
  have hK3_le : K ^ 3 ≤ N := (natCbrt_spec N).1
  have hM_ge : K * K ≤ M :=
    (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (by
      rw [Nat.mul_comm]
      have : K ^ 3 = K * (K * K) := by rw [Nat.pow_succ, Nat.pow_two]; ac_rfl
      omega)
  have hM_pos : 0 < M := by have := Nat.mul_pos (by omega : 0 < K) (by omega : 0 < K); omega
  have hKM_pos : 0 < K * M := Nat.mul_pos (by omega) hM_pos
  have hN_pos : 1 ≤ W.length := by rw [hWlen]; omega
  let r_tail := ones (W.drop (K * M)); let r_main := r - r_tail
  have hr_split : r_main + r_tail = r := by have := ones_take_add_drop_p3 W (K * M); dsimp [r_main, r_tail]; omega
  have hr_tail_le : r_tail ≤ R := by have h1 := ones_le_length (W.drop (K * M)); simp [hWlen] at h1; dsimp [r_tail]; omega
  have hr_le_N : r ≤ N := by rw [← hWones, ← hWlen]; exact ones_le_length W
  have hsqrt_le : natSqrt M ≤ K + 1 := natSqrt_div_cbrt_le_p3 N (by omega)
  have hB_le : B ≤ 2 * K + 4 := by dsimp [B]; omega
  have hNr_diff : ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) ≤ (R : Int) * (N : Int) ∧
      -((R : Int) * (N : Int)) ≤ ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) := by
    have hid : (N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int) = (R : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r_tail : Int) := by
      have hNI : (N : Int) = ((K * M : Nat) : Int) + (R : Int) := by exact_mod_cast hN_eq.symm
      have hrI : (r : Int) = (r_main : Int) + (r_tail : Int) := by exact_mod_cast hr_split.symm
      rw [hNI, hrI, Int.add_mul, Int.mul_add]; omega
    have h1 := Int.mul_le_mul_of_nonneg_left (by omega : (r_main : Int) ≤ (N : Int)) (Int.ofNat_nonneg R)
    have h2 := Int.mul_le_mul (by omega : ((K * M : Nat) : Int) ≤ (N : Int)) (by omega : (r_tail : Int) ≤ (R : Int)) (Int.ofNat_nonneg r_tail) (Int.ofNat_nonneg N)
    have h3 := Int.mul_nonneg (Int.ofNat_nonneg R) (Int.ofNat_nonneg r_main)
    have h4 := Int.mul_nonneg (Int.ofNat_nonneg (K * M)) (Int.ofNat_nonneg r_tail)
    rw [Int.mul_comm (N : Int) (R : Int)] at h2; rw [hid]; omega
  rw [show 8 * K + 16 = 2 * (4 * K + 8) by omega]
  apply deficitMinus_le_two_mul_unrot_p3 W (4 * K + 8) hN_pos
  intro t ht; rw [hWlen] at ht ⊢; rw [hWones]
  by_cases htKM : t < K * M
  · let j := t / M; let t' := t % M
    have hjK : j < K := (Nat.div_lt_iff_lt_mul hM_pos).mpr (Nat.mul_comm K M ▸ htKM)
    have ht'_lt : t' < M := Nat.mod_lt t hM_pos
    have ht_eq : j * M + t' = t := by have := Nat.div_add_mod t M; rw [Nat.mul_comm] at this; exact this
    have hones_t := ones_take_block_split_p3 W M j t' (by omega) (by omega); rw [ht_eq] at hones_t
    have hj1M : (j + 1) * M ≤ W.length := by have := Nat.mul_le_mul_right M (by omega : j + 1 ≤ K); omega
    have hones_succ := ones_take_succ_block_p3 W M j hj1M
    let Sj := ones (W.take (j * M)); let Sj1 := ones (W.take ((j + 1) * M))
    let sj := ones ((W.drop (j * M)).take M); let x := ones (((W.drop (j * M)).take M).take t')
    have hSj1_eq : Sj1 = Sj + sj := hones_succ
    have hcorr_j : M * x ≤ sj * t' + (natSqrt M + 2) * M ∧ sj * t' ≤ M * x + (natSqrt M + 2) * M := (hblks j hjK).2.2 t' (Nat.le_of_lt ht'_lt)
    have hcum_j := hcum j (Nat.le_of_lt hjK); have hcum_j1 := hcum (j + 1) (by omega)
    have hD1 : -(((K * M : Nat) : Int) * (N : Int) * ((K + 3 : Nat) : Int)) ≤
        (K : Int) * (N : Int) * ((M : Int) * (x : Int) - (sj : Int) * (t' : Int)) ∧
        (K : Int) * (N : Int) * ((M : Int) * (x : Int) - (sj : Int) * (t' : Int)) ≤
        ((K * M : Nat) : Int) * (N : Int) * ((K + 3 : Nat) : Int) := by
      have hle := Nat.mul_le_mul_right M (by omega : natSqrt M + 2 ≤ K + 3)
      have hb := int_mul_bounds_p3 (Int.mul_nonneg (Int.ofNat_nonneg K) (Int.ofNat_nonneg N))
        (x := (M : Int) * (x : Int) - (sj : Int) * (t' : Int)) (b := ((K + 3 : Nat) : Int) * (M : Int)) ⟨by omega, by omega⟩
      rwa [show (K : Int) * (N : Int) * (((K + 3 : Nat) : Int) * (M : Int)) = ((K * M : Nat) : Int) * (N : Int) * ((K + 3 : Nat) : Int) by push_cast; ac_rfl] at hb
    have hD23 : -(((K * M : Nat) : Int) * (N : Int) * ((B + 2 : Nat) : Int)) ≤
        (N : Int) * ((M - t' : Nat) : Int) * ((K : Int) * (Sj : Int) - (j : Int) * (r_main : Int)) +
        (N : Int) * (t' : Int) * ((K : Int) * (Sj1 : Int) - ((j + 1 : Nat) : Int) * (r_main : Int)) ∧
        (N : Int) * ((M - t' : Nat) : Int) * ((K : Int) * (Sj : Int) - (j : Int) * (r_main : Int)) +
        (N : Int) * (t' : Int) * ((K : Int) * (Sj1 : Int) - ((j + 1 : Nat) : Int) * (r_main : Int)) ≤
        ((K * M : Nat) : Int) * (N : Int) * ((B + 2 : Nat) : Int) := by
      have hcj1 : (K : Int) * (Sj : Int) ≤ (j : Int) * (r_main : Int) + (K : Int) * ((B + 2 : Nat) : Int) := by dsimp only [Sj]; exact_mod_cast hcum_j.1
      have hcj2 : (j : Int) * (r_main : Int) ≤ (K : Int) * (Sj : Int) + (K : Int) * ((B + 2 : Nat) : Int) := by dsimp only [Sj]; exact_mod_cast hcum_j.2
      have hcj1_1 : (K : Int) * (Sj1 : Int) ≤ ((j + 1 : Nat) : Int) * (r_main : Int) + (K : Int) * ((B + 2 : Nat) : Int) := by dsimp only [Sj1]; exact_mod_cast hcum_j1.1
      have hcj1_2 : ((j + 1 : Nat) : Int) * (r_main : Int) ≤ (K : Int) * (Sj1 : Int) + (K : Int) * ((B + 2 : Nat) : Int) := by dsimp only [Sj1]; exact_mod_cast hcum_j1.2
      have hba := int_mul_bounds_p3 (Int.mul_nonneg (Int.ofNat_nonneg N) (Int.ofNat_nonneg (M - t')))
        (x := (K : Int) * (Sj : Int) - (j : Int) * (r_main : Int)) (b := (K : Int) * ((B + 2 : Nat) : Int)) ⟨by omega, by omega⟩
      have hbb := int_mul_bounds_p3 (Int.mul_nonneg (Int.ofNat_nonneg N) (Int.ofNat_nonneg t'))
        (x := (K : Int) * (Sj1 : Int) - ((j + 1 : Nat) : Int) * (r_main : Int)) (b := (K : Int) * ((B + 2 : Nat) : Int)) ⟨by omega, by omega⟩
      have hsum_b : (N : Int) * ((M - t' : Nat) : Int) * ((K : Int) * ((B + 2 : Nat) : Int)) +
          (N : Int) * (t' : Int) * ((K : Int) * ((B + 2 : Nat) : Int)) = ((K * M : Nat) : Int) * (N : Int) * ((B + 2 : Nat) : Int) := by
        rw [← Int.add_mul, ← Int.mul_add]
        have hMsplit : ((M - t' : Nat) : Int) + (t' : Int) = (M : Int) := by omega
        rw [hMsplit]; push_cast; ac_rfl
      omega
    have hD4 : -(((K * M : Nat) : Int) * (N : Int) * (R : Int)) ≤
        (t : Int) * ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) ∧
        (t : Int) * ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) ≤
        ((K * M : Nat) : Int) * (N : Int) * (R : Int) := by
      have hb := int_mul_bounds_p3 (Int.ofNat_nonneg t) ⟨hNr_diff.2, hNr_diff.1⟩
      have hle := Int.mul_le_mul_of_nonneg_right (by omega : (t : Int) ≤ ((K * M : Nat) : Int))
        (Int.mul_nonneg (Int.ofNat_nonneg R) (Int.ofNat_nonneg N))
      have hre : ((K * M : Nat) : Int) * ((R : Int) * (N : Int)) = ((K * M : Nat) : Int) * (N : Int) * (R : Int) := by ac_rfl
      omega
    have hsum_id : ((K * M : Nat) : Int) * ((N : Int) * (ones (W.take t) : Int) - (t : Int) * (r : Int)) =
        (K : Int) * (N : Int) * ((M : Int) * (x : Int) - (sj : Int) * (t' : Int)) +
        ((N : Int) * ((M - t' : Nat) : Int) * ((K : Int) * (Sj : Int) - (j : Int) * (r_main : Int)) +
         (N : Int) * (t' : Int) * ((K : Int) * (Sj1 : Int) - ((j + 1 : Nat) : Int) * (r_main : Int))) +
        (t : Int) * ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) := by
      have hoI : (ones (W.take t) : Int) = (Sj : Int) + (x : Int) := by exact_mod_cast hones_t
      have hSj1I : (Sj1 : Int) = (Sj : Int) + (sj : Int) := by exact_mod_cast hSj1_eq
      have hMtI : ((M - t' : Nat) : Int) = (M : Int) - (t' : Int) := by omega
      have hj1I : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      have htI : (t : Int) = (j : Int) * (M : Int) + (t' : Int) := by exact_mod_cast ht_eq.symm
      have hL : ((K * M : Nat) : Int) * ((N : Int) * (ones (W.take t) : Int) - (t : Int) * (r : Int)) =
          (K : Int) * (N : Int) * ((M : Int) * (x : Int)) + (N : Int) * (M : Int) * ((K : Int) * (Sj : Int)) -
          (t : Int) * (((K * M : Nat) : Int) * (r : Int)) := by
        rw [hoI, Int.mul_sub, Int.mul_add, Int.mul_add]; push_cast
        have a1 : (K : Int) * (M : Int) * ((N : Int) * (Sj : Int)) = (N : Int) * (M : Int) * ((K : Int) * (Sj : Int)) := by ac_rfl
        have a2 : (K : Int) * (M : Int) * ((N : Int) * (x : Int)) = (K : Int) * (N : Int) * ((M : Int) * (x : Int)) := by ac_rfl
        have a3 : (K : Int) * (M : Int) * ((t : Int) * (r : Int)) = (t : Int) * ((K : Int) * (M : Int) * (r : Int)) := by ac_rfl
        rw [a1, a2, a3]; omega
      have hR1 : (K : Int) * (N : Int) * ((M : Int) * (x : Int) - (sj : Int) * (t' : Int)) =
          (K : Int) * (N : Int) * ((M : Int) * (x : Int)) - (N : Int) * (t' : Int) * ((K : Int) * (sj : Int)) := by
        rw [Int.mul_sub]; congr 1; ac_rfl
      have hR2 : (N : Int) * ((M - t' : Nat) : Int) * ((K : Int) * (Sj : Int) - (j : Int) * (r_main : Int)) =
          (N : Int) * (M : Int) * ((K : Int) * (Sj : Int)) - (N : Int) * (M : Int) * ((j : Int) * (r_main : Int)) -
          (N : Int) * (t' : Int) * ((K : Int) * (Sj : Int)) + (N : Int) * (t' : Int) * ((j : Int) * (r_main : Int)) := by
        rw [hMtI, Int.mul_sub (N : Int) (M : Int) (t' : Int), Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have hR3 : (N : Int) * (t' : Int) * ((K : Int) * (Sj1 : Int) - ((j + 1 : Nat) : Int) * (r_main : Int)) =
          (N : Int) * (t' : Int) * ((K : Int) * (Sj : Int)) + (N : Int) * (t' : Int) * ((K : Int) * (sj : Int)) -
          (N : Int) * (t' : Int) * ((j : Int) * (r_main : Int)) - (N : Int) * (t' : Int) * (r_main : Int) := by
        have e1 : (K : Int) * (Sj1 : Int) = (K : Int) * (Sj : Int) + (K : Int) * (sj : Int) := by rw [hSj1I, Int.mul_add]
        have e2 : ((j + 1 : Nat) : Int) * (r_main : Int) = (j : Int) * (r_main : Int) + (r_main : Int) := by rw [hj1I, Int.add_mul, Int.one_mul]
        rw [e1, e2, Int.mul_sub, Int.mul_add, Int.mul_add]; omega
      have hR4 : (t : Int) * ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) =
          (N : Int) * (M : Int) * ((j : Int) * (r_main : Int)) + (N : Int) * (t' : Int) * (r_main : Int) -
          (t : Int) * (((K * M : Nat) : Int) * (r : Int)) := by
        rw [Int.mul_sub]; congr 1; rw [htI, Int.add_mul]
        have a1 : (j : Int) * (M : Int) * ((N : Int) * (r_main : Int)) = (N : Int) * (M : Int) * ((j : Int) * (r_main : Int)) := by ac_rfl
        have a2 : (t' : Int) * ((N : Int) * (r_main : Int)) = (N : Int) * (t' : Int) * (r_main : Int) := by ac_rfl
        rw [a1, a2]
      rw [hL, hR1, hR2, hR3, hR4]; omega
    have hcoeff_sum : ((K * M : Nat) : Int) * (N : Int) * ((K + 3 : Nat) : Int) +
        ((K * M : Nat) : Int) * (N : Int) * ((B + 2 : Nat) : Int) +
        ((K * M : Nat) : Int) * (N : Int) * (R : Int) ≤
        ((K * M : Nat) : Int) * ((N : Int) * ((4 * K + 8 : Nat) : Int)) := by
      have h2 := Int.mul_le_mul_of_nonneg_left
        (by omega : ((K + 3 : Nat) : Int) + ((B + 2 : Nat) : Int) + (R : Int) ≤ ((4 * K + 8 : Nat) : Int))
        (Int.mul_nonneg (Int.ofNat_nonneg (K * M)) (Int.ofNat_nonneg N))
      rw [Int.mul_add, Int.mul_add] at h2
      have hre : ((K * M : Nat) : Int) * (N : Int) * ((4 * K + 8 : Nat) : Int) = ((K * M : Nat) : Int) * ((N : Int) * ((4 * K + 8 : Nat) : Int)) := by ac_rfl
      omega
    have hKM_Ipos : (0 : Int) < ((K * M : Nat) : Int) := by omega
    have hhi' := Int.le_of_mul_le_mul_left
      (by omega : ((K * M : Nat) : Int) * ((N : Int) * (ones (W.take t) : Int) - (t : Int) * (r : Int)) ≤
        ((K * M : Nat) : Int) * ((N : Int) * ((4 * K + 8 : Nat) : Int))) hKM_Ipos
    have hlo' := Int.le_of_mul_le_mul_left
      (by rw [Int.mul_neg]; omega : ((K * M : Nat) : Int) * (-((N : Int) * ((4 * K + 8 : Nat) : Int))) ≤
        ((K * M : Nat) : Int) * ((N : Int) * (ones (W.take t) : Int) - (t : Int) * (r : Int))) hKM_Ipos
    constructor <;> omega
  · let t'' := t - K * M
    have ht''_le : t'' ≤ R := by dsimp [t'']; omega
    have ht_eq : t = K * M + t'' := by dsimp [t'']; omega
    have hones_t : ones (W.take t) = r_main + ones ((W.drop (K * M)).take t'') := by
      have hlen : (W.take (K * M)).length = K * M := by simp [hWlen]; omega
      have hsp : W.take t = W.take (K * M) ++ (W.drop (K * M)).take t'' := by
        conv => lhs; rw [(List.take_append_drop (K * M) W).symm]
        rw [take_append_of_ge_p3 _ _ (by omega : (W.take (K * M)).length ≤ t), hlen]
      have hmain : ones (W.take (K * M)) = r_main := by have := ones_take_add_drop_p3 W (K * M); dsimp [r_main, r_tail]; omega
      rw [hsp, ones_append, hmain]
    let x := ones ((W.drop (K * M)).take t'')
    have hx_le : x ≤ R := by have := ones_le_length ((W.drop (K * M)).take t''); simp at this; omega
    have hsplit_I : (N : Int) * (ones (W.take t) : Int) - (t : Int) * (r : Int) =
        ((N : Int) * (r_main : Int) - ((K * M : Nat) : Int) * (r : Int)) + ((N : Int) * (x : Int) - (t'' : Int) * (r : Int)) := by
      have hoI : (ones (W.take t) : Int) = (r_main : Int) + (x : Int) := by exact_mod_cast hones_t
      have htI : (t : Int) = ((K * M : Nat) : Int) + (t'' : Int) := by exact_mod_cast ht_eq
      rw [hoI, htI, Int.mul_add, Int.add_mul]; omega
    have hNx_le : (N : Int) * (x : Int) ≤ (R : Int) * (N : Int) := by
      rw [Int.mul_comm (R : Int) (N : Int)]; exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.ofNat_nonneg N)
    have htr_le : (t'' : Int) * (r : Int) ≤ (R : Int) * (N : Int) := Int.mul_le_mul (by omega) (by omega) (Int.ofNat_nonneg r) (Int.ofNat_nonneg R)
    have h2RN : 2 * ((R : Int) * (N : Int)) ≤ (N : Int) * ((4 * K + 8 : Nat) : Int) := by
      have h2 := Int.mul_le_mul_of_nonneg_right (by omega : 2 * (R : Int) ≤ ((4 * K + 8 : Nat) : Int)) (Int.ofNat_nonneg N)
      have hre1 : 2 * (R : Int) * (N : Int) = 2 * ((R : Int) * (N : Int)) := by ac_rfl
      have hre2 : ((4 * K + 8 : Nat) : Int) * (N : Int) = (N : Int) * ((4 * K + 8 : Nat) : Int) := by ac_rfl
      omega
    have := Int.mul_nonneg (Int.ofNat_nonneg N) (Int.ofNat_nonneg x)
    have := Int.mul_nonneg (Int.ofNat_nonneg t'') (Int.ofNat_nonneg r)
    constructor <;> omega

/-- **Cyclic Complexity Drop (`familyCSharpGen_cycComplexity_lt`)**:
    Every `W ∈ InFamilyCSharpGen c N r` (`1 ≤ c`, `c + 1 ≤ natCbrt N`, `4 ≤ natCbrt N`) satisfies
    `cycComplexity W (c * natCbrt N) < N`. -/
theorem familyCSharpGen_cycComplexity_lt (c N r : Nat) (W : List Bool)
    (_hc : 1 ≤ c) (hK : 4 ≤ natCbrt N) (hcK : c + 1 ≤ natCbrt N) (hFC : InFamilyCSharpGen c N r W) :
    cycComplexity W (c * natCbrt N) < N := by
  let K := natCbrt N; let M := N / K; let L := c * K
  obtain ⟨hWlen, _, _, _, _, hpref⟩ := hFC
  have hM_ge : K * K ≤ M :=
    (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (by
      rw [Nat.mul_comm]; have hsp := (natCbrt_spec N).1; rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc] at hsp; exact hsp)
  have hLM : L ≤ M := by have := Nat.mul_le_mul_right K (by omega : c ≤ K); dsimp [L]; omega
  have h2M_le : 2 * M ≤ N := Nat.le_trans (Nat.mul_le_mul_right M (by omega : 2 ≤ K)) (Nat.mul_div_le N K)
  have hM_pos : 1 ≤ M := by have := Nat.mul_pos (by omega : 0 < K) (by omega : 0 < K); omega
  have hwin_eq : cyclicWindow W L 0 = cyclicWindow W L M := by
    unfold cyclicWindow; rw [rotL_zero]
    have hrotM : (rotL M W).take L = (W.drop M).take L := by
      rw [rotL_eq_drop_append_take M W (by omega), Nat.mod_eq_of_lt (by omega : M < W.length), take_append_of_le_p3]
      simp [hWlen]; omega
    rw [hrotM]; exact hpref
  have hsub : ∀ z ∈ dedupWords (cyclicWindows W L),
      z ∈ ((List.range N).filter (fun i => decide (i ≠ M))).map (cyclicWindow W L) := by
    intro z hz
    have hmem := ((dedupWords_invariants (cyclicWindows W L)).2 z).mp hz
    rcases List.mem_map.mp hmem with ⟨i, hi_mem, rfl⟩
    have hiN : i < N := by rw [hWlen] at hi_mem; exact List.mem_range.mp hi_mem
    by_cases hiM : i = M
    · subst hiM
      exact List.mem_map.mpr ⟨0, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true (by omega)⟩, hwin_eq⟩
    · exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hiN, decide_eq_true hiM⟩, rfl⟩
  have hle := nodup_length_le_of_subset_p3 (dedupWords (cyclicWindows W L))
    (((List.range N).filter (fun i => decide (i ≠ M))).map (cyclicWindow W L))
    (dedupWords_invariants (cyclicWindows W L)).1 hsub
  have hfilt_lt : ((List.range N).filter (fun i => decide (i ≠ M))).length < N := by
    have hmemM : M ∈ List.range N := List.mem_range.mpr (by omega)
    have hsub_er : ∀ x ∈ (List.range N).filter (fun i => decide (i ≠ M)), x ∈ (List.range N).erase M := by
      intro x hx; rcases List.mem_filter.mp hx with ⟨hxr, hne⟩
      exact (List.mem_erase_of_ne (decide_eq_true_eq.mp hne)).mpr hxr
    have h1 := nodup_length_le_of_subset_p3 _ _ ((List.nodup_range N).filter _) hsub_er
    have h2 := List.length_erase_of_mem hmemM; simp at h2; omega
  rw [List.length_map] at hle; unfold cycComplexity; dsimp only [L, K] at hle; omega

/-- **Generalized Sharp Full-Critical-Entropy Cardinality Lower Bound (`familyCSharpGen_card_lower_bound`)**:
    For ANY prefix multiplier `c ≥ 1`, ANY `N ≥ 27,000` with `c ≤ natCbrt N` and `4 * (c + 15) ≤ (natCbrt N)^2`
    (automatically satisfied for ALL `c ≤ 30` whenever `N ≥ 27,000`), and ANY weight `r` in the unified
    band `2 * N ≤ 7 * r ∧ 7 * r ≤ 5 * N` (covering ALL `(2,3), (2,5), (2,7), (3,5)` critical lines):
      `binCoeff N r ≤ |InFamilyCSharpGen c N r| * 2 ^ ((c + 11) * natCbrt N)`.
    Zero `O(log N)` loss. -/
theorem familyCSharpGen_card_lower_bound (c N r : Nat) (_hc : 1 ≤ c) (hN : 27000 ≤ N)
    (hcK : c ≤ natCbrt N) (hKc : 4 * (c + 15) ≤ (natCbrt N) ^ 2)
    (hr_lo : 2 * N ≤ 7 * r) (hr_hi : 7 * r ≤ 5 * N) :
    binCoeff N r ≤
      ((allBoolLists N).filter (inFamilyCSharpGenBool c N r)).length * 2 ^ ((c + 11) * natCbrt N) := by
  let K := natCbrt N; let M := N / K; let R := N % K; let L := c * K; let B := 2 * (natSqrt M + 1)
  have hK30 : 30 ≤ K := by
    by_cases hle : 30 ≤ K
    · exact hle
    · exfalso; have hsp := natCbrt_spec N; have hcub := Nat.pow_le_pow_left (by omega : K + 1 ≤ 30) 3
      have h27 : 30 ^ 3 = 27000 := by decide
      dsimp only [K] at hcub ⊢
      omega
  have hN_eq : K * M + R = N := Nat.div_add_mod N K
  have hR_lt : R < K := Nat.mod_lt N (by omega)
  have hM_ge_KK : K * K ≤ M :=
    (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (by
      rw [Nat.mul_comm]; have hsp := (natCbrt_spec N).1; rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc] at hsp; exact hsp)
  have hM900 : 900 ≤ M := by have := Nat.mul_le_mul hK30 hK30; omega
  have hLM : L ≤ M := by
    have h1 : c * K ≤ K * K := Nat.mul_le_mul_right K hcK
    dsimp only [L]; omega
  have hB_le : B ≤ 2 * K + 4 := by have := natSqrt_div_cbrt_le_p3 N (by omega); dsimp [B, M, K] at this ⊢; omega
  have hB_ge : 62 ≤ B := by have hs30 : 30 ≤ natSqrt M := natSqrt_le_iff_p3.mpr (by omega); dsimp [B]; omega
  have hband_quarter : N ≤ 4 * r ∧ 4 * r ≤ 3 * N := ⟨by omega, by omega⟩
  have hex_tail : ∃ r_tail ≤ R, r_tail ≤ r ∧ r - r_tail ≤ K * M ∧
      binCoeff N r ≤ (R + 1) * (binCoeff (K * M) (r - r_tail) * binCoeff R r_tail) := by
    have hv := vandermonde_binCoeff (K * M) R r; rw [hN_eq] at hv
    let g : Nat → Nat := fun rt => binCoeff (K * M) (r - rt) * binCoeff R rt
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
    have hrt0_le : rt0 ≤ R ∧ rt0 ≤ r := by have := List.mem_range.mp hrt0_mem; dsimp only [m_lim] at this; split at this <;> omega
    have hbound : binCoeff N r ≤ (R + 1) * g rt0 := by
      rw [← hv]
      have hfilt := sum_filter_ge_of_zero_p3 (List.range (r + 1)) (fun r1 => decide (r - R ≤ r1))
        (fun r1 => binCoeff (K * M) r1 * binCoeff R (r - r1))
        (fun x hx hnot => by
          have hxle : x ≤ r := by have := List.mem_range.mp hx; omega
          simp only [decide_eq_false_iff_not] at hnot; dsimp only; rw [binCoeff_of_lt_p3 R (r - x) (by omega)]; simp)
      have hterm : ∀ r1 ∈ (List.range (r + 1)).filter (fun r1 => decide (r - R ≤ r1)),
          binCoeff (K * M) r1 * binCoeff R (r - r1) ≤ g rt0 := by
        intro r1 hr1; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hr1
        have hm := hrt0_max (r - r1) (List.mem_range.mpr (by dsimp only [m_lim]; split <;> omega))
        dsimp [g] at hm; rwa [show r - (r - r1) = r1 by omega] at hm
      have hlen_le : ((List.range (r + 1)).filter (fun r1 => decide (r - R ≤ r1))).length ≤ R + 1 := by
        have hle := nodup_length_le_of_subset_p3 ((List.range (r + 1)).filter (fun r1 => decide (r - R ≤ r1)))
          ((List.range (R + 1)).map (fun j => r - R + j)) ((List.nodup_range _).filter _) (fun x hx => by
            simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
            exact List.mem_map.mpr ⟨x - (r - R), List.mem_range.mpr (by omega), by omega⟩)
        simpa using hle
      have hle_c := list_sum_map_le_nat_p3 _ _ (fun _ => g rt0) hterm
      rw [list_sum_map_const_nat_p3] at hle_c
      exact Nat.le_trans (Nat.le_trans hfilt hle_c) (Nat.mul_le_mul_right _ hlen_le)
    by_cases hrm_le : r - rt0 ≤ K * M
    · exact ⟨rt0, hrt0_le.1, hrt0_le.2, hrm_le, hbound⟩
    · have hg0 : g rt0 = 0 := by dsimp [g]; rw [binCoeff_of_lt_p3 (K * M) (r - rt0) (by omega)]; simp
      have hpos : 0 < binCoeff N r := by
        have hlb := binCoeff_band_lb_p3 N r hband_quarter.1 hband_quarter.2
        have h4pos : 0 < 4 ^ N := Nat.pow_pos (by decide)
        by_cases h0 : binCoeff N r = 0
        · rw [h0, Nat.mul_zero] at hlb
          omega
        · omega
      rw [hg0, Nat.mul_zero] at hbound; omega
  obtain ⟨r_tail, hrt_R, hrt_r, hrm_KM, hvand_tail⟩ := hex_tail
  let r_main := r - r_tail; let Q0 := K * M - r_main; let D := r_main + Q0
  have hDKM : D = K * M := by dsimp [D, Q0]; omega
  have hD_pos : 1 ≤ D := by have := Nat.mul_pos (by omega : 0 < K) (by omega : 0 < M); omega
  have h100K_le_D : 100 * K ≤ D := by have := Nat.mul_le_mul_left K (by omega : 100 ≤ M); rw [Nat.mul_comm 100 K]; omega
  have hP_lo : D ≤ 4 * r_main := by dsimp [D, r_main]; omega
  have hP_hi : 4 * r_main ≤ 3 * D := by dsimp [D, r_main]; omega
  have hP_pos : 1 ≤ r_main := by omega
  have hQ0_pos : 1 ≤ Q0 := by dsimp [D] at hP_hi; omega
  let a0 := r_main / K
  have ha0_le_M : a0 ≤ M := by have h1 : K * a0 ≤ r_main := Nat.mul_div_le r_main K; exact Nat.le_of_mul_le_mul_left (by omega : K * a0 ≤ K * M) (by omega)
  have hinit_dr : K * (2 * a0) ≤ 2 * r_main + K * B ∧ 2 * r_main ≤ K * (2 * a0) + K * B := by
    have hdiv := Nat.div_add_mod r_main K; have hmod := Nat.mod_lt r_main (by omega : 0 < K)
    have h2K_le : 2 * K ≤ K * B := by have := Nat.mul_le_mul_left K (by omega : 2 ≤ B); rw [Nat.mul_comm 2 K]; exact this
    have e : K * (2 * a0) = 2 * (K * a0) := by ac_rfl
    dsimp only [a0] at e ⊢
    omega
  let dpEnd := dpRev_p3 K M r_main B a0 (K - 3)
  let tailSeqs : List (List Nat) := dpEnd.map (fun xs => xs.reverse ++ [r_main - (2 * a0 + xs.sum)])
  have hdp_nd : dpEnd.Nodup := dpRev_nodup_p3 K M r_main B a0 (K - 3)
  have hdp_inv := dpRev_invariants_p3 K M r_main B a0 hinit_dr (K - 3)
  have htailSeqs_nd : tailSeqs.Nodup := by
    apply nodup_map_inj_p3 _ dpEnd hdp_nd; intro xs hxs ys hys heq
    have hxl := (hdp_inv xs hxs).1; have hyl := (hdp_inv ys hys).1
    have htk := congrArg (List.take (K - 3)) heq
    rw [take_append_of_le_p3 xs.reverse _ (by simp [hxl]), take_append_of_le_p3 ys.reverse _ (by simp [hyl]),
      List.take_of_length_le (by simp [hxl]), List.take_of_length_le (by simp [hyl])] at htk
    have hrev := congrArg List.reverse htk; simpa using hrev
  have h4KB_le_D : 4 * (K * B) ≤ K * M := by
    have h4B : 4 * B ≤ M := by have := Nat.mul_le_mul_right K hK30; omega
    have := Nat.mul_le_mul_left K h4B
    have e : K * (4 * B) = 4 * (K * B) := by ac_rfl
    omega
  have hKB_small_r : K * B ≤ r_main := by omega
  have hKB_small_M : K * B + r_main ≤ K * M := by omega
  have hlast_props : ∀ xs ∈ dpEnd,
      let S := 2 * a0 + xs.sum; let sLast := r_main - S
      S ≤ r_main ∧ sLast ≤ M ∧ M * r_main ≤ D * sLast + D * B ∧ D * sLast ≤ M * r_main + D * B ∧
      D ^ M ≤ (M + 1) * 2 ^ (B + 1) * binomW_p3 M r_main Q0 sLast := by
    intro xs hxs; obtain ⟨hxlen, _, hxdr⟩ := hdp_inv xs hxs
    have hlast_dr := hxdr (K - 3) (Nat.le_refl _)
    have hrev_k : xs.reverse.take (K - 3) = xs.reverse := List.take_of_length_le (by simp [hxlen])
    rw [hrev_k, nat_sum_reverse_p3, show K - 3 + 2 = K - 1 by omega] at hlast_dr
    let S := 2 * a0 + xs.sum; let sLast := r_main - S
    have hlast_dr' : K * S ≤ (K - 1) * r_main + K * B ∧ (K - 1) * r_main ≤ K * S + K * B := hlast_dr
    have hK_r : (K - 1) * r_main + r_main = K * r_main := by conv => rhs; rw [show K = (K - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hS_le : S ≤ r_main := Nat.le_of_mul_le_mul_left (by omega : K * S ≤ K * r_main) (by omega)
    have hK_sLast : K * sLast + K * S = K * r_main := by rw [← Nat.mul_add, Nat.sub_add_cancel hS_le]
    have hsLast_dr : r_main ≤ K * sLast + K * B ∧ K * sLast ≤ r_main + K * B := ⟨by omega, by omega⟩
    have hsLast_M : sLast ≤ M := Nat.le_of_mul_le_mul_left (by omega : K * sLast ≤ K * M) (by omega)
    have hDs_lo : M * r_main ≤ D * sLast + D * B := by
      have e1 : D * sLast = M * (K * sLast) := by rw [hDKM]; ac_rfl
      have e2 : D * B = M * (K * B) := by rw [hDKM]; ac_rfl
      rw [e1, e2, ← Nat.mul_add M (K * sLast) (K * B)]; exact Nat.mul_le_mul_left M hsLast_dr.1
    have hDs_hi : D * sLast ≤ M * r_main + D * B := by
      have e1 : D * sLast = M * (K * sLast) := by rw [hDKM]; ac_rfl
      have e2 : D * B = M * (K * B) := by rw [hDKM]; ac_rfl
      rw [e1, e2, ← Nat.mul_add M r_main (K * B)]; exact Nat.mul_le_mul_left M hsLast_dr.2
    exact ⟨hS_le, hsLast_M, hDs_lo, hDs_hi, binomW_corridor_point_lb_p3 M r_main Q0 sLast hM900 hD_pos hP_lo hP_hi hsLast_M hDs_lo hDs_hi⟩
  have htailSeqs_props : ∀ ts ∈ tailSeqs,
      ts.length = K - 2 ∧ (∀ s ∈ ts, s ≤ M) ∧ 2 * a0 + ts.sum = r_main ∧
      (∀ k ≤ K - 2, K * (2 * a0 + (ts.take k).sum) ≤ (k + 2) * r_main + K * B ∧
        (k + 2) * r_main ≤ K * (2 * a0 + (ts.take k).sum) + K * B) := by
    intro ts hts; rcases List.mem_map.mp hts with ⟨xs, hxs, rfl⟩
    obtain ⟨hxlen, hxM, hxdr⟩ := hdp_inv xs hxs; obtain ⟨hS_le, hsLast_M, _, _, _⟩ := hlast_props xs hxs
    refine ⟨by simp [hxlen]; omega, ?_, ?_, ?_⟩
    · intro s hs; rcases List.mem_append.mp hs with h1 | h2
      · exact hxM s (List.mem_reverse.mp h1)
      · simp only [List.mem_singleton] at h2; subst h2; exact hsLast_M
    · rw [nat_sum_append_p3, nat_sum_reverse_p3]; simp; omega
    · intro k hk; by_cases hk3 : k ≤ K - 3
      · rw [take_append_of_le_p3 xs.reverse _ (by simp [hxlen]; exact hk3)]; exact hxdr k hk3
      · have hkeq : k = K - 2 := by omega
        subst hkeq
        have htk : (xs.reverse ++ [r_main - (2 * a0 + xs.sum)]).take (K - 2) = xs.reverse ++ [r_main - (2 * a0 + xs.sum)] :=
          List.take_of_length_le (by simp [hxlen]; omega)
        rw [htk, nat_sum_append_p3, nat_sum_reverse_p3, show K - 2 + 2 = K by omega]
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [show 2 * a0 + (xs.sum + (r_main - (2 * a0 + xs.sum))) = r_main by omega]; omega
  let wProd : List Nat → Nat := fun xs => natProd_p3 (xs.map (binomW_p3 M r_main Q0))
  have htail_mass : (D ^ M) ^ (K - 2) ≤ 24 ^ (K - 3) * ((M + 1) * 2 ^ (B + 1)) * (tailSeqs.map wProd).sum := by
    have hdp_m := dpRev_mass_lb_p3 K M r_main Q0 a0 (by omega) hM900 hDKM hP_lo hP_hi (K - 3)
    have hstep : D ^ M * (dpEnd.map wProd).sum ≤ ((M + 1) * 2 ^ (B + 1)) * (tailSeqs.map wProd).sum := by
      dsimp [tailSeqs]; rw [List.map_map, ← list_sum_map_mul_left_nat_p3, ← list_sum_map_mul_left_nat_p3]
      apply list_sum_map_le_nat_p3; intro xs hxs
      have hlp := (hlast_props xs hxs).2.2.2.2
      have hw_eq : (wProd ∘ (fun xs => xs.reverse ++ [r_main - (2 * a0 + xs.sum)])) xs =
          wProd xs * binomW_p3 M r_main Q0 (r_main - (2 * a0 + xs.sum)) := by
        simp only [Function.comp_def, wProd, List.map_append, natProd_append_p3, List.map_reverse,
          natProd_reverse_p3, List.map_cons, List.map_nil, natProd_p3, Nat.mul_one]
      rw [hw_eq]
      calc D ^ M * wProd xs ≤ ((M + 1) * 2 ^ (B + 1) * binomW_p3 M r_main Q0 (r_main - (2 * a0 + xs.sum))) * wProd xs := Nat.mul_le_mul_right _ hlp
        _ = (M + 1) * 2 ^ (B + 1) * (wProd xs * binomW_p3 M r_main Q0 (r_main - (2 * a0 + xs.sum))) := by ac_rfl
    calc (D ^ M) ^ (K - 2) = D ^ M * (D ^ M) ^ (K - 3) := by conv => lhs; rw [show K - 2 = (K - 3) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      _ ≤ D ^ M * (24 ^ (K - 3) * (dpEnd.map wProd).sum) := Nat.mul_le_mul_left _ hdp_m
      _ = 24 ^ (K - 3) * (D ^ M * (dpEnd.map wProd).sum) := by ac_rfl
      _ ≤ 24 ^ (K - 3) * (((M + 1) * 2 ^ (B + 1)) * (tailSeqs.map wProd).sum) := Nat.mul_le_mul_left _ hstep
      _ = 24 ^ (K - 3) * ((M + 1) * 2 ^ (B + 1)) * (tailSeqs.map wProd).sum := by ac_rfl
  let S_bin : Nat := (tailSeqs.map (fun ts => binCoeff M a0 * binCoeff M a0 * natProd_p3 (ts.map (binCoeff M)))).sum
  have hS_bin_lb : binCoeff (K * M) r_main ≤ 4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * S_bin := by
    have ha0_lb := binomW_a0_lb_p3 K M r_main Q0 (by omega) hM900 hDKM hP_lo hP_hi
    have hpow_split : D ^ (K * M) = (D ^ M) * (D ^ M) * (D ^ M) ^ (K - 2) := by
      conv => lhs; rw [Nat.mul_comm K M, Nat.pow_mul, show K = (K - 2) + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
      ac_rfl
    have hDKM_le : D ^ (K * M) ≤
        4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) *
          (binomW_p3 M r_main Q0 a0 * binomW_p3 M r_main Q0 a0 * (tailSeqs.map wProd).sum) := by
      rw [hpow_split]
      calc D ^ M * D ^ M * (D ^ M) ^ (K - 2)
          ≤ (2 * (M + 1) * binomW_p3 M r_main Q0 a0) * (2 * (M + 1) * binomW_p3 M r_main Q0 a0) *
              (24 ^ (K - 3) * ((M + 1) * 2 ^ (B + 1)) * (tailSeqs.map wProd).sum) :=
            Nat.mul_le_mul (Nat.mul_le_mul ha0_lb ha0_lb) htail_mass
        _ = 4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) *
              (binomW_p3 M r_main Q0 a0 * binomW_p3 M r_main Q0 a0 * (tailSeqs.map wProd).sum) := by
            rw [Nat.pow_succ (M + 1) 2, Nat.pow_two (M + 1), show (4 : Nat) = 2 * 2 by rfl]; ac_rfl
    have hfactor_sum : binomW_p3 M r_main Q0 a0 * binomW_p3 M r_main Q0 a0 * (tailSeqs.map wProd).sum =
        S_bin * (r_main ^ r_main * Q0 ^ (K * M - r_main)) := by
      dsimp [S_bin]
      rw [← list_sum_map_mul_left_nat_p3, Nat.mul_comm _ (r_main ^ r_main * Q0 ^ (K * M - r_main)), ← list_sum_map_mul_left_nat_p3]
      congr 1; apply List.map_congr_left; intro ts hts
      obtain ⟨htlen, htM, htsum, _⟩ := htailSeqs_props ts hts; dsimp only [wProd]
      rw [natProd_binomW_eq_p3 M r_main Q0 ts htM, htlen]; unfold binomW_p3
      have htsum_le : ts.sum ≤ (K - 2) * M := by have := list_sum_le_length_mul_p3 ts M htM; rwa [htlen] at this
      have hQ_exp : (M - a0) + (M - a0) + ((K - 2) * M - ts.sum) = K * M - r_main := by
        have hKM_sp : (K - 2) * M + M + M = K * M := by
          rw [show K * M = ((K - 2) + 1 + 1) * M by congr 1; omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      calc binCoeff M a0 * r_main ^ a0 * Q0 ^ (M - a0) * (binCoeff M a0 * r_main ^ a0 * Q0 ^ (M - a0)) *
            (natProd_p3 (ts.map (binCoeff M)) * r_main ^ ts.sum * Q0 ^ ((K - 2) * M - ts.sum))
          = (r_main ^ a0 * r_main ^ a0 * r_main ^ ts.sum) * (Q0 ^ (M - a0) * Q0 ^ (M - a0) * Q0 ^ ((K - 2) * M - ts.sum)) *
            (binCoeff M a0 * binCoeff M a0 * natProd_p3 (ts.map (binCoeff M))) := by ac_rfl
        _ = (r_main ^ r_main * Q0 ^ (K * M - r_main)) * (binCoeff M a0 * binCoeff M a0 * natProd_p3 (ts.map (binCoeff M))) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, show a0 + a0 + ts.sum = r_main by omega, hQ_exp]
    have hterm_le := binom_term_le_pow_p3 (K * M) r_main Q0 r_main hrm_KM
    rw [hfactor_sum] at hDKM_le
    have hcomb : binCoeff (K * M) r_main * (r_main ^ r_main * Q0 ^ (K * M - r_main)) ≤
        (4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * S_bin) * (r_main ^ r_main * Q0 ^ (K * M - r_main)) := by
      calc binCoeff (K * M) r_main * (r_main ^ r_main * Q0 ^ (K * M - r_main))
          = binCoeff (K * M) r_main * r_main ^ r_main * Q0 ^ (K * M - r_main) := by ac_rfl
        _ ≤ D ^ (K * M) := hterm_le
        _ ≤ _ := by rw [Nat.mul_assoc]; exact hDKM_le
    have hcomb' : (r_main ^ r_main * Q0 ^ (K * M - r_main)) * binCoeff (K * M) r_main ≤
        (r_main ^ r_main * Q0 ^ (K * M - r_main)) * (4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * S_bin) := by
      rwa [Nat.mul_comm _ (binCoeff (K * M) r_main), Nat.mul_comm _ (4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * S_bin)]
    exact Nat.le_of_mul_le_mul_left hcomb' (Nat.mul_pos (Nat.pow_pos hP_pos) (Nat.pow_pos hQ0_pos))
  let Corr : Nat → List (List Bool) := fun s => (fixedWeightWords M s).filter (isCorridorWordBool M s)
  have hCorr_ge : ∀ s ≤ M, binCoeff M s ≤ 2 * (Corr s).length := fun s hs => corridor_words_card_ge_half M s (by omega) hs
  let sharedPairs : List (List Bool) :=
    (Corr a0).flatMap fun u0 => ((Corr a0).filter (fun u1 => decide (u0.take L = u1.take L))).map (fun u1 => u0 ++ u1)
  have hshared_len : ∀ p ∈ sharedPairs, p.length = 2 * M := by
    intro p hp; rcases List.mem_flatMap.mp hp with ⟨u0, hu0, hp'⟩; rcases List.mem_map.mp hp' with ⟨u1, hu1, rfl⟩
    have h0 := ((fixedWeightWords_mem_iff _ _ _).mp (List.mem_filter.mp hu0).1).1
    have h1 := ((fixedWeightWords_mem_iff _ _ _).mp (List.mem_filter.mp (List.mem_filter.mp hu1).1).1).1
    simp [List.length_append, h0, h1]; omega
  have hshared_nd : sharedPairs.Nodup := nodup_flatMap_p3 (Corr a0) _ ((fixedWeightWords_nodup _ _).filter _)
    (fun u0 _ => nodup_map_inj_p3 (u0 ++ ·) _ (((fixedWeightWords_nodup _ _).filter _).filter _) (fun _ _ _ _ h => List.append_cancel_left h))
    (fun u0 hu0 v0 hv0 hne _ hx hy => by
      rcases List.mem_map.mp hx with ⟨u1, _, rfl⟩; rcases List.mem_map.mp hy with ⟨v1, _, heq⟩
      have hu0l := ((fixedWeightWords_mem_iff _ _ _).mp (List.mem_filter.mp hu0).1).1
      have hv0l := ((fixedWeightWords_mem_iff _ _ _).mp (List.mem_filter.mp hv0).1).1
      have htake := congrArg (List.take M) heq
      rw [take_append_of_le_p3 v0 v1 (by omega), take_append_of_le_p3 u0 u1 (by omega),
        List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htake
      exact hne htake.symm)
  have hshared_cs : (Corr a0).length * (Corr a0).length ≤ 2 ^ L * sharedPairs.length := by
    let cnt : List Bool → Nat := fun p => ((Corr a0).filter (fun u => decide (u.take L = p))).length
    have hallL : ∀ u ∈ Corr a0, u.take L ∈ allBoolLists L := fun u hu =>
      (allBoolLists_mem_iff L _).mpr (by simp [((fixedWeightWords_mem_iff _ _ _).mp (List.mem_filter.mp hu).1).1]; omega)
    have hsum_cnt : ((allBoolLists L).map cnt).sum = (Corr a0).length := by
      have h1 := sum_group_by_take_p3 L (fun _ => 1) (Corr a0) hallL
      rw [list_sum_map_const_nat_p3, Nat.mul_one] at h1; rw [h1]
      exact congrArg List.sum (List.map_congr_left fun p _ => by simp [cnt])
    have hsum_sq : sharedPairs.length = ((allBoolLists L).map (fun p => cnt p * cnt p)).sum := by
      rw [length_flatMap_p3,
        show ((Corr a0).map (fun u0 => (((Corr a0).filter (fun u1 => decide (u0.take L = u1.take L))).map (u0 ++ ·)).length)).sum =
          ((Corr a0).map (fun u0 => cnt (u0.take L))).sum from
          congrArg List.sum (List.map_congr_left fun u0 _ => by
            rw [List.length_map]; dsimp [cnt]; congr 1; exact List.filter_congr (fun _ _ => by simp [eq_comm]))]
      exact sum_group_by_take_p3 L cnt (Corr a0) hallL
    have hcs := cauchy_schwarz_nat_p3 (allBoolLists L) cnt
    rwa [hsum_cnt, allBoolLists_length, ← hsum_sq] at hcs
  let tailWords : List Nat → List (List Bool) := fun ts => cartesianConcat_p3 (ts.map Corr)
  let allTailWords : List (List Bool) := tailSeqs.flatMap tailWords
  have hallTail_nd : allTailWords.Nodup := by
    apply nodup_flatMap_p3 tailSeqs tailWords htailSeqs_nd
    · intro ts _
      exact cartesianConcat_nodup_p3 (ts.map Corr) M
        (fun C' hC' => by rcases List.mem_map.mp hC' with ⟨s, _, rfl⟩; exact (fixedWeightWords_nodup M s).filter _)
        (fun C' hC' u hu => by rcases List.mem_map.mp hC' with ⟨s, _, rfl⟩; exact ((fixedWeightWords_mem_iff M s u).mp (List.mem_filter.mp hu).1).1)
    · intro ts1 hts1 ts2 hts2 hne w hw1 hw2
      have hex1 := cartesianConcat_mem_extract_p3 (ts1.map Corr) M w hw1
        (fun C' hC' u hu => by rcases List.mem_map.mp hC' with ⟨s, _, rfl⟩; exact ((fixedWeightWords_mem_iff M s u).mp (List.mem_filter.mp hu).1).1)
      have hex2 := cartesianConcat_mem_extract_p3 (ts2.map Corr) M w hw2
        (fun C' hC' u hu => by rcases List.mem_map.mp hC' with ⟨s, _, rfl⟩; exact ((fixedWeightWords_mem_iff M s u).mp (List.mem_filter.mp hu).1).1)
      apply hne; apply List.ext_getElem
      · rw [(htailSeqs_props ts1 hts1).1, (htailSeqs_props ts2 hts2).1]
      · intro i hi1 hi2
        have h1 := hex1.2 i (by simp [hi1]); simp only [List.getElem_map] at h1
        have h2 := hex2.2 i (by simp [hi2]); simp only [List.getElem_map] at h2
        have ho1 := ((fixedWeightWords_mem_iff M _ _).mp (List.mem_filter.mp h1).1).2
        have ho2 := ((fixedWeightWords_mem_iff M _ _).mp (List.mem_filter.mp h2).1).2; omega
  have hallTail_len : allTailWords.length = (tailSeqs.map (fun ts => (tailWords ts).length)).sum := length_flatMap_p3 tailSeqs tailWords
  have hS_bin_to_words : S_bin ≤ 2 ^ K * 2 ^ L * (sharedPairs.length * allTailWords.length) := by
    have hprod_ts : ∀ ts : List Nat, (∀ s ∈ ts, s ≤ M) → natProd_p3 (ts.map (binCoeff M)) ≤ 2 ^ ts.length * (tailWords ts).length := by
      intro ts; induction ts with
      | nil => intro _; simp [tailWords, cartesianConcat_p3, natProd_p3]
      | cons s rest ih =>
        intro hall; have h1 := hCorr_ge s (hall s (by simp)); have h2 := ih (fun x hx => hall x (by simp [hx]))
        have hlen : (tailWords (s :: rest)).length = (Corr s).length * (tailWords rest).length := by
          dsimp [tailWords]; rw [cartesianConcat_length_p3, cartesianConcat_length_p3]; simp [natProd_p3]
        rw [hlen, List.map_cons, natProd_p3, List.length_cons, Nat.pow_succ]
        calc binCoeff M s * natProd_p3 (rest.map (binCoeff M))
            ≤ (2 * (Corr s).length) * (2 ^ rest.length * (tailWords rest).length) := Nat.mul_le_mul h1 h2
          _ = 2 ^ rest.length * 2 * ((Corr s).length * (tailWords rest).length) := by ac_rfl
    have hK_sp : 2 ^ K = 2 * 2 * 2 ^ (K - 2) := by
      conv => lhs; rw [show K = (K - 2) + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
      ac_rfl
    rw [hallTail_len, ← Nat.mul_assoc, ← list_sum_map_mul_left_nat_p3]; dsimp [S_bin]
    apply list_sum_map_le_nat_p3; intro ts hts
    obtain ⟨htlen, htM, _, _⟩ := htailSeqs_props ts hts
    have ha0_c := hCorr_ge a0 ha0_le_M; have hts_c := hprod_ts ts htM; rw [htlen] at hts_c
    calc binCoeff M a0 * binCoeff M a0 * natProd_p3 (ts.map (binCoeff M))
        ≤ (2 * (Corr a0).length) * (2 * (Corr a0).length) * (2 ^ (K - 2) * (tailWords ts).length) :=
          Nat.mul_le_mul (Nat.mul_le_mul ha0_c ha0_c) hts_c
      _ = 2 ^ K * ((Corr a0).length * (Corr a0).length * (tailWords ts).length) := by rw [hK_sp]; ac_rfl
      _ ≤ 2 ^ K * ((2 ^ L * sharedPairs.length) * (tailWords ts).length) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hshared_cs)
      _ = 2 ^ K * 2 ^ L * sharedPairs.length * (tailWords ts).length := by ac_rfl
  let preMain := sharedPairs.flatMap (fun p => allTailWords.map (p ++ ·))
  let preFamily := preMain.flatMap (fun u => (fixedWeightWords R r_tail).map (u ++ ·))
  have hpreMain_nd : preMain.Nodup := nodup_flatMap_p3 sharedPairs _ hshared_nd
    (fun p _ => nodup_map_inj_p3 (p ++ ·) _ hallTail_nd (fun _ _ _ _ h => List.append_cancel_left h))
    (fun p hp q hq hne _ hx hy => by
      rcases List.mem_map.mp hx with ⟨r1, _, rfl⟩; rcases List.mem_map.mp hy with ⟨r2, _, heq⟩
      have hpl := hshared_len p hp; have hql := hshared_len q hq
      have htake := congrArg (List.take (2 * M)) heq
      rw [take_append_of_le_p3 q r2 (by omega), take_append_of_le_p3 p r1 (by omega),
        List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htake
      exact hne htake.symm)
  have hpreMain_len_mem : ∀ u ∈ preMain, u.length = K * M := by
    intro u hu; rcases List.mem_flatMap.mp hu with ⟨p, hp, hu'⟩; rcases List.mem_map.mp hu' with ⟨w, hw, rfl⟩
    rcases List.mem_flatMap.mp hw with ⟨ts, hts, hw'⟩
    have hwl := (cartesianConcat_mem_extract_p3 (ts.map Corr) M w hw'
      (fun C' hC' v hv => by rcases List.mem_map.mp hC' with ⟨s, _, rfl⟩; exact ((fixedWeightWords_mem_iff M s v).mp (List.mem_filter.mp hv).1).1)).1
    simp only [List.length_map, (htailSeqs_props ts hts).1] at hwl
    rw [List.length_append, hshared_len p hp, hwl, ← Nat.add_mul, show 2 + (K - 2) = K by omega]
  have hpreFamily_nd : preFamily.Nodup := nodup_flatMap_p3 preMain _ hpreMain_nd
    (fun u _ => nodup_map_inj_p3 (u ++ ·) _ (fixedWeightWords_nodup R r_tail) (fun _ _ _ _ h => List.append_cancel_left h))
    (fun u hu v hv hne _ hx hy => by
      rcases List.mem_map.mp hx with ⟨t1, _, rfl⟩; rcases List.mem_map.mp hy with ⟨t2, _, heq⟩
      have hul := hpreMain_len_mem u hu; have hvl := hpreMain_len_mem v hv
      have htake := congrArg (List.take (K * M)) heq
      rw [take_append_of_le_p3 v t2 (by omega), take_append_of_le_p3 u t1 (by omega),
        List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htake
      exact hne htake.symm)
  have hpreFamily_len : preFamily.length = sharedPairs.length * allTailWords.length * binCoeff R r_tail := by
    have hpm : preMain.length = sharedPairs.length * allTailWords.length := by
      rw [length_flatMap_p3, List.map_congr_left (fun _ _ => by simp : ∀ p ∈ sharedPairs, (allTailWords.map (p ++ ·)).length = allTailWords.length),
        list_sum_map_const_nat_p3]
    rw [length_flatMap_p3,
      List.map_congr_left (fun _ _ => by simp [fixedWeightWords_length] : ∀ u ∈ preMain, ((fixedWeightWords R r_tail).map (u ++ ·)).length = binCoeff R r_tail),
      list_sum_map_const_nat_p3, hpm]
  let LossFactor : Nat := (R + 1) * (4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * (2 ^ K * 2 ^ L))
  have hpre_lb : binCoeff N r ≤ preFamily.length * LossFactor := by
    calc binCoeff N r ≤ (R + 1) * (binCoeff (K * M) r_main * binCoeff R r_tail) := hvand_tail
      _ ≤ (R + 1) * ((4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * S_bin) * binCoeff R r_tail) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hS_bin_lb)
      _ ≤ (R + 1) * ((4 * (M + 1) ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * (2 ^ K * 2 ^ L * (sharedPairs.length * allTailWords.length))) * binCoeff R r_tail) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS_bin_to_words))
      _ = preFamily.length * LossFactor := by rw [hpreFamily_len]; dsimp [LossFactor]; ac_rfl
  have hpre_in_FC : ∀ W ∈ preFamily, isPrimitiveWordBool W = true → W ∈ (allBoolLists N).filter (inFamilyCSharpGenBool c N r) := by
    intro W hW hprimB
    rcases List.mem_flatMap.mp hW with ⟨u, hu, hW'⟩; rcases List.mem_map.mp hW' with ⟨tailW, htailW, rfl⟩
    rcases List.mem_flatMap.mp hu with ⟨p, hp, hu'⟩; rcases List.mem_map.mp hu' with ⟨wrest, hwrest, rfl⟩
    rcases List.mem_flatMap.mp hp with ⟨u0, hu0, hp'⟩; rcases List.mem_map.mp hp' with ⟨u1, hu1, rfl⟩
    rcases List.mem_flatMap.mp hwrest with ⟨ts, hts, hwrest'⟩
    have hu0p := (fixedWeightWords_mem_iff M a0 u0).mp (List.mem_filter.mp hu0).1
    have hu1_f := List.mem_filter.mp hu1
    have hu1p := (fixedWeightWords_mem_iff M a0 u1).mp (List.mem_filter.mp hu1_f.1).1
    have htakeL : u0.take L = u1.take L := decide_eq_true_eq.mp hu1_f.2
    have htail_p := (fixedWeightWords_mem_iff R r_tail tailW).mp htailW
    obtain ⟨htlen, _, htsum, htdr⟩ := htailSeqs_props ts hts
    obtain ⟨hwrest_len, hwrest_blk⟩ := cartesianConcat_mem_extract_p3 (ts.map Corr) M wrest hwrest'
      (fun C' hC' v hv => by rcases List.mem_map.mp hC' with ⟨s, _, rfl⟩; exact ((fixedWeightWords_mem_iff M s v).mp (List.mem_filter.mp hv).1).1)
    simp only [List.length_map, htlen] at hwrest_len hwrest_blk
    have hmain_len : (u0 ++ u1 ++ wrest).length = K * M := by
      simp only [List.length_append, hu0p.1, hu1p.1, hwrest_len]
      rw [show M + M + (K - 2) * M = (1 + 1 + (K - 2)) * M by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul], show 1 + 1 + (K - 2) = K by omega]
    let Wfull := u0 ++ u1 ++ wrest ++ tailW
    have hfull_len : Wfull.length = N := by dsimp [Wfull]; rw [List.length_append, hmain_len, htail_p.1, hN_eq]
    have hdropKM : Wfull.drop (K * M) = tailW := by
      dsimp [Wfull]; rw [drop_append_of_ge_p3 _ _ (by omega), hmain_len, Nat.sub_self, List.drop_zero]
    have hblk_extract : ∀ j (hj : j < K), let b := (Wfull.drop (j * M)).take M; let wj := if j < 2 then a0 else ts.getD (j - 2) 0; b ∈ Corr wj := by
      intro j hj
      have hjm : j * M + M ≤ K * M := by have := Nat.mul_le_mul_right M (by omega : j + 1 ≤ K); rwa [Nat.succ_mul] at this
      dsimp only [Wfull]; rw [drop_append_of_le_p3 _ _ (by omega), take_append_of_le_p3 _ _ (by rw [List.length_drop, hmain_len]; omega)]
      cases j with
      | zero =>
        simp only [Nat.zero_mul, List.drop_zero, show 0 < 2 by decide, ↓reduceIte]
        rw [List.append_assoc, take_append_of_le_p3 u0 _ (by omega), List.take_of_length_le (by omega)]; exact hu0
      | succ j' =>
        cases j' with
        | zero =>
          simp only [Nat.zero_add, Nat.one_mul, show 1 < 2 by decide, ↓reduceIte]
          rw [List.append_assoc, drop_append_of_ge_p3 u0 _ (by omega), hu0p.1, Nat.sub_self, List.drop_zero,
            take_append_of_le_p3 u1 _ (by omega), List.take_of_length_le (by omega)]; exact hu1_f.1
        | succ j'' =>
          have hnot2 : ¬ (j'' + 1 + 1 < 2) := by omega
          simp only [hnot2, ↓reduceIte]; rw [show j'' + 1 + 1 - 2 = j'' by omega]
          have hlen01 : (u0 ++ u1).length = 2 * M := by simp [hu0p.1, hu1p.1]; omega
          have hmul2 : (j'' + 1 + 1) * M = j'' * M + 2 * M := by rw [show j'' + 1 + 1 = j'' + 2 by omega, Nat.add_mul]
          rw [drop_append_of_ge_p3 (u0 ++ u1) wrest (by rw [hlen01, hmul2]; omega), hlen01, hmul2, Nat.add_sub_cancel]
          have hmem := hwrest_blk j'' (by omega); simp only [List.getElem_map] at hmem
          rwa [getD_eq_getElem_p3 ts j'' 0 (by omega)]
    have hones_prefix : ∀ k ≤ K - 2, ones (Wfull.take ((k + 2) * M)) = 2 * a0 + (ts.take k).sum := by
      intro k; induction k with
      | zero =>
        intro _
        have htk2 : Wfull.take (2 * M) = u0 ++ u1 := by
          dsimp [Wfull]; rw [List.append_assoc, take_append_of_le_p3 (u0 ++ u1) _ (by simp [hu0p.1, hu1p.1]; omega),
            List.take_of_length_le (by simp [hu0p.1, hu1p.1]; omega)]
        rw [Nat.zero_add, htk2, ones_append, hu0p.2, hu1p.2]; simp; omega
      | succ k ih =>
        intro hk
        have hlen_le : (k + 2 + 1) * M ≤ Wfull.length := by have := Nat.mul_le_mul_right M (by omega : k + 2 + 1 ≤ K); omega
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, ones_take_succ_block_p3 Wfull M (k + 2) hlen_le, ih (by omega)]
        have hbk := hblk_extract (k + 2) (by omega)
        simp only [show ¬ (k + 2 < 2) by omega, ↓reduceIte, show k + 2 - 2 = k by omega] at hbk
        have hbk_o := ((fixedWeightWords_mem_iff M _ _).mp (List.mem_filter.mp hbk).1).2
        rw [hbk_o, getD_eq_getElem_p3 ts k 0 (by omega), list_sum_take_succ_p3 ts k (by omega)]; omega
    have hmain_ones : ones (Wfull.take (K * M)) = r_main := by
      have h := hones_prefix (K - 2) (Nat.le_refl _)
      rw [show K - 2 + 2 = K by omega, List.take_of_length_le (by omega : ts.length ≤ K - 2)] at h; omega
    have hfull_ones : ones Wfull = r := by
      have h := ones_take_add_drop_p3 Wfull (K * M); rw [hmain_ones, hdropKM, htail_p.2] at h; dsimp [r_main] at h; omega
    refine List.mem_filter.mpr ⟨(allBoolLists_mem_iff N _).mpr hfull_len,
      (inFamilyCSharpGenBool_iff c N r Wfull).mpr ⟨hfull_len, hfull_ones, (isPrimitiveWordBool_iff _).mp hprimB, ?_, ?_, ?_⟩⟩
    · intro j hj; have hbk := hblk_extract j hj
      have hbk_o := ((fixedWeightWords_mem_iff M _ _).mp (List.mem_filter.mp hbk).1).2
      have hbk_c := (isCorridorWordBool_eq_true_iff M _ _).mp (List.mem_filter.mp hbk).2
      dsimp only; change IsCorridorWord M (ones ((Wfull.drop (j * M)).take M)) ((Wfull.drop (j * M)).take M); rw [hbk_o]; exact hbk_c
    · intro j hj
      change K * ones (Wfull.take (j * M)) ≤ j * (r - ones (Wfull.drop (K * M))) + K * (B + 2) ∧
        j * (r - ones (Wfull.drop (K * M))) ≤ K * ones (Wfull.take (j * M)) + K * (B + 2)
      rw [hdropKM, htail_p.2]
      have hKB2 : K * B ≤ K * (B + 2) := Nat.mul_le_mul_left K (by omega)
      cases j with
      | zero => simp [ones]
      | succ j' =>
        cases j' with
        | zero =>
          have htk1 : Wfull.take M = u0 := by
            dsimp [Wfull]; rw [List.append_assoc, List.append_assoc, take_append_of_le_p3 u0 _ (by omega), List.take_of_length_le (by omega)]
          simp only [Nat.zero_add, Nat.one_mul]; rw [htk1, hu0p.2]
          have hdiv := Nat.div_add_mod r_main K; have hmod := Nat.mod_lt r_main (by omega : 0 < K)
          have hK_le : K ≤ K * (B + 2) := by have := Nat.mul_le_mul_left K (by omega : 1 ≤ B + 2); rwa [Nat.mul_one] at this
          have hKa0_eq : K * a0 + r_main % K = r_main := hdiv
          change K * a0 ≤ r_main + K * (B + 2) ∧ r_main ≤ K * a0 + K * (B + 2); omega
        | succ j'' =>
          have h := htdr j'' (by omega)
          rw [show j'' + 1 + 1 = j'' + 2 by omega, hones_prefix j'' (by omega)]
          change K * (2 * a0 + (ts.take j'').sum) ≤ (j'' + 2) * r_main + K * (B + 2) ∧
            (j'' + 2) * r_main ≤ K * (2 * a0 + (ts.take j'').sum) + K * (B + 2); omega
    · change Wfull.take L = (Wfull.drop M).take L; dsimp [Wfull]
      rw [List.append_assoc, List.append_assoc, take_append_of_le_p3 u0 _ (by omega),
        drop_append_of_ge_p3 u0 _ (by omega), hu0p.1, Nat.sub_self, List.drop_zero,
        take_append_of_le_p3 u1 _ (by omega), htakeL]
  let FC := (allBoolLists N).filter (inFamilyCSharpGenBool c N r)
  let nonPrim := (allBoolLists N).filter (fun W => !isPrimitiveWordBool W)
  have hsub_len := nodup_length_le_of_subset_p3 preFamily (FC ++ nonPrim) hpreFamily_nd (fun W hW => by
    by_cases hp : isPrimitiveWordBool W = true
    · exact List.mem_append_left _ (hpre_in_FC W hW hp)
    · apply List.mem_append_right _
      rcases List.mem_flatMap.mp hW with ⟨u, hu, hW'⟩; rcases List.mem_map.mp hW' with ⟨tW, htW, rfl⟩
      have hWlen : (u ++ tW).length = N := by
        rw [List.length_append, hpreMain_len_mem u hu, ((fixedWeightWords_mem_iff _ _ _).mp htW).1, hN_eq]
      exact List.mem_filter.mpr ⟨(allBoolLists_mem_iff N _).mpr hWlen, by cases hb : isPrimitiveWordBool (u ++ tW) <;> simp_all⟩)
  rw [List.length_append] at hsub_len
  have hloss_le : 2 * LossFactor ≤ 2 ^ ((c + 11) * K) := by
    have hM1_le : M + 1 ≤ (K + 2) ^ 2 := by
      have hlt : N < (K + 1) ^ 3 := (natCbrt_spec N).2
      have hcub : (K + 1) ^ 3 ≤ K * ((K + 2) ^ 2 - 1) := by
        have e1 : (K + 1) ^ 3 = K * K * K + 3 * (K * K) + 3 * K + 1 := by
          rw [Nat.pow_succ, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul,
            Nat.one_mul, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
        have e2 : (K + 2) ^ 2 = K * K + 4 * K + 4 := by rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have e3 : K * ((K + 2) ^ 2 - 1) = K * K * K + 4 * (K * K) + 3 * K := by
          rw [show (K + 2) ^ 2 - 1 = K * K + 4 * K + 3 by omega, Nat.mul_add, Nat.mul_add]
          have a1 : K * (K * K) = K * K * K := by ac_rfl
          have a2 : K * (4 * K) = 4 * (K * K) := by ac_rfl
          have a3 : K * 3 = 3 * K := by ac_rfl
          rw [a1, a2, a3]
        have := Nat.mul_pos (by omega : 0 < K) (by omega : 0 < K); omega
      have hdiv_lt : M < (K + 2) ^ 2 - 1 := Nat.lt_of_mul_lt_mul_left (a := K) (by have := Nat.mul_div_le N K; dsimp [M]; omega)
      omega
    have hpoly_le : (R + 1) * (M + 1) ^ 3 ≤ 2 ^ (2 * K) := by
      have hq4 : ∀ q, 7 ≤ q → 4 * q + 5 ≤ 2 ^ q := by
        intro q hq; induction q with
        | zero => omega
        | succ q ih =>
          by_cases hq7 : q = 6
          · subst hq7
            decide
          · have hih := ih (by omega)
            rw [Nat.pow_succ]
            omega
      have hK2_pow : K + 2 ≤ 2 ^ (K / 4) := by
        have := hq4 (K / 4) (by omega); have := Nat.div_add_mod K 4; have := Nat.mod_lt K (by decide : 0 < 4); omega
      have hM3 : (M + 1) ^ 3 ≤ (K + 2) ^ 6 := by rw [show (6 : Nat) = 2 * 3 by rfl, Nat.pow_mul]; exact Nat.pow_le_pow_left hM1_le 3
      calc (R + 1) * (M + 1) ^ 3 ≤ (K + 2) * (K + 2) ^ 6 := Nat.mul_le_mul (by omega) hM3
        _ = (K + 2) ^ 7 := by rw [Nat.pow_succ (K + 2) 6, Nat.mul_comm]
        _ ≤ (2 ^ (K / 4)) ^ 7 := Nat.pow_le_pow_left hK2_pow 7
        _ = 2 ^ (K / 4 * 7) := (Nat.pow_mul 2 (K / 4) 7).symm
        _ ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by decide) (by omega)
    have h24_le : 24 ^ (K - 3) ≤ 2 ^ (5 * (K - 3)) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide : 24 ≤ 2 ^ 5) (K - 3)
    have hB1_le : 2 ^ (B + 1) ≤ 2 ^ (2 * K + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    have hexp_le : 2 * K + 3 + 5 * (K - 3) + (2 * K + 5) + K + c * K ≤ (c + 11) * K := by rw [Nat.add_mul]; omega
    calc 2 * LossFactor
        = ((R + 1) * (M + 1) ^ 3) * (2 ^ 3 * 24 ^ (K - 3) * 2 ^ (B + 1) * 2 ^ K * 2 ^ L) := by
          dsimp [LossFactor]; rw [show (8 : Nat) = 2 * 4 by rfl]; ac_rfl
      _ ≤ 2 ^ (2 * K) * (2 ^ 3 * 2 ^ (5 * (K - 3)) * 2 ^ (2 * K + 5) * 2 ^ K * 2 ^ (c * K)) :=
          Nat.mul_le_mul hpoly_le
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h24_le) hB1_le)))
      _ = 2 ^ (2 * K + 3 + 5 * (K - 3) + (2 * K + 5) + K + c * K) := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ ((c + 11) * K) := Nat.pow_le_pow_right (by decide) hexp_le
  have hnonPrim_small : nonPrim.length * (2 * LossFactor) ≤ binCoeff N r := by
    have hnp := periodic_words_card_le_p3 N
    have hcrit := binCoeff_band_lb_p3 N r hband_quarter.1 hband_quarter.2
    have hbl_le_K : bitLen N ≤ K := bitLen_le_cbrt_p3 N hK30
    have hbl := (bitLen_spec N).2 (by omega)
    let ks := (3 * N + 2) / 4
    let q := ks / 3; let rem := ks % 3
    have hks_eq : 3 * q + rem = ks := Nat.div_add_mod ks 3
    have hrem_le : rem ≤ 2 := by have := Nat.mod_lt ks (by decide : 0 < 3); omega
    have h4q_le_N : 4 * q ≤ N := by dsimp [q, ks]; omega
    have h3ks_le : 3 ^ ks ≤ 2 ^ (5 * q + 4) := by
      have h3rem : 3 ^ rem ≤ 2 ^ 4 := Nat.le_trans (Nat.pow_le_pow_right (by decide) hrem_le) (by decide : 3 ^ 2 ≤ 2 ^ 4)
      have h3q : 3 ^ (3 * q) ≤ 2 ^ (5 * q) := by
        rw [Nat.pow_mul, Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ^ 3 ≤ 2 ^ 5) q
      rw [← hks_eq, Nat.pow_add, Nat.pow_add]; exact Nat.mul_le_mul h3q h3rem
    have hE_margin : 2 * bitLen N + (5 * q + 4) + N / 2 + (c + 11) * K ≤ 2 * N := by
      have hK3 : K * K ^ 2 ≤ N := by have hsp := (natCbrt_spec N).1; rw [Nat.pow_succ, Nat.mul_comm] at hsp; exact hsp
      have h4cK : 4 * ((c + 15) * K) ≤ N := by
        have h1 := Nat.mul_le_mul_right K hKc
        have e : 4 * (c + 15) * K = 4 * ((c + 15) * K) := by ac_rfl
        have e2 : K ^ 2 * K = K * K ^ 2 := Nat.mul_comm _ _
        dsimp only [K] at hK3 h1 e e2 ⊢; omega
      have h15 : (c + 15) * K = (c + 11) * K + 4 * K := by rw [show c + 15 = (c + 11) + 4 by omega, Nat.add_mul]
      omega
    have h4N_eq : 4 ^ N = 2 ^ (2 * N) := by rw [Nat.pow_mul]
    have hmul_big : ((N + 1) * 3 ^ ks) * (nonPrim.length * (2 * LossFactor)) ≤
        ((N + 1) * 3 ^ ks) * binCoeff N r := by
      calc _ ≤ ((N + 1) * 3 ^ ks) * ((N * 2 ^ (N / 2)) * 2 ^ ((c + 11) * K)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hnp hloss_le)
        _ ≤ (2 ^ bitLen N * 2 ^ (5 * q + 4)) * ((2 ^ bitLen N * 2 ^ (N / 2)) * 2 ^ ((c + 11) * K)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) h3ks_le) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
        _ = 2 ^ (2 * bitLen N + (5 * q + 4) + N / 2 + (c + 11) * K) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by decide) hE_margin
        _ = 4 ^ N := h4N_eq.symm
        _ ≤ (N + 1) * 3 ^ ks * binCoeff N r := hcrit
    exact Nat.le_of_mul_le_mul_left hmul_big (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))
  have hcomb : 2 * binCoeff N r ≤ FC.length * (2 * LossFactor) + binCoeff N r := by
    calc 2 * binCoeff N r ≤ 2 * (preFamily.length * LossFactor) := Nat.mul_le_mul_left 2 hpre_lb
      _ = preFamily.length * (2 * LossFactor) := by ac_rfl
      _ ≤ (FC.length + nonPrim.length) * (2 * LossFactor) := Nat.mul_le_mul_right _ hsub_len
      _ = FC.length * (2 * LossFactor) + nonPrim.length * (2 * LossFactor) := Nat.add_mul _ _ _
      _ ≤ FC.length * (2 * LossFactor) + binCoeff N r := Nat.add_le_add_left hnonPrim_small _
  exact Nat.le_trans (by omega : binCoeff N r ≤ FC.length * (2 * LossFactor)) (Nat.mul_le_mul_left FC.length hloss_le)

/-- **Global Exclusion of `InFamilyCSharpGen c N r` under Polynomial Irrationality Measure**:
    For ANY coprime `2 ≤ a < b`, ANY `d ≥ 1`, ANY `c ≥ 1` with `2 * b ^ 8 ≤ a ^ c`, and ANY
    `N` with `c + 1 ≤ natCbrt N` and `C * N ^ μ * d * r * b ^ 16 < 2 ^ (natCbrt N)`,
    NO primitive `(a, b, d)`-cycle has parity word in `InFamilyCSharpGen c N r`. -/
theorem theorem_familyCSharpGen_irrationality_ab {a b d μ C c N r : Nat} {W : List Bool} {x : Nat → Nat}
    (hlog : LogABIrrationalityMeasure a b μ C) (_hab : a < b) (hd : 1 ≤ d)
    (hc : 1 ≤ c) (hbc : 2 * b ^ 8 ≤ a ^ c)
    (hK4 : 4 ≤ natCbrt N) (hcK : c + 1 ≤ natCbrt N)
    (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : IsAbCycle a b d N W x) (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hFC : InFamilyCSharpGen c N r W)
    (hN_thresh : C * N ^ μ * d * r * b ^ 16 < 2 ^ (natCbrt N)) : False := by
  obtain ⟨ha, hb, hcop, _, hmeas⟩ := hlog
  let K := natCbrt N
  have hdef := familyCSharpGen_deficitMinus_le c N r W hK4 hFC
  have hcyc_lt := familyCSharpGen_cycComplexity_lt c N r W hc hK4 hcK hFC
  have hWones : ones W = r := hFC.2.1
  have hba : b ^ r < a ^ N := by rw [← hWones]; exact ab_cycle_growth_bound hcyc (by omega) (by omega) hd (by omega)
  have hF : a ^ (N - 1) ≤ C * N ^ μ * (a ^ N - b ^ r) :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : N - 1 ≤ N)) (hmeas N r (by omega) hr hba)
  have hL : C * N ^ μ * d * r * b ^ (deficitMinus W) < a ^ (c * K) := by
    have hb_def : b ^ (deficitMinus W) ≤ b ^ 16 * (b ^ 8) ^ K := by
      have h1 : b ^ (deficitMinus W) ≤ b ^ (16 + 8 * K) := Nat.pow_le_pow_right (by omega) (by omega)
      rwa [Nat.pow_add, Nat.pow_mul] at h1
    have hpow_ac : 2 ^ K * (b ^ 8) ^ K ≤ a ^ (c * K) := by
      rw [← Nat.mul_pow, Nat.pow_mul]; exact Nat.pow_le_pow_left hbc K
    have hb8_pos : 0 < (b ^ 8) ^ K := Nat.pow_pos (Nat.pow_pos (by omega))
    calc C * N ^ μ * d * r * b ^ (deficitMinus W)
        ≤ C * N ^ μ * d * r * (b ^ 16 * (b ^ 8) ^ K) := Nat.mul_le_mul_left _ hb_def
      _ = (C * N ^ μ * d * r * b ^ 16) * (b ^ 8) ^ K := by ac_rfl
      _ < 2 ^ K * (b ^ 8) ^ K := Nat.mul_lt_mul_of_pos_right hN_thresh hb8_pos
      _ ≤ a ^ (c * K) := hpow_ac
  have hfull := theorem_CDE_param_ab ha hb hd hcop hr hrN hcyc hWones hprim hF hL
  dsimp only [K] at hfull; omega

/-- **Global Exclusion of `InFamilyCSharpGen c N r` under Subexponential Two-Logarithm Measure**:
    Survives subexponential LMN/Laurent downgrade (`a^(C*(bitLen N)^2) << 2^(N^(1/3))`)! -/
theorem theorem_familyCSharpGen_subexp_ab {a b d C c N r : Nat} {W : List Bool} {x : Nat → Nat}
    (hsub : LogABSubexpMeasure a b C) (hab : a < b) (hd : 1 ≤ d)
    (hc : 1 ≤ c) (hbc : 2 * b ^ 8 ≤ a ^ c)
    (hK4 : 4 ≤ natCbrt N) (hcK : c + 1 ≤ natCbrt N)
    (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : IsAbCycle a b d N W x) (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hFC : InFamilyCSharpGen c N r W)
    (hN_thresh : a ^ (C * (bitLen N) ^ 2) * d * r * b ^ 16 < 2 ^ (natCbrt N)) : False := by
  let K := natCbrt N
  have hdef := familyCSharpGen_deficitMinus_le c N r W hK4 hFC
  have hcyc_lt := familyCSharpGen_cycComplexity_lt c N r W hc hK4 hcK hFC
  have hWones : ones W = r := hFC.2.1
  have hL : a ^ (C * (bitLen N) ^ 2) * d * r * b ^ (deficitMinus W) < a ^ (c * K) := by
    have hb_def : b ^ (deficitMinus W) ≤ b ^ 16 * (b ^ 8) ^ K := by
      have h1 : b ^ (deficitMinus W) ≤ b ^ (16 + 8 * K) := Nat.pow_le_pow_right (by omega) (by omega)
      rwa [Nat.pow_add, Nat.pow_mul] at h1
    have hpow_ac : 2 ^ K * (b ^ 8) ^ K ≤ a ^ (c * K) := by
      rw [← Nat.mul_pow, Nat.pow_mul]; exact Nat.pow_le_pow_left hbc K
    have hb8_pos : 0 < (b ^ 8) ^ K := Nat.pow_pos (Nat.pow_pos (by omega))
    calc a ^ (C * (bitLen N) ^ 2) * d * r * b ^ (deficitMinus W)
        ≤ a ^ (C * (bitLen N) ^ 2) * d * r * (b ^ 16 * (b ^ 8) ^ K) := Nat.mul_le_mul_left _ hb_def
      _ = (a ^ (C * (bitLen N) ^ 2) * d * r * b ^ 16) * (b ^ 8) ^ K := by ac_rfl
      _ < 2 ^ K * (b ^ 8) ^ K := Nat.mul_lt_mul_of_pos_right hN_thresh hb8_pos
      _ ≤ a ^ (c * K) := hpow_ac
  have hfull := theorem_CDE_subexp_ab hsub hab hd hr hrN hcyc hWones hprim hL
  dsimp only [K] at hfull; omega

/-- Concrete `2 * b ^ 8 ≤ a ^ c` threshold checks for `(2,3), (2,5), (2,7), (3,5)`:
    `c = 14` for `(2,3)`, `c = 20` for `(2,5)`, `c = 24` for `(2,7)`, `c = 13` for `(3,5)`. -/
theorem familyCSharpGen_base_constants :
    2 * 3 ^ 8 ≤ 2 ^ 14 ∧ 2 * 5 ^ 8 ≤ 2 ^ 20 ∧ 2 * 7 ^ 8 ≤ 2 ^ 24 ∧ 2 * 5 ^ 8 ≤ 3 ^ 13 := by
  decide

-- ============================================================================
-- SECTION 4: Closed Generalized 2^(-Θ(N^(1/3))) CDE Capability Ceiling
-- ============================================================================

private def upperPairs_p3 : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => upperPairs_p3 n ++ (List.range n).map (fun i => (i, n))

private theorem upperPairs_length_p3 (n : Nat) : (upperPairs_p3 n).length = n * (n - 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [upperPairs_p3, List.length_append, List.length_map, List.length_range, ih]
    cases n with
    | zero => rfl
    | succ m =>
      have hev : 2 ∣ (m + 1) * m := by
        by_cases h : m % 2 = 0
        · refine ⟨(m + 1) * (m / 2), ?_⟩
          have hd := Nat.div_add_mod m 2; rw [h, Nat.add_zero] at hd
          rw [← Nat.mul_assoc, Nat.mul_comm 2 (m + 1), Nat.mul_assoc, hd]
        · refine ⟨((m + 1) / 2) * m, ?_⟩
          have hd := Nat.div_add_mod (m + 1) 2; have hm1 : (m + 1) % 2 = 0 := by omega
          rw [hm1, Nat.add_zero] at hd; rw [← Nat.mul_assoc, hd]
      rcases hev with ⟨q, hq⟩
      have h1 : (m + 1) * m / 2 = q := by rw [hq, Nat.mul_div_right _ (by decide)]
      have h2 : (m + 1 + 1) * (m + 1) = 2 * (q + m + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, hq]; omega
      rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, h1, h2, Nat.mul_div_right _ (by decide)]; omega

private theorem mem_upperPairs_iff_p3 (n t1 t2 : Nat) : (t1, t2) ∈ upperPairs_p3 n ↔ t1 < t2 ∧ t2 < n := by
  induction n with
  | zero => simp [upperPairs_p3]
  | succ n ih =>
    simp only [upperPairs_p3, List.mem_append, List.mem_map, List.mem_range, ih]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨i, hi, heq⟩)
      · exact ⟨h1, Nat.lt_succ_of_lt h2⟩
      · rcases heq with ⟨rfl, rfl⟩; exact ⟨hi, Nat.lt_succ_self _⟩
    · rintro ⟨h12, h2n⟩
      by_cases h2 : t2 < n
      · exact Or.inl ⟨h12, h2⟩
      · have heq : t2 = n := by omega
        subst heq
        exact Or.inr ⟨t1, h12, rfl⟩

private def destIdx_p3 (L d : Nat) : Nat → Nat → Nat
  | 0, j => if L ≤ j then j - L else 0
  | fuel + 1, j => if j < L then destIdx_p3 L d fuel (j + d) else j - L

private theorem destIdx_lt_p3 (N L d fuel j : Nat) (hd : 1 ≤ d) (hL : d + L ≤ N) (hj : j < N) (hf : j < L → L ≤ j + fuel) :
    destIdx_p3 L d fuel j < N - L := by
  induction fuel generalizing j with
  | zero =>
    have hLj : L ≤ j := by
      by_cases h : j < L
      · have := hf h
        omega
      · omega
    simp only [destIdx_p3, hLj, ↓reduceIte]; omega
  | succ fuel ih =>
    by_cases h : j < L
    · simp only [destIdx_p3, h, ↓reduceIte]; exact ih (j + d) (by omega) (fun _ => by have := hf h; omega)
    · simp only [destIdx_p3, h, ↓reduceIte]; omega

private theorem destIdx_ge_p3 (L d fuel j : Nat) (hLj : L ≤ j) : destIdx_p3 L d fuel j = j - L := by
  cases fuel with | zero => simp [destIdx_p3, hLj] | succ _ => simp [destIdx_p3, show ¬ (j < L) by omega]

private theorem destIdx_reconstruct_p3 (W' : List Bool) (N L d fuel j : Nat)
    (hN : W'.length = N) (hd : 1 ≤ d) (hL : d + L ≤ N) (hper : W'.take L = (rotL d W').take L)
    (hj : j < N) (hf : j < L → L ≤ j + fuel) :
    W'[j]'(by rw [hN]; exact hj) = (W'.drop L)[destIdx_p3 L d fuel j]?.getD false := by
  induction fuel generalizing j with
  | zero =>
    have hLj : L ≤ j := by
      by_cases h : j < L
      · have := hf h
        omega
      · omega
    simp only [destIdx_p3, hLj, ↓reduceIte]
    have hlt_drop : j - L < (W'.drop L).length := by rw [List.length_drop, hN]; omega
    rw [List.getElem?_eq_getElem hlt_drop, Option.getD_some, List.getElem_drop]; congr 1; omega
  | succ fuel ih =>
    by_cases h : j < L
    · simp only [destIdx_p3, h, ↓reduceIte]
      have h1 : W'[j]'(by rw [hN]; exact hj) = (W'.take L)[j]'(by rw [List.length_take, hN]; omega) := by rw [List.getElem_take]
      have h2 : ((rotL d W').take L)[j]'(by rw [List.length_take, rotL_length, hN]; omega) =
          (rotL d W')[j]'(by rw [rotL_length, hN]; exact hj) := by rw [List.getElem_take]
      have h3 : (rotL d W')[j]'(by rw [rotL_length, hN]; exact hj) =
          W'[(d + j) % W'.length]'(Nat.mod_lt _ (by rw [hN]; omega)) := rotL_getElem d W' j (by rw [rotL_length, hN]; exact hj)
      have hmod : (j + d) % W'.length = j + d := by rw [hN]; exact Nat.mod_eq_of_lt (by omega)
      have heq_take : W'[j]'(by rw [hN]; exact hj) = W'[j + d]'(by rw [hN]; omega) := by
        rw [h1]
        have ht : (W'.take L)[j]'(by rw [List.length_take, hN]; omega) = ((rotL d W').take L)[j]'(by rw [List.length_take, rotL_length, hN]; omega) := by congr 1
        rw [ht, h2, h3, Nat.add_comm d j]; congr 1
      rw [heq_take]; exact ih (j + d) (by omega) (fun _ => by have := hf h; omega)
    · simp only [destIdx_p3, h, ↓reduceIte]
      have hlt_drop : j - L < (W'.drop L).length := by rw [List.length_drop, hN]; omega
      rw [List.getElem?_eq_getElem hlt_drop, Option.getD_some, List.getElem_drop]; congr 1; omega

private def reconstructPairWord_p3 (N L : Nat) (p : Nat × Nat) (x : List Bool) : List Bool :=
  let diff := p.2 - p.1
  let d := if 2 * diff ≤ N then diff else N - diff
  let s := if 2 * diff ≤ N then p.1 else p.2
  let s' := (N - s % N) % N
  rotL s' ((List.range N).map fun j => x[destIdx_p3 L d L j]?.getD false)

private theorem dup_imp_reconstruct_p3 (W : List Bool) (N L : Nat)
    (hN : W.length = N) (_hL1 : 1 ≤ L) (h2L : 2 * L ≤ N) (hlt : cycComplexity W L < N) :
    ∃ p ∈ upperPairs_p3 N, ∃ x ∈ allBoolLists (N - L), W = reconstructPairWord_p3 N L p x ∧
      (let d := if 2 * (p.2 - p.1) ≤ N then p.2 - p.1 else N - (p.2 - p.1); 1 ≤ d ∧ d + L ≤ N) := by
  have hlt' : cycComplexity W L < W.length := by rw [hN]; exact hlt
  obtain ⟨t1, t2, ht12, ht2N, hwin⟩ := cycComplexity_lt_imp_dup W L hlt'
  rw [hN] at ht2N
  have hp_mem : (t1, t2) ∈ upperPairs_p3 N := (mem_upperPairs_iff_p3 N t1 t2).mpr ⟨ht12, ht2N⟩
  let diff := t2 - t1; let d := if 2 * diff ≤ N then diff else N - diff
  let s := if 2 * diff ≤ N then t1 else t2; let W' := rotL s W; let x := W'.drop L
  have hd1 : 1 ≤ d := by dsimp [d, diff]; by_cases h : 2 * (t2 - t1) ≤ N <;> simp only [h, ↓reduceIte] <;> omega
  have hdL : d + L ≤ N := by dsimp [d, diff]; by_cases h : 2 * (t2 - t1) ≤ N <;> simp only [h, ↓reduceIte] <;> omega
  have hW'_len : W'.length = N := by rw [rotL_length, hN]
  have hx_mem : x ∈ allBoolLists (N - L) := (allBoolLists_mem_iff (N - L) x).mpr (by dsimp [x]; rw [List.length_drop, hW'_len])
  have hper : W'.take L = (rotL d W').take L := by
    have hwin1 : cyclicWindow W L t1 = (rotL t1 W).take L := rfl
    have hwin2 : cyclicWindow W L t2 = (rotL t2 W).take L := rfl
    rw [hwin1, hwin2] at hwin; dsimp [W']; rw [rotL_add, ← rotL_mod (s + d) W]
    by_cases h : 2 * diff ≤ N
    · have hs : s = t1 := if_pos h; have hd : d = t2 - t1 := if_pos h
      have hsd : (s + d) % W.length = t2 := by rw [hs, hd, show t1 + (t2 - t1) = t2 by omega, hN]; exact Nat.mod_eq_of_lt ht2N
      rw [hsd, hs, hwin]
    · have hs : s = t2 := if_neg h; have hd : d = N - (t2 - t1) := if_neg h
      have hsd : (s + d) % W.length = t1 := by rw [hs, hd, hN, show t2 + (N - (t2 - t1)) = t1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsd, hs, hwin]
  have hW'_eq : W' = (List.range N).map fun j => x[destIdx_p3 L d L j]?.getD false := by
    apply List.ext_getElem
    · rw [hW'_len, List.length_map, List.length_range]
    · intro j hj1 _; rw [hW'_len] at hj1; rw [List.getElem_map, List.getElem_range]
      exact destIdx_reconstruct_p3 W' N L d L j hW'_len hd1 hdL hper hj1 (fun _ => by omega)
  have hW_inv : W = rotL ((N - s % N) % N) W' := by
    let s' := (N - s % N) % N
    have hmod : (s + s') % W.length = 0 := by
      have hdiv := Nat.div_add_mod s N; have hmod_lt := Nat.mod_lt s (by omega : 0 < N)
      by_cases hs0 : s % N = 0
      · have hs' : s' = 0 := by dsimp [s']; rw [hs0]; simp
        rw [hN, hs', Nat.add_zero]; exact hs0
      · have hs' : s' = N - s % N := by dsimp [s']; exact Nat.mod_eq_of_lt (by omega)
        rw [hN, hs']
        have hdm : s + (N - s % N) = (s / N + 1) * N := by rw [Nat.mul_comm (s / N + 1) N, Nat.mul_add, Nat.mul_one]; omega
        rw [hdm, Nat.mul_mod_left]
    dsimp [W']; rw [rotL_add, ← rotL_mod (s + s') W, hmod, rotL_zero]
  refine ⟨(t1, t2), hp_mem, x, hx_mem, ?_, ⟨hd1, hdL⟩⟩
  dsimp [reconstructPairWord_p3, d, s, diff]; rw [← hW'_eq, ← hW_inv]

private def weightedSum_p3 : List Nat → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | m :: ms, b :: bs => (if b then m else 0) + weightedSum_p3 ms bs

private theorem weighted_count_prod_le_p3 (ms : List Nat) (a b : Nat) :
    ∀ r : Nat, ((allBoolLists ms.length).filter fun x => decide (weightedSum_p3 ms x = r)).length *
        a ^ r * b ^ (ms.sum - r) ≤ natProd_p3 (ms.map fun m => a ^ m + b ^ m) := by
  induction ms with
  | nil => intro r; cases r <;> simp [allBoolLists, weightedSum_p3, natProd_p3]
  | cons m ms ih =>
    intro r; simp only [List.length_cons, List.sum_cons, List.map_cons, natProd_p3]
    have hall : allBoolLists (ms.length + 1) = (allBoolLists ms.length).map (false :: ·) ++ (allBoolLists ms.length).map (true :: ·) := rfl
    rw [hall, List.filter_append, List.length_append, list_filter_map_len_p3, list_filter_map_len_p3]
    have hF_eq : ((allBoolLists ms.length).filter fun x => decide (weightedSum_p3 (m :: ms) (false :: x) = r)).length =
        ((allBoolLists ms.length).filter fun x => decide (weightedSum_p3 ms x = r)).length := by
      congr 1; apply List.filter_congr; intro x _; simp [weightedSum_p3]
    have hT_eq : ((allBoolLists ms.length).filter fun x => decide (weightedSum_p3 (m :: ms) (true :: x) = r)).length =
        if m ≤ r then ((allBoolLists ms.length).filter fun x => decide (weightedSum_p3 ms x = r - m)).length else 0 := by
      by_cases hmr : m ≤ r
      · simp only [hmr, ↓reduceIte]; congr 1; apply List.filter_congr; intro x _; simp only [weightedSum_p3, ↓reduceIte, decide_eq_decide]; omega
      · simp only [hmr, ↓reduceIte]; rw [List.length_eq_zero]; apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx; simp only [List.mem_filter, weightedSum_p3, ↓reduceIte, decide_eq_true_eq] at hx; omega
    rw [hF_eq, hT_eq]
    let c0 := ((allBoolLists ms.length).filter fun x => decide (weightedSum_p3 ms x = r)).length
    have hb_term : c0 * a ^ r * b ^ (m + ms.sum - r) ≤ b ^ m * natProd_p3 (ms.map fun x => a ^ x + b ^ x) := by
      by_cases hr_le : r ≤ ms.sum
      · rw [show m + ms.sum - r = m + (ms.sum - r) by omega, Nat.pow_add]
        calc c0 * a ^ r * (b ^ m * b ^ (ms.sum - r)) = b ^ m * (c0 * a ^ r * b ^ (ms.sum - r)) := by ac_rfl
          _ ≤ b ^ m * natProd_p3 (ms.map fun x => a ^ x + b ^ x) := Nat.mul_le_mul_left _ (ih r)
      · have hc0_zero : c0 = 0 := by
          dsimp [c0]; rw [List.length_eq_zero]; apply List.eq_nil_iff_forall_not_mem.mpr; intro x hx
          simp only [List.mem_filter, decide_eq_true_eq] at hx
          have hws_le : ∀ (ls : List Nat) (bs : List Bool), weightedSum_p3 ls bs ≤ ls.sum := by
            intro ls bs; induction ls generalizing bs with
            | nil => simp [weightedSum_p3]
            | cons u us ihu => cases bs with | nil => simp [weightedSum_p3] | cons v vs => simp only [weightedSum_p3, List.sum_cons]; have := ihu vs; cases v <;> simp <;> omega
          have := hws_le ms x; omega
        rw [hc0_zero]; simp
    have ha_term : (if m ≤ r then ((allBoolLists ms.length).filter fun x => decide (weightedSum_p3 ms x = r - m)).length else 0) *
        a ^ r * b ^ (m + ms.sum - r) ≤ a ^ m * natProd_p3 (ms.map fun x => a ^ x + b ^ x) := by
      by_cases hmr : m ≤ r
      · simp only [hmr, ↓reduceIte]; rw [show m + ms.sum - r = ms.sum - (r - m) by omega]
        conv => lhs; arg 1; arg 2; rw [show r = m + (r - m) by omega, Nat.pow_add]
        calc ((allBoolLists ms.length).filter fun x => decide (weightedSum_p3 ms x = r - m)).length * (a ^ m * a ^ (r - m)) * b ^ (ms.sum - (r - m))
            = a ^ m * (((allBoolLists ms.length).filter fun x => decide (weightedSum_p3 ms x = r - m)).length * a ^ (r - m) * b ^ (ms.sum - (r - m))) := by ac_rfl
          _ ≤ a ^ m * natProd_p3 (ms.map fun x => a ^ x + b ^ x) := Nat.mul_le_mul_left _ (ih (r - m))
      · simp [hmr]
    rw [Nat.add_mul _ _ (a ^ r), Nat.add_mul _ _ (b ^ (m + ms.sum - r))]
    calc c0 * a ^ r * b ^ (m + ms.sum - r) +
          (if m ≤ r then ((allBoolLists ms.length).filter fun x => decide (weightedSum_p3 ms x = r - m)).length else 0) * a ^ r * b ^ (m + ms.sum - r)
        ≤ b ^ m * natProd_p3 (ms.map fun x => a ^ x + b ^ x) + a ^ m * natProd_p3 (ms.map fun x => a ^ x + b ^ x) := Nat.add_le_add hb_term ha_term
      _ = (a ^ m + b ^ m) * natProd_p3 (ms.map fun x => a ^ x + b ^ x) := by rw [Nat.add_mul, Nat.add_comm]

private theorem ones_map_dest_eq_weightedSum_p3 (N K : Nat) (f : Nat → Nat) (hf : ∀ j < N, f j < K) (x : List Bool) :
    let ms := (List.range K).map fun q => ((List.range N).filter fun j => decide (f j = q)).length
    ms.sum = N ∧ ones ((List.range N).map fun j => x[f j]?.getD false) = weightedSum_p3 ms x := by
  intro ms
  have hfilt_snoc : ∀ {α : Type _} (xs : List α) (y : α) (p : α → Bool), (xs ++ [y]).filter p = xs.filter p ++ if p y then [y] else [] := by
    intro α xs y p; rw [List.filter_append]; cases hy : p y <;> simp [List.filter, hy]
  have hite_add : ∀ (K' q0 : Nat) (g : Nat → Nat), q0 < K' →
      ((List.range K').map fun q => g q + if q = q0 then 1 else 0).sum = ((List.range K').map g).sum + 1 := by
    intro K' q0 g hq0; induction K' with
    | zero => omega
    | succ K' ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton, nat_sum_append_p3, List.sum_cons, List.sum_nil, Nat.add_zero]
      by_cases hq : q0 < K'
      · simp only [show ¬ (K' = q0) by omega, ↓reduceIte, Nat.add_zero]; rw [ih hq]; omega
      · have heq : K' = q0 := by omega
        subst heq
        have hsame : ((List.range K').map fun q => g q + if q = K' then 1 else 0) = (List.range K').map g :=
          List.map_congr_left fun q hqm => by have := List.mem_range.mp hqm; simp [show ¬ (q = K') by omega]
        rw [hsame]; simp only [↓reduceIte]; omega
  have hsum_ms : ms.sum = N := by
    dsimp [ms]; induction N with
    | zero =>
      have hzero : ((List.range K).map fun q => ((List.range 0).filter fun j => decide (f j = q)).length) = (List.range K).map fun _ => 0 := rfl
      rw [hzero, list_sum_map_const_nat_p3]; simp
    | succ N ih =>
      have hfN := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
      have hstep : ((List.range K).map fun q => ((List.range (N + 1)).filter fun j => decide (f j = q)).length) =
          ((List.range K).map fun q => ((List.range N).filter fun j => decide (f j = q)).length + if q = f N then 1 else 0) := by
        apply List.map_congr_left; intro q _; rw [List.range_succ, hfilt_snoc, List.length_append]
        by_cases hfq : f N = q
        · rw [decide_eq_true hfq, if_pos rfl, if_pos hfq.symm, List.length_singleton]
        · have hdec : decide (f N = q) = false := by
            cases hd : decide (f N = q)
            · rfl
            · exact absurd (of_decide_eq_true hd) hfq
          rw [hdec, if_neg Bool.false_ne_true, if_neg (fun h => hfq h.symm), List.length_nil]
      rw [hstep, hite_add K (f N) _ (hf N (Nat.lt_succ_self N)), hfN]
  have hones_eq : ones ((List.range N).map fun j => x[f j]?.getD false) = weightedSum_p3 ms x := by
    have hws_sum : ∀ (K' : Nat) (g : Nat → Nat),
        weightedSum_p3 ((List.range K').map g) x = ((List.range K').map fun q => if x[q]?.getD false then g q else 0).sum := by
      intro K' g; induction K' generalizing x g with
      | zero => simp [weightedSum_p3]
      | succ K' ih =>
        have hr0 : List.range (K' + 1) = 0 :: (List.range K').map (· + 1) := List.ext_getElem (by simp) (fun i _ _ => by cases i <;> simp)
        rw [hr0, List.map_cons, List.map_cons, List.sum_cons]
        cases x with
        | nil => simp only [weightedSum_p3, List.getElem?_nil, Option.getD_none, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rw [list_sum_map_const_nat_p3]; simp
        | cons b bs =>
          simp only [weightedSum_p3, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
          have hih := ih bs (fun q => g (q + 1)); rw [List.map_map]
          have hc1 : (g ∘ (· + 1)) = (fun q => g (q + 1)) := rfl
          have hc2 : ((fun q => if (b :: bs)[q]?.getD false = true then g q else 0) ∘ (· + 1)) =
              (fun q => if bs[q]?.getD false = true then g (q + 1) else 0) := by funext q; simp only [Function.comp_def, List.getElem?_cons_succ]
          rw [hc1, hih, List.map_map, hc2]
    rw [hws_sum]; dsimp [ms]; clear hsum_ms ms hws_sum
    induction N with
    | zero =>
      simp only [List.range_zero, List.map_nil, ones]
      have hzero : ((List.range K).map fun q => if x[q]?.getD false = true then (([] : List Nat).filter fun j => decide (f j = q)).length else 0) =
          (List.range K).map fun _ => 0 := List.map_congr_left fun q _ => by simp [List.filter]
      rw [hzero, list_sum_map_const_nat_p3]; simp
    | succ N ih =>
      have hfN := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
      conv => lhs; rw [List.range_succ, List.map_append, List.map_singleton, ones_append]
      have hsingle : ones [x[f N]?.getD false] = if x[f N]?.getD false then 1 else 0 := by cases x[f N]?.getD false <;> rfl
      rw [hsingle, hfN]
      have hstep : ((List.range K).map fun q => if x[q]?.getD false then ((List.range (N + 1)).filter fun j => decide (f j = q)).length else 0) =
          ((List.range K).map fun q => (if x[q]?.getD false then ((List.range N).filter fun j => decide (f j = q)).length else 0) +
            if q = f N then (if x[f N]?.getD false then 1 else 0) else 0) := by
        apply List.map_congr_left; intro q _; rw [List.range_succ, hfilt_snoc, List.length_append]
        by_cases hfq : f N = q
        · rw [hfq.symm, decide_eq_true rfl, if_pos rfl, if_pos rfl]; cases x[f N]?.getD false <;> simp
        · have hdec : decide (f N = q) = false := by
            cases hd : decide (f N = q)
            · rfl
            · exact absurd (of_decide_eq_true hd) hfq
          have hne : ¬ (q = f N) := fun h => hfq h.symm
          simp only [hdec, Bool.false_eq_true, ↓reduceIte, hne, List.length_nil, Nat.add_zero]
      rw [hstep]
      by_cases hxN : x[f N]?.getD false
      · simp only [hxN, ↓reduceIte]; exact (hite_add K (f N) _ (hf N (Nat.lt_succ_self N))).symm
      · simp only [hxN, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; congr 1; apply List.map_congr_left; intro q _; simp
  exact ⟨hsum_ms, hones_eq⟩

private theorem prod_pow_add_le_p3 (ms : List Nat) (N r M : Nat) (hr : r ≤ N) (hM : M = Nat.max r (N - r))
    (hpos : ∀ m ∈ ms, 1 ≤ m) :
    natProd_p3 (ms.map fun m => r ^ m + (N - r) ^ m) ≤ N ^ ms.length * M ^ (ms.sum - ms.length) := by
  induction ms with
  | nil => simp [natProd_p3]
  | cons m ms ih =>
    have hm1 : 1 ≤ m := hpos m (List.mem_cons_self _ _)
    have hms1 : ∀ u ∈ ms, 1 ≤ u := fun u hu => hpos u (List.mem_cons_of_mem _ hu)
    have hms_le : ms.length ≤ ms.sum := by
      clear ih hpos hm1; induction ms with
      | nil => simp
      | cons u us ihu => simp only [List.length_cons, List.sum_cons]; have := hms1 u (by simp); have := ihu (fun z hz => hms1 z (by simp [hz])); omega
    have hrM : r ≤ M := by rw [hM]; exact Nat.le_max_left _ _
    have hnrM : N - r ≤ M := by rw [hM]; exact Nat.le_max_right _ _
    have hsingle : r ^ m + (N - r) ^ m ≤ N * M ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      conv => lhs; arg 1; rw [hm_eq, Nat.pow_succ, Nat.mul_comm _ r]
      conv => lhs; arg 2; rw [hm_eq, Nat.pow_succ, Nat.mul_comm _ (N - r)]
      have h1 : r * r ^ (m - 1) ≤ r * M ^ (m - 1) := Nat.mul_le_mul_left r (Nat.pow_le_pow_left hrM _)
      have h2 : (N - r) * (N - r) ^ (m - 1) ≤ (N - r) * M ^ (m - 1) := Nat.mul_le_mul_left (N - r) (Nat.pow_le_pow_left hnrM _)
      have hadd := Nat.add_le_add h1 h2; rwa [← Nat.add_mul, Nat.add_sub_of_le hr] at hadd
    simp only [List.map_cons, natProd_p3, List.length_cons, List.sum_cons]
    rw [show m + ms.sum - (ms.length + 1) = (m - 1) + (ms.sum - ms.length) by omega, Nat.pow_succ N ms.length, Nat.pow_add M (m - 1) (ms.sum - ms.length)]
    calc (r ^ m + (N - r) ^ m) * natProd_p3 (ms.map fun x => r ^ x + (N - r) ^ x)
        ≤ (N * M ^ (m - 1)) * (N ^ ms.length * M ^ (ms.sum - ms.length)) := Nat.mul_le_mul hsingle (ih hms1)
      _ = N ^ ms.length * N * (M ^ (m - 1) * M ^ (ms.sum - ms.length)) := by ac_rfl

private theorem binomW_unimodal_peak_p3 (N r : Nat) (_hN : 2 ≤ N) (_hr : 1 ≤ r) (hrN : r < N) :
    N ^ N ≤ (N + 1) * binomW_p3 N r (N - r) r := by
  let Q0 := N - r
  have hD_eq : r + Q0 = N := by dsimp [Q0]; omega
  have hQ0_pos : 1 ≤ Q0 := by dsimp [Q0]; omega
  have hstep_rel : ∀ s < N, (s + 1) * Q0 * binomW_p3 N r Q0 (s + 1) = (N - s) * r * binomW_p3 N r Q0 s := by
    intro s hsN; unfold binomW_p3
    have h1 := binCoeff_step_p3 N s hsN
    have hpP : r ^ (s + 1) = r * r ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpQ : Q0 ^ (N - s) = Q0 * Q0 ^ (N - (s + 1)) := by
      conv => lhs; rw [show N - s = (N - (s + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    calc (s + 1) * Q0 * (binCoeff N (s + 1) * r ^ (s + 1) * Q0 ^ (N - (s + 1)))
        = ((s + 1) * binCoeff N (s + 1)) * r * r ^ s * (Q0 * Q0 ^ (N - (s + 1))) := by rw [hpP]; ac_rfl
      _ = ((N - s) * binCoeff N s) * r * r ^ s * Q0 ^ (N - s) := by rw [h1, ← hpQ]
      _ = (N - s) * r * (binCoeff N s * r ^ s * Q0 ^ (N - s)) := by ac_rfl
  have hinc : ∀ s < r, binomW_p3 N r Q0 s ≤ binomW_p3 N r Q0 (s + 1) := by
    intro s hsr
    have hcmp : (s + 1) * Q0 ≤ (N - s) * r := by
      have e1 : (s + 1) * N = (s + 1) * r + (s + 1) * Q0 := by rw [← hD_eq, Nat.mul_add]
      have e2 : (N + 1) * r = (s + 1) * r + (N - s) * r := by rw [← Nat.add_mul]; congr 1; omega
      have h1 : (s + 1) * N ≤ r * N := Nat.mul_le_mul_right N (by omega)
      have h2 : r * N ≤ (N + 1) * r := by rw [Nat.mul_comm r N, Nat.add_mul, Nat.one_mul]; omega
      omega
    have hmul : (s + 1) * Q0 * binomW_p3 N r Q0 s ≤ (s + 1) * Q0 * binomW_p3 N r Q0 (s + 1) := by
      rw [hstep_rel s (by omega)]; exact Nat.mul_le_mul_right _ hcmp
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) hQ0_pos)
  have hdec : ∀ s, r ≤ s → s < N → binomW_p3 N r Q0 (s + 1) ≤ binomW_p3 N r Q0 s := by
    intro s hge hsN
    have hcmp : (N - s) * r ≤ (s + 1) * Q0 := by
      have e1 : (s + 1) * N = (s + 1) * r + (s + 1) * Q0 := by rw [← hD_eq, Nat.mul_add]
      have e2 : (N + 1) * r = (s + 1) * r + (N - s) * r := by rw [← Nat.add_mul]; congr 1; omega
      have h1 : (N + 1) * r < (r + 1) * N := by rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm N r]; omega
      have h2 : (r + 1) * N ≤ (s + 1) * N := Nat.mul_le_mul_right N (by omega)
      omega
    have hmul : (s + 1) * Q0 * binomW_p3 N r Q0 (s + 1) ≤ (s + 1) * Q0 * binomW_p3 N r Q0 s := by
      rw [hstep_rel s hsN]; exact Nat.mul_le_mul_right _ hcmp
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) hQ0_pos)
  have hmode : ∀ s ≤ N, binomW_p3 N r Q0 s ≤ binomW_p3 N r Q0 r := by
    intro s hsN; by_cases hle : s ≤ r
    · suffices ∀ d ≤ r, binomW_p3 N r Q0 (r - d) ≤ binomW_p3 N r Q0 r by simpa [show r - (r - s) = s by omega] using this (r - s) (by omega)
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih => intro hd; exact Nat.le_trans (by simpa [show r - (d + 1) + 1 = r - d by omega] using hinc (r - (d + 1)) (by omega)) (ih (by omega))
    · suffices ∀ d, r + d ≤ N → binomW_p3 N r Q0 (r + d) ≤ binomW_p3 N r Q0 r by simpa [show r + (s - r) = s by omega] using this (s - r) (by omega)
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih => intro hd; exact Nat.le_trans (hdec (r + d) (by omega) (by omega)) (ih (by omega))
  have hsum_nat : ((List.range (N + 1)).map (binomW_p3 N r Q0)).sum = N ^ N := by
    have hI := (binomW_central_moments_p3 N r Q0).1
    rw [← int_sum_map_natCast_p3] at hI
    have hDcast : ((r : Int) + (Q0 : Int)) ^ N = ((N ^ N : Nat) : Int) := by rw [show (r : Int) + (Q0 : Int) = (N : Int) by omega]; exact_mod_cast rfl
    rw [hDcast] at hI; exact_mod_cast hI
  rw [← hsum_nat]
  have hle := list_sum_map_le_nat_p3 (List.range (N + 1)) (binomW_p3 N r Q0) (fun _ => binomW_p3 N r Q0 r)
    (fun s hs => hmode s (by have := List.mem_range.mp hs; omega))
  rwa [list_sum_map_const_nat_p3, List.length_range] at hle

/-- Fixed-weight counting bound on cyclic complexity drops (`cde_counting_bound_r`). -/
theorem cde_counting_bound_r (N r L : Nat) (hL : 1 ≤ L) (h2L : 2 * L ≤ N) (hr : 1 ≤ r) (hrN : r < N) :
    let badR := (allBoolLists N).filter fun W => decide (ones W = r ∧ cycComplexity W L < N)
    let M := Nat.max r (N - r)
    badR.Nodup ∧ (∀ W, W ∈ badR ↔ W.length = N ∧ ones W = r ∧ cycComplexity W L < N) ∧
      badR.length * N ^ L ≤ (N * (N - 1) / 2) * (N + 1) * binCoeff N r * M ^ L := by
  intro badR M
  have hnd : badR.Nodup := (allBoolLists_nodup N).filter _
  have hmem : ∀ W, W ∈ badR ↔ W.length = N ∧ ones W = r ∧ cycComplexity W L < N := by
    intro W; simp only [badR, List.mem_filter, allBoolLists_mem_iff, decide_eq_true_eq]
  let pairDiff : Nat × Nat → Nat := fun p => if 2 * (p.2 - p.1) ≤ N then p.2 - p.1 else N - (p.2 - p.1)
  let pairBucket : Nat × Nat → List (List Bool) := fun p =>
    if 1 ≤ pairDiff p ∧ pairDiff p + L ≤ N then
      ((allBoolLists (N - L)).filter fun x => decide (ones (reconstructPairWord_p3 N L p x) = r)).map (reconstructPairWord_p3 N L p)
    else []
  let cand := (upperPairs_p3 N).flatMap pairBucket
  have hsub : ∀ W ∈ badR, W ∈ cand := by
    intro W hW; obtain ⟨hWN, hWr, hWcyc⟩ := (hmem W).mp hW
    obtain ⟨p, hp, x, hx, hWeq, hd⟩ := dup_imp_reconstruct_p3 W N L hWN hL h2L hWcyc
    apply List.mem_flatMap.mpr; refine ⟨p, hp, ?_⟩
    dsimp [pairBucket]; rw [if_pos hd]
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by rw [← hWeq]; exact decide_eq_true hWr⟩, hWeq.symm⟩
  have hle_cand := nodup_length_le_of_subset_p3 badR cand hnd hsub
  have hbucket_le : ∀ p ∈ upperPairs_p3 N, (pairBucket p).length * N ^ L ≤ (N + 1) * binCoeff N r * M ^ L := by
    intro p _; dsimp [pairBucket]
    by_cases hd : 1 ≤ pairDiff p ∧ pairDiff p + L ≤ N
    · rw [if_pos hd, List.length_map]
      let d := pairDiff p; let K := N - L
      let ms := (List.range K).map fun q => ((List.range N).filter fun j => decide (destIdx_p3 L d L j = q)).length
      have hfK : ∀ j < N, destIdx_p3 L d L j < K := fun j hj => destIdx_lt_p3 N L d L j hd.1 hd.2 hj (fun _ => by omega)
      have hms_len : ms.length = K := by simp [ms]
      have hms_sum : ms.sum = N := (ones_map_dest_eq_weightedSum_p3 N K (destIdx_p3 L d L) hfK []).1
      have hms_pos : ∀ m ∈ ms, 1 ≤ m := by
        intro m hm; rcases List.mem_map.mp hm with ⟨q, hq_mem, rfl⟩; have hqK := List.mem_range.mp hq_mem
        have hmem_Lq : L + q ∈ (List.range N).filter fun j => decide (destIdx_p3 L d L j = q) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by rw [destIdx_ge_p3 L d L (L + q) (by omega)]; exact decide_eq_true (by omega)⟩
        exact List.length_pos_of_mem hmem_Lq
      have hfilt_eq : ((allBoolLists K).filter fun x => decide (ones (reconstructPairWord_p3 N L p x) = r)) =
          (allBoolLists ms.length).filter fun x => decide (weightedSum_p3 ms x = r) := by
        rw [hms_len]; apply List.filter_congr; intro x _; dsimp [reconstructPairWord_p3]
        change decide (ones (rotL ((N - (if 2 * (p.2 - p.1) ≤ N then p.1 else p.2) % N) % N)
          ((List.range N).map fun j => x[destIdx_p3 L d L j]?.getD false)) = r) = decide (weightedSum_p3 ms x = r)
        rw [ones_rotL, (ones_map_dest_eq_weightedSum_p3 N K (destIdx_p3 L d L) hfK x).2]
      rw [hfilt_eq]
      have hwc := weighted_count_prod_le_p3 ms r (N - r) r; rw [hms_sum] at hwc
      have hprod := prod_pow_add_le_p3 ms N r M (Nat.le_of_lt hrN) rfl hms_pos; rw [hms_len, hms_sum, show N - K = L by omega] at hprod
      have hcomb := Nat.le_trans hwc hprod
      have hpeak : N ^ N ≤ (N + 1) * binCoeff N r * r ^ r * (N - r) ^ (N - r) := by
        have := binomW_unimodal_peak_p3 N r (by omega) hr hrN; unfold binomW_p3 at this
        have e : (N + 1) * (binCoeff N r * r ^ r * (N - r) ^ (N - r)) = (N + 1) * binCoeff N r * r ^ r * (N - r) ^ (N - r) := by ac_rfl
        omega
      have hN_split : N ^ N = N ^ K * N ^ L := by rw [← Nat.pow_add, show K + L = N by omega]
      have hmul : (((allBoolLists ms.length).filter fun x => decide (weightedSum_p3 ms x = r)).length * N ^ L) * N ^ N ≤
          ((N + 1) * binCoeff N r * M ^ L) * N ^ N := by
        let cnt := ((allBoolLists ms.length).filter fun x => decide (weightedSum_p3 ms x = r)).length
        calc (cnt * N ^ L) * N ^ N ≤ (cnt * N ^ L) * ((N + 1) * binCoeff N r * r ^ r * (N - r) ^ (N - r)) := Nat.mul_le_mul_left _ hpeak
          _ = ((N + 1) * binCoeff N r * N ^ L) * (cnt * r ^ r * (N - r) ^ (N - r)) := by ac_rfl
          _ ≤ ((N + 1) * binCoeff N r * N ^ L) * (N ^ K * M ^ L) := Nat.mul_le_mul_left _ hcomb
          _ = ((N + 1) * binCoeff N r * M ^ L) * (N ^ K * N ^ L) := by ac_rfl
          _ = ((N + 1) * binCoeff N r * M ^ L) * N ^ N := by rw [hN_split]
      rw [Nat.mul_comm _ (N ^ N)] at hmul; conv at hmul => rhs; rw [Nat.mul_comm _ (N ^ N)]
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
    · rw [if_neg hd]; simp
  have hcand_len : cand.length * N ^ L ≤ (N * (N - 1) / 2) * (N + 1) * binCoeff N r * M ^ L := by
    have hsum_fm : ∀ (xs : List (Nat × Nat)) (B : Nat), (∀ p ∈ xs, (pairBucket p).length * N ^ L ≤ B) →
        (xs.flatMap pairBucket).length * N ^ L ≤ xs.length * B := by
      intro xs B hB; induction xs with
      | nil => simp
      | cons p ps ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]
        have h1 := hB p (by simp); have h2 := ih (fun z hz => hB z (by simp [hz])); rw [Nat.one_mul]; omega
    have h1 := hsum_fm (upperPairs_p3 N) ((N + 1) * binCoeff N r * M ^ L) hbucket_le
    rw [upperPairs_length_p3] at h1; simpa only [Nat.mul_assoc] using h1
  exact ⟨hnd, hmem, Nat.le_trans (Nat.mul_le_mul_right (N ^ L) hle_cand) hcand_len⟩

/-- Single-block 4th-moment Paley–Zygmund small-deviation bound on `[1/4, 3/4]` (`M = 11 * Δ^2`):
    at most `11/12` of the binomial mass `N^M` stays inside `|N*s - M*r| ≤ N*Δ`. -/
private theorem binomW_small_dev_block_p3 (N r Δ : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hbal_lo : N ≤ 4 * r) (hbal_hi : 4 * r ≤ 3 * N) (hΔ : 1 ≤ Δ) :
    let M := 11 * Δ ^ 2
    let inB : Nat → Bool := fun s => decide (M * r ≤ N * s + N * Δ ∧ N * s ≤ M * r + N * Δ)
    12 * (((List.range (M + 1)).filter inB).map (binomW_p3 M r (N - r))).sum ≤ 11 * N ^ M := by
  intro M inB
  let P := r; let Q0 := N - r
  have hD_eq : P + Q0 = N := by dsimp [P, Q0]; omega
  have hQ0_pos : 1 ≤ Q0 := by dsimp [Q0]; omega
  have hM_pos : 1 ≤ M := by
    have hΔ2 : 1 ≤ Δ ^ 2 := Nat.pow_pos (by omega)
    dsimp [M]; omega
  let DI : Int := (P : Int) + (Q0 : Int)
  have hDI_eq : DI = (N : Int) := by dsimp [DI, P, Q0]; omega
  let y : Nat → Int := fun s => DI * (s : Int) - (M : Int) * (P : Int)
  let T : Int := (N : Int) * (Δ : Int)
  have hPQ_bd := band_quarter_PQ_p3 P Q0 (by dsimp [P, Q0]; omega) (by dsimp [P, Q0]; omega)
  have h3N2_le_16PQ : 3 * (N : Int) ^ 2 ≤ 16 * (P : Int) * (Q0 : Int) := by
    have h1 := hPQ_bd.1
    have hDI' : (P : Int) + (Q0 : Int) = (N : Int) := hDI_eq
    rwa [hDI'] at h1
  have h6PQ : DI ^ 2 ≤ 6 * (P : Int) * (Q0 : Int) := hPQ_bd.2
  obtain ⟨hm0, _, hm2, hm4⟩ := binomW_central_moments_p3 M P Q0
  let V : Int := (M : Int) * (P : Int) * (Q0 : Int)
  have hV_pos : 0 < V := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have hDM_pos : 0 < DI ^ M := by rw [hDI_eq]; exact int_pow_pos_p3 (by omega) M
  have h2T2_le_V : 2 * T ^ 2 ≤ V := by
    have hT2 : T ^ 2 = (N : Int) ^ 2 * ((Δ : Int) ^ 2) := by
      dsimp [T]; rw [int_pow_two_p3, int_pow_two_p3, int_pow_two_p3]; ac_rfl
    have hM_cast : (M : Int) = 11 * ((Δ : Int) ^ 2) := by dsimp [M]; rw [Int.natCast_mul, Int.natCast_pow]; rfl
    have hΔ2_nn : (0 : Int) ≤ (Δ : Int) ^ 2 := by rw [int_pow_two_p3]; exact int_sq_nonneg_p3 (Δ : Int)
    have hmul := Int.mul_le_mul_of_nonneg_right h3N2_le_16PQ hΔ2_nn
    have hL : 3 * (N : Int) ^ 2 * (Δ : Int) ^ 2 = 3 * T ^ 2 := by rw [hT2]; ac_rfl
    have hPQ_nn : 0 ≤ (P : Int) * (Q0 : Int) * (Δ : Int) ^ 2 :=
      Int.mul_nonneg (Int.mul_nonneg (Int.ofNat_nonneg P) (Int.ofNat_nonneg Q0)) hΔ2_nn
    have hR1 : 16 * (P : Int) * (Q0 : Int) * (Δ : Int) ^ 2 = 16 * ((P : Int) * (Q0 : Int) * (Δ : Int) ^ 2) := by ac_rfl
    have hR2 : 3 * V = 33 * ((P : Int) * (Q0 : Int) * (Δ : Int) ^ 2) := by
      dsimp [V]; rw [hM_cast, show (33 : Int) = 3 * 11 by rfl]; ac_rfl
    omega
  let M4 := ((List.range (M + 1)).map (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 4)).sum
  have hM4_le : M4 ≤ 3 * V ^ 2 * DI ^ M := by
    have hM4_eq : M4 = V * ((3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) + DI ^ 2) * DI ^ M := hm4
    rw [hM4_eq]
    have hinner : (3 * (M : Int) - 6) * (P : Int) * (Q0 : Int) + DI ^ 2 ≤ 3 * V := by
      dsimp [V]; rw [Int.sub_mul, Int.sub_mul]
      have e1 : 3 * (M : Int) * (P : Int) * (Q0 : Int) = 3 * ((M : Int) * (P : Int) * (Q0 : Int)) := by ac_rfl
      omega
    have hfac := Int.mul_le_mul_of_nonneg_left hinner (Int.le_of_lt hV_pos)
    have hmul := Int.mul_le_mul_of_nonneg_right hfac (Int.le_of_lt hDM_pos)
    have hre : V * (3 * V) * DI ^ M = 3 * V ^ 2 * DI ^ M := by rw [int_pow_two_p3]; ac_rfl
    omega
  have hfilter_split : ∀ (l : List Nat) (p : Nat → Bool) (f : Nat → Int),
      (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (fun s => !(p s))).map f).sum := by
    intro l p f; induction l with
    | nil => simp
    | cons a rest ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases p a <;> simp [ih] <;> omega
  let lIn := (List.range (M + 1)).filter inB; let lOut := (List.range (M + 1)).filter (fun s => !(inB s))
  let W_in : Int := (lIn.map (fun s => (binomW_p3 M P Q0 s : Int))).sum
  let W_out : Int := (lOut.map (fun s => (binomW_p3 M P Q0 s : Int))).sum
  let S_in2 : Int := (lIn.map (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 2)).sum
  let S_out2 : Int := (lOut.map (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 2)).sum
  have hW_sum : W_in + W_out = DI ^ M := by have := hfilter_split (List.range (M + 1)) inB (fun s => (binomW_p3 M P Q0 s : Int)); dsimp [W_in, W_out, lIn, lOut, DI] at *; omega
  have hS2_sum : S_in2 + S_out2 = V * DI ^ M := by have := hfilter_split (List.range (M + 1)) inB (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 2); dsimp [S_in2, S_out2, lIn, lOut, y, DI, V] at *; omega
  have hW_out_nn : 0 ≤ W_out := list_sum_map_nonneg_int_p3 lOut _ (fun _ _ => Int.ofNat_nonneg _)
  have hW_in_le : W_in ≤ DI ^ M := by omega
  have hS_in2_le : S_in2 ≤ T ^ 2 * DI ^ M := by
    have hterm : ∀ s ∈ lIn, (binomW_p3 M P Q0 s : Int) * (y s) ^ 2 ≤ T ^ 2 * (binomW_p3 M P Q0 s : Int) := by
      intro s hs; have hin := decide_eq_true_eq.mp (List.mem_filter.mp hs).2
      have hy_lo : -T ≤ y s := by dsimp [y, T, P]; rw [hDI_eq]; omega
      have hy_hi : y s ≤ T := by dsimp [y, T, P]; rw [hDI_eq]; omega
      have hy2 : (y s) ^ 2 ≤ T ^ 2 := by
        have hfac : 0 ≤ (T - y s) * (T + y s) := Int.mul_nonneg (by omega) (by omega)
        have hexp : (T - y s) * (T + y s) = T ^ 2 - (y s) ^ 2 := by rw [int_pow_two_p3, int_pow_two_p3, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (y s) T]; omega
        omega
      rw [Int.mul_comm (T ^ 2)]; exact Int.mul_le_mul_of_nonneg_left hy2 (Int.ofNat_nonneg _)
    have hsum := list_sum_map_le_int_p3 lIn _ _ hterm; rw [list_sum_map_mul_left_int_p3] at hsum
    exact Int.le_trans hsum (Int.mul_le_mul_of_nonneg_left hW_in_le (by rw [int_pow_two_p3]; exact int_sq_nonneg_p3 T))
  have h2S_out2 : V * DI ^ M ≤ 2 * S_out2 := by
    have h1 : 2 * S_in2 ≤ 2 * (T ^ 2 * DI ^ M) := by omega
    have h2 : 2 * (T ^ 2 * DI ^ M) = (2 * T ^ 2) * DI ^ M := by ac_rfl
    have h3 : (2 * T ^ 2) * DI ^ M ≤ V * DI ^ M := Int.mul_le_mul_of_nonneg_right h2T2_le_V (Int.le_of_lt hDM_pos); omega
  have hM4_out_le : (lOut.map (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 4)).sum ≤ M4 := by
    have hsp := hfilter_split (List.range (M + 1)) inB (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 4)
    have hin_nn : 0 ≤ (lIn.map (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 4)).sum :=
      list_sum_map_nonneg_int_p3 lIn _ (fun s _ => Int.mul_nonneg (Int.ofNat_nonneg _) (by rw [int_pow_four_p3]; exact int_sq_nonneg_p3 _))
    dsimp [M4, lIn, lOut] at hsp hin_nn ⊢; omega
  have hcs : S_out2 ^ 2 ≤ W_out * (3 * V ^ 2 * DI ^ M) := by
    have h := weighted_cs_int_p3 lOut (fun s => (binomW_p3 M P Q0 s : Int)) (fun _ => 1) (fun s => (y s) ^ 2) (fun _ _ => Int.ofNat_nonneg _)
    have eL : lOut.map (fun s => (binomW_p3 M P Q0 s : Int) * 1 * (y s) ^ 2) = lOut.map (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 2) :=
      List.map_congr_left fun _ _ => by rw [Int.mul_one]
    have eR1 : lOut.map (fun s => (binomW_p3 M P Q0 s : Int) * (1 : Int) ^ 2) = lOut.map (fun s => (binomW_p3 M P Q0 s : Int)) :=
      List.map_congr_left fun _ _ => by rw [int_pow_two_p3, Int.mul_one, Int.mul_one]
    have eR2 : lOut.map (fun s => (binomW_p3 M P Q0 s : Int) * ((y s) ^ 2) ^ 2) = lOut.map (fun s => (binomW_p3 M P Q0 s : Int) * (y s) ^ 4) :=
      List.map_congr_left fun s _ => by rw [int_pow_two_p3 ((y s) ^ 2), int_pow_two_p3 (y s), int_pow_four_p3 (y s)]
    rw [eL, eR1, eR2] at h
    exact Int.le_trans h (Int.mul_le_mul_of_nonneg_left (Int.le_trans hM4_out_le hM4_le) hW_out_nn)
  have h12W_out : DI ^ M ≤ 12 * W_out := by
    have hVDM_pos : 0 < V * DI ^ M := Int.mul_pos hV_pos hDM_pos
    have hsq1 : (V * DI ^ M) ^ 2 ≤ (2 * S_out2) ^ 2 := by
      rw [int_pow_two_p3, int_pow_two_p3]
      exact Int.mul_le_mul h2S_out2 h2S_out2 (Int.le_of_lt hVDM_pos) (by omega)
    have hsq2 : (2 * S_out2) ^ 2 = 4 * S_out2 ^ 2 := by rw [int_pow_two_p3, int_pow_two_p3]; ac_rfl
    have hchain : (V ^ 2 * DI ^ M) * DI ^ M ≤ (V ^ 2 * DI ^ M) * (12 * W_out) := by
      have eL : (V ^ 2 * DI ^ M) * DI ^ M = (V * DI ^ M) ^ 2 := by rw [int_pow_two_p3, int_pow_two_p3]; ac_rfl
      have eR : (V ^ 2 * DI ^ M) * (12 * W_out) = 4 * (W_out * (3 * V ^ 2 * DI ^ M)) := by rw [show (12 : Int) = 4 * 3 by rfl]; ac_rfl
      rw [eL, eR]; omega
    exact Int.le_of_mul_le_mul_left hchain (Int.mul_pos (by rw [int_pow_two_p3]; exact Int.mul_pos hV_pos hV_pos) hDM_pos)
  have h12W_in : 12 * W_in ≤ 11 * DI ^ M := by omega
  have hW_in_cast : (((lIn.map (binomW_p3 M P Q0)).sum : Nat) : Int) = W_in := int_sum_map_natCast_p3 lIn (binomW_p3 M P Q0)
  have hD_cast : ((N ^ M : Nat) : Int) = DI ^ M := by rw [hDI_eq]; exact_mod_cast rfl
  have hfinal : ((12 * (lIn.map (binomW_p3 M P Q0)).sum : Nat) : Int) ≤ ((11 * N ^ M : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul, hW_in_cast, hD_cast]; exact h12W_in
  exact_mod_cast hfinal

private def repConcat_p3 : Nat → List (List Bool) → List (List Bool) → List (List Bool)
  | 0, _, T => T
  | k + 1, B, T => B.flatMap (fun u => (repConcat_p3 k B T).map (u ++ ·))

private def wWord_p3 (N r : Nat) (w : List Bool) : Nat := r ^ ones w * (N - r) ^ (w.length - ones w)

private theorem wWord_append_p3 (N r : Nat) (u v : List Bool) :
    wWord_p3 N r (u ++ v) = wWord_p3 N r u * wWord_p3 N r v := by
  unfold wWord_p3; have hu := ones_le_length u; have hv := ones_le_length v
  rw [ones_append, List.length_append, Nat.pow_add,
      show u.length + v.length - (ones u + ones v) = (u.length - ones u) + (v.length - ones v) by omega, Nat.pow_add]; ac_rfl

private theorem repConcat_wWord_sum_p3 (N r k : Nat) (B T : List (List Bool)) :
    ((repConcat_p3 k B T).map (wWord_p3 N r)).sum = (B.map (wWord_p3 N r)).sum ^ k * (T.map (wWord_p3 N r)).sum := by
  induction k with
  | zero => simp [repConcat_p3]
  | succ k ih =>
    simp only [repConcat_p3, sum_flatMap_nat_p3, List.map_map]
    have hmap : B.map (fun u => ((repConcat_p3 k B T).map (wWord_p3 N r ∘ (u ++ ·))).sum) =
        B.map (fun u => wWord_p3 N r u * ((repConcat_p3 k B T).map (wWord_p3 N r)).sum) := by
      apply List.map_congr_left; intro u _
      have heq : (repConcat_p3 k B T).map (wWord_p3 N r ∘ (u ++ ·)) = (repConcat_p3 k B T).map (fun v => wWord_p3 N r u * wWord_p3 N r v) :=
        List.map_congr_left fun v _ => wWord_append_p3 N r u v
      rw [heq, list_sum_map_mul_left_nat_p3]
    rw [hmap, ih]
    have hcomm : (B.map (fun u => wWord_p3 N r u * ((B.map (wWord_p3 N r)).sum ^ k * (T.map (wWord_p3 N r)).sum))).sum =
        ((B.map (wWord_p3 N r)).sum ^ k * (T.map (wWord_p3 N r)).sum) * (B.map (wWord_p3 N r)).sum := by
      rw [← list_sum_map_mul_left_nat_p3 ((B.map (wWord_p3 N r)).sum ^ k * (T.map (wWord_p3 N r)).sum) B]
      congr 1; apply List.map_congr_left; intro u _; exact Nat.mul_comm _ _
    rw [hcomm, Nat.pow_succ]; ac_rfl

private theorem mem_repConcat_p3 (k M R : Nat) (B T : List (List Bool)) (W : List Bool)
    (hlen : W.length = k * M + R) (hblk : ∀ j < k, (W.drop (j * M)).take M ∈ B) (htail : W.drop (k * M) ∈ T) :
    W ∈ repConcat_p3 k B T := by
  induction k generalizing W with
  | zero => simp only [Nat.zero_mul, List.drop_zero] at htail; simpa [repConcat_p3] using htail
  | succ k ih =>
    simp only [repConcat_p3, List.mem_flatMap, List.mem_map]
    refine ⟨W.take M, by simpa [Nat.zero_mul, List.drop_zero] using hblk 0 (by omega), W.drop M, ?_, List.take_append_drop M W⟩
    apply ih (W.drop M)
    · rw [List.length_drop, hlen, Nat.succ_mul]; omega
    · intro j hj; rw [List.drop_drop, show M + j * M = (j + 1) * M by rw [Nat.succ_mul, Nat.add_comm]]; exact hblk (j + 1) (by omega)
    · rw [List.drop_drop, show M + k * M = (k + 1) * M by rw [Nat.succ_mul, Nat.add_comm]]; exact htail

/-- **Generalized Small-Deviation Corridor Upper Bound (`small_deviation_corridor_bound_ab`)**:
    For ALL `N ≥ 2`, `1 ≤ r < N` in the widened band `[1/4, 3/4]` (`N ≤ 4 * r ∧ 4 * r ≤ 3 * N`), and `Δ ≥ 1`:
      `12^(N / (11 * Δ^2)) * |{W ∈ D_{N,r} : deficitMinus W ≤ Δ}| ≤ 11^(N / (11 * Δ^2)) * (N + 1) * binCoeff N r`. -/
theorem small_deviation_corridor_bound_ab (N r Δ : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hbal_lo : N ≤ 4 * r) (hbal_hi : 4 * r ≤ 3 * N) (hΔ : 1 ≤ Δ) :
    let good := (fixedWeightWords N r).filter (fun W => decide (deficitMinus W ≤ Δ))
    12 ^ (N / (11 * Δ ^ 2)) * good.length ≤ 11 ^ (N / (11 * Δ ^ 2)) * (N + 1) * binCoeff N r := by
  intro good
  let M := 11 * Δ ^ 2; let K := N / M; let R := N % M
  have hM_pos : 1 ≤ M := by
    have hΔ2 : 1 ≤ Δ ^ 2 := Nat.pow_pos (by omega)
    dsimp [M]; omega
  have hN_eq : N = K * M + R := by have := Nat.div_add_mod N M; rw [Nat.mul_comm] at this; exact this.symm
  by_cases hK0 : K = 0
  · change 12 ^ K * good.length ≤ 11 ^ K * (N + 1) * binCoeff N r
    simp only [hK0, Nat.pow_zero, Nat.one_mul]
    have h1 : good.length ≤ (fixedWeightWords N r).length := List.length_filter_le _ _
    rw [fixedWeightWords_length] at h1
    have h2 : binCoeff N r ≤ (N + 1) * binCoeff N r := Nat.le_mul_of_pos_left _ (by omega); omega
  · let inB : Nat → Bool := fun s => decide (M * r ≤ N * s + N * Δ ∧ N * s ≤ M * r + N * Δ)
    let goodBlocks := (allBoolLists M).filter (fun u => inB (ones u))
    have hsub : ∀ W ∈ good, W ∈ repConcat_p3 K goodBlocks (allBoolLists R) := by
      intro W hW; rcases List.mem_filter.mp hW with ⟨hFW, hdef_b⟩
      obtain ⟨hW_len, hW_ones⟩ := (fixedWeightWords_mem_iff N r W).mp hFW
      have hdef : deficitMinus W ≤ Δ := decide_eq_true_eq.mp hdef_b
      apply mem_repConcat_p3 K M R goodBlocks (allBoolLists R) W (by omega)
      · intro j hj
        have hjm_le : j * M + M ≤ N := by have : (j + 1) * M ≤ K * M := Nat.mul_le_mul_right M (by omega); rw [Nat.succ_mul] at this; omega
        have hrot_take : (rotL (j * M) W).take M = (W.drop (j * M)).take M := by
          rw [rotL_eq_drop_append_take (j * M) W (by omega), Nat.mod_eq_of_lt (by omega : j * M < W.length),
              List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        have hdm := deficitMinus_spec W (by omega) (j * M) (by omega) M (by omega)
        have hdp := deficitPlus_spec W (by omega) (j * M) (by omega) M (by omega)
        rw [deficitPlus_eq_deficitMinus] at hdp; rw [hW_len, hW_ones, hrot_take] at hdm hdp
        have hblen : ((W.drop (j * M)).take M).length = M := by simp only [List.length_take, List.length_drop]; omega
        refine List.mem_filter.mpr ⟨(allBoolLists_mem_iff M _).mpr hblen, decide_eq_true_eq.mpr ⟨?_, ?_⟩⟩
        · rw [Nat.mul_add] at hdm; have := Nat.mul_le_mul_left N hdef; omega
        · have := Nat.mul_le_mul_left N hdef; omega
      · exact (allBoolLists_mem_iff R _).mpr (by rw [List.length_drop, hW_len]; omega)
    have hnd : good.Nodup := (fixedWeightWords_nodup N r).filter _
    have hsum_le := list_sum_map_le_of_nodup_subset_p3 good (repConcat_p3 K goodBlocks (allBoolLists R)) (wWord_p3 N r) hnd hsub
    have hLHS : (good.map (wWord_p3 N r)).sum = good.length * (r ^ r * (N - r) ^ (N - r)) := by
      have hconst : good.map (wWord_p3 N r) = good.map (fun _ => r ^ r * (N - r) ^ (N - r)) :=
        List.map_congr_left fun W hW => by obtain ⟨hW_len, hW_ones⟩ := (fixedWeightWords_mem_iff N r W).mp (List.mem_filter.mp hW).1; unfold wWord_p3; rw [hW_len, hW_ones]
      rw [hconst, list_sum_map_const_nat_p3]
    have hGB_sum : (goodBlocks.map (wWord_p3 N r)).sum = (((List.range (M + 1)).filter inB).map (binomW_p3 M r (N - r))).sum := by
      have hfilt_eq : ∀ {α : Type _} (l : List α) (p : α → Bool) (f : α → Nat),
          ((l.filter p).map f).sum = (l.map (fun x => if p x then f x else 0)).sum := by
        intro α l p f; induction l with | nil => simp | cons a tl ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases p a <;> simp [ih]
      have hL1 : (goodBlocks.map (wWord_p3 N r)).sum =
          ((allBoolLists M).map (fun u => if inB (ones u) then r ^ ones u * (N - r) ^ (M - ones u) else 0)).sum := by
        dsimp [goodBlocks]; rw [hfilt_eq]; congr 1; apply List.map_congr_left; intro u hu
        have hlen := (allBoolLists_mem_iff M u).mp hu; unfold wWord_p3; rw [hlen]
      rw [hL1, sum_allBoolLists_by_ones_p3 M (fun s => if inB s then r ^ s * (N - r) ^ (M - s) else 0), hfilt_eq]
      congr 1; apply List.map_congr_left; intro s _; cases inB s <;> simp [binomW_p3, Nat.mul_assoc]
    have hTail_sum : ((allBoolLists R).map (wWord_p3 N r)).sum = N ^ R := by
      have hL1 : ((allBoolLists R).map (wWord_p3 N r)).sum = ((allBoolLists R).map (fun u => r ^ ones u * (N - r) ^ (R - ones u))).sum := by
        congr 1; apply List.map_congr_left; intro u hu; have hlen := (allBoolLists_mem_iff R u).mp hu; unfold wWord_p3; rw [hlen]
      rw [hL1, sum_allBoolLists_by_ones_p3 R (fun s => r ^ s * (N - r) ^ (R - s))]
      have hI := (binomW_central_moments_p3 R r (N - r)).1
      have hcast : (((List.range (R + 1)).map (fun s => binCoeff R s * (r ^ s * (N - r) ^ (R - s)))).sum : Int) =
          ((List.range (R + 1)).map (fun s => (binomW_p3 R r (N - r) s : Int))).sum := by
        rw [int_sum_map_natCast_p3]; congr 1; apply List.map_congr_left; intro s _; simp [binomW_p3, Nat.mul_assoc]
      rw [← hcast] at hI
      have hDcast : ((r : Int) + ((N - r : Nat) : Int)) ^ R = ((N ^ R : Nat) : Int) := by rw [show (r : Int) + ((N - r : Nat) : Int) = (N : Int) by omega]; exact_mod_cast rfl
      rw [hDcast] at hI; exact_mod_cast hI
    rw [hLHS, repConcat_wWord_sum_p3, hGB_sum, hTail_sum] at hsum_le
    have hblk_12 := binomW_small_dev_block_p3 N r Δ hN hr hrN hbal_lo hbal_hi hΔ
    let W_in := (((List.range (M + 1)).filter inB).map (binomW_p3 M r (N - r))).sum
    have h12K : 12 ^ K * W_in ^ K ≤ 11 ^ K * (N ^ M) ^ K := by rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left hblk_12 K
    have hNMK : (N ^ M) ^ K * N ^ R = N ^ N := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm M K, ← hN_eq]
    have hchain : (12 ^ K * good.length) * (r ^ r * (N - r) ^ (N - r)) ≤ (11 ^ K * (N + 1) * binCoeff N r) * (r ^ r * (N - r) ^ (N - r)) := by
      calc (12 ^ K * good.length) * (r ^ r * (N - r) ^ (N - r)) = 12 ^ K * (good.length * (r ^ r * (N - r) ^ (N - r))) := by ac_rfl
        _ ≤ 12 ^ K * (W_in ^ K * N ^ R) := Nat.mul_le_mul_left _ hsum_le
        _ = (12 ^ K * W_in ^ K) * N ^ R := by ac_rfl
        _ ≤ (11 ^ K * (N ^ M) ^ K) * N ^ R := Nat.mul_le_mul_right _ h12K
        _ = 11 ^ K * ((N ^ M) ^ K * N ^ R) := by ac_rfl
        _ = 11 ^ K * N ^ N := by rw [hNMK]
        _ ≤ 11 ^ K * ((N + 1) * (binCoeff N r * r ^ r * (N - r) ^ (N - r))) := Nat.mul_le_mul_left _ (binomW_unimodal_peak_p3 N r hN hr hrN)
        _ = (11 ^ K * (N + 1) * binCoeff N r) * (r ^ r * (N - r) ^ (N - r)) := by ac_rfl
    have hpos : 0 < r ^ r * (N - r) ^ (N - r) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    rw [Nat.mul_comm (12 ^ K * good.length), Nat.mul_comm (11 ^ K * (N + 1) * binCoeff N r)] at hchain
    exact Nat.le_of_mul_le_mul_left hchain hpos

private theorem cycComplexity_mono_p3 (W : List Bool) {L1 L2 : Nat} (hL : L1 ≤ L2) :
    cycComplexity W L1 ≤ cycComplexity W L2 := by
  unfold cycComplexity
  have hnd1 := (dedupWords_invariants (cyclicWindows W L1)).1
  have hsub : ∀ z ∈ dedupWords (cyclicWindows W L1), z ∈ (dedupWords (cyclicWindows W L2)).map (List.take L1) := by
    intro z hz
    have hz1 := (dedupWords_invariants (cyclicWindows W L1)).2 z |>.mp hz
    rcases List.mem_map.mp hz1 with ⟨s, hs, rfl⟩
    refine List.mem_map.mpr ⟨cyclicWindow W L2 s, (dedupWords_invariants (cyclicWindows W L2)).2 _ |>.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩), ?_⟩
    simp only [cyclicWindow, List.take_take, Nat.min_eq_left hL]
  have hle := nodup_length_le_of_subset_p3 _ _ hnd1 hsub
  rwa [List.length_map] at hle

/-- Computable decision predicate for idealized (`F = 1, d = 1`) generalized `(a, b)`-CDE reachability:
    checks whether some `1 ≤ L ≤ bitLen b * N` satisfies `b^(deficitMinus W) < a^L ∧ cycComplexity W L < N`. -/
def cdeReachableBoolAb (a b N : Nat) (W : List Bool) : Bool :=
  (List.range (bitLen b * N + 1)).any (fun L =>
    decide (1 ≤ L ∧ b ^ deficitMinus W < a ^ L ∧ cycComplexity W L < N))

/-- Exact equivalence between `cdeReachableBoolAb a b N W = true` and unbounded existential reachability
    `∃ L ≥ 1, b ^ (deficitMinus W) < a ^ L ∧ cycComplexity W L < N` for ALL `2 ≤ a < b`. -/
theorem cdeReachableBoolAb_iff (a b N : Nat) (W : List Bool) (ha : 2 ≤ a) (hab : a < b) (hN : 1 ≤ N) (hW : W.length = N) :
    cdeReachableBoolAb a b N W = true ↔
      ∃ L : Nat, 1 ≤ L ∧ b ^ deficitMinus W < a ^ L ∧ cycComplexity W L < N := by
  unfold cdeReachableBoolAb; rw [List.any_eq_true]
  constructor
  · rintro ⟨L, _, hL⟩; exact ⟨L, decide_eq_true_eq.mp hL⟩
  · rintro ⟨L, hL1, hba, hcyc⟩
    by_cases hLbd : L ≤ bitLen b * N
    · exact ⟨L, List.mem_range.mpr (by omega), decide_eq_true_eq.mpr ⟨hL1, hba, hcyc⟩⟩
    · have hbl_pos : 1 ≤ bitLen b := by
        have h1 := ((bitLen_spec b).2 (by omega)).2
        by_cases h0 : bitLen b = 0
        · rw [h0] at h1; simp at h1; omega
        · omega
      have hbd_pos : 1 ≤ bitLen b * N := Nat.mul_pos hbl_pos hN
      refine ⟨bitLen b * N, List.mem_range.mpr (by omega), decide_eq_true_eq.mpr ⟨hbd_pos, ?_, ?_⟩⟩
      · have hdef_le : deficitMinus W ≤ N := by
          rw [← hW]; apply deficitMinus_le_of_spec W (by omega) W.length; intro s _ i hi
          have ho := ones_le_length W; have h1 := Nat.mul_le_mul hi ho; rw [Nat.mul_add]; omega
        have hb_lt_a : b < a ^ bitLen b :=
          Nat.lt_of_lt_of_le ((bitLen_spec b).2 (by omega)).2 (Nat.pow_le_pow_left ha (bitLen b))
        have hbN_lt : b ^ N < a ^ (bitLen b * N) := by
          rw [Nat.pow_mul]
          have hpow_lt : ∀ n ≥ 1, b ^ n < (a ^ bitLen b) ^ n := by
            intro n hn; induction n with
            | zero => omega
            | succ n ih =>
              by_cases hn0 : n = 0
              · subst hn0; simpa using hb_lt_a
              · rw [Nat.pow_succ, Nat.pow_succ]
                exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_of_lt (ih (by omega))))
                  (Nat.mul_lt_mul_of_pos_left hb_lt_a (Nat.pow_pos (Nat.pow_pos (by omega))))
          exact hpow_lt N hN
        exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hdef_le) hbN_lt
      · exact Nat.lt_of_le_of_lt (cycComplexity_mono_p3 W (by omega)) hcyc

/-- **Obstruction 4: Closed Generalized `2^(-Θ(N^(1/3)))` CDE Capability Ceiling
    (`cde_cube_root_ceiling_ab`)**:
    For EVERY coprime or arbitrary base pair `2 ≤ a < b`, EVERY `N ≥ 27`, and EVERY balanced weight
    `1 ≤ r < N` in `[1/4, 3/4]` (`N ≤ 4 * r ∧ 4 * r ≤ 3 * N`, covering `(2,3), (2,5), (2,7), (3,5)`),
    even under an idealized `F = 1, d = 1` oracle and across ALL window lengths `L ≥ 1`:
      `2^(natCbrt N / 99) * |{W ∈ D_{N,r} : cdeReachableBoolAb a b N W}| ≤ (N * (N - 1) / 2 + 1) * (N + 1) * binCoeff N r`. -/
theorem cde_cube_root_ceiling_ab (a b N r : Nat)
    (ha : 2 ≤ a) (hab : a < b) (hN : 27 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hbal_lo : N ≤ 4 * r) (hbal_hi : 4 * r ≤ 3 * N) :
    let reachable := (fixedWeightWords N r).filter (cdeReachableBoolAb a b N)
    2 ^ (natCbrt N / 99) * reachable.length ≤
      (N * (N - 1) / 2 + 1) * (N + 1) * binCoeff N r := by
  intro reachable
  let K0 := natCbrt N
  have hK3 : 3 ≤ K0 := le_natCbrt_iff.mpr (by omega)
  have hK3_le : K0 ^ 3 ≤ N := (natCbrt_spec N).1
  have h2K0 : 2 * K0 ≤ N := by
    have h9 : 9 * K0 ≤ K0 ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_two]; have : 9 ≤ K0 * K0 := Nat.mul_le_mul hK3 hK3; have := Nat.mul_le_mul_right K0 this; omega
    omega
  let S1 := (fixedWeightWords N r).filter (fun W => decide (deficitMinus W ≤ K0))
  let S2 := (fixedWeightWords N r).filter (fun W => decide (cycComplexity W K0 < N))
  have hsub : ∀ W ∈ reachable, W ∈ S1 ++ S2 := by
    intro W hW; rcases List.mem_filter.mp hW with ⟨hFW, hreach⟩
    obtain ⟨hW_len, _⟩ := (fixedWeightWords_mem_iff N r W).mp hFW
    obtain ⟨L, hL1, hba, hcyc⟩ := (cdeReachableBoolAb_iff a b N W ha hab (by omega) hW_len).mp hreach
    by_cases hdef : deficitMinus W ≤ K0
    · exact List.mem_append_left S2 (List.mem_filter.mpr ⟨hFW, decide_eq_true_eq.mpr hdef⟩)
    · have hK0_le_L : K0 ≤ L := by
        by_cases hle : K0 ≤ L
        · exact hle
        · exfalso
          have h1 : a ^ L ≤ b ^ L := Nat.pow_le_pow_left (by omega : a ≤ b) L
          have h2 : b ^ L ≤ b ^ deficitMinus W := Nat.pow_le_pow_right (by omega : 1 ≤ b) (by omega)
          omega
      exact List.mem_append_right S1 (List.mem_filter.mpr ⟨hFW, decide_eq_true_eq.mpr (Nat.lt_of_le_of_lt (cycComplexity_mono_p3 W hK0_le_L) hcyc)⟩)
  have hlen_split : reachable.length ≤ S1.length + S2.length := by
    have hle := nodup_length_le_of_subset_p3 reachable (S1 ++ S2) ((fixedWeightWords_nodup N r).filter _) hsub
    rwa [List.length_append] at hle
  let e := K0 / 99
  have hS1_bd : 2 ^ e * S1.length ≤ (N + 1) * binCoeff N r := by
    have hsd := small_deviation_corridor_bound_ab N r K0 (by omega) hr hrN hbal_lo hbal_hi (by omega)
    let m := N / (11 * K0 ^ 2)
    have h9e_le_m : 9 * e ≤ m := by
      have hmul_le : (9 * e) * (11 * K0 ^ 2) ≤ N := by
        have h99 : 99 * e ≤ K0 := Nat.mul_div_le K0 99
        have h1 : (9 * e) * (11 * K0 ^ 2) = (99 * e) * K0 ^ 2 := by rw [show (99 : Nat) = 9 * 11 by rfl]; ac_rfl
        have h2 : K0 * K0 ^ 2 = K0 ^ 3 := by rw [Nat.pow_succ K0 2, Nat.mul_comm]
        rw [h1]; exact Nat.le_trans (Nat.mul_le_mul_right (K0 ^ 2) h99) (by rw [h2]; exact hK3_le)
      have hpos : 0 < 11 * K0 ^ 2 := by have : 1 ≤ K0 ^ 2 := Nat.pow_pos (by omega); omega
      exact (Nat.le_div_iff_mul_le hpos).mpr hmul_le
    have h2_11_12 : 2 ^ e * 11 ^ m ≤ 12 ^ m := by
      have hbase : 2 * 11 ^ 9 ≤ 12 ^ 9 := by decide
      have hpow : (2 * 11 ^ 9) ^ e ≤ (12 ^ 9) ^ e := Nat.pow_le_pow_left hbase e
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
      have hrem : 11 ^ (m - 9 * e) ≤ 12 ^ (m - 9 * e) := Nat.pow_le_pow_left (by decide) _
      have hmul := Nat.mul_le_mul hpow hrem
      have hL : 2 ^ e * 11 ^ (9 * e) * 11 ^ (m - 9 * e) = 2 ^ e * 11 ^ m := by rw [Nat.mul_assoc, ← Nat.pow_add, show 9 * e + (m - 9 * e) = m by omega]
      have hR : 12 ^ (9 * e) * 12 ^ (m - 9 * e) = 12 ^ m := by rw [← Nat.pow_add, show 9 * e + (m - 9 * e) = m by omega]
      omega
    have hmul : 12 ^ m * (2 ^ e * S1.length) ≤ 12 ^ m * ((N + 1) * binCoeff N r) := by
      calc 12 ^ m * (2 ^ e * S1.length) = 2 ^ e * (12 ^ m * S1.length) := by ac_rfl
        _ ≤ 2 ^ e * (11 ^ m * (N + 1) * binCoeff N r) := Nat.mul_le_mul_left _ hsd
        _ = (2 ^ e * 11 ^ m) * ((N + 1) * binCoeff N r) := by ac_rfl
        _ ≤ 12 ^ m * ((N + 1) * binCoeff N r) := Nat.mul_le_mul_right _ h2_11_12
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 12))
  have hS2_bd : 2 ^ e * S2.length ≤ (N * (N - 1) / 2) * (N + 1) * binCoeff N r := by
    obtain ⟨_, hbad_mem, hbad_bd⟩ := cde_counting_bound_r N r K0 (by omega) h2K0 hr hrN
    let badR := (allBoolLists N).filter (fun W => decide (ones W = r ∧ cycComplexity W K0 < N))
    have hS2_le_bad : S2.length ≤ badR.length := by
      apply nodup_length_le_of_subset_p3 S2 badR ((fixedWeightWords_nodup N r).filter _)
      intro W hW; rcases List.mem_filter.mp hW with ⟨hFW, hcyc⟩
      obtain ⟨hW_len, hW_ones⟩ := (fixedWeightWords_mem_iff N r W).mp hFW
      exact (hbad_mem W).mpr ⟨hW_len, hW_ones, decide_eq_true_eq.mp hcyc⟩
    let Mmax := Nat.max r (N - r)
    have h4M_le_3N : 4 * Mmax ≤ 3 * N := by
      dsimp [Mmax]; rw [show Nat.max r (N - r) = if r ≤ N - r then N - r else r from rfl]; split <;> omega
    have h2e_M : 2 ^ e * Mmax ^ K0 ≤ N ^ K0 := by
      have h3e_le_K0 : 3 * e ≤ K0 := by have := Nat.mul_div_le K0 99; dsimp [e]; omega
      have h2e_3_4 : 2 ^ e * 3 ^ K0 ≤ 4 ^ K0 := by
        have hbase : 2 * 3 ^ 3 ≤ 4 ^ 3 := by decide
        have hpow := Nat.pow_le_pow_left hbase e
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
        have hrem : 3 ^ (K0 - 3 * e) ≤ 4 ^ (K0 - 3 * e) := Nat.pow_le_pow_left (by decide) _
        have hmul := Nat.mul_le_mul hpow hrem
        have hL : 2 ^ e * 3 ^ (3 * e) * 3 ^ (K0 - 3 * e) = 2 ^ e * 3 ^ K0 := by rw [Nat.mul_assoc, ← Nat.pow_add, show 3 * e + (K0 - 3 * e) = K0 by omega]
        have hR : 4 ^ (3 * e) * 4 ^ (K0 - 3 * e) = 4 ^ K0 := by rw [← Nat.pow_add, show 3 * e + (K0 - 3 * e) = K0 by omega]
        omega
      have h4K : 4 ^ K0 * (2 ^ e * Mmax ^ K0) ≤ 4 ^ K0 * N ^ K0 := by
        calc 4 ^ K0 * (2 ^ e * Mmax ^ K0) = 2 ^ e * (4 * Mmax) ^ K0 := by rw [Nat.mul_pow]; ac_rfl
          _ ≤ 2 ^ e * (3 * N) ^ K0 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4M_le_3N K0)
          _ = (2 ^ e * 3 ^ K0) * N ^ K0 := by rw [Nat.mul_pow]; ac_rfl
          _ ≤ 4 ^ K0 * N ^ K0 := Nat.mul_le_mul_right _ h2e_3_4
      exact Nat.le_of_mul_le_mul_left h4K (Nat.pow_pos (by decide : 0 < 4))
    have hmul : (2 ^ e * S2.length) * N ^ K0 ≤ ((N * (N - 1) / 2) * (N + 1) * binCoeff N r) * N ^ K0 := by
      calc (2 ^ e * S2.length) * N ^ K0 ≤ (2 ^ e * badR.length) * N ^ K0 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS2_le_bad)
        _ = 2 ^ e * (badR.length * N ^ K0) := by ac_rfl
        _ ≤ 2 ^ e * ((N * (N - 1) / 2) * (N + 1) * binCoeff N r * Mmax ^ K0) := Nat.mul_le_mul_left _ hbad_bd
        _ = ((N * (N - 1) / 2) * (N + 1) * binCoeff N r) * (2 ^ e * Mmax ^ K0) := by ac_rfl
        _ ≤ ((N * (N - 1) / 2) * (N + 1) * binCoeff N r) * N ^ K0 := Nat.mul_le_mul_left _ h2e_M
    rw [Nat.mul_comm (2 ^ e * S2.length), Nat.mul_comm ((N * (N - 1) / 2) * (N + 1) * binCoeff N r)] at hmul
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega : 0 < N))
  have hsum : 2 ^ e * reachable.length ≤ 2 ^ e * S1.length + 2 ^ e * S2.length := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hlen_split
  have hrhs : (N + 1) * binCoeff N r + (N * (N - 1) / 2) * (N + 1) * binCoeff N r = (N * (N - 1) / 2 + 1) * (N + 1) * binCoeff N r := by
    rw [Nat.add_mul (N * (N - 1) / 2) 1 (N + 1), Nat.one_mul, Nat.add_mul ((N * (N - 1) / 2) * (N + 1)) (N + 1) (binCoeff N r), Nat.add_comm]
  change 2 ^ e * reachable.length ≤ (N * (N - 1) / 2 + 1) * (N + 1) * binCoeff N r; omega

/-- **Two-Sided `2^(-Θ(N^(1/3)))` Closure & Honest `o(1)` Density (`familyCSharpGen_two_sided_ceiling_ab`)**:
    For ANY `2 ≤ a < b`, ANY `c ≥ 1` with `2 * b ^ 8 ≤ a ^ c`, ANY `N ≥ 27,000` with
    `c + 1 ≤ natCbrt N`, `4 * (c + 15) ≤ (natCbrt N) ^ 2`, and `b ^ 16 < 2 ^ (natCbrt N)`,
    and ANY `r` in `[2/7, 5/7]`, the family `FC := (allBoolLists N).filter (inFamilyCSharpGenBool c N r)`
    simultaneously satisfies:
    1. **Sharp full-entropy lower bound**: `binCoeff N r ≤ FC.length * 2 ^ ((c + 11) * natCbrt N)` (zero `O(log N)` gap);
    2. **Closed `o(1)` density upper bound**: `2 ^ (natCbrt N / 99) * FC.length ≤ (N * (N - 1) / 2 + 1) * (N + 1) * binCoeff N r`. -/
theorem familyCSharpGen_two_sided_ceiling_ab (a b c N r : Nat)
    (ha : 2 ≤ a) (hab : a < b) (hc : 1 ≤ c) (hbc : 2 * b ^ 8 ≤ a ^ c)
    (hN : 27000 ≤ N) (hcK : c + 1 ≤ natCbrt N) (hKc : 4 * (c + 15) ≤ (natCbrt N) ^ 2)
    (hb16 : b ^ 16 < 2 ^ (natCbrt N))
    (hr_lo : 2 * N ≤ 7 * r) (hr_hi : 7 * r ≤ 5 * N) :
    let FC := (allBoolLists N).filter (inFamilyCSharpGenBool c N r)
    binCoeff N r ≤ FC.length * 2 ^ ((c + 11) * natCbrt N) ∧
    2 ^ (natCbrt N / 99) * FC.length ≤ (N * (N - 1) / 2 + 1) * (N + 1) * binCoeff N r := by
  intro FC
  have hlb := familyCSharpGen_card_lower_bound c N r hc hN (by omega) hKc hr_lo hr_hi
  have hK4 : 4 ≤ natCbrt N := le_natCbrt_iff.mpr (by omega)
  have hr1 : 1 ≤ r := by omega
  have hrN : r < N := by omega
  have hceil := cde_cube_root_ceiling_ab a b N r ha hab (by omega) hr1 hrN (by omega) (by omega)
  have hsub : ∀ W ∈ FC, W ∈ (fixedWeightWords N r).filter (cdeReachableBoolAb a b N) := by
    intro W hW
    rcases List.mem_filter.mp hW with ⟨hWall, hFCb⟩
    have hFC := (inFamilyCSharpGenBool_iff c N r W).mp hFCb
    have hWlen : W.length = N := hFC.1
    have hWones : ones W = r := hFC.2.1
    have hdef := familyCSharpGen_deficitMinus_le c N r W hK4 hFC
    have hcyc := familyCSharpGen_cycComplexity_lt c N r W hc hK4 hcK hFC
    have hba_L : b ^ deficitMinus W < a ^ (c * natCbrt N) := by
      let K := natCbrt N
      have hb_def : b ^ deficitMinus W ≤ b ^ 16 * (b ^ 8) ^ K := by
        have h1 : b ^ deficitMinus W ≤ b ^ (16 + 8 * K) := Nat.pow_le_pow_right (by omega) (by omega)
        rwa [Nat.pow_add, Nat.pow_mul] at h1
      have hpow_ac : 2 ^ K * (b ^ 8) ^ K ≤ a ^ (c * K) := by rw [← Nat.mul_pow, Nat.pow_mul]; exact Nat.pow_le_pow_left hbc K
      have hb8_pos : 0 < (b ^ 8) ^ K := Nat.pow_pos (Nat.pow_pos (by omega))
      calc b ^ deficitMinus W ≤ b ^ 16 * (b ^ 8) ^ K := hb_def
        _ < 2 ^ K * (b ^ 8) ^ K := Nat.mul_lt_mul_of_pos_right hb16 hb8_pos
        _ ≤ a ^ (c * K) := hpow_ac
    have hL1 : 1 ≤ c * natCbrt N := Nat.mul_pos hc (by omega)
    have hreach := (cdeReachableBoolAb_iff a b N W ha hab (by omega) hWlen).mpr ⟨c * natCbrt N, hL1, hba_L, hcyc⟩
    exact List.mem_filter.mpr ⟨(fixedWeightWords_mem_iff N r W).mpr ⟨hWlen, hWones⟩, hreach⟩
  have hle := nodup_length_le_of_subset_p3 FC ((fixedWeightWords N r).filter (cdeReachableBoolAb a b N)) ((allBoolLists_nodup N).filter _) hsub
  exact ⟨hlb, Nat.le_trans (Nat.mul_le_mul_left _ hle) hceil⟩

end PxqCycles
