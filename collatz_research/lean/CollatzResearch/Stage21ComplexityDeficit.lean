import CollatzResearch.Stage19ChristoffelExtremal
import CollatzResearch.Stage19Half2Results
import CollatzResearch.Stage20KnightReversal
import CollatzResearch.Stage20Half2Results

/-!
# Stage 21 Complexity–Deficit Exclusion Core (`Stage21ComplexityDeficit.lean`, Module #108)

Pure-`Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `ofReduceBool`, `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`)
of `ADMITTED_FOR_LEAN.module_108_cde_core` (`theory/49RT_ADMISSION_VERDICT.md §§3, 5`):

1. **`S21-Core-Infra-And-Local-Helpers`** (Tier 1, `(d)`):
   - Local `E-1` helpers (`iterT_add_s21`, `iterT_mod_cyc_s21`, `parityWord_getElem_s21`,
     `pow2_dvd_of_pow2_dvd_mul_pow3_s21`, `iterT_eq_of_parity_window_eq_s21`,
     `iterT_le_cycleMax_s21`, `exists_iterT_eq_cycleMax_s21`, using `List.take_append_drop`
     instead of `rotL_take_split`, with zero edits to Stage 19/20 files).
   - Cyclic factor complexity (`insertUniqueWord`, `dedupWords`, `cyclicWindows`, `cycComplexity`)
     and dedup invariants (`dedupWords_invariants`, `nodup_length_le_of_subset`,
     `exists_dup_indices_of_not_nodup`, `cycComplexity_le_length`, `cycComplexity_lt_imp_dup`).
   - One-sided integer deficits (`deficitMinusAt`, `deficitMinus`, `deficitPlusAt`, `deficitPlus`),
     tight minimality (`deficitMinus_spec`), rotation invariance (`deficitMinus_rotL`),
     exact symmetry (`deficitPlus_eq_deficitMinus`), and Christoffel value
     (`deficit_dStar_eq_one`).
   - Tier-1 Farey denominator lower bounds (`farey_denom_lower_of_milestone`,
     `tier1_denom_lower_623217985`, `F_tier1_pw`, `tier1_pw_denom_lower`).
   - Non-primitive `repeatWord` reduction (`rotL_repeatWord_s21`, `cycComplexity_repeatWord` via
     `truncP`/`padQ` bijection per `E-3`, and `deficitMinus_repeatWord`).
2. **`S21-Lemma-P-Pigeonhole`** (Tier 1, `(a)`/`(d)` for `lemma_P_pigeonhole`; `(d)` for
   `lemma_P_L_lt_N` & `lemma_P_2adic`):
   - Standalone pure-`Init` wrapper of the classical Terras (1976) / Eliahou (1993) /
     Halbeisen–Hungerbühler (1997) / Simons–de Weger (2005) parity-prefix pigeonhole mod `2^L`
     (`cycComplexity W L < N → 2^L ≤ cycleMax N x0`), plus `L < N` and the 2-adic
     `ℚ ∩ ℤ_{(2)}` collision congruence `2^L ∣ C(rotL t1 W) - C(rotL t2 W)` (noting `E-2`:
     `319/13` has `842/13 > 2^6`).
3. **`S21-Lemma-C-DeficitBound`** (Tier 1, `(d)`):
   - `lemma_C_deficit_bound`: `3^r ≤ 2^N → ∀ s, wordC (rotL s W) ≤ r * 2^(N-1) * 3^(deficitMinus W)`,
     plus `(7, 6)` `01^6` minimal `3^r > 2^N` counterexample anchor per `E-5(a)`.
4. **`S21-Theorem-CDE`** (`(b)`, except `theorem_CDE_largeN` `(d)`):
   - `theorem_CDE_param` (Tier 1 parameterized `2^(N-1) ≤ F * (2^N - 3^r)`),
   - `theorem_CDE_largeN` (Tier 1 `2 * 3^r ≤ 2^N`, `F = 1`),
   - `theorem_CDE_unconditional_below` (Tier 1 `2 * 3^r ≤ 2^N ∨ r < 623217985`),
   - `theorem_CDE_exclusion` (Tier 2 under `Log23IrrationalityMeasure 14 458`),
   - `theorem_CDE_nonprimitive` (Tier 2 + Tier 1 with `2^q * 3^r ≤ 2^N` / `2 * 3^r' ≤ 2^p` per `E-5(c)`).
5. **`S21-Consistency-Bridges-And-S4`** (`(d)`):
   - `cycComplexity_inSwapNeighborhood_le`, `deficitMinus_inSwapNeighborhood_le`,
     `deficitMinus_sq_le_two_deltaCyc` (Theorem S4),
     `theorem_CDE_implies_swap_exclusion_below`, `theorem_CDE_implies_swap_exclusion`.
-/

namespace CollatzResearch

/-! ## Section 1: Local Pure-`Init` Helpers & Core Complexity/Deficit Infrastructure (`S21-Core-Infra-And-Local-Helpers`, Tier 1, `(d)`) -/

/-- Local `E-1` helper: trajectory iteration addition law. -/
theorem iterT_add_s21 (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

/-- Local `E-1` helper: odd-step count addition law. -/
theorem oddCount_add_s21 (a b n : Nat) :
    oddCount (a + b) n = oddCount a n + oddCount b (iterT a n) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih, Nat.add_assoc]
    congr 1
    unfold parity
    rw [← iterT_add_s21]

/-- Local `E-1` helper: modular periodicity of `iterT` on a cycle. -/
theorem iterT_mod_cyc_s21 {k n : Nat} (_hk : 1 ≤ k) (hcyc : iterT k n = n) :
    ∀ t : Nat, iterT t n = iterT (t % k) n := by
  intro t
  have hq : ∀ q : Nat, iterT (q * k) n = n := by
    intro q
    induction q with
    | zero => simp [iterT]
    | succ q ih => rw [Nat.succ_mul, iterT_add_s21, ih, hcyc]
  have ht : t = (t / k) * k + t % k := by
    have := Nat.div_add_mod t k
    rw [Nat.mul_comm] at this
    exact this.symm
  conv => lhs; rw [ht, iterT_add_s21, hq]

/-- Local `E-1` helper: bit access into `parityWord k n`. -/
theorem parityWord_getElem_s21 (k n t : Nat) (ht : t < k) :
    (parityWord k n)[t]'(by rw [parityWord_length]; exact ht) = decide (parity t n = 1) := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    simp only [parityWord]
    by_cases htk : t < k
    · rw [List.getElem_append_left (by rw [parityWord_length]; exact htk)]
      exact ih t htk
    · have hteq : t = k := by omega
      have hlen_k : (parityWord k n).length = k := parityWord_length k n
      rw [List.getElem_append_right (by rw [hlen_k]; omega)]
      simp [hlen_k, hteq]

/-- Local `E-1` helper: `3^s` is always odd. -/
theorem pow3_odd_s21 (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

/-- Local `E-1` helper: `2^L ∣ 3^S * z → 2^L ∣ z`. -/
theorem pow2_dvd_of_pow2_dvd_mul_pow3_s21 :
    ∀ (L S z : Nat), 2 ^ L ∣ 3 ^ S * z → 2 ^ L ∣ z := by
  intro L
  induction L with
  | zero => intro _ z _; exact Nat.one_dvd z
  | succ L ih =>
    intro S z hdvd
    rcases hdvd with ⟨q, hq⟩
    have h3odd := pow3_odd_s21 S
    have hz_even : z % 2 = 0 := by
      have hmod : (3 ^ S * z) % 2 = 0 := by
        rw [hq, Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc]; omega
      have hm := Nat.mul_mod (3 ^ S) z 2
      rw [hmod, h3odd, Nat.one_mul] at hm
      omega
    have hz2 : z = 2 * (z / 2) := by omega
    rw [hz2, Nat.mul_left_comm (3 ^ S) 2 (z / 2), Nat.pow_succ,
        Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc] at hq
    have hL_eq : 3 ^ S * (z / 2) = 2 ^ L * q := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq
    obtain ⟨t, ht⟩ := ih S (z / 2) ⟨q, hL_eq⟩
    exact ⟨t, by rw [hz2, ht, Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc]⟩

/-- Local `E-1` helper: equal length-`L` parity prefixes below `2^L` force equal iterates. -/
theorem iterT_eq_of_parity_window_eq_s21 {n t1 t2 L : Nat}
    (hlt1 : iterT t1 n < 2 ^ L) (hlt2 : iterT t2 n < 2 ^ L)
    (hpar : ∀ j : Nat, j < L → parity (t1 + j) n = parity (t2 + j) n) :
    iterT t2 n = iterT t1 n := by
  let x := iterT t1 n
  let y := iterT t2 n
  have hpar_xy : ∀ j : Nat, j < L → parity j x = parity j y := by
    intro j hj
    unfold parity
    rw [← iterT_add_s21 t1 j n, ← iterT_add_s21 t2 j n]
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
    have hdiff : 2 ^ L * (iterT L y - iterT L x) = 3 ^ oddCount L y * (y - x) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; omega
    have hdvd : 2 ^ L ∣ y - x :=
      pow2_dvd_of_pow2_dvd_mul_pow3_s21 L (oddCount L y) (y - x) ⟨_, hdiff.symm⟩
    rcases hdvd with ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q' =>
      have : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  · rcases Nat.lt_or_eq_of_le hyx with hyx_lt | hyx_eq
    · have h2le : 2 ^ L * iterT L y ≤ 2 ^ L * iterT L x := by
        have hmul : 3 ^ oddCount L y * y ≤ 3 ^ oddCount L y * x :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hyx_lt)
        omega
      have hL_le : iterT L y ≤ iterT L x := Nat.le_of_mul_le_mul_left h2le h2L_pos
      have hdiff : 2 ^ L * (iterT L x - iterT L y) = 3 ^ oddCount L y * (x - y) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; omega
      have hdvd : 2 ^ L ∣ x - y :=
        pow2_dvd_of_pow2_dvd_mul_pow3_s21 L (oddCount L y) (x - y) ⟨_, hdiff.symm⟩
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' =>
        have : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
    · exact hyx_eq

private theorem le_foldl_max_init_s21 (l : List Nat) (init : Nat) :
    init ≤ l.foldl Nat.max init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl init
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init a) (ih (Nat.max init a))

private theorem mem_le_foldl_max_s21 (l : List Nat) (init x : Nat) (hx : x ∈ l) :
    x ≤ l.foldl Nat.max init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right init x) (le_foldl_max_init_s21 rest (Nat.max init x))
    · exact ih (Nat.max init a) hmem

private theorem foldl_max_le_of_all_s21 (l : List Nat) (init B : Nat)
    (hinit : init ≤ B) (hall : ∀ x ∈ l, x ≤ B) :
    l.foldl Nat.max init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.max_le.mpr ⟨hinit, hall a (List.mem_cons_self _ _)⟩
    · intro x hx; exact hall x (List.mem_cons_of_mem _ hx)

private theorem foldl_max_mem_or_init_s21 (l : List Nat) (init : Nat) :
    l.foldl Nat.max init = init ∨ ∃ x ∈ l, l.foldl Nat.max init = x := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases ih (Nat.max init a) with h0 | ⟨x, hmem, hx⟩
    · rw [h0]
      by_cases hle : init ≤ a
      · have hm : Nat.max init a = a := Nat.max_eq_right hle
        exact Or.inr ⟨a, List.mem_cons_self _ _, hm⟩
      · have hm : Nat.max init a = init := Nat.max_eq_left (by omega)
        exact Or.inl hm
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hmem, hx⟩

/-- Local `E-1` helper: every orbit iterate is bounded by `cycleMax`. -/
theorem iterT_le_cycleMax_s21 (N x0 t : Nat) (ht : t < N) :
    iterT t x0 ≤ cycleMax N x0 := by
  unfold cycleMax
  apply mem_le_foldl_max_s21
  exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩

/-- Local `E-1` helper: `cycleMax` is attained at some `t < N`. -/
theorem exists_iterT_eq_cycleMax_s21 (N x0 : Nat) (hN : 1 ≤ N) :
    ∃ t : Nat, t < N ∧ iterT t x0 = cycleMax N x0 := by
  unfold cycleMax
  rcases foldl_max_mem_or_init_s21 ((List.range N).map fun t => iterT t x0) 0 with h0 | ⟨x, hmem, hx⟩
  · have hmem0 : iterT 0 x0 ∈ (List.range N).map fun t => iterT t x0 :=
      List.mem_map.mpr ⟨0, List.mem_range.mpr hN, rfl⟩
    have hle := mem_le_foldl_max_s21 ((List.range N).map fun t => iterT t x0) 0 (iterT 0 x0) hmem0
    rw [h0] at hle
    exact ⟨0, hN, by rw [h0]; omega⟩
  · rcases List.mem_map.mp hmem with ⟨t, ht, htx⟩
    exact ⟨t, List.mem_range.mp ht, htx.trans hx.symm⟩

private theorem pow_lt_pow_left_s21 {a b : Nat} (hlt : a < b) :
    ∀ {n : Nat}, 1 ≤ n → a ^ n < b ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => simpa using hlt
    | succ k =>
      have hm := ih (by omega)
      rw [Nat.pow_succ a (k + 1), Nat.pow_succ b (k + 1)]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt hm))
        (Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by omega)))

private theorem le_of_pow_le_pow_left_s21 {a b n : Nat} (hn : 1 ≤ n) (h : a ^ n ≤ b ^ n) :
    a ≤ b := by
  apply Classical.byContradiction
  intro hgt
  have hlt : b < a := by omega
  have hpow := pow_lt_pow_left_s21 hlt hn
  omega

private theorem nat_div_lt_mul_succ_s21 (a c : Nat) (hc : 0 < c) :
    a < c * (a / c + 1) := by
  have hmod := Nat.mod_lt a hc
  have hdiv := Nat.div_add_mod a c
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem take_append_s21 {α : Type _} (i : Nat) (a b : List α) :
    (a ++ b).take i = a.take i ++ b.take (i - a.length) := by
  induction a generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.cons_append, List.take_succ_cons, List.length_cons, Nat.succ_sub_succ_eq_sub]
      rw [ih i']

private theorem ones_take_succ_s21 (w : List Bool) (t : Nat) (ht : t < w.length) :
    ones (w.take (t + 1)) = ones (w.take t) + if w[t] then 1 else 0 := by
  have hcons : ∀ b (l : List Bool), ones (b :: l) = (if b then 1 else 0) + ones l := by
    intro b l
    cases b <;> simp [ones] <;> omega
  induction w generalizing t with
  | nil => simp at ht
  | cons b bs ih =>
    cases t with
    | zero =>
      cases b <;> rfl
    | succ t' =>
      have ht' : t' < bs.length := by simp at ht; exact ht
      simp only [List.take_succ_cons, List.getElem_cons_succ, hcons]
      rw [ih t' ht']
      omega

private theorem sq_add_s21 (a b : Nat) :
    (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
  omega

private theorem sq_sub_s21 (a b : Nat) (h : b ≤ a) :
    (a - b) ^ 2 + 2 * (a * b) = a ^ 2 + b ^ 2 := by
  have heq : a = (a - b) + b := (Nat.sub_add_cancel h).symm
  have hsq := congrArg (· ^ 2) heq
  dsimp only at hsq
  rw [sq_add_s21] at hsq
  have h1 : a * b = (a - b) * b + b * b := by
    conv => lhs; rw [heq]
    rw [Nat.add_mul]
  have h2 : 2 * (a * b) = 2 * ((a - b) * b) + 2 * b ^ 2 := by
    rw [h1, Nat.mul_add, ← Nat.pow_two]
  omega

private theorem neg_step_s21 {a b : Int} (h : a ≤ b + 1) : -b ≤ -a + 1 := by
  omega

private theorem rotL_inv_s21 (d : List Bool) (s : Nat) (hd : 0 < d.length) :
    ∃ s' : Nat, s' < d.length ∧ rotL s' (rotL s d) = d := by
  let N := d.length
  let s' := (N - s % N) % N
  refine ⟨s', Nat.mod_lt _ hd, ?_⟩
  rw [rotL_add, ← rotL_mod (s + s') d]
  have hmod : (s + s') % N = 0 := by
    have hlt : s % N < N := Nat.mod_lt s hd
    have hs : s = (s / N) * N + s % N := by
      have := Nat.div_add_mod s N; rw [Nat.mul_comm] at this; exact this.symm
    by_cases h0 : s % N = 0
    · have hs' : s' = 0 := by dsimp [s']; rw [h0]; simp
      rw [hs', Nat.add_zero]; exact h0
    · have hs' : s' = N - s % N := by dsimp [s']; exact Nat.mod_eq_of_lt (by omega)
      rw [hs']
      have heq : s + (N - s % N) = (s / N + 1) * N := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [heq, Nat.mul_mod_left]
  rw [hmod, rotL_zero]

/-! ### 1.1 Cyclic Factor Complexity (`cycComplexity`) & Dedup Invariants -/

/-- Insert a binary word into an accumulator list if not already present. -/
def insertUniqueWord (x : List Bool) (acc : List (List Bool)) : List (List Bool) :=
  if x ∈ acc then acc else x :: acc

/-- Deduplicate a list of binary words, preserving membership. -/
def dedupWords : List (List Bool) → List (List Bool)
  | [] => []
  | x :: xs => insertUniqueWord x (dedupWords xs)

/-- List of all `W.length` cyclic windows of length `L` of `W`. -/
def cyclicWindows (W : List Bool) (L : Nat) : List (List Bool) :=
  (List.range W.length).map (cyclicWindow W L)

/-- Cyclic factor complexity `p_W(L)`: number of distinct cyclic factors of length `L` in `W`. -/
def cycComplexity (W : List Bool) (L : Nat) : Nat :=
  (dedupWords (cyclicWindows W L)).length

/-- Dedup preserves `Nodup` and exact membership. -/
theorem dedupWords_invariants (xs : List (List Bool)) :
    (dedupWords xs).Nodup ∧ ∀ z, z ∈ dedupWords xs ↔ z ∈ xs := by
  induction xs with
  | nil =>
    simp [dedupWords]
  | cons x xs ih =>
    obtain ⟨hnd, hmem⟩ := ih
    simp only [dedupWords, insertUniqueWord]
    by_cases hx : x ∈ dedupWords xs
    · simp only [hx, ↓reduceIte]
      refine ⟨hnd, fun z => ?_⟩
      rw [hmem z]
      constructor
      · intro hz; exact List.mem_cons_of_mem x hz
      · intro hz
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact (hmem z).mp hx
        · exact hzs
    · simp only [hx, ↓reduceIte]
      refine ⟨List.nodup_cons.mpr ⟨hx, hnd⟩, fun z => ?_⟩
      rw [List.mem_cons, hmem z, List.mem_cons]

/-- Pigeonhole length bound for `Nodup` lists (`nodup_length_le_of_subset`). -/
theorem nodup_length_le_of_subset {α : Type _} [DecidableEq α] (l1 l2 : List α)
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hx : x ∈ l2 := hsub x (List.mem_cons_self _ _)
    have hrest : ∀ z ∈ rest, z ∈ l2.erase x := fun z hz =>
      (List.mem_erase_of_ne (fun heq => hnd.1 (by rw [← heq]; exact hz))).mpr
        (hsub z (List.mem_cons_of_mem _ hz))
    have hle := ih (l2.erase x) hnd.2 hrest
    have hlen_er : (l2.erase x).length = l2.length - 1 := List.length_erase_of_mem hx
    have hpos : 0 < l2.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-- Non-`Nodup` mapped range yields two distinct indices with equal images. -/
theorem exists_dup_indices_of_not_nodup {α : Type _} (f : Nat → α) (n : Nat)
    (hnot : ¬ ((List.range n).map f).Nodup) :
    ∃ t1 t2 : Nat, t1 < t2 ∧ t2 < n ∧ f t1 = f t2 := by
  induction n with
  | zero => simp at hnot
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton] at hnot
    by_cases hprev : ((List.range n).map f).Nodup
    · have hmem : f n ∈ (List.range n).map f := by
        apply Classical.byContradiction
        intro hnotin
        apply hnot
        have aux_nd : ∀ (l : List α) (x : α), l.Nodup → x ∉ l → (l ++ [x]).Nodup := by
          intro l x hnd hx
          induction l with
          | nil => simp [List.Nodup]
          | cons a rest ihl =>
            rw [List.nodup_cons] at hnd
            simp only [List.cons_append, List.nodup_cons]
            refine ⟨fun hy => ?_, ihl hnd.2 (fun h => hx (List.mem_cons_of_mem _ h))⟩
            rcases List.mem_append.mp hy with hyr | hyx
            · exact hnd.1 hyr
            · simp only [List.mem_singleton] at hyx
              exact hx (hyx ▸ List.mem_cons_self _ _)
        exact aux_nd ((List.range n).map f) (f n) hprev hnotin
      rcases List.mem_map.mp hmem with ⟨t1, ht1_mem, ht1_eq⟩
      exact ⟨t1, n, List.mem_range.mp ht1_mem, Nat.lt_succ_self n, ht1_eq⟩
    · obtain ⟨t1, t2, h12, h2n, heq⟩ := ih hprev
      exact ⟨t1, t2, h12, Nat.lt_succ_of_lt h2n, heq⟩

/-- Cyclic factor complexity never exceeds word length. -/
theorem cycComplexity_le_length (W : List Bool) (L : Nat) :
    cycComplexity W L ≤ W.length := by
  unfold cycComplexity
  have hinv := dedupWords_invariants (cyclicWindows W L)
  have hle := nodup_length_le_of_subset (dedupWords (cyclicWindows W L)) (cyclicWindows W L)
    hinv.1 (fun z hz => (hinv.2 z).mp hz)
  have hlen : (cyclicWindows W L).length = W.length := by simp [cyclicWindows]
  omega

/-- Strict complexity `cycComplexity W L < W.length` forces two distinct rotations with identical length-`L` windows. -/
theorem cycComplexity_lt_imp_dup (W : List Bool) (L : Nat)
    (hlt : cycComplexity W L < W.length) :
    ∃ t1 t2 : Nat, t1 < t2 ∧ t2 < W.length ∧ cyclicWindow W L t1 = cyclicWindow W L t2 := by
  have hinv := dedupWords_invariants (cyclicWindows W L)
  have hnot : ¬ (cyclicWindows W L).Nodup := by
    intro hnd
    have hle := nodup_length_le_of_subset (cyclicWindows W L) (dedupWords (cyclicWindows W L))
      hnd (fun z hz => (hinv.2 z).mpr hz)
    have hlen : (cyclicWindows W L).length = W.length := by simp [cyclicWindows]
    change (dedupWords (cyclicWindows W L)).length < W.length at hlt
    omega
  exact exists_dup_indices_of_not_nodup (cyclicWindow W L) W.length hnot

/-! ### 1.2 One-Sided Integer Deficits (`deficitMinus`, `deficitPlus`) -/

/-- Local prefix deficit `⌈(i·r - N·ones((rotL s W).take i)) / N⌉` at rotation `s`, prefix `i`. -/
def deficitMinusAt (W : List Bool) (s i : Nat) : Nat :=
  let N := W.length
  let r := ones W
  if N = 0 then 0
  else (i * r - N * ones ((rotL s W).take i) + N - 1) / N

/-- One-sided deficit `Δ^-(W)`: smallest `Δ` such that `i·r ≤ N·(ones((rotL s W).take i) + Δ)` for all `s < N, i ≤ N`. -/
def deficitMinus (W : List Bool) : Nat :=
  let N := W.length
  ((List.range N).map fun s =>
    ((List.range (N + 1)).map fun i => deficitMinusAt W s i).foldl Nat.max 0
  ).foldl Nat.max 0

/-- Local prefix surplus `⌈(N·ones((rotL s W).take i) - i·r) / N⌉` at rotation `s`, prefix `i`. -/
def deficitPlusAt (W : List Bool) (s i : Nat) : Nat :=
  let N := W.length
  let r := ones W
  if N = 0 then 0
  else (N * ones ((rotL s W).take i) - i * r + N - 1) / N

/-- One-sided surplus `Δ^+(W)`: smallest `Δ` such that `N·ones((rotL s W).take i) ≤ i·r + N·Δ` for all `s < N, i ≤ N`. -/
def deficitPlus (W : List Bool) : Nat :=
  let N := W.length
  ((List.range N).map fun s =>
    ((List.range (N + 1)).map fun i => deficitPlusAt W s i).foldl Nat.max 0
  ).foldl Nat.max 0

private theorem ceil_div_le_iff_s21 {a N Δ : Nat} (hN : 1 ≤ N) :
    (a + N - 1) / N ≤ Δ ↔ a ≤ N * Δ := by
  constructor
  · intro h
    have hdiv := Nat.div_add_mod (a + N - 1) N
    have hmod := Nat.mod_lt (a + N - 1) hN
    have hmul : N * ((a + N - 1) / N) ≤ N * Δ := Nat.mul_le_mul_left N h
    omega
  · intro h
    have hlt : a + N - 1 < N * (Δ + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hN).mpr (by rw [Nat.mul_comm]; exact hlt))

/-- Tight specification of `deficitMinus W`. -/
theorem deficitMinus_spec (W : List Bool) (hN : 1 ≤ W.length) :
    ∀ s < W.length, ∀ i ≤ W.length,
      i * ones W ≤ W.length * (ones ((rotL s W).take i) + deficitMinus W) := by
  intro s hs i hi
  let N := W.length
  have hmem_s :
      ((List.range (N + 1)).map fun i => deficitMinusAt W s i).foldl Nat.max 0 ≤ deficitMinus W := by
    unfold deficitMinus
    apply mem_le_foldl_max_s21
    exact List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩
  have hmem_i : deficitMinusAt W s i ≤
      ((List.range (N + 1)).map fun i => deficitMinusAt W s i).foldl Nat.max 0 := by
    apply mem_le_foldl_max_s21
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  have hle : deficitMinusAt W s i ≤ deficitMinus W := Nat.le_trans hmem_i hmem_s
  have hN0 : N ≠ 0 := by omega
  dsimp [deficitMinusAt] at hle
  simp only [hN0, ↓reduceIte] at hle
  have ha := (ceil_div_le_iff_s21 hN).mp hle
  rw [Nat.mul_add]
  omega

/-- Minimality of `deficitMinus W`: any `Δ` satisfying the prefix bound bounds `deficitMinus W ≤ Δ`. -/
theorem deficitMinus_le_of_spec (W : List Bool) (hN : 1 ≤ W.length) (Δ : Nat)
    (hspec : ∀ s < W.length, ∀ i ≤ W.length,
      i * ones W ≤ W.length * (ones ((rotL s W).take i) + Δ)) :
    deficitMinus W ≤ Δ := by
  unfold deficitMinus
  apply foldl_max_le_of_all_s21 _ 0 Δ (Nat.zero_le Δ)
  intro x hx
  rcases List.mem_map.mp hx with ⟨s, hs_mem, rfl⟩
  have hs := List.mem_range.mp hs_mem
  apply foldl_max_le_of_all_s21 _ 0 Δ (Nat.zero_le Δ)
  intro y hy
  rcases List.mem_map.mp hy with ⟨i, hi_mem, rfl⟩
  have hi : i ≤ W.length := Nat.lt_succ_iff.mp (List.mem_range.mp hi_mem)
  have hN0 : W.length ≠ 0 := by omega
  dsimp [deficitMinusAt]
  simp only [hN0, ↓reduceIte]
  apply (ceil_div_le_iff_s21 hN).mpr
  have hs_i := hspec s hs i hi
  rw [Nat.mul_add] at hs_i
  omega

/-- Tight specification of `deficitPlus W`. -/
theorem deficitPlus_spec (W : List Bool) (hN : 1 ≤ W.length) :
    ∀ s < W.length, ∀ i ≤ W.length,
      W.length * ones ((rotL s W).take i) ≤ i * ones W + W.length * deficitPlus W := by
  intro s hs i hi
  let N := W.length
  have hmem_s :
      ((List.range (N + 1)).map fun i => deficitPlusAt W s i).foldl Nat.max 0 ≤ deficitPlus W := by
    unfold deficitPlus
    apply mem_le_foldl_max_s21
    exact List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩
  have hmem_i : deficitPlusAt W s i ≤
      ((List.range (N + 1)).map fun i => deficitPlusAt W s i).foldl Nat.max 0 := by
    apply mem_le_foldl_max_s21
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  have hle : deficitPlusAt W s i ≤ deficitPlus W := Nat.le_trans hmem_i hmem_s
  have hN0 : N ≠ 0 := by omega
  dsimp [deficitPlusAt] at hle
  simp only [hN0, ↓reduceIte] at hle
  have ha := (ceil_div_le_iff_s21 hN).mp hle
  omega

/-- Minimality of `deficitPlus W`. -/
theorem deficitPlus_le_of_spec (W : List Bool) (hN : 1 ≤ W.length) (Δ : Nat)
    (hspec : ∀ s < W.length, ∀ i ≤ W.length,
      W.length * ones ((rotL s W).take i) ≤ i * ones W + W.length * Δ) :
    deficitPlus W ≤ Δ := by
  unfold deficitPlus
  apply foldl_max_le_of_all_s21 _ 0 Δ (Nat.zero_le Δ)
  intro x hx
  rcases List.mem_map.mp hx with ⟨s, hs_mem, rfl⟩
  have hs := List.mem_range.mp hs_mem
  apply foldl_max_le_of_all_s21 _ 0 Δ (Nat.zero_le Δ)
  intro y hy
  rcases List.mem_map.mp hy with ⟨i, hi_mem, rfl⟩
  have hi : i ≤ W.length := Nat.lt_succ_iff.mp (List.mem_range.mp hi_mem)
  have hN0 : W.length ≠ 0 := by omega
  dsimp [deficitPlusAt]
  simp only [hN0, ↓reduceIte]
  apply (ceil_div_le_iff_s21 hN).mpr
  have hs_i := hspec s hs i hi
  omega

/-- Rotation invariance of `deficitMinus`. -/
theorem deficitMinus_rotL (W : List Bool) (c : Nat) :
    deficitMinus (rotL c W) = deficitMinus W := by
  by_cases h0 : W.length = 0
  · have hW : W = [] := List.length_eq_zero.mp h0
    subst hW; simp [rotL, deficitMinus]
  · have hN : 1 ≤ W.length := by omega
    have hN_rot : 1 ≤ (rotL c W).length := by rw [rotL_length]; exact hN
    have hle1 : deficitMinus (rotL c W) ≤ deficitMinus W := by
      apply deficitMinus_le_of_spec (rotL c W) hN_rot (deficitMinus W)
      intro s hs i hi
      rw [rotL_length] at hs hi
      rw [rotL_length, ones_rotL, rotL_add, ← rotL_mod (c + s) W]
      exact deficitMinus_spec W hN ((c + s) % W.length) (Nat.mod_lt _ hN) i hi
    have hle2 : deficitMinus W ≤ deficitMinus (rotL c W) := by
      obtain ⟨c', _, hc'⟩ := rotL_inv_s21 W c hN
      apply deficitMinus_le_of_spec W hN (deficitMinus (rotL c W))
      intro s hs i hi
      have hrot_eq : rotL s W = rotL s (rotL c' (rotL c W)) := by rw [hc']
      rw [hrot_eq, rotL_add, ← rotL_mod (c' + s) (rotL c W), rotL_length]
      have hspec := deficitMinus_spec (rotL c W) hN_rot ((c' + s) % W.length)
        (by rw [rotL_length]; exact Nat.mod_lt _ hN) i (by rw [rotL_length]; exact hi)
      rwa [rotL_length, ones_rotL] at hspec
    exact Nat.le_antisymm hle1 hle2

private theorem drop_rotL_eq_take_s21 (W : List Bool) (s i : Nat)
    (_hN : 1 ≤ W.length) (hi : i ≤ W.length) :
    (rotL s W).drop i = (rotL ((s + i) % W.length) W).take (W.length - i) := by
  let N := W.length
  apply List.ext_getElem
  · rw [List.length_drop, List.length_take, rotL_length, rotL_length]
    omega
  · intro j hj1 hj2
    rw [List.length_drop, rotL_length] at hj1
    rw [List.getElem_drop, List.getElem_take]
    rw [rotL_getElem s W (i + j) (by rw [rotL_length]; omega)]
    rw [rotL_getElem ((s + i) % N) W j (by rw [rotL_length]; omega)]
    congr 1
    simp only [N]
    have hrhs : ((s + i) % W.length + j) % W.length = (s + i + j) % W.length := by
      rw [Nat.add_mod ((s + i) % W.length) j W.length, Nat.mod_mod]
      exact (Nat.add_mod (s + i) j W.length).symm
    rw [hrhs, Nat.add_assoc]

/-- Exact symmetry `deficitPlus W = deficitMinus W` for all binary words `W`. -/
theorem deficitPlus_eq_deficitMinus (W : List Bool) :
    deficitPlus W = deficitMinus W := by
  by_cases h0 : W.length = 0
  · have hW : W = [] := List.length_eq_zero.mp h0
    subst hW; simp [deficitPlus, deficitMinus]
  · have hN : 1 ≤ W.length := by omega
    have hle1 : deficitPlus W ≤ deficitMinus W := by
      apply deficitPlus_le_of_spec W hN (deficitMinus W)
      intro s _hs i hi
      let U := (rotL s W).take i
      let V := (rotL s W).drop i
      have hUV : U ++ V = rotL s W := List.take_append_drop i (rotL s W)
      have hones : ones U + ones V = ones W := by
        rw [← ones_append, hUV, ones_rotL]
      have hV : V = (rotL ((s + i) % W.length) W).take (W.length - i) :=
        drop_rotL_eq_take_s21 W s i hN hi
      have hmin := deficitMinus_spec W hN ((s + i) % W.length) (Nat.mod_lt _ hN) (W.length - i) (by omega)
      rw [← hV] at hmin
      have hsum_i : i * ones W + (W.length - i) * ones W = W.length * ones W := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hi]
      have hsum_o : W.length * ones U + W.length * ones V = W.length * ones W := by
        rw [← Nat.mul_add, hones]
      dsimp [U] at hsum_o
      rw [Nat.mul_add] at hmin
      omega
    have hle2 : deficitMinus W ≤ deficitPlus W := by
      apply deficitMinus_le_of_spec W hN (deficitPlus W)
      intro s _hs i hi
      let U := (rotL s W).take i
      let V := (rotL s W).drop i
      have hUV : U ++ V = rotL s W := List.take_append_drop i (rotL s W)
      have hones : ones U + ones V = ones W := by
        rw [← ones_append, hUV, ones_rotL]
      have hV : V = (rotL ((s + i) % W.length) W).take (W.length - i) :=
        drop_rotL_eq_take_s21 W s i hN hi
      have hplus := deficitPlus_spec W hN ((s + i) % W.length) (Nat.mod_lt _ hN) (W.length - i) (by omega)
      rw [← hV] at hplus
      have hsum_i : i * ones W + (W.length - i) * ones W = W.length * ones W := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hi]
      have hsum_o : W.length * ones U + W.length * ones V = W.length * ones W := by
        rw [← Nat.mul_add, hones]
      dsimp [U] at hsum_o
      rw [Nat.mul_add]
      omega
    exact Nat.le_antisymm hle1 hle2

private theorem ones_rotL_dStar_lower_s21 (N r s i : Nat)
    (hN : 1 ≤ N) (hr : r ≤ N) (hs : s < N) (hi : i ≤ N) :
    i * r ≤ N * (ones ((rotL s (dStar N r)).take i) + 1) := by
  let d := dStar N r
  have hd_len : d.length = N := dStar_length N r
  have hd_ones : ones d = r := dStar_ones N r hN hr
  have htake_upper : ∀ t ≤ N, t * r ≤ N * ones (d.take t) := by
    intro t ht
    rw [dStar_ones_take N r t hN hr ht]
    have hlt := nat_div_lt_mul_succ_s21 (t * r + N - 1) N hN
    rw [Nat.mul_add, Nat.mul_one] at hlt
    omega
  have htake_lower : ∀ t ≤ N, N * ones (d.take t) ≤ t * r + N - 1 := by
    intro t ht
    rw [dStar_ones_take N r t hN hr ht]
    exact Nat.mul_div_le (t * r + N - 1) N
  by_cases hsi : s + i ≤ N
  · have hsplit : d.take (s + i) = d.take s ++ (rotL s d).take i := by
      have hdrop : (rotL s d).take i = (d.drop s).take i := by
        unfold rotL
        have hN0 : d.length ≠ 0 := by omega
        rw [if_neg hN0, hd_len, Nat.mod_eq_of_lt hs,
            List.take_append_of_le_length (by rw [List.length_drop, hd_len]; omega)]
      rw [hdrop]
      apply List.ext_getElem
      · simp only [List.length_take, List.length_append, List.length_drop, hd_len]; omega
      · intro j hj1 hj2
        simp only [List.length_take, hd_len] at hj1
        by_cases hjs : j < s
        · rw [List.getElem_append_left (by simp [List.length_take, hd_len]; omega),
              List.getElem_take, List.getElem_take]
        · have hs_le : s ≤ j := by omega
          have hlen_s : (d.take s).length = s := by simp [List.length_take, hd_len]; omega
          simp only [List.getElem_append_right (by rw [hlen_s]; exact hs_le), hlen_s,
              List.getElem_take, List.getElem_drop]
          congr 1; omega
    have hones_eq : ones (d.take (s + i)) = ones (d.take s) + ones ((rotL s d).take i) := by
      rw [hsplit, ones_append]
    have h1 := htake_upper (s + i) hsi
    have h2 := htake_lower s (by omega)
    dsimp [d] at hones_eq h1 h2
    rw [hones_eq, Nat.mul_add] at h1
    rw [Nat.add_mul] at h1
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · have hN_lt : N < s + i := by omega
    let t := s + i - N
    have ht_le : t ≤ N := by omega
    have hsplit : (rotL s d).take i = d.drop s ++ d.take t := by
      unfold rotL
      have hN0 : d.length ≠ 0 := by omega
      rw [if_neg hN0, hd_len, Nat.mod_eq_of_lt hs, take_append_s21, List.length_drop, hd_len,
          List.take_of_length_le (by rw [List.length_drop, hd_len]; omega)]
      have hsub_t : i - (N - s) = t := by dsimp [t]; omega
      rw [hsub_t, List.take_take, Nat.min_eq_left (by dsimp [t]; omega)]
    have hdrop_ones : ones (d.take s) + ones (d.drop s) = r := by
      rw [← ones_append, List.take_append_drop, hd_ones]
    have hones_eq : ones ((rotL s d).take i) + ones (d.take s) = r + ones (d.take t) := by
      rw [hsplit, ones_append]; omega
    have h1 := htake_upper t ht_le
    have h2 := htake_lower s (by omega)
    have hsum_i : i + s = N + t := by omega
    have hmul_sum : i * r + s * r = N * r + t * r := by
      rw [← Nat.add_mul, hsum_i, Nat.add_mul]
    rw [Nat.mul_add, Nat.mul_one]
    have h3 : N * (ones ((rotL s d).take i) + ones (d.take s)) = N * r + N * ones (d.take t) := by
      rw [hones_eq, Nat.mul_add]
    rw [Nat.mul_add] at h3
    dsimp [d] at h3 h1 h2 hdrop_ones
    omega

/-- Exact Christoffel deficit: `deficitMinus (dStar N r) = 1` and `deficitPlus (dStar N r) = 1` for `1 ≤ r < N`. -/
theorem deficit_dStar_eq_one (N r : Nat) (hr : 1 ≤ r) (hrN : r < N) :
    deficitMinus (dStar N r) = 1 ∧ deficitPlus (dStar N r) = 1 := by
  have hN : 1 ≤ N := by omega
  have hle1 : deficitMinus (dStar N r) ≤ 1 := by
    apply deficitMinus_le_of_spec (dStar N r) (by rw [dStar_length]; exact hN) 1
    intro s hs i hi
    rw [dStar_length] at hs hi ⊢
    rw [dStar_ones N r hN (by omega)]
    exact ones_rotL_dStar_lower_s21 N r s i hN (by omega) hs hi
  have hge1 : 1 ≤ deficitMinus (dStar N r) := by
    obtain ⟨k, hk_lt, hk_eq⟩ := dStar_rotL_eq_dChrLo N r hr hrN
    have hkN : k < (dStar N r).length := by
      rw [dStar_length]
      exact Nat.lt_of_lt_of_le hk_lt (Nat.div_le_self N (Nat.gcd N r))
    have hspec := deficitMinus_spec (dStar N r) (by rw [dStar_length]; exact hN) k hkN 1 (by rw [dStar_length]; exact hN)
    rw [hk_eq, dChrLo_ones_take N r 1 hN (by omega) hN] at hspec
    simp only [Nat.one_mul] at hspec
    rw [Nat.div_eq_of_lt hrN, Nat.zero_add, dStar_length, dStar_ones N r hN (by omega)] at hspec
    rcases Nat.eq_zero_or_pos (deficitMinus (dStar N r)) with h0 | hp
    · rw [h0, Nat.mul_zero] at hspec; omega
    · exact hp
  have hdm : deficitMinus (dStar N r) = 1 := Nat.le_antisymm hle1 hge1
  exact ⟨hdm, (deficitPlus_eq_deficitMinus (dStar N r)).trans hdm⟩

/-! ### 1.3 Reusable Tier-1 Farey Denominator Lower Bounds (`49_1_TIER1_D_BOUND.md`) -/

/-- Pure Diophantine denominator lower bound extracted from any `FareyMilestone`. -/
theorem farey_denom_lower_of_milestone {pL qL pU qU R c N r : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (hr : 1 ≤ r) (hrR : r < R) (h3lt2 : 3 ^ r < 2 ^ N) :
    3 ^ r ≤ c * (2 ^ N - 3 ^ r) ∧ 2 ^ N ≤ (c + 1) * (2 ^ N - 3 ^ r) := by
  have hrat := hm.best N r hr hrR h3lt2
  have hmul1 : (c + 1) * 3 ^ qU * 3 ^ r ≤ c * 2 ^ pU * 3 ^ r :=
    Nat.mul_le_mul_right (3 ^ r) hm.hmargin
  have hmul2 : c * (2 ^ pU * 3 ^ r) ≤ c * (2 ^ N * 3 ^ qU) :=
    Nat.mul_le_mul_left c hrat
  have hL : (c + 1) * 3 ^ qU * 3 ^ r = 3 ^ qU * ((c + 1) * 3 ^ r) := by ac_rfl
  have hM : c * 2 ^ pU * 3 ^ r = c * (2 ^ pU * 3 ^ r) := by ac_rfl
  have hR : c * (2 ^ N * 3 ^ qU) = 3 ^ qU * (c * 2 ^ N) := by ac_rfl
  rw [hL, hM] at hmul1
  rw [hR] at hmul2
  have h3le : (c + 1) * 3 ^ r ≤ c * 2 ^ N :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans hmul1 hmul2) (Nat.pow_pos (by decide))
  have hsub : 3 ^ r ≤ c * (2 ^ N - 3 ^ r) := by
    rw [Nat.mul_sub_left_distrib]
    rw [Nat.add_mul, Nat.one_mul] at h3le
    omega
  have h2le : 2 ^ N ≤ (c + 1) * (2 ^ N - 3 ^ r) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact ⟨hsub, h2le⟩

/-- Uniform Tier-1 bound for `1 ≤ r < 623,217,985` (zero Rhin, zero Barina). -/
theorem tier1_denom_lower_623217985 {N r : Nat}
    (hr : 1 ≤ r) (hrR : r < 623217985) (h3lt2 : 3 ^ r < 2 ^ N) :
    3 ^ r ≤ 9447915811 * (2 ^ N - 3 ^ r) ∧ 2 ^ N ≤ 9447915812 * (2 ^ N - 3 ^ r) :=
  farey_denom_lower_of_milestone farey_milestone_623217985 hr hrR h3lt2

/-- Piecewise Tier-1 Farey constant `F_pw(r)` covering all `1 ≤ r < 623,217,985`. -/
def F_tier1_pw (r : Nat) : Nat :=
  if r < 2 then 3
  else if r < 94 then 87
  else if r < 971 then 978
  else if r < 1636 then 1022
  else if r < 47468 then 59362
  else if r < 10781274 then 15502073
  else if r < 64497107 then 81920325
  else 9447915811

/-- Piecewise Tier-1 denominator lower bound for `1 ≤ r < 623,217,985`. -/
theorem tier1_pw_denom_lower {N r : Nat}
    (hr : 1 ≤ r) (hrR : r < 623217985) (h3lt2 : 3 ^ r < 2 ^ N) :
    3 ^ r ≤ F_tier1_pw r * (2 ^ N - 3 ^ r) ∧ 2 ^ N ≤ (F_tier1_pw r + 1) * (2 ^ N - 3 ^ r) := by
  have hm_base : FareyMilestone 1 1 2 1 2 3 :=
    ⟨farey_tower_base.1, farey_tower_base.2, rfl, by decide, by decide⟩
  unfold F_tier1_pw
  by_cases h2 : r < 2
  · simp only [h2, ↓reduceIte]
    exact farey_denom_lower_of_milestone hm_base hr h2 h3lt2
  · by_cases h94 : r < 94
    · simp only [h2, h94, ↓reduceIte]
      exact farey_denom_lower_of_milestone farey_milestone_94 hr h94 h3lt2
    · by_cases h971 : r < 971
      · simp only [h2, h94, h971, ↓reduceIte]
        exact farey_denom_lower_of_milestone farey_milestone_971 hr h971 h3lt2
      · by_cases h1636 : r < 1636
        · simp only [h2, h94, h971, h1636, ↓reduceIte]
          exact farey_denom_lower_of_milestone farey_milestone_1636 hr h1636 h3lt2
        · by_cases h47468 : r < 47468
          · simp only [h2, h94, h971, h1636, h47468, ↓reduceIte]
            exact farey_denom_lower_of_milestone farey_milestone_47468 hr h47468 h3lt2
          · by_cases h10M : r < 10781274
            · simp only [h2, h94, h971, h1636, h47468, h10M, ↓reduceIte]
              exact farey_denom_lower_of_milestone farey_milestone_10781274 hr h10M h3lt2
            · by_cases h64M : r < 64497107
              · simp only [h2, h94, h971, h1636, h47468, h10M, h64M, ↓reduceIte]
                exact farey_denom_lower_of_milestone farey_milestone_64497107 hr h64M h3lt2
              · simp only [h2, h94, h971, h1636, h47468, h10M, h64M, ↓reduceIte]
                exact farey_denom_lower_of_milestone farey_milestone_623217985 hr hrR h3lt2

/-! ### 1.4 Non-Primitive `repeatWord` Complexity & Deficit Invariance (`E-3`) -/

/-- Length of `repeatWord q w`. -/
theorem repeatWord_length_s21 (q : Nat) (w : List Bool) :
    (repeatWord q w).length = q * w.length := by
  induction q with
  | zero => simp [repeatWord]
  | succ q ih => simp [repeatWord, ih, Nat.succ_mul, Nat.add_comm]

/-- `ones` count of `repeatWord q w`. -/
theorem ones_repeatWord_s21 (q : Nat) (w : List Bool) :
    ones (repeatWord q w) = q * ones w := by
  induction q with
  | zero => simp [repeatWord, ones]
  | succ q ih => simp [repeatWord, ones_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Element lookup in `repeatWord q w`. -/
theorem repeatWord_getElem_s21 (q : Nat) (w : List Bool) (hw : 0 < w.length)
    (j : Nat) (hj : j < (repeatWord q w).length) :
    (repeatWord q w)[j] = w[j % w.length]'(Nat.mod_lt j hw) := by
  induction q generalizing j with
  | zero => simp [repeatWord] at hj
  | succ q ih =>
    simp only [repeatWord]
    by_cases hjw : j < w.length
    · rw [List.getElem_append_left hjw]
      congr 1
      exact (Nat.mod_eq_of_lt hjw).symm
    · have hjge : w.length ≤ j := by omega
      rw [List.getElem_append_right hjge]
      have hj' : j - w.length < (repeatWord q w).length := by
        simp only [repeatWord, List.length_append] at hj; omega
      rw [ih (j - w.length) hj']
      congr 1
      have hmod : j = (j - w.length) + 1 * w.length := by omega
      conv => rhs; rw [hmod, Nat.add_mul_mod_self_right]

/-- Rotation commutes with `repeatWord`: `rotL s (repeatWord q w) = repeatWord q (rotL (s % w.length) w)`. -/
theorem rotL_repeatWord_s21 (s q : Nat) (w : List Bool) (hq : 1 ≤ q) (hw : 1 ≤ w.length) :
    rotL s (repeatWord q w) = repeatWord q (rotL (s % w.length) w) := by
  let p := w.length
  have hqp_pos : 0 < q * p := Nat.mul_pos hq hw
  apply List.ext_getElem
  · rw [rotL_length, repeatWord_length_s21, repeatWord_length_s21, rotL_length]
  · intro j hj1 hj2
    have hlen1 : (repeatWord q w).length = q * p := repeatWord_length_s21 q w
    have hlen2 : (rotL (s % p) w).length = p := rotL_length _ w
    have hj_qp : j < q * p := by rw [rotL_length, hlen1] at hj1; exact hj1
    rw [rotL_getElem s (repeatWord q w) j hj1]
    rw [repeatWord_getElem_s21 q (rotL (s % p) w) (by rw [hlen2]; exact hw) j hj2]
    rw [repeatWord_getElem_s21 q w hw ((s + j) % (repeatWord q w).length)
        (by rw [hlen1]; exact Nat.mod_lt _ hqp_pos)]
    rw [rotL_getElem (s % p) w (j % (rotL (s % p) w).length) (by rw [hlen2]; exact Nat.mod_lt _ hw)]
    congr 1
    simp only [hlen1, hlen2]
    have hmod_qp : ((s + j) % (q * p)) % p = (s + j) % p := by
      have hdiv := Nat.div_add_mod (s + j) (q * p)
      have heq : (s + j) % (q * p) + ((s + j) / (q * p) * q) * p = s + j := by
        rw [Nat.mul_assoc, Nat.mul_comm ((s + j) / (q * p)) (q * p)]; omega
      conv => rhs; rw [← heq]
      rw [Nat.add_mul_mod_self_right]
    dsimp [p]
    rw [hmod_qp, Nat.add_mod]

private theorem repeatWord_take_mul_add_s21 (q : Nat) (u : List Bool) (a b : Nat)
    (haq : a ≤ q) (hb : b < u.length) (h_last : a = q → b = 0) :
    ones ((repeatWord q u).take (a * u.length + b)) = a * ones u + ones (u.take b) := by
  induction q generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    have hb0 : b = 0 := h_last rfl
    subst hb0
    simp [repeatWord, ones]
  | succ q ih =>
    cases a with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, repeatWord]
      rw [List.take_append_of_le_length (Nat.le_of_lt hb)]
    | succ a' =>
      simp only [repeatWord, Nat.succ_mul]
      have hlen_u : u.length ≤ (a' * u.length + u.length + b) := by omega
      rw [take_append_s21, List.take_of_length_le hlen_u, ones_append]
      have hsub : a' * u.length + u.length + b - u.length = a' * u.length + b := by omega
      rw [hsub, ih a' (by omega) (fun hq => h_last (by omega))]
      omega

private theorem repeatWord_take_le_s21 (q : Nat) (u : List Bool) (L : Nat)
    (hq : 1 ≤ q) (hL : L ≤ u.length) :
    (repeatWord q u).take L = u.take L := by
  cases q with
  | zero => omega
  | succ q' =>
    simp only [repeatWord]
    exact List.take_append_of_le_length hL

private theorem repeatWord_take_prefix_s21 (q : Nat) (u : List Bool) (L : Nat)
    (hq : 1 ≤ q) (hp : u.length ≤ L) :
    ((repeatWord q u).take L).take u.length = u := by
  cases q with
  | zero => omega
  | succ q' =>
    rw [List.take_take, Nat.min_eq_left hp]
    simp only [repeatWord]
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]

private theorem nodup_map_inj_s21 {α β : Type _} (f : α → β) (l : List α)
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      have heq := hinj y (List.mem_cons_of_mem _ hy) a (List.mem_cons_self _ _) hfy
      exact hnd.1 (heq ▸ hy)
    · exact ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

/-- Exact cyclic complexity invariance under word repetition (`E-3`: proved via `truncP`/`padQ` bijection). -/
theorem cycComplexity_repeatWord (q : Nat) (w : List Bool) (L : Nat)
    (hq : 1 ≤ q) (hp : 1 ≤ w.length) :
    cycComplexity (repeatWord q w) L = cycComplexity w L := by
  let p := w.length
  let d := repeatWord q w
  let ds_d := dedupWords (cyclicWindows d L)
  let ds_w := dedupWords (cyclicWindows w L)
  have hinv_d := dedupWords_invariants (cyclicWindows d L)
  have hinv_w := dedupWords_invariants (cyclicWindows w L)
  have hlen_d : d.length = q * p := repeatWord_length_s21 q w
  have hd_mem_rep : ∀ z ∈ ds_d, ∃ s < p, z = (repeatWord q (rotL s w)).take L := by
    intro z hz
    have hmem := (hinv_d.2 z).mp hz
    rcases List.mem_map.mp hmem with ⟨s, hs_mem, rfl⟩
    refine ⟨s % p, Nat.mod_lt _ hp, ?_⟩
    unfold cyclicWindow
    rw [rotL_repeatWord_s21 s q w hq hp]
  have hw_mem_rep : ∀ u ∈ ds_w, ∃ s < p, u = (rotL s w).take L := by
    intro u hu
    have hmem := (hinv_w.2 u).mp hu
    rcases List.mem_map.mp hmem with ⟨s, hs_mem, rfl⟩
    exact ⟨s, List.mem_range.mp hs_mem, rfl⟩
  let truncP : List Bool → List Bool := fun z => z.take p
  let padQ : List Bool → List Bool := fun u => (repeatWord q u).take L
  have hle1 : ds_d.length ≤ ds_w.length := by
    apply nodup_length_le_of_subset (ds_d.map truncP) ds_w
    · apply nodup_map_inj_s21 truncP ds_d hinv_d.1
      intro z1 hz1 z2 hz2 htr
      obtain ⟨s1, _, rfl⟩ := hd_mem_rep z1 hz1
      obtain ⟨s2, _, rfl⟩ := hd_mem_rep z2 hz2
      by_cases hLp : L ≤ p
      · have he1 : ((repeatWord q (rotL s1 w)).take L).take p = (repeatWord q (rotL s1 w)).take L := by
          rw [List.take_take, Nat.min_eq_right hLp]
        have he2 : ((repeatWord q (rotL s2 w)).take L).take p = (repeatWord q (rotL s2 w)).take L := by
          rw [List.take_take, Nat.min_eq_right hLp]
        dsimp [truncP] at htr
        rw [he1, he2] at htr
        exact htr
      · have hpL : p ≤ L := by omega
        have hu1 : ((repeatWord q (rotL s1 w)).take L).take p = rotL s1 w := by
          have h := repeatWord_take_prefix_s21 q (rotL s1 w) L hq (by rw [rotL_length]; exact hpL)
          rw [rotL_length] at h; exact h
        have hu2 : ((repeatWord q (rotL s2 w)).take L).take p = rotL s2 w := by
          have h := repeatWord_take_prefix_s21 q (rotL s2 w) L hq (by rw [rotL_length]; exact hpL)
          rw [rotL_length] at h; exact h
        dsimp [truncP] at htr
        rw [hu1, hu2] at htr
        rw [htr]
    · intro x hx
      rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hd_mem_rep z hz
      apply (hinv_w.2 _).mpr
      refine List.mem_map.mpr ⟨s, List.mem_range.mpr hs, ?_⟩
      unfold cyclicWindow
      by_cases hLp : L ≤ p
      · dsimp [truncP]
        rw [repeatWord_take_le_s21 q (rotL s w) L hq (by rw [rotL_length]; exact hLp),
            List.take_take, Nat.min_eq_right hLp]
      · have hpL : p ≤ L := by omega
        dsimp [truncP]
        have hu := repeatWord_take_prefix_s21 q (rotL s w) L hq (by rw [rotL_length]; exact hpL)
        rw [rotL_length] at hu
        rw [hu, List.take_of_length_le (by rw [rotL_length]; exact hpL)]
    |> fun h => by rwa [List.length_map] at h
  have hle2 : ds_w.length ≤ ds_d.length := by
    apply nodup_length_le_of_subset (ds_w.map padQ) ds_d
    · apply nodup_map_inj_s21 padQ ds_w hinv_w.1
      intro u1 hu1 u2 hu2 hpd
      obtain ⟨s1, _, rfl⟩ := hw_mem_rep u1 hu1
      obtain ⟨s2, _, rfl⟩ := hw_mem_rep u2 hu2
      by_cases hLp : L ≤ p
      · have hp1 : padQ ((rotL s1 w).take L) = (rotL s1 w).take L := by
          dsimp [padQ]
          have htake_len : ((rotL s1 w).take L).length = L := by
            rw [List.length_take, rotL_length]; exact Nat.min_eq_left hLp
          rw [repeatWord_take_le_s21 q ((rotL s1 w).take L) L hq (by omega),
              List.take_take, Nat.min_self]
        have hp2 : padQ ((rotL s2 w).take L) = (rotL s2 w).take L := by
          dsimp [padQ]
          have htake_len : ((rotL s2 w).take L).length = L := by
            rw [List.length_take, rotL_length]; exact Nat.min_eq_left hLp
          rw [repeatWord_take_le_s21 q ((rotL s2 w).take L) L hq (by omega),
              List.take_take, Nat.min_self]
        rw [hp1, hp2] at hpd
        exact hpd
      · have hpL : p ≤ L := by omega
        have ht1 : ((rotL s1 w).take L) = rotL s1 w :=
          List.take_of_length_le (by rw [rotL_length]; exact hpL)
        have ht2 : ((rotL s2 w).take L) = rotL s2 w :=
          List.take_of_length_le (by rw [rotL_length]; exact hpL)
        rw [ht1, ht2] at hpd ⊢
        have hpr1 := repeatWord_take_prefix_s21 q (rotL s1 w) L hq (by rw [rotL_length]; exact hpL)
        have hpr2 := repeatWord_take_prefix_s21 q (rotL s2 w) L hq (by rw [rotL_length]; exact hpL)
        rw [rotL_length] at hpr1 hpr2
        dsimp [padQ] at hpd
        have htake_p := congrArg (fun l => List.take p l) hpd
        dsimp [p] at htake_p
        rwa [hpr1, hpr2] at htake_p
    · intro x hx
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hw_mem_rep u hu
      apply (hinv_d.2 _).mpr
      refine List.mem_map.mpr ⟨s, List.mem_range.mpr (by rw [hlen_d]; exact Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_left p hq)), ?_⟩
      unfold cyclicWindow
      dsimp [padQ]
      rw [rotL_repeatWord_s21 s q w hq hp, Nat.mod_eq_of_lt hs]
      by_cases hLp : L ≤ p
      · have htake_len : ((rotL s w).take L).length = L := by
          rw [List.length_take, rotL_length]; exact Nat.min_eq_left hLp
        rw [repeatWord_take_le_s21 q ((rotL s w).take L) L hq (by omega),
            repeatWord_take_le_s21 q (rotL s w) L hq (by rw [rotL_length]; exact hLp),
            List.take_take, Nat.min_self]
      · have hpL : p ≤ L := by omega
        have hfull : (rotL s w).take L = rotL s w :=
          List.take_of_length_le (by rw [rotL_length]; exact hpL)
        rw [hfull]
    |> fun h => by rwa [List.length_map] at h
  exact Nat.le_antisymm hle1 hle2

/-- Exact deficit invariance under word repetition: `deficitMinus (repeatWord q w) = deficitMinus w`. -/
theorem deficitMinus_repeatWord (q : Nat) (w : List Bool)
    (hq : 1 ≤ q) (hp : 1 ≤ w.length) :
    deficitMinus (repeatWord q w) = deficitMinus w := by
  let p := w.length
  let r' := ones w
  let d := repeatWord q w
  have hd_len : d.length = q * p := repeatWord_length_s21 q w
  have hd_ones : ones d = q * r' := ones_repeatWord_s21 q w
  have hqp : 1 ≤ q * p := Nat.mul_pos hq hp
  have hle1 : deficitMinus d ≤ deficitMinus w := by
    apply deficitMinus_le_of_spec d (by rw [hd_len]; exact hqp) (deficitMinus w)
    intro s hs i hi
    rw [hd_len] at hs hi
    rw [hd_len, hd_ones]
    have hrot : rotL s d = repeatWord q (rotL (s % p) w) := rotL_repeatWord_s21 s q w hq hp
    rw [hrot]
    let u := rotL (s % p) w
    have hu_len : u.length = p := rotL_length _ w
    have hu_ones : ones u = r' := ones_rotL _ w
    by_cases hi_top : i = q * p
    · subst hi_top
      have htake_full : (repeatWord q u).take (q * p) = repeatWord q u := by
        apply List.take_of_length_le; rw [repeatWord_length_s21, hu_len]; exact Nat.le_refl _
      rw [htake_full, ones_repeatWord_s21, hu_ones]
      rw [Nat.mul_add, Nat.mul_comm (q * p) (q * r')]
      exact Nat.le_add_right _ _
    · have hi_lt : i < q * p := by omega
      let a := i / p
      let b := i % p
      have hdiv_i : i = a * p + b := by
        have := Nat.div_add_mod i p; rw [Nat.mul_comm] at this; exact this.symm
      have hb_lt : b < p := Nat.mod_lt i hp
      have ha_lt : a < q := by
        apply Classical.byContradiction
        intro hge
        have hle : q ≤ a := by omega
        have hmul : q * p ≤ a * p := Nat.mul_le_mul_right p hle
        omega
      have htake_ones : ones ((repeatWord q u).take i) = a * r' + ones (u.take b) := by
        rw [show i = a * u.length + b by rw [hu_len]; exact hdiv_i]
        rw [repeatWord_take_mul_add_s21 q u a b (by omega) (by rw [hu_len]; exact hb_lt) (fun h => by omega),
            hu_ones]
      rw [htake_ones]
      have hspec := deficitMinus_spec w hp (s % p) (Nat.mod_lt s hp) b (by omega)
      have hmul_q : q * (b * r') ≤ q * (p * (ones (u.take b) + deficitMinus w)) :=
        Nat.mul_le_mul_left q hspec
      have hL : i * (q * r') = q * (p * (a * r')) + q * (b * r') := by
        rw [hdiv_i, Nat.add_mul]; ac_rfl
      have hR : q * p * (a * r' + ones (u.take b) + deficitMinus w) =
          q * (p * (a * r')) + q * (p * (ones (u.take b) + deficitMinus w)) := by
        rw [Nat.add_assoc, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
      rw [hL, hR]
      omega
  have hle2 : deficitMinus w ≤ deficitMinus d := by
    apply deficitMinus_le_of_spec w hp (deficitMinus d)
    intro s hs i hi
    have hs_qp : s < d.length := by rw [hd_len]; exact Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_left p hq)
    have hi_qp : i ≤ d.length := by rw [hd_len]; exact Nat.le_trans hi (Nat.le_mul_of_pos_left p hq)
    have hspec := deficitMinus_spec d (by rw [hd_len]; exact hqp) s hs_qp i hi_qp
    rw [hd_len, hd_ones, rotL_repeatWord_s21 s q w hq hp, Nat.mod_eq_of_lt hs,
        repeatWord_take_le_s21 q (rotL s w) i hq (by rw [rotL_length]; exact hi)] at hspec
    have hL : q * (i * ones w) = i * (q * r') := by dsimp [r']; ac_rfl
    have hR : q * (w.length * (ones ((rotL s w).take i) + deficitMinus d)) =
        q * p * (ones ((rotL s w).take i) + deficitMinus d) := by dsimp [p]; ac_rfl
    have hq_mul : q * (i * ones w) ≤ q * (w.length * (ones ((rotL s w).take i) + deficitMinus d)) := by
      rw [hL, hR]; exact hspec
    exact Nat.le_of_mul_le_mul_left hq_mul hq
  exact Nat.le_antisymm hle1 hle2

/-! ## Section 2: Lemma P — Parity-Prefix Pigeonhole mod `2^L` (`S21-Lemma-P-Pigeonhole`) -/

/-- **Lemma P (`lemma_P_pigeonhole`, Tier 1, Novelty `(a)`/`(d)` per Gate `G4`)**:
    Standalone pure-`Init` wrapper of the classical parity-prefix pigeonhole principle mod `2^L`
    (Terras 1976; Eliahou 1993; Halbeisen–Hungerbühler 1997; Simons–de Weger 2005; cf.
    `Stage19Half2Results.lemma3_1_generalized_complexity`). For any primitive integer `T`-cycle
    of length `N ≥ 1` with parity word `W = parityWord N x0`, `cycComplexity W L < N` forces
    `2^L ≤ cycleMax N x0`. -/
theorem lemma_P_pigeonhole (N x0 : Nat) (hN : 1 ≤ N)
    (hcyc : iterT N x0 = x0)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (L : Nat) (hcomp : cycComplexity (parityWord N x0) L < N) :
    2 ^ L ≤ cycleMax N x0 := by
  let W := parityWord N x0
  have hW_len : W.length = N := parityWord_length N x0
  apply Classical.byContradiction
  intro hnot
  have hmax_lt : cycleMax N x0 < 2 ^ L := by omega
  have hall_lt : ∀ t < N, iterT t x0 < 2 ^ L := fun t ht =>
    Nat.lt_of_le_of_lt (iterT_le_cycleMax_s21 N x0 t ht) hmax_lt
  obtain ⟨t1, t2, ht12, ht2N, hwin⟩ := cycComplexity_lt_imp_dup W L (by rwa [hW_len])
  rw [hW_len] at ht2N
  have hpar_cyc : ∀ t : Nat, parity t x0 = parity (t % N) x0 := fun t => by
    unfold parity; rw [iterT_mod_cyc_s21 hN hcyc t]
  have hpar_win : ∀ j < L, parity (t1 + j) x0 = parity (t2 + j) x0 := by
    intro j hj
    by_cases hLN : L ≤ N
    · have hjN : j < N := Nat.lt_of_lt_of_le hj hLN
      have hlen_win : ∀ t, (cyclicWindow W L t).length = L := fun t => by
        simp [cyclicWindow, List.length_take, rotL_length, hW_len, Nat.min_eq_left hLN]
      have hbit := congrArg (fun l => l[j]?) hwin
      have hget : ∀ t, (cyclicWindow W L t)[j]? = some (decide (parity (t + j) x0 = 1)) := fun t => by
        have hj_win : j < (cyclicWindow W L t).length := by rw [hlen_win]; exact hj
        rw [List.getElem?_eq_getElem hj_win]
        congr 1
        simp only [cyclicWindow, List.getElem_take]
        rw [rotL_getElem t W j (by rw [rotL_length, hW_len]; exact hjN)]
        simp only [hW_len]
        rw [parityWord_getElem_s21 N x0 ((t + j) % N) (Nat.mod_lt _ hN)]
        congr 1
        rw [← hpar_cyc (t + j)]
      dsimp only at hbit
      rw [hget t1, hget t2] at hbit
      injection hbit with hdec
      by_cases hp1 : parity (t1 + j) x0 = 1
      · simp only [hp1, decide_True] at hdec
        have hp2 : parity (t2 + j) x0 = 1 := of_decide_eq_true hdec.symm
        omega
      · have hp1_0 : parity (t1 + j) x0 = 0 := by unfold parity at hp1 ⊢; omega
        simp only [hp1, decide_False] at hdec
        have hp2_not : parity (t2 + j) x0 ≠ 1 := of_decide_eq_false hdec.symm
        have hp2_0 : parity (t2 + j) x0 = 0 := by unfold parity at hp2_not ⊢; omega
        omega
    · have hNL : N ≤ L := by omega
      have hrot1 : cyclicWindow W L t1 = rotL t1 W := by
        unfold cyclicWindow; apply List.take_of_length_le; rw [rotL_length, hW_len]; exact hNL
      have hrot2 : cyclicWindow W L t2 = rotL t2 W := by
        unfold cyclicWindow; apply List.take_of_length_le; rw [rotL_length, hW_len]; exact hNL
      rw [hrot1, hrot2] at hwin
      let m := j % N
      have hmN : m < N := Nat.mod_lt j hN
      have hbit := congrArg (fun l => l[m]?) hwin
      have hget : ∀ t, (rotL t W)[m]? = some (decide (parity (t + j) x0 = 1)) := fun t => by
        have hm_rot : m < (rotL t W).length := by rw [rotL_length, hW_len]; exact hmN
        rw [List.getElem?_eq_getElem hm_rot, rotL_getElem t W m hm_rot]
        simp only [hW_len]
        have hmod_m : (t + m) % N = (t + j) % N := by
          dsimp [m]; rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod]
        simp only [hmod_m, parityWord_getElem_s21 N x0 ((t + j) % N) (Nat.mod_lt _ hN)]
        congr 1
        rw [← hpar_cyc (t + j)]
      dsimp only at hbit
      rw [hget t1, hget t2] at hbit
      injection hbit with hdec
      by_cases hp1 : parity (t1 + j) x0 = 1
      · simp only [hp1, decide_True] at hdec
        have hp2 : parity (t2 + j) x0 = 1 := of_decide_eq_true hdec.symm
        omega
      · have hp1_0 : parity (t1 + j) x0 = 0 := by unfold parity at hp1 ⊢; omega
        simp only [hp1, decide_False] at hdec
        have hp2_not : parity (t2 + j) x0 ≠ 1 := of_decide_eq_false hdec.symm
        have hp2_0 : parity (t2 + j) x0 = 0 := by unfold parity at hp2_not ⊢; omega
        omega
  have heq := iterT_eq_of_parity_window_eq_s21 (hall_lt t1 (by omega)) (hall_lt t2 ht2N) hpar_win
  exact hprim t1 t2 ht12 ht2N heq.symm

/-- **Corollary P1b (`lemma_P_L_lt_N`, Tier 1, `(d)`)**:
    For a primitive integer `T`-cycle of period `N ≥ 1`, `cycComplexity (parityWord N x0) L < N → L < N`. -/
theorem lemma_P_L_lt_N (N x0 : Nat) (hN : 1 ≤ N)
    (hcyc : iterT N x0 = x0)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (L : Nat) (hcomp : cycComplexity (parityWord N x0) L < N) : L < N := by
  apply Classical.byContradiction
  intro hge
  have hNL : N ≤ L := by omega
  let W := parityWord N x0
  have hW_len : W.length = N := parityWord_length N x0
  obtain ⟨t1, t2, ht12, ht2N, hwin⟩ := cycComplexity_lt_imp_dup W L (by rwa [hW_len])
  rw [hW_len] at ht2N
  have hrot1 : cyclicWindow W L t1 = rotL t1 W := by
    unfold cyclicWindow; apply List.take_of_length_le; rw [rotL_length, hW_len]; exact hNL
  have hrot2 : cyclicWindow W L t2 = rotL t2 W := by
    unfold cyclicWindow; apply List.take_of_length_le; rw [rotL_length, hW_len]; exact hNL
  rw [hrot1, hrot2] at hwin
  have hpar_all : ∀ j : Nat, parity j (iterT t1 x0) = parity j (iterT t2 x0) := by
    intro j
    unfold parity
    rw [← iterT_add_s21 t1 j x0, ← iterT_add_s21 t2 j x0]
    let m := j % N
    have hmN : m < N := Nat.mod_lt j hN
    have hbit := congrArg (fun l => l[m]?) hwin
    have hget : ∀ t, (rotL t W)[m]? = some (decide (parity (t + j) x0 = 1)) := fun t => by
      have hm_rot : m < (rotL t W).length := by rw [rotL_length, hW_len]; exact hmN
      rw [List.getElem?_eq_getElem hm_rot, rotL_getElem t W m hm_rot]
      simp only [hW_len]
      have hmod_m : (t + m) % N = (t + j) % N := by
        dsimp [m]; rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.add_mod]
      simp only [hmod_m, parityWord_getElem_s21 N x0 ((t + j) % N) (Nat.mod_lt _ hN)]
      congr 1
      unfold parity
      rw [iterT_mod_cyc_s21 hN hcyc (t + j)]
    dsimp only at hbit
    rw [hget t1, hget t2] at hbit
    injection hbit with hdec
    by_cases hp1 : parity (t1 + j) x0 = 1
    · simp only [hp1, decide_True] at hdec
      have hp2 : parity (t2 + j) x0 = 1 := of_decide_eq_true hdec.symm
      unfold parity at hp1 hp2; omega
    · have hp1_0 : parity (t1 + j) x0 = 0 := by unfold parity at hp1 ⊢; omega
      simp only [hp1, decide_False] at hdec
      have hp2_not : parity (t2 + j) x0 ≠ 1 := of_decide_eq_false hdec.symm
      have hp2_0 : parity (t2 + j) x0 = 0 := by unfold parity at hp2_not ⊢; omega
      unfold parity at hp1_0 hp2_0; omega
  exact hprim t1 t2 ht12 ht2N (parity_injective_on_Nat hpar_all)

/-- **Lemma P2 (`lemma_P_2adic`, Tier 1, `(d)`)**:
    2-adic congruence on `ℚ ∩ ℤ_{(2)}`: equal length-`L` cyclic windows (`1 ≤ L ≤ W.length`)
    force `2^L ∣ C(rotL t1 W) - C(rotL t2 W)` in `Int` (using `List.take_append_drop` per `E-1`).
    Note (`E-2`): for rational `319/13` at `(8, 5)`, `x_max = 842/13 > 2^6`, whereas `101/47`,
    `1907/233`, and `185503/45641` exhibit `x_max < 2^L` because odd `|D| > 1` absorbs `2^L`. -/
theorem lemma_P_2adic (W : List Bool) (L t1 t2 : Nat)
    (_hL : 1 ≤ L) (hLN : L ≤ W.length)
    (hwin : cyclicWindow W L t1 = cyclicWindow W L t2) :
    ((2 ^ L : Nat) : Int) ∣ (wordC (rotL t1 W) : Int) - (wordC (rotL t2 W) : Int) := by
  let wL := cyclicWindow W L t1
  let r1 := (rotL t1 W).drop L
  let r2 := (rotL t2 W).drop L
  have hsp1 : wL ++ r1 = rotL t1 W := List.take_append_drop L (rotL t1 W)
  have hsp2 : wL ++ r2 = rotL t2 W := by
    dsimp [wL]; rw [hwin]; exact List.take_append_drop L (rotL t2 W)
  have hwL_len : wL.length = L := by
    dsimp [wL, cyclicWindow]; rw [List.length_take, rotL_length]; exact Nat.min_eq_left hLN
  have hones_r : ones r1 = ones r2 := by
    have ho1 : ones wL + ones r1 = ones W := by rw [← ones_append, hsp1, ones_rotL]
    have ho2 : ones wL + ones r2 = ones W := by rw [← ones_append, hsp2, ones_rotL]
    omega
  have hc1 : wordC (rotL t1 W) = 3 ^ ones r1 * wordC wL + 2 ^ L * wordC r1 := by
    rw [← hsp1, wordC_append, hwL_len]
  have hc2 : wordC (rotL t2 W) = 3 ^ ones r1 * wordC wL + 2 ^ L * wordC r2 := by
    rw [← hsp2, wordC_append, hwL_len, hones_r]
  refine ⟨(wordC r1 : Int) - (wordC r2 : Int), ?_⟩
  rw [hc1, hc2, Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.mul_sub]
  omega

/-! ## Section 3: Lemma C — Deficit Upper Bound on `wordC` (`S21-Lemma-C-DeficitBound`, Tier 1, `(d)`) -/

private theorem sumPow2Pow3_le_mul_of_term_le_s21 (is : List Nat) (B : Nat)
    (hterm : ∀ (m : Nat) (hm : m < is.length), 2 ^ (is[m]) * 3 ^ (is.length - 1 - m) ≤ B) :
    sumPow2Pow3 is ≤ is.length * B := by
  induction is with
  | nil => simp [sumPow2Pow3]
  | cons i rest ih =>
    simp only [List.length_cons, sumPow2Pow3]
    have h0 := hterm 0 (by simp)
    simp only [List.getElem_cons_zero, List.length_cons, Nat.sub_zero, Nat.add_sub_cancel] at h0
    have hrest : ∀ (m : Nat) (hm : m < rest.length),
        2 ^ (rest[m]) * 3 ^ (rest.length - 1 - m) ≤ B := fun m hm => by
      have hm' := hterm (m + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, List.length_cons] at hm'
      have hexp : rest.length + 1 - 1 - (m + 1) = rest.length - 1 - m := by omega
      rwa [hexp] at hm'
    have hih := ih hrest
    rw [Nat.succ_mul, Nat.add_comm]
    omega

/-- **Lemma C (`lemma_C_deficit_bound`, Tier 1, `(d)`)**:
    Subtraction-free pure-`Nat` bound: whenever `3^r ≤ 2^N` (`1 ≤ N`), every rotation `s`
    satisfies `wordC (rotL s W) ≤ r * 2^(N - 1) * 3^(deficitMinus W)`.
    (Excludes no cycles on its own; requires `3^r ≤ 2^N`, cf. minimal violation at `(7, 6)`.) -/
theorem lemma_C_deficit_bound (W : List Bool) (hN : 1 ≤ W.length)
    (h32 : 3 ^ ones W ≤ 2 ^ W.length) (s : Nat) :
    wordC (rotL s W) ≤ ones W * 2 ^ (W.length - 1) * 3 ^ (deficitMinus W) := by
  let N := W.length
  let r := ones W
  let Δ := deficitMinus W
  by_cases hr0 : r = 0
  · have hones_rot : ones (rotL s W) = 0 := by rw [ones_rotL]; exact hr0
    have hlen_ind : (oneIndices (rotL s W)).length = 0 := by
      rw [oneIndices_length, hones_rot]
    have hind_nil : oneIndices (rotL s W) = [] := List.length_eq_zero.mp hlen_ind
    rw [wordC_eq_sumOneIndices, hind_nil, sumPow2Pow3]
    exact Nat.zero_le _
  · have hr : 1 ≤ r := by omega
    let s0 := s % N
    have hs0 : s0 < N := Nat.mod_lt s hN
    let d := rotL s0 W
    have hd_rot : rotL s W = d := by dsimp [d, s0, N]; exact (rotL_mod s W).symm
    have hd_len : d.length = N := rotL_length s0 W
    have hd_ones : ones d = r := ones_rotL s0 W
    have hind_len : (oneIndices d).length = r := by rw [oneIndices_length, hd_ones]
    rw [hd_rot, wordC_eq_sumOneIndices]
    have hterm : ∀ (m : Nat) (hm : m < (oneIndices d).length),
        2 ^ ((oneIndices d)[m]) * 3 ^ ((oneIndices d).length - 1 - m) ≤ 2 ^ (N - 1) * 3 ^ Δ := by
      intro m hm
      have hm_r : m < r := by rwa [hind_len] at hm
      obtain ⟨him_lt, _, _, hoi_eq⟩ := oneIndices_take_spec d m hm
      let im := (oneIndices d)[m]
      let i := im + 1
      let oi := m + 1
      have him_lt_N : im < N := by rw [← hd_len]; exact him_lt
      have hi_le : i ≤ N := by dsimp [i]; omega
      have hoi_le : oi ≤ r := by dsimp [oi]; omega
      have hoi_d : ones (d.take i) = oi := hoi_eq
      have hdef := deficitMinus_spec W hN s0 hs0 i hi_le
      rw [hoi_d] at hdef
      have hexp_3 : (r - oi) * N ≤ Δ * N + (N - i) * r := by
        have hrN1 : r * N = i * r + (N - i) * r := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hi_le, Nat.mul_comm]
        have hrN2 : r * N = (r - oi) * N + oi * N := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hoi_le]
        have hdef' : i * r ≤ oi * N + Δ * N := by
          rw [Nat.mul_add, Nat.mul_comm N oi, Nat.mul_comm N Δ] at hdef
          exact hdef
        omega
      have hpow3 : 3 ^ ((r - oi) * N) ≤ 3 ^ (Δ * N) * 2 ^ ((N - i) * N) := by
        calc 3 ^ ((r - oi) * N)
            ≤ 3 ^ (Δ * N + (N - i) * r) := Nat.pow_le_pow_right (by decide) hexp_3
          _ = 3 ^ (Δ * N) * 3 ^ ((N - i) * r) := Nat.pow_add 3 (Δ * N) ((N - i) * r)
          _ = 3 ^ (Δ * N) * (3 ^ r) ^ (N - i) := by congr 1; rw [Nat.mul_comm (N - i) r, Nat.pow_mul]
          _ ≤ 3 ^ (Δ * N) * (2 ^ N) ^ (N - i) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h32 (N - i))
          _ = 3 ^ (Δ * N) * 2 ^ ((N - i) * N) := by rw [← Nat.pow_mul, Nat.mul_comm N (N - i)]
      have hpow_N : (2 ^ im * 3 ^ (r - oi)) ^ N ≤ (2 ^ (N - 1) * 3 ^ Δ) ^ N := by
        have him_exp : im + (N - i) = N - 1 := by dsimp [i]; omega
        calc (2 ^ im * 3 ^ (r - oi)) ^ N
            = 2 ^ (im * N) * 3 ^ ((r - oi) * N) := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
          _ ≤ 2 ^ (im * N) * (3 ^ (Δ * N) * 2 ^ ((N - i) * N)) :=
              Nat.mul_le_mul_left _ hpow3
          _ = (2 ^ (im * N) * 2 ^ ((N - i) * N)) * 3 ^ (Δ * N) := by ac_rfl
          _ = 2 ^ ((im + (N - i)) * N) * 3 ^ (Δ * N) := by rw [← Nat.pow_add, ← Nat.add_mul]
          _ = 2 ^ ((N - 1) * N) * 3 ^ (Δ * N) := by rw [him_exp]
          _ = (2 ^ (N - 1) * 3 ^ Δ) ^ N := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      have hroot := le_of_pow_le_pow_left_s21 hN hpow_N
      have hexp_m : (oneIndices d).length - 1 - m = r - oi := by
        rw [hind_len]; dsimp [oi]; omega
      rwa [hexp_m]
    have hsum := sumPow2Pow3_le_mul_of_term_le_s21 (oneIndices d) (2 ^ (N - 1) * 3 ^ Δ) hterm
    rw [hind_len] at hsum
    rwa [Nat.mul_assoc]

/-- Minimal `(N, r) = (7, 6)` `01^6` counterexample anchor showing `3^r ≤ 2^N` is necessary for Lemma C (`E-5(a)`). -/
theorem lemma_C_minimal_violation_7_6 :
    let W := [false, true, true, true, true, true, true]
    W.length = 7 ∧ ones W = 6 ∧ 2 ^ 7 < 3 ^ 6 ∧ deficitMinus W = 1 ∧
      6 * 2 ^ 6 * 3 ^ 1 < wordC W := by
  decide

/-! ## Section 4: Theorem CDE — Parameterized, Tier 1, Global Rhin Tier 2, & Non-Primitive (`S21-Theorem-CDE`) -/

/-- **Theorem CDE-Param (`theorem_CDE_param`, Tier 1 given `hF`, `(b)`)**:
    For any primitive integer `T`-cycle (`N ≥ 2`, `1 ≤ r < N`) with `2^(N-1) ≤ F * (2^N - 3^r)`
    and `2^L > F * r * 3^(deficitMinus (parityWord N x0))`, necessarily
    `cycComplexity (parityWord N x0) L = N`. -/
theorem theorem_CDE_param (N r x0 F L : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hF : 2 ^ (N - 1) ≤ F * (2 ^ N - 3 ^ r))
    (hL : F * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L) :
    cycComplexity (parityWord N x0) L = N := by
  have _ := hrN
  let W := parityWord N x0
  have hW_len : W.length = N := parityWord_length N x0
  have hW_ones : ones W = r := by dsimp [W]; rw [ones_parityWord, hodd]
  have h3lt2 : 3 ^ r < 2 ^ N := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr)
  have hle_N : cycComplexity W L ≤ N := by
    have := cycComplexity_le_length W L; rwa [hW_len] at this
  apply Classical.byContradiction
  intro hne
  have hlt_N : cycComplexity W L < N := by dsimp [W] at hle_N hne ⊢; omega
  have hP : 2 ^ L ≤ cycleMax N x0 := lemma_P_pigeonhole N x0 (by omega) hcyc hprim L hlt_N
  obtain ⟨jmax, _hjmax, hmax_eq⟩ := exists_iterT_eq_cycleMax_s21 N x0 (by omega)
  have hrot := (cycle_rotL_trajectory x0 N jmax (by omega) hcyc).2
  rw [hodd, hmax_eq] at hrot
  have hC := lemma_C_deficit_bound W (by rw [hW_len]; omega) (by rw [hW_len, hW_ones]; exact Nat.le_of_lt h3lt2) jmax
  rw [hW_len, hW_ones] at hC
  have hchain : 2 ^ (N - 1) * 2 ^ L ≤ 2 ^ (N - 1) * (F * r * 3 ^ (deficitMinus W)) := by
    calc 2 ^ (N - 1) * 2 ^ L
        ≤ (F * (2 ^ N - 3 ^ r)) * 2 ^ L := Nat.mul_le_mul_right _ hF
      _ = F * ((2 ^ N - 3 ^ r) * 2 ^ L) := by ac_rfl
      _ ≤ F * ((2 ^ N - 3 ^ r) * cycleMax N x0) := Nat.mul_le_mul_left F (Nat.mul_le_mul_left _ hP)
      _ = F * wordC (rotL jmax W) := by rw [hrot]
      _ ≤ F * (r * 2 ^ (N - 1) * 3 ^ (deficitMinus W)) := Nat.mul_le_mul_left F hC
      _ = 2 ^ (N - 1) * (F * r * 3 ^ (deficitMinus W)) := by ac_rfl
  have h2_pos : 0 < 2 ^ (N - 1) := Nat.pow_pos (by decide)
  have hle_L := Nat.le_of_mul_le_mul_left hchain h2_pos
  dsimp [W] at hle_L
  omega

/-- **Theorem CDE-LargeN (`theorem_CDE_largeN`, Tier 1, `(d)` parameterized `F = 1` corollary)**:
    When `2 * 3^r ≤ 2^N`, `r * 3^(deficitMinus (parityWord N x0)) < 2^L` forces
    `cycComplexity (parityWord N x0) L = N`. -/
theorem theorem_CDE_largeN (N r x0 L : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hlarge : 2 * 3 ^ r ≤ 2 ^ N)
    (hL : r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L) :
    cycComplexity (parityWord N x0) L = N := by
  have hpowN : 2 ^ N = 2 * 2 ^ (N - 1) := by
    have : N = (N - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have hF : 2 ^ (N - 1) ≤ 1 * (2 ^ N - 3 ^ r) := by omega
  exact theorem_CDE_param N r x0 1 L hN hr hrN hcyc hodd hprim hF (by simpa using hL)

/-- **Theorem CDE-Tier1 (`theorem_CDE_unconditional_below`, Tier 1, `(b)`)**:
    Unconditionally (zero `Log23IrrationalityMeasure`, zero Barina), whenever
    `2 * 3^r ≤ 2^N ∨ r < 623,217,985`, every primitive integer `T`-cycle satisfies
    `4723957906 * r * 3^(deficitMinus (parityWord N x0)) < 2^L → cycComplexity (parityWord N x0) L = N`. -/
theorem theorem_CDE_unconditional_below (N r x0 L : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hbelow : 2 * 3 ^ r ≤ 2 ^ N ∨ r < 623217985)
    (hL : 4723957906 * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L) :
    cycComplexity (parityWord N x0) L = N := by
  have hpowN : 2 ^ N = 2 * 2 ^ (N - 1) := by
    have : N = (N - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have hF : 2 ^ (N - 1) ≤ 4723957906 * (2 ^ N - 3 ^ r) := by
    rcases hbelow with h23 | hr_lt
    · have h1 : 2 ^ (N - 1) ≤ 2 ^ N - 3 ^ r := by omega
      have hmul : 1 * (2 ^ N - 3 ^ r) ≤ 4723957906 * (2 ^ N - 3 ^ r) :=
        Nat.mul_le_mul_right _ (by decide)
      omega
    · have h3lt2 : 3 ^ r < 2 ^ N := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr)
      have h2N := (tier1_denom_lower_623217985 hr hr_lt h3lt2).2
      omega
  exact theorem_CDE_param N r x0 4723957906 L hN hr hrN hcyc hodd hprim hF hL

/-- Piecewise Tier-1 CDE corollary using `F_tier1_pw r` for finite-range `1 ≤ r < 623,217,985`. -/
theorem theorem_CDE_unconditional_below_pw (N r x0 L : Nat)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hr_lt : r < 623217985)
    (hL : (F_tier1_pw r + 1) * r * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ (L + 1)) :
    cycComplexity (parityWord N x0) L = N := by
  have _ := hrN
  let W := parityWord N x0
  have hW_len : W.length = N := parityWord_length N x0
  have hW_ones : ones W = r := by dsimp [W]; rw [ones_parityWord, hodd]
  have h3lt2 : 3 ^ r < 2 ^ N := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr)
  have hle_N : cycComplexity W L ≤ N := by
    have := cycComplexity_le_length W L; rwa [hW_len] at this
  apply Classical.byContradiction
  intro hne
  have hlt_N : cycComplexity W L < N := by dsimp [W] at hle_N hne ⊢; omega
  have hP : 2 ^ L ≤ cycleMax N x0 := lemma_P_pigeonhole N x0 (by omega) hcyc hprim L hlt_N
  obtain ⟨jmax, _hjmax, hmax_eq⟩ := exists_iterT_eq_cycleMax_s21 N x0 (by omega)
  have hrot := (cycle_rotL_trajectory x0 N jmax (by omega) hcyc).2
  rw [hodd, hmax_eq] at hrot
  have hC := lemma_C_deficit_bound W (by rw [hW_len]; omega) (by rw [hW_len, hW_ones]; exact Nat.le_of_lt h3lt2) jmax
  rw [hW_len, hW_ones] at hC
  have h2N := (tier1_pw_denom_lower hr hr_lt h3lt2).2
  have hpowN : 2 ^ N = 2 * 2 ^ (N - 1) := by
    have : N = (N - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have hpowL : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
  have hchain : 2 ^ (N - 1) * 2 ^ (L + 1) ≤ 2 ^ (N - 1) * ((F_tier1_pw r + 1) * r * 3 ^ (deficitMinus W)) := by
    calc 2 ^ (N - 1) * 2 ^ (L + 1)
        = (2 * 2 ^ (N - 1)) * 2 ^ L := by rw [hpowL]; ac_rfl
      _ = 2 ^ N * 2 ^ L := by rw [← hpowN]
      _ ≤ ((F_tier1_pw r + 1) * (2 ^ N - 3 ^ r)) * 2 ^ L := Nat.mul_le_mul_right _ h2N
      _ = (F_tier1_pw r + 1) * ((2 ^ N - 3 ^ r) * 2 ^ L) := by ac_rfl
      _ ≤ (F_tier1_pw r + 1) * ((2 ^ N - 3 ^ r) * cycleMax N x0) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP)
      _ = (F_tier1_pw r + 1) * wordC (rotL jmax W) := by rw [hrot]
      _ ≤ (F_tier1_pw r + 1) * (r * 2 ^ (N - 1) * 3 ^ (deficitMinus W)) := Nat.mul_le_mul_left _ hC
      _ = 2 ^ (N - 1) * ((F_tier1_pw r + 1) * r * 3 ^ (deficitMinus W)) := by ac_rfl
  have h2_pos : 0 < 2 ^ (N - 1) := Nat.pow_pos (by decide)
  have hle_L := Nat.le_of_mul_le_mul_left hchain h2_pos
  dsimp [W] at hle_L
  omega

/-- **Theorem CDE (`theorem_CDE_exclusion`, Tier 2 under `Log23IrrationalityMeasure 14 458`, `(b)`, `缩小 R`)**:
    Globally across all primitive integer `T`-cycles (`N ≥ 2`, `1 ≤ r < N`),
    `458 * r * N^14 * 3^(deficitMinus (parityWord N x0)) < 2^L` forces
    `cycComplexity (parityWord N x0) L = N`. -/
theorem theorem_CDE_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (N r x0 L : Nat) (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hprim : ∀ i j, i < j → j < N → iterT i x0 ≠ iterT j x0)
    (hL : 458 * r * N ^ 14 * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L) :
    cycComplexity (parityWord N x0) L = N := by
  have hpowN : 2 ^ N = 2 * 2 ^ (N - 1) := by
    have : N = (N - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have h3lt2 : 3 ^ r < 2 ^ N := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr)
  have hF : 2 ^ (N - 1) ≤ (458 * N ^ 14) * (2 ^ N - 3 ^ r) := by
    by_cases h23 : 2 * 3 ^ r ≤ 2 ^ N
    · have h1 : 2 ^ (N - 1) ≤ 2 ^ N - 3 ^ r := by omega
      have hN14_ge : 1 ≤ 458 * N ^ 14 := by
        have : 1 ≤ N ^ 14 := Nat.pow_pos (by omega)
        omega
      have hmul := Nat.mul_le_mul_right (2 ^ N - 3 ^ r) hN14_ge
      omega
    · have hlt23 : 2 ^ (N - 1) < 3 ^ r := by omega
      have hrhin := hlog.2 N r hN hr h3lt2
      omega
  rw [Nat.mul_right_comm 458 r (N ^ 14)] at hL
  exact theorem_CDE_param N r x0 (458 * N ^ 14) L hN hr hrN hcyc hodd hprim hF hL

private def minWhereAux_s21 (P : Nat → Bool) (lo : Nat) : Nat → Option Nat
  | 0 => none
  | len + 1 => if P lo then some lo else minWhereAux_s21 P (lo + 1) len

private theorem minWhereAux_spec_s21 (P : Nat → Bool) :
    ∀ (len lo : Nat),
      (∀ m : Nat, minWhereAux_s21 P lo len = some m →
        lo ≤ m ∧ m < lo + len ∧ P m = true ∧ ∀ m', lo ≤ m' → m' < m → P m' = false) ∧
      (minWhereAux_s21 P lo len = none → ∀ m, lo ≤ m → m < lo + len → P m = false) := by
  intro len
  induction len with
  | zero => intro lo; simp [minWhereAux_s21]; omega
  | succ len ih =>
    intro lo
    unfold minWhereAux_s21
    by_cases hp : P lo = true
    · simp only [hp, ↓reduceIte]
      constructor
      · intro m hm; injection hm with hmlo; subst hmlo
        exact ⟨Nat.le_refl _, by omega, hp, fun m' h1 h2 => by omega⟩
      · intro hnone; simp at hnone
    · have hp_f : P lo = false := by cases h : P lo <;> simp_all
      simp only [hp_f, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ih1, ih2⟩ := ih (lo + 1)
      constructor
      · intro m hm
        obtain ⟨h1, h2, h3, h4⟩ := ih1 m hm
        refine ⟨by omega, by omega, h3, fun m' hm'1 hm'2 => ?_⟩
        by_cases heq : m' = lo
        · subst heq; exact hp_f
        · exact h4 m' (by omega) hm'2
      · intro hnone m hm1 hm2
        by_cases heq : m = lo
        · subst heq; exact hp_f
        · exact ih2 hnone m (by omega) (by omega)

/-- Minimal-period reduction for any integer `T`-cycle (`1 ≤ r < N`) without swap-neighborhood hypotheses. -/
theorem cycle_minimal_period_reduction_s21 (N r x0 : Nat)
    (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r) :
    ∃ (p r' q : Nat),
      1 ≤ r' ∧ r' < p ∧ 1 ≤ q ∧ N = q * p ∧ r = q * r' ∧
      iterT p x0 = x0 ∧ oddCount p x0 = r' ∧
      (∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0) ∧
      parityWord N x0 = repeatWord q (parityWord p x0) := by
  let P : Nat → Bool := fun j => decide (iterT j x0 = x0)
  have hnot_none : minWhereAux_s21 P 1 N ≠ none := by
    intro hnone
    have hN_f := (minWhereAux_spec_s21 P N 1).2 hnone N (by omega) (by omega)
    dsimp [P] at hN_f; rw [hcyc] at hN_f; simp at hN_f
  cases hm : minWhereAux_s21 P 1 N with
  | none => exact absurd hm hnot_none
  | some p =>
    obtain ⟨hp1, hpN1, hp_true, hp_min⟩ := (minWhereAux_spec_s21 P N 1).1 p hm
    dsimp [P] at hp_true
    have hcp : iterT p x0 = x0 := of_decide_eq_true hp_true
    have hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0 := by
      intro i j hij hjp heq
      have hsub : 1 ≤ j - i := by omega
      have hlt_p : j - i < p := by omega
      have hcyc_sub : iterT (j - i) x0 = x0 := by
        calc iterT (j - i) x0 = iterT (j - i) (iterT N x0) := by rw [hcyc]
          _ = iterT (N - i + j) x0 := by rw [← iterT_add_s21]; congr 1; omega
          _ = iterT (N - i) (iterT j x0) := by rw [Nat.add_comm, iterT_add_s21]
          _ = iterT (N - i) (iterT i x0) := by rw [heq]
          _ = iterT (i + (N - i)) x0 := (iterT_add_s21 i (N - i) x0).symm
          _ = iterT N x0 := by congr 1; omega
          _ = x0 := hcyc
      have hf := hp_min (j - i) hsub hlt_p
      dsimp [P] at hf; rw [hcyc_sub] at hf; simp at hf
    have hp_dvd : N % p = 0 := by
      apply Classical.byContradiction
      intro hnz
      have h1 : 1 ≤ N % p := Nat.pos_of_ne_zero hnz
      have hlt : N % p < p := Nat.mod_lt N hp1
      have hcm : iterT (N % p) x0 = x0 := by rw [← iterT_mod_cyc_s21 hp1 hcp N]; exact hcyc
      have hf := hp_min (N % p) h1 hlt
      dsimp [P] at hf; rw [hcm] at hf; simp at hf
    let q := N / p
    have hNq : N = q * p := by
      have := Nat.div_add_mod N p; rw [hp_dvd, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
    have hq_pos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | hpq
      · rw [h0, Nat.zero_mul] at hNq; omega
      · exact hpq
    let r' := oddCount p x0
    have hcyc_mul : ∀ t : Nat, iterT (t * p) x0 = x0 := by
      intro t
      induction t with
      | zero => simp [iterT]
      | succ m ihm => rw [Nat.succ_mul, iterT_add_s21, ihm, hcp]
    have hr_mul : oddCount (q * p) x0 = q * oddCount p x0 := by
      have hgen : ∀ t : Nat, oddCount (t * p) x0 = t * oddCount p x0 := by
        intro t
        induction t with
        | zero => simp [oddCount]
        | succ t ih => rw [Nat.succ_mul t p, oddCount_add_s21 (t * p) p x0, hcyc_mul t, ih, Nat.succ_mul t]
      exact hgen q
    have hr_eq : r = q * r' := by rw [← hodd, hNq]; exact hr_mul
    have hr'_pos : 1 ≤ r' := by
      rcases Nat.eq_zero_or_pos r' with h0 | hpr
      · rw [h0, Nat.mul_zero] at hr_eq; omega
      · exact hpr
    have hr'p : r' < p := by
      have : q * r' < q * p := by rw [← hr_eq, ← hNq]; exact hrN
      apply Classical.byContradiction
      intro hle
      have : q * p ≤ q * r' := Nat.mul_le_mul_left q (by omega)
      omega
    have hpw_eq : parityWord N x0 = repeatWord q (parityWord p x0) := by
      rw [hNq]
      have hpw_gen : ∀ m, parityWord (m * p) x0 = repeatWord m (parityWord p x0) := by
        intro m
        induction m with
        | zero => simp [parityWord, repeatWord]
        | succ m ihm =>
          have hadd : ∀ a b y, parityWord (a + b) y = parityWord a y ++ parityWord b (iterT a y) := by
            intro a b y
            induction b with
            | zero => simp [parityWord]
            | succ b ihb =>
              rw [← Nat.add_assoc, parityWord, parityWord, ihb, List.append_assoc]
              congr 1; simp [parity, iterT_add_s21]
          rw [Nat.succ_mul, hadd (m * p) p x0, hcyc_mul m, ihm]
          have hcomm : ∀ t (w : List Bool), repeatWord t w ++ w = w ++ repeatWord t w := by
            intro t w
            induction t with
            | zero => simp [repeatWord]
            | succ t iht => simp only [repeatWord, List.append_assoc]; rw [iht]
          exact hcomm m (parityWord p x0)
      exact hpw_gen q
    exact ⟨p, r', q, hr'_pos, hr'p, hq_pos, hNq, hr_eq, hcp, rfl, hprim, hpw_eq⟩

/-- **Non-Primitive CDE Tier-1 Theorem (`theorem_CDE_nonprimitive_tier1`, Tier 1, `(b)`)**:
    Pure Tier-1 non-primitive reduction using `2^q * 3^r ≤ 2^N` (`2 * 3^r' ≤ 2^p`, per `E-5(c)`)
    or `r' < 623,217,985`. -/
theorem theorem_CDE_nonprimitive_tier1 (N r x0 L : Nat)
    (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r) :
    ∃ (p r' q : Nat),
      1 ≤ r' ∧ r' < p ∧ 1 ≤ q ∧ N = q * p ∧ r = q * r' ∧
      cycComplexity (parityWord N x0) L = cycComplexity (parityWord p x0) L ∧
      deficitMinus (parityWord N x0) = deficitMinus (parityWord p x0) ∧
      ((2 ^ q * 3 ^ r ≤ 2 ^ N ∧ r' * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L) →
        cycComplexity (parityWord N x0) L = p) ∧
      ((r' < 623217985 ∧ 4723957906 * r' * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L) →
        cycComplexity (parityWord N x0) L = p ∧ q * cycComplexity (parityWord N x0) L = N) := by
  obtain ⟨p, r', q, hr', hr'p, hq, hNq, hr_eq, hcp, hoddp, hprim, hpw_eq⟩ :=
    cycle_minimal_period_reduction_s21 N r x0 hr hrN hcyc hodd
  have hp2 : 2 ≤ p := by omega
  have hp_len : (parityWord p x0).length = p := parityWord_length p x0
  have hcomp_eq : cycComplexity (parityWord N x0) L = cycComplexity (parityWord p x0) L := by
    rw [hpw_eq]; exact cycComplexity_repeatWord q (parityWord p x0) L hq (by rw [hp_len]; omega)
  have hdef_eq : deficitMinus (parityWord N x0) = deficitMinus (parityWord p x0) := by
    rw [hpw_eq]; exact deficitMinus_repeatWord q (parityWord p x0) hq (by rw [hp_len]; omega)
  refine ⟨p, r', q, hr', hr'p, hq, hNq, hr_eq, hcomp_eq, hdef_eq, ?_, ?_⟩
  · rintro ⟨hq23, hL⟩
    have h23_p : 2 * 3 ^ r' ≤ 2 ^ p := by
      have hlhs : 2 ^ q * 3 ^ r = (2 * 3 ^ r') ^ q := by
        rw [hr_eq, Nat.mul_pow, Nat.mul_comm q r', Nat.pow_mul]
      have hrhs : 2 ^ N = (2 ^ p) ^ q := by
        rw [hNq, Nat.mul_comm q p, Nat.pow_mul]
      rw [hlhs, hrhs] at hq23
      exact le_of_pow_le_pow_left_s21 hq hq23
    rw [hdef_eq] at hL
    rw [hcomp_eq]
    exact theorem_CDE_largeN p r' x0 L hp2 hr' hr'p hcp hoddp hprim h23_p hL
  · rintro ⟨hr'_lt, hL⟩
    rw [hdef_eq] at hL
    have hc := theorem_CDE_unconditional_below p r' x0 L hp2 hr' hr'p hcp hoddp hprim (Or.inr hr'_lt) hL
    rw [← hcomp_eq] at hc
    exact ⟨hc, by rw [hc, hNq]⟩

/-- **Non-Primitive Theorem CDE (`theorem_CDE_nonprimitive`, Tier 2 under `Log23IrrationalityMeasure 14 458`, `(b)`, `缩小 R`)**:
    Reduces any integer `T`-cycle `(N, r, x0)` (without primitivity) to its minimal period
    `p ∣ N` (`N = q * p, r = q * r'`), establishing `cycComplexity W L = cycComplexity w L`,
    `deficitMinus W = deficitMinus w`, global Tier-2 CDE exclusion (`458 * r' * p^14 * 3^Δ < 2^L`,
    a fortiori `458 * r * N^14 * 3^Δ < 2^L`), and Tier-1 `2^q * 3^r ≤ 2^N` (`2 * 3^r' ≤ 2^p` per `E-5(c)`)
    and `r' < 623,217,985` exclusions. -/
theorem theorem_CDE_nonprimitive
    (hlog : Log23IrrationalityMeasure 14 458)
    (N r x0 L : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r) :
    ∃ (p r' q : Nat),
      1 ≤ r' ∧ r' < p ∧ 1 ≤ q ∧ N = q * p ∧ r = q * r' ∧
      cycComplexity (parityWord N x0) L = cycComplexity (parityWord p x0) L ∧
      deficitMinus (parityWord N x0) = deficitMinus (parityWord p x0) ∧
      (458 * r' * p ^ 14 * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L →
        cycComplexity (parityWord N x0) L = p ∧ q * cycComplexity (parityWord N x0) L = N) ∧
      ((2 ^ q * 3 ^ r ≤ 2 ^ N ∧ r' * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L) →
        cycComplexity (parityWord N x0) L = p) ∧
      ((r' < 623217985 ∧ 4723957906 * r' * 3 ^ (deficitMinus (parityWord N x0)) < 2 ^ L) →
        cycComplexity (parityWord N x0) L = p ∧ q * cycComplexity (parityWord N x0) L = N) := by
  obtain ⟨p, r', q, hr', hr'p, hq, hNq, hr_eq, hcp, hoddp, hprim, hpw_eq⟩ :=
    cycle_minimal_period_reduction_s21 N r x0 hr hrN hcyc hodd
  have hp2 : 2 ≤ p := by omega
  have hp_len : (parityWord p x0).length = p := parityWord_length p x0
  have hcomp_eq : cycComplexity (parityWord N x0) L = cycComplexity (parityWord p x0) L := by
    rw [hpw_eq]; exact cycComplexity_repeatWord q (parityWord p x0) L hq (by rw [hp_len]; omega)
  have hdef_eq : deficitMinus (parityWord N x0) = deficitMinus (parityWord p x0) := by
    rw [hpw_eq]; exact deficitMinus_repeatWord q (parityWord p x0) hq (by rw [hp_len]; omega)
  refine ⟨p, r', q, hr', hr'p, hq, hNq, hr_eq, hcomp_eq, hdef_eq, ?_, ?_, ?_⟩
  · intro hL
    rw [hdef_eq] at hL
    have hc := theorem_CDE_exclusion hlog p r' x0 L hp2 hr' hr'p hcp hoddp hprim hL
    rw [← hcomp_eq] at hc
    exact ⟨hc, by rw [hc, hNq]⟩
  · rintro ⟨hq23, hL⟩
    have h23_p : 2 * 3 ^ r' ≤ 2 ^ p := by
      have hlhs : 2 ^ q * 3 ^ r = (2 * 3 ^ r') ^ q := by
        rw [hr_eq, Nat.mul_pow, Nat.mul_comm q r', Nat.pow_mul]
      have hrhs : 2 ^ N = (2 ^ p) ^ q := by
        rw [hNq, Nat.mul_comm q p, Nat.pow_mul]
      rw [hlhs, hrhs] at hq23
      exact le_of_pow_le_pow_left_s21 hq hq23
    rw [hdef_eq] at hL
    rw [hcomp_eq]
    exact theorem_CDE_largeN p r' x0 L hp2 hr' hr'p hcp hoddp hprim h23_p hL
  · rintro ⟨hr'_lt, hL⟩
    rw [hdef_eq] at hL
    have hc := theorem_CDE_unconditional_below p r' x0 L hp2 hr' hr'p hcp hoddp hprim (Or.inr hr'_lt) hL
    rw [← hcomp_eq] at hc
    exact ⟨hc, by rw [hc, hNq]⟩

/-! ## Section 5: Consistency Bridges (`CDE ⇒ T3/T4`) & Quadratic Deficit Theorem S4 (`S21-Consistency-Bridges-And-S4`, `(d)`) -/

/-- **Bridge Lemma (`cycComplexity_inSwapNeighborhood_le`, Tier 1, `(d)`)**:
    Every word in `InSwapNeighborhood k N r d` satisfies `cycComplexity d L ≤ (k + 1) * (L + 1)` for `1 ≤ L ≤ N`. -/
theorem cycComplexity_inSwapNeighborhood_le (k N r L : Nat) (d : List Bool)
    (hr : 1 ≤ r) (hrN : r < N) (hnb : InSwapNeighborhood k N r d)
    (hL : 1 ≤ L) (hLN : L ≤ N) :
    cycComplexity d L ≤ (k + 1) * (L + 1) := by
  obtain ⟨ws, hws_len, hws_cov⟩ := (lemma3_1_generalized_complexity k N r hr hrN d hnb).1 L hL hLN
  have hinv := dedupWords_invariants (cyclicWindows d L)
  have hd_len : d.length = N := hnb.length_eq
  have hsub : ∀ z ∈ dedupWords (cyclicWindows d L), z ∈ ws := by
    intro z hz
    have hmem := (hinv.2 z).mp hz
    rcases List.mem_map.mp hmem with ⟨t, ht_mem, rfl⟩
    exact hws_cov t (hd_len ▸ List.mem_range.mp ht_mem)
  exact Nat.le_trans (nodup_length_le_of_subset _ ws hinv.1 hsub) hws_len

private theorem cyclicAdjSwap_ones_take_le_s21 (u v : List Bool) (hswap : CyclicAdjSwap u v) (i : Nat) :
    ones (u.take i) ≤ ones (v.take i) + 1 := by
  have h_le2 : ∀ (x y : Bool) (d : List Bool) (k : Nat),
      ones (([x, y] ++ d).take k) ≤ ones (([y, x] ++ d).take k) + 1 := by
    intro x y d k
    have ht1t : ∀ (l : List Bool), ones ((true :: l).take 1) = 1 := fun _ => rfl
    have ht1f : ∀ (l : List Bool), ones ((false :: l).take 1) = 0 := fun _ => rfl
    cases k with
    | zero => simp [ones]
    | succ k =>
      cases k with
      | zero =>
        cases x <;> cases y <;> simp only [List.cons_append, ht1t, ht1f] <;> omega
      | succ k' =>
        rw [take_append_s21, take_append_s21,
            List.take_of_length_le (by simp : [x, y].length ≤ k' + 2),
            List.take_of_length_le (by simp : [y, x].length ≤ k' + 2),
            ones_append, ones_append]
        simp only [List.length_cons, List.length_nil]
        have h1 : ones [true, false] = 1 := rfl
        have h2 : ones [false, true] = 1 := rfl
        have h3 : ones [true, true] = 2 := rfl
        have h4 : ones [false, false] = 0 := rfl
        cases x <;> cases y <;> simp only [h1, h2, h3, h4] <;> omega
  cases hswap with
  | interior_10 d1 d2 =>
    rw [List.append_assoc d1 [true, false] d2, List.append_assoc d1 [false, true] d2]
    by_cases hi1 : i ≤ d1.length
    · rw [List.take_append_of_le_length hi1, List.take_append_of_le_length hi1]; omega
    · have h1 : d1.take i = d1 := List.take_of_length_le (by omega)
      conv => lhs; rw [take_append_s21, h1, ones_append]
      conv => rhs; rw [take_append_s21, h1, ones_append]
      have h2 := h_le2 true false d2 (i - d1.length)
      omega
  | interior_01 d1 d2 =>
    rw [List.append_assoc d1 [false, true] d2, List.append_assoc d1 [true, false] d2]
    by_cases hi1 : i ≤ d1.length
    · rw [List.take_append_of_le_length hi1, List.take_append_of_le_length hi1]; omega
    · have h1 : d1.take i = d1 := List.take_of_length_le (by omega)
      conv => lhs; rw [take_append_s21, h1, ones_append]
      conv => rhs; rw [take_append_s21, h1, ones_append]
      have h2 := h_le2 false true d2 (i - d1.length)
      omega
  | wrap_10 w =>
    cases i with
    | zero => simp [ones]
    | succ i' =>
      rw [List.append_assoc, List.append_assoc,
          show [true] ++ (w ++ [false]) = true :: (w ++ [false]) by rfl,
          show [false] ++ (w ++ [true]) = false :: (w ++ [true]) by rfl,
          List.take_succ_cons, List.take_succ_cons, ones, ones]
      by_cases hiw : i' ≤ w.length
      · rw [List.take_append_of_le_length hiw, List.take_append_of_le_length hiw]; omega
      · rw [take_append_s21, take_append_s21]
        simp only [List.take_of_length_le (by omega : w.length ≤ i'), ones_append]
        have htake1 : ∀ (b : Bool) (m : Nat), 1 ≤ m → ([b].take m) = [b] :=
          fun b m hm => List.take_of_length_le hm
        rw [htake1 false (i' - w.length) (by omega), htake1 true (i' - w.length) (by omega)]
        have hf0 : ones [false] = 0 := rfl
        have ht1 : ones [true] = 1 := rfl
        rw [hf0, ht1]; omega
  | wrap_01 w =>
    cases i with
    | zero => simp [ones]
    | succ i' =>
      rw [List.append_assoc, List.append_assoc,
          show [false] ++ (w ++ [true]) = false :: (w ++ [true]) by rfl,
          show [true] ++ (w ++ [false]) = true :: (w ++ [false]) by rfl,
          List.take_succ_cons, List.take_succ_cons, ones, ones]
      by_cases hiw : i' ≤ w.length
      · rw [List.take_append_of_le_length hiw, List.take_append_of_le_length hiw]; omega
      · rw [take_append_s21, take_append_s21]
        simp only [List.take_of_length_le (by omega : w.length ≤ i'), ones_append]
        have htake1 : ∀ (b : Bool) (m : Nat), 1 ≤ m → ([b].take m) = [b] :=
          fun b m hm => List.take_of_length_le hm
        rw [htake1 true (i' - w.length) (by omega), htake1 false (i' - w.length) (by omega)]
        have hf0 : ones [false] = 0 := rfl
        have ht1 : ones [true] = 1 := rfl
        rw [hf0, ht1]; omega

private theorem deficitMinus_adjSwap_le_s21 (u v : List Bool) (hswap : CyclicAdjSwap u v) :
    deficitMinus v ≤ deficitMinus u + 1 := by
  by_cases h0 : u.length = 0
  · have h0v : v.length = 0 := by rw [← hswap.length_eq]; exact h0
    have hu : u = [] := List.length_eq_zero.mp h0
    have hv : v = [] := List.length_eq_zero.mp h0v
    subst hu; subst hv; simp [deficitMinus]
  · have hNu : 1 ≤ u.length := by omega
    have hNv : 1 ≤ v.length := by rw [← hswap.length_eq]; exact hNu
    apply deficitMinus_le_of_spec v hNv (deficitMinus u + 1)
    intro s hs i hi
    have hs' : s < u.length := by rw [hswap.length_eq]; exact hs
    have hi' : i ≤ u.length := by rw [hswap.length_eq]; exact hi
    have hspec := deficitMinus_spec u hNu s hs' i hi'
    have htake := cyclicAdjSwap_ones_take_le_s21 (rotL s u) (rotL s v) (hswap.rotL s) i
    rw [← hswap.length_eq, ← hswap.ones_eq]
    have hmul : u.length * (ones ((rotL s u).take i) + deficitMinus u) ≤
        u.length * (ones ((rotL s v).take i) + (deficitMinus u + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_trans hspec hmul

/-- **Theorem S1 (`deficitMinus_inSwapNeighborhood_le`, Tier 1, `(d)`)**:
    Every `d ∈ InSwapNeighborhood k N r` (`1 ≤ r < N`) satisfies `deficitMinus d ≤ 1 + k`. -/
theorem deficitMinus_inSwapNeighborhood_le (k N r : Nat) (d : List Bool)
    (hr : 1 ≤ r) (hrN : r < N) (hnb : InSwapNeighborhood k N r d) :
    deficitMinus d ≤ 1 + k := by
  rcases hnb with ⟨s, _hs, k', hk', hsteps⟩
  have hchain : ∀ {k0 : Nat} {u v : List Bool},
      CyclicSwapSteps k0 u v → deficitMinus v ≤ deficitMinus u + k0 := by
    intro k0 u v hst
    induction hst with
    | refl _ => omega
    | @step k1 a b c hab _ ih =>
      have h1 := deficitMinus_adjSwap_le_s21 a b hab
      omega
  have h1 := hchain hsteps
  rw [deficitMinus_rotL, (deficit_dStar_eq_one N r hr hrN).1] at h1
  omega

private def sumMNat_s21 (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumMNat_s21 k f + f k

private theorem sum_take_diff_eq_l1Dist_s21 (u v : List Bool)
    (hl : u.length = v.length) (ho : ones u = ones v) :
    sumMNat_s21 u.length (fun t => Int.natAbs ((ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int))) =
      l1DistNat (oneIndices u) (oneIndices v) := by
  let p := u.length
  let r := ones u
  have hiu_len : (oneIndices u).length = r := oneIndices_length u
  have hiv_len : (oneIndices v).length = r := by rw [oneIndices_length, ← ho]
  let ind : Nat → Nat → Nat := fun m t =>
    if ((oneIndices u)[m]! ≤ t ↔ ¬ ((oneIndices v)[m]! ≤ t)) then 1 else 0
  have hsum_comm : ∀ a b (f : Nat → Nat → Nat),
      sumMNat_s21 a (fun t => sumMNat_s21 b (fun m => f m t)) =
      sumMNat_s21 b (fun m => sumMNat_s21 a (fun t => f m t)) := by
    intro a b f
    induction a with
    | zero =>
      simp only [sumMNat_s21]
      induction b with
      | zero => rfl
      | succ b ihb => simp only [sumMNat_s21, ← ihb, Nat.add_zero]
    | succ a iha =>
      simp only [sumMNat_s21, iha]
      have hadd : ∀ k (g1 g2 : Nat → Nat),
          sumMNat_s21 k g1 + sumMNat_s21 k g2 = sumMNat_s21 k (fun m => g1 m + g2 m) := by
        intro k g1 g2
        induction k with
        | zero => rfl
        | succ k ihk => simp only [sumMNat_s21, ← ihk]; omega
      exact hadd b _ _
  have hones_le : ∀ (w : List Bool) (k : Nat), ones (w.take k) ≤ ones w := by
    intro w k
    induction w generalizing k with
    | nil => simp [ones]
    | cons b rest ih =>
      cases k with
      | zero => simp [ones]
      | succ k' =>
        simp only [List.take_succ_cons, ones]
        have := ih k'
        cases b with | false => simp [ones]; omega | true => simp [ones]; omega
  have hdiff_ind : ∀ (n x y : Nat), x ≤ n → y ≤ n →
      Int.natAbs ((x : Int) - (y : Int)) =
        sumMNat_s21 n (fun m => if (m < x ↔ ¬ m < y) then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      intro x y hx hy
      have hx0 : x = 0 := by omega
      have hy0 : y = 0 := by omega
      subst hx0; subst hy0; rfl
    | succ n ihn =>
      intro x y hx hy
      by_cases hxn : x = n + 1
      · subst hxn
        by_cases hyn : y = n + 1
        · subst hyn
          have h1 := ihn n n (Nat.le_refl n) (Nat.le_refl n)
          simp only [sumMNat_s21]
          have hf : ¬ (n < n + 1 ↔ ¬ n < n + 1) := by omega
          simp only [hf, ↓reduceIte, Nat.add_zero]
          have hcongr : ∀ k, k ≤ n →
              sumMNat_s21 k (fun m => if (m < n + 1 ↔ ¬ m < n + 1) then 1 else 0) =
                sumMNat_s21 k (fun m => if (m < n ↔ ¬ m < n) then 1 else 0) := by
            intro k hk; induction k with | zero => rfl | succ k ihk =>
              simp only [sumMNat_s21, ihk (by omega), show k < n by omega, show k < n + 1 by omega]
          rw [hcongr n (Nat.le_refl n), ← h1]; simp
        · have hy_le : y ≤ n := by omega
          have h1 := ihn n y (Nat.le_refl n) hy_le
          simp only [sumMNat_s21]
          have ht_n : (n < n + 1 ↔ ¬ n < y) := by omega
          simp only [ht_n, ↓reduceIte]
          have hcongr : ∀ k, k ≤ n →
              sumMNat_s21 k (fun m => if (m < n + 1 ↔ ¬ m < y) then 1 else 0) =
                sumMNat_s21 k (fun m => if (m < n ↔ ¬ m < y) then 1 else 0) := by
            intro k hk; induction k with | zero => rfl | succ k ihk =>
              simp only [sumMNat_s21, ihk (by omega), show k < n by omega, show k < n + 1 by omega]
          rw [hcongr n (Nat.le_refl n), ← h1]; omega
      · by_cases hyn : y = n + 1
        · subst hyn
          have hx_le : x ≤ n := by omega
          have h1 := ihn x n hx_le (Nat.le_refl n)
          simp only [sumMNat_s21]
          have ht_n : (n < x ↔ ¬ n < n + 1) := by omega
          simp only [ht_n, ↓reduceIte]
          have hcongr : ∀ k, k ≤ n →
              sumMNat_s21 k (fun m => if (m < x ↔ ¬ m < n + 1) then 1 else 0) =
                sumMNat_s21 k (fun m => if (m < x ↔ ¬ m < n) then 1 else 0) := by
            intro k hk; induction k with | zero => rfl | succ k ihk =>
              simp only [sumMNat_s21, ihk (by omega), show k < n by omega, show k < n + 1 by omega]
          rw [hcongr n (Nat.le_refl n), ← h1]; omega
        · have hx_le : x ≤ n := by omega
          have hy_le : y ≤ n := by omega
          have h1 := ihn x y hx_le hy_le
          simp only [sumMNat_s21]
          have ht_n : ¬ (n < x ↔ ¬ n < y) := by omega
          simp only [ht_n, ↓reduceIte, Nat.add_zero]
          have hcongr : ∀ k, k ≤ n →
              sumMNat_s21 k (fun m => if (m < x ↔ ¬ m < y) then 1 else 0) =
                sumMNat_s21 k (fun m => if (m < x ↔ ¬ m < y) then 1 else 0) := fun _ _ => rfl
          rw [hcongr n (Nat.le_refl n), ← h1]
  have htake_iff : ∀ (w : List Bool) (m t : Nat), m < (oneIndices w).length →
      (m < ones (w.take (t + 1)) ↔ (oneIndices w)[m]! ≤ t) := by
    intro w m t hm
    obtain ⟨hlt, hget, ht0, ht1⟩ := oneIndices_take_spec w m hm
    have hmono : ∀ a b, a ≤ b → ones (w.take a) ≤ ones (w.take b) := by
      intro a b hab
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        rw [ha0]
        exact Nat.le_refl _
      | succ b ihb =>
        by_cases ha : a = b + 1
        · subst ha; exact Nat.le_refl _
        · have hrec := ihb (by omega)
          by_cases hbw : b < w.length
          · rw [ones_take_succ_s21 w b hbw]
            cases w[b] <;> simp <;> omega
          · rw [List.take_of_length_le (by omega : w.length ≤ b + 1)]
            rw [List.take_of_length_le (by omega : w.length ≤ b)] at hrec
            exact hrec
    have hm_pos : (oneIndices w)[m]! = (oneIndices w)[m] := getElem!_pos (oneIndices w) m hm
    rw [hm_pos]
    constructor
    · intro hmlt
      apply Classical.byContradiction
      intro hgt
      have hle : t + 1 ≤ (oneIndices w)[m] := by omega
      have := hmono (t + 1) (oneIndices w)[m] hle
      omega
    · intro hle
      have := hmono ((oneIndices w)[m] + 1) (t + 1) (by omega)
      omega
  have hrow_t : ∀ t < p,
      Int.natAbs ((ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int)) =
        sumMNat_s21 r (fun m => ind m t) := by
    intro t _ht
    have hau : ones (u.take (t + 1)) ≤ r := hones_le u (t + 1)
    have hbv : ones (v.take (t + 1)) ≤ r := by dsimp [r]; rw [ho]; exact hones_le v (t + 1)
    rw [hdiff_ind r _ _ hau hbv]
    have hcongr : ∀ k, k ≤ r →
        sumMNat_s21 k (fun m => if (m < ones (u.take (t + 1)) ↔ ¬ m < ones (v.take (t + 1))) then 1 else 0) =
          sumMNat_s21 k (fun m => ind m t) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [sumMNat_s21, ihk (by omega)]
        congr 1
        have hku : k < (oneIndices u).length := by omega
        have hkv : k < (oneIndices v).length := by omega
        have hu_iff := htake_iff u k t hku
        have hv_iff := htake_iff v k t hkv
        dsimp [ind]
        simp only [hu_iff, hv_iff]
    exact hcongr r (Nat.le_refl r)
  have hcol_m : ∀ m < r,
      sumMNat_s21 p (fun t => ind m t) =
        (if (oneIndices u)[m]! ≤ (oneIndices v)[m]! then (oneIndices v)[m]! - (oneIndices u)[m]!
         else (oneIndices u)[m]! - (oneIndices v)[m]!) := by
    intro m hm
    let a := (oneIndices u)[m]!
    let b := (oneIndices v)[m]!
    have hmu : m < (oneIndices u).length := by omega
    have hmv : m < (oneIndices v).length := by omega
    have ha_lt : a < p := by
      dsimp [a]; rw [getElem!_pos (oneIndices u) m hmu]
      exact (oneIndices_take_spec u m hmu).1
    have hb_lt : b < p := by
      dsimp [b]; rw [getElem!_pos (oneIndices v) m hmv]
      have h1 := (oneIndices_take_spec v m hmv).1
      rwa [← hl] at h1
    have hsum_ab : ∀ n x y : Nat, x < n → y < n →
        sumMNat_s21 n (fun t => if (x ≤ t ↔ ¬ y ≤ t) then 1 else 0) =
          if x ≤ y then y - x else x - y := by
      intro n
      induction n with
      | zero => intro x y hx _; omega
      | succ n ihn =>
        intro x y hx hy
        by_cases hxn : x = n
        · have hx_eq : x = n := hxn
          rw [hx_eq]
          by_cases hyn : y = n
          · have hy_eq : y = n := hyn
            rw [hy_eq]
            simp only [sumMNat_s21]
            have hf : ¬ (n ≤ n ↔ ¬ n ≤ n) := by omega
            simp only [hf, ↓reduceIte, Nat.add_zero, Nat.le_refl, Nat.sub_self]
            have hz : ∀ k, k ≤ n → sumMNat_s21 k (fun t => if (n ≤ t ↔ ¬ n ≤ t) then 1 else 0) = 0 := by
              intro k hk; induction k with | zero => rfl | succ k ihk =>
                simp only [sumMNat_s21, ihk (by omega), show ¬ (n ≤ k) by omega]; rfl
            exact hz n (Nat.le_refl n)
          · have hy_lt : y < n := by omega
            simp only [sumMNat_s21]
            have hf : ¬ (n ≤ n ↔ ¬ y ≤ n) := by omega
            simp only [hf, ↓reduceIte, Nat.add_zero]
            have hstep : ∀ k, k ≤ n →
                sumMNat_s21 k (fun t => if (n ≤ t ↔ ¬ y ≤ t) then 1 else 0) =
                  sumMNat_s21 k (fun t => if y ≤ t then 1 else 0) := by
              intro k hk; induction k with | zero => rfl | succ k ihk =>
                simp only [sumMNat_s21, ihk (by omega), show ¬ (n ≤ k) by omega]; simp
            have hcnt : ∀ k y0 : Nat, y0 ≤ k →
                sumMNat_s21 k (fun t => if y0 ≤ t then 1 else 0) = k - y0 := by
              intro k y0 hy0
              induction k with
              | zero => simp only [sumMNat_s21]; omega
              | succ k ihk =>
                simp only [sumMNat_s21]
                by_cases hyk : y0 ≤ k
                · simp only [hyk, ↓reduceIte, ihk hyk]; omega
                · have hy0_eq : y0 = k + 1 := by omega
                  rw [hy0_eq]
                  have h0 : ∀ m0, m0 ≤ k → sumMNat_s21 m0 (fun t => if k + 1 ≤ t then 1 else 0) = 0 := by
                    intro m0 hm0; induction m0 with | zero => rfl | succ m0 ihm0 =>
                      simp only [sumMNat_s21, ihm0 (by omega), show ¬ (k + 1 ≤ m0) by omega]; rfl
                  have hnotk : ¬ (k + 1 ≤ k) := by omega
                  simp only [hnotk, ↓reduceIte, Nat.add_zero, h0 k (Nat.le_refl k), Nat.sub_self]
            rw [hstep n (Nat.le_refl n), hcnt n y (by omega)]
            have hxy_n : ¬ (n ≤ y) := by omega
            rw [if_neg hxy_n]
        · by_cases hyn : y = n
          · have hy_eq : y = n := hyn
            rw [hy_eq]
            have hx_lt : x < n := by omega
            simp only [sumMNat_s21]
            have hf : ¬ (x ≤ n ↔ ¬ n ≤ n) := by omega
            simp only [hf, ↓reduceIte, Nat.add_zero]
            have hstep : ∀ k, k ≤ n →
                sumMNat_s21 k (fun t => if (x ≤ t ↔ ¬ n ≤ t) then 1 else 0) =
                  sumMNat_s21 k (fun t => if x ≤ t then 1 else 0) := by
              intro k hk; induction k with | zero => rfl | succ k ihk =>
                simp only [sumMNat_s21, ihk (by omega), show ¬ (n ≤ k) by omega]; simp
            have hcnt : ∀ k x0 : Nat, x0 ≤ k →
                sumMNat_s21 k (fun t => if x0 ≤ t then 1 else 0) = k - x0 := by
              intro k x0 hx0
              induction k with
              | zero => simp only [sumMNat_s21]; omega
              | succ k ihk =>
                simp only [sumMNat_s21]
                by_cases hxk : x0 ≤ k
                · simp only [hxk, ↓reduceIte, ihk hxk]; omega
                · have hx0_eq : x0 = k + 1 := by omega
                  rw [hx0_eq]
                  have h0 : ∀ m0, m0 ≤ k → sumMNat_s21 m0 (fun t => if k + 1 ≤ t then 1 else 0) = 0 := by
                    intro m0 hm0; induction m0 with | zero => rfl | succ m0 ihm0 =>
                      simp only [sumMNat_s21, ihm0 (by omega), show ¬ (k + 1 ≤ m0) by omega]; rfl
                  have hnotk : ¬ (k + 1 ≤ k) := by omega
                  simp only [hnotk, ↓reduceIte, Nat.add_zero, h0 k (Nat.le_refl k), Nat.sub_self]
            rw [hstep n (Nat.le_refl n), hcnt n x (by omega)]
            have hxy_y : x ≤ n := by omega
            rw [if_pos hxy_y]
          · have hx_lt : x < n := by omega
            have hy_lt : y < n := by omega
            simp only [sumMNat_s21]
            have hf : ¬ (x ≤ n ↔ ¬ y ≤ n) := by omega
            simp only [hf, ↓reduceIte, Nat.add_zero]
            exact ihn x y hx_lt hy_lt
    exact hsum_ab p a b ha_lt hb_lt
  have hLHS : sumMNat_s21 p (fun t => Int.natAbs ((ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int))) =
      sumMNat_s21 p (fun t => sumMNat_s21 r (fun m => ind m t)) := by
    have hrec : ∀ k, k ≤ p →
        sumMNat_s21 k (fun t => Int.natAbs ((ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int))) =
          sumMNat_s21 k (fun t => sumMNat_s21 r (fun m => ind m t)) := by
      intro k hk; induction k with | zero => rfl | succ k ihk =>
        simp only [sumMNat_s21, ihk (by omega), hrow_t k (by omega)]
    exact hrec p (Nat.le_refl p)
  have hRHS : sumMNat_s21 r (fun m => sumMNat_s21 p (fun t => ind m t)) =
      l1DistNat (oneIndices u) (oneIndices v) := by
    have hl1_take_succ : ∀ (xs ys : List Nat) (k : Nat),
        k < xs.length → k < ys.length →
        l1DistNat (xs.take (k + 1)) (ys.take (k + 1)) =
          l1DistNat (xs.take k) (ys.take k) +
            (if xs[k]! ≤ ys[k]! then ys[k]! - xs[k]! else xs[k]! - ys[k]!) := by
      intro xs
      induction xs with
      | nil => intro ys k hk _; simp at hk
      | cons x xs' ihx =>
        intro ys k hkx hky
        cases ys with
        | nil => simp at hky
        | cons y ys' =>
          cases k with
          | zero => simp [l1DistNat]
          | succ k' =>
            simp only [List.take_succ_cons, l1DistNat]
            have hgetx : (x :: xs')[k' + 1]! = xs'[k']! := by
              rw [getElem!_pos (x :: xs') (k' + 1) hkx, List.getElem_cons_succ,
                  getElem!_pos xs' k' (by simp at hkx; omega)]
            have hgety : (y :: ys')[k' + 1]! = ys'[k']! := by
              rw [getElem!_pos (y :: ys') (k' + 1) hky, List.getElem_cons_succ,
                  getElem!_pos ys' k' (by simp at hky; omega)]
            rw [hgetx, hgety, ihx ys' k' (by simp at hkx; omega) (by simp at hky; omega)]
            omega
    have hrec : ∀ k, k ≤ r →
        sumMNat_s21 k (fun m => sumMNat_s21 p (fun t => ind m t)) =
          l1DistNat ((oneIndices u).take k) ((oneIndices v).take k) := by
      intro k hk
      induction k with
      | zero => simp [sumMNat_s21, l1DistNat]
      | succ k ihk =>
        simp only [sumMNat_s21, ihk (by omega), hcol_m k (by omega)]
        rw [hl1_take_succ (oneIndices u) (oneIndices v) k (by omega) (by omega)]
    have hfin := hrec r (Nat.le_refl r)
    rw [List.take_of_length_le (by omega : (oneIndices u).length ≤ r),
        List.take_of_length_le (by omega : (oneIndices v).length ≤ r)] at hfin
    exact hfin
  rw [hLHS, hsum_comm p r ind, hRHS]

private theorem deltaCyc_exists_min_s21 (W : List Bool) (hN : 1 ≤ W.length)
    (_hr : 1 ≤ ones W) (hrN : ones W < W.length) :
    ∃ s1 s2 : Nat, s1 < W.length ∧ s2 < W.length ∧
      l1DistNat (oneIndices (rotL s1 W)) (oneIndices (rotL s2 (dStar W.length (ones W)))) ≤
        deltaCyc W.length (ones W) W := by
  let N := W.length
  let r := ones W
  let ds := dStar N r
  let rotsD := (List.range N).map fun s1 => oneIndices (rotL s1 W)
  let rotsS := (List.range N).map fun s2 => oneIndices (rotL s2 ds)
  let f := fun acc is1 => rotsS.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc
  have hmem_fold : ∀ (xs : List (List Nat)) (init : Nat),
      xs ≠ [] →
      (∃ is1 ∈ xs, ∃ is2 ∈ rotsS, l1DistNat is1 is2 ≤ xs.foldl f init) ∨
      xs.foldl f init = init := by
    intro xs init hne
    induction xs generalizing init with
    | nil => exact absurd rfl hne
    | cons a rest ih =>
      simp only [List.foldl_cons]
      have hinner : ∀ (ys : List (List Nat)) (acc0 : Nat),
          (∃ y ∈ ys, l1DistNat a y ≤ ys.foldl (fun a2 y2 => Nat.min a2 (l1DistNat a y2)) acc0) ∨
          ys.foldl (fun a2 y2 => Nat.min a2 (l1DistNat a y2)) acc0 = acc0 := by
        intro ys acc0
        induction ys generalizing acc0 with
        | nil => right; rfl
        | cons y ys ihy =>
          simp only [List.foldl_cons]
          rcases ihy (Nat.min acc0 (l1DistNat a y)) with ⟨y', hy', hle'⟩ | h0
          · left; exact ⟨y', List.mem_cons_of_mem _ hy', hle'⟩
          · by_cases hmin_c : acc0 ≤ l1DistNat a y
            · right; rw [h0]; exact if_pos hmin_c
            · left; exact ⟨y, List.mem_cons_self _ _, by
                rw [h0, show Nat.min acc0 (l1DistNat a y) = l1DistNat a y from if_neg hmin_c]
                exact Nat.le_refl _⟩
      cases rest with
      | nil =>
        rcases hinner rotsS init with ⟨y, hy, hle'⟩ | h0
        · left; exact ⟨a, List.mem_cons_self _ _, y, hy, hle'⟩
        · right; exact h0
      | cons _ _ =>
        rcases ih (f init a) (by simp) with ⟨x1, hx1, x2, hx2, hlex⟩ | hrest0
        · left; exact ⟨x1, List.mem_cons_of_mem _ hx1, x2, hx2, hlex⟩
        · rcases hinner rotsS init with ⟨y, hy, hle'⟩ | h0
          · left; refine ⟨a, List.mem_cons_self _ _, y, hy, ?_⟩
            rw [hrest0]; exact hle'
          · right
            change f init a = init at h0
            rw [h0] at hrest0 ⊢
            exact hrest0
  have hrotsD_ne : rotsD ≠ [] := by
    intro h0; have : rotsD.length = 0 := by rw [h0]; rfl
    simp [rotsD] at this; omega
  have hmem_ex : ∃ is1 ∈ rotsD, ∃ is2 ∈ rotsS,
      l1DistNat is1 is2 ≤ rotsD.foldl f (N * r) := by
    rcases hmem_fold rotsD (N * r) hrotsD_ne with hok | hinit
    · exact hok
    · have h0_in_D : oneIndices (rotL 0 W) ∈ rotsD :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr hN, rfl⟩
      have h0_in_S : oneIndices (rotL 0 ds) ∈ rotsS :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr hN, rfl⟩
      refine ⟨oneIndices (rotL 0 W), h0_in_D, oneIndices (rotL 0 ds), h0_in_S, ?_⟩
      rw [hinit]
      have hbound : ∀ (xs ys : List Nat) (r0 : Nat), xs.length = r0 → ys.length = r0 →
          (∀ x ∈ xs, x < N) → (∀ y ∈ ys, y < N) → l1DistNat xs ys ≤ N * r0 := by
        intro xs
        induction xs with
        | nil =>
          intro ys r0 hxl _ _ _
          simp only [List.length_nil] at hxl
          subst hxl; simp [l1DistNat]
        | cons x xs' ihx =>
          intro ys r0 hxl hyl hbx hby
          cases ys with
          | nil => simp only [List.length_cons, List.length_nil] at hxl hyl; omega
          | cons y ys' =>
            cases r0 with
            | zero => simp at hxl
            | succ r'' =>
              simp only [List.length_cons] at hxl hyl
              have hxN := hbx x (List.mem_cons_self _ _)
              have hyN := hby y (List.mem_cons_self _ _)
              have hrec := ihx ys' r'' (by omega) (by omega)
                (fun z hz => hbx z (List.mem_cons_of_mem _ hz))
                (fun z hz => hby z (List.mem_cons_of_mem _ hz))
              simp only [l1DistNat]
              have hmul : N * (r'' + 1) = N + N * r'' := by
                rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
              rw [hmul]
              by_cases hxy : x ≤ y <;> simp [hxy] <;> omega
      have hlt_mem : ∀ (d : List Bool), d.length = N → ∀ x ∈ oneIndices d, x < N := by
        intro d hd x hx
        obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hx
        rw [← hi_eq]
        have := (oneIndices_take_spec d i hi_lt).1
        omega
      refine hbound _ _ r (by rw [oneIndices_length, ones_rotL])
        (by rw [oneIndices_length, ones_rotL, dStar_ones N r hN (by omega)])
        (hlt_mem (rotL 0 W) (rotL_length 0 W))
        (hlt_mem (rotL 0 ds) (by rw [rotL_length, dStar_length]))
  obtain ⟨is1, his1, is2, his2, hdist⟩ := hmem_ex
  rcases List.mem_map.mp his1 with ⟨s1, hs1_lt, rfl⟩
  rcases List.mem_map.mp his2 with ⟨s2, hs2_lt, rfl⟩
  exact ⟨s1, s2, List.mem_range.mp hs1_lt, List.mem_range.mp hs2_lt, hdist⟩

private theorem sumMNat_mono_s21 (a b : Nat) (hab : a ≤ b) (φ : Nat → Nat) :
    sumMNat_s21 a φ ≤ sumMNat_s21 b φ := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]
    exact Nat.le_refl _
  | succ b ih =>
    by_cases ha : a = b + 1
    · subst ha; exact Nat.le_refl _
    · have := ih (by omega)
      simp only [sumMNat_s21]; omega

private theorem sumMNat_tri_fwd_s21 (len : Nat) (g : Nat → Int)
    (hg0 : g 0 ≤ 0) (hstep : ∀ t < len, g (t + 1) ≤ g t + 1) :
    ∀ M : Nat, (M : Int) ≤ g len →
      M * (M + 1) ≤ 2 * sumMNat_s21 (len + 1) (fun t => Int.toNat (g t)) := by
  induction len with
  | zero =>
    intro M hM
    have hM0 : M = 0 := by omega
    subst hM0; simp
  | succ len ih =>
    intro M hM
    cases M with
    | zero => simp
    | succ m =>
      have hm_le : (m : Int) ≤ g len := by
        have hs := hstep len (Nat.lt_succ_self len)
        omega
      have hih := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht)) m hm_le
      have hlast : m + 1 ≤ Int.toNat (g (len + 1)) := by omega
      simp only [sumMNat_s21]
      have hmul_id : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      have hmul_rhs : 2 * (sumMNat_s21 len (fun t => Int.toNat (g t)) + Int.toNat (g len) + Int.toNat (g (len + 1))) =
          2 * sumMNat_s21 (len + 1) (fun t => Int.toNat (g t)) + 2 * Int.toNat (g (len + 1)) := by
        simp only [sumMNat_s21, Nat.mul_add]
      rw [hmul_id, hmul_rhs]
      omega

private theorem sumMNat_tri_bwd_s21 (N : Nat) (g : Nat → Int)
    (hgN : g N ≤ 0) (hstep : ∀ t < N, g t ≤ g (t + 1) + 1) :
    ∀ (k t0 : Nat), t0 + k = N → ∀ M : Nat, (M : Int) ≤ g t0 →
      M * (M + 1) ≤ 2 * (sumMNat_s21 (N + 1) (fun t => Int.toNat (g t)) -
        sumMNat_s21 t0 (fun t => Int.toNat (g t))) := by
  intro k
  induction k with
  | zero =>
    intro t0 ht0 M hM
    have heq : t0 = N := by omega
    subst heq
    have hM0 : M = 0 := by omega
    subst hM0; simp
  | succ k ih =>
    intro t0 ht0 M hM
    cases M with
    | zero => simp
    | succ m =>
      have ht0_lt : t0 < N := by omega
      have hm_le : (m : Int) ≤ g (t0 + 1) := by
        have hs := hstep t0 ht0_lt
        omega
      have hih := ih (t0 + 1) (by omega) m hm_le
      have hmono := sumMNat_mono_s21 (t0 + 1) (N + 1) (by omega) (fun t => Int.toNat (g t))
      have hcurr : m + 1 ≤ Int.toNat (g t0) := by omega
      have hsub_eq : sumMNat_s21 (N + 1) (fun t => Int.toNat (g t)) - sumMNat_s21 t0 (fun t => Int.toNat (g t)) =
          (sumMNat_s21 (N + 1) (fun t => Int.toNat (g t)) - sumMNat_s21 (t0 + 1) (fun t => Int.toNat (g t))) +
            Int.toNat (g t0) := by
        simp only [sumMNat_s21] at hmono ⊢; omega
      have hmul_id : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      rw [hsub_eq]
      omega

private theorem sumMNat_peak_sq_s21 (N t0 : Nat) (ht0 : t0 ≤ N) (g : Nat → Int)
    (hg0 : g 0 = 0) (hgN : g N = 0)
    (hstep : ∀ t < N, g (t + 1) ≤ g t + 1 ∧ g t ≤ g (t + 1) + 1) :
    (Int.toNat (g t0)) ^ 2 ≤ sumMNat_s21 (N + 1) (fun t => Int.toNat (g t)) := by
  let M := Int.toNat (g t0)
  by_cases hM0 : M = 0
  · dsimp [M] at hM0; rw [hM0]; simp
  · have hg_ge : (M : Int) ≤ g t0 := by omega
    have hfwd := sumMNat_tri_fwd_s21 t0 g (by omega) (fun t ht => (hstep t (by omega)).1) M hg_ge
    have hbwd := sumMNat_tri_bwd_s21 N g (by omega) (fun t ht => (hstep t ht).2)
      (N - t0) t0 (by omega) M hg_ge
    have hmono := sumMNat_mono_s21 t0 (N + 1) (by omega) (fun t => Int.toNat (g t))
    have hadd : sumMNat_s21 (t0 + 1) (fun t => Int.toNat (g t)) +
        (sumMNat_s21 (N + 1) (fun t => Int.toNat (g t)) - sumMNat_s21 t0 (fun t => Int.toNat (g t))) =
        sumMNat_s21 (N + 1) (fun t => Int.toNat (g t)) + M := by
      simp only [sumMNat_s21] at hmono ⊢
      dsimp only [M]
      omega
    have hmul_sq : 2 * M * (M + 1) = 2 * M ^ 2 + 2 * M := by
      rw [Nat.pow_two, Nat.mul_add (2 * M) M 1, Nat.mul_one, Nat.mul_assoc 2 M M]
    have hcomb : 2 * M * (M + 1) ≤ 2 * (sumMNat_s21 (N + 1) (fun t => Int.toNat (g t)) + M) := by
      calc 2 * M * (M + 1)
          = M * (M + 1) + M * (M + 1) := by rw [Nat.mul_assoc, Nat.two_mul]
        _ ≤ 2 * sumMNat_s21 (t0 + 1) (fun t => Int.toNat (g t)) +
            2 * (sumMNat_s21 (N + 1) (fun t => Int.toNat (g t)) - sumMNat_s21 t0 (fun t => Int.toNat (g t))) :=
            Nat.add_le_add hfwd hbwd
        _ = 2 * (sumMNat_s21 (N + 1) (fun t => Int.toNat (g t)) + M) := by
            rw [← Nat.mul_add, hadd]
    rw [hmul_sq, Nat.mul_add] at hcomb
    dsimp [M] at hcomb
    have h2_le : 2 * (Int.toNat (g t0)) ^ 2 ≤ 2 * sumMNat_s21 (N + 1) (fun t => Int.toNat (g t)) := by omega
    exact Nat.le_of_mul_le_mul_left h2_le (by decide : 0 < 2)

private theorem raney_diff_rotL_s21 (w : List Bool) (s i : Nat)
    (_hN : 1 ≤ w.length) (hs : s < w.length) (hi : i ≤ w.length) :
    let N := w.length
    let r := ones w
    let a := (s + i) % N
    ((i * r : Nat) : Int) - ((N * ones ((rotL s w).take i) : Nat) : Int) =
      (((a * r : Nat) : Int) - ((N * ones (w.take a) : Nat) : Int)) -
      (((s * r : Nat) : Int) - ((N * ones (w.take s) : Nat) : Int)) := by
  intro N r a
  by_cases hsi : s + i < N
  · have ha_eq : a = s + i := Nat.mod_eq_of_lt hsi
    have hsplit : w.take (s + i) = w.take s ++ (rotL s w).take i := by
      have hdrop : (rotL s w).take i = (w.drop s).take i := by
        unfold rotL
        have hN0 : w.length ≠ 0 := by omega
        simp only [hN0, ↓reduceIte, Nat.mod_eq_of_lt hs]
        rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      rw [hdrop]
      apply List.ext_getElem
      · simp only [List.length_take, List.length_append, List.length_drop]; omega
      · intro j hj1 _
        simp only [List.length_take] at hj1
        by_cases hjs : j < s
        · rw [List.getElem_append_left (by simp [List.length_take]; omega),
              List.getElem_take, List.getElem_take]
        · have hs_le : s ≤ j := by omega
          have hlen_s : (w.take s).length = s := by simp [List.length_take]; omega
          simp only [List.getElem_append_right (by rw [hlen_s]; exact hs_le), hlen_s,
              List.getElem_take, List.getElem_drop]
          congr 1; exact (Nat.add_sub_of_le hs_le).symm
    have hones_eq : ones (w.take (s + i)) = ones (w.take s) + ones ((rotL s w).take i) := by
      rw [hsplit, ones_append]
    rw [ha_eq, hones_eq, Nat.add_mul, Nat.mul_add]
    omega
  · by_cases heq : s + i = N
    · have ha_eq : a = 0 := by dsimp [a]; rw [heq, Nat.mod_self]
      have htake : (rotL s w).take i = w.drop s := by
        unfold rotL
        have hN0 : w.length ≠ 0 := by omega
        simp only [hN0, ↓reduceIte, Nat.mod_eq_of_lt hs]
        rw [List.take_append_of_le_length (by rw [List.length_drop]; omega),
            List.take_of_length_le (by rw [List.length_drop]; omega)]
      have hones_eq : ones (w.take s) + ones ((rotL s w).take i) = r := by
        rw [htake, ← ones_append, List.take_append_drop]
      rw [ha_eq]
      simp only [Nat.zero_mul, List.take_zero, ones, Int.natCast_zero, Nat.mul_zero, Int.sub_zero,
          Int.zero_sub]
      have hmul_r : i * r + s * r = N * r := by rw [← Nat.add_mul, Nat.add_comm i s, heq]
      have hmul_o : N * ones (w.take s) + N * ones ((rotL s w).take i) = N * r := by
        rw [← Nat.mul_add, hones_eq]
      omega
    · have hN_lt : N < s + i := by omega
      have ha_eq : a = s + i - N := by
        dsimp [a]
        have h1 : s + i = (s + i - N) + 1 * N := by dsimp [N]; omega
        have hlt_N : s + i - N < N := by dsimp [N]; omega
        have hmod1 : (s + i - N + 1 * N) % N = (s + i - N) % N := Nat.add_mul_mod_self_right _ 1 N
        conv => lhs; rw [h1, hmod1, Nat.mod_eq_of_lt hlt_N]
      have hsplit : (rotL s w).take i = w.drop s ++ w.take a := by
        unfold rotL
        have hN0 : w.length ≠ 0 := by omega
        rw [if_neg hN0, Nat.mod_eq_of_lt hs, take_append_s21, List.length_drop,
            List.take_of_length_le (by rw [List.length_drop]; omega)]
        have hsub_a : i - (w.length - s) = a := by rw [ha_eq]; dsimp [N]; omega
        rw [hsub_a, List.take_take, Nat.min_eq_left (by rw [ha_eq]; dsimp [N]; omega)]
      have hdrop_ones : ones (w.take s) + ones (w.drop s) = r := by
        rw [← ones_append, List.take_append_drop]
      have hones_eq : ones ((rotL s w).take i) + ones (w.take s) = r + ones (w.take a) := by
        rw [hsplit, ones_append]; omega
      have hsum_i : i + s = N + a := by omega
      have hmul_r : i * r + s * r = N * r + a * r := by rw [← Nat.add_mul, hsum_i, Nat.add_mul]
      have hmul_o : N * ones ((rotL s w).take i) + N * ones (w.take s) = N * r + N * ones (w.take a) := by
        rw [← Nat.mul_add, hones_eq, Nat.mul_add]
      omega

private theorem ones_take_succ_step_s21 (w : List Bool) (t : Nat) (ht : t < w.length) :
    ones (w.take t) ≤ ones (w.take (t + 1)) ∧ ones (w.take (t + 1)) ≤ ones (w.take t) + 1 := by
  rw [ones_take_succ_s21 w t ht]
  cases w[t] <;> simp <;> omega

/-- **Theorem S4 (`deficitMinus_sq_le_two_deltaCyc`, Tier 1, `(d)` standalone structural inequality)**:
    For every binary word `W` with `1 ≤ ones W < W.length`,
    `(deficitMinus W - 1)^2 ≤ 2 * deltaCyc W.length (ones W) W`. -/
theorem deficitMinus_sq_le_two_deltaCyc (W : List Bool)
    (hr : 1 ≤ ones W) (hrN : ones W < W.length) :
    (deficitMinus W - 1) ^ 2 ≤ 2 * deltaCyc W.length (ones W) W := by
  let N := W.length
  let r := ones W
  have hN : 1 ≤ N := by omega
  by_cases hD1 : deficitMinus W ≤ 1
  · have : deficitMinus W - 1 = 0 := by omega
    rw [this]; simp
  · have hD2 : 2 ≤ deficitMinus W := by omega
    obtain ⟨s1, s2, _hs1, _hs2, hdist⟩ := deltaCyc_exists_min_s21 W hN hr hrN
    let u := rotL s1 W
    let v := rotL s2 (dStar N r)
    have hu_len : u.length = N := rotL_length s1 W
    have hv_len : v.length = N := by dsimp [v]; rw [rotL_length, dStar_length]
    have hu_ones : ones u = r := ones_rotL s1 W
    have hv_ones : ones v = r := by dsimp [v]; rw [ones_rotL, dStar_ones N r hN (by omega)]
    have hdu : deficitMinus u = deficitMinus W := deficitMinus_rotL W s1
    have hnot_spec : ¬ (∀ s < u.length, ∀ i ≤ u.length,
        i * ones u ≤ u.length * (ones ((rotL s u).take i) + (deficitMinus W - 1))) := by
      intro hspec
      have hle := deficitMinus_le_of_spec u (by rw [hu_len]; exact hN) (deficitMinus W - 1) hspec
      rw [hdu] at hle
      omega
    have hex_si : ∃ s < N, ∃ i ≤ N,
        N * (ones ((rotL s u).take i) + (deficitMinus W - 1)) < i * r := by
      apply Classical.byContradiction
      intro hno
      apply hnot_spec
      intro s hs i hi
      apply Classical.byContradiction
      intro hgt
      apply hno
      refine ⟨s, by rw [← hu_len]; exact hs, i, by rw [← hu_len]; exact hi, ?_⟩
      rw [hu_len, hu_ones] at hgt
      omega
    obtain ⟨s, hs, i, hi, hlt_u⟩ := hex_si
    let a := (s + i) % N
    have ha_lt : a < N := Nat.mod_lt _ hN
    let f : Nat → Int := fun t => (ones (v.take t) : Int) - (ones (u.take t) : Int)
    have hf0 : f 0 = 0 := by simp [f, ones]
    have hfN : f N = 0 := by
      dsimp [f]
      rw [List.take_of_length_le (by omega : v.length ≤ N),
          List.take_of_length_le (by omega : u.length ≤ N), hv_ones, hu_ones]
      omega
    have hfstep : ∀ t < N, f (t + 1) ≤ f t + 1 ∧ f t ≤ f (t + 1) + 1 := by
      intro t ht
      have hu_st := ones_take_succ_step_s21 u t (by omega)
      have hv_st := ones_take_succ_step_s21 v t (by omega)
      dsimp [f]
      omega
    have hAu_lb : (N : Int) * ((deficitMinus W - 1 : Nat) : Int) + 1 ≤
        (((a * r : Nat) : Int) - ((N * ones (u.take a) : Nat) : Int)) -
        (((s * r : Nat) : Int) - ((N * ones (u.take s) : Nat) : Int)) := by
      have hr_diff := raney_diff_rotL_s21 u s i (by omega) (by omega) (by omega)
      simp only [hu_len, hu_ones] at hr_diff
      rw [← hr_diff]
      rw [Nat.mul_add] at hlt_u
      omega
    have hAv_ub : (((a * r : Nat) : Int) - ((N * ones (v.take a) : Nat) : Int)) -
        (((s * r : Nat) : Int) - ((N * ones (v.take s) : Nat) : Int)) ≤ (N : Int) := by
      have hr_diff := raney_diff_rotL_s21 v s i (by omega) (by omega) (by omega)
      simp only [hv_len, hv_ones] at hr_diff
      rw [← hr_diff]
      have hrot_v : rotL s v = rotL ((s2 + s) % N) (dStar N r) := by
        dsimp [v]; rw [rotL_add, ← rotL_mod (s2 + s) (dStar N r), dStar_length]
      have hupper : i * r ≤ N * ones ((rotL s v).take i) + N := by
        rw [hrot_v]
        have h1 := ones_rotL_dStar_lower_s21 N r ((s2 + s) % N) i hN (by omega) (Nat.mod_lt _ hN) hi
        rw [Nat.mul_add, Nat.mul_one] at h1
        exact h1
      omega
    have hf_diff : (deficitMinus W - 1 : Nat) ≤ Int.toNat (f a) + Int.toNat (- f s) := by
      have hN_diff : (N : Int) * (f a - f s) =
          ((((a * r : Nat) : Int) - ((N * ones (u.take a) : Nat) : Int)) -
           (((s * r : Nat) : Int) - ((N * ones (u.take s) : Nat) : Int))) -
          ((((a * r : Nat) : Int) - ((N * ones (v.take a) : Nat) : Int)) -
           (((s * r : Nat) : Int) - ((N * ones (v.take s) : Nat) : Int))) := by
        dsimp [f]
        rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
        omega
      have hmul_gt : (N : Int) * ((deficitMinus W - 2 : Nat) : Int) < (N : Int) * (f a - f s) := by
        have hsub2 : ((deficitMinus W - 1 : Nat) : Int) - 1 = ((deficitMinus W - 2 : Nat) : Int) := by omega
        rw [hN_diff]
        have h1 : (N : Int) * ((deficitMinus W - 1 : Nat) : Int) - (N : Int) =
            (N : Int) * ((deficitMinus W - 2 : Nat) : Int) := by
          rw [← hsub2, Int.mul_sub, Int.mul_one]
        omega
      have hfa_fs : ((deficitMinus W - 1 : Nat) : Int) ≤ f a - f s := by
        have hlt_int : ((deficitMinus W - 2 : Nat) : Int) < f a - f s := by
          apply Classical.byContradiction
          intro hnot
          have hle : f a - f s ≤ ((deficitMinus W - 2 : Nat) : Int) := by omega
          have hmul_le : (N : Int) * (f a - f s) ≤ (N : Int) * ((deficitMinus W - 2 : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_left hle (by omega)
          omega
        omega
      omega
    have hsq_pos := sumMNat_peak_sq_s21 N a (by omega) f hf0 hfN hfstep
    have hneg_step : ∀ t < N, -f (t + 1) ≤ -f t + 1 ∧ -f t ≤ -f (t + 1) + 1 := by
      intro t ht
      have h1 := (hfstep t ht).1
      have h2 := (hfstep t ht).2
      exact ⟨neg_step_s21 h2, neg_step_s21 h1⟩
    have hsq_neg := sumMNat_peak_sq_s21 N s (by omega) (fun t => - f t)
      (by simp [hf0]) (by simp [hfN]) hneg_step
    have hsum_add : sumMNat_s21 (N + 1) (fun t => Int.toNat (f t)) +
        sumMNat_s21 (N + 1) (fun t => Int.toNat (- f t)) =
        sumMNat_s21 N (fun t => Int.natAbs (f (t + 1))) := by
      have h0 : Int.toNat (f 0) + Int.toNat (- f 0) = 0 := by simp [hf0]
      have hrec : ∀ k, sumMNat_s21 (k + 1) (fun t => Int.toNat (f t)) +
          sumMNat_s21 (k + 1) (fun t => Int.toNat (- f t)) =
          (Int.toNat (f 0) + Int.toNat (- f 0)) +
            sumMNat_s21 k (fun t => Int.natAbs (f (t + 1))) := by
        intro k
        induction k with
        | zero => simp [sumMNat_s21]
        | succ k ihk =>
          simp only [sumMNat_s21] at ihk ⊢
          have habs : Int.toNat (f (k + 1)) + Int.toNat (- f (k + 1)) = Int.natAbs (f (k + 1)) := by
            omega
          omega
      rw [hrec N, h0, Nat.zero_add]
    have hsum_l1 : sumMNat_s21 N (fun t => Int.natAbs (f (t + 1))) = l1DistNat (oneIndices u) (oneIndices v) := by
      have hcongr : ∀ k, sumMNat_s21 k (fun t => Int.natAbs (f (t + 1))) =
          sumMNat_s21 k (fun t => Int.natAbs ((ones (u.take (t + 1)) : Int) - (ones (v.take (t + 1)) : Int))) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [sumMNat_s21, ihk]
          congr 1
          dsimp [f]
          have hneg : ∀ x y : Int, Int.natAbs (y - x) = Int.natAbs (x - y) := fun x y => by omega
          exact hneg _ _
      rw [hcongr N, ← hu_len]
      exact sum_take_diff_eq_l1Dist_s21 u v (hu_len.trans hv_len.symm) (hu_ones.trans hv_ones.symm)
    let M1 := Int.toNat (f a)
    let M2 := Int.toNat (- f s)
    have h2sq : (M1 + M2) ^ 2 ≤ 2 * (M1 ^ 2 + M2 ^ 2) := by
      have hle_diag : 2 * (M1 * M2) ≤ M1 ^ 2 + M2 ^ 2 := by
        by_cases h12 : M1 ≤ M2
        · let d := M2 - M1
          have hM2 : M2 = M1 + d := (Nat.add_sub_of_le h12).symm
          have hs := sq_add_s21 M1 d
          have hm : M1 * M2 = M1 ^ 2 + M1 * d := by
            rw [hM2, Nat.mul_add, Nat.pow_two]
          have hsq2 : M2 ^ 2 = M1 ^ 2 + 2 * (M1 * d) + d ^ 2 := by
            rw [hM2, hs]
          rw [hsq2, hm]
          omega
        · have h21 : M2 ≤ M1 := by omega
          let d := M1 - M2
          have hM1 : M1 = M2 + d := (Nat.add_sub_of_le h21).symm
          have hs := sq_add_s21 M2 d
          have hm : M1 * M2 = M2 ^ 2 + M2 * d := by
            rw [hM1, Nat.add_mul, Nat.pow_two, Nat.mul_comm d M2]
          have hsq1 : M1 ^ 2 = M2 ^ 2 + 2 * (M2 * d) + d ^ 2 := by
            rw [hM1, hs]
          rw [hsq1, hm]
          omega
      rw [sq_add_s21 M1 M2, Nat.mul_add]
      omega
    have hsq_mono : (deficitMinus W - 1) ^ 2 ≤ (M1 + M2) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]
      exact Nat.mul_le_mul hf_diff hf_diff
    have hsum_sq : M1 ^ 2 + M2 ^ 2 ≤ deltaCyc N r W := by
      have : sumMNat_s21 (N + 1) (fun t => Int.toNat (f t)) +
          sumMNat_s21 (N + 1) (fun t => Int.toNat (- f t)) ≤ deltaCyc N r W := by
        rw [hsum_add, hsum_l1]; exact hdist
      dsimp [M1, M2] at hsq_pos hsq_neg ⊢
      omega
    dsimp [M1, M2] at h2sq hsq_mono hsum_sq
    dsimp [N, r] at h2sq hsq_mono hsum_sq
    omega

/-- Raw Tier-1 CDE swap-neighborhood bound `K_CDE_T1_unif r = natSqrt r - (15 + bitLen r)`. -/
def K_CDE_T1_unif (r : Nat) : Nat := natSqrt r - (15 + bitLen r)

/-- Monotone Tier-1 CDE swap-neighborhood bound. -/
def K_CDE_T1_mono (r : Nat) : Nat :=
  if r < 2 ^ 11 then 0 else Nat.max (K_CDE_T1_unif r) (K_CDE_T1_unif (2 ^ (bitLen r - 1) - 1))

/-- Raw Tier-2 CDE swap-neighborhood bound `K_CDE_T2_raw r = natSqrt r - (10 + 5 * bitLen r)`. -/
def K_CDE_T2_raw (r : Nat) : Nat := natSqrt r - (10 + 5 * bitLen r)

/-- Monotone Tier-2 CDE swap-neighborhood bound. -/
def K_CDE_T2_mono (r : Nat) : Nat :=
  if r < 2 ^ 13 then 0 else Nat.max (K_CDE_T2_raw r) (K_CDE_T2_raw (2 ^ (bitLen r - 1) - 1))

/-- Closed-form monotone CDE-induced swap-neighborhood exclusion radius `K_CDE(r)`. -/
def K_CDE (r : Nat) : Nat :=
  if r < 1636 then Nat.max 10 (Nat.min (natSqrt r - 9) 28)
  else if r < 47468 then Nat.max 28 (Nat.min (natSqrt r - 12) 186)
  else if r < 623217985 then Nat.max 186 (Nat.max (Nat.min (K_CDE_T1_mono r) 24804) (K_CDE_T2_mono r))
  else Nat.max 10 (K_CDE_T2_mono r)

/-- `kappa_CDE r = K_CDE r + 1`. -/
def kappa_CDE (r : Nat) : Nat := K_CDE r + 1

private theorem natSqrt_mono_s21 {a b : Nat} (hab : a ≤ b) : natSqrt a ≤ natSqrt b := by
  apply Classical.byContradiction
  intro hgt
  have hlt : natSqrt b + 1 ≤ natSqrt a := by omega
  have h1 := (natSqrt_spec a).1
  have h2 := (natSqrt_spec b).2
  have hsq : (natSqrt b + 1) ^ 2 ≤ (natSqrt a) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hlt hlt
  omega

private theorem le_natSqrt_iff_s21 {a n : Nat} : a ≤ natSqrt n ↔ a ^ 2 ≤ n := by
  constructor
  · intro h
    have hsq : a ^ 2 ≤ (natSqrt n) ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul h h
    exact Nat.le_trans hsq (natSqrt_spec n).1
  · intro h
    apply Classical.byContradiction
    intro hgt
    have hle : natSqrt n + 1 ≤ a := by omega
    have hsq : (natSqrt n + 1) ^ 2 ≤ a ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hle hle
    have h2 := (natSqrt_spec n).2
    omega

private theorem bitLen_pred_pow2_s21 (m : Nat) (hm : 1 ≤ m) : bitLen (2 ^ m - 1) = m := by
  have hpos : 1 ≤ 2 ^ m - 1 := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  have hs := (bitLen_spec (2 ^ m - 1)).2 hpos
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 ^ bitLen (2 ^ m - 1) ≤ 2 ^ (m - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    have h1 : 1 ≤ 2 ^ (m - 1) := Nat.pow_pos (by decide)
    omega
  · have hpow : 2 ^ m ≤ 2 ^ (bitLen (2 ^ m - 1) - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

private theorem K_CDE_T1_mono_sq_le_s21 {r k : Nat} (hr : 2 ^ 11 ≤ r) (hk : k ≤ K_CDE_T1_mono r) :
    (k + 14 + bitLen r) ^ 2 ≤ r := by
  have hr1 : 1 ≤ r := by omega
  have hm12 : 12 ≤ bitLen r := by
    have := (bitLen_spec r).2 hr1
    apply Classical.byContradiction
    intro hlt
    have hpow : 2 ^ bitLen r ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hr_not : ¬ (r < 2 ^ 11) := by omega
  unfold K_CDE_T1_mono at hk
  simp only [hr_not, ↓reduceIte] at hk
  have hbnd := (bitLen_spec r).2 hr1
  have hprev : 2 ^ (bitLen r - 1) - 1 ≤ r := by omega
  have hs_prev : natSqrt (2 ^ (bitLen r - 1) - 1) ≤ natSqrt r := natSqrt_mono_s21 hprev
  have h1 : K_CDE_T1_unif r ≤ natSqrt r - (14 + bitLen r) := by
    unfold K_CDE_T1_unif; omega
  have h2 : K_CDE_T1_unif (2 ^ (bitLen r - 1) - 1) ≤ natSqrt r - (14 + bitLen r) := by
    unfold K_CDE_T1_unif
    rw [bitLen_pred_pow2_s21 (bitLen r - 1) (by omega)]
    omega
  have hk_le : k ≤ natSqrt r - (14 + bitLen r) := Nat.le_trans hk (Nat.max_le.mpr ⟨h1, h2⟩)
  by_cases hkr : k = 0
  · subst hkr
    have hpow : (14 + bitLen r) ^ 2 ≤ 2 ^ (bitLen r - 1) := by
      have hgen : ∀ t : Nat, (14 + (t + 12)) ^ 2 ≤ 2 ^ (t + 12 - 1) := by
        intro t
        induction t with
        | zero => decide
        | succ t ih =>
          have h2e : 2 ^ (t + 1 + 12 - 1) = 2 * 2 ^ (t + 12 - 1) := by
            rw [show t + 1 + 12 - 1 = (t + 12 - 1) + 1 by omega, Nat.pow_succ]; omega
          have hge26 : 26 ≤ 14 + (t + 12) := by omega
          have hsq : ((14 + (t + 12)) + 1) ^ 2 ≤ 2 * (14 + (t + 12)) ^ 2 := by
            let x := 14 + (t + 12)
            have hx1 := sq_add_s21 x 1
            rw [Nat.mul_one, Nat.one_pow] at hx1
            have hxx : 26 * x ≤ x ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right x hge26
            dsimp [x] at hx1 hxx; omega
          rw [show 14 + (t + 1 + 12) = (14 + (t + 12)) + 1 by omega, h2e]
          omega
      have heq : bitLen r = (bitLen r - 12) + 12 := by omega
      rw [heq]; exact hgen (bitLen r - 12)
    rw [Nat.zero_add]
    exact Nat.le_trans hpow hbnd.1
  · exact le_natSqrt_iff_s21.mp (by omega)

private theorem K_CDE_T2_mono_sq_le_s21 {r k : Nat} (hr : 2 ^ 13 ≤ r) (hk : k ≤ K_CDE_T2_mono r) :
    (k + 5 + 5 * bitLen r) ^ 2 ≤ r := by
  have hr1 : 1 ≤ r := by omega
  have hm14 : 14 ≤ bitLen r := by
    have := (bitLen_spec r).2 hr1
    apply Classical.byContradiction
    intro hlt
    have hpow : 2 ^ bitLen r ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hr_not : ¬ (r < 2 ^ 13) := by omega
  unfold K_CDE_T2_mono at hk
  simp only [hr_not, ↓reduceIte] at hk
  have hbnd := (bitLen_spec r).2 hr1
  have hprev : 2 ^ (bitLen r - 1) - 1 ≤ r := by omega
  have hs_prev : natSqrt (2 ^ (bitLen r - 1) - 1) ≤ natSqrt r := natSqrt_mono_s21 hprev
  have h1 : K_CDE_T2_raw r ≤ natSqrt r - (5 + 5 * bitLen r) := by
    unfold K_CDE_T2_raw; omega
  have h2 : K_CDE_T2_raw (2 ^ (bitLen r - 1) - 1) ≤ natSqrt r - (5 + 5 * bitLen r) := by
    unfold K_CDE_T2_raw
    rw [bitLen_pred_pow2_s21 (bitLen r - 1) (by omega)]
    omega
  have hk_le : k ≤ natSqrt r - (5 + 5 * bitLen r) := Nat.le_trans hk (Nat.max_le.mpr ⟨h1, h2⟩)
  by_cases hkr : k = 0
  · subst hkr
    have hpow : (5 + 5 * bitLen r) ^ 2 ≤ 2 ^ (bitLen r - 1) := by
      have hgen : ∀ t : Nat, (5 + 5 * (t + 14)) ^ 2 ≤ 2 ^ (t + 14 - 1) := by
        intro t
        induction t with
        | zero => decide
        | succ t ih =>
          have h2e : 2 ^ (t + 1 + 14 - 1) = 2 * 2 ^ (t + 14 - 1) := by
            rw [show t + 1 + 14 - 1 = (t + 14 - 1) + 1 by omega, Nat.pow_succ]; omega
          have hge75 : 75 ≤ 5 + 5 * (t + 14) := by omega
          have hsq : ((5 + 5 * (t + 14)) + 5) ^ 2 ≤ 2 * (5 + 5 * (t + 14)) ^ 2 := by
            let x := 5 + 5 * (t + 14)
            have hx1 := sq_add_s21 x 5
            rw [show (5 : Nat) ^ 2 = 25 by decide, Nat.mul_comm x 5, ← Nat.mul_assoc] at hx1
            have hxx : 75 * x ≤ x ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right x hge75
            dsimp [x] at hx1 hxx; omega
          rw [show 5 + 5 * (t + 1 + 14) = (5 + 5 * (t + 14)) + 5 by omega, h2e]
          omega
      have heq : bitLen r = (bitLen r - 14) + 14 := by omega
      rw [heq]; exact hgen (bitLen r - 14)
    rw [Nat.zero_add]
    exact Nat.le_trans hpow hbnd.1
  · exact le_natSqrt_iff_s21.mp (by omega)

private theorem K_CDE_le_natSqrt_s21 (r : Nat) :
    K_CDE r ≤ Nat.max 10 (natSqrt r - 9) := by
  unfold K_CDE
  split
  · exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_right _ _)⟩
  · split
    · rename_i hge1 _
      have h37 : 37 ^ 2 ≤ 1636 := by decide
      have hs37 : 37 ≤ natSqrt r := le_natSqrt_iff_s21.mpr (by omega)
      exact Nat.max_le.mpr ⟨Nat.le_trans (by omega : 28 ≤ natSqrt r - 9) (Nat.le_max_right _ _),
        Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (by omega) (Nat.le_max_right _ _))⟩
    · split
      · rename_i hge1 hge2 _
        have hs186 : 186 ≤ natSqrt r - 9 := by
          have hsq : 195 ^ 2 ≤ r := by
            have : 195 ^ 2 ≤ 47468 := by decide
            omega
          have := le_natSqrt_iff_s21.mpr hsq
          omega
        have ht1 : K_CDE_T1_mono r ≤ natSqrt r - 9 := by
          have h211 : 2 ^ 11 ≤ 47468 := by decide
          have hsq := @K_CDE_T1_mono_sq_le_s21 r (K_CDE_T1_mono r) (by omega) (Nat.le_refl _)
          have := le_natSqrt_iff_s21.mpr hsq
          omega
        have ht2 : K_CDE_T2_mono r ≤ natSqrt r - 9 := by
          have h213 : 2 ^ 13 ≤ 47468 := by decide
          have hbl1 : 1 ≤ bitLen r := by
            apply Classical.byContradiction
            intro h0
            have h0' : bitLen r = 0 := by omega
            have hb := ((bitLen_spec r).2 (by omega)).2
            rw [h0'] at hb; omega
          have hsq := @K_CDE_T2_mono_sq_le_s21 r (K_CDE_T2_mono r) (by omega) (Nat.le_refl _)
          have := le_natSqrt_iff_s21.mpr hsq
          omega
        exact Nat.le_trans (Nat.max_le.mpr ⟨hs186,
          Nat.max_le.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) ht1, ht2⟩⟩) (Nat.le_max_right _ _)
      · rename_i _ _ hge3
        have ht2 : K_CDE_T2_mono r ≤ natSqrt r - 9 := by
          have h213 : 2 ^ 13 ≤ 623217985 := by decide
          have hbl1 : 1 ≤ bitLen r := by
            apply Classical.byContradiction
            intro h0
            have h0' : bitLen r = 0 := by omega
            have hb := ((bitLen_spec r).2 (by omega)).2
            rw [h0'] at hb; omega
          have hsq := @K_CDE_T2_mono_sq_le_s21 r (K_CDE_T2_mono r) (by omega) (Nat.le_refl _)
          have := le_natSqrt_iff_s21.mpr hsq
          omega
        exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ht2 (Nat.le_max_right _ _)⟩

private theorem kappa_CDE_ge_11_s21 (r : Nat) : 11 ≤ kappa_CDE r := by
  unfold kappa_CDE K_CDE
  split
  · exact Nat.succ_le_succ (Nat.le_max_left _ _)
  · split
    · exact Nat.succ_le_succ (Nat.le_trans (by decide) (Nat.le_max_left _ _))
    · split
      · exact Nat.succ_le_succ (Nat.le_trans (by decide) (Nat.le_max_left _ _))
      · exact Nat.succ_le_succ (Nat.le_max_left _ _)

private theorem kappa_CDE_two_sq_gt_s21 {r : Nat} (hr : 1636 ≤ r) :
    r < 2 * (kappa_CDE r) ^ 2 := by
  by_cases h1 : r < 47468
  · unfold kappa_CDE K_CDE
    simp only [show ¬ (r < 1636) by omega, h1, ↓reduceIte]
    have hge29 : 29 ≤ Nat.max 28 (Nat.min (natSqrt r - 12) 186) + 1 :=
      Nat.le_trans (by decide : 29 ≤ 28 + 1) (Nat.succ_le_succ (Nat.le_max_left _ _))
    by_cases h1682 : r < 1682
    · have h29 : 2 * 29 ^ 2 = 1682 := by decide
      have hsq : 29 ^ 2 ≤ (Nat.max 28 (Nat.min (natSqrt r - 12) 186) + 1) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hge29 hge29
      omega
    · have h41_sq : 41 ^ 2 ≤ 1682 := by decide
      have hs41 : 41 ≤ natSqrt r := le_natSqrt_iff_s21.mpr (by omega)
      by_cases h198 : 198 ≤ natSqrt r
      · have hge187 : 187 ≤ Nat.max 28 (Nat.min (natSqrt r - 12) 186) + 1 := by
          have hmin : 186 ≤ Nat.min (natSqrt r - 12) 186 := Nat.le_min.mpr ⟨by omega, Nat.le_refl _⟩
          exact Nat.succ_le_succ (Nat.le_trans hmin (Nat.le_max_right _ _))
        have hsq : 187 ^ 2 ≤ (Nat.max 28 (Nat.min (natSqrt r - 12) 186) + 1) ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hge187 hge187
        have : 47468 < 2 * 187 ^ 2 := by decide
        omega
      · have hle197 : natSqrt r ≤ 197 := by omega
        have hge_s : natSqrt r - 11 ≤ Nat.max 28 (Nat.min (natSqrt r - 12) 186) + 1 := by
          have hmin : natSqrt r - 12 ≤ Nat.min (natSqrt r - 12) 186 :=
            Nat.le_min.mpr ⟨Nat.le_refl _, by omega⟩
          have hmax := Nat.succ_le_succ (Nat.le_trans hmin (Nat.le_max_right 28 ((natSqrt r - 12).min 186)))
          exact Nat.le_trans (by omega : natSqrt r - 11 ≤ natSqrt r - 12 + 1) hmax
        have hr_lt : r < (natSqrt r + 1) ^ 2 := (natSqrt_spec r).2
        have h2s : (natSqrt r + 1) ^ 2 ≤ 2 * (natSqrt r - 11) ^ 2 := by
          let s := natSqrt r
          have hs1 := sq_add_s21 s 1
          rw [Nat.mul_one, Nat.one_pow] at hs1
          have hs2 := sq_sub_s21 s 11 (by dsimp [s]; omega)
          have h2s2 : 2 * (s - 11) ^ 2 + 44 * s = 2 * s ^ 2 + 242 := by
            have h := congrArg (2 * ·) hs2
            dsimp only at h
            rw [Nat.mul_add, Nat.mul_add, show 2 * (2 * (s * 11)) = 44 * s by
                  rw [← Nat.mul_assoc, show (2 : Nat) * 2 = 4 by decide, Nat.mul_comm s 11,
                      ← Nat.mul_assoc, show (4 : Nat) * 11 = 44 by decide],
                show (11 : Nat) ^ 2 = 121 by decide] at h
            dsimp [s] at h ⊢
            omega
          have hss : 46 * s ≤ s ^ 2 + 241 := by
            by_cases hs46 : 46 ≤ s
            · have : 46 * s ≤ s ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right s hs46
              omega
            · have hs45 : s ≤ 45 := by omega
              have hcases : s = 41 ∨ s = 42 ∨ s = 43 ∨ s = 44 ∨ s = 45 := by dsimp [s] at *; omega
              rcases hcases with hs_eq | hs_eq | hs_eq | hs_eq | hs_eq <;> (rw [hs_eq]; decide)
          dsimp [s] at hs1 h2s2 hss; omega
        have hsq : (natSqrt r - 11) ^ 2 ≤ (Nat.max 28 (Nat.min (natSqrt r - 12) 186) + 1) ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hge_s hge_s
        omega
  · by_cases h2 : r < 623217985
    · unfold kappa_CDE K_CDE
      simp only [show ¬ (r < 1636) by omega, h1, h2, ↓reduceIte]
      by_cases h24804 : K_CDE_T1_mono r < 24804
      · have hm16 : 16 ≤ bitLen r := by
          have := (bitLen_spec r).2 (by omega)
          apply Classical.byContradiction
          intro hlt
          have hpow : 2 ^ bitLen r ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
          have h215 : 2 ^ 15 < 47468 := by decide
          omega
        have hm30 : bitLen r ≤ 30 := by
          have := (bitLen_spec r).2 (by omega)
          apply Classical.byContradiction
          intro hlt
          have hpow : 2 ^ 30 ≤ 2 ^ (bitLen r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h230 : 623217985 ≤ 2 ^ 30 := by decide
          omega
        by_cases h70k : r < 69938
        · have h187 : 187 ≤ Nat.max 186 (Nat.max (Nat.min (K_CDE_T1_mono r) 24804) (K_CDE_T2_mono r)) + 1 :=
            Nat.succ_le_succ (Nat.le_max_left _ _)
          have hsq : 187 ^ 2 ≤ (Nat.max 186 (Nat.max (Nat.min (K_CDE_T1_mono r) 24804) (K_CDE_T2_mono r)) + 1) ^ 2 := by
            rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul h187 h187
          have : 69938 = 2 * 187 ^ 2 := by decide
          omega
        · have h264_sq : 264 ^ 2 ≤ 69938 := by decide
          have hs264 : 264 ≤ natSqrt r := le_natSqrt_iff_s21.mpr (by omega)
          have hge_t1 : natSqrt r - (14 + bitLen r) ≤
              Nat.max 186 (Nat.max (Nat.min (K_CDE_T1_mono r) 24804) (K_CDE_T2_mono r)) + 1 := by
            have h211 : 2 ^ 11 ≤ 47468 := by decide
            have ht1_le : K_CDE_T1_unif r ≤ K_CDE_T1_mono r := by
              unfold K_CDE_T1_mono
              simp only [show ¬ (r < 2 ^ 11) by omega, ↓reduceIte]
              exact Nat.le_max_left _ _
            have hmin : K_CDE_T1_mono r ≤ Nat.min (K_CDE_T1_mono r) 24804 :=
              Nat.le_min.mpr ⟨Nat.le_refl _, by omega⟩
            have hmax := Nat.succ_le_succ
              (Nat.le_trans ht1_le
                (Nat.le_trans hmin
                  (Nat.le_trans (Nat.le_max_left ((K_CDE_T1_mono r).min 24804) (K_CDE_T2_mono r))
                    (Nat.le_max_right 186 _))))
            unfold K_CDE_T1_unif at hmax
            exact Nat.le_trans (by omega : natSqrt r - (14 + bitLen r) ≤ natSqrt r - (15 + bitLen r) + 1) hmax
          have hr_lt : r < (natSqrt r + 1) ^ 2 := (natSqrt_spec r).2
          have h2s : (natSqrt r + 1) ^ 2 ≤ 2 * (natSqrt r - (14 + bitLen r)) ^ 2 := by
            let s := natSqrt r
            let off := 14 + bitLen r
            have hoff : off ≤ 44 := by dsimp [off]; omega
            have hs1 := sq_add_s21 s 1
            rw [Nat.mul_one, Nat.one_pow] at hs1
            have hs2 := sq_sub_s21 s off (by dsimp [s, off]; omega)
            have h2s2 : 2 * (s - off) ^ 2 + 2 * (2 * off * s) = 2 * s ^ 2 + 2 * off ^ 2 := by
              have h := congrArg (2 * ·) hs2
              dsimp only at h
              rw [Nat.mul_add (2 : Nat) ((s - off) ^ 2), Nat.mul_add (2 : Nat) (s ^ 2),
                  ← Nat.mul_assoc 2 2 (s * off), Nat.mul_comm s off, Nat.mul_assoc 2 2 (off * s),
                  ← Nat.mul_assoc 2 off s] at h
              exact h
            have hss : 180 * s ≤ s ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right s (by omega)
            have h2off : 2 * off * s ≤ 88 * s := by
              have : 2 * off ≤ 88 := by omega
              exact Nat.mul_le_mul_right s this
            dsimp [s, off] at hs1 h2s2 hss h2off; omega
          have hsq : (natSqrt r - (14 + bitLen r)) ^ 2 ≤
              (Nat.max 186 (Nat.max (Nat.min (K_CDE_T1_mono r) 24804) (K_CDE_T2_mono r)) + 1) ^ 2 := by
            rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hge_t1 hge_t1
          omega
      · have hge_24805 : 24805 ≤
            Nat.max 186 (Nat.max (Nat.min (K_CDE_T1_mono r) 24804) (K_CDE_T2_mono r)) + 1 := by
          have hmin : 24804 ≤ Nat.min (K_CDE_T1_mono r) 24804 := Nat.le_min.mpr ⟨by omega, Nat.le_refl _⟩
          exact Nat.succ_le_succ (Nat.le_trans hmin (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
        have hsq : 24805 ^ 2 ≤
            (Nat.max 186 (Nat.max (Nat.min (K_CDE_T1_mono r) 24804) (K_CDE_T2_mono r)) + 1) ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hge_24805 hge_24805
        have hcap : 623217985 ≤ 2 * 24805 ^ 2 := by decide
        omega
    · unfold kappa_CDE K_CDE
      simp only [show ¬ (r < 1636) by omega, h1, h2, ↓reduceIte]
      have hm30 : 30 ≤ bitLen r := by
        have := (bitLen_spec r).2 (by omega)
        apply Classical.byContradiction
        intro hlt
        have hpow : 2 ^ bitLen r ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) (by omega)
        have h229 : 2 ^ 29 < 623217985 := by decide
        omega
      have hpow_step : ∀ t : Nat, 4 * (11 * (t + 30) + 20) ^ 2 ≤ 2 ^ (t + 30 - 1) := by
        intro t
        induction t with
        | zero => decide
        | succ t ih =>
          have h2e : 2 ^ (t + 1 + 30 - 1) = 2 * 2 ^ (t + 30 - 1) := by
            rw [show t + 1 + 30 - 1 = (t + 30 - 1) + 1 by omega, Nat.pow_succ]; omega
          have hge350 : 350 ≤ 11 * (t + 30) + 20 := by omega
          have hsq2 : ((11 * (t + 30) + 20) + 11) ^ 2 ≤ 2 * (11 * (t + 30) + 20) ^ 2 := by
            let x := 11 * (t + 30) + 20
            have hx1 := sq_add_s21 x 11
            rw [show (11 : Nat) ^ 2 = 121 by decide, Nat.mul_comm x 11, ← Nat.mul_assoc] at hx1
            have hxx : 350 * x ≤ x ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right x hge350
            dsimp [x] at hx1 hxx; omega
          rw [show 11 * (t + 1 + 30) + 20 = (11 * (t + 30) + 20) + 11 by omega, h2e]
          omega
      have h2m_le : 4 * (11 * bitLen r + 20) ^ 2 ≤ 2 ^ (bitLen r - 1) := by
        have heq : bitLen r = (bitLen r - 30) + 30 := by omega
        rw [heq]; exact hpow_step (bitLen r - 30)
      have hbnd := (bitLen_spec r).2 (by omega)
      have hsq_s : (22 * bitLen r + 40) ^ 2 ≤ r := by
        have h4 : (22 * bitLen r + 40) ^ 2 = 4 * (11 * bitLen r + 20) ^ 2 := by
          have : 22 * bitLen r + 40 = 2 * (11 * bitLen r + 20) := by omega
          rw [this, Nat.mul_pow, show (2 : Nat) ^ 2 = 4 by decide]
        omega
      have hs_ge : 22 * bitLen r + 40 ≤ natSqrt r := le_natSqrt_iff_s21.mpr hsq_s
      have ht2_ge : natSqrt r - (9 + 5 * bitLen r) ≤ Nat.max 10 (K_CDE_T2_mono r) + 1 := by
        have h213 : 2 ^ 13 ≤ 623217985 := by decide
        have h1 : K_CDE_T2_raw r ≤ K_CDE_T2_mono r := by
          unfold K_CDE_T2_mono
          simp only [show ¬ (r < 2 ^ 13) by omega, ↓reduceIte]
          exact Nat.le_max_left _ _
        have hmax := Nat.succ_le_succ (Nat.le_trans h1 (Nat.le_max_right 10 (K_CDE_T2_mono r)))
        unfold K_CDE_T2_raw at hmax
        have hstep1 : natSqrt r - (9 + 5 * bitLen r) ≤ natSqrt r - (10 + 5 * bitLen r) + 1 := by omega
        exact Nat.le_trans hstep1 hmax
      have hr_lt : r < (natSqrt r + 1) ^ 2 := (natSqrt_spec r).2
      have h2s : (natSqrt r + 1) ^ 2 ≤ 2 * (natSqrt r - (9 + 5 * bitLen r)) ^ 2 := by
        let s := natSqrt r
        let off := 9 + 5 * bitLen r
        have hoff : 4 * off + 2 ≤ s := by dsimp [s, off]; omega
        have hs1 := sq_add_s21 s 1
        rw [Nat.mul_one, Nat.one_pow] at hs1
        have hs2 := sq_sub_s21 s off (by dsimp [s, off]; omega)
        have h2s2 : 2 * (s - off) ^ 2 + 4 * (s * off) = 2 * s ^ 2 + 2 * off ^ 2 := by
          have h := congrArg (2 * ·) hs2
          dsimp only at h
          rw [Nat.mul_add (2 : Nat) ((s - off) ^ 2), Nat.mul_add (2 : Nat) (s ^ 2),
              ← Nat.mul_assoc 2 2 (s * off), show (2 : Nat) * 2 = 4 by decide] at h
          exact h
        have hss : 4 * (s * off) + 2 * s ≤ s ^ 2 := by
          have h := Nat.mul_le_mul_right s hoff
          rw [← Nat.pow_two, Nat.add_mul, Nat.mul_comm (4 * off) s, ← Nat.mul_assoc s 4 off,
              Nat.mul_comm s 4, Nat.mul_assoc 4 s off] at h
          exact h
        have ho_pos : 1 ≤ off ^ 2 := Nat.pow_pos (by dsimp [off]; omega)
        dsimp [s, off] at hs1 h2s2 hss ho_pos; omega
      have hsq : (natSqrt r - (9 + 5 * bitLen r)) ^ 2 ≤ (Nat.max 10 (K_CDE_T2_mono r) + 1) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul ht2_ge ht2_ge
      have hsq2 : 2 * (natSqrt r - (9 + 5 * bitLen r)) ^ 2 ≤ 2 * (Nat.max 10 (K_CDE_T2_mono r) + 1) ^ 2 :=
        Nat.mul_le_mul_left 2 hsq
      exact Nat.lt_of_lt_of_le hr_lt (Nat.le_trans h2s hsq2)

private theorem kappa_CDE_nonprimitive_scaling_s21 (q r' : Nat) (hq : 2 ≤ q) (hr' : 1 ≤ r') :
    kappa_CDE (q * r') ≤ q * kappa_CDE r' := by
  have hle_sqrt := K_CDE_le_natSqrt_s21 (q * r')
  have hkap_ub : kappa_CDE (q * r') ≤ Nat.max 11 (natSqrt (q * r') - 8) := by
    unfold kappa_CDE
    by_cases h10 : natSqrt (q * r') - 9 ≤ 10
    · have hm : Nat.max 10 (natSqrt (q * r') - 9) = 10 := Nat.max_eq_left h10
      rw [hm] at hle_sqrt
      have h11 : 11 ≤ Nat.max 11 (natSqrt (q * r') - 8) := Nat.le_max_left _ _
      omega
    · have hm : Nat.max 10 (natSqrt (q * r') - 9) = natSqrt (q * r') - 9 := Nat.max_eq_right (by omega)
      rw [hm] at hle_sqrt
      have hsub : natSqrt (q * r') - 9 + 1 ≤ natSqrt (q * r') - 8 := by omega
      exact Nat.le_trans (Nat.succ_le_succ hle_sqrt) (Nat.le_trans hsub (Nat.le_max_right _ _))
  by_cases hmax11 : natSqrt (q * r') - 8 ≤ 11
  · have hm : Nat.max 11 (natSqrt (q * r') - 8) = 11 := Nat.max_eq_left hmax11
    rw [hm] at hkap_ub
    have hk_ge := kappa_CDE_ge_11_s21 r'
    have hq_mul : 11 ≤ q * 11 := Nat.le_mul_of_pos_left 11 (by omega)
    have hq_kap : q * 11 ≤ q * kappa_CDE r' := Nat.mul_le_mul_left q hk_ge
    omega
  · have hm : Nat.max 11 (natSqrt (q * r') - 8) = natSqrt (q * r') - 8 := Nat.max_eq_right (by omega)
    rw [hm] at hkap_ub
    by_cases hr_small : r' < 1636
    · by_cases hr_361 : r' < 361
      · have hk11 : 11 ≤ kappa_CDE r' := kappa_CDE_ge_11_s21 r'
        by_cases hq2 : q = 2
        · subst hq2
          have hs26 : natSqrt (2 * r') ≤ 26 := by
            apply Classical.byContradiction; intro hgt
            have h27 := le_natSqrt_iff_s21.mp (by omega : 27 ≤ natSqrt (2 * r'))
            have h27sq : 2 * 361 ≤ 27 ^ 2 := by decide
            omega
          omega
        · by_cases hq3 : q = 3
          · subst hq3
            have hs32 : natSqrt (3 * r') ≤ 32 := by
              apply Classical.byContradiction; intro hgt
              have h33 := le_natSqrt_iff_s21.mp (by omega : 33 ≤ natSqrt (3 * r'))
              have h33sq : 3 * 361 ≤ 33 ^ 2 := by decide
              omega
            omega
          · have hq4 : 4 ≤ q := by omega
            have h4sq : q * r' < (q * 11 + 8) ^ 2 := by
              have h1 : q * 361 ≤ q * (4 * 121) := Nat.mul_le_mul_left q (by decide)
              have h2 : q * (4 * 121) ≤ q * (q * 121) :=
                Nat.mul_le_mul_left q (Nat.mul_le_mul_right 121 hq4)
              have h3 : q * (q * 121) = (q * 11) ^ 2 := by rw [Nat.pow_two]; ac_rfl
              have h4 : (q * 11) ^ 2 < (q * 11 + 8) ^ 2 := by
                rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
              have hqr : q * r' ≤ q * 361 := Nat.mul_le_mul_left q (by omega)
              omega
            have hlt_sqrt : natSqrt (q * r') < q * 11 + 8 := by
              apply Classical.byContradiction; intro hge
              have := le_natSqrt_iff_s21.mp (by omega : q * 11 + 8 ≤ natSqrt (q * r'))
              omega
            have hq_kap : q * 11 ≤ q * kappa_CDE r' := Nat.mul_le_mul_left q hk11
            omega
      · have h19_sq : 19 ^ 2 = 361 := by decide
        have hs19 : 19 ≤ natSqrt r' := le_natSqrt_iff_s21.mpr (by omega)
        have hlt_sqrt_lt : ∀ K : Nat, 11 ≤ K → q * r' < (q * K + 8) ^ 2 → natSqrt (q * r') < q * K + 8 := by
          intro K _ hlt
          apply Classical.byContradiction; intro hge
          have := le_natSqrt_iff_s21.mp (by omega : q * K + 8 ≤ natSqrt (q * r'))
          omega
        by_cases h28 : natSqrt r' - 9 ≤ 28
        · have hkap_eq : natSqrt r' - 8 ≤ kappa_CDE r' := by
            have hmin : natSqrt r' - 9 ≤ Nat.min (natSqrt r' - 9) 28 := Nat.le_min.mpr ⟨Nat.le_refl _, h28⟩
            have hmax : natSqrt r' - 9 ≤ K_CDE r' := by
              unfold K_CDE; simp only [hr_small, ↓reduceIte]
              exact Nat.le_trans hmin (Nat.le_max_right _ _)
            unfold kappa_CDE; omega
          let s := natSqrt r'
          have hr_up : r' < (s + 1) ^ 2 := (natSqrt_spec r').2
          have hqr_lt : q * r' < (q * (s - 8) + 8) ^ 2 := by
            have hmul_up : q * r' < q * (s + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hr_up (by omega)
            by_cases hq2 : q = 2
            · subst hq2
              have hs1 := sq_add_s21 s 1
              rw [Nat.mul_one, Nat.one_pow] at hs1
              have h21 : 2 * (s + 1) ^ 2 = 2 * s ^ 2 + 4 * s + 2 := by
                rw [hs1, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
              have hmul_lt : 2 * r' < 2 * s ^ 2 + 4 * s + 2 := by rw [← h21]; exact hmul_up
              have heq : 2 * (s - 8) + 8 = 2 * s - 8 := by dsimp [s]; omega
              rw [heq]
              have hs2 := sq_sub_s21 (2 * s) 8 (by dsimp [s]; omega)
              rw [Nat.mul_pow, show (2 : Nat) ^ 2 = 4 by decide, show (8 : Nat) ^ 2 = 64 by decide] at hs2
              have h32 : 2 * (2 * s * 8) = 32 * s := by omega
              rw [h32] at hs2
              have hs19' : 19 ≤ s := hs19
              have hss : 38 * s ≤ 2 * s ^ 2 := by
                rw [Nat.pow_two]; have := Nat.mul_le_mul_right s hs19'; omega
              dsimp [s] at hmul_lt hs2 hss
              have hs_bound : 2 * natSqrt r' ^ 2 + 4 * natSqrt r' + 2 ≤ (2 * natSqrt r' - 8) ^ 2 := by omega
              exact Nat.lt_of_lt_of_le hmul_lt hs_bound
            · by_cases hq3 : q = 3
              · subst hq3
                have hs1 := sq_add_s21 s 1
                rw [Nat.mul_one, Nat.one_pow] at hs1
                have h31 : 3 * (s + 1) ^ 2 = 3 * s ^ 2 + 6 * s + 3 := by
                  rw [hs1, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
                have hmul_lt : 3 * r' < 3 * s ^ 2 + 6 * s + 3 := by rw [← h31]; exact hmul_up
                have heq : 3 * (s - 8) + 8 = 3 * s - 16 := by dsimp [s]; omega
                rw [heq]
                have hs2 := sq_sub_s21 (3 * s) 16 (by dsimp [s]; omega)
                rw [Nat.mul_pow, show (3 : Nat) ^ 2 = 9 by decide, show (16 : Nat) ^ 2 = 256 by decide] at hs2
                have h96 : 2 * (3 * s * 16) = 96 * s := by omega
                rw [h96] at hs2
                have hs19' : 19 ≤ s := hs19
                have hss : 114 * s ≤ 6 * s ^ 2 := by
                  rw [Nat.pow_two]; have := Nat.mul_le_mul_right s hs19'; omega
                dsimp [s] at hmul_lt hs2 hss
                have hs_bound : 3 * natSqrt r' ^ 2 + 6 * natSqrt r' + 3 ≤ (3 * natSqrt r' - 16) ^ 2 := by omega
                exact Nat.lt_of_lt_of_le hmul_lt hs_bound
              · have hq4 : 4 ≤ q := by omega
                have h4s : (s + 1) ^ 2 ≤ 4 * (s - 8) ^ 2 := by
                  have h1 : s + 1 ≤ 2 * (s - 8) := by dsimp [s]; omega
                  have h2 : (s + 1) ^ 2 ≤ (2 * (s - 8)) ^ 2 := by
                    rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul h1 h1
                  rw [Nat.mul_pow, show (2 : Nat) ^ 2 = 4 by decide] at h2
                  exact h2
                have hq_sq : q * (s + 1) ^ 2 ≤ (q * (s - 8)) ^ 2 := by
                  have h1 : q * (s + 1) ^ 2 ≤ q * (4 * (s - 8) ^ 2) := Nat.mul_le_mul_left q h4s
                  have h2 : q * (4 * (s - 8) ^ 2) ≤ q * (q * (s - 8) ^ 2) :=
                    Nat.mul_le_mul_left q (Nat.mul_le_mul_right _ hq4)
                  have h3 : q * (q * (s - 8) ^ 2) = (q * (s - 8)) ^ 2 := by
                    rw [Nat.mul_pow, Nat.pow_two q, Nat.mul_assoc]
                  omega
                have h8 : (q * (s - 8)) ^ 2 < (q * (s - 8) + 8) ^ 2 := by
                  rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
                omega
          have hlt_s := hlt_sqrt_lt (s - 8) (by dsimp [s]; omega) hqr_lt
          have hq_kap : q * (s - 8) ≤ q * kappa_CDE r' := Nat.mul_le_mul_left q hkap_eq
          omega
        · have h29 : 29 ≤ kappa_CDE r' := by
            have hmin : 28 ≤ Nat.min (natSqrt r' - 9) 28 := Nat.le_min.mpr ⟨by omega, Nat.le_refl _⟩
            have hmax : 28 ≤ K_CDE r' := by
              unfold K_CDE; simp only [hr_small, ↓reduceIte]
              exact Nat.le_trans hmin (Nat.le_max_right _ _)
            unfold kappa_CDE; omega
          have h29sq : 2 * 29 ^ 2 = 1682 := by decide
          have hr_up : r' < 2 * 29 ^ 2 := by omega
          have hqr_lt : q * r' < (q * kappa_CDE r' + 8) ^ 2 := by
            have h1 : q * r' < q * (2 * 29 ^ 2) := Nat.mul_lt_mul_of_pos_left hr_up (by omega)
            have h2 : q * (2 * 29 ^ 2) ≤ q * (q * (kappa_CDE r') ^ 2) := by
              have h2q : 2 ≤ q := hq
              have h29_sq : 29 ^ 2 ≤ (kappa_CDE r') ^ 2 := by
                rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul h29 h29
              exact Nat.mul_le_mul_left q (Nat.mul_le_mul h2q h29_sq)
            have h3 : q * (q * (kappa_CDE r') ^ 2) = (q * kappa_CDE r') ^ 2 := by
              rw [Nat.mul_pow, Nat.pow_two q, Nat.mul_assoc]
            have h4 : (q * kappa_CDE r') ^ 2 < (q * kappa_CDE r' + 8) ^ 2 := by
              rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
            omega
          have hlt_s := hlt_sqrt_lt (kappa_CDE r') (kappa_CDE_ge_11_s21 r') hqr_lt
          omega
    · have hr_ge1636 : 1636 ≤ r' := by omega
      have h2k := kappa_CDE_two_sq_gt_s21 hr_ge1636
      have hqr_lt : q * r' < (q * kappa_CDE r' + 8) ^ 2 := by
        have h1 : q * r' < q * (2 * (kappa_CDE r') ^ 2) := Nat.mul_lt_mul_of_pos_left h2k (by omega)
        have h2 : q * (2 * (kappa_CDE r') ^ 2) ≤ q * (q * (kappa_CDE r') ^ 2) :=
          Nat.mul_le_mul_left q (Nat.mul_le_mul_right _ hq)
        have h3 : q * (q * (kappa_CDE r') ^ 2) = (q * kappa_CDE r') ^ 2 := by
          rw [Nat.mul_pow, Nat.pow_two q, Nat.mul_assoc]
        have h4 : (q * kappa_CDE r') ^ 2 < (q * kappa_CDE r' + 8) ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        omega
      have hlt_sqrt : natSqrt (q * r') < q * kappa_CDE r' + 8 := by
        apply Classical.byContradiction; intro hge
        have := le_natSqrt_iff_s21.mp (by omega : q * kappa_CDE r' + 8 ≤ natSqrt (q * r'))
        omega
      omega

private theorem cde_primitive_1636_s21 (k p r' x0 : Nat)
    (hr' : 1 ≤ r') (hr'p : r' < p) (_hlt2r : p < 2 * r')
    (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r')
    (hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0)
    (hnb : InSwapNeighborhood k p r' (parityWord p x0))
    (hr'_lt : r' < 1636) (hk11 : 11 ≤ k) (hk_le : k ≤ natSqrt r' - 9) : False := by
  have h3lt2 : 3 ^ r' < 2 ^ p := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr')
  have h3r_lt_2p : 3 * r' < 2 * p := by
    have h89 : 2 ^ (3 * r') < 2 ^ (2 * p) := by
      calc 2 ^ (3 * r') = 8 ^ r' := by rw [Nat.pow_mul]
        _ < 9 ^ r' := pow_lt_pow_left_s21 (by decide) hr'
        _ = (3 ^ r') ^ 2 := by rw [show (9 : Nat) = 3 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        _ < (2 ^ p) ^ 2 := pow_lt_pow_left_s21 h3lt2 (by decide)
        _ = 2 ^ (2 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
    apply Classical.byContradiction
    intro hge
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 * p ≤ 3 * r')
    omega
  have hk_sq : (k + 9) ^ 2 ≤ r' := le_natSqrt_iff_s21.mp (by omega)
  have hk_sq_ge : 11 * k ≤ k ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right k hk11
  have hp_ge : 2 * k + 3 ≤ p := by
    have hsq_exp := sq_add_s21 k 9
    have h18 : 2 * (k * 9) = 18 * k := by omega
    have h81 : 9 ^ 2 = 81 := by decide
    rw [h18, h81] at hsq_exp
    have hk_lin : 29 * k + 81 ≤ r' := by omega
    have : 4 * k + 6 ≤ 3 * r' := by omega
    omega
  let L := (p - 1) / (k + 1) - 1
  have hL1 : 1 ≤ L := by
    have : 2 * (k + 1) ≤ p - 1 := by omega
    have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr this
    dsimp [L]; omega
  have hLp : L ≤ p := by
    have := Nat.div_le_self (p - 1) (k + 1)
    dsimp [L]; omega
  have hcomp_lt : cycComplexity (parityWord p x0) L < p := by
    have hcomp := cycComplexity_inSwapNeighborhood_le k p r' L (parityWord p x0) hr' hr'p hnb hL1 hLp
    have hdiv : (k + 1) * ((p - 1) / (k + 1)) ≤ p - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self (p - 1) (k + 1)
    have hL1_eq : L + 1 = (p - 1) / (k + 1) := by dsimp [L]; omega
    rw [hL1_eq] at hcomp
    omega
  have h2N := (farey_denom_lower_of_milestone farey_milestone_1636 hr' hr'_lt h3lt2).2
  have hpowp : 2 ^ p = 2 * 2 ^ (p - 1) := by
    have : p = (p - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have hF : 2 ^ (p - 1) ≤ 512 * (2 ^ p - 3 ^ r') := by omega
  have hnot_L : ¬ (512 * r' * 3 ^ (deficitMinus (parityWord p x0)) < 2 ^ L) := by
    intro hgt
    have := theorem_CDE_param p r' x0 512 L (by omega) hr' hr'p hcyc hodd hprim hF hgt
    omega
  have hdef : deficitMinus (parityWord p x0) ≤ k + 1 := by
    have := deficitMinus_inSwapNeighborhood_le k p r' (parityWord p x0) hr' hr'p hnb
    omega
  have h2L_le : 2 ^ L ≤ 512 * r' * 3 ^ (k + 1) := by
    have h3m := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hdef
    have : 512 * r' * 3 ^ deficitMinus (parityWord p x0) ≤ 512 * r' * 3 ^ (k + 1) :=
      Nat.mul_le_mul_left _ h3m
    omega
  have hp_le_mul : p ≤ (k + 1) * (L + 2) := by
    have hdiv := nat_div_lt_mul_succ_s21 (p - 1) (k + 1) (Nat.succ_pos k)
    have hL2_eq : L + 2 = (p - 1) / (k + 1) + 1 := by dsimp [L]; omega
    rw [hL2_eq]
    omega
  have h2_base : 4 * (512 * r') < 3 ^ 16 := by
    have : 4 * 512 * 1636 < 3 ^ 16 := by decide
    omega
  have h2_L2 : 2 ^ (L + 2) < 3 ^ (k + 17) := by
    rw [Nat.pow_add, Nat.pow_two, Nat.mul_comm (2 ^ L) 4]
    calc 4 * 2 ^ L ≤ 4 * (512 * r' * 3 ^ (k + 1)) := Nat.mul_le_mul_left 4 h2L_le
      _ = (4 * (512 * r')) * 3 ^ (k + 1) := by ac_rfl
      _ < 3 ^ 16 * 3 ^ (k + 1) := Nat.mul_lt_mul_of_pos_right h2_base (Nat.pow_pos (by decide))
      _ = 3 ^ (k + 17) := by rw [← Nat.pow_add]; congr 1; omega
  have hexp_le : (k + 1) * (k + 17) ≤ r' := by
    have h1 : (k + 1) * (k + 17) = k ^ 2 + 18 * k + 17 := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h2 := sq_add_s21 k 9
    rw [show (9 : Nat) ^ 2 = 81 by decide, Nat.mul_comm k 9, ← Nat.mul_assoc] at h2
    omega
  have hpow_bad : 2 ^ p < 3 ^ r' := by
    calc 2 ^ p ≤ 2 ^ ((k + 1) * (L + 2)) := Nat.pow_le_pow_right (by decide) hp_le_mul
      _ = (2 ^ (L + 2)) ^ (k + 1) := by rw [Nat.mul_comm, Nat.pow_mul]
      _ < (3 ^ (k + 17)) ^ (k + 1) := pow_lt_pow_left_s21 h2_L2 (Nat.succ_pos k)
      _ = 3 ^ ((k + 17) * (k + 1)) := by rw [← Nat.pow_mul]
      _ ≤ 3 ^ r' := Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm]; exact hexp_le)
  omega

private theorem cde_primitive_47468_s21 (k p r' x0 : Nat)
    (hr' : 1 ≤ r') (hr'p : r' < p) (_hlt2r : p < 2 * r')
    (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r')
    (hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0)
    (hnb : InSwapNeighborhood k p r' (parityWord p x0))
    (hr'_lt : r' < 47468) (hk11 : 11 ≤ k) (hk_le : k ≤ natSqrt r' - 12) : False := by
  have h3lt2 : 3 ^ r' < 2 ^ p := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr')
  have h3r_lt_2p : 3 * r' < 2 * p := by
    have h89 : 2 ^ (3 * r') < 2 ^ (2 * p) := by
      calc 2 ^ (3 * r') = 8 ^ r' := by rw [Nat.pow_mul]
        _ < 9 ^ r' := pow_lt_pow_left_s21 (by decide) hr'
        _ = (3 ^ r') ^ 2 := by rw [show (9 : Nat) = 3 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        _ < (2 ^ p) ^ 2 := pow_lt_pow_left_s21 h3lt2 (by decide)
        _ = 2 ^ (2 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
    apply Classical.byContradiction
    intro hge
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 * p ≤ 3 * r')
    omega
  have hk_sq : (k + 12) ^ 2 ≤ r' := le_natSqrt_iff_s21.mp (by omega)
  have hk_sq_ge : 11 * k ≤ k ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right k hk11
  have hp_ge : 2 * k + 3 ≤ p := by
    have hsq_exp := sq_add_s21 k 12
    have h24 : 2 * (k * 12) = 24 * k := by omega
    have h144 : 12 ^ 2 = 144 := by decide
    rw [h24, h144] at hsq_exp
    have hk_lin : 35 * k + 144 ≤ r' := by omega
    have : 4 * k + 6 ≤ 3 * r' := by omega
    omega
  let L := (p - 1) / (k + 1) - 1
  have hL1 : 1 ≤ L := by
    have : 2 * (k + 1) ≤ p - 1 := by omega
    have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr this
    dsimp [L]; omega
  have hLp : L ≤ p := by
    have := Nat.div_le_self (p - 1) (k + 1)
    dsimp [L]; omega
  have hcomp_lt : cycComplexity (parityWord p x0) L < p := by
    have hcomp := cycComplexity_inSwapNeighborhood_le k p r' L (parityWord p x0) hr' hr'p hnb hL1 hLp
    have hdiv : (k + 1) * ((p - 1) / (k + 1)) ≤ p - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self (p - 1) (k + 1)
    have hL1_eq : L + 1 = (p - 1) / (k + 1) := by dsimp [L]; omega
    rw [hL1_eq] at hcomp
    omega
  have h2N := (farey_denom_lower_of_milestone farey_milestone_47468 hr' hr'_lt h3lt2).2
  have hpowp : 2 ^ p = 2 * 2 ^ (p - 1) := by
    have : p = (p - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have hF : 2 ^ (p - 1) ≤ 29682 * (2 ^ p - 3 ^ r') := by omega
  have hnot_L : ¬ (29682 * r' * 3 ^ (deficitMinus (parityWord p x0)) < 2 ^ L) := by
    intro hgt
    have := theorem_CDE_param p r' x0 29682 L (by omega) hr' hr'p hcyc hodd hprim hF hgt
    omega
  have hdef : deficitMinus (parityWord p x0) ≤ k + 1 := by
    have := deficitMinus_inSwapNeighborhood_le k p r' (parityWord p x0) hr' hr'p hnb
    omega
  have h2L_le : 2 ^ L ≤ 29682 * r' * 3 ^ (k + 1) := by
    have h3m := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hdef
    have : 29682 * r' * 3 ^ deficitMinus (parityWord p x0) ≤ 29682 * r' * 3 ^ (k + 1) :=
      Nat.mul_le_mul_left _ h3m
    omega
  have hp_le_mul : p ≤ (k + 1) * (L + 2) := by
    have hdiv := nat_div_lt_mul_succ_s21 (p - 1) (k + 1) (Nat.succ_pos k)
    have hL2_eq : L + 2 = (p - 1) / (k + 1) + 1 := by dsimp [L]; omega
    rw [hL2_eq]
    omega
  have h2_base : 4 * (29682 * r') < 3 ^ 22 := by
    have : 4 * 29682 * 47468 < 3 ^ 22 := by decide
    omega
  have h2_L2 : 2 ^ (L + 2) < 3 ^ (k + 23) := by
    rw [Nat.pow_add, Nat.pow_two, Nat.mul_comm (2 ^ L) 4]
    calc 4 * 2 ^ L ≤ 4 * (29682 * r' * 3 ^ (k + 1)) := Nat.mul_le_mul_left 4 h2L_le
      _ = (4 * (29682 * r')) * 3 ^ (k + 1) := by ac_rfl
      _ < 3 ^ 22 * 3 ^ (k + 1) := Nat.mul_lt_mul_of_pos_right h2_base (Nat.pow_pos (by decide))
      _ = 3 ^ (k + 23) := by rw [← Nat.pow_add]; congr 1; omega
  have hexp_le : (k + 1) * (k + 23) ≤ r' := by
    have h1 : (k + 1) * (k + 23) = k ^ 2 + 24 * k + 23 := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h2 := sq_add_s21 k 12
    rw [show (12 : Nat) ^ 2 = 144 by decide, Nat.mul_comm k 12, ← Nat.mul_assoc] at h2
    omega
  have hpow_bad : 2 ^ p < 3 ^ r' := by
    calc 2 ^ p ≤ 2 ^ ((k + 1) * (L + 2)) := Nat.pow_le_pow_right (by decide) hp_le_mul
      _ = (2 ^ (L + 2)) ^ (k + 1) := by rw [Nat.mul_comm, Nat.pow_mul]
      _ < (3 ^ (k + 23)) ^ (k + 1) := pow_lt_pow_left_s21 h2_L2 (Nat.succ_pos k)
      _ = 3 ^ ((k + 23) * (k + 1)) := by rw [← Nat.pow_mul]
      _ ≤ 3 ^ r' := Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm]; exact hexp_le)
  omega

private theorem cde_primitive_tier1_mono_s21 (k p r' x0 : Nat)
    (hr' : 1 ≤ r') (hr'p : r' < p) (_hlt2r : p < 2 * r')
    (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r')
    (hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0)
    (hnb : InSwapNeighborhood k p r' (parityWord p x0))
    (hr'_lt : r' < 623217985) (_hk11 : 11 ≤ k) (hr_ge : 47468 ≤ r')
    (hk_le : k ≤ K_CDE_T1_mono r') : False := by
  have hsq : (k + 14 + bitLen r') ^ 2 ≤ r' := by
    have h211 : 2 ^ 11 ≤ 47468 := by decide
    exact K_CDE_T1_mono_sq_le_s21 (by omega) hk_le
  have h3lt2 : 3 ^ r' < 2 ^ p := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr')
  have h3r_lt_2p : 3 * r' < 2 * p := by
    have h89 : 2 ^ (3 * r') < 2 ^ (2 * p) := by
      calc 2 ^ (3 * r') = 8 ^ r' := by rw [Nat.pow_mul]
        _ < 9 ^ r' := pow_lt_pow_left_s21 (by decide) hr'
        _ = (3 ^ r') ^ 2 := by rw [show (9 : Nat) = 3 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        _ < (2 ^ p) ^ 2 := pow_lt_pow_left_s21 h3lt2 (by decide)
        _ = 2 ^ (2 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
    apply Classical.byContradiction
    intro hge
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 * p ≤ 3 * r')
    omega
  have hk_sq_ge : 11 * k ≤ k ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right k _hk11
  have hp_ge : 2 * k + 3 ≤ p := by
    have hsq_exp := sq_add_s21 k (14 + bitLen r')
    have h2k_exp : 2 * (k * (14 + bitLen r')) = 28 * k + 2 * (bitLen r' * k) := by
      rw [Nat.mul_add, Nat.mul_comm k (bitLen r')]
      omega
    have hsq' : k ^ 2 + 28 * k + 2 * (bitLen r' * k) + (14 + bitLen r') ^ 2 ≤ r' := by
      rw [show k + 14 + bitLen r' = k + (14 + bitLen r') by omega, hsq_exp, h2k_exp] at hsq
      omega
    have h14_ge : 14 * (14 + bitLen r') ≤ (14 + bitLen r') ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    have : 4 * k + 6 ≤ 3 * r' := by omega
    omega
  let L := (p - 1) / (k + 1) - 1
  have hL1 : 1 ≤ L := by
    have : 2 * (k + 1) ≤ p - 1 := by omega
    have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr this
    dsimp [L]; omega
  have hLp : L ≤ p := by
    have := Nat.div_le_self (p - 1) (k + 1)
    dsimp [L]; omega
  have hcomp_lt : cycComplexity (parityWord p x0) L < p := by
    have hcomp := cycComplexity_inSwapNeighborhood_le k p r' L (parityWord p x0) hr' hr'p hnb hL1 hLp
    have hdiv : (k + 1) * ((p - 1) / (k + 1)) ≤ p - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self (p - 1) (k + 1)
    have hL1_eq : L + 1 = (p - 1) / (k + 1) := by dsimp [L]; omega
    rw [hL1_eq] at hcomp
    omega
  have hnot_L : ¬ (4723957906 * r' * 3 ^ (deficitMinus (parityWord p x0)) < 2 ^ L) := by
    intro hgt
    have := theorem_CDE_unconditional_below p r' x0 L (by omega) hr' hr'p hcyc hodd hprim
      (Or.inr hr'_lt) hgt
    omega
  have hdef : deficitMinus (parityWord p x0) ≤ k + 1 := by
    have := deficitMinus_inSwapNeighborhood_le k p r' (parityWord p x0) hr' hr'p hnb
    omega
  have h2L_le : 2 ^ L ≤ 4723957906 * r' * 3 ^ (k + 1) := by
    have h3m := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hdef
    have : 4723957906 * r' * 3 ^ deficitMinus (parityWord p x0) ≤ 4723957906 * r' * 3 ^ (k + 1) :=
      Nat.mul_le_mul_left _ h3m
    omega
  have hp_le_mul : p ≤ (k + 1) * (L + 2) := by
    have hdiv := nat_div_lt_mul_succ_s21 (p - 1) (k + 1) (Nat.succ_pos k)
    have hL2_eq : L + 2 = (p - 1) / (k + 1) + 1 := by dsimp [L]; omega
    rw [hL2_eq]
    omega
  have hbl := (bitLen_spec r').2 hr'
  let q := bitLen r' / 3
  have hrem_le : bitLen r' ≤ 3 * q + 2 := by
    have := Nat.div_add_mod (bitLen r') 3
    have := Nat.mod_lt (bitLen r') (by decide : 0 < 3)
    dsimp [q]; omega
  have hr_3 : r' < 4 * 3 ^ (2 * q) := by
    have h1 : r' < 2 ^ (3 * q + 2) := Nat.lt_of_lt_of_le hbl.2 (Nat.pow_le_pow_right (by decide) hrem_le)
    have h2 : 2 ^ (3 * q + 2) = 4 * (2 ^ 3) ^ q := by
      rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 by decide, Nat.mul_comm (2 ^ (3 * q)) 4, Nat.pow_mul]
    have h3 : (2 ^ 3) ^ q ≤ (3 ^ 2) ^ q := Nat.pow_le_pow_left (by decide) q
    have h4 : (3 ^ 2) ^ q = 3 ^ (2 * q) := by rw [← Nat.pow_mul]
    omega
  have h2_base : 4 * (4723957906 * r') < 3 ^ (23 + 2 * q) := by
    have h16 : 4 * (4 * 4723957906) < 3 ^ 23 := by decide
    calc 4 * (4723957906 * r')
        ≤ 4 * (4723957906 * (4 * 3 ^ (2 * q))) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (Nat.le_of_lt hr_3))
      _ = (4 * (4 * 4723957906)) * 3 ^ (2 * q) := by ac_rfl
      _ < 3 ^ 23 * 3 ^ (2 * q) := Nat.mul_lt_mul_of_pos_right h16 (Nat.pow_pos (by decide))
      _ = 3 ^ (23 + 2 * q) := by rw [← Nat.pow_add]
  have h2_L2 : 2 ^ (L + 2) < 3 ^ (k + 24 + 2 * q) := by
    rw [Nat.pow_add, Nat.pow_two, Nat.mul_comm (2 ^ L) 4]
    calc 4 * 2 ^ L ≤ 4 * (4723957906 * r' * 3 ^ (k + 1)) := Nat.mul_le_mul_left 4 h2L_le
      _ = (4 * (4723957906 * r')) * 3 ^ (k + 1) := by ac_rfl
      _ < 3 ^ (23 + 2 * q) * 3 ^ (k + 1) := Nat.mul_lt_mul_of_pos_right h2_base (Nat.pow_pos (by decide))
      _ = 3 ^ (k + 24 + 2 * q) := by rw [← Nat.pow_add]; congr 1; omega
  have hexp_le : (k + 1) * (k + 24 + 2 * q) ≤ r' := by
    have hq_le : 2 * q ≤ bitLen r' := by dsimp [q]; omega
    have h1 : (k + 1) * (k + 24 + 2 * q) ≤ (k + 1) * (k + 24 + bitLen r') :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (k + 1) * (k + 24 + bitLen r') = k ^ 2 + 25 * k + bitLen r' * k + 24 + bitLen r' := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_comm k (bitLen r')]; omega
    have h3 := sq_add_s21 k (14 + bitLen r')
    rw [show k + 14 + bitLen r' = k + (14 + bitLen r') by omega] at hsq
    have h2k_exp : 2 * (k * (14 + bitLen r')) = 28 * k + 2 * (bitLen r' * k) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm k (bitLen r'), ← Nat.mul_assoc]; omega
    have h4 : 24 + bitLen r' ≤ (14 + bitLen r') ^ 2 := by
      have : 14 * (14 + bitLen r') ≤ (14 + bitLen r') ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hpow_bad : 2 ^ p < 3 ^ r' := by
    calc 2 ^ p ≤ 2 ^ ((k + 1) * (L + 2)) := Nat.pow_le_pow_right (by decide) hp_le_mul
      _ = (2 ^ (L + 2)) ^ (k + 1) := by rw [Nat.mul_comm, Nat.pow_mul]
      _ < (3 ^ (k + 24 + 2 * q)) ^ (k + 1) := pow_lt_pow_left_s21 h2_L2 (Nat.succ_pos k)
      _ = 3 ^ ((k + 24 + 2 * q) * (k + 1)) := by rw [← Nat.pow_mul]
      _ ≤ 3 ^ r' := Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm]; exact hexp_le)
  omega

private theorem K_CDE_le_T1_mono_on_47468_s21 {r : Nat} (hr : 47468 ≤ r) (hr2 : r < 623217985) :
    K_CDE r ≤ K_CDE_T1_mono r := by
  have hm16 : 16 ≤ bitLen r := by
    have := (bitLen_spec r).2 (by omega)
    apply Classical.byContradiction
    intro hlt
    have hpow : 2 ^ bitLen r ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
    have h215 : 2 ^ 15 < 47468 := by decide
    omega
  have h186 : 186 ≤ K_CDE_T1_mono r := by
    unfold K_CDE_T1_mono
    have h211 : 2 ^ 11 ≤ 47468 := by decide
    simp only [show ¬ (r < 2 ^ 11) by omega, ↓reduceIte]
    have hsq1 : 217 ^ 2 ≤ r := by
      have h217 : 217 ^ 2 ≤ 47468 := by decide
      omega
    have hs217 := le_natSqrt_iff_s21.mpr hsq1
    by_cases hm25 : bitLen r ≤ 25
    · have : 186 ≤ K_CDE_T1_unif r := by
        unfold K_CDE_T1_unif
        by_cases h16 : bitLen r = 16
        · rw [h16]; omega
        · have hm17 : 17 ≤ bitLen r := by omega
          have hpow16 : 2 ^ 16 ≤ r := by
            have := (bitLen_spec r).2 (by omega)
            exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 16 ≤ bitLen r - 1)) this.1
          have h256 : 256 ^ 2 ≤ 2 ^ 16 := by decide
          have hs256 : 256 ≤ natSqrt r := le_natSqrt_iff_s21.mpr (by omega)
          omega
      exact Nat.le_trans this (Nat.le_max_left _ _)
    · have hm26 : 26 ≤ bitLen r := by omega
      have hpow25 : 2 ^ 25 ≤ r := by
        have := (bitLen_spec r).2 (by omega)
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 25 ≤ bitLen r - 1)) this.1
      have h5792 : 5792 ^ 2 ≤ 2 ^ 25 := by decide
      have hs5792 : 5792 ≤ natSqrt r := le_natSqrt_iff_s21.mpr (by omega)
      have hm30 : bitLen r ≤ 30 := by
        have := (bitLen_spec r).2 (by omega)
        apply Classical.byContradiction
        intro hgt
        have hpow30 : 2 ^ 30 ≤ r :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 30 ≤ bitLen r - 1)) this.1
        have h230 : 623217985 ≤ 2 ^ 30 := by decide
        omega
      have : 186 ≤ K_CDE_T1_unif r := by unfold K_CDE_T1_unif; omega
      exact Nat.le_trans this (Nat.le_max_left _ _)
  have ht2_le_t1 : K_CDE_T2_mono r ≤ K_CDE_T1_mono r := by
    unfold K_CDE_T2_mono K_CDE_T1_mono
    have h211 : 2 ^ 11 ≤ 47468 := by decide
    have h213 : 2 ^ 13 ≤ 47468 := by decide
    have hr11 : ¬ (r < 2 ^ 11) := by omega
    have hr13 : ¬ (r < 2 ^ 13) := by omega
    simp only [hr11, hr13, ↓reduceIte]
    have h1 : K_CDE_T2_raw r ≤ K_CDE_T1_unif r := by
      unfold K_CDE_T2_raw K_CDE_T1_unif; omega
    have h2 : K_CDE_T2_raw (2 ^ (bitLen r - 1) - 1) ≤ K_CDE_T1_unif (2 ^ (bitLen r - 1) - 1) := by
      unfold K_CDE_T2_raw K_CDE_T1_unif
      rw [bitLen_pred_pow2_s21 (bitLen r - 1) (by omega)]
      omega
    exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩
  unfold K_CDE
  simp only [show ¬ (r < 1636) by omega, show ¬ (r < 47468) by omega, hr2, ↓reduceIte]
  exact Nat.max_le.mpr ⟨h186, Nat.max_le.mpr ⟨Nat.min_le_left _ _, ht2_le_t1⟩⟩

/-- **Consistency Bridge (`theorem_CDE_implies_swap_exclusion_below`, Tier 1, `(d)`)**:
    Derives unconditional growing-neighborhood exclusion up to `K_CDE r` (`2 * r ≤ N ∨ r < 623,217,985`)
    directly from Theorem CDE (`theorem_CDE_unconditional_below` + `farey_milestone_1636/47468`),
    `cycComplexity_inSwapNeighborhood_le`, and `deficitMinus_inSwapNeighborhood_le` (relying on
    `theorem_T3_unconditional_below` only for `k ≤ 10`). -/
theorem theorem_CDE_implies_swap_exclusion_below
    (k N r x0 : Nat) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0))
    (hbelow : 2 * r ≤ N ∨ (r < 623217985 ∧ k ≤ K_CDE r)) : False := by
  rcases hbelow with h2r | ⟨hr_lt, hk_le⟩
  · exact cycle_ge_2r_exclusion N r x0 hr hrN h2r hcyc hodd hmin
  · obtain ⟨p, r', q, kp, hr', hr'p, hq, _hNq, hr_eq, hqkp, hcp, hoddp, hminp, hprim, hnbp⟩ :=
      neighborhood_cycle_minimal_period_reduction_scaled k N r x0 hr hrN hcyc hodd hmin hnb
    by_cases h2r' : 2 * r' ≤ p
    · exact cycle_ge_2r_exclusion p r' x0 hr' hr'p h2r' hcp hoddp hminp
    · have hlt2r : p < 2 * r' := by omega
      have hr'_lt : r' < 623217985 := by
        have hle : r' ≤ q * r' := Nat.le_mul_of_pos_left r' hq
        omega
      have hkp_le : kp ≤ K_CDE r' := by
        by_cases hq1 : q = 1
        · subst hq1; rw [Nat.one_mul] at hqkp hr_eq; rw [hr_eq] at hk_le; omega
        · have hq2 : 2 ≤ q := by omega
          have hsc := kappa_CDE_nonprimitive_scaling_s21 q r' hq2 hr'
          have hkap_r : K_CDE r + 1 = kappa_CDE (q * r') := by rw [hr_eq]; rfl
          have hpos : 0 < q * kappa_CDE r' := Nat.mul_pos hq (by have := kappa_CDE_ge_11_s21 r'; omega)
          have hqkp_lt : q * kp < q * kappa_CDE r' := by omega
          have hkp_lt : kp < kappa_CDE r' := by
            apply Classical.byContradiction
            intro hge
            have := Nat.mul_le_mul_left q (by omega : kappa_CDE r' ≤ kp)
            omega
          unfold kappa_CDE at hkp_lt
          omega
      by_cases hkp10 : kp ≤ 10
      · exact theorem_T3_unconditional_below kp p r' x0 hkp10 hr' hr'p hcp hoddp hminp hnbp (Or.inr hr'_lt)
      · have hkp11 : 11 ≤ kp := by omega
        by_cases h1636 : r' < 1636
        · unfold K_CDE at hkp_le
          simp only [h1636, ↓reduceIte, Nat.max_def] at hkp_le
          split at hkp_le
          · have hk_s : kp ≤ natSqrt r' - 9 :=
              Nat.le_trans hkp_le (Nat.min_le_left _ _)
            exact cde_primitive_1636_s21 kp p r' x0 hr' hr'p hlt2r hcp hoddp hprim hnbp h1636 hkp11 hk_s
          · omega
        · by_cases h47468 : r' < 47468
          · have h40_sq : 40 ^ 2 ≤ 1636 := by decide
            have hs40 : 40 ≤ natSqrt r' := le_natSqrt_iff_s21.mpr (by omega)
            have hmin28 : 28 ≤ Nat.min (natSqrt r' - 12) 186 :=
              Nat.le_min.mpr ⟨by omega, by decide⟩
            have hmax28 : Nat.max 28 (Nat.min (natSqrt r' - 12) 186) = Nat.min (natSqrt r' - 12) 186 :=
              Nat.max_eq_right hmin28
            unfold K_CDE at hkp_le
            simp only [h1636, h47468, ↓reduceIte, hmax28] at hkp_le
            have hk_s : kp ≤ natSqrt r' - 12 := Nat.le_trans hkp_le (Nat.min_le_left _ _)
            exact cde_primitive_47468_s21 kp p r' x0 hr' hr'p hlt2r hcp hoddp hprim hnbp h47468 hkp11 hk_s
          · have hk_t1 := Nat.le_trans hkp_le (K_CDE_le_T1_mono_on_47468_s21 (by omega) hr'_lt)
            exact cde_primitive_tier1_mono_s21 kp p r' x0 hr' hr'p hlt2r hcp hoddp hprim hnbp hr'_lt hkp11
              (by omega) hk_t1

private theorem cde_primitive_tier2_mono_s21
    (hlog : Log23IrrationalityMeasure 14 458)
    (k p r' x0 : Nat)
    (hr' : 1 ≤ r') (hr'p : r' < p) (hlt2r : p < 2 * r')
    (hcyc : iterT p x0 = x0) (hodd : oddCount p x0 = r')
    (hprim : ∀ i j, i < j → j < p → iterT i x0 ≠ iterT j x0)
    (hnb : InSwapNeighborhood k p r' (parityWord p x0))
    (_hr_ge : 623217985 ≤ r') (_hk11 : 11 ≤ k) (hk_le : k ≤ K_CDE_T2_mono r') : False := by
  have hm30 : 30 ≤ bitLen r' := by
    have := (bitLen_spec r').2 hr'
    apply Classical.byContradiction
    intro hlt
    have hpow : 2 ^ bitLen r' ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) (by omega)
    have h229 : 2 ^ 29 < 623217985 := by decide
    omega
  have hsq : (k + 5 + 5 * bitLen r') ^ 2 ≤ r' := by
    have h213 : 2 ^ 13 ≤ 623217985 := by decide
    exact K_CDE_T2_mono_sq_le_s21 (by omega) hk_le
  have h3lt2 : 3 ^ r' < 2 ^ p := hodd ▸ cycle_growth_bound hcyc (hodd ▸ hr')
  have h3r_lt_2p : 3 * r' < 2 * p := by
    have h89 : 2 ^ (3 * r') < 2 ^ (2 * p) := by
      calc 2 ^ (3 * r') = 8 ^ r' := by rw [Nat.pow_mul]
        _ < 9 ^ r' := pow_lt_pow_left_s21 (by decide) hr'
        _ = (3 ^ r') ^ 2 := by rw [show (9 : Nat) = 3 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        _ < (2 ^ p) ^ 2 := pow_lt_pow_left_s21 h3lt2 (by decide)
        _ = 2 ^ (2 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
    apply Classical.byContradiction
    intro hge
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 * p ≤ 3 * r')
    omega
  have hk_sq_ge : 11 * k ≤ k ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right k _hk11
  have hp_ge : 2 * k + 3 ≤ p := by
    have hsq_exp := sq_add_s21 k (5 + 5 * bitLen r')
    have h2k_exp : 2 * (k * (5 + 5 * bitLen r')) = 10 * k + 10 * (bitLen r' * k) := by
      rw [Nat.mul_add, Nat.mul_left_comm k 5 (bitLen r'), Nat.mul_comm k (bitLen r')]
      omega
    have hsq' : k ^ 2 + 10 * k + 10 * (bitLen r' * k) + (5 + 5 * bitLen r') ^ 2 ≤ r' := by
      rw [show k + 5 + 5 * bitLen r' = k + (5 + 5 * bitLen r') by omega, hsq_exp, h2k_exp] at hsq
      omega
    have h5_ge : 5 * (5 + 5 * bitLen r') ≤ (5 + 5 * bitLen r') ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    have : 4 * k + 6 ≤ 3 * r' := by omega
    omega
  let L := (p - 1) / (k + 1) - 1
  have hL1 : 1 ≤ L := by
    have : 2 * (k + 1) ≤ p - 1 := by omega
    have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr this
    dsimp [L]; omega
  have hLp : L ≤ p := by
    have := Nat.div_le_self (p - 1) (k + 1)
    dsimp [L]; omega
  have hcomp_lt : cycComplexity (parityWord p x0) L < p := by
    have hcomp := cycComplexity_inSwapNeighborhood_le k p r' L (parityWord p x0) hr' hr'p hnb hL1 hLp
    have hdiv : (k + 1) * ((p - 1) / (k + 1)) ≤ p - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self (p - 1) (k + 1)
    have hL1_eq : L + 1 = (p - 1) / (k + 1) := by dsimp [L]; omega
    rw [hL1_eq] at hcomp
    omega
  have hnot_L : ¬ (458 * r' * p ^ 14 * 3 ^ (deficitMinus (parityWord p x0)) < 2 ^ L) := by
    intro hgt
    have := theorem_CDE_exclusion hlog p r' x0 L (by omega) hr' hr'p hcyc hodd hprim hgt
    omega
  have hdef : deficitMinus (parityWord p x0) ≤ k + 1 := by
    have := deficitMinus_inSwapNeighborhood_le k p r' (parityWord p x0) hr' hr'p hnb
    omega
  have h2L_le : 2 ^ L ≤ 458 * r' * p ^ 14 * 3 ^ (k + 1) := by
    have h3m := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hdef
    have : 458 * r' * p ^ 14 * 3 ^ deficitMinus (parityWord p x0) ≤ 458 * r' * p ^ 14 * 3 ^ (k + 1) :=
      Nat.mul_le_mul_left _ h3m
    omega
  have hp_le_mul : p ≤ (k + 1) * (L + 2) := by
    have hdiv := nat_div_lt_mul_succ_s21 (p - 1) (k + 1) (Nat.succ_pos k)
    have hL2_eq : L + 2 = (p - 1) / (k + 1) + 1 := by dsimp [L]; omega
    rw [hL2_eq]
    omega
  obtain ⟨m, hm_eq⟩ : ∃ m, bitLen r' = m := ⟨bitLen r', rfl⟩
  rw [hm_eq] at hm30 hsq
  have hbl := (bitLen_spec r').2 hr'
  rw [hm_eq] at hbl
  have hr_lt_2m : r' < 2 ^ m := hbl.2
  have hp_lt_2m1 : p < 2 ^ (m + 1) := by
    have : 2 * r' < 2 * 2 ^ m := by omega
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
    omega
  have hp14 : p ^ 14 ≤ 2 ^ (14 * m + 14) := by
    have h1 : p ^ 14 ≤ (2 ^ (m + 1)) ^ 14 := Nat.pow_le_pow_left (Nat.le_of_lt hp_lt_2m1) 14
    rw [← Nat.pow_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm m 14] at h1
    exact h1
  have h4_base : 4 * (458 * r' * p ^ 14) ≤ 2 ^ (25 + 15 * m) := by
    have h458 : 4 * 458 ≤ 2 ^ 11 := by decide
    calc 4 * (458 * r' * p ^ 14)
        = (4 * 458) * r' * p ^ 14 := by ac_rfl
      _ ≤ 2 ^ 11 * 2 ^ m * 2 ^ (14 * m + 14) :=
          Nat.mul_le_mul (Nat.mul_le_mul h458 (Nat.le_of_lt hr_lt_2m)) hp14
      _ = 2 ^ (25 + 15 * m) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  let q := (25 + 15 * m + 18) / 19
  have h19q : 25 + 15 * m ≤ 19 * q := by
    have hdiv := Nat.div_add_mod (25 + 15 * m + 18) 19
    have hmod := Nat.mod_lt (25 + 15 * m + 18) (by decide : 0 < 19)
    dsimp [q]; omega
  have h19_12 : 2 ^ 19 < 3 ^ 12 := by decide
  have h2_q : 2 ^ (25 + 15 * m) < 3 ^ (12 * q) := by
    calc 2 ^ (25 + 15 * m) ≤ 2 ^ (19 * q) := Nat.pow_le_pow_right (by decide) h19q
      _ = (2 ^ 19) ^ q := by rw [Nat.pow_mul]
      _ < (3 ^ 12) ^ q := pow_lt_pow_left_s21 h19_12 (by dsimp [q]; omega)
      _ = 3 ^ (12 * q) := by rw [← Nat.pow_mul]
  have h12q_le : 12 * q ≤ 10 * m + 8 := by
    by_cases hm37 : 37 ≤ m
    · have hq_le : 19 * q ≤ 15 * m + 43 := by
        have := Nat.mul_div_le (25 + 15 * m + 18) 19
        dsimp [q]; omega
      omega
    · have : m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨ m = 35 ∨ m = 36 := by omega
      rcases this with h | h | h | h | h | h | h <;> (dsimp [q]; rw [h]; decide)
  have h2_L2 : 2 ^ (L + 2) < 3 ^ (k + 9 + 10 * m) := by
    rw [Nat.pow_add, Nat.pow_two, Nat.mul_comm (2 ^ L) 4]
    calc 4 * 2 ^ L ≤ 4 * (458 * r' * p ^ 14 * 3 ^ (k + 1)) := Nat.mul_le_mul_left 4 h2L_le
      _ = (4 * (458 * r' * p ^ 14)) * 3 ^ (k + 1) := by ac_rfl
      _ ≤ 2 ^ (25 + 15 * m) * 3 ^ (k + 1) := Nat.mul_le_mul_right _ h4_base
      _ < 3 ^ (12 * q) * 3 ^ (k + 1) := Nat.mul_lt_mul_of_pos_right h2_q (Nat.pow_pos (by decide))
      _ = 3 ^ (k + 1 + 12 * q) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 3 ^ (k + 9 + 10 * m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hexp_le : (k + 1) * (k + 9 + 10 * m) ≤ r' := by
    have h1 : (k + 1) * (k + 9 + 10 * m) = k ^ 2 + 10 * k + 10 * (m * k) + 9 + 10 * m := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul,
          Nat.mul_left_comm k 10 m, Nat.mul_comm k m]; omega
    have h2 := sq_add_s21 k (5 + 5 * m)
    rw [show k + 5 + 5 * m = k + (5 + 5 * m) by omega] at hsq
    have h2k_exp : 2 * (k * (5 + 5 * m)) = 10 * k + 10 * (m * k) := by
      rw [Nat.mul_add, Nat.mul_left_comm k 5 m, Nat.mul_comm k m]
      omega
    have h3 : 9 + 10 * m ≤ (5 + 5 * m) ^ 2 := by
      have : 5 * (5 + 5 * m) ≤ (5 + 5 * m) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hpow_bad : 2 ^ p < 3 ^ r' := by
    calc 2 ^ p ≤ 2 ^ ((k + 1) * (L + 2)) := Nat.pow_le_pow_right (by decide) hp_le_mul
      _ = (2 ^ (L + 2)) ^ (k + 1) := by rw [Nat.mul_comm, Nat.pow_mul]
      _ < (3 ^ (k + 9 + 10 * m)) ^ (k + 1) := pow_lt_pow_left_s21 h2_L2 (Nat.succ_pos k)
      _ = 3 ^ ((k + 9 + 10 * m) * (k + 1)) := by rw [← Nat.pow_mul]
      _ ≤ 3 ^ r' := Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm]; exact hexp_le)
  omega

/-- **Consistency Bridge (`theorem_CDE_implies_swap_exclusion`, Tier 2 under `Log23IrrationalityMeasure 14 458`, `(d)`)**:
    Derives global growing-neighborhood exclusion up to `K_CDE r` directly from Theorem CDE
    (relying on `theorem_T3_neighborhood_exclusion` only for `k ≤ 10`), confirming consistency with
    Stage 20 `Theorem T4` (`κ_CDE(r) / √r → 1`). -/
theorem theorem_CDE_implies_swap_exclusion
    (hlog : Log23IrrationalityMeasure 14 458)
    (k N r x0 : Nat) (hk : k ≤ K_CDE r) (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : iterT N x0 = x0) (hodd : oddCount N x0 = r)
    (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hnb : InSwapNeighborhood k N r (parityWord N x0)) : False := by
  by_cases hbelow : 2 * r ≤ N ∨ (r < 623217985 ∧ k ≤ K_CDE r)
  · exact theorem_CDE_implies_swap_exclusion_below k N r x0 hr hrN hcyc hodd hmin hnb hbelow
  · obtain ⟨p, r', q, kp, hr', hr'p, hq, _hNq, hr_eq, hqkp, hcp, hoddp, hminp, hprim, hnbp⟩ :=
      neighborhood_cycle_minimal_period_reduction_scaled k N r x0 hr hrN hcyc hodd hmin hnb
    by_cases h2r' : 2 * r' ≤ p
    · exact cycle_ge_2r_exclusion p r' x0 hr' hr'p h2r' hcp hoddp hminp
    · have hlt2r : p < 2 * r' := by omega
      have hkp_le : kp ≤ K_CDE r' := by
        by_cases hq1 : q = 1
        · subst hq1; rw [Nat.one_mul] at hqkp hr_eq; rw [hr_eq] at hk; omega
        · have hq2 : 2 ≤ q := by omega
          have hsc := kappa_CDE_nonprimitive_scaling_s21 q r' hq2 hr'
          have hkap_r : K_CDE r + 1 = kappa_CDE (q * r') := by rw [hr_eq]; rfl
          have hpos : 0 < q * kappa_CDE r' := Nat.mul_pos hq (by have := kappa_CDE_ge_11_s21 r'; omega)
          have hqkp_lt : q * kp < q * kappa_CDE r' := by omega
          have hkp_lt : kp < kappa_CDE r' := by
            apply Classical.byContradiction
            intro hge
            have := Nat.mul_le_mul_left q (by omega : kappa_CDE r' ≤ kp)
            omega
          unfold kappa_CDE at hkp_lt
          omega
      by_cases hkp10 : kp ≤ 10
      · exact theorem_T3_neighborhood_exclusion hlog kp p r' x0 hkp10 hr' hr'p hcp hoddp hminp hnbp
      · have hkp11 : 11 ≤ kp := by omega
        by_cases hr'_lt : r' < 623217985
        · exact theorem_CDE_implies_swap_exclusion_below kp p r' x0 hr' hr'p hcp hoddp hminp hnbp
            (Or.inr ⟨hr'_lt, hkp_le⟩)
        · have hr'_ge : 623217985 ≤ r' := by omega
          have hk_t2 : kp ≤ K_CDE_T2_mono r' := by
            unfold K_CDE at hkp_le
            simp only [show ¬ (r' < 1636) by omega, show ¬ (r' < 47468) by omega,
                show ¬ (r' < 623217985) by omega, ↓reduceIte, Nat.max_def] at hkp_le
            split at hkp_le
            · exact hkp_le
            · omega
          exact cde_primitive_tier2_mono_s21 hlog kp p r' x0 hr' hr'p hlt2r hcp hoddp hprim hnbp
            hr'_ge hkp11 hk_t2

end CollatzResearch

