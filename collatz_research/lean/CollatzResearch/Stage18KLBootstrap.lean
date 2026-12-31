import CollatzResearch.Stage16DivergenceReduction

/-!
# Stage 18 Phase 0: KL Base-Window Obstruction & `K = 6` CW Upgrade Past `0.60` (`Stage18KLBootstrap.lean`)

Pure-`Init` Lean `v4.14.0` formalization (zero external libraries, zero placeholders, zero custom assumptions)
of `ADMITTED_FOR_LEAN.lean_kl_bootstrap` (`theory/46RT_ADMISSION_VERDICT.md`), repairing **Note 0A-1** and
**Erratum 0B-1**:

1. **`S18-KL-Obj0A-Thm1.1`** (All-`K`, all-`β = p/q ∈ (0, 1)` KL potential sign obstruction):
   - Exact integer identity `4^{q-p} > 3^{q-p}` (`pow4_gt_pow3`) and AM-GM barrier (`amgm_strict_barrier`,
     `amgm_to_kl_sign_barrier`) forcing `3 * (prec - a2Lo) < a32Lo` across all rational `β = p/q ∈ (0, 1)`;
   - Signed Farkas dual sum theorem (`kl_signed_farkas_sum_lam_neg`): for ALL `K ≥ 1` and arbitrary signed
     `λ_r : Int`, `ν_j ≥ 0`, every valid Farkas dual satisfies `∑_{3 ∤ r} λ_r < 0` (hence no `λ_r ≥ 0`
     potential exists);
   - Exact `10^12`-precision verification of all `14` rational brackets up to `19/20 = 0.95`.
2. **`S18-KL-Obj0A-Thm1.2`** (Two-Horn Uniform-in-`Y` KL Scaling Obstruction, repairing **Note 0A-1**):
   - **Horn 1**: `U_1(a)` vs `U_Y(a')` separation (`1, 2 ∉ U_1(a)` for `a ≥ 3` forces zero `-π_s(⌊3Y/2⌋)`
     subtraction identically at `Y = 1`, verified on `U_1(5)` and `U_1(17)`, vs persistent bottom loss on
     `U_Y(a')`, verified with `U_101(103)` bottom witness `[103, 137]` where `b_bot > μ_{103}`);
   - **Horn 2**: Constant-shift collapse (`π_j(u) = M > 0` forces `∑ C_{bot,s} > 0`), exact integer-cleared
     primal Farkas certificates proving universal lower bounds on `max_r μ_r` and `C_bot` for `K = 1 (2/5)`,
     `K = 2 (3/5)`, `K = 3 (17/25)`, `K = 4 (18/25)` under the explicit **Note 0A-1** normalization prefactor
     `β * C_bot = ((3/2)^β - 1) * max_r μ_r + (1 - 2^{-β}) * max_j c_j` (consistent with
     `Stage17UpwardKL.lean:4278`), and the CW integral convergence bound (`25 * 2^{-1/25} ≤ 25 << 288.2065`
     at `x_0 = Y` for `0.64 → 0.68`, alongside `25 * (2^{17/25} - 1) < 16 << 288.2065`) proving `[Y, X]` KL
     telescoping cannot bootstrap strictly above `β_CW`.
3. **`S18-KL-Obj0B-Thm2.1`** (`K = 6, d_max = 5`, `486`-state CW Upgrade Past `0.60` to `16/25 = 0.64` and
   `5/8 = 0.625`, repairing **Erratum 0B-1**):
   - Reuses `Stage16DivergenceReduction.cw_certificate_sound` via `6`-level `liftTable` (`486, 162, 54, 18, 6, 2`
     entries) and `54` chunked `decide` lemmas (`9` states/chunk) to prove `certK6_16_25_valid`,
     `upward_macro_tree_B1_K6_16_25_lower_bound`, `eDiv_empty_of_sparse_A_Y_B1_K6_16_25`, and the compact
     `certK6_5_8` counterparts (`certK6_5_8_valid`, `upward_macro_tree_B1_K6_5_8_lower_bound`,
     `eDiv_empty_of_sparse_A_Y_B1_K6_5_8`).
   - **Erratum 0B-1**: Stage 17 (`K = 5`) `certK5` has `bThresh = 7282` (`Stage17UpwardKL.lean:254`, never `3641`),
     matching `certK6_16_25.bThresh = 7282` (while `certK6_5_8.bThresh = 1821` and `certK4.bThresh = 3641`).
-/

namespace CollatzResearch

/-! ## Shared Pure-`Init` Helpers -/

private theorem mod_pow3_of_le_s18 {a b x : Nat} (hab : a ≤ b) :
    (x % 3 ^ b) % 3 ^ a = x % 3 ^ a := by
  have hdvd : 3 ^ a ∣ 3 ^ b := by
    refine ⟨3 ^ (b - a), ?_⟩
    rw [← Nat.pow_add, Nat.add_sub_cancel' hab]
  exact Nat.mod_mod_of_dvd x hdvd

private theorem pow3_odd_s18 (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem pow3_dvd3_s18 {k : Nat} (hk : 1 ≤ k) : 3 ∣ 3 ^ k := by
  refine ⟨3 ^ (k - 1), ?_⟩
  conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]

private theorem list_all_getD_s18 {α : Type} (xs : List α) (p : α → Bool) (d : α)
    (h : xs.all p = true) : ∀ i : Nat, i < xs.length → p (xs.getD i d) = true := by
  intro i hi
  rw [List.all_eq_true] at h
  have hmem : xs.getD i d ∈ xs := by
    induction xs generalizing i with
    | nil => simp at hi
    | cons x ys ih =>
      cases i with
      | zero => simp [List.getD]
      | succ i' =>
        simp only [List.getD_cons_succ]
        exact List.mem_cons_of_mem x (ih (fun _ hmem => h _ (List.mem_cons_of_mem x hmem)) i'
          (by simp at hi; omega))
  exact h _ hmem

private theorem list_foldl_max_ge_init_s18 :
    ∀ (zs : List Nat) (a : Nat), a ≤ zs.foldl Nat.max a
  | [], a => Nat.le_refl a
  | z :: zs, a => Nat.le_trans (Nat.le_max_left a z) (list_foldl_max_ge_init_s18 zs (Nat.max a z))

private def hasLen_s18 {α : Type} : List α → Nat → Bool
  | [], 0 => true
  | _ :: xs, n + 1 => hasLen_s18 xs n
  | _, _ => false

private theorem hasLen_eq_s18 {α : Type} (xs : List α) (n : Nat) :
    hasLen_s18 xs n = true → xs.length = n := by
  induction xs generalizing n with
  | nil => cases n <;> simp [hasLen_s18]
  | cons _ xs ih =>
    cases n with
    | zero => simp [hasLen_s18]
    | succ n' => simp only [hasLen_s18, List.length_cons]; intro h; exact congrArg Nat.succ (ih n' h)

private theorem list_getD_append_s18 {α : Type} (xs ys : List α) (d : α) (i : Nat) :
    (xs ++ ys).getD i d = if i < xs.length then xs.getD i d else ys.getD (i - xs.length) d := by
  induction xs generalizing i with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases i with
    | zero => simp [List.getD]
    | succ i' =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
      rw [ih i']
      by_cases h : i' < xs.length
      · have h' : i' + 1 < xs.length + 1 := by omega
        simp [h, h']
      · have h' : ¬ (i' + 1 < xs.length + 1) := by omega
        simp [h, h']

private theorem flatten_chunks_getD_eq_s18 {α : Type} :
    ∀ (chunks : List (List α)) (k j : Nat) (d : α),
      (∀ ch ∈ chunks, ch.length = 9) →
      k < chunks.length → j < 9 →
      chunks.flatten.getD (9 * k + j) d = (chunks.getD k []).getD j d := by
  intro chunks
  induction chunks with
  | nil => intro k _ _ _ hk; simp at hk
  | cons ch rest ih =>
    intro k j d hlen hk hj
    have hch_len : ch.length = 9 := hlen ch (List.mem_cons_self _ _)
    simp only [List.flatten_cons]
    rw [list_getD_append_s18, hch_len]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, hj, ↓reduceIte]
      rfl
    | succ k' =>
      have hge : ¬ (9 * (k' + 1) + j < 9) := by omega
      simp only [hge, ↓reduceIte, List.getD_cons_succ]
      have hsub : 9 * (k' + 1) + j - 9 = 9 * k' + j := by omega
      rw [hsub]
      exact ih k' j d (fun c hc => hlen c (List.mem_cons_of_mem _ hc)) (by simp at hk; omega) hj

private theorem flatten_chunks_length_s18 {α : Type} :
    ∀ (chunks : List (List α)),
      (∀ ch ∈ chunks, ch.length = 9) →
      chunks.flatten.length = 9 * chunks.length := by
  intro chunks hlen
  induction chunks with
  | nil => simp
  | cons ch rest ih =>
    have hch := hlen ch (List.mem_cons_self _ _)
    have hrest := ih (fun c hc => hlen c (List.mem_cons_of_mem _ hc))
    simp only [List.flatten_cons, List.length_append, hch, hrest, List.length_cons]
    omega

/-- Residue classes modulo `M` coprime to `3` (`r < M`, `r % 3 ≠ 0`). -/
def coprime3List_s18 (M : Nat) : List Nat :=
  (List.range M).filter (fun r => r % 3 != 0)

private theorem mem_coprime3List_s18 (M r : Nat) :
    r ∈ coprime3List_s18 M ↔ r < M ∧ r % 3 ≠ 0 := by
  simp [coprime3List_s18, List.mem_filter, List.mem_range]

private theorem nodup_filter_s18 {α : Type} (p : α → Bool) (xs : List α) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at h
    simp only [List.filter_cons]
    by_cases hp : p x = true
    · simp only [hp, ↓reduceIte, List.Nodup, List.pairwise_cons]
      refine ⟨fun y hy heq => ?_, ih h.2⟩
      rw [List.mem_filter] at hy
      exact h.1 y hy.1 heq
    · have hpf : p x = false := Bool.eq_false_iff.mpr hp
      simp only [hpf]
      exact ih h.2

private theorem coprime3List_nodup_s18 (M : Nat) : (coprime3List_s18 M).Nodup :=
  nodup_filter_s18 _ _ (List.nodup_range M)

private theorem list_sum_int_append_s18 (xs ys : List Int) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih, Int.add_assoc]

private theorem list_sum_nat_append_s18 (xs ys : List Nat) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih, Nat.add_assoc]

private theorem list_sum_int_map_add_s18 {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_int_map_sub_s18 {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x - g x)).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_int_map_mul_left_s18 {α : Type} (c : Int) (xs : List α) (f : α → Int) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem list_sum_int_nonneg_s18 {α : Type} (xs : List α) (f : α → Int)
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hf x (List.mem_cons_self _ _)
    have h2 := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    omega

private theorem list_sum_int_pos_of_all_pos_s18 {α : Type} (xs : List α) (f : α → Int)
    (hpos : ∀ x ∈ xs, 0 < f x) (x0 : α) (hx0 : x0 ∈ xs) :
    0 < (xs.map f).sum := by
  induction xs with
  | nil => simp at hx0
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx_pos := hpos x (List.mem_cons_self _ _)
    have hrest_nn : 0 ≤ (xs.map f).sum :=
      list_sum_int_nonneg_s18 xs f (fun y hy => Int.le_of_lt (hpos y (List.mem_cons_of_mem _ hy)))
    omega

private theorem list_exists_neg_of_sum_neg_s18 {α : Type} (xs : List α) (f : α → Int)
    (hsum : (xs.map f).sum < 0) : ∃ x ∈ xs, f x < 0 := by
  induction xs with
  | nil => simp at hsum
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    by_cases hx : f x < 0
    · exact ⟨x, List.mem_cons_self _ _, hx⟩
    · obtain ⟨y, hy, hfy⟩ := ih (by omega)
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

private theorem list_sum_nat_map_add_s18 {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_nat_le_of_pointwise_s18 {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (List.mem_cons_self _ _)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem list_sum_nat_eq_int_s18 {α : Type} (xs : List α) (f : α → Nat) :
    ((xs.map f).sum : Int) = (xs.map (fun x => (f x : Int))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]

private theorem list_sum_nat_map_mul_left_s18 {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem list_split_mem_s18 {α : Type} :
    ∀ (y : α) (ys : List α), y ∈ ys → ∃ ys₁ ys₂ : List α, ys = ys₁ ++ y :: ys₂ := by
  intro y ys hy
  induction ys with
  | nil => simp at hy
  | cons z zs ih =>
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact ⟨[], zs, rfl⟩
    · obtain ⟨ys₁, ys₂, h⟩ := ih hmem
      exact ⟨z :: ys₁, ys₂, by rw [h]; rfl⟩

private theorem list_nodup_remove_mid_s18 {α : Type} {y : α} {ys₁ ys₂ : List α}
    (hnd : (ys₁ ++ y :: ys₂).Nodup) :
    (ys₁ ++ ys₂).Nodup ∧ y ∉ ys₁ ++ ys₂ := by
  induction ys₁ with
  | nil =>
    rw [List.nil_append] at hnd ⊢
    rw [List.Nodup, List.pairwise_cons] at hnd
    exact ⟨hnd.2, fun h => hnd.1 y h rfl⟩
  | cons z zs ih =>
    rw [List.cons_append, List.Nodup, List.pairwise_cons] at hnd
    obtain ⟨hnd_rec, hnot_rec⟩ := ih hnd.2
    rw [List.cons_append, List.Nodup, List.pairwise_cons]
    refine ⟨⟨fun w hw heq => ?_, hnd_rec⟩, ?_⟩
    · apply hnd.1 w _ heq
      rw [List.mem_append] at hw ⊢
      rcases hw with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem _ h2)
    · intro hmem
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact hnd.1 y (by simp) rfl
      · exact hnot_rec hmem'

private theorem list_sum_int_map_bij_s18 {f : Nat → Nat} :
    ∀ (xs ys : List Nat),
      xs.Nodup → ys.Nodup →
      (∀ x ∈ xs, f x ∈ ys) →
      (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂) →
      (∀ y ∈ ys, ∃ x ∈ xs, f x = y) →
      ∀ (g : Nat → Int), (xs.map (fun x => g (f x))).sum = (ys.map g).sum := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ _ _ _ hsurj g
    cases ys with
    | nil => simp
    | cons y _ =>
      obtain ⟨x, hx, _⟩ := hsurj y (List.mem_cons_self _ _)
      simp at hx
  | cons x xs ih =>
    intro ys hnd_x hnd_y hmap hinj hsurj g
    rw [List.Nodup, List.pairwise_cons] at hnd_x
    have hx_not_xs : x ∉ xs := fun h => hnd_x.1 x h rfl
    have hfx_mem : f x ∈ ys := hmap x (List.mem_cons_self _ _)
    obtain ⟨ys₁, ys₂, hys_eq⟩ := list_split_mem_s18 (f x) ys hfx_mem
    subst hys_eq
    obtain ⟨hnd_rem, hfx_not_rem⟩ := list_nodup_remove_mid_s18 hnd_y
    have hmap' : ∀ x' ∈ xs, f x' ∈ ys₁ ++ ys₂ := by
      intro x' hx'
      have hmem := hmap x' (List.mem_cons_of_mem _ hx')
      rw [List.mem_append, List.mem_cons] at hmem
      have hne : f x' ≠ f x := by
        intro heq
        have hxx := hinj x' (List.mem_cons_of_mem _ hx') x (List.mem_cons_self _ _) heq
        subst hxx
        exact hx_not_xs hx'
      rw [List.mem_append]
      rcases hmem with h1 | h2
      · exact Or.inl h1
      · rcases h2 with h2eq | h2rest
        · exact False.elim (hne h2eq)
        · exact Or.inr h2rest
    have hinj' : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂ :=
      fun x₁ h1 x₂ h2 => hinj x₁ (List.mem_cons_of_mem _ h1) x₂ (List.mem_cons_of_mem _ h2)
    have hsurj' : ∀ y ∈ ys₁ ++ ys₂, ∃ x' ∈ xs, f x' = y := by
      intro y hy
      have hy' : y ∈ ys₁ ++ f x :: ys₂ := by
        rw [List.mem_append] at hy ⊢
        rcases hy with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      obtain ⟨x', hx', hfx'⟩ := hsurj y hy'
      rcases List.mem_cons.mp hx' with rfl | hx'_xs
      · exfalso; rw [← hfx'] at hy; exact hfx_not_rem hy
      · exact ⟨x', hx'_xs, hfx'⟩
    have hih := ih (ys₁ ++ ys₂) hnd_x.2 hnd_rem hmap' hinj' hsurj' g
    simp only [List.map_cons, List.sum_cons, hih]
    simp only [List.map_append, list_sum_int_append_s18, List.map_cons, List.sum_cons]
    omega

private theorem list_filter_map_shift_mod3_s18 {M0 : Nat} (hdvd3 : 3 ∣ M0) (c : Nat) :
    ∀ xs : List Nat,
      (xs.map (c * M0 + ·)).filter (fun j => j % 3 != 0) =
        (xs.filter (fun j => j % 3 != 0)).map (c * M0 + ·) := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    have hmod : (c * M0 + x) % 3 = x % 3 := by
      rcases hdvd3 with ⟨t, ht⟩
      rw [ht, show c * (3 * t) = 3 * (c * t) by ac_rfl, Nat.add_comm, Nat.add_mul_mod_self_left]
    by_cases hx : (x % 3 != 0) = true
    · have hcx : ((c * M0 + x) % 3 != 0) = true := by simpa [hmod] using hx
      simp [hx, hcx, ih]
    · have hxf : (x % 3 != 0) = false := Bool.eq_false_iff.mpr hx
      have hcxf : ((c * M0 + x) % 3 != 0) = false := by simpa [hmod] using hxf
      simp [hxf, hcxf, ih]

private theorem sum_coprime3_mod_M0_s18 (K : Nat) (hK : 1 ≤ K) (g : Nat → Int) :
    ((coprime3List_s18 (3 ^ (K + 1))).map (fun j => g (j % 3 ^ K))).sum =
      3 * ((coprime3List_s18 (3 ^ K)).map g).sum := by
  let M0 := 3 ^ K
  have hM1 : 3 ^ (K + 1) = M0 + M0 + M0 := by
    change 3 ^ (K + 1) = 3 ^ K + 3 ^ K + 3 ^ K
    rw [Nat.pow_succ]; omega
  have hdvd3 : 3 ∣ M0 := pow3_dvd3_s18 hK
  have hrange : List.range (3 ^ (K + 1)) =
      List.range M0 ++ (List.range M0).map (1 * M0 + ·) ++ (List.range M0).map (2 * M0 + ·) := by
    rw [hM1, List.range_add, List.range_add]
    have hmap1 : (List.range M0).map (M0 + M0 + ·) = (List.range M0).map (2 * M0 + ·) := by
      congr 1; funext x; omega
    have hmap2 : (List.range M0).map (M0 + ·) = (List.range M0).map (1 * M0 + ·) := by
      congr 1; funext x; omega
    rw [hmap1, hmap2]
  have hfilt : coprime3List_s18 (3 ^ (K + 1)) =
      coprime3List_s18 M0 ++ (coprime3List_s18 M0).map (1 * M0 + ·) ++
        (coprime3List_s18 M0).map (2 * M0 + ·) := by
    unfold coprime3List_s18
    rw [hrange, List.filter_append, List.filter_append,
        list_filter_map_shift_mod3_s18 hdvd3 1, list_filter_map_shift_mod3_s18 hdvd3 2]
  have hsum_c : ∀ c : Nat,
      (((coprime3List_s18 M0).map (c * M0 + ·)).map (fun j => g (j % M0))).sum =
        ((coprime3List_s18 M0).map g).sum := by
    intro c
    rw [List.map_map]
    change ((coprime3List_s18 M0).map (fun x => g ((c * M0 + x) % M0))).sum =
      ((coprime3List_s18 M0).map g).sum
    congr 1; apply List.map_inj_left.mpr; intro r hr
    have hr_lt := (mem_coprime3List_s18 M0 r).mp hr |>.1
    have hmod : (c * M0 + r) % M0 = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    rw [hmod]
  have hsum_0 : ((coprime3List_s18 M0).map (fun j => g (j % M0))).sum =
      ((coprime3List_s18 M0).map g).sum := by
    congr 1; apply List.map_inj_left.mpr; intro r hr
    rw [Nat.mod_eq_of_lt ((mem_coprime3List_s18 M0 r).mp hr |>.1)]
  rw [hfilt, List.map_append, List.map_append, list_sum_int_append_s18, list_sum_int_append_s18,
      hsum_0, hsum_c 1, hsum_c 2]
  change ((coprime3List_s18 M0).map g).sum + ((coprime3List_s18 M0).map g).sum +
      ((coprime3List_s18 M0).map g).sum = 3 * ((coprime3List_s18 M0).map g).sum
  omega

private theorem sum_coprime3_mul2_s18 (k : Nat) (hk : 1 ≤ k) (g : Nat → Int) :
    ((coprime3List_s18 (3 ^ k)).map (fun x => g ((2 * x) % 3 ^ k))).sum =
      ((coprime3List_s18 (3 ^ k)).map g).sum := by
  let M := 3 ^ k
  have hM_odd : M % 2 = 1 := pow3_odd_s18 k
  have hM_dvd3 : 3 ∣ M := pow3_dvd3_s18 hk
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  apply list_sum_int_map_bij_s18 (coprime3List_s18 M) (coprime3List_s18 M)
    (coprime3List_nodup_s18 M) (coprime3List_nodup_s18 M)
  · intro x hx
    rw [mem_coprime3List_s18] at hx ⊢
    refine ⟨Nat.mod_lt _ hM_pos, ?_⟩
    rw [Nat.mod_mod_of_dvd _ hM_dvd3]; omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [mem_coprime3List_s18] at hx₁ hx₂
    have hdvd_diff : ∀ a b : Nat, a < M → b < M → a ≤ b → (2 * a) % M = (2 * b) % M → a = b := by
      intro a b ha hb hab hmod
      have hdiv_a := Nat.div_add_mod (2 * a) M
      have hdiv_b := Nat.div_add_mod (2 * b) M
      have hsub_le : 2 * a / M ≤ 2 * b / M := by
        apply Classical.byContradiction; intro hlt
        have h1 : 2 * b / M + 1 ≤ 2 * a / M := by omega
        have h2 := Nat.mul_le_mul_left M h1
        have hm1 := Nat.mod_lt (2 * b) hM_pos
        rw [Nat.mul_add, Nat.mul_one] at h2; omega
      let q := 2 * b / M - 2 * a / M
      let A := M * (2 * a / M)
      let B := M * (2 * b / M)
      have hA : A + (2 * a) % M = 2 * a := hdiv_a
      have hB : B + (2 * b) % M = 2 * b := hdiv_b
      have hAle : A ≤ B := Nat.mul_le_mul_left M hsub_le
      have hAB : B - A = M * q := by dsimp [A, B, q]; rw [Nat.mul_sub_left_distrib]
      have hq_eq : 2 * (b - a) = M * q := by omega
      have hq_even : q % 2 = 0 := by
        have h1 : (M * q) % 2 = 0 := by rw [← hq_eq]; omega
        have h2 := Nat.mul_mod M q 2
        rw [hM_odd] at h2; omega
      have hq_lt2 : q < 2 := by
        have h1 : q * M < 2 * M := by rw [Nat.mul_comm, ← hq_eq]; omega
        exact Nat.lt_of_mul_lt_mul_right h1
      have hq0 : q = 0 := by omega
      rw [hq0, Nat.mul_zero] at hq_eq; omega
    by_cases hle : x₁ ≤ x₂
    · exact hdvd_diff x₁ x₂ hx₁.1 hx₂.1 hle heq
    · exact (hdvd_diff x₂ x₁ hx₂.1 hx₁.1 (by omega) heq.symm).symm
  · intro y hy
    rw [mem_coprime3List_s18] at hy
    let x := if y % 2 = 0 then y / 2 else (y + M) / 2
    refine ⟨x, ?_, ?_⟩
    · rw [mem_coprime3List_s18]
      have hx_lt : x < M := by dsimp [x]; split <;> omega
      have h2x_modM : (2 * x) % M = y := by
        dsimp [x]
        by_cases hy2 : y % 2 = 0
        · simp only [hy2, ↓reduceIte]
          have : 2 * (y / 2) = y := by omega
          rw [this, Nat.mod_eq_of_lt hy.1]
        · simp only [hy2, ↓reduceIte]
          have h2x : 2 * ((y + M) / 2) = y + M := by omega
          rw [h2x, Nat.add_mod_right, Nat.mod_eq_of_lt hy.1]
      have hx3 : x % 3 ≠ 0 := by
        intro hx0
        have h1 : (2 * x) % 3 = 0 := by omega
        have h2 := Nat.mod_mod_of_dvd (2 * x) hM_dvd3
        rw [h2x_modM] at h2; omega
      exact ⟨hx_lt, hx3⟩
    · dsimp [x]
      by_cases hy2 : y % 2 = 0
      · simp only [hy2, ↓reduceIte]
        have : 2 * (y / 2) = y := by omega
        rw [this, Nat.mod_eq_of_lt hy.1]
      · simp only [hy2, ↓reduceIte]
        have h2x : 2 * ((y + M) / 2) = y + M := by omega
        rw [h2x, Nat.add_mod_right, Nat.mod_eq_of_lt hy.1]

private theorem sum_coprime3_oddPre_s18 (K : Nat) (hK : 1 ≤ K) (lam : Nat → Int)
    (hlam3 : ∀ r : Nat, r % 3 = 0 → lam r = 0) :
    ((coprime3List_s18 (3 ^ (K + 1))).map
      (fun j => if j % 3 = 2 then lam (((2 * j - 1) / 3) % 3 ^ K) else 0)).sum =
      ((coprime3List_s18 (3 ^ K)).map lam).sum := by
  let M0 := 3 ^ K
  let M1 := 3 ^ (K + 1)
  have hM0_odd : M0 % 2 = 1 := pow3_odd_s18 K
  have hM0_dvd3 : 3 ∣ M0 := pow3_dvd3_s18 hK
  have hM0_pos : 0 < M0 := Nat.pow_pos (by decide)
  let src := (List.range M1).filter (fun j => j % 3 == 2 && (((2 * j - 1) / 3) % 3 != 0))
  have hsrc_nd : src.Nodup := nodup_filter_s18 _ _ (List.nodup_range M1)
  have hmem_src : ∀ j : Nat, j ∈ src ↔ j < M1 ∧ j % 3 = 2 ∧ ((2 * j - 1) / 3) % 3 ≠ 0 := by
    intro j; simp [src, List.mem_filter, List.mem_range]
  have hsplit_filter : ∀ (xs : List Nat),
      (xs.map (fun j => if j % 3 = 2 then lam (((2 * j - 1) / 3) % M0) else 0)).sum =
      ((xs.filter (fun j => j % 3 == 2 && (((2 * j - 1) / 3) % 3 != 0))).map
        (fun j => lam (((2 * j - 1) / 3) % M0))).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hx2 : x % 3 = 2
      · have hx2b : (x % 3 == 2) = true := beq_iff_eq.mpr hx2
        by_cases hq3 : (((2 * x - 1) / 3) % 3 != 0) = true
        · simp [hx2, hx2b, hq3, ih]
        · have hqf : (((2 * x - 1) / 3) % 3 != 0) = false := Bool.eq_false_iff.mpr hq3
          have hq0 : ((2 * x - 1) / 3) % 3 = 0 := by simpa using hqf
          have hmod0 : (((2 * x - 1) / 3) % M0) % 3 = 0 := by
            rw [Nat.mod_mod_of_dvd _ hM0_dvd3]; exact hq0
          simp [hx2, hx2b, hqf, hlam3 _ hmod0, ih]
      · have hx2b : (x % 3 == 2) = false := beq_false_of_ne hx2
        simp [hx2, hx2b, ih]
  have hsrc_filter_eq :
      (coprime3List_s18 M1).filter (fun j => j % 3 == 2 && (((2 * j - 1) / 3) % 3 != 0)) = src := by
    unfold coprime3List_s18
    dsimp [src]
    rw [List.filter_filter]
    congr 1; funext j
    cases h : j % 3 == 2 <;> simp_all
  rw [hsplit_filter (coprime3List_s18 M1), hsrc_filter_eq]
  apply list_sum_int_map_bij_s18 src (coprime3List_s18 M0) hsrc_nd (coprime3List_nodup_s18 M0)
  · intro j hj
    rw [hmem_src] at hj
    rw [mem_coprime3List_s18]
    refine ⟨Nat.mod_lt _ hM0_pos, ?_⟩
    rw [Nat.mod_mod_of_dvd _ hM0_dvd3]
    exact hj.2.2
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [hmem_src] at hj₁ hj₂
    let q₁ := (2 * j₁ - 1) / 3
    let q₂ := (2 * j₂ - 1) / 3
    have hM1_eq : 3 ^ (K + 1) = 3 * M0 := by dsimp [M0]; rw [Nat.pow_succ, Nat.mul_comm]
    have hj₁_lt : j₁ < 3 * M0 := by rw [← hM1_eq]; exact hj₁.1
    have hj₂_lt : j₂ < 3 * M0 := by rw [← hM1_eq]; exact hj₂.1
    have hq₁_eq : 3 * q₁ = 2 * j₁ - 1 := by dsimp [q₁]; omega
    have hq₂_eq : 3 * q₂ = 2 * j₂ - 1 := by dsimp [q₂]; omega
    have hq₁_lt : q₁ < 2 * M0 := by omega
    have hq₂_lt : q₂ < 2 * M0 := by omega
    have hq₁_odd : q₁ % 2 = 1 := by omega
    have hq₂_odd : q₂ % 2 = 1 := by omega
    have hdiv₁ := (Nat.div_add_mod q₁ M0).symm
    have hdiv₂ := (Nat.div_add_mod q₂ M0).symm
    have hd₁_lt : q₁ / M0 < 2 := by
      apply Classical.byContradiction; intro hge
      have h1 : 2 ≤ q₁ / M0 := by omega
      have h2 := Nat.mul_le_mul_left M0 h1; omega
    have hd₂_lt : q₂ / M0 < 2 := by
      apply Classical.byContradiction; intro hge
      have h1 : 2 ≤ q₂ / M0 := by omega
      have h2 := Nat.mul_le_mul_left M0 h1; omega
    have heq' : q₁ % M0 = q₂ % M0 := heq
    have h01 : ∀ n : Nat, n < 2 → n = 0 ∨ n = 1 := by intro n hn; omega
    have hq_eq : q₁ = q₂ := by
      rcases h01 (q₁ / M0) hd₁_lt with h1 | h1 <;>
        rcases h01 (q₂ / M0) hd₂_lt with h2 | h2
      · rw [h1, Nat.mul_zero, Nat.zero_add] at hdiv₁
        rw [h2, Nat.mul_zero, Nat.zero_add] at hdiv₂; omega
      · exfalso
        rw [h1, Nat.mul_zero, Nat.zero_add] at hdiv₁
        rw [h2, Nat.mul_one] at hdiv₂
        have hq_diff : q₂ = M0 + q₁ := by
          change (2 * j₁ - 1) / 3 % M0 = (2 * j₂ - 1) / 3 % M0 at heq'
          rw [hdiv₂, ← heq', ← hdiv₁]
        have hmod2 : q₂ % 2 = (M0 + q₁) % 2 := congrArg (· % 2) hq_diff
        have hadd2 := Nat.add_mod M0 q₁ 2
        rw [hM0_odd, hq₁_odd] at hadd2; omega
      · exfalso
        rw [h1, Nat.mul_one] at hdiv₁
        rw [h2, Nat.mul_zero, Nat.zero_add] at hdiv₂
        have hq_diff : q₁ = M0 + q₂ := by
          change (2 * j₁ - 1) / 3 % M0 = (2 * j₂ - 1) / 3 % M0 at heq'
          rw [hdiv₁, heq', ← hdiv₂]
        have hmod2 : q₁ % 2 = (M0 + q₂) % 2 := congrArg (· % 2) hq_diff
        have hadd2 := Nat.add_mod M0 q₂ 2
        rw [hM0_odd, hq₂_odd] at hadd2; omega
      · rw [h1, Nat.mul_one] at hdiv₁
        rw [h2, Nat.mul_one] at hdiv₂; omega
    omega
  · intro r hr
    rw [mem_coprime3List_s18] at hr
    let j := if r % 2 = 1 then (3 * r + 1) / 2 else (3 * (r + M0) + 1) / 2
    refine ⟨j, ?_, ?_⟩
    · rw [hmem_src]; dsimp [j]
      by_cases hr2 : r % 2 = 1
      · simp only [hr2, ↓reduceIte]
        have hj_eq : 2 * ((3 * r + 1) / 2) = 3 * r + 1 := by omega
        have hq_eq : (2 * ((3 * r + 1) / 2) - 1) / 3 = r := by omega
        refine ⟨by omega, by omega, by rw [hq_eq]; exact hr.2⟩
      · simp only [hr2, ↓reduceIte]
        have hj_eq : 2 * ((3 * (r + M0) + 1) / 2) = 3 * (r + M0) + 1 := by omega
        have hq_eq : (2 * ((3 * (r + M0) + 1) / 2) - 1) / 3 = r + M0 := by omega
        have hrm_3 : (r + M0) % 3 ≠ 0 := by rcases hM0_dvd3 with ⟨t, ht⟩; rw [ht]; omega
        refine ⟨by omega, by omega, by rw [hq_eq]; exact hrm_3⟩
    · dsimp [j]
      by_cases hr2 : r % 2 = 1
      · simp only [hr2, ↓reduceIte]
        have hq_eq : (2 * ((3 * r + 1) / 2) - 1) / 3 = r := by omega
        rw [hq_eq, Nat.mod_eq_of_lt hr.1]
      · simp only [hr2, ↓reduceIte]
        have hq_eq : (2 * ((3 * (r + M0) + 1) / 2) - 1) / 3 = r + M0 := by omega
        rw [hq_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hr.1]

/-! ## Section 1: `S18-KL-Obj0A-Thm1.1` (All-`K`, All-`β ∈ (0, 1)` KL Potential Sign Obstruction) -/

/-- Exact integer-cleared rational power bracket: `lo / prec ≤ (num / den)^(p/q) ≤ hi / prec`. -/
def RatPowBracket_s18 (num den p q prec lo hi : Nat) : Prop :=
  lo ^ q * den ^ p ≤ prec ^ q * num ^ p ∧ prec ^ q * num ^ p ≤ hi ^ q * den ^ p

/-- **`S18-KL-Obj0A-Thm1.1` (Exact exponential gap)**: `4^t > 3^t` for all `t ≥ 1`. -/
theorem pow4_gt_pow3 {t : Nat} (ht : 1 ≤ t) : 3 ^ t < 4 ^ t := by
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ 3 (k' + 1), Nat.pow_succ 4 (k' + 1)]
      have h1 : 3 ^ (k' + 1) * 3 ≤ 4 ^ (k' + 1) * 3 := Nat.mul_le_mul_right 3 (Nat.le_of_lt ih')
      have h2 : 0 < 4 ^ (k' + 1) := Nat.pow_pos (by decide)
      omega

/-- **`S18-KL-Obj0A-Thm1.1` (AM-GM strict barrier)**: `prec^2 < u * v → 2 * prec < u + v`. -/
theorem amgm_strict_barrier {prec u v : Nat} (huv : prec * prec < u * v) :
    2 * prec < u + v := by
  apply Classical.byContradiction
  intro hle
  have hsum : u + v ≤ 2 * prec := by omega
  have hsq : (u + v) ^ 2 ≤ (2 * prec) ^ 2 := Nat.pow_le_pow_left hsum 2
  have hid : 4 * (u * v) ≤ (u + v) ^ 2 := by
    by_cases huv_le : u ≤ v
    · let d := v - u
      have hv : v = u + d := by omega
      rw [hv, Nat.pow_two]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d u]
      omega
    · let d := u - v
      have hu : u = v + d := by omega
      rw [hu, Nat.pow_two]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d v]
      omega
  have h4p : (2 * prec) ^ 2 = 4 * (prec * prec) := by
    rw [Nat.pow_two]; ac_rfl
  omega

/-- **`S18-KL-Obj0A-Thm1.1` (Exact algebraic identity `2(3·2^{-β} + (3/2)^β - 3) = 3(2^t + (2/3)^t - 2)`)**:
    Given `2 * prec < u + v`, `u ≤ 2 * a2Lo`, and `3 * v ≤ 2 * a32Lo`, we get `3 * prec < 3 * a2Lo + a32Lo`. -/
theorem amgm_to_kl_sign_barrier {prec u v a2Lo a32Lo : Nat}
    (hsum : 2 * prec < u + v) (hu : u ≤ 2 * a2Lo) (hv : 3 * v ≤ 2 * a32Lo) :
    3 * prec < 3 * a2Lo + a32Lo := by
  omega

/-- **`S18-KL-Obj0A-Thm1.1` (KL sign-barrier corollary)**: `3 * (prec - a2Lo) < a32Lo`. -/
theorem kl_coeff_lam_lt_zero {prec a2Lo a32Lo : Nat}
    (ha2 : a2Lo ≤ prec) (hkl : 3 * prec < 3 * a2Lo + a32Lo) :
    3 * (prec - a2Lo) < a32Lo := by
  omega

/-- **`S18-KL-Obj0A-Thm1.1` (All-`K`, All-`β` Signed Farkas Dual Sum Obstruction)**:
    For EVERY `K ≥ 1`, EVERY rational approximation `(a2n, a32n)` with denominator `D_pow` satisfying
    `a2n < D_pow` and `3 * (D_pow - a2n) < a32n`, and EVERY signed potential `lam : Nat → Int`
    (`lam r = 0` for `3 ∣ r`) and `nu : Nat → Nat`, testing the Farkas dual against `y_j ≡ 1` forces:
    1. `((coprime3List_s18 (3 ^ K)).map lam).sum < 0`;
    2. `∃ r ∈ coprime3List_s18 (3 ^ K), lam r < 0` (no non-negative potential `λ_r ≥ 0` exists). -/
theorem kl_signed_farkas_sum_lam_neg (K D_pow a2n a32n : Nat)
    (hK : 1 ≤ K) (ha2_lt : a2n < D_pow) (ha32 : 3 * (D_pow - a2n) < a32n)
    (lam : Nat → Int) (hlam3 : ∀ r : Nat, r % 3 = 0 → lam r = 0) (nu : Nat → Nat)
    (hdual : ∀ j ∈ coprime3List_s18 (3 ^ (K + 1)),
      (0 : Int) < (lam (j % 3 ^ K) - (nu j : Int)) * (D_pow : Int)
        - (a2n : Int) * lam ((2 * j) % 3 ^ K)
        + (a2n : Int) * (nu ((2 * j) % 3 ^ (K + 1)) : Int)
        - (if j % 3 = 2 then (a32n : Int) * lam (((2 * j - 1) / 3) % 3 ^ K) else 0)) :
    ((coprime3List_s18 (3 ^ K)).map lam).sum < 0 ∧
    ∃ r ∈ coprime3List_s18 (3 ^ K), lam r < 0 := by
  let M0 := 3 ^ K
  let M1 := 3 ^ (K + 1)
  let cSigned : Nat → Int := fun j =>
    (lam (j % M0) - (nu j : Int)) * (D_pow : Int)
    - (a2n : Int) * lam ((2 * j) % M0)
    + (a2n : Int) * (nu ((2 * j) % M1) : Int)
    - (if j % 3 = 2 then (a32n : Int) * lam (((2 * j - 1) / 3) % M0) else 0)
  let sumLam : Int := ((coprime3List_s18 M0).map lam).sum
  let sumNu : Int := ((coprime3List_s18 M1).map (fun j => (nu j : Int))).sum
  have hsum_lam1 : ((coprime3List_s18 M1).map (fun j => lam (j % M0))).sum = 3 * sumLam :=
    sum_coprime3_mod_M0_s18 K hK lam
  have hsum_lam2 : ((coprime3List_s18 M1).map (fun j => lam ((2 * j) % M0))).sum = 3 * sumLam := by
    have h2 : ∀ j : Nat, (2 * j) % M0 = (2 * (j % M0)) % M0 := by
      intro j
      rw [Nat.mul_mod 2 j M0, Nat.mul_mod 2 (j % M0) M0, Nat.mod_mod]
    have heq : (coprime3List_s18 M1).map (fun j => lam ((2 * j) % M0)) =
        (coprime3List_s18 M1).map (fun j => lam ((2 * (j % M0)) % M0)) := by
      apply List.map_inj_left.mpr; intro j _; rw [h2 j]
    rw [heq, sum_coprime3_mod_M0_s18 K hK (fun r => lam ((2 * r) % M0)),
        sum_coprime3_mul2_s18 K hK lam]
  have hsum_lam3 : ((coprime3List_s18 M1).map
      (fun j => if j % 3 = 2 then lam (((2 * j - 1) / 3) % M0) else 0)).sum = sumLam :=
    sum_coprime3_oddPre_s18 K hK lam hlam3
  have hsum_nu2 : ((coprime3List_s18 M1).map (fun j => (nu ((2 * j) % M1) : Int))).sum = sumNu :=
    sum_coprime3_mul2_s18 (K + 1) (by omega) (fun j => (nu j : Int))
  have hsum_eq : ((coprime3List_s18 M1).map cSigned).sum =
      ((a2n : Int) - (D_pow : Int)) * sumNu +
      (3 * ((D_pow : Int) - (a2n : Int)) - (a32n : Int)) * sumLam := by
    have hdecomp : (coprime3List_s18 M1).map cSigned =
        (coprime3List_s18 M1).map (fun j =>
          ((D_pow : Int) * lam (j % M0)
           - (a2n : Int) * lam ((2 * j) % M0)
           - (if j % 3 = 2 then (a32n : Int) * lam (((2 * j - 1) / 3) % M0) else 0))
          + ((a2n : Int) * (nu ((2 * j) % M1) : Int) - (D_pow : Int) * (nu j : Int))) := by
      apply List.map_inj_left.mpr; intro j _
      dsimp [cSigned]
      rw [Int.sub_mul, Int.mul_comm (lam (j % M0)) (D_pow : Int),
          Int.mul_comm ((nu j : Int)) (D_pow : Int)]
      omega
    rw [hdecomp, list_sum_int_map_add_s18, list_sum_int_map_sub_s18, list_sum_int_map_sub_s18,
        list_sum_int_map_sub_s18, list_sum_int_map_mul_left_s18, list_sum_int_map_mul_left_s18,
        list_sum_int_map_mul_left_s18, list_sum_int_map_mul_left_s18]
    have h3_mul : ((coprime3List_s18 M1).map (fun j =>
        if j % 3 = 2 then (a32n : Int) * lam (((2 * j - 1) / 3) % M0) else 0)).sum =
        (a32n : Int) * ((coprime3List_s18 M1).map (fun j =>
          if j % 3 = 2 then lam (((2 * j - 1) / 3) % M0) else 0)).sum := by
      rw [← list_sum_int_map_mul_left_s18]
      congr 1; apply List.map_inj_left.mpr; intro j _; split <;> simp
    rw [h3_mul, hsum_lam1, hsum_lam2, hsum_lam3, hsum_nu2]
    have hA : (D_pow : Int) * (3 * sumLam) - (a2n : Int) * (3 * sumLam) - (a32n : Int) * sumLam =
        (3 * ((D_pow : Int) - (a2n : Int)) - (a32n : Int)) * sumLam := by
      have h1 : (D_pow : Int) * (3 * sumLam) = (3 * (D_pow : Int)) * sumLam := by
        rw [← Int.mul_assoc, Int.mul_comm (D_pow : Int) 3]
      have h2 : (a2n : Int) * (3 * sumLam) = (3 * (a2n : Int)) * sumLam := by
        rw [← Int.mul_assoc, Int.mul_comm (a2n : Int) 3]
      rw [h1, h2, ← Int.sub_mul, ← Int.mul_sub, ← Int.sub_mul]
    have hB : (a2n : Int) * sumNu - (D_pow : Int) * sumNu = ((a2n : Int) - (D_pow : Int)) * sumNu :=
      (Int.sub_mul (a2n : Int) (D_pow : Int) sumNu).symm
    change ((D_pow : Int) * (3 * sumLam) - (a2n : Int) * (3 * sumLam) - (a32n : Int) * sumLam) +
        ((a2n : Int) * sumNu - (D_pow : Int) * sumNu) =
        ((a2n : Int) - (D_pow : Int)) * sumNu +
        (3 * ((D_pow : Int) - (a2n : Int)) - (a32n : Int)) * sumLam
    rw [hA, hB]; omega
  have h1_mem : 1 ∈ coprime3List_s18 M1 := by
    rw [mem_coprime3List_s18]
    have h1_lt : 1 < 3 ^ (K + 1) := by
      have : 3 ^ 2 ≤ 3 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h9 : 3 ^ 2 = 9 := by decide
      omega
    exact ⟨h1_lt, by decide⟩
  have hsum_pos : 0 < ((coprime3List_s18 M1).map cSigned).sum :=
    list_sum_int_pos_of_all_pos_s18 (coprime3List_s18 M1) cSigned hdual 1 h1_mem
  have hsumNu_nn : 0 ≤ sumNu :=
    list_sum_int_nonneg_s18 (coprime3List_s18 M1) (fun j => (nu j : Int)) (fun _ _ => by dsimp; omega)
  have hp1 : ((a2n : Int) - (D_pow : Int)) * sumNu ≤ 0 :=
    Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hsumNu_nn
  have hc2_neg : 3 * ((D_pow : Int) - (a2n : Int)) - (a32n : Int) < 0 := by omega
  have hp2_pos : 0 < (3 * ((D_pow : Int) - (a2n : Int)) - (a32n : Int)) * sumLam := by
    rw [hsum_eq] at hsum_pos; omega
  have hsumLam_neg : sumLam < 0 := by
    apply Classical.byContradiction
    intro hnot
    have hnn : 0 ≤ sumLam := by omega
    have hle := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : 3 * ((D_pow : Int) - (a2n : Int)) - (a32n : Int) ≤ 0) hnn
    omega
  exact ⟨hsumLam_neg, list_exists_neg_of_sum_neg_s18 (coprime3List_s18 M0) lam hsumLam_neg⟩

/-- **`S18-KL-Obj0A-Thm1.1` (Bracketed non-negative potential impossibility for ALL `K ≥ 1`)**. -/
theorem kl_nonneg_lambda_impossible_all_k (K prec a2Lo a2Hi a32Lo : Nat)
    (hK : 1 ≤ K) (ha2_le : a2Lo ≤ prec) (ha2_hi : a2Hi < prec)
    (ha32 : 3 * (prec - a2Lo) < a32Lo)
    (lam nu : Nat → Nat) (hlam3 : ∀ r : Nat, r % 3 = 0 → lam r = 0) :
    ¬ (∀ j ∈ coprime3List_s18 (3 ^ (K + 1)),
      (0 : Int) < ((lam (j % 3 ^ K) : Int) - (nu j : Int)) * (prec : Int)
        - (a2Lo : Int) * (lam ((2 * j) % 3 ^ K) : Int)
        + (a2Hi : Int) * (nu ((2 * j) % 3 ^ (K + 1)) : Int)
        - (if j % 3 = 2 then (a32Lo : Int) * (lam (((2 * j - 1) / 3) % 3 ^ K) : Int) else 0)) := by
  intro hdual
  let M0 := 3 ^ K
  let M1 := 3 ^ (K + 1)
  let cNonneg : Nat → Int := fun j =>
    ((lam (j % M0) : Int) - (nu j : Int)) * (prec : Int)
    - (a2Lo : Int) * (lam ((2 * j) % M0) : Int)
    + (a2Hi : Int) * (nu ((2 * j) % M1) : Int)
    - (if j % 3 = 2 then (a32Lo : Int) * (lam (((2 * j - 1) / 3) % M0) : Int) else 0)
  let sumLam : Int := ((coprime3List_s18 M0).map (fun r => (lam r : Int))).sum
  let sumNu : Int := ((coprime3List_s18 M1).map (fun j => (nu j : Int))).sum
  have hsum_lam1 : ((coprime3List_s18 M1).map (fun j => (lam (j % M0) : Int))).sum = 3 * sumLam :=
    sum_coprime3_mod_M0_s18 K hK (fun r => (lam r : Int))
  have hsum_lam2 : ((coprime3List_s18 M1).map (fun j => (lam ((2 * j) % M0) : Int))).sum = 3 * sumLam := by
    have h2 : ∀ j : Nat, (2 * j) % M0 = (2 * (j % M0)) % M0 := by
      intro j
      rw [Nat.mul_mod 2 j M0, Nat.mul_mod 2 (j % M0) M0, Nat.mod_mod]
    have heq : (coprime3List_s18 M1).map (fun j => (lam ((2 * j) % M0) : Int)) =
        (coprime3List_s18 M1).map (fun j => (lam ((2 * (j % M0)) % M0) : Int)) := by
      apply List.map_inj_left.mpr; intro j _; rw [h2 j]
    rw [heq, sum_coprime3_mod_M0_s18 K hK (fun r => (lam ((2 * r) % M0) : Int)),
        sum_coprime3_mul2_s18 K hK (fun r => (lam r : Int))]
  have hsum_lam3 : ((coprime3List_s18 M1).map
      (fun j => if j % 3 = 2 then (lam (((2 * j - 1) / 3) % M0) : Int) else 0)).sum = sumLam :=
    sum_coprime3_oddPre_s18 K hK (fun r => (lam r : Int)) (fun r hr => by simp [hlam3 r hr])
  have hsum_nu2 : ((coprime3List_s18 M1).map (fun j => (nu ((2 * j) % M1) : Int))).sum = sumNu :=
    sum_coprime3_mul2_s18 (K + 1) (by omega) (fun j => (nu j : Int))
  have hsum_eq : ((coprime3List_s18 M1).map cNonneg).sum =
      ((a2Hi : Int) - (prec : Int)) * sumNu +
      (3 * ((prec : Int) - (a2Lo : Int)) - (a32Lo : Int)) * sumLam := by
    have hdecomp : (coprime3List_s18 M1).map cNonneg =
        (coprime3List_s18 M1).map (fun j =>
          ((prec : Int) * (lam (j % M0) : Int)
           - (a2Lo : Int) * (lam ((2 * j) % M0) : Int)
           - (if j % 3 = 2 then (a32Lo : Int) * (lam (((2 * j - 1) / 3) % M0) : Int) else 0))
          + ((a2Hi : Int) * (nu ((2 * j) % M1) : Int) - (prec : Int) * (nu j : Int))) := by
      apply List.map_inj_left.mpr; intro j _
      dsimp [cNonneg]
      rw [Int.sub_mul, Int.mul_comm (lam (j % M0) : Int) (prec : Int),
          Int.mul_comm (nu j : Int) (prec : Int)]
      omega
    rw [hdecomp, list_sum_int_map_add_s18, list_sum_int_map_sub_s18, list_sum_int_map_sub_s18,
        list_sum_int_map_sub_s18, list_sum_int_map_mul_left_s18, list_sum_int_map_mul_left_s18,
        list_sum_int_map_mul_left_s18, list_sum_int_map_mul_left_s18]
    have h3_mul : ((coprime3List_s18 M1).map (fun j =>
        if j % 3 = 2 then (a32Lo : Int) * (lam (((2 * j - 1) / 3) % M0) : Int) else 0)).sum =
        (a32Lo : Int) * ((coprime3List_s18 M1).map (fun j =>
          if j % 3 = 2 then (lam (((2 * j - 1) / 3) % M0) : Int) else 0)).sum := by
      rw [← list_sum_int_map_mul_left_s18]
      congr 1; apply List.map_inj_left.mpr; intro j _; split <;> simp
    rw [h3_mul, hsum_lam1, hsum_lam2, hsum_lam3, hsum_nu2]
    have hA : (prec : Int) * (3 * sumLam) - (a2Lo : Int) * (3 * sumLam) - (a32Lo : Int) * sumLam =
        (3 * ((prec : Int) - (a2Lo : Int)) - (a32Lo : Int)) * sumLam := by
      have h1 : (prec : Int) * (3 * sumLam) = (3 * (prec : Int)) * sumLam := by
        rw [← Int.mul_assoc, Int.mul_comm (prec : Int) 3]
      have h2 : (a2Lo : Int) * (3 * sumLam) = (3 * (a2Lo : Int)) * sumLam := by
        rw [← Int.mul_assoc, Int.mul_comm (a2Lo : Int) 3]
      rw [h1, h2, ← Int.sub_mul, ← Int.mul_sub, ← Int.sub_mul]
    have hB : (a2Hi : Int) * sumNu - (prec : Int) * sumNu = ((a2Hi : Int) - (prec : Int)) * sumNu :=
      (Int.sub_mul (a2Hi : Int) (prec : Int) sumNu).symm
    change ((prec : Int) * (3 * sumLam) - (a2Lo : Int) * (3 * sumLam) - (a32Lo : Int) * sumLam) +
        ((a2Hi : Int) * sumNu - (prec : Int) * sumNu) =
        ((a2Hi : Int) - (prec : Int)) * sumNu +
        (3 * ((prec : Int) - (a2Lo : Int)) - (a32Lo : Int)) * sumLam
    rw [hA, hB]; omega
  have hsumLam_nn : 0 ≤ sumLam := list_sum_int_nonneg_s18 _ _ (fun _ _ => by omega)
  have hsumNu_nn : 0 ≤ sumNu := list_sum_int_nonneg_s18 _ _ (fun _ _ => Int.ofNat_zero_le _)
  have hp1 : ((a2Hi : Int) - (prec : Int)) * sumNu ≤ 0 :=
    Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hsumNu_nn
  have hp2 : (3 * ((prec : Int) - (a2Lo : Int)) - (a32Lo : Int)) * sumLam ≤ 0 :=
    Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hsumLam_nn
  have hle0 : ((coprime3List_s18 M1).map cNonneg).sum ≤ 0 := by rw [hsum_eq]; omega
  have h1_mem : 1 ∈ coprime3List_s18 M1 := by
    rw [mem_coprime3List_s18]
    have h1_lt : 1 < 3 ^ (K + 1) := by
      have : 3 ^ 2 ≤ 3 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h9 : 3 ^ 2 = 9 := by decide
      omega
    exact ⟨h1_lt, by decide⟩
  have hpos := list_sum_int_pos_of_all_pos_s18 (coprime3List_s18 M1) cNonneg hdual 1 h1_mem
  omega

private def klBrackets14 : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [
    (1, 10, 1866065983073, 1866065983074, 694253162661, 694253162662, 933032991536, 933032991537, 1041379743992, 1041379743993),
    (2, 5, 1515716566510, 1515716566511, 784052681683, 784052681684, 757858283255, 757858283256, 1176079022524, 1176079022525),
    (3, 7, 1485994289136, 1485994289137, 793188526322, 793188526323, 742997144568, 742997144569, 1189782789484, 1189782789485),
    (1, 2, 1414213562373, 1414213562374, 816496580927, 816496580928, 707106781186, 707106781187, 1224744871391, 1224744871392),
    (29, 50, 1337927554786, 1337927554787, 843415680861, 843415680862, 668963777393, 668963777394, 1265123521292, 1265123521293),
    (3, 5, 1319507910772, 1319507910773, 850283000417, 850283000418, 659753955386, 659753955387, 1275424500625, 1275424500626),
    (5, 8, 1296839554651, 1296839554652, 858945834419, 858945834420, 648419777325, 648419777326, 1288418751629, 1288418751630),
    (16, 25, 1283425897562, 1283425897563, 864185841551, 864185841552, 641712948781, 641712948782, 1296278762327, 1296278762328),
    (17, 25, 1248330548901, 1248330548902, 878316005814, 878316005815, 624165274450, 624165274451, 1317474008722, 1317474008723),
    (18, 25, 1214194884395, 1214194884396, 892677210129, 892677210130, 607097442197, 607097442198, 1339015815194, 1339015815195),
    (73, 100, 1205807827690, 1205807827691, 896304052566, 896304052567, 602903913845, 602903913846, 1344456078849, 1344456078850),
    (21, 25, 1117287138072, 1117287138073, 937185150231, 937185150232, 558643569036, 558643569037, 1405777725347, 1405777725348),
    (9, 10, 1071773462536, 1071773462537, 960264500792, 960264500793, 535886731268, 535886731269, 1440396751188, 1440396751189),
    (19, 20, 1035264923841, 1035264923842, 979930865312, 979930865313, 517632461920, 517632461921, 1469896297968, 1469896297969)
  ]

private theorem klBrackets14_ok :
    (klBrackets14.all fun (p, q, uLo, uHi, vLo, vHi, a2Lo, a2Hi, a32Lo, a32Hi) =>
      decide (1 ≤ p) && decide (p < q) &&
      decide (uLo ^ q * 1 ^ (q - p) ≤ 1000000000000 ^ q * 2 ^ (q - p)) &&
      decide (1000000000000 ^ q * 2 ^ (q - p) ≤ uHi ^ q * 1 ^ (q - p)) &&
      decide (vLo ^ q * 3 ^ (q - p) ≤ 1000000000000 ^ q * 2 ^ (q - p)) &&
      decide (1000000000000 ^ q * 2 ^ (q - p) ≤ vHi ^ q * 3 ^ (q - p)) &&
      decide (a2Lo ^ q * 2 ^ p ≤ 1000000000000 ^ q * 1 ^ p) &&
      decide (1000000000000 ^ q * 1 ^ p ≤ a2Hi ^ q * 2 ^ p) &&
      decide (a32Lo ^ q * 2 ^ p ≤ 1000000000000 ^ q * 3 ^ p) &&
      decide (1000000000000 ^ q * 3 ^ p ≤ a32Hi ^ q * 2 ^ p) &&
      decide ((1000000000000 + 2) * (1000000000000 + 2) < uLo * vLo) &&
      decide (uLo ≤ 2 * a2Lo + 1) &&
      decide (3 * vLo ≤ 2 * a32Lo + 2) &&
      decide (a2Lo ≤ 1000000000000) &&
      decide (a2Hi < 1000000000000)) = true := by decide

/-- **`S18-KL-Obj0A-Thm1.1` (All `14` rational brackets up to `19/20 = 0.95` at `prec = 10^12`)**:
    Verifies all `4` `RatPowBracket_s18` bounds (`2^{(q-p)/q}`, `(2/3)^{(q-p)/q}`, `2^{-p/q}`, `(3/2)^{p/q}`),
    `4^{q-p} > 3^{q-p}`, the AM-GM barrier `prec^2 < uLo * vLo → 2 * prec < uLo + vLo → 3 * (prec - a2Lo) < a32Lo`,
    all-`K` signed dual `∑_{3 ∤ r} λ_r < 0`, and non-negative potential impossibility. -/
theorem klBrackets14_sound_and_sign_obstruction :
    ∀ row ∈ klBrackets14,
      let (p, q, uLo, uHi, vLo, vHi, a2Lo, a2Hi, a32Lo, a32Hi) := row
      3 ^ (q - p) < 4 ^ (q - p) ∧
      RatPowBracket_s18 2 1 (q - p) q 1000000000000 uLo uHi ∧
      RatPowBracket_s18 2 3 (q - p) q 1000000000000 vLo vHi ∧
      RatPowBracket_s18 1 2 p q 1000000000000 a2Lo a2Hi ∧
      RatPowBracket_s18 3 2 p q 1000000000000 a32Lo a32Hi ∧
      2 * 1000000000000 < uLo + vLo ∧
      3 * (1000000000000 - a2Lo) < a32Lo ∧
      (∀ (K D_pow a2n a32n : Nat) (lam : Nat → Int) (nu : Nat → Nat),
        1 ≤ K → 1 ≤ D_pow →
        a2Lo * D_pow ≤ 1000000000000 * a2n → 1000000000000 * a2n ≤ a2Hi * D_pow →
        a32Lo * D_pow ≤ 1000000000000 * a32n →
        (∀ r : Nat, r % 3 = 0 → lam r = 0) →
        (∀ j ∈ coprime3List_s18 (3 ^ (K + 1)),
          (0 : Int) < (lam (j % 3 ^ K) - (nu j : Int)) * (D_pow : Int)
            - (a2n : Int) * lam ((2 * j) % 3 ^ K)
            + (a2n : Int) * (nu ((2 * j) % 3 ^ (K + 1)) : Int)
            - (if j % 3 = 2 then (a32n : Int) * lam (((2 * j - 1) / 3) % 3 ^ K) else 0)) →
        ((coprime3List_s18 (3 ^ K)).map lam).sum < 0 ∧
        ∃ r ∈ coprime3List_s18 (3 ^ K), lam r < 0) ∧
      (∀ (K : Nat) (lam nu : Nat → Nat), 1 ≤ K → (∀ r : Nat, r % 3 = 0 → lam r = 0) →
        ¬ (∀ j ∈ coprime3List_s18 (3 ^ (K + 1)),
          (0 : Int) < ((lam (j % 3 ^ K) : Int) - (nu j : Int)) * (1000000000000 : Int)
            - (a2Lo : Int) * (lam ((2 * j) % 3 ^ K) : Int)
            + (a2Hi : Int) * (nu ((2 * j) % 3 ^ (K + 1)) : Int)
            - (if j % 3 = 2 then (a32Lo : Int) * (lam (((2 * j - 1) / 3) % 3 ^ K) : Int) else 0))) := by
  intro row hrow
  have h := klBrackets14_ok
  rw [List.all_eq_true] at h
  have hr := h row hrow
  rcases row with ⟨p, q, uLo, uHi, vLo, vHi, a2Lo, a2Hi, a32Lo, a32Hi⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_hp1, hpq⟩, hu1⟩, hu2⟩, hv1⟩, hv2⟩, ha2_1⟩, ha2_2⟩,
    ha32_1⟩, ha32_2⟩, huv⟩, hu_le⟩, hv_le⟩, ha2_le⟩, ha2_hi⟩
  have hpow := pow4_gt_pow3 (by omega : 1 ≤ q - p)
  have hamgm_strict := amgm_strict_barrier huv
  have hamgm : 2 * 1000000000000 < uLo + vLo := by omega
  have hkl : 3 * 1000000000000 < 3 * a2Lo + a32Lo := by omega
  have h32 := kl_coeff_lam_lt_zero ha2_le hkl
  refine ⟨hpow, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ⟨ha2_1, ha2_2⟩, ⟨ha32_1, ha32_2⟩, hamgm, h32, ?_, ?_⟩
  · intro K D_pow a2n a32n lam nu hK hD ha2l ha2h ha32l hlam3 hdual
    have ha2n_lt : a2n < D_pow := by
      have h1 : 1000000000000 * a2n ≤ a2Hi * D_pow := ha2h
      have h2 : a2Hi * D_pow < 1000000000000 * D_pow := Nat.mul_lt_mul_of_pos_right ha2_hi hD
      exact Nat.lt_of_mul_lt_mul_left (by omega : 1000000000000 * a2n < 1000000000000 * D_pow)
    have ha32n_gt : 3 * (D_pow - a2n) < a32n := by
      have hA : 3 * (1000000000000 - a2Lo) * D_pow < a32Lo * D_pow :=
        Nat.mul_lt_mul_of_pos_right h32 hD
      have hB : 3 * (1000000000000 * D_pow - a2Lo * D_pow) = 3 * (1000000000000 - a2Lo) * D_pow := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib,
          Nat.mul_assoc, Nat.mul_assoc]
      have hC : 1000000000000 * (3 * (D_pow - a2n)) ≤ 3 * (1000000000000 * D_pow - a2Lo * D_pow) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        have hle : 1000000000000 * a2n ≤ 1000000000000 * D_pow := by omega
        omega
      omega
    exact kl_signed_farkas_sum_lam_neg K D_pow a2n a32n hK ha2n_lt ha32n_gt lam hlam3 nu hdual
  · intro K lam nu hK hlam3
    exact kl_nonneg_lambda_impossible_all_k K 1000000000000 a2Lo a2Hi a32Lo hK ha2_le ha2_hi h32 lam nu hlam3

/-! ## Section 2: `S18-KL-Obj0A-Thm1.2` (Two-Horn Uniform-in-`Y` KL Scaling Obstruction; Repairs **Note 0A-1**) -/

/-! ### Horn 1: `U_1(a)` vs `U_Y(a')` Bottom-Subtraction Separation -/

/-- Exact `Y = 1` Krasikov–Lagarias backward-orbit set `U_1(a) = {m ≥ 1 | ∃ k, T^k(m) = a}`. -/
def InU1 (a m : Nat) : Prop :=
  1 ≤ m ∧ ∃ k : Nat, iterT k m = a

/-- Upward Collatz tree `U_Y(a')` (`NeverBelowY Y m` and `∃ k, T^k(m) = a'`). -/
def InUY_s18 (Y a' m : Nat) : Prop :=
  NeverBelowY Y m ∧ ∃ k : Nat, iterT k m = a'

/-- Finite-horizon `[Y, X]`-guarded backward-orbit membership (`m` reaches `a'` staying `≥ Y`). -/
def InUYRel (Y a' m : Nat) : Prop :=
  ∃ k : Nat, iterT k m = a' ∧ ∀ j : Nat, j ≤ k → Y ≤ iterT j m

/-- Counting function on `[1..X]` satisfying `P : Nat → Prop`. -/
noncomputable def countUpTo_s18 (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => countUpTo_s18 P n + @ite _ (P (n + 1)) (Classical.propDecidable _) 1 0

/-- Exact lifted residue-class counting function `π_j(X)` on `U_Y(a')` modulo `3^{K+1}`. -/
noncomputable def piClassUY (Y a' K j X : Nat) : Nat :=
  countUpTo_s18 (fun m => InUY_s18 Y a' m ∧ m % 3 ^ (K + 1) = j) X

private theorem countUpTo_mono_s18 (P : Nat → Prop) {a b : Nat} (hab : a ≤ b) :
    countUpTo_s18 P a ≤ countUpTo_s18 P b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases hle : a ≤ b
    · have := ih hle
      simp only [countUpTo_s18]
      omega
    · have heq : a = b + 1 := by omega
      subst heq; exact Nat.le_refl _

private theorem countUpTo_ge_one_of_mem_s18 {P : Nat → Prop} {X m : Nat}
    (hm1 : 1 ≤ m) (hmX : m ≤ X) (hP : P m) : 1 ≤ countUpTo_s18 P X := by
  have hm_eq : countUpTo_s18 P m ≥ 1 := by
    cases m with
    | zero => omega
    | succ m' =>
      simp only [countUpTo_s18]
      have hite : @ite Nat (P (m' + 1)) (Classical.propDecidable _) 1 0 = 1 := by
        simp only [ite_eq_left_iff]; intro hn; exact absurd hP hn
      rw [hite]
      omega
  exact Nat.le_trans hm_eq (countUpTo_mono_s18 P hmX)

private theorem iterT_one_two_le_two (k : Nat) :
    iterT k 1 ≤ 2 ∧ iterT k 2 ≤ 2 := by
  induction k with
  | zero => simp [iterT]
  | succ k ih =>
    constructor
    · rw [iterT, T_one]; exact ih.2
    · rw [iterT, T_two]; exact ih.1

/-- **`S18-KL-Obj0A-Thm1.2` (Horn 1 — `1, 2 ∉ U_1(a)` for all `a ≥ 3`)**. -/
theorem u1_excludes_one_and_two {a : Nat} (ha : 3 ≤ a) :
    ¬ InU1 a 1 ∧ ¬ InU1 a 2 ∧ ¬ InUY_s18 1 a 1 ∧ ¬ InUY_s18 1 a 2 ∧
    ¬ InUYRel 1 a 1 ∧ ¬ InUYRel 1 a 2 := by
  have h1 : ∀ k : Nat, iterT k 1 ≠ a := fun k heq => by
    have hle := (iterT_one_two_le_two k).1; omega
  have h2 : ∀ k : Nat, iterT k 2 ≠ a := fun k heq => by
    have hle := (iterT_one_two_le_two k).2; omega
  exact ⟨fun ⟨_, k, hk⟩ => h1 k hk, fun ⟨_, k, hk⟩ => h2 k hk,
         fun ⟨_, k, hk⟩ => h1 k hk, fun ⟨_, k, hk⟩ => h2 k hk,
         fun ⟨k, hk, _⟩ => h1 k hk, fun ⟨k, hk, _⟩ => h2 k hk⟩

/-- **`S18-KL-Obj0A-Thm1.2` (Horn 1 — Identically ZERO `-π_s(⌊3Y/2⌋)` subtraction at `Y = 1`)**:
    For every `a ≥ 3`, `K ≥ 1`, and `s`, `π_s(⌊3·1/2⌋) = π_s(1) = 0`. -/
theorem u1_zero_bottom_loss {a K s : Nat} (ha : 3 ≤ a) :
    piClassUY 1 a K s ((3 * 1) / 2) = 0 := by
  have h1 := (u1_excludes_one_and_two ha).2.2.1
  have hnot : ¬ (InUY_s18 1 a 1 ∧ 1 % 3 ^ (K + 1) = s) := fun h => h1 h.1
  change countUpTo_s18 (fun m => InUY_s18 1 a m ∧ m % 3 ^ (K + 1) = s) 1 = 0
  simp only [countUpTo_s18, Nat.zero_add]
  simp only [ite_eq_right_iff]
  intro h; exact absurd h hnot

private def farkasK2_mu_s18 : List Nat :=
  [216366200, 329468583, 157881632, 141746455, 92515784, 240822555]

private def klBetaW_s18 (K : Nat) (mu : List Nat) (j : Nat) : Nat :=
  if j % 3 = 2 then
    let pj := ((2 * j - 1) / 3) % 3 ^ K
    if pj % 3 = 0 then 0 else mu.getD (unitIdx pj) 0
  else 0

/-- **`S18-KL-Obj0A-Thm1.2` (Horn 1 — Concrete `U_1(5)` and `U_1(17)` Zero-Loss Seed Gain)**:
    At `Y = 1`, both `U_1(5)` and `U_1(17)` have zero bottom loss (`π_s(1) = 0` for all `K, s`),
    while the `K = 2, β = 3/5` dual assigns strictly positive seed weight `μ_{5 mod 9} = 141746455 > 0`
    and `μ_{17 mod 9} = 240822555 > 0` (yielding positive seed gain on `[a, 1000]`). -/
theorem u1_5_u1_17_zero_bottom_and_seed_gain :
    (∀ K s : Nat, piClassUY 1 5 K s 1 = 0 ∧ piClassUY 1 17 K s 1 = 0) ∧
    0 < farkasK2_mu_s18.getD (unitIdx (5 % 9)) 0 ∧
    0 < farkasK2_mu_s18.getD (unitIdx (17 % 9)) 0 ∧
    (5 : Nat) ^ 3 < 1000 ^ 3 ∧ (17 : Nat) ^ 3 < 1000 ^ 3 := by
  refine ⟨fun K s => ⟨u1_zero_bottom_loss (by decide), u1_zero_bottom_loss (by decide)⟩, ?_⟩
  decide

/-- **`S18-KL-Obj0A-Thm1.2` (Horn 1 — `[Y, X]` Bottom-Loss Witness at `Y = 101, a' = 103, K = 2, 3/5`)**:
    Inside `[101, ⌊3·101/2⌋] = [101, 151]`, both `103` and `137` (`T^2(137) = T(206) = 103`, all iterates `≥ 101`)
    belong to `InUYRel 101 103` (and to `InUY_s18 101 103` under `NeverBelowY 101 103`), coprime to `3`,
    making `b_bot ≥ β_{137} = 216366200 > 157881632 = μ_{103 mod 9}` (exact rational ratio
    `8957872585 / 41442843 > 7689339891 / 48751898`), reversing the seed gain into a strict loss. -/
theorem uy_101_103_bottom_witness :
    InUYRel 101 103 103 ∧ InUYRel 101 103 137 ∧
    101 ≤ 103 ∧ 103 ≤ (3 * 101) / 2 ∧ 103 % 3 ≠ 0 ∧
    101 ≤ 137 ∧ 137 ≤ (3 * 101) / 2 ∧ 137 % 3 ≠ 0 ∧
    farkasK2_mu_s18.getD (unitIdx (103 % 9)) 0 < klBetaW_s18 2 farkasK2_mu_s18 137 ∧
    7689339891 * 41442843 < 8957872585 * 48751898 ∧
    (NeverBelowY 101 103 →
      2 ≤ piClassUY 101 103 2 (103 % 27) ((3 * 101) / 2) +
          piClassUY 101 103 2 (137 % 27) ((3 * 101) / 2)) := by
  have h103_rel : InUYRel 101 103 103 := ⟨0, rfl, fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0; simp [iterT]⟩
  have h137_rel : InUYRel 101 103 137 := ⟨2, by decide, fun j hj => by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide⟩
  refine ⟨h103_rel, h137_rel, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, fun hnb => ?_⟩
  have h103_in : InUY_s18 101 103 103 := ⟨hnb, ⟨0, rfl⟩⟩
  have h137_in : InUY_s18 101 103 137 := by
    refine ⟨fun t => ?_, ⟨2, by decide⟩⟩
    by_cases ht2 : t < 2
    · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> decide
    · have hsplit : t = 2 + (t - 2) := by omega
      have hadd : ∀ a b n : Nat, iterT (a + b) n = iterT b (iterT a n) := by
        intro a; induction a with
        | zero => intro b n; simp [iterT]
        | succ a ih => intro b n; rw [Nat.succ_add, iterT, iterT, ih]
      rw [hsplit, hadd 2 (t - 2) 137, show iterT 2 137 = 103 by decide]
      exact hnb (t - 2)
  have hc1 := countUpTo_ge_one_of_mem_s18 (P := fun m => InUY_s18 101 103 m ∧ m % 3 ^ (2 + 1) = 103 % 27)
    (by decide) (by decide : 103 ≤ (3 * 101) / 2) ⟨h103_in, rfl⟩
  have hc2 := countUpTo_ge_one_of_mem_s18 (P := fun m => InUY_s18 101 103 m ∧ m % 3 ^ (2 + 1) = 137 % 27)
    (by decide) (by decide : 137 ≤ (3 * 101) / 2) ⟨h137_in, rfl⟩
  have h103n : 103 % 27 = 22 := rfl
  have h137n : 137 % 27 = 2 := rfl
  have h27 : 3 ^ (2 + 1) = 27 := rfl
  have h151 : (3 * 101) / 2 = 151 := rfl
  simp only [h27, h103n, h137n, h151] at hc1 hc2
  dsimp [piClassUY]
  omega

/-! ### Horn 2: Constant-Shift Collapse, `C_bot` Primal Lower Bounds (Note 0A-1) & CW Integral Convergence -/

/-- **`S18-KL-Obj0A-Thm1.2` (Horn 2 — Constant-Shift Collapse)**:
    For any finite-step positive-cone inequality with all RHS scale factors `γ_k^β = g_k / g_den ∈ (0, 1)`,
    weights `sum_w > 0`, and coefficients `c_k / D_c ≥ 0` satisfying `∑ (c_k / D_c) (g_k / g_den) ≥ 1`,
    testing the homogeneous constant-shift solution `π_j(u) ≡ M > 0` forces `∑ C_{bot,s} > 0`. -/
theorem constant_shift_forces_cbot_pos
    (terms : List (Nat × Nat)) (D_c g_den sum_w M : Nat) (sum_cbot : Int)
    (hDc : 1 ≤ D_c) (hg_den : 1 ≤ g_den) (hsw : 1 ≤ sum_w) (hM : 1 ≤ M)
    (hg_lt : ∀ p ∈ terms, p.2 < g_den)
    (hscale : D_c * g_den ≤ (terms.map (fun p => p.1 * p.2)).sum)
    (hineq : ((terms.map Prod.fst).sum * (sum_w * M) : Int) - sum_cbot * (M : Int) ≤
      (D_c * (sum_w * M) : Int)) :
    (0 : Int) < sum_cbot ∧
    (((terms.map Prod.fst).sum : Int) - (D_c : Int)) * (sum_w : Int) ≤ sum_cbot := by
  have hlt_sum : (terms.map (fun p => p.1 * p.2)).sum < (terms.map Prod.fst).sum * g_den := by
    have hpos_prod : 0 < (terms.map (fun p => p.1 * p.2)).sum := by
      have : 1 ≤ D_c * g_den := Nat.mul_pos hDc hg_den
      omega
    clear hscale hineq
    induction terms with
    | nil => simp at hpos_prod
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons] at hpos_prod ⊢
      have hp2 := hg_lt p (List.mem_cons_self _ _)
      have hrest_lt : ∀ q ∈ rest, q.2 < g_den := fun q hq => hg_lt q (List.mem_cons_of_mem _ hq)
      have hle_rest : (rest.map (fun q => q.1 * q.2)).sum ≤ (rest.map Prod.fst).sum * g_den := by
        have hgen : ∀ (rs : List (Nat × Nat)), (∀ q ∈ rs, q.2 < g_den) →
            (rs.map (fun q => q.1 * q.2)).sum ≤ (rs.map Prod.fst).sum * g_den := by
          intro rs hrs
          induction rs with
          | nil => simp
          | cons q qs ihq =>
            simp only [List.map_cons, List.sum_cons, Nat.add_mul]
            have hq2 := hrs q (List.mem_cons_self _ _)
            have hq_le : q.1 * q.2 ≤ q.1 * g_den := Nat.mul_le_mul_left _ (Nat.le_of_lt hq2)
            have hqs := ihq (fun z hz => hrs z (List.mem_cons_of_mem _ hz))
            omega
        exact hgen rest hrest_lt
      by_cases hp1 : p.1 = 0
      · simp only [hp1, Nat.zero_mul, Nat.zero_add] at hpos_prod ⊢
        have hih := ih hrest_lt hpos_prod
        omega
      · have hp_strict : p.1 * p.2 < p.1 * g_den := Nat.mul_lt_mul_of_pos_left hp2 (by omega)
        rw [Nat.add_mul]
        omega
  have hDc_lt : D_c < (terms.map Prod.fst).sum := by
    have h1 : D_c * g_den < (terms.map Prod.fst).sum * g_den := Nat.lt_of_le_of_lt hscale hlt_sum
    exact Nat.lt_of_mul_lt_mul_right h1
  have hdiff_pos : (0 : Int) < (((terms.map Prod.fst).sum : Int) - (D_c : Int)) * (sum_w : Int) := by
    have h1 : (0 : Int) < ((terms.map Prod.fst).sum : Int) - (D_c : Int) := by omega
    have h2 : (0 : Int) < (sum_w : Int) := by omega
    exact Int.mul_pos h1 h2
  have hM_pos : (0 : Int) < (M : Int) := by omega
  have hineq' : (((terms.map Prod.fst).sum : Int) - (D_c : Int)) * (sum_w : Int) * (M : Int) ≤
      sum_cbot * (M : Int) := by
    have h1 : ((terms.map Prod.fst).sum * (sum_w * M) : Int) =
        ((terms.map Prod.fst).sum : Int) * (sum_w : Int) * (M : Int) := by
      simp only [Int.natCast_mul, Int.mul_assoc]
    have h2 : (D_c * (sum_w * M) : Int) = (D_c : Int) * (sum_w : Int) * (M : Int) := by
      simp only [Int.natCast_mul, Int.mul_assoc]
    rw [Int.sub_mul, Int.sub_mul, ← h1, ← h2]
    omega
  have hcancel : (((terms.map Prod.fst).sum : Int) - (D_c : Int)) * (sum_w : Int) ≤ sum_cbot := by
    apply Classical.byContradiction
    intro hnot
    have hlt : sum_cbot < (((terms.map Prod.fst).sum : Int) - (D_c : Int)) * (sum_w : Int) := by omega
    have hmul : sum_cbot * (M : Int) <
        (((terms.map Prod.fst).sum : Int) - (D_c : Int)) * (sum_w : Int) * (M : Int) :=
      Int.mul_lt_mul_of_pos_right hlt hM_pos
    omega
  exact ⟨by omega, hcancel⟩

private def sumJRange_s18 (y : List Nat) (K r start : Nat) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, a1, a2, a3 => (a1, a2, a3)
  | n + 1, a1, a2, a3 =>
    let j := start + n
    if j % 3 == 0 then sumJRange_s18 y K r start n a1 a2 a3
    else
      let v := y.getD (unitIdx j) 0
      let a1' := if (2 * j) % 3 ^ K == r then a1 + v else a1
      let a2' := if j % 3 == 2 && ((2 * j - 1) / 3) % 3 ^ K == r then a2 + v else a2
      let a3' := if j % 3 ^ K == r then a3 + v else a3
      sumJRange_s18 y K r start n a1' a2' a3'

private theorem sumJRange_split_s18 (y : List Nat) (K r start n1 n2 a1 a2 a3 : Nat) :
    sumJRange_s18 y K r start (n1 + n2) a1 a2 a3 =
      let p := sumJRange_s18 y K r (start + n1) n2 a1 a2 a3
      sumJRange_s18 y K r start n1 p.1 p.2.1 p.2.2 := by
  induction n2 generalizing a1 a2 a3 with
  | zero => simp [sumJRange_s18]
  | succ n2 ih =>
    rw [Nat.add_succ]
    simp only [sumJRange_s18]
    have heq : start + (n1 + n2) = start + n1 + n2 := by omega
    rw [heq]
    split <;> exact ih _ _ _

private theorem sumJRange_shift_s18 (y : List Nat) (K r start n a1 a2 a3 : Nat) :
    sumJRange_s18 y K r start n a1 a2 a3 =
      let p := sumJRange_s18 y K r start n 0 0 0
      (a1 + p.1, a2 + p.2.1, a3 + p.2.2) := by
  induction n generalizing a1 a2 a3 with
  | zero => simp [sumJRange_s18]
  | succ n ih =>
    simp only [sumJRange_s18]
    split
    · exact ih a1 a2 a3
    · rw [ih (if (2 * (start + n)) % 3 ^ K == r then a1 + y.getD (unitIdx (start + n)) 0 else a1)
             (if (start + n) % 3 == 2 && ((2 * (start + n) - 1) / 3) % 3 ^ K == r then a2 + y.getD (unitIdx (start + n)) 0 else a2)
             (if (start + n) % 3 ^ K == r then a3 + y.getD (unitIdx (start + n)) 0 else a3)]
      have h0 := ih (if (2 * (start + n)) % 3 ^ K == r then 0 + y.getD (unitIdx (start + n)) 0 else 0)
                    (if (start + n) % 3 == 2 && ((2 * (start + n) - 1) / 3) % 3 ^ K == r then 0 + y.getD (unitIdx (start + n)) 0 else 0)
                    (if (start + n) % 3 ^ K == r then 0 + y.getD (unitIdx (start + n)) 0 else 0)
      rw [h0]
      simp only []
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · cases c : ((2 * (start + n)) % 3 ^ K == r) <;> simp [c, Nat.add_assoc]
      · cases c : ((start + n) % 3 == 2 && ((2 * (start + n) - 1) / 3) % 3 ^ K == r) <;> simp [c, Nat.add_assoc]
      · cases c : ((start + n) % 3 ^ K == r) <;> simp [c, Nat.add_assoc]

private def sumJTree_s18 (y : List Nat) (K r : Nat) : Nat → Nat → Nat → Nat × Nat × Nat
  | 0, s, n => sumJRange_s18 y K r s n 0 0 0
  | d + 1, s, n =>
    if n <= 9 then sumJRange_s18 y K r s n 0 0 0
    else
      let half := n / 2
      let p1 := sumJTree_s18 y K r d s half
      let p2 := sumJTree_s18 y K r d (s + half) (n - half)
      (p1.1 + p2.1, p1.2.1 + p2.2.1, p1.2.2 + p2.2.2)

private theorem sumJTree_eq_s18 (y : List Nat) (K r : Nat) :
    ∀ d s n : Nat, sumJTree_s18 y K r d s n = sumJRange_s18 y K r s n 0 0 0 := by
  intro d
  induction d with
  | zero => intro s n; rfl
  | succ d ih =>
    intro s n
    simp only [sumJTree_s18]
    split
    · rfl
    · rw [ih s (n / 2), ih (s + n / 2) (n - n / 2)]
      let p2 := sumJRange_s18 y K r (s + n / 2) (n - n / 2) 0 0 0
      have hsp := sumJRange_split_s18 y K r s (n / 2) (n - n / 2) 0 0 0
      rw [show n / 2 + (n - n / 2) = n by omega] at hsp
      have hsh := sumJRange_shift_s18 y K r s (n / 2) p2.1 p2.2.1 p2.2.2
      change sumJRange_s18 y K r s n 0 0 0 = sumJRange_s18 y K r s (n / 2) p2.1 p2.2.1 p2.2.2 at hsp
      rw [hsp, hsh]
      dsimp only [p2]
      refine Prod.ext (Nat.add_comm _ _) (Prod.ext (Nat.add_comm _ _) (Nat.add_comm _ _))

private theorem list_sum_nat_filter_eq_sumJRange_s18 (y : List Nat) (K r : Nat) :
    ∀ n : Nat,
      sumJRange_s18 y K r 0 n 0 0 0 =
        ((((List.range n).filter (fun j => j % 3 != 0)).map (fun j =>
          if (2 * j) % 3 ^ K == r then y.getD (unitIdx j) 0 else 0)).sum,
         (((List.range n).filter (fun j => j % 3 != 0)).map (fun j =>
          if j % 3 == 2 && ((2 * j - 1) / 3) % 3 ^ K == r then y.getD (unitIdx j) 0 else 0)).sum,
         (((List.range n).filter (fun j => j % 3 != 0)).map (fun j =>
          if j % 3 ^ K == r then y.getD (unitIdx j) 0 else 0)).sum) := by
  intro n
  induction n with
  | zero => simp [sumJRange_s18]
  | succ n ih =>
    simp only [sumJRange_s18, Nat.zero_add, List.range_succ, List.filter_append]
    by_cases hn3 : n % 3 = 0
    · have hnb : (n % 3 == 0) = true := beq_iff_eq.mpr hn3
      have hnf : (n % 3 != 0) = false := by simp [hn3]
      simp [hnb, hnf, List.filter_cons, ih]
    · have hnb : (n % 3 == 0) = false := beq_false_of_ne hn3
      have hnt : (n % 3 != 0) = true := by simp [hn3]
      simp only [hnb, Bool.false_eq_true, ↓reduceIte, hnt, List.filter_cons, List.filter_nil,
        List.map_append, list_sum_nat_append_s18, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero]
      rw [sumJRange_shift_s18, ih]
      simp only [Nat.zero_add]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · cases c : ((2 * n) % 3 ^ K == r) <;> simp [c, Nat.add_comm]
      · cases c : (n % 3 == 2 && ((2 * n - 1) / 3) % 3 ^ K == r) <;> simp [c, Nat.add_comm]
      · cases c : (n % 3 ^ K == r) <;> simp [c, Nat.add_comm]

private theorem list_any_ne_zero_sum_pos_s18 (xs : List Nat) :
    xs.any (· != 0) = true → 0 < xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.any_cons, List.sum_cons, Bool.or_eq_true]
    intro h
    rcases h with h1 | h2
    · have hx : x ≠ 0 := by simpa using h1
      omega
    · have := ih h2; omega

private theorem list_sum_nat_pos_of_unitIdx_sum_s18 (K : Nat) (y : List Nat)
    (hy_len : y.length = 2 * 3 ^ K) (hy_pos : 0 < y.sum) :
    0 < ((coprime3List_s18 (3 ^ (K + 1))).map (fun j => y.getD (unitIdx j) 0)).sum := by
  let yInt := fun i : Nat => (y.getD i 0 : Int)
  have hbij : ((coprime3List_s18 (3 ^ (K + 1))).map (fun j => (y.getD (unitIdx j) 0 : Int))).sum =
      ((List.range y.length).map yInt).sum := by
    change ((coprime3List_s18 (3 ^ (K + 1))).map (fun j => yInt (unitIdx j))).sum =
      ((List.range y.length).map yInt).sum
    apply list_sum_int_map_bij_s18 (coprime3List_s18 (3 ^ (K + 1))) (List.range y.length)
      (coprime3List_nodup_s18 _) (List.nodup_range y.length)
    · intro j hj
      rw [mem_coprime3List_s18] at hj
      rw [List.mem_range, hy_len]
      have hu := unitIdx_lt_bound (by omega : 1 ≤ K + 1) hj.1 hj.2
      simpa using hu
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [mem_coprime3List_s18] at hj₁ hj₂
      have h1 := invUnitIdx_unitIdx hj₁.2
      have h2 := invUnitIdx_unitIdx hj₂.2
      rw [← h1, ← h2, heq]
    · intro i hi
      rw [List.mem_range, hy_len] at hi
      refine ⟨invUnitIdx i, ?_, unitIdx_invUnitIdx i⟩
      rw [mem_coprime3List_s18]
      exact ⟨invUnitIdx_lt (by omega : 1 ≤ K + 1) (by simpa using hi), invUnitIdx_mod3_ne_zero i⟩
  have hrange_sum : ((List.range y.length).map (fun i => y.getD i 0)).sum = y.sum := by
    have hgen : ∀ (xs : List Nat), ((List.range xs.length).map (fun i => xs.getD i 0)).sum = xs.sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.length_cons, Nat.add_comm xs.length 1, List.range_add]
        simp only [List.map_append, list_sum_nat_append_s18]
        have h1 : ((List.range 1).map (fun i => (x :: xs).getD i 0)).sum = x := by
          simp [show List.range 1 = [0] from rfl, List.getD]
        have h2 : ((List.range xs.length).map (fun x_1 => (x :: xs).getD (1 + x_1) 0)).sum =
            ((List.range xs.length).map (fun i => xs.getD i 0)).sum := by
          congr 1; apply List.map_inj_left.mpr; intro i _
          have : 1 + i = i + 1 := by omega
          rw [this]; rfl
        rw [h1, List.map_map]
        change x + ((List.range xs.length).map (fun x_1 => (x :: xs).getD (1 + x_1) 0)).sum =
          (x :: xs).sum
        rw [h2, ih, List.sum_cons]
    exact hgen y
  have hcast : (((coprime3List_s18 (3 ^ (K + 1))).map (fun j => y.getD (unitIdx j) 0)).sum : Int) =
      (y.sum : Int) := by
    rw [list_sum_nat_eq_int_s18, hbij, ← list_sum_nat_eq_int_s18, hrange_sum]
  omega

private def checkPrimalJChunk_s18 (K prec a2Hi : Nat) (y : List Nat) (jStart jLen : Nat) : Bool :=
  (List.range jLen).all fun k =>
    let j := jStart + k
    if j % 3 == 0 then true else
    a2Hi * y.getD (unitIdx j) 0 <= prec * y.getD (unitIdx ((2 * j) % 3 ^ (K + 1))) 0

private theorem checkPrimalJChunk_split_s18 (K prec a2Hi : Nat) (y : List Nat) (s n1 n2 : Nat)
    (h1 : checkPrimalJChunk_s18 K prec a2Hi y s n1 = true)
    (h2 : checkPrimalJChunk_s18 K prec a2Hi y (s + n1) n2 = true) :
    checkPrimalJChunk_s18 K prec a2Hi y s (n1 + n2) = true := by
  unfold checkPrimalJChunk_s18 at h1 h2 ⊢
  rw [List.range_add, List.all_append, Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  rw [List.all_eq_true] at h2 ⊢
  intro k hk
  rw [List.mem_map] at hk
  rcases hk with ⟨m, hm, rfl⟩
  have hm' := h2 m hm
  rwa [show s + (n1 + m) = s + n1 + m by omega]

/-- Total primal weight `∑_{3 ∤ j} y_j` over `(ℤ/3^{K+1}ℤ)^×`. -/
def primalYTotal (K : Nat) (y : List Nat) : Nat :=
  ((coprime3List_s18 (3 ^ (K + 1))).map (fun j => y.getD (unitIdx j) 0)).sum

/-- Total primal dual-slack `Z = ∑_{3 ∤ r} max(0, a2Hi * p1(r) + a32Hi * p2(r) - prec * p3(r))`. -/
def primalZTotal (K prec a2Hi a32Hi : Nat) (y : List Nat) : Nat :=
  ((coprime3List_s18 (3 ^ K)).map (fun r =>
    let p := sumJTree_s18 y K r 6 0 (3 ^ (K + 1))
    a2Hi * p.1 + a32Hi * p.2.1 - prec * p.2.2)).sum

/-- Pure-`Nat` primal feasibility verifier for Horn 2 `max_r μ_r` and `C_bot` lower bounds. -/
def checkPrimalMuLB (K prec a2Hi : Nat) (y : List Nat) : Bool :=
  1 <= K &&
  1 <= prec &&
  hasLen_s18 y (2 * 3 ^ K) &&
  y.any (· != 0) &&
  checkPrimalJChunk_s18 K prec a2Hi y 0 (3 ^ (K + 1))

private theorem list_sum_nat_le_of_mul_bound_s18 (xs : List Nat) (f g : Nat → Nat) (M : Nat)
    (h : ∀ x ∈ xs, f x ≤ M) :
    (xs.map (fun x => f x * g x)).sum ≤ M * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have h1 := Nat.mul_le_mul_right (g x) (h x (List.mem_cons_self _ _))
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- **`S18-KL-Obj0A-Thm1.2` (Horn 2 — Soundness of Primal `max_r μ_r` and `C_bot` Lower-Bound Verifier)**:
    If `checkPrimalMuLB K prec a2Hi y = true`, then for EVERY normalized (`D = 1`) valid Farkas dual
    `(mu, nu)` (`mu r = 0` for `3 ∣ r`, row slack `≥ 1`) with `mu r ≤ muMax`, we have:
    1. `0 < primalYTotal K y` and `0 < primalZTotal K prec a2Hi a32Hi y`;
    2. `prec * primalYTotal K y ≤ muMax * primalZTotal K prec a2Hi a32Hi y`;
    3. **Note 0A-1 `C_bot` Normalization**: under `β * C_bot = ((3/2)^β - 1) * max_r μ_r + (1 - 2^{-β}) * 1`
       (matching `Stage17UpwardKL.lean:4278` at normalized `c_gap ≥ 1`),
       `((a32Lo - prec) * (prec * Y) + (prec - a2Hi) * Z) * q ≤ ((a32Lo - prec) * muMax + (prec - a2Hi)) * Z * q`. -/
theorem checkPrimalMuLB_sound (K prec a2Lo a2Hi a32Lo a32Hi : Nat) (y : List Nat)
    (hchk : checkPrimalMuLB K prec a2Hi y = true)
    (ha2 : a2Lo ≤ a2Hi) (ha32 : a32Lo ≤ a32Hi)
    (mu nu : Nat → Nat) (hmu3 : ∀ r : Nat, r % 3 = 0 → mu r = 0)
    (hdual : ∀ j ∈ coprime3List_s18 (3 ^ (K + 1)),
      prec * (mu (j % 3 ^ K) + nu j) + prec ≤
        a2Lo * (mu ((2 * j) % 3 ^ K) + nu ((2 * j) % 3 ^ (K + 1))) +
        (if j % 3 = 2 then a32Lo * mu (((2 * j - 1) / 3) % 3 ^ K) else 0))
    (muMax : Nat) (hmu_max : ∀ r ∈ coprime3List_s18 (3 ^ K), mu r ≤ muMax) :
    0 < primalYTotal K y ∧
    0 < primalZTotal K prec a2Hi a32Hi y ∧
    prec * primalYTotal K y ≤ muMax * primalZTotal K prec a2Hi a32Hi y ∧
    ∀ q : Nat, prec ≤ a32Lo → a2Hi ≤ prec →
      ((a32Lo - prec) * (prec * primalYTotal K y) + (prec - a2Hi) * primalZTotal K prec a2Hi a32Hi y) * q ≤
        ((a32Lo - prec) * muMax + (prec - a2Hi)) * primalZTotal K prec a2Hi a32Hi y * q := by
  unfold checkPrimalMuLB checkPrimalJChunk_s18 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨hK, hprec⟩, hy_len_b⟩, hy_sum_tr⟩, hj_raw⟩
  have hy_len := hasLen_eq_s18 y _ hy_len_b
  have hy_sum : 0 < y.sum := list_any_ne_zero_sum_pos_s18 y hy_sum_tr
  let M0 := 3 ^ K
  let M1 := 3 ^ (K + 1)
  have hy_cop_pos : 0 < primalYTotal K y :=
    list_sum_nat_pos_of_unitIdx_sum_s18 K y hy_len hy_sum
  have hj_all : ∀ j ∈ coprime3List_s18 M1,
      a2Hi * y.getD (unitIdx j) 0 ≤ prec * y.getD (unitIdx ((2 * j) % M1)) 0 := by
    intro j hj
    rw [mem_coprime3List_s18] at hj
    have hj_chk := hj_raw j hj.1
    have hj3b : (j % 3 == 0) = false := beq_false_of_ne hj.2
    simp only [Nat.zero_add, hj3b, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hj_chk
    exact hj_chk
  have hLHS_ge :
      ((coprime3List_s18 M1).map (fun j => y.getD (unitIdx j) 0 * (prec * (mu (j % M0) + nu j)))).sum +
        prec * primalYTotal K y ≤
      ((coprime3List_s18 M1).map (fun j =>
        y.getD (unitIdx j) 0 * (a2Lo * (mu ((2 * j) % M0) + nu ((2 * j) % M1)) +
          (if j % 3 = 2 then a32Lo * mu (((2 * j - 1) / 3) % M0) else 0)))).sum := by
    have hmul_p : prec * primalYTotal K y =
        ((coprime3List_s18 M1).map (fun j => y.getD (unitIdx j) 0 * prec)).sum := by
      dsimp [primalYTotal]
      rw [← list_sum_nat_map_mul_left_s18]
      congr 1; apply List.map_inj_left.mpr; intro j _; exact Nat.mul_comm _ _
    rw [hmul_p, ← list_sum_nat_map_add_s18]
    apply list_sum_nat_le_of_pointwise_s18
    intro j hj
    have hd := hdual j hj
    have hmul := Nat.mul_le_mul_left (y.getD (unitIdx j) 0) hd
    rwa [Nat.mul_add] at hmul
  have hRHS_le_hi :
      ((coprime3List_s18 M1).map (fun j =>
        y.getD (unitIdx j) 0 * (a2Lo * (mu ((2 * j) % M0) + nu ((2 * j) % M1)) +
          (if j % 3 = 2 then a32Lo * mu (((2 * j - 1) / 3) % M0) else 0)))).sum ≤
      ((coprime3List_s18 M1).map (fun j =>
        y.getD (unitIdx j) 0 * (a2Hi * (mu ((2 * j) % M0) + nu ((2 * j) % M1)) +
          (if j % 3 = 2 then a32Hi * mu (((2 * j - 1) / 3) % M0) else 0)))).sum := by
    apply list_sum_nat_le_of_pointwise_s18
    intro j _
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add (Nat.mul_le_mul_right _ ha2)
    split
    · exact Nat.mul_le_mul_right _ ha32
    · exact Nat.le_refl 0
  have hLHS_split :
      ((coprime3List_s18 M1).map (fun j => y.getD (unitIdx j) 0 * (prec * (mu (j % M0) + nu j)))).sum =
      ((coprime3List_s18 M0).map (fun r => mu r * (prec * ((coprime3List_s18 M1).map (fun j =>
        if j % M0 == r then y.getD (unitIdx j) 0 else 0)).sum))).sum +
      ((coprime3List_s18 M1).map (fun j => prec * y.getD (unitIdx j) 0 * nu j)).sum := by
    have h1 : (coprime3List_s18 M1).map (fun j => y.getD (unitIdx j) 0 * (prec * (mu (j % M0) + nu j))) =
        (coprime3List_s18 M1).map (fun j =>
          mu (j % M0) * (prec * y.getD (unitIdx j) 0) + prec * y.getD (unitIdx j) 0 * nu j) := by
      apply List.map_inj_left.mpr; intro j _
      rw [Nat.mul_add, Nat.mul_add]
      congr 1 <;> ac_rfl
    rw [h1, list_sum_nat_map_add_s18]
    congr 1
    have hgroup : ∀ (xs : List Nat), (∀ j ∈ xs, j % M0 ∈ coprime3List_s18 M0) →
        (xs.map (fun j => mu (j % M0) * (prec * y.getD (unitIdx j) 0))).sum =
        ((coprime3List_s18 M0).map (fun r => mu r * (prec * (xs.map (fun j =>
          if j % M0 == r then y.getD (unitIdx j) 0 else 0)).sum))).sum := by
      intro xs hxs
      induction xs with
      | nil =>
        simp only [List.map_nil, List.sum_nil, Nat.mul_zero]
        have hzero : ∀ (rs : List Nat), (rs.map (fun _ => 0)).sum = 0 := by
          intro rs; induction rs with | nil => simp | cons _ _ ihr => simp [ihr]
        exact (hzero _).symm
      | cons j xs ih =>
        have hj_mem := hxs j (List.mem_cons_self _ _)
        have hih := ih (fun j' hj' => hxs j' (List.mem_cons_of_mem _ hj'))
        simp only [List.map_cons, List.sum_cons, hih]
        have hmap_add : ((coprime3List_s18 M0).map (fun r =>
            mu r * (prec * ((if j % M0 == r then y.getD (unitIdx j) 0 else 0) +
              (xs.map (fun j' => if j' % M0 == r then y.getD (unitIdx j') 0 else 0)).sum)))).sum =
            ((coprime3List_s18 M0).map (fun r =>
              if j % M0 == r then mu (j % M0) * (prec * y.getD (unitIdx j) 0) else 0)).sum +
            ((coprime3List_s18 M0).map (fun r =>
              mu r * (prec * (xs.map (fun j' => if j' % M0 == r then y.getD (unitIdx j') 0 else 0)).sum))).sum := by
          rw [← list_sum_nat_map_add_s18]
          congr 1; apply List.map_inj_left.mpr; intro r _
          by_cases heq : j % M0 = r
          · have hb : (j % M0 == r) = true := beq_iff_eq.mpr heq
            simp only [hb, ↓reduceIte, heq, beq_self_eq_true, Nat.mul_add]
          · have hb : (j % M0 == r) = false := beq_false_of_ne heq
            simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [hmap_add]
        have huniq : ∀ (rs : List Nat), rs.Nodup → j % M0 ∈ rs →
            (rs.map (fun r => if j % M0 == r then mu (j % M0) * (prec * y.getD (unitIdx j) 0) else 0)).sum =
            mu (j % M0) * (prec * y.getD (unitIdx j) 0) := by
          intro rs hnd hmem
          have hrest0 : ∀ (rs' : List Nat), (∀ r' ∈ rs', j % M0 ≠ r') →
              (rs'.map (fun r => if j % M0 == r then mu (j % M0) * (prec * y.getD (unitIdx j) 0) else 0)).sum = 0 := by
            intro rs' hrs'
            induction rs' with
            | nil => simp
            | cons r' rs'' ihr' =>
              simp only [List.map_cons, List.sum_cons]
              have hne : (j % M0 == r') = false :=
                beq_false_of_ne (hrs' r' (List.mem_cons_self _ _))
              simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ihr' (fun z hz => hrs' z (List.mem_cons_of_mem _ hz))
          induction rs with
          | nil => simp at hmem
          | cons r rs ihr =>
            rw [List.Nodup, List.pairwise_cons] at hnd
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · simp only [beq_self_eq_true, ↓reduceIte]
              rw [hrest0 rs (fun r' hr' he => hnd.1 r' hr' he), Nat.add_zero]
            · have hne : (j % M0 == r) = false :=
                beq_false_of_ne (fun he => hnd.1 (j % M0) hmem' he.symm)
              simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ihr hnd.2 hmem'
        rw [huniq (coprime3List_s18 M0) (coprime3List_nodup_s18 M0) hj_mem]
    apply hgroup
    intro j hj
    rw [mem_coprime3List_s18] at hj ⊢
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
    rw [Nat.mod_mod_of_dvd _ (pow3_dvd3_s18 hK)]
    exact hj.2
  have hRHS_mu_nu :
      ((coprime3List_s18 M1).map (fun j =>
        y.getD (unitIdx j) 0 * (a2Hi * (mu ((2 * j) % M0) + nu ((2 * j) % M1)) +
          (if j % 3 = 2 then a32Hi * mu (((2 * j - 1) / 3) % M0) else 0)))).sum ≤
      ((coprime3List_s18 M0).map (fun r => mu r * (prec * ((coprime3List_s18 M1).map (fun j =>
        if j % M0 == r then y.getD (unitIdx j) 0 else 0)).sum))).sum +
      muMax * primalZTotal K prec a2Hi a32Hi y +
      ((coprime3List_s18 M1).map (fun j => prec * y.getD (unitIdx j) 0 * nu j)).sum := by
    have hsplit_r : (coprime3List_s18 M1).map (fun j =>
        y.getD (unitIdx j) 0 * (a2Hi * (mu ((2 * j) % M0) + nu ((2 * j) % M1)) +
          (if j % 3 = 2 then a32Hi * mu (((2 * j - 1) / 3) % M0) else 0))) =
        (coprime3List_s18 M1).map (fun j =>
          (mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) +
           (if j % 3 = 2 then mu (((2 * j - 1) / 3) % M0) * (a32Hi * y.getD (unitIdx j) 0) else 0)) +
          a2Hi * y.getD (unitIdx j) 0 * nu ((2 * j) % M1)) := by
      apply List.map_inj_left.mpr; intro j _
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have h1 : y.getD (unitIdx j) 0 * (a2Hi * mu ((2 * j) % M0)) =
          mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) := by ac_rfl
      have h2 : y.getD (unitIdx j) 0 * (a2Hi * nu ((2 * j) % M1)) =
          a2Hi * y.getD (unitIdx j) 0 * nu ((2 * j) % M1) := by ac_rfl
      have h3 : y.getD (unitIdx j) 0 *
          (if j % 3 = 2 then a32Hi * mu (((2 * j - 1) / 3) % M0) else 0) =
          if j % 3 = 2 then mu (((2 * j - 1) / 3) % M0) * (a32Hi * y.getD (unitIdx j) 0) else 0 := by
        by_cases hj3 : j % 3 = 2 <;> simp [hj3, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
      rw [h1, h2, h3]; ac_rfl
    rw [hsplit_r, list_sum_nat_map_add_s18]
    apply Nat.add_le_add
    · have hgroup2 : ∀ (xs : List Nat),
          (∀ j ∈ xs, (2 * j) % M0 ∈ coprime3List_s18 M0) →
          (xs.map (fun j =>
            mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) +
            (if j % 3 = 2 then mu (((2 * j - 1) / 3) % M0) * (a32Hi * y.getD (unitIdx j) 0) else 0))).sum =
          ((coprime3List_s18 M0).map (fun r =>
            mu r * (a2Hi * (xs.map (fun j => if (2 * j) % M0 == r then y.getD (unitIdx j) 0 else 0)).sum +
              a32Hi * (xs.map (fun j => if j % 3 == 2 && ((2 * j - 1) / 3) % M0 == r then y.getD (unitIdx j) 0 else 0)).sum))).sum := by
        intro xs hxs
        induction xs with
        | nil =>
          simp only [List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero]
          have h0 : ∀ rs : List Nat, (rs.map (fun _ => 0)).sum = 0 := by
            intro rs; induction rs with | nil => simp | cons _ _ ihr => simp [ihr]
          exact (h0 _).symm
        | cons j xs ih =>
          have hj_mem := hxs j (List.mem_cons_self _ _)
          have hih := ih (fun j' hj' => hxs j' (List.mem_cons_of_mem _ hj'))
          simp only [List.map_cons, List.sum_cons, hih]
          have huniq1 : ∀ (rs : List Nat), rs.Nodup → (2 * j) % M0 ∈ rs →
              (rs.map (fun r => if (2 * j) % M0 == r then mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) else 0)).sum =
              mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) := by
            intro rs hnd hmem
            have hrest0 : ∀ (rs' : List Nat), (∀ r' ∈ rs', (2 * j) % M0 ≠ r') →
                (rs'.map (fun r => if (2 * j) % M0 == r then mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) else 0)).sum = 0 := by
              intro rs' hrs'
              induction rs' with
              | nil => simp
              | cons r' rs'' ihr' =>
                simp only [List.map_cons, List.sum_cons]
                have hne : ((2 * j) % M0 == r') = false :=
                  beq_false_of_ne (hrs' r' (List.mem_cons_self _ _))
                simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                exact ihr' (fun z hz => hrs' z (List.mem_cons_of_mem _ hz))
            induction rs with
            | nil => simp at hmem
            | cons r rs ihr =>
              rw [List.Nodup, List.pairwise_cons] at hnd
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · simp only [beq_self_eq_true, ↓reduceIte]
                rw [hrest0 rs (fun r' hr' he => hnd.1 r' hr' he), Nat.add_zero]
              · have hne : ((2 * j) % M0 == r) = false :=
                  beq_false_of_ne (fun he => hnd.1 ((2 * j) % M0) hmem' he.symm)
                simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                exact ihr hnd.2 hmem'
          have huniq2 : (if j % 3 = 2 then mu (((2 * j - 1) / 3) % M0) * (a32Hi * y.getD (unitIdx j) 0) else 0) =
              ((coprime3List_s18 M0).map (fun r =>
                if j % 3 == 2 && ((2 * j - 1) / 3) % M0 == r then mu r * (a32Hi * y.getD (unitIdx j) 0) else 0)).sum := by
            by_cases hj3 : j % 3 = 2
            · have hj3b : (j % 3 == 2) = true := beq_iff_eq.mpr hj3
              simp only [hj3, ↓reduceIte, hj3b, Bool.true_and]
              let pj := ((2 * j - 1) / 3) % M0
              by_cases hpj3 : pj % 3 = 0
              · rw [hmu3 pj hpj3, Nat.zero_mul]
                symm
                have h0 : ∀ rs : List Nat, (∀ r ∈ rs, r % 3 ≠ 0) →
                    (rs.map (fun r => if pj == r then mu r * (a32Hi * y.getD (unitIdx j) 0) else 0)).sum = 0 := by
                  intro rs hrs
                  induction rs with
                  | nil => simp
                  | cons r rs ihr =>
                    simp only [List.map_cons, List.sum_cons]
                    have hr3 := hrs r (List.mem_cons_self _ _)
                    have hne : (pj == r) = false := beq_false_of_ne (fun he => hr3 (by rw [← he]; exact hpj3))
                    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    exact ihr (fun z hz => hrs z (List.mem_cons_of_mem _ hz))
                exact h0 (coprime3List_s18 M0) (fun r hr => (mem_coprime3List_s18 M0 r).mp hr |>.2)
              · have hpj_mem : pj ∈ coprime3List_s18 M0 :=
                  (mem_coprime3List_s18 M0 pj).mpr ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), hpj3⟩
                symm
                have hhit : ∀ (rs : List Nat), rs.Nodup → pj ∈ rs →
                    (rs.map (fun r => if pj == r then mu r * (a32Hi * y.getD (unitIdx j) 0) else 0)).sum =
                    mu pj * (a32Hi * y.getD (unitIdx j) 0) := by
                  intro rs hnd hmem
                  have hrest0 : ∀ (rs' : List Nat), (∀ r' ∈ rs', pj ≠ r') →
                      (rs'.map (fun r => if pj == r then mu r * (a32Hi * y.getD (unitIdx j) 0) else 0)).sum = 0 := by
                    intro rs' hrs'
                    induction rs' with
                    | nil => simp
                    | cons r' rs'' ihr' =>
                      simp only [List.map_cons, List.sum_cons]
                      have hne : (pj == r') = false := beq_false_of_ne (hrs' r' (List.mem_cons_self _ _))
                      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                      exact ihr' (fun z hz => hrs' z (List.mem_cons_of_mem _ hz))
                  induction rs with
                  | nil => simp at hmem
                  | cons r rs ihr =>
                    rw [List.Nodup, List.pairwise_cons] at hnd
                    simp only [List.map_cons, List.sum_cons]
                    rcases List.mem_cons.mp hmem with rfl | hmem'
                    · simp only [beq_self_eq_true, ↓reduceIte]
                      rw [hrest0 rs (fun r' hr' he => hnd.1 r' hr' he), Nat.add_zero]
                    · have hne : (pj == r) = false := beq_false_of_ne (fun he => hnd.1 pj hmem' he.symm)
                      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                      exact ihr hnd.2 hmem'
                exact hhit (coprime3List_s18 M0) (coprime3List_nodup_s18 M0) hpj_mem
            · have hj3b : (j % 3 == 2) = false := beq_false_of_ne hj3
              simp only [hj3, ↓reduceIte, hj3b, Bool.false_and]
              symm
              have h0 : ∀ rs : List Nat, (rs.map (fun _ => 0)).sum = 0 := by
                intro rs; induction rs with | nil => simp | cons _ _ ihr => simp [ihr]
              exact h0 _
          have h1 : mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) =
              ((coprime3List_s18 M0).map (fun r =>
                if (2 * j) % M0 == r then mu ((2 * j) % M0) * (a2Hi * y.getD (unitIdx j) 0) else 0)).sum :=
            (huniq1 (coprime3List_s18 M0) (coprime3List_nodup_s18 M0) hj_mem).symm
          rw [h1, huniq2, ← list_sum_nat_map_add_s18, ← list_sum_nat_map_add_s18]
          congr 1; apply List.map_inj_left.mpr; intro r _
          by_cases hA : (2 * j) % M0 = r <;>
            by_cases hB : (j % 3 == 2 && ((2 * j - 1) / 3) % M0 == r) = true
          · have hAb : ((2 * j) % M0 == r) = true := beq_iff_eq.mpr hA
            simp only [hAb, hB, ↓reduceIte, hA, beq_self_eq_true, Nat.mul_add]; ac_rfl
          · have hAb : ((2 * j) % M0 == r) = true := beq_iff_eq.mpr hA
            have hBf : (j % 3 == 2 && ((2 * j - 1) / 3) % M0 == r) = false := Bool.eq_false_iff.mpr hB
            simp only [hAb, hBf, Bool.false_eq_true, ↓reduceIte, hA, beq_self_eq_true, Nat.zero_add, Nat.mul_add]; ac_rfl
          · have hAf : ((2 * j) % M0 == r) = false := beq_false_of_ne hA
            simp only [hAf, hB, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_add]; ac_rfl
          · have hAf : ((2 * j) % M0 == r) = false := beq_false_of_ne hA
            have hBf : (j % 3 == 2 && ((2 * j - 1) / 3) % M0 == r) = false := Bool.eq_false_iff.mpr hB
            simp only [hAf, hBf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_add]
      rw [hgroup2 (coprime3List_s18 M1) (fun j hj => by
        rw [mem_coprime3List_s18] at hj ⊢
        refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
        rw [Nat.mod_mod_of_dvd _ (pow3_dvd3_s18 hK)]
        omega)]
      let zFn : Nat → Nat := fun r =>
        let p := sumJTree_s18 y K r 6 0 M1
        a2Hi * p.1 + a32Hi * p.2.1 - prec * p.2.2
      have hz_sum_le :
          ((coprime3List_s18 M0).map (fun r =>
            mu r * (a2Hi * ((coprime3List_s18 M1).map (fun j =>
              if (2 * j) % M0 == r then y.getD (unitIdx j) 0 else 0)).sum +
              a32Hi * ((coprime3List_s18 M1).map (fun j =>
              if j % 3 == 2 && ((2 * j - 1) / 3) % M0 == r then y.getD (unitIdx j) 0 else 0)).sum))).sum ≤
          ((coprime3List_s18 M0).map (fun r =>
            mu r * (prec * ((coprime3List_s18 M1).map (fun j =>
              if j % M0 == r then y.getD (unitIdx j) 0 else 0)).sum) +
            mu r * zFn r)).sum := by
        apply list_sum_nat_le_of_pointwise_s18
        intro r _
        rw [← Nat.mul_add]
        apply Nat.mul_le_mul_left
        dsimp [zFn]
        rw [sumJTree_eq_s18, list_sum_nat_filter_eq_sumJRange_s18]
        exact (fun a b c : Nat => by omega : ∀ a b c : Nat, a + b ≤ c + (a + b - c)) _ _ _
      rw [list_sum_nat_map_add_s18] at hz_sum_le
      have hz_max := list_sum_nat_le_of_mul_bound_s18 (coprime3List_s18 M0) mu zFn muMax hmu_max
      dsimp only [primalZTotal]
      have hzt : (coprime3List_s18 M0).map zFn = (coprime3List_s18 M0).map (fun r =>
          let p := sumJTree_s18 y K r 6 0 (3 ^ (K + 1))
          a2Hi * p.1 + a32Hi * p.2.1 - prec * p.2.2) := rfl
      rw [← hzt]
      exact Nat.le_trans hz_sum_le (Nat.add_le_add_left hz_max _)
    · have hle_j : ((coprime3List_s18 M1).map (fun j => a2Hi * y.getD (unitIdx j) 0 * nu ((2 * j) % M1))).sum ≤
          ((coprime3List_s18 M1).map (fun j => prec * y.getD (unitIdx ((2 * j) % M1)) 0 * nu ((2 * j) % M1))).sum := by
        apply list_sum_nat_le_of_pointwise_s18
        intro j hj
        exact Nat.mul_le_mul_right _ (hj_all j hj)
      have hbij_j :
          (((coprime3List_s18 M1).map (fun j => prec * y.getD (unitIdx ((2 * j) % M1)) 0 * nu ((2 * j) % M1))).sum : Int) =
          (((coprime3List_s18 M1).map (fun j => prec * y.getD (unitIdx j) 0 * nu j)).sum : Int) := by
        rw [list_sum_nat_eq_int_s18, list_sum_nat_eq_int_s18]
        have h := sum_coprime3_mul2_s18 (K + 1) (by omega)
          (fun j => ((prec * y.getD (unitIdx j) 0 * nu j : Nat) : Int))
        simpa [Int.natCast_mul] using h
      omega
  have hmain : prec * primalYTotal K y ≤ muMax * primalZTotal K prec a2Hi a32Hi y := by
    omega
  have hZ_pos : 0 < primalZTotal K prec a2Hi a32Hi y := by
    have hpy_pos : 0 < prec * primalYTotal K y := Nat.mul_pos hprec hy_cop_pos
    by_cases hz0 : primalZTotal K prec a2Hi a32Hi y = 0
    · rw [hz0, Nat.mul_zero] at hmain; omega
    · exact Nat.pos_of_ne_zero hz0
  refine ⟨hy_cop_pos, hZ_pos, hmain, fun q h32 h2 => ?_⟩
  have hmul1 : (a32Lo - prec) * (prec * primalYTotal K y) ≤
      (a32Lo - prec) * (muMax * primalZTotal K prec a2Hi a32Hi y) :=
    Nat.mul_le_mul_left _ hmain
  have hadd : (a32Lo - prec) * (prec * primalYTotal K y) + (prec - a2Hi) * primalZTotal K prec a2Hi a32Hi y ≤
      ((a32Lo - prec) * muMax + (prec - a2Hi)) * primalZTotal K prec a2Hi a32Hi y := by
    rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add_right hmul1 _
  exact Nat.mul_le_mul_right q hadd

private def primalK1_a2Lo : Nat := 757858283255
private def primalK1_a2Hi : Nat := 757858283256
private def primalK1_a32Lo : Nat := 1176079022524
private def primalK1_a32Hi : Nat := 1176079022525
private def primalK1_y : List Nat := [848246668, 642850764, 487189777, 1119268188, 1035860344, 369220809]

private def primalK2_a2Lo : Nat := 659753955386
private def primalK2_a2Hi : Nat := 659753955387
private def primalK2_a32Lo : Nat := 1275424500625
private def primalK2_a32Hi : Nat := 1275424500626
private def primalK2_y : List Nat := [668901464, 441310387, 354277291, 113698633, 1536732020, 261210863, 75013123, 5351211697, 32651359, 1013865029, 172334901, 2329250180, 3759627253, 49490205, 3530483084, 4845395998, 6839278835, 21541864]

private def primalK3_a2Lo : Nat := 624165274450
private def primalK3_a2Hi : Nat := 624165274451
private def primalK3_a32Lo : Nat := 1317474008722
private def primalK3_a32Hi : Nat := 1317474008723
private def primalK3_y : List Nat := [2483256, 1549963, 967434, 53241689, 1442628773, 603839, 33231614, 5932746348, 188944295, 900438785, 1992706, 361934875, 41997510, 20742020, 3703014253, 3298543496, 107801381, 117932468, 562022622, 5072045782, 218954061, 2039318, 8042146295, 2452453135, 596347670, 26213388, 12946449, 3978522, 85300625, 2311292908, 8741124796, 302715166, 491155030, 67285879, 108144806, 172712878, 3247501156, 350795005, 3564614211, 955432309, 6374147, 136663522, 463436170, 1226448, 259653560, 5199679085, 1530736085, 10212273, 1964940, 372219508, 16361487, 3148108, 5043708, 8080724]

private def primalK4_a2Lo : Nat := 607097442197
private def primalK4_a2Hi : Nat := 607097442198
private def primalK4_a32Lo : Nat := 1339015815194
private def primalK4_a32Hi : Nat := 1339015815195
private def primalK4_y : List Nat := [365715, 222025, 134791, 5, 102615294, 81832, 4, 9477933, 6750, 100657127, 49680, 8858420, 7304511, 3, 5834700, 1057465054, 13482, 4098, 74205605, 1203345, 18, 30161, 5377925, 672838654, 315477543, 4434550, 181344826, 26537908, 49574804, 572187622, 642438904, 1152229553, 2863611104, 8185, 2488, 387467146, 1651985922, 45050307, 730548, 240315754, 992259, 11, 18311, 24034739, 36578, 3264925, 417557993, 72002879, 2557864742, 379098795, 2692204, 65211260, 511905985, 176931753, 16111097, 337956578, 5952907, 30206309, 347373642, 124559746, 223080218, 401884578, 699515615, 77, 4436216477, 1738496464, 4970, 13321607, 339, 1511, 241168244, 69771809, 128030568, 1769084703, 1570203521, 513625250, 1517209, 443514, 145895080, 380074071, 82220075, 602398, 7, 148121516, 15611880, 11117, 14591429, 12031858, 257822623, 22207, 1982128, 29, 253689123, 420285857, 43712764, 28647643, 1739122070, 3880747402, 247987752, 1975723560, 395843791, 1634431, 39589590, 60249, 118601848, 311370685, 107414815, 4909910, 229978775, 9781006, 205172575, 367453727, 126, 3643728, 18338210, 558, 114926870, 210889650, 837997669, 2499119, 620539122, 135431430, 243983100, 25715608, 19818659, 424674141, 47, 339486, 47187882, 2693215677, 1055437502, 652026781, 99240, 3018, 8087514, 378327210, 605263176, 206, 918, 189305475, 4116503, 1019486794, 42358287, 32644939, 559194, 77727031, 1074006799, 163466, 623173761, 996978629, 311820576, 6780629, 53772157, 921094, 269257, 140082877, 11168929, 88572530, 230741997, 18397258, 30303632, 49915598]

private def checkPrimalCertSpec_s18 (K p q prec a2Lo a2Hi a32Lo a32Hi muLB cbotLB : Nat) (y : List Nat) : Bool :=
  let Y := primalYTotal K y
  let Z := primalZTotal K prec a2Hi a32Hi y
  decide (a2Lo ≤ a2Hi) &&
  decide (a32Lo ≤ a32Hi) &&
  decide (prec ≤ a32Lo) &&
  decide (a2Hi ≤ prec) &&
  decide (a2Lo ^ q * 2 ^ p ≤ prec ^ q * 1 ^ p) &&
  decide (prec ^ q * 1 ^ p ≤ a2Hi ^ q * 2 ^ p) &&
  decide (a32Lo ^ q * 2 ^ p ≤ prec ^ q * 3 ^ p) &&
  decide (prec ^ q * 3 ^ p ≤ a32Hi ^ q * 2 ^ p) &&
  decide (muLB * Z ≤ 1000000 * (prec * Y)) &&
  decide (cbotLB * (p * prec * Z) ≤ 1000000 * q * ((a32Lo - prec) * (prec * Y) + (prec - a2Hi) * Z))

private theorem nat_le_of_mul_le_mul_right_s18 {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  apply Classical.byContradiction
  intro hlt
  have h1 : b + 1 ≤ a := by omega
  have h2 : (b + 1) * c ≤ a * c := Nat.mul_le_mul_right c h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

private theorem checkPrimalCertSpec_extract_s18 (K p q prec a2Lo a2Hi a32Lo a32Hi muLB cbotLB : Nat)
    (y : List Nat)
    (hspec : checkPrimalCertSpec_s18 K p q prec a2Lo a2Hi a32Lo a32Hi muLB cbotLB y = true)
    (hchk : checkPrimalMuLB K prec a2Hi y = true)
    (mu nu : Nat → Nat) (hmu3 : ∀ r : Nat, r % 3 = 0 → mu r = 0)
    (hdual : ∀ j ∈ coprime3List_s18 (3 ^ (K + 1)),
      prec * (mu (j % 3 ^ K) + nu j) + prec ≤
        a2Lo * (mu ((2 * j) % 3 ^ K) + nu ((2 * j) % 3 ^ (K + 1))) +
        (if j % 3 = 2 then a32Lo * mu (((2 * j - 1) / 3) % 3 ^ K) else 0))
    (muMax : Nat) (hmu_max : ∀ r ∈ coprime3List_s18 (3 ^ K), mu r ≤ muMax) :
    muLB ≤ 1000000 * muMax ∧
    cbotLB * (p * prec) ≤ 1000000 * q * ((a32Lo - prec) * muMax + (prec - a2Hi)) := by
  unfold checkPrimalCertSpec_s18 at hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
  rcases hspec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha2, ha32⟩, h32_prec⟩, h2_prec⟩, _⟩, _⟩, _⟩, _⟩, hmu_lb⟩, hcbot_lb⟩
  obtain ⟨_, hZ_pos, hmain, hcbot⟩ := checkPrimalMuLB_sound K prec a2Lo a2Hi a32Lo a32Hi y
    hchk ha2 ha32 mu nu hmu3 hdual muMax hmu_max
  let Y := primalYTotal K y
  let Z := primalZTotal K prec a2Hi a32Hi y
  have h1 : muLB * Z ≤ (1000000 * muMax) * Z := by
    have hmul := Nat.mul_le_mul_left 1000000 hmain
    have hrw : 1000000 * (muMax * Z) = (1000000 * muMax) * Z := by ac_rfl
    change muLB * Z ≤ 1000000 * (prec * Y) at hmu_lb
    change prec * Y ≤ muMax * Z at hmain
    omega
  have hmu_final : muLB ≤ 1000000 * muMax := nat_le_of_mul_le_mul_right_s18 h1 hZ_pos
  have hc2 := Nat.mul_le_mul_left 1000000 (hcbot q h32_prec h2_prec)
  have hright1 : 1000000 * (((a32Lo - prec) * (prec * Y) + (prec - a2Hi) * Z) * q) =
      1000000 * q * ((a32Lo - prec) * (prec * Y) + (prec - a2Hi) * Z) := by ac_rfl
  have hright2 : 1000000 * (((a32Lo - prec) * muMax + (prec - a2Hi)) * Z * q) =
      1000000 * q * ((a32Lo - prec) * muMax + (prec - a2Hi)) * Z := by ac_rfl
  rw [hright1, hright2] at hc2
  have hc3 : cbotLB * (p * prec) * Z ≤ 1000000 * q * ((a32Lo - prec) * muMax + (prec - a2Hi)) * Z := by
    change cbotLB * (p * prec * Z) ≤ 1000000 * q * ((a32Lo - prec) * (prec * Y) + (prec - a2Hi) * Z) at hcbot_lb
    have hleft : cbotLB * (p * prec) * Z = cbotLB * (p * prec * Z) := by ac_rfl
    omega
  exact ⟨hmu_final, nat_le_of_mul_le_mul_right_s18 hc3 hZ_pos⟩

private theorem primalK1_ok : checkPrimalMuLB 1 1000000000000 primalK1_a2Hi primalK1_y = true := by decide
private theorem primalK2_ok : checkPrimalMuLB 2 1000000000000 primalK2_a2Hi primalK2_y = true := by decide
private theorem primalK3_ok : checkPrimalMuLB 3 1000000000000 primalK3_a2Hi primalK3_y = true := by decide
set_option maxRecDepth 4096 in
private theorem primalK4_ok : checkPrimalMuLB 4 1000000000000 primalK4_a2Hi primalK4_y = true := by decide

private theorem primalK1_bounds_ok :
    checkPrimalCertSpec_s18 1 2 5 1000000000000 primalK1_a2Lo primalK1_a2Hi primalK1_a32Lo primalK1_a32Hi
      45026364 20425849 primalK1_y = true := by decide
private theorem primalK2_bounds_ok :
    checkPrimalCertSpec_s18 2 3 5 1000000000000 primalK2_a2Lo primalK2_a2Hi primalK2_a32Lo primalK2_a32Hi
      313962730 144688790 primalK2_y = true := by decide
set_option maxRecDepth 4096 in
private theorem primalK3_bounds_ok :
    checkPrimalCertSpec_s18 3 17 25 1000000000000 primalK3_a2Lo primalK3_a2Hi primalK3_a32Lo primalK3_a32Hi
      616128072 288206593 primalK3_y = true := by decide
set_option maxRecDepth 8192 in
private theorem primalK4_bounds_ok :
    checkPrimalCertSpec_s18 4 18 25 1000000000000 primalK4_a2Lo primalK4_a2Hi primalK4_a32Lo primalK4_a32Hi
      516026912 243519703 primalK4_y = true := by decide

/-- **`S18-KL-Obj0A-Thm1.2` (Horn 2 — Exact Universal Lower Bounds on `max_r μ_r` and `C_bot` for `K = 1..4`)**:
    Under the explicit **Note 0A-1** normalization (`D = 1`, `β * C_bot = ((3/2)^β - 1) * max_r μ_r + (1 - 2^{-β})`,
    consistent with `Stage17UpwardKL.lean:4278`), EVERY valid normalized Farkas dual `(mu, nu)` (`mu r = 0` for `3 ∣ r`)
    satisfies:
    - `K = 1, β = 2/5`:   `max_r μ_r ≥ 45.026364`,  `C_bot ≥ 20.425849`;
    - `K = 2, β = 3/5`:   `max_r μ_r ≥ 313.962730`, `C_bot ≥ 144.688790`;
    - `K = 3, β = 17/25`: `max_r μ_r ≥ 616.128072`, `C_bot ≥ 288.206593`;
    - `K = 4, β = 18/25`: `max_r μ_r ≥ 516.026912`, `C_bot ≥ 243.519703`. -/
theorem primal_cbot_bounds_K1_to_K4 :
    let prec := 1000000000000
    (RatPowBracket_s18 1 2 2 5 prec primalK1_a2Lo primalK1_a2Hi ∧
     RatPowBracket_s18 3 2 2 5 prec primalK1_a32Lo primalK1_a32Hi ∧
     ∀ (mu nu : Nat → Nat), (∀ r : Nat, r % 3 = 0 → mu r = 0) →
       (∀ j ∈ coprime3List_s18 (3 ^ 2),
         prec * (mu (j % 3 ^ 1) + nu j) + prec ≤
           primalK1_a2Lo * (mu ((2 * j) % 3 ^ 1) + nu ((2 * j) % 3 ^ 2)) +
           (if j % 3 = 2 then primalK1_a32Lo * mu (((2 * j - 1) / 3) % 3 ^ 1) else 0)) →
       ∀ muMax : Nat, (∀ r ∈ coprime3List_s18 (3 ^ 1), mu r ≤ muMax) →
         45026364 ≤ 1000000 * muMax ∧
         20425849 * (2 * prec) ≤ 1000000 * 5 * ((primalK1_a32Lo - prec) * muMax + (prec - primalK1_a2Hi))) ∧
    (RatPowBracket_s18 1 2 3 5 prec primalK2_a2Lo primalK2_a2Hi ∧
     RatPowBracket_s18 3 2 3 5 prec primalK2_a32Lo primalK2_a32Hi ∧
     ∀ (mu nu : Nat → Nat), (∀ r : Nat, r % 3 = 0 → mu r = 0) →
       (∀ j ∈ coprime3List_s18 (3 ^ 3),
         prec * (mu (j % 3 ^ 2) + nu j) + prec ≤
           primalK2_a2Lo * (mu ((2 * j) % 3 ^ 2) + nu ((2 * j) % 3 ^ 3)) +
           (if j % 3 = 2 then primalK2_a32Lo * mu (((2 * j - 1) / 3) % 3 ^ 2) else 0)) →
       ∀ muMax : Nat, (∀ r ∈ coprime3List_s18 (3 ^ 2), mu r ≤ muMax) →
         313962730 ≤ 1000000 * muMax ∧
         144688790 * (3 * prec) ≤ 1000000 * 5 * ((primalK2_a32Lo - prec) * muMax + (prec - primalK2_a2Hi))) ∧
    (RatPowBracket_s18 1 2 17 25 prec primalK3_a2Lo primalK3_a2Hi ∧
     RatPowBracket_s18 3 2 17 25 prec primalK3_a32Lo primalK3_a32Hi ∧
     ∀ (mu nu : Nat → Nat), (∀ r : Nat, r % 3 = 0 → mu r = 0) →
       (∀ j ∈ coprime3List_s18 (3 ^ 4),
         prec * (mu (j % 3 ^ 3) + nu j) + prec ≤
           primalK3_a2Lo * (mu ((2 * j) % 3 ^ 3) + nu ((2 * j) % 3 ^ 4)) +
           (if j % 3 = 2 then primalK3_a32Lo * mu (((2 * j - 1) / 3) % 3 ^ 3) else 0)) →
       ∀ muMax : Nat, (∀ r ∈ coprime3List_s18 (3 ^ 3), mu r ≤ muMax) →
         616128072 ≤ 1000000 * muMax ∧
         288206593 * (17 * prec) ≤ 1000000 * 25 * ((primalK3_a32Lo - prec) * muMax + (prec - primalK3_a2Hi))) ∧
    (RatPowBracket_s18 1 2 18 25 prec primalK4_a2Lo primalK4_a2Hi ∧
     RatPowBracket_s18 3 2 18 25 prec primalK4_a32Lo primalK4_a32Hi ∧
     ∀ (mu nu : Nat → Nat), (∀ r : Nat, r % 3 = 0 → mu r = 0) →
       (∀ j ∈ coprime3List_s18 (3 ^ 5),
         prec * (mu (j % 3 ^ 4) + nu j) + prec ≤
           primalK4_a2Lo * (mu ((2 * j) % 3 ^ 4) + nu ((2 * j) % 3 ^ 5)) +
           (if j % 3 = 2 then primalK4_a32Lo * mu (((2 * j - 1) / 3) % 3 ^ 4) else 0)) →
       ∀ muMax : Nat, (∀ r ∈ coprime3List_s18 (3 ^ 4), mu r ≤ muMax) →
         516026912 ≤ 1000000 * muMax ∧
         243519703 * (18 * prec) ≤ 1000000 * 25 * ((primalK4_a32Lo - prec) * muMax + (prec - primalK4_a2Hi))) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have h := primalK1_bounds_ok
    unfold checkPrimalCertSpec_s18 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h1⟩, h2⟩, _⟩, _⟩, _⟩, _⟩
    exact ⟨h1, h2⟩
  · have h := primalK1_bounds_ok
    unfold checkPrimalCertSpec_s18 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, h1⟩, h2⟩, _⟩, _⟩
    exact ⟨h1, h2⟩
  · intro mu nu hmu3 hdual muMax hmax
    exact checkPrimalCertSpec_extract_s18 1 2 5 1000000000000 primalK1_a2Lo primalK1_a2Hi primalK1_a32Lo primalK1_a32Hi
      45026364 20425849 primalK1_y primalK1_bounds_ok primalK1_ok mu nu hmu3 hdual muMax hmax
  · have h := primalK2_bounds_ok
    unfold checkPrimalCertSpec_s18 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h1⟩, h2⟩, _⟩, _⟩, _⟩, _⟩
    exact ⟨h1, h2⟩
  · have h := primalK2_bounds_ok
    unfold checkPrimalCertSpec_s18 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, h1⟩, h2⟩, _⟩, _⟩
    exact ⟨h1, h2⟩
  · intro mu nu hmu3 hdual muMax hmax
    exact checkPrimalCertSpec_extract_s18 2 3 5 1000000000000 primalK2_a2Lo primalK2_a2Hi primalK2_a32Lo primalK2_a32Hi
      313962730 144688790 primalK2_y primalK2_bounds_ok primalK2_ok mu nu hmu3 hdual muMax hmax
  · have h := primalK3_bounds_ok
    unfold checkPrimalCertSpec_s18 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h1⟩, h2⟩, _⟩, _⟩, _⟩, _⟩
    exact ⟨h1, h2⟩
  · have h := primalK3_bounds_ok
    unfold checkPrimalCertSpec_s18 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, h1⟩, h2⟩, _⟩, _⟩
    exact ⟨h1, h2⟩
  · intro mu nu hmu3 hdual muMax hmax
    exact checkPrimalCertSpec_extract_s18 3 17 25 1000000000000 primalK3_a2Lo primalK3_a2Hi primalK3_a32Lo primalK3_a32Hi
      616128072 288206593 primalK3_y primalK3_bounds_ok primalK3_ok mu nu hmu3 hdual muMax hmax
  · have h := primalK4_bounds_ok
    unfold checkPrimalCertSpec_s18 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h1⟩, h2⟩, _⟩, _⟩, _⟩, _⟩
    exact ⟨h1, h2⟩
  · have h := primalK4_bounds_ok
    unfold checkPrimalCertSpec_s18 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, h1⟩, h2⟩, _⟩, _⟩
    exact ⟨h1, h2⟩
  · intro mu nu hmu3 hdual muMax hmax
    exact checkPrimalCertSpec_extract_s18 4 18 25 1000000000000 primalK4_a2Lo primalK4_a2Hi primalK4_a32Lo primalK4_a32Hi
      516026912 243519703 primalK4_y primalK4_bounds_ok primalK4_ok mu nu hmu3 hdual muMax hmax

private theorem cw_conv_brackets_ok :
    (decide (1028113826 ^ 25 * 1 ^ 1 ≤ 1000000000 ^ 25 * 2 ^ 1) &&
     decide (1000000000 ^ 25 * 2 ^ 1 ≤ 1028113827 ^ 25 * 1 ^ 1) &&
     decide (1602139755 ^ 25 * 1 ^ 17 ≤ 1000000000 ^ 25 * 2 ^ 17) &&
     decide (1000000000 ^ 25 * 2 ^ 17 ≤ 1602139756 ^ 25 * 1 ^ 17) &&
     decide (25 * 1000000000 ≤ 25 * 1028113826) &&
     decide (25 * (1602139756 - 1000000000) < 16 * 1000000000) &&
     decide (25 * 1000000 < 288206593)) = true := by decide

/-- **`S18-KL-Obj0A-Thm1.2` (Note 0A-1 Repair — CW Integral Convergence Bound Blocks KL Bootstrap)**:
    At `x_0 = Y` for `β_CW = 16/25 = 0.64 → β = 17/25 = 0.68` (`ε = 1/25`), the dyadic CW integral
    telescoping upper bound satisfies `(1/ε) * 2^{-ε} ≤ 25` (and `25 * (2^{17/25} - 1) < 16`), which is
    strictly below the `K = 3, β = 17/25` bottom boundary loss `C_bot ≥ 288.206593` (`25 << 288.206593`).
    Hence `c_0 * I_CW - C_bot` is uniformly negative for `c_0 ≤ 1` and `[Y, X]` KL telescoping cannot
    bootstrap strictly above `β_CW`. -/
theorem cw_integral_convergence_blocks_kl_bootstrap :
    RatPowBracket_s18 2 1 1 25 1000000000 1028113826 1028113827 ∧
    RatPowBracket_s18 2 1 17 25 1000000000 1602139755 1602139756 ∧
    25 * 1000000000 ≤ 25 * 1028113826 ∧
    25 * (1602139756 - 1000000000) < 16 * 1000000000 ∧
    25 * 1000000 < 288206593 ∧
    (∀ (mu nu : Nat → Nat), (∀ r : Nat, r % 3 = 0 → mu r = 0) →
      (∀ j ∈ coprime3List_s18 (3 ^ 4),
        1000000000000 * (mu (j % 3 ^ 3) + nu j) + 1000000000000 ≤
          primalK3_a2Lo * (mu ((2 * j) % 3 ^ 3) + nu ((2 * j) % 3 ^ 4)) +
          (if j % 3 = 2 then primalK3_a32Lo * mu (((2 * j - 1) / 3) % 3 ^ 3) else 0)) →
      ∀ muMax : Nat, (∀ r ∈ coprime3List_s18 (3 ^ 3), mu r ≤ muMax) →
        25 * (17 * 1000000000000) < 25 * ((primalK3_a32Lo - 1000000000000) * muMax + (1000000000000 - primalK3_a2Hi))) := by
  have h := cw_conv_brackets_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  refine ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7, ?_⟩
  intro mu nu hmu3 hdual muMax hmax
  have hk3 := primal_cbot_bounds_K1_to_K4.2.2.1.2.2 mu nu hmu3 hdual muMax hmax
  have hmul : 25 * (1000000 * (17 * 1000000000000)) < 288206593 * (17 * 1000000000000) := by omega
  have hlt : 1000000 * (25 * (17 * 1000000000000)) <
      1000000 * (25 * ((primalK3_a32Lo - 1000000000000) * muMax + (1000000000000 - primalK3_a2Hi))) := by
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-! ## Section 3: `K = 6, d_max = 5` (`486`-State) CW Upgrade Past `0.60` (`S18-KL-Obj0B-Thm2.1`) -/

private inductive BTree_s18 (α : Type) where
  | empty : BTree_s18 α
  | leaf : α → BTree_s18 α
  | node : Nat → BTree_s18 α → BTree_s18 α → BTree_s18 α

private def btreeToList_s18 {α : Type} : BTree_s18 α → List α
  | .empty => []
  | .leaf x => [x]
  | .node _ l r => btreeToList_s18 l ++ btreeToList_s18 r

private def btreeWfLen_s18 {α : Type} : BTree_s18 α → Option Nat
  | .empty => some 0
  | .leaf _ => some 1
  | .node sz l r =>
    match btreeWfLen_s18 l, btreeWfLen_s18 r with
    | some nl, some nr => if sz == nl then some (nl + nr) else none
    | _, _ => none

private def btreeGet?_s18 {α : Type} : BTree_s18 α → Nat → Option α
  | .empty, _ => none
  | .leaf x, 0 => some x
  | .leaf _, _ + 1 => none
  | .node sz l r, i => if i < sz then btreeGet?_s18 l i else btreeGet?_s18 r (i - sz)

private def btreeGetD_s18 {α : Type} (t : BTree_s18 α) (i : Nat) (d : α) : α :=
  (btreeGet?_s18 t i).getD d

private theorem list_getElem?_getD_eq_getD_s18 {α : Type} :
    ∀ (xs : List α) (i : Nat) (d : α), (xs[i]?).getD d = xs.getD i d
  | [], _, _ => by simp [List.getD]
  | _ :: _, 0, _ => by simp [List.getD]
  | _ :: xs, i + 1, d => by
    simp only [List.getElem?_cons_succ, List.getD_cons_succ]
    exact list_getElem?_getD_eq_getD_s18 xs i d

private theorem btree_wfLen_spec_s18 {α : Type} (t : BTree_s18 α) :
    ∀ n : Nat, btreeWfLen_s18 t = some n →
      n = (btreeToList_s18 t).length ∧ (∀ i : Nat, btreeGet?_s18 t i = (btreeToList_s18 t)[i]?) := by
  induction t with
  | empty =>
    intro n hn
    simp [btreeWfLen_s18] at hn
    subst hn
    refine ⟨rfl, fun i => by simp [btreeGet?_s18, btreeToList_s18]⟩
  | leaf x =>
    intro n hn
    simp [btreeWfLen_s18] at hn
    subst hn
    refine ⟨rfl, fun i => by cases i <;> simp [btreeGet?_s18, btreeToList_s18]⟩
  | node sz l r ihl ihr =>
    intro n hn
    unfold btreeWfLen_s18 at hn
    cases hl : btreeWfLen_s18 l with
    | none => simp [hl] at hn
    | some nl =>
      cases hr : btreeWfLen_s18 r with
      | none => simp [hl, hr] at hn
      | some nr =>
        simp only [hl, hr] at hn
        by_cases hsz : (sz == nl) = true
        · simp only [hsz, ↓reduceIte, Option.some.injEq] at hn
          subst hn
          have hsz_eq : sz = nl := beq_iff_eq.mp hsz
          obtain ⟨hnl, hgl⟩ := ihl nl hl
          obtain ⟨hnr, hgr⟩ := ihr nr hr
          refine ⟨by simp [btreeToList_s18, hnl, hnr], fun i => ?_⟩
          simp only [btreeGet?_s18, btreeToList_s18, hsz_eq, hnl]
          rw [List.getElem?_append]
          by_cases hlt : i < (btreeToList_s18 l).length
          · simp only [hlt, ↓reduceIte]
            exact hgl i
          · simp only [hlt, ↓reduceIte]
            exact hgr (i - (btreeToList_s18 l).length)
        · simp [hsz] at hn

private def btreeMatches_s18 {α : Type} [BEq α] (t : BTree_s18 α) (xs : List α) : Bool :=
  (btreeWfLen_s18 t).isSome && (btreeToList_s18 t == xs)

private theorem btreeMatches_spec_s18 {α : Type} [BEq α] [LawfulBEq α]
    (t : BTree_s18 α) (xs : List α) (h : btreeMatches_s18 t xs = true) :
    (∀ i : Nat, btreeGet?_s18 t i = xs[i]?) ∧ (∀ (i : Nat) (d : α), btreeGetD_s18 t i d = xs.getD i d) := by
  unfold btreeMatches_s18 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  cases hw : btreeWfLen_s18 t with
  | none => simp [hw] at h
  | some n =>
    obtain ⟨_, hget⟩ := btree_wfLen_spec_s18 t n hw
    have hto : btreeToList_s18 t = xs := h.2
    refine ⟨fun i => by rw [hget i, hto], fun i d => ?_⟩
    unfold btreeGetD_s18
    rw [hget i, hto, list_getElem?_getD_eq_getD_s18]

private def checkLiftStep_s18 (K d : Nat) (prev cur : List Nat) : Bool :=
  cur.length == 2 * 3 ^ (K - 1 - d) &&
  (List.range cur.length).all fun i =>
    let r := invUnitIdx i
    let stride := 3 ^ (K - d)
    cur.getD i 0 ==
      Nat.min (prev.getD (unitIdx r) 0)
        (Nat.min (prev.getD (unitIdx (r + stride)) 0)
                 (prev.getD (unitIdx (r + 2 * stride)) 0))

private def checkLiftTable_s18 (c : CWCert) (tbl : List (List Nat)) : Bool :=
  1 <= c.K &&
  tbl.length == c.K &&
  (tbl.getD 0 [] == c.weights) &&
  (List.range (c.K - 1)).all fun d =>
    checkLiftStep_s18 c.K (d + 1) (tbl.getD d []) (tbl.getD (d + 1) [])

private def checkLiftStepBTree_s18 (K d : Nat) (prev cur : BTree_s18 Nat) (curLen : Nat) : Bool :=
  curLen == 2 * 3 ^ (K - 1 - d) &&
  (List.range curLen).all fun i =>
    let r := invUnitIdx i
    let stride := 3 ^ (K - d)
    btreeGetD_s18 cur i 0 ==
      Nat.min (btreeGetD_s18 prev (unitIdx r) 0)
        (Nat.min (btreeGetD_s18 prev (unitIdx (r + stride)) 0)
                 (btreeGetD_s18 prev (unitIdx (r + 2 * stride)) 0))

private theorem checkLiftStepBTree_eq_s18 (K d : Nat) (prev cur : List Nat)
    (prevT curT : BTree_s18 Nat)
    (hp : btreeMatches_s18 prevT prev = true)
    (hc : btreeMatches_s18 curT cur = true) :
    checkLiftStepBTree_s18 K d prevT curT cur.length = checkLiftStep_s18 K d prev cur := by
  have hp_g := (btreeMatches_spec_s18 prevT prev hp).2
  have hc_g := (btreeMatches_spec_s18 curT cur hc).2
  unfold checkLiftStepBTree_s18 checkLiftStep_s18
  congr 1
  congr 1; funext i
  dsimp only
  rw [hc_g i 0, hp_g (unitIdx (invUnitIdx i)) 0,
      hp_g (unitIdx (invUnitIdx i + 3 ^ (K - d))) 0,
      hp_g (unitIdx (invUnitIdx i + 2 * 3 ^ (K - d))) 0]

private def checkTreeEdgesBTree_s18 (K minM kappa bThresh prec : Nat)
    (uTree : BTree_s18 (Nat × Nat × Nat)) (tblTrees : List (BTree_s18 Nat))
    (r wR : Nat) : List MacroEdge → Nat → Bool
  | [], acc => wR * prec <= acc
  | e :: rest, acc =>
    if e.steps.isEmpty || e.steps.length >= K then false else
    match stepCheck K minM r e.steps with
    | none => false
    | some (sTot, d, _, rNext) =>
      let den := 3 ^ d
      let num := 2 ^ sTot
      match btreeGet?_s18 uTree e.uIdx with
      | none => false
      | some (uDen, uNum2, uVal) =>
        if uDen != den || uNum2 != num then false else
        if !(num - 1 <= kappa * (num - den) && num <= bThresh * den) then false else
        let mw := btreeGetD_s18 (tblTrees.getD d .empty) (unitIdx rNext) 0
        if mw == 0 then false else
        checkTreeEdgesBTree_s18 K minM kappa bThresh prec uTree tblTrees r wR rest (acc + mw * uVal)

private def checkTreeBTree_s18 (K minM kappa bThresh prec : Nat)
    (uTree : BTree_s18 (Nat × Nat × Nat)) (tblTrees : List (BTree_s18 Nat))
    (i : Nat) (edges : List MacroEdge) : Bool :=
  let r := invUnitIdx i
  let wR := btreeGetD_s18 (tblTrees.getD 0 .empty) i 0
  if edges.isEmpty || !noPrefixPairs (edges.map (·.steps)) then false else
  checkTreeEdgesBTree_s18 K minM kappa bThresh prec uTree tblTrees r wR edges 0

private def checkChunkBTree_s18 (K minM kappa bThresh prec : Nat)
    (uTree : BTree_s18 (Nat × Nat × Nat)) (tblTrees : List (BTree_s18 Nat))
    (k : Nat) (chunk : List (List MacroEdge)) : Bool :=
  chunk.length == 9 &&
  (List.range 9).all fun j =>
    checkTreeBTree_s18 K minM kappa bThresh prec uTree tblTrees (9 * k + j) (chunk.getD j [])

private def allChunksBTreeOk_s18 (K minM kappa bThresh prec : Nat)
    (uTree : BTree_s18 (Nat × Nat × Nat)) (tblTrees : List (BTree_s18 Nat)) :
    List (List (List MacroEdge)) → Nat → Bool
  | [], _ => true
  | ch :: rest, k =>
    checkChunkBTree_s18 K minM kappa bThresh prec uTree tblTrees k ch &&
    allChunksBTreeOk_s18 K minM kappa bThresh prec uTree tblTrees rest (k + 1)

private theorem allChunksBTreeOk_append_s18 (K minM kappa bThresh prec : Nat)
    (uTree : BTree_s18 (Nat × Nat × Nat)) (tblTrees : List (BTree_s18 Nat))
    (xs ys : List (List (List MacroEdge))) (k : Nat)
    (hx : allChunksBTreeOk_s18 K minM kappa bThresh prec uTree tblTrees xs k = true)
    (hy : allChunksBTreeOk_s18 K minM kappa bThresh prec uTree tblTrees ys (k + xs.length) = true) :
    allChunksBTreeOk_s18 K minM kappa bThresh prec uTree tblTrees (xs ++ ys) k = true := by
  induction xs generalizing k with
  | nil => simpa using hy
  | cons x xs ih =>
    simp only [List.cons_append, allChunksBTreeOk_s18, Bool.and_eq_true] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hy' : allChunksBTreeOk_s18 K minM kappa bThresh prec uTree tblTrees ys (k + 1 + xs.length) = true := by
      rwa [show k + 1 + xs.length = k + (x :: xs).length by simp [List.length_cons]; omega]
    exact ih (k + 1) hx.2 hy'

private theorem allChunksBTreeOk_nine_s18 (K minM kappa bThresh prec : Nat)
    (uTree : BTree_s18 (Nat × Nat × Nat)) (tblTrees : List (BTree_s18 Nat))
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 : List (List MacroEdge)) (k : Nat)
    (h0 : checkChunkBTree_s18 K minM kappa bThresh prec uTree tblTrees k c0 = true)
    (h1 : checkChunkBTree_s18 K minM kappa bThresh prec uTree tblTrees (k + 1) c1 = true)
    (h2 : checkChunkBTree_s18 K minM kappa bThresh prec uTree tblTrees (k + 2) c2 = true)
    (h3 : checkChunkBTree_s18 K minM kappa bThresh prec uTree tblTrees (k + 3) c3 = true)
    (h4 : checkChunkBTree_s18 K minM kappa bThresh prec uTree tblTrees (k + 4) c4 = true)
    (h5 : checkChunkBTree_s18 K minM kappa bThresh prec uTree tblTrees (k + 5) c5 = true)
    (h6 : checkChunkBTree_s18 K minM kappa bThresh prec uTree tblTrees (k + 6) c6 = true)
    (h7 : checkChunkBTree_s18 K minM kappa bThresh prec uTree tblTrees (k + 7) c7 = true)
    (h8 : checkChunkBTree_s18 K minM kappa bThresh prec uTree tblTrees (k + 8) c8 = true) :
    allChunksBTreeOk_s18 K minM kappa bThresh prec uTree tblTrees
      [c0, c1, c2, c3, c4, c5, c6, c7, c8] k = true := by
  rw [allChunksBTreeOk_s18, h0, Bool.true_and]
  rw [allChunksBTreeOk_s18, h1, Bool.true_and]
  rw [show k + 1 + 1 = k + 2 from by omega, allChunksBTreeOk_s18, h2, Bool.true_and]
  rw [show k + 2 + 1 = k + 3 from by omega, allChunksBTreeOk_s18, h3, Bool.true_and]
  rw [show k + 3 + 1 = k + 4 from by omega, allChunksBTreeOk_s18, h4, Bool.true_and]
  rw [show k + 4 + 1 = k + 5 from by omega, allChunksBTreeOk_s18, h5, Bool.true_and]
  rw [show k + 5 + 1 = k + 6 from by omega, allChunksBTreeOk_s18, h6, Bool.true_and]
  rw [show k + 6 + 1 = k + 7 from by omega, allChunksBTreeOk_s18, h7, Bool.true_and]
  rw [show k + 7 + 1 = k + 8 from by omega, allChunksBTreeOk_s18, h8, Bool.true_and]
  rfl

private theorem allChunksBTreeOk_sound_s18 (K minM kappa bThresh prec : Nat)
    (uTree : BTree_s18 (Nat × Nat × Nat)) (tblTrees : List (BTree_s18 Nat)) :
    ∀ (chunks : List (List (List MacroEdge))) (k0 k : Nat),
      allChunksBTreeOk_s18 K minM kappa bThresh prec uTree tblTrees chunks k0 = true →
      k < chunks.length →
      checkChunkBTree_s18 K minM kappa bThresh prec uTree tblTrees (k0 + k) (chunks.getD k []) = true := by
  intro chunks
  induction chunks with
  | nil => intro _ k _ hk; simp at hk
  | cons ch rest ih =>
    intro k0 k hall hk
    simp only [allChunksBTreeOk_s18, Bool.and_eq_true] at hall
    cases k with
    | zero => simpa using hall.1
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      have hrec := ih (k0 + 1) k' hall.2 hk'
      rwa [show k0 + 1 + k' = k0 + (k' + 1) by omega] at hrec

private theorem minLiftWGo_glb_spec_s18 (remMod rNext : Nat) (weights : List Nat) :
    ∀ l : Nat, (∀ j : Nat, j < l → 1 ≤ weights.getD (unitIdx (rNext + j * remMod)) 0) →
      ∀ acc : Nat,
        (1 ≤ acc →
          1 ≤ minLiftWGo remMod rNext weights l acc ∧
          minLiftWGo remMod rNext weights l acc ≤ acc ∧
          (∀ j : Nat, j < l → minLiftWGo remMod rNext weights l acc ≤ weights.getD (unitIdx (rNext + j * remMod)) 0) ∧
          (∀ x : Nat, x ≤ acc → (∀ j : Nat, j < l → x ≤ weights.getD (unitIdx (rNext + j * remMod)) 0) →
            x ≤ minLiftWGo remMod rNext weights l acc)) ∧
        (1 ≤ l → acc = 0 →
          1 ≤ minLiftWGo remMod rNext weights l acc ∧
          (∀ j : Nat, j < l → minLiftWGo remMod rNext weights l acc ≤ weights.getD (unitIdx (rNext + j * remMod)) 0) ∧
          (∀ x : Nat, (∀ j : Nat, j < l → x ≤ weights.getD (unitIdx (rNext + j * remMod)) 0) →
            x ≤ minLiftWGo remMod rNext weights l acc)) := by
  intro l
  induction l with
  | zero =>
    intro _ acc
    refine ⟨fun h => ⟨h, Nat.le_refl _, fun _ hj => by omega, fun x hx _ => hx⟩, fun hl => by omega⟩
  | succ l ih =>
    intro hw acc
    let w := weights.getD (unitIdx (rNext + l * remMod)) 0
    have hw_l : 1 ≤ w := hw l (by omega)
    have hw' : ∀ j : Nat, j < l → 1 ≤ weights.getD (unitIdx (rNext + j * remMod)) 0 :=
      fun j hj => hw j (by omega)
    let acc' := if acc == 0 then w else Nat.min acc w
    have hdef : minLiftWGo remMod rNext weights (l + 1) acc =
        minLiftWGo remMod rNext weights l acc' := rfl
    rw [hdef]
    constructor
    · intro hacc
      have hne : (acc == 0) = false := by simp; omega
      have hacc'_eq : acc' = Nat.min acc w := by dsimp [acc']; simp [hne]
      have hacc'_pos : 1 ≤ acc' := by rw [hacc'_eq]; exact Nat.le_min.mpr ⟨hacc, hw_l⟩
      have hih := (ih hw' acc').1 hacc'_pos
      refine ⟨hih.1, Nat.le_trans hih.2.1 (by rw [hacc'_eq]; exact Nat.min_le_left _ _), ?_, ?_⟩
      · intro j hj
        by_cases hjl : j < l
        · exact hih.2.2.1 j hjl
        · have hj_eq : j = l := by omega
          subst hj_eq
          exact Nat.le_trans hih.2.1 (by rw [hacc'_eq]; exact Nat.min_le_right _ _)
      · intro x hx hxj
        apply hih.2.2.2 x
        · rw [hacc'_eq]; exact Nat.le_min.mpr ⟨hx, hxj l (by omega)⟩
        · intro j hj; exact hxj j (by omega)
    · intro _ hacc0
      subst hacc0
      have hacc'_eq : acc' = w := rfl
      have hacc'_pos : 1 ≤ acc' := by rw [hacc'_eq]; exact hw_l
      have hih := (ih hw' acc').1 hacc'_pos
      refine ⟨hih.1, ?_, ?_⟩
      · intro j hj
        by_cases hjl : j < l
        · exact hih.2.2.1 j hjl
        · have hj_eq : j = l := by omega
          subst hj_eq
          change minLiftWGo remMod rNext weights j acc' ≤ acc'
          exact hih.2.1
      · intro x hxj
        apply hih.2.2.2 x
        · rw [hacc'_eq]; exact hxj l (by omega)
        · intro j hj; exact hxj j (by omega)

private theorem checkLiftTable_spec_s18 (c : CWCert) (tbl : List (List Nat))
    (hlift : checkLiftTable_s18 c tbl = true)
    (hw_len : c.weights.length = 2 * 3 ^ (c.K - 1))
    (hw_pos : ∀ j : Nat, j < c.weights.length → 1 ≤ c.weights.getD j 0) :
    ∀ d : Nat, d < c.K → ∀ rNext : Nat, rNext < 3 ^ (c.K - d) → rNext % 3 ≠ 0 →
      (tbl.getD d []).getD (unitIdx rNext) 0 =
        minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0 := by
  unfold checkLiftTable_s18 at hlift
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hlift
  rcases hlift with ⟨⟨⟨hK1, _htbl_len⟩, htbl0⟩, hsteps⟩
  have hchar : ∀ d : Nat, d < c.K → ∀ rNext : Nat, rNext < 3 ^ (c.K - d) → rNext % 3 ≠ 0 →
      (∀ j : Nat, j < 3 ^ d →
        (tbl.getD d []).getD (unitIdx rNext) 0 ≤ c.weights.getD (unitIdx (rNext + j * 3 ^ (c.K - d))) 0) ∧
      (∀ x : Nat,
        (∀ j : Nat, j < 3 ^ d → x ≤ c.weights.getD (unitIdx (rNext + j * 3 ^ (c.K - d))) 0) →
        x ≤ (tbl.getD d []).getD (unitIdx rNext) 0) := by
    intro d
    induction d with
    | zero =>
      intro _ rNext _ _
      rw [htbl0]
      simp only [Nat.sub_zero, Nat.pow_zero, Nat.zero_mul, Nat.add_zero]
      constructor
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp
      · intro x hx
        simpa using hx 0 (by decide)
    | succ d ih =>
      intro hd_lt rNext hr_lt hr3
      have hd_step := hsteps d (by omega)
      unfold checkLiftStep_s18 at hd_step
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hd_step
      rcases hd_step with ⟨hcur_len, hcur_all⟩
      have hi_lt : unitIdx rNext < (tbl.getD (d + 1) []).length := by
        rw [hcur_len]
        have hu := unitIdx_lt_bound (by omega : 1 ≤ c.K - (d + 1)) hr_lt hr3
        rwa [show c.K - (d + 1) - 1 = c.K - 1 - (d + 1) by omega] at hu
      have hcur_eq := hcur_all (unitIdx rNext) hi_lt
      rw [invUnitIdx_unitIdx hr3] at hcur_eq
      let stride := 3 ^ (c.K - (d + 1))
      have hK_split : c.K - d = (c.K - (d + 1)) + 1 := by omega
      have hpow_split : 3 ^ (c.K - d) = 3 * stride := by
        dsimp [stride]; rw [hK_split, Nat.pow_succ, Nat.mul_comm]
      have hdiv3_stride : 3 ∣ stride := by
        dsimp [stride]
        refine ⟨3 ^ (c.K - (d + 1) - 1), ?_⟩
        have hs1 : c.K - (d + 1) = (c.K - (d + 1) - 1) + 1 := by omega
        conv => lhs; rw [hs1, Nat.pow_succ, Nat.mul_comm]
      have hr_a : ∀ a : Nat, a < 3 →
          rNext + a * stride < 3 ^ (c.K - d) ∧ (rNext + a * stride) % 3 ≠ 0 := by
        intro a ha
        constructor
        · rw [hpow_split]
          have hlt : rNext < stride := hr_lt
          rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> omega
        · rcases hdiv3_stride with ⟨t, ht⟩
          rw [ht]
          have : a * (3 * t) = 3 * (a * t) := by ac_rfl
          rw [this, Nat.add_mul_mod_self_left]
          exact hr3
      have ih0 := ih (by omega) (rNext + 0 * stride) (hr_a 0 (by decide)).1 (hr_a 0 (by decide)).2
      have ih1 := ih (by omega) (rNext + 1 * stride) (hr_a 1 (by decide)).1 (hr_a 1 (by decide)).2
      have ih2 := ih (by omega) (rNext + 2 * stride) (hr_a 2 (by decide)).1 (hr_a 2 (by decide)).2
      simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at ih0 ih1 ih2
      rw [hcur_eq]
      constructor
      · intro j hj
        have hj3 : j % 3 < 3 := Nat.mod_lt j (by decide)
        have hjd : j / 3 < 3 ^ d := by
          have : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        have hj_eq : j = j % 3 + 3 * (j / 3) := by omega
        have hidx_eq : rNext + j * stride =
            (rNext + (j % 3) * stride) + (j / 3) * 3 ^ (c.K - d) := by
          rw [hpow_split]
          conv => lhs; rw [hj_eq, Nat.add_mul]
          ac_rfl
        rw [hidx_eq]
        rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h0 | h1 | h2
        · rw [h0, Nat.zero_mul, Nat.add_zero]
          exact Nat.le_trans (Nat.min_le_left _ _) (ih0.1 (j / 3) hjd)
        · rw [h1, Nat.one_mul]
          exact Nat.le_trans (Nat.min_le_right _ _)
            (Nat.le_trans (Nat.min_le_left _ _) (ih1.1 (j / 3) hjd))
        · rw [h2]
          exact Nat.le_trans (Nat.min_le_right _ _)
            (Nat.le_trans (Nat.min_le_right _ _) (ih2.1 (j / 3) hjd))
      · intro x hx
        have hle0 : x ≤ (tbl.getD d []).getD (unitIdx rNext) 0 := by
          apply ih0.2
          intro b hb
          have hidx_eq : rNext + b * 3 ^ (c.K - d) = rNext + (3 * b) * stride := by
            rw [hpow_split]; ac_rfl
          rw [hidx_eq]
          exact hx (3 * b) (by rw [Nat.pow_succ]; omega)
        have hle1 : x ≤ (tbl.getD d []).getD (unitIdx (rNext + stride)) 0 := by
          apply ih1.2
          intro b hb
          have hidx_eq : rNext + stride + b * 3 ^ (c.K - d) = rNext + (1 + 3 * b) * stride := by
            rw [hpow_split, Nat.add_mul, Nat.one_mul]; ac_rfl
          rw [hidx_eq]
          exact hx (1 + 3 * b) (by rw [Nat.pow_succ]; omega)
        have hle2 : x ≤ (tbl.getD d []).getD (unitIdx (rNext + 2 * stride)) 0 := by
          apply ih2.2
          intro b hb
          have hidx_eq : rNext + 2 * stride + b * 3 ^ (c.K - d) = rNext + (2 + 3 * b) * stride := by
            rw [hpow_split, Nat.add_mul]; ac_rfl
          rw [hidx_eq]
          exact hx (2 + 3 * b) (by rw [Nat.pow_succ]; omega)
        exact Nat.le_min.mpr ⟨hle0, Nat.le_min.mpr ⟨hle1, hle2⟩⟩
  intro d hd rNext hr_lt hr3
  have hw_visit : ∀ j : Nat, j < 3 ^ d → 1 ≤ c.weights.getD (unitIdx (rNext + j * 3 ^ (c.K - d))) 0 := by
    intro j hj
    apply hw_pos
    rw [hw_len]
    apply unitIdx_lt_bound hK1
    · have hpow_split : 3 ^ c.K = 3 ^ d * 3 ^ (c.K - d) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow_split]
      have h1 : (j + 1) * 3 ^ (c.K - d) ≤ 3 ^ d * 3 ^ (c.K - d) := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · have hsplit : 3 ^ (c.K - d) = 3 * 3 ^ (c.K - d - 1) := by
        conv => lhs; rw [show c.K - d = (c.K - d - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [hsplit]
      have : j * (3 * 3 ^ (c.K - d - 1)) = 3 * (j * 3 ^ (c.K - d - 1)) := by ac_rfl
      rw [this, Nat.add_mul_mod_self_left]
      exact hr3
  have hspec := (minLiftWGo_glb_spec_s18 (3 ^ (c.K - d)) rNext c.weights (3 ^ d) hw_visit 0).2
    (Nat.pow_pos (by decide)) rfl
  have hc := hchar d hd rNext hr_lt hr3
  exact Nat.le_antisymm (hspec.2.2 _ hc.1) (hc.2 _ hspec.2.1)

private theorem stepCheckGo_rNext_spec_s18 (K minM : Nat) :
    ∀ (steps : List Nat) (rCur curS curD curC sTot dTot cTot rNext : Nat),
      curD + steps.length < K →
      (1 ≤ steps.length ∨ (1 ≤ curD ∧ rCur < 3 ^ (K - curD) ∧ rCur % 3 ≠ 0)) →
      stepCheckGo K minM rCur curS curD curC steps = some (sTot, dTot, cTot, rNext) →
      dTot = curD + steps.length ∧ rNext < 3 ^ (K - dTot) ∧ rNext % 3 ≠ 0 := by
  intro steps
  induction steps with
  | nil =>
    intro rCur curS curD curC sTot dTot cTot rNext hK hcond hsc
    simp only [stepCheckGo, Option.some.injEq, Prod.mk.injEq] at hsc
    rcases hsc with ⟨rfl, rfl, rfl, rfl⟩
    rcases hcond with hlen | ⟨_, hlt, h3⟩
    · simp at hlen
    · exact ⟨by simp, hlt, h3⟩
  | cons s rest ih =>
    intro rCur curS curD curC sTot dTot cTot rNext hK _ hsc
    unfold stepCheckGo at hsc
    by_cases hs0 : s == 0
    · simp [hs0] at hsc
    · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hsc
      by_cases hcond : (3 ^ (curD + 1) < 2 ^ (curS + s) &&
          curC * 2 ^ s + 3 ^ curD < (2 ^ (curS + s) - 3 ^ (curD + 1)) * minM &&
          (rCur * 2 ^ s) % 3 == 1) = true
      · simp only [hcond, ↓reduceIte] at hsc
        let nxt := ((rCur * 2 ^ s - 1) / 3) % 3 ^ (K - (curD + 1))
        by_cases hnxt3 : (nxt % 3 != 0) = true
        · simp only [hnxt3, ↓reduceIte] at hsc
          have hnxt_mod3 : nxt % 3 ≠ 0 := by simpa using hnxt3
          have hnxt_lt : nxt < 3 ^ (K - (curD + 1)) := Nat.mod_lt _ (Nat.pow_pos (by decide))
          have hih := ih nxt (curS + s) (curD + 1) (curC * 2 ^ s + 3 ^ curD) sTot dTot cTot rNext
            (by simp only [List.length_cons] at hK; omega)
            (Or.inr ⟨by omega, hnxt_lt, hnxt_mod3⟩) hsc
          refine ⟨by simp only [List.length_cons]; omega, hih.2.1, hih.2.2⟩
        · simp [hnxt3] at hsc
      · simp [hcond] at hsc

private theorem checkTreeEdgesBTree_eq_s18 (c : CWCert) (tbl : List (List Nat))
    (uTree : BTree_s18 (Nat × Nat × Nat)) (tblTrees : List (BTree_s18 Nat))
    (hu_match : btreeMatches_s18 uTree c.uTable = true)
    (htbl_match : ∀ d : Nat, d < tbl.length → btreeMatches_s18 (tblTrees.getD d .empty) (tbl.getD d []) = true)
    (hlift : checkLiftTable_s18 c tbl = true)
    (hw_len : c.weights.length = 2 * 3 ^ (c.K - 1))
    (hw_pos : ∀ j : Nat, j < c.weights.length → 1 ≤ c.weights.getD j 0) :
    ∀ (r wR : Nat) (edges : List MacroEdge) (acc : Nat),
      checkTreeEdgesBTree_s18 c.K c.minM c.kappa c.bThresh c.prec uTree tblTrees r wR edges acc =
        checkTreeEdges c r wR edges acc := by
  have hu_get := (btreeMatches_spec_s18 uTree c.uTable hu_match).1
  have htbl_d : ∀ (d j : Nat), d < c.K → btreeGetD_s18 (tblTrees.getD d .empty) j 0 = (tbl.getD d []).getD j 0 := by
    intro d j hd
    have hlen_tbl : tbl.length = c.K := by
      unfold checkLiftTable_s18 at hlift
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlift
      exact hlift.1.1.2
    exact (btreeMatches_spec_s18 (tblTrees.getD d .empty) (tbl.getD d []) (htbl_match d (by omega))).2 j 0
  intro r wR edges
  induction edges with
  | nil => intro acc; rfl
  | cons e rest ih =>
    intro acc
    unfold checkTreeEdgesBTree_s18 checkTreeEdges
    by_cases he : (e.steps.isEmpty || e.steps.length >= c.K) = true
    · simp [he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      have he_len1 : 1 ≤ e.steps.length := by
        cases h : e.steps with
        | nil => exfalso; apply he; simp [h]
        | cons _ _ => simp
      have he_lenK : e.steps.length < c.K := by
        have hnot : ¬ (e.steps.length ≥ c.K) := fun h => he (by simp [h])
        omega
      cases hsc : stepCheck c.K c.minM r e.steps with
      | none => simp
      | some v =>
        rcases v with ⟨sTot, d, cTot, rNext⟩
        simp only []
        rw [hu_get e.uIdx]
        cases hu : c.uTable[e.uIdx]? with
        | none => simp
        | some uv =>
          rcases uv with ⟨uDen, uNum2, uVal⟩
          simp only []
          by_cases hmatch : (uDen != 3 ^ d || uNum2 != 2 ^ sTot) = true
          · simp [hmatch]
          · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
            by_cases hkb : (!(2 ^ sTot - 1 <= c.kappa * (2 ^ sTot - 3 ^ d) &&
                2 ^ sTot <= c.bThresh * 3 ^ d)) = true
            · simp [hkb]
            · simp only [hkb, Bool.false_eq_true, ↓reduceIte]
              have hrspec := stepCheckGo_rNext_spec_s18 c.K c.minM e.steps r 0 0 0 sTot d cTot rNext
                (by omega) (Or.inl he_len1) hsc
              have hd_lt : d < c.K := by omega
              rw [htbl_d d (unitIdx rNext) hd_lt]
              have hmw_eq : (tbl.getD d []).getD (unitIdx rNext) 0 =
                  minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0 :=
                checkLiftTable_spec_s18 c tbl hlift hw_len hw_pos d hd_lt rNext hrspec.2.1 hrspec.2.2
              rw [hmw_eq]
              by_cases hmw0 : (minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0 == 0) = true
              · simp [hmw0]
              · simp only [hmw0, Bool.false_eq_true, ↓reduceIte]
                exact ih (acc + minLiftWGo (3 ^ (c.K - d)) rNext c.weights (3 ^ d) 0 * uVal)

private theorem checkTreeBTree_eq_s18 (c : CWCert) (tbl : List (List Nat))
    (uTree : BTree_s18 (Nat × Nat × Nat)) (tblTrees : List (BTree_s18 Nat))
    (hu_match : btreeMatches_s18 uTree c.uTable = true)
    (htbl_match : ∀ d : Nat, d < tbl.length → btreeMatches_s18 (tblTrees.getD d .empty) (tbl.getD d []) = true)
    (hlift : checkLiftTable_s18 c tbl = true)
    (hw_len : c.weights.length = 2 * 3 ^ (c.K - 1))
    (hw_pos : ∀ j : Nat, j < c.weights.length → 1 ≤ c.weights.getD j 0)
    (i : Nat) (edges : List MacroEdge) :
    checkTreeBTree_s18 c.K c.minM c.kappa c.bThresh c.prec uTree tblTrees i edges = checkTree c i edges := by
  unfold checkTreeBTree_s18 checkTree
  have hK1 : 0 < tbl.length := by
    unfold checkLiftTable_s18 at hlift
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlift
    omega
  have h0_eq : btreeGetD_s18 (tblTrees.getD 0 .empty) i 0 = c.weights.getD i 0 := by
    have h0 := (btreeMatches_spec_s18 (tblTrees.getD 0 .empty) (tbl.getD 0 []) (htbl_match 0 hK1)).2 i 0
    have htbl0 : tbl.getD 0 [] = c.weights := by
      unfold checkLiftTable_s18 at hlift
      simp only [Bool.and_eq_true, beq_iff_eq] at hlift
      exact hlift.1.2
    rw [h0, htbl0]
  rw [h0_eq]
  by_cases h : (edges.isEmpty || !noPrefixPairs (edges.map (·.steps))) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact checkTreeEdgesBTree_eq_s18 c tbl uTree tblTrees hu_match htbl_match
      hlift hw_len hw_pos (invUnitIdx i) (c.weights.getD i 0) edges 0

private theorem cw_valid_of_btree_chunks_s18 (c : CWCert) (tbl : List (List Nat))
    (uTree : BTree_s18 (Nat × Nat × Nat)) (tblTrees : List (BTree_s18 Nat))
    (chunks : List (List (List MacroEdge)))
    (hK6 : c.K = 6) (hp : 1 ≤ c.p) (hq : 1 ≤ c.q) (hminM : 3 ≤ c.minM)
    (hkap : 1 ≤ c.kappa) (hbTh : 2 ≤ c.bThresh) (hprec : 1 ≤ c.prec)
    (hw_len486 : c.weights.length = 486)
    (hw_pos_b : c.weights.all (fun w => decide (1 ≤ w)) = true)
    (hu_ok : c.uTable.all (fun (den, num, uVal) =>
      1 <= den && den < num && 1 <= uVal &&
      uVal ^ c.q * num ^ c.p <= c.prec ^ c.q * den ^ c.p) = true)
    (hu_match : btreeMatches_s18 uTree c.uTable = true)
    (htbl_len6 : tbl.length = 6)
    (_htblTrees_len6 : tblTrees.length = 6)
    (htbl_match : (List.range 6).all (fun d => btreeMatches_s18 (tblTrees.getD d .empty) (tbl.getD d [])) = true)
    (htbl0 : tbl.getD 0 [] = c.weights)
    (hlift_steps : (List.range 5).all (fun d =>
      checkLiftStepBTree_s18 6 (d + 1) (tblTrees.getD d .empty) (tblTrees.getD (d + 1) .empty) (tbl.getD (d + 1) []).length) = true)
    (htrees : c.trees = chunks.flatten)
    (hchunks_spec : chunks.length = 54 ∧ chunks.all (fun ch => hasLen_s18 ch 9) = true)
    (hall_ok : allChunksBTreeOk_s18 c.K c.minM c.kappa c.bThresh c.prec uTree tblTrees chunks 0 = true) :
    isValidCW c = true := by
  have hw_len : c.weights.length = 2 * 3 ^ (c.K - 1) := by rw [hw_len486, hK6]
  have htbl_m : ∀ d : Nat, d < tbl.length → btreeMatches_s18 (tblTrees.getD d .empty) (tbl.getD d []) = true := by
    intro d hd
    rw [List.all_eq_true] at htbl_match
    exact htbl_match d (List.mem_range.mpr (by omega))
  have hlift : checkLiftTable_s18 c tbl = true := by
    unfold checkLiftTable_s18
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨by omega, by omega⟩, htbl0⟩, fun d hd => ?_⟩
    rw [List.all_eq_true] at hlift_steps
    have hs := hlift_steps d (List.mem_range.mpr (by omega))
    have hm1 := htbl_m d (by omega)
    have hm2 := htbl_m (d + 1) (by omega)
    rw [← checkLiftStepBTree_eq_s18 c.K (d + 1) (tbl.getD d []) (tbl.getD (d + 1) [])
      (tblTrees.getD d .empty) (tblTrees.getD (d + 1) .empty) hm1 hm2, hK6]
    exact hs
  have hchunks_len : chunks.length = 54 := hchunks_spec.1
  have hchunks_9 : ∀ ch ∈ chunks, ch.length = 9 := by
    intro ch hch
    have ha := List.all_eq_true.mp hchunks_spec.2 ch hch
    exact hasLen_eq_s18 ch 9 ha
  have ht_len : c.trees.length = 2 * 3 ^ (c.K - 1) := by
    rw [htrees, flatten_chunks_length_s18 chunks hchunks_9, hchunks_len, hK6]
  have hw_pos : ∀ j : Nat, j < c.weights.length → 1 ≤ c.weights.getD j 0 := by
    intro j hj
    exact decide_eq_true_eq.mp (list_all_getD_s18 c.weights (fun w => decide (1 ≤ w)) 0 hw_pos_b j hj)
  have htrees_ok : (List.range c.trees.length).all
      (fun i => checkTree c i (c.trees.getD i [])) = true := by
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range, ht_len, hK6] at hi
    change i < 2 * 3 ^ (6 - 1) at hi
    have hk : i / 9 < 54 := by omega
    have hj : i % 9 < 9 := Nat.mod_lt i (by decide)
    have hchunk_k := allChunksBTreeOk_sound_s18 c.K c.minM c.kappa c.bThresh c.prec uTree tblTrees
      chunks 0 (i / 9) hall_ok (by rw [hchunks_len]; exact hk)
    rw [Nat.zero_add] at hchunk_k
    unfold checkChunkBTree_s18 at hchunk_k
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchunk_k
    have hfast := hchunk_k.2 (i % 9) hj
    have hidx : 9 * (i / 9) + i % 9 = i := by omega
    rw [hidx] at hfast
    have hget : c.trees.getD i [] = (chunks.getD (i / 9) []).getD (i % 9) [] := by
      conv => lhs; rw [htrees, ← hidx]
      exact flatten_chunks_getD_eq_s18 chunks (i / 9) (i % 9) [] hchunks_9
        (by rw [hchunks_len]; exact hk) hj
    rw [hget, ← checkTreeBTree_eq_s18 c tbl uTree tblTrees hu_match htbl_m hlift hw_len hw_pos i _]
    exact hfast
  unfold isValidCW
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, hp⟩, hq⟩, hminM⟩, hkap⟩, hbTh⟩, hprec⟩, hw_len⟩, ht_len⟩, hw_pos_b⟩, hu_ok⟩, htrees_ok⟩

private theorem upward_macro_tree_of_cw_cert_s18 (c : CWCert) (hvalid : isValidCW c = true)
    (hK6 : c.K = 6) (hkap3 : c.kappa = 3)

    (hminM3 : c.minM = 3)
    {n_div : Nat} (hdiv : InEDiv n_div) :
    ∃ m0 c_num c_den : Nat, 3 ≤ m0 ∧ 1 ≤ c_num ∧ 1 ≤ c_den ∧
      ∀ Y x : Nat, m0 ≤ Y → 3 * Y ≤ 2 * x →
        ∃ xs : List Nat, xs.Nodup ∧ (∀ n ∈ xs, NeverBelowY Y n ∧ 1 ≤ n ∧ n ≤ x) ∧
          c_num * x ^ c.p ≤ c_den * xs.length ^ c.q * Y ^ c.p := by
  have hvalid' := hvalid
  unfold isValidCW at hvalid'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid'
  rcases hvalid' with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hp1⟩, hq1⟩, _⟩, _⟩, _⟩, _⟩, hw_len⟩, _⟩, hw_all⟩, _⟩, _⟩
  obtain ⟨m0, hm0, hloc⟩ := eDiv_all_scale_root_localization hdiv
  let wMax := c.weights.foldl Nat.max 1
  have hwMax_pos : 1 ≤ wMax := list_foldl_max_ge_init_s18 c.weights 1
  let K0 := wMax ^ c.q * (c.bThresh + c.kappa) ^ c.p
  have hK0_pos : 1 ≤ K0 :=
    Nat.mul_pos (Nat.pow_pos hwMax_pos) (Nat.pow_pos (by omega))
  refine ⟨m0, 2 ^ c.p, K0 * 3 ^ c.p, hm0, Nat.pow_pos (by decide),
    Nat.mul_pos hK0_pos (Nat.pow_pos (by decide)), ?_⟩
  intro Y x hY hx
  obtain ⟨a', _, ha'_le, _, ha'_mod4, ha'_min3, ha'_mod3, _, ha'_nb⟩ := hloc Y hY
  have ha'_odd : a' % 2 = 1 := by omega
  have ha'_le_x : a' ≤ x := by omega
  have h2a'_le : 2 * a' ≤ 3 * Y := by omega
  let B := x / a'
  have hB_pos : 1 ≤ B := by
    dsimp [B]
    by_cases h0 : x / a' = 0
    · have hdiv := Nat.div_add_mod x a'
      have hmod := Nat.mod_lt x (by omega : 0 < a')
      rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv
      omega
    · exact Nat.pos_of_ne_zero h0
  have hsound := cw_certificate_sound c hvalid Y B a' hB_pos (by omega)
    ha'_odd ha'_mod3 ha'_nb
  let xs := upMacroTreeBudget c a' B
  refine ⟨xs, hsound.1, fun z hz => ?_, ?_⟩
  · obtain ⟨hz_nb, hz_min, _, _, hz_le, _⟩ := hsound.2.1 z hz
    have hBa' : B * a' ≤ x := by
      dsimp [B]; exact Nat.div_mul_le_self x a'
    exact ⟨hz_nb, by omega, Nat.le_trans hz_le hBa'⟩
  · have hr_lt : a' % 3 ^ 6 < 3 ^ 6 := Nat.mod_lt a' (by decide)
    have hr3 : (a' % 3 ^ 6) % 3 ≠ 0 := by
      have hmod := mod_pow3_of_le_s18 (x := a') (by decide : 1 ≤ 6)
      simp only [Nat.pow_one] at hmod
      rw [hmod]
      exact ha'_mod3
    have hi_lt : unitIdx (a' % 3 ^ 6) < c.weights.length := by
      have h := unitIdx_lt_bound (by decide : 1 ≤ 6) hr_lt hr3
      change unitIdx (a' % 3 ^ 6) < 2 * 3 ^ (6 - 1) at h
      rw [hK6] at hw_len
      exact Nat.lt_of_lt_of_eq h hw_len.symm
    have hw_ge : 1 ≤ c.weights.getD (unitIdx (a' % 3 ^ 6)) 0 :=
      decide_eq_true_eq.mp (list_all_getD_s18 c.weights (fun w => decide (1 ≤ w)) 0 hw_all _ hi_lt)
    have hw_pow : 1 ≤ c.weights.getD (unitIdx (a' % 3 ^ 6)) 0 ^ c.q :=
      Nat.pow_pos hw_ge
    have hB_pow : (B + c.kappa) ^ c.p ≤ K0 * xs.length ^ c.q := by
      have h1 : (B + c.kappa) ^ c.p ≤
          c.weights.getD (unitIdx (a' % 3 ^ 6)) 0 ^ c.q * (B + c.kappa) ^ c.p :=
        Nat.le_mul_of_pos_left _ hw_pow
      have h2 := hsound.2.2
      rw [hK6] at h2
      exact Nat.le_trans h1 h2
    have hB3_pow : (B + 3) ^ c.p ≤ K0 * xs.length ^ c.q := by
      rw [hkap3] at hB_pow; exact hB_pow
    have hx_lt : x < (B + 1) * a' := by
      dsimp [B]
      have hdiv := Nat.div_add_mod x a'
      have hmod := Nat.mod_lt x (by omega : 0 < a')
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / a') a']
      omega
    have h2x_le : 2 * x ≤ (B + 3) * (3 * Y) := by
      have h1 : 2 * x ≤ 2 * ((B + 1) * a') := by omega
      have h2 : 2 * ((B + 1) * a') = (B + 1) * (2 * a') := by ac_rfl
      have h3 : (B + 1) * (2 * a') ≤ (B + 1) * (3 * Y) := Nat.mul_le_mul_left _ h2a'_le
      have h4 : (B + 1) * (3 * Y) ≤ (B + 3) * (3 * Y) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hpow_x : (2 * x) ^ c.p ≤ ((B + 3) * (3 * Y)) ^ c.p := Nat.pow_le_pow_left h2x_le c.p
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at hpow_x
    have hmul_b : (B + 3) ^ c.p * (3 ^ c.p * Y ^ c.p) ≤ (K0 * xs.length ^ c.q) * (3 ^ c.p * Y ^ c.p) :=
      Nat.mul_le_mul_right _ hB3_pow
    have hR : (K0 * xs.length ^ c.q) * (3 ^ c.p * Y ^ c.p) = (K0 * 3 ^ c.p) * xs.length ^ c.q * Y ^ c.p := by
      rw [← Nat.mul_assoc (K0 * xs.length ^ c.q) (3 ^ c.p) (Y ^ c.p),
        Nat.mul_right_comm K0 (xs.length ^ c.q) (3 ^ c.p)]
    rw [hR] at hmul_b
    exact Nat.le_trans hpow_x hmul_b

/-! ### Primary `K = 6, d_max = 5, p = 16, q = 25 (β_up = 16/25 = 0.6400)` CW Certificate -/

-- K=6, d_max=5, p=16, q=25, prec=2048, B_thresh=7282, kappa=3, K0_nat_bits=542
private def certK6_16_25_t0 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 32, MacroEdge.mk [10, 1, 3, 1] 46, MacroEdge.mk [10, 5] 24]
private def certK6_16_25_t1 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 31, MacroEdge.mk [9, 1, 3, 1] 45, MacroEdge.mk [9, 1, 3, 3, 1] 59, MacroEdge.mk [9, 1, 7] 37, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t2 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 30, MacroEdge.mk [8, 1, 3, 1] 44, MacroEdge.mk [8, 1, 3, 3, 1] 58, MacroEdge.mk [8, 1, 7] 36, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t3 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 1] 38, MacroEdge.mk [3, 2, 1, 3, 1] 52, MacroEdge.mk [3, 2, 1, 3, 3] 54, MacroEdge.mk [3, 2, 1, 3, 7] 58, MacroEdge.mk [3, 2, 1, 3, 9] 60, MacroEdge.mk [3, 2, 1, 7] 44, MacroEdge.mk [3, 2, 1, 9] 46, MacroEdge.mk [3, 2, 5] 30, MacroEdge.mk [3, 2, 7] 32, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8, 1] 32, MacroEdge.mk [3, 8, 3] 34, MacroEdge.mk [5, 1, 1] 27, MacroEdge.mk [5, 1, 5, 2, 1] 56, MacroEdge.mk [5, 1, 5, 2, 3] 58, MacroEdge.mk [5, 1, 5, 6] 48, MacroEdge.mk [5, 1, 5, 8] 50, MacroEdge.mk [5, 1, 7, 1] 45, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7, 1] 33, MacroEdge.mk [5, 7, 3, 1] 47, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1] 35, MacroEdge.mk [11, 3, 3] 37]
private def certK6_16_25_t4 : List MacroEdge := [MacroEdge.mk [4, 2, 2, 1] 40, MacroEdge.mk [4, 2, 2, 3, 1] 54, MacroEdge.mk [4, 2, 2, 3, 3] 56, MacroEdge.mk [4, 2, 2, 3, 7] 60, MacroEdge.mk [4, 2, 2, 7] 46, MacroEdge.mk [4, 2, 2, 9] 48, MacroEdge.mk [4, 2, 6] 32, MacroEdge.mk [4, 2, 8] 34, MacroEdge.mk [4, 4, 1] 29, MacroEdge.mk [4, 4, 5] 33, MacroEdge.mk [4, 4, 7, 1] 47, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1, 1, 1] 57, MacroEdge.mk [10, 2, 1, 1, 3] 59, MacroEdge.mk [10, 2, 1, 5] 49, MacroEdge.mk [10, 2, 5] 37, MacroEdge.mk [10, 6] 25, MacroEdge.mk [12, 1, 1, 1] 46]
private def certK6_16_25_t5 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 29, MacroEdge.mk [7, 1, 3, 1] 43, MacroEdge.mk [7, 1, 3, 3, 1] 57, MacroEdge.mk [7, 1, 3, 3, 3] 59, MacroEdge.mk [7, 1, 3, 7] 49, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 1, 9] 37, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3] 25]
private def certK6_16_25_t6 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 26, MacroEdge.mk [4, 1, 5, 2, 1] 55, MacroEdge.mk [4, 1, 5, 2, 3] 57, MacroEdge.mk [4, 1, 5, 2, 7] 61, MacroEdge.mk [4, 1, 5, 6] 47, MacroEdge.mk [4, 1, 5, 8] 49, MacroEdge.mk [4, 1, 7, 1] 44, MacroEdge.mk [4, 1, 7, 5] 48, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7, 1] 32, MacroEdge.mk [4, 7, 3, 1] 46, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1] 34, MacroEdge.mk [10, 3, 3] 36, MacroEdge.mk [14] 12]
private def certK6_16_25_t7 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3] 15, MacroEdge.mk [3, 7, 2, 1] 44, MacroEdge.mk [3, 7, 2, 3] 46, MacroEdge.mk [3, 7, 6] 36, MacroEdge.mk [3, 9, 1] 33, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13, 2, 1] 36]
private def certK6_16_25_t8 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3] 20, MacroEdge.mk [8, 7, 2, 1, 1] 61, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t9 : List MacroEdge := [MacroEdge.mk [3, 2, 2, 1] 39, MacroEdge.mk [3, 2, 2, 3, 1] 53, MacroEdge.mk [3, 2, 2, 3, 3] 55, MacroEdge.mk [3, 2, 2, 3, 7] 59, MacroEdge.mk [3, 2, 2, 3, 9] 61, MacroEdge.mk [3, 2, 2, 7] 45, MacroEdge.mk [3, 2, 2, 9] 47, MacroEdge.mk [3, 2, 6] 31, MacroEdge.mk [3, 2, 8] 33, MacroEdge.mk [3, 4, 1] 28, MacroEdge.mk [3, 4, 5] 32, MacroEdge.mk [3, 4, 7, 1] 46, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1, 1, 1] 56, MacroEdge.mk [9, 2, 1, 1, 3] 58, MacroEdge.mk [9, 2, 1, 1, 7] 62, MacroEdge.mk [9, 2, 1, 5] 48, MacroEdge.mk [9, 2, 1, 7] 50, MacroEdge.mk [9, 2, 5] 36, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1, 1, 1] 45, MacroEdge.mk [11, 1, 1, 5] 49, MacroEdge.mk [11, 5] 25]
private def certK6_16_25_t10 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 28, MacroEdge.mk [6, 1, 3, 1] 42, MacroEdge.mk [6, 1, 3, 3, 1] 56, MacroEdge.mk [6, 1, 3, 3, 3] 58, MacroEdge.mk [6, 1, 3, 7] 48, MacroEdge.mk [6, 1, 3, 9] 50, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 1, 9] 36, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3] 24]
private def certK6_16_25_t11 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 34, MacroEdge.mk [11, 2, 3] 36, MacroEdge.mk [13, 1] 23]
private def certK6_16_25_t12 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 2, 1] 39, MacroEdge.mk [4, 1, 2, 5] 43, MacroEdge.mk [4, 1, 2, 7, 1] 57, MacroEdge.mk [4, 1, 6] 31, MacroEdge.mk [4, 1, 8, 1] 45, MacroEdge.mk [4, 1, 8, 3, 1] 59, MacroEdge.mk [4, 3, 1, 1, 1] 52, MacroEdge.mk [4, 3, 1, 1, 3] 54, MacroEdge.mk [4, 3, 1, 1, 7] 58, MacroEdge.mk [4, 3, 1, 5] 44, MacroEdge.mk [4, 3, 1, 7] 46, MacroEdge.mk [4, 3, 5] 32, MacroEdge.mk [4, 3, 7, 1] 46, MacroEdge.mk [4, 3, 7, 3] 48, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9, 1] 34, MacroEdge.mk [4, 9, 3] 36, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8, MacroEdge.mk [14] 12]
private def certK6_16_25_t13 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1, 2, 1] 56, MacroEdge.mk [3, 7, 1, 2, 3] 58, MacroEdge.mk [3, 7, 1, 2, 7] 62, MacroEdge.mk [3, 7, 1, 6] 48, MacroEdge.mk [3, 7, 1, 8] 50, MacroEdge.mk [3, 7, 3, 1] 45, MacroEdge.mk [3, 7, 3, 5] 49, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3, 1] 33, MacroEdge.mk [9, 3, 3] 35, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t14 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 35, MacroEdge.mk [14, 1, 1, 1] 48]
private def certK6_16_25_t15 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3] 17, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9, 1] 35, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t16 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1, 1] 42, MacroEdge.mk [6, 3, 1, 3] 44, MacroEdge.mk [6, 3, 1, 7] 48, MacroEdge.mk [6, 3, 5] 34, MacroEdge.mk [6, 3, 7] 36, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9, 1] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t17 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3] 19, MacroEdge.mk [7, 7, 2, 1, 1] 60, MacroEdge.mk [7, 9, 1, 1] 49, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t18 : List MacroEdge := [MacroEdge.mk [2, 2, 2, 1] 38, MacroEdge.mk [2, 2, 2, 3, 1] 52, MacroEdge.mk [2, 2, 2, 3, 3] 54, MacroEdge.mk [2, 2, 2, 3, 7] 58, MacroEdge.mk [2, 2, 2, 3, 9] 60, MacroEdge.mk [2, 2, 2, 7] 44, MacroEdge.mk [2, 2, 2, 9] 46, MacroEdge.mk [2, 2, 6] 30, MacroEdge.mk [2, 2, 8] 32, MacroEdge.mk [2, 4, 1] 27, MacroEdge.mk [2, 4, 5, 2, 1] 56, MacroEdge.mk [2, 4, 5, 2, 3] 58, MacroEdge.mk [2, 4, 5, 6] 48, MacroEdge.mk [2, 4, 5, 8] 50, MacroEdge.mk [2, 4, 7, 1] 45, MacroEdge.mk [2, 8] 19, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 1, 1] 55, MacroEdge.mk [8, 2, 1, 1, 3] 57, MacroEdge.mk [8, 2, 1, 1, 7] 61, MacroEdge.mk [8, 2, 1, 5] 47, MacroEdge.mk [8, 2, 1, 7] 49, MacroEdge.mk [8, 2, 5] 35, MacroEdge.mk [8, 2, 7, 1] 49, MacroEdge.mk [8, 6] 23, MacroEdge.mk [8, 8] 25, MacroEdge.mk [10, 1, 1, 1] 44, MacroEdge.mk [10, 1, 1, 5] 48, MacroEdge.mk [10, 1, 5] 36, MacroEdge.mk [10, 5] 24, MacroEdge.mk [14] 12]
private def certK6_16_25_t19 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 30, MacroEdge.mk [7, 2, 3] 32, MacroEdge.mk [7, 2, 7] 36, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 5] 23, MacroEdge.mk [13] 11]
private def certK6_16_25_t20 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 1] 41, MacroEdge.mk [6, 2, 1, 3, 1] 55, MacroEdge.mk [6, 2, 1, 3, 5] 59, MacroEdge.mk [6, 2, 1, 7] 47, MacroEdge.mk [6, 2, 1, 9, 1] 61, MacroEdge.mk [6, 2, 5] 33, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8, 1] 35, MacroEdge.mk [8, 1, 1] 30, MacroEdge.mk [8, 1, 5] 34, MacroEdge.mk [8, 1, 7, 1, 1] 60, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7, 1] 36, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t21 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 27, MacroEdge.mk [5, 1, 3, 1] 41, MacroEdge.mk [5, 1, 3, 3, 1] 55, MacroEdge.mk [5, 1, 3, 3, 3] 57, MacroEdge.mk [5, 1, 3, 7] 47, MacroEdge.mk [5, 1, 3, 9] 49, MacroEdge.mk [5, 1, 7] 33, MacroEdge.mk [5, 1, 9] 35, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3] 23]
private def certK6_16_25_t22 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 33, MacroEdge.mk [10, 2, 3] 35, MacroEdge.mk [10, 6] 25, MacroEdge.mk [12, 1] 22]
private def certK6_16_25_t23 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 28, MacroEdge.mk [5, 2, 3, 1] 42, MacroEdge.mk [5, 2, 3, 3] 44, MacroEdge.mk [5, 2, 3, 7] 48, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 2, 9] 36, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1] 35, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3, 1] 37]
private def certK6_16_25_t24 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 5, 2, 1] 43, MacroEdge.mk [4, 5, 2, 3, 1] 57, MacroEdge.mk [4, 5, 2, 3, 5] 61, MacroEdge.mk [4, 5, 6] 35, MacroEdge.mk [4, 5, 8] 37, MacroEdge.mk [4, 7, 1] 32, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 2, 1] 45, MacroEdge.mk [10, 1, 2, 3, 1] 59, MacroEdge.mk [10, 1, 6] 37, MacroEdge.mk [10, 3, 1] 34, MacroEdge.mk [14] 12]
private def certK6_16_25_t25 : List MacroEdge := [MacroEdge.mk [3, 1, 2, 1] 38, MacroEdge.mk [3, 1, 2, 5] 42, MacroEdge.mk [3, 1, 2, 7, 1] 56, MacroEdge.mk [3, 1, 2, 7, 5] 60, MacroEdge.mk [3, 1, 6] 30, MacroEdge.mk [3, 1, 8, 1] 44, MacroEdge.mk [3, 1, 8, 3, 1] 58, MacroEdge.mk [3, 3, 1, 1, 1] 51, MacroEdge.mk [3, 3, 1, 1, 3] 53, MacroEdge.mk [3, 3, 1, 1, 7] 57, MacroEdge.mk [3, 3, 1, 1, 9] 59, MacroEdge.mk [3, 3, 1, 5] 43, MacroEdge.mk [3, 3, 1, 7] 45, MacroEdge.mk [3, 3, 5] 31, MacroEdge.mk [3, 3, 7, 1] 45, MacroEdge.mk [3, 3, 7, 3] 47, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9, 1] 33, MacroEdge.mk [3, 9, 3] 35, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK6_16_25_t26 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3, 1] 32, MacroEdge.mk [8, 3, 3] 34, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t27 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 33, MacroEdge.mk [11, 1, 3] 35]
private def certK6_16_25_t28 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 27, MacroEdge.mk [4, 2, 5, 2, 1] 56, MacroEdge.mk [4, 2, 5, 2, 5] 60, MacroEdge.mk [4, 2, 5, 6] 48, MacroEdge.mk [4, 2, 5, 8, 1] 62, MacroEdge.mk [4, 2, 7, 1, 1] 57, MacroEdge.mk [4, 2, 7, 1, 5] 61, MacroEdge.mk [4, 2, 7, 5] 49, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8, 1, 2, 1] 58, MacroEdge.mk [4, 8, 1, 2, 5] 62, MacroEdge.mk [4, 8, 3, 1, 1] 59, MacroEdge.mk [6, 1, 1, 1] 40, MacroEdge.mk [6, 1, 1, 3] 42, MacroEdge.mk [6, 1, 1, 7] 46, MacroEdge.mk [6, 1, 1, 9, 1] 60, MacroEdge.mk [6, 1, 5] 32, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1] 34, MacroEdge.mk [6, 7, 3] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3] 24]
private def certK6_16_25_t29 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 34, MacroEdge.mk [13, 1, 1, 1] 47]
private def certK6_16_25_t30 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3] 16, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9, 1, 1] 46, MacroEdge.mk [4, 9, 1, 3, 1] 60, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_16_25_t31 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7] 19, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3] 21, MacroEdge.mk [13] 11]
private def certK6_16_25_t32 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK6_16_25_t33 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1, 1] 41, MacroEdge.mk [5, 3, 1, 3] 43, MacroEdge.mk [5, 3, 1, 7] 47, MacroEdge.mk [5, 3, 5] 33, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9, 1] 35, MacroEdge.mk [5, 9, 3] 37, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t34 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3] 18, MacroEdge.mk [6, 7, 2, 1, 1] 59, MacroEdge.mk [6, 9, 1, 1] 48, MacroEdge.mk [10, 2, 2, 1, 1] 58, MacroEdge.mk [10, 2, 2, 1, 3] 60, MacroEdge.mk [10, 2, 2, 5] 50, MacroEdge.mk [10, 4, 1, 1] 47, MacroEdge.mk [12] 10]
private def certK6_16_25_t35 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 2, 1] 42, MacroEdge.mk [7, 1, 2, 3, 1] 56, MacroEdge.mk [7, 1, 2, 3, 3] 58, MacroEdge.mk [7, 1, 2, 3, 7] 62, MacroEdge.mk [7, 1, 2, 7] 48, MacroEdge.mk [7, 1, 2, 9] 50, MacroEdge.mk [7, 1, 6] 34, MacroEdge.mk [7, 1, 8] 36, MacroEdge.mk [7, 3, 1] 31, MacroEdge.mk [7, 3, 5] 35, MacroEdge.mk [7, 3, 7, 1] 49, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9, 1] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t36 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 2, 1] 56, MacroEdge.mk [8, 2, 1, 2, 5] 60, MacroEdge.mk [8, 2, 1, 6] 48, MacroEdge.mk [8, 2, 3, 1, 1] 57, MacroEdge.mk [8, 2, 3, 1, 5] 61, MacroEdge.mk [8, 2, 3, 5] 49, MacroEdge.mk [8, 2, 7] 37, MacroEdge.mk [8, 6] 23, MacroEdge.mk [8, 8] 25, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 5, 2, 1, 1] 61]
private def certK6_16_25_t37 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 1, 1] 54, MacroEdge.mk [7, 2, 1, 1, 3] 56, MacroEdge.mk [7, 2, 1, 1, 7] 60, MacroEdge.mk [7, 2, 1, 5] 46, MacroEdge.mk [7, 2, 1, 7] 48, MacroEdge.mk [7, 2, 5] 34, MacroEdge.mk [7, 2, 7, 1] 48, MacroEdge.mk [7, 2, 7, 3] 50, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1, 1, 1] 43, MacroEdge.mk [9, 1, 1, 5] 47, MacroEdge.mk [9, 1, 5] 35, MacroEdge.mk [9, 1, 7, 1] 49, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t38 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 29, MacroEdge.mk [6, 2, 3] 31, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7, 1, 1] 48, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t39 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 26, MacroEdge.mk [3, 2, 3, 1, 1] 52, MacroEdge.mk [3, 2, 3, 1, 3] 54, MacroEdge.mk [3, 2, 3, 1, 7] 58, MacroEdge.mk [3, 2, 3, 1, 9] 60, MacroEdge.mk [3, 2, 3, 5] 44, MacroEdge.mk [3, 2, 3, 7] 46, MacroEdge.mk [3, 2, 7] 32, MacroEdge.mk [3, 2, 9, 1] 46, MacroEdge.mk [3, 2, 9, 3] 48, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 5, 2, 1] 44, MacroEdge.mk [5, 5, 2, 5] 48, MacroEdge.mk [5, 5, 6] 36, MacroEdge.mk [5, 7, 1, 1, 1] 57, MacroEdge.mk [5, 7, 1, 1, 3] 59, MacroEdge.mk [5, 7, 1, 5] 49, MacroEdge.mk [5, 7, 5] 37, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 2, 1, 1] 58, MacroEdge.mk [11, 3, 1, 1, 1] 59]
private def certK6_16_25_t40 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22]
private def certK6_16_25_t41 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 1] 40, MacroEdge.mk [5, 2, 1, 3, 1] 54, MacroEdge.mk [5, 2, 1, 3, 5] 58, MacroEdge.mk [5, 2, 1, 3, 7] 60, MacroEdge.mk [5, 2, 1, 7] 46, MacroEdge.mk [5, 2, 1, 9, 1] 60, MacroEdge.mk [5, 2, 5] 32, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8, 1] 34, MacroEdge.mk [5, 8, 3] 36, MacroEdge.mk [7, 1, 1] 29, MacroEdge.mk [7, 1, 5, 2, 1] 58, MacroEdge.mk [7, 1, 5, 2, 5] 62, MacroEdge.mk [7, 1, 5, 6] 50, MacroEdge.mk [7, 1, 7, 1, 1] 59, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1] 35, MacroEdge.mk [7, 7, 3, 1, 1] 61, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3, 1] 37]
private def certK6_16_25_t42 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 26, MacroEdge.mk [4, 1, 3, 1] 40, MacroEdge.mk [4, 1, 3, 3, 1] 54, MacroEdge.mk [4, 1, 3, 3, 3] 56, MacroEdge.mk [4, 1, 3, 3, 7] 60, MacroEdge.mk [4, 1, 3, 7] 46, MacroEdge.mk [4, 1, 3, 9] 48, MacroEdge.mk [4, 1, 7] 32, MacroEdge.mk [4, 1, 9] 34, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7] 20, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3] 22]
private def certK6_16_25_t43 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1] 27, MacroEdge.mk [3, 3, 3] 29, MacroEdge.mk [3, 3, 7, 2, 1] 58, MacroEdge.mk [3, 3, 9, 1, 1] 59, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9] 21, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13, 2, 1] 36]
private def certK6_16_25_t44 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3, 1, 1] 44, MacroEdge.mk [8, 3, 1, 3, 1] 58, MacroEdge.mk [8, 3, 1, 3, 3] 60, MacroEdge.mk [8, 3, 1, 7] 50, MacroEdge.mk [8, 3, 5] 36, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t45 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 32, MacroEdge.mk [9, 2, 3] 34, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1] 21]
private def certK6_16_25_t46 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 27, MacroEdge.mk [4, 2, 3, 1] 41, MacroEdge.mk [4, 2, 3, 3] 43, MacroEdge.mk [4, 2, 3, 7] 47, MacroEdge.mk [4, 2, 7] 33, MacroEdge.mk [4, 2, 9] 35, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 5, 2, 1] 45, MacroEdge.mk [6, 5, 2, 3, 1] 59, MacroEdge.mk [6, 5, 2, 3, 3] 61, MacroEdge.mk [6, 5, 6] 37, MacroEdge.mk [6, 7, 1] 34, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3, 1] 36]
private def certK6_16_25_t47 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1, 1] 35, MacroEdge.mk [13, 1, 3] 37]
private def certK6_16_25_t48 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1] 28, MacroEdge.mk [4, 3, 3, 1] 42, MacroEdge.mk [4, 3, 3, 3, 1] 56, MacroEdge.mk [4, 3, 3, 3, 3] 58, MacroEdge.mk [4, 3, 3, 7] 48, MacroEdge.mk [4, 3, 7] 34, MacroEdge.mk [4, 3, 9] 36, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9] 22, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8, MacroEdge.mk [14] 12]
private def certK6_16_25_t49 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5, 2, 1] 42, MacroEdge.mk [3, 5, 2, 3, 1] 56, MacroEdge.mk [3, 5, 2, 3, 5] 60, MacroEdge.mk [3, 5, 2, 7] 48, MacroEdge.mk [3, 5, 2, 9, 1] 62, MacroEdge.mk [3, 5, 6] 34, MacroEdge.mk [3, 5, 8] 36, MacroEdge.mk [3, 7, 1] 31, MacroEdge.mk [3, 7, 5] 35, MacroEdge.mk [3, 7, 7, 1, 1] 61, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 2, 1] 44, MacroEdge.mk [9, 1, 2, 3, 1] 58, MacroEdge.mk [9, 1, 2, 3, 5] 62, MacroEdge.mk [9, 1, 2, 7] 50, MacroEdge.mk [9, 1, 6] 36, MacroEdge.mk [9, 3, 1] 33, MacroEdge.mk [9, 3, 5] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t50 : List MacroEdge := [MacroEdge.mk [2, 3, 1, 1] 38, MacroEdge.mk [2, 3, 1, 5] 42, MacroEdge.mk [2, 3, 1, 7] 44, MacroEdge.mk [2, 3, 5] 30, MacroEdge.mk [2, 3, 7, 1] 44, MacroEdge.mk [2, 3, 7, 3] 46, MacroEdge.mk [2, 7] 18, MacroEdge.mk [2, 9, 1] 32, MacroEdge.mk [2, 9, 3, 1] 46, MacroEdge.mk [2, 9, 3, 3, 1] 60, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t51 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1] 29, MacroEdge.mk [5, 3, 3] 31, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9] 23, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t52 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1] 30, MacroEdge.mk [6, 3, 3, 1] 44, MacroEdge.mk [6, 3, 3, 3, 1] 58, MacroEdge.mk [6, 3, 3, 3, 5] 62, MacroEdge.mk [6, 3, 7] 36, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9] 24, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t53 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1] 31, MacroEdge.mk [7, 3, 3] 33, MacroEdge.mk [7, 3, 7] 37, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9] 25, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t54 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 32, MacroEdge.mk [10, 1, 3] 34, MacroEdge.mk [10, 5] 24]
private def certK6_16_25_t55 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 31, MacroEdge.mk [9, 1, 3, 1, 1] 57, MacroEdge.mk [9, 1, 3, 1, 3] 59, MacroEdge.mk [9, 1, 3, 5] 49, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t56 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 30, MacroEdge.mk [8, 1, 3] 32, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t57 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 26, MacroEdge.mk [3, 2, 5, 2, 1] 55, MacroEdge.mk [3, 2, 5, 2, 5] 59, MacroEdge.mk [3, 2, 5, 2, 7] 61, MacroEdge.mk [3, 2, 5, 6] 47, MacroEdge.mk [3, 2, 5, 8, 1] 61, MacroEdge.mk [3, 2, 7, 1, 1] 56, MacroEdge.mk [3, 2, 7, 1, 5] 60, MacroEdge.mk [3, 2, 7, 5] 48, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8, 1, 2, 1] 57, MacroEdge.mk [3, 8, 1, 2, 5] 61, MacroEdge.mk [3, 8, 1, 6] 49, MacroEdge.mk [3, 8, 3, 1, 1] 58, MacroEdge.mk [5, 1, 1, 1] 39, MacroEdge.mk [5, 1, 1, 3] 41, MacroEdge.mk [5, 1, 1, 7] 45, MacroEdge.mk [5, 1, 1, 9, 1] 59, MacroEdge.mk [5, 1, 5] 31, MacroEdge.mk [5, 1, 7] 33, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7, 1] 33, MacroEdge.mk [5, 7, 3] 35, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1] 35, MacroEdge.mk [11, 3, 3] 37]
private def certK6_16_25_t58 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 33, MacroEdge.mk [10, 2, 5] 37, MacroEdge.mk [12, 1, 1, 1] 46, MacroEdge.mk [12, 1, 1, 3, 1] 60]
private def certK6_16_25_t59 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1, 2, 1] 54, MacroEdge.mk [7, 1, 1, 2, 5] 58, MacroEdge.mk [7, 1, 1, 2, 7] 60, MacroEdge.mk [7, 1, 1, 6] 46, MacroEdge.mk [7, 1, 1, 8, 1] 60, MacroEdge.mk [7, 1, 3, 1, 1] 55, MacroEdge.mk [7, 1, 3, 1, 5] 59, MacroEdge.mk [7, 1, 3, 1, 7] 61, MacroEdge.mk [7, 1, 3, 5] 47, MacroEdge.mk [7, 1, 3, 7, 1] 61, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 1, 9] 37, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3] 25]
private def certK6_16_25_t60 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 1] 38, MacroEdge.mk [4, 1, 1, 5] 42, MacroEdge.mk [4, 1, 1, 7, 1] 56, MacroEdge.mk [4, 1, 1, 7, 3] 58, MacroEdge.mk [4, 1, 5] 30, MacroEdge.mk [4, 1, 7, 1] 44, MacroEdge.mk [4, 1, 7, 3, 1] 58, MacroEdge.mk [4, 1, 7, 3, 3] 60, MacroEdge.mk [4, 1, 7, 7] 50, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7] 20, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1] 34, MacroEdge.mk [10, 3, 3, 1, 1] 60, MacroEdge.mk [14] 12]
private def certK6_16_25_t61 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3] 15, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9, 1, 1] 45, MacroEdge.mk [3, 9, 1, 3, 1] 59, MacroEdge.mk [3, 9, 5] 37, MacroEdge.mk [7, 2, 2, 1] 43, MacroEdge.mk [7, 2, 2, 3, 1] 57, MacroEdge.mk [7, 2, 2, 3, 3] 59, MacroEdge.mk [7, 2, 2, 7] 49, MacroEdge.mk [7, 2, 6] 35, MacroEdge.mk [7, 2, 8] 37, MacroEdge.mk [7, 4, 1] 32, MacroEdge.mk [7, 4, 5] 36, MacroEdge.mk [9] 7, MacroEdge.mk [13, 2, 1, 1, 1] 60]
private def certK6_16_25_t62 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3] 20, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t63 : List MacroEdge := [MacroEdge.mk [3, 2, 2, 1, 1] 51, MacroEdge.mk [3, 2, 2, 1, 3] 53, MacroEdge.mk [3, 2, 2, 1, 7] 57, MacroEdge.mk [3, 2, 2, 1, 9] 59, MacroEdge.mk [3, 2, 2, 5] 43, MacroEdge.mk [3, 2, 2, 7] 45, MacroEdge.mk [3, 2, 6] 31, MacroEdge.mk [3, 2, 8, 1] 45, MacroEdge.mk [3, 2, 8, 3] 47, MacroEdge.mk [3, 4, 1, 1] 40, MacroEdge.mk [3, 4, 1, 5] 44, MacroEdge.mk [3, 4, 1, 7, 1] 58, MacroEdge.mk [3, 4, 1, 7, 5] 62, MacroEdge.mk [3, 4, 5] 32, MacroEdge.mk [3, 4, 7, 1] 46, MacroEdge.mk [3, 4, 7, 3, 1] 60, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1, 1] 44, MacroEdge.mk [9, 2, 1, 3, 1] 58, MacroEdge.mk [9, 2, 1, 3, 5] 62, MacroEdge.mk [9, 2, 5] 36, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1, 1] 33]
private def certK6_16_25_t64 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 28, MacroEdge.mk [6, 1, 3] 30, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 1, 9, 1, 1] 60, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3] 24]
private def certK6_16_25_t65 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23]
private def certK6_16_25_t66 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1, 1] 40, MacroEdge.mk [4, 3, 1, 3] 42, MacroEdge.mk [4, 3, 1, 7] 46, MacroEdge.mk [4, 3, 5] 32, MacroEdge.mk [4, 3, 7] 34, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9, 1] 34, MacroEdge.mk [4, 9, 3] 36, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_16_25_t67 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1] 31, MacroEdge.mk [3, 7, 3] 33, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3] 21, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t68 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 2, 1, 1] 54, MacroEdge.mk [6, 2, 2, 1, 3] 56, MacroEdge.mk [6, 2, 2, 1, 7] 60, MacroEdge.mk [6, 2, 2, 5] 46, MacroEdge.mk [6, 2, 2, 7] 48, MacroEdge.mk [6, 2, 6] 34, MacroEdge.mk [6, 2, 8, 1] 48, MacroEdge.mk [6, 2, 8, 3] 50, MacroEdge.mk [6, 4, 1, 1] 43, MacroEdge.mk [6, 4, 1, 5] 47, MacroEdge.mk [6, 4, 5] 35, MacroEdge.mk [6, 4, 7, 1] 49, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1, 1] 47, MacroEdge.mk [12, 2, 1, 3, 1] 61, MacroEdge.mk [14, 1, 1] 36]
private def certK6_16_25_t69 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3] 17, MacroEdge.mk [5, 7, 2, 1, 1] 58, MacroEdge.mk [5, 7, 2, 1, 3] 60, MacroEdge.mk [5, 7, 2, 5] 50, MacroEdge.mk [5, 9, 1, 1] 47, MacroEdge.mk [9, 2, 2, 1, 1] 57, MacroEdge.mk [9, 2, 2, 1, 3] 59, MacroEdge.mk [9, 2, 2, 5] 49, MacroEdge.mk [9, 4, 1, 1] 46, MacroEdge.mk [11] 9]
private def certK6_16_25_t70 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 2, 1] 41, MacroEdge.mk [6, 1, 2, 3, 1] 55, MacroEdge.mk [6, 1, 2, 3, 3] 57, MacroEdge.mk [6, 1, 2, 3, 7] 61, MacroEdge.mk [6, 1, 2, 7] 47, MacroEdge.mk [6, 1, 2, 9] 49, MacroEdge.mk [6, 1, 6] 33, MacroEdge.mk [6, 1, 8] 35, MacroEdge.mk [6, 3, 1] 30, MacroEdge.mk [6, 3, 5] 34, MacroEdge.mk [6, 3, 7, 1] 48, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9, 1] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t71 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3] 19, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9, 1] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t72 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 31, MacroEdge.mk [8, 2, 5] 35, MacroEdge.mk [8, 2, 7, 1, 1] 61, MacroEdge.mk [8, 6] 23, MacroEdge.mk [8, 8, 1] 37, MacroEdge.mk [10, 1, 1, 1] 44, MacroEdge.mk [10, 1, 1, 3, 1] 58, MacroEdge.mk [10, 1, 1, 7] 50, MacroEdge.mk [10, 1, 5] 36]
private def certK6_16_25_t73 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 2, 1] 55, MacroEdge.mk [7, 2, 1, 2, 5] 59, MacroEdge.mk [7, 2, 1, 2, 7] 61, MacroEdge.mk [7, 2, 1, 6] 47, MacroEdge.mk [7, 2, 1, 8, 1] 61, MacroEdge.mk [7, 2, 3, 1, 1] 56, MacroEdge.mk [7, 2, 3, 1, 5] 60, MacroEdge.mk [7, 2, 3, 5] 48, MacroEdge.mk [7, 2, 3, 7, 1] 62, MacroEdge.mk [7, 2, 7] 36, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 5, 2, 1, 1] 60, MacroEdge.mk [9, 7, 1, 1] 49, MacroEdge.mk [13] 11]
private def certK6_16_25_t74 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 1, 1] 53, MacroEdge.mk [6, 2, 1, 1, 3] 55, MacroEdge.mk [6, 2, 1, 1, 7] 59, MacroEdge.mk [6, 2, 1, 5] 45, MacroEdge.mk [6, 2, 1, 7] 47, MacroEdge.mk [6, 2, 5] 33, MacroEdge.mk [6, 2, 7, 1] 47, MacroEdge.mk [6, 2, 7, 3] 49, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8, 1] 35, MacroEdge.mk [6, 8, 3] 37, MacroEdge.mk [8, 1, 1, 1] 42, MacroEdge.mk [8, 1, 1, 5] 46, MacroEdge.mk [8, 1, 1, 7, 1] 60, MacroEdge.mk [8, 1, 5] 34, MacroEdge.mk [8, 1, 7, 1] 48, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t75 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1, 2, 1] 52, MacroEdge.mk [5, 1, 1, 2, 3] 54, MacroEdge.mk [5, 1, 1, 2, 7] 58, MacroEdge.mk [5, 1, 1, 6] 44, MacroEdge.mk [5, 1, 1, 8] 46, MacroEdge.mk [5, 1, 3, 1] 41, MacroEdge.mk [5, 1, 3, 5] 45, MacroEdge.mk [5, 1, 3, 7, 1] 59, MacroEdge.mk [5, 1, 7] 33, MacroEdge.mk [5, 1, 9, 1] 47, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3] 23]
private def certK6_16_25_t76 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 33, MacroEdge.mk [10, 2, 3, 1] 47, MacroEdge.mk [10, 2, 3, 3] 49, MacroEdge.mk [10, 6] 25, MacroEdge.mk [12, 1] 22]
private def certK6_16_25_t77 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 28, MacroEdge.mk [5, 2, 3] 30, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 2, 9, 1] 48, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1, 1] 47, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3, 1] 37]
private def certK6_16_25_t78 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 5, 2, 1] 43, MacroEdge.mk [4, 5, 2, 5] 47, MacroEdge.mk [4, 5, 2, 7, 1] 61, MacroEdge.mk [4, 5, 6] 35, MacroEdge.mk [4, 5, 8, 1] 49, MacroEdge.mk [4, 7, 1, 1, 1] 56, MacroEdge.mk [4, 7, 1, 1, 3] 58, MacroEdge.mk [4, 7, 1, 5] 48, MacroEdge.mk [4, 7, 1, 7] 50, MacroEdge.mk [4, 7, 5] 36, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 2, 1, 1] 57, MacroEdge.mk [10, 1, 2, 1, 5] 61, MacroEdge.mk [10, 1, 2, 5] 49, MacroEdge.mk [10, 1, 6] 37, MacroEdge.mk [10, 3, 1, 1, 1] 58, MacroEdge.mk [14] 12]
private def certK6_16_25_t79 : List MacroEdge := [MacroEdge.mk [3, 1, 2, 1] 38, MacroEdge.mk [3, 1, 2, 3, 1] 52, MacroEdge.mk [3, 1, 2, 3, 3] 54, MacroEdge.mk [3, 1, 2, 3, 7] 58, MacroEdge.mk [3, 1, 2, 3, 9] 60, MacroEdge.mk [3, 1, 2, 7] 44, MacroEdge.mk [3, 1, 2, 9] 46, MacroEdge.mk [3, 1, 6] 30, MacroEdge.mk [3, 1, 8] 32, MacroEdge.mk [3, 3, 1] 27, MacroEdge.mk [3, 3, 5, 2, 1] 56, MacroEdge.mk [3, 3, 5, 2, 3] 58, MacroEdge.mk [3, 3, 5, 6] 48, MacroEdge.mk [3, 3, 5, 8] 50, MacroEdge.mk [3, 3, 7, 1] 45, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9, 1] 33, MacroEdge.mk [3, 9, 3, 1] 47, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK6_16_25_t80 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3, 1] 32, MacroEdge.mk [8, 3, 3, 1] 46, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t81 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21]
private def certK6_16_25_t82 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 1] 39, MacroEdge.mk [4, 2, 1, 3, 1] 53, MacroEdge.mk [4, 2, 1, 3, 5] 57, MacroEdge.mk [4, 2, 1, 3, 7] 59, MacroEdge.mk [4, 2, 1, 7] 45, MacroEdge.mk [4, 2, 1, 9, 1] 59, MacroEdge.mk [4, 2, 1, 9, 3] 61, MacroEdge.mk [4, 2, 5] 31, MacroEdge.mk [4, 2, 7] 33, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8, 1] 33, MacroEdge.mk [4, 8, 3] 35, MacroEdge.mk [6, 1, 1] 28, MacroEdge.mk [6, 1, 5, 2, 1] 57, MacroEdge.mk [6, 1, 5, 2, 5] 61, MacroEdge.mk [6, 1, 5, 6] 49, MacroEdge.mk [6, 1, 7, 1, 1] 58, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1] 34, MacroEdge.mk [6, 7, 3, 1, 1] 60, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3, 1] 36]
private def certK6_16_25_t83 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1, 1] 46, MacroEdge.mk [13, 1, 1, 1, 1] 59, MacroEdge.mk [13, 1, 1, 1, 3] 61]
private def certK6_16_25_t84 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3] 16, MacroEdge.mk [4, 7, 2, 1] 45, MacroEdge.mk [4, 7, 2, 3, 1] 59, MacroEdge.mk [4, 7, 6] 37, MacroEdge.mk [4, 9, 1] 34, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_16_25_t85 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7] 19, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3] 21, MacroEdge.mk [13] 11]
private def certK6_16_25_t86 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 35, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t87 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 2, 1, 1] 52, MacroEdge.mk [5, 1, 2, 1, 5] 56, MacroEdge.mk [5, 1, 2, 1, 7] 58, MacroEdge.mk [5, 1, 2, 5] 44, MacroEdge.mk [5, 1, 2, 7, 1] 58, MacroEdge.mk [5, 1, 2, 7, 3] 60, MacroEdge.mk [5, 1, 6] 32, MacroEdge.mk [5, 1, 8, 1] 46, MacroEdge.mk [5, 1, 8, 3, 1] 60, MacroEdge.mk [5, 3, 1, 1, 1] 53, MacroEdge.mk [5, 3, 1, 1, 5] 57, MacroEdge.mk [5, 3, 1, 1, 7] 59, MacroEdge.mk [5, 3, 1, 5] 45, MacroEdge.mk [5, 3, 1, 7, 1] 59, MacroEdge.mk [5, 3, 5] 33, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9] 23, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t88 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3] 18, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9, 1, 1] 48, MacroEdge.mk [10, 2, 2, 1] 46, MacroEdge.mk [10, 2, 2, 3] 48, MacroEdge.mk [10, 4, 1] 35, MacroEdge.mk [12] 10]
private def certK6_16_25_t89 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1, 1] 43, MacroEdge.mk [7, 3, 1, 3, 1] 57, MacroEdge.mk [7, 3, 1, 3, 3] 59, MacroEdge.mk [7, 3, 1, 7] 49, MacroEdge.mk [7, 3, 5] 35, MacroEdge.mk [7, 3, 7] 37, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9, 1] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t90 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 31, MacroEdge.mk [8, 2, 3] 33, MacroEdge.mk [8, 2, 7] 37, MacroEdge.mk [8, 6] 23, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 5] 24]
private def certK6_16_25_t91 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 1] 42, MacroEdge.mk [7, 2, 1, 3, 1] 56, MacroEdge.mk [7, 2, 1, 3, 3] 58, MacroEdge.mk [7, 2, 1, 7] 48, MacroEdge.mk [7, 2, 1, 9] 50, MacroEdge.mk [7, 2, 5] 34, MacroEdge.mk [7, 2, 7] 36, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8, 1] 36, MacroEdge.mk [9, 1, 1] 31, MacroEdge.mk [9, 1, 5] 35, MacroEdge.mk [9, 1, 7, 1] 49, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7, 1] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t92 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 29, MacroEdge.mk [6, 2, 3, 1] 43, MacroEdge.mk [6, 2, 3, 3, 1] 57, MacroEdge.mk [6, 2, 3, 3, 3] 59, MacroEdge.mk [6, 2, 3, 7] 49, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7, 1] 36, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t93 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 26, MacroEdge.mk [3, 2, 3, 1] 40, MacroEdge.mk [3, 2, 3, 3] 42, MacroEdge.mk [3, 2, 3, 7] 46, MacroEdge.mk [3, 2, 3, 9, 1] 60, MacroEdge.mk [3, 2, 7] 32, MacroEdge.mk [3, 2, 9] 34, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 5, 2, 1] 44, MacroEdge.mk [5, 5, 2, 3, 1] 58, MacroEdge.mk [5, 5, 2, 3, 3] 60, MacroEdge.mk [5, 5, 2, 7] 50, MacroEdge.mk [5, 5, 6] 36, MacroEdge.mk [5, 7, 1] 33, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1] 35]
private def certK6_16_25_t94 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 34, MacroEdge.mk [12, 1, 3] 36]
private def certK6_16_25_t95 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 28, MacroEdge.mk [5, 2, 5] 32, MacroEdge.mk [5, 2, 7, 1, 1] 58, MacroEdge.mk [5, 2, 7, 1, 3] 60, MacroEdge.mk [5, 2, 7, 5] 50, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8, 1] 34, MacroEdge.mk [5, 8, 3, 1, 1] 60, MacroEdge.mk [7, 1, 1, 1] 41, MacroEdge.mk [7, 1, 1, 3, 1] 55, MacroEdge.mk [7, 1, 1, 3, 3] 57, MacroEdge.mk [7, 1, 1, 3, 7] 61, MacroEdge.mk [7, 1, 1, 7] 47, MacroEdge.mk [7, 1, 1, 9] 49, MacroEdge.mk [7, 1, 5] 33, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1] 35, MacroEdge.mk [7, 7, 3] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3] 25]
private def certK6_16_25_t96 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 26, MacroEdge.mk [4, 1, 3] 28, MacroEdge.mk [4, 1, 7] 32, MacroEdge.mk [4, 1, 9, 1] 46, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7] 20, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3] 22]
private def certK6_16_25_t97 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1] 27, MacroEdge.mk [3, 3, 3, 1] 41, MacroEdge.mk [3, 3, 3, 3, 1] 55, MacroEdge.mk [3, 3, 3, 3, 3] 57, MacroEdge.mk [3, 3, 3, 7] 47, MacroEdge.mk [3, 3, 3, 9] 49, MacroEdge.mk [3, 3, 7] 33, MacroEdge.mk [3, 3, 9] 35, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9] 21, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK6_16_25_t98 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 2, 1] 43, MacroEdge.mk [8, 1, 2, 3, 1] 57, MacroEdge.mk [8, 1, 2, 3, 5] 61, MacroEdge.mk [8, 1, 2, 7] 49, MacroEdge.mk [8, 1, 6] 35, MacroEdge.mk [8, 1, 8] 37, MacroEdge.mk [8, 3, 1] 32, MacroEdge.mk [8, 3, 5] 36, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t99 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 32, MacroEdge.mk [9, 2, 3, 1, 1] 58, MacroEdge.mk [9, 2, 3, 1, 3] 60, MacroEdge.mk [9, 2, 3, 5] 50, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1] 21]
private def certK6_16_25_t100 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 2, 1] 52, MacroEdge.mk [4, 2, 1, 2, 5] 56, MacroEdge.mk [4, 2, 1, 2, 7] 58, MacroEdge.mk [4, 2, 1, 6] 44, MacroEdge.mk [4, 2, 1, 8, 1] 58, MacroEdge.mk [4, 2, 1, 8, 3] 60, MacroEdge.mk [4, 2, 3, 1, 1] 53, MacroEdge.mk [4, 2, 3, 1, 5] 57, MacroEdge.mk [4, 2, 3, 1, 7] 59, MacroEdge.mk [4, 2, 3, 5] 45, MacroEdge.mk [4, 2, 3, 7, 1] 59, MacroEdge.mk [4, 2, 3, 7, 3] 61, MacroEdge.mk [4, 2, 7] 33, MacroEdge.mk [4, 2, 9] 35, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 5, 2, 1, 1] 57, MacroEdge.mk [6, 5, 2, 1, 3] 59, MacroEdge.mk [6, 5, 2, 5] 49, MacroEdge.mk [6, 5, 6] 37, MacroEdge.mk [6, 7, 1, 1] 46, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 2, 1] 47, MacroEdge.mk [12, 3, 1, 1, 1] 60]
private def certK6_16_25_t101 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1, 1] 35, MacroEdge.mk [13, 1, 3, 1] 49]
private def certK6_16_25_t102 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1] 28, MacroEdge.mk [4, 3, 3] 30, MacroEdge.mk [4, 3, 7] 34, MacroEdge.mk [4, 3, 9, 1, 1] 60, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9] 22, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_16_25_t103 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1, 1] 43, MacroEdge.mk [3, 7, 1, 3] 45, MacroEdge.mk [3, 7, 5] 35, MacroEdge.mk [3, 7, 7] 37, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3, 1, 1] 45, MacroEdge.mk [9, 3, 1, 3, 1] 59, MacroEdge.mk [9, 3, 5] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t104 : List MacroEdge := [MacroEdge.mk [2, 3, 1, 1] 38, MacroEdge.mk [2, 3, 1, 3, 1] 52, MacroEdge.mk [2, 3, 1, 3, 5] 56, MacroEdge.mk [2, 3, 1, 3, 7] 58, MacroEdge.mk [2, 3, 1, 7] 44, MacroEdge.mk [2, 3, 1, 9, 1] 58, MacroEdge.mk [2, 3, 5] 30, MacroEdge.mk [2, 3, 7] 32, MacroEdge.mk [2, 7] 18, MacroEdge.mk [2, 9, 1] 32, MacroEdge.mk [2, 9, 3] 34, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1, 1] 36]
private def certK6_16_25_t105 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1] 29, MacroEdge.mk [5, 3, 3, 1] 43, MacroEdge.mk [5, 3, 3, 3, 1] 57, MacroEdge.mk [5, 3, 3, 3, 5] 61, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 3, 9] 37, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9] 23, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t106 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1] 30, MacroEdge.mk [6, 3, 3] 32, MacroEdge.mk [6, 3, 7] 36, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9] 24, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t107 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1] 31, MacroEdge.mk [7, 3, 3, 1] 45, MacroEdge.mk [7, 3, 3, 3] 47, MacroEdge.mk [7, 3, 7] 37, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9] 25, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t108 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 32, MacroEdge.mk [10, 1, 3, 1] 46, MacroEdge.mk [10, 5] 24]
private def certK6_16_25_t109 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 31, MacroEdge.mk [9, 1, 3] 33, MacroEdge.mk [9, 1, 7] 37, MacroEdge.mk [9, 5] 23, MacroEdge.mk [13] 11]
private def certK6_16_25_t110 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 30, MacroEdge.mk [8, 1, 3, 1, 1] 56, MacroEdge.mk [8, 1, 3, 1, 3] 58, MacroEdge.mk [8, 1, 3, 5] 48, MacroEdge.mk [8, 1, 7] 36, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t111 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 1] 38, MacroEdge.mk [3, 2, 1, 5] 42, MacroEdge.mk [3, 2, 1, 7] 44, MacroEdge.mk [3, 2, 5] 30, MacroEdge.mk [3, 2, 7, 1] 44, MacroEdge.mk [3, 2, 7, 3] 46, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8, 1] 32, MacroEdge.mk [3, 8, 3, 1] 46, MacroEdge.mk [3, 8, 3, 3, 1] 60, MacroEdge.mk [5, 1, 1, 1] 39, MacroEdge.mk [5, 1, 1, 5] 43, MacroEdge.mk [5, 1, 1, 7, 1] 57, MacroEdge.mk [5, 1, 1, 7, 5] 61, MacroEdge.mk [5, 1, 5] 31, MacroEdge.mk [5, 1, 7, 1] 45, MacroEdge.mk [5, 1, 7, 3, 1] 59, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7, 1] 33, MacroEdge.mk [5, 7, 3, 1] 47, MacroEdge.mk [5, 7, 3, 3] 49, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1] 35]
private def certK6_16_25_t112 : List MacroEdge := [MacroEdge.mk [4, 2, 2, 1] 40, MacroEdge.mk [4, 2, 2, 5] 44, MacroEdge.mk [4, 2, 2, 7, 1] 58, MacroEdge.mk [4, 2, 2, 7, 5] 62, MacroEdge.mk [4, 2, 6] 32, MacroEdge.mk [4, 2, 8, 1] 46, MacroEdge.mk [4, 2, 8, 3, 1] 60, MacroEdge.mk [4, 4, 1, 1, 1] 53, MacroEdge.mk [4, 4, 1, 1, 3] 55, MacroEdge.mk [4, 4, 1, 1, 7] 59, MacroEdge.mk [4, 4, 1, 1, 9] 61, MacroEdge.mk [4, 4, 1, 5] 45, MacroEdge.mk [4, 4, 1, 7] 47, MacroEdge.mk [4, 4, 5] 33, MacroEdge.mk [4, 4, 7, 1] 47, MacroEdge.mk [4, 4, 7, 3] 49, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1, 1] 45, MacroEdge.mk [10, 2, 1, 3] 47, MacroEdge.mk [10, 2, 5] 37, MacroEdge.mk [12, 1, 1] 34]
private def certK6_16_25_t113 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 29, MacroEdge.mk [7, 1, 3] 31, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3] 25]
private def certK6_16_25_t114 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 1] 38, MacroEdge.mk [4, 1, 1, 3] 40, MacroEdge.mk [4, 1, 1, 7] 44, MacroEdge.mk [4, 1, 1, 9, 1] 58, MacroEdge.mk [4, 1, 5] 30, MacroEdge.mk [4, 1, 7] 32, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7, 1] 32, MacroEdge.mk [4, 7, 3] 34, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1] 34, MacroEdge.mk [10, 3, 3] 36]
private def certK6_16_25_t115 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3] 15, MacroEdge.mk [3, 7, 2, 1] 44, MacroEdge.mk [3, 7, 2, 5] 48, MacroEdge.mk [3, 7, 6] 36, MacroEdge.mk [3, 9, 1, 1, 1] 57, MacroEdge.mk [3, 9, 1, 1, 3] 59, MacroEdge.mk [3, 9, 1, 5] 49, MacroEdge.mk [7, 2, 2, 1, 1] 55, MacroEdge.mk [7, 2, 2, 1, 5] 59, MacroEdge.mk [7, 2, 2, 1, 7] 61, MacroEdge.mk [7, 2, 2, 5] 47, MacroEdge.mk [7, 2, 2, 7, 1] 61, MacroEdge.mk [7, 2, 6] 35, MacroEdge.mk [7, 2, 8] 37, MacroEdge.mk [7, 4, 1, 1, 1] 56, MacroEdge.mk [7, 4, 1, 1, 5] 60, MacroEdge.mk [7, 4, 1, 5] 48, MacroEdge.mk [7, 4, 5] 36, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9] 7, MacroEdge.mk [13, 2, 1] 36]
private def certK6_16_25_t116 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3] 20, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t117 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 32, MacroEdge.mk [9, 2, 5] 36, MacroEdge.mk [11, 1, 1, 1] 45, MacroEdge.mk [11, 1, 1, 3, 1] 59, MacroEdge.mk [11, 1, 5] 37]
private def certK6_16_25_t118 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1, 2, 1] 53, MacroEdge.mk [6, 1, 1, 2, 5] 57, MacroEdge.mk [6, 1, 1, 2, 7] 59, MacroEdge.mk [6, 1, 1, 6] 45, MacroEdge.mk [6, 1, 1, 8, 1] 59, MacroEdge.mk [6, 1, 1, 8, 3] 61, MacroEdge.mk [6, 1, 3, 1, 1] 54, MacroEdge.mk [6, 1, 3, 1, 5] 58, MacroEdge.mk [6, 1, 3, 1, 7] 60, MacroEdge.mk [6, 1, 3, 5] 46, MacroEdge.mk [6, 1, 3, 7, 1] 60, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 1, 9] 36, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3] 24]
private def certK6_16_25_t119 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23]
private def certK6_16_25_t120 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 2, 1] 39, MacroEdge.mk [4, 1, 2, 3, 1] 53, MacroEdge.mk [4, 1, 2, 3, 5] 57, MacroEdge.mk [4, 1, 2, 3, 7] 59, MacroEdge.mk [4, 1, 2, 7] 45, MacroEdge.mk [4, 1, 2, 9, 1] 59, MacroEdge.mk [4, 1, 6] 31, MacroEdge.mk [4, 1, 8] 33, MacroEdge.mk [4, 3, 1] 28, MacroEdge.mk [4, 3, 5, 2, 1] 57, MacroEdge.mk [4, 3, 5, 2, 5] 61, MacroEdge.mk [4, 3, 5, 6] 49, MacroEdge.mk [4, 3, 7, 1, 1] 58, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9, 1] 34, MacroEdge.mk [4, 9, 3, 1, 1] 60, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8, MacroEdge.mk [14] 12]
private def certK6_16_25_t121 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1] 31, MacroEdge.mk [3, 7, 3, 1] 45, MacroEdge.mk [3, 7, 3, 3, 1] 59, MacroEdge.mk [3, 7, 7] 37, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3, 1] 33, MacroEdge.mk [9, 3, 3, 1, 1] 59, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t122 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 2, 1] 42, MacroEdge.mk [6, 2, 2, 3, 1] 56, MacroEdge.mk [6, 2, 2, 3, 3] 58, MacroEdge.mk [6, 2, 2, 7] 48, MacroEdge.mk [6, 2, 2, 9] 50, MacroEdge.mk [6, 2, 6] 34, MacroEdge.mk [6, 2, 8] 36, MacroEdge.mk [6, 4, 1] 31, MacroEdge.mk [6, 4, 5] 35, MacroEdge.mk [6, 4, 7, 1] 49, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1, 1, 1] 59, MacroEdge.mk [14, 1, 1, 1] 48]
private def certK6_16_25_t123 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3] 17, MacroEdge.mk [5, 7, 2, 1] 46, MacroEdge.mk [5, 7, 2, 3] 48, MacroEdge.mk [5, 9, 1] 35, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t124 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 2, 1] 41, MacroEdge.mk [6, 1, 2, 5] 45, MacroEdge.mk [6, 1, 2, 7, 1] 59, MacroEdge.mk [6, 1, 6] 33, MacroEdge.mk [6, 1, 8, 1] 47, MacroEdge.mk [6, 1, 8, 3, 1] 61, MacroEdge.mk [6, 3, 1, 1, 1] 54, MacroEdge.mk [6, 3, 1, 1, 3] 56, MacroEdge.mk [6, 3, 1, 1, 7] 60, MacroEdge.mk [6, 3, 1, 5] 46, MacroEdge.mk [6, 3, 1, 7] 48, MacroEdge.mk [6, 3, 5] 34, MacroEdge.mk [6, 3, 7, 1] 48, MacroEdge.mk [6, 3, 7, 3] 50, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9] 24, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t125 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3] 19, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9, 1] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t126 : List MacroEdge := [MacroEdge.mk [2, 2, 2, 1] 38, MacroEdge.mk [2, 2, 2, 5] 42, MacroEdge.mk [2, 2, 2, 7] 44, MacroEdge.mk [2, 2, 6] 30, MacroEdge.mk [2, 2, 8, 1] 44, MacroEdge.mk [2, 2, 8, 3] 46, MacroEdge.mk [2, 4, 1, 1] 39, MacroEdge.mk [2, 4, 1, 5] 43, MacroEdge.mk [2, 4, 1, 7, 1] 57, MacroEdge.mk [2, 4, 1, 7, 5] 61, MacroEdge.mk [2, 4, 5] 31, MacroEdge.mk [2, 4, 7, 1] 45, MacroEdge.mk [2, 4, 7, 3, 1] 59, MacroEdge.mk [2, 8] 19, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 1] 43, MacroEdge.mk [8, 2, 1, 3, 1] 57, MacroEdge.mk [8, 2, 1, 3, 5] 61, MacroEdge.mk [8, 2, 5] 35, MacroEdge.mk [8, 2, 7] 37, MacroEdge.mk [8, 6] 23, MacroEdge.mk [8, 8, 1] 37, MacroEdge.mk [10, 1, 1] 32, MacroEdge.mk [10, 1, 5] 36, MacroEdge.mk [14] 12]
private def certK6_16_25_t127 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 30, MacroEdge.mk [7, 2, 3, 1] 44, MacroEdge.mk [7, 2, 3, 3] 46, MacroEdge.mk [7, 2, 7] 36, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7, 1] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t128 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 29, MacroEdge.mk [6, 2, 5, 2, 1] 58, MacroEdge.mk [6, 2, 7, 1, 1] 59, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8, 1] 35, MacroEdge.mk [6, 8, 3, 1, 1] 61, MacroEdge.mk [8, 1, 1, 1] 42, MacroEdge.mk [8, 1, 1, 3] 44, MacroEdge.mk [8, 1, 1, 7] 48, MacroEdge.mk [8, 1, 5] 34, MacroEdge.mk [8, 1, 7] 36, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7, 1] 36, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t129 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 27, MacroEdge.mk [5, 1, 3] 29, MacroEdge.mk [5, 1, 7] 33, MacroEdge.mk [5, 1, 9, 1, 1] 59, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3] 23]
private def certK6_16_25_t130 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1, 2, 1] 58, MacroEdge.mk [10, 2, 1, 2, 5] 62, MacroEdge.mk [10, 2, 3, 1, 1] 59, MacroEdge.mk [10, 6] 25, MacroEdge.mk [12, 1] 22]
private def certK6_16_25_t131 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 28, MacroEdge.mk [5, 2, 3, 1, 1] 54, MacroEdge.mk [5, 2, 3, 1, 3] 56, MacroEdge.mk [5, 2, 3, 1, 7] 60, MacroEdge.mk [5, 2, 3, 5] 46, MacroEdge.mk [5, 2, 3, 7] 48, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 2, 9, 1] 48, MacroEdge.mk [5, 2, 9, 3] 50, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 5, 2, 1] 46, MacroEdge.mk [7, 7, 1, 1, 1] 59, MacroEdge.mk [7, 7, 1, 1, 3] 61, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3, 1, 1, 1] 61]
private def certK6_16_25_t132 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7, 1, 1] 44, MacroEdge.mk [4, 7, 1, 3, 1] 58, MacroEdge.mk [4, 7, 5] 36, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1, 1] 46, MacroEdge.mk [10, 3, 1, 3, 1] 60, MacroEdge.mk [14] 12]
private def certK6_16_25_t133 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1, 1] 39, MacroEdge.mk [3, 3, 1, 3] 41, MacroEdge.mk [3, 3, 1, 7] 45, MacroEdge.mk [3, 3, 5] 31, MacroEdge.mk [3, 3, 7] 33, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9, 1] 33, MacroEdge.mk [3, 9, 3] 35, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK6_16_25_t134 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3] 20, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t135 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 33, MacroEdge.mk [11, 1, 3, 1, 1] 59, MacroEdge.mk [11, 5] 25]
private def certK6_16_25_t136 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 1, 1] 51, MacroEdge.mk [4, 2, 1, 1, 5] 55, MacroEdge.mk [4, 2, 1, 1, 7] 57, MacroEdge.mk [4, 2, 1, 5] 43, MacroEdge.mk [4, 2, 1, 7, 1] 57, MacroEdge.mk [4, 2, 1, 7, 3] 59, MacroEdge.mk [4, 2, 5] 31, MacroEdge.mk [4, 2, 7, 1] 45, MacroEdge.mk [4, 2, 7, 3, 1] 59, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6, 1, 1, 1, 1] 52, MacroEdge.mk [6, 1, 1, 1, 5] 56, MacroEdge.mk [6, 1, 1, 1, 7] 58, MacroEdge.mk [6, 1, 1, 5] 44, MacroEdge.mk [6, 1, 1, 7, 1] 58, MacroEdge.mk [6, 1, 1, 7, 3] 60, MacroEdge.mk [6, 1, 5] 32, MacroEdge.mk [6, 1, 7, 1] 46, MacroEdge.mk [6, 1, 7, 3, 1] 60, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t137 : List MacroEdge := [MacroEdge.mk [5, 2, 2, 1, 1] 53, MacroEdge.mk [5, 2, 2, 1, 3] 55, MacroEdge.mk [5, 2, 2, 1, 7] 59, MacroEdge.mk [5, 2, 2, 1, 9] 61, MacroEdge.mk [5, 2, 2, 5] 45, MacroEdge.mk [5, 2, 2, 7] 47, MacroEdge.mk [5, 2, 6] 33, MacroEdge.mk [5, 2, 8, 1] 47, MacroEdge.mk [5, 2, 8, 3] 49, MacroEdge.mk [5, 4, 1, 1] 42, MacroEdge.mk [5, 4, 1, 5] 46, MacroEdge.mk [5, 4, 1, 7, 1] 60, MacroEdge.mk [5, 4, 5] 34, MacroEdge.mk [5, 4, 7, 1] 48, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1, 1] 46, MacroEdge.mk [11, 2, 1, 3, 1] 60, MacroEdge.mk [13, 1, 1] 35]
private def certK6_16_25_t138 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3] 16, MacroEdge.mk [4, 7, 2, 1, 1] 57, MacroEdge.mk [4, 7, 2, 1, 3] 59, MacroEdge.mk [4, 7, 2, 5] 49, MacroEdge.mk [4, 7, 6] 37, MacroEdge.mk [4, 9, 1, 1] 46, MacroEdge.mk [8, 2, 2, 1, 1] 56, MacroEdge.mk [8, 2, 2, 1, 3] 58, MacroEdge.mk [8, 2, 2, 5] 48, MacroEdge.mk [8, 2, 2, 7] 50, MacroEdge.mk [8, 2, 6] 36, MacroEdge.mk [8, 4, 1, 1] 45, MacroEdge.mk [8, 4, 1, 5] 49, MacroEdge.mk [8, 8] 25, MacroEdge.mk [10] 8, MacroEdge.mk [14, 2, 1, 1] 49]
private def certK6_16_25_t139 : List MacroEdge := [MacroEdge.mk [3, 1, 3, 1, 1] 51, MacroEdge.mk [3, 1, 3, 1, 3] 53, MacroEdge.mk [3, 1, 3, 1, 7] 57, MacroEdge.mk [3, 1, 3, 1, 9] 59, MacroEdge.mk [3, 1, 3, 5] 43, MacroEdge.mk [3, 1, 3, 7] 45, MacroEdge.mk [3, 1, 7] 31, MacroEdge.mk [3, 1, 9, 1] 45, MacroEdge.mk [3, 1, 9, 3] 47, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7] 19, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3] 21, MacroEdge.mk [13] 11]
private def certK6_16_25_t140 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK6_16_25_t141 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 2, 1] 40, MacroEdge.mk [5, 1, 2, 3, 1] 54, MacroEdge.mk [5, 1, 2, 3, 3] 56, MacroEdge.mk [5, 1, 2, 3, 7] 60, MacroEdge.mk [5, 1, 2, 7] 46, MacroEdge.mk [5, 1, 2, 9] 48, MacroEdge.mk [5, 1, 6] 32, MacroEdge.mk [5, 1, 8] 34, MacroEdge.mk [5, 3, 1] 29, MacroEdge.mk [5, 3, 5] 33, MacroEdge.mk [5, 3, 7, 1] 47, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9, 1] 35, MacroEdge.mk [5, 9, 3, 1] 49, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t142 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3] 18, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9, 1] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t143 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 2, 1, 1] 54, MacroEdge.mk [7, 1, 2, 1, 5] 58, MacroEdge.mk [7, 1, 2, 1, 7] 60, MacroEdge.mk [7, 1, 2, 5] 46, MacroEdge.mk [7, 1, 2, 7, 1] 60, MacroEdge.mk [7, 1, 6] 34, MacroEdge.mk [7, 1, 8] 36, MacroEdge.mk [7, 3, 1, 1, 1] 55, MacroEdge.mk [7, 3, 1, 1, 5] 59, MacroEdge.mk [7, 3, 1, 1, 7] 61, MacroEdge.mk [7, 3, 1, 5] 47, MacroEdge.mk [7, 3, 1, 7, 1] 61, MacroEdge.mk [7, 3, 5] 35, MacroEdge.mk [7, 3, 7] 37, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9] 25, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t144 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 31, MacroEdge.mk [8, 2, 3, 1] 45, MacroEdge.mk [8, 2, 3, 3, 1] 59, MacroEdge.mk [8, 2, 7] 37, MacroEdge.mk [8, 6] 23, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 5] 24]
private def certK6_16_25_t145 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 30, MacroEdge.mk [7, 2, 5] 34, MacroEdge.mk [7, 2, 7, 1, 1] 60, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8, 1] 36, MacroEdge.mk [9, 1, 1, 1] 43, MacroEdge.mk [9, 1, 1, 3, 1] 57, MacroEdge.mk [9, 1, 1, 3, 3] 59, MacroEdge.mk [9, 1, 1, 7] 49, MacroEdge.mk [9, 1, 5] 35, MacroEdge.mk [9, 1, 7] 37, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7, 1] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t146 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 2, 1] 54, MacroEdge.mk [6, 2, 1, 2, 5] 58, MacroEdge.mk [6, 2, 1, 2, 7] 60, MacroEdge.mk [6, 2, 1, 6] 46, MacroEdge.mk [6, 2, 1, 8, 1] 60, MacroEdge.mk [6, 2, 3, 1, 1] 55, MacroEdge.mk [6, 2, 3, 1, 5] 59, MacroEdge.mk [6, 2, 3, 5] 47, MacroEdge.mk [6, 2, 3, 7, 1] 61, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 2, 9] 37, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 5, 2, 1, 1] 59, MacroEdge.mk [8, 5, 2, 1, 3] 61, MacroEdge.mk [8, 7, 1, 1] 48, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1, 2, 1] 49]
private def certK6_16_25_t147 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 26, MacroEdge.mk [3, 2, 3] 28, MacroEdge.mk [3, 2, 7, 2, 1] 57, MacroEdge.mk [3, 2, 7, 2, 5] 61, MacroEdge.mk [3, 2, 7, 6] 49, MacroEdge.mk [3, 2, 9, 1, 1] 58, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7, 1, 1] 45, MacroEdge.mk [5, 7, 1, 3] 47, MacroEdge.mk [5, 7, 5] 37, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1, 1] 47]
private def certK6_16_25_t148 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 34, MacroEdge.mk [12, 1, 3, 1] 48]
private def certK6_16_25_t149 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 1, 1] 52, MacroEdge.mk [5, 2, 1, 1, 3] 54, MacroEdge.mk [5, 2, 1, 1, 7] 58, MacroEdge.mk [5, 2, 1, 1, 9] 60, MacroEdge.mk [5, 2, 1, 5] 44, MacroEdge.mk [5, 2, 1, 7] 46, MacroEdge.mk [5, 2, 5] 32, MacroEdge.mk [5, 2, 7, 1] 46, MacroEdge.mk [5, 2, 7, 3] 48, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8, 1] 34, MacroEdge.mk [5, 8, 3] 36, MacroEdge.mk [7, 1, 1, 1] 41, MacroEdge.mk [7, 1, 1, 5] 45, MacroEdge.mk [7, 1, 1, 7, 1] 59, MacroEdge.mk [7, 1, 5] 33, MacroEdge.mk [7, 1, 7, 1] 47, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1] 35, MacroEdge.mk [7, 7, 3, 1] 49, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t150 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 2, 1] 51, MacroEdge.mk [4, 1, 1, 2, 3] 53, MacroEdge.mk [4, 1, 1, 2, 7] 57, MacroEdge.mk [4, 1, 1, 2, 9] 59, MacroEdge.mk [4, 1, 1, 6] 43, MacroEdge.mk [4, 1, 1, 8] 45, MacroEdge.mk [4, 1, 3, 1] 40, MacroEdge.mk [4, 1, 3, 5] 44, MacroEdge.mk [4, 1, 3, 7, 1] 58, MacroEdge.mk [4, 1, 7] 32, MacroEdge.mk [4, 1, 9, 1] 46, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7] 20, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3] 22, MacroEdge.mk [14] 12]
private def certK6_16_25_t151 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1, 2, 1] 52, MacroEdge.mk [3, 3, 1, 2, 3] 54, MacroEdge.mk [3, 3, 1, 2, 7] 58, MacroEdge.mk [3, 3, 1, 2, 9] 60, MacroEdge.mk [3, 3, 1, 6] 44, MacroEdge.mk [3, 3, 1, 8] 46, MacroEdge.mk [3, 3, 3, 1] 41, MacroEdge.mk [3, 3, 3, 5] 45, MacroEdge.mk [3, 3, 3, 7, 1] 59, MacroEdge.mk [3, 3, 7] 33, MacroEdge.mk [3, 3, 9, 1] 47, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9] 21, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK6_16_25_t152 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 2, 1] 43, MacroEdge.mk [8, 1, 2, 5] 47, MacroEdge.mk [8, 1, 2, 7, 1] 61, MacroEdge.mk [8, 1, 6] 35, MacroEdge.mk [8, 1, 8, 1] 49, MacroEdge.mk [8, 3, 1, 1, 1] 56, MacroEdge.mk [8, 3, 1, 1, 3] 58, MacroEdge.mk [8, 3, 1, 5] 48, MacroEdge.mk [8, 3, 1, 7] 50, MacroEdge.mk [8, 3, 5] 36, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t153 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 32, MacroEdge.mk [9, 2, 3, 1] 46, MacroEdge.mk [9, 2, 3, 3] 48, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1] 21]
private def certK6_16_25_t154 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 27, MacroEdge.mk [4, 2, 3] 29, MacroEdge.mk [4, 2, 7] 33, MacroEdge.mk [4, 2, 9, 1] 47, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1, 1] 46, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3, 1] 36]
private def certK6_16_25_t155 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1, 1] 35, MacroEdge.mk [13, 1, 3, 1, 1] 61]
private def certK6_16_25_t156 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1, 2, 1] 53, MacroEdge.mk [4, 3, 1, 2, 5] 57, MacroEdge.mk [4, 3, 1, 2, 7] 59, MacroEdge.mk [4, 3, 1, 6] 45, MacroEdge.mk [4, 3, 1, 8, 1] 59, MacroEdge.mk [4, 3, 3, 1, 1] 54, MacroEdge.mk [4, 3, 3, 1, 5] 58, MacroEdge.mk [4, 3, 3, 1, 7] 60, MacroEdge.mk [4, 3, 3, 5] 46, MacroEdge.mk [4, 3, 3, 7, 1] 60, MacroEdge.mk [4, 3, 7] 34, MacroEdge.mk [4, 3, 9] 36, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9] 22, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8, MacroEdge.mk [14] 12]
private def certK6_16_25_t157 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5, 2, 1] 42, MacroEdge.mk [3, 5, 2, 5] 46, MacroEdge.mk [3, 5, 2, 7, 1] 60, MacroEdge.mk [3, 5, 6] 34, MacroEdge.mk [3, 5, 8, 1] 48, MacroEdge.mk [3, 7, 1, 1, 1] 55, MacroEdge.mk [3, 7, 1, 1, 3] 57, MacroEdge.mk [3, 7, 1, 1, 7] 61, MacroEdge.mk [3, 7, 1, 5] 47, MacroEdge.mk [3, 7, 1, 7] 49, MacroEdge.mk [3, 7, 5] 35, MacroEdge.mk [3, 7, 7, 1] 49, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 2, 1, 1] 56, MacroEdge.mk [9, 1, 2, 1, 5] 60, MacroEdge.mk [9, 1, 2, 5] 48, MacroEdge.mk [9, 1, 2, 7, 1] 62, MacroEdge.mk [9, 1, 6] 36, MacroEdge.mk [9, 3, 1, 1, 1] 57, MacroEdge.mk [9, 3, 1, 1, 5] 61, MacroEdge.mk [9, 3, 1, 5] 49, MacroEdge.mk [9, 3, 5] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t158 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1, 1] 36]
private def certK6_16_25_t159 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1, 2, 1] 54, MacroEdge.mk [5, 3, 1, 2, 3] 56, MacroEdge.mk [5, 3, 1, 2, 7] 60, MacroEdge.mk [5, 3, 1, 6] 46, MacroEdge.mk [5, 3, 1, 8] 48, MacroEdge.mk [5, 3, 3, 1] 43, MacroEdge.mk [5, 3, 3, 5] 47, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 3, 9, 1] 49, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9] 23, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t160 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1, 2, 1] 55, MacroEdge.mk [6, 3, 1, 2, 5] 59, MacroEdge.mk [6, 3, 1, 2, 7] 61, MacroEdge.mk [6, 3, 1, 6] 47, MacroEdge.mk [6, 3, 1, 8, 1] 61, MacroEdge.mk [6, 3, 3, 1, 1] 56, MacroEdge.mk [6, 3, 3, 1, 5] 60, MacroEdge.mk [6, 3, 3, 5] 48, MacroEdge.mk [6, 3, 3, 7, 1] 62, MacroEdge.mk [6, 3, 7] 36, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9] 24, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t161 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1, 2, 1] 56, MacroEdge.mk [7, 3, 1, 2, 3] 58, MacroEdge.mk [7, 3, 1, 2, 7] 62, MacroEdge.mk [7, 3, 1, 6] 48, MacroEdge.mk [7, 3, 1, 8] 50, MacroEdge.mk [7, 3, 3, 1] 45, MacroEdge.mk [7, 3, 3, 5] 49, MacroEdge.mk [7, 3, 7] 37, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9] 25, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t162 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20]
private def certK6_16_25_t163 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 31, MacroEdge.mk [9, 1, 3, 1] 45, MacroEdge.mk [9, 1, 3, 3] 47, MacroEdge.mk [9, 1, 7] 37, MacroEdge.mk [9, 5] 23, MacroEdge.mk [13] 11]
private def certK6_16_25_t164 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 30, MacroEdge.mk [8, 1, 3, 1] 44, MacroEdge.mk [8, 1, 3, 3, 1] 58, MacroEdge.mk [8, 1, 7] 36, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t165 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 1] 38, MacroEdge.mk [3, 2, 1, 3, 1] 52, MacroEdge.mk [3, 2, 1, 3, 5] 56, MacroEdge.mk [3, 2, 1, 3, 7] 58, MacroEdge.mk [3, 2, 1, 7] 44, MacroEdge.mk [3, 2, 1, 9, 1] 58, MacroEdge.mk [3, 2, 1, 9, 3] 60, MacroEdge.mk [3, 2, 5] 30, MacroEdge.mk [3, 2, 7] 32, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8, 1] 32, MacroEdge.mk [3, 8, 3] 34, MacroEdge.mk [5, 1, 1] 27, MacroEdge.mk [5, 1, 5, 2, 1] 56, MacroEdge.mk [5, 1, 5, 2, 5] 60, MacroEdge.mk [5, 1, 5, 6] 48, MacroEdge.mk [5, 1, 7, 1, 1] 57, MacroEdge.mk [5, 1, 7, 1, 5] 61, MacroEdge.mk [5, 1, 7, 5] 49, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7, 1, 2, 1] 58, MacroEdge.mk [5, 7, 1, 2, 5] 62, MacroEdge.mk [5, 7, 3, 1, 1] 59, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1] 35, MacroEdge.mk [11, 3, 3] 37]
private def certK6_16_25_t166 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1, 1] 45, MacroEdge.mk [10, 2, 1, 5] 49, MacroEdge.mk [10, 6] 25, MacroEdge.mk [12, 1, 1, 1, 1] 58, MacroEdge.mk [12, 1, 1, 1, 3] 60, MacroEdge.mk [12, 1, 1, 5] 50]
private def certK6_16_25_t167 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 29, MacroEdge.mk [7, 1, 3, 1] 43, MacroEdge.mk [7, 1, 3, 3] 45, MacroEdge.mk [7, 1, 3, 7] 49, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 1, 9] 37, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3] 25]
private def certK6_16_25_t168 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 26, MacroEdge.mk [4, 1, 5] 30, MacroEdge.mk [4, 1, 7, 1, 1] 56, MacroEdge.mk [4, 1, 7, 1, 3] 58, MacroEdge.mk [4, 1, 7, 5] 48, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7, 1] 32, MacroEdge.mk [4, 7, 3, 1, 1] 58, MacroEdge.mk [4, 7, 3, 1, 3] 60, MacroEdge.mk [4, 7, 3, 5] 50, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1] 34, MacroEdge.mk [10, 3, 3] 36, MacroEdge.mk [14] 12]
private def certK6_16_25_t169 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3] 15, MacroEdge.mk [3, 7, 2, 1] 44, MacroEdge.mk [3, 7, 2, 3, 1] 58, MacroEdge.mk [3, 7, 2, 7] 50, MacroEdge.mk [3, 7, 6] 36, MacroEdge.mk [3, 9, 1] 33, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13, 2, 1] 36]
private def certK6_16_25_t170 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3] 20, MacroEdge.mk [8, 7, 2, 1] 49, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t171 : List MacroEdge := [MacroEdge.mk [3, 2, 2, 1] 39, MacroEdge.mk [3, 2, 2, 3] 41, MacroEdge.mk [3, 2, 2, 7] 45, MacroEdge.mk [3, 2, 2, 9, 1] 59, MacroEdge.mk [3, 2, 6] 31, MacroEdge.mk [3, 2, 8] 33, MacroEdge.mk [3, 4, 1] 28, MacroEdge.mk [3, 4, 5] 32, MacroEdge.mk [3, 4, 7, 1, 1] 58, MacroEdge.mk [3, 4, 7, 1, 3] 60, MacroEdge.mk [3, 4, 7, 5] 50, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1, 1, 1] 56, MacroEdge.mk [9, 2, 1, 1, 5] 60, MacroEdge.mk [9, 2, 1, 5] 48, MacroEdge.mk [9, 2, 5] 36, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1, 1, 1, 1] 57, MacroEdge.mk [11, 1, 1, 1, 5] 61, MacroEdge.mk [11, 1, 1, 5] 49, MacroEdge.mk [11, 1, 5] 37]
private def certK6_16_25_t172 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 28, MacroEdge.mk [6, 1, 3, 1] 42, MacroEdge.mk [6, 1, 3, 3, 1] 56, MacroEdge.mk [6, 1, 3, 3, 5] 60, MacroEdge.mk [6, 1, 3, 7] 48, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 1, 9] 36, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3] 24]
private def certK6_16_25_t173 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 34, MacroEdge.mk [11, 2, 3] 36, MacroEdge.mk [13, 1] 23]
private def certK6_16_25_t174 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 2, 1, 1] 51, MacroEdge.mk [4, 1, 2, 1, 5] 55, MacroEdge.mk [4, 1, 2, 1, 7] 57, MacroEdge.mk [4, 1, 2, 5] 43, MacroEdge.mk [4, 1, 2, 7, 1] 57, MacroEdge.mk [4, 1, 2, 7, 3] 59, MacroEdge.mk [4, 1, 6] 31, MacroEdge.mk [4, 1, 8, 1] 45, MacroEdge.mk [4, 1, 8, 3, 1] 59, MacroEdge.mk [4, 3, 1, 1, 1] 52, MacroEdge.mk [4, 3, 1, 1, 5] 56, MacroEdge.mk [4, 3, 1, 1, 7] 58, MacroEdge.mk [4, 3, 1, 5] 44, MacroEdge.mk [4, 3, 1, 7, 1] 58, MacroEdge.mk [4, 3, 1, 7, 3] 60, MacroEdge.mk [4, 3, 5] 32, MacroEdge.mk [4, 3, 7, 1] 46, MacroEdge.mk [4, 3, 7, 3, 1] 60, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9] 22, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8, MacroEdge.mk [14] 12]
private def certK6_16_25_t175 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1, 2, 1] 56, MacroEdge.mk [3, 7, 1, 2, 5] 60, MacroEdge.mk [3, 7, 1, 6] 48, MacroEdge.mk [3, 7, 1, 8, 1] 62, MacroEdge.mk [3, 7, 3, 1, 1] 57, MacroEdge.mk [3, 7, 3, 1, 5] 61, MacroEdge.mk [3, 7, 3, 5] 49, MacroEdge.mk [3, 7, 7] 37, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3, 1] 33, MacroEdge.mk [9, 3, 3] 35, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t176 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 35, MacroEdge.mk [14, 1, 1, 1] 48]
private def certK6_16_25_t177 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3] 17, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9, 1, 1] 47, MacroEdge.mk [5, 9, 1, 3] 49, MacroEdge.mk [9, 2, 2, 1] 45, MacroEdge.mk [9, 2, 2, 3] 47, MacroEdge.mk [9, 4, 1] 34, MacroEdge.mk [11] 9]
private def certK6_16_25_t178 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1, 1] 42, MacroEdge.mk [6, 3, 1, 3, 1] 56, MacroEdge.mk [6, 3, 1, 3, 3] 58, MacroEdge.mk [6, 3, 1, 7] 48, MacroEdge.mk [6, 3, 1, 9] 50, MacroEdge.mk [6, 3, 5] 34, MacroEdge.mk [6, 3, 7] 36, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9, 1] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t179 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3] 19, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9, 1, 1, 1] 61, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t180 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 1] 43, MacroEdge.mk [8, 2, 1, 5] 47, MacroEdge.mk [8, 2, 5] 35, MacroEdge.mk [8, 6] 23, MacroEdge.mk [8, 8] 25, MacroEdge.mk [10, 1, 1, 1, 1] 56, MacroEdge.mk [10, 1, 1, 1, 3] 58, MacroEdge.mk [10, 1, 1, 5] 48, MacroEdge.mk [10, 1, 1, 7] 50, MacroEdge.mk [10, 1, 5] 36, MacroEdge.mk [10, 5] 24, MacroEdge.mk [14] 12]
private def certK6_16_25_t181 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 30, MacroEdge.mk [7, 2, 3] 32, MacroEdge.mk [7, 2, 7] 36, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7, 1] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t182 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 1] 41, MacroEdge.mk [6, 2, 1, 3, 1] 55, MacroEdge.mk [6, 2, 1, 3, 3] 57, MacroEdge.mk [6, 2, 1, 3, 7] 61, MacroEdge.mk [6, 2, 1, 7] 47, MacroEdge.mk [6, 2, 1, 9] 49, MacroEdge.mk [6, 2, 5] 33, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8, 1] 35, MacroEdge.mk [8, 1, 1] 30, MacroEdge.mk [8, 1, 5] 34, MacroEdge.mk [8, 1, 7, 1] 48, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7, 1] 36, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t183 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 27, MacroEdge.mk [5, 1, 3, 1] 41, MacroEdge.mk [5, 1, 3, 3] 43, MacroEdge.mk [5, 1, 3, 7] 47, MacroEdge.mk [5, 1, 7] 33, MacroEdge.mk [5, 1, 9] 35, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3] 23]
private def certK6_16_25_t184 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 33, MacroEdge.mk [10, 2, 3] 35, MacroEdge.mk [10, 6] 25, MacroEdge.mk [12, 1] 22]
private def certK6_16_25_t185 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 28, MacroEdge.mk [5, 2, 3, 1] 42, MacroEdge.mk [5, 2, 3, 3, 1] 56, MacroEdge.mk [5, 2, 3, 3, 3] 58, MacroEdge.mk [5, 2, 3, 7] 48, MacroEdge.mk [5, 2, 3, 9] 50, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 2, 9] 36, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1] 35, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3, 1] 37]
private def certK6_16_25_t186 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 5, 2, 1] 43, MacroEdge.mk [4, 5, 2, 3, 1] 57, MacroEdge.mk [4, 5, 2, 3, 3] 59, MacroEdge.mk [4, 5, 2, 7] 49, MacroEdge.mk [4, 5, 6] 35, MacroEdge.mk [4, 7, 1] 32, MacroEdge.mk [4, 7, 5] 36, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 2, 1] 45, MacroEdge.mk [10, 1, 2, 3, 1] 59, MacroEdge.mk [10, 1, 6] 37, MacroEdge.mk [10, 3, 1] 34, MacroEdge.mk [14] 12]
private def certK6_16_25_t187 : List MacroEdge := [MacroEdge.mk [3, 1, 2, 1] 38, MacroEdge.mk [3, 1, 2, 5] 42, MacroEdge.mk [3, 1, 2, 7] 44, MacroEdge.mk [3, 1, 6] 30, MacroEdge.mk [3, 1, 8, 1] 44, MacroEdge.mk [3, 1, 8, 3] 46, MacroEdge.mk [3, 3, 1, 1] 39, MacroEdge.mk [3, 3, 1, 5] 43, MacroEdge.mk [3, 3, 1, 7, 1] 57, MacroEdge.mk [3, 3, 5] 31, MacroEdge.mk [3, 3, 7, 1] 45, MacroEdge.mk [3, 3, 7, 3, 1] 59, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9, 1] 33, MacroEdge.mk [3, 9, 3, 1] 47, MacroEdge.mk [3, 9, 3, 3] 49, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK6_16_25_t188 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3, 1] 32, MacroEdge.mk [8, 3, 3] 34, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t189 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 33, MacroEdge.mk [11, 1, 3] 35]
private def certK6_16_25_t190 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 27, MacroEdge.mk [4, 2, 5] 31, MacroEdge.mk [4, 2, 7, 1, 1] 57, MacroEdge.mk [4, 2, 7, 1, 3] 59, MacroEdge.mk [4, 2, 7, 5] 49, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8, 1] 33, MacroEdge.mk [4, 8, 3, 1, 1] 59, MacroEdge.mk [6, 1, 1, 1] 40, MacroEdge.mk [6, 1, 1, 3, 1] 54, MacroEdge.mk [6, 1, 1, 3, 3] 56, MacroEdge.mk [6, 1, 1, 3, 7] 60, MacroEdge.mk [6, 1, 1, 7] 46, MacroEdge.mk [6, 1, 1, 9] 48, MacroEdge.mk [6, 1, 5] 32, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1] 34, MacroEdge.mk [6, 7, 3] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3] 24]
private def certK6_16_25_t191 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 34, MacroEdge.mk [13, 1, 1] 35]
private def certK6_16_25_t192 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3] 16, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9, 1, 1] 46, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_16_25_t193 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7] 19, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3] 21, MacroEdge.mk [13] 11]
private def certK6_16_25_t194 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 35, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t195 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1, 1] 41, MacroEdge.mk [5, 3, 1, 3, 1] 55, MacroEdge.mk [5, 3, 1, 3, 5] 59, MacroEdge.mk [5, 3, 1, 7] 47, MacroEdge.mk [5, 3, 1, 9, 1] 61, MacroEdge.mk [5, 3, 5] 33, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9, 1] 35, MacroEdge.mk [5, 9, 3] 37, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t196 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3] 18, MacroEdge.mk [6, 7, 2, 1] 47, MacroEdge.mk [6, 9, 1, 1, 1] 60, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t197 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 2, 1] 42, MacroEdge.mk [7, 1, 2, 3, 1] 56, MacroEdge.mk [7, 1, 2, 3, 5] 60, MacroEdge.mk [7, 1, 2, 7] 48, MacroEdge.mk [7, 1, 2, 9, 1] 62, MacroEdge.mk [7, 1, 6] 34, MacroEdge.mk [7, 1, 8] 36, MacroEdge.mk [7, 3, 1] 31, MacroEdge.mk [7, 3, 5] 35, MacroEdge.mk [7, 3, 7, 1, 1] 61, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9, 1] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t198 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 31, MacroEdge.mk [8, 2, 3, 1, 1] 57, MacroEdge.mk [8, 2, 3, 1, 3] 59, MacroEdge.mk [8, 2, 3, 5] 49, MacroEdge.mk [8, 6] 23, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 5, 2, 1] 49]
private def certK6_16_25_t199 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 1, 1] 54, MacroEdge.mk [7, 2, 1, 1, 5] 58, MacroEdge.mk [7, 2, 1, 1, 7] 60, MacroEdge.mk [7, 2, 1, 5] 46, MacroEdge.mk [7, 2, 1, 7, 1] 60, MacroEdge.mk [7, 2, 5] 34, MacroEdge.mk [7, 2, 7] 36, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1, 1, 1, 1] 55, MacroEdge.mk [9, 1, 1, 1, 5] 59, MacroEdge.mk [9, 1, 1, 1, 7] 61, MacroEdge.mk [9, 1, 1, 5] 47, MacroEdge.mk [9, 1, 1, 7, 1] 61, MacroEdge.mk [9, 1, 5] 35, MacroEdge.mk [9, 1, 7] 37, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t200 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 29, MacroEdge.mk [6, 2, 3] 31, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7, 1, 1] 48, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t201 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 2, 1] 51, MacroEdge.mk [3, 2, 1, 2, 5] 55, MacroEdge.mk [3, 2, 1, 2, 7] 57, MacroEdge.mk [3, 2, 1, 6] 43, MacroEdge.mk [3, 2, 1, 8, 1] 57, MacroEdge.mk [3, 2, 1, 8, 3] 59, MacroEdge.mk [3, 2, 3, 1, 1] 52, MacroEdge.mk [3, 2, 3, 1, 5] 56, MacroEdge.mk [3, 2, 3, 1, 7] 58, MacroEdge.mk [3, 2, 3, 5] 44, MacroEdge.mk [3, 2, 3, 7, 1] 58, MacroEdge.mk [3, 2, 3, 7, 3] 60, MacroEdge.mk [3, 2, 7] 32, MacroEdge.mk [3, 2, 9, 1] 46, MacroEdge.mk [3, 2, 9, 3, 1] 60, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 5, 2, 1, 1] 56, MacroEdge.mk [5, 5, 2, 1, 3] 58, MacroEdge.mk [5, 5, 2, 1, 7] 62, MacroEdge.mk [5, 5, 2, 5] 48, MacroEdge.mk [5, 5, 2, 7] 50, MacroEdge.mk [5, 5, 6] 36, MacroEdge.mk [5, 7, 1, 1] 45, MacroEdge.mk [5, 7, 1, 5] 49, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 2, 1] 46, MacroEdge.mk [11, 3, 1, 1, 1] 59, MacroEdge.mk [11, 3, 1, 1, 3] 61]
private def certK6_16_25_t202 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 34, MacroEdge.mk [12, 1, 3, 1] 48]
private def certK6_16_25_t203 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 1] 40, MacroEdge.mk [5, 2, 1, 3] 42, MacroEdge.mk [5, 2, 1, 7] 46, MacroEdge.mk [5, 2, 1, 9, 1] 60, MacroEdge.mk [5, 2, 5] 32, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8, 1] 34, MacroEdge.mk [5, 8, 3] 36, MacroEdge.mk [7, 1, 1] 29, MacroEdge.mk [7, 1, 5] 33, MacroEdge.mk [7, 1, 7, 1, 1] 59, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1] 35, MacroEdge.mk [7, 7, 3, 1, 1] 61, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3, 1] 37]
private def certK6_16_25_t204 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 26, MacroEdge.mk [4, 1, 3, 1] 40, MacroEdge.mk [4, 1, 3, 3, 1] 54, MacroEdge.mk [4, 1, 3, 3, 5] 58, MacroEdge.mk [4, 1, 3, 7] 46, MacroEdge.mk [4, 1, 3, 9, 1] 60, MacroEdge.mk [4, 1, 7] 32, MacroEdge.mk [4, 1, 9] 34, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7] 20, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3] 22, MacroEdge.mk [14] 12]
private def certK6_16_25_t205 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1] 27, MacroEdge.mk [3, 3, 3] 29, MacroEdge.mk [3, 3, 7] 33, MacroEdge.mk [3, 3, 9, 1, 1] 59, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9] 21, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13, 2, 1] 36]
private def certK6_16_25_t206 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3, 1, 1] 44, MacroEdge.mk [8, 3, 1, 3, 1] 58, MacroEdge.mk [8, 3, 1, 3, 5] 62, MacroEdge.mk [8, 3, 5] 36, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t207 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 32, MacroEdge.mk [9, 2, 3] 34, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1] 21]
private def certK6_16_25_t208 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 27, MacroEdge.mk [4, 2, 3, 1] 41, MacroEdge.mk [4, 2, 3, 3, 1] 55, MacroEdge.mk [4, 2, 3, 3, 5] 59, MacroEdge.mk [4, 2, 3, 7] 47, MacroEdge.mk [4, 2, 3, 9, 1] 61, MacroEdge.mk [4, 2, 7] 33, MacroEdge.mk [4, 2, 9] 35, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 5, 2, 1] 45, MacroEdge.mk [6, 5, 2, 3] 47, MacroEdge.mk [6, 5, 6] 37, MacroEdge.mk [6, 7, 1] 34, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 2, 1] 47, MacroEdge.mk [12, 1, 2, 3] 49, MacroEdge.mk [12, 3, 1] 36]
private def certK6_16_25_t209 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1, 1] 35, MacroEdge.mk [13, 1, 3] 37]
private def certK6_16_25_t210 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1] 28, MacroEdge.mk [4, 3, 3, 1] 42, MacroEdge.mk [4, 3, 3, 3, 1] 56, MacroEdge.mk [4, 3, 3, 3, 5] 60, MacroEdge.mk [4, 3, 3, 7] 48, MacroEdge.mk [4, 3, 7] 34, MacroEdge.mk [4, 3, 9] 36, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9] 22, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8, MacroEdge.mk [14] 12]
private def certK6_16_25_t211 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5, 2, 1] 42, MacroEdge.mk [3, 5, 2, 3] 44, MacroEdge.mk [3, 5, 2, 7] 48, MacroEdge.mk [3, 5, 6] 34, MacroEdge.mk [3, 5, 8] 36, MacroEdge.mk [3, 7, 1] 31, MacroEdge.mk [3, 7, 5] 35, MacroEdge.mk [3, 7, 7, 1, 1] 61, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 2, 1] 44, MacroEdge.mk [9, 1, 2, 3] 46, MacroEdge.mk [9, 1, 6] 36, MacroEdge.mk [9, 3, 1] 33, MacroEdge.mk [9, 3, 5] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t212 : List MacroEdge := [MacroEdge.mk [2, 3, 1, 1] 38, MacroEdge.mk [2, 3, 1, 5] 42, MacroEdge.mk [2, 3, 1, 7, 1] 56, MacroEdge.mk [2, 3, 1, 7, 3] 58, MacroEdge.mk [2, 3, 5] 30, MacroEdge.mk [2, 3, 7, 1] 44, MacroEdge.mk [2, 3, 7, 3, 1] 58, MacroEdge.mk [2, 3, 7, 3, 3] 60, MacroEdge.mk [2, 3, 7, 7] 50, MacroEdge.mk [2, 7] 18, MacroEdge.mk [2, 9] 20, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t213 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1] 29, MacroEdge.mk [5, 3, 3] 31, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9] 23, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t214 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1] 30, MacroEdge.mk [6, 3, 3, 1] 44, MacroEdge.mk [6, 3, 3, 3] 46, MacroEdge.mk [6, 3, 7] 36, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9] 24, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t215 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1] 31, MacroEdge.mk [7, 3, 3] 33, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9] 25, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t216 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 32, MacroEdge.mk [10, 1, 3] 34, MacroEdge.mk [10, 5] 24]
private def certK6_16_25_t217 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1, 2, 1] 56, MacroEdge.mk [9, 1, 1, 2, 3] 58, MacroEdge.mk [9, 1, 1, 2, 7] 62, MacroEdge.mk [9, 1, 1, 6] 48, MacroEdge.mk [9, 1, 1, 8] 50, MacroEdge.mk [9, 1, 3, 1] 45, MacroEdge.mk [9, 1, 3, 5] 49, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t218 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 30, MacroEdge.mk [8, 1, 3] 32, MacroEdge.mk [8, 1, 7] 36, MacroEdge.mk [8, 5] 22, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t219 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 26, MacroEdge.mk [3, 2, 5, 2, 1] 55, MacroEdge.mk [3, 2, 5, 2, 3] 57, MacroEdge.mk [3, 2, 5, 2, 7] 61, MacroEdge.mk [3, 2, 5, 6] 47, MacroEdge.mk [3, 2, 5, 8] 49, MacroEdge.mk [3, 2, 7, 1] 44, MacroEdge.mk [3, 2, 7, 5] 48, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8, 1] 32, MacroEdge.mk [3, 8, 3, 1] 46, MacroEdge.mk [5, 1, 1, 1] 39, MacroEdge.mk [5, 1, 1, 3, 1] 53, MacroEdge.mk [5, 1, 1, 3, 5] 57, MacroEdge.mk [5, 1, 1, 3, 7] 59, MacroEdge.mk [5, 1, 1, 7] 45, MacroEdge.mk [5, 1, 1, 9, 1] 59, MacroEdge.mk [5, 1, 5] 31, MacroEdge.mk [5, 1, 7] 33, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7, 1] 33, MacroEdge.mk [5, 7, 3] 35, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1] 35, MacroEdge.mk [11, 3, 3, 1] 49]
private def certK6_16_25_t220 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 33, MacroEdge.mk [12, 1, 1, 1] 46, MacroEdge.mk [12, 1, 1, 3] 48]
private def certK6_16_25_t221 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 29, MacroEdge.mk [7, 1, 3, 1, 1] 55, MacroEdge.mk [7, 1, 3, 1, 3] 57, MacroEdge.mk [7, 1, 3, 1, 7] 61, MacroEdge.mk [7, 1, 3, 5] 47, MacroEdge.mk [7, 1, 3, 7] 49, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 1, 9, 1] 49, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3] 25]
private def certK6_16_25_t222 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 1] 38, MacroEdge.mk [4, 1, 1, 5] 42, MacroEdge.mk [4, 1, 1, 7, 1] 56, MacroEdge.mk [4, 1, 1, 7, 5] 60, MacroEdge.mk [4, 1, 5] 30, MacroEdge.mk [4, 1, 7, 1] 44, MacroEdge.mk [4, 1, 7, 3, 1] 58, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7, 1] 32, MacroEdge.mk [4, 7, 3, 1] 46, MacroEdge.mk [4, 7, 3, 3] 48, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1] 34, MacroEdge.mk [10, 3, 3, 1, 1] 60, MacroEdge.mk [14] 12]
private def certK6_16_25_t223 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3] 15, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9, 1, 1] 45, MacroEdge.mk [3, 9, 1, 3] 47, MacroEdge.mk [3, 9, 5] 37, MacroEdge.mk [7, 2, 2, 1] 43, MacroEdge.mk [7, 2, 2, 3] 45, MacroEdge.mk [7, 2, 6] 35, MacroEdge.mk [7, 2, 8] 37, MacroEdge.mk [7, 4, 1] 32, MacroEdge.mk [7, 4, 5] 36, MacroEdge.mk [9] 7, MacroEdge.mk [13, 2, 1, 1, 1] 60]
private def certK6_16_25_t224 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3] 20, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t225 : List MacroEdge := [MacroEdge.mk [3, 2, 2, 1] 39, MacroEdge.mk [3, 2, 2, 5] 43, MacroEdge.mk [3, 2, 2, 7, 1] 57, MacroEdge.mk [3, 2, 2, 7, 5] 61, MacroEdge.mk [3, 2, 6] 31, MacroEdge.mk [3, 2, 8, 1] 45, MacroEdge.mk [3, 2, 8, 3, 1] 59, MacroEdge.mk [3, 4, 1, 1, 1] 52, MacroEdge.mk [3, 4, 1, 1, 3] 54, MacroEdge.mk [3, 4, 1, 1, 7] 58, MacroEdge.mk [3, 4, 1, 1, 9] 60, MacroEdge.mk [3, 4, 1, 5] 44, MacroEdge.mk [3, 4, 1, 7] 46, MacroEdge.mk [3, 4, 5] 32, MacroEdge.mk [3, 4, 7, 1] 46, MacroEdge.mk [3, 4, 7, 3] 48, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1, 1] 44, MacroEdge.mk [9, 2, 1, 3] 46, MacroEdge.mk [9, 2, 5] 36, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1, 1] 33, MacroEdge.mk [11, 1, 5] 37]
private def certK6_16_25_t226 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 28, MacroEdge.mk [6, 1, 3] 30, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3] 24]
private def certK6_16_25_t227 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 34, MacroEdge.mk [11, 2, 3, 1] 48, MacroEdge.mk [13, 1] 23]
private def certK6_16_25_t228 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1, 1] 40, MacroEdge.mk [4, 3, 1, 3, 1] 54, MacroEdge.mk [4, 3, 1, 3, 3] 56, MacroEdge.mk [4, 3, 1, 3, 7] 60, MacroEdge.mk [4, 3, 1, 7] 46, MacroEdge.mk [4, 3, 1, 9] 48, MacroEdge.mk [4, 3, 5] 32, MacroEdge.mk [4, 3, 7] 34, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9, 1] 34, MacroEdge.mk [4, 9, 3] 36, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_16_25_t229 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1] 31, MacroEdge.mk [3, 7, 3] 33, MacroEdge.mk [3, 7, 7] 37, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3, 1] 33, MacroEdge.mk [9, 3, 3] 35, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t230 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 2, 1, 1] 54, MacroEdge.mk [6, 2, 2, 1, 5] 58, MacroEdge.mk [6, 2, 2, 1, 7] 60, MacroEdge.mk [6, 2, 2, 5] 46, MacroEdge.mk [6, 2, 2, 7, 1] 60, MacroEdge.mk [6, 2, 6] 34, MacroEdge.mk [6, 2, 8] 36, MacroEdge.mk [6, 4, 1, 1, 1] 55, MacroEdge.mk [6, 4, 1, 1, 5] 59, MacroEdge.mk [6, 4, 1, 5] 47, MacroEdge.mk [6, 4, 1, 7, 1] 61, MacroEdge.mk [6, 4, 5] 35, MacroEdge.mk [6, 4, 7] 37, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 35, MacroEdge.mk [14, 1, 1] 36]
private def certK6_16_25_t231 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3] 17, MacroEdge.mk [5, 7, 2, 1, 1] 58, MacroEdge.mk [5, 9, 1, 1, 1] 59, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t232 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 2, 1] 41, MacroEdge.mk [6, 1, 2, 3] 43, MacroEdge.mk [6, 1, 2, 7] 47, MacroEdge.mk [6, 1, 2, 9, 1] 61, MacroEdge.mk [6, 1, 6] 33, MacroEdge.mk [6, 1, 8] 35, MacroEdge.mk [6, 3, 1] 30, MacroEdge.mk [6, 3, 5] 34, MacroEdge.mk [6, 3, 7, 1, 1] 60, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9, 1] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t233 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3] 19, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9, 1] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t234 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 31, MacroEdge.mk [8, 2, 5] 35, MacroEdge.mk [8, 2, 7, 1] 49, MacroEdge.mk [8, 6] 23, MacroEdge.mk [8, 8, 1] 37, MacroEdge.mk [10, 1, 1, 1] 44, MacroEdge.mk [10, 1, 1, 3, 1] 58, MacroEdge.mk [10, 1, 5] 36, MacroEdge.mk [10, 5] 24]
private def certK6_16_25_t235 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 2, 1] 55, MacroEdge.mk [7, 2, 1, 2, 3] 57, MacroEdge.mk [7, 2, 1, 2, 7] 61, MacroEdge.mk [7, 2, 1, 6] 47, MacroEdge.mk [7, 2, 1, 8] 49, MacroEdge.mk [7, 2, 3, 1] 44, MacroEdge.mk [7, 2, 3, 5] 48, MacroEdge.mk [7, 2, 7] 36, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7, 1, 1, 1] 61, MacroEdge.mk [13] 11]
private def certK6_16_25_t236 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 1] 41, MacroEdge.mk [6, 2, 1, 5] 45, MacroEdge.mk [6, 2, 1, 7, 1] 59, MacroEdge.mk [6, 2, 5] 33, MacroEdge.mk [6, 2, 7, 1] 47, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8, 1] 35, MacroEdge.mk [6, 8, 3, 1] 49, MacroEdge.mk [8, 1, 1, 1, 1] 54, MacroEdge.mk [8, 1, 1, 1, 3] 56, MacroEdge.mk [8, 1, 1, 1, 7] 60, MacroEdge.mk [8, 1, 1, 5] 46, MacroEdge.mk [8, 1, 1, 7] 48, MacroEdge.mk [8, 1, 5] 34, MacroEdge.mk [8, 1, 7, 1] 48, MacroEdge.mk [8, 1, 7, 3] 50, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t237 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1, 2, 1] 52, MacroEdge.mk [5, 1, 1, 2, 5] 56, MacroEdge.mk [5, 1, 1, 2, 7] 58, MacroEdge.mk [5, 1, 1, 6] 44, MacroEdge.mk [5, 1, 1, 8, 1] 58, MacroEdge.mk [5, 1, 1, 8, 3] 60, MacroEdge.mk [5, 1, 3, 1, 1] 53, MacroEdge.mk [5, 1, 3, 1, 5] 57, MacroEdge.mk [5, 1, 3, 1, 7] 59, MacroEdge.mk [5, 1, 3, 5] 45, MacroEdge.mk [5, 1, 3, 7, 1] 59, MacroEdge.mk [5, 1, 7] 33, MacroEdge.mk [5, 1, 9] 35, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3] 23]
private def certK6_16_25_t238 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22]
private def certK6_16_25_t239 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 28, MacroEdge.mk [5, 2, 3] 30, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 2, 9, 1, 1] 60, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1] 35, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3, 1, 1] 49]
private def certK6_16_25_t240 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 5, 2, 1, 1] 55, MacroEdge.mk [4, 5, 2, 1, 5] 59, MacroEdge.mk [4, 5, 2, 1, 7] 61, MacroEdge.mk [4, 5, 2, 5] 47, MacroEdge.mk [4, 5, 2, 7, 1] 61, MacroEdge.mk [4, 5, 6] 35, MacroEdge.mk [4, 5, 8] 37, MacroEdge.mk [4, 7, 1, 1, 1] 56, MacroEdge.mk [4, 7, 1, 1, 5] 60, MacroEdge.mk [4, 7, 1, 5] 48, MacroEdge.mk [4, 7, 5] 36, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 2, 1, 1] 57, MacroEdge.mk [10, 1, 2, 1, 3] 59, MacroEdge.mk [10, 1, 2, 5] 49, MacroEdge.mk [10, 1, 6] 37, MacroEdge.mk [10, 3, 1, 1] 46, MacroEdge.mk [14] 12]
private def certK6_16_25_t241 : List MacroEdge := [MacroEdge.mk [3, 1, 2, 1] 38, MacroEdge.mk [3, 1, 2, 3, 1] 52, MacroEdge.mk [3, 1, 2, 3, 5] 56, MacroEdge.mk [3, 1, 2, 3, 7] 58, MacroEdge.mk [3, 1, 2, 7] 44, MacroEdge.mk [3, 1, 2, 9, 1] 58, MacroEdge.mk [3, 1, 2, 9, 3] 60, MacroEdge.mk [3, 1, 6] 30, MacroEdge.mk [3, 1, 8] 32, MacroEdge.mk [3, 3, 1] 27, MacroEdge.mk [3, 3, 5, 2, 1] 56, MacroEdge.mk [3, 3, 5, 2, 5] 60, MacroEdge.mk [3, 3, 5, 6] 48, MacroEdge.mk [3, 3, 7, 1, 1] 57, MacroEdge.mk [3, 3, 7, 1, 5] 61, MacroEdge.mk [3, 3, 7, 5] 49, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9, 1, 2, 1] 58, MacroEdge.mk [3, 9, 1, 2, 5] 62, MacroEdge.mk [3, 9, 3, 1, 1] 59, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK6_16_25_t242 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3, 1] 32, MacroEdge.mk [8, 3, 3, 1, 1] 58, MacroEdge.mk [8, 3, 3, 1, 3] 60, MacroEdge.mk [8, 3, 3, 5] 50, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t243 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 33, MacroEdge.mk [11, 1, 3] 35]
private def certK6_16_25_t244 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 1] 39, MacroEdge.mk [4, 2, 1, 3, 1] 53, MacroEdge.mk [4, 2, 1, 3, 3] 55, MacroEdge.mk [4, 2, 1, 3, 7] 59, MacroEdge.mk [4, 2, 1, 7] 45, MacroEdge.mk [4, 2, 1, 9] 47, MacroEdge.mk [4, 2, 5] 31, MacroEdge.mk [4, 2, 7] 33, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8, 1] 33, MacroEdge.mk [4, 8, 3] 35, MacroEdge.mk [6, 1, 1] 28, MacroEdge.mk [6, 1, 5] 32, MacroEdge.mk [6, 1, 7, 1] 46, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1] 34, MacroEdge.mk [6, 7, 3, 1] 48, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3, 1] 36]
private def certK6_16_25_t245 : List MacroEdge := [MacroEdge.mk [5, 2, 2, 1] 41, MacroEdge.mk [5, 2, 2, 3, 1] 55, MacroEdge.mk [5, 2, 2, 3, 3] 57, MacroEdge.mk [5, 2, 2, 3, 7] 61, MacroEdge.mk [5, 2, 2, 7] 47, MacroEdge.mk [5, 2, 2, 9] 49, MacroEdge.mk [5, 2, 6] 33, MacroEdge.mk [5, 2, 8] 35, MacroEdge.mk [5, 4, 1] 30, MacroEdge.mk [5, 4, 5] 34, MacroEdge.mk [5, 4, 7, 1] 48, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1, 1, 1] 58, MacroEdge.mk [11, 2, 1, 1, 3] 60, MacroEdge.mk [11, 2, 1, 5] 50, MacroEdge.mk [13, 1, 1, 1] 47]
private def certK6_16_25_t246 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3] 16, MacroEdge.mk [4, 7, 2, 1] 45, MacroEdge.mk [4, 7, 2, 3] 47, MacroEdge.mk [4, 9, 1] 34, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_16_25_t247 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7] 19, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3] 21, MacroEdge.mk [13] 11]
private def certK6_16_25_t248 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 35, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t249 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 2, 1] 40, MacroEdge.mk [5, 1, 2, 5] 44, MacroEdge.mk [5, 1, 2, 7, 1] 58, MacroEdge.mk [5, 1, 6] 32, MacroEdge.mk [5, 1, 8, 1] 46, MacroEdge.mk [5, 1, 8, 3, 1] 60, MacroEdge.mk [5, 3, 1, 1, 1] 53, MacroEdge.mk [5, 3, 1, 1, 3] 55, MacroEdge.mk [5, 3, 1, 1, 7] 59, MacroEdge.mk [5, 3, 1, 5] 45, MacroEdge.mk [5, 3, 1, 7] 47, MacroEdge.mk [5, 3, 5] 33, MacroEdge.mk [5, 3, 7, 1] 47, MacroEdge.mk [5, 3, 7, 3] 49, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9, 1] 35, MacroEdge.mk [5, 9, 3] 37, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t250 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3] 18, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9, 1] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t251 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1, 1] 43, MacroEdge.mk [7, 3, 1, 3] 45, MacroEdge.mk [7, 3, 1, 7] 49, MacroEdge.mk [7, 3, 5] 35, MacroEdge.mk [7, 3, 7] 37, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9, 1] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t252 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 31, MacroEdge.mk [8, 2, 3] 33, MacroEdge.mk [8, 2, 7] 37, MacroEdge.mk [8, 6] 23, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 5] 24]
private def certK6_16_25_t253 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 1] 42, MacroEdge.mk [7, 2, 1, 3, 1] 56, MacroEdge.mk [7, 2, 1, 3, 5] 60, MacroEdge.mk [7, 2, 1, 7] 48, MacroEdge.mk [7, 2, 1, 9, 1] 62, MacroEdge.mk [7, 2, 5] 34, MacroEdge.mk [7, 2, 7] 36, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8, 1] 36, MacroEdge.mk [9, 1, 1] 31, MacroEdge.mk [9, 1, 5] 35, MacroEdge.mk [9, 1, 7, 1, 1] 61, MacroEdge.mk [9, 5] 23, MacroEdge.mk [13] 11]
private def certK6_16_25_t254 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 29, MacroEdge.mk [6, 2, 3, 1] 43, MacroEdge.mk [6, 2, 3, 3] 45, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 2, 9] 37, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7, 1] 36, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t255 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 26, MacroEdge.mk [3, 2, 3, 1] 40, MacroEdge.mk [3, 2, 3, 3, 1] 54, MacroEdge.mk [3, 2, 3, 3, 3] 56, MacroEdge.mk [3, 2, 3, 3, 7] 60, MacroEdge.mk [3, 2, 3, 7] 46, MacroEdge.mk [3, 2, 3, 9] 48, MacroEdge.mk [3, 2, 7] 32, MacroEdge.mk [3, 2, 9] 34, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 5, 2, 1] 44, MacroEdge.mk [5, 5, 2, 3, 1] 58, MacroEdge.mk [5, 5, 2, 3, 5] 62, MacroEdge.mk [5, 5, 6] 36, MacroEdge.mk [5, 7, 1] 33, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1] 35]
private def certK6_16_25_t256 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 34, MacroEdge.mk [12, 1, 3] 36]
private def certK6_16_25_t257 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 28, MacroEdge.mk [5, 2, 5, 2, 1] 57, MacroEdge.mk [5, 2, 5, 2, 5] 61, MacroEdge.mk [5, 2, 5, 6] 49, MacroEdge.mk [5, 2, 7, 1, 1] 58, MacroEdge.mk [5, 2, 7, 1, 5] 62, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8, 1] 34, MacroEdge.mk [5, 8, 3, 1, 1] 60, MacroEdge.mk [7, 1, 1, 1] 41, MacroEdge.mk [7, 1, 1, 3] 43, MacroEdge.mk [7, 1, 1, 7] 47, MacroEdge.mk [7, 1, 1, 9, 1] 61, MacroEdge.mk [7, 1, 5] 33, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1] 35, MacroEdge.mk [7, 7, 3] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3] 25]
private def certK6_16_25_t258 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 26, MacroEdge.mk [4, 1, 3] 28, MacroEdge.mk [4, 1, 7] 32, MacroEdge.mk [4, 1, 9, 1, 1] 58, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7] 20, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3] 22, MacroEdge.mk [14] 12]
private def certK6_16_25_t259 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1] 27, MacroEdge.mk [3, 3, 3, 1] 41, MacroEdge.mk [3, 3, 3, 3] 43, MacroEdge.mk [3, 3, 3, 7] 47, MacroEdge.mk [3, 3, 7] 33, MacroEdge.mk [3, 3, 9] 35, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9] 21, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK6_16_25_t260 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 2, 1] 43, MacroEdge.mk [8, 1, 2, 3, 1] 57, MacroEdge.mk [8, 1, 2, 3, 3] 59, MacroEdge.mk [8, 1, 2, 7] 49, MacroEdge.mk [8, 1, 6] 35, MacroEdge.mk [8, 1, 8] 37, MacroEdge.mk [8, 3, 1] 32, MacroEdge.mk [8, 3, 5] 36, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t261 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1, 2, 1] 57, MacroEdge.mk [9, 2, 1, 2, 5] 61, MacroEdge.mk [9, 2, 1, 6] 49, MacroEdge.mk [9, 2, 3, 1, 1] 58, MacroEdge.mk [9, 2, 3, 1, 5] 62, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1] 21]
private def certK6_16_25_t262 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 27, MacroEdge.mk [4, 2, 3, 1, 1] 53, MacroEdge.mk [4, 2, 3, 1, 3] 55, MacroEdge.mk [4, 2, 3, 1, 7] 59, MacroEdge.mk [4, 2, 3, 5] 45, MacroEdge.mk [4, 2, 3, 7] 47, MacroEdge.mk [4, 2, 7] 33, MacroEdge.mk [4, 2, 9, 1] 47, MacroEdge.mk [4, 2, 9, 3] 49, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 5, 2, 1] 45, MacroEdge.mk [6, 5, 2, 5] 49, MacroEdge.mk [6, 7, 1, 1, 1] 58, MacroEdge.mk [6, 7, 1, 1, 3] 60, MacroEdge.mk [6, 7, 1, 5] 50, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3, 1, 1, 1] 60]
private def certK6_16_25_t263 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23]
private def certK6_16_25_t264 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1] 28, MacroEdge.mk [4, 3, 3] 30, MacroEdge.mk [4, 3, 7] 34, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9] 22, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8, MacroEdge.mk [14, 2, 1] 37]
private def certK6_16_25_t265 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1, 1] 43, MacroEdge.mk [3, 7, 1, 3, 1] 57, MacroEdge.mk [3, 7, 1, 3, 5] 61, MacroEdge.mk [3, 7, 1, 7] 49, MacroEdge.mk [3, 7, 5] 35, MacroEdge.mk [3, 7, 7] 37, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3, 1, 1] 45, MacroEdge.mk [9, 3, 1, 3, 1] 59, MacroEdge.mk [9, 3, 5] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t266 : List MacroEdge := [MacroEdge.mk [2, 3, 1, 1] 38, MacroEdge.mk [2, 3, 1, 3] 40, MacroEdge.mk [2, 3, 1, 7] 44, MacroEdge.mk [2, 3, 1, 9, 1] 58, MacroEdge.mk [2, 3, 5] 30, MacroEdge.mk [2, 3, 7] 32, MacroEdge.mk [2, 7] 18, MacroEdge.mk [2, 9, 1] 32, MacroEdge.mk [2, 9, 3] 34, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1, 1] 36]
private def certK6_16_25_t267 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1] 29, MacroEdge.mk [5, 3, 3, 1] 43, MacroEdge.mk [5, 3, 3, 3, 1] 57, MacroEdge.mk [5, 3, 3, 3, 3] 59, MacroEdge.mk [5, 3, 3, 7] 49, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9] 23, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t268 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1] 30, MacroEdge.mk [6, 3, 3] 32, MacroEdge.mk [6, 3, 7] 36, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9] 24, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t269 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1] 31, MacroEdge.mk [7, 3, 3, 1] 45, MacroEdge.mk [7, 3, 3, 3, 1] 59, MacroEdge.mk [7, 3, 7] 37, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9] 25, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t270 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 32, MacroEdge.mk [10, 1, 3, 1, 1] 58, MacroEdge.mk [10, 1, 3, 5] 50, MacroEdge.mk [10, 5] 24]
private def certK6_16_25_t271 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 31, MacroEdge.mk [9, 1, 3] 33, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t272 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1, 2, 1] 55, MacroEdge.mk [8, 1, 1, 2, 5] 59, MacroEdge.mk [8, 1, 1, 6] 47, MacroEdge.mk [8, 1, 1, 8, 1] 61, MacroEdge.mk [8, 1, 3, 1, 1] 56, MacroEdge.mk [8, 1, 3, 1, 5] 60, MacroEdge.mk [8, 1, 3, 5] 48, MacroEdge.mk [8, 1, 7] 36, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t273 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 1] 38, MacroEdge.mk [3, 2, 1, 5] 42, MacroEdge.mk [3, 2, 1, 7, 1] 56, MacroEdge.mk [3, 2, 1, 7, 3] 58, MacroEdge.mk [3, 2, 5] 30, MacroEdge.mk [3, 2, 7, 1] 44, MacroEdge.mk [3, 2, 7, 3, 1] 58, MacroEdge.mk [3, 2, 7, 3, 3] 60, MacroEdge.mk [3, 2, 7, 7] 50, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5, 1, 1, 1, 1] 51, MacroEdge.mk [5, 1, 1, 1, 5] 55, MacroEdge.mk [5, 1, 1, 1, 7] 57, MacroEdge.mk [5, 1, 1, 5] 43, MacroEdge.mk [5, 1, 1, 7, 1] 57, MacroEdge.mk [5, 1, 1, 7, 3] 59, MacroEdge.mk [5, 1, 5] 31, MacroEdge.mk [5, 1, 7, 1] 45, MacroEdge.mk [5, 1, 7, 3, 1] 59, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1] 35, MacroEdge.mk [11, 3, 3, 1, 1] 61]
private def certK6_16_25_t274 : List MacroEdge := [MacroEdge.mk [4, 2, 2, 1, 1] 52, MacroEdge.mk [4, 2, 2, 1, 3] 54, MacroEdge.mk [4, 2, 2, 1, 7] 58, MacroEdge.mk [4, 2, 2, 1, 9] 60, MacroEdge.mk [4, 2, 2, 5] 44, MacroEdge.mk [4, 2, 2, 7] 46, MacroEdge.mk [4, 2, 6] 32, MacroEdge.mk [4, 2, 8, 1] 46, MacroEdge.mk [4, 2, 8, 3] 48, MacroEdge.mk [4, 4, 1, 1] 41, MacroEdge.mk [4, 4, 1, 5] 45, MacroEdge.mk [4, 4, 1, 7, 1] 59, MacroEdge.mk [4, 4, 5] 33, MacroEdge.mk [4, 4, 7, 1] 47, MacroEdge.mk [4, 4, 7, 3, 1] 61, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1, 1] 45, MacroEdge.mk [10, 2, 1, 3, 1] 59, MacroEdge.mk [10, 2, 5] 37, MacroEdge.mk [12, 1, 1] 34]
private def certK6_16_25_t275 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 29, MacroEdge.mk [7, 1, 3] 31, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 1, 9, 1, 1] 61, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23]
private def certK6_16_25_t276 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 1] 38, MacroEdge.mk [4, 1, 1, 3, 1] 52, MacroEdge.mk [4, 1, 1, 3, 3] 54, MacroEdge.mk [4, 1, 1, 3, 7] 58, MacroEdge.mk [4, 1, 1, 7] 44, MacroEdge.mk [4, 1, 1, 9] 46, MacroEdge.mk [4, 1, 5] 30, MacroEdge.mk [4, 1, 7] 32, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7, 1] 32, MacroEdge.mk [4, 7, 3] 34, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3] 22, MacroEdge.mk [14] 12]
private def certK6_16_25_t277 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3] 15, MacroEdge.mk [3, 7, 2, 1, 1] 56, MacroEdge.mk [3, 7, 2, 1, 3] 58, MacroEdge.mk [3, 7, 2, 1, 7] 62, MacroEdge.mk [3, 7, 2, 5] 48, MacroEdge.mk [3, 7, 2, 7] 50, MacroEdge.mk [3, 7, 6] 36, MacroEdge.mk [3, 9, 1, 1] 45, MacroEdge.mk [3, 9, 1, 5] 49, MacroEdge.mk [7, 2, 2, 1, 1] 55, MacroEdge.mk [7, 2, 2, 1, 3] 57, MacroEdge.mk [7, 2, 2, 1, 7] 61, MacroEdge.mk [7, 2, 2, 5] 47, MacroEdge.mk [7, 2, 2, 7] 49, MacroEdge.mk [7, 2, 6] 35, MacroEdge.mk [7, 2, 8, 1] 49, MacroEdge.mk [7, 4, 1, 1] 44, MacroEdge.mk [7, 4, 1, 5] 48, MacroEdge.mk [7, 4, 5] 36, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9] 7, MacroEdge.mk [13, 2, 1, 1] 48]
private def certK6_16_25_t278 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3] 20, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t279 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 32, MacroEdge.mk [9, 2, 5] 36, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1, 1, 1] 45, MacroEdge.mk [11, 1, 1, 3, 1] 59, MacroEdge.mk [11, 1, 5] 37]
private def certK6_16_25_t280 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1, 2, 1] 53, MacroEdge.mk [6, 1, 1, 2, 3] 55, MacroEdge.mk [6, 1, 1, 2, 7] 59, MacroEdge.mk [6, 1, 1, 6] 45, MacroEdge.mk [6, 1, 1, 8] 47, MacroEdge.mk [6, 1, 3, 1] 42, MacroEdge.mk [6, 1, 3, 5] 46, MacroEdge.mk [6, 1, 3, 7, 1] 60, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 1, 9, 1] 48, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3] 24]
private def certK6_16_25_t281 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 34, MacroEdge.mk [11, 2, 3, 1] 48, MacroEdge.mk [11, 2, 3, 3] 50, MacroEdge.mk [13, 1] 23]
private def certK6_16_25_t282 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 2, 1] 39, MacroEdge.mk [4, 1, 2, 3, 1] 53, MacroEdge.mk [4, 1, 2, 3, 3] 55, MacroEdge.mk [4, 1, 2, 3, 7] 59, MacroEdge.mk [4, 1, 2, 7] 45, MacroEdge.mk [4, 1, 2, 9] 47, MacroEdge.mk [4, 1, 6] 31, MacroEdge.mk [4, 1, 8] 33, MacroEdge.mk [4, 3, 1] 28, MacroEdge.mk [4, 3, 5] 32, MacroEdge.mk [4, 3, 7, 1] 46, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9, 1] 34, MacroEdge.mk [4, 9, 3, 1] 48, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8, MacroEdge.mk [14] 12]
private def certK6_16_25_t283 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1] 31, MacroEdge.mk [3, 7, 3, 1] 45, MacroEdge.mk [3, 7, 3, 3, 1] 59, MacroEdge.mk [3, 7, 7] 37, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3, 1] 33, MacroEdge.mk [9, 3, 3, 1] 47, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t284 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1, 1] 47, MacroEdge.mk [14, 1, 1, 1, 1] 60]
private def certK6_16_25_t285 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3] 17, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9, 1] 35, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t286 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 2, 1, 1] 53, MacroEdge.mk [6, 1, 2, 1, 5] 57, MacroEdge.mk [6, 1, 2, 1, 7] 59, MacroEdge.mk [6, 1, 2, 5] 45, MacroEdge.mk [6, 1, 2, 7, 1] 59, MacroEdge.mk [6, 1, 2, 7, 3] 61, MacroEdge.mk [6, 1, 6] 33, MacroEdge.mk [6, 1, 8] 35, MacroEdge.mk [6, 3, 1, 1, 1] 54, MacroEdge.mk [6, 3, 1, 1, 5] 58, MacroEdge.mk [6, 3, 1, 1, 7] 60, MacroEdge.mk [6, 3, 1, 5] 46, MacroEdge.mk [6, 3, 1, 7, 1] 60, MacroEdge.mk [6, 3, 5] 34, MacroEdge.mk [6, 3, 7] 36, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9] 24, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t287 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3] 19, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9, 1, 1] 49, MacroEdge.mk [11, 2, 2, 1] 47, MacroEdge.mk [11, 2, 2, 3] 49, MacroEdge.mk [11, 4, 1] 36, MacroEdge.mk [13] 11]
private def certK6_16_25_t288 : List MacroEdge := [MacroEdge.mk [2, 2, 2, 1] 38, MacroEdge.mk [2, 2, 2, 5] 42, MacroEdge.mk [2, 2, 2, 7, 1] 56, MacroEdge.mk [2, 2, 2, 7, 3] 58, MacroEdge.mk [2, 2, 6] 30, MacroEdge.mk [2, 2, 8, 1] 44, MacroEdge.mk [2, 2, 8, 3, 1] 58, MacroEdge.mk [2, 2, 8, 3, 3] 60, MacroEdge.mk [2, 2, 8, 7] 50, MacroEdge.mk [2, 4, 1, 1, 1] 51, MacroEdge.mk [2, 4, 1, 1, 5] 55, MacroEdge.mk [2, 4, 1, 1, 7] 57, MacroEdge.mk [2, 4, 1, 5] 43, MacroEdge.mk [2, 4, 1, 7, 1] 57, MacroEdge.mk [2, 4, 1, 7, 3] 59, MacroEdge.mk [2, 4, 5] 31, MacroEdge.mk [2, 4, 7, 1] 45, MacroEdge.mk [2, 4, 7, 3, 1] 59, MacroEdge.mk [2, 8] 19, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 1] 43, MacroEdge.mk [8, 2, 1, 3, 1] 57, MacroEdge.mk [8, 2, 1, 3, 3] 59, MacroEdge.mk [8, 2, 1, 7] 49, MacroEdge.mk [8, 2, 5] 35, MacroEdge.mk [8, 2, 7] 37, MacroEdge.mk [8, 6] 23, MacroEdge.mk [8, 8, 1] 37, MacroEdge.mk [10, 1, 1] 32, MacroEdge.mk [10, 1, 5] 36, MacroEdge.mk [14] 12]
private def certK6_16_25_t289 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 30, MacroEdge.mk [7, 2, 3, 1] 44, MacroEdge.mk [7, 2, 3, 3, 1] 58, MacroEdge.mk [7, 2, 3, 3, 3] 60, MacroEdge.mk [7, 2, 3, 7] 50, MacroEdge.mk [7, 2, 7] 36, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7, 1] 37]
private def certK6_16_25_t290 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 29, MacroEdge.mk [6, 2, 5] 33, MacroEdge.mk [6, 2, 7, 1, 1] 59, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8, 1] 35, MacroEdge.mk [6, 8, 3, 1, 1] 61, MacroEdge.mk [8, 1, 1, 1] 42, MacroEdge.mk [8, 1, 1, 3, 1] 56, MacroEdge.mk [8, 1, 1, 3, 3] 58, MacroEdge.mk [8, 1, 1, 7] 48, MacroEdge.mk [8, 1, 1, 9] 50, MacroEdge.mk [8, 1, 5] 34, MacroEdge.mk [8, 1, 7] 36, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7, 1] 36, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t291 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 27, MacroEdge.mk [5, 1, 3] 29, MacroEdge.mk [5, 1, 7] 33, MacroEdge.mk [5, 1, 9, 1] 47, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3] 23]
private def certK6_16_25_t292 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 33, MacroEdge.mk [10, 2, 3, 1, 1] 59, MacroEdge.mk [10, 6] 25, MacroEdge.mk [12, 1] 22]
private def certK6_16_25_t293 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 2, 1] 53, MacroEdge.mk [5, 2, 1, 2, 5] 57, MacroEdge.mk [5, 2, 1, 2, 7] 59, MacroEdge.mk [5, 2, 1, 6] 45, MacroEdge.mk [5, 2, 1, 8, 1] 59, MacroEdge.mk [5, 2, 1, 8, 3] 61, MacroEdge.mk [5, 2, 3, 1, 1] 54, MacroEdge.mk [5, 2, 3, 1, 5] 58, MacroEdge.mk [5, 2, 3, 1, 7] 60, MacroEdge.mk [5, 2, 3, 5] 46, MacroEdge.mk [5, 2, 3, 7, 1] 60, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 2, 9] 36, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 5, 2, 1, 1] 58, MacroEdge.mk [7, 5, 2, 1, 3] 60, MacroEdge.mk [7, 5, 2, 5] 50, MacroEdge.mk [7, 7, 1, 1] 47, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1, 2, 1] 48, MacroEdge.mk [13, 3, 1, 1, 1] 61]
private def certK6_16_25_t294 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7, 1, 1] 44, MacroEdge.mk [4, 7, 1, 3] 46, MacroEdge.mk [4, 7, 5] 36, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1, 1] 46, MacroEdge.mk [14] 12]
private def certK6_16_25_t295 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1, 1] 39, MacroEdge.mk [3, 3, 1, 3, 1] 53, MacroEdge.mk [3, 3, 1, 3, 5] 57, MacroEdge.mk [3, 3, 1, 3, 7] 59, MacroEdge.mk [3, 3, 1, 7] 45, MacroEdge.mk [3, 3, 1, 9, 1] 59, MacroEdge.mk [3, 3, 5] 31, MacroEdge.mk [3, 3, 7] 33, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9, 1] 33, MacroEdge.mk [3, 9, 3] 35, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK6_16_25_t296 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3, 1] 32, MacroEdge.mk [8, 3, 3, 1] 46, MacroEdge.mk [8, 3, 3, 3] 48, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t297 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 33, MacroEdge.mk [11, 1, 3, 1] 47]
private def certK6_16_25_t298 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 1, 1] 51, MacroEdge.mk [4, 2, 1, 1, 3] 53, MacroEdge.mk [4, 2, 1, 1, 7] 57, MacroEdge.mk [4, 2, 1, 1, 9] 59, MacroEdge.mk [4, 2, 1, 5] 43, MacroEdge.mk [4, 2, 1, 7] 45, MacroEdge.mk [4, 2, 5] 31, MacroEdge.mk [4, 2, 7, 1] 45, MacroEdge.mk [4, 2, 7, 3] 47, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8, 1] 33, MacroEdge.mk [4, 8, 3] 35, MacroEdge.mk [6, 1, 1, 1] 40, MacroEdge.mk [6, 1, 1, 5] 44, MacroEdge.mk [6, 1, 1, 7, 1] 58, MacroEdge.mk [6, 1, 5] 32, MacroEdge.mk [6, 1, 7, 1] 46, MacroEdge.mk [6, 1, 7, 3, 1] 60, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1] 34, MacroEdge.mk [6, 7, 3, 1] 48, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t299 : List MacroEdge := [MacroEdge.mk [5, 2, 2, 1] 41, MacroEdge.mk [5, 2, 2, 5] 45, MacroEdge.mk [5, 2, 2, 7, 1] 59, MacroEdge.mk [5, 2, 6] 33, MacroEdge.mk [5, 2, 8, 1] 47, MacroEdge.mk [5, 2, 8, 3, 1] 61, MacroEdge.mk [5, 4, 1, 1, 1] 54, MacroEdge.mk [5, 4, 1, 1, 3] 56, MacroEdge.mk [5, 4, 1, 1, 7] 60, MacroEdge.mk [5, 4, 1, 5] 46, MacroEdge.mk [5, 4, 1, 7] 48, MacroEdge.mk [5, 4, 5] 34, MacroEdge.mk [5, 4, 7, 1] 48, MacroEdge.mk [5, 4, 7, 3] 50, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1, 1] 46, MacroEdge.mk [11, 2, 1, 3] 48, MacroEdge.mk [13, 1, 1] 35]
private def certK6_16_25_t300 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3] 16, MacroEdge.mk [4, 7, 2, 1] 45, MacroEdge.mk [4, 7, 2, 5] 49, MacroEdge.mk [4, 9, 1, 1, 1] 58, MacroEdge.mk [4, 9, 1, 1, 3] 60, MacroEdge.mk [4, 9, 1, 5] 50, MacroEdge.mk [8, 2, 2, 1, 1] 56, MacroEdge.mk [8, 2, 2, 1, 5] 60, MacroEdge.mk [8, 2, 2, 5] 48, MacroEdge.mk [8, 2, 6] 36, MacroEdge.mk [8, 4, 1, 1, 1] 57, MacroEdge.mk [8, 4, 1, 1, 5] 61, MacroEdge.mk [8, 4, 1, 5] 49, MacroEdge.mk [8, 4, 5] 37, MacroEdge.mk [10] 8, MacroEdge.mk [14, 2, 1] 37]
private def certK6_16_25_t301 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7] 19, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3] 21, MacroEdge.mk [13] 11]
private def certK6_16_25_t302 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK6_16_25_t303 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 2, 1] 40, MacroEdge.mk [5, 1, 2, 3, 1] 54, MacroEdge.mk [5, 1, 2, 3, 5] 58, MacroEdge.mk [5, 1, 2, 3, 7] 60, MacroEdge.mk [5, 1, 2, 7] 46, MacroEdge.mk [5, 1, 2, 9, 1] 60, MacroEdge.mk [5, 1, 6] 32, MacroEdge.mk [5, 1, 8] 34, MacroEdge.mk [5, 3, 1] 29, MacroEdge.mk [5, 3, 5, 2, 1] 58, MacroEdge.mk [5, 3, 5, 2, 5] 62, MacroEdge.mk [5, 3, 7, 1, 1] 59, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9, 1] 35, MacroEdge.mk [5, 9, 3, 1, 1] 61, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t304 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3] 18, MacroEdge.mk [6, 7, 2, 1] 47, MacroEdge.mk [6, 7, 2, 3] 49, MacroEdge.mk [6, 9, 1] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t305 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 2, 1] 42, MacroEdge.mk [7, 1, 2, 5] 46, MacroEdge.mk [7, 1, 2, 7, 1] 60, MacroEdge.mk [7, 1, 6] 34, MacroEdge.mk [7, 1, 8, 1] 48, MacroEdge.mk [7, 3, 1, 1, 1] 55, MacroEdge.mk [7, 3, 1, 1, 3] 57, MacroEdge.mk [7, 3, 1, 1, 7] 61, MacroEdge.mk [7, 3, 1, 5] 47, MacroEdge.mk [7, 3, 1, 7] 49, MacroEdge.mk [7, 3, 5] 35, MacroEdge.mk [7, 3, 7, 1] 49, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9] 25, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t306 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 31, MacroEdge.mk [8, 2, 3, 1] 45, MacroEdge.mk [8, 2, 3, 3] 47, MacroEdge.mk [8, 2, 7] 37, MacroEdge.mk [8, 6] 23, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 5] 24]
private def certK6_16_25_t307 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 30, MacroEdge.mk [7, 2, 5] 34, MacroEdge.mk [7, 2, 7, 1, 1] 60, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8, 1] 36, MacroEdge.mk [9, 1, 1, 1] 43, MacroEdge.mk [9, 1, 1, 3] 45, MacroEdge.mk [9, 1, 5] 35, MacroEdge.mk [9, 1, 7] 37, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7, 1] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t308 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 29, MacroEdge.mk [6, 2, 3, 1, 1] 55, MacroEdge.mk [6, 2, 3, 1, 3] 57, MacroEdge.mk [6, 2, 3, 1, 7] 61, MacroEdge.mk [6, 2, 3, 5] 47, MacroEdge.mk [6, 2, 3, 7] 49, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 2, 9, 1] 49, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 5, 2, 1] 47, MacroEdge.mk [8, 7, 1, 1, 1] 60, MacroEdge.mk [12] 10]
private def certK6_16_25_t309 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 26, MacroEdge.mk [3, 2, 3] 28, MacroEdge.mk [3, 2, 7] 32, MacroEdge.mk [3, 2, 9, 1] 46, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7, 1, 1] 45, MacroEdge.mk [5, 7, 5] 37, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1] 35]
private def certK6_16_25_t310 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 34, MacroEdge.mk [12, 1, 3, 1, 1] 60]
private def certK6_16_25_t311 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 1, 1] 52, MacroEdge.mk [5, 2, 1, 1, 5] 56, MacroEdge.mk [5, 2, 1, 1, 7] 58, MacroEdge.mk [5, 2, 1, 5] 44, MacroEdge.mk [5, 2, 1, 7, 1] 58, MacroEdge.mk [5, 2, 1, 7, 3] 60, MacroEdge.mk [5, 2, 5] 32, MacroEdge.mk [5, 2, 7, 1] 46, MacroEdge.mk [5, 2, 7, 3, 1] 60, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7, 1, 1, 1, 1] 53, MacroEdge.mk [7, 1, 1, 1, 5] 57, MacroEdge.mk [7, 1, 1, 1, 7] 59, MacroEdge.mk [7, 1, 1, 5] 45, MacroEdge.mk [7, 1, 1, 7, 1] 59, MacroEdge.mk [7, 1, 1, 7, 3] 61, MacroEdge.mk [7, 1, 5] 33, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t312 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 26, MacroEdge.mk [4, 1, 3, 1, 1] 52, MacroEdge.mk [4, 1, 3, 1, 3] 54, MacroEdge.mk [4, 1, 3, 1, 7] 58, MacroEdge.mk [4, 1, 3, 5] 44, MacroEdge.mk [4, 1, 3, 7] 46, MacroEdge.mk [4, 1, 7] 32, MacroEdge.mk [4, 1, 9, 1] 46, MacroEdge.mk [4, 1, 9, 3] 48, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7] 20, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3] 22, MacroEdge.mk [14] 12]
private def certK6_16_25_t313 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1, 2, 1] 52, MacroEdge.mk [3, 3, 1, 2, 5] 56, MacroEdge.mk [3, 3, 1, 2, 7] 58, MacroEdge.mk [3, 3, 1, 6] 44, MacroEdge.mk [3, 3, 1, 8, 1] 58, MacroEdge.mk [3, 3, 1, 8, 3] 60, MacroEdge.mk [3, 3, 3, 1, 1] 53, MacroEdge.mk [3, 3, 3, 1, 5] 57, MacroEdge.mk [3, 3, 3, 1, 7] 59, MacroEdge.mk [3, 3, 3, 5] 45, MacroEdge.mk [3, 3, 3, 7, 1] 59, MacroEdge.mk [3, 3, 7] 33, MacroEdge.mk [3, 3, 9] 35, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9] 21, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK6_16_25_t314 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 2, 1, 1] 55, MacroEdge.mk [8, 1, 2, 1, 5] 59, MacroEdge.mk [8, 1, 2, 1, 7] 61, MacroEdge.mk [8, 1, 2, 5] 47, MacroEdge.mk [8, 1, 2, 7, 1] 61, MacroEdge.mk [8, 1, 6] 35, MacroEdge.mk [8, 1, 8] 37, MacroEdge.mk [8, 3, 1, 1, 1] 56, MacroEdge.mk [8, 3, 1, 1, 5] 60, MacroEdge.mk [8, 3, 1, 5] 48, MacroEdge.mk [8, 3, 1, 7, 1] 62, MacroEdge.mk [8, 3, 5] 36, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t315 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 32, MacroEdge.mk [9, 2, 3, 1] 46, MacroEdge.mk [9, 2, 3, 3, 1] 60, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1] 21]
private def certK6_16_25_t316 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 27, MacroEdge.mk [4, 2, 3] 29, MacroEdge.mk [4, 2, 7, 2, 1] 58, MacroEdge.mk [4, 2, 7, 2, 5] 62, MacroEdge.mk [4, 2, 9, 1, 1] 59, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1, 1] 46, MacroEdge.mk [6, 7, 1, 3] 48, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3, 1, 1] 48]
private def certK6_16_25_t317 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1, 1] 35, MacroEdge.mk [13, 1, 3, 1] 49]
private def certK6_16_25_t318 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1, 2, 1] 53, MacroEdge.mk [4, 3, 1, 2, 3] 55, MacroEdge.mk [4, 3, 1, 2, 7] 59, MacroEdge.mk [4, 3, 1, 6] 45, MacroEdge.mk [4, 3, 1, 8] 47, MacroEdge.mk [4, 3, 3, 1] 42, MacroEdge.mk [4, 3, 3, 5] 46, MacroEdge.mk [4, 3, 3, 7, 1] 60, MacroEdge.mk [4, 3, 7] 34, MacroEdge.mk [4, 3, 9, 1] 48, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9] 22, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8, MacroEdge.mk [14] 12]
private def certK6_16_25_t319 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5, 2, 1, 1] 54, MacroEdge.mk [3, 5, 2, 1, 3] 56, MacroEdge.mk [3, 5, 2, 1, 7] 60, MacroEdge.mk [3, 5, 2, 5] 46, MacroEdge.mk [3, 5, 2, 7] 48, MacroEdge.mk [3, 5, 6] 34, MacroEdge.mk [3, 5, 8, 1] 48, MacroEdge.mk [3, 5, 8, 3] 50, MacroEdge.mk [3, 7, 1, 1] 43, MacroEdge.mk [3, 7, 1, 5] 47, MacroEdge.mk [3, 7, 1, 7, 1] 61, MacroEdge.mk [3, 7, 5] 35, MacroEdge.mk [3, 7, 7, 1] 49, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 2, 1] 44, MacroEdge.mk [9, 1, 2, 5] 48, MacroEdge.mk [9, 1, 6] 36, MacroEdge.mk [9, 3, 1, 1, 1] 57, MacroEdge.mk [9, 3, 1, 1, 3] 59, MacroEdge.mk [9, 3, 1, 5] 49, MacroEdge.mk [9, 3, 5] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t320 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1, 1] 36]
private def certK6_16_25_t321 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1, 2, 1] 54, MacroEdge.mk [5, 3, 1, 2, 5] 58, MacroEdge.mk [5, 3, 1, 2, 7] 60, MacroEdge.mk [5, 3, 1, 6] 46, MacroEdge.mk [5, 3, 1, 8, 1] 60, MacroEdge.mk [5, 3, 3, 1, 1] 55, MacroEdge.mk [5, 3, 3, 1, 5] 59, MacroEdge.mk [5, 3, 3, 5] 47, MacroEdge.mk [5, 3, 3, 7, 1] 61, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 3, 9] 37, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9] 23, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t322 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1, 2, 1] 55, MacroEdge.mk [6, 3, 1, 2, 3] 57, MacroEdge.mk [6, 3, 1, 2, 7] 61, MacroEdge.mk [6, 3, 1, 6] 47, MacroEdge.mk [6, 3, 1, 8] 49, MacroEdge.mk [6, 3, 3, 1] 44, MacroEdge.mk [6, 3, 3, 5] 48, MacroEdge.mk [6, 3, 7] 36, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9] 24, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t323 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1, 2, 1] 56, MacroEdge.mk [7, 3, 1, 2, 5] 60, MacroEdge.mk [7, 3, 1, 6] 48, MacroEdge.mk [7, 3, 1, 8, 1] 62, MacroEdge.mk [7, 3, 3, 1, 1] 57, MacroEdge.mk [7, 3, 3, 1, 5] 61, MacroEdge.mk [7, 3, 3, 5] 49, MacroEdge.mk [7, 3, 7] 37, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9] 25, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t324 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 32, MacroEdge.mk [10, 1, 3, 1] 46, MacroEdge.mk [10, 1, 3, 3] 48]
private def certK6_16_25_t325 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 31, MacroEdge.mk [9, 1, 3, 1] 45, MacroEdge.mk [9, 1, 3, 3, 1] 59, MacroEdge.mk [9, 1, 7] 37, MacroEdge.mk [9, 5] 23, MacroEdge.mk [13] 11]
private def certK6_16_25_t326 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 30, MacroEdge.mk [8, 1, 3, 1] 44, MacroEdge.mk [8, 1, 3, 3] 46, MacroEdge.mk [8, 1, 7] 36, MacroEdge.mk [8, 5] 22, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t327 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 1] 38, MacroEdge.mk [3, 2, 1, 3] 40, MacroEdge.mk [3, 2, 1, 7] 44, MacroEdge.mk [3, 2, 1, 9, 1] 58, MacroEdge.mk [3, 2, 5] 30, MacroEdge.mk [3, 2, 7] 32, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8, 1] 32, MacroEdge.mk [3, 8, 3] 34, MacroEdge.mk [5, 1, 1] 27, MacroEdge.mk [5, 1, 5] 31, MacroEdge.mk [5, 1, 7, 1, 1] 57, MacroEdge.mk [5, 1, 7, 1, 3] 59, MacroEdge.mk [5, 1, 7, 5] 49, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7, 1] 33, MacroEdge.mk [5, 7, 3, 1, 1] 59, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1] 35]
private def certK6_16_25_t328 : List MacroEdge := [MacroEdge.mk [4, 2, 2, 1] 40, MacroEdge.mk [4, 2, 2, 3] 42, MacroEdge.mk [4, 2, 2, 7] 46, MacroEdge.mk [4, 2, 2, 9, 1] 60, MacroEdge.mk [4, 2, 6] 32, MacroEdge.mk [4, 2, 8] 34, MacroEdge.mk [4, 4, 1] 29, MacroEdge.mk [4, 4, 5] 33, MacroEdge.mk [4, 4, 7, 1, 1] 59, MacroEdge.mk [4, 4, 7, 1, 3] 61, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1, 1, 1] 57, MacroEdge.mk [10, 2, 1, 1, 5] 61, MacroEdge.mk [10, 2, 1, 5] 49, MacroEdge.mk [10, 2, 5] 37, MacroEdge.mk [12, 1, 1, 1, 1] 58, MacroEdge.mk [12, 1, 1, 1, 5] 62]
private def certK6_16_25_t329 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 29, MacroEdge.mk [7, 1, 3, 1] 43, MacroEdge.mk [7, 1, 3, 3, 1] 57, MacroEdge.mk [7, 1, 3, 3, 5] 61, MacroEdge.mk [7, 1, 3, 7] 49, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 1, 9] 37, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3] 25]
private def certK6_16_25_t330 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 26, MacroEdge.mk [4, 1, 5, 2, 1] 55, MacroEdge.mk [4, 1, 5, 2, 5] 59, MacroEdge.mk [4, 1, 5, 2, 7] 61, MacroEdge.mk [4, 1, 5, 6] 47, MacroEdge.mk [4, 1, 5, 8, 1] 61, MacroEdge.mk [4, 1, 7, 1, 1] 56, MacroEdge.mk [4, 1, 7, 1, 5] 60, MacroEdge.mk [4, 1, 7, 5] 48, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7, 1, 2, 1] 57, MacroEdge.mk [4, 7, 1, 2, 5] 61, MacroEdge.mk [4, 7, 1, 6] 49, MacroEdge.mk [4, 7, 3, 1, 1] 58, MacroEdge.mk [4, 7, 3, 1, 5] 62, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1] 34, MacroEdge.mk [10, 3, 3] 36, MacroEdge.mk [14] 12]
private def certK6_16_25_t331 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3] 15, MacroEdge.mk [3, 7, 2, 1] 44, MacroEdge.mk [3, 7, 2, 3, 1] 58, MacroEdge.mk [3, 7, 6] 36, MacroEdge.mk [3, 9, 1] 33, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13, 2, 1] 36]
private def certK6_16_25_t332 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3] 20, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t333 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1, 1] 44, MacroEdge.mk [9, 2, 1, 5] 48, MacroEdge.mk [9, 2, 5] 36, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1, 1, 1, 1] 57, MacroEdge.mk [11, 1, 1, 1, 3] 59, MacroEdge.mk [11, 1, 1, 5] 49, MacroEdge.mk [11, 1, 5] 37]
private def certK6_16_25_t334 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 28, MacroEdge.mk [6, 1, 3, 1] 42, MacroEdge.mk [6, 1, 3, 3] 44, MacroEdge.mk [6, 1, 3, 7] 48, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 1, 9] 36, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3] 24]
private def certK6_16_25_t335 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 34, MacroEdge.mk [11, 2, 3] 36, MacroEdge.mk [13, 1] 23]
private def certK6_16_25_t336 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 2, 1, 1] 51, MacroEdge.mk [4, 1, 2, 1, 3] 53, MacroEdge.mk [4, 1, 2, 1, 7] 57, MacroEdge.mk [4, 1, 2, 1, 9] 59, MacroEdge.mk [4, 1, 2, 5] 43, MacroEdge.mk [4, 1, 2, 7] 45, MacroEdge.mk [4, 1, 6] 31, MacroEdge.mk [4, 1, 8, 1] 45, MacroEdge.mk [4, 1, 8, 3] 47, MacroEdge.mk [4, 3, 1, 1] 40, MacroEdge.mk [4, 3, 1, 5] 44, MacroEdge.mk [4, 3, 1, 7, 1] 58, MacroEdge.mk [4, 3, 5] 32, MacroEdge.mk [4, 3, 7, 1] 46, MacroEdge.mk [4, 3, 7, 3, 1] 60, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9, 1] 34, MacroEdge.mk [4, 9, 3, 1] 48, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8, MacroEdge.mk [14] 12]
private def certK6_16_25_t337 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1] 31, MacroEdge.mk [3, 7, 3, 1, 1] 57, MacroEdge.mk [3, 7, 3, 1, 3] 59, MacroEdge.mk [3, 7, 3, 5] 49, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3, 1] 33, MacroEdge.mk [9, 3, 3] 35, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t338 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 35, MacroEdge.mk [14, 1, 1] 36]
private def certK6_16_25_t339 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3] 17, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9, 1, 1] 47, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t340 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1, 1] 42, MacroEdge.mk [6, 3, 1, 3, 1] 56, MacroEdge.mk [6, 3, 1, 3, 5] 60, MacroEdge.mk [6, 3, 1, 7] 48, MacroEdge.mk [6, 3, 1, 9, 1] 62, MacroEdge.mk [6, 3, 5] 34, MacroEdge.mk [6, 3, 7] 36, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9, 1] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t341 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3] 19, MacroEdge.mk [7, 7, 2, 1] 48, MacroEdge.mk [7, 9, 1, 1, 1] 61, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t342 : List MacroEdge := [MacroEdge.mk [2, 2, 2, 1] 38, MacroEdge.mk [2, 2, 2, 3] 40, MacroEdge.mk [2, 2, 2, 7] 44, MacroEdge.mk [2, 2, 2, 9, 1] 58, MacroEdge.mk [2, 2, 6] 30, MacroEdge.mk [2, 2, 8] 32, MacroEdge.mk [2, 4, 1] 27, MacroEdge.mk [2, 4, 5] 31, MacroEdge.mk [2, 4, 7, 1, 1] 57, MacroEdge.mk [2, 4, 7, 1, 3] 59, MacroEdge.mk [2, 4, 7, 5] 49, MacroEdge.mk [2, 8] 19, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 1, 1] 55, MacroEdge.mk [8, 2, 1, 1, 5] 59, MacroEdge.mk [8, 2, 1, 5] 47, MacroEdge.mk [8, 2, 1, 7, 1] 61, MacroEdge.mk [8, 2, 5] 35, MacroEdge.mk [8, 2, 7] 37, MacroEdge.mk [8, 6] 23, MacroEdge.mk [8, 8] 25, MacroEdge.mk [10, 1, 1, 1, 1] 56, MacroEdge.mk [10, 1, 1, 1, 5] 60, MacroEdge.mk [10, 1, 1, 5] 48, MacroEdge.mk [10, 1, 5] 36, MacroEdge.mk [10, 5] 24, MacroEdge.mk [14] 12]
private def certK6_16_25_t343 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 30, MacroEdge.mk [7, 2, 3] 32, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7, 1, 1] 49, MacroEdge.mk [13] 11]
private def certK6_16_25_t344 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 1] 41, MacroEdge.mk [6, 2, 1, 3] 43, MacroEdge.mk [6, 2, 1, 7] 47, MacroEdge.mk [6, 2, 5] 33, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8, 1] 35, MacroEdge.mk [6, 8, 3] 37, MacroEdge.mk [8, 1, 1] 30, MacroEdge.mk [8, 1, 5] 34, MacroEdge.mk [8, 1, 7, 1, 1] 60, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7, 1] 36, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t345 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 27, MacroEdge.mk [5, 1, 3, 1] 41, MacroEdge.mk [5, 1, 3, 3, 1] 55, MacroEdge.mk [5, 1, 3, 3, 5] 59, MacroEdge.mk [5, 1, 3, 7] 47, MacroEdge.mk [5, 1, 3, 9, 1] 61, MacroEdge.mk [5, 1, 7] 33, MacroEdge.mk [5, 1, 9] 35, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3] 23]
private def certK6_16_25_t346 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 33, MacroEdge.mk [10, 2, 3] 35, MacroEdge.mk [12, 1] 22]
private def certK6_16_25_t347 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 28, MacroEdge.mk [5, 2, 3, 1] 42, MacroEdge.mk [5, 2, 3, 3, 1] 56, MacroEdge.mk [5, 2, 3, 3, 5] 60, MacroEdge.mk [5, 2, 3, 7] 48, MacroEdge.mk [5, 2, 3, 9, 1] 62, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 2, 9] 36, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 5, 2, 1] 46, MacroEdge.mk [7, 5, 2, 3] 48, MacroEdge.mk [7, 7, 1] 35, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1, 2, 1] 48, MacroEdge.mk [13, 1, 2, 3] 50, MacroEdge.mk [13, 3, 1] 37]
private def certK6_16_25_t348 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 5, 2, 1] 43, MacroEdge.mk [4, 5, 2, 3] 45, MacroEdge.mk [4, 5, 6] 35, MacroEdge.mk [4, 7, 1] 32, MacroEdge.mk [4, 7, 5] 36, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 2, 1] 45, MacroEdge.mk [10, 1, 2, 3] 47, MacroEdge.mk [10, 1, 6] 37, MacroEdge.mk [10, 3, 1] 34, MacroEdge.mk [14] 12]
private def certK6_16_25_t349 : List MacroEdge := [MacroEdge.mk [3, 1, 2, 1] 38, MacroEdge.mk [3, 1, 2, 5] 42, MacroEdge.mk [3, 1, 2, 7, 1] 56, MacroEdge.mk [3, 1, 2, 7, 3] 58, MacroEdge.mk [3, 1, 6] 30, MacroEdge.mk [3, 1, 8, 1] 44, MacroEdge.mk [3, 1, 8, 3, 1] 58, MacroEdge.mk [3, 1, 8, 3, 3] 60, MacroEdge.mk [3, 1, 8, 7] 50, MacroEdge.mk [3, 3, 1, 1, 1] 51, MacroEdge.mk [3, 3, 1, 1, 5] 55, MacroEdge.mk [3, 3, 1, 1, 7] 57, MacroEdge.mk [3, 3, 1, 5] 43, MacroEdge.mk [3, 3, 1, 7, 1] 57, MacroEdge.mk [3, 3, 1, 7, 3] 59, MacroEdge.mk [3, 3, 5] 31, MacroEdge.mk [3, 3, 7, 1] 45, MacroEdge.mk [3, 3, 7, 3, 1] 59, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9] 21, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK6_16_25_t350 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3, 1] 32, MacroEdge.mk [8, 3, 3] 34, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t351 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 33, MacroEdge.mk [11, 1, 3] 35]
private def certK6_16_25_t352 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 27, MacroEdge.mk [4, 2, 5, 2, 1] 56, MacroEdge.mk [4, 2, 5, 2, 3] 58, MacroEdge.mk [4, 2, 5, 6] 48, MacroEdge.mk [4, 2, 5, 8] 50, MacroEdge.mk [4, 2, 7, 1] 45, MacroEdge.mk [4, 2, 7, 5] 49, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8, 1] 33, MacroEdge.mk [4, 8, 3, 1] 47, MacroEdge.mk [6, 1, 1, 1] 40, MacroEdge.mk [6, 1, 1, 3, 1] 54, MacroEdge.mk [6, 1, 1, 3, 5] 58, MacroEdge.mk [6, 1, 1, 3, 7] 60, MacroEdge.mk [6, 1, 1, 7] 46, MacroEdge.mk [6, 1, 1, 9, 1] 60, MacroEdge.mk [6, 1, 5] 32, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1] 34, MacroEdge.mk [6, 7, 3] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3] 24]
private def certK6_16_25_t353 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 34, MacroEdge.mk [13, 1, 1, 1] 47, MacroEdge.mk [13, 1, 1, 3] 49]
private def certK6_16_25_t354 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3] 16, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9, 1, 1] 46, MacroEdge.mk [4, 9, 1, 3] 48, MacroEdge.mk [8, 2, 2, 1] 44, MacroEdge.mk [8, 2, 2, 3] 46, MacroEdge.mk [8, 2, 6] 36, MacroEdge.mk [8, 4, 1] 33, MacroEdge.mk [8, 4, 5] 37, MacroEdge.mk [10] 8]
private def certK6_16_25_t355 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7] 19, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3] 21, MacroEdge.mk [13] 11]
private def certK6_16_25_t356 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 35, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t357 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1, 1] 41, MacroEdge.mk [5, 3, 1, 3, 1] 55, MacroEdge.mk [5, 3, 1, 3, 3] 57, MacroEdge.mk [5, 3, 1, 3, 7] 61, MacroEdge.mk [5, 3, 1, 7] 47, MacroEdge.mk [5, 3, 1, 9] 49, MacroEdge.mk [5, 3, 5] 33, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9, 1] 35, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t358 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3] 18, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9, 1, 1, 1] 60, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t359 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 2, 1] 42, MacroEdge.mk [7, 1, 2, 3] 44, MacroEdge.mk [7, 1, 2, 7] 48, MacroEdge.mk [7, 1, 6] 34, MacroEdge.mk [7, 1, 8] 36, MacroEdge.mk [7, 3, 1] 31, MacroEdge.mk [7, 3, 5] 35, MacroEdge.mk [7, 3, 7, 1, 1] 61, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9, 1] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t360 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 2, 1] 56, MacroEdge.mk [8, 2, 1, 2, 3] 58, MacroEdge.mk [8, 2, 1, 6] 48, MacroEdge.mk [8, 2, 1, 8] 50, MacroEdge.mk [8, 2, 3, 1] 45, MacroEdge.mk [8, 2, 3, 5] 49, MacroEdge.mk [8, 6] 23, MacroEdge.mk [8, 8] 25, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 5] 24]
private def certK6_16_25_t361 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 1] 42, MacroEdge.mk [7, 2, 1, 5] 46, MacroEdge.mk [7, 2, 1, 7, 1] 60, MacroEdge.mk [7, 2, 5] 34, MacroEdge.mk [7, 2, 7, 1] 48, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1, 1, 1, 1] 55, MacroEdge.mk [9, 1, 1, 1, 3] 57, MacroEdge.mk [9, 1, 1, 1, 7] 61, MacroEdge.mk [9, 1, 1, 5] 47, MacroEdge.mk [9, 1, 1, 7] 49, MacroEdge.mk [9, 1, 5] 35, MacroEdge.mk [9, 1, 7, 1] 49, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t362 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 29, MacroEdge.mk [6, 2, 3] 31, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7, 1] 36, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t363 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 2, 1] 51, MacroEdge.mk [3, 2, 1, 2, 3] 53, MacroEdge.mk [3, 2, 1, 2, 7] 57, MacroEdge.mk [3, 2, 1, 2, 9] 59, MacroEdge.mk [3, 2, 1, 6] 43, MacroEdge.mk [3, 2, 1, 8] 45, MacroEdge.mk [3, 2, 3, 1] 40, MacroEdge.mk [3, 2, 3, 5] 44, MacroEdge.mk [3, 2, 3, 7, 1] 58, MacroEdge.mk [3, 2, 7] 32, MacroEdge.mk [3, 2, 9, 1] 46, MacroEdge.mk [3, 2, 9, 3, 1] 60, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 5, 2, 1, 1] 56, MacroEdge.mk [5, 5, 2, 1, 5] 60, MacroEdge.mk [5, 5, 2, 5] 48, MacroEdge.mk [5, 5, 6] 36, MacroEdge.mk [5, 7, 1, 1, 1] 57, MacroEdge.mk [5, 7, 1, 1, 5] 61, MacroEdge.mk [5, 7, 1, 5] 49, MacroEdge.mk [5, 7, 5] 37, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 2, 1, 1] 58, MacroEdge.mk [11, 1, 2, 1, 3] 60, MacroEdge.mk [11, 1, 2, 5] 50, MacroEdge.mk [11, 3, 1, 1] 47]
private def certK6_16_25_t364 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 34, MacroEdge.mk [12, 1, 3] 36]
private def certK6_16_25_t365 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 1] 40, MacroEdge.mk [5, 2, 1, 3, 1] 54, MacroEdge.mk [5, 2, 1, 3, 3] 56, MacroEdge.mk [5, 2, 1, 3, 7] 60, MacroEdge.mk [5, 2, 1, 7] 46, MacroEdge.mk [5, 2, 1, 9] 48, MacroEdge.mk [5, 2, 5] 32, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8, 1] 34, MacroEdge.mk [5, 8, 3] 36, MacroEdge.mk [7, 1, 1] 29, MacroEdge.mk [7, 1, 5] 33, MacroEdge.mk [7, 1, 7, 1] 47, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1] 35, MacroEdge.mk [7, 7, 3, 1] 49, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3, 1] 37]
private def certK6_16_25_t366 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 26, MacroEdge.mk [4, 1, 3, 1] 40, MacroEdge.mk [4, 1, 3, 3] 42, MacroEdge.mk [4, 1, 3, 7] 46, MacroEdge.mk [4, 1, 7] 32, MacroEdge.mk [4, 1, 9] 34, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7] 20, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3] 22]
private def certK6_16_25_t367 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1] 27, MacroEdge.mk [3, 3, 3] 29, MacroEdge.mk [3, 3, 7] 33, MacroEdge.mk [3, 3, 9, 1] 47, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9] 21, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13, 2, 1] 36]
private def certK6_16_25_t368 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3, 1, 1] 44, MacroEdge.mk [8, 3, 1, 3] 46, MacroEdge.mk [8, 3, 5] 36, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t369 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 32, MacroEdge.mk [9, 2, 3] 34, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1] 21]
private def certK6_16_25_t370 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 27, MacroEdge.mk [4, 2, 3, 1] 41, MacroEdge.mk [4, 2, 3, 3, 1] 55, MacroEdge.mk [4, 2, 3, 3, 3] 57, MacroEdge.mk [4, 2, 3, 7] 47, MacroEdge.mk [4, 2, 3, 9] 49, MacroEdge.mk [4, 2, 7] 33, MacroEdge.mk [4, 2, 9] 35, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 5, 2, 1] 45, MacroEdge.mk [6, 5, 2, 3, 1] 59, MacroEdge.mk [6, 5, 6] 37, MacroEdge.mk [6, 7, 1] 34, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3, 1] 36]
private def certK6_16_25_t371 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1, 1] 35, MacroEdge.mk [13, 1, 3] 37]
private def certK6_16_25_t372 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1] 28, MacroEdge.mk [4, 3, 3, 1] 42, MacroEdge.mk [4, 3, 3, 3] 44, MacroEdge.mk [4, 3, 3, 7] 48, MacroEdge.mk [4, 3, 7] 34, MacroEdge.mk [4, 3, 9] 36, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9] 22, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_16_25_t373 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5, 2, 1] 42, MacroEdge.mk [3, 5, 2, 3, 1] 56, MacroEdge.mk [3, 5, 2, 3, 3] 58, MacroEdge.mk [3, 5, 2, 7] 48, MacroEdge.mk [3, 5, 2, 9] 50, MacroEdge.mk [3, 5, 6] 34, MacroEdge.mk [3, 5, 8] 36, MacroEdge.mk [3, 7, 1] 31, MacroEdge.mk [3, 7, 5] 35, MacroEdge.mk [3, 7, 7, 1] 49, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 2, 1] 44, MacroEdge.mk [9, 1, 2, 3, 1] 58, MacroEdge.mk [9, 1, 2, 3, 3] 60, MacroEdge.mk [9, 1, 2, 7] 50, MacroEdge.mk [9, 1, 6] 36, MacroEdge.mk [9, 3, 1] 33, MacroEdge.mk [9, 3, 5] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t374 : List MacroEdge := [MacroEdge.mk [2, 3, 1, 1] 38, MacroEdge.mk [2, 3, 1, 5] 42, MacroEdge.mk [2, 3, 1, 7, 1] 56, MacroEdge.mk [2, 3, 1, 7, 5] 60, MacroEdge.mk [2, 3, 5] 30, MacroEdge.mk [2, 3, 7, 1] 44, MacroEdge.mk [2, 3, 7, 3, 1] 58, MacroEdge.mk [2, 7] 18, MacroEdge.mk [2, 9, 1] 32, MacroEdge.mk [2, 9, 3, 1] 46, MacroEdge.mk [2, 9, 3, 3] 48, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t375 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1] 29, MacroEdge.mk [5, 3, 3] 31, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9] 23, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t376 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1] 30, MacroEdge.mk [6, 3, 3, 1] 44, MacroEdge.mk [6, 3, 3, 3, 1] 58, MacroEdge.mk [6, 3, 3, 3, 3] 60, MacroEdge.mk [6, 3, 3, 7] 50, MacroEdge.mk [6, 3, 7] 36, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9] 24, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t377 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1] 31, MacroEdge.mk [7, 3, 3] 33, MacroEdge.mk [7, 3, 7] 37, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9] 25, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t378 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 32, MacroEdge.mk [10, 1, 3] 34]
private def certK6_16_25_t379 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1, 2, 1] 56, MacroEdge.mk [9, 1, 1, 2, 5] 60, MacroEdge.mk [9, 1, 1, 6] 48, MacroEdge.mk [9, 1, 3, 1, 1] 57, MacroEdge.mk [9, 1, 3, 1, 5] 61, MacroEdge.mk [9, 1, 3, 5] 49, MacroEdge.mk [9, 1, 7] 37, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t380 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 30, MacroEdge.mk [8, 1, 3] 32, MacroEdge.mk [8, 1, 7] 36, MacroEdge.mk [8, 5] 22, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t381 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 26, MacroEdge.mk [3, 2, 5] 30, MacroEdge.mk [3, 2, 7, 1, 1] 56, MacroEdge.mk [3, 2, 7, 1, 3] 58, MacroEdge.mk [3, 2, 7, 5] 48, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8, 1] 32, MacroEdge.mk [3, 8, 3, 1, 1] 58, MacroEdge.mk [3, 8, 3, 1, 3] 60, MacroEdge.mk [3, 8, 3, 5] 50, MacroEdge.mk [5, 1, 1, 1] 39, MacroEdge.mk [5, 1, 1, 3, 1] 53, MacroEdge.mk [5, 1, 1, 3, 3] 55, MacroEdge.mk [5, 1, 1, 3, 7] 59, MacroEdge.mk [5, 1, 1, 7] 45, MacroEdge.mk [5, 1, 1, 9] 47, MacroEdge.mk [5, 1, 5] 31, MacroEdge.mk [5, 1, 7] 33, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7, 1] 33, MacroEdge.mk [5, 7, 3] 35, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3] 23]
private def certK6_16_25_t382 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 33, MacroEdge.mk [10, 2, 5] 37, MacroEdge.mk [12, 1, 1, 1] 46, MacroEdge.mk [12, 1, 1, 3, 1] 60]
private def certK6_16_25_t383 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1, 2, 1] 54, MacroEdge.mk [7, 1, 1, 2, 3] 56, MacroEdge.mk [7, 1, 1, 2, 7] 60, MacroEdge.mk [7, 1, 1, 6] 46, MacroEdge.mk [7, 1, 1, 8] 48, MacroEdge.mk [7, 1, 3, 1] 43, MacroEdge.mk [7, 1, 3, 5] 47, MacroEdge.mk [7, 1, 3, 7, 1] 61, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 1, 9, 1] 49, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3] 25]
private def certK6_16_25_t384 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 1] 38, MacroEdge.mk [4, 1, 1, 5] 42, MacroEdge.mk [4, 1, 1, 7] 44, MacroEdge.mk [4, 1, 5] 30, MacroEdge.mk [4, 1, 7, 1] 44, MacroEdge.mk [4, 1, 7, 3] 46, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7, 1] 32, MacroEdge.mk [4, 7, 3, 1] 46, MacroEdge.mk [4, 7, 3, 3, 1] 60, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1] 34, MacroEdge.mk [10, 3, 3, 1] 48, MacroEdge.mk [14] 12]
private def certK6_16_25_t385 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3] 15, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9, 1, 1] 45, MacroEdge.mk [3, 9, 5] 37, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13, 2, 1, 1] 48]
private def certK6_16_25_t386 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3] 20, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12, 2, 2, 1] 48, MacroEdge.mk [12, 4, 1] 37, MacroEdge.mk [14] 12]
private def certK6_16_25_t387 : List MacroEdge := [MacroEdge.mk [3, 2, 2, 1, 1] 51, MacroEdge.mk [3, 2, 2, 1, 5] 55, MacroEdge.mk [3, 2, 2, 1, 7] 57, MacroEdge.mk [3, 2, 2, 5] 43, MacroEdge.mk [3, 2, 2, 7, 1] 57, MacroEdge.mk [3, 2, 2, 7, 3] 59, MacroEdge.mk [3, 2, 6] 31, MacroEdge.mk [3, 2, 8, 1] 45, MacroEdge.mk [3, 2, 8, 3, 1] 59, MacroEdge.mk [3, 4, 1, 1, 1] 52, MacroEdge.mk [3, 4, 1, 1, 5] 56, MacroEdge.mk [3, 4, 1, 1, 7] 58, MacroEdge.mk [3, 4, 1, 5] 44, MacroEdge.mk [3, 4, 1, 7, 1] 58, MacroEdge.mk [3, 4, 1, 7, 3] 60, MacroEdge.mk [3, 4, 5] 32, MacroEdge.mk [3, 4, 7, 1] 46, MacroEdge.mk [3, 4, 7, 3, 1] 60, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1, 1] 44, MacroEdge.mk [9, 2, 1, 3, 1] 58, MacroEdge.mk [9, 2, 1, 3, 3] 60, MacroEdge.mk [9, 2, 1, 7] 50, MacroEdge.mk [9, 2, 5] 36, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1, 1] 33, MacroEdge.mk [11, 1, 5] 37]
private def certK6_16_25_t388 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 28, MacroEdge.mk [6, 1, 3] 30, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 1, 9, 1] 48, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3] 24]
private def certK6_16_25_t389 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 34, MacroEdge.mk [11, 2, 3, 1, 1] 60, MacroEdge.mk [13, 1] 23]
private def certK6_16_25_t390 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1, 1] 40, MacroEdge.mk [4, 3, 1, 3, 1] 54, MacroEdge.mk [4, 3, 1, 3, 5] 58, MacroEdge.mk [4, 3, 1, 7] 46, MacroEdge.mk [4, 3, 1, 9, 1] 60, MacroEdge.mk [4, 3, 5] 32, MacroEdge.mk [4, 3, 7] 34, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9, 1] 34, MacroEdge.mk [4, 9, 3] 36, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8, MacroEdge.mk [14] 12]
private def certK6_16_25_t391 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1] 31, MacroEdge.mk [3, 7, 3] 33, MacroEdge.mk [3, 7, 7] 37, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3, 1] 33, MacroEdge.mk [9, 3, 3, 1] 47, MacroEdge.mk [9, 3, 3, 3] 49, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t392 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 2, 1] 42, MacroEdge.mk [6, 2, 2, 5] 46, MacroEdge.mk [6, 2, 2, 7, 1] 60, MacroEdge.mk [6, 2, 6] 34, MacroEdge.mk [6, 2, 8, 1] 48, MacroEdge.mk [6, 4, 1, 1, 1] 55, MacroEdge.mk [6, 4, 1, 1, 3] 57, MacroEdge.mk [6, 4, 1, 1, 7] 61, MacroEdge.mk [6, 4, 1, 5] 47, MacroEdge.mk [6, 4, 1, 7] 49, MacroEdge.mk [6, 4, 5] 35, MacroEdge.mk [6, 4, 7, 1] 49, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1, 1] 47, MacroEdge.mk [12, 2, 1, 3] 49, MacroEdge.mk [14, 1, 1] 36]
private def certK6_16_25_t393 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3] 17, MacroEdge.mk [5, 7, 2, 1] 46, MacroEdge.mk [5, 9, 1, 1, 1] 59, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t394 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 2, 1] 41, MacroEdge.mk [6, 1, 2, 3, 1] 55, MacroEdge.mk [6, 1, 2, 3, 5] 59, MacroEdge.mk [6, 1, 2, 7] 47, MacroEdge.mk [6, 1, 2, 9, 1] 61, MacroEdge.mk [6, 1, 6] 33, MacroEdge.mk [6, 1, 8] 35, MacroEdge.mk [6, 3, 1] 30, MacroEdge.mk [6, 3, 5] 34, MacroEdge.mk [6, 3, 7, 1, 1] 60, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9, 1] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t395 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3] 19, MacroEdge.mk [7, 7, 2, 1] 48, MacroEdge.mk [7, 7, 2, 3] 50, MacroEdge.mk [7, 9, 1] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t396 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 31, MacroEdge.mk [8, 2, 5] 35, MacroEdge.mk [8, 6] 23, MacroEdge.mk [10, 1, 1, 1] 44, MacroEdge.mk [10, 1, 1, 3] 46, MacroEdge.mk [10, 1, 5] 36, MacroEdge.mk [10, 5] 24]
private def certK6_16_25_t397 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 30, MacroEdge.mk [7, 2, 3, 1, 1] 56, MacroEdge.mk [7, 2, 3, 1, 3] 58, MacroEdge.mk [7, 2, 3, 5] 48, MacroEdge.mk [7, 2, 3, 7] 50, MacroEdge.mk [7, 2, 7] 36, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 5, 2, 1] 48, MacroEdge.mk [9, 7, 1, 1, 1] 61, MacroEdge.mk [13] 11]
private def certK6_16_25_t398 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 1, 1] 53, MacroEdge.mk [6, 2, 1, 1, 5] 57, MacroEdge.mk [6, 2, 1, 1, 7] 59, MacroEdge.mk [6, 2, 1, 5] 45, MacroEdge.mk [6, 2, 1, 7, 1] 59, MacroEdge.mk [6, 2, 5] 33, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8, 1, 1, 1, 1] 54, MacroEdge.mk [8, 1, 1, 1, 5] 58, MacroEdge.mk [8, 1, 1, 1, 7] 60, MacroEdge.mk [8, 1, 1, 5] 46, MacroEdge.mk [8, 1, 1, 7, 1] 60, MacroEdge.mk [8, 1, 5] 34, MacroEdge.mk [8, 1, 7] 36, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t399 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 27, MacroEdge.mk [5, 1, 3, 1, 1] 53, MacroEdge.mk [5, 1, 3, 1, 3] 55, MacroEdge.mk [5, 1, 3, 1, 7] 59, MacroEdge.mk [5, 1, 3, 5] 45, MacroEdge.mk [5, 1, 3, 7] 47, MacroEdge.mk [5, 1, 7] 33, MacroEdge.mk [5, 1, 9, 1] 47, MacroEdge.mk [5, 1, 9, 3] 49, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3] 23]
private def certK6_16_25_t400 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 33, MacroEdge.mk [10, 2, 3] 35, MacroEdge.mk [10, 6] 25, MacroEdge.mk [12, 1] 22]
private def certK6_16_25_t401 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 28, MacroEdge.mk [5, 2, 3] 30, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 2, 9, 1, 1] 60, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1, 1] 47, MacroEdge.mk [7, 7, 1, 3] 49, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23]
private def certK6_16_25_t402 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 5, 2, 1, 1] 55, MacroEdge.mk [4, 5, 2, 1, 3] 57, MacroEdge.mk [4, 5, 2, 1, 7] 61, MacroEdge.mk [4, 5, 2, 5] 47, MacroEdge.mk [4, 5, 2, 7] 49, MacroEdge.mk [4, 5, 6] 35, MacroEdge.mk [4, 5, 8, 1] 49, MacroEdge.mk [4, 7, 1, 1] 44, MacroEdge.mk [4, 7, 1, 5] 48, MacroEdge.mk [4, 7, 5] 36, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 2, 1] 45, MacroEdge.mk [10, 3, 1, 1, 1] 58, MacroEdge.mk [10, 3, 1, 1, 3] 60, MacroEdge.mk [10, 3, 1, 5] 50, MacroEdge.mk [14] 12]
private def certK6_16_25_t403 : List MacroEdge := [MacroEdge.mk [3, 1, 2, 1] 38, MacroEdge.mk [3, 1, 2, 3] 40, MacroEdge.mk [3, 1, 2, 7] 44, MacroEdge.mk [3, 1, 2, 9, 1] 58, MacroEdge.mk [3, 1, 6] 30, MacroEdge.mk [3, 1, 8] 32, MacroEdge.mk [3, 3, 1] 27, MacroEdge.mk [3, 3, 5] 31, MacroEdge.mk [3, 3, 7, 1, 1] 57, MacroEdge.mk [3, 3, 7, 1, 3] 59, MacroEdge.mk [3, 3, 7, 5] 49, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9, 1] 33, MacroEdge.mk [3, 9, 3, 1, 1] 59, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK6_16_25_t404 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3, 1, 2, 1] 57, MacroEdge.mk [8, 3, 1, 2, 5] 61, MacroEdge.mk [8, 3, 1, 6] 49, MacroEdge.mk [8, 3, 3, 1, 1] 58, MacroEdge.mk [8, 3, 3, 1, 5] 62, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t405 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 33, MacroEdge.mk [11, 1, 3, 1] 47, MacroEdge.mk [11, 1, 3, 3] 49]
private def certK6_16_25_t406 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 1] 39, MacroEdge.mk [4, 2, 1, 3] 41, MacroEdge.mk [4, 2, 1, 7] 45, MacroEdge.mk [4, 2, 1, 9, 1] 59, MacroEdge.mk [4, 2, 5] 31, MacroEdge.mk [4, 2, 7] 33, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8, 1] 33, MacroEdge.mk [4, 8, 3] 35, MacroEdge.mk [6, 1, 1] 28, MacroEdge.mk [6, 1, 5] 32, MacroEdge.mk [6, 1, 7, 1, 1] 58, MacroEdge.mk [6, 1, 7, 5] 50, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1] 34, MacroEdge.mk [6, 7, 3, 1, 1] 60, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3, 1] 36]
private def certK6_16_25_t407 : List MacroEdge := [MacroEdge.mk [5, 2, 2, 1] 41, MacroEdge.mk [5, 2, 2, 3] 43, MacroEdge.mk [5, 2, 2, 7] 47, MacroEdge.mk [5, 2, 2, 9, 1] 61, MacroEdge.mk [5, 2, 6] 33, MacroEdge.mk [5, 2, 8] 35, MacroEdge.mk [5, 4, 1] 30, MacroEdge.mk [5, 4, 5] 34, MacroEdge.mk [5, 4, 7, 1, 1] 60, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1, 1, 1] 58, MacroEdge.mk [11, 2, 1, 1, 5] 62, MacroEdge.mk [11, 2, 1, 5] 50, MacroEdge.mk [13, 1, 1, 1, 1] 59]
private def certK6_16_25_t408 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3] 16, MacroEdge.mk [4, 7, 2, 1] 45, MacroEdge.mk [4, 7, 2, 3, 1] 59, MacroEdge.mk [4, 7, 6] 37, MacroEdge.mk [4, 9, 1] 34, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_16_25_t409 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7] 19, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3] 21, MacroEdge.mk [13] 11]
private def certK6_16_25_t410 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 35, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t411 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 2, 1, 1] 52, MacroEdge.mk [5, 1, 2, 1, 3] 54, MacroEdge.mk [5, 1, 2, 1, 7] 58, MacroEdge.mk [5, 1, 2, 1, 9] 60, MacroEdge.mk [5, 1, 2, 5] 44, MacroEdge.mk [5, 1, 2, 7] 46, MacroEdge.mk [5, 1, 6] 32, MacroEdge.mk [5, 1, 8, 1] 46, MacroEdge.mk [5, 1, 8, 3] 48, MacroEdge.mk [5, 3, 1, 1] 41, MacroEdge.mk [5, 3, 1, 5] 45, MacroEdge.mk [5, 3, 1, 7, 1] 59, MacroEdge.mk [5, 3, 5] 33, MacroEdge.mk [5, 3, 7, 1] 47, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9, 1] 35, MacroEdge.mk [5, 9, 3, 1] 49, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t412 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3] 18, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9, 1, 1] 48, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t413 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1, 1] 43, MacroEdge.mk [7, 3, 1, 3, 1] 57, MacroEdge.mk [7, 3, 1, 3, 5] 61, MacroEdge.mk [7, 3, 1, 7] 49, MacroEdge.mk [7, 3, 5] 35, MacroEdge.mk [7, 3, 7] 37, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9, 1] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t414 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 31, MacroEdge.mk [8, 2, 3] 33, MacroEdge.mk [8, 6] 23, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 5] 24]
private def certK6_16_25_t415 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 1] 42, MacroEdge.mk [7, 2, 1, 3] 44, MacroEdge.mk [7, 2, 1, 7] 48, MacroEdge.mk [7, 2, 5] 34, MacroEdge.mk [7, 2, 7] 36, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8, 1] 36, MacroEdge.mk [9, 1, 1] 31, MacroEdge.mk [9, 1, 5] 35, MacroEdge.mk [9, 1, 7, 1, 1] 61, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7, 1] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t416 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 29, MacroEdge.mk [6, 2, 3, 1] 43, MacroEdge.mk [6, 2, 3, 3, 1] 57, MacroEdge.mk [6, 2, 3, 3, 5] 61, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 2, 9] 37, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 5, 2, 1] 47, MacroEdge.mk [8, 5, 2, 3] 49, MacroEdge.mk [8, 7, 1] 36, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1, 2, 1] 49]
private def certK6_16_25_t417 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 26, MacroEdge.mk [3, 2, 3, 1] 40, MacroEdge.mk [3, 2, 3, 3, 1] 54, MacroEdge.mk [3, 2, 3, 3, 5] 58, MacroEdge.mk [3, 2, 3, 3, 7] 60, MacroEdge.mk [3, 2, 3, 7] 46, MacroEdge.mk [3, 2, 3, 9, 1] 60, MacroEdge.mk [3, 2, 7] 32, MacroEdge.mk [3, 2, 9] 34, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 5, 2, 1] 44, MacroEdge.mk [5, 5, 2, 3] 46, MacroEdge.mk [5, 5, 6] 36, MacroEdge.mk [5, 7, 1] 33, MacroEdge.mk [5, 7, 5] 37, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 2, 1] 46, MacroEdge.mk [11, 1, 2, 3] 48, MacroEdge.mk [11, 3, 1] 35]
private def certK6_16_25_t418 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 34, MacroEdge.mk [12, 1, 3] 36]
private def certK6_16_25_t419 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 28, MacroEdge.mk [5, 2, 5] 32, MacroEdge.mk [5, 2, 7, 1] 46, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8, 1] 34, MacroEdge.mk [5, 8, 3, 1] 48, MacroEdge.mk [7, 1, 1, 1] 41, MacroEdge.mk [7, 1, 1, 3, 1] 55, MacroEdge.mk [7, 1, 1, 3, 5] 59, MacroEdge.mk [7, 1, 1, 3, 7] 61, MacroEdge.mk [7, 1, 1, 7] 47, MacroEdge.mk [7, 1, 1, 9, 1] 61, MacroEdge.mk [7, 1, 5] 33, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1] 35, MacroEdge.mk [7, 7, 3] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3] 25]
private def certK6_16_25_t420 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 26, MacroEdge.mk [4, 1, 3] 28, MacroEdge.mk [4, 1, 7, 2, 1] 57, MacroEdge.mk [4, 1, 7, 2, 5] 61, MacroEdge.mk [4, 1, 9, 1, 1] 58, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7] 20, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3] 22, MacroEdge.mk [14] 12]
private def certK6_16_25_t421 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1] 27, MacroEdge.mk [3, 3, 3, 1] 41, MacroEdge.mk [3, 3, 3, 3, 1] 55, MacroEdge.mk [3, 3, 3, 3, 5] 59, MacroEdge.mk [3, 3, 3, 7] 47, MacroEdge.mk [3, 3, 3, 9, 1] 61, MacroEdge.mk [3, 3, 7] 33, MacroEdge.mk [3, 3, 9] 35, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9] 21, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK6_16_25_t422 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 2, 1] 43, MacroEdge.mk [8, 1, 2, 3] 45, MacroEdge.mk [8, 1, 6] 35, MacroEdge.mk [8, 1, 8] 37, MacroEdge.mk [8, 3, 1] 32, MacroEdge.mk [8, 3, 5] 36, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t423 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 32, MacroEdge.mk [9, 2, 3, 1] 46, MacroEdge.mk [9, 6] 24, MacroEdge.mk [11, 1] 21]
private def certK6_16_25_t424 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 2, 1] 52, MacroEdge.mk [4, 2, 1, 2, 3] 54, MacroEdge.mk [4, 2, 1, 2, 7] 58, MacroEdge.mk [4, 2, 1, 2, 9] 60, MacroEdge.mk [4, 2, 1, 6] 44, MacroEdge.mk [4, 2, 1, 8] 46, MacroEdge.mk [4, 2, 3, 1] 41, MacroEdge.mk [4, 2, 3, 5] 45, MacroEdge.mk [4, 2, 3, 7, 1] 59, MacroEdge.mk [4, 2, 7] 33, MacroEdge.mk [4, 2, 9, 1] 47, MacroEdge.mk [4, 2, 9, 3, 1] 61, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 5, 2, 1, 1] 57, MacroEdge.mk [6, 5, 2, 1, 5] 61, MacroEdge.mk [6, 5, 2, 5] 49, MacroEdge.mk [6, 5, 6] 37, MacroEdge.mk [6, 7, 1, 1, 1] 58, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 2, 1, 1] 59, MacroEdge.mk [12, 1, 2, 1, 3] 61, MacroEdge.mk [12, 3, 1, 1] 48]
private def certK6_16_25_t425 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1, 1] 35, MacroEdge.mk [13, 1, 3] 37]
private def certK6_16_25_t426 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1] 28, MacroEdge.mk [4, 3, 3] 30, MacroEdge.mk [4, 3, 7] 34, MacroEdge.mk [4, 3, 9, 1] 48, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9] 22, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_16_25_t427 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1, 1] 43, MacroEdge.mk [3, 7, 1, 3, 1] 57, MacroEdge.mk [3, 7, 1, 3, 3] 59, MacroEdge.mk [3, 7, 1, 7] 49, MacroEdge.mk [3, 7, 5] 35, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3, 1, 1] 45, MacroEdge.mk [9, 3, 1, 3] 47, MacroEdge.mk [9, 3, 5] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t428 : List MacroEdge := [MacroEdge.mk [2, 3, 1, 1] 38, MacroEdge.mk [2, 3, 1, 3, 1] 52, MacroEdge.mk [2, 3, 1, 3, 3] 54, MacroEdge.mk [2, 3, 1, 3, 7] 58, MacroEdge.mk [2, 3, 1, 7] 44, MacroEdge.mk [2, 3, 1, 9] 46, MacroEdge.mk [2, 3, 5] 30, MacroEdge.mk [2, 3, 7] 32, MacroEdge.mk [2, 7] 18, MacroEdge.mk [2, 9, 1] 32, MacroEdge.mk [2, 9, 3] 34, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1, 1] 36]
private def certK6_16_25_t429 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1] 29, MacroEdge.mk [5, 3, 3, 1] 43, MacroEdge.mk [5, 3, 3, 3] 45, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 3, 9] 37, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9] 23, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t430 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1] 30, MacroEdge.mk [6, 3, 3] 32, MacroEdge.mk [6, 3, 7] 36, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9] 24, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t431 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1] 31, MacroEdge.mk [7, 3, 3, 1] 45, MacroEdge.mk [7, 3, 3, 3, 1] 59, MacroEdge.mk [7, 3, 3, 3, 3] 61, MacroEdge.mk [7, 3, 7] 37, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9] 25, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t432 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1, 2, 1] 57, MacroEdge.mk [10, 1, 1, 2, 5] 61, MacroEdge.mk [10, 1, 1, 6] 49, MacroEdge.mk [10, 1, 3, 1, 1] 58, MacroEdge.mk [10, 5] 24]
private def certK6_16_25_t433 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 31, MacroEdge.mk [9, 1, 3] 33, MacroEdge.mk [9, 1, 7] 37, MacroEdge.mk [9, 5] 23, MacroEdge.mk [13] 11]
private def certK6_16_25_t434 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1, 2, 1] 55, MacroEdge.mk [8, 1, 1, 2, 3] 57, MacroEdge.mk [8, 1, 1, 2, 7] 61, MacroEdge.mk [8, 1, 1, 6] 47, MacroEdge.mk [8, 1, 1, 8] 49, MacroEdge.mk [8, 1, 3, 1] 44, MacroEdge.mk [8, 1, 3, 5] 48, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t435 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 1] 38, MacroEdge.mk [3, 2, 1, 5] 42, MacroEdge.mk [3, 2, 1, 7, 1] 56, MacroEdge.mk [3, 2, 1, 7, 5] 60, MacroEdge.mk [3, 2, 5] 30, MacroEdge.mk [3, 2, 7, 1] 44, MacroEdge.mk [3, 2, 7, 3, 1] 58, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8, 1] 32, MacroEdge.mk [3, 8, 3, 1] 46, MacroEdge.mk [3, 8, 3, 3] 48, MacroEdge.mk [5, 1, 1, 1, 1] 51, MacroEdge.mk [5, 1, 1, 1, 3] 53, MacroEdge.mk [5, 1, 1, 1, 7] 57, MacroEdge.mk [5, 1, 1, 1, 9] 59, MacroEdge.mk [5, 1, 1, 5] 43, MacroEdge.mk [5, 1, 1, 7] 45, MacroEdge.mk [5, 1, 5] 31, MacroEdge.mk [5, 1, 7, 1] 45, MacroEdge.mk [5, 1, 7, 3] 47, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7, 1] 33, MacroEdge.mk [5, 7, 3] 35, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1] 35, MacroEdge.mk [11, 3, 3, 1] 49]
private def certK6_16_25_t436 : List MacroEdge := [MacroEdge.mk [4, 2, 2, 1, 1] 52, MacroEdge.mk [4, 2, 2, 1, 5] 56, MacroEdge.mk [4, 2, 2, 1, 7] 58, MacroEdge.mk [4, 2, 2, 5] 44, MacroEdge.mk [4, 2, 2, 7, 1] 58, MacroEdge.mk [4, 2, 2, 7, 3] 60, MacroEdge.mk [4, 2, 6] 32, MacroEdge.mk [4, 2, 8, 1] 46, MacroEdge.mk [4, 2, 8, 3, 1] 60, MacroEdge.mk [4, 4, 1, 1, 1] 53, MacroEdge.mk [4, 4, 1, 1, 5] 57, MacroEdge.mk [4, 4, 1, 1, 7] 59, MacroEdge.mk [4, 4, 1, 5] 45, MacroEdge.mk [4, 4, 1, 7, 1] 59, MacroEdge.mk [4, 4, 1, 7, 3] 61, MacroEdge.mk [4, 4, 5] 33, MacroEdge.mk [4, 4, 7] 35, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1, 1] 45, MacroEdge.mk [10, 2, 1, 3, 1] 59, MacroEdge.mk [10, 2, 1, 3, 3] 61, MacroEdge.mk [10, 2, 5] 37, MacroEdge.mk [12, 1, 1] 34]
private def certK6_16_25_t437 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 29, MacroEdge.mk [7, 1, 3] 31, MacroEdge.mk [7, 1, 7] 35, MacroEdge.mk [7, 1, 9, 1] 49, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7] 23, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1] 23, MacroEdge.mk [13, 3] 25]
private def certK6_16_25_t438 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 1] 38, MacroEdge.mk [4, 1, 1, 3, 1] 52, MacroEdge.mk [4, 1, 1, 3, 5] 56, MacroEdge.mk [4, 1, 1, 3, 7] 58, MacroEdge.mk [4, 1, 1, 7] 44, MacroEdge.mk [4, 1, 1, 9, 1] 58, MacroEdge.mk [4, 1, 5] 30, MacroEdge.mk [4, 1, 7] 32, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7, 1] 32, MacroEdge.mk [4, 7, 3] 34, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1] 34, MacroEdge.mk [10, 3, 3, 1] 48, MacroEdge.mk [14] 12]
private def certK6_16_25_t439 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3] 15, MacroEdge.mk [3, 7, 2, 1, 1] 56, MacroEdge.mk [3, 7, 2, 1, 5] 60, MacroEdge.mk [3, 7, 2, 5] 48, MacroEdge.mk [3, 7, 6] 36, MacroEdge.mk [3, 9, 1, 1, 1] 57, MacroEdge.mk [3, 9, 1, 1, 5] 61, MacroEdge.mk [3, 9, 1, 5] 49, MacroEdge.mk [3, 9, 5] 37, MacroEdge.mk [7, 2, 2, 1] 43, MacroEdge.mk [7, 2, 2, 5] 47, MacroEdge.mk [7, 2, 2, 7, 1] 61, MacroEdge.mk [7, 2, 6] 35, MacroEdge.mk [7, 2, 8, 1] 49, MacroEdge.mk [7, 4, 1, 1, 1] 56, MacroEdge.mk [7, 4, 1, 1, 3] 58, MacroEdge.mk [7, 4, 1, 5] 48, MacroEdge.mk [7, 4, 1, 7] 50, MacroEdge.mk [7, 4, 5] 36, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9] 7, MacroEdge.mk [13, 2, 1, 1] 48, MacroEdge.mk [13, 2, 1, 3] 50]
private def certK6_16_25_t440 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3] 20, MacroEdge.mk [8, 7, 2, 1] 49, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t441 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 32, MacroEdge.mk [9, 2, 5] 36, MacroEdge.mk [11, 1, 1, 1] 45, MacroEdge.mk [11, 1, 1, 3] 47, MacroEdge.mk [11, 1, 5] 37]
private def certK6_16_25_t442 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 28, MacroEdge.mk [6, 1, 3, 1, 1] 54, MacroEdge.mk [6, 1, 3, 1, 3] 56, MacroEdge.mk [6, 1, 3, 1, 7] 60, MacroEdge.mk [6, 1, 3, 5] 46, MacroEdge.mk [6, 1, 3, 7] 48, MacroEdge.mk [6, 1, 7] 34, MacroEdge.mk [6, 1, 9, 1] 48, MacroEdge.mk [6, 1, 9, 3] 50, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7] 22, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3] 24]
private def certK6_16_25_t443 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 34, MacroEdge.mk [11, 2, 3] 36, MacroEdge.mk [13, 1] 23]
private def certK6_16_25_t444 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 2, 1] 39, MacroEdge.mk [4, 1, 2, 3] 41, MacroEdge.mk [4, 1, 2, 7] 45, MacroEdge.mk [4, 1, 2, 9, 1] 59, MacroEdge.mk [4, 1, 6] 31, MacroEdge.mk [4, 1, 8] 33, MacroEdge.mk [4, 3, 1] 28, MacroEdge.mk [4, 3, 5] 32, MacroEdge.mk [4, 3, 7, 1, 1] 58, MacroEdge.mk [4, 3, 7, 5] 50, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9, 1] 34, MacroEdge.mk [4, 9, 3, 1, 1] 60, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8, MacroEdge.mk [14] 12]
private def certK6_16_25_t445 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7, 1] 31, MacroEdge.mk [3, 7, 3, 1] 45, MacroEdge.mk [3, 7, 3, 3] 47, MacroEdge.mk [3, 7, 7] 37, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3, 1, 2, 1] 58, MacroEdge.mk [9, 3, 1, 2, 5] 62, MacroEdge.mk [9, 3, 3, 1, 1] 59, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t446 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 2, 1] 42, MacroEdge.mk [6, 2, 2, 3] 44, MacroEdge.mk [6, 2, 2, 7] 48, MacroEdge.mk [6, 2, 6] 34, MacroEdge.mk [6, 2, 8] 36, MacroEdge.mk [6, 4, 1] 31, MacroEdge.mk [6, 4, 5] 35, MacroEdge.mk [6, 4, 7, 1, 1] 61, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1, 1, 1] 59]
private def certK6_16_25_t447 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3] 17, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9, 1] 35, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t448 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 2, 1, 1] 53, MacroEdge.mk [6, 1, 2, 1, 3] 55, MacroEdge.mk [6, 1, 2, 1, 7] 59, MacroEdge.mk [6, 1, 2, 1, 9] 61, MacroEdge.mk [6, 1, 2, 5] 45, MacroEdge.mk [6, 1, 2, 7] 47, MacroEdge.mk [6, 1, 6] 33, MacroEdge.mk [6, 1, 8, 1] 47, MacroEdge.mk [6, 1, 8, 3] 49, MacroEdge.mk [6, 3, 1, 1] 42, MacroEdge.mk [6, 3, 1, 5] 46, MacroEdge.mk [6, 3, 1, 7, 1] 60, MacroEdge.mk [6, 3, 5] 34, MacroEdge.mk [6, 3, 7, 1] 48, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9] 24, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t449 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3] 19, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9, 1, 1] 49, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t450 : List MacroEdge := [MacroEdge.mk [2, 2, 2, 1] 38, MacroEdge.mk [2, 2, 2, 5] 42, MacroEdge.mk [2, 2, 2, 7, 1] 56, MacroEdge.mk [2, 2, 2, 7, 5] 60, MacroEdge.mk [2, 2, 6] 30, MacroEdge.mk [2, 2, 8, 1] 44, MacroEdge.mk [2, 2, 8, 3, 1] 58, MacroEdge.mk [2, 4, 1, 1, 1] 51, MacroEdge.mk [2, 4, 1, 1, 3] 53, MacroEdge.mk [2, 4, 1, 1, 7] 57, MacroEdge.mk [2, 4, 1, 1, 9] 59, MacroEdge.mk [2, 4, 1, 5] 43, MacroEdge.mk [2, 4, 1, 7] 45, MacroEdge.mk [2, 4, 5] 31, MacroEdge.mk [2, 4, 7, 1] 45, MacroEdge.mk [2, 4, 7, 3] 47, MacroEdge.mk [2, 8] 19, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 1] 43, MacroEdge.mk [8, 2, 1, 3] 45, MacroEdge.mk [8, 2, 5] 35, MacroEdge.mk [8, 2, 7] 37, MacroEdge.mk [8, 6] 23, MacroEdge.mk [8, 8, 1] 37, MacroEdge.mk [10, 1, 1] 32, MacroEdge.mk [10, 1, 5] 36, MacroEdge.mk [10, 5] 24, MacroEdge.mk [14] 12]
private def certK6_16_25_t451 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 30, MacroEdge.mk [7, 2, 3, 1] 44, MacroEdge.mk [7, 2, 3, 3, 1] 58, MacroEdge.mk [7, 2, 3, 3, 5] 62, MacroEdge.mk [7, 2, 7] 36, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8] 24, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 5, 2, 1] 48, MacroEdge.mk [9, 5, 2, 3] 50, MacroEdge.mk [9, 7, 1] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t452 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 29, MacroEdge.mk [6, 2, 5] 33, MacroEdge.mk [6, 2, 7, 1] 47, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8, 1] 35, MacroEdge.mk [6, 8, 3, 1] 49, MacroEdge.mk [8, 1, 1, 1] 42, MacroEdge.mk [8, 1, 1, 3, 1] 56, MacroEdge.mk [8, 1, 1, 3, 5] 60, MacroEdge.mk [8, 1, 1, 7] 48, MacroEdge.mk [8, 1, 5] 34, MacroEdge.mk [8, 1, 7] 36, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7, 1] 36, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t453 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 27, MacroEdge.mk [5, 1, 3] 29, MacroEdge.mk [5, 1, 7, 2, 1] 58, MacroEdge.mk [5, 1, 9, 1, 1] 59, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7] 21, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3] 23]
private def certK6_16_25_t454 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 33, MacroEdge.mk [10, 2, 3, 1] 47, MacroEdge.mk [10, 6] 25, MacroEdge.mk [12, 1] 22]
private def certK6_16_25_t455 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 2, 1] 53, MacroEdge.mk [5, 2, 1, 2, 3] 55, MacroEdge.mk [5, 2, 1, 2, 7] 59, MacroEdge.mk [5, 2, 1, 2, 9] 61, MacroEdge.mk [5, 2, 1, 6] 45, MacroEdge.mk [5, 2, 1, 8] 47, MacroEdge.mk [5, 2, 3, 1] 42, MacroEdge.mk [5, 2, 3, 5] 46, MacroEdge.mk [5, 2, 3, 7, 1] 60, MacroEdge.mk [5, 2, 7] 34, MacroEdge.mk [5, 2, 9, 1] 48, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 5, 2, 1, 1] 58, MacroEdge.mk [7, 5, 2, 1, 5] 62, MacroEdge.mk [7, 5, 2, 5] 50, MacroEdge.mk [7, 7, 1, 1, 1] 59, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1, 2, 1, 1] 60, MacroEdge.mk [13, 1, 2, 1, 3] 62, MacroEdge.mk [13, 3, 1, 1] 49]
private def certK6_16_25_t456 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7, 1, 1] 44, MacroEdge.mk [4, 7, 1, 3, 1] 58, MacroEdge.mk [4, 7, 5] 36, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3, 1, 1] 46, MacroEdge.mk [10, 3, 1, 3] 48, MacroEdge.mk [14] 12]
private def certK6_16_25_t457 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1, 1] 39, MacroEdge.mk [3, 3, 1, 3, 1] 53, MacroEdge.mk [3, 3, 1, 3, 3] 55, MacroEdge.mk [3, 3, 1, 3, 7] 59, MacroEdge.mk [3, 3, 1, 7] 45, MacroEdge.mk [3, 3, 1, 9] 47, MacroEdge.mk [3, 3, 5] 31, MacroEdge.mk [3, 3, 7] 33, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9, 1] 33, MacroEdge.mk [3, 9, 3] 35, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK6_16_25_t458 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 3, 1] 32, MacroEdge.mk [8, 3, 3, 1] 46, MacroEdge.mk [8, 3, 3, 3, 1] 60, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t459 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1, 2, 1] 58, MacroEdge.mk [11, 1, 3, 1, 1] 59, MacroEdge.mk [11, 5] 25]
private def certK6_16_25_t460 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 1] 39, MacroEdge.mk [4, 2, 1, 5] 43, MacroEdge.mk [4, 2, 1, 7, 1] 57, MacroEdge.mk [4, 2, 1, 7, 5] 61, MacroEdge.mk [4, 2, 5] 31, MacroEdge.mk [4, 2, 7, 1] 45, MacroEdge.mk [4, 2, 7, 3, 1] 59, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8, 1] 33, MacroEdge.mk [4, 8, 3, 1] 47, MacroEdge.mk [4, 8, 3, 3] 49, MacroEdge.mk [6, 1, 1, 1, 1] 52, MacroEdge.mk [6, 1, 1, 1, 3] 54, MacroEdge.mk [6, 1, 1, 1, 7] 58, MacroEdge.mk [6, 1, 1, 5] 44, MacroEdge.mk [6, 1, 1, 7] 46, MacroEdge.mk [6, 1, 5] 32, MacroEdge.mk [6, 1, 7, 1] 46, MacroEdge.mk [6, 1, 7, 3] 48, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1] 34, MacroEdge.mk [6, 7, 3] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t461 : List MacroEdge := [MacroEdge.mk [5, 2, 2, 1, 1] 53, MacroEdge.mk [5, 2, 2, 1, 5] 57, MacroEdge.mk [5, 2, 2, 1, 7] 59, MacroEdge.mk [5, 2, 2, 5] 45, MacroEdge.mk [5, 2, 2, 7, 1] 59, MacroEdge.mk [5, 2, 2, 7, 3] 61, MacroEdge.mk [5, 2, 6] 33, MacroEdge.mk [5, 2, 8] 35, MacroEdge.mk [5, 4, 1, 1, 1] 54, MacroEdge.mk [5, 4, 1, 1, 5] 58, MacroEdge.mk [5, 4, 1, 1, 7] 60, MacroEdge.mk [5, 4, 1, 5] 46, MacroEdge.mk [5, 4, 1, 7, 1] 60, MacroEdge.mk [5, 4, 5] 34, MacroEdge.mk [5, 4, 7] 36, MacroEdge.mk [5, 8] 22, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1, 1] 46, MacroEdge.mk [11, 2, 1, 3, 1] 60, MacroEdge.mk [11, 2, 1, 3, 3] 62, MacroEdge.mk [13, 1, 1] 35]
private def certK6_16_25_t462 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3] 16, MacroEdge.mk [4, 7, 2, 1, 1] 57, MacroEdge.mk [4, 7, 2, 1, 5] 61, MacroEdge.mk [4, 7, 2, 5] 49, MacroEdge.mk [4, 7, 6] 37, MacroEdge.mk [4, 9, 1, 1, 1] 58, MacroEdge.mk [4, 9, 1, 1, 5] 62, MacroEdge.mk [8, 2, 2, 1] 44, MacroEdge.mk [8, 2, 2, 5] 48, MacroEdge.mk [8, 2, 6] 36, MacroEdge.mk [8, 4, 1, 1, 1] 57, MacroEdge.mk [8, 4, 1, 1, 3] 59, MacroEdge.mk [8, 4, 1, 5] 49, MacroEdge.mk [8, 4, 5] 37, MacroEdge.mk [10] 8, MacroEdge.mk [14, 2, 1, 1] 49]
private def certK6_16_25_t463 : List MacroEdge := [MacroEdge.mk [3, 1, 3, 1, 1] 51, MacroEdge.mk [3, 1, 3, 1, 5] 55, MacroEdge.mk [3, 1, 3, 1, 7] 57, MacroEdge.mk [3, 1, 3, 5] 43, MacroEdge.mk [3, 1, 3, 7, 1] 57, MacroEdge.mk [3, 1, 3, 7, 3] 59, MacroEdge.mk [3, 1, 7] 31, MacroEdge.mk [3, 1, 9, 1] 45, MacroEdge.mk [3, 1, 9, 3, 1] 59, MacroEdge.mk [3, 5] 17, MacroEdge.mk [3, 7] 19, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 19, MacroEdge.mk [9, 3] 21, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t464 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 35, MacroEdge.mk [14, 1] 24]
private def certK6_16_25_t465 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 2, 1] 40, MacroEdge.mk [5, 1, 2, 3] 42, MacroEdge.mk [5, 1, 2, 7] 46, MacroEdge.mk [5, 1, 2, 9, 1] 60, MacroEdge.mk [5, 1, 6] 32, MacroEdge.mk [5, 1, 8] 34, MacroEdge.mk [5, 3, 1] 29, MacroEdge.mk [5, 3, 5] 33, MacroEdge.mk [5, 3, 7, 1, 1] 59, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9, 1] 35, MacroEdge.mk [5, 9, 3, 1, 1] 61, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t466 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3] 18, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9, 1] 36, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t467 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 2, 1, 1] 54, MacroEdge.mk [7, 1, 2, 1, 3] 56, MacroEdge.mk [7, 1, 2, 1, 7] 60, MacroEdge.mk [7, 1, 2, 5] 46, MacroEdge.mk [7, 1, 2, 7] 48, MacroEdge.mk [7, 1, 6] 34, MacroEdge.mk [7, 1, 8, 1] 48, MacroEdge.mk [7, 1, 8, 3] 50, MacroEdge.mk [7, 3, 1, 1] 43, MacroEdge.mk [7, 3, 1, 5] 47, MacroEdge.mk [7, 3, 1, 7, 1] 61, MacroEdge.mk [7, 3, 5] 35, MacroEdge.mk [7, 3, 7, 1] 49, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9] 25, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t468 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 31, MacroEdge.mk [8, 2, 3, 1] 45, MacroEdge.mk [8, 2, 3, 3, 1] 59, MacroEdge.mk [8, 2, 7] 37, MacroEdge.mk [8, 6] 23, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 5, 2, 1] 49]
private def certK6_16_25_t469 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 30, MacroEdge.mk [7, 2, 5] 34, MacroEdge.mk [7, 2, 7, 1] 48, MacroEdge.mk [7, 6] 22, MacroEdge.mk [7, 8, 1] 36, MacroEdge.mk [9, 1, 1, 1] 43, MacroEdge.mk [9, 1, 1, 3, 1] 57, MacroEdge.mk [9, 1, 1, 3, 5] 61, MacroEdge.mk [9, 1, 5] 35, MacroEdge.mk [9, 1, 7] 37, MacroEdge.mk [9, 5] 23, MacroEdge.mk [9, 7, 1] 37, MacroEdge.mk [13] 11]
private def certK6_16_25_t470 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 2, 1] 54, MacroEdge.mk [6, 2, 1, 2, 3] 56, MacroEdge.mk [6, 2, 1, 2, 7] 60, MacroEdge.mk [6, 2, 1, 6] 46, MacroEdge.mk [6, 2, 1, 8] 48, MacroEdge.mk [6, 2, 3, 1] 43, MacroEdge.mk [6, 2, 3, 5] 47, MacroEdge.mk [6, 2, 7] 35, MacroEdge.mk [6, 2, 9, 1] 49, MacroEdge.mk [6, 6] 21, MacroEdge.mk [6, 8] 23, MacroEdge.mk [8, 1] 18, MacroEdge.mk [8, 5] 22, MacroEdge.mk [8, 7, 1, 1, 1] 60, MacroEdge.mk [12] 10, MacroEdge.mk [14, 1, 2, 1, 1] 61]
private def certK6_16_25_t471 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 26, MacroEdge.mk [3, 2, 3] 28, MacroEdge.mk [3, 2, 7] 32, MacroEdge.mk [3, 2, 9, 1, 1] 58, MacroEdge.mk [3, 2, 9, 5] 50, MacroEdge.mk [3, 6] 18, MacroEdge.mk [3, 8] 20, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 5] 19, MacroEdge.mk [5, 7, 1, 1] 45, MacroEdge.mk [5, 7, 1, 3, 1] 59, MacroEdge.mk [5, 7, 5] 37, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21, MacroEdge.mk [11, 3, 1, 1] 47, MacroEdge.mk [11, 3, 1, 3] 49]
private def certK6_16_25_t472 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 34, MacroEdge.mk [12, 1, 3, 1, 1] 60]
private def certK6_16_25_t473 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 1] 40, MacroEdge.mk [5, 2, 1, 5] 44, MacroEdge.mk [5, 2, 1, 7, 1] 58, MacroEdge.mk [5, 2, 5] 32, MacroEdge.mk [5, 2, 7, 1] 46, MacroEdge.mk [5, 2, 7, 3, 1] 60, MacroEdge.mk [5, 6] 20, MacroEdge.mk [5, 8, 1] 34, MacroEdge.mk [5, 8, 3, 1] 48, MacroEdge.mk [5, 8, 3, 3] 50, MacroEdge.mk [7, 1, 1, 1, 1] 53, MacroEdge.mk [7, 1, 1, 1, 3] 55, MacroEdge.mk [7, 1, 1, 1, 7] 59, MacroEdge.mk [7, 1, 1, 1, 9] 61, MacroEdge.mk [7, 1, 1, 5] 45, MacroEdge.mk [7, 1, 1, 7] 47, MacroEdge.mk [7, 1, 5] 33, MacroEdge.mk [7, 1, 7, 1] 47, MacroEdge.mk [7, 1, 7, 3] 49, MacroEdge.mk [7, 5] 21, MacroEdge.mk [7, 7, 1] 35, MacroEdge.mk [7, 7, 3] 37, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_t474 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 2, 1] 51, MacroEdge.mk [4, 1, 1, 2, 5] 55, MacroEdge.mk [4, 1, 1, 2, 7] 57, MacroEdge.mk [4, 1, 1, 6] 43, MacroEdge.mk [4, 1, 1, 8, 1] 57, MacroEdge.mk [4, 1, 1, 8, 3] 59, MacroEdge.mk [4, 1, 3, 1, 1] 52, MacroEdge.mk [4, 1, 3, 1, 5] 56, MacroEdge.mk [4, 1, 3, 1, 7] 58, MacroEdge.mk [4, 1, 3, 5] 44, MacroEdge.mk [4, 1, 3, 7, 1] 58, MacroEdge.mk [4, 1, 7] 32, MacroEdge.mk [4, 1, 9, 1] 46, MacroEdge.mk [4, 1, 9, 3, 1] 60, MacroEdge.mk [4, 5] 18, MacroEdge.mk [4, 7] 20, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 20, MacroEdge.mk [10, 3] 22, MacroEdge.mk [14] 12]
private def certK6_16_25_t475 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 3, 1] 27, MacroEdge.mk [3, 3, 3, 1, 1] 53, MacroEdge.mk [3, 3, 3, 1, 3] 55, MacroEdge.mk [3, 3, 3, 1, 7] 59, MacroEdge.mk [3, 3, 3, 5] 45, MacroEdge.mk [3, 3, 3, 7] 47, MacroEdge.mk [3, 3, 7] 33, MacroEdge.mk [3, 3, 9, 1] 47, MacroEdge.mk [3, 3, 9, 3] 49, MacroEdge.mk [3, 7] 19, MacroEdge.mk [3, 9] 21, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7, MacroEdge.mk [13] 11]
private def certK6_16_25_t476 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 2, 1, 1] 55, MacroEdge.mk [8, 1, 2, 1, 3] 57, MacroEdge.mk [8, 1, 2, 1, 7] 61, MacroEdge.mk [8, 1, 2, 5] 47, MacroEdge.mk [8, 1, 2, 7] 49, MacroEdge.mk [8, 1, 6] 35, MacroEdge.mk [8, 1, 8, 1] 49, MacroEdge.mk [8, 3, 1, 1] 44, MacroEdge.mk [8, 3, 1, 5] 48, MacroEdge.mk [8, 3, 5] 36, MacroEdge.mk [8, 7] 24, MacroEdge.mk [12] 10, MacroEdge.mk [14] 12]
private def certK6_16_25_t477 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 21]
private def certK6_16_25_t478 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 27, MacroEdge.mk [4, 2, 3] 29, MacroEdge.mk [4, 2, 7] 33, MacroEdge.mk [4, 2, 9, 1, 1] 59, MacroEdge.mk [4, 6] 19, MacroEdge.mk [4, 8] 21, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 5] 20, MacroEdge.mk [6, 7, 1, 1] 46, MacroEdge.mk [6, 7, 1, 3, 1] 60, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 22, MacroEdge.mk [12, 3, 1, 1] 48, MacroEdge.mk [12, 3, 1, 3] 50]
private def certK6_16_25_t479 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9, MacroEdge.mk [13, 1, 1] 35, MacroEdge.mk [13, 1, 3, 1, 1] 61]
private def certK6_16_25_t480 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 14, MacroEdge.mk [4, 3, 1] 28, MacroEdge.mk [4, 3, 3, 1, 1] 54, MacroEdge.mk [4, 3, 3, 1, 3] 56, MacroEdge.mk [4, 3, 3, 1, 7] 60, MacroEdge.mk [4, 3, 3, 5] 46, MacroEdge.mk [4, 3, 3, 7] 48, MacroEdge.mk [4, 3, 7] 34, MacroEdge.mk [4, 3, 9, 1] 48, MacroEdge.mk [4, 7] 20, MacroEdge.mk [4, 9] 22, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8, MacroEdge.mk [14] 12]
private def certK6_16_25_t481 : List MacroEdge := [MacroEdge.mk [3, 1] 13, MacroEdge.mk [3, 5, 2, 1, 1] 54, MacroEdge.mk [3, 5, 2, 1, 5] 58, MacroEdge.mk [3, 5, 2, 1, 7] 60, MacroEdge.mk [3, 5, 2, 5] 46, MacroEdge.mk [3, 5, 2, 7, 1] 60, MacroEdge.mk [3, 5, 6] 34, MacroEdge.mk [3, 5, 8] 36, MacroEdge.mk [3, 7, 1, 1, 1] 55, MacroEdge.mk [3, 7, 1, 1, 5] 59, MacroEdge.mk [3, 7, 1, 1, 7] 61, MacroEdge.mk [3, 7, 1, 5] 47, MacroEdge.mk [3, 7, 1, 7, 1] 61, MacroEdge.mk [3, 7, 5] 35, MacroEdge.mk [3, 7, 7] 37, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 2, 1, 1] 56, MacroEdge.mk [9, 1, 2, 1, 3] 58, MacroEdge.mk [9, 1, 2, 1, 7] 62, MacroEdge.mk [9, 1, 2, 5] 48, MacroEdge.mk [9, 1, 2, 7] 50, MacroEdge.mk [9, 1, 6] 36, MacroEdge.mk [9, 3, 1, 1] 45, MacroEdge.mk [9, 3, 1, 5] 49, MacroEdge.mk [9, 7] 25, MacroEdge.mk [13] 11]
private def certK6_16_25_t482 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK6_16_25_t483 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 15, MacroEdge.mk [5, 3, 1] 29, MacroEdge.mk [5, 3, 3, 1, 1] 55, MacroEdge.mk [5, 3, 3, 1, 3] 57, MacroEdge.mk [5, 3, 3, 5] 47, MacroEdge.mk [5, 3, 3, 7] 49, MacroEdge.mk [5, 3, 7] 35, MacroEdge.mk [5, 3, 9, 1] 49, MacroEdge.mk [5, 7] 21, MacroEdge.mk [5, 9] 23, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_16_25_t484 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 16, MacroEdge.mk [6, 3, 1] 30, MacroEdge.mk [6, 3, 3, 1, 1] 56, MacroEdge.mk [6, 3, 3, 1, 3] 58, MacroEdge.mk [6, 3, 3, 5] 48, MacroEdge.mk [6, 3, 3, 7] 50, MacroEdge.mk [6, 3, 7] 36, MacroEdge.mk [6, 7] 22, MacroEdge.mk [6, 9] 24, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_16_25_t485 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 17, MacroEdge.mk [7, 3, 1] 31, MacroEdge.mk [7, 3, 3, 1, 1] 57, MacroEdge.mk [7, 3, 3, 1, 3] 59, MacroEdge.mk [7, 3, 3, 5] 49, MacroEdge.mk [7, 3, 7] 37, MacroEdge.mk [7, 7] 23, MacroEdge.mk [7, 9] 25, MacroEdge.mk [11] 9, MacroEdge.mk [13] 11]
private def certK6_16_25_chunk_0 : List (List MacroEdge) := [certK6_16_25_t0, certK6_16_25_t1, certK6_16_25_t2, certK6_16_25_t3, certK6_16_25_t4, certK6_16_25_t5, certK6_16_25_t6, certK6_16_25_t7, certK6_16_25_t8]
private def certK6_16_25_chunk_1 : List (List MacroEdge) := [certK6_16_25_t9, certK6_16_25_t10, certK6_16_25_t11, certK6_16_25_t12, certK6_16_25_t13, certK6_16_25_t14, certK6_16_25_t15, certK6_16_25_t16, certK6_16_25_t17]
private def certK6_16_25_chunk_2 : List (List MacroEdge) := [certK6_16_25_t18, certK6_16_25_t19, certK6_16_25_t20, certK6_16_25_t21, certK6_16_25_t22, certK6_16_25_t23, certK6_16_25_t24, certK6_16_25_t25, certK6_16_25_t26]
private def certK6_16_25_chunk_3 : List (List MacroEdge) := [certK6_16_25_t27, certK6_16_25_t28, certK6_16_25_t29, certK6_16_25_t30, certK6_16_25_t31, certK6_16_25_t32, certK6_16_25_t33, certK6_16_25_t34, certK6_16_25_t35]
private def certK6_16_25_chunk_4 : List (List MacroEdge) := [certK6_16_25_t36, certK6_16_25_t37, certK6_16_25_t38, certK6_16_25_t39, certK6_16_25_t40, certK6_16_25_t41, certK6_16_25_t42, certK6_16_25_t43, certK6_16_25_t44]
private def certK6_16_25_chunk_5 : List (List MacroEdge) := [certK6_16_25_t45, certK6_16_25_t46, certK6_16_25_t47, certK6_16_25_t48, certK6_16_25_t49, certK6_16_25_t50, certK6_16_25_t51, certK6_16_25_t52, certK6_16_25_t53]
private def certK6_16_25_chunk_6 : List (List MacroEdge) := [certK6_16_25_t54, certK6_16_25_t55, certK6_16_25_t56, certK6_16_25_t57, certK6_16_25_t58, certK6_16_25_t59, certK6_16_25_t60, certK6_16_25_t61, certK6_16_25_t62]
private def certK6_16_25_chunk_7 : List (List MacroEdge) := [certK6_16_25_t63, certK6_16_25_t64, certK6_16_25_t65, certK6_16_25_t66, certK6_16_25_t67, certK6_16_25_t68, certK6_16_25_t69, certK6_16_25_t70, certK6_16_25_t71]
private def certK6_16_25_chunk_8 : List (List MacroEdge) := [certK6_16_25_t72, certK6_16_25_t73, certK6_16_25_t74, certK6_16_25_t75, certK6_16_25_t76, certK6_16_25_t77, certK6_16_25_t78, certK6_16_25_t79, certK6_16_25_t80]
private def certK6_16_25_chunk_9 : List (List MacroEdge) := [certK6_16_25_t81, certK6_16_25_t82, certK6_16_25_t83, certK6_16_25_t84, certK6_16_25_t85, certK6_16_25_t86, certK6_16_25_t87, certK6_16_25_t88, certK6_16_25_t89]
private def certK6_16_25_chunk_10 : List (List MacroEdge) := [certK6_16_25_t90, certK6_16_25_t91, certK6_16_25_t92, certK6_16_25_t93, certK6_16_25_t94, certK6_16_25_t95, certK6_16_25_t96, certK6_16_25_t97, certK6_16_25_t98]
private def certK6_16_25_chunk_11 : List (List MacroEdge) := [certK6_16_25_t99, certK6_16_25_t100, certK6_16_25_t101, certK6_16_25_t102, certK6_16_25_t103, certK6_16_25_t104, certK6_16_25_t105, certK6_16_25_t106, certK6_16_25_t107]
private def certK6_16_25_chunk_12 : List (List MacroEdge) := [certK6_16_25_t108, certK6_16_25_t109, certK6_16_25_t110, certK6_16_25_t111, certK6_16_25_t112, certK6_16_25_t113, certK6_16_25_t114, certK6_16_25_t115, certK6_16_25_t116]
private def certK6_16_25_chunk_13 : List (List MacroEdge) := [certK6_16_25_t117, certK6_16_25_t118, certK6_16_25_t119, certK6_16_25_t120, certK6_16_25_t121, certK6_16_25_t122, certK6_16_25_t123, certK6_16_25_t124, certK6_16_25_t125]
private def certK6_16_25_chunk_14 : List (List MacroEdge) := [certK6_16_25_t126, certK6_16_25_t127, certK6_16_25_t128, certK6_16_25_t129, certK6_16_25_t130, certK6_16_25_t131, certK6_16_25_t132, certK6_16_25_t133, certK6_16_25_t134]
private def certK6_16_25_chunk_15 : List (List MacroEdge) := [certK6_16_25_t135, certK6_16_25_t136, certK6_16_25_t137, certK6_16_25_t138, certK6_16_25_t139, certK6_16_25_t140, certK6_16_25_t141, certK6_16_25_t142, certK6_16_25_t143]
private def certK6_16_25_chunk_16 : List (List MacroEdge) := [certK6_16_25_t144, certK6_16_25_t145, certK6_16_25_t146, certK6_16_25_t147, certK6_16_25_t148, certK6_16_25_t149, certK6_16_25_t150, certK6_16_25_t151, certK6_16_25_t152]
private def certK6_16_25_chunk_17 : List (List MacroEdge) := [certK6_16_25_t153, certK6_16_25_t154, certK6_16_25_t155, certK6_16_25_t156, certK6_16_25_t157, certK6_16_25_t158, certK6_16_25_t159, certK6_16_25_t160, certK6_16_25_t161]
private def certK6_16_25_chunk_18 : List (List MacroEdge) := [certK6_16_25_t162, certK6_16_25_t163, certK6_16_25_t164, certK6_16_25_t165, certK6_16_25_t166, certK6_16_25_t167, certK6_16_25_t168, certK6_16_25_t169, certK6_16_25_t170]
private def certK6_16_25_chunk_19 : List (List MacroEdge) := [certK6_16_25_t171, certK6_16_25_t172, certK6_16_25_t173, certK6_16_25_t174, certK6_16_25_t175, certK6_16_25_t176, certK6_16_25_t177, certK6_16_25_t178, certK6_16_25_t179]
private def certK6_16_25_chunk_20 : List (List MacroEdge) := [certK6_16_25_t180, certK6_16_25_t181, certK6_16_25_t182, certK6_16_25_t183, certK6_16_25_t184, certK6_16_25_t185, certK6_16_25_t186, certK6_16_25_t187, certK6_16_25_t188]
private def certK6_16_25_chunk_21 : List (List MacroEdge) := [certK6_16_25_t189, certK6_16_25_t190, certK6_16_25_t191, certK6_16_25_t192, certK6_16_25_t193, certK6_16_25_t194, certK6_16_25_t195, certK6_16_25_t196, certK6_16_25_t197]
private def certK6_16_25_chunk_22 : List (List MacroEdge) := [certK6_16_25_t198, certK6_16_25_t199, certK6_16_25_t200, certK6_16_25_t201, certK6_16_25_t202, certK6_16_25_t203, certK6_16_25_t204, certK6_16_25_t205, certK6_16_25_t206]
private def certK6_16_25_chunk_23 : List (List MacroEdge) := [certK6_16_25_t207, certK6_16_25_t208, certK6_16_25_t209, certK6_16_25_t210, certK6_16_25_t211, certK6_16_25_t212, certK6_16_25_t213, certK6_16_25_t214, certK6_16_25_t215]
private def certK6_16_25_chunk_24 : List (List MacroEdge) := [certK6_16_25_t216, certK6_16_25_t217, certK6_16_25_t218, certK6_16_25_t219, certK6_16_25_t220, certK6_16_25_t221, certK6_16_25_t222, certK6_16_25_t223, certK6_16_25_t224]
private def certK6_16_25_chunk_25 : List (List MacroEdge) := [certK6_16_25_t225, certK6_16_25_t226, certK6_16_25_t227, certK6_16_25_t228, certK6_16_25_t229, certK6_16_25_t230, certK6_16_25_t231, certK6_16_25_t232, certK6_16_25_t233]
private def certK6_16_25_chunk_26 : List (List MacroEdge) := [certK6_16_25_t234, certK6_16_25_t235, certK6_16_25_t236, certK6_16_25_t237, certK6_16_25_t238, certK6_16_25_t239, certK6_16_25_t240, certK6_16_25_t241, certK6_16_25_t242]
private def certK6_16_25_chunk_27 : List (List MacroEdge) := [certK6_16_25_t243, certK6_16_25_t244, certK6_16_25_t245, certK6_16_25_t246, certK6_16_25_t247, certK6_16_25_t248, certK6_16_25_t249, certK6_16_25_t250, certK6_16_25_t251]
private def certK6_16_25_chunk_28 : List (List MacroEdge) := [certK6_16_25_t252, certK6_16_25_t253, certK6_16_25_t254, certK6_16_25_t255, certK6_16_25_t256, certK6_16_25_t257, certK6_16_25_t258, certK6_16_25_t259, certK6_16_25_t260]
private def certK6_16_25_chunk_29 : List (List MacroEdge) := [certK6_16_25_t261, certK6_16_25_t262, certK6_16_25_t263, certK6_16_25_t264, certK6_16_25_t265, certK6_16_25_t266, certK6_16_25_t267, certK6_16_25_t268, certK6_16_25_t269]
private def certK6_16_25_chunk_30 : List (List MacroEdge) := [certK6_16_25_t270, certK6_16_25_t271, certK6_16_25_t272, certK6_16_25_t273, certK6_16_25_t274, certK6_16_25_t275, certK6_16_25_t276, certK6_16_25_t277, certK6_16_25_t278]
private def certK6_16_25_chunk_31 : List (List MacroEdge) := [certK6_16_25_t279, certK6_16_25_t280, certK6_16_25_t281, certK6_16_25_t282, certK6_16_25_t283, certK6_16_25_t284, certK6_16_25_t285, certK6_16_25_t286, certK6_16_25_t287]
private def certK6_16_25_chunk_32 : List (List MacroEdge) := [certK6_16_25_t288, certK6_16_25_t289, certK6_16_25_t290, certK6_16_25_t291, certK6_16_25_t292, certK6_16_25_t293, certK6_16_25_t294, certK6_16_25_t295, certK6_16_25_t296]
private def certK6_16_25_chunk_33 : List (List MacroEdge) := [certK6_16_25_t297, certK6_16_25_t298, certK6_16_25_t299, certK6_16_25_t300, certK6_16_25_t301, certK6_16_25_t302, certK6_16_25_t303, certK6_16_25_t304, certK6_16_25_t305]
private def certK6_16_25_chunk_34 : List (List MacroEdge) := [certK6_16_25_t306, certK6_16_25_t307, certK6_16_25_t308, certK6_16_25_t309, certK6_16_25_t310, certK6_16_25_t311, certK6_16_25_t312, certK6_16_25_t313, certK6_16_25_t314]
private def certK6_16_25_chunk_35 : List (List MacroEdge) := [certK6_16_25_t315, certK6_16_25_t316, certK6_16_25_t317, certK6_16_25_t318, certK6_16_25_t319, certK6_16_25_t320, certK6_16_25_t321, certK6_16_25_t322, certK6_16_25_t323]
private def certK6_16_25_chunk_36 : List (List MacroEdge) := [certK6_16_25_t324, certK6_16_25_t325, certK6_16_25_t326, certK6_16_25_t327, certK6_16_25_t328, certK6_16_25_t329, certK6_16_25_t330, certK6_16_25_t331, certK6_16_25_t332]
private def certK6_16_25_chunk_37 : List (List MacroEdge) := [certK6_16_25_t333, certK6_16_25_t334, certK6_16_25_t335, certK6_16_25_t336, certK6_16_25_t337, certK6_16_25_t338, certK6_16_25_t339, certK6_16_25_t340, certK6_16_25_t341]
private def certK6_16_25_chunk_38 : List (List MacroEdge) := [certK6_16_25_t342, certK6_16_25_t343, certK6_16_25_t344, certK6_16_25_t345, certK6_16_25_t346, certK6_16_25_t347, certK6_16_25_t348, certK6_16_25_t349, certK6_16_25_t350]
private def certK6_16_25_chunk_39 : List (List MacroEdge) := [certK6_16_25_t351, certK6_16_25_t352, certK6_16_25_t353, certK6_16_25_t354, certK6_16_25_t355, certK6_16_25_t356, certK6_16_25_t357, certK6_16_25_t358, certK6_16_25_t359]
private def certK6_16_25_chunk_40 : List (List MacroEdge) := [certK6_16_25_t360, certK6_16_25_t361, certK6_16_25_t362, certK6_16_25_t363, certK6_16_25_t364, certK6_16_25_t365, certK6_16_25_t366, certK6_16_25_t367, certK6_16_25_t368]
private def certK6_16_25_chunk_41 : List (List MacroEdge) := [certK6_16_25_t369, certK6_16_25_t370, certK6_16_25_t371, certK6_16_25_t372, certK6_16_25_t373, certK6_16_25_t374, certK6_16_25_t375, certK6_16_25_t376, certK6_16_25_t377]
private def certK6_16_25_chunk_42 : List (List MacroEdge) := [certK6_16_25_t378, certK6_16_25_t379, certK6_16_25_t380, certK6_16_25_t381, certK6_16_25_t382, certK6_16_25_t383, certK6_16_25_t384, certK6_16_25_t385, certK6_16_25_t386]
private def certK6_16_25_chunk_43 : List (List MacroEdge) := [certK6_16_25_t387, certK6_16_25_t388, certK6_16_25_t389, certK6_16_25_t390, certK6_16_25_t391, certK6_16_25_t392, certK6_16_25_t393, certK6_16_25_t394, certK6_16_25_t395]
private def certK6_16_25_chunk_44 : List (List MacroEdge) := [certK6_16_25_t396, certK6_16_25_t397, certK6_16_25_t398, certK6_16_25_t399, certK6_16_25_t400, certK6_16_25_t401, certK6_16_25_t402, certK6_16_25_t403, certK6_16_25_t404]
private def certK6_16_25_chunk_45 : List (List MacroEdge) := [certK6_16_25_t405, certK6_16_25_t406, certK6_16_25_t407, certK6_16_25_t408, certK6_16_25_t409, certK6_16_25_t410, certK6_16_25_t411, certK6_16_25_t412, certK6_16_25_t413]
private def certK6_16_25_chunk_46 : List (List MacroEdge) := [certK6_16_25_t414, certK6_16_25_t415, certK6_16_25_t416, certK6_16_25_t417, certK6_16_25_t418, certK6_16_25_t419, certK6_16_25_t420, certK6_16_25_t421, certK6_16_25_t422]
private def certK6_16_25_chunk_47 : List (List MacroEdge) := [certK6_16_25_t423, certK6_16_25_t424, certK6_16_25_t425, certK6_16_25_t426, certK6_16_25_t427, certK6_16_25_t428, certK6_16_25_t429, certK6_16_25_t430, certK6_16_25_t431]
private def certK6_16_25_chunk_48 : List (List MacroEdge) := [certK6_16_25_t432, certK6_16_25_t433, certK6_16_25_t434, certK6_16_25_t435, certK6_16_25_t436, certK6_16_25_t437, certK6_16_25_t438, certK6_16_25_t439, certK6_16_25_t440]
private def certK6_16_25_chunk_49 : List (List MacroEdge) := [certK6_16_25_t441, certK6_16_25_t442, certK6_16_25_t443, certK6_16_25_t444, certK6_16_25_t445, certK6_16_25_t446, certK6_16_25_t447, certK6_16_25_t448, certK6_16_25_t449]
private def certK6_16_25_chunk_50 : List (List MacroEdge) := [certK6_16_25_t450, certK6_16_25_t451, certK6_16_25_t452, certK6_16_25_t453, certK6_16_25_t454, certK6_16_25_t455, certK6_16_25_t456, certK6_16_25_t457, certK6_16_25_t458]
private def certK6_16_25_chunk_51 : List (List MacroEdge) := [certK6_16_25_t459, certK6_16_25_t460, certK6_16_25_t461, certK6_16_25_t462, certK6_16_25_t463, certK6_16_25_t464, certK6_16_25_t465, certK6_16_25_t466, certK6_16_25_t467]
private def certK6_16_25_chunk_52 : List (List MacroEdge) := [certK6_16_25_t468, certK6_16_25_t469, certK6_16_25_t470, certK6_16_25_t471, certK6_16_25_t472, certK6_16_25_t473, certK6_16_25_t474, certK6_16_25_t475, certK6_16_25_t476]
private def certK6_16_25_chunk_53 : List (List MacroEdge) := [certK6_16_25_t477, certK6_16_25_t478, certK6_16_25_t479, certK6_16_25_t480, certK6_16_25_t481, certK6_16_25_t482, certK6_16_25_t483, certK6_16_25_t484, certK6_16_25_t485]
private def certK6_16_25_chunks : List (List (List MacroEdge)) := [certK6_16_25_chunk_0, certK6_16_25_chunk_1, certK6_16_25_chunk_2, certK6_16_25_chunk_3, certK6_16_25_chunk_4, certK6_16_25_chunk_5, certK6_16_25_chunk_6, certK6_16_25_chunk_7, certK6_16_25_chunk_8, certK6_16_25_chunk_9, certK6_16_25_chunk_10, certK6_16_25_chunk_11, certK6_16_25_chunk_12, certK6_16_25_chunk_13, certK6_16_25_chunk_14, certK6_16_25_chunk_15, certK6_16_25_chunk_16, certK6_16_25_chunk_17, certK6_16_25_chunk_18, certK6_16_25_chunk_19, certK6_16_25_chunk_20, certK6_16_25_chunk_21, certK6_16_25_chunk_22, certK6_16_25_chunk_23, certK6_16_25_chunk_24, certK6_16_25_chunk_25, certK6_16_25_chunk_26, certK6_16_25_chunk_27, certK6_16_25_chunk_28, certK6_16_25_chunk_29, certK6_16_25_chunk_30, certK6_16_25_chunk_31, certK6_16_25_chunk_32, certK6_16_25_chunk_33, certK6_16_25_chunk_34, certK6_16_25_chunk_35, certK6_16_25_chunk_36, certK6_16_25_chunk_37, certK6_16_25_chunk_38, certK6_16_25_chunk_39, certK6_16_25_chunk_40, certK6_16_25_chunk_41, certK6_16_25_chunk_42, certK6_16_25_chunk_43, certK6_16_25_chunk_44, certK6_16_25_chunk_45, certK6_16_25_chunk_46, certK6_16_25_chunk_47, certK6_16_25_chunk_48, certK6_16_25_chunk_49, certK6_16_25_chunk_50, certK6_16_25_chunk_51, certK6_16_25_chunk_52, certK6_16_25_chunk_53]
private def certK6_16_25_weights : List Nat := [10131, 4256, 6692, 6690, 3217, 2380, 5650, 6519, 2509, 5080, 3745, 1810, 6920, 2850, 4005, 5284, 3202, 1601, 7992, 3399, 5926, 5842, 2845, 2474, 6662, 7530, 2465, 6459, 4657, 2318, 8258, 4292, 5612, 5019, 2515, 1641, 6770, 3477, 5362, 6967, 3804, 2542, 9141, 5428, 2860, 4458, 3860, 2284, 6642, 4052, 5109, 4666, 2391, 1873, 10081, 4417, 5638, 7319, 3633, 2033, 4847, 8160, 3026, 5830, 4627, 1752, 7849, 2513, 4619, 3955, 2567, 1793, 9908, 3001, 5472, 5703, 3178, 2929, 7518, 6796, 2275, 5954, 3993, 1990, 6833, 4816, 6268, 3750, 3065, 1873, 6995, 4126, 5003, 6061, 3559, 2854, 10323, 5510, 2829, 4741, 3531, 2349, 7304, 5232, 5360, 3755, 2926, 1750, 8110, 4186, 6945, 6378, 3685, 2408, 8963, 7847, 2931, 5707, 3187, 1833, 5981, 2388, 4242, 4313, 2815, 2168, 7969, 3464, 5946, 7218, 2741, 2832, 6601, 8365, 2278, 5312, 3609, 2352, 6241, 4522, 5662, 4039, 2802, 1524, 8083, 3631, 4728, 6548, 3312, 3080, 8947, 5209, 3220, 4975, 4570, 2172, 5710, 4881, 4699, 3995, 2316, 1624, 9289, 3564, 6315, 6271, 3137, 2458, 6745, 6807, 2640, 6319, 3497, 1854, 5881, 2815, 4059, 4799, 2951, 1721, 7747, 3213, 6481, 6001, 2863, 2282, 7883, 6715, 2545, 5572, 4469, 2564, 7331, 3901, 5434, 4008, 2996, 1552, 7434, 3281, 4810, 5567, 3674, 3624, 8546, 6740, 3004, 4553, 3287, 2133, 5894, 4595, 4207, 4588, 2740, 1729, 8139, 3664, 6564, 5936, 3856, 2423, 6254, 7508, 2801, 5786, 3760, 1720, 7243, 2925, 4211, 4207, 3226, 1845, 8964, 3007, 5590, 4974, 2857, 3234, 6653, 6363, 2385, 6490, 4271, 2039, 6756, 5716, 6372, 4424, 3387, 2045, 7034, 3773, 5452, 5599, 4122, 2968, 11301, 5979, 2743, 4304, 4445, 2441, 6611, 5178, 7555, 4230, 2978, 1519, 8307, 3593, 5886, 4882, 3701, 2959, 7162, 6143, 2907, 6316, 3659, 2028, 6329, 2455, 4300, 4374, 2394, 1951, 6710, 3181, 5729, 6596, 3022, 2248, 6791, 6558, 2565, 5190, 4842, 2335, 7356, 4543, 6438, 3811, 2763, 1789, 7797, 3784, 4892, 7166, 3389, 2304, 9296, 4669, 2947, 5157, 4172, 2125, 6262, 5350, 5662, 3640, 2547, 1469, 8975, 4016, 5590, 8902, 4012, 2226, 5997, 6303, 2615, 4924, 3847, 1820, 7042, 2890, 4040, 4692, 2556, 1915, 9937, 3050, 6596, 5456, 2907, 2092, 7593, 5280, 2352, 5212, 3787, 2464, 7526, 3838, 4962, 4626, 2688, 2061, 6639, 3550, 5062, 6219, 4146, 2726, 9386, 6051, 3123, 4484, 3562, 2646, 6726, 4292, 5589, 4229, 2699, 1906, 8697, 3741, 6389, 7018, 4026, 2335, 5950, 7174, 3152, 4757, 4230, 1925, 6280, 2968, 4194, 4681, 2427, 1769, 9469, 3106, 5157, 5937, 3293, 2669, 6872, 8893, 2343, 5752, 5682, 2543, 7026, 5235, 7099, 4483, 3008, 1624, 7133, 4193, 4576, 5168, 3324, 2412, 9193, 5084, 3501, 4230, 3943, 2661, 7181, 5220, 6106, 4297, 2701, 1718, 8157, 4069, 5753, 7334, 3015, 2707, 6711, 6936, 3058, 6048, 3806, 2100, 7926, 2422, 4585, 4499, 2869, 1921, 9118, 2901, 6242, 5865, 2702, 2510, 6828, 7741, 2668, 5214, 4673, 1905, 6626, 3711, 6769, 5058, 2883, 1829, 6989, 3961, 4729, 7945, 3325, 2992, 7801, 5822, 3044, 4470, 5067, 2135, 7182, 4382, 4984, 4580, 2917, 1851]
private def certK6_16_25_uTable : List (Nat × Nat × Nat) := [(3, 4, 1703), (3, 8, 1093), (3, 16, 701), (3, 32, 450), (3, 64, 288), (3, 128, 185), (3, 256, 118), (3, 512, 76), (3, 1024, 48), (3, 2048, 31), (3, 4096, 20), (3, 8192, 12), (3, 16384, 8), (9, 16, 1417), (9, 32, 909), (9, 64, 583), (9, 128, 374), (9, 256, 240), (9, 512, 154), (9, 1024, 98), (9, 2048, 63), (9, 4096, 40), (9, 8192, 26), (9, 16384, 16), (9, 32768, 10), (9, 65536, 6), (27, 64, 1178), (27, 128, 756), (27, 256, 485), (27, 512, 311), (27, 1024, 199), (27, 2048, 128), (27, 4096, 82), (27, 8192, 52), (27, 16384, 33), (27, 32768, 21), (27, 65536, 13), (27, 131072, 8), (81, 128, 1528), (81, 256, 980), (81, 512, 629), (81, 1024, 403), (81, 2048, 259), (81, 4096, 166), (81, 8192, 106), (81, 16384, 68), (81, 32768, 43), (81, 65536, 28), (81, 131072, 18), (81, 262144, 11), (81, 524288, 7), (243, 512, 1271), (243, 1024, 815), (243, 2048, 523), (243, 4096, 335), (243, 8192, 215), (243, 16384, 138), (243, 32768, 88), (243, 65536, 56), (243, 131072, 36), (243, 262144, 23), (243, 524288, 15), (243, 1048576, 9)]
private def certK6_16_25_lift_0 : List Nat := [10131, 4256, 6692, 6690, 3217, 2380, 5650, 6519, 2509, 5080, 3745, 1810, 6920, 2850, 4005, 5284, 3202, 1601, 7992, 3399, 5926, 5842, 2845, 2474, 6662, 7530, 2465, 6459, 4657, 2318, 8258, 4292, 5612, 5019, 2515, 1641, 6770, 3477, 5362, 6967, 3804, 2542, 9141, 5428, 2860, 4458, 3860, 2284, 6642, 4052, 5109, 4666, 2391, 1873, 10081, 4417, 5638, 7319, 3633, 2033, 4847, 8160, 3026, 5830, 4627, 1752, 7849, 2513, 4619, 3955, 2567, 1793, 9908, 3001, 5472, 5703, 3178, 2929, 7518, 6796, 2275, 5954, 3993, 1990, 6833, 4816, 6268, 3750, 3065, 1873, 6995, 4126, 5003, 6061, 3559, 2854, 10323, 5510, 2829, 4741, 3531, 2349, 7304, 5232, 5360, 3755, 2926, 1750, 8110, 4186, 6945, 6378, 3685, 2408, 8963, 7847, 2931, 5707, 3187, 1833, 5981, 2388, 4242, 4313, 2815, 2168, 7969, 3464, 5946, 7218, 2741, 2832, 6601, 8365, 2278, 5312, 3609, 2352, 6241, 4522, 5662, 4039, 2802, 1524, 8083, 3631, 4728, 6548, 3312, 3080, 8947, 5209, 3220, 4975, 4570, 2172, 5710, 4881, 4699, 3995, 2316, 1624, 9289, 3564, 6315, 6271, 3137, 2458, 6745, 6807, 2640, 6319, 3497, 1854, 5881, 2815, 4059, 4799, 2951, 1721, 7747, 3213, 6481, 6001, 2863, 2282, 7883, 6715, 2545, 5572, 4469, 2564, 7331, 3901, 5434, 4008, 2996, 1552, 7434, 3281, 4810, 5567, 3674, 3624, 8546, 6740, 3004, 4553, 3287, 2133, 5894, 4595, 4207, 4588, 2740, 1729, 8139, 3664, 6564, 5936, 3856, 2423, 6254, 7508, 2801, 5786, 3760, 1720, 7243, 2925, 4211, 4207, 3226, 1845, 8964, 3007, 5590, 4974, 2857, 3234, 6653, 6363, 2385, 6490, 4271, 2039, 6756, 5716, 6372, 4424, 3387, 2045, 7034, 3773, 5452, 5599, 4122, 2968, 11301, 5979, 2743, 4304, 4445, 2441, 6611, 5178, 7555, 4230, 2978, 1519, 8307, 3593, 5886, 4882, 3701, 2959, 7162, 6143, 2907, 6316, 3659, 2028, 6329, 2455, 4300, 4374, 2394, 1951, 6710, 3181, 5729, 6596, 3022, 2248, 6791, 6558, 2565, 5190, 4842, 2335, 7356, 4543, 6438, 3811, 2763, 1789, 7797, 3784, 4892, 7166, 3389, 2304, 9296, 4669, 2947, 5157, 4172, 2125, 6262, 5350, 5662, 3640, 2547, 1469, 8975, 4016, 5590, 8902, 4012, 2226, 5997, 6303, 2615, 4924, 3847, 1820, 7042, 2890, 4040, 4692, 2556, 1915, 9937, 3050, 6596, 5456, 2907, 2092, 7593, 5280, 2352, 5212, 3787, 2464, 7526, 3838, 4962, 4626, 2688, 2061, 6639, 3550, 5062, 6219, 4146, 2726, 9386, 6051, 3123, 4484, 3562, 2646, 6726, 4292, 5589, 4229, 2699, 1906, 8697, 3741, 6389, 7018, 4026, 2335, 5950, 7174, 3152, 4757, 4230, 1925, 6280, 2968, 4194, 4681, 2427, 1769, 9469, 3106, 5157, 5937, 3293, 2669, 6872, 8893, 2343, 5752, 5682, 2543, 7026, 5235, 7099, 4483, 3008, 1624, 7133, 4193, 4576, 5168, 3324, 2412, 9193, 5084, 3501, 4230, 3943, 2661, 7181, 5220, 6106, 4297, 2701, 1718, 8157, 4069, 5753, 7334, 3015, 2707, 6711, 6936, 3058, 6048, 3806, 2100, 7926, 2422, 4585, 4499, 2869, 1921, 9118, 2901, 6242, 5865, 2702, 2510, 6828, 7741, 2668, 5214, 4673, 1905, 6626, 3711, 6769, 5058, 2883, 1829, 6989, 3961, 4729, 7945, 3325, 2992, 7801, 5822, 3044, 4470, 5067, 2135, 7182, 4382, 4984, 4580, 2917, 1851]
private def certK6_16_25_lift_1 : List Nat := [8975, 3564, 5590, 6271, 3137, 2226, 5650, 6303, 2509, 4924, 3497, 1810, 5881, 2815, 4005, 4692, 2556, 1601, 7747, 3050, 5926, 5456, 2845, 2092, 6662, 5280, 2352, 5212, 3787, 2318, 7331, 3838, 4962, 4008, 2515, 1552, 6639, 3281, 4810, 5567, 3674, 2542, 8546, 5428, 2860, 4458, 3287, 2133, 5894, 4052, 4207, 4229, 2391, 1729, 8139, 3664, 5638, 5936, 3633, 2033, 4847, 7174, 2801, 4757, 3760, 1720, 6280, 2513, 4194, 3955, 2427, 1769, 8964, 3001, 5157, 4974, 2857, 2669, 6653, 6363, 2275, 5752, 3993, 1990, 6756, 4816, 6268, 3750, 3008, 1624, 6995, 3773, 4576, 5168, 3324, 2412, 9193, 5084, 2743, 4230, 3531, 2349, 6611, 5178, 5360, 3755, 2701, 1519, 8110, 3593, 5753, 4882, 3015, 2408, 6711, 6143, 2907, 5707, 3187, 1833, 5981, 2388, 4242, 4313, 2394, 1921, 6710, 2901, 5729, 5865, 2702, 2248, 6601, 6558, 2278, 5190, 3609, 1905, 6241, 3711, 5662, 3811, 2763, 1524, 6989, 3631, 4728, 6548, 3312, 2304, 7801, 4669, 2947, 4470, 4172, 2125, 5710, 4382, 4699, 3640, 2316, 1469]
private def certK6_16_25_lift_2 : List Nat := [8110, 3564, 5590, 4882, 3015, 2033, 4847, 6143, 2509, 4757, 3187, 1720, 5881, 2388, 4005, 3955, 2394, 1601, 6710, 2901, 5157, 4974, 2702, 2092, 6601, 5280, 2275, 5190, 3609, 1905, 6241, 3711, 4962, 3750, 2515, 1524, 6639, 3281, 4576, 5168, 3312, 2304, 7801, 4669, 2743, 4230, 3287, 2125, 5710, 4052, 4207, 3640, 2316, 1469]
private def certK6_16_25_lift_3 : List Nat := [6639, 2901, 4576, 4882, 2702, 2033, 4847, 4669, 2275, 4230, 3187, 1720, 5710, 2388, 4005, 3640, 2316, 1469]
private def certK6_16_25_lift_4 : List Nat := [4847, 2388, 2275, 3640, 2316, 1469]
private def certK6_16_25_lift_5 : List Nat := [2275, 1469]
private def certK6_16_25_liftTable : List (List Nat) := [certK6_16_25_lift_0, certK6_16_25_lift_1, certK6_16_25_lift_2, certK6_16_25_lift_3, certK6_16_25_lift_4, certK6_16_25_lift_5]private def certK6_16_25_uTree : BTree_s18 (Nat × Nat × Nat) := .node 31 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf (3, 4, 1703)) (.node 1 (.leaf (3, 8, 1093)) (.leaf (3, 16, 701)))) (.node 2 (.node 1 (.leaf (3, 32, 450)) (.leaf (3, 64, 288))) (.node 1 (.leaf (3, 128, 185)) (.leaf (3, 256, 118))))) (.node 4 (.node 2 (.node 1 (.leaf (3, 512, 76)) (.leaf (3, 1024, 48))) (.node 1 (.leaf (3, 2048, 31)) (.leaf (3, 4096, 20)))) (.node 2 (.node 1 (.leaf (3, 8192, 12)) (.leaf (3, 16384, 8))) (.node 1 (.leaf (9, 16, 1417)) (.leaf (9, 32, 909)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (9, 64, 583)) (.leaf (9, 128, 374))) (.node 1 (.leaf (9, 256, 240)) (.leaf (9, 512, 154)))) (.node 2 (.node 1 (.leaf (9, 1024, 98)) (.leaf (9, 2048, 63))) (.node 1 (.leaf (9, 4096, 40)) (.leaf (9, 8192, 26))))) (.node 4 (.node 2 (.node 1 (.leaf (9, 16384, 16)) (.leaf (9, 32768, 10))) (.node 1 (.leaf (9, 65536, 6)) (.leaf (27, 64, 1178)))) (.node 2 (.node 1 (.leaf (27, 128, 756)) (.leaf (27, 256, 485))) (.node 1 (.leaf (27, 512, 311)) (.leaf (27, 1024, 199))))))) (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (27, 2048, 128)) (.leaf (27, 4096, 82))) (.node 1 (.leaf (27, 8192, 52)) (.leaf (27, 16384, 33)))) (.node 2 (.node 1 (.leaf (27, 32768, 21)) (.leaf (27, 65536, 13))) (.node 1 (.leaf (27, 131072, 8)) (.leaf (81, 128, 1528))))) (.node 4 (.node 2 (.node 1 (.leaf (81, 256, 980)) (.leaf (81, 512, 629))) (.node 1 (.leaf (81, 1024, 403)) (.leaf (81, 2048, 259)))) (.node 2 (.node 1 (.leaf (81, 4096, 166)) (.leaf (81, 8192, 106))) (.node 1 (.leaf (81, 16384, 68)) (.leaf (81, 32768, 43)))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (81, 65536, 28)) (.leaf (81, 131072, 18))) (.node 1 (.leaf (81, 262144, 11)) (.leaf (81, 524288, 7)))) (.node 2 (.node 1 (.leaf (243, 512, 1271)) (.leaf (243, 1024, 815))) (.node 1 (.leaf (243, 2048, 523)) (.leaf (243, 4096, 335))))) (.node 4 (.node 2 (.node 1 (.leaf (243, 8192, 215)) (.leaf (243, 16384, 138))) (.node 1 (.leaf (243, 32768, 88)) (.leaf (243, 65536, 56)))) (.node 2 (.node 1 (.leaf (243, 131072, 36)) (.leaf (243, 262144, 23))) (.node 1 (.leaf (243, 524288, 15)) (.leaf (243, 1048576, 9)))))))
private def certK6_16_25_bt_0 : BTree_s18 Nat := .node 243 (.node 121 (.node 60 (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 10131) (.node 1 (.leaf 4256) (.leaf 6692))) (.node 2 (.node 1 (.leaf 6690) (.leaf 3217)) (.node 1 (.leaf 2380) (.leaf 5650)))) (.node 4 (.node 2 (.node 1 (.leaf 6519) (.leaf 2509)) (.node 1 (.leaf 5080) (.leaf 3745))) (.node 2 (.node 1 (.leaf 1810) (.leaf 6920)) (.node 1 (.leaf 2850) (.leaf 4005))))) (.node 7 (.node 3 (.node 1 (.leaf 5284) (.node 1 (.leaf 3202) (.leaf 1601))) (.node 2 (.node 1 (.leaf 7992) (.leaf 3399)) (.node 1 (.leaf 5926) (.leaf 5842)))) (.node 4 (.node 2 (.node 1 (.leaf 2845) (.leaf 2474)) (.node 1 (.leaf 6662) (.leaf 7530))) (.node 2 (.node 1 (.leaf 2465) (.leaf 6459)) (.node 1 (.leaf 4657) (.leaf 2318)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 8258) (.node 1 (.leaf 4292) (.leaf 5612))) (.node 2 (.node 1 (.leaf 5019) (.leaf 2515)) (.node 1 (.leaf 1641) (.leaf 6770)))) (.node 4 (.node 2 (.node 1 (.leaf 3477) (.leaf 5362)) (.node 1 (.leaf 6967) (.leaf 3804))) (.node 2 (.node 1 (.leaf 2542) (.leaf 9141)) (.node 1 (.leaf 5428) (.leaf 2860))))) (.node 7 (.node 3 (.node 1 (.leaf 4458) (.node 1 (.leaf 3860) (.leaf 2284))) (.node 2 (.node 1 (.leaf 6642) (.leaf 4052)) (.node 1 (.leaf 5109) (.leaf 4666)))) (.node 4 (.node 2 (.node 1 (.leaf 2391) (.leaf 1873)) (.node 1 (.leaf 10081) (.leaf 4417))) (.node 2 (.node 1 (.leaf 5638) (.leaf 7319)) (.node 1 (.leaf 3633) (.leaf 2033))))))) (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 4847) (.node 1 (.leaf 8160) (.leaf 3026))) (.node 2 (.node 1 (.leaf 5830) (.leaf 4627)) (.node 1 (.leaf 1752) (.leaf 7849)))) (.node 4 (.node 2 (.node 1 (.leaf 2513) (.leaf 4619)) (.node 1 (.leaf 3955) (.leaf 2567))) (.node 2 (.node 1 (.leaf 1793) (.leaf 9908)) (.node 1 (.leaf 3001) (.leaf 5472))))) (.node 7 (.node 3 (.node 1 (.leaf 5703) (.node 1 (.leaf 3178) (.leaf 2929))) (.node 2 (.node 1 (.leaf 7518) (.leaf 6796)) (.node 1 (.leaf 2275) (.leaf 5954)))) (.node 4 (.node 2 (.node 1 (.leaf 3993) (.leaf 1990)) (.node 1 (.leaf 6833) (.leaf 4816))) (.node 2 (.node 1 (.leaf 6268) (.leaf 3750)) (.node 1 (.leaf 3065) (.leaf 1873)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 6995) (.node 1 (.leaf 4126) (.leaf 5003))) (.node 2 (.node 1 (.leaf 6061) (.leaf 3559)) (.node 1 (.leaf 2854) (.leaf 10323)))) (.node 4 (.node 2 (.node 1 (.leaf 5510) (.leaf 2829)) (.node 1 (.leaf 4741) (.leaf 3531))) (.node 2 (.node 1 (.leaf 2349) (.leaf 7304)) (.node 1 (.leaf 5232) (.leaf 5360))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 3755) (.leaf 2926)) (.node 1 (.leaf 1750) (.leaf 8110))) (.node 2 (.node 1 (.leaf 4186) (.leaf 6945)) (.node 1 (.leaf 6378) (.leaf 3685)))) (.node 4 (.node 2 (.node 1 (.leaf 2408) (.leaf 8963)) (.node 1 (.leaf 7847) (.leaf 2931))) (.node 2 (.node 1 (.leaf 5707) (.leaf 3187)) (.node 1 (.leaf 1833) (.leaf 5981)))))))) (.node 61 (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 2388) (.node 1 (.leaf 4242) (.leaf 4313))) (.node 2 (.node 1 (.leaf 2815) (.leaf 2168)) (.node 1 (.leaf 7969) (.leaf 3464)))) (.node 4 (.node 2 (.node 1 (.leaf 5946) (.leaf 7218)) (.node 1 (.leaf 2741) (.leaf 2832))) (.node 2 (.node 1 (.leaf 6601) (.leaf 8365)) (.node 1 (.leaf 2278) (.leaf 5312))))) (.node 7 (.node 3 (.node 1 (.leaf 3609) (.node 1 (.leaf 2352) (.leaf 6241))) (.node 2 (.node 1 (.leaf 4522) (.leaf 5662)) (.node 1 (.leaf 4039) (.leaf 2802)))) (.node 4 (.node 2 (.node 1 (.leaf 1524) (.leaf 8083)) (.node 1 (.leaf 3631) (.leaf 4728))) (.node 2 (.node 1 (.leaf 6548) (.leaf 3312)) (.node 1 (.leaf 3080) (.leaf 8947)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 5209) (.node 1 (.leaf 3220) (.leaf 4975))) (.node 2 (.node 1 (.leaf 4570) (.leaf 2172)) (.node 1 (.leaf 5710) (.leaf 4881)))) (.node 4 (.node 2 (.node 1 (.leaf 4699) (.leaf 3995)) (.node 1 (.leaf 2316) (.leaf 1624))) (.node 2 (.node 1 (.leaf 9289) (.leaf 3564)) (.node 1 (.leaf 6315) (.leaf 6271))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 3137) (.leaf 2458)) (.node 1 (.leaf 6745) (.leaf 6807))) (.node 2 (.node 1 (.leaf 2640) (.leaf 6319)) (.node 1 (.leaf 3497) (.leaf 1854)))) (.node 4 (.node 2 (.node 1 (.leaf 5881) (.leaf 2815)) (.node 1 (.leaf 4059) (.leaf 4799))) (.node 2 (.node 1 (.leaf 2951) (.leaf 1721)) (.node 1 (.leaf 7747) (.leaf 3213))))))) (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 6481) (.node 1 (.leaf 6001) (.leaf 2863))) (.node 2 (.node 1 (.leaf 2282) (.leaf 7883)) (.node 1 (.leaf 6715) (.leaf 2545)))) (.node 4 (.node 2 (.node 1 (.leaf 5572) (.leaf 4469)) (.node 1 (.leaf 2564) (.leaf 7331))) (.node 2 (.node 1 (.leaf 3901) (.leaf 5434)) (.node 1 (.leaf 4008) (.leaf 2996))))) (.node 7 (.node 3 (.node 1 (.leaf 1552) (.node 1 (.leaf 7434) (.leaf 3281))) (.node 2 (.node 1 (.leaf 4810) (.leaf 5567)) (.node 1 (.leaf 3674) (.leaf 3624)))) (.node 4 (.node 2 (.node 1 (.leaf 8546) (.leaf 6740)) (.node 1 (.leaf 3004) (.leaf 4553))) (.node 2 (.node 1 (.leaf 3287) (.leaf 2133)) (.node 1 (.leaf 5894) (.leaf 4595)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 4207) (.node 1 (.leaf 4588) (.leaf 2740))) (.node 2 (.node 1 (.leaf 1729) (.leaf 8139)) (.node 1 (.leaf 3664) (.leaf 6564)))) (.node 4 (.node 2 (.node 1 (.leaf 5936) (.leaf 3856)) (.node 1 (.leaf 2423) (.leaf 6254))) (.node 2 (.node 1 (.leaf 7508) (.leaf 2801)) (.node 1 (.leaf 5786) (.leaf 3760))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 1720) (.leaf 7243)) (.node 1 (.leaf 2925) (.leaf 4211))) (.node 2 (.node 1 (.leaf 4207) (.leaf 3226)) (.node 1 (.leaf 1845) (.leaf 8964)))) (.node 4 (.node 2 (.node 1 (.leaf 3007) (.leaf 5590)) (.node 1 (.leaf 4974) (.leaf 2857))) (.node 2 (.node 1 (.leaf 3234) (.leaf 6653)) (.node 1 (.leaf 6363) (.leaf 2385))))))))) (.node 121 (.node 60 (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 6490) (.node 1 (.leaf 4271) (.leaf 2039))) (.node 2 (.node 1 (.leaf 6756) (.leaf 5716)) (.node 1 (.leaf 6372) (.leaf 4424)))) (.node 4 (.node 2 (.node 1 (.leaf 3387) (.leaf 2045)) (.node 1 (.leaf 7034) (.leaf 3773))) (.node 2 (.node 1 (.leaf 5452) (.leaf 5599)) (.node 1 (.leaf 4122) (.leaf 2968))))) (.node 7 (.node 3 (.node 1 (.leaf 11301) (.node 1 (.leaf 5979) (.leaf 2743))) (.node 2 (.node 1 (.leaf 4304) (.leaf 4445)) (.node 1 (.leaf 2441) (.leaf 6611)))) (.node 4 (.node 2 (.node 1 (.leaf 5178) (.leaf 7555)) (.node 1 (.leaf 4230) (.leaf 2978))) (.node 2 (.node 1 (.leaf 1519) (.leaf 8307)) (.node 1 (.leaf 3593) (.leaf 5886)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 4882) (.node 1 (.leaf 3701) (.leaf 2959))) (.node 2 (.node 1 (.leaf 7162) (.leaf 6143)) (.node 1 (.leaf 2907) (.leaf 6316)))) (.node 4 (.node 2 (.node 1 (.leaf 3659) (.leaf 2028)) (.node 1 (.leaf 6329) (.leaf 2455))) (.node 2 (.node 1 (.leaf 4300) (.leaf 4374)) (.node 1 (.leaf 2394) (.leaf 1951))))) (.node 7 (.node 3 (.node 1 (.leaf 6710) (.node 1 (.leaf 3181) (.leaf 5729))) (.node 2 (.node 1 (.leaf 6596) (.leaf 3022)) (.node 1 (.leaf 2248) (.leaf 6791)))) (.node 4 (.node 2 (.node 1 (.leaf 6558) (.leaf 2565)) (.node 1 (.leaf 5190) (.leaf 4842))) (.node 2 (.node 1 (.leaf 2335) (.leaf 7356)) (.node 1 (.leaf 4543) (.leaf 6438))))))) (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 3811) (.node 1 (.leaf 2763) (.leaf 1789))) (.node 2 (.node 1 (.leaf 7797) (.leaf 3784)) (.node 1 (.leaf 4892) (.leaf 7166)))) (.node 4 (.node 2 (.node 1 (.leaf 3389) (.leaf 2304)) (.node 1 (.leaf 9296) (.leaf 4669))) (.node 2 (.node 1 (.leaf 2947) (.leaf 5157)) (.node 1 (.leaf 4172) (.leaf 2125))))) (.node 7 (.node 3 (.node 1 (.leaf 6262) (.node 1 (.leaf 5350) (.leaf 5662))) (.node 2 (.node 1 (.leaf 3640) (.leaf 2547)) (.node 1 (.leaf 1469) (.leaf 8975)))) (.node 4 (.node 2 (.node 1 (.leaf 4016) (.leaf 5590)) (.node 1 (.leaf 8902) (.leaf 4012))) (.node 2 (.node 1 (.leaf 2226) (.leaf 5997)) (.node 1 (.leaf 6303) (.leaf 2615)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 4924) (.node 1 (.leaf 3847) (.leaf 1820))) (.node 2 (.node 1 (.leaf 7042) (.leaf 2890)) (.node 1 (.leaf 4040) (.leaf 4692)))) (.node 4 (.node 2 (.node 1 (.leaf 2556) (.leaf 1915)) (.node 1 (.leaf 9937) (.leaf 3050))) (.node 2 (.node 1 (.leaf 6596) (.leaf 5456)) (.node 1 (.leaf 2907) (.leaf 2092))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 7593) (.leaf 5280)) (.node 1 (.leaf 2352) (.leaf 5212))) (.node 2 (.node 1 (.leaf 3787) (.leaf 2464)) (.node 1 (.leaf 7526) (.leaf 3838)))) (.node 4 (.node 2 (.node 1 (.leaf 4962) (.leaf 4626)) (.node 1 (.leaf 2688) (.leaf 2061))) (.node 2 (.node 1 (.leaf 6639) (.leaf 3550)) (.node 1 (.leaf 5062) (.leaf 6219)))))))) (.node 61 (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 4146) (.node 1 (.leaf 2726) (.leaf 9386))) (.node 2 (.node 1 (.leaf 6051) (.leaf 3123)) (.node 1 (.leaf 4484) (.leaf 3562)))) (.node 4 (.node 2 (.node 1 (.leaf 2646) (.leaf 6726)) (.node 1 (.leaf 4292) (.leaf 5589))) (.node 2 (.node 1 (.leaf 4229) (.leaf 2699)) (.node 1 (.leaf 1906) (.leaf 8697))))) (.node 7 (.node 3 (.node 1 (.leaf 3741) (.node 1 (.leaf 6389) (.leaf 7018))) (.node 2 (.node 1 (.leaf 4026) (.leaf 2335)) (.node 1 (.leaf 5950) (.leaf 7174)))) (.node 4 (.node 2 (.node 1 (.leaf 3152) (.leaf 4757)) (.node 1 (.leaf 4230) (.leaf 1925))) (.node 2 (.node 1 (.leaf 6280) (.leaf 2968)) (.node 1 (.leaf 4194) (.leaf 4681)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 2427) (.node 1 (.leaf 1769) (.leaf 9469))) (.node 2 (.node 1 (.leaf 3106) (.leaf 5157)) (.node 1 (.leaf 5937) (.leaf 3293)))) (.node 4 (.node 2 (.node 1 (.leaf 2669) (.leaf 6872)) (.node 1 (.leaf 8893) (.leaf 2343))) (.node 2 (.node 1 (.leaf 5752) (.leaf 5682)) (.node 1 (.leaf 2543) (.leaf 7026))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 5235) (.leaf 7099)) (.node 1 (.leaf 4483) (.leaf 3008))) (.node 2 (.node 1 (.leaf 1624) (.leaf 7133)) (.node 1 (.leaf 4193) (.leaf 4576)))) (.node 4 (.node 2 (.node 1 (.leaf 5168) (.leaf 3324)) (.node 1 (.leaf 2412) (.leaf 9193))) (.node 2 (.node 1 (.leaf 5084) (.leaf 3501)) (.node 1 (.leaf 4230) (.leaf 3943))))))) (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 2661) (.node 1 (.leaf 7181) (.leaf 5220))) (.node 2 (.node 1 (.leaf 6106) (.leaf 4297)) (.node 1 (.leaf 2701) (.leaf 1718)))) (.node 4 (.node 2 (.node 1 (.leaf 8157) (.leaf 4069)) (.node 1 (.leaf 5753) (.leaf 7334))) (.node 2 (.node 1 (.leaf 3015) (.leaf 2707)) (.node 1 (.leaf 6711) (.leaf 6936))))) (.node 7 (.node 3 (.node 1 (.leaf 3058) (.node 1 (.leaf 6048) (.leaf 3806))) (.node 2 (.node 1 (.leaf 2100) (.leaf 7926)) (.node 1 (.leaf 2422) (.leaf 4585)))) (.node 4 (.node 2 (.node 1 (.leaf 4499) (.leaf 2869)) (.node 1 (.leaf 1921) (.leaf 9118))) (.node 2 (.node 1 (.leaf 2901) (.leaf 6242)) (.node 1 (.leaf 5865) (.leaf 2702)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 2510) (.node 1 (.leaf 6828) (.leaf 7741))) (.node 2 (.node 1 (.leaf 2668) (.leaf 5214)) (.node 1 (.leaf 4673) (.leaf 1905)))) (.node 4 (.node 2 (.node 1 (.leaf 6626) (.leaf 3711)) (.node 1 (.leaf 6769) (.leaf 5058))) (.node 2 (.node 1 (.leaf 2883) (.leaf 1829)) (.node 1 (.leaf 6989) (.leaf 3961))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 4729) (.leaf 7945)) (.node 1 (.leaf 3325) (.leaf 2992))) (.node 2 (.node 1 (.leaf 7801) (.leaf 5822)) (.node 1 (.leaf 3044) (.leaf 4470)))) (.node 4 (.node 2 (.node 1 (.leaf 5067) (.leaf 2135)) (.node 1 (.leaf 7182) (.leaf 4382))) (.node 2 (.node 1 (.leaf 4984) (.leaf 4580)) (.node 1 (.leaf 2917) (.leaf 1851)))))))))
private def certK6_16_25_bt_1 : BTree_s18 Nat := .node 81 (.node 40 (.node 20 (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 8975) (.leaf 3564)) (.node 1 (.leaf 5590) (.node 1 (.leaf 6271) (.leaf 3137)))) (.node 2 (.node 1 (.leaf 2226) (.leaf 5650)) (.node 1 (.leaf 6303) (.node 1 (.leaf 2509) (.leaf 4924))))) (.node 5 (.node 2 (.node 1 (.leaf 3497) (.leaf 1810)) (.node 1 (.leaf 5881) (.node 1 (.leaf 2815) (.leaf 4005)))) (.node 2 (.node 1 (.leaf 4692) (.leaf 2556)) (.node 1 (.leaf 1601) (.node 1 (.leaf 7747) (.leaf 3050)))))) (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 5926) (.leaf 5456)) (.node 1 (.leaf 2845) (.node 1 (.leaf 2092) (.leaf 6662)))) (.node 2 (.node 1 (.leaf 5280) (.leaf 2352)) (.node 1 (.leaf 5212) (.node 1 (.leaf 3787) (.leaf 2318))))) (.node 5 (.node 2 (.node 1 (.leaf 7331) (.leaf 3838)) (.node 1 (.leaf 4962) (.node 1 (.leaf 4008) (.leaf 2515)))) (.node 2 (.node 1 (.leaf 1552) (.leaf 6639)) (.node 1 (.leaf 3281) (.node 1 (.leaf 4810) (.leaf 5567))))))) (.node 20 (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 3674) (.leaf 2542)) (.node 1 (.leaf 8546) (.node 1 (.leaf 5428) (.leaf 2860)))) (.node 2 (.node 1 (.leaf 4458) (.leaf 3287)) (.node 1 (.leaf 2133) (.node 1 (.leaf 5894) (.leaf 4052))))) (.node 5 (.node 2 (.node 1 (.leaf 4207) (.leaf 4229)) (.node 1 (.leaf 2391) (.node 1 (.leaf 1729) (.leaf 8139)))) (.node 2 (.node 1 (.leaf 3664) (.leaf 5638)) (.node 1 (.leaf 5936) (.node 1 (.leaf 3633) (.leaf 2033)))))) (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 4847) (.leaf 7174)) (.node 1 (.leaf 2801) (.node 1 (.leaf 4757) (.leaf 3760)))) (.node 2 (.node 1 (.leaf 1720) (.leaf 6280)) (.node 1 (.leaf 2513) (.node 1 (.leaf 4194) (.leaf 3955))))) (.node 5 (.node 2 (.node 1 (.leaf 2427) (.leaf 1769)) (.node 1 (.leaf 8964) (.node 1 (.leaf 3001) (.leaf 5157)))) (.node 3 (.node 1 (.leaf 4974) (.node 1 (.leaf 2857) (.leaf 2669))) (.node 1 (.leaf 6653) (.node 1 (.leaf 6363) (.leaf 2275)))))))) (.node 40 (.node 20 (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 5752) (.leaf 3993)) (.node 1 (.leaf 1990) (.node 1 (.leaf 6756) (.leaf 4816)))) (.node 2 (.node 1 (.leaf 6268) (.leaf 3750)) (.node 1 (.leaf 3008) (.node 1 (.leaf 1624) (.leaf 6995))))) (.node 5 (.node 2 (.node 1 (.leaf 3773) (.leaf 4576)) (.node 1 (.leaf 5168) (.node 1 (.leaf 3324) (.leaf 2412)))) (.node 2 (.node 1 (.leaf 9193) (.leaf 5084)) (.node 1 (.leaf 2743) (.node 1 (.leaf 4230) (.leaf 3531)))))) (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 2349) (.leaf 6611)) (.node 1 (.leaf 5178) (.node 1 (.leaf 5360) (.leaf 3755)))) (.node 2 (.node 1 (.leaf 2701) (.leaf 1519)) (.node 1 (.leaf 8110) (.node 1 (.leaf 3593) (.leaf 5753))))) (.node 5 (.node 2 (.node 1 (.leaf 4882) (.leaf 3015)) (.node 1 (.leaf 2408) (.node 1 (.leaf 6711) (.leaf 6143)))) (.node 2 (.node 1 (.leaf 2907) (.leaf 5707)) (.node 1 (.leaf 3187) (.node 1 (.leaf 1833) (.leaf 5981))))))) (.node 20 (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 2388) (.leaf 4242)) (.node 1 (.leaf 4313) (.node 1 (.leaf 2394) (.leaf 1921)))) (.node 2 (.node 1 (.leaf 6710) (.leaf 2901)) (.node 1 (.leaf 5729) (.node 1 (.leaf 5865) (.leaf 2702))))) (.node 5 (.node 2 (.node 1 (.leaf 2248) (.leaf 6601)) (.node 1 (.leaf 6558) (.node 1 (.leaf 2278) (.leaf 5190)))) (.node 2 (.node 1 (.leaf 3609) (.leaf 1905)) (.node 1 (.leaf 6241) (.node 1 (.leaf 3711) (.leaf 5662)))))) (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 3811) (.leaf 2763)) (.node 1 (.leaf 1524) (.node 1 (.leaf 6989) (.leaf 3631)))) (.node 2 (.node 1 (.leaf 4728) (.leaf 6548)) (.node 1 (.leaf 3312) (.node 1 (.leaf 2304) (.leaf 7801))))) (.node 5 (.node 2 (.node 1 (.leaf 4669) (.leaf 2947)) (.node 1 (.leaf 4470) (.node 1 (.leaf 4172) (.leaf 2125)))) (.node 3 (.node 1 (.leaf 5710) (.node 1 (.leaf 4382) (.leaf 4699))) (.node 1 (.leaf 3640) (.node 1 (.leaf 2316) (.leaf 1469))))))))
private def certK6_16_25_bt_2 : BTree_s18 Nat := .node 27 (.node 13 (.node 6 (.node 3 (.node 1 (.leaf 8110) (.node 1 (.leaf 3564) (.leaf 5590))) (.node 1 (.leaf 4882) (.node 1 (.leaf 3015) (.leaf 2033)))) (.node 3 (.node 1 (.leaf 4847) (.node 1 (.leaf 6143) (.leaf 2509))) (.node 2 (.node 1 (.leaf 4757) (.leaf 3187)) (.node 1 (.leaf 1720) (.leaf 5881))))) (.node 7 (.node 3 (.node 1 (.leaf 2388) (.node 1 (.leaf 4005) (.leaf 3955))) (.node 2 (.node 1 (.leaf 2394) (.leaf 1601)) (.node 1 (.leaf 6710) (.leaf 2901)))) (.node 3 (.node 1 (.leaf 5157) (.node 1 (.leaf 4974) (.leaf 2702))) (.node 2 (.node 1 (.leaf 2092) (.leaf 6601)) (.node 1 (.leaf 5280) (.leaf 2275)))))) (.node 13 (.node 6 (.node 3 (.node 1 (.leaf 5190) (.node 1 (.leaf 3609) (.leaf 1905))) (.node 1 (.leaf 6241) (.node 1 (.leaf 3711) (.leaf 4962)))) (.node 3 (.node 1 (.leaf 3750) (.node 1 (.leaf 2515) (.leaf 1524))) (.node 2 (.node 1 (.leaf 6639) (.leaf 3281)) (.node 1 (.leaf 4576) (.leaf 5168))))) (.node 7 (.node 3 (.node 1 (.leaf 3312) (.node 1 (.leaf 2304) (.leaf 7801))) (.node 2 (.node 1 (.leaf 4669) (.leaf 2743)) (.node 1 (.leaf 4230) (.leaf 3287)))) (.node 3 (.node 1 (.leaf 2125) (.node 1 (.leaf 5710) (.leaf 4052))) (.node 2 (.node 1 (.leaf 4207) (.leaf 3640)) (.node 1 (.leaf 2316) (.leaf 1469))))))
private def certK6_16_25_bt_3 : BTree_s18 Nat := .node 9 (.node 4 (.node 2 (.node 1 (.leaf 6639) (.leaf 2901)) (.node 1 (.leaf 4576) (.leaf 4882))) (.node 2 (.node 1 (.leaf 2702) (.leaf 2033)) (.node 1 (.leaf 4847) (.node 1 (.leaf 4669) (.leaf 2275))))) (.node 4 (.node 2 (.node 1 (.leaf 4230) (.leaf 3187)) (.node 1 (.leaf 1720) (.leaf 5710))) (.node 2 (.node 1 (.leaf 2388) (.leaf 4005)) (.node 1 (.leaf 3640) (.node 1 (.leaf 2316) (.leaf 1469)))))
private def certK6_16_25_bt_4 : BTree_s18 Nat := .node 3 (.node 1 (.leaf 4847) (.node 1 (.leaf 2388) (.leaf 2275))) (.node 1 (.leaf 3640) (.node 1 (.leaf 2316) (.leaf 1469)))
private def certK6_16_25_bt_5 : BTree_s18 Nat := .node 1 (.leaf 2275) (.leaf 1469)
private def certK6_16_25_tblTrees : List (BTree_s18 Nat) := [certK6_16_25_bt_0, certK6_16_25_bt_1, certK6_16_25_bt_2, certK6_16_25_bt_3, certK6_16_25_bt_4, certK6_16_25_bt_5]

/-- Verified `K = 6, d_max = 5, β_up = 16/25 = 0.6400` CW certificate (`486` states, `6210` edges, `bThresh = 7282` matching `certK5.bThresh = 7282` per Erratum 0B-1). -/
def certK6_16_25 : CWCert := {
  K := 6, p := 16, q := 25, minM := 3, kappa := 3, bThresh := 7282, prec := 2048,
  weights := certK6_16_25_weights,
  uTable := certK6_16_25_uTable,
  trees := certK6_16_25_chunks.flatten
}

set_option maxRecDepth 2048 in
private theorem certK6_16_25_weights_ok :
    certK6_16_25.weights.all (fun w => decide (1 ≤ w)) = true := by decide

private theorem certK6_16_25_uTable_ok :
    certK6_16_25.uTable.all (fun (den, num, uVal) =>
      1 <= den && den < num && 1 <= uVal &&
      uVal ^ certK6_16_25.q * num ^ certK6_16_25.p <= certK6_16_25.prec ^ certK6_16_25.q * den ^ certK6_16_25.p) = true := by decide

private theorem certK6_16_25_uMatch_ok :
    btreeMatches_s18 certK6_16_25_uTree certK6_16_25.uTable = true := by decide

set_option maxRecDepth 4096 in
private theorem certK6_16_25_tblMatch_ok :
    (List.range 6).all (fun d =>
      btreeMatches_s18 (certK6_16_25_tblTrees.getD d .empty) (certK6_16_25_liftTable.getD d [])) = true := by decide

set_option maxRecDepth 2048 in
private theorem certK6_16_25_lift_ok :
    (List.range 5).all (fun d =>
      checkLiftStepBTree_s18 6 (d + 1)
        (certK6_16_25_tblTrees.getD d .empty)
        (certK6_16_25_tblTrees.getD (d + 1) .empty)
        (certK6_16_25_liftTable.getD (d + 1) []).length) = true := by decide

set_option maxRecDepth 2048 in
private theorem certK6_16_25_weights_len_ok :
    hasLen_s18 certK6_16_25.weights 486 = true := by decide

private theorem certK6_16_25_chunk_0_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 0 certK6_16_25_chunk_0 = true := by decide
private theorem certK6_16_25_chunk_1_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 1 certK6_16_25_chunk_1 = true := by decide
private theorem certK6_16_25_chunk_2_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 2 certK6_16_25_chunk_2 = true := by decide
private theorem certK6_16_25_chunk_3_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 3 certK6_16_25_chunk_3 = true := by decide
private theorem certK6_16_25_chunk_4_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 4 certK6_16_25_chunk_4 = true := by decide
private theorem certK6_16_25_chunk_5_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 5 certK6_16_25_chunk_5 = true := by decide
private theorem certK6_16_25_chunk_6_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 6 certK6_16_25_chunk_6 = true := by decide
private theorem certK6_16_25_chunk_7_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 7 certK6_16_25_chunk_7 = true := by decide
private theorem certK6_16_25_chunk_8_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 8 certK6_16_25_chunk_8 = true := by decide
private theorem certK6_16_25_chunk_9_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 9 certK6_16_25_chunk_9 = true := by decide
private theorem certK6_16_25_chunk_10_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 10 certK6_16_25_chunk_10 = true := by decide
private theorem certK6_16_25_chunk_11_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 11 certK6_16_25_chunk_11 = true := by decide
private theorem certK6_16_25_chunk_12_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 12 certK6_16_25_chunk_12 = true := by decide
private theorem certK6_16_25_chunk_13_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 13 certK6_16_25_chunk_13 = true := by decide
private theorem certK6_16_25_chunk_14_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 14 certK6_16_25_chunk_14 = true := by decide
private theorem certK6_16_25_chunk_15_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 15 certK6_16_25_chunk_15 = true := by decide
private theorem certK6_16_25_chunk_16_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 16 certK6_16_25_chunk_16 = true := by decide
private theorem certK6_16_25_chunk_17_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 17 certK6_16_25_chunk_17 = true := by decide
private theorem certK6_16_25_chunk_18_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 18 certK6_16_25_chunk_18 = true := by decide
private theorem certK6_16_25_chunk_19_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 19 certK6_16_25_chunk_19 = true := by decide
private theorem certK6_16_25_chunk_20_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 20 certK6_16_25_chunk_20 = true := by decide
private theorem certK6_16_25_chunk_21_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 21 certK6_16_25_chunk_21 = true := by decide
private theorem certK6_16_25_chunk_22_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 22 certK6_16_25_chunk_22 = true := by decide
private theorem certK6_16_25_chunk_23_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 23 certK6_16_25_chunk_23 = true := by decide
private theorem certK6_16_25_chunk_24_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 24 certK6_16_25_chunk_24 = true := by decide
private theorem certK6_16_25_chunk_25_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 25 certK6_16_25_chunk_25 = true := by decide
private theorem certK6_16_25_chunk_26_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 26 certK6_16_25_chunk_26 = true := by decide
private theorem certK6_16_25_chunk_27_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 27 certK6_16_25_chunk_27 = true := by decide
private theorem certK6_16_25_chunk_28_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 28 certK6_16_25_chunk_28 = true := by decide
private theorem certK6_16_25_chunk_29_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 29 certK6_16_25_chunk_29 = true := by decide
private theorem certK6_16_25_chunk_30_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 30 certK6_16_25_chunk_30 = true := by decide
private theorem certK6_16_25_chunk_31_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 31 certK6_16_25_chunk_31 = true := by decide
private theorem certK6_16_25_chunk_32_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 32 certK6_16_25_chunk_32 = true := by decide
private theorem certK6_16_25_chunk_33_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 33 certK6_16_25_chunk_33 = true := by decide
private theorem certK6_16_25_chunk_34_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 34 certK6_16_25_chunk_34 = true := by decide
private theorem certK6_16_25_chunk_35_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 35 certK6_16_25_chunk_35 = true := by decide
private theorem certK6_16_25_chunk_36_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 36 certK6_16_25_chunk_36 = true := by decide
private theorem certK6_16_25_chunk_37_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 37 certK6_16_25_chunk_37 = true := by decide
private theorem certK6_16_25_chunk_38_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 38 certK6_16_25_chunk_38 = true := by decide
private theorem certK6_16_25_chunk_39_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 39 certK6_16_25_chunk_39 = true := by decide
private theorem certK6_16_25_chunk_40_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 40 certK6_16_25_chunk_40 = true := by decide
private theorem certK6_16_25_chunk_41_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 41 certK6_16_25_chunk_41 = true := by decide
private theorem certK6_16_25_chunk_42_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 42 certK6_16_25_chunk_42 = true := by decide
private theorem certK6_16_25_chunk_43_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 43 certK6_16_25_chunk_43 = true := by decide
private theorem certK6_16_25_chunk_44_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 44 certK6_16_25_chunk_44 = true := by decide
private theorem certK6_16_25_chunk_45_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 45 certK6_16_25_chunk_45 = true := by decide
private theorem certK6_16_25_chunk_46_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 46 certK6_16_25_chunk_46 = true := by decide
private theorem certK6_16_25_chunk_47_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 47 certK6_16_25_chunk_47 = true := by decide
private theorem certK6_16_25_chunk_48_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 48 certK6_16_25_chunk_48 = true := by decide
private theorem certK6_16_25_chunk_49_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 49 certK6_16_25_chunk_49 = true := by decide
private theorem certK6_16_25_chunk_50_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 50 certK6_16_25_chunk_50 = true := by decide
private theorem certK6_16_25_chunk_51_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 51 certK6_16_25_chunk_51 = true := by decide
private theorem certK6_16_25_chunk_52_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 52 certK6_16_25_chunk_52 = true := by decide
private theorem certK6_16_25_chunk_53_ok : checkChunkBTree_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees 53 certK6_16_25_chunk_53 = true := by decide
private def certK6_16_25_grp_0 : List (List (List MacroEdge)) := [certK6_16_25_chunk_0, certK6_16_25_chunk_1, certK6_16_25_chunk_2, certK6_16_25_chunk_3, certK6_16_25_chunk_4, certK6_16_25_chunk_5, certK6_16_25_chunk_6, certK6_16_25_chunk_7, certK6_16_25_chunk_8]
private theorem certK6_16_25_grp_0_ok : allChunksBTreeOk_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees certK6_16_25_grp_0 0 = true :=
  allChunksBTreeOk_nine_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees _ _ _ _ _ _ _ _ _ 0
    certK6_16_25_chunk_0_ok certK6_16_25_chunk_1_ok certK6_16_25_chunk_2_ok certK6_16_25_chunk_3_ok certK6_16_25_chunk_4_ok certK6_16_25_chunk_5_ok certK6_16_25_chunk_6_ok certK6_16_25_chunk_7_ok certK6_16_25_chunk_8_ok
private def certK6_16_25_grp_1 : List (List (List MacroEdge)) := [certK6_16_25_chunk_9, certK6_16_25_chunk_10, certK6_16_25_chunk_11, certK6_16_25_chunk_12, certK6_16_25_chunk_13, certK6_16_25_chunk_14, certK6_16_25_chunk_15, certK6_16_25_chunk_16, certK6_16_25_chunk_17]
private theorem certK6_16_25_grp_1_ok : allChunksBTreeOk_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees certK6_16_25_grp_1 9 = true :=
  allChunksBTreeOk_nine_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees _ _ _ _ _ _ _ _ _ 9
    certK6_16_25_chunk_9_ok certK6_16_25_chunk_10_ok certK6_16_25_chunk_11_ok certK6_16_25_chunk_12_ok certK6_16_25_chunk_13_ok certK6_16_25_chunk_14_ok certK6_16_25_chunk_15_ok certK6_16_25_chunk_16_ok certK6_16_25_chunk_17_ok
private def certK6_16_25_grp_2 : List (List (List MacroEdge)) := [certK6_16_25_chunk_18, certK6_16_25_chunk_19, certK6_16_25_chunk_20, certK6_16_25_chunk_21, certK6_16_25_chunk_22, certK6_16_25_chunk_23, certK6_16_25_chunk_24, certK6_16_25_chunk_25, certK6_16_25_chunk_26]
private theorem certK6_16_25_grp_2_ok : allChunksBTreeOk_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees certK6_16_25_grp_2 18 = true :=
  allChunksBTreeOk_nine_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees _ _ _ _ _ _ _ _ _ 18
    certK6_16_25_chunk_18_ok certK6_16_25_chunk_19_ok certK6_16_25_chunk_20_ok certK6_16_25_chunk_21_ok certK6_16_25_chunk_22_ok certK6_16_25_chunk_23_ok certK6_16_25_chunk_24_ok certK6_16_25_chunk_25_ok certK6_16_25_chunk_26_ok
private def certK6_16_25_grp_3 : List (List (List MacroEdge)) := [certK6_16_25_chunk_27, certK6_16_25_chunk_28, certK6_16_25_chunk_29, certK6_16_25_chunk_30, certK6_16_25_chunk_31, certK6_16_25_chunk_32, certK6_16_25_chunk_33, certK6_16_25_chunk_34, certK6_16_25_chunk_35]
private theorem certK6_16_25_grp_3_ok : allChunksBTreeOk_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees certK6_16_25_grp_3 27 = true :=
  allChunksBTreeOk_nine_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees _ _ _ _ _ _ _ _ _ 27
    certK6_16_25_chunk_27_ok certK6_16_25_chunk_28_ok certK6_16_25_chunk_29_ok certK6_16_25_chunk_30_ok certK6_16_25_chunk_31_ok certK6_16_25_chunk_32_ok certK6_16_25_chunk_33_ok certK6_16_25_chunk_34_ok certK6_16_25_chunk_35_ok
private def certK6_16_25_grp_4 : List (List (List MacroEdge)) := [certK6_16_25_chunk_36, certK6_16_25_chunk_37, certK6_16_25_chunk_38, certK6_16_25_chunk_39, certK6_16_25_chunk_40, certK6_16_25_chunk_41, certK6_16_25_chunk_42, certK6_16_25_chunk_43, certK6_16_25_chunk_44]
private theorem certK6_16_25_grp_4_ok : allChunksBTreeOk_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees certK6_16_25_grp_4 36 = true :=
  allChunksBTreeOk_nine_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees _ _ _ _ _ _ _ _ _ 36
    certK6_16_25_chunk_36_ok certK6_16_25_chunk_37_ok certK6_16_25_chunk_38_ok certK6_16_25_chunk_39_ok certK6_16_25_chunk_40_ok certK6_16_25_chunk_41_ok certK6_16_25_chunk_42_ok certK6_16_25_chunk_43_ok certK6_16_25_chunk_44_ok
private def certK6_16_25_grp_5 : List (List (List MacroEdge)) := [certK6_16_25_chunk_45, certK6_16_25_chunk_46, certK6_16_25_chunk_47, certK6_16_25_chunk_48, certK6_16_25_chunk_49, certK6_16_25_chunk_50, certK6_16_25_chunk_51, certK6_16_25_chunk_52, certK6_16_25_chunk_53]
private theorem certK6_16_25_grp_5_ok : allChunksBTreeOk_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees certK6_16_25_grp_5 45 = true :=
  allChunksBTreeOk_nine_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees _ _ _ _ _ _ _ _ _ 45
    certK6_16_25_chunk_45_ok certK6_16_25_chunk_46_ok certK6_16_25_chunk_47_ok certK6_16_25_chunk_48_ok certK6_16_25_chunk_49_ok certK6_16_25_chunk_50_ok certK6_16_25_chunk_51_ok certK6_16_25_chunk_52_ok certK6_16_25_chunk_53_ok
private theorem certK6_16_25_all_chunks_ok : allChunksBTreeOk_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees certK6_16_25_chunks 0 = true := by
  have h01 := allChunksBTreeOk_append_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees certK6_16_25_grp_0 certK6_16_25_grp_1 0 certK6_16_25_grp_0_ok certK6_16_25_grp_1_ok
  have h02 := allChunksBTreeOk_append_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees (certK6_16_25_grp_0 ++ certK6_16_25_grp_1) certK6_16_25_grp_2 0 h01 certK6_16_25_grp_2_ok
  have h03 := allChunksBTreeOk_append_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees (certK6_16_25_grp_0 ++ certK6_16_25_grp_1 ++ certK6_16_25_grp_2) certK6_16_25_grp_3 0 h02 certK6_16_25_grp_3_ok
  have h04 := allChunksBTreeOk_append_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees (certK6_16_25_grp_0 ++ certK6_16_25_grp_1 ++ certK6_16_25_grp_2 ++ certK6_16_25_grp_3) certK6_16_25_grp_4 0 h03 certK6_16_25_grp_4_ok
  have h05 := allChunksBTreeOk_append_s18 6 3 3 7282 2048 certK6_16_25_uTree certK6_16_25_tblTrees (certK6_16_25_grp_0 ++ certK6_16_25_grp_1 ++ certK6_16_25_grp_2 ++ certK6_16_25_grp_3 ++ certK6_16_25_grp_4) certK6_16_25_grp_5 0 h04 certK6_16_25_grp_5_ok
  have hEq : certK6_16_25_chunks = certK6_16_25_grp_0 ++ certK6_16_25_grp_1 ++ certK6_16_25_grp_2 ++ certK6_16_25_grp_3 ++ certK6_16_25_grp_4 ++ certK6_16_25_grp_5 := rfl
  rw [hEq]
  exact h05

/-- **`S18-KL-Obj0B-Thm2.1` (Primary `K = 6, d_max = 5, β_up = 16/25 = 0.6400` CW Validity)**:
    Verified via `6`-level `liftTable` (`486/162/54/18/6/2`) + `54` chunked `decide` lemmas (`9` states/chunk). -/
theorem certK6_16_25_valid : isValidCW certK6_16_25 = true :=
  cw_valid_of_btree_chunks_s18 certK6_16_25 certK6_16_25_liftTable
    certK6_16_25_uTree certK6_16_25_tblTrees certK6_16_25_chunks
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hasLen_eq_s18 certK6_16_25.weights 486 certK6_16_25_weights_len_ok)
    certK6_16_25_weights_ok certK6_16_25_uTable_ok certK6_16_25_uMatch_ok
    rfl rfl certK6_16_25_tblMatch_ok rfl certK6_16_25_lift_ok rfl (by decide)
    certK6_16_25_all_chunks_ok

/-- **`S18-KL-Obj0B-Thm2.1` (All-Scale Lower Bound at `β_up = 16/25 = 0.6400 > 3/5 = 0.60`)**:
    For every divergent orbit `n_div ∈ E_div`, there exist `m0 ≥ 3` and constants `c_num, c_den ≥ 1`
    such that for all `Y ≥ m0` and `x` with `3 * Y ≤ 2 * x`, there is a duplicate-free list `xs` in
    `A_Y ∩ [1, x]` satisfying `c_num * x ^ 16 ≤ c_den * xs.length ^ 25 * Y ^ 16`. -/
theorem upward_macro_tree_B1_K6_16_25_lower_bound {n_div : Nat} (hdiv : InEDiv n_div) :
    ∃ m0 c_num c_den : Nat, 3 ≤ m0 ∧ 1 ≤ c_num ∧ 1 ≤ c_den ∧
      ∀ Y x : Nat, m0 ≤ Y → 3 * Y ≤ 2 * x →
        ∃ xs : List Nat, xs.Nodup ∧ (∀ n ∈ xs, NeverBelowY Y n ∧ 1 ≤ n ∧ n ≤ x) ∧
          c_num * x ^ 16 ≤ c_den * xs.length ^ 25 * Y ^ 16 :=
  upward_macro_tree_of_cw_cert_s18 certK6_16_25 certK6_16_25_valid rfl rfl rfl hdiv

/-- **`S18-KL-Obj0B-Thm2.1` (All-Scale `E_div = ∅` Reduction at `16/25 = 0.6400`)**:
    If `f(x) → ∞`, `3 * f(x) ≤ 2 * x` eventually, and `#(A_{f(x)} ∩ [1, x]) = o((x / f(x))^{16/25})`,
    then `E_div = ∅`. -/
theorem eDiv_empty_of_sparse_A_Y_B1_K6_16_25 (f : Nat → Nat)
    (hf_inf : ∀ M : Nat, ∃ X0 : Nat, ∀ x : Nat, X0 ≤ x → M ≤ f x)
    (hf_ceil : ∃ X1 : Nat, ∀ x : Nat, X1 ≤ x → 3 * f x ≤ 2 * x)
    (hf_sparse : ∀ c_num c_den : Nat, 1 ≤ c_num → 1 ≤ c_den →
      ∃ X2 : Nat, ∀ x : Nat, X2 ≤ x →
        ∀ xs : List Nat, xs.Nodup → (∀ n ∈ xs, NeverBelowY (f x) n ∧ 1 ≤ n ∧ n ≤ x) →
          c_den * xs.length ^ 25 * (f x) ^ 16 < c_num * x ^ 16) :
    EDivEmpty :=
  eDiv_empty_of_sparse_A_Y_gen (p := 16) (q := 25) (C_scale := 3)
    (by decide) (by decide) (by decide) (fun _ hdiv => upward_macro_tree_B1_K6_16_25_lower_bound hdiv)
    f hf_inf hf_ceil hf_sparse

/-! ### Compact `K = 6, d_max = 5, p = 5, q = 8 (β_up = 5/8 = 0.6250)` CW Certificate -/

-- K=6, d_max=5, p=5, q=8, prec=1000, B_thresh=1821, kappa=3, K0_nat_bits=164
private def certK6_5_8_t0 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 28]
private def certK6_5_8_t1 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 27, MacroEdge.mk [9, 1, 3] 29, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t2 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 26, MacroEdge.mk [8, 1, 3, 1] 38, MacroEdge.mk [8, 1, 3, 3, 1] 50, MacroEdge.mk [8, 5] 20]
private def certK6_5_8_t3 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 1] 32, MacroEdge.mk [3, 2, 1, 3, 1] 44, MacroEdge.mk [3, 2, 1, 3, 3] 46, MacroEdge.mk [3, 2, 1, 3, 7] 50, MacroEdge.mk [3, 2, 1, 7] 38, MacroEdge.mk [3, 2, 5] 26, MacroEdge.mk [3, 2, 7] 28, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8, 1] 28, MacroEdge.mk [3, 8, 3] 30, MacroEdge.mk [5, 1, 1] 23, MacroEdge.mk [5, 1, 5] 27, MacroEdge.mk [5, 1, 7, 1] 39, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7, 1] 29, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19, MacroEdge.mk [11, 3, 1] 31]
private def certK6_5_8_t4 : List MacroEdge := [MacroEdge.mk [4, 2, 2, 1] 34, MacroEdge.mk [4, 2, 2, 3, 1] 46, MacroEdge.mk [4, 2, 2, 3, 3] 48, MacroEdge.mk [4, 2, 2, 3, 7] 52, MacroEdge.mk [4, 2, 2, 7] 40, MacroEdge.mk [4, 2, 6] 28, MacroEdge.mk [4, 2, 8] 30, MacroEdge.mk [4, 4, 1] 25, MacroEdge.mk [4, 4, 5] 29, MacroEdge.mk [4, 4, 7, 1] 41, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1, 1, 1] 49, MacroEdge.mk [12, 1, 1, 1] 40]
private def certK6_5_8_t5 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 25, MacroEdge.mk [7, 1, 3, 1] 37, MacroEdge.mk [7, 1, 3, 3, 1] 49, MacroEdge.mk [7, 1, 3, 3, 3] 51, MacroEdge.mk [7, 1, 7] 31, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t6 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 22, MacroEdge.mk [4, 1, 5] 26, MacroEdge.mk [4, 1, 7, 1] 38, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7, 1] 28, MacroEdge.mk [4, 7, 3, 1] 40, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3, 1] 30]
private def certK6_5_8_t7 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3] 13, MacroEdge.mk [3, 7, 2, 1] 38, MacroEdge.mk [3, 7, 2, 3] 40, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t8 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3] 18, MacroEdge.mk [12] 10]
private def certK6_5_8_t9 : List MacroEdge := [MacroEdge.mk [3, 2, 2, 1] 33, MacroEdge.mk [3, 2, 2, 3, 1] 45, MacroEdge.mk [3, 2, 2, 3, 3] 47, MacroEdge.mk [3, 2, 2, 3, 7] 51, MacroEdge.mk [3, 2, 2, 7] 39, MacroEdge.mk [3, 2, 6] 27, MacroEdge.mk [3, 2, 8] 29, MacroEdge.mk [3, 4, 1] 24, MacroEdge.mk [3, 4, 5] 28, MacroEdge.mk [3, 4, 7, 1] 40, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1, 1, 1] 48, MacroEdge.mk [9, 2, 1, 5] 42, MacroEdge.mk [11, 1, 1, 1] 39]
private def certK6_5_8_t10 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 24, MacroEdge.mk [6, 1, 3, 1] 36, MacroEdge.mk [6, 1, 3, 3, 1] 48, MacroEdge.mk [6, 1, 3, 3, 3] 50, MacroEdge.mk [6, 1, 3, 7] 42, MacroEdge.mk [6, 1, 7] 30, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t11 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 30]
private def certK6_5_8_t12 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 2, 1] 33, MacroEdge.mk [4, 1, 2, 5] 37, MacroEdge.mk [4, 1, 2, 7, 1] 49, MacroEdge.mk [4, 1, 6] 27, MacroEdge.mk [4, 1, 8, 1] 39, MacroEdge.mk [4, 3, 1, 1, 1] 44, MacroEdge.mk [4, 3, 1, 1, 3] 46, MacroEdge.mk [4, 3, 1, 1, 7] 50, MacroEdge.mk [4, 3, 1, 5] 38, MacroEdge.mk [4, 3, 1, 7] 40, MacroEdge.mk [4, 3, 5] 28, MacroEdge.mk [4, 3, 7, 1] 40, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t13 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7, 1] 27, MacroEdge.mk [3, 7, 3, 1] 39, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3, 1] 29, MacroEdge.mk [9, 3, 3] 31]
private def certK6_5_8_t14 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK6_5_8_t15 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3] 15, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t16 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3, 1, 1] 36, MacroEdge.mk [6, 3, 1, 3] 38, MacroEdge.mk [6, 3, 5] 30, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t17 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3] 17, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t18 : List MacroEdge := [MacroEdge.mk [2, 2, 2, 1] 32, MacroEdge.mk [2, 2, 2, 3, 1] 44, MacroEdge.mk [2, 2, 2, 3, 3] 46, MacroEdge.mk [2, 2, 2, 3, 7] 50, MacroEdge.mk [2, 2, 2, 7] 38, MacroEdge.mk [2, 2, 6] 26, MacroEdge.mk [2, 2, 8] 28, MacroEdge.mk [2, 4, 1] 23, MacroEdge.mk [2, 4, 5] 27, MacroEdge.mk [2, 4, 7, 1] 39, MacroEdge.mk [2, 8] 17, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 1, 1] 47, MacroEdge.mk [8, 2, 1, 1, 3] 49, MacroEdge.mk [8, 2, 1, 5] 41, MacroEdge.mk [10, 1, 1, 1] 38]
private def certK6_5_8_t19 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 26, MacroEdge.mk [7, 2, 3] 28, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t20 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 1] 35, MacroEdge.mk [6, 2, 1, 3, 1] 47, MacroEdge.mk [6, 2, 1, 3, 5] 51, MacroEdge.mk [6, 2, 1, 7] 41, MacroEdge.mk [6, 2, 5] 29, MacroEdge.mk [6, 2, 7] 31, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8, 1] 31, MacroEdge.mk [8, 1, 1] 26, MacroEdge.mk [8, 1, 5] 30, MacroEdge.mk [12] 10]
private def certK6_5_8_t21 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 23, MacroEdge.mk [5, 1, 3, 1] 35, MacroEdge.mk [5, 1, 3, 3, 1] 47, MacroEdge.mk [5, 1, 3, 3, 3] 49, MacroEdge.mk [5, 1, 3, 7] 41, MacroEdge.mk [5, 1, 7] 29, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t22 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 29, MacroEdge.mk [10, 2, 3] 31, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t23 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 24, MacroEdge.mk [5, 2, 3, 1] 36, MacroEdge.mk [5, 2, 3, 3] 38, MacroEdge.mk [5, 2, 7] 30, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7, 1] 31, MacroEdge.mk [11] 9]
private def certK6_5_8_t24 : List MacroEdge := [MacroEdge.mk [2, 2] 11, MacroEdge.mk [2, 6] 15, MacroEdge.mk [2, 8] 17, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 5, 2, 1] 37, MacroEdge.mk [4, 5, 6] 31, MacroEdge.mk [4, 7, 1] 28, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3, 1] 30]
private def certK6_5_8_t25 : List MacroEdge := [MacroEdge.mk [3, 1, 2, 1] 32, MacroEdge.mk [3, 1, 2, 5] 36, MacroEdge.mk [3, 1, 2, 7, 1] 48, MacroEdge.mk [3, 1, 6] 26, MacroEdge.mk [3, 1, 8, 1] 38, MacroEdge.mk [3, 3, 1, 1, 1] 43, MacroEdge.mk [3, 3, 1, 1, 3] 45, MacroEdge.mk [3, 3, 1, 1, 7] 49, MacroEdge.mk [3, 3, 1, 5] 37, MacroEdge.mk [3, 3, 1, 7] 39, MacroEdge.mk [3, 3, 5] 27, MacroEdge.mk [3, 3, 7, 1] 39, MacroEdge.mk [3, 3, 7, 3] 41, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t26 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3, 1] 28, MacroEdge.mk [8, 3, 3] 30, MacroEdge.mk [12] 10]
private def certK6_5_8_t27 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 29]
private def certK6_5_8_t28 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 23, MacroEdge.mk [4, 2, 5, 2, 1] 48, MacroEdge.mk [4, 2, 5, 2, 5] 52, MacroEdge.mk [4, 2, 7, 1, 1] 49, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8, 1] 29, MacroEdge.mk [6, 1, 1, 1] 34, MacroEdge.mk [6, 1, 1, 3] 36, MacroEdge.mk [6, 1, 1, 7] 40, MacroEdge.mk [6, 1, 5] 28, MacroEdge.mk [6, 1, 7] 30, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7, 1] 30, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t29 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 30]
private def certK6_5_8_t30 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3] 14, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t31 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3] 19]
private def certK6_5_8_t32 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK6_5_8_t33 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3, 1, 1] 35, MacroEdge.mk [5, 3, 1, 3] 37, MacroEdge.mk [5, 3, 5] 29, MacroEdge.mk [5, 3, 7] 31, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t34 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3] 16, MacroEdge.mk [6, 7, 2, 1, 1] 51, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t35 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 2, 1] 36, MacroEdge.mk [7, 1, 2, 3, 1] 48, MacroEdge.mk [7, 1, 2, 3, 3] 50, MacroEdge.mk [7, 1, 2, 7] 42, MacroEdge.mk [7, 1, 6] 30, MacroEdge.mk [7, 3, 1] 27, MacroEdge.mk [7, 3, 5] 31, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t36 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 2, 1] 48, MacroEdge.mk [8, 2, 3, 1, 1] 49, MacroEdge.mk [8, 6] 21, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t37 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 1, 1] 46, MacroEdge.mk [7, 2, 1, 1, 3] 48, MacroEdge.mk [7, 2, 1, 1, 7] 52, MacroEdge.mk [7, 2, 1, 5] 40, MacroEdge.mk [7, 2, 1, 7] 42, MacroEdge.mk [7, 2, 5] 30, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1, 1, 1] 37, MacroEdge.mk [9, 1, 1, 5] 41, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t38 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 25, MacroEdge.mk [6, 2, 3] 27, MacroEdge.mk [6, 2, 7] 31, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8] 21, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 5] 20]
private def certK6_5_8_t39 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 22, MacroEdge.mk [3, 2, 3, 1, 1] 44, MacroEdge.mk [3, 2, 3, 1, 3] 46, MacroEdge.mk [3, 2, 3, 1, 7] 50, MacroEdge.mk [3, 2, 3, 5] 38, MacroEdge.mk [3, 2, 3, 7] 40, MacroEdge.mk [3, 2, 7] 28, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 5, 2, 1] 38, MacroEdge.mk [5, 7, 1, 1, 1] 49, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19, MacroEdge.mk [11, 3, 1, 1, 1] 51]
private def certK6_5_8_t40 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t41 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 1] 34, MacroEdge.mk [5, 2, 1, 3, 1] 46, MacroEdge.mk [5, 2, 1, 3, 5] 50, MacroEdge.mk [5, 2, 1, 7] 40, MacroEdge.mk [5, 2, 5] 28, MacroEdge.mk [5, 2, 7] 30, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8, 1] 30, MacroEdge.mk [7, 1, 1] 25, MacroEdge.mk [7, 1, 5] 29, MacroEdge.mk [7, 1, 7, 1, 1] 51, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7, 1] 31, MacroEdge.mk [11] 9]
private def certK6_5_8_t42 : List MacroEdge := [MacroEdge.mk [2, 2] 11, MacroEdge.mk [2, 6] 15, MacroEdge.mk [2, 8, 1, 1] 37, MacroEdge.mk [2, 8, 1, 3] 39, MacroEdge.mk [4, 1, 1] 22, MacroEdge.mk [4, 1, 3, 1] 34, MacroEdge.mk [4, 1, 3, 3, 1] 46, MacroEdge.mk [4, 1, 3, 3, 3] 48, MacroEdge.mk [4, 1, 3, 7] 40, MacroEdge.mk [4, 1, 7] 28, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3] 20]
private def certK6_5_8_t43 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3, 1] 23, MacroEdge.mk [3, 3, 3] 25, MacroEdge.mk [3, 3, 7] 29, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t44 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3, 1, 1] 38, MacroEdge.mk [8, 3, 1, 3, 1] 50, MacroEdge.mk [12] 10]
private def certK6_5_8_t45 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 28, MacroEdge.mk [9, 2, 3] 30, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t46 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 23, MacroEdge.mk [4, 2, 3, 1] 35, MacroEdge.mk [4, 2, 3, 3] 37, MacroEdge.mk [4, 2, 7] 29, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7, 1] 30, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t47 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9]
private def certK6_5_8_t48 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3, 1] 24, MacroEdge.mk [4, 3, 3, 1] 36, MacroEdge.mk [4, 3, 3, 3, 1] 48, MacroEdge.mk [4, 3, 3, 7] 42, MacroEdge.mk [4, 3, 7] 30, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t49 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5, 2, 1] 36, MacroEdge.mk [3, 5, 2, 3, 1] 48, MacroEdge.mk [3, 5, 2, 3, 5] 52, MacroEdge.mk [3, 5, 6] 30, MacroEdge.mk [3, 7, 1] 27, MacroEdge.mk [3, 7, 5] 31, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3, 1] 29]
private def certK6_5_8_t50 : List MacroEdge := [MacroEdge.mk [2, 3, 1, 1] 32, MacroEdge.mk [2, 3, 1, 5] 36, MacroEdge.mk [2, 3, 1, 7] 38, MacroEdge.mk [2, 3, 5] 26, MacroEdge.mk [2, 3, 7, 1] 38, MacroEdge.mk [2, 3, 7, 3] 40, MacroEdge.mk [2, 7] 16, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK6_5_8_t51 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3, 1] 25, MacroEdge.mk [5, 3, 3] 27, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t52 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3] 16, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t53 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3, 1] 27, MacroEdge.mk [7, 3, 3] 29, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t54 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 28]
private def certK6_5_8_t55 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 27, MacroEdge.mk [9, 1, 3, 1, 1] 49, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t56 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 26, MacroEdge.mk [8, 1, 3] 28, MacroEdge.mk [8, 5] 20]
private def certK6_5_8_t57 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 22, MacroEdge.mk [3, 2, 5, 2, 1] 47, MacroEdge.mk [3, 2, 5, 2, 5] 51, MacroEdge.mk [3, 2, 5, 6] 41, MacroEdge.mk [3, 2, 7, 1, 1] 48, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8, 1] 28, MacroEdge.mk [3, 8, 3, 1, 1] 50, MacroEdge.mk [5, 1, 1, 1] 33, MacroEdge.mk [5, 1, 1, 3] 35, MacroEdge.mk [5, 1, 1, 7] 39, MacroEdge.mk [5, 1, 5] 27, MacroEdge.mk [5, 1, 7] 29, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7, 1] 29, MacroEdge.mk [5, 7, 3] 31, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19, MacroEdge.mk [11, 3] 21]
private def certK6_5_8_t58 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 29, MacroEdge.mk [12, 1, 1, 1] 40]
private def certK6_5_8_t59 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1, 2, 1] 46, MacroEdge.mk [7, 1, 1, 2, 5] 50, MacroEdge.mk [7, 1, 1, 6] 40, MacroEdge.mk [7, 1, 1, 8, 1] 52, MacroEdge.mk [7, 1, 3, 1, 1] 47, MacroEdge.mk [7, 1, 3, 1, 5] 51, MacroEdge.mk [7, 1, 3, 5] 41, MacroEdge.mk [7, 1, 7] 31, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t60 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 1] 32, MacroEdge.mk [4, 1, 1, 5] 36, MacroEdge.mk [4, 1, 1, 7, 1] 48, MacroEdge.mk [4, 1, 1, 7, 3] 50, MacroEdge.mk [4, 1, 5] 26, MacroEdge.mk [4, 1, 7, 1] 38, MacroEdge.mk [4, 1, 7, 3, 1] 50, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3, 1] 30]
private def certK6_5_8_t61 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3] 13, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t62 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3] 18, MacroEdge.mk [12] 10]
private def certK6_5_8_t63 : List MacroEdge := [MacroEdge.mk [3, 2, 2, 1, 1] 43, MacroEdge.mk [3, 2, 2, 1, 3] 45, MacroEdge.mk [3, 2, 2, 1, 7] 49, MacroEdge.mk [3, 2, 2, 5] 37, MacroEdge.mk [3, 2, 2, 7] 39, MacroEdge.mk [3, 2, 6] 27, MacroEdge.mk [3, 2, 8, 1] 39, MacroEdge.mk [3, 2, 8, 3] 41, MacroEdge.mk [3, 4, 1, 1] 34, MacroEdge.mk [3, 4, 1, 5] 38, MacroEdge.mk [3, 4, 5] 28, MacroEdge.mk [3, 4, 7, 1] 40, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1, 1] 38, MacroEdge.mk [9, 2, 1, 3, 1] 50, MacroEdge.mk [11, 1, 1] 29]
private def certK6_5_8_t64 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 24, MacroEdge.mk [6, 1, 3] 26, MacroEdge.mk [6, 1, 7] 30, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t65 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9]
private def certK6_5_8_t66 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3, 1, 1] 34, MacroEdge.mk [4, 3, 1, 3] 36, MacroEdge.mk [4, 3, 5] 28, MacroEdge.mk [4, 3, 7] 30, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t67 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7, 1] 27, MacroEdge.mk [3, 7, 3] 29, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3] 19]
private def certK6_5_8_t68 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 2, 1, 1] 46, MacroEdge.mk [6, 2, 2, 1, 3] 48, MacroEdge.mk [6, 2, 2, 1, 7] 52, MacroEdge.mk [6, 2, 2, 5] 40, MacroEdge.mk [6, 2, 2, 7] 42, MacroEdge.mk [6, 2, 6] 30, MacroEdge.mk [6, 4, 1, 1] 37, MacroEdge.mk [6, 4, 1, 5] 41, MacroEdge.mk [6, 8] 21, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1, 1] 41]
private def certK6_5_8_t69 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3] 15, MacroEdge.mk [5, 7, 2, 1, 1] 50, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t70 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 2, 1] 35, MacroEdge.mk [6, 1, 2, 3, 1] 47, MacroEdge.mk [6, 1, 2, 3, 3] 49, MacroEdge.mk [6, 1, 2, 7] 41, MacroEdge.mk [6, 1, 6] 29, MacroEdge.mk [6, 1, 8] 31, MacroEdge.mk [6, 3, 1] 26, MacroEdge.mk [6, 3, 5] 30, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t71 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3] 17, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t72 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 27, MacroEdge.mk [10, 1, 1, 1] 38, MacroEdge.mk [10, 1, 1, 3, 1] 50]
private def certK6_5_8_t73 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 2, 1] 47, MacroEdge.mk [7, 2, 1, 2, 5] 51, MacroEdge.mk [7, 2, 1, 6] 41, MacroEdge.mk [7, 2, 3, 1, 1] 48, MacroEdge.mk [7, 2, 3, 1, 5] 52, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t74 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 1, 1] 45, MacroEdge.mk [6, 2, 1, 1, 3] 47, MacroEdge.mk [6, 2, 1, 1, 7] 51, MacroEdge.mk [6, 2, 1, 5] 39, MacroEdge.mk [6, 2, 1, 7] 41, MacroEdge.mk [6, 2, 5] 29, MacroEdge.mk [6, 2, 7, 1] 41, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8] 21, MacroEdge.mk [8, 1, 1, 1] 36, MacroEdge.mk [8, 1, 1, 5] 40, MacroEdge.mk [8, 1, 5] 30, MacroEdge.mk [8, 5] 20]
private def certK6_5_8_t75 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1, 2, 1] 44, MacroEdge.mk [5, 1, 1, 2, 3] 46, MacroEdge.mk [5, 1, 1, 2, 7] 50, MacroEdge.mk [5, 1, 1, 6] 38, MacroEdge.mk [5, 1, 1, 8] 40, MacroEdge.mk [5, 1, 3, 1] 35, MacroEdge.mk [5, 1, 3, 5] 39, MacroEdge.mk [5, 1, 7] 29, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19, MacroEdge.mk [11, 3] 21]
private def certK6_5_8_t76 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t77 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 24, MacroEdge.mk [5, 2, 3] 26, MacroEdge.mk [5, 2, 7] 30, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7, 1, 1] 41, MacroEdge.mk [11] 9]
private def certK6_5_8_t78 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 5, 2, 1] 37, MacroEdge.mk [4, 7, 1, 1, 1] 48, MacroEdge.mk [4, 7, 1, 1, 3] 50, MacroEdge.mk [4, 7, 1, 5] 42, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3, 1, 1, 1] 50]
private def certK6_5_8_t79 : List MacroEdge := [MacroEdge.mk [3, 1, 2, 1] 32, MacroEdge.mk [3, 1, 2, 3, 1] 44, MacroEdge.mk [3, 1, 2, 3, 3] 46, MacroEdge.mk [3, 1, 2, 7] 38, MacroEdge.mk [3, 1, 6] 26, MacroEdge.mk [3, 1, 8] 28, MacroEdge.mk [3, 3, 1] 23, MacroEdge.mk [3, 3, 5] 27, MacroEdge.mk [3, 3, 7, 1] 39, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t80 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3, 1] 28, MacroEdge.mk [8, 3, 3, 1] 40, MacroEdge.mk [12] 10]
private def certK6_5_8_t81 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t82 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 1] 33, MacroEdge.mk [4, 2, 1, 3, 1] 45, MacroEdge.mk [4, 2, 1, 3, 5] 49, MacroEdge.mk [4, 2, 1, 7] 39, MacroEdge.mk [4, 2, 5] 27, MacroEdge.mk [4, 2, 7] 29, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8, 1] 29, MacroEdge.mk [4, 8, 3] 31, MacroEdge.mk [6, 1, 1] 24, MacroEdge.mk [6, 1, 5] 28, MacroEdge.mk [6, 1, 7, 1, 1] 50, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7, 1] 30, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t83 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1, 1] 40]
private def certK6_5_8_t84 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3] 14, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t85 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3] 19]
private def certK6_5_8_t86 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK6_5_8_t87 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 2, 1, 1] 44, MacroEdge.mk [5, 1, 2, 1, 5] 48, MacroEdge.mk [5, 1, 2, 1, 7] 50, MacroEdge.mk [5, 1, 2, 5] 38, MacroEdge.mk [5, 1, 2, 7, 1] 50, MacroEdge.mk [5, 1, 6] 28, MacroEdge.mk [5, 1, 8] 30, MacroEdge.mk [5, 3, 1, 1, 1] 45, MacroEdge.mk [5, 3, 1, 1, 5] 49, MacroEdge.mk [5, 3, 1, 1, 7] 51, MacroEdge.mk [5, 3, 1, 5] 39, MacroEdge.mk [5, 3, 1, 7, 1] 51, MacroEdge.mk [5, 3, 5] 29, MacroEdge.mk [5, 3, 7] 31, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t88 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3] 16, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10, 2, 2, 1] 40, MacroEdge.mk [10, 4, 1] 31, MacroEdge.mk [12] 10]
private def certK6_5_8_t89 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3, 1, 1] 37, MacroEdge.mk [7, 3, 1, 3, 1] 49, MacroEdge.mk [7, 3, 1, 3, 3] 51, MacroEdge.mk [7, 3, 5] 31, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t90 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 27, MacroEdge.mk [8, 2, 3] 29, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t91 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 1] 36, MacroEdge.mk [7, 2, 1, 3, 1] 48, MacroEdge.mk [7, 2, 1, 3, 3] 50, MacroEdge.mk [7, 2, 1, 7] 42, MacroEdge.mk [7, 2, 5] 30, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1, 1] 27, MacroEdge.mk [9, 1, 5] 31]
private def certK6_5_8_t92 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 25, MacroEdge.mk [6, 2, 3, 1] 37, MacroEdge.mk [6, 2, 3, 3, 1] 49, MacroEdge.mk [6, 2, 7] 31, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8] 21, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 5] 20]
private def certK6_5_8_t93 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 22, MacroEdge.mk [3, 2, 3, 1] 34, MacroEdge.mk [3, 2, 3, 3] 36, MacroEdge.mk [3, 2, 3, 7] 40, MacroEdge.mk [3, 2, 7] 28, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7, 1] 29, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t94 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 30]
private def certK6_5_8_t95 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 24, MacroEdge.mk [5, 2, 5] 28, MacroEdge.mk [5, 2, 7, 1, 1] 50, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8, 1] 30, MacroEdge.mk [7, 1, 1, 1] 35, MacroEdge.mk [7, 1, 1, 3, 1] 47, MacroEdge.mk [7, 1, 1, 3, 3] 49, MacroEdge.mk [7, 1, 1, 7] 41, MacroEdge.mk [7, 1, 5] 29, MacroEdge.mk [7, 1, 7] 31, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7, 1] 31, MacroEdge.mk [11] 9]
private def certK6_5_8_t96 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 22, MacroEdge.mk [4, 1, 3] 24, MacroEdge.mk [4, 1, 7] 28, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t97 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3, 1] 23, MacroEdge.mk [3, 3, 3, 1] 35, MacroEdge.mk [3, 3, 3, 3, 1] 47, MacroEdge.mk [3, 3, 3, 3, 3] 49, MacroEdge.mk [3, 3, 3, 7] 41, MacroEdge.mk [3, 3, 7] 29, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t98 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 2, 1] 37, MacroEdge.mk [8, 1, 2, 3, 1] 49, MacroEdge.mk [8, 1, 6] 31, MacroEdge.mk [8, 3, 1] 28, MacroEdge.mk [12] 10]
private def certK6_5_8_t99 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 28, MacroEdge.mk [9, 2, 3, 1, 1] 50, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t100 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 2, 1] 44, MacroEdge.mk [4, 2, 1, 2, 5] 48, MacroEdge.mk [4, 2, 1, 2, 7] 50, MacroEdge.mk [4, 2, 1, 6] 38, MacroEdge.mk [4, 2, 1, 8, 1] 50, MacroEdge.mk [4, 2, 3, 1, 1] 45, MacroEdge.mk [4, 2, 3, 1, 5] 49, MacroEdge.mk [4, 2, 3, 1, 7] 51, MacroEdge.mk [4, 2, 3, 5] 39, MacroEdge.mk [4, 2, 3, 7, 1] 51, MacroEdge.mk [4, 2, 7] 29, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 5, 2, 1, 1] 49, MacroEdge.mk [6, 5, 2, 1, 3] 51, MacroEdge.mk [6, 7, 1, 1] 40, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 2, 1] 41]
private def certK6_5_8_t101 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9]
private def certK6_5_8_t102 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3, 1] 24, MacroEdge.mk [4, 3, 3] 26, MacroEdge.mk [4, 3, 7] 30, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t103 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7, 1, 1] 37, MacroEdge.mk [3, 7, 1, 3] 39, MacroEdge.mk [3, 7, 5] 31, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3, 1, 1] 39]
private def certK6_5_8_t104 : List MacroEdge := [MacroEdge.mk [2, 3, 1, 1] 32, MacroEdge.mk [2, 3, 1, 3, 1] 44, MacroEdge.mk [2, 3, 1, 3, 5] 48, MacroEdge.mk [2, 3, 1, 7] 38, MacroEdge.mk [2, 3, 5] 26, MacroEdge.mk [2, 3, 7] 28, MacroEdge.mk [2, 7] 16, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK6_5_8_t105 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3, 1] 25, MacroEdge.mk [5, 3, 3, 1] 37, MacroEdge.mk [5, 3, 3, 3, 1] 49, MacroEdge.mk [5, 3, 7] 31, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t106 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3, 1] 26, MacroEdge.mk [6, 3, 3] 28, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t107 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3, 1] 27, MacroEdge.mk [7, 3, 3, 1] 39, MacroEdge.mk [7, 3, 3, 3] 41, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t108 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 28]
private def certK6_5_8_t109 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 27, MacroEdge.mk [9, 1, 3] 29, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t110 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 26, MacroEdge.mk [8, 1, 3, 1, 1] 48, MacroEdge.mk [8, 1, 3, 5] 42, MacroEdge.mk [8, 5] 20]
private def certK6_5_8_t111 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 1] 32, MacroEdge.mk [3, 2, 1, 5] 36, MacroEdge.mk [3, 2, 1, 7] 38, MacroEdge.mk [3, 2, 5] 26, MacroEdge.mk [3, 2, 7, 1] 38, MacroEdge.mk [3, 2, 7, 3] 40, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8, 1] 28, MacroEdge.mk [3, 8, 3] 30, MacroEdge.mk [5, 1, 1, 1] 33, MacroEdge.mk [5, 1, 1, 5] 37, MacroEdge.mk [5, 1, 1, 7, 1] 49, MacroEdge.mk [5, 1, 5] 27, MacroEdge.mk [5, 1, 7, 1] 39, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7, 1] 29, MacroEdge.mk [5, 7, 3, 1] 41, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t112 : List MacroEdge := [MacroEdge.mk [4, 2, 2, 1] 34, MacroEdge.mk [4, 2, 2, 5] 38, MacroEdge.mk [4, 2, 2, 7, 1] 50, MacroEdge.mk [4, 2, 6] 28, MacroEdge.mk [4, 2, 8, 1] 40, MacroEdge.mk [4, 4, 1, 1, 1] 45, MacroEdge.mk [4, 4, 1, 1, 3] 47, MacroEdge.mk [4, 4, 1, 1, 7] 51, MacroEdge.mk [4, 4, 1, 5] 39, MacroEdge.mk [4, 4, 1, 7] 41, MacroEdge.mk [4, 4, 5] 29, MacroEdge.mk [4, 4, 7, 1] 41, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1, 1] 39, MacroEdge.mk [10, 2, 1, 3] 41, MacroEdge.mk [12, 1, 1] 30]
private def certK6_5_8_t113 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 25, MacroEdge.mk [7, 1, 3] 27, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t114 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 1] 32, MacroEdge.mk [4, 1, 1, 3] 34, MacroEdge.mk [4, 1, 1, 7] 38, MacroEdge.mk [4, 1, 5] 26, MacroEdge.mk [4, 1, 7] 28, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7, 1] 28, MacroEdge.mk [4, 7, 3] 30, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t115 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3] 13, MacroEdge.mk [3, 7, 2, 1] 38, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t116 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3] 18, MacroEdge.mk [12] 10]
private def certK6_5_8_t117 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 28, MacroEdge.mk [11, 1, 1, 1] 39]
private def certK6_5_8_t118 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1, 2, 1] 45, MacroEdge.mk [6, 1, 1, 2, 5] 49, MacroEdge.mk [6, 1, 1, 2, 7] 51, MacroEdge.mk [6, 1, 1, 6] 39, MacroEdge.mk [6, 1, 1, 8, 1] 51, MacroEdge.mk [6, 1, 3, 1, 1] 46, MacroEdge.mk [6, 1, 3, 1, 5] 50, MacroEdge.mk [6, 1, 3, 5] 40, MacroEdge.mk [6, 1, 3, 7, 1] 52, MacroEdge.mk [6, 1, 7] 30, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t119 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9]
private def certK6_5_8_t120 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 2, 1] 33, MacroEdge.mk [4, 1, 2, 3, 1] 45, MacroEdge.mk [4, 1, 2, 3, 5] 49, MacroEdge.mk [4, 1, 2, 7] 39, MacroEdge.mk [4, 1, 6] 27, MacroEdge.mk [4, 1, 8] 29, MacroEdge.mk [4, 3, 1] 24, MacroEdge.mk [4, 3, 5] 28, MacroEdge.mk [4, 3, 7, 1, 1] 50, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t121 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3, 1] 29, MacroEdge.mk [9, 3, 3, 1, 1] 51]
private def certK6_5_8_t122 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK6_5_8_t123 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3] 15, MacroEdge.mk [5, 7, 2, 1] 40, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t124 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 2, 1] 35, MacroEdge.mk [6, 1, 2, 5] 39, MacroEdge.mk [6, 1, 6] 29, MacroEdge.mk [6, 1, 8, 1] 41, MacroEdge.mk [6, 3, 1, 1, 1] 46, MacroEdge.mk [6, 3, 1, 1, 3] 48, MacroEdge.mk [6, 3, 1, 1, 7] 52, MacroEdge.mk [6, 3, 1, 5] 40, MacroEdge.mk [6, 3, 1, 7] 42, MacroEdge.mk [6, 3, 5] 30, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t125 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3] 17, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t126 : List MacroEdge := [MacroEdge.mk [2, 2, 2, 1] 32, MacroEdge.mk [2, 2, 2, 5] 36, MacroEdge.mk [2, 2, 2, 7] 38, MacroEdge.mk [2, 2, 6] 26, MacroEdge.mk [2, 2, 8, 1] 38, MacroEdge.mk [2, 2, 8, 3] 40, MacroEdge.mk [2, 4, 1, 1] 33, MacroEdge.mk [2, 4, 1, 5] 37, MacroEdge.mk [2, 4, 1, 7, 1] 49, MacroEdge.mk [2, 4, 5] 27, MacroEdge.mk [2, 4, 7, 1] 39, MacroEdge.mk [2, 8] 17, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 1] 37, MacroEdge.mk [8, 2, 1, 3, 1] 49, MacroEdge.mk [8, 2, 5] 31, MacroEdge.mk [10, 1, 1] 28]
private def certK6_5_8_t127 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 26, MacroEdge.mk [7, 2, 3, 1] 38, MacroEdge.mk [7, 2, 3, 3] 40, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t128 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 25, MacroEdge.mk [6, 2, 5] 29, MacroEdge.mk [6, 2, 7, 1, 1] 51, MacroEdge.mk [6, 6] 19, MacroEdge.mk [8, 1, 1, 1] 36, MacroEdge.mk [8, 1, 1, 3] 38, MacroEdge.mk [8, 1, 5] 30, MacroEdge.mk [8, 5] 20, MacroEdge.mk [12] 10]
private def certK6_5_8_t129 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 23, MacroEdge.mk [5, 1, 3] 25, MacroEdge.mk [5, 1, 7] 29, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t130 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t131 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 24, MacroEdge.mk [5, 2, 3, 1, 1] 46, MacroEdge.mk [5, 2, 3, 1, 3] 48, MacroEdge.mk [5, 2, 3, 5] 40, MacroEdge.mk [5, 2, 3, 7] 42, MacroEdge.mk [5, 2, 7] 30, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 5, 2, 1] 40, MacroEdge.mk [7, 7, 1, 1, 1] 51, MacroEdge.mk [11] 9]
private def certK6_5_8_t132 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7, 1, 1] 38, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3, 1] 30]
private def certK6_5_8_t133 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3, 1, 1] 33, MacroEdge.mk [3, 3, 1, 3] 35, MacroEdge.mk [3, 3, 5] 27, MacroEdge.mk [3, 3, 7] 29, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t134 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3] 18, MacroEdge.mk [12] 10]
private def certK6_5_8_t135 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 29]
private def certK6_5_8_t136 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 1, 1] 43, MacroEdge.mk [4, 2, 1, 1, 5] 47, MacroEdge.mk [4, 2, 1, 1, 7] 49, MacroEdge.mk [4, 2, 1, 5] 37, MacroEdge.mk [4, 2, 1, 7, 1] 49, MacroEdge.mk [4, 2, 1, 7, 3] 51, MacroEdge.mk [4, 2, 5] 27, MacroEdge.mk [4, 2, 7] 29, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6, 1, 1, 1, 1] 44, MacroEdge.mk [6, 1, 1, 1, 5] 48, MacroEdge.mk [6, 1, 1, 1, 7] 50, MacroEdge.mk [6, 1, 1, 5] 38, MacroEdge.mk [6, 1, 1, 7, 1] 50, MacroEdge.mk [6, 1, 5] 28, MacroEdge.mk [6, 1, 7] 30, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t137 : List MacroEdge := [MacroEdge.mk [5, 2, 2, 1, 1] 45, MacroEdge.mk [5, 2, 2, 1, 3] 47, MacroEdge.mk [5, 2, 2, 1, 7] 51, MacroEdge.mk [5, 2, 2, 5] 39, MacroEdge.mk [5, 2, 2, 7] 41, MacroEdge.mk [5, 2, 6] 29, MacroEdge.mk [5, 2, 8, 1] 41, MacroEdge.mk [5, 4, 1, 1] 36, MacroEdge.mk [5, 4, 1, 5] 40, MacroEdge.mk [5, 4, 5] 30, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1, 1] 40, MacroEdge.mk [11, 2, 1, 3, 1] 52]
private def certK6_5_8_t138 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3] 14, MacroEdge.mk [4, 7, 2, 1, 1] 49, MacroEdge.mk [8, 2, 2, 1, 1] 48, MacroEdge.mk [8, 2, 2, 1, 3] 50, MacroEdge.mk [8, 2, 2, 5] 42, MacroEdge.mk [8, 4, 1, 1] 39, MacroEdge.mk [10] 8]
private def certK6_5_8_t139 : List MacroEdge := [MacroEdge.mk [3, 1, 3, 1, 1] 43, MacroEdge.mk [3, 1, 3, 1, 3] 45, MacroEdge.mk [3, 1, 3, 1, 7] 49, MacroEdge.mk [3, 1, 3, 5] 37, MacroEdge.mk [3, 1, 3, 7] 39, MacroEdge.mk [3, 1, 7] 27, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3] 19]
private def certK6_5_8_t140 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK6_5_8_t141 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 2, 1] 34, MacroEdge.mk [5, 1, 2, 3, 1] 46, MacroEdge.mk [5, 1, 2, 3, 3] 48, MacroEdge.mk [5, 1, 2, 7] 40, MacroEdge.mk [5, 1, 6] 28, MacroEdge.mk [5, 1, 8] 30, MacroEdge.mk [5, 3, 1] 25, MacroEdge.mk [5, 3, 5] 29, MacroEdge.mk [5, 3, 7, 1] 41, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t142 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3] 16, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t143 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 2, 1, 1] 46, MacroEdge.mk [7, 1, 2, 1, 5] 50, MacroEdge.mk [7, 1, 2, 1, 7] 52, MacroEdge.mk [7, 1, 2, 5] 40, MacroEdge.mk [7, 1, 2, 7, 1] 52, MacroEdge.mk [7, 1, 6] 30, MacroEdge.mk [7, 3, 1, 1, 1] 47, MacroEdge.mk [7, 3, 1, 1, 5] 51, MacroEdge.mk [7, 3, 1, 5] 41, MacroEdge.mk [7, 3, 5] 31, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t144 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 27, MacroEdge.mk [8, 2, 3] 29, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t145 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 26, MacroEdge.mk [7, 2, 5] 30, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1, 1, 1] 37, MacroEdge.mk [9, 1, 1, 3, 1] 49, MacroEdge.mk [9, 1, 1, 3, 3] 51, MacroEdge.mk [9, 1, 5] 31]
private def certK6_5_8_t146 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 2, 1] 46, MacroEdge.mk [6, 2, 1, 2, 5] 50, MacroEdge.mk [6, 2, 1, 6] 40, MacroEdge.mk [6, 2, 1, 8, 1] 52, MacroEdge.mk [6, 2, 3, 1, 1] 47, MacroEdge.mk [6, 2, 3, 1, 5] 51, MacroEdge.mk [6, 2, 3, 5] 41, MacroEdge.mk [6, 2, 7] 31, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8] 21, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 5, 2, 1, 1] 51]
private def certK6_5_8_t147 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 22, MacroEdge.mk [3, 2, 3] 24, MacroEdge.mk [3, 2, 7] 28, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7, 1, 1] 39, MacroEdge.mk [5, 7, 1, 3] 41, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t148 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 30]
private def certK6_5_8_t149 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 1, 1] 44, MacroEdge.mk [5, 2, 1, 1, 3] 46, MacroEdge.mk [5, 2, 1, 1, 7] 50, MacroEdge.mk [5, 2, 1, 5] 38, MacroEdge.mk [5, 2, 1, 7] 40, MacroEdge.mk [5, 2, 5] 28, MacroEdge.mk [5, 2, 7, 1] 40, MacroEdge.mk [5, 2, 7, 3] 42, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7, 1, 1, 1] 35, MacroEdge.mk [7, 1, 1, 5] 39, MacroEdge.mk [7, 1, 5] 29, MacroEdge.mk [7, 1, 7, 1] 41, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t150 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 2, 1] 43, MacroEdge.mk [4, 1, 1, 2, 3] 45, MacroEdge.mk [4, 1, 1, 2, 7] 49, MacroEdge.mk [4, 1, 1, 6] 37, MacroEdge.mk [4, 1, 1, 8] 39, MacroEdge.mk [4, 1, 3, 1] 34, MacroEdge.mk [4, 1, 3, 5] 38, MacroEdge.mk [4, 1, 7] 28, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3] 20]
private def certK6_5_8_t151 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3, 1, 2, 1] 44, MacroEdge.mk [3, 3, 1, 2, 3] 46, MacroEdge.mk [3, 3, 1, 2, 7] 50, MacroEdge.mk [3, 3, 1, 6] 38, MacroEdge.mk [3, 3, 1, 8] 40, MacroEdge.mk [3, 3, 3, 1] 35, MacroEdge.mk [3, 3, 3, 5] 39, MacroEdge.mk [3, 3, 7] 29, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t152 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 2, 1] 37, MacroEdge.mk [8, 1, 2, 5] 41, MacroEdge.mk [8, 3, 1, 1, 1] 48, MacroEdge.mk [8, 3, 1, 1, 3] 50, MacroEdge.mk [8, 3, 1, 5] 42, MacroEdge.mk [12] 10]
private def certK6_5_8_t153 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 28, MacroEdge.mk [9, 2, 3, 1] 40, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t154 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 23, MacroEdge.mk [4, 2, 3] 25, MacroEdge.mk [4, 2, 7] 29, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7, 1, 1] 40, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t155 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9]
private def certK6_5_8_t156 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3, 1, 2, 1] 45, MacroEdge.mk [4, 3, 1, 2, 5] 49, MacroEdge.mk [4, 3, 1, 6] 39, MacroEdge.mk [4, 3, 1, 8, 1] 51, MacroEdge.mk [4, 3, 3, 1, 1] 46, MacroEdge.mk [4, 3, 3, 1, 5] 50, MacroEdge.mk [4, 3, 3, 5] 40, MacroEdge.mk [4, 3, 3, 7, 1] 52, MacroEdge.mk [4, 3, 7] 30, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t157 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5, 2, 1] 36, MacroEdge.mk [3, 5, 2, 5] 40, MacroEdge.mk [3, 5, 6] 30, MacroEdge.mk [3, 7, 1, 1, 1] 47, MacroEdge.mk [3, 7, 1, 1, 3] 49, MacroEdge.mk [3, 7, 1, 5] 41, MacroEdge.mk [3, 7, 5] 31, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 2, 1, 1] 48, MacroEdge.mk [9, 1, 2, 1, 5] 52, MacroEdge.mk [9, 3, 1, 1, 1] 49]
private def certK6_5_8_t158 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK6_5_8_t159 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3, 1, 2, 1] 46, MacroEdge.mk [5, 3, 1, 2, 3] 48, MacroEdge.mk [5, 3, 1, 2, 7] 52, MacroEdge.mk [5, 3, 1, 6] 40, MacroEdge.mk [5, 3, 1, 8] 42, MacroEdge.mk [5, 3, 3, 1] 37, MacroEdge.mk [5, 3, 3, 5] 41, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t160 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3, 1, 2, 1] 47, MacroEdge.mk [6, 3, 1, 2, 5] 51, MacroEdge.mk [6, 3, 1, 6] 41, MacroEdge.mk [6, 3, 3, 1, 1] 48, MacroEdge.mk [6, 3, 3, 1, 5] 52, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t161 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3, 1] 27, MacroEdge.mk [7, 3, 3, 1] 39, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t162 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t163 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 27, MacroEdge.mk [9, 1, 3, 1] 39, MacroEdge.mk [9, 1, 3, 3] 41, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t164 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 5] 20]
private def certK6_5_8_t165 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 1] 32, MacroEdge.mk [3, 2, 1, 3, 1] 44, MacroEdge.mk [3, 2, 1, 3, 5] 48, MacroEdge.mk [3, 2, 1, 3, 7] 50, MacroEdge.mk [3, 2, 1, 7] 38, MacroEdge.mk [3, 2, 5] 26, MacroEdge.mk [3, 2, 7] 28, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8, 1] 28, MacroEdge.mk [3, 8, 3] 30, MacroEdge.mk [5, 1, 1] 23, MacroEdge.mk [5, 1, 5, 2, 1] 48, MacroEdge.mk [5, 1, 5, 2, 5] 52, MacroEdge.mk [5, 1, 7, 1, 1] 49, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7, 1] 29, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19, MacroEdge.mk [11, 3, 1] 31]
private def certK6_5_8_t166 : List MacroEdge := [MacroEdge.mk [4, 2, 2, 1] 34, MacroEdge.mk [4, 2, 2, 3, 1] 46, MacroEdge.mk [4, 2, 2, 3, 5] 50, MacroEdge.mk [4, 2, 2, 7] 40, MacroEdge.mk [4, 2, 6] 28, MacroEdge.mk [4, 2, 8] 30, MacroEdge.mk [4, 4, 1] 25, MacroEdge.mk [4, 4, 5] 29, MacroEdge.mk [4, 4, 7, 1, 1] 51, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1, 1] 39, MacroEdge.mk [12, 1, 1, 1, 1] 50, MacroEdge.mk [12, 1, 1, 1, 3] 52]
private def certK6_5_8_t167 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 25, MacroEdge.mk [7, 1, 3, 1] 37, MacroEdge.mk [7, 1, 3, 3] 39, MacroEdge.mk [7, 1, 7] 31, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t168 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 22, MacroEdge.mk [4, 1, 5] 26, MacroEdge.mk [4, 1, 7, 1, 1] 48, MacroEdge.mk [4, 1, 7, 5] 42, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7, 1] 28, MacroEdge.mk [4, 7, 3, 1, 1] 50, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3, 1] 30]
private def certK6_5_8_t169 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3] 13, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t170 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3] 18, MacroEdge.mk [12] 10]
private def certK6_5_8_t171 : List MacroEdge := [MacroEdge.mk [3, 2, 2, 1] 33, MacroEdge.mk [3, 2, 2, 3] 35, MacroEdge.mk [3, 2, 2, 7] 39, MacroEdge.mk [3, 2, 6] 27, MacroEdge.mk [3, 2, 8] 29, MacroEdge.mk [3, 4, 1] 24, MacroEdge.mk [3, 4, 5] 28, MacroEdge.mk [3, 4, 7, 1, 1] 50, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1, 1, 1] 48, MacroEdge.mk [11, 1, 1, 1, 1] 49]
private def certK6_5_8_t172 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 24, MacroEdge.mk [6, 1, 3, 1] 36, MacroEdge.mk [6, 1, 3, 3, 1] 48, MacroEdge.mk [6, 1, 3, 3, 5] 52, MacroEdge.mk [6, 1, 7] 30, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t173 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 30]
private def certK6_5_8_t174 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 2, 1, 1] 43, MacroEdge.mk [4, 1, 2, 1, 5] 47, MacroEdge.mk [4, 1, 2, 1, 7] 49, MacroEdge.mk [4, 1, 2, 5] 37, MacroEdge.mk [4, 1, 2, 7, 1] 49, MacroEdge.mk [4, 1, 6] 27, MacroEdge.mk [4, 1, 8] 29, MacroEdge.mk [4, 3, 1, 1, 1] 44, MacroEdge.mk [4, 3, 1, 1, 5] 48, MacroEdge.mk [4, 3, 1, 1, 7] 50, MacroEdge.mk [4, 3, 1, 5] 38, MacroEdge.mk [4, 3, 1, 7, 1] 50, MacroEdge.mk [4, 3, 5] 28, MacroEdge.mk [4, 3, 7] 30, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t175 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7, 1, 2, 1] 48, MacroEdge.mk [3, 7, 1, 2, 5] 52, MacroEdge.mk [3, 7, 3, 1, 1] 49, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3, 1] 29, MacroEdge.mk [9, 3, 3] 31]
private def certK6_5_8_t176 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 31]
private def certK6_5_8_t177 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3] 15, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9, 2, 2, 1] 39, MacroEdge.mk [9, 2, 2, 3] 41, MacroEdge.mk [9, 4, 1] 30, MacroEdge.mk [11] 9]
private def certK6_5_8_t178 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3, 1, 1] 36, MacroEdge.mk [6, 3, 1, 3, 1] 48, MacroEdge.mk [6, 3, 1, 3, 3] 50, MacroEdge.mk [6, 3, 1, 7] 42, MacroEdge.mk [6, 3, 5] 30, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t179 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3] 17, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t180 : List MacroEdge := [MacroEdge.mk [2, 2, 2, 1] 32, MacroEdge.mk [2, 2, 2, 3, 1] 44, MacroEdge.mk [2, 2, 2, 3, 5] 48, MacroEdge.mk [2, 2, 2, 3, 7] 50, MacroEdge.mk [2, 2, 2, 7] 38, MacroEdge.mk [2, 2, 6] 26, MacroEdge.mk [2, 2, 8] 28, MacroEdge.mk [2, 4, 1] 23, MacroEdge.mk [2, 4, 5, 2, 1] 48, MacroEdge.mk [2, 4, 7, 1, 1] 49, MacroEdge.mk [2, 8] 17, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 1] 37, MacroEdge.mk [8, 2, 1, 5] 41, MacroEdge.mk [8, 6] 21, MacroEdge.mk [10, 1, 1, 1, 1] 48, MacroEdge.mk [10, 1, 1, 1, 3] 50, MacroEdge.mk [10, 1, 1, 5] 42]
private def certK6_5_8_t181 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 26, MacroEdge.mk [7, 2, 3] 28, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t182 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 1] 35, MacroEdge.mk [6, 2, 1, 3, 1] 47, MacroEdge.mk [6, 2, 1, 3, 3] 49, MacroEdge.mk [6, 2, 1, 7] 41, MacroEdge.mk [6, 2, 5] 29, MacroEdge.mk [6, 2, 7] 31, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8, 1] 31, MacroEdge.mk [8, 1, 1] 26, MacroEdge.mk [8, 1, 5] 30, MacroEdge.mk [12] 10]
private def certK6_5_8_t183 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 23, MacroEdge.mk [5, 1, 3, 1] 35, MacroEdge.mk [5, 1, 3, 3] 37, MacroEdge.mk [5, 1, 7] 29, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19, MacroEdge.mk [11, 3] 21]
private def certK6_5_8_t184 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 29, MacroEdge.mk [10, 2, 3] 31, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t185 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 24, MacroEdge.mk [5, 2, 3, 1] 36, MacroEdge.mk [5, 2, 3, 3, 1] 48, MacroEdge.mk [5, 2, 3, 3, 3] 50, MacroEdge.mk [5, 2, 3, 7] 42, MacroEdge.mk [5, 2, 7] 30, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7, 1] 31, MacroEdge.mk [11] 9]
private def certK6_5_8_t186 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 5, 2, 1] 37, MacroEdge.mk [4, 5, 2, 3, 1] 49, MacroEdge.mk [4, 5, 6] 31, MacroEdge.mk [4, 7, 1] 28, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3, 1] 30]
private def certK6_5_8_t187 : List MacroEdge := [MacroEdge.mk [3, 1, 2, 1] 32, MacroEdge.mk [3, 1, 2, 5] 36, MacroEdge.mk [3, 1, 2, 7] 38, MacroEdge.mk [3, 1, 6] 26, MacroEdge.mk [3, 1, 8, 1] 38, MacroEdge.mk [3, 1, 8, 3] 40, MacroEdge.mk [3, 3, 1, 1] 33, MacroEdge.mk [3, 3, 1, 5] 37, MacroEdge.mk [3, 3, 1, 7, 1] 49, MacroEdge.mk [3, 3, 5] 27, MacroEdge.mk [3, 3, 7, 1] 39, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t188 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3, 1] 28, MacroEdge.mk [8, 3, 3] 30, MacroEdge.mk [12] 10]
private def certK6_5_8_t189 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 29]
private def certK6_5_8_t190 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 23, MacroEdge.mk [4, 2, 5] 27, MacroEdge.mk [4, 2, 7, 1, 1] 49, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8, 1] 29, MacroEdge.mk [4, 8, 3, 1, 1] 51, MacroEdge.mk [6, 1, 1, 1] 34, MacroEdge.mk [6, 1, 1, 3, 1] 46, MacroEdge.mk [6, 1, 1, 3, 3] 48, MacroEdge.mk [6, 1, 1, 3, 7] 52, MacroEdge.mk [6, 1, 1, 7] 40, MacroEdge.mk [6, 1, 5] 28, MacroEdge.mk [6, 1, 7] 30, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7, 1] 30, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t191 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 30]
private def certK6_5_8_t192 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3] 14, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t193 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3] 19]
private def certK6_5_8_t194 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK6_5_8_t195 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3, 1, 1] 35, MacroEdge.mk [5, 3, 1, 3, 1] 47, MacroEdge.mk [5, 3, 1, 3, 5] 51, MacroEdge.mk [5, 3, 5] 29, MacroEdge.mk [5, 3, 7] 31, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t196 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3] 16, MacroEdge.mk [6, 7, 2, 1] 41, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t197 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 2, 1] 36, MacroEdge.mk [7, 1, 2, 3, 1] 48, MacroEdge.mk [7, 1, 2, 3, 5] 52, MacroEdge.mk [7, 1, 2, 7] 42, MacroEdge.mk [7, 1, 6] 30, MacroEdge.mk [7, 3, 1] 27, MacroEdge.mk [7, 3, 5] 31, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t198 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 27, MacroEdge.mk [8, 2, 3, 1, 1] 49, MacroEdge.mk [8, 6] 21, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t199 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 1, 1] 46, MacroEdge.mk [7, 2, 1, 1, 5] 50, MacroEdge.mk [7, 2, 1, 5] 40, MacroEdge.mk [7, 2, 1, 7, 1] 52, MacroEdge.mk [7, 2, 5] 30, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1, 1, 1, 1] 47, MacroEdge.mk [9, 1, 1, 1, 5] 51, MacroEdge.mk [9, 1, 1, 5] 41, MacroEdge.mk [9, 1, 5] 31, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t200 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 25, MacroEdge.mk [6, 2, 3] 27, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8] 21, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 5] 20, MacroEdge.mk [12] 10]
private def certK6_5_8_t201 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 2, 1] 43, MacroEdge.mk [3, 2, 1, 2, 5] 47, MacroEdge.mk [3, 2, 1, 2, 7] 49, MacroEdge.mk [3, 2, 1, 6] 37, MacroEdge.mk [3, 2, 1, 8, 1] 49, MacroEdge.mk [3, 2, 3, 1, 1] 44, MacroEdge.mk [3, 2, 3, 1, 5] 48, MacroEdge.mk [3, 2, 3, 1, 7] 50, MacroEdge.mk [3, 2, 3, 5] 38, MacroEdge.mk [3, 2, 3, 7, 1] 50, MacroEdge.mk [3, 2, 7] 28, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 5, 2, 1, 1] 48, MacroEdge.mk [5, 5, 2, 1, 3] 50, MacroEdge.mk [5, 5, 2, 5] 42, MacroEdge.mk [5, 7, 1, 1] 39, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 2, 1] 40, MacroEdge.mk [11, 3, 1, 1, 1] 51]
private def certK6_5_8_t202 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t203 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 1] 34, MacroEdge.mk [5, 2, 1, 3] 36, MacroEdge.mk [5, 2, 1, 7] 40, MacroEdge.mk [5, 2, 5] 28, MacroEdge.mk [5, 2, 7] 30, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8, 1] 30, MacroEdge.mk [7, 1, 1] 25, MacroEdge.mk [7, 1, 5] 29, MacroEdge.mk [7, 1, 7, 1, 1] 51, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7, 1] 31, MacroEdge.mk [11] 9]
private def certK6_5_8_t204 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 22, MacroEdge.mk [4, 1, 3, 1] 34, MacroEdge.mk [4, 1, 3, 3, 1] 46, MacroEdge.mk [4, 1, 3, 3, 5] 50, MacroEdge.mk [4, 1, 7] 28, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3] 20]
private def certK6_5_8_t205 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3, 1] 23, MacroEdge.mk [3, 3, 3] 25, MacroEdge.mk [3, 3, 7] 29, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t206 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3, 1, 1] 38, MacroEdge.mk [8, 3, 1, 3, 1] 50, MacroEdge.mk [12] 10]
private def certK6_5_8_t207 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 28, MacroEdge.mk [9, 2, 3] 30, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t208 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 23, MacroEdge.mk [4, 2, 3, 1] 35, MacroEdge.mk [4, 2, 3, 3, 1] 47, MacroEdge.mk [4, 2, 3, 3, 5] 51, MacroEdge.mk [4, 2, 3, 7] 41, MacroEdge.mk [4, 2, 7] 29, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 5, 2, 1] 39, MacroEdge.mk [6, 5, 2, 3] 41, MacroEdge.mk [6, 7, 1] 30, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 2, 1] 41]
private def certK6_5_8_t209 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9]
private def certK6_5_8_t210 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3, 1] 24, MacroEdge.mk [4, 3, 3, 1] 36, MacroEdge.mk [4, 3, 3, 3, 1] 48, MacroEdge.mk [4, 3, 7] 30, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t211 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5, 2, 1] 36, MacroEdge.mk [3, 5, 2, 3] 38, MacroEdge.mk [3, 5, 6] 30, MacroEdge.mk [3, 7, 1] 27, MacroEdge.mk [3, 7, 5] 31, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 2, 1] 38, MacroEdge.mk [9, 1, 2, 3] 40, MacroEdge.mk [9, 3, 1] 29]
private def certK6_5_8_t212 : List MacroEdge := [MacroEdge.mk [2, 3, 1, 1] 32, MacroEdge.mk [2, 3, 1, 5] 36, MacroEdge.mk [2, 3, 1, 7, 1] 48, MacroEdge.mk [2, 3, 1, 7, 3] 50, MacroEdge.mk [2, 3, 5] 26, MacroEdge.mk [2, 3, 7, 1] 38, MacroEdge.mk [2, 3, 7, 3, 1] 50, MacroEdge.mk [2, 7] 16, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK6_5_8_t213 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3, 1] 25, MacroEdge.mk [5, 3, 3] 27, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t214 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3, 1] 26, MacroEdge.mk [6, 3, 3, 1] 38, MacroEdge.mk [6, 3, 3, 3] 40, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t215 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3, 1] 27, MacroEdge.mk [7, 3, 3] 29, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t216 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 28, MacroEdge.mk [10, 1, 3] 30]
private def certK6_5_8_t217 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 27, MacroEdge.mk [9, 1, 3, 1] 39, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t218 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 26, MacroEdge.mk [8, 1, 3] 28, MacroEdge.mk [8, 5] 20]
private def certK6_5_8_t219 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 22, MacroEdge.mk [3, 2, 5] 26, MacroEdge.mk [3, 2, 7, 1] 38, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8, 1] 28, MacroEdge.mk [3, 8, 3, 1] 40, MacroEdge.mk [5, 1, 1, 1] 33, MacroEdge.mk [5, 1, 1, 3, 1] 45, MacroEdge.mk [5, 1, 1, 3, 5] 49, MacroEdge.mk [5, 1, 1, 7] 39, MacroEdge.mk [5, 1, 5] 27, MacroEdge.mk [5, 1, 7] 29, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7, 1] 29, MacroEdge.mk [5, 7, 3] 31, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19, MacroEdge.mk [11, 3] 21]
private def certK6_5_8_t220 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 29, MacroEdge.mk [12, 1, 1, 1] 40]
private def certK6_5_8_t221 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 25, MacroEdge.mk [7, 1, 3, 1, 1] 47, MacroEdge.mk [7, 1, 3, 1, 3] 49, MacroEdge.mk [7, 1, 3, 5] 41, MacroEdge.mk [7, 1, 7] 31, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t222 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 1] 32, MacroEdge.mk [4, 1, 1, 5] 36, MacroEdge.mk [4, 1, 1, 7, 1] 48, MacroEdge.mk [4, 1, 5] 26, MacroEdge.mk [4, 1, 7, 1] 38, MacroEdge.mk [4, 1, 7, 3, 1] 50, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7, 1] 28, MacroEdge.mk [4, 7, 3, 1] 40, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t223 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3] 13, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7, 2, 2, 1] 37, MacroEdge.mk [7, 2, 2, 3] 39, MacroEdge.mk [7, 4, 1] 28, MacroEdge.mk [9] 7]
private def certK6_5_8_t224 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3] 18, MacroEdge.mk [12] 10]
private def certK6_5_8_t225 : List MacroEdge := [MacroEdge.mk [3, 2, 2, 1] 33, MacroEdge.mk [3, 2, 2, 5] 37, MacroEdge.mk [3, 2, 2, 7, 1] 49, MacroEdge.mk [3, 2, 6] 27, MacroEdge.mk [3, 2, 8, 1] 39, MacroEdge.mk [3, 4, 1, 1, 1] 44, MacroEdge.mk [3, 4, 1, 1, 3] 46, MacroEdge.mk [3, 4, 1, 1, 7] 50, MacroEdge.mk [3, 4, 1, 5] 38, MacroEdge.mk [3, 4, 1, 7] 40, MacroEdge.mk [3, 4, 5] 28, MacroEdge.mk [3, 4, 7, 1] 40, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1, 1] 38, MacroEdge.mk [9, 2, 1, 3] 40, MacroEdge.mk [11, 1, 1] 29]
private def certK6_5_8_t226 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 24, MacroEdge.mk [6, 1, 3] 26, MacroEdge.mk [6, 1, 7] 30, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t227 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9]
private def certK6_5_8_t228 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3, 1, 1] 34, MacroEdge.mk [4, 3, 1, 3, 1] 46, MacroEdge.mk [4, 3, 1, 3, 3] 48, MacroEdge.mk [4, 3, 1, 7] 40, MacroEdge.mk [4, 3, 5] 28, MacroEdge.mk [4, 3, 7] 30, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t229 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7, 1] 27, MacroEdge.mk [3, 7, 3] 29, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3, 1] 29, MacroEdge.mk [9, 3, 3] 31]
private def certK6_5_8_t230 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 2, 1, 1] 46, MacroEdge.mk [6, 2, 2, 1, 5] 50, MacroEdge.mk [6, 2, 2, 5] 40, MacroEdge.mk [6, 2, 2, 7, 1] 52, MacroEdge.mk [6, 2, 6] 30, MacroEdge.mk [6, 4, 1, 1, 1] 47, MacroEdge.mk [6, 4, 1, 1, 5] 51, MacroEdge.mk [6, 4, 1, 5] 41, MacroEdge.mk [6, 4, 5] 31, MacroEdge.mk [6, 8] 21, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 31]
private def certK6_5_8_t231 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3] 15, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t232 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 2, 1] 35, MacroEdge.mk [6, 1, 2, 3] 37, MacroEdge.mk [6, 1, 6] 29, MacroEdge.mk [6, 1, 8] 31, MacroEdge.mk [6, 3, 1] 26, MacroEdge.mk [6, 3, 5] 30, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t233 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3] 17, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t234 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 27, MacroEdge.mk [8, 2, 5] 31, MacroEdge.mk [10, 1, 1, 1] 38]
private def certK6_5_8_t235 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 26, MacroEdge.mk [7, 2, 3, 1] 38, MacroEdge.mk [7, 2, 3, 5] 42, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1] 17]
private def certK6_5_8_t236 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 1] 35, MacroEdge.mk [6, 2, 1, 5] 39, MacroEdge.mk [6, 2, 5] 29, MacroEdge.mk [6, 2, 7, 1] 41, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8] 21, MacroEdge.mk [8, 1, 1, 1, 1] 46, MacroEdge.mk [8, 1, 1, 1, 3] 48, MacroEdge.mk [8, 1, 1, 5] 40, MacroEdge.mk [8, 1, 1, 7] 42, MacroEdge.mk [8, 1, 5] 30, MacroEdge.mk [8, 5] 20, MacroEdge.mk [12] 10]
private def certK6_5_8_t237 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1, 2, 1] 44, MacroEdge.mk [5, 1, 1, 2, 5] 48, MacroEdge.mk [5, 1, 1, 2, 7] 50, MacroEdge.mk [5, 1, 1, 6] 38, MacroEdge.mk [5, 1, 1, 8, 1] 50, MacroEdge.mk [5, 1, 3, 1, 1] 45, MacroEdge.mk [5, 1, 3, 1, 5] 49, MacroEdge.mk [5, 1, 3, 5] 39, MacroEdge.mk [5, 1, 3, 7, 1] 51, MacroEdge.mk [5, 1, 7] 29, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19, MacroEdge.mk [11, 3] 21]
private def certK6_5_8_t238 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t239 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 24, MacroEdge.mk [5, 2, 3] 26, MacroEdge.mk [5, 2, 7] 30, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7, 1] 31, MacroEdge.mk [11] 9]
private def certK6_5_8_t240 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 5, 2, 1, 1] 47, MacroEdge.mk [4, 5, 2, 1, 5] 51, MacroEdge.mk [4, 5, 2, 5] 41, MacroEdge.mk [4, 5, 6] 31, MacroEdge.mk [4, 7, 1, 1, 1] 48, MacroEdge.mk [4, 7, 1, 1, 5] 52, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 2, 1, 1] 49, MacroEdge.mk [10, 3, 1, 1] 40]
private def certK6_5_8_t241 : List MacroEdge := [MacroEdge.mk [3, 1, 2, 1] 32, MacroEdge.mk [3, 1, 2, 3, 1] 44, MacroEdge.mk [3, 1, 2, 3, 5] 48, MacroEdge.mk [3, 1, 2, 3, 7] 50, MacroEdge.mk [3, 1, 2, 7] 38, MacroEdge.mk [3, 1, 6] 26, MacroEdge.mk [3, 1, 8] 28, MacroEdge.mk [3, 3, 1] 23, MacroEdge.mk [3, 3, 5, 2, 1] 48, MacroEdge.mk [3, 3, 7, 1, 1] 49, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t242 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3, 1] 28, MacroEdge.mk [8, 3, 3, 1, 1] 50, MacroEdge.mk [12] 10]
private def certK6_5_8_t243 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 29]
private def certK6_5_8_t244 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 1] 33, MacroEdge.mk [4, 2, 1, 3, 1] 45, MacroEdge.mk [4, 2, 1, 3, 3] 47, MacroEdge.mk [4, 2, 1, 7] 39, MacroEdge.mk [4, 2, 5] 27, MacroEdge.mk [4, 2, 7] 29, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8, 1] 29, MacroEdge.mk [4, 8, 3] 31, MacroEdge.mk [6, 1, 1] 24, MacroEdge.mk [6, 1, 5] 28, MacroEdge.mk [6, 1, 7, 1] 40, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7, 1] 30, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t245 : List MacroEdge := [MacroEdge.mk [5, 2, 2, 1] 35, MacroEdge.mk [5, 2, 2, 3, 1] 47, MacroEdge.mk [5, 2, 2, 3, 3] 49, MacroEdge.mk [5, 2, 2, 7] 41, MacroEdge.mk [5, 2, 6] 29, MacroEdge.mk [5, 2, 8] 31, MacroEdge.mk [5, 4, 1] 26, MacroEdge.mk [5, 4, 5] 30, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1, 1, 1] 50]
private def certK6_5_8_t246 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3] 14, MacroEdge.mk [4, 7, 2, 1] 39, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t247 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3] 19]
private def certK6_5_8_t248 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 31]
private def certK6_5_8_t249 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 2, 1] 34, MacroEdge.mk [5, 1, 2, 5] 38, MacroEdge.mk [5, 1, 2, 7, 1] 50, MacroEdge.mk [5, 1, 6] 28, MacroEdge.mk [5, 1, 8, 1] 40, MacroEdge.mk [5, 3, 1, 1, 1] 45, MacroEdge.mk [5, 3, 1, 1, 3] 47, MacroEdge.mk [5, 3, 1, 1, 7] 51, MacroEdge.mk [5, 3, 1, 5] 39, MacroEdge.mk [5, 3, 1, 7] 41, MacroEdge.mk [5, 3, 5] 29, MacroEdge.mk [5, 3, 7, 1] 41, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t250 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3] 16, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t251 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3, 1, 1] 37, MacroEdge.mk [7, 3, 1, 3] 39, MacroEdge.mk [7, 3, 5] 31, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t252 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 27, MacroEdge.mk [8, 2, 3] 29, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t253 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 1] 36, MacroEdge.mk [7, 2, 1, 3, 1] 48, MacroEdge.mk [7, 2, 1, 3, 5] 52, MacroEdge.mk [7, 2, 5] 30, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1, 1] 27, MacroEdge.mk [9, 1, 5] 31, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t254 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 25, MacroEdge.mk [6, 2, 3, 1] 37, MacroEdge.mk [6, 2, 3, 3] 39, MacroEdge.mk [6, 2, 7] 31, MacroEdge.mk [6, 6] 19, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 5] 20]
private def certK6_5_8_t255 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 22, MacroEdge.mk [3, 2, 3, 1] 34, MacroEdge.mk [3, 2, 3, 3, 1] 46, MacroEdge.mk [3, 2, 3, 3, 3] 48, MacroEdge.mk [3, 2, 3, 7] 40, MacroEdge.mk [3, 2, 7] 28, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7, 1] 29, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19, MacroEdge.mk [11, 3, 1] 31]
private def certK6_5_8_t256 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 30]
private def certK6_5_8_t257 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 24, MacroEdge.mk [5, 2, 5] 28, MacroEdge.mk [5, 2, 7, 1, 1] 50, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8, 1] 30, MacroEdge.mk [7, 1, 1, 1] 35, MacroEdge.mk [7, 1, 1, 3] 37, MacroEdge.mk [7, 1, 1, 7] 41, MacroEdge.mk [7, 1, 5] 29, MacroEdge.mk [7, 1, 7] 31, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7, 1] 31, MacroEdge.mk [11] 9]
private def certK6_5_8_t258 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 22, MacroEdge.mk [4, 1, 3] 24, MacroEdge.mk [4, 1, 7] 28, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t259 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3, 1] 23, MacroEdge.mk [3, 3, 3, 1] 35, MacroEdge.mk [3, 3, 3, 3] 37, MacroEdge.mk [3, 3, 7] 29, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t260 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 2, 1] 37, MacroEdge.mk [8, 1, 2, 3, 1] 49, MacroEdge.mk [8, 1, 6] 31, MacroEdge.mk [8, 3, 1] 28, MacroEdge.mk [12] 10]
private def certK6_5_8_t261 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t262 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 23, MacroEdge.mk [4, 2, 3, 1, 1] 45, MacroEdge.mk [4, 2, 3, 1, 3] 47, MacroEdge.mk [4, 2, 3, 1, 7] 51, MacroEdge.mk [4, 2, 3, 5] 39, MacroEdge.mk [4, 2, 3, 7] 41, MacroEdge.mk [4, 2, 7] 29, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 5, 2, 1] 39, MacroEdge.mk [6, 7, 1, 1, 1] 50, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t263 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9]
private def certK6_5_8_t264 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3, 1] 24, MacroEdge.mk [4, 3, 3] 26, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t265 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7, 1, 1] 37, MacroEdge.mk [3, 7, 1, 3, 1] 49, MacroEdge.mk [3, 7, 5] 31, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3, 1] 29]
private def certK6_5_8_t266 : List MacroEdge := [MacroEdge.mk [2, 3, 1, 1] 32, MacroEdge.mk [2, 3, 1, 3] 34, MacroEdge.mk [2, 3, 1, 7] 38, MacroEdge.mk [2, 3, 5] 26, MacroEdge.mk [2, 3, 7] 28, MacroEdge.mk [2, 7] 16, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK6_5_8_t267 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3, 1] 25, MacroEdge.mk [5, 3, 3, 1] 37, MacroEdge.mk [5, 3, 3, 3, 1] 49, MacroEdge.mk [5, 3, 7] 31, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t268 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3, 1] 26, MacroEdge.mk [6, 3, 3] 28, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t269 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3] 17, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t270 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 28]
private def certK6_5_8_t271 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 27, MacroEdge.mk [9, 1, 3] 29, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t272 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1, 2, 1] 47, MacroEdge.mk [8, 1, 1, 2, 5] 51, MacroEdge.mk [8, 1, 1, 6] 41, MacroEdge.mk [8, 1, 3, 1, 1] 48, MacroEdge.mk [8, 5] 20, MacroEdge.mk [12] 10]
private def certK6_5_8_t273 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 1] 32, MacroEdge.mk [3, 2, 1, 5] 36, MacroEdge.mk [3, 2, 1, 7, 1] 48, MacroEdge.mk [3, 2, 1, 7, 3] 50, MacroEdge.mk [3, 2, 5] 26, MacroEdge.mk [3, 2, 7, 1] 38, MacroEdge.mk [3, 2, 7, 3, 1] 50, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5, 1, 1, 1, 1] 43, MacroEdge.mk [5, 1, 1, 1, 5] 47, MacroEdge.mk [5, 1, 1, 1, 7] 49, MacroEdge.mk [5, 1, 1, 5] 37, MacroEdge.mk [5, 1, 1, 7, 1] 49, MacroEdge.mk [5, 1, 5] 27, MacroEdge.mk [5, 1, 7] 29, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19, MacroEdge.mk [11, 3, 1] 31]
private def certK6_5_8_t274 : List MacroEdge := [MacroEdge.mk [4, 2, 2, 1, 1] 44, MacroEdge.mk [4, 2, 2, 1, 3] 46, MacroEdge.mk [4, 2, 2, 1, 7] 50, MacroEdge.mk [4, 2, 2, 5] 38, MacroEdge.mk [4, 2, 2, 7] 40, MacroEdge.mk [4, 2, 6] 28, MacroEdge.mk [4, 2, 8, 1] 40, MacroEdge.mk [4, 2, 8, 3] 42, MacroEdge.mk [4, 4, 1, 1] 35, MacroEdge.mk [4, 4, 1, 5] 39, MacroEdge.mk [4, 4, 5] 29, MacroEdge.mk [4, 4, 7, 1] 41, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1, 1] 39, MacroEdge.mk [10, 2, 1, 3, 1] 51, MacroEdge.mk [12, 1, 1] 30]
private def certK6_5_8_t275 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 25, MacroEdge.mk [7, 1, 3] 27, MacroEdge.mk [7, 1, 7] 31, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t276 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 1] 32, MacroEdge.mk [4, 1, 1, 3, 1] 44, MacroEdge.mk [4, 1, 1, 3, 3] 46, MacroEdge.mk [4, 1, 1, 7] 38, MacroEdge.mk [4, 1, 5] 26, MacroEdge.mk [4, 1, 7] 28, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7, 1] 28, MacroEdge.mk [4, 7, 3] 30, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3] 20]
private def certK6_5_8_t277 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3] 13, MacroEdge.mk [3, 7, 2, 1, 1] 48, MacroEdge.mk [3, 7, 2, 1, 3] 50, MacroEdge.mk [3, 7, 2, 5] 42, MacroEdge.mk [7, 2, 2, 1, 1] 47, MacroEdge.mk [7, 2, 2, 1, 3] 49, MacroEdge.mk [7, 2, 2, 5] 41, MacroEdge.mk [7, 4, 1, 1] 38, MacroEdge.mk [9] 7]
private def certK6_5_8_t278 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3] 18, MacroEdge.mk [12] 10]
private def certK6_5_8_t279 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 28, MacroEdge.mk [11, 1, 1] 29]
private def certK6_5_8_t280 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1, 2, 1] 45, MacroEdge.mk [6, 1, 1, 2, 3] 47, MacroEdge.mk [6, 1, 1, 2, 7] 51, MacroEdge.mk [6, 1, 1, 6] 39, MacroEdge.mk [6, 1, 1, 8] 41, MacroEdge.mk [6, 1, 3, 1] 36, MacroEdge.mk [6, 1, 3, 5] 40, MacroEdge.mk [6, 1, 7] 30, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t281 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9]
private def certK6_5_8_t282 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 2, 1] 33, MacroEdge.mk [4, 1, 2, 3, 1] 45, MacroEdge.mk [4, 1, 2, 3, 3] 47, MacroEdge.mk [4, 1, 2, 7] 39, MacroEdge.mk [4, 1, 6] 27, MacroEdge.mk [4, 1, 8] 29, MacroEdge.mk [4, 3, 1] 24, MacroEdge.mk [4, 3, 5] 28, MacroEdge.mk [4, 3, 7, 1] 40, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t283 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7, 1] 27, MacroEdge.mk [3, 7, 3] 29, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3, 1] 29, MacroEdge.mk [9, 3, 3, 1] 41]
private def certK6_5_8_t284 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1, 1] 41]
private def certK6_5_8_t285 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3] 15, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t286 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 2, 1, 1] 45, MacroEdge.mk [6, 1, 2, 1, 5] 49, MacroEdge.mk [6, 1, 2, 1, 7] 51, MacroEdge.mk [6, 1, 2, 5] 39, MacroEdge.mk [6, 1, 2, 7, 1] 51, MacroEdge.mk [6, 1, 6] 29, MacroEdge.mk [6, 1, 8] 31, MacroEdge.mk [6, 3, 1, 1, 1] 46, MacroEdge.mk [6, 3, 1, 1, 5] 50, MacroEdge.mk [6, 3, 1, 5] 40, MacroEdge.mk [6, 3, 1, 7, 1] 52, MacroEdge.mk [6, 3, 5] 30, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t287 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3] 17, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t288 : List MacroEdge := [MacroEdge.mk [2, 2, 2, 1] 32, MacroEdge.mk [2, 2, 2, 5] 36, MacroEdge.mk [2, 2, 2, 7, 1] 48, MacroEdge.mk [2, 2, 2, 7, 3] 50, MacroEdge.mk [2, 2, 6] 26, MacroEdge.mk [2, 2, 8, 1] 38, MacroEdge.mk [2, 2, 8, 3, 1] 50, MacroEdge.mk [2, 4, 1, 1, 1] 43, MacroEdge.mk [2, 4, 1, 1, 5] 47, MacroEdge.mk [2, 4, 1, 1, 7] 49, MacroEdge.mk [2, 4, 1, 5] 37, MacroEdge.mk [2, 4, 1, 7, 1] 49, MacroEdge.mk [2, 4, 5] 27, MacroEdge.mk [2, 4, 7] 29, MacroEdge.mk [2, 8] 17, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 1] 37, MacroEdge.mk [8, 2, 1, 3, 1] 49, MacroEdge.mk [8, 2, 1, 3, 3] 51, MacroEdge.mk [8, 2, 5] 31, MacroEdge.mk [10, 1, 1] 28]
private def certK6_5_8_t289 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 26, MacroEdge.mk [7, 2, 3, 1] 38, MacroEdge.mk [7, 2, 3, 3, 1] 50, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t290 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 25, MacroEdge.mk [6, 2, 5] 29, MacroEdge.mk [6, 2, 7, 1, 1] 51, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8, 1] 31, MacroEdge.mk [8, 1, 1, 1] 36, MacroEdge.mk [8, 1, 1, 3, 1] 48, MacroEdge.mk [8, 1, 1, 3, 3] 50, MacroEdge.mk [8, 1, 1, 7] 42, MacroEdge.mk [8, 1, 5] 30, MacroEdge.mk [8, 5] 20]
private def certK6_5_8_t291 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 23, MacroEdge.mk [5, 1, 3] 25, MacroEdge.mk [5, 1, 7] 29, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t292 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 29, MacroEdge.mk [10, 2, 3, 1, 1] 51, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t293 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 2, 1] 45, MacroEdge.mk [5, 2, 1, 2, 5] 49, MacroEdge.mk [5, 2, 1, 2, 7] 51, MacroEdge.mk [5, 2, 1, 6] 39, MacroEdge.mk [5, 2, 1, 8, 1] 51, MacroEdge.mk [5, 2, 3, 1, 1] 46, MacroEdge.mk [5, 2, 3, 1, 5] 50, MacroEdge.mk [5, 2, 3, 5] 40, MacroEdge.mk [5, 2, 3, 7, 1] 52, MacroEdge.mk [5, 2, 7] 30, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 5, 2, 1, 1] 50, MacroEdge.mk [7, 5, 2, 1, 3] 52, MacroEdge.mk [7, 7, 1, 1] 41, MacroEdge.mk [11] 9]
private def certK6_5_8_t294 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7, 1, 1] 38, MacroEdge.mk [4, 7, 1, 3] 40, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t295 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3, 1, 1] 33, MacroEdge.mk [3, 3, 1, 3, 1] 45, MacroEdge.mk [3, 3, 1, 3, 5] 49, MacroEdge.mk [3, 3, 1, 7] 39, MacroEdge.mk [3, 3, 5] 27, MacroEdge.mk [3, 3, 7] 29, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t296 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3, 1] 28, MacroEdge.mk [8, 3, 3, 1] 40, MacroEdge.mk [8, 3, 3, 3] 42, MacroEdge.mk [12] 10]
private def certK6_5_8_t297 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 29]
private def certK6_5_8_t298 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 1, 1] 43, MacroEdge.mk [4, 2, 1, 1, 3] 45, MacroEdge.mk [4, 2, 1, 1, 7] 49, MacroEdge.mk [4, 2, 1, 5] 37, MacroEdge.mk [4, 2, 1, 7] 39, MacroEdge.mk [4, 2, 5] 27, MacroEdge.mk [4, 2, 7, 1] 39, MacroEdge.mk [4, 2, 7, 3] 41, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8, 1] 29, MacroEdge.mk [4, 8, 3] 31, MacroEdge.mk [6, 1, 1, 1] 34, MacroEdge.mk [6, 1, 1, 5] 38, MacroEdge.mk [6, 1, 1, 7, 1] 50, MacroEdge.mk [6, 1, 5] 28, MacroEdge.mk [6, 1, 7, 1] 40, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t299 : List MacroEdge := [MacroEdge.mk [5, 2, 2, 1] 35, MacroEdge.mk [5, 2, 2, 5] 39, MacroEdge.mk [5, 2, 2, 7, 1] 51, MacroEdge.mk [5, 2, 6] 29, MacroEdge.mk [5, 2, 8, 1] 41, MacroEdge.mk [5, 4, 1, 1, 1] 46, MacroEdge.mk [5, 4, 1, 1, 3] 48, MacroEdge.mk [5, 4, 1, 1, 7] 52, MacroEdge.mk [5, 4, 1, 5] 40, MacroEdge.mk [5, 4, 1, 7] 42, MacroEdge.mk [5, 4, 5] 30, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1, 1] 40, MacroEdge.mk [11, 2, 1, 3] 42]
private def certK6_5_8_t300 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3] 14, MacroEdge.mk [4, 7, 2, 1] 39, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t301 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3] 19]
private def certK6_5_8_t302 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK6_5_8_t303 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 2, 1] 34, MacroEdge.mk [5, 1, 2, 3, 1] 46, MacroEdge.mk [5, 1, 2, 3, 5] 50, MacroEdge.mk [5, 1, 2, 7] 40, MacroEdge.mk [5, 1, 6] 28, MacroEdge.mk [5, 1, 8] 30, MacroEdge.mk [5, 3, 1] 25, MacroEdge.mk [5, 3, 5] 29, MacroEdge.mk [5, 3, 7, 1, 1] 51, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t304 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3] 16, MacroEdge.mk [6, 7, 2, 1] 41, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t305 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 2, 1] 36, MacroEdge.mk [7, 1, 2, 5] 40, MacroEdge.mk [7, 1, 6] 30, MacroEdge.mk [7, 3, 1, 1, 1] 47, MacroEdge.mk [7, 3, 1, 1, 3] 49, MacroEdge.mk [7, 3, 1, 5] 41, MacroEdge.mk [7, 3, 5] 31, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t306 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 27, MacroEdge.mk [8, 2, 3, 1] 39, MacroEdge.mk [8, 2, 3, 3] 41, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t307 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 26, MacroEdge.mk [7, 2, 5] 30, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1, 1, 1] 37, MacroEdge.mk [9, 1, 1, 3] 39, MacroEdge.mk [9, 1, 5] 31]
private def certK6_5_8_t308 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 25, MacroEdge.mk [6, 2, 3, 1, 1] 47, MacroEdge.mk [6, 2, 3, 1, 3] 49, MacroEdge.mk [6, 2, 3, 5] 41, MacroEdge.mk [6, 2, 7] 31, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8] 21, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 5, 2, 1] 41]
private def certK6_5_8_t309 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 22, MacroEdge.mk [3, 2, 3] 24, MacroEdge.mk [3, 2, 7] 28, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7, 1, 1] 39, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19, MacroEdge.mk [11, 3, 1] 31]
private def certK6_5_8_t310 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 30]
private def certK6_5_8_t311 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 1, 1] 44, MacroEdge.mk [5, 2, 1, 1, 5] 48, MacroEdge.mk [5, 2, 1, 1, 7] 50, MacroEdge.mk [5, 2, 1, 5] 38, MacroEdge.mk [5, 2, 1, 7, 1] 50, MacroEdge.mk [5, 2, 5] 28, MacroEdge.mk [5, 2, 7] 30, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7, 1, 1, 1, 1] 45, MacroEdge.mk [7, 1, 1, 1, 5] 49, MacroEdge.mk [7, 1, 1, 1, 7] 51, MacroEdge.mk [7, 1, 1, 5] 39, MacroEdge.mk [7, 1, 1, 7, 1] 51, MacroEdge.mk [7, 1, 5] 29, MacroEdge.mk [7, 1, 7] 31, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t312 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 22, MacroEdge.mk [4, 1, 3, 1, 1] 44, MacroEdge.mk [4, 1, 3, 1, 3] 46, MacroEdge.mk [4, 1, 3, 1, 7] 50, MacroEdge.mk [4, 1, 3, 5] 38, MacroEdge.mk [4, 1, 3, 7] 40, MacroEdge.mk [4, 1, 7] 28, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t313 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3, 1, 2, 1] 44, MacroEdge.mk [3, 3, 1, 2, 5] 48, MacroEdge.mk [3, 3, 1, 2, 7] 50, MacroEdge.mk [3, 3, 1, 6] 38, MacroEdge.mk [3, 3, 1, 8, 1] 50, MacroEdge.mk [3, 3, 3, 1, 1] 45, MacroEdge.mk [3, 3, 3, 1, 5] 49, MacroEdge.mk [3, 3, 3, 5] 39, MacroEdge.mk [3, 3, 3, 7, 1] 51, MacroEdge.mk [3, 3, 7] 29, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t314 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 2, 1, 1] 47, MacroEdge.mk [8, 1, 2, 1, 5] 51, MacroEdge.mk [8, 1, 2, 5] 41, MacroEdge.mk [8, 1, 6] 31, MacroEdge.mk [8, 3, 1, 1, 1] 48, MacroEdge.mk [8, 3, 1, 1, 5] 52, MacroEdge.mk [12] 10]
private def certK6_5_8_t315 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 28, MacroEdge.mk [9, 2, 3] 30, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t316 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 23, MacroEdge.mk [4, 2, 3] 25, MacroEdge.mk [4, 2, 7] 29, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7, 1, 1] 40, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t317 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9]
private def certK6_5_8_t318 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3, 1, 2, 1] 45, MacroEdge.mk [4, 3, 1, 2, 3] 47, MacroEdge.mk [4, 3, 1, 2, 7] 51, MacroEdge.mk [4, 3, 1, 6] 39, MacroEdge.mk [4, 3, 1, 8] 41, MacroEdge.mk [4, 3, 3, 1] 36, MacroEdge.mk [4, 3, 3, 5] 40, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t319 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5, 2, 1, 1] 46, MacroEdge.mk [3, 5, 2, 1, 3] 48, MacroEdge.mk [3, 5, 2, 1, 7] 52, MacroEdge.mk [3, 5, 2, 5] 40, MacroEdge.mk [3, 5, 2, 7] 42, MacroEdge.mk [3, 5, 6] 30, MacroEdge.mk [3, 7, 1, 1] 37, MacroEdge.mk [3, 7, 1, 5] 41, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 2, 1] 38, MacroEdge.mk [9, 3, 1, 1, 1] 49, MacroEdge.mk [9, 3, 1, 1, 3] 51]
private def certK6_5_8_t320 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK6_5_8_t321 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3, 1, 2, 1] 46, MacroEdge.mk [5, 3, 1, 2, 5] 50, MacroEdge.mk [5, 3, 1, 6] 40, MacroEdge.mk [5, 3, 1, 8, 1] 52, MacroEdge.mk [5, 3, 3, 1, 1] 47, MacroEdge.mk [5, 3, 3, 1, 5] 51, MacroEdge.mk [5, 3, 3, 5] 41, MacroEdge.mk [5, 3, 7] 31, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t322 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3, 1] 26, MacroEdge.mk [6, 3, 3, 1] 38, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t323 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3, 1, 2, 1] 48, MacroEdge.mk [7, 3, 1, 2, 5] 52, MacroEdge.mk [7, 3, 1, 6] 42, MacroEdge.mk [7, 3, 3, 1, 1] 49, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t324 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 28, MacroEdge.mk [10, 1, 3, 1] 40]
private def certK6_5_8_t325 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t326 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 26, MacroEdge.mk [8, 1, 3, 1] 38, MacroEdge.mk [8, 1, 3, 3] 40, MacroEdge.mk [8, 5] 20]
private def certK6_5_8_t327 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 1] 32, MacroEdge.mk [3, 2, 1, 3] 34, MacroEdge.mk [3, 2, 1, 7] 38, MacroEdge.mk [3, 2, 5] 26, MacroEdge.mk [3, 2, 7] 28, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8, 1] 28, MacroEdge.mk [3, 8, 3] 30, MacroEdge.mk [5, 1, 1] 23, MacroEdge.mk [5, 1, 5] 27, MacroEdge.mk [5, 1, 7, 1, 1] 49, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7, 1] 29, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19, MacroEdge.mk [11, 3, 1] 31]
private def certK6_5_8_t328 : List MacroEdge := [MacroEdge.mk [4, 2, 2, 1] 34, MacroEdge.mk [4, 2, 2, 3] 36, MacroEdge.mk [4, 2, 2, 7] 40, MacroEdge.mk [4, 2, 6] 28, MacroEdge.mk [4, 2, 8] 30, MacroEdge.mk [4, 4, 1] 25, MacroEdge.mk [4, 4, 5] 29, MacroEdge.mk [4, 4, 7, 1, 1] 51, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1, 1, 1] 49]
private def certK6_5_8_t329 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 25, MacroEdge.mk [7, 1, 3, 1] 37, MacroEdge.mk [7, 1, 3, 3, 1] 49, MacroEdge.mk [7, 1, 7] 31, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t330 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 22, MacroEdge.mk [4, 1, 5, 2, 1] 47, MacroEdge.mk [4, 1, 5, 2, 5] 51, MacroEdge.mk [4, 1, 5, 6] 41, MacroEdge.mk [4, 1, 7, 1, 1] 48, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7, 1] 28, MacroEdge.mk [4, 7, 3, 1, 1] 50, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3, 1] 30]
private def certK6_5_8_t331 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3] 13, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t332 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3] 18, MacroEdge.mk [12] 10]
private def certK6_5_8_t333 : List MacroEdge := [MacroEdge.mk [3, 2, 2, 1] 33, MacroEdge.mk [3, 2, 2, 3, 1] 45, MacroEdge.mk [3, 2, 2, 3, 5] 49, MacroEdge.mk [3, 2, 2, 7] 39, MacroEdge.mk [3, 2, 6] 27, MacroEdge.mk [3, 2, 8] 29, MacroEdge.mk [3, 4, 1] 24, MacroEdge.mk [3, 4, 5] 28, MacroEdge.mk [3, 4, 7, 1, 1] 50, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1, 1] 38, MacroEdge.mk [11, 1, 1, 1, 1] 49, MacroEdge.mk [11, 1, 1, 1, 3] 51]
private def certK6_5_8_t334 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 24, MacroEdge.mk [6, 1, 3, 1] 36, MacroEdge.mk [6, 1, 3, 3] 38, MacroEdge.mk [6, 1, 7] 30, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t335 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 30]
private def certK6_5_8_t336 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 2, 1, 1] 43, MacroEdge.mk [4, 1, 2, 1, 3] 45, MacroEdge.mk [4, 1, 2, 1, 7] 49, MacroEdge.mk [4, 1, 2, 5] 37, MacroEdge.mk [4, 1, 2, 7] 39, MacroEdge.mk [4, 1, 6] 27, MacroEdge.mk [4, 1, 8, 1] 39, MacroEdge.mk [4, 1, 8, 3] 41, MacroEdge.mk [4, 3, 1, 1] 34, MacroEdge.mk [4, 3, 1, 5] 38, MacroEdge.mk [4, 3, 5] 28, MacroEdge.mk [4, 3, 7, 1] 40, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t337 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7, 1] 27, MacroEdge.mk [3, 7, 3, 1, 1] 49, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3, 1] 29, MacroEdge.mk [9, 3, 3] 31]
private def certK6_5_8_t338 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1] 31]
private def certK6_5_8_t339 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3] 15, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t340 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3, 1, 1] 36, MacroEdge.mk [6, 3, 1, 3, 1] 48, MacroEdge.mk [6, 3, 1, 3, 5] 52, MacroEdge.mk [6, 3, 5] 30, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t341 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3] 17, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t342 : List MacroEdge := [MacroEdge.mk [2, 2, 2, 1] 32, MacroEdge.mk [2, 2, 2, 3] 34, MacroEdge.mk [2, 2, 2, 7] 38, MacroEdge.mk [2, 2, 6] 26, MacroEdge.mk [2, 2, 8] 28, MacroEdge.mk [2, 4, 1] 23, MacroEdge.mk [2, 4, 5] 27, MacroEdge.mk [2, 4, 7, 1, 1] 49, MacroEdge.mk [2, 8] 17, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 1, 1] 47, MacroEdge.mk [8, 2, 1, 1, 5] 51, MacroEdge.mk [8, 2, 1, 5] 41, MacroEdge.mk [8, 2, 5] 31, MacroEdge.mk [8, 6] 21, MacroEdge.mk [10, 1, 1, 1, 1] 48]
private def certK6_5_8_t343 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 26, MacroEdge.mk [7, 2, 3] 28, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t344 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 1] 35, MacroEdge.mk [6, 2, 1, 3] 37, MacroEdge.mk [6, 2, 5] 29, MacroEdge.mk [6, 2, 7] 31, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8, 1] 31, MacroEdge.mk [8, 1, 1] 26, MacroEdge.mk [8, 1, 5] 30, MacroEdge.mk [8, 5] 20, MacroEdge.mk [12] 10]
private def certK6_5_8_t345 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 23, MacroEdge.mk [5, 1, 3, 1] 35, MacroEdge.mk [5, 1, 3, 3, 1] 47, MacroEdge.mk [5, 1, 3, 3, 5] 51, MacroEdge.mk [5, 1, 7] 29, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19, MacroEdge.mk [11, 3] 21]
private def certK6_5_8_t346 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 29, MacroEdge.mk [10, 2, 3] 31, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t347 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 24, MacroEdge.mk [5, 2, 3, 1] 36, MacroEdge.mk [5, 2, 3, 3, 1] 48, MacroEdge.mk [5, 2, 3, 3, 5] 52, MacroEdge.mk [5, 2, 7] 30, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 5, 2, 1] 40, MacroEdge.mk [7, 5, 2, 3] 42, MacroEdge.mk [7, 7, 1] 31, MacroEdge.mk [11] 9]
private def certK6_5_8_t348 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 5, 2, 1] 37, MacroEdge.mk [4, 5, 2, 3] 39, MacroEdge.mk [4, 7, 1] 28, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 2, 1] 39, MacroEdge.mk [10, 1, 2, 3] 41, MacroEdge.mk [10, 3, 1] 30]
private def certK6_5_8_t349 : List MacroEdge := [MacroEdge.mk [3, 1, 2, 1] 32, MacroEdge.mk [3, 1, 2, 5] 36, MacroEdge.mk [3, 1, 2, 7, 1] 48, MacroEdge.mk [3, 1, 2, 7, 3] 50, MacroEdge.mk [3, 1, 6] 26, MacroEdge.mk [3, 1, 8, 1] 38, MacroEdge.mk [3, 1, 8, 3, 1] 50, MacroEdge.mk [3, 3, 1, 1, 1] 43, MacroEdge.mk [3, 3, 1, 1, 5] 47, MacroEdge.mk [3, 3, 1, 1, 7] 49, MacroEdge.mk [3, 3, 1, 5] 37, MacroEdge.mk [3, 3, 1, 7, 1] 49, MacroEdge.mk [3, 3, 5] 27, MacroEdge.mk [3, 3, 7] 29, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t350 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3, 1] 28, MacroEdge.mk [8, 3, 3] 30, MacroEdge.mk [12] 10]
private def certK6_5_8_t351 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 29]
private def certK6_5_8_t352 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 23, MacroEdge.mk [4, 2, 5] 27, MacroEdge.mk [4, 2, 7, 1] 39, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8, 1] 29, MacroEdge.mk [4, 8, 3, 1] 41, MacroEdge.mk [6, 1, 1, 1] 34, MacroEdge.mk [6, 1, 1, 3, 1] 46, MacroEdge.mk [6, 1, 1, 3, 5] 50, MacroEdge.mk [6, 1, 1, 7] 40, MacroEdge.mk [6, 1, 5] 28, MacroEdge.mk [6, 1, 7] 30, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7, 1] 30, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t353 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 30]
private def certK6_5_8_t354 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3] 14, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8, 2, 2, 1] 38, MacroEdge.mk [8, 2, 2, 3] 40, MacroEdge.mk [8, 4, 1] 29, MacroEdge.mk [10] 8]
private def certK6_5_8_t355 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3] 19]
private def certK6_5_8_t356 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK6_5_8_t357 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3, 1, 1] 35, MacroEdge.mk [5, 3, 1, 3, 1] 47, MacroEdge.mk [5, 3, 1, 3, 3] 49, MacroEdge.mk [5, 3, 1, 7] 41, MacroEdge.mk [5, 3, 5] 29, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t358 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3] 16, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t359 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 2, 1] 36, MacroEdge.mk [7, 1, 2, 3] 38, MacroEdge.mk [7, 1, 6] 30, MacroEdge.mk [7, 3, 1] 27, MacroEdge.mk [7, 3, 5] 31, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t360 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 27, MacroEdge.mk [8, 2, 3, 1] 39, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t361 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 1] 36, MacroEdge.mk [7, 2, 1, 5] 40, MacroEdge.mk [7, 2, 5] 30, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1, 1, 1, 1] 47, MacroEdge.mk [9, 1, 1, 1, 3] 49, MacroEdge.mk [9, 1, 1, 5] 41, MacroEdge.mk [9, 1, 5] 31, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t362 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 25, MacroEdge.mk [6, 2, 3] 27, MacroEdge.mk [6, 2, 7] 31, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8] 21, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 5] 20]
private def certK6_5_8_t363 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 2, 1] 43, MacroEdge.mk [3, 2, 1, 2, 3] 45, MacroEdge.mk [3, 2, 1, 2, 7] 49, MacroEdge.mk [3, 2, 1, 6] 37, MacroEdge.mk [3, 2, 1, 8] 39, MacroEdge.mk [3, 2, 3, 1] 34, MacroEdge.mk [3, 2, 3, 5] 38, MacroEdge.mk [3, 2, 3, 7, 1] 50, MacroEdge.mk [3, 2, 7] 28, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 5, 2, 1, 1] 48, MacroEdge.mk [5, 7, 1, 1, 1] 49, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 2, 1, 1] 50, MacroEdge.mk [11, 3, 1, 1] 41]
private def certK6_5_8_t364 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t365 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 1] 34, MacroEdge.mk [5, 2, 1, 3, 1] 46, MacroEdge.mk [5, 2, 1, 3, 3] 48, MacroEdge.mk [5, 2, 1, 7] 40, MacroEdge.mk [5, 2, 5] 28, MacroEdge.mk [5, 2, 7] 30, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8, 1] 30, MacroEdge.mk [7, 1, 1] 25, MacroEdge.mk [7, 1, 5] 29, MacroEdge.mk [7, 1, 7, 1] 41, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7, 1] 31, MacroEdge.mk [11] 9]
private def certK6_5_8_t366 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 22, MacroEdge.mk [4, 1, 3, 1] 34, MacroEdge.mk [4, 1, 3, 3] 36, MacroEdge.mk [4, 1, 7] 28, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3] 20]
private def certK6_5_8_t367 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3, 1] 23, MacroEdge.mk [3, 3, 3] 25, MacroEdge.mk [3, 3, 7] 29, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t368 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3, 1, 1] 38, MacroEdge.mk [8, 3, 1, 3] 40, MacroEdge.mk [12] 10]
private def certK6_5_8_t369 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 28, MacroEdge.mk [9, 2, 3] 30, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t370 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 23, MacroEdge.mk [4, 2, 3, 1] 35, MacroEdge.mk [4, 2, 3, 3, 1] 47, MacroEdge.mk [4, 2, 3, 3, 3] 49, MacroEdge.mk [4, 2, 3, 7] 41, MacroEdge.mk [4, 2, 7] 29, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7, 1] 30, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t371 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9]
private def certK6_5_8_t372 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3, 1] 24, MacroEdge.mk [4, 3, 3, 1] 36, MacroEdge.mk [4, 3, 3, 3] 38, MacroEdge.mk [4, 3, 7] 30, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t373 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5, 2, 1] 36, MacroEdge.mk [3, 5, 2, 3, 1] 48, MacroEdge.mk [3, 5, 2, 7] 42, MacroEdge.mk [3, 5, 6] 30, MacroEdge.mk [3, 7, 1] 27, MacroEdge.mk [3, 7, 5] 31, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3, 1] 29]
private def certK6_5_8_t374 : List MacroEdge := [MacroEdge.mk [2, 3, 1, 1] 32, MacroEdge.mk [2, 3, 1, 5] 36, MacroEdge.mk [2, 3, 1, 7, 1] 48, MacroEdge.mk [2, 3, 5] 26, MacroEdge.mk [2, 3, 7, 1] 38, MacroEdge.mk [2, 3, 7, 3, 1] 50, MacroEdge.mk [2, 7] 16, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6, MacroEdge.mk [12] 10]
private def certK6_5_8_t375 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3, 1] 25, MacroEdge.mk [5, 3, 3] 27, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t376 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3, 1] 26, MacroEdge.mk [6, 3, 3, 1] 38, MacroEdge.mk [6, 3, 3, 3, 1] 50, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t377 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3, 1] 27, MacroEdge.mk [7, 3, 3] 29, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t378 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 28]
private def certK6_5_8_t379 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1, 2, 1] 48, MacroEdge.mk [9, 1, 1, 2, 5] 52, MacroEdge.mk [9, 1, 3, 1, 1] 49, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t380 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 26, MacroEdge.mk [8, 1, 3] 28, MacroEdge.mk [8, 5] 20]
private def certK6_5_8_t381 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 22, MacroEdge.mk [3, 2, 5] 26, MacroEdge.mk [3, 2, 7, 1, 1] 48, MacroEdge.mk [3, 2, 7, 5] 42, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8, 1] 28, MacroEdge.mk [3, 8, 3, 1, 1] 50, MacroEdge.mk [5, 1, 1, 1] 33, MacroEdge.mk [5, 1, 1, 3, 1] 45, MacroEdge.mk [5, 1, 1, 3, 3] 47, MacroEdge.mk [5, 1, 1, 3, 7] 51, MacroEdge.mk [5, 1, 1, 7] 39, MacroEdge.mk [5, 1, 5] 27, MacroEdge.mk [5, 1, 7] 29, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7, 1] 29, MacroEdge.mk [5, 7, 3] 31, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19, MacroEdge.mk [11, 3] 21]
private def certK6_5_8_t382 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 29, MacroEdge.mk [12, 1, 1] 30]
private def certK6_5_8_t383 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1, 2, 1] 46, MacroEdge.mk [7, 1, 1, 2, 3] 48, MacroEdge.mk [7, 1, 1, 2, 7] 52, MacroEdge.mk [7, 1, 1, 6] 40, MacroEdge.mk [7, 1, 1, 8] 42, MacroEdge.mk [7, 1, 3, 1] 37, MacroEdge.mk [7, 1, 3, 5] 41, MacroEdge.mk [7, 1, 7] 31, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t384 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 1] 32, MacroEdge.mk [4, 1, 1, 5] 36, MacroEdge.mk [4, 1, 1, 7] 38, MacroEdge.mk [4, 1, 5] 26, MacroEdge.mk [4, 1, 7, 1] 38, MacroEdge.mk [4, 1, 7, 3] 40, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7, 1] 28, MacroEdge.mk [4, 7, 3] 30, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t385 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3] 13, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t386 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3] 18, MacroEdge.mk [12] 10]
private def certK6_5_8_t387 : List MacroEdge := [MacroEdge.mk [3, 2, 2, 1, 1] 43, MacroEdge.mk [3, 2, 2, 1, 5] 47, MacroEdge.mk [3, 2, 2, 1, 7] 49, MacroEdge.mk [3, 2, 2, 5] 37, MacroEdge.mk [3, 2, 2, 7, 1] 49, MacroEdge.mk [3, 2, 2, 7, 3] 51, MacroEdge.mk [3, 2, 6] 27, MacroEdge.mk [3, 2, 8] 29, MacroEdge.mk [3, 4, 1, 1, 1] 44, MacroEdge.mk [3, 4, 1, 1, 5] 48, MacroEdge.mk [3, 4, 1, 1, 7] 50, MacroEdge.mk [3, 4, 1, 5] 38, MacroEdge.mk [3, 4, 1, 7, 1] 50, MacroEdge.mk [3, 4, 5] 28, MacroEdge.mk [3, 4, 7] 30, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1, 1] 38, MacroEdge.mk [9, 2, 1, 3, 1] 50, MacroEdge.mk [11, 1, 1] 29]
private def certK6_5_8_t388 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 24, MacroEdge.mk [6, 1, 3] 26, MacroEdge.mk [6, 1, 7] 30, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t389 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9]
private def certK6_5_8_t390 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3, 1, 1] 34, MacroEdge.mk [4, 3, 1, 3, 1] 46, MacroEdge.mk [4, 3, 1, 3, 5] 50, MacroEdge.mk [4, 3, 1, 7] 40, MacroEdge.mk [4, 3, 5] 28, MacroEdge.mk [4, 3, 7] 30, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t391 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7, 1] 27, MacroEdge.mk [3, 7, 3] 29, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3, 1] 29, MacroEdge.mk [9, 3, 3, 1] 41]
private def certK6_5_8_t392 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 2, 1] 36, MacroEdge.mk [6, 2, 2, 5] 40, MacroEdge.mk [6, 2, 6] 30, MacroEdge.mk [6, 4, 1, 1, 1] 47, MacroEdge.mk [6, 4, 1, 1, 3] 49, MacroEdge.mk [6, 4, 1, 5] 41, MacroEdge.mk [6, 4, 5] 31, MacroEdge.mk [6, 8] 21, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1, 1] 41]
private def certK6_5_8_t393 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3] 15, MacroEdge.mk [5, 7, 2, 1] 40, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t394 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 2, 1] 35, MacroEdge.mk [6, 1, 2, 3, 1] 47, MacroEdge.mk [6, 1, 2, 3, 5] 51, MacroEdge.mk [6, 1, 2, 7] 41, MacroEdge.mk [6, 1, 6] 29, MacroEdge.mk [6, 1, 8] 31, MacroEdge.mk [6, 3, 1] 26, MacroEdge.mk [6, 3, 5] 30, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t395 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3] 17, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t396 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 27, MacroEdge.mk [10, 1, 1, 1] 38, MacroEdge.mk [10, 1, 1, 3] 40]
private def certK6_5_8_t397 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 26, MacroEdge.mk [7, 2, 3, 1, 1] 48, MacroEdge.mk [7, 2, 3, 1, 3] 50, MacroEdge.mk [7, 2, 3, 5] 42, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1] 17]
private def certK6_5_8_t398 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 1, 1] 45, MacroEdge.mk [6, 2, 1, 1, 5] 49, MacroEdge.mk [6, 2, 1, 5] 39, MacroEdge.mk [6, 2, 1, 7, 1] 51, MacroEdge.mk [6, 2, 5] 29, MacroEdge.mk [6, 2, 7] 31, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8] 21, MacroEdge.mk [8, 1, 1, 1, 1] 46, MacroEdge.mk [8, 1, 1, 1, 5] 50, MacroEdge.mk [8, 1, 1, 5] 40, MacroEdge.mk [8, 1, 1, 7, 1] 52, MacroEdge.mk [8, 1, 5] 30, MacroEdge.mk [8, 5] 20, MacroEdge.mk [12] 10]
private def certK6_5_8_t399 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 23, MacroEdge.mk [5, 1, 3, 1, 1] 45, MacroEdge.mk [5, 1, 3, 1, 3] 47, MacroEdge.mk [5, 1, 3, 1, 7] 51, MacroEdge.mk [5, 1, 3, 5] 39, MacroEdge.mk [5, 1, 3, 7] 41, MacroEdge.mk [5, 1, 7] 29, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t400 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 29, MacroEdge.mk [10, 2, 3] 31, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t401 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 24, MacroEdge.mk [5, 2, 3] 26, MacroEdge.mk [5, 2, 7] 30, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7, 1, 1] 41, MacroEdge.mk [11] 9]
private def certK6_5_8_t402 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 5, 2, 1, 1] 47, MacroEdge.mk [4, 5, 2, 1, 3] 49, MacroEdge.mk [4, 5, 2, 5] 41, MacroEdge.mk [4, 7, 1, 1] 38, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 2, 1] 39, MacroEdge.mk [10, 3, 1, 1, 1] 50]
private def certK6_5_8_t403 : List MacroEdge := [MacroEdge.mk [3, 1, 2, 1] 32, MacroEdge.mk [3, 1, 2, 3] 34, MacroEdge.mk [3, 1, 2, 7] 38, MacroEdge.mk [3, 1, 6] 26, MacroEdge.mk [3, 1, 8] 28, MacroEdge.mk [3, 3, 1] 23, MacroEdge.mk [3, 3, 5] 27, MacroEdge.mk [3, 3, 7, 1, 1] 49, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t404 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3, 1] 28, MacroEdge.mk [8, 3, 3, 1, 1] 50, MacroEdge.mk [12] 10]
private def certK6_5_8_t405 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 29, MacroEdge.mk [11, 1, 3, 1] 41]
private def certK6_5_8_t406 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 1] 33, MacroEdge.mk [4, 2, 1, 3] 35, MacroEdge.mk [4, 2, 1, 7] 39, MacroEdge.mk [4, 2, 5] 27, MacroEdge.mk [4, 2, 7] 29, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8, 1] 29, MacroEdge.mk [4, 8, 3] 31, MacroEdge.mk [6, 1, 1] 24, MacroEdge.mk [6, 1, 5] 28, MacroEdge.mk [6, 1, 7, 1, 1] 50, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7, 1] 30, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t407 : List MacroEdge := [MacroEdge.mk [5, 2, 2, 1] 35, MacroEdge.mk [5, 2, 2, 3] 37, MacroEdge.mk [5, 2, 2, 7] 41, MacroEdge.mk [5, 2, 6] 29, MacroEdge.mk [5, 2, 8] 31, MacroEdge.mk [5, 4, 1] 26, MacroEdge.mk [5, 4, 5] 30, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1, 1, 1] 50]
private def certK6_5_8_t408 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3] 14, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t409 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3] 19]
private def certK6_5_8_t410 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK6_5_8_t411 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 2, 1, 1] 44, MacroEdge.mk [5, 1, 2, 1, 3] 46, MacroEdge.mk [5, 1, 2, 1, 7] 50, MacroEdge.mk [5, 1, 2, 5] 38, MacroEdge.mk [5, 1, 2, 7] 40, MacroEdge.mk [5, 1, 6] 28, MacroEdge.mk [5, 1, 8, 1] 40, MacroEdge.mk [5, 1, 8, 3] 42, MacroEdge.mk [5, 3, 1, 1] 35, MacroEdge.mk [5, 3, 1, 5] 39, MacroEdge.mk [5, 3, 5] 29, MacroEdge.mk [5, 3, 7, 1] 41, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t412 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3] 16, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t413 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3, 1, 1] 37, MacroEdge.mk [7, 3, 1, 3, 1] 49, MacroEdge.mk [7, 3, 5] 31, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t414 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1] 27, MacroEdge.mk [8, 2, 3] 29, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t415 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1, 1] 36, MacroEdge.mk [7, 2, 1, 3] 38, MacroEdge.mk [7, 2, 5] 30, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1, 1] 27, MacroEdge.mk [9, 1, 5] 31]
private def certK6_5_8_t416 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 25, MacroEdge.mk [6, 2, 3, 1] 37, MacroEdge.mk [6, 2, 3, 3, 1] 49, MacroEdge.mk [6, 2, 7] 31, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8] 21, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 5, 2, 1] 41]
private def certK6_5_8_t417 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 22, MacroEdge.mk [3, 2, 3, 1] 34, MacroEdge.mk [3, 2, 3, 3, 1] 46, MacroEdge.mk [3, 2, 3, 3, 5] 50, MacroEdge.mk [3, 2, 3, 7] 40, MacroEdge.mk [3, 2, 7] 28, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 5, 2, 1] 38, MacroEdge.mk [5, 5, 2, 3] 40, MacroEdge.mk [5, 7, 1] 29, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 2, 1] 40, MacroEdge.mk [11, 3, 1] 31]
private def certK6_5_8_t418 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 30]
private def certK6_5_8_t419 : List MacroEdge := [MacroEdge.mk [5, 2, 1] 24, MacroEdge.mk [5, 2, 5] 28, MacroEdge.mk [5, 2, 7, 1] 40, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8, 1] 30, MacroEdge.mk [7, 1, 1, 1] 35, MacroEdge.mk [7, 1, 1, 3, 1] 47, MacroEdge.mk [7, 1, 1, 3, 5] 51, MacroEdge.mk [7, 1, 1, 7] 41, MacroEdge.mk [7, 1, 5] 29, MacroEdge.mk [7, 1, 7] 31, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7, 1] 31, MacroEdge.mk [11] 9]
private def certK6_5_8_t420 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1] 22, MacroEdge.mk [4, 1, 3] 24, MacroEdge.mk [4, 1, 7] 28, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t421 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3, 1] 23, MacroEdge.mk [3, 3, 3, 1] 35, MacroEdge.mk [3, 3, 3, 3, 1] 47, MacroEdge.mk [3, 3, 3, 3, 5] 51, MacroEdge.mk [3, 3, 7] 29, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t422 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 2, 1] 37, MacroEdge.mk [8, 1, 2, 3] 39, MacroEdge.mk [8, 1, 6] 31, MacroEdge.mk [8, 3, 1] 28, MacroEdge.mk [12] 10]
private def certK6_5_8_t423 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 28, MacroEdge.mk [9, 2, 3, 1] 40, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t424 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 2, 1] 44, MacroEdge.mk [4, 2, 1, 2, 3] 46, MacroEdge.mk [4, 2, 1, 2, 7] 50, MacroEdge.mk [4, 2, 1, 6] 38, MacroEdge.mk [4, 2, 1, 8] 40, MacroEdge.mk [4, 2, 3, 1] 35, MacroEdge.mk [4, 2, 3, 5] 39, MacroEdge.mk [4, 2, 7] 29, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7, 1, 1, 1] 50, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 2, 1, 1] 51]
private def certK6_5_8_t425 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9]
private def certK6_5_8_t426 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3, 1] 24, MacroEdge.mk [4, 3, 3] 26, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t427 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7, 1, 1] 37, MacroEdge.mk [3, 7, 1, 3, 1] 49, MacroEdge.mk [3, 7, 5] 31, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3, 1, 1] 39, MacroEdge.mk [9, 3, 1, 3] 41]
private def certK6_5_8_t428 : List MacroEdge := [MacroEdge.mk [2, 3, 1, 1] 32, MacroEdge.mk [2, 3, 1, 3, 1] 44, MacroEdge.mk [2, 3, 1, 3, 3] 46, MacroEdge.mk [2, 3, 1, 3, 7] 50, MacroEdge.mk [2, 3, 1, 7] 38, MacroEdge.mk [2, 3, 5] 26, MacroEdge.mk [2, 3, 7] 28, MacroEdge.mk [2, 7] 16, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK6_5_8_t429 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3, 1] 25, MacroEdge.mk [5, 3, 3, 1] 37, MacroEdge.mk [5, 3, 3, 3] 39, MacroEdge.mk [5, 3, 7] 31, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t430 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3, 1] 26, MacroEdge.mk [6, 3, 3] 28, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t431 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3, 1] 27, MacroEdge.mk [7, 3, 3] 29, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t432 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1, 1] 28]
private def certK6_5_8_t433 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 1] 27, MacroEdge.mk [9, 1, 3] 29, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t434 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 1] 26, MacroEdge.mk [8, 1, 3, 1] 38, MacroEdge.mk [8, 5] 20]
private def certK6_5_8_t435 : List MacroEdge := [MacroEdge.mk [3, 2, 1, 1] 32, MacroEdge.mk [3, 2, 1, 5] 36, MacroEdge.mk [3, 2, 1, 7, 1] 48, MacroEdge.mk [3, 2, 5] 26, MacroEdge.mk [3, 2, 7, 1] 38, MacroEdge.mk [3, 2, 7, 3, 1] 50, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8, 1] 28, MacroEdge.mk [3, 8, 3, 1] 40, MacroEdge.mk [5, 1, 1, 1, 1] 43, MacroEdge.mk [5, 1, 1, 1, 3] 45, MacroEdge.mk [5, 1, 1, 1, 7] 49, MacroEdge.mk [5, 1, 1, 5] 37, MacroEdge.mk [5, 1, 1, 7] 39, MacroEdge.mk [5, 1, 5] 27, MacroEdge.mk [5, 1, 7, 1] 39, MacroEdge.mk [5, 1, 7, 3] 41, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7, 1] 29, MacroEdge.mk [5, 7, 3] 31, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t436 : List MacroEdge := [MacroEdge.mk [4, 2, 2, 1, 1] 44, MacroEdge.mk [4, 2, 2, 1, 5] 48, MacroEdge.mk [4, 2, 2, 1, 7] 50, MacroEdge.mk [4, 2, 2, 5] 38, MacroEdge.mk [4, 2, 2, 7, 1] 50, MacroEdge.mk [4, 2, 6] 28, MacroEdge.mk [4, 2, 8] 30, MacroEdge.mk [4, 4, 1, 1, 1] 45, MacroEdge.mk [4, 4, 1, 1, 5] 49, MacroEdge.mk [4, 4, 1, 1, 7] 51, MacroEdge.mk [4, 4, 1, 5] 39, MacroEdge.mk [4, 4, 1, 7, 1] 51, MacroEdge.mk [4, 4, 5] 29, MacroEdge.mk [4, 4, 7] 31, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 29, MacroEdge.mk [12, 1, 1] 30]
private def certK6_5_8_t437 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 1] 25, MacroEdge.mk [7, 1, 3] 27, MacroEdge.mk [7, 1, 7] 31, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t438 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 1] 32, MacroEdge.mk [4, 1, 1, 3, 1] 44, MacroEdge.mk [4, 1, 1, 3, 5] 48, MacroEdge.mk [4, 1, 1, 7] 38, MacroEdge.mk [4, 1, 5] 26, MacroEdge.mk [4, 1, 7] 28, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7, 1] 28, MacroEdge.mk [4, 7, 3] 30, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3] 20]
private def certK6_5_8_t439 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3] 13, MacroEdge.mk [3, 7, 2, 1, 1] 48, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t440 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3] 18, MacroEdge.mk [12] 10]
private def certK6_5_8_t441 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9, 2, 1] 28, MacroEdge.mk [11, 1, 1, 1] 39]
private def certK6_5_8_t442 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 1] 24, MacroEdge.mk [6, 1, 3, 1, 1] 46, MacroEdge.mk [6, 1, 3, 1, 3] 48, MacroEdge.mk [6, 1, 3, 5] 40, MacroEdge.mk [6, 1, 3, 7] 42, MacroEdge.mk [6, 1, 7] 30, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t443 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9]
private def certK6_5_8_t444 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 2, 1] 33, MacroEdge.mk [4, 1, 2, 3] 35, MacroEdge.mk [4, 1, 2, 7] 39, MacroEdge.mk [4, 1, 6] 27, MacroEdge.mk [4, 1, 8] 29, MacroEdge.mk [4, 3, 1] 24, MacroEdge.mk [4, 3, 5] 28, MacroEdge.mk [4, 3, 7, 1, 1] 50, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t445 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7, 1] 27, MacroEdge.mk [3, 7, 3, 1] 39, MacroEdge.mk [3, 7, 3, 3] 41, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3, 1] 29, MacroEdge.mk [9, 3, 3, 1, 1] 51]
private def certK6_5_8_t446 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 2, 1] 36, MacroEdge.mk [6, 2, 2, 3] 38, MacroEdge.mk [6, 2, 6] 30, MacroEdge.mk [6, 4, 1] 27, MacroEdge.mk [6, 4, 5] 31, MacroEdge.mk [8] 6, MacroEdge.mk [12, 2, 1, 1, 1] 51]
private def certK6_5_8_t447 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3] 15, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t448 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1, 2, 1, 1] 45, MacroEdge.mk [6, 1, 2, 1, 3] 47, MacroEdge.mk [6, 1, 2, 1, 7] 51, MacroEdge.mk [6, 1, 2, 5] 39, MacroEdge.mk [6, 1, 2, 7] 41, MacroEdge.mk [6, 1, 6] 29, MacroEdge.mk [6, 1, 8, 1] 41, MacroEdge.mk [6, 3, 1, 1] 36, MacroEdge.mk [6, 3, 1, 5] 40, MacroEdge.mk [6, 3, 5] 30, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t449 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3] 17, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t450 : List MacroEdge := [MacroEdge.mk [2, 2, 2, 1] 32, MacroEdge.mk [2, 2, 2, 5] 36, MacroEdge.mk [2, 2, 2, 7, 1] 48, MacroEdge.mk [2, 2, 6] 26, MacroEdge.mk [2, 2, 8, 1] 38, MacroEdge.mk [2, 2, 8, 3, 1] 50, MacroEdge.mk [2, 4, 1, 1, 1] 43, MacroEdge.mk [2, 4, 1, 1, 3] 45, MacroEdge.mk [2, 4, 1, 1, 7] 49, MacroEdge.mk [2, 4, 1, 5] 37, MacroEdge.mk [2, 4, 1, 7] 39, MacroEdge.mk [2, 4, 5] 27, MacroEdge.mk [2, 4, 7, 1] 39, MacroEdge.mk [2, 4, 7, 3] 41, MacroEdge.mk [2, 8] 17, MacroEdge.mk [4] 2, MacroEdge.mk [8, 2, 1, 1] 37, MacroEdge.mk [8, 2, 1, 3] 39, MacroEdge.mk [8, 2, 5] 31, MacroEdge.mk [10, 1, 1] 28]
private def certK6_5_8_t451 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 5] 21]
private def certK6_5_8_t452 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1] 25, MacroEdge.mk [6, 2, 5] 29, MacroEdge.mk [6, 2, 7, 1] 41, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8, 1] 31, MacroEdge.mk [8, 1, 1, 1] 36, MacroEdge.mk [8, 1, 1, 3, 1] 48, MacroEdge.mk [8, 1, 5] 30, MacroEdge.mk [8, 5] 20, MacroEdge.mk [12] 10]
private def certK6_5_8_t453 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 1] 23, MacroEdge.mk [5, 1, 3] 25, MacroEdge.mk [5, 1, 7] 29, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t454 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10, 2, 1] 29, MacroEdge.mk [10, 2, 3, 1] 41, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t455 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 2, 1] 45, MacroEdge.mk [5, 2, 1, 2, 3] 47, MacroEdge.mk [5, 2, 1, 2, 7] 51, MacroEdge.mk [5, 2, 1, 6] 39, MacroEdge.mk [5, 2, 1, 8] 41, MacroEdge.mk [5, 2, 3, 1] 36, MacroEdge.mk [5, 2, 3, 5] 40, MacroEdge.mk [5, 2, 7] 30, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7, 1, 1, 1] 51, MacroEdge.mk [11] 9]
private def certK6_5_8_t456 : List MacroEdge := [MacroEdge.mk [2, 2] 11, MacroEdge.mk [2, 6] 15, MacroEdge.mk [2, 8] 17, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7, 1, 1] 38, MacroEdge.mk [4, 7, 1, 3, 1] 50, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3, 1, 1] 40]
private def certK6_5_8_t457 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3, 1, 1] 33, MacroEdge.mk [3, 3, 1, 3, 1] 45, MacroEdge.mk [3, 3, 1, 3, 3] 47, MacroEdge.mk [3, 3, 1, 7] 39, MacroEdge.mk [3, 3, 5] 27, MacroEdge.mk [3, 3, 7] 29, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t458 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 3, 1] 28, MacroEdge.mk [8, 3, 3] 30, MacroEdge.mk [12] 10]
private def certK6_5_8_t459 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1, 1] 29]
private def certK6_5_8_t460 : List MacroEdge := [MacroEdge.mk [4, 2, 1, 1] 33, MacroEdge.mk [4, 2, 1, 5] 37, MacroEdge.mk [4, 2, 1, 7, 1] 49, MacroEdge.mk [4, 2, 5] 27, MacroEdge.mk [4, 2, 7, 1] 39, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8, 1] 29, MacroEdge.mk [4, 8, 3, 1] 41, MacroEdge.mk [6, 1, 1, 1, 1] 44, MacroEdge.mk [6, 1, 1, 1, 3] 46, MacroEdge.mk [6, 1, 1, 1, 7] 50, MacroEdge.mk [6, 1, 1, 5] 38, MacroEdge.mk [6, 1, 1, 7] 40, MacroEdge.mk [6, 1, 5] 28, MacroEdge.mk [6, 1, 7, 1] 40, MacroEdge.mk [6, 1, 7, 3] 42, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t461 : List MacroEdge := [MacroEdge.mk [5, 2, 2, 1, 1] 45, MacroEdge.mk [5, 2, 2, 1, 5] 49, MacroEdge.mk [5, 2, 2, 1, 7] 51, MacroEdge.mk [5, 2, 2, 5] 39, MacroEdge.mk [5, 2, 2, 7, 1] 51, MacroEdge.mk [5, 2, 6] 29, MacroEdge.mk [5, 2, 8] 31, MacroEdge.mk [5, 4, 1, 1, 1] 46, MacroEdge.mk [5, 4, 1, 1, 5] 50, MacroEdge.mk [5, 4, 1, 5] 40, MacroEdge.mk [5, 4, 1, 7, 1] 52, MacroEdge.mk [5, 4, 5] 30, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7] 5, MacroEdge.mk [11, 2, 1] 30]
private def certK6_5_8_t462 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3] 14, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t463 : List MacroEdge := [MacroEdge.mk [3, 1, 3, 1, 1] 43, MacroEdge.mk [3, 1, 3, 1, 5] 47, MacroEdge.mk [3, 1, 3, 1, 7] 49, MacroEdge.mk [3, 1, 3, 5] 37, MacroEdge.mk [3, 1, 3, 7, 1] 49, MacroEdge.mk [3, 1, 7] 27, MacroEdge.mk [3, 5] 15, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1] 17, MacroEdge.mk [9, 3] 19]
private def certK6_5_8_t464 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK6_5_8_t465 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1, 2, 1] 34, MacroEdge.mk [5, 1, 2, 3] 36, MacroEdge.mk [5, 1, 2, 7] 40, MacroEdge.mk [5, 1, 6] 28, MacroEdge.mk [5, 1, 8] 30, MacroEdge.mk [5, 3, 1] 25, MacroEdge.mk [5, 3, 5] 29, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t466 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3] 16, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t467 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1, 2, 1, 1] 46, MacroEdge.mk [7, 1, 2, 1, 3] 48, MacroEdge.mk [7, 1, 2, 1, 7] 52, MacroEdge.mk [7, 1, 2, 5] 40, MacroEdge.mk [7, 1, 2, 7] 42, MacroEdge.mk [7, 1, 6] 30, MacroEdge.mk [7, 3, 1, 1] 37, MacroEdge.mk [7, 3, 1, 5] 41, MacroEdge.mk [7, 3, 5] 31, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t468 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4] 2, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18]
private def certK6_5_8_t469 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [7, 2, 1] 26, MacroEdge.mk [7, 2, 5] 30, MacroEdge.mk [7, 6] 20, MacroEdge.mk [9, 1, 1, 1] 37, MacroEdge.mk [9, 1, 1, 3, 1] 49, MacroEdge.mk [9, 1, 5] 31]
private def certK6_5_8_t470 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6, 2, 1, 2, 1] 46, MacroEdge.mk [6, 2, 1, 2, 3] 48, MacroEdge.mk [6, 2, 1, 2, 7] 52, MacroEdge.mk [6, 2, 1, 6] 40, MacroEdge.mk [6, 2, 1, 8] 42, MacroEdge.mk [6, 2, 3, 1] 37, MacroEdge.mk [6, 2, 3, 5] 41, MacroEdge.mk [6, 6] 19, MacroEdge.mk [6, 8] 21, MacroEdge.mk [8, 1] 16, MacroEdge.mk [8, 5] 20]
private def certK6_5_8_t471 : List MacroEdge := [MacroEdge.mk [3, 2, 1] 22, MacroEdge.mk [3, 2, 3] 24, MacroEdge.mk [3, 2, 7] 28, MacroEdge.mk [3, 6] 16, MacroEdge.mk [3, 8] 18, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 5] 17, MacroEdge.mk [5, 7, 1] 29, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t472 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6] 4, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1, 1] 30]
private def certK6_5_8_t473 : List MacroEdge := [MacroEdge.mk [5, 2, 1, 1] 34, MacroEdge.mk [5, 2, 1, 5] 38, MacroEdge.mk [5, 2, 1, 7, 1] 50, MacroEdge.mk [5, 2, 5] 28, MacroEdge.mk [5, 2, 7, 1] 40, MacroEdge.mk [5, 6] 18, MacroEdge.mk [5, 8] 20, MacroEdge.mk [7, 1, 1, 1, 1] 45, MacroEdge.mk [7, 1, 1, 1, 3] 47, MacroEdge.mk [7, 1, 1, 1, 7] 51, MacroEdge.mk [7, 1, 1, 5] 39, MacroEdge.mk [7, 1, 1, 7] 41, MacroEdge.mk [7, 1, 5] 29, MacroEdge.mk [7, 1, 7, 1] 41, MacroEdge.mk [7, 5] 19, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_t474 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1, 1, 2, 1] 43, MacroEdge.mk [4, 1, 1, 2, 5] 47, MacroEdge.mk [4, 1, 1, 2, 7] 49, MacroEdge.mk [4, 1, 1, 6] 37, MacroEdge.mk [4, 1, 1, 8, 1] 49, MacroEdge.mk [4, 1, 3, 1, 1] 44, MacroEdge.mk [4, 1, 3, 1, 5] 48, MacroEdge.mk [4, 1, 3, 1, 7] 50, MacroEdge.mk [4, 1, 3, 5] 38, MacroEdge.mk [4, 1, 3, 7, 1] 50, MacroEdge.mk [4, 1, 7] 28, MacroEdge.mk [4, 5] 16, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10, 1] 18, MacroEdge.mk [10, 3] 20]
private def certK6_5_8_t475 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 3, 1] 23, MacroEdge.mk [3, 3, 3, 1, 1] 45, MacroEdge.mk [3, 3, 3, 1, 3] 47, MacroEdge.mk [3, 3, 3, 5] 39, MacroEdge.mk [3, 3, 3, 7] 41, MacroEdge.mk [3, 3, 7] 29, MacroEdge.mk [3, 7] 17, MacroEdge.mk [7] 5, MacroEdge.mk [9] 7]
private def certK6_5_8_t476 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8, 1, 2, 1, 1] 47, MacroEdge.mk [8, 1, 2, 1, 3] 49, MacroEdge.mk [8, 1, 2, 5] 41, MacroEdge.mk [8, 1, 6] 31, MacroEdge.mk [8, 3, 1, 1] 38, MacroEdge.mk [12] 10]
private def certK6_5_8_t477 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5] 3, MacroEdge.mk [9] 7, MacroEdge.mk [11, 1] 19]
private def certK6_5_8_t478 : List MacroEdge := [MacroEdge.mk [4, 2, 1] 23, MacroEdge.mk [4, 2, 3] 25, MacroEdge.mk [4, 2, 7] 29, MacroEdge.mk [4, 6] 17, MacroEdge.mk [4, 8] 19, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 5] 18, MacroEdge.mk [6, 7, 1] 30, MacroEdge.mk [10] 8, MacroEdge.mk [12, 1] 20]
private def certK6_5_8_t479 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7] 5, MacroEdge.mk [11] 9]
private def certK6_5_8_t480 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [4, 1] 12, MacroEdge.mk [4, 3, 1] 24, MacroEdge.mk [4, 3, 3, 1, 1] 46, MacroEdge.mk [4, 3, 3, 1, 3] 48, MacroEdge.mk [4, 3, 3, 5] 40, MacroEdge.mk [4, 3, 7] 30, MacroEdge.mk [4, 7] 18, MacroEdge.mk [8] 6, MacroEdge.mk [10] 8]
private def certK6_5_8_t481 : List MacroEdge := [MacroEdge.mk [3, 1] 11, MacroEdge.mk [3, 5, 2, 1, 1] 46, MacroEdge.mk [3, 5, 2, 1, 5] 50, MacroEdge.mk [3, 5, 2, 5] 40, MacroEdge.mk [3, 5, 6] 30, MacroEdge.mk [3, 7, 1, 1, 1] 47, MacroEdge.mk [3, 7, 1, 1, 5] 51, MacroEdge.mk [3, 7, 1, 5] 41, MacroEdge.mk [3, 7, 5] 31, MacroEdge.mk [7] 5, MacroEdge.mk [9, 1, 2, 1, 1] 48, MacroEdge.mk [9, 1, 2, 1, 3] 50, MacroEdge.mk [9, 1, 2, 5] 42, MacroEdge.mk [9, 3, 1, 1] 39]
private def certK6_5_8_t482 : List MacroEdge := [MacroEdge.mk [2] 0, MacroEdge.mk [6] 4, MacroEdge.mk [8] 6]
private def certK6_5_8_t483 : List MacroEdge := [MacroEdge.mk [3] 1, MacroEdge.mk [5, 1] 13, MacroEdge.mk [5, 3, 1] 25, MacroEdge.mk [5, 3, 3, 1, 1] 47, MacroEdge.mk [5, 3, 3, 1, 3] 49, MacroEdge.mk [5, 3, 3, 5] 41, MacroEdge.mk [5, 7] 19, MacroEdge.mk [9] 7, MacroEdge.mk [11] 9]
private def certK6_5_8_t484 : List MacroEdge := [MacroEdge.mk [4] 2, MacroEdge.mk [6, 1] 14, MacroEdge.mk [6, 3, 1] 26, MacroEdge.mk [6, 3, 3, 1, 1] 48, MacroEdge.mk [6, 3, 3, 1, 3] 50, MacroEdge.mk [6, 3, 3, 5] 42, MacroEdge.mk [6, 7] 20, MacroEdge.mk [10] 8, MacroEdge.mk [12] 10]
private def certK6_5_8_t485 : List MacroEdge := [MacroEdge.mk [5] 3, MacroEdge.mk [7, 1] 15, MacroEdge.mk [7, 3, 1] 27, MacroEdge.mk [7, 3, 3, 1, 1] 49, MacroEdge.mk [7, 3, 3, 1, 3] 51, MacroEdge.mk [7, 7] 21, MacroEdge.mk [11] 9]
private def certK6_5_8_chunk_0 : List (List MacroEdge) := [certK6_5_8_t0, certK6_5_8_t1, certK6_5_8_t2, certK6_5_8_t3, certK6_5_8_t4, certK6_5_8_t5, certK6_5_8_t6, certK6_5_8_t7, certK6_5_8_t8]
private def certK6_5_8_chunk_1 : List (List MacroEdge) := [certK6_5_8_t9, certK6_5_8_t10, certK6_5_8_t11, certK6_5_8_t12, certK6_5_8_t13, certK6_5_8_t14, certK6_5_8_t15, certK6_5_8_t16, certK6_5_8_t17]
private def certK6_5_8_chunk_2 : List (List MacroEdge) := [certK6_5_8_t18, certK6_5_8_t19, certK6_5_8_t20, certK6_5_8_t21, certK6_5_8_t22, certK6_5_8_t23, certK6_5_8_t24, certK6_5_8_t25, certK6_5_8_t26]
private def certK6_5_8_chunk_3 : List (List MacroEdge) := [certK6_5_8_t27, certK6_5_8_t28, certK6_5_8_t29, certK6_5_8_t30, certK6_5_8_t31, certK6_5_8_t32, certK6_5_8_t33, certK6_5_8_t34, certK6_5_8_t35]
private def certK6_5_8_chunk_4 : List (List MacroEdge) := [certK6_5_8_t36, certK6_5_8_t37, certK6_5_8_t38, certK6_5_8_t39, certK6_5_8_t40, certK6_5_8_t41, certK6_5_8_t42, certK6_5_8_t43, certK6_5_8_t44]
private def certK6_5_8_chunk_5 : List (List MacroEdge) := [certK6_5_8_t45, certK6_5_8_t46, certK6_5_8_t47, certK6_5_8_t48, certK6_5_8_t49, certK6_5_8_t50, certK6_5_8_t51, certK6_5_8_t52, certK6_5_8_t53]
private def certK6_5_8_chunk_6 : List (List MacroEdge) := [certK6_5_8_t54, certK6_5_8_t55, certK6_5_8_t56, certK6_5_8_t57, certK6_5_8_t58, certK6_5_8_t59, certK6_5_8_t60, certK6_5_8_t61, certK6_5_8_t62]
private def certK6_5_8_chunk_7 : List (List MacroEdge) := [certK6_5_8_t63, certK6_5_8_t64, certK6_5_8_t65, certK6_5_8_t66, certK6_5_8_t67, certK6_5_8_t68, certK6_5_8_t69, certK6_5_8_t70, certK6_5_8_t71]
private def certK6_5_8_chunk_8 : List (List MacroEdge) := [certK6_5_8_t72, certK6_5_8_t73, certK6_5_8_t74, certK6_5_8_t75, certK6_5_8_t76, certK6_5_8_t77, certK6_5_8_t78, certK6_5_8_t79, certK6_5_8_t80]
private def certK6_5_8_chunk_9 : List (List MacroEdge) := [certK6_5_8_t81, certK6_5_8_t82, certK6_5_8_t83, certK6_5_8_t84, certK6_5_8_t85, certK6_5_8_t86, certK6_5_8_t87, certK6_5_8_t88, certK6_5_8_t89]
private def certK6_5_8_chunk_10 : List (List MacroEdge) := [certK6_5_8_t90, certK6_5_8_t91, certK6_5_8_t92, certK6_5_8_t93, certK6_5_8_t94, certK6_5_8_t95, certK6_5_8_t96, certK6_5_8_t97, certK6_5_8_t98]
private def certK6_5_8_chunk_11 : List (List MacroEdge) := [certK6_5_8_t99, certK6_5_8_t100, certK6_5_8_t101, certK6_5_8_t102, certK6_5_8_t103, certK6_5_8_t104, certK6_5_8_t105, certK6_5_8_t106, certK6_5_8_t107]
private def certK6_5_8_chunk_12 : List (List MacroEdge) := [certK6_5_8_t108, certK6_5_8_t109, certK6_5_8_t110, certK6_5_8_t111, certK6_5_8_t112, certK6_5_8_t113, certK6_5_8_t114, certK6_5_8_t115, certK6_5_8_t116]
private def certK6_5_8_chunk_13 : List (List MacroEdge) := [certK6_5_8_t117, certK6_5_8_t118, certK6_5_8_t119, certK6_5_8_t120, certK6_5_8_t121, certK6_5_8_t122, certK6_5_8_t123, certK6_5_8_t124, certK6_5_8_t125]
private def certK6_5_8_chunk_14 : List (List MacroEdge) := [certK6_5_8_t126, certK6_5_8_t127, certK6_5_8_t128, certK6_5_8_t129, certK6_5_8_t130, certK6_5_8_t131, certK6_5_8_t132, certK6_5_8_t133, certK6_5_8_t134]
private def certK6_5_8_chunk_15 : List (List MacroEdge) := [certK6_5_8_t135, certK6_5_8_t136, certK6_5_8_t137, certK6_5_8_t138, certK6_5_8_t139, certK6_5_8_t140, certK6_5_8_t141, certK6_5_8_t142, certK6_5_8_t143]
private def certK6_5_8_chunk_16 : List (List MacroEdge) := [certK6_5_8_t144, certK6_5_8_t145, certK6_5_8_t146, certK6_5_8_t147, certK6_5_8_t148, certK6_5_8_t149, certK6_5_8_t150, certK6_5_8_t151, certK6_5_8_t152]
private def certK6_5_8_chunk_17 : List (List MacroEdge) := [certK6_5_8_t153, certK6_5_8_t154, certK6_5_8_t155, certK6_5_8_t156, certK6_5_8_t157, certK6_5_8_t158, certK6_5_8_t159, certK6_5_8_t160, certK6_5_8_t161]
private def certK6_5_8_chunk_18 : List (List MacroEdge) := [certK6_5_8_t162, certK6_5_8_t163, certK6_5_8_t164, certK6_5_8_t165, certK6_5_8_t166, certK6_5_8_t167, certK6_5_8_t168, certK6_5_8_t169, certK6_5_8_t170]
private def certK6_5_8_chunk_19 : List (List MacroEdge) := [certK6_5_8_t171, certK6_5_8_t172, certK6_5_8_t173, certK6_5_8_t174, certK6_5_8_t175, certK6_5_8_t176, certK6_5_8_t177, certK6_5_8_t178, certK6_5_8_t179]
private def certK6_5_8_chunk_20 : List (List MacroEdge) := [certK6_5_8_t180, certK6_5_8_t181, certK6_5_8_t182, certK6_5_8_t183, certK6_5_8_t184, certK6_5_8_t185, certK6_5_8_t186, certK6_5_8_t187, certK6_5_8_t188]
private def certK6_5_8_chunk_21 : List (List MacroEdge) := [certK6_5_8_t189, certK6_5_8_t190, certK6_5_8_t191, certK6_5_8_t192, certK6_5_8_t193, certK6_5_8_t194, certK6_5_8_t195, certK6_5_8_t196, certK6_5_8_t197]
private def certK6_5_8_chunk_22 : List (List MacroEdge) := [certK6_5_8_t198, certK6_5_8_t199, certK6_5_8_t200, certK6_5_8_t201, certK6_5_8_t202, certK6_5_8_t203, certK6_5_8_t204, certK6_5_8_t205, certK6_5_8_t206]
private def certK6_5_8_chunk_23 : List (List MacroEdge) := [certK6_5_8_t207, certK6_5_8_t208, certK6_5_8_t209, certK6_5_8_t210, certK6_5_8_t211, certK6_5_8_t212, certK6_5_8_t213, certK6_5_8_t214, certK6_5_8_t215]
private def certK6_5_8_chunk_24 : List (List MacroEdge) := [certK6_5_8_t216, certK6_5_8_t217, certK6_5_8_t218, certK6_5_8_t219, certK6_5_8_t220, certK6_5_8_t221, certK6_5_8_t222, certK6_5_8_t223, certK6_5_8_t224]
private def certK6_5_8_chunk_25 : List (List MacroEdge) := [certK6_5_8_t225, certK6_5_8_t226, certK6_5_8_t227, certK6_5_8_t228, certK6_5_8_t229, certK6_5_8_t230, certK6_5_8_t231, certK6_5_8_t232, certK6_5_8_t233]
private def certK6_5_8_chunk_26 : List (List MacroEdge) := [certK6_5_8_t234, certK6_5_8_t235, certK6_5_8_t236, certK6_5_8_t237, certK6_5_8_t238, certK6_5_8_t239, certK6_5_8_t240, certK6_5_8_t241, certK6_5_8_t242]
private def certK6_5_8_chunk_27 : List (List MacroEdge) := [certK6_5_8_t243, certK6_5_8_t244, certK6_5_8_t245, certK6_5_8_t246, certK6_5_8_t247, certK6_5_8_t248, certK6_5_8_t249, certK6_5_8_t250, certK6_5_8_t251]
private def certK6_5_8_chunk_28 : List (List MacroEdge) := [certK6_5_8_t252, certK6_5_8_t253, certK6_5_8_t254, certK6_5_8_t255, certK6_5_8_t256, certK6_5_8_t257, certK6_5_8_t258, certK6_5_8_t259, certK6_5_8_t260]
private def certK6_5_8_chunk_29 : List (List MacroEdge) := [certK6_5_8_t261, certK6_5_8_t262, certK6_5_8_t263, certK6_5_8_t264, certK6_5_8_t265, certK6_5_8_t266, certK6_5_8_t267, certK6_5_8_t268, certK6_5_8_t269]
private def certK6_5_8_chunk_30 : List (List MacroEdge) := [certK6_5_8_t270, certK6_5_8_t271, certK6_5_8_t272, certK6_5_8_t273, certK6_5_8_t274, certK6_5_8_t275, certK6_5_8_t276, certK6_5_8_t277, certK6_5_8_t278]
private def certK6_5_8_chunk_31 : List (List MacroEdge) := [certK6_5_8_t279, certK6_5_8_t280, certK6_5_8_t281, certK6_5_8_t282, certK6_5_8_t283, certK6_5_8_t284, certK6_5_8_t285, certK6_5_8_t286, certK6_5_8_t287]
private def certK6_5_8_chunk_32 : List (List MacroEdge) := [certK6_5_8_t288, certK6_5_8_t289, certK6_5_8_t290, certK6_5_8_t291, certK6_5_8_t292, certK6_5_8_t293, certK6_5_8_t294, certK6_5_8_t295, certK6_5_8_t296]
private def certK6_5_8_chunk_33 : List (List MacroEdge) := [certK6_5_8_t297, certK6_5_8_t298, certK6_5_8_t299, certK6_5_8_t300, certK6_5_8_t301, certK6_5_8_t302, certK6_5_8_t303, certK6_5_8_t304, certK6_5_8_t305]
private def certK6_5_8_chunk_34 : List (List MacroEdge) := [certK6_5_8_t306, certK6_5_8_t307, certK6_5_8_t308, certK6_5_8_t309, certK6_5_8_t310, certK6_5_8_t311, certK6_5_8_t312, certK6_5_8_t313, certK6_5_8_t314]
private def certK6_5_8_chunk_35 : List (List MacroEdge) := [certK6_5_8_t315, certK6_5_8_t316, certK6_5_8_t317, certK6_5_8_t318, certK6_5_8_t319, certK6_5_8_t320, certK6_5_8_t321, certK6_5_8_t322, certK6_5_8_t323]
private def certK6_5_8_chunk_36 : List (List MacroEdge) := [certK6_5_8_t324, certK6_5_8_t325, certK6_5_8_t326, certK6_5_8_t327, certK6_5_8_t328, certK6_5_8_t329, certK6_5_8_t330, certK6_5_8_t331, certK6_5_8_t332]
private def certK6_5_8_chunk_37 : List (List MacroEdge) := [certK6_5_8_t333, certK6_5_8_t334, certK6_5_8_t335, certK6_5_8_t336, certK6_5_8_t337, certK6_5_8_t338, certK6_5_8_t339, certK6_5_8_t340, certK6_5_8_t341]
private def certK6_5_8_chunk_38 : List (List MacroEdge) := [certK6_5_8_t342, certK6_5_8_t343, certK6_5_8_t344, certK6_5_8_t345, certK6_5_8_t346, certK6_5_8_t347, certK6_5_8_t348, certK6_5_8_t349, certK6_5_8_t350]
private def certK6_5_8_chunk_39 : List (List MacroEdge) := [certK6_5_8_t351, certK6_5_8_t352, certK6_5_8_t353, certK6_5_8_t354, certK6_5_8_t355, certK6_5_8_t356, certK6_5_8_t357, certK6_5_8_t358, certK6_5_8_t359]
private def certK6_5_8_chunk_40 : List (List MacroEdge) := [certK6_5_8_t360, certK6_5_8_t361, certK6_5_8_t362, certK6_5_8_t363, certK6_5_8_t364, certK6_5_8_t365, certK6_5_8_t366, certK6_5_8_t367, certK6_5_8_t368]
private def certK6_5_8_chunk_41 : List (List MacroEdge) := [certK6_5_8_t369, certK6_5_8_t370, certK6_5_8_t371, certK6_5_8_t372, certK6_5_8_t373, certK6_5_8_t374, certK6_5_8_t375, certK6_5_8_t376, certK6_5_8_t377]
private def certK6_5_8_chunk_42 : List (List MacroEdge) := [certK6_5_8_t378, certK6_5_8_t379, certK6_5_8_t380, certK6_5_8_t381, certK6_5_8_t382, certK6_5_8_t383, certK6_5_8_t384, certK6_5_8_t385, certK6_5_8_t386]
private def certK6_5_8_chunk_43 : List (List MacroEdge) := [certK6_5_8_t387, certK6_5_8_t388, certK6_5_8_t389, certK6_5_8_t390, certK6_5_8_t391, certK6_5_8_t392, certK6_5_8_t393, certK6_5_8_t394, certK6_5_8_t395]
private def certK6_5_8_chunk_44 : List (List MacroEdge) := [certK6_5_8_t396, certK6_5_8_t397, certK6_5_8_t398, certK6_5_8_t399, certK6_5_8_t400, certK6_5_8_t401, certK6_5_8_t402, certK6_5_8_t403, certK6_5_8_t404]
private def certK6_5_8_chunk_45 : List (List MacroEdge) := [certK6_5_8_t405, certK6_5_8_t406, certK6_5_8_t407, certK6_5_8_t408, certK6_5_8_t409, certK6_5_8_t410, certK6_5_8_t411, certK6_5_8_t412, certK6_5_8_t413]
private def certK6_5_8_chunk_46 : List (List MacroEdge) := [certK6_5_8_t414, certK6_5_8_t415, certK6_5_8_t416, certK6_5_8_t417, certK6_5_8_t418, certK6_5_8_t419, certK6_5_8_t420, certK6_5_8_t421, certK6_5_8_t422]
private def certK6_5_8_chunk_47 : List (List MacroEdge) := [certK6_5_8_t423, certK6_5_8_t424, certK6_5_8_t425, certK6_5_8_t426, certK6_5_8_t427, certK6_5_8_t428, certK6_5_8_t429, certK6_5_8_t430, certK6_5_8_t431]
private def certK6_5_8_chunk_48 : List (List MacroEdge) := [certK6_5_8_t432, certK6_5_8_t433, certK6_5_8_t434, certK6_5_8_t435, certK6_5_8_t436, certK6_5_8_t437, certK6_5_8_t438, certK6_5_8_t439, certK6_5_8_t440]
private def certK6_5_8_chunk_49 : List (List MacroEdge) := [certK6_5_8_t441, certK6_5_8_t442, certK6_5_8_t443, certK6_5_8_t444, certK6_5_8_t445, certK6_5_8_t446, certK6_5_8_t447, certK6_5_8_t448, certK6_5_8_t449]
private def certK6_5_8_chunk_50 : List (List MacroEdge) := [certK6_5_8_t450, certK6_5_8_t451, certK6_5_8_t452, certK6_5_8_t453, certK6_5_8_t454, certK6_5_8_t455, certK6_5_8_t456, certK6_5_8_t457, certK6_5_8_t458]
private def certK6_5_8_chunk_51 : List (List MacroEdge) := [certK6_5_8_t459, certK6_5_8_t460, certK6_5_8_t461, certK6_5_8_t462, certK6_5_8_t463, certK6_5_8_t464, certK6_5_8_t465, certK6_5_8_t466, certK6_5_8_t467]
private def certK6_5_8_chunk_52 : List (List MacroEdge) := [certK6_5_8_t468, certK6_5_8_t469, certK6_5_8_t470, certK6_5_8_t471, certK6_5_8_t472, certK6_5_8_t473, certK6_5_8_t474, certK6_5_8_t475, certK6_5_8_t476]
private def certK6_5_8_chunk_53 : List (List MacroEdge) := [certK6_5_8_t477, certK6_5_8_t478, certK6_5_8_t479, certK6_5_8_t480, certK6_5_8_t481, certK6_5_8_t482, certK6_5_8_t483, certK6_5_8_t484, certK6_5_8_t485]
private def certK6_5_8_chunks : List (List (List MacroEdge)) := [certK6_5_8_chunk_0, certK6_5_8_chunk_1, certK6_5_8_chunk_2, certK6_5_8_chunk_3, certK6_5_8_chunk_4, certK6_5_8_chunk_5, certK6_5_8_chunk_6, certK6_5_8_chunk_7, certK6_5_8_chunk_8, certK6_5_8_chunk_9, certK6_5_8_chunk_10, certK6_5_8_chunk_11, certK6_5_8_chunk_12, certK6_5_8_chunk_13, certK6_5_8_chunk_14, certK6_5_8_chunk_15, certK6_5_8_chunk_16, certK6_5_8_chunk_17, certK6_5_8_chunk_18, certK6_5_8_chunk_19, certK6_5_8_chunk_20, certK6_5_8_chunk_21, certK6_5_8_chunk_22, certK6_5_8_chunk_23, certK6_5_8_chunk_24, certK6_5_8_chunk_25, certK6_5_8_chunk_26, certK6_5_8_chunk_27, certK6_5_8_chunk_28, certK6_5_8_chunk_29, certK6_5_8_chunk_30, certK6_5_8_chunk_31, certK6_5_8_chunk_32, certK6_5_8_chunk_33, certK6_5_8_chunk_34, certK6_5_8_chunk_35, certK6_5_8_chunk_36, certK6_5_8_chunk_37, certK6_5_8_chunk_38, certK6_5_8_chunk_39, certK6_5_8_chunk_40, certK6_5_8_chunk_41, certK6_5_8_chunk_42, certK6_5_8_chunk_43, certK6_5_8_chunk_44, certK6_5_8_chunk_45, certK6_5_8_chunk_46, certK6_5_8_chunk_47, certK6_5_8_chunk_48, certK6_5_8_chunk_49, certK6_5_8_chunk_50, certK6_5_8_chunk_51, certK6_5_8_chunk_52, certK6_5_8_chunk_53]
private def certK6_5_8_weights : List Nat := [12010, 5053, 7856, 7948, 3837, 2779, 6705, 7585, 2969, 5985, 4489, 2121, 8191, 3327, 4765, 6367, 3854, 1906, 9344, 4067, 7034, 6975, 3425, 2959, 7802, 8805, 2882, 7661, 5538, 2761, 9838, 5158, 6622, 6009, 3032, 1886, 7922, 4030, 6406, 8130, 4637, 2998, 10811, 6380, 3293, 5282, 4668, 2662, 7924, 4752, 5873, 5646, 2844, 2258, 11833, 5257, 6661, 8718, 4352, 2342, 5689, 9529, 3594, 6936, 5588, 2082, 9286, 2974, 5384, 4698, 3049, 2160, 11626, 3463, 6417, 6820, 3839, 3461, 8507, 7841, 2677, 7147, 4762, 2334, 8133, 5681, 7188, 4489, 3695, 2203, 8226, 4828, 5935, 7253, 4226, 3349, 12145, 6468, 3254, 5667, 4154, 2793, 8747, 6182, 5989, 4446, 3548, 2111, 9537, 5022, 8211, 7637, 4443, 2840, 10489, 9003, 3477, 6712, 3786, 2185, 7031, 2757, 5021, 5152, 3344, 2630, 9454, 4145, 6902, 8657, 3312, 3342, 7754, 9658, 2697, 6339, 4339, 2785, 7290, 5131, 6652, 4803, 3414, 1713, 9601, 4230, 5539, 7812, 3964, 3669, 10552, 6049, 3736, 5938, 5455, 2570, 6686, 5584, 5549, 4739, 2714, 1909, 11040, 4271, 7466, 7414, 3685, 2933, 8029, 7926, 3132, 7481, 4154, 2177, 6973, 3287, 4720, 5708, 3543, 2071, 8959, 3794, 7624, 7224, 3478, 2705, 9121, 7842, 3000, 6572, 5322, 3068, 8722, 4635, 6338, 4755, 3640, 1783, 8822, 3773, 5673, 6553, 4425, 4289, 9995, 7954, 3484, 5403, 3854, 2492, 6938, 5370, 4838, 5511, 3319, 2087, 9633, 4317, 7801, 7099, 4610, 2797, 7427, 8616, 3323, 6902, 4519, 2017, 8571, 3475, 4866, 5053, 3912, 2219, 10437, 3554, 6569, 5894, 3446, 3860, 7736, 7386, 2767, 7774, 5075, 2359, 7970, 6627, 7422, 5271, 4132, 2434, 8364, 4431, 6534, 6669, 4937, 3520, 13385, 7110, 3140, 5103, 5229, 2938, 7873, 6028, 8540, 5088, 3631, 1800, 9811, 4284, 6835, 5804, 4470, 3512, 8381, 6994, 3423, 7466, 4398, 2435, 7431, 2894, 5082, 5261, 2853, 2326, 7897, 3753, 6726, 7854, 3664, 2634, 7922, 7513, 3040, 6177, 5813, 2735, 8675, 5373, 7518, 4543, 3316, 2043, 9241, 4392, 5788, 8492, 4077, 2739, 10827, 5420, 3341, 6178, 5025, 2504, 7353, 6218, 6648, 4284, 3033, 1674, 10611, 4809, 6630, 10615, 4788, 2571, 7034, 7324, 3130, 5718, 4645, 2163, 8333, 3374, 4794, 5644, 3037, 2289, 11685, 3603, 7808, 6450, 3503, 2427, 8929, 6142, 2733, 6235, 4515, 2872, 8818, 4502, 5785, 5521, 3277, 2427, 7796, 4113, 5989, 7292, 5011, 3193, 11161, 7089, 3632, 5363, 4260, 3110, 8038, 5012, 6401, 5085, 3254, 2306, 10153, 4363, 7546, 8405, 4842, 2763, 7024, 8347, 3752, 5632, 5066, 2285, 7379, 3498, 4791, 5613, 2908, 2079, 11034, 3658, 6046, 7004, 4005, 3183, 7943, 10371, 2753, 6848, 6814, 3040, 8349, 6161, 8297, 5369, 3662, 1878, 8395, 4927, 5345, 6078, 4001, 2815, 10842, 5879, 4131, 5002, 4633, 3186, 8535, 6184, 6900, 5183, 3284, 2057, 9578, 4854, 6736, 8773, 3617, 3190, 7824, 7940, 3626, 7115, 4514, 2535, 9438, 2799, 5461, 5402, 3428, 2324, 10805, 3399, 7271, 7011, 3247, 2964, 8098, 8991, 3213, 6201, 5595, 2236, 7810, 4279, 7851, 6084, 3505, 2093, 8205, 4572, 5635, 9432, 4001, 3528, 9143, 6799, 3518, 5311, 6049, 2552, 8558, 5016, 5799, 5483, 3533, 2208]
private def certK6_5_8_uTable : List (Nat × Nat × Nat) := [(3, 4, 835), (3, 8, 541), (3, 16, 351), (3, 32, 227), (3, 64, 147), (3, 128, 95), (3, 256, 62), (3, 512, 40), (3, 1024, 26), (3, 2048, 16), (3, 4096, 10), (9, 16, 697), (9, 32, 452), (9, 64, 293), (9, 128, 190), (9, 256, 123), (9, 512, 80), (9, 1024, 51), (9, 2048, 33), (9, 4096, 21), (9, 8192, 14), (9, 16384, 9), (27, 64, 583), (27, 128, 378), (27, 256, 245), (27, 512, 158), (27, 1024, 103), (27, 2048, 66), (27, 4096, 43), (27, 8192, 28), (27, 16384, 18), (27, 32768, 11), (81, 128, 751), (81, 256, 487), (81, 512, 315), (81, 1024, 204), (81, 2048, 132), (81, 4096, 86), (81, 8192, 55), (81, 16384, 36), (81, 32768, 23), (81, 65536, 15), (81, 131072, 9), (243, 512, 627), (243, 1024, 406), (243, 2048, 263), (243, 4096, 171), (243, 8192, 110), (243, 16384, 71), (243, 32768, 46), (243, 65536, 30), (243, 131072, 19), (243, 262144, 12)]
private def certK6_5_8_lift_0 : List Nat := [12010, 5053, 7856, 7948, 3837, 2779, 6705, 7585, 2969, 5985, 4489, 2121, 8191, 3327, 4765, 6367, 3854, 1906, 9344, 4067, 7034, 6975, 3425, 2959, 7802, 8805, 2882, 7661, 5538, 2761, 9838, 5158, 6622, 6009, 3032, 1886, 7922, 4030, 6406, 8130, 4637, 2998, 10811, 6380, 3293, 5282, 4668, 2662, 7924, 4752, 5873, 5646, 2844, 2258, 11833, 5257, 6661, 8718, 4352, 2342, 5689, 9529, 3594, 6936, 5588, 2082, 9286, 2974, 5384, 4698, 3049, 2160, 11626, 3463, 6417, 6820, 3839, 3461, 8507, 7841, 2677, 7147, 4762, 2334, 8133, 5681, 7188, 4489, 3695, 2203, 8226, 4828, 5935, 7253, 4226, 3349, 12145, 6468, 3254, 5667, 4154, 2793, 8747, 6182, 5989, 4446, 3548, 2111, 9537, 5022, 8211, 7637, 4443, 2840, 10489, 9003, 3477, 6712, 3786, 2185, 7031, 2757, 5021, 5152, 3344, 2630, 9454, 4145, 6902, 8657, 3312, 3342, 7754, 9658, 2697, 6339, 4339, 2785, 7290, 5131, 6652, 4803, 3414, 1713, 9601, 4230, 5539, 7812, 3964, 3669, 10552, 6049, 3736, 5938, 5455, 2570, 6686, 5584, 5549, 4739, 2714, 1909, 11040, 4271, 7466, 7414, 3685, 2933, 8029, 7926, 3132, 7481, 4154, 2177, 6973, 3287, 4720, 5708, 3543, 2071, 8959, 3794, 7624, 7224, 3478, 2705, 9121, 7842, 3000, 6572, 5322, 3068, 8722, 4635, 6338, 4755, 3640, 1783, 8822, 3773, 5673, 6553, 4425, 4289, 9995, 7954, 3484, 5403, 3854, 2492, 6938, 5370, 4838, 5511, 3319, 2087, 9633, 4317, 7801, 7099, 4610, 2797, 7427, 8616, 3323, 6902, 4519, 2017, 8571, 3475, 4866, 5053, 3912, 2219, 10437, 3554, 6569, 5894, 3446, 3860, 7736, 7386, 2767, 7774, 5075, 2359, 7970, 6627, 7422, 5271, 4132, 2434, 8364, 4431, 6534, 6669, 4937, 3520, 13385, 7110, 3140, 5103, 5229, 2938, 7873, 6028, 8540, 5088, 3631, 1800, 9811, 4284, 6835, 5804, 4470, 3512, 8381, 6994, 3423, 7466, 4398, 2435, 7431, 2894, 5082, 5261, 2853, 2326, 7897, 3753, 6726, 7854, 3664, 2634, 7922, 7513, 3040, 6177, 5813, 2735, 8675, 5373, 7518, 4543, 3316, 2043, 9241, 4392, 5788, 8492, 4077, 2739, 10827, 5420, 3341, 6178, 5025, 2504, 7353, 6218, 6648, 4284, 3033, 1674, 10611, 4809, 6630, 10615, 4788, 2571, 7034, 7324, 3130, 5718, 4645, 2163, 8333, 3374, 4794, 5644, 3037, 2289, 11685, 3603, 7808, 6450, 3503, 2427, 8929, 6142, 2733, 6235, 4515, 2872, 8818, 4502, 5785, 5521, 3277, 2427, 7796, 4113, 5989, 7292, 5011, 3193, 11161, 7089, 3632, 5363, 4260, 3110, 8038, 5012, 6401, 5085, 3254, 2306, 10153, 4363, 7546, 8405, 4842, 2763, 7024, 8347, 3752, 5632, 5066, 2285, 7379, 3498, 4791, 5613, 2908, 2079, 11034, 3658, 6046, 7004, 4005, 3183, 7943, 10371, 2753, 6848, 6814, 3040, 8349, 6161, 8297, 5369, 3662, 1878, 8395, 4927, 5345, 6078, 4001, 2815, 10842, 5879, 4131, 5002, 4633, 3186, 8535, 6184, 6900, 5183, 3284, 2057, 9578, 4854, 6736, 8773, 3617, 3190, 7824, 7940, 3626, 7115, 4514, 2535, 9438, 2799, 5461, 5402, 3428, 2324, 10805, 3399, 7271, 7011, 3247, 2964, 8098, 8991, 3213, 6201, 5595, 2236, 7810, 4279, 7851, 6084, 3505, 2093, 8205, 4572, 5635, 9432, 4001, 3528, 9143, 6799, 3518, 5311, 6049, 2552, 8558, 5016, 5799, 5483, 3533, 2208]
private def certK6_5_8_lift_1 : List Nat := [10611, 4271, 6630, 7414, 3685, 2571, 6705, 7324, 2969, 5718, 4154, 2121, 6973, 3287, 4720, 5644, 3037, 1906, 8959, 3603, 7034, 6450, 3425, 2427, 7802, 6142, 2733, 6235, 4515, 2761, 8722, 4502, 5785, 4755, 3032, 1783, 7796, 3773, 5673, 6553, 4425, 2998, 9995, 6380, 3293, 5282, 3854, 2492, 6938, 4752, 4838, 5085, 2844, 2087, 9633, 4317, 6661, 7099, 4352, 2342, 5689, 8347, 3323, 5632, 4519, 2017, 7379, 2974, 4791, 4698, 2908, 2079, 10437, 3463, 6046, 5894, 3446, 3183, 7736, 7386, 2677, 6848, 4762, 2334, 7970, 5681, 7188, 4489, 3662, 1878, 8226, 4431, 5345, 6078, 4001, 2815, 10842, 5879, 3140, 5002, 4154, 2793, 7873, 6028, 5989, 4446, 3284, 1800, 9537, 4284, 6736, 5804, 3617, 2840, 7824, 6994, 3423, 6712, 3786, 2185, 7031, 2757, 5021, 5152, 2853, 2324, 7897, 3399, 6726, 7011, 3247, 2634, 7754, 7513, 2697, 6177, 4339, 2236, 7290, 4279, 6652, 4543, 3316, 1713, 8205, 4230, 5539, 7812, 3964, 2739, 9143, 5420, 3341, 5311, 5025, 2504, 6686, 5016, 5549, 4284, 2714, 1674]
private def certK6_5_8_lift_2 : List Nat := [9537, 4271, 6630, 5804, 3617, 2342, 5689, 6994, 2969, 5632, 3786, 2017, 6973, 2757, 4720, 4698, 2853, 1906, 7897, 3399, 6046, 5894, 3247, 2427, 7736, 6142, 2677, 6177, 4339, 2236, 7290, 4279, 5785, 4489, 3032, 1713, 7796, 3773, 5345, 6078, 3964, 2739, 9143, 5420, 3140, 5002, 3854, 2492, 6686, 4752, 4838, 4284, 2714, 1674]
private def certK6_5_8_lift_3 : List Nat := [7796, 3399, 5345, 5804, 3247, 2342, 5689, 5420, 2677, 5002, 3786, 2017, 6686, 2757, 4720, 4284, 2714, 1674]
private def certK6_5_8_lift_4 : List Nat := [5689, 2757, 2677, 4284, 2714, 1674]
private def certK6_5_8_lift_5 : List Nat := [2677, 1674]
private def certK6_5_8_liftTable : List (List Nat) := [certK6_5_8_lift_0, certK6_5_8_lift_1, certK6_5_8_lift_2, certK6_5_8_lift_3, certK6_5_8_lift_4, certK6_5_8_lift_5]private def certK6_5_8_uTree : BTree_s18 (Nat × Nat × Nat) := .node 26 (.node 13 (.node 6 (.node 3 (.node 1 (.leaf (3, 4, 835)) (.node 1 (.leaf (3, 8, 541)) (.leaf (3, 16, 351)))) (.node 1 (.leaf (3, 32, 227)) (.node 1 (.leaf (3, 64, 147)) (.leaf (3, 128, 95))))) (.node 3 (.node 1 (.leaf (3, 256, 62)) (.node 1 (.leaf (3, 512, 40)) (.leaf (3, 1024, 26)))) (.node 2 (.node 1 (.leaf (3, 2048, 16)) (.leaf (3, 4096, 10))) (.node 1 (.leaf (9, 16, 697)) (.leaf (9, 32, 452)))))) (.node 6 (.node 3 (.node 1 (.leaf (9, 64, 293)) (.node 1 (.leaf (9, 128, 190)) (.leaf (9, 256, 123)))) (.node 1 (.leaf (9, 512, 80)) (.node 1 (.leaf (9, 1024, 51)) (.leaf (9, 2048, 33))))) (.node 3 (.node 1 (.leaf (9, 4096, 21)) (.node 1 (.leaf (9, 8192, 14)) (.leaf (9, 16384, 9)))) (.node 2 (.node 1 (.leaf (27, 64, 583)) (.leaf (27, 128, 378))) (.node 1 (.leaf (27, 256, 245)) (.leaf (27, 512, 158))))))) (.node 13 (.node 6 (.node 3 (.node 1 (.leaf (27, 1024, 103)) (.node 1 (.leaf (27, 2048, 66)) (.leaf (27, 4096, 43)))) (.node 1 (.leaf (27, 8192, 28)) (.node 1 (.leaf (27, 16384, 18)) (.leaf (27, 32768, 11))))) (.node 3 (.node 1 (.leaf (81, 128, 751)) (.node 1 (.leaf (81, 256, 487)) (.leaf (81, 512, 315)))) (.node 2 (.node 1 (.leaf (81, 1024, 204)) (.leaf (81, 2048, 132))) (.node 1 (.leaf (81, 4096, 86)) (.leaf (81, 8192, 55)))))) (.node 7 (.node 3 (.node 1 (.leaf (81, 16384, 36)) (.node 1 (.leaf (81, 32768, 23)) (.leaf (81, 65536, 15)))) (.node 2 (.node 1 (.leaf (81, 131072, 9)) (.leaf (243, 512, 627))) (.node 1 (.leaf (243, 1024, 406)) (.leaf (243, 2048, 263))))) (.node 3 (.node 1 (.leaf (243, 4096, 171)) (.node 1 (.leaf (243, 8192, 110)) (.leaf (243, 16384, 71)))) (.node 2 (.node 1 (.leaf (243, 32768, 46)) (.leaf (243, 65536, 30))) (.node 1 (.leaf (243, 131072, 19)) (.leaf (243, 262144, 12)))))))
private def certK6_5_8_bt_0 : BTree_s18 Nat := .node 243 (.node 121 (.node 60 (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 12010) (.node 1 (.leaf 5053) (.leaf 7856))) (.node 2 (.node 1 (.leaf 7948) (.leaf 3837)) (.node 1 (.leaf 2779) (.leaf 6705)))) (.node 4 (.node 2 (.node 1 (.leaf 7585) (.leaf 2969)) (.node 1 (.leaf 5985) (.leaf 4489))) (.node 2 (.node 1 (.leaf 2121) (.leaf 8191)) (.node 1 (.leaf 3327) (.leaf 4765))))) (.node 7 (.node 3 (.node 1 (.leaf 6367) (.node 1 (.leaf 3854) (.leaf 1906))) (.node 2 (.node 1 (.leaf 9344) (.leaf 4067)) (.node 1 (.leaf 7034) (.leaf 6975)))) (.node 4 (.node 2 (.node 1 (.leaf 3425) (.leaf 2959)) (.node 1 (.leaf 7802) (.leaf 8805))) (.node 2 (.node 1 (.leaf 2882) (.leaf 7661)) (.node 1 (.leaf 5538) (.leaf 2761)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 9838) (.node 1 (.leaf 5158) (.leaf 6622))) (.node 2 (.node 1 (.leaf 6009) (.leaf 3032)) (.node 1 (.leaf 1886) (.leaf 7922)))) (.node 4 (.node 2 (.node 1 (.leaf 4030) (.leaf 6406)) (.node 1 (.leaf 8130) (.leaf 4637))) (.node 2 (.node 1 (.leaf 2998) (.leaf 10811)) (.node 1 (.leaf 6380) (.leaf 3293))))) (.node 7 (.node 3 (.node 1 (.leaf 5282) (.node 1 (.leaf 4668) (.leaf 2662))) (.node 2 (.node 1 (.leaf 7924) (.leaf 4752)) (.node 1 (.leaf 5873) (.leaf 5646)))) (.node 4 (.node 2 (.node 1 (.leaf 2844) (.leaf 2258)) (.node 1 (.leaf 11833) (.leaf 5257))) (.node 2 (.node 1 (.leaf 6661) (.leaf 8718)) (.node 1 (.leaf 4352) (.leaf 2342))))))) (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 5689) (.node 1 (.leaf 9529) (.leaf 3594))) (.node 2 (.node 1 (.leaf 6936) (.leaf 5588)) (.node 1 (.leaf 2082) (.leaf 9286)))) (.node 4 (.node 2 (.node 1 (.leaf 2974) (.leaf 5384)) (.node 1 (.leaf 4698) (.leaf 3049))) (.node 2 (.node 1 (.leaf 2160) (.leaf 11626)) (.node 1 (.leaf 3463) (.leaf 6417))))) (.node 7 (.node 3 (.node 1 (.leaf 6820) (.node 1 (.leaf 3839) (.leaf 3461))) (.node 2 (.node 1 (.leaf 8507) (.leaf 7841)) (.node 1 (.leaf 2677) (.leaf 7147)))) (.node 4 (.node 2 (.node 1 (.leaf 4762) (.leaf 2334)) (.node 1 (.leaf 8133) (.leaf 5681))) (.node 2 (.node 1 (.leaf 7188) (.leaf 4489)) (.node 1 (.leaf 3695) (.leaf 2203)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 8226) (.node 1 (.leaf 4828) (.leaf 5935))) (.node 2 (.node 1 (.leaf 7253) (.leaf 4226)) (.node 1 (.leaf 3349) (.leaf 12145)))) (.node 4 (.node 2 (.node 1 (.leaf 6468) (.leaf 3254)) (.node 1 (.leaf 5667) (.leaf 4154))) (.node 2 (.node 1 (.leaf 2793) (.leaf 8747)) (.node 1 (.leaf 6182) (.leaf 5989))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 4446) (.leaf 3548)) (.node 1 (.leaf 2111) (.leaf 9537))) (.node 2 (.node 1 (.leaf 5022) (.leaf 8211)) (.node 1 (.leaf 7637) (.leaf 4443)))) (.node 4 (.node 2 (.node 1 (.leaf 2840) (.leaf 10489)) (.node 1 (.leaf 9003) (.leaf 3477))) (.node 2 (.node 1 (.leaf 6712) (.leaf 3786)) (.node 1 (.leaf 2185) (.leaf 7031)))))))) (.node 61 (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 2757) (.node 1 (.leaf 5021) (.leaf 5152))) (.node 2 (.node 1 (.leaf 3344) (.leaf 2630)) (.node 1 (.leaf 9454) (.leaf 4145)))) (.node 4 (.node 2 (.node 1 (.leaf 6902) (.leaf 8657)) (.node 1 (.leaf 3312) (.leaf 3342))) (.node 2 (.node 1 (.leaf 7754) (.leaf 9658)) (.node 1 (.leaf 2697) (.leaf 6339))))) (.node 7 (.node 3 (.node 1 (.leaf 4339) (.node 1 (.leaf 2785) (.leaf 7290))) (.node 2 (.node 1 (.leaf 5131) (.leaf 6652)) (.node 1 (.leaf 4803) (.leaf 3414)))) (.node 4 (.node 2 (.node 1 (.leaf 1713) (.leaf 9601)) (.node 1 (.leaf 4230) (.leaf 5539))) (.node 2 (.node 1 (.leaf 7812) (.leaf 3964)) (.node 1 (.leaf 3669) (.leaf 10552)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 6049) (.node 1 (.leaf 3736) (.leaf 5938))) (.node 2 (.node 1 (.leaf 5455) (.leaf 2570)) (.node 1 (.leaf 6686) (.leaf 5584)))) (.node 4 (.node 2 (.node 1 (.leaf 5549) (.leaf 4739)) (.node 1 (.leaf 2714) (.leaf 1909))) (.node 2 (.node 1 (.leaf 11040) (.leaf 4271)) (.node 1 (.leaf 7466) (.leaf 7414))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 3685) (.leaf 2933)) (.node 1 (.leaf 8029) (.leaf 7926))) (.node 2 (.node 1 (.leaf 3132) (.leaf 7481)) (.node 1 (.leaf 4154) (.leaf 2177)))) (.node 4 (.node 2 (.node 1 (.leaf 6973) (.leaf 3287)) (.node 1 (.leaf 4720) (.leaf 5708))) (.node 2 (.node 1 (.leaf 3543) (.leaf 2071)) (.node 1 (.leaf 8959) (.leaf 3794))))))) (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 7624) (.node 1 (.leaf 7224) (.leaf 3478))) (.node 2 (.node 1 (.leaf 2705) (.leaf 9121)) (.node 1 (.leaf 7842) (.leaf 3000)))) (.node 4 (.node 2 (.node 1 (.leaf 6572) (.leaf 5322)) (.node 1 (.leaf 3068) (.leaf 8722))) (.node 2 (.node 1 (.leaf 4635) (.leaf 6338)) (.node 1 (.leaf 4755) (.leaf 3640))))) (.node 7 (.node 3 (.node 1 (.leaf 1783) (.node 1 (.leaf 8822) (.leaf 3773))) (.node 2 (.node 1 (.leaf 5673) (.leaf 6553)) (.node 1 (.leaf 4425) (.leaf 4289)))) (.node 4 (.node 2 (.node 1 (.leaf 9995) (.leaf 7954)) (.node 1 (.leaf 3484) (.leaf 5403))) (.node 2 (.node 1 (.leaf 3854) (.leaf 2492)) (.node 1 (.leaf 6938) (.leaf 5370)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 4838) (.node 1 (.leaf 5511) (.leaf 3319))) (.node 2 (.node 1 (.leaf 2087) (.leaf 9633)) (.node 1 (.leaf 4317) (.leaf 7801)))) (.node 4 (.node 2 (.node 1 (.leaf 7099) (.leaf 4610)) (.node 1 (.leaf 2797) (.leaf 7427))) (.node 2 (.node 1 (.leaf 8616) (.leaf 3323)) (.node 1 (.leaf 6902) (.leaf 4519))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 2017) (.leaf 8571)) (.node 1 (.leaf 3475) (.leaf 4866))) (.node 2 (.node 1 (.leaf 5053) (.leaf 3912)) (.node 1 (.leaf 2219) (.leaf 10437)))) (.node 4 (.node 2 (.node 1 (.leaf 3554) (.leaf 6569)) (.node 1 (.leaf 5894) (.leaf 3446))) (.node 2 (.node 1 (.leaf 3860) (.leaf 7736)) (.node 1 (.leaf 7386) (.leaf 2767))))))))) (.node 121 (.node 60 (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 7774) (.node 1 (.leaf 5075) (.leaf 2359))) (.node 2 (.node 1 (.leaf 7970) (.leaf 6627)) (.node 1 (.leaf 7422) (.leaf 5271)))) (.node 4 (.node 2 (.node 1 (.leaf 4132) (.leaf 2434)) (.node 1 (.leaf 8364) (.leaf 4431))) (.node 2 (.node 1 (.leaf 6534) (.leaf 6669)) (.node 1 (.leaf 4937) (.leaf 3520))))) (.node 7 (.node 3 (.node 1 (.leaf 13385) (.node 1 (.leaf 7110) (.leaf 3140))) (.node 2 (.node 1 (.leaf 5103) (.leaf 5229)) (.node 1 (.leaf 2938) (.leaf 7873)))) (.node 4 (.node 2 (.node 1 (.leaf 6028) (.leaf 8540)) (.node 1 (.leaf 5088) (.leaf 3631))) (.node 2 (.node 1 (.leaf 1800) (.leaf 9811)) (.node 1 (.leaf 4284) (.leaf 6835)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 5804) (.node 1 (.leaf 4470) (.leaf 3512))) (.node 2 (.node 1 (.leaf 8381) (.leaf 6994)) (.node 1 (.leaf 3423) (.leaf 7466)))) (.node 4 (.node 2 (.node 1 (.leaf 4398) (.leaf 2435)) (.node 1 (.leaf 7431) (.leaf 2894))) (.node 2 (.node 1 (.leaf 5082) (.leaf 5261)) (.node 1 (.leaf 2853) (.leaf 2326))))) (.node 7 (.node 3 (.node 1 (.leaf 7897) (.node 1 (.leaf 3753) (.leaf 6726))) (.node 2 (.node 1 (.leaf 7854) (.leaf 3664)) (.node 1 (.leaf 2634) (.leaf 7922)))) (.node 4 (.node 2 (.node 1 (.leaf 7513) (.leaf 3040)) (.node 1 (.leaf 6177) (.leaf 5813))) (.node 2 (.node 1 (.leaf 2735) (.leaf 8675)) (.node 1 (.leaf 5373) (.leaf 7518))))))) (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 4543) (.node 1 (.leaf 3316) (.leaf 2043))) (.node 2 (.node 1 (.leaf 9241) (.leaf 4392)) (.node 1 (.leaf 5788) (.leaf 8492)))) (.node 4 (.node 2 (.node 1 (.leaf 4077) (.leaf 2739)) (.node 1 (.leaf 10827) (.leaf 5420))) (.node 2 (.node 1 (.leaf 3341) (.leaf 6178)) (.node 1 (.leaf 5025) (.leaf 2504))))) (.node 7 (.node 3 (.node 1 (.leaf 7353) (.node 1 (.leaf 6218) (.leaf 6648))) (.node 2 (.node 1 (.leaf 4284) (.leaf 3033)) (.node 1 (.leaf 1674) (.leaf 10611)))) (.node 4 (.node 2 (.node 1 (.leaf 4809) (.leaf 6630)) (.node 1 (.leaf 10615) (.leaf 4788))) (.node 2 (.node 1 (.leaf 2571) (.leaf 7034)) (.node 1 (.leaf 7324) (.leaf 3130)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 5718) (.node 1 (.leaf 4645) (.leaf 2163))) (.node 2 (.node 1 (.leaf 8333) (.leaf 3374)) (.node 1 (.leaf 4794) (.leaf 5644)))) (.node 4 (.node 2 (.node 1 (.leaf 3037) (.leaf 2289)) (.node 1 (.leaf 11685) (.leaf 3603))) (.node 2 (.node 1 (.leaf 7808) (.leaf 6450)) (.node 1 (.leaf 3503) (.leaf 2427))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 8929) (.leaf 6142)) (.node 1 (.leaf 2733) (.leaf 6235))) (.node 2 (.node 1 (.leaf 4515) (.leaf 2872)) (.node 1 (.leaf 8818) (.leaf 4502)))) (.node 4 (.node 2 (.node 1 (.leaf 5785) (.leaf 5521)) (.node 1 (.leaf 3277) (.leaf 2427))) (.node 2 (.node 1 (.leaf 7796) (.leaf 4113)) (.node 1 (.leaf 5989) (.leaf 7292)))))))) (.node 61 (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 5011) (.node 1 (.leaf 3193) (.leaf 11161))) (.node 2 (.node 1 (.leaf 7089) (.leaf 3632)) (.node 1 (.leaf 5363) (.leaf 4260)))) (.node 4 (.node 2 (.node 1 (.leaf 3110) (.leaf 8038)) (.node 1 (.leaf 5012) (.leaf 6401))) (.node 2 (.node 1 (.leaf 5085) (.leaf 3254)) (.node 1 (.leaf 2306) (.leaf 10153))))) (.node 7 (.node 3 (.node 1 (.leaf 4363) (.node 1 (.leaf 7546) (.leaf 8405))) (.node 2 (.node 1 (.leaf 4842) (.leaf 2763)) (.node 1 (.leaf 7024) (.leaf 8347)))) (.node 4 (.node 2 (.node 1 (.leaf 3752) (.leaf 5632)) (.node 1 (.leaf 5066) (.leaf 2285))) (.node 2 (.node 1 (.leaf 7379) (.leaf 3498)) (.node 1 (.leaf 4791) (.leaf 5613)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 2908) (.node 1 (.leaf 2079) (.leaf 11034))) (.node 2 (.node 1 (.leaf 3658) (.leaf 6046)) (.node 1 (.leaf 7004) (.leaf 4005)))) (.node 4 (.node 2 (.node 1 (.leaf 3183) (.leaf 7943)) (.node 1 (.leaf 10371) (.leaf 2753))) (.node 2 (.node 1 (.leaf 6848) (.leaf 6814)) (.node 1 (.leaf 3040) (.leaf 8349))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 6161) (.leaf 8297)) (.node 1 (.leaf 5369) (.leaf 3662))) (.node 2 (.node 1 (.leaf 1878) (.leaf 8395)) (.node 1 (.leaf 4927) (.leaf 5345)))) (.node 4 (.node 2 (.node 1 (.leaf 6078) (.leaf 4001)) (.node 1 (.leaf 2815) (.leaf 10842))) (.node 2 (.node 1 (.leaf 5879) (.leaf 4131)) (.node 1 (.leaf 5002) (.leaf 4633))))))) (.node 30 (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 3186) (.node 1 (.leaf 8535) (.leaf 6184))) (.node 2 (.node 1 (.leaf 6900) (.leaf 5183)) (.node 1 (.leaf 3284) (.leaf 2057)))) (.node 4 (.node 2 (.node 1 (.leaf 9578) (.leaf 4854)) (.node 1 (.leaf 6736) (.leaf 8773))) (.node 2 (.node 1 (.leaf 3617) (.leaf 3190)) (.node 1 (.leaf 7824) (.leaf 7940))))) (.node 7 (.node 3 (.node 1 (.leaf 3626) (.node 1 (.leaf 7115) (.leaf 4514))) (.node 2 (.node 1 (.leaf 2535) (.leaf 9438)) (.node 1 (.leaf 2799) (.leaf 5461)))) (.node 4 (.node 2 (.node 1 (.leaf 5402) (.leaf 3428)) (.node 1 (.leaf 2324) (.leaf 10805))) (.node 2 (.node 1 (.leaf 3399) (.leaf 7271)) (.node 1 (.leaf 7011) (.leaf 3247)))))) (.node 15 (.node 7 (.node 3 (.node 1 (.leaf 2964) (.node 1 (.leaf 8098) (.leaf 8991))) (.node 2 (.node 1 (.leaf 3213) (.leaf 6201)) (.node 1 (.leaf 5595) (.leaf 2236)))) (.node 4 (.node 2 (.node 1 (.leaf 7810) (.leaf 4279)) (.node 1 (.leaf 7851) (.leaf 6084))) (.node 2 (.node 1 (.leaf 3505) (.leaf 2093)) (.node 1 (.leaf 8205) (.leaf 4572))))) (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 5635) (.leaf 9432)) (.node 1 (.leaf 4001) (.leaf 3528))) (.node 2 (.node 1 (.leaf 9143) (.leaf 6799)) (.node 1 (.leaf 3518) (.leaf 5311)))) (.node 4 (.node 2 (.node 1 (.leaf 6049) (.leaf 2552)) (.node 1 (.leaf 8558) (.leaf 5016))) (.node 2 (.node 1 (.leaf 5799) (.leaf 5483)) (.node 1 (.leaf 3533) (.leaf 2208)))))))))
private def certK6_5_8_bt_1 : BTree_s18 Nat := .node 81 (.node 40 (.node 20 (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 10611) (.leaf 4271)) (.node 1 (.leaf 6630) (.node 1 (.leaf 7414) (.leaf 3685)))) (.node 2 (.node 1 (.leaf 2571) (.leaf 6705)) (.node 1 (.leaf 7324) (.node 1 (.leaf 2969) (.leaf 5718))))) (.node 5 (.node 2 (.node 1 (.leaf 4154) (.leaf 2121)) (.node 1 (.leaf 6973) (.node 1 (.leaf 3287) (.leaf 4720)))) (.node 2 (.node 1 (.leaf 5644) (.leaf 3037)) (.node 1 (.leaf 1906) (.node 1 (.leaf 8959) (.leaf 3603)))))) (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 7034) (.leaf 6450)) (.node 1 (.leaf 3425) (.node 1 (.leaf 2427) (.leaf 7802)))) (.node 2 (.node 1 (.leaf 6142) (.leaf 2733)) (.node 1 (.leaf 6235) (.node 1 (.leaf 4515) (.leaf 2761))))) (.node 5 (.node 2 (.node 1 (.leaf 8722) (.leaf 4502)) (.node 1 (.leaf 5785) (.node 1 (.leaf 4755) (.leaf 3032)))) (.node 2 (.node 1 (.leaf 1783) (.leaf 7796)) (.node 1 (.leaf 3773) (.node 1 (.leaf 5673) (.leaf 6553))))))) (.node 20 (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 4425) (.leaf 2998)) (.node 1 (.leaf 9995) (.node 1 (.leaf 6380) (.leaf 3293)))) (.node 2 (.node 1 (.leaf 5282) (.leaf 3854)) (.node 1 (.leaf 2492) (.node 1 (.leaf 6938) (.leaf 4752))))) (.node 5 (.node 2 (.node 1 (.leaf 4838) (.leaf 5085)) (.node 1 (.leaf 2844) (.node 1 (.leaf 2087) (.leaf 9633)))) (.node 2 (.node 1 (.leaf 4317) (.leaf 6661)) (.node 1 (.leaf 7099) (.node 1 (.leaf 4352) (.leaf 2342)))))) (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 5689) (.leaf 8347)) (.node 1 (.leaf 3323) (.node 1 (.leaf 5632) (.leaf 4519)))) (.node 2 (.node 1 (.leaf 2017) (.leaf 7379)) (.node 1 (.leaf 2974) (.node 1 (.leaf 4791) (.leaf 4698))))) (.node 5 (.node 2 (.node 1 (.leaf 2908) (.leaf 2079)) (.node 1 (.leaf 10437) (.node 1 (.leaf 3463) (.leaf 6046)))) (.node 3 (.node 1 (.leaf 5894) (.node 1 (.leaf 3446) (.leaf 3183))) (.node 1 (.leaf 7736) (.node 1 (.leaf 7386) (.leaf 2677)))))))) (.node 40 (.node 20 (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 6848) (.leaf 4762)) (.node 1 (.leaf 2334) (.node 1 (.leaf 7970) (.leaf 5681)))) (.node 2 (.node 1 (.leaf 7188) (.leaf 4489)) (.node 1 (.leaf 3662) (.node 1 (.leaf 1878) (.leaf 8226))))) (.node 5 (.node 2 (.node 1 (.leaf 4431) (.leaf 5345)) (.node 1 (.leaf 6078) (.node 1 (.leaf 4001) (.leaf 2815)))) (.node 2 (.node 1 (.leaf 10842) (.leaf 5879)) (.node 1 (.leaf 3140) (.node 1 (.leaf 5002) (.leaf 4154)))))) (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 2793) (.leaf 7873)) (.node 1 (.leaf 6028) (.node 1 (.leaf 5989) (.leaf 4446)))) (.node 2 (.node 1 (.leaf 3284) (.leaf 1800)) (.node 1 (.leaf 9537) (.node 1 (.leaf 4284) (.leaf 6736))))) (.node 5 (.node 2 (.node 1 (.leaf 5804) (.leaf 3617)) (.node 1 (.leaf 2840) (.node 1 (.leaf 7824) (.leaf 6994)))) (.node 2 (.node 1 (.leaf 3423) (.leaf 6712)) (.node 1 (.leaf 3786) (.node 1 (.leaf 2185) (.leaf 7031))))))) (.node 20 (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 2757) (.leaf 5021)) (.node 1 (.leaf 5152) (.node 1 (.leaf 2853) (.leaf 2324)))) (.node 2 (.node 1 (.leaf 7897) (.leaf 3399)) (.node 1 (.leaf 6726) (.node 1 (.leaf 7011) (.leaf 3247))))) (.node 5 (.node 2 (.node 1 (.leaf 2634) (.leaf 7754)) (.node 1 (.leaf 7513) (.node 1 (.leaf 2697) (.leaf 6177)))) (.node 2 (.node 1 (.leaf 4339) (.leaf 2236)) (.node 1 (.leaf 7290) (.node 1 (.leaf 4279) (.leaf 6652)))))) (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 4543) (.leaf 3316)) (.node 1 (.leaf 1713) (.node 1 (.leaf 8205) (.leaf 4230)))) (.node 2 (.node 1 (.leaf 5539) (.leaf 7812)) (.node 1 (.leaf 3964) (.node 1 (.leaf 2739) (.leaf 9143))))) (.node 5 (.node 2 (.node 1 (.leaf 5420) (.leaf 3341)) (.node 1 (.leaf 5311) (.node 1 (.leaf 5025) (.leaf 2504)))) (.node 3 (.node 1 (.leaf 6686) (.node 1 (.leaf 5016) (.leaf 5549))) (.node 1 (.leaf 4284) (.node 1 (.leaf 2714) (.leaf 1674))))))))
private def certK6_5_8_bt_2 : BTree_s18 Nat := .node 27 (.node 13 (.node 6 (.node 3 (.node 1 (.leaf 9537) (.node 1 (.leaf 4271) (.leaf 6630))) (.node 1 (.leaf 5804) (.node 1 (.leaf 3617) (.leaf 2342)))) (.node 3 (.node 1 (.leaf 5689) (.node 1 (.leaf 6994) (.leaf 2969))) (.node 2 (.node 1 (.leaf 5632) (.leaf 3786)) (.node 1 (.leaf 2017) (.leaf 6973))))) (.node 7 (.node 3 (.node 1 (.leaf 2757) (.node 1 (.leaf 4720) (.leaf 4698))) (.node 2 (.node 1 (.leaf 2853) (.leaf 1906)) (.node 1 (.leaf 7897) (.leaf 3399)))) (.node 3 (.node 1 (.leaf 6046) (.node 1 (.leaf 5894) (.leaf 3247))) (.node 2 (.node 1 (.leaf 2427) (.leaf 7736)) (.node 1 (.leaf 6142) (.leaf 2677)))))) (.node 13 (.node 6 (.node 3 (.node 1 (.leaf 6177) (.node 1 (.leaf 4339) (.leaf 2236))) (.node 1 (.leaf 7290) (.node 1 (.leaf 4279) (.leaf 5785)))) (.node 3 (.node 1 (.leaf 4489) (.node 1 (.leaf 3032) (.leaf 1713))) (.node 2 (.node 1 (.leaf 7796) (.leaf 3773)) (.node 1 (.leaf 5345) (.leaf 6078))))) (.node 7 (.node 3 (.node 1 (.leaf 3964) (.node 1 (.leaf 2739) (.leaf 9143))) (.node 2 (.node 1 (.leaf 5420) (.leaf 3140)) (.node 1 (.leaf 5002) (.leaf 3854)))) (.node 3 (.node 1 (.leaf 2492) (.node 1 (.leaf 6686) (.leaf 4752))) (.node 2 (.node 1 (.leaf 4838) (.leaf 4284)) (.node 1 (.leaf 2714) (.leaf 1674))))))
private def certK6_5_8_bt_3 : BTree_s18 Nat := .node 9 (.node 4 (.node 2 (.node 1 (.leaf 7796) (.leaf 3399)) (.node 1 (.leaf 5345) (.leaf 5804))) (.node 2 (.node 1 (.leaf 3247) (.leaf 2342)) (.node 1 (.leaf 5689) (.node 1 (.leaf 5420) (.leaf 2677))))) (.node 4 (.node 2 (.node 1 (.leaf 5002) (.leaf 3786)) (.node 1 (.leaf 2017) (.leaf 6686))) (.node 2 (.node 1 (.leaf 2757) (.leaf 4720)) (.node 1 (.leaf 4284) (.node 1 (.leaf 2714) (.leaf 1674)))))
private def certK6_5_8_bt_4 : BTree_s18 Nat := .node 3 (.node 1 (.leaf 5689) (.node 1 (.leaf 2757) (.leaf 2677))) (.node 1 (.leaf 4284) (.node 1 (.leaf 2714) (.leaf 1674)))
private def certK6_5_8_bt_5 : BTree_s18 Nat := .node 1 (.leaf 2677) (.leaf 1674)
private def certK6_5_8_tblTrees : List (BTree_s18 Nat) := [certK6_5_8_bt_0, certK6_5_8_bt_1, certK6_5_8_bt_2, certK6_5_8_bt_3, certK6_5_8_bt_4, certK6_5_8_bt_5]

/-- Verified `K = 6, d_max = 5, β_up = 5/8 = 0.6250` compact CW certificate (`486` states, `4241` edges, `bThresh = 1821`). -/
def certK6_5_8 : CWCert := {
  K := 6, p := 5, q := 8, minM := 3, kappa := 3, bThresh := 1821, prec := 1000,
  weights := certK6_5_8_weights,
  uTable := certK6_5_8_uTable,
  trees := certK6_5_8_chunks.flatten
}

set_option maxRecDepth 2048 in
private theorem certK6_5_8_weights_ok :
    certK6_5_8.weights.all (fun w => decide (1 ≤ w)) = true := by decide

private theorem certK6_5_8_uTable_ok :
    certK6_5_8.uTable.all (fun (den, num, uVal) =>
      1 <= den && den < num && 1 <= uVal &&
      uVal ^ certK6_5_8.q * num ^ certK6_5_8.p <= certK6_5_8.prec ^ certK6_5_8.q * den ^ certK6_5_8.p) = true := by decide

private theorem certK6_5_8_uMatch_ok :
    btreeMatches_s18 certK6_5_8_uTree certK6_5_8.uTable = true := by decide

set_option maxRecDepth 4096 in
private theorem certK6_5_8_tblMatch_ok :
    (List.range 6).all (fun d =>
      btreeMatches_s18 (certK6_5_8_tblTrees.getD d .empty) (certK6_5_8_liftTable.getD d [])) = true := by decide

set_option maxRecDepth 2048 in
private theorem certK6_5_8_lift_ok :
    (List.range 5).all (fun d =>
      checkLiftStepBTree_s18 6 (d + 1)
        (certK6_5_8_tblTrees.getD d .empty)
        (certK6_5_8_tblTrees.getD (d + 1) .empty)
        (certK6_5_8_liftTable.getD (d + 1) []).length) = true := by decide

set_option maxRecDepth 2048 in
private theorem certK6_5_8_weights_len_ok :
    hasLen_s18 certK6_5_8.weights 486 = true := by decide

private theorem certK6_5_8_chunk_0_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 0 certK6_5_8_chunk_0 = true := by decide
private theorem certK6_5_8_chunk_1_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 1 certK6_5_8_chunk_1 = true := by decide
private theorem certK6_5_8_chunk_2_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 2 certK6_5_8_chunk_2 = true := by decide
private theorem certK6_5_8_chunk_3_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 3 certK6_5_8_chunk_3 = true := by decide
private theorem certK6_5_8_chunk_4_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 4 certK6_5_8_chunk_4 = true := by decide
private theorem certK6_5_8_chunk_5_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 5 certK6_5_8_chunk_5 = true := by decide
private theorem certK6_5_8_chunk_6_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 6 certK6_5_8_chunk_6 = true := by decide
private theorem certK6_5_8_chunk_7_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 7 certK6_5_8_chunk_7 = true := by decide
private theorem certK6_5_8_chunk_8_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 8 certK6_5_8_chunk_8 = true := by decide
private theorem certK6_5_8_chunk_9_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 9 certK6_5_8_chunk_9 = true := by decide
private theorem certK6_5_8_chunk_10_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 10 certK6_5_8_chunk_10 = true := by decide
private theorem certK6_5_8_chunk_11_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 11 certK6_5_8_chunk_11 = true := by decide
private theorem certK6_5_8_chunk_12_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 12 certK6_5_8_chunk_12 = true := by decide
private theorem certK6_5_8_chunk_13_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 13 certK6_5_8_chunk_13 = true := by decide
private theorem certK6_5_8_chunk_14_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 14 certK6_5_8_chunk_14 = true := by decide
private theorem certK6_5_8_chunk_15_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 15 certK6_5_8_chunk_15 = true := by decide
private theorem certK6_5_8_chunk_16_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 16 certK6_5_8_chunk_16 = true := by decide
private theorem certK6_5_8_chunk_17_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 17 certK6_5_8_chunk_17 = true := by decide
private theorem certK6_5_8_chunk_18_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 18 certK6_5_8_chunk_18 = true := by decide
private theorem certK6_5_8_chunk_19_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 19 certK6_5_8_chunk_19 = true := by decide
private theorem certK6_5_8_chunk_20_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 20 certK6_5_8_chunk_20 = true := by decide
private theorem certK6_5_8_chunk_21_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 21 certK6_5_8_chunk_21 = true := by decide
private theorem certK6_5_8_chunk_22_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 22 certK6_5_8_chunk_22 = true := by decide
private theorem certK6_5_8_chunk_23_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 23 certK6_5_8_chunk_23 = true := by decide
private theorem certK6_5_8_chunk_24_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 24 certK6_5_8_chunk_24 = true := by decide
private theorem certK6_5_8_chunk_25_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 25 certK6_5_8_chunk_25 = true := by decide
private theorem certK6_5_8_chunk_26_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 26 certK6_5_8_chunk_26 = true := by decide
private theorem certK6_5_8_chunk_27_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 27 certK6_5_8_chunk_27 = true := by decide
private theorem certK6_5_8_chunk_28_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 28 certK6_5_8_chunk_28 = true := by decide
private theorem certK6_5_8_chunk_29_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 29 certK6_5_8_chunk_29 = true := by decide
private theorem certK6_5_8_chunk_30_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 30 certK6_5_8_chunk_30 = true := by decide
private theorem certK6_5_8_chunk_31_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 31 certK6_5_8_chunk_31 = true := by decide
private theorem certK6_5_8_chunk_32_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 32 certK6_5_8_chunk_32 = true := by decide
private theorem certK6_5_8_chunk_33_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 33 certK6_5_8_chunk_33 = true := by decide
private theorem certK6_5_8_chunk_34_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 34 certK6_5_8_chunk_34 = true := by decide
private theorem certK6_5_8_chunk_35_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 35 certK6_5_8_chunk_35 = true := by decide
private theorem certK6_5_8_chunk_36_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 36 certK6_5_8_chunk_36 = true := by decide
private theorem certK6_5_8_chunk_37_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 37 certK6_5_8_chunk_37 = true := by decide
private theorem certK6_5_8_chunk_38_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 38 certK6_5_8_chunk_38 = true := by decide
private theorem certK6_5_8_chunk_39_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 39 certK6_5_8_chunk_39 = true := by decide
private theorem certK6_5_8_chunk_40_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 40 certK6_5_8_chunk_40 = true := by decide
private theorem certK6_5_8_chunk_41_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 41 certK6_5_8_chunk_41 = true := by decide
private theorem certK6_5_8_chunk_42_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 42 certK6_5_8_chunk_42 = true := by decide
private theorem certK6_5_8_chunk_43_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 43 certK6_5_8_chunk_43 = true := by decide
private theorem certK6_5_8_chunk_44_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 44 certK6_5_8_chunk_44 = true := by decide
private theorem certK6_5_8_chunk_45_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 45 certK6_5_8_chunk_45 = true := by decide
private theorem certK6_5_8_chunk_46_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 46 certK6_5_8_chunk_46 = true := by decide
private theorem certK6_5_8_chunk_47_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 47 certK6_5_8_chunk_47 = true := by decide
private theorem certK6_5_8_chunk_48_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 48 certK6_5_8_chunk_48 = true := by decide
private theorem certK6_5_8_chunk_49_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 49 certK6_5_8_chunk_49 = true := by decide
private theorem certK6_5_8_chunk_50_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 50 certK6_5_8_chunk_50 = true := by decide
private theorem certK6_5_8_chunk_51_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 51 certK6_5_8_chunk_51 = true := by decide
private theorem certK6_5_8_chunk_52_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 52 certK6_5_8_chunk_52 = true := by decide
private theorem certK6_5_8_chunk_53_ok : checkChunkBTree_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees 53 certK6_5_8_chunk_53 = true := by decide
private def certK6_5_8_grp_0 : List (List (List MacroEdge)) := [certK6_5_8_chunk_0, certK6_5_8_chunk_1, certK6_5_8_chunk_2, certK6_5_8_chunk_3, certK6_5_8_chunk_4, certK6_5_8_chunk_5, certK6_5_8_chunk_6, certK6_5_8_chunk_7, certK6_5_8_chunk_8]
private theorem certK6_5_8_grp_0_ok : allChunksBTreeOk_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees certK6_5_8_grp_0 0 = true :=
  allChunksBTreeOk_nine_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees _ _ _ _ _ _ _ _ _ 0
    certK6_5_8_chunk_0_ok certK6_5_8_chunk_1_ok certK6_5_8_chunk_2_ok certK6_5_8_chunk_3_ok certK6_5_8_chunk_4_ok certK6_5_8_chunk_5_ok certK6_5_8_chunk_6_ok certK6_5_8_chunk_7_ok certK6_5_8_chunk_8_ok
private def certK6_5_8_grp_1 : List (List (List MacroEdge)) := [certK6_5_8_chunk_9, certK6_5_8_chunk_10, certK6_5_8_chunk_11, certK6_5_8_chunk_12, certK6_5_8_chunk_13, certK6_5_8_chunk_14, certK6_5_8_chunk_15, certK6_5_8_chunk_16, certK6_5_8_chunk_17]
private theorem certK6_5_8_grp_1_ok : allChunksBTreeOk_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees certK6_5_8_grp_1 9 = true :=
  allChunksBTreeOk_nine_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees _ _ _ _ _ _ _ _ _ 9
    certK6_5_8_chunk_9_ok certK6_5_8_chunk_10_ok certK6_5_8_chunk_11_ok certK6_5_8_chunk_12_ok certK6_5_8_chunk_13_ok certK6_5_8_chunk_14_ok certK6_5_8_chunk_15_ok certK6_5_8_chunk_16_ok certK6_5_8_chunk_17_ok
private def certK6_5_8_grp_2 : List (List (List MacroEdge)) := [certK6_5_8_chunk_18, certK6_5_8_chunk_19, certK6_5_8_chunk_20, certK6_5_8_chunk_21, certK6_5_8_chunk_22, certK6_5_8_chunk_23, certK6_5_8_chunk_24, certK6_5_8_chunk_25, certK6_5_8_chunk_26]
private theorem certK6_5_8_grp_2_ok : allChunksBTreeOk_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees certK6_5_8_grp_2 18 = true :=
  allChunksBTreeOk_nine_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees _ _ _ _ _ _ _ _ _ 18
    certK6_5_8_chunk_18_ok certK6_5_8_chunk_19_ok certK6_5_8_chunk_20_ok certK6_5_8_chunk_21_ok certK6_5_8_chunk_22_ok certK6_5_8_chunk_23_ok certK6_5_8_chunk_24_ok certK6_5_8_chunk_25_ok certK6_5_8_chunk_26_ok
private def certK6_5_8_grp_3 : List (List (List MacroEdge)) := [certK6_5_8_chunk_27, certK6_5_8_chunk_28, certK6_5_8_chunk_29, certK6_5_8_chunk_30, certK6_5_8_chunk_31, certK6_5_8_chunk_32, certK6_5_8_chunk_33, certK6_5_8_chunk_34, certK6_5_8_chunk_35]
private theorem certK6_5_8_grp_3_ok : allChunksBTreeOk_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees certK6_5_8_grp_3 27 = true :=
  allChunksBTreeOk_nine_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees _ _ _ _ _ _ _ _ _ 27
    certK6_5_8_chunk_27_ok certK6_5_8_chunk_28_ok certK6_5_8_chunk_29_ok certK6_5_8_chunk_30_ok certK6_5_8_chunk_31_ok certK6_5_8_chunk_32_ok certK6_5_8_chunk_33_ok certK6_5_8_chunk_34_ok certK6_5_8_chunk_35_ok
private def certK6_5_8_grp_4 : List (List (List MacroEdge)) := [certK6_5_8_chunk_36, certK6_5_8_chunk_37, certK6_5_8_chunk_38, certK6_5_8_chunk_39, certK6_5_8_chunk_40, certK6_5_8_chunk_41, certK6_5_8_chunk_42, certK6_5_8_chunk_43, certK6_5_8_chunk_44]
private theorem certK6_5_8_grp_4_ok : allChunksBTreeOk_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees certK6_5_8_grp_4 36 = true :=
  allChunksBTreeOk_nine_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees _ _ _ _ _ _ _ _ _ 36
    certK6_5_8_chunk_36_ok certK6_5_8_chunk_37_ok certK6_5_8_chunk_38_ok certK6_5_8_chunk_39_ok certK6_5_8_chunk_40_ok certK6_5_8_chunk_41_ok certK6_5_8_chunk_42_ok certK6_5_8_chunk_43_ok certK6_5_8_chunk_44_ok
private def certK6_5_8_grp_5 : List (List (List MacroEdge)) := [certK6_5_8_chunk_45, certK6_5_8_chunk_46, certK6_5_8_chunk_47, certK6_5_8_chunk_48, certK6_5_8_chunk_49, certK6_5_8_chunk_50, certK6_5_8_chunk_51, certK6_5_8_chunk_52, certK6_5_8_chunk_53]
private theorem certK6_5_8_grp_5_ok : allChunksBTreeOk_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees certK6_5_8_grp_5 45 = true :=
  allChunksBTreeOk_nine_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees _ _ _ _ _ _ _ _ _ 45
    certK6_5_8_chunk_45_ok certK6_5_8_chunk_46_ok certK6_5_8_chunk_47_ok certK6_5_8_chunk_48_ok certK6_5_8_chunk_49_ok certK6_5_8_chunk_50_ok certK6_5_8_chunk_51_ok certK6_5_8_chunk_52_ok certK6_5_8_chunk_53_ok
private theorem certK6_5_8_all_chunks_ok : allChunksBTreeOk_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees certK6_5_8_chunks 0 = true := by
  have h01 := allChunksBTreeOk_append_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees certK6_5_8_grp_0 certK6_5_8_grp_1 0 certK6_5_8_grp_0_ok certK6_5_8_grp_1_ok
  have h02 := allChunksBTreeOk_append_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees (certK6_5_8_grp_0 ++ certK6_5_8_grp_1) certK6_5_8_grp_2 0 h01 certK6_5_8_grp_2_ok
  have h03 := allChunksBTreeOk_append_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees (certK6_5_8_grp_0 ++ certK6_5_8_grp_1 ++ certK6_5_8_grp_2) certK6_5_8_grp_3 0 h02 certK6_5_8_grp_3_ok
  have h04 := allChunksBTreeOk_append_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees (certK6_5_8_grp_0 ++ certK6_5_8_grp_1 ++ certK6_5_8_grp_2 ++ certK6_5_8_grp_3) certK6_5_8_grp_4 0 h03 certK6_5_8_grp_4_ok
  have h05 := allChunksBTreeOk_append_s18 6 3 3 1821 1000 certK6_5_8_uTree certK6_5_8_tblTrees (certK6_5_8_grp_0 ++ certK6_5_8_grp_1 ++ certK6_5_8_grp_2 ++ certK6_5_8_grp_3 ++ certK6_5_8_grp_4) certK6_5_8_grp_5 0 h04 certK6_5_8_grp_5_ok
  have hEq : certK6_5_8_chunks = certK6_5_8_grp_0 ++ certK6_5_8_grp_1 ++ certK6_5_8_grp_2 ++ certK6_5_8_grp_3 ++ certK6_5_8_grp_4 ++ certK6_5_8_grp_5 := rfl
  rw [hEq]
  exact h05

/-- **`S18-KL-Obj0B-Thm2.1` (Compact `K = 6, d_max = 5, β_up = 5/8 = 0.6250` CW Validity)**. -/
theorem certK6_5_8_valid : isValidCW certK6_5_8 = true :=
  cw_valid_of_btree_chunks_s18 certK6_5_8 certK6_5_8_liftTable
    certK6_5_8_uTree certK6_5_8_tblTrees certK6_5_8_chunks
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hasLen_eq_s18 certK6_5_8.weights 486 certK6_5_8_weights_len_ok)
    certK6_5_8_weights_ok certK6_5_8_uTable_ok certK6_5_8_uMatch_ok
    rfl rfl certK6_5_8_tblMatch_ok rfl certK6_5_8_lift_ok rfl (by decide)
    certK6_5_8_all_chunks_ok

/-- **`S18-KL-Obj0B-Thm2.1` (Compact All-Scale Lower Bound at `β_up = 5/8 = 0.6250 > 3/5 = 0.60`)**. -/
theorem upward_macro_tree_B1_K6_5_8_lower_bound {n_div : Nat} (hdiv : InEDiv n_div) :
    ∃ m0 c_num c_den : Nat, 3 ≤ m0 ∧ 1 ≤ c_num ∧ 1 ≤ c_den ∧
      ∀ Y x : Nat, m0 ≤ Y → 3 * Y ≤ 2 * x →
        ∃ xs : List Nat, xs.Nodup ∧ (∀ n ∈ xs, NeverBelowY Y n ∧ 1 ≤ n ∧ n ≤ x) ∧
          c_num * x ^ 5 ≤ c_den * xs.length ^ 8 * Y ^ 5 :=
  upward_macro_tree_of_cw_cert_s18 certK6_5_8 certK6_5_8_valid rfl rfl rfl hdiv

/-- **`S18-KL-Obj0B-Thm2.1` (Compact All-Scale `E_div = ∅` Reduction at `5/8 = 0.6250`)**. -/
theorem eDiv_empty_of_sparse_A_Y_B1_K6_5_8 (f : Nat → Nat)
    (hf_inf : ∀ M : Nat, ∃ X0 : Nat, ∀ x : Nat, X0 ≤ x → M ≤ f x)
    (hf_ceil : ∃ X1 : Nat, ∀ x : Nat, X1 ≤ x → 3 * f x ≤ 2 * x)
    (hf_sparse : ∀ c_num c_den : Nat, 1 ≤ c_num → 1 ≤ c_den →
      ∃ X2 : Nat, ∀ x : Nat, X2 ≤ x →
        ∀ xs : List Nat, xs.Nodup → (∀ n ∈ xs, NeverBelowY (f x) n ∧ 1 ≤ n ∧ n ≤ x) →
          c_den * xs.length ^ 8 * (f x) ^ 5 < c_num * x ^ 5) :
    EDivEmpty :=
  eDiv_empty_of_sparse_A_Y_gen (p := 5) (q := 8) (C_scale := 3)
    (by decide) (by decide) (by decide) (fun _ hdiv => upward_macro_tree_B1_K6_5_8_lower_bound hdiv)
    f hf_inf hf_ceil hf_sparse

end CollatzResearch
