import CollatzResearch.CycleValleyStratificationAndSharpZeroRhinForcing

/-!
# Target R2: Arbitrary-`m` True Unimodal (`P_exp = 1`) Cycle Non-Existence under `1.67 × 10^{12} ≤ x_min`

Pure `Init` Lean 4 formalization (zero `sorry`, zero `native_decide`, zero custom axioms,
explicit external hypothesis `Log23IrrationalityMeasure 14 458` where Rhin 1987 is used).

## Main Theorems

1. **Chain Normalization**:
   - `validChain_append_join`: joins two compatible `ValidChain` segments.
   - `validChain_rotate_to_unique_expansive`: rotates any `ValidChain` with
     `expansiveBlockCount = 1` so the unique expansive block sits at the head (hence is the
     global minimum `blockX`).
2. **High-Region Bound (`true_unimodal_len2_le_407_of_log23`)**:
   - Under `Log23IrrationalityMeasure 14 458` (with no `x_min` threshold), any `P_exp = 1`
     closed cycle satisfies `len2 (blockX b0) ≤ 407`.
     Proved by a 3-region bootstrap:
     - H3 (`4096 ≤ L`): adaptive Rhin coldness (`cycle_contractive_and_step_bounds_of_log23`)
       + `single_hot_block_baker_bound` vs `2^636 * L^238 < 2^(L-1)`.
     - H2 (`510 ≤ L ≤ 4095`): `farey_milestone_47468` (`c = 59362`) + `17*C < 7*a*S`
       + `single_hot_block_baker_bound 59362`.
     - H1 (`408 ≤ L ≤ 509`): `farey_milestone_971` (`c = 978`) + `5*b.r ≤ 8*L` + `17*C < 7*a*S`
       + `single_hot_block_baker_bound 978`.
3. **Unconditional Mid-Region Exclusion (`no_true_unimodal_cycle_mid_unconditional`)**:
   - Zero Rhin: if `1670000000000 ≤ blockX b0` and `len2 (blockX b0) ≤ 817`, `P_exp = 1` is impossible
     (Mid-high `62 ≤ L ≤ 817` via `cycle_987M_zero_rhin_sharp_1246_and_multipeak_master`,
      Mid-low `L ≤ 61` via `farey_milestone_971` `17*C < 7*a*S` vs `eliahou_1993_exact_positive_cone_2pow40`).
4. **Master R2 Theorems (`Log23IrrationalityMeasure 14 458` + `1.67 × 10^{12} ≤ x_min`)**:
   - `no_true_unimodal_cycle_ge_1670G_of_log23` (`ValidChain` form with `hmin`).
   - `no_true_unimodal_cycle_ge_1670G_unrotated_of_log23` (`ValidChain` form without `hmin`).
   - `iterT_cycle_ge_1670G_expansiveBlockCount_ge_two` (iterative-map form via `iterT_min_cycle_to_validChain`).
-/

namespace CollatzResearch

/-! ## Section 1: Pure `Nat` Helpers and `ValidChain` Rotation / Splitting -/

private theorem nat_pow_add_one_mul_sub_le_r2 (a j : Nat) (hj : j ≤ a) :
    (a + 1) ^ j * (a - j) ≤ a ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_le : j ≤ a := by omega
    have hih := ih hj_le
    let d := a - (j + 1)
    have hd_eq : a - j = d + 1 := by dsimp [d]; omega
    have hstep : (a + 1) * d + (j + 1) = a * (a - j) := by
      rw [hd_eq, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      dsimp [d]
      omega
    have hmul_le : (a + 1) * d ≤ a * (a - j) := by omega
    have h1 : (a + 1) ^ (j + 1) * (a - (j + 1)) = (a + 1) ^ j * ((a + 1) * d) := by
      rw [Nat.pow_succ (a + 1) j, Nat.mul_assoc]
    have h2 : (a + 1) ^ j * ((a + 1) * d) ≤ (a + 1) ^ j * (a * (a - j)) :=
      Nat.mul_le_mul_left ((a + 1) ^ j) hmul_le
    have h3 : (a + 1) ^ j * (a * (a - j)) = a * ((a + 1) ^ j * (a - j)) := by ac_rfl
    have h4 : a * ((a + 1) ^ j * (a - j)) ≤ a * a ^ (j + 1) :=
      Nat.mul_le_mul_left a hih
    have h5 : a * a ^ (j + 1) = a ^ (j + 1 + 1) := by
      rw [Nat.pow_succ a (j + 1)]; ac_rfl
    rw [h1]
    exact Nat.le_trans h2 (by rw [h3, ← h5]; exact h4)

private theorem pow_add_one_le_two_mul_pow_r2 {L j : Nat} (hj : 1 ≤ j) (h2j : 2 * j ≤ L) :
    (L + 1) ^ j ≤ 2 * L ^ j := by
  have hbern := nat_pow_add_one_mul_sub_le_r2 L j (by omega)
  have hL_le : L ≤ 2 * (L - j) := by omega
  have h1 : (L + 1) ^ j * L ≤ (L + 1) ^ j * (2 * (L - j)) :=
    Nat.mul_le_mul_left _ hL_le
  have h2 : (L + 1) ^ j * (2 * (L - j)) = 2 * ((L + 1) ^ j * (L - j)) := by ac_rfl
  have h3 : 2 * ((L + 1) ^ j * (L - j)) ≤ 2 * L ^ (j + 1) :=
    Nat.mul_le_mul_left 2 hbern
  have h4 : 2 * L ^ (j + 1) = (2 * L ^ j) * L := by
    rw [Nat.pow_succ]; ac_rfl
  have hcomb : L * (L + 1) ^ j ≤ L * (2 * L ^ j) := by
    rw [Nat.mul_comm L ((L + 1) ^ j), Nat.mul_comm L (2 * L ^ j)]
    omega
  exact Nat.le_of_mul_le_mul_left hcomb (by omega)

private theorem sumR_le_len_mul_max_r2 (M : Nat) :
    ∀ bs : List Block, (∀ b ∈ bs, b.r ≤ M) → sumR bs ≤ bs.length * M := by
  intro bs
  induction bs with
  | nil => intro _; simp [sumR]
  | cons b rest ih =>
    intro hall
    have hb := hall b (List.mem_cons_self _ _)
    have hrec := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [sumR, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem blockX_pos_of_pos {b : Block} (hb : 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) :
    1 ≤ blockX b := by
  dsimp only [blockX]
  have h2p : 2 ≤ 2 ^ b.r := by
    have : 2 ^ 1 ≤ 2 ^ b.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb.1
    simpa using this
  have hm : 2 * 1 ≤ 2 ^ b.r * b.u := Nat.mul_le_mul h2p hb.2.2
  omega

/-- Join two compatible `ValidChain` segments into a single `ValidChain`. -/
theorem validChain_append_join :
    ∀ (as bs : List Block) (a b : Block) (r_end u_end : Nat),
      ValidChain (a :: as) b.r b.u →
      ValidChain (b :: bs) r_end u_end →
      ValidChain ((a :: as) ++ (b :: bs)) r_end u_end := by
  intro as
  induction as with
  | nil =>
    intro bs a b r_end u_end ha hb
    rcases ha with ⟨he, htr⟩
    exact ⟨he, htr, hb⟩
  | cons a1 prest ih =>
    intro bs a b r_end u_end ha hb
    rcases ha with ⟨he, htr, hrest⟩
    exact ⟨he, htr, ih bs a1 b r_end u_end hrest hb⟩

private theorem sumR_append_r2 (xs ys : List Block) :
    sumR (xs ++ ys) = sumR xs + sumR ys := by
  induction xs with
  | nil => simp [sumR]
  | cons x rest ih =>
    change x.r + sumR (rest ++ ys) = (x.r + sumR rest) + sumR ys
    rw [ih]; omega

private theorem sumRE_append_r2 (xs ys : List Block) :
    sumRE (xs ++ ys) = sumRE xs + sumRE ys := by
  induction xs with
  | nil => simp [sumRE]
  | cons x rest ih =>
    change (x.r + x.e) + sumRE (rest ++ ys) = ((x.r + x.e) + sumRE rest) + sumRE ys
    rw [ih]; omega

private theorem expSumR_append_r2 (xs ys : List Block) :
    expSumR (xs ++ ys) = expSumR xs + expSumR ys := by
  induction xs with
  | nil => simp [expSumR]
  | cons x rest ih =>
    change (if 2 ^ (x.r + x.e) < 3 ^ x.r then x.r else 0) + expSumR (rest ++ ys) =
      ((if 2 ^ (x.r + x.e) < 3 ^ x.r then x.r else 0) + expSumR rest) + expSumR ys
    rw [ih]; omega

private theorem expansiveBlockCount_append_r2 (xs ys : List Block) :
    expansiveBlockCount (xs ++ ys) = expansiveBlockCount xs + expansiveBlockCount ys := by
  induction xs with
  | nil => simp [expansiveBlockCount]
  | cons x rest ih =>
    change (if 2 ^ (x.r + x.e) < 3 ^ x.r then 1 else 0) + expansiveBlockCount (rest ++ ys) =
      ((if 2 ^ (x.r + x.e) < 3 ^ x.r then 1 else 0) + expansiveBlockCount rest) + expansiveBlockCount ys
    rw [ih]; omega

private theorem expSumR_eq_zero_of_expCount_eq_zero :
    ∀ bs : List Block, expansiveBlockCount bs = 0 → expSumR bs = 0 := by
  intro bs
  induction bs with
  | nil => intro _; rfl
  | cons b rest ih =>
    intro hz
    simp only [expansiveBlockCount] at hz
    simp only [expSumR]
    by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
    · simp only [hexp, ↓reduceIte] at hz
      omega
    · simp only [hexp, ↓reduceIte, Nat.zero_add] at hz ⊢
      exact ih hz

private theorem not_exp_of_expCount_eq_zero :
    ∀ bs : List Block, expansiveBlockCount bs = 0 →
      ∀ b ∈ bs, ¬ (2 ^ (b.r + b.e) < 3 ^ b.r) := by
  intro bs
  induction bs with
  | nil => intro _ _ hb; cases hb
  | cons x xs ih =>
    intro hz b hb
    simp only [expansiveBlockCount] at hz
    by_cases hexp : 2 ^ (x.r + x.e) < 3 ^ x.r
    · simp only [hexp, ↓reduceIte] at hz
      omega
    · simp only [hexp, ↓reduceIte, Nat.zero_add] at hz
      cases hb with
      | head => exact hexp
      | tail _ hmem => exact ih hz b hmem

private theorem list_split_unique_expansive :
    ∀ l : List Block, expansiveBlockCount l = 1 →
      ∃ (pref : List Block) (b_exp : Block) (suff : List Block),
        l = pref ++ (b_exp :: suff) ∧
        2 ^ (b_exp.r + b_exp.e) < 3 ^ b_exp.r ∧
        (∀ b ∈ pref, ¬ (2 ^ (b.r + b.e) < 3 ^ b.r)) ∧
        (∀ b ∈ suff, ¬ (2 ^ (b.r + b.e) < 3 ^ b.r)) := by
  intro l
  induction l with
  | nil =>
    intro h
    simp [expansiveBlockCount] at h
  | cons x xs ih =>
    intro h
    simp only [expansiveBlockCount] at h
    by_cases hexp : 2 ^ (x.r + x.e) < 3 ^ x.r
    · simp only [hexp, ↓reduceIte] at h
      have hxs0 : expansiveBlockCount xs = 0 := by omega
      exact ⟨[], x, xs, rfl, hexp, (fun _ hb => by cases hb), not_exp_of_expCount_eq_zero xs hxs0⟩
    · simp only [hexp, ↓reduceIte, Nat.zero_add] at h
      rcases ih h with ⟨pref, b_exp, suff, heq, hexp_b, hpref, hsuff⟩
      refine ⟨x :: pref, b_exp, suff, by rw [heq]; rfl, hexp_b, ?_, hsuff⟩
      intro b hb
      cases hb with
      | head => exact hexp
      | tail _ hmem => exact hpref b hmem

/-- Rotate any closed `ValidChain` with `expansiveBlockCount = 1` so that the unique
    expansive block sits at the head (hence is the minimum `blockX` element). -/
theorem validChain_rotate_to_unique_expansive (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hP1 : expansiveBlockCount (b0 :: bs) = 1) :
    ∃ (b_exp : Block) (rest : List Block),
      ValidChain (b_exp :: rest) b_exp.r b_exp.u ∧
      (∀ b ∈ b_exp :: rest, b ∈ b0 :: bs) ∧
      (∀ b ∈ b0 :: bs, b ∈ b_exp :: rest) ∧
      (∀ b ∈ b_exp :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
      2 ^ (b_exp.r + b_exp.e) < 3 ^ b_exp.r ∧
      (∀ b ∈ rest, 3 ^ b.r < 2 ^ (b.r + b.e)) ∧
      expansiveBlockCount (b_exp :: rest) = 1 ∧
      expSumR (b_exp :: rest) = b_exp.r ∧
      sumR (b_exp :: rest) = sumR (b0 :: bs) ∧
      sumRE (b_exp :: rest) = sumRE (b0 :: bs) ∧
      (∀ b ∈ b_exp :: rest, blockX b_exp ≤ blockX b) := by
  rcases list_split_unique_expansive (b0 :: bs) hP1 with
    ⟨pref, b_exp, suff, heq_list, hexp_b, hpref_not, hsuff_not⟩
  cases pref with
  | nil =>
    simp only [List.nil_append] at heq_list
    rcases heq_list with ⟨rfl, rfl⟩
    have htail_con : ∀ b ∈ bs, 3 ^ b.r < 2 ^ (b.r + b.e) := by
      intro b hb
      have hbr := (hpos b (List.mem_cons_of_mem _ hb)).1
      have hne := pow2_ne_pow3_of_pos (e := b.e) hbr
      have hnot := hsuff_not b hb
      omega
    have hP1' : expansiveBlockCount (b0 :: bs) = 1 := hP1
    have hexpSum : expSumR (b0 :: bs) = b0.r := by
      have hs0 : expSumR bs = 0 := by
        apply expSumR_eq_zero_of_expCount_eq_zero
        simp only [expansiveBlockCount, hexp_b, ↓reduceIte] at hP1'
        omega
      simp only [expSumR, hexp_b, ↓reduceIte, hs0, Nat.add_zero]
    have hmin_head := single_expansive_block_min_at_head b0 bs hpos hcyc htail_con
    exact ⟨b0, bs, hcyc, (fun b hb => hb), (fun b hb => hb), hpos,
      hexp_b, htail_con, hP1', hexpSum, rfl, rfl, hmin_head⟩
  | cons p0 ptail =>
    simp only [List.cons_append] at heq_list
    injection heq_list with hp0 hbs_eq
    subst hp0
    have hcyc_split : ValidChain ((b0 :: ptail) ++ (b_exp :: suff)) b0.r b0.u := by
      simpa [hbs_eq] using hcyc
    rcases validChain_append_split ptail b0 b_exp suff b0.r b0.u hcyc_split with
      ⟨hpref_vc, hsuff_vc, _, _⟩
    have hrot_vc : ValidChain (b_exp :: (suff ++ (b0 :: ptail))) b_exp.r b_exp.u := by
      simpa [List.cons_append] using
        validChain_append_join suff ptail b_exp b0 b_exp.r b_exp.u hsuff_vc hpref_vc
    let rest := suff ++ (b0 :: ptail)
    have hmem_to : ∀ b ∈ b_exp :: rest, b ∈ b0 :: bs := by
      intro b hb
      rw [hbs_eq]
      cases hb with
      | head =>
        exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_cons_self _ _)))
      | tail _ hmem =>
        rcases List.mem_append.mp hmem with hs | hp
        · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hs)))
        · cases hp with
          | head => exact List.mem_cons_self _ _
          | tail _ hpt => exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hpt))
    have hmem_from : ∀ b ∈ b0 :: bs, b ∈ b_exp :: rest := by
      intro b hb
      rw [hbs_eq] at hb
      cases hb with
      | head =>
        exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_cons_self _ _)))
      | tail _ hmem =>
        rcases List.mem_append.mp hmem with hpt | hbe
        · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hpt)))
        · cases hbe with
          | head => exact List.mem_cons_self _ _
          | tail _ hs => exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hs))
    have hpos' : ∀ b ∈ b_exp :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u :=
      fun b hb => hpos b (hmem_to b hb)
    have htail_con : ∀ b ∈ rest, 3 ^ b.r < 2 ^ (b.r + b.e) := by
      intro b hb
      have hbr := (hpos' b (List.mem_cons_of_mem _ hb)).1
      have hne := pow2_ne_pow3_of_pos (e := b.e) hbr
      have hnot : ¬ (2 ^ (b.r + b.e) < 3 ^ b.r) := by
        rcases List.mem_append.mp hb with hs | hp
        · exact hsuff_not b hs
        · exact hpref_not b hp
      omega
    have hP1' : expansiveBlockCount (b_exp :: rest) = 1 := by
      have hsplit_eq : (b0 :: bs) = (b0 :: ptail) ++ (b_exp :: suff) := by
        rw [hbs_eq]; rfl
      have hrot_eq : (b_exp :: rest) = (b_exp :: suff) ++ (b0 :: ptail) := by
        simp [rest, List.cons_append]
      rw [hrot_eq, expansiveBlockCount_append_r2, Nat.add_comm]
      rw [← expansiveBlockCount_append_r2, ← hsplit_eq]
      exact hP1
    have hexpSum : expSumR (b_exp :: rest) = b_exp.r := by
      have hcon_zero : ∀ l : List Block, (∀ b ∈ l, 3 ^ b.r < 2 ^ (b.r + b.e)) → expSumR l = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ihx =>
          have hxc := hl x (List.mem_cons_self _ _)
          have hnot : ¬ (2 ^ (x.r + x.e) < 3 ^ x.r) := by omega
          simp only [expSumR, hnot, ↓reduceIte, Nat.zero_add]
          exact ihx (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      simp only [expSumR, hexp_b, ↓reduceIte, hcon_zero rest htail_con, Nat.add_zero]
    have hsumR_eq : sumR (b_exp :: rest) = sumR (b0 :: bs) := by
      have hsplit_eq : (b0 :: bs) = (b0 :: ptail) ++ (b_exp :: suff) := by
        rw [hbs_eq]; rfl
      have hrot_eq : (b_exp :: rest) = (b_exp :: suff) ++ (b0 :: ptail) := by
        simp [rest, List.cons_append]
      rw [hrot_eq, sumR_append_r2, Nat.add_comm, ← sumR_append_r2, ← hsplit_eq]
    have hsumRE_eq : sumRE (b_exp :: rest) = sumRE (b0 :: bs) := by
      have hsplit_eq : (b0 :: bs) = (b0 :: ptail) ++ (b_exp :: suff) := by
        rw [hbs_eq]; rfl
      have hrot_eq : (b_exp :: rest) = (b_exp :: suff) ++ (b0 :: ptail) := by
        simp [rest, List.cons_append]
      rw [hrot_eq, sumRE_append_r2, Nat.add_comm, ← sumRE_append_r2, ← hsplit_eq]
    have hmin_head := single_expansive_block_min_at_head b_exp rest hpos' hrot_vc htail_con
    exact ⟨b_exp, rest, hrot_vc, hmem_to, hmem_from, hpos',
      hexp_b, htail_con, hP1', hexpSum, hsumR_eq, hsumRE_eq, hmin_head⟩

/-! ## Section 2: Sharp `5 * b.r ≤ 8 * len2 (blockX b0)` Bound for `P_exp = 1` -/

private theorem five_mul_r_le_of_pow5_le_pow2_r2 {b : Block} {E : Nat}
    (hu : 1 ≤ b.u) (hle : (blockX b + 1) ^ 5 ≤ 2 ^ E) :
    5 * b.r ≤ E := by
  have h2r_le : 2 ^ b.r ≤ blockX b + 1 := by
    dsimp only [blockX]
    have h1 : 1 ≤ 2 ^ b.r * b.u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    have h2 : 2 ^ b.r ≤ 2 ^ b.r * b.u := Nat.le_mul_of_pos_right _ hu
    omega
  have hpow5 : 2 ^ (5 * b.r) ≤ 2 ^ E := by
    have h1 := Nat.pow_le_pow_left h2r_le 5
    rw [← Nat.pow_mul 2 b.r 5, Nat.mul_comm b.r 5] at h1
    exact Nat.le_trans h1 hle
  rcases Nat.lt_or_ge (5 * b.r) (E + 1) with hok | hgt
  · omega
  · exfalso
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
    have hd : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [Nat.pow_succ]; ac_rfl
    have hpos : 1 ≤ 2 ^ E := Nat.pow_pos (by decide)
    omega

private theorem validChain_every_block_five_mul_r_le_aux :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ∀ b0 rest E, bs = b0 :: rest →
        (blockX b0 + 1) ^ 5 ≤ 2 ^ E →
        ∀ b ∈ bs, 5 * b.r ≤ 3 * expSumR bs + E := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hpos b0 rest' E heq hE
    cases heq
    have hb := hpos b (List.mem_cons_self _ _)
    have h5r : 5 * b.r ≤ E := five_mul_r_le_of_pow5_le_pow2_r2 hb.2.2 hE
    cases rest with
    | nil =>
      intro x hx
      cases hx with
      | head => omega
      | tail _ hnil => cases hnil
    | cons b1 tail =>
      rcases hvc with ⟨_, htr, hrest⟩
      have hb1 := hpos b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hxtr : 2 ^ (b.r + b.e) * blockX b1 = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) :=
        block_x_transition_eq hb.2.2 hb1.2.2 htr
      have hx1_pos : 1 ≤ blockX b1 := blockX_pos_of_pos hb1
      have hpos_tail : ∀ x ∈ b1 :: tail, 1 ≤ x.r ∧ 1 ≤ x.e ∧ 1 ≤ x.u :=
        fun x hx => hpos x (List.mem_cons_of_mem _ hx)
      by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
      · have hgrow := block_add_one_pow5_le hb.2.1 hx1_pos hxtr
        have hE1 : (blockX b1 + 1) ^ 5 ≤ 2 ^ (3 * b.r + E) := by
          rw [Nat.pow_add 2 (3 * b.r) E]
          exact Nat.le_trans hgrow (Nat.mul_le_mul_left (2 ^ (3 * b.r)) hE)
        have hrec := ih r_end u_end hrest hr_end hu_end hpos_tail b1 tail (3 * b.r + E) rfl hE1
        have hexpR : expSumR (b :: b1 :: tail) = b.r + expSumR (b1 :: tail) := by
          simp only [expSumR, hexp, ↓reduceIte]
        rw [hexpR]
        intro x hx
        cases hx with
        | head => omega
        | tail _ hmem =>
          have hx_le := hrec x hmem
          omega
      · have hne := pow2_ne_pow3_of_pos (e := b.e) hb.1
        have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by omega
        have hle := contractive_block_nonincreasing hb.1 hcon hxtr
        have hE1 : (blockX b1 + 1) ^ 5 ≤ 2 ^ E :=
          Nat.le_trans (Nat.pow_le_pow_left (by omega : blockX b1 + 1 ≤ blockX b + 1) 5) hE
        have hrec := ih r_end u_end hrest hr_end hu_end hpos_tail b1 tail E rfl hE1
        have hexpR : expSumR (b :: b1 :: tail) = expSumR (b1 :: tail) := by
          simp only [expSumR, hexp, ↓reduceIte, Nat.zero_add]
        rw [hexpR]
        intro x hx
        cases hx with
        | head => omega
        | tail _ hmem => exact hrec x hmem

private theorem unimodal_expSumR_and_five_mul_r_le (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hP1 : expansiveBlockCount (b0 :: bs) = 1) :
    expSumR (b0 :: bs) ≤ len2 (blockX b0) ∧
    (∀ b ∈ b0 :: bs, 5 * b.r ≤ 8 * len2 (blockX b0)) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := blockX_pos_of_pos hb0
  have hlt := (pow2_len2_bounds hx0_pos).2.2
  have hE : (blockX b0 + 1) ^ 5 ≤ 2 ^ (5 * len2 (blockX b0)) := by
    have h1 := Nat.pow_le_pow_left (by omega : blockX b0 + 1 ≤ 2 ^ len2 (blockX b0)) 5
    rwa [← Nat.pow_mul 2 (len2 (blockX b0)) 5, Nat.mul_comm (len2 (blockX b0)) 5] at h1
  have h5r := validChain_every_block_five_mul_r_le_aux (b0 :: bs) b0.r b0.u
    hcyc hb0.1 hb0.2.2 hpos b0 bs (5 * len2 (blockX b0)) rfl hE
  have h85 := cycle_expSumR_sharp_pow85_bound b0 bs hpos hcyc
  rw [hP1, Nat.pow_one, Nat.pow_one] at h85
  have hSexp_le : expSumR (b0 :: bs) ≤ len2 (blockX b0) := by omega
  refine ⟨hSexp_le, fun b hb => ?_⟩
  have h5b := h5r b hb
  omega

/-! ## Section 3: High Region (`408 ≤ len2 x_min`) under `Log23IrrationalityMeasure 14 458` -/

private theorem pow2_lt_pow2_of_lt_r2 {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have h2 : 2 ^ a < 2 ^ (a + 1) := by
    have hpos : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) (Nat.le_of_eq (Nat.two_mul (2 ^ a)).symm)
  exact Nat.lt_of_lt_of_le h2 h1

private theorem pow2_step_of_pow238 (C k : Nat) (hk : 476 ≤ k)
    (ih : C * k ^ 238 < 2 ^ (k - 1)) :
    C * (k + 1) ^ 238 < 2 ^ ((k + 1) - 1) := by
  have hstep : (k + 1) ^ 238 ≤ 2 * k ^ 238 :=
    pow_add_one_le_two_mul_pow_r2 (by decide) (by omega)
  have hmul : C * (k + 1) ^ 238 ≤ 2 * (C * k ^ 238) := by
    have hm := Nat.mul_le_mul_left C hstep
    have ha : C * (2 * k ^ 238) = 2 * (C * k ^ 238) := by ac_rfl
    omega
  have hk1 : (k + 1) - 1 = (k - 1) + 1 := by omega
  have hpow_eq : 2 ^ ((k + 1) - 1) = 2 * 2 ^ (k - 1) := by
    rw [hk1, Nat.pow_succ, Nat.mul_comm]
  rw [hpow_eq]
  omega

private theorem pow2_step_of_pow14 (C k : Nat) (hk : 28 ≤ k)
    (ih : C * k ^ 14 < 2 ^ (k - 1)) :
    C * (k + 1) ^ 14 < 2 ^ ((k + 1) - 1) := by
  have hstep : (k + 1) ^ 14 ≤ 2 * k ^ 14 :=
    pow_add_one_le_two_mul_pow_r2 (by decide) (by omega)
  have hmul : C * (k + 1) ^ 14 ≤ 2 * (C * k ^ 14) := by
    have hm := Nat.mul_le_mul_left C hstep
    have ha : C * (2 * k ^ 14) = 2 * (C * k ^ 14) := by ac_rfl
    omega
  have hk1 : (k + 1) - 1 = (k - 1) + 1 := by omega
  have hpow_eq : 2 ^ ((k + 1) - 1) = 2 * 2 ^ (k - 1) := by
    rw [hk1, Nat.pow_succ, Nat.mul_comm]
  rw [hpow_eq]
  omega

private theorem pow2_add_mul_powL (e1 e2 e3 u v L : Nat) :
    (2 ^ e1 * L ^ u) * 2 ^ e2 * (2 ^ e3 * L ^ v) = 2 ^ (e1 + e2 + e3) * L ^ (u + v) := by
  have halg : ∀ a b c x y : Nat, (a * x) * b * (c * y) = (a * b * c) * (x * y) := by
    intro a b c x y; ac_rfl
  rw [halg, ← Nat.pow_add 2 e1 e2, ← Nat.pow_add 2 (e1 + e2) e3, ← Nat.pow_add L u v]

private theorem pow2_add_self_mul (e u L : Nat) :
    2 ^ e * L ^ u + 2 ^ e * L ^ u = 2 ^ (e + 1) * L ^ u := by
  have htwo : ∀ x : Nat, x + x = 2 * x := fun x => by omega
  rw [htwo (2 ^ e * L ^ u), ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ e), ← Nat.pow_succ 2 e]

private theorem baker_step_of_pow28 (B C k : Nat) (hk : 56 ≤ k)
    (ih : B + C * k ^ 28 < 2 ^ (k - 1)) :
    B + C * (k + 1) ^ 28 < 2 ^ ((k + 1) - 1) := by
  have hstep : (k + 1) ^ 28 ≤ 2 * k ^ 28 :=
    pow_add_one_le_two_mul_pow_r2 (by decide) (by omega)
  have hmul : C * (k + 1) ^ 28 ≤ 2 * (C * k ^ 28) := by
    have hm := Nat.mul_le_mul_left C hstep
    have ha : C * (2 * k ^ 28) = 2 * (C * k ^ 28) := by ac_rfl
    omega
  have hk1 : (k + 1) - 1 = (k - 1) + 1 := by omega
  have hpow : 2 ^ ((k + 1) - 1) = 2 * 2 ^ (k - 1) := by
    rw [hk1, Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  omega

private theorem nat_le_ind_r2 {P : Nat → Prop} (base : Nat)
    (hbase : P base) (hstep : ∀ k, base ≤ k → P k → P (k + 1)) :
    ∀ L : Nat, base ≤ L → P L := by
  intro L hL
  have hd : ∀ d : Nat, P (base + d) := by
    intro d
    induction d with
    | zero => exact (Nat.add_zero base).symm ▸ hbase
    | succ d ih =>
      rw [← Nat.add_assoc]
      exact hstep (base + d) (by omega) ih
  have h := hd (L - base)
  rwa [Nat.add_sub_cancel' hL] at h

set_option exponentiation.threshold 5000 in
private theorem pow2_636_mul_pow_238_lt_pow2_sub_one :
    ∀ L : Nat, 4096 ≤ L → 2 ^ 636 * L ^ 238 < 2 ^ (L - 1) := by
  apply nat_le_ind_r2 (P := fun L => 2 ^ 636 * L ^ 238 < 2 ^ (L - 1)) 4096
  · have h4096 : (4096 : Nat) = 2 ^ 12 := rfl
    rw [h4096, ← Nat.pow_mul 2 12 238, ← Nat.pow_add 2 636 (12 * 238)]
    exact pow2_lt_pow2_of_lt_r2 (by decide : 636 + 12 * 238 < 4096 - 1)
  · intro k hk ih
    exact pow2_step_of_pow238 (2 ^ 636) k (by omega) ih

private theorem baker_h2_domination :
    ∀ L : Nat, 510 ≤ L → 59362 + 59363 * 458 * (97776 * L ^ 2) ^ 14 < 2 ^ (L - 1) := by
  apply nat_le_ind_r2 (P := fun L => 59362 + 59363 * 458 * (97776 * L ^ 2) ^ 14 < 2 ^ (L - 1)) 510
  · have hbase : 59362 + 59363 * 458 * (97776 * 510 ^ 2) ^ 14 < 2 ^ 250 * 2 ^ 250 * 2 ^ 9 := by
      decide
    rw [← Nat.pow_add 2 250 250, ← Nat.pow_add 2 (250 + 250) 9,
        show (250 + 250 + 9 : Nat) = 510 - 1 from rfl] at hbase
    exact hbase
  · intro k hk ih
    have hpow_rewrite : ∀ n : Nat, (97776 * n ^ 2) ^ 14 = 97776 ^ 14 * n ^ 28 := by
      intro n
      rw [Nat.mul_pow, ← Nat.pow_mul n 2 14]
    rw [hpow_rewrite (k + 1), ← Nat.mul_assoc]
    rw [hpow_rewrite k, ← Nat.mul_assoc] at ih
    exact baker_step_of_pow28 59362 (59363 * 458 * 97776 ^ 14) k (by omega) ih

private theorem baker_h1_domination :
    ∀ L : Nat, 408 ≤ L → 978 + 979 * 458 * (1293 * L ^ 2) ^ 14 < 2 ^ (L - 1) := by
  apply nat_le_ind_r2 (P := fun L => 978 + 979 * 458 * (1293 * L ^ 2) ^ 14 < 2 ^ (L - 1)) 408
  · have hbase : 978 + 979 * 458 * (1293 * 408 ^ 2) ^ 14 < 2 ^ 207 * 2 ^ 200 := by
      decide
    rw [← Nat.pow_add 2 207 200, show (207 + 200 : Nat) = 408 - 1 from rfl] at hbase
    exact hbase
  · intro k hk ih
    have hpow_rewrite : ∀ n : Nat, (1293 * n ^ 2) ^ 14 = 1293 ^ 14 * n ^ 28 := by
      intro n
      rw [Nat.mul_pow, ← Nat.pow_mul n 2 14]
    rw [hpow_rewrite (k + 1), ← Nat.mul_assoc]
    rw [hpow_rewrite k, ← Nat.mul_assoc] at ih
    exact baker_step_of_pow28 978 (979 * 458 * 1293 ^ 14) k (by omega) ih

set_option exponentiation.threshold 5000 in
private theorem true_unimodal_len2_le_407_canonical_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (htail_con : ∀ b ∈ bs, 3 ^ b.r < 2 ^ (b.r + b.e))
    (hP1 : expansiveBlockCount (b0 :: bs) = 1) :
    len2 (blockX b0) ≤ 407 := by
  let L := len2 (blockX b0)
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := blockX_pos_of_pos hb0
  have hpow2_lo : 2 ^ (L - 1) ≤ blockX b0 := (pow2_len2_bounds hx0_pos).2.1
  have hSexp_and_5r := unimodal_expSumR_and_five_mul_r_le b0 bs hpos hcyc hP1
  have hSexp_le : expSumR (b0 :: bs) ≤ L := hSexp_and_5r.1
  have h5r_le : ∀ b ∈ b0 :: bs, 5 * b.r ≤ 8 * L := hSexp_and_5r.2
  have hlen_split := contractiveBlockCount_add_expansiveBlockCount (b0 :: bs) (fun b hb => (hpos b hb).1)
  have hsumRE_2 : sumRE (b0 :: bs) ≤ 2 * sumR (b0 :: bs) := cycle_sumRE_le_two_mul_sumR b0 bs hpos hcyc
  rcases Nat.lt_or_ge L 408 with hok | h408
  · exact Nat.le_of_lt_succ hok
  · exfalso
    rcases Nat.lt_or_ge L 510 with h509 | h510
    · -- Subregion H1: 408 ≤ L ≤ 509 via farey_milestone_971 (c = 978)
      have hbr : ∀ b ∈ b0 :: bs, b.r < 971 := fun b hb => by
        have := h5r_le b hb
        omega
      have hxb_ge : 1000000 * 978 ≤ blockX b0 := by
        have hpow_30 : 2 ^ 30 ≤ blockX b0 :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 30 ≤ L - 1)) hpow2_lo
        have h1 : 1000000 * 978 ≤ 2 ^ 30 := by decide
        exact Nat.le_trans h1 hpow_30
      have hcon := cycle_farey_bounded_r_contractive_sharp_17_7 (M := 1000000) (a := 979)
        farey_milestone_971 (by decide) (by decide) (by decide) b0 bs hpos hcyc hmin hbr hxb_ge
      have hlen_le : (b0 :: bs).length ≤ 404 * L := by
        have h1 : 17 * contractiveBlockCount (b0 :: bs) < 7 * 979 * L := by
          have h2 := Nat.mul_le_mul_left (7 * 979) hSexp_le
          omega
        have h2 : 17 * (b0 :: bs).length ≤ 7 * 979 * L + 16 := by omega
        have h3 : 7 * 979 * L + 16 ≤ 17 * (404 * L) := by omega
        omega
      have h5sumR : 5 * sumR (b0 :: bs) ≤ (b0 :: bs).length * (8 * L) := by
        have hmul := Nat.mul_le_mul_left 5 (sumR_le_len_mul_max_r2 (8 * L / 5 + 1) (b0 :: bs) ?_)
        · -- Direct induction avoids division rounding loss:
          clear hmul
          have hind : ∀ l : List Block, (∀ b ∈ l, 5 * b.r ≤ 8 * L) → 5 * sumR l ≤ l.length * (8 * L) := by
            intro l
            induction l with
            | nil => intro _; simp [sumR]
            | cons x xs ihx =>
              intro hx
              have hx0 := hx x (List.mem_cons_self _ _)
              have hxs := ihx (fun y hy => hx y (List.mem_cons_of_mem _ hy))
              simp only [sumR, List.length_cons]
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
              omega
          exact hind (b0 :: bs) h5r_le
        · intro b hb; have := h5r_le b hb; omega
      have hsumRE_le : sumRE (b0 :: bs) ≤ 1293 * L ^ 2 := by
        have h1 : 5 * sumR (b0 :: bs) ≤ (404 * L) * (8 * L) :=
          Nat.le_trans h5sumR (Nat.mul_le_mul_right (8 * L) hlen_le)
        have h2 : (404 * L) * (8 * L) = 3232 * L ^ 2 := by
          rw [Nat.pow_two]; ac_rfl
        have h3 : 5 * sumRE (b0 :: bs) ≤ 2 * (5 * sumR (b0 :: bs)) := by omega
        have h4 : 2 * (3232 * L ^ 2) ≤ 5 * (1293 * L ^ 2) := by omega
        omega
      have htail_cold : ∀ b ∈ bs, IsColdBlock 978 b := fun b hb =>
        farey_contractive_is_cold (pU := 485) (qU := 306) (R := 971) (c := 978)
          farey_milestone_971.best farey_milestone_971.hmargin
          b (hpos b (List.mem_cons_of_mem _ hb)).1 (hbr b (List.mem_cons_of_mem _ hb)) (htail_con b hb)
      have hbaker := single_hot_block_baker_bound 978 b0 bs hlog hpos hcyc htail_cold
      have hpow14 : (sumRE (b0 :: bs)) ^ 14 ≤ (1293 * L ^ 2) ^ 14 :=
        Nat.pow_le_pow_left hsumRE_le 14
      have hrhs_le : 978 + (978 + 1) * 458 * (sumRE (b0 :: bs)) ^ 14 ≤
          978 + 979 * 458 * (1293 * L ^ 2) ^ 14 := by
        have hm := Nat.mul_le_mul_left (979 * 458) hpow14
        omega
      have hdom := baker_h1_domination L h408
      omega
    · rcases Nat.lt_or_ge L 4096 with h4095 | h4096
      · -- Subregion H2: 510 ≤ L ≤ 4095 via farey_milestone_47468 (c = 59362)
        have hrmax_all := cycle_every_block_r_le_expSumR_add_len2 b0 bs hpos hcyc
        have hbr : ∀ b ∈ b0 :: bs, b.r < 47468 := fun b hb => by
          have := hrmax_all b hb
          omega
        have hxb_ge : 1000000 * 59362 ≤ blockX b0 := by
          have hpow_36 : 2 ^ 36 ≤ blockX b0 :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 36 ≤ L - 1)) hpow2_lo
          have h1 : 1000000 * 59362 ≤ 2 ^ 36 := by decide
          exact Nat.le_trans h1 hpow_36
        have hcon := cycle_farey_bounded_r_contractive_sharp_17_7 (M := 1000000) (a := 59363)
          farey_milestone_47468 (by decide) (by decide) (by decide) b0 bs hpos hcyc hmin hbr hxb_ge
        have hlen_le : (b0 :: bs).length ≤ 24444 * L := by
          have h1 : 17 * contractiveBlockCount (b0 :: bs) < 7 * 59363 * L := by
            have h2 := Nat.mul_le_mul_left (7 * 59363) hSexp_le
            omega
          have h2 : 17 * (b0 :: bs).length ≤ 7 * 59363 * L + 16 := by omega
          have h3 : 7 * 59363 * L + 16 ≤ 17 * (24444 * L) := by omega
          omega
        have hsumR_le : sumR (b0 :: bs) ≤ (24444 * L) * (2 * L) := by
          have h1 := sumR_le_len_mul_max_r2 (2 * L) (b0 :: bs) (fun b hb => by
            have := hrmax_all b hb; omega)
          exact Nat.le_trans h1 (Nat.mul_le_mul_right (2 * L) hlen_le)
        have hsumRE_le : sumRE (b0 :: bs) ≤ 97776 * L ^ 2 := by
          have h1 : 2 * ((24444 * L) * (2 * L)) = 97776 * L ^ 2 := by
            rw [Nat.pow_two]; ac_rfl
          omega
        have htail_cold : ∀ b ∈ bs, IsColdBlock 59362 b := fun b hb =>
          farey_contractive_is_cold (pU := 24727) (qU := 15601) (R := 47468) (c := 59362)
            farey_milestone_47468.best farey_milestone_47468.hmargin
            b (hpos b (List.mem_cons_of_mem _ hb)).1 (hbr b (List.mem_cons_of_mem _ hb)) (htail_con b hb)
        have hbaker := single_hot_block_baker_bound 59362 b0 bs hlog hpos hcyc htail_cold
        have hpow14 : (sumRE (b0 :: bs)) ^ 14 ≤ (97776 * L ^ 2) ^ 14 :=
          Nat.pow_le_pow_left hsumRE_le 14
        have hrhs_le : 59362 + (59362 + 1) * 458 * (sumRE (b0 :: bs)) ^ 14 ≤
            59362 + 59363 * 458 * (97776 * L ^ 2) ^ 14 := by
          have hm := Nat.mul_le_mul_left (59363 * 458) hpow14
          omega
        have hdom := baker_h2_domination L h510
        omega
      · -- Subregion H3: 4096 ≤ L via adaptive Rhin D + single_hot_block_baker_bound
        let R_max := expSumR (b0 :: bs) + L
        let D := 458 * (2 * R_max) ^ 14 + 1
        have hL_pos : 1 ≤ L := by omega
        have hpowL14_pos : 1 ≤ L ^ 14 := Nat.pow_pos hL_pos
        have hpow2_28_L14_pos : 1 ≤ 2 ^ 28 * L ^ 14 := Nat.mul_pos (Nat.pow_pos (by decide)) hpowL14_pos
        have hRmax_le : R_max ≤ 2 * L := by dsimp only [R_max]; omega
        have h2R_le : 2 * R_max ≤ 2 ^ 2 * L := by
          have : 2 * (2 * L) = 2 ^ 2 * L := by
            rw [show (2 ^ 2 : Nat) = 4 by decide, ← Nat.mul_assoc]
          omega
        have h2R_pow14 : (2 * R_max) ^ 14 ≤ 2 ^ 28 * L ^ 14 := by
          have hp := Nat.pow_le_pow_left h2R_le 14
          rw [Nat.mul_pow (2 ^ 2) L 14, ← Nat.pow_mul 2 2 14] at hp
          exact hp
        have hD_le : D ≤ 2 ^ 37 * L ^ 14 := by
          dsimp only [D]
          have h1 : 458 * (2 * R_max) ^ 14 ≤ 458 * (2 ^ 28 * L ^ 14) :=
            Nat.mul_le_mul_left 458 h2R_pow14
          have h2 : 458 * (2 ^ 28 * L ^ 14) + 1 ≤ 459 * (2 ^ 28 * L ^ 14) := by omega
          have h3 : 459 * (2 ^ 28 * L ^ 14) ≤ 2 ^ 9 * (2 ^ 28 * L ^ 14) :=
            Nat.mul_le_mul_right _ (by decide : 459 ≤ 2 ^ 9)
          have h4 : 2 ^ 9 * (2 ^ 28 * L ^ 14) = 2 ^ 37 * L ^ 14 := by
            rw [← Nat.mul_assoc, ← Nat.pow_add 2 9 28]
          omega
        have hdom_4096 := pow2_636_mul_pow_238_lt_pow2_sub_one L h4096
        have hpowL_mono : L ^ 14 ≤ L ^ 238 := Nat.pow_le_pow_right hL_pos (by decide)
        have h2D_le : 2 * D ≤ 2 ^ 38 * L ^ 14 := by
          have h1 : 2 * D ≤ 2 * (2 ^ 37 * L ^ 14) := Nat.mul_le_mul_left 2 hD_le
          have h2 : 2 * (2 ^ 37 * L ^ 14) = 2 ^ 38 * L ^ 14 := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ 37), ← Nat.pow_succ 2 37]
          omega
        have h2D_lt_dom : 2 * D < 2 ^ (L - 1) := by
          have h1 : 2 ^ 38 * L ^ 14 ≤ 2 ^ 636 * L ^ 238 :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)) hpowL_mono
          exact Nat.lt_of_le_of_lt (Nat.le_trans h2D_le h1) hdom_4096
        have hge2D : 2 * D ≤ blockX b0 := Nat.le_trans (Nat.le_of_lt h2D_lt_dom) hpow2_lo
        have hstep_bounds := cycle_contractive_and_step_bounds_of_log23 hlog b0 bs hpos hcyc hmin hge2D
        have h2D2_le : 2 * D + 2 ≤ 2 ^ 39 * L ^ 14 := by
          have h1 : 2 * D + 2 ≤ 2 ^ 38 * L ^ 14 + 2 := by omega
          have h2 : 2 ≤ 2 ^ 38 * L ^ 14 := by
            have : 1 ≤ 2 ^ 37 * L ^ 14 := Nat.mul_pos (Nat.pow_pos (by decide)) hpowL14_pos
            have : 2 ^ 38 * L ^ 14 = 2 * (2 ^ 37 * L ^ 14) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ 37), ← Nat.pow_succ 2 37]
            omega
          have h3 : 2 ^ 38 * L ^ 14 + 2 ^ 38 * L ^ 14 = 2 ^ 39 * L ^ 14 := by
            rw [Nat.pow_succ 2 38]; omega
          omega
        have hsumRE_le : sumRE (b0 :: bs) ≤ 2 ^ 42 * L ^ 16 := by
          have h1 : sumRE (b0 :: bs) ≤ 3 * (2 * D + 2) * expSumR (b0 :: bs) * R_max :=
            hstep_bounds.2.2.2.2.2
          have h2 : 3 * (2 * D + 2) * expSumR (b0 :: bs) * R_max ≤
              4 * (2 ^ 39 * L ^ 14) * L * (2 * L) := by
            have hm1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt (by decide : 3 < 4)) h2D2_le) hSexp_le
            exact Nat.mul_le_mul hm1 hRmax_le
          have h3 : 4 * (2 ^ 39 * L ^ 14) * L * (2 * L) = 2 ^ 42 * L ^ 16 := by
            have halg : ∀ a L : Nat, 4 * (a * L ^ 14) * L * (2 * L) = (4 * 2 * a) * (L ^ 14 * (L * L)) := by
              intro a L'; ac_rfl
            have hexpL : L ^ 14 * (L * L) = L ^ 16 := by
              rw [← Nat.mul_assoc, ← Nat.pow_succ L 14, ← Nat.pow_succ L 15]
            have hcoeff : 4 * 2 * 2 ^ 39 = 2 ^ 42 := by
              rw [show (4 * 2 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add 2 3 39]
            rw [halg, hexpL, hcoeff]
          exact Nat.le_trans h1 (h3 ▸ h2)
        have hrmax_all := cycle_every_block_r_le_expSumR_add_len2 b0 bs hpos hcyc
        have htail_cold : ∀ b ∈ bs, IsColdBlock D b := fun b hb =>
          (contractive_block_rhin_slope_and_dcold hlog
            (hpos b (List.mem_cons_of_mem _ hb)).1
            (hpos b (List.mem_cons_of_mem _ hb)).2.1
            (htail_con b hb)
            (hrmax_all b (List.mem_cons_of_mem _ hb))).2.1
        have hbaker := single_hot_block_baker_bound D b0 bs hlog hpos hcyc htail_cold
        have hpow_sumRE : (sumRE (b0 :: bs)) ^ 14 ≤ 2 ^ 588 * L ^ 224 := by
          have hp := Nat.pow_le_pow_left hsumRE_le 14
          rw [Nat.mul_pow (2 ^ 42) (L ^ 16) 14, ← Nat.pow_mul 2 42 14, ← Nat.pow_mul L 16 14,
              show (42 * 14 : Nat) = 588 from rfl, show (16 * 14 : Nat) = 224 from rfl] at hp
          exact hp
        have hD1_le : D + 1 ≤ 2 ^ 38 * L ^ 14 := by
          have : 1 ≤ 2 ^ 37 * L ^ 14 := Nat.mul_pos (Nat.pow_pos (by decide)) hpowL14_pos
          have : 2 ^ 38 * L ^ 14 = 2 * (2 ^ 37 * L ^ 14) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ 37), ← Nat.pow_succ 2 37]
          omega
        have hterm2 : (D + 1) * 458 * (sumRE (b0 :: bs)) ^ 14 ≤ 2 ^ 635 * L ^ 238 := by
          have hm := Nat.mul_le_mul (Nat.mul_le_mul hD1_le (by decide : 458 ≤ 2 ^ 9)) hpow_sumRE
          rw [pow2_add_mul_powL 38 9 588 14 224 L,
              show (38 + 9 + 588 : Nat) = 635 from rfl, show (14 + 224 : Nat) = 238 from rfl] at hm
          exact hm
        have hterm1 : D ≤ 2 ^ 635 * L ^ 238 := by
          have hm := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 37 ≤ 635)) hpowL_mono
          exact Nat.le_trans hD_le hm
        have htotal : D + (D + 1) * 458 * (sumRE (b0 :: bs)) ^ 14 ≤ 2 ^ 636 * L ^ 238 := by
          have hadd := pow2_add_self_mul 635 238 L
          rw [show (635 + 1 : Nat) = 636 from rfl] at hadd
          exact Nat.le_trans (Nat.add_le_add hterm1 hterm2) (Nat.le_of_eq hadd)
        have hlt_dom : blockX b0 < 2 ^ (L - 1) :=
          Nat.lt_trans (Nat.lt_of_lt_of_le hbaker htotal) hdom_4096
        exact Nat.not_le_of_gt hlt_dom hpow2_lo

/-- **High-Region Bound (`Log23IrrationalityMeasure 14 458`, no `x_min` lower bound)**:
    Any closed `ValidChain` with `expansiveBlockCount = 1` satisfies `len2 (blockX b0) ≤ 407`. -/
theorem true_unimodal_len2_le_407_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP1 : expansiveBlockCount (b0 :: bs) = 1) :
    len2 (blockX b0) ≤ 407 := by
  rcases validChain_rotate_to_unique_expansive b0 bs hpos hcyc hP1 with
    ⟨b_exp, rest, hvc', hmem_to, hmem_from, hpos', _, htail_con', hP1', _, _, _, hmin'⟩
  have hx_eq : blockX b_exp = blockX b0 := by
    have h1 := hmin b_exp (hmem_to b_exp (List.mem_cons_self _ _))
    have h2 := hmin' b0 (hmem_from b0 (List.mem_cons_self _ _))
    omega
  rw [← hx_eq]
  exact true_unimodal_len2_le_407_canonical_of_log23 hlog b_exp rest hpos' hvc' hmin' htail_con' hP1'

/-! ## Section 4: Unconditional Zero-Rhin Mid-Region Exclusion (`1.67e12 ≤ x_min`, `len2 ≤ 817`) -/

/-- **Unconditional Zero-Rhin Mid-Region Exclusion**:
    Without any Rhin/Baker irrationality measure, no closed `P_exp = 1` cycle can satisfy
    `1670000000000 ≤ blockX b0` and `len2 (blockX b0) ≤ 817`. -/
theorem no_true_unimodal_cycle_mid_unconditional
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP1 : expansiveBlockCount (b0 :: bs) = 1)
    (hxm : 1670000000000 ≤ blockX b0)
    (hL : len2 (blockX b0) ≤ 817) : False := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := blockX_pos_of_pos hb0
  rcases Nat.lt_or_ge (len2 (blockX b0)) 62 with hL61 | hL62
  · -- Mid-Low Region (len2 ≤ 61): Farey 971 sharp 17/7 vs Eliahou 1993 positive cone
    have hSexp_and_5r := unimodal_expSumR_and_five_mul_r_le b0 bs hpos hcyc hP1
    have hSexp_le : expSumR (b0 :: bs) ≤ 61 := by omega
    have hbr : ∀ b ∈ b0 :: bs, b.r ≤ 97 := fun b hb => by
      have := hSexp_and_5r.2 b hb
      omega
    have hbr_lt : ∀ b ∈ b0 :: bs, b.r < 971 := fun b hb => by
      have := hbr b hb
      omega
    have hcon := cycle_farey_bounded_r_contractive_sharp_17_7 (M := 1000000) (a := 979)
      farey_milestone_971 (by decide) (by decide) (by decide) b0 bs hpos hcyc hmin hbr_lt (by omega)
    have hlen_split := contractiveBlockCount_add_expansiveBlockCount (b0 :: bs) (fun b hb => (hpos b hb).1)
    have hC_le : contractiveBlockCount (b0 :: bs) ≤ 24590 := by
      have h1 : 17 * contractiveBlockCount (b0 :: bs) < 7 * 979 * 61 := by
        have hm := Nat.mul_le_mul_left (7 * 979) hSexp_le
        omega
      omega
    have hlen_le : (b0 :: bs).length ≤ 24591 := by omega
    have hsumR_le : sumR (b0 :: bs) ≤ 2385327 := by
      have h1 := sumR_le_len_mul_max_r2 97 (b0 :: bs) hbr
      have h2 := Nat.mul_le_mul_right 97 hlen_le
      omega
    have hio := validChain_iterT_and_oddCount bs b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
    have hS1 : 1 ≤ oddCount (sumRE (b0 :: bs)) (blockX b0) := by
      rw [hio.2]; simp only [sumR]; omega
    have hall_min : ∀ j < sumRE (b0 :: bs), blockX b0 ≤ iterT j (blockX b0) :=
      fun j _ => cycle_blockX_min_all_iterT b0 bs hpos hcyc hmin j
    have hcone := eliahou_1993_exact_positive_cone_2pow40 hio.1 hS1 (by omega) hall_min
    have h10M : 10781274 ≤ sumR (b0 :: bs) := by
      rw [← hio.2]; exact hcone.2.2.2.1
    omega
  · -- Mid-High Region (62 ≤ len2 ≤ 817): Module 48 zero-Rhin 987M master
    have h61_pow : 2 ^ 61 ≤ blockX b0 :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 61 ≤ len2 (blockX b0) - 1))
        (pow2_len2_bounds hx0_pos).2.1
    have h987M : 1252079937961456250 ≤ blockX b0 := by
      have hthr : 1252079937961456250 ≤ 2 ^ 61 := by decide
      omega
    have hmaster := cycle_987M_zero_rhin_sharp_1246_and_multipeak_master b0 bs hpos hcyc hmin h987M
    have h818 := (hmaster.2.2.1 hP1).1
    omega

/-! ## Section 5: Master R2 Theorems (`ValidChain` and `iterT` Forms) -/

/-- **Master R2 (`ValidChain` form with `hmin`)**:
    Under `Log23IrrationalityMeasure 14 458`, there is no closed `ValidChain` of arbitrary
    block count `m ≥ 1` with `expansiveBlockCount = 1` and `1670000000000 ≤ blockX b0`. -/
theorem no_true_unimodal_cycle_ge_1670G_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP1 : expansiveBlockCount (b0 :: bs) = 1)
    (hxm : 1670000000000 ≤ blockX b0) : False := by
  have h407 := true_unimodal_len2_le_407_of_log23 hlog b0 bs hpos hcyc hmin hP1
  exact no_true_unimodal_cycle_mid_unconditional b0 bs hpos hcyc hmin hP1 hxm (by omega)

/-- **Master R2 (`ValidChain` form without `hmin`)**:
    Arbitrary-`m` `P_exp = 1` non-existence without pre-rotating to the minimum block. -/
theorem no_true_unimodal_cycle_ge_1670G_unrotated_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hP1 : expansiveBlockCount (b0 :: bs) = 1)
    (hxm : ∀ b ∈ b0 :: bs, 1670000000000 ≤ blockX b) : False := by
  rcases validChain_rotate_to_unique_expansive b0 bs hpos hcyc hP1 with
    ⟨b_exp, rest, hvc', hmem_to, _, hpos', _, _, hP1', _, _, _, hmin'⟩
  have hxm_exp : 1670000000000 ≤ blockX b_exp :=
    hxm b_exp (hmem_to b_exp (List.mem_cons_self _ _))
  exact no_true_unimodal_cycle_ge_1670G_of_log23 hlog b_exp rest hpos' hvc' hmin' hP1' hxm_exp

private theorem list_mem_split_head {α : Type} :
    ∀ (x : α) (xs : List α) (y : α), y ∈ x :: xs →
      y = x ∨ ∃ (ptail suff : List α), x :: xs = (x :: ptail) ++ (y :: suff) := by
  intro x xs y hy
  cases hy with
  | head => exact Or.inl rfl
  | tail _ hmem =>
    induction xs generalizing x with
    | nil => cases hmem
    | cons z zs ih =>
      cases hmem with
      | head =>
        exact Or.inr ⟨[], zs, rfl⟩
      | tail _ hmem_zs =>
        rcases ih z hmem_zs with h_eq | ⟨ptail', suff', heq⟩
        · subst h_eq
          exact Or.inr ⟨[], zs, rfl⟩
        · exact Or.inr ⟨z :: ptail', suff', congrArg (x :: ·) heq⟩

private theorem validChain_mem_blockX_is_iterT (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    ∀ b ∈ b0 :: bs, ∃ j : Nat, j < sumRE (b0 :: bs) ∧ iterT j (blockX b0) = blockX b := by
  intro b hb
  rcases list_mem_split_head b0 bs b hb with rfl | ⟨ptail, suff, hsplit⟩
  · have hb0 := hpos b (List.mem_cons_self _ _)
    refine ⟨0, ?_, rfl⟩
    simp only [sumRE]
    omega
  · have hcyc_split : ValidChain ((b0 :: ptail) ++ (b :: suff)) b0.r b0.u := by
      simpa [← hsplit] using hcyc
    rcases validChain_append_split ptail b0 b suff b0.r b0.u hcyc_split with
      ⟨hpref, _, hRE, _⟩
    have hpos_pref : ∀ x ∈ b0 :: ptail, 1 ≤ x.r ∧ 1 ≤ x.e ∧ 1 ≤ x.u := by
      intro x hx
      apply hpos x
      rw [hsplit]
      exact List.mem_append.mpr (Or.inl hx)
    have hb_pos := hpos b hb
    have hio := validChain_iterT_and_oddCount ptail b0 b.r b.u hpref hpos_pref hb_pos.1 hb_pos.2.2
    have hsuff_pos : 1 ≤ sumRE (b :: suff) := by
      simp only [sumRE]
      omega
    refine ⟨sumRE (b0 :: ptail), ?_, hio.1⟩
    rw [hsplit]
    change sumRE (b0 :: ptail) < sumRE ((b0 :: ptail) ++ (b :: suff))
    rw [hRE]
    omega

set_option exponentiation.threshold 5000 in
private theorem pow2_25_mul_pow14_lt_pow2_sub_one :
    ∀ L : Nat, 971 ≤ L → 2 ^ 25 * L ^ 14 < 2 ^ (L - 1) := by
  apply nat_le_ind_r2 (P := fun L => 2 ^ 25 * L ^ 14 < 2 ^ (L - 1)) 971
  · have h971 : (971 : Nat) ≤ 2 ^ 10 := by decide
    have hpow14 := Nat.pow_le_pow_left h971 14
    rw [← Nat.pow_mul 2 10 14, show (10 * 14 : Nat) = 140 from rfl] at hpow14
    have h1 : 2 ^ 25 * 971 ^ 14 ≤ 2 ^ 25 * 2 ^ 140 := Nat.mul_le_mul_left (2 ^ 25) hpow14
    rw [← Nat.pow_add 2 25 140, show (25 + 140 : Nat) = 165 from rfl] at h1
    have hlt : 2 ^ 165 < 2 ^ (971 - 1) :=
      pow2_lt_pow2_of_lt_r2 (by decide : 165 < 971 - 1)
    exact Nat.lt_of_le_of_lt h1 hlt
  · intro k hk ih
    exact pow2_step_of_pow14 (2 ^ 25) k (by omega) ih

/-- **Master R2 (iterative-map form)**:
    Under `Log23IrrationalityMeasure 14 458`, any nontrivial `iterT` cycle whose minimum
    element satisfies `1670000000000 ≤ n` yields a closed `ValidChain` with
    `2 ≤ expansiveBlockCount (b0 :: rest)`. -/
theorem iterT_cycle_ge_1670G_expansiveBlockCount_ge_two
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hn : 1670000000000 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    ∃ (b0 : Block) (rest : List Block),
      n = blockX b0 ∧
      (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
      sumRE (b0 :: rest) = k ∧
      ValidChain (b0 :: rest) b0.r b0.u ∧
      2 ≤ expansiveBlockCount (b0 :: rest) := by
  rcases iterT_min_cycle_to_validChain (by omega : 2 ≤ n) hk hcyc hmin with
    ⟨b0, rest, hn_eq, hpos, _, hsumRE, hvc, _⟩
  have hn_blockX : n = blockX b0 := hn_eq
  have hmin_blocks : ∀ b ∈ b0 :: rest, blockX b0 ≤ blockX b := by
    intro b hb
    rcases validChain_mem_blockX_is_iterT b0 rest hpos hvc b hb with ⟨j, hj, hiter⟩
    rw [← hn_blockX] at hiter ⊢
    rw [← hiter]
    exact hmin j (by omega)
  have hP2 : 2 ≤ expansiveBlockCount (b0 :: rest) := by
    rcases Nat.lt_or_ge (expansiveBlockCount (b0 :: rest)) 2 with hlt2 | hok
    · exfalso
      have hP0_or_1 : expansiveBlockCount (b0 :: rest) = 0 ∨ expansiveBlockCount (b0 :: rest) = 1 := by omega
      rcases hP0_or_1 with hP0 | hP1
      · have hS0 : expSumR (b0 :: rest) = 0 := expSumR_eq_zero_of_expCount_eq_zero (b0 :: rest) hP0
        have hrmax := cycle_every_block_r_le_expSumR_add_len2 b0 rest hpos hvc
        rw [hS0, Nat.zero_add] at hrmax
        rcases Nat.lt_or_ge (len2 (blockX b0)) 971 with hL970 | hL971
        · have hbr : ∀ b ∈ b0 :: rest, b.r < 971 := fun b hb => by
            have := hrmax b hb; omega
          have hcon := cycle_farey_bounded_r_contractive_sharp_17_7 (M := 1000000) (a := 979)
            farey_milestone_971 (by decide) (by decide) (by decide) b0 rest hpos hvc hmin_blocks hbr (by omega)
          rw [hS0, Nat.mul_zero] at hcon
          omega
        · have hx0_pos : 1 ≤ blockX b0 := by omega
          have hpow2_lo : 2 ^ (len2 (blockX b0) - 1) ≤ blockX b0 := (pow2_len2_bounds hx0_pos).2.1
          let L := len2 (blockX b0)
          have hL_pos : 1 ≤ L := by omega
          have hpowL14_pos : 1 ≤ L ^ 14 := Nat.pow_pos hL_pos
          let D0 := 458 * (2 * (0 + L)) ^ 14 + 1
          have h2D0_le : 2 * D0 ≤ 2 ^ 25 * L ^ 14 := by
            dsimp only [D0]
            have h2L : (2 * (0 + L)) ^ 14 = 2 ^ 14 * L ^ 14 := by
              rw [Nat.zero_add, Nat.mul_pow]
            rw [h2L]
            have h1 : 458 * (2 ^ 14 * L ^ 14) + 1 ≤ 459 * (2 ^ 14 * L ^ 14) := by
              have : 1 ≤ 2 ^ 14 * L ^ 14 := Nat.mul_pos (Nat.pow_pos (by decide)) hpowL14_pos
              omega
            have h2 : 459 * (2 ^ 14 * L ^ 14) ≤ 2 ^ 9 * (2 ^ 14 * L ^ 14) :=
              Nat.mul_le_mul_right _ (by decide : 459 ≤ 2 ^ 9)
            have h3 : 2 * (2 ^ 9 * (2 ^ 14 * L ^ 14)) = 2 ^ 24 * L ^ 14 := by
              have ha : 2 * (2 ^ 9 * (2 ^ 14 * L ^ 14)) = (2 ^ 9 * 2 * 2 ^ 14) * L ^ 14 := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm]
              rw [ha, ← Nat.pow_succ 2 9, ← Nat.pow_add 2 10 14]
            have h4 : 2 ^ 24 * L ^ 14 ≤ 2 ^ 25 * L ^ 14 :=
              Nat.mul_le_mul_right (L ^ 14) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))
            omega
          have hdom := pow2_25_mul_pow14_lt_pow2_sub_one L hL971
          have hge2D : 2 * (458 * (2 * (expSumR (b0 :: rest) + len2 (blockX b0))) ^ 14 + 1) ≤ blockX b0 := by
            rw [hS0]
            exact Nat.le_trans h2D0_le (Nat.le_trans (Nat.le_of_lt hdom) hpow2_lo)
          have hstep := cycle_contractive_and_step_bounds_of_log23 hlog b0 rest hpos hvc hmin_blocks hge2D
          have h1 := hstep.2.1
          omega
      · exact no_true_unimodal_cycle_ge_1670G_of_log23 hlog b0 rest hpos hvc hmin_blocks hP1 (by omega)
    · exact hok
  exact ⟨b0, rest, hn_blockX, hpos, hsumRE, hvc, hP2⟩

end CollatzResearch
