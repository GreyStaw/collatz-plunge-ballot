import CollatzResearch.TrueUnimodalNonexistence

/-!
# Target `R2b`: `P_exp = 1` Threshold Lowered to `308,707,388 ≤ x_min` (`R2b-1a`) & Arbitrary-`m` `P_exp = 2` Non-Existence for `984,572,891,246 ≤ x_min` (`R2b-2`)

Pure `Init` Lean 4 formalization (zero `Mathlib`, zero `native_decide`, zero custom axioms,
zero large-range enumeration; explicit external hypothesis `Log23IrrationalityMeasure 14 458` where
Rhin 1987 is used).

## Main Theorems

1. **Target `R2b-1a` (`P_exp = 1`, `308,707,388 ≤ x_min`)**:
   - `no_true_unimodal_cycle_308M_to_817_unconditional`: zero Rhin exclusion for `308,707,388 ≤ x_min`
     and `len2 x_min ≤ 817`.
   - `no_true_unimodal_cycle_ge_308M_of_log23`: arbitrary-`m` `P_exp = 1` non-existence for
     `308,707,388 ≤ x_min` under `Log23IrrationalityMeasure 14 458`.
   - `iterT_cycle_ge_308M_expansiveBlockCount_ge_two`: iterative-map corollary forcing `2 ≤ P_exp`.
2. **Target `R2b-2` (`P_exp = 2`, arbitrary `m ≥ 2`, `984,572,891,246 ≤ x_min`)**:
   - `two_peak_len2_le_449_of_log23`: Rhin-conditional high-region bound `len2 x_min ≤ 449`.
   - `no_two_peak_cycle_mid_unconditional`: zero Rhin exclusion for `984,572,891,246 ≤ x_min` and
     `len2 x_min ≤ 454` (closing the `[398, 431)` gap unconditionally).
   - `no_two_peak_cycle_ge_984G_of_log23` / `no_two_peak_cycle_ge_984G_min_of_log23`: arbitrary-`m`
     `P_exp = 2` non-existence for `984,572,891,246 ≤ x_min` under `Log23IrrationalityMeasure 14 458`.
   - `iterT_cycle_ge_984G_expansiveBlockCount_ge_three`: iterative-map corollary forcing `3 ≤ P_exp`.
-/

namespace CollatzResearch

/-! ## Section 1: Pure `Nat` Helpers, `conSumR`, and General Cyclic Rotation -/

private theorem nat_pow_add_one_mul_sub_le_r2b (a j : Nat) (hj : j ≤ a) :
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

private theorem pow_add_one_le_two_mul_pow_r2b {L j : Nat} (hj : 1 ≤ j) (h2j : 2 * j ≤ L) :
    (L + 1) ^ j ≤ 2 * L ^ j := by
  have hbern := nat_pow_add_one_mul_sub_le_r2b L j (by omega)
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

private theorem pow2_lt_pow2_of_lt_r2b {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have h2 : 2 ^ a < 2 ^ (a + 1) := by
    have hpos : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) (Nat.le_of_eq (Nat.two_mul (2 ^ a)).symm)
  exact Nat.lt_of_lt_of_le h2 h1

private theorem lt_of_pow2_lt_pow2_r2b {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · exfalso
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    omega

private theorem pow_lt_pow_left_r2b {a b : Nat} (hlt : a < b) :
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
      have hpos : 0 < b ^ (k + 1) := Nat.pow_pos (by omega)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt hm))
        (Nat.mul_lt_mul_of_pos_left hlt hpos)

private theorem le_of_pow_le_pow_r2b {a b n : Nat} (hn : 1 ≤ n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hlt | hok
  · exfalso
    exact Nat.not_le_of_gt (pow_lt_pow_left_r2b hlt hn) h
  · exact hok

private theorem nat_le_ind_r2b {P : Nat → Prop} (base : Nat)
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

private theorem pow2_step_of_pow238_r2b (C k : Nat) (hk : 476 ≤ k)
    (ih : C * k ^ 238 < 2 ^ (k - 1)) :
    C * (k + 1) ^ 238 < 2 ^ ((k + 1) - 1) := by
  have hstep : (k + 1) ^ 238 ≤ 2 * k ^ 238 :=
    pow_add_one_le_two_mul_pow_r2b (by decide) (by omega)
  have hmul : C * (k + 1) ^ 238 ≤ 2 * (C * k ^ 238) := by
    have hm := Nat.mul_le_mul_left C hstep
    have ha : C * (2 * k ^ 238) = 2 * (C * k ^ 238) := by ac_rfl
    omega
  have hk1 : (k + 1) - 1 = (k - 1) + 1 := by omega
  have hpow_eq : 2 ^ ((k + 1) - 1) = 2 * 2 ^ (k - 1) := by
    rw [hk1, Nat.pow_succ, Nat.mul_comm]
  rw [hpow_eq]
  omega

private theorem pow2_step_of_pow14_r2b (C k : Nat) (hk : 28 ≤ k)
    (ih : C * k ^ 14 < 2 ^ (k - 1)) :
    C * (k + 1) ^ 14 < 2 ^ ((k + 1) - 1) := by
  have hstep : (k + 1) ^ 14 ≤ 2 * k ^ 14 :=
    pow_add_one_le_two_mul_pow_r2b (by decide) (by omega)
  have hmul : C * (k + 1) ^ 14 ≤ 2 * (C * k ^ 14) := by
    have hm := Nat.mul_le_mul_left C hstep
    have ha : C * (2 * k ^ 14) = 2 * (C * k ^ 14) := by ac_rfl
    omega
  have hk1 : (k + 1) - 1 = (k - 1) + 1 := by omega
  have hpow_eq : 2 ^ ((k + 1) - 1) = 2 * 2 ^ (k - 1) := by
    rw [hk1, Nat.pow_succ, Nat.mul_comm]
  rw [hpow_eq]
  omega

private theorem baker_step_of_pow28_r2b (B C k : Nat) (hk : 56 ≤ k)
    (ih : B + C * k ^ 28 < 2 ^ (k - 1)) :
    B + C * (k + 1) ^ 28 < 2 ^ ((k + 1) - 1) := by
  have hstep : (k + 1) ^ 28 ≤ 2 * k ^ 28 :=
    pow_add_one_le_two_mul_pow_r2b (by decide) (by omega)
  have hmul : C * (k + 1) ^ 28 ≤ 2 * (C * k ^ 28) := by
    have hm := Nat.mul_le_mul_left C hstep
    have ha : C * (2 * k ^ 28) = 2 * (C * k ^ 28) := by ac_rfl
    omega
  have hk1 : (k + 1) - 1 = (k - 1) + 1 := by omega
  have hpow : 2 ^ ((k + 1) - 1) = 2 * 2 ^ (k - 1) := by
    rw [hk1, Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  omega

private theorem pow2_add_mul_powL_r2b (e1 e2 e3 u v L : Nat) :
    (2 ^ e1 * L ^ u) * 2 ^ e2 * (2 ^ e3 * L ^ v) = 2 ^ (e1 + e2 + e3) * L ^ (u + v) := by
  have halg : ∀ a b c x y : Nat, (a * x) * b * (c * y) = (a * b * c) * (x * y) := by
    intro a b c x y; ac_rfl
  rw [halg, ← Nat.pow_add 2 e1 e2, ← Nat.pow_add 2 (e1 + e2) e3, ← Nat.pow_add L u v]

private theorem pow2_add_self_mul_r2b (e u L : Nat) :
    2 ^ e * L ^ u + 2 ^ e * L ^ u = 2 ^ (e + 1) * L ^ u := by
  have htwo : ∀ x : Nat, x + x = 2 * x := fun x => by omega
  rw [htwo (2 ^ e * L ^ u), ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ e), ← Nat.pow_succ 2 e]

private theorem blockX_pos_of_pos_r2b {b : Block} (hb : 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) :
    1 ≤ blockX b := by
  dsimp only [blockX]
  have h2p : 2 ≤ 2 ^ b.r := by
    have : 2 ^ 1 ≤ 2 ^ b.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb.1
    simpa using this
  have hm : 2 * 1 ≤ 2 ^ b.r * b.u := Nat.mul_le_mul h2p hb.2.2
  omega

private theorem len2_le_of_lt_pow2_r2b {x k : Nat} (hx : 1 ≤ x) (hlt : x < 2 ^ k) :
    len2 x ≤ k := by
  have hlo := (pow2_len2_bounds hx).2.1
  have hpow : 2 ^ (len2 x - 1) < 2 ^ k := Nat.lt_of_le_of_lt hlo hlt
  have hlt_exp := lt_of_pow2_lt_pow2_r2b hpow
  omega

private theorem sumR_le_len_mul_max_r2b (M : Nat) :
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

private def conSumR : List Block → Nat
  | [] => 0
  | b :: bs => (if 3 ^ b.r < 2 ^ (b.r + b.e) then b.r else 0) + conSumR bs

private theorem sumR_eq_expSumR_add_conSumR :
    ∀ bs : List Block, (∀ b ∈ bs, 1 ≤ b.r) →
      sumR bs = expSumR bs + conSumR bs := by
  intro bs
  induction bs with
  | nil => intro _; simp [sumR, expSumR, conSumR]
  | cons b rest ih =>
    intro hall
    have hb := hall b (List.mem_cons_self _ _)
    have hrec := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    have hne := pow2_ne_pow3_of_pos (e := b.e) hb
    simp only [sumR, expSumR, conSumR]
    by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
    · have hnot : ¬ (3 ^ b.r < 2 ^ (b.r + b.e)) := by omega
      simp only [hexp, hnot, ↓reduceIte, Nat.zero_add]
      omega
    · have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by omega
      simp only [hexp, hcon, ↓reduceIte, Nat.zero_add]
      omega

private theorem sumR_append_r2b (xs ys : List Block) :
    sumR (xs ++ ys) = sumR xs + sumR ys := by
  induction xs with
  | nil => simp [sumR]
  | cons x rest ih =>
    change x.r + sumR (rest ++ ys) = (x.r + sumR rest) + sumR ys
    rw [ih]; omega

private theorem sumRE_append_r2b (xs ys : List Block) :
    sumRE (xs ++ ys) = sumRE xs + sumRE ys := by
  induction xs with
  | nil => simp [sumRE]
  | cons x rest ih =>
    change (x.r + x.e) + sumRE (rest ++ ys) = ((x.r + x.e) + sumRE rest) + sumRE ys
    rw [ih]; omega

private theorem expSumR_append_r2b (xs ys : List Block) :
    expSumR (xs ++ ys) = expSumR xs + expSumR ys := by
  induction xs with
  | nil => simp [expSumR]
  | cons x rest ih =>
    change (if 2 ^ (x.r + x.e) < 3 ^ x.r then x.r else 0) + expSumR (rest ++ ys) =
      ((if 2 ^ (x.r + x.e) < 3 ^ x.r then x.r else 0) + expSumR rest) + expSumR ys
    rw [ih]; omega

private theorem expansiveBlockCount_append_r2b (xs ys : List Block) :
    expansiveBlockCount (xs ++ ys) = expansiveBlockCount xs + expansiveBlockCount ys := by
  induction xs with
  | nil => simp [expansiveBlockCount]
  | cons x rest ih =>
    change (if 2 ^ (x.r + x.e) < 3 ^ x.r then 1 else 0) + expansiveBlockCount (rest ++ ys) =
      ((if 2 ^ (x.r + x.e) < 3 ^ x.r then 1 else 0) + expansiveBlockCount rest) + expansiveBlockCount ys
    rw [ih]; omega

private theorem expSumR_eq_zero_of_expCount_eq_zero_r2b :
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

private theorem exists_min_blockX_split :
    ∀ (bs : List Block) (b0 : Block),
      ∃ (pref : List Block) (b_min : Block) (suff : List Block),
        b0 :: bs = pref ++ (b_min :: suff) ∧
        ∀ b ∈ b0 :: bs, blockX b_min ≤ blockX b := by
  intro bs
  induction bs with
  | nil =>
    intro b0
    refine ⟨[], b0, [], rfl, ?_⟩
    intro b hb
    cases hb with
    | head => exact Nat.le_refl _
    | tail _ hnil => cases hnil
  | cons b1 tail ih =>
    intro b0
    rcases ih b1 with ⟨pref', b_min', suff', heq', hmin'⟩
    by_cases hle : blockX b0 ≤ blockX b_min'
    · refine ⟨[], b0, b1 :: tail, rfl, ?_⟩
      intro b hb
      cases hb with
      | head => exact Nat.le_refl _
      | tail _ hmem => exact Nat.le_trans hle (hmin' b hmem)
    · refine ⟨b0 :: pref', b_min', suff', ?_, ?_⟩
      · change b0 :: (b1 :: tail) = b0 :: (pref' ++ (b_min' :: suff'))
        rw [heq']
      · intro b hb
        cases hb with
        | head => omega
        | tail _ hmem => exact hmin' b hmem

private theorem validChain_rotate_to_min_blockX (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    ∃ (b_min : Block) (rest : List Block),
      ValidChain (b_min :: rest) b_min.r b_min.u ∧
      (∀ b ∈ b_min :: rest, b ∈ b0 :: bs) ∧
      (∀ b ∈ b0 :: bs, b ∈ b_min :: rest) ∧
      (∀ b ∈ b_min :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
      (∀ b ∈ b_min :: rest, blockX b_min ≤ blockX b) ∧
      expansiveBlockCount (b_min :: rest) = expansiveBlockCount (b0 :: bs) ∧
      expSumR (b_min :: rest) = expSumR (b0 :: bs) ∧
      sumR (b_min :: rest) = sumR (b0 :: bs) ∧
      sumRE (b_min :: rest) = sumRE (b0 :: bs) := by
  rcases exists_min_blockX_split bs b0 with ⟨pref, b_min, suff, heq_list, hmin_all⟩
  cases pref with
  | nil =>
    simp only [List.nil_append] at heq_list
    rcases heq_list with ⟨rfl, rfl⟩
    exact ⟨b0, bs, hcyc, (fun b hb => hb), (fun b hb => hb), hpos, hmin_all, rfl, rfl, rfl, rfl⟩
  | cons p0 ptail =>
    simp only [List.cons_append] at heq_list
    injection heq_list with hp0 hbs_eq
    subst hp0
    have hcyc_split : ValidChain ((b0 :: ptail) ++ (b_min :: suff)) b0.r b0.u := by
      simpa [hbs_eq] using hcyc
    rcases validChain_append_split ptail b0 b_min suff b0.r b0.u hcyc_split with
      ⟨hpref_vc, hsuff_vc, _, _⟩
    have hrot_vc : ValidChain (b_min :: (suff ++ (b0 :: ptail))) b_min.r b_min.u := by
      simpa [List.cons_append] using
        validChain_append_join suff ptail b_min b0 b_min.r b_min.u hsuff_vc hpref_vc
    let rest := suff ++ (b0 :: ptail)
    have hmem_to : ∀ b ∈ b_min :: rest, b ∈ b0 :: bs := by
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
    have hmem_from : ∀ b ∈ b0 :: bs, b ∈ b_min :: rest := by
      intro b hb
      rw [hbs_eq] at hb
      cases hb with
      | head =>
        exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_cons_self _ _)))
      | tail _ hmem =>
        rcases List.mem_append.mp hmem with hpt | hbm
        · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hpt)))
        · cases hbm with
          | head => exact List.mem_cons_self _ _
          | tail _ hs => exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hs))
    have hpos' : ∀ b ∈ b_min :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u :=
      fun b hb => hpos b (hmem_to b hb)
    have hmin' : ∀ b ∈ b_min :: rest, blockX b_min ≤ blockX b :=
      fun b hb => hmin_all b (hmem_to b hb)
    have hsplit_eq : (b0 :: bs) = (b0 :: ptail) ++ (b_min :: suff) := by
      rw [hbs_eq]; rfl
    have hrot_eq : (b_min :: rest) = (b_min :: suff) ++ (b0 :: ptail) := by
      simp [rest, List.cons_append]
    have hP_eq : expansiveBlockCount (b_min :: rest) = expansiveBlockCount (b0 :: bs) := by
      rw [hrot_eq, expansiveBlockCount_append_r2b, Nat.add_comm,
          ← expansiveBlockCount_append_r2b, ← hsplit_eq]
    have hexpSum_eq : expSumR (b_min :: rest) = expSumR (b0 :: bs) := by
      rw [hrot_eq, expSumR_append_r2b, Nat.add_comm, ← expSumR_append_r2b, ← hsplit_eq]
    have hsumR_eq : sumR (b_min :: rest) = sumR (b0 :: bs) := by
      rw [hrot_eq, sumR_append_r2b, Nat.add_comm, ← sumR_append_r2b, ← hsplit_eq]
    have hsumRE_eq : sumRE (b_min :: rest) = sumRE (b0 :: bs) := by
      rw [hrot_eq, sumRE_append_r2b, Nat.add_comm, ← sumRE_append_r2b, ← hsplit_eq]
    exact ⟨b_min, rest, hrot_vc, hmem_to, hmem_from, hpos', hmin',
      hP_eq, hexpSum_eq, hsumR_eq, hsumRE_eq⟩

private theorem five_mul_r_le_of_pow5_le_pow2_r2b {b : Block} {E : Nat}
    (hu : 1 ≤ b.u) (hle : (blockX b + 1) ^ 5 ≤ 2 ^ E) :
    5 * b.r ≤ E := by
  have h2r_le : 2 ^ b.r ≤ blockX b + 1 := by
    dsimp only [blockX]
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

private theorem validChain_every_block_five_mul_r_le_r2b :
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
    have h5r : 5 * b.r ≤ E := five_mul_r_le_of_pow5_le_pow2_r2b hb.2.2 hE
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
      have hx1_pos : 1 ≤ blockX b1 := blockX_pos_of_pos_r2b hb1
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

private theorem unimodal_expSumR_and_five_mul_r_le_r2b (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hP1 : expansiveBlockCount (b0 :: bs) = 1) :
    expSumR (b0 :: bs) ≤ len2 (blockX b0) ∧
    (∀ b ∈ b0 :: bs, 5 * b.r ≤ 8 * len2 (blockX b0)) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := blockX_pos_of_pos_r2b hb0
  have hlt := (pow2_len2_bounds hx0_pos).2.2
  have hE : (blockX b0 + 1) ^ 5 ≤ 2 ^ (5 * len2 (blockX b0)) := by
    have h1 := Nat.pow_le_pow_left (by omega : blockX b0 + 1 ≤ 2 ^ len2 (blockX b0)) 5
    rwa [← Nat.pow_mul 2 (len2 (blockX b0)) 5, Nat.mul_comm (len2 (blockX b0)) 5] at h1
  have h5r := validChain_every_block_five_mul_r_le_r2b (b0 :: bs) b0.r b0.u
    hcyc hb0.1 hb0.2.2 hpos b0 bs (5 * len2 (blockX b0)) rfl hE
  have h85 := cycle_expSumR_sharp_pow85_bound b0 bs hpos hcyc
  rw [hP1, Nat.pow_one, Nat.pow_one] at h85
  have hSexp_le : expSumR (b0 :: bs) ≤ len2 (blockX b0) := by omega
  refine ⟨hSexp_le, fun b hb => ?_⟩
  have h5b := h5r b hb
  omega

private theorem two_peak_expSumR_and_five_mul_r_le (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hP2 : expansiveBlockCount (b0 :: bs) = 2) :
    5 * expSumR (b0 :: bs) ≤ 13 * len2 (blockX b0) ∧
    (∀ b ∈ b0 :: bs, 5 * b.r ≤ 18 * len2 (blockX b0)) := by
  have h85 := cycle_expSumR_sharp_pow85_bound b0 bs hpos hcyc
  rw [hP2] at h85
  have hSexp : 5 * expSumR (b0 :: bs) ≤ 13 * len2 (blockX b0) := by
    have h5sq : 5 ^ 2 = 25 := by decide
    have h8sq : 8 ^ 2 = 64 := by decide
    rw [h5sq, h8sq] at h85
    omega
  have hrmax := cycle_every_block_r_le_expSumR_add_len2 b0 bs hpos hcyc
  refine ⟨hSexp, fun b hb => ?_⟩
  have hbr := hrmax b hb
  omega

private theorem hotBlockCount_le_expansiveBlockCount_of_cold (c : Nat) :
    ∀ bs : List Block,
      (∀ b ∈ bs, 1 ≤ b.r) →
      (∀ b ∈ bs, 3 ^ b.r < 2 ^ (b.r + b.e) → IsColdBlock c b) →
      hotBlockCount c bs ≤ expansiveBlockCount bs := by
  intro bs
  induction bs with
  | nil => intro _ _; simp [hotBlockCount, expansiveBlockCount]
  | cons b rest ih =>
    intro hpos hcold
    have hb := hpos b (List.mem_cons_self _ _)
    have hrec := ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
      (fun x hx => hcold x (List.mem_cons_of_mem _ hx))
    have hne := pow2_ne_pow3_of_pos (e := b.e) hb
    simp only [hotBlockCount, expansiveBlockCount]
    by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
    · simp only [hexp, ↓reduceIte]
      by_cases hc : (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e)
      · simp only [hc, ↓reduceIte]; omega
      · simp only [hc, ↓reduceIte]; omega
    · have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by omega
      have hcb : (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e) :=
        hcold b (List.mem_cons_self _ _) hcon
      simp only [hexp, hcb, ↓reduceIte, Nat.zero_add]
      exact hrec

private theorem validChain_mem_blockX_is_iterT_r2b (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    ∀ b ∈ b0 :: bs, ∃ j : Nat, j < sumRE (b0 :: bs) ∧ iterT j (blockX b0) = blockX b := by
  have hsplit_head : ∀ (x : Block) (xs : List Block) (y : Block), y ∈ x :: xs →
      y = x ∨ ∃ (ptail suff : List Block), x :: xs = (x :: ptail) ++ (y :: suff) := by
    intro x xs y hy
    cases hy with
    | head => exact Or.inl rfl
    | tail _ hmem =>
      induction xs generalizing x with
      | nil => cases hmem
      | cons z zs ih =>
        cases hmem with
        | head => exact Or.inr ⟨[], zs, rfl⟩
        | tail _ hmem_zs =>
          rcases ih z hmem_zs with h_eq | ⟨ptail', suff', heq⟩
          · subst h_eq
            exact Or.inr ⟨[], zs, rfl⟩
          · exact Or.inr ⟨z :: ptail', suff', congrArg (x :: ·) heq⟩
  intro b hb
  rcases hsplit_head b0 bs b hb with rfl | ⟨ptail, suff, hsplit⟩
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

/-! ## Section 2: Lower-Side Farey Tower (`IsBestLowerUpTo`), `D9`/`D24` Milestones, and Shifted Band-4 Margin -/

private def IsBestLowerUpTo (pL qL R : Nat) : Prop :=
  ∀ k r : Nat, 1 ≤ r → r < R → 2 ^ k < 3 ^ r → 2 ^ k * 3 ^ qL ≤ 2 ^ pL * 3 ^ r

private theorem farey_lower_or_ge_sum {pL qL pU qU k r : Nat}
    (hfb : FareyBracket pL qL pU qU) (hr : 1 ≤ r) (h2lt3 : 2 ^ k < 3 ^ r) :
    (qL + qU ≤ r ∧ pL + pU ≤ k) ∨ k * qL ≤ r * pL := by
  have hkUqU_lt : k * qU < r * pU := by
    have h1 : (2 ^ k) ^ qU < (3 ^ r) ^ qU := pow_lt_pow_left_r2b h2lt3 hfb.hqU
    have h2 : (3 ^ qU) ^ r < (2 ^ pU) ^ r := pow_lt_pow_left_r2b hfb.hU hr
    rw [← Nat.pow_mul 2 k qU, ← Nat.pow_mul 3 r qU] at h1
    rw [← Nat.pow_mul 3 qU r, ← Nat.pow_mul 2 pU r, Nat.mul_comm qU r, Nat.mul_comm pU r] at h2
    exact lt_of_pow2_lt_pow2_r2b (Nat.lt_trans h1 h2)
  rcases Nat.lt_or_ge (r * pL) (k * qL) with hgt | hok
  · left
    have hA : 1 ≤ r * pU - k * qU := by omega
    have hB : 1 ≤ k * qL - r * pL := by omega
    have hr_ge : qL + qU ≤ r := by
      have hid1 : r * (pU * qL) = r * (pL * qU + 1) := by rw [hfb.hdet]
      have h1 : qL * (r * pU) = r * (pU * qL) := by ac_rfl
      have h2 : qU * (r * pL) = r * (pL * qU) := by ac_rfl
      have h3 : qL * (k * qU) = qU * (k * qL) := by ac_rfl
      have hmulA : qL ≤ qL * (r * pU - k * qU) := Nat.le_mul_of_pos_right qL hA
      have hmulB : qU ≤ qU * (k * qL - r * pL) := Nat.le_mul_of_pos_right qU hB
      have hdA : qL * (r * pU - k * qU) + qL * (k * qU) = qL * (r * pU) := by
        rw [← Nat.mul_add]; congr 1; omega
      have hdB : qU * (k * qL - r * pL) + qU * (r * pL) = qU * (k * qL) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [Nat.mul_add, Nat.mul_one] at hid1
      omega
    have hk_ge : pL + pU ≤ k := by
      have hid1 : k * (pU * qL) = k * (pL * qU + 1) := by rw [hfb.hdet]
      have h1 : pU * (k * qL) = k * (pU * qL) := by ac_rfl
      have h2 : pL * (k * qU) = k * (pL * qU) := by ac_rfl
      have h3 : pL * (r * pU) = pU * (r * pL) := by ac_rfl
      have hmulA : pL ≤ pL * (r * pU - k * qU) := Nat.le_mul_of_pos_right pL hA
      have hmulB : pU ≤ pU * (k * qL - r * pL) := Nat.le_mul_of_pos_right pU hB
      have hdA : pL * (r * pU - k * qU) + pL * (k * qU) = pL * (r * pU) := by
        rw [← Nat.mul_add]; congr 1; omega
      have hdB : pU * (k * qL - r * pL) + pU * (r * pL) = pU * (k * qL) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [Nat.mul_add, Nat.mul_one] at hid1
      omega
    exact ⟨hr_ge, hk_ge⟩
  · exact Or.inr hok

private theorem ratio_le_of_slope_le {pL qL k r : Nat}
    (hqL : 1 ≤ qL) (hL : 2 ^ pL < 3 ^ qL) (hr_ge : qL ≤ r) (hslope : k * qL ≤ r * pL) :
    2 ^ k * 3 ^ qL ≤ 2 ^ pL * 3 ^ r := by
  apply le_of_pow_le_pow_r2b hqL
  rw [Nat.mul_pow (2 ^ k) (3 ^ qL) qL, Nat.mul_pow (2 ^ pL) (3 ^ r) qL,
    ← Nat.pow_mul 2 k qL, ← Nat.pow_mul 3 qL qL, ← Nat.pow_mul 2 pL qL, ← Nat.pow_mul 3 r qL]
  let d := r - qL
  have hr_eq : r = qL + d := by dsimp only [d]; omega
  have h2d : 2 ^ (d * pL) ≤ 3 ^ (d * qL) := by
    rw [Nat.mul_comm d pL, Nat.mul_comm d qL, Nat.pow_mul 2 pL d, Nat.pow_mul 3 qL d]
    exact Nat.pow_le_pow_left (Nat.le_of_lt hL) d
  have h3comb : 2 ^ (k * qL) ≤ 2 ^ (pL * qL) * 3 ^ (d * qL) := by
    have h1 : 2 ^ (k * qL) ≤ 2 ^ (r * pL) := Nat.pow_le_pow_right (by decide : 0 < 2) hslope
    have h2 : 2 ^ (r * pL) = 2 ^ (pL * qL) * 2 ^ (d * pL) := by
      rw [← Nat.pow_add 2 (pL * qL) (d * pL), hr_eq, Nat.add_mul, Nat.mul_comm pL qL]
    have h3 := Nat.mul_le_mul_left (2 ^ (pL * qL)) h2d
    omega
  have h3split : 3 ^ (r * qL) = 3 ^ (qL * qL) * 3 ^ (d * qL) := by
    rw [← Nat.pow_add 3 (qL * qL) (d * qL), hr_eq, Nat.add_mul]
  have hfin := Nat.mul_le_mul_right (3 ^ (qL * qL)) h3comb
  have hR : 2 ^ (pL * qL) * 3 ^ (d * qL) * 3 ^ (qL * qL) =
      2 ^ (pL * qL) * (3 ^ (qL * qL) * 3 ^ (d * qL)) := by ac_rfl
  rw [hR, ← h3split] at hfin
  exact hfin

private theorem farey_tower_both_base :
    FareyBracket 1 1 2 1 ∧ IsBestUpperUpTo 2 1 2 ∧ IsBestLowerUpTo 1 1 2 := by
  refine ⟨farey_tower_base.1, farey_tower_base.2, ?_⟩
  intro k r hr1 hr2 h2lt3
  have hr_eq : r = 1 := by omega
  subst hr_eq
  have hk1 : k ≤ 1 := by
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · omega
    · exfalso
      have h2le : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hge
      simp at h2le h2lt3
      omega
  have h2le : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide : 0 < 2) hk1
  exact Nat.mul_le_mul_right (3 ^ 1) h2le

private theorem farey_tower_both_step_L {pL qL pU qU : Nat}
    (hfb : FareyBracket pL qL pU qU)
    (hbestU : IsBestUpperUpTo pU qU (qL + qU))
    (hbestL : IsBestLowerUpTo pL qL (qL + qU))
    (hmedL : 2 ^ (pL + pU) < 3 ^ (qL + qU)) :
    FareyBracket (pL + pU) (qL + qU) pU qU ∧
      IsBestUpperUpTo pU qU (qL + qU + qU) ∧
      IsBestLowerUpTo (pL + pU) (qL + qU) (qL + qU + qU) := by
  have s := farey_tower_step_L hfb hbestU hmedL
  refine ⟨s.1, s.2, ?_⟩
  intro k r hr1 hrlt h2lt3
  rcases Nat.lt_or_ge r (qL + qU) with hlt | hge
  · have hprev := hbestL k r hr1 hlt h2lt3
    have hmul := Nat.mul_le_mul hprev (Nat.le_of_lt hfb.hU)
    have hL : 2 ^ k * 3 ^ qL * 3 ^ qU = 2 ^ k * 3 ^ (qL + qU) := by
      rw [Nat.pow_add 3 qL qU]; ac_rfl
    have hR : 2 ^ pL * 3 ^ r * 2 ^ pU = 2 ^ (pL + pU) * 3 ^ r := by
      rw [Nat.pow_add 2 pL pU]; ac_rfl
    rw [hL, hR] at hmul
    exact hmul
  · have hdich := farey_lower_or_ge_sum s.1 hr1 h2lt3
    rcases hdich with ⟨hr_ge, _⟩ | hslope
    · omega
    · exact ratio_le_of_slope_le s.1.hqL s.1.hL hge hslope

private theorem farey_tower_both_step_U {pL qL pU qU : Nat}
    (hfb : FareyBracket pL qL pU qU)
    (hbestU : IsBestUpperUpTo pU qU (qL + qU))
    (hbestL : IsBestLowerUpTo pL qL (qL + qU))
    (hmedU : 3 ^ (qL + qU) < 2 ^ (pL + pU)) :
    FareyBracket pL qL (pL + pU) (qL + qU) ∧
      IsBestUpperUpTo (pL + pU) (qL + qU) (qL + (qL + qU)) ∧
      IsBestLowerUpTo pL qL (qL + (qL + qU)) := by
  have s := farey_tower_step_U hfb hbestU hmedU
  refine ⟨s.1, s.2, ?_⟩
  intro k r hr1 hrlt h2lt3
  rcases Nat.lt_or_ge r (qL + qU) with hlt | hge
  · exact hbestL k r hr1 hlt h2lt3
  · have hdich := farey_lower_or_ge_sum s.1 hr1 h2lt3
    rcases hdich with ⟨hr_ge, _⟩ | hslope
    · omega
    · exact ratio_le_of_slope_le s.1.hqL s.1.hL (by omega) hslope

private theorem farey_tower_both_repeat_L {pL qL pU qU : Nat} :
    ∀ t : Nat,
      FareyBracket pL qL pU qU →
      IsBestUpperUpTo pU qU (qL + qU) →
      IsBestLowerUpTo pL qL (qL + qU) →
      2 ^ (pL + t * pU) < 3 ^ (qL + t * qU) →
      FareyBracket (pL + t * pU) (qL + t * qU) pU qU ∧
        IsBestUpperUpTo pU qU (qL + t * qU + qU) ∧
        IsBestLowerUpTo (pL + t * pU) (qL + t * qU) (qL + t * qU + qU) := by
  intro t
  induction t with
  | zero =>
    intro hfb hbestU hbestL _
    simpa using And.intro hfb (And.intro hbestU hbestL)
  | succ m ih =>
    intro hfb hbestU hbestL hend
    have hprev_end : 2 ^ (pL + m * pU) < 3 ^ (qL + m * qU) := by
      have h1 : 2 ^ (pL + m * pU) * 3 ^ qU < 2 ^ (pL + m * pU) * 2 ^ pU :=
        Nat.mul_lt_mul_of_pos_left hfb.hU (Nat.pow_pos (by decide))
      have h2 : 2 ^ (pL + m * pU) * 2 ^ pU = 2 ^ (pL + (m + 1) * pU) := by
        rw [← Nat.pow_add 2 (pL + m * pU) pU]
        congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
      have h3 : 3 ^ (qL + (m + 1) * qU) = 3 ^ (qL + m * qU) * 3 ^ qU := by
        rw [← Nat.pow_add 3 (qL + m * qU) qU]
        congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
      have hlt : 2 ^ (pL + m * pU) * 3 ^ qU < 3 ^ (qL + m * qU) * 3 ^ qU :=
        Nat.lt_trans h1 (by rw [h2, ← h3]; exact hend)
      exact Nat.lt_of_mul_lt_mul_right hlt
    rcases ih hfb hbestU hbestL hprev_end with ⟨hfbm, hbestUm, hbestLm⟩
    have hp : pL + m * pU + pU = pL + (m + 1) * pU := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hq : qL + m * qU + qU = qL + (m + 1) * qU := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hstep := farey_tower_both_step_L hfbm hbestUm hbestLm (by rwa [hp, hq])
    rwa [hp, hq] at hstep

private theorem farey_tower_both_repeat_L_eq {pL qL pU qU t pL' qL' R' : Nat}
    (hfb : FareyBracket pL qL pU qU)
    (hbestU : IsBestUpperUpTo pU qU (qL + qU))
    (hbestL : IsBestLowerUpTo pL qL (qL + qU))
    (hp : pL + t * pU = pL') (hq : qL + t * qU = qL') (hR : qL' + qU = R')
    (hend : 2 ^ pL' < 3 ^ qL') :
    FareyBracket pL' qL' pU qU ∧ IsBestUpperUpTo pU qU R' ∧ IsBestLowerUpTo pL' qL' R' := by
  subst hp; subst hq; subst hR
  exact farey_tower_both_repeat_L t hfb hbestU hbestL hend

private theorem farey_tower_both_repeat_U {pL qL pU qU : Nat} :
    ∀ t : Nat,
      FareyBracket pL qL pU qU →
      IsBestUpperUpTo pU qU (qL + qU) →
      IsBestLowerUpTo pL qL (qL + qU) →
      3 ^ (qU + t * qL) < 2 ^ (pU + t * pL) →
      FareyBracket pL qL (pU + t * pL) (qU + t * qL) ∧
        IsBestUpperUpTo (pU + t * pL) (qU + t * qL) (qL + (qU + t * qL)) ∧
        IsBestLowerUpTo pL qL (qL + (qU + t * qL)) := by
  intro t
  induction t with
  | zero =>
    intro hfb hbestU hbestL _
    simpa using And.intro hfb (And.intro hbestU hbestL)
  | succ m ih =>
    intro hfb hbestU hbestL hend
    have hprev_end : 3 ^ (qU + m * qL) < 2 ^ (pU + m * pL) := by
      have h1 : 3 ^ (qU + m * qL) * 2 ^ pL < 3 ^ (qU + m * qL) * 3 ^ qL :=
        Nat.mul_lt_mul_of_pos_left hfb.hL (Nat.pow_pos (by decide))
      have h2 : 3 ^ (qU + m * qL) * 3 ^ qL = 3 ^ (qU + (m + 1) * qL) := by
        rw [← Nat.pow_add 3 (qU + m * qL) qL]
        congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
      have h3 : 2 ^ (pU + (m + 1) * pL) = 2 ^ (pU + m * pL) * 2 ^ pL := by
        rw [← Nat.pow_add 2 (pU + m * pL) pL]
        congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
      have hlt : 3 ^ (qU + m * qL) * 2 ^ pL < 2 ^ (pU + m * pL) * 2 ^ pL :=
        Nat.lt_trans h1 (by rw [h2, ← h3]; exact hend)
      exact Nat.lt_of_mul_lt_mul_right hlt
    rcases ih hfb hbestU hbestL hprev_end with ⟨hfbm, hbestUm, hbestLm⟩
    have hp : pL + (pU + m * pL) = pU + (m + 1) * pL := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hq : qL + (qU + m * qL) = qU + (m + 1) * qL := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hstep := farey_tower_both_step_U hfbm hbestUm hbestLm (by rwa [hp, hq])
    rwa [hp, hq] at hstep

private theorem farey_tower_both_repeat_U_eq {pL qL pU qU t pU' qU' R' : Nat}
    (hfb : FareyBracket pL qL pU qU)
    (hbestU : IsBestUpperUpTo pU qU (qL + qU))
    (hbestL : IsBestLowerUpTo pL qL (qL + qU))
    (hp : pU + t * pL = pU') (hq : qU + t * qL = qU') (hR : qL + qU' = R')
    (hend : 3 ^ qU' < 2 ^ pU') :
    FareyBracket pL qL pU' qU' ∧ IsBestUpperUpTo pU' qU' R' ∧ IsBestLowerUpTo pL qL R' := by
  subst hp; subst hq; subst hR
  exact farey_tower_both_repeat_U t hfb hbestU hbestL hend

-- D9 = 10^9 and D24 = 10^24 Pow23Bracket chains

private theorem p23_mul_r2b {p1 q1 p2 q2 p3 q3 D lo1 hi1 lo2 hi2 lo3 hi3 : Nat}
    (hD : 0 < D) (hp : p1 + p2 = p3) (hq : q1 + q2 = q3)
    (h1 : Pow23Bracket p1 q1 D lo1 hi1) (h2 : Pow23Bracket p2 q2 D lo2 hi2)
    (hlo : D * lo3 ≤ lo1 * lo2) (hhi : hi1 * hi2 ≤ D * hi3) :
    Pow23Bracket p3 q3 D lo3 hi3 := by
  subst hp; subst hq
  constructor
  · have hm := Nat.mul_le_mul h1.hlo h2.hlo
    have hlo' := Nat.mul_le_mul_right (3 ^ (q1 + q2)) hlo
    have hL : D * lo3 * 3 ^ (q1 + q2) = D * (lo3 * 3 ^ (q1 + q2)) := by ac_rfl
    have hM : lo1 * lo2 * 3 ^ (q1 + q2) = (lo1 * 3 ^ q1) * (lo2 * 3 ^ q2) := by
      rw [Nat.pow_add 3 q1 q2]; ac_rfl
    have hR : (D * 2 ^ p1) * (D * 2 ^ p2) = D * (D * 2 ^ (p1 + p2)) := by
      rw [Nat.pow_add 2 p1 p2]; ac_rfl
    rw [hL, hM] at hlo'
    rw [hR] at hm
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hlo' hm) hD
  · have hm := Nat.mul_le_mul h1.hhi h2.hhi
    have hhi' := Nat.mul_le_mul_right (3 ^ (q1 + q2)) hhi
    have hL : (D * 2 ^ p1) * (D * 2 ^ p2) = D * (D * 2 ^ (p1 + p2)) := by
      rw [Nat.pow_add 2 p1 p2]; ac_rfl
    have hM : (hi1 * 3 ^ q1) * (hi2 * 3 ^ q2) = hi1 * hi2 * 3 ^ (q1 + q2) := by
      rw [Nat.pow_add 3 q1 q2]; ac_rfl
    have hR : D * hi3 * 3 ^ (q1 + q2) = D * (hi3 * 3 ^ (q1 + q2)) := by ac_rfl
    rw [hL, hM] at hm
    rw [hR] at hhi'
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hm hhi') hD

private theorem p23_lt_one_r2b {p q D lo hi : Nat}
    (hb : Pow23Bracket p q D lo hi) (hhi : hi < D) : 2 ^ p < 3 ^ q := by
  have h1 := Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (a := 3) (n := q) (by decide))
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hb.hhi h1)

private theorem p23_gt_one_r2b {p q D lo hi : Nat}
    (hb : Pow23Bracket p q D lo hi) (hlo : D < lo) : 3 ^ q < 2 ^ p := by
  have h1 := Nat.mul_lt_mul_of_pos_right hlo (Nat.pow_pos (a := 3) (n := q) (by decide))
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h1 hb.hlo)

private theorem p23_lt_two_r2b {p q D lo hi : Nat}
    (hb : Pow23Bracket p q D lo hi) (hhi : hi < 2 * D) : 2 ^ p < 2 * 3 ^ q := by
  have h1 := Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (a := 3) (n := q) (by decide))
  have h2 : (2 * D) * 3 ^ q = D * (2 * 3 ^ q) := by ac_rfl
  rw [h2] at h1
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hb.hhi h1)

private theorem p23_cold_margin_r2b {p q D lo hi c : Nat}
    (hD : 0 < D) (hb : Pow23Bracket p q D lo hi) (hm : (c + 1) * D ≤ c * lo) :
    (c + 1) * 3 ^ q ≤ c * 2 ^ p := by
  have h1 : D * ((c + 1) * 3 ^ q) ≤ c * (lo * 3 ^ q) := by
    have hL : D * ((c + 1) * 3 ^ q) = (c + 1) * D * 3 ^ q := by ac_rfl
    have hR : c * (lo * 3 ^ q) = c * lo * 3 ^ q := by ac_rfl
    rw [hL, hR]
    exact Nat.mul_le_mul_right (3 ^ q) hm
  have h2 : c * (lo * 3 ^ q) ≤ D * (c * 2 ^ p) := by
    have hR : D * (c * 2 ^ p) = c * (D * 2 ^ p) := by ac_rfl
    rw [hR]
    exact Nat.mul_le_mul_left c hb.hlo
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) hD

private theorem advance_milestone_r2b
    {pL qL pU qU R c tU tL pU' qU' pL' qL' R' c' D loU hiU loL hiL : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (hD : 0 < D)
    (hpU : pU + tU * pL = pU') (hqU : qU + tU * qL = qU')
    (hpL : pL + tL * pU' = pL') (hqL : qL + tL * qU' = qL')
    (hR' : qL' + qU' = R')
    (hbU : Pow23Bracket pU' qU' D loU hiU)
    (hbL : Pow23Bracket pL' qL' D loL hiL)
    (hUgt : D < loU) (hLlt : hiL < D)
    (hcm : (c' + 1) * D ≤ c' * loU) (hlt2 : hiU < 2 * D) :
    FareyMilestone pL' qL' pU' qU' R' c' := by
  have hbest0 : IsBestUpperUpTo pU qU (qL + qU) := by rw [hm.hR]; exact hm.best
  have hU : 3 ^ qU' < 2 ^ pU' := p23_gt_one_r2b hbU hUgt
  have sU : FareyBracket pL qL pU' qU' ∧ IsBestUpperUpTo pU' qU' (qL + qU') := by
    subst hpU; subst hqU
    exact farey_tower_repeat_U tU hm.bracket hbest0 hU
  have hL : 2 ^ pL' < 3 ^ qL' := p23_lt_one_r2b hbL hLlt
  have sL : FareyBracket pL' qL' pU' qU' ∧ IsBestUpperUpTo pU' qU' R' := by
    subst hpL; subst hqL; subst hR'
    exact farey_tower_repeat_L tL sU.1 sU.2 hL
  exact ⟨sL.1, sL.2, hR', p23_cold_margin_r2b hD hbU hcm, p23_lt_two_r2b hbU hlt2⟩

private theorem advance_milestone_U_r2b
    {pL qL pU qU R c tU pU' qU' R' c' D loU hiU : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (hD : 0 < D)
    (hpU : pU + tU * pL = pU') (hqU : qU + tU * qL = qU')
    (hR' : qL + qU' = R')
    (hbU : Pow23Bracket pU' qU' D loU hiU)
    (hUgt : D < loU) (hcm : (c' + 1) * D ≤ c' * loU) (hlt2 : hiU < 2 * D) :
    FareyMilestone pL qL pU' qU' R' c' := by
  have hbest0 : IsBestUpperUpTo pU qU (qL + qU) := by rw [hm.hR]; exact hm.best
  have hU : 3 ^ qU' < 2 ^ pU' := p23_gt_one_r2b hbU hUgt
  subst hpU; subst hqU; subst hR'
  have sU := farey_tower_repeat_U tU hm.bracket hbest0 hU
  exact ⟨sU.1, sU.2, rfl, p23_cold_margin_r2b hD hbU hcm, p23_lt_two_r2b hbU hlt2⟩

private abbrev D9_r2b : Nat := 1000000000

private theorem b9_19_12_r2b : Pow23Bracket 19 12 D9_r2b 986540368 986540369 := ⟨by decide, by decide⟩
private theorem b9_8_5_r2b : Pow23Bracket 8 5 D9_r2b 1053497942 1053497943 := ⟨by decide, by decide⟩
private theorem b9_38_24_r2b : Pow23Bracket 38 24 D9_r2b 973261897 973261900 :=
  p23_mul_r2b (by decide) rfl rfl b9_19_12_r2b b9_19_12_r2b (by decide) (by decide)
private theorem b9_57_36_r2b : Pow23Bracket 57 36 D9_r2b 960162150 960162154 :=
  p23_mul_r2b (by decide) rfl rfl b9_38_24_r2b b9_19_12_r2b (by decide) (by decide)
private theorem b9_65_41_r2b : Pow23Bracket 65 41 D9_r2b 1011528849 1011528855 :=
  p23_mul_r2b (by decide) rfl rfl b9_57_36_r2b b9_8_5_r2b (by decide) (by decide)
private theorem b9_84_53_r2b : Pow23Bracket 84 53 D9_r2b 997914042 997914050 :=
  p23_mul_r2b (by decide) rfl rfl b9_65_41_r2b b9_19_12_r2b (by decide) (by decide)
private theorem b9_168_106_r2b : Pow23Bracket 168 106 D9_r2b 995832435 995832452 :=
  p23_mul_r2b (by decide) rfl rfl b9_84_53_r2b b9_84_53_r2b (by decide) (by decide)
private theorem b9_336_212_r2b : Pow23Bracket 336 212 D9_r2b 991682238 991682273 :=
  p23_mul_r2b (by decide) rfl rfl b9_168_106_r2b b9_168_106_r2b (by decide) (by decide)
private theorem b9_420_265_r2b : Pow23Bracket 420 265 D9_r2b 989613630 989613674 :=
  p23_mul_r2b (by decide) rfl rfl b9_336_212_r2b b9_84_53_r2b (by decide) (by decide)
private theorem b9_485_306_r2b : Pow23Bracket 485 306 D9_r2b 1001022736 1001022787 :=
  p23_mul_r2b (by decide) rfl rfl b9_420_265_r2b b9_65_41_r2b (by decide) (by decide)
private theorem b9_970_612_r2b : Pow23Bracket 970 612 D9_r2b 1002046517 1002046621 :=
  p23_mul_r2b (by decide) rfl rfl b9_485_306_r2b b9_485_306_r2b (by decide) (by decide)
private theorem b9_1054_665_r2b : Pow23Bracket 1054 665 D9_r2b 999956290 999956402 :=
  p23_mul_r2b (by decide) rfl rfl b9_970_612_r2b b9_84_53_r2b (by decide) (by decide)
private theorem b9_1539_971_r2b : Pow23Bracket 1539 971 D9_r2b 1000978981 1000979145 :=
  p23_mul_r2b (by decide) rfl rfl b9_485_306_r2b b9_1054_665_r2b (by decide) (by decide)
private theorem b9_569_359_r2b : Pow23Bracket 569 359 D9_r2b 998934644 998934704 :=
  p23_mul_r2b (by decide) rfl rfl b9_84_53_r2b b9_485_306_r2b (by decide) (by decide)
private theorem b9_2108_1330_r2b : Pow23Bracket 2108 1330 D9_r2b 999912582 999912806 :=
  p23_mul_r2b (by decide) rfl rfl b9_1539_971_r2b b9_569_359_r2b (by decide) (by decide)
private theorem b9_2593_1636_r2b : Pow23Bracket 2593 1636 D9_r2b 1000935228 1000935505 :=
  p23_mul_r2b (by decide) rfl rfl b9_1539_971_r2b b9_1054_665_r2b (by decide) (by decide)

private theorem m19_both :
    FareyBracket 19 12 8 5 ∧ IsBestUpperUpTo 8 5 17 ∧ IsBestLowerUpTo 19 12 17 := by
  have b := farey_tower_both_base
  have s1 := farey_tower_both_repeat_L_eq (t := 1) b.1 b.2.1 b.2.2 rfl rfl rfl (by decide)
  have s2 := farey_tower_both_repeat_U_eq (t := 2) s1.1 s1.2.1 s1.2.2 rfl rfl rfl (by decide)
  exact farey_tower_both_repeat_L_eq (t := 2) s2.1 s2.2.1 s2.2.2 rfl rfl rfl (by decide)

private theorem m19_milestone : FareyMilestone 19 12 8 5 17 19 :=
  ⟨m19_both.1, m19_both.2.1, rfl, by decide, by decide⟩

private theorem m41_milestone : FareyMilestone 19 12 46 29 41 40 := by
  have hbest0 : IsBestUpperUpTo 8 5 (12 + 5) := m19_both.2.1
  have sU := farey_tower_repeat_U 2 m19_both.1 hbest0 (by decide)
  exact ⟨sU.1, sU.2, rfl, by decide, by decide⟩

private theorem low53 : IsBestLowerUpTo 19 12 53 := by
  have s := farey_tower_both_repeat_U_eq (t := 3) m19_both.1 m19_both.2.1 m19_both.2.2
    rfl rfl rfl farey_milestone_94.bracket.hU
  exact s.2.2

private theorem low665 : IsBestLowerUpTo 569 359 665 := by
  have sU3 := farey_tower_both_repeat_U_eq (pU' := 65) (qU' := 41) (t := 3)
    m19_both.1 m19_both.2.1 m19_both.2.2 rfl rfl rfl farey_milestone_94.bracket.hU
  have sL1 := farey_tower_both_repeat_L_eq (pL' := 84) (qL' := 53) (t := 1)
    sU3.1 sU3.2.1 sU3.2.2 rfl rfl rfl farey_milestone_94.bracket.hL
  have sU5 := farey_tower_both_repeat_U_eq (pU' := 485) (qU' := 306) (t := 5)
    sL1.1 sL1.2.1 sL1.2.2 rfl rfl rfl farey_milestone_971.bracket.hU
  have sL1' := farey_tower_both_repeat_L_eq (pL' := 569) (qL' := 359) (t := 1)
    sU5.1 sU5.2.1 sU5.2.2 rfl rfl rfl (p23_lt_one_r2b (p := 569) (q := 359) b9_569_359_r2b (by decide))
  exact sL1'.2.2

private theorem pow2_2108_lt_pow3_1330 : 2 ^ 2108 < 3 ^ 1330 :=
  p23_lt_one_r2b (p := 2108) (q := 1330) b9_2108_1330_r2b (by decide)

private theorem farey_milestone_2301 :
    FareyMilestone 1054 665 2593 1636 2301 1070 :=
  advance_milestone_U_r2b (tU := 1) farey_milestone_1636 (by decide)
    rfl rfl rfl b9_2593_1636_r2b (by decide) (by decide) (by decide)

private abbrev D24_r2b : Nat := 1000000000000000000000000

private theorem b24_19_12_r2b : Pow23Bracket 19 12 D24_r2b 986540368545144239906217 986540368545144239906218 := ⟨by decide, by decide⟩
private theorem b24_8_5_r2b : Pow23Bracket 8 5 D24_r2b 1053497942386831275720164 1053497942386831275720165 := ⟨by decide, by decide⟩
private theorem b24_38_24_r2b : Pow23Bracket 38 24 D24_r2b 973261898769189022397501 973261898769189022397504 :=
  p23_mul_r2b (by decide) rfl rfl b24_19_12_r2b b24_19_12_r2b (by decide) (by decide)
private theorem b24_57_36_r2b : Pow23Bracket 57 36 D24_r2b 960162152302702603251801 960162152302702603251806 :=
  p23_mul_r2b (by decide) rfl rfl b24_38_24_r2b b24_19_12_r2b (by decide) (by decide)
private theorem b24_65_41_r2b : Pow23Bracket 65 41 D24_r2b 1011528851808608503837287 1011528851808608503837294 :=
  p23_mul_r2b (by decide) rfl rfl b24_57_36_r2b b24_8_5_r2b (by decide) (by decide)
private theorem b24_84_53_r2b : Pow23Bracket 84 53 D24_r2b 997914046257311226005978 997914046257311226005987 :=
  p23_mul_r2b (by decide) rfl rfl b24_65_41_r2b b24_19_12_r2b (by decide) (by decide)
private theorem b24_168_106_r2b : Pow23Bracket 168 106 D24_r2b 995832443717639089315900 995832443717639089315919 :=
  p23_mul_r2b (by decide) rfl rfl b24_84_53_r2b b24_84_53_r2b (by decide) (by decide)
private theorem b24_336_212_r2b : Pow23Bracket 336 212 D24_r2b 991682255960644824526501 991682255960644824526540 :=
  p23_mul_r2b (by decide) rfl rfl b24_168_106_r2b b24_168_106_r2b (by decide) (by decide)
private theorem b24_420_265_r2b : Pow23Bracket 420 265 D24_r2b 989613652647265670701808 989613652647265670701857 :=
  p23_mul_r2b (by decide) rfl rfl b24_336_212_r2b b24_84_53_r2b (by decide) (by decide)
private theorem b24_485_306_r2b : Pow23Bracket 485 306 D24_r2b 1001022761796411767220802 1001022761796411767220859 :=
  p23_mul_r2b (by decide) rfl rfl b24_420_265_r2b b24_65_41_r2b (by decide) (by decide)
private theorem b24_970_612_r2b : Pow23Bracket 970 612 D24_r2b 1002046569634515733866784 1002046569634515733866899 :=
  p23_mul_r2b (by decide) rfl rfl b24_485_306_r2b b24_485_306_r2b (by decide) (by decide)
private theorem b24_1054_665_r2b : Pow23Bracket 1054 665 D24_r2b 999956346842238168581403 999956346842238168581528 :=
  p23_mul_r2b (by decide) rfl rfl b24_970_612_r2b b24_84_53_r2b (by decide) (by decide)
private theorem b24_2108_1330_r2b : Pow23Bracket 2108 1330 D24_r2b 999912695590074519742148 999912695590074519742399 :=
  p23_mul_r2b (by decide) rfl rfl b24_1054_665_r2b b24_1054_665_r2b (by decide) (by decide)
private theorem b24_4216_2660_r2b : Pow23Bracket 4216 2660 D24_r2b 999825398802209031920591 999825398802209031921094 :=
  p23_mul_r2b (by decide) rfl rfl b24_2108_1330_r2b b24_2108_1330_r2b (by decide) (by decide)
private theorem b24_8432_5320_r2b : Pow23Bracket 8432 5320 D24_r2b 999650828089996333881938 999650828089996333882945 :=
  p23_mul_r2b (by decide) rfl rfl b24_4216_2660_r2b b24_4216_2660_r2b (by decide) (by decide)
private theorem b24_16864_10640_r2b : Pow23Bracket 16864 10640 D24_r2b 999301778101015403372186 999301778101015403374201 :=
  p23_mul_r2b (by decide) rfl rfl b24_8432_5320_r2b b24_8432_5320_r2b (by decide) (by decide)
private theorem b24_21080_13300_r2b : Pow23Bracket 21080 13300 D24_r2b 999127298813604321887667 999127298813604321890185 :=
  p23_mul_r2b (by decide) rfl rfl b24_16864_10640_r2b b24_4216_2660_r2b (by decide) (by decide)
private theorem b24_23188_14630_r2b : Pow23Bracket 23188 14630 D24_r2b 999040070594340961171051 999040070594340961173821 :=
  p23_mul_r2b (by decide) rfl rfl b24_21080_13300_r2b b24_2108_1330_r2b (by decide) (by decide)
private theorem b24_24242_15295_r2b : Pow23Bracket 24242 15295 D24_r2b 998996459340528915207545 998996459340528915210441 :=
  p23_mul_r2b (by decide) rfl rfl b24_23188_14630_r2b b24_1054_665_r2b (by decide) (by decide)
private theorem b24_24727_15601_r2b : Pow23Bracket 24727 15601 D24_r2b 1000018194753893029532106 1000018194753893029535063 :=
  p23_mul_r2b (by decide) rfl rfl b24_24242_15295_r2b b24_485_306_r2b (by decide) (by decide)
private theorem b24_49454_31202_r2b : Pow23Bracket 49454 31202 D24_r2b 1000036389838835128292125 1000036389838835128298040 :=
  p23_mul_r2b (by decide) rfl rfl b24_24727_15601_r2b b24_24727_15601_r2b (by decide) (by decide)
private theorem b24_50508_31867_r2b : Pow23Bracket 50508 31867 D24_r2b 999992735092541921276053 999992735092541921282093 :=
  p23_mul_r2b (by decide) rfl rfl b24_49454_31202_r2b b24_1054_665_r2b (by decide) (by decide)
private theorem b24_101016_63734_r2b : Pow23Bracket 101016 63734 D24_r2b 999985470237862722926553 999985470237862722938634 :=
  p23_mul_r2b (by decide) rfl rfl b24_50508_31867_r2b b24_50508_31867_r2b (by decide) (by decide)
private theorem b24_125743_79335_r2b : Pow23Bracket 125743 79335 D24_r2b 1000003664727390306246643 1000003664727390306261683 :=
  p23_mul_r2b (by decide) rfl rfl b24_101016_63734_r2b b24_24727_15601_r2b (by decide) (by decide)
private theorem b24_176251_111202_r2b : Pow23Bracket 176251 111202 D24_r2b 999996399793308322173034 999996399793308322194115 :=
  p23_mul_r2b (by decide) rfl rfl b24_50508_31867_r2b b24_125743_79335_r2b (by decide) (by decide)
private theorem b24_75235_47468_r2b : Pow23Bracket 75235 47468 D24_r2b 1000010929714251747552781 1000010929714251747561779 :=
  p23_mul_r2b (by decide) rfl rfl b24_24727_15601_r2b b24_50508_31867_r2b (by decide) (by decide)

private theorem farey_milestone_79335 :
    FareyMilestone 50508 31867 75235 47468 79335 91494 :=
  advance_milestone_U_r2b (tU := 1) farey_milestone_47468 (by decide)
    rfl rfl rfl b24_75235_47468_r2b (by decide) (by decide) (by decide)

private theorem farey_milestone_190537_r2b :
    FareyMilestone 176251 111202 125743 79335 190537 272872 :=
  advance_milestone_r2b (tU := 2) (tL := 1) farey_milestone_47468 (by decide)
    rfl rfl rfl rfl rfl b24_125743_79335_r2b b24_176251_111202_r2b
    (by decide) (by decide) (by decide) (by decide)

private theorem farey_band_shifted_cold_margin
    {pU qU cU pU' qU' R' R'' c' pL' qL' c_eff : Nat}
    (hcU : 1 ≤ cU) (hc' : 1 ≤ c')
    (hmU : (cU + 1) * 3 ^ qU ≤ cU * 2 ^ pU) (hU2 : 2 ^ pU < 2 * 3 ^ qU)
    (hbestL' : IsBestLowerUpTo pL' qL' R')
    (hsum_lt : 2 ^ (pU + pL') < 3 ^ (qU + qL'))
    (hbestU' : IsBestUpperUpTo pU' qU' R'')
    (hmU' : (c' + 1) * 3 ^ qU' ≤ c' * 2 ^ pU')
    (hc_eff : (c_eff + 1) * (cU * c') ≤ c_eff * ((cU + 1) * (c' + 1)))
    (b : Block) (hr_lo : qU < b.r) (hr_hi1 : b.r - qU < R') (hr_hi2 : b.r - qU < R'')
    (hcon : 3 ^ b.r < 2 ^ (b.r + b.e)) :
    (c_eff + 1) * 3 ^ b.r ≤ c_eff * 2 ^ (b.r + b.e) := by
  have hpU_lt : pU < b.r + b.e := by
    have hq1 : qU + 1 ≤ b.r := by omega
    have h3q : 2 * 3 ^ qU < 3 ^ (qU + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 0 < 3 ^ qU := Nat.pow_pos (by decide)
      omega
    have hpow_le : 3 ^ (qU + 1) ≤ 3 ^ b.r := Nat.pow_le_pow_right (by decide : 0 < 3) hq1
    have hlt2 : 2 ^ pU < 2 ^ (b.r + b.e) := Nat.lt_trans (Nat.lt_trans hU2 h3q) (Nat.lt_of_le_of_lt hpow_le hcon)
    exact lt_of_pow2_lt_pow2_r2b hlt2
  let r' := b.r - qU
  let k' := (b.r + b.e) - pU
  have hr'_pos : 1 ≤ r' := by dsimp only [r']; omega
  have hr_eq : qU + r' = b.r := by dsimp only [r']; omega
  have hk_eq : pU + k' = b.r + b.e := by dsimp only [k']; omega
  have h3lt2_sub : 3 ^ r' < 2 ^ k' := by
    have hne : 2 ^ k' ≠ 3 ^ r' := by
      intro heq
      rcases Nat.lt_or_ge k' r' with hlt | hge
      · have h2le3 : 2 ^ k' < 3 ^ r' := by
          calc 2 ^ k' ≤ 2 ^ r' := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hlt)
            _ < 3 ^ r' := pow_lt_pow_left_r2b (by decide : 2 < 3) hr'_pos
        omega
      · have hsp : k' = r' + (k' - r') := by omega
        rw [hsp] at heq
        exact pow2_ne_pow3_of_pos (e := k' - r') hr'_pos heq
    rcases Nat.lt_or_gt_of_ne hne with h2lt3 | h3lt2
    · exfalso
      have hL' := hbestL' k' r' hr'_pos hr_hi1 h2lt3
      have h3 : 2 ^ pU * (2 ^ k' * 3 ^ qL') = 2 ^ (pU + k') * 3 ^ qL' := by
        rw [Nat.pow_add 2 pU k']; ac_rfl
      have h4 : 2 ^ pU * (2 ^ pL' * 3 ^ r') = 2 ^ (pU + pL') * 3 ^ r' := by
        rw [Nat.pow_add 2 pU pL']; ac_rfl
      have hcomb : 2 ^ (pU + k') * 3 ^ (qU + qL') < 3 ^ (qU + qL') * 3 ^ (qU + r') := by
        have hm1 : 2 ^ (pU + k') * 3 ^ (qU + qL') = 3 ^ qU * (2 ^ (pU + k') * 3 ^ qL') := by
          rw [Nat.pow_add 3 qU qL']; ac_rfl
        have hm2 : 3 ^ qU * (2 ^ (pU + pL') * 3 ^ r') < 3 ^ qU * (3 ^ (qU + qL') * 3 ^ r') :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hsum_lt (Nat.pow_pos (by decide)))
            (Nat.pow_pos (by decide))
        have hm3 : 3 ^ qU * (3 ^ (qU + qL') * 3 ^ r') = 3 ^ (qU + qL') * 3 ^ (qU + r') := by
          rw [Nat.pow_add 3 qU r']; ac_rfl
        have hstep : 3 ^ qU * (2 ^ (pU + k') * 3 ^ qL') ≤ 3 ^ qU * (2 ^ (pU + pL') * 3 ^ r') := by
          rw [← h3, ← h4]
          exact Nat.mul_le_mul_left (3 ^ qU) (Nat.mul_le_mul_left (2 ^ pU) hL')
        rw [hm1]
        exact Nat.lt_of_le_of_lt hstep (by rw [← hm3]; exact hm2)
      rw [hk_eq, hr_eq] at hcomb
      have hcomb' : 2 ^ (b.r + b.e) * 3 ^ (qU + qL') < 3 ^ b.r * 3 ^ (qU + qL') := by
        rw [Nat.mul_comm (3 ^ b.r) (3 ^ (qU + qL'))]
        exact hcomb
      have hlt_orig := Nat.lt_of_mul_lt_mul_right hcomb'
      omega
    · exact h3lt2
  have hU' := hbestU' k' r' hr'_pos hr_hi2 h3lt2_sub
  have hmarg' : (c' + 1) * 3 ^ r' ≤ c' * 2 ^ k' := by
    have hm1 : (c' + 1) * 3 ^ qU' * 3 ^ r' ≤ c' * 2 ^ pU' * 3 ^ r' :=
      Nat.mul_le_mul_right (3 ^ r') hmU'
    have hm2 : c' * (2 ^ pU' * 3 ^ r') ≤ c' * (2 ^ k' * 3 ^ qU') :=
      Nat.mul_le_mul_left c' hU'
    have hL1 : (c' + 1) * 3 ^ qU' * 3 ^ r' = 3 ^ qU' * ((c' + 1) * 3 ^ r') := by ac_rfl
    have hM1 : c' * 2 ^ pU' * 3 ^ r' = c' * (2 ^ pU' * 3 ^ r') := by ac_rfl
    have hR1 : c' * (2 ^ k' * 3 ^ qU') = 3 ^ qU' * (c' * 2 ^ k') := by ac_rfl
    rw [hL1, hM1] at hm1
    rw [hR1] at hm2
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hm1 hm2) (Nat.pow_pos (by decide))
  have hprod : ((cU + 1) * (c' + 1)) * 3 ^ b.r ≤ (cU * c') * 2 ^ (b.r + b.e) := by
    have hm := Nat.mul_le_mul hmU hmarg'
    have hL : (cU + 1) * 3 ^ qU * ((c' + 1) * 3 ^ r') =
        ((cU + 1) * (c' + 1)) * 3 ^ b.r := by
      rw [← hr_eq, Nat.pow_add 3 qU r']; ac_rfl
    have hR : cU * 2 ^ pU * (c' * 2 ^ k') = (cU * c') * 2 ^ (b.r + b.e) := by
      rw [← hk_eq, Nat.pow_add 2 pU k']; ac_rfl
    rwa [hL, hR] at hm
  have h1 := Nat.mul_le_mul_right (3 ^ b.r) hc_eff
  have h2 := Nat.mul_le_mul_left c_eff hprod
  have hL1 : (c_eff + 1) * (cU * c') * 3 ^ b.r = (cU * c') * ((c_eff + 1) * 3 ^ b.r) := by ac_rfl
  have hM1 : c_eff * ((cU + 1) * (c' + 1)) * 3 ^ b.r =
      c_eff * (((cU + 1) * (c' + 1)) * 3 ^ b.r) := by ac_rfl
  have hR1 : c_eff * ((cU * c') * 2 ^ (b.r + b.e)) =
      (cU * c') * (c_eff * 2 ^ (b.r + b.e)) := by ac_rfl
  rw [hL1, hM1] at h1
  rw [hR1] at h2
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) (Nat.mul_pos hcU hc')

private theorem farey_milestone_cold_margin {pL qL pU qU R c : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (b : Block) (hr1 : 1 ≤ b.r) (hrR : b.r < R) (hcon : 3 ^ b.r < 2 ^ (b.r + b.e)) :
    (c + 1) * 3 ^ b.r ≤ c * 2 ^ (b.r + b.e) := by
  have hrat := hm.best (b.r + b.e) b.r hr1 hrR hcon
  have hm1 : (c + 1) * 3 ^ qU * 3 ^ b.r ≤ c * 2 ^ pU * 3 ^ b.r :=
    Nat.mul_le_mul_right (3 ^ b.r) hm.hmargin
  have hm2 : c * (2 ^ pU * 3 ^ b.r) ≤ c * (2 ^ (b.r + b.e) * 3 ^ qU) :=
    Nat.mul_le_mul_left c hrat
  have hL1 : (c + 1) * 3 ^ qU * 3 ^ b.r = 3 ^ qU * ((c + 1) * 3 ^ b.r) := by ac_rfl
  have hM1 : c * 2 ^ pU * 3 ^ b.r = c * (2 ^ pU * 3 ^ b.r) := by ac_rfl
  have hR1 : c * (2 ^ (b.r + b.e) * 3 ^ qU) = 3 ^ qU * (c * 2 ^ (b.r + b.e)) := by ac_rfl
  rw [hL1, hM1] at hm1
  rw [hR1] at hm2
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans hm1 hm2) (Nat.pow_pos (by decide))

/-! ## Section 3: Per-Odd-Step Farey Contraction Engine (`17 * conSumR < 7 * N * expSumR`) -/

private theorem contractive_per_odd_step_from_margin
    {b : Block} {N r_hi c_eff x_min : Nat}
    (hr1 : 1 ≤ b.r) (hc1 : 1 ≤ c_eff)
    (hr_hi : b.r ≤ r_hi) (hrN : r_hi < N)
    (hmarg : (c_eff + 1) * 3 ^ b.r ≤ c_eff * 2 ^ (b.r + b.e))
    (hstep : N * (x_min + 1) * c_eff ≤ (N - r_hi) * x_min * (c_eff + 1)) :
    (N + 1) ^ b.r * (3 ^ b.r * (x_min + 1)) ≤ N ^ b.r * (2 ^ (b.r + b.e) * x_min) := by
  have hbern := reverse_bernoulli_nat b.r N 1 (by omega)
  rw [Nat.mul_one] at hbern
  have hN_le : N - r_hi ≤ N - b.r := by omega
  have hstep' : N * (x_min + 1) * c_eff ≤ (N - b.r) * x_min * (c_eff + 1) := by
    have hm := Nat.mul_le_mul_right (c_eff + 1) (Nat.mul_le_mul_right x_min hN_le)
    exact Nat.le_trans hstep hm
  have hmul1 : (N + 1) ^ b.r * (3 ^ b.r * (x_min + 1)) * (N * c_eff) ≤
      (N + 1) ^ b.r * 3 ^ b.r * ((N - b.r) * x_min * (c_eff + 1)) := by
    have hL : (N + 1) ^ b.r * (3 ^ b.r * (x_min + 1)) * (N * c_eff) =
        (N + 1) ^ b.r * 3 ^ b.r * (N * (x_min + 1) * c_eff) := by ac_rfl
    rw [hL]
    exact Nat.mul_le_mul_left ((N + 1) ^ b.r * 3 ^ b.r) hstep'
  have hmul2 : (N + 1) ^ b.r * 3 ^ b.r * ((N - b.r) * x_min * (c_eff + 1)) ≤
      N ^ (b.r + 1) * x_min * (c_eff * 2 ^ (b.r + b.e)) := by
    have hL : (N + 1) ^ b.r * 3 ^ b.r * ((N - b.r) * x_min * (c_eff + 1)) =
        ((N + 1) ^ b.r * (N - b.r)) * ((c_eff + 1) * 3 ^ b.r) * x_min := by ac_rfl
    have hR : N ^ (b.r + 1) * x_min * (c_eff * 2 ^ (b.r + b.e)) =
        N ^ (b.r + 1) * (c_eff * 2 ^ (b.r + b.e)) * x_min := by ac_rfl
    rw [hL, hR]
    exact Nat.mul_le_mul_right x_min (Nat.mul_le_mul hbern hmarg)
  have hcomb := Nat.le_trans hmul1 hmul2
  have hpowN : N ^ (b.r + 1) = N ^ b.r * N := by rw [Nat.pow_succ]
  have hL_c : (N + 1) ^ b.r * (3 ^ b.r * (x_min + 1)) * (N * c_eff) =
      (N * c_eff) * ((N + 1) ^ b.r * (3 ^ b.r * (x_min + 1))) := by ac_rfl
  have hR_c : N ^ (b.r + 1) * x_min * (c_eff * 2 ^ (b.r + b.e)) =
      (N * c_eff) * (N ^ b.r * (2 ^ (b.r + b.e) * x_min)) := by
    rw [hpowN]; ac_rfl
  rw [hL_c, hR_c] at hcomb
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos (by omega) hc1)

private theorem contractive_per_odd_step_from_delta
    {b : Block} {N r_hi c_eff X0 x_min : Nat}
    (hr1 : 1 ≤ b.r) (hx : X0 ≤ x_min) (hc1 : 1 ≤ c_eff)
    (hr_hi : b.r ≤ r_hi) (hrN : r_hi < N)
    (hmarg : (c_eff + 1) * 3 ^ b.r ≤ c_eff * 2 ^ (b.r + b.e))
    (hdelta_pos : 1 ≤ (N - r_hi) * (c_eff + 1) - N * c_eff)
    (hdelta_X0 : N * c_eff ≤ ((N - r_hi) * (c_eff + 1) - N * c_eff) * X0) :
    (N + 1) ^ b.r * (3 ^ b.r * (x_min + 1)) ≤ N ^ b.r * (2 ^ (b.r + b.e) * x_min) := by
  let Δ := (N - r_hi) * (c_eff + 1) - N * c_eff
  have hΔ_eq : N * c_eff + Δ = (N - r_hi) * (c_eff + 1) := by
    dsimp only [Δ]; omega
  have hΔ_le : N * c_eff ≤ Δ * x_min :=
    Nat.le_trans hdelta_X0 (Nat.mul_le_mul_left Δ hx)
  have hstep : N * (x_min + 1) * c_eff ≤ (N - r_hi) * x_min * (c_eff + 1) := by
    have hL : N * (x_min + 1) * c_eff = (N * c_eff) * x_min + N * c_eff := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]; ac_rfl
    have hR : (N - r_hi) * x_min * (c_eff + 1) = (N * c_eff) * x_min + Δ * x_min := by
      have ha : (N - r_hi) * x_min * (c_eff + 1) = ((N - r_hi) * (c_eff + 1)) * x_min := by ac_rfl
      rw [ha, ← hΔ_eq, Nat.add_mul]
    rw [hL, hR]
    omega
  exact contractive_per_odd_step_from_margin hr1 hc1 hr_hi hrN hmarg hstep

private theorem contractive_per_odd_step_shrink
    {b : Block} {N x_min x_next : Nat}
    (hx1 : 1 ≤ x_min) (hxb : x_min ≤ blockX b)
    (hmarg_step : (N + 1) ^ b.r * (3 ^ b.r * (x_min + 1)) ≤ N ^ b.r * (2 ^ (b.r + b.e) * x_min))
    (htr : 2 ^ (b.r + b.e) * x_next = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r)) :
    (N + 1) ^ b.r * x_next < N ^ b.r * blockX b := by
  have h2r_pos : 1 ≤ 2 ^ b.r := Nat.pow_pos (by decide)
  have h2le3 : 2 ^ b.r ≤ 3 ^ b.r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) b.r
  have hlt1 : 2 ^ (b.r + b.e) * x_next < 3 ^ b.r * (blockX b + 1) := by
    rw [htr, Nat.mul_add, Nat.mul_one]
    omega
  have hx_cmp : (blockX b + 1) * x_min ≤ (x_min + 1) * blockX b := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm (blockX b) x_min]
    omega
  have hpos_scale : 0 < (N + 1) ^ b.r * x_min := Nat.mul_pos (Nat.pow_pos (by omega)) hx1
  have h1 : (N + 1) ^ b.r * x_min * (2 ^ (b.r + b.e) * x_next) <
      (N + 1) ^ b.r * x_min * (3 ^ b.r * (blockX b + 1)) :=
    Nat.mul_lt_mul_of_pos_left hlt1 hpos_scale
  have h2 : (N + 1) ^ b.r * x_min * (3 ^ b.r * (blockX b + 1)) ≤
      (N + 1) ^ b.r * (3 ^ b.r * (x_min + 1)) * blockX b := by
    have hL : (N + 1) ^ b.r * x_min * (3 ^ b.r * (blockX b + 1)) =
        (N + 1) ^ b.r * 3 ^ b.r * ((blockX b + 1) * x_min) := by ac_rfl
    have hR : (N + 1) ^ b.r * (3 ^ b.r * (x_min + 1)) * blockX b =
        (N + 1) ^ b.r * 3 ^ b.r * ((x_min + 1) * blockX b) := by ac_rfl
    rw [hL, hR]
    exact Nat.mul_le_mul_left _ hx_cmp
  have h3 : (N + 1) ^ b.r * (3 ^ b.r * (x_min + 1)) * blockX b ≤
      N ^ b.r * (2 ^ (b.r + b.e) * x_min) * blockX b :=
    Nat.mul_le_mul_right (blockX b) hmarg_step
  have hcomb := Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)
  have hL_c : (N + 1) ^ b.r * x_min * (2 ^ (b.r + b.e) * x_next) =
      (x_min * 2 ^ (b.r + b.e)) * ((N + 1) ^ b.r * x_next) := by ac_rfl
  have hR_c : N ^ b.r * (2 ^ (b.r + b.e) * x_min) * blockX b =
      (x_min * 2 ^ (b.r + b.e)) * (N ^ b.r * blockX b) := by ac_rfl
  rw [hL_c, hR_c] at hcomb
  exact Nat.lt_of_mul_lt_mul_left hcomb

private theorem validChain_per_odd_step_product {N : Nat} (hN : 1 ≤ N) :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      (∀ b ∈ bs, 3 ^ b.r < 2 ^ (b.r + b.e) → ∀ x_next : Nat,
        2 ^ (b.r + b.e) * x_next = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) →
        (N + 1) ^ b.r * x_next < N ^ b.r * blockX b) →
      ∀ b0 rest, bs = b0 :: rest →
      (N + 1) ^ conSumR bs * 2 ^ expSumR bs * (2 ^ r_end * u_end - 1) <
        N ^ conSumR bs * 3 ^ expSumR bs * blockX b0 := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hpos hstep_con b0 rest' heq
    cases heq
    have hb := hpos b (List.mem_cons_self _ _)
    have hxb_pos : 1 ≤ blockX b := blockX_pos_of_pos_r2b hb
    cases rest with
    | nil =>
      rcases hvc with ⟨_, htr⟩
      have hxtr := block_x_transition_eq hb.2.2 hu_end htr
      simp only [conSumR, expSumR, Nat.add_zero]
      by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
      · have hnot : ¬ (3 ^ b.r < 2 ^ (b.r + b.e)) := by omega
        simp only [hexp, hnot, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
        exact expansive_block_x_mul_bound hb.2.1 hxb_pos hxtr
      · have hne := pow2_ne_pow3_of_pos (e := b.e) hb.1
        have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by omega
        simp only [hexp, hcon, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
        exact hstep_con b (List.mem_cons_self _ _) hcon (2 ^ r_end * u_end - 1) hxtr
    | cons b1 tail =>
      rcases hvc with ⟨_, htr, hrest⟩
      have hb1 := hpos b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hxtr : 2 ^ (b.r + b.e) * blockX b1 = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) :=
        block_x_transition_eq hb.2.2 hb1.2.2 htr
      have hpos_tail : ∀ x ∈ b1 :: tail, 1 ≤ x.r ∧ 1 ≤ x.e ∧ 1 ≤ x.u :=
        fun x hx => hpos x (List.mem_cons_of_mem _ hx)
      have hstep_tail : ∀ x ∈ b1 :: tail, 3 ^ x.r < 2 ^ (x.r + x.e) → ∀ x_next : Nat,
          2 ^ (x.r + x.e) * x_next = 3 ^ x.r * blockX x + (3 ^ x.r - 2 ^ x.r) →
          (N + 1) ^ x.r * x_next < N ^ x.r * blockX x :=
        fun x hx => hstep_con x (List.mem_cons_of_mem _ hx)
      have hrec := ih r_end u_end hrest hr_end hu_end hpos_tail hstep_tail b1 tail rfl
      have hc_cons : conSumR (b :: b1 :: tail) =
          (if 3 ^ b.r < 2 ^ (b.r + b.e) then b.r else 0) + conSumR (b1 :: tail) := rfl
      have he_cons : expSumR (b :: b1 :: tail) =
          (if 2 ^ (b.r + b.e) < 3 ^ b.r then b.r else 0) + expSumR (b1 :: tail) := rfl
      rw [hc_cons, he_cons]
      by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
      · have hnot : ¬ (3 ^ b.r < 2 ^ (b.r + b.e)) := by omega
        simp only [hexp, hnot, ↓reduceIte, Nat.zero_add]
        have hstep := expansive_block_x_mul_bound hb.2.1 hxb_pos hxtr
        rw [Nat.pow_add 2 b.r, Nat.pow_add 3 b.r]
        have h1 := Nat.mul_lt_mul_of_pos_left hrec (Nat.pow_pos (a := 2) (n := b.r) (by decide))
        have h2 := Nat.mul_lt_mul_of_pos_left hstep
          (Nat.mul_pos (Nat.pow_pos (a := N) (n := conSumR (b1 :: tail)) hN)
            (Nat.pow_pos (a := 3) (n := expSumR (b1 :: tail)) (by decide)))
        have ha1 : 2 ^ b.r * ((N + 1) ^ conSumR (b1 :: tail) *
              2 ^ expSumR (b1 :: tail) * (2 ^ r_end * u_end - 1)) =
            (N + 1) ^ conSumR (b1 :: tail) * (2 ^ b.r * 2 ^ expSumR (b1 :: tail)) *
              (2 ^ r_end * u_end - 1) := by ac_rfl
        have ha2 : 2 ^ b.r * (N ^ conSumR (b1 :: tail) *
              3 ^ expSumR (b1 :: tail) * blockX b1) =
            (N ^ conSumR (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              (2 ^ b.r * blockX b1) := by ac_rfl
        have ha3 : (N ^ conSumR (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              (3 ^ b.r * blockX b) =
            N ^ conSumR (b1 :: tail) * (3 ^ b.r * 3 ^ expSumR (b1 :: tail)) *
              blockX b := by ac_rfl
        rw [ha1, ha2] at h1
        rw [ha3] at h2
        exact Nat.lt_trans h1 h2
      · have hne := pow2_ne_pow3_of_pos (e := b.e) hb.1
        have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by omega
        simp only [hexp, hcon, ↓reduceIte, Nat.zero_add]
        have hstep := hstep_con b (List.mem_cons_self _ _) hcon (blockX b1) hxtr
        rw [Nat.pow_add (N + 1) b.r, Nat.pow_add N b.r]
        have h1 := Nat.mul_lt_mul_of_pos_left hrec (Nat.pow_pos (a := N + 1) (n := b.r) (by omega))
        have h2 := Nat.mul_lt_mul_of_pos_left hstep
          (Nat.mul_pos (Nat.pow_pos (a := N) (n := conSumR (b1 :: tail)) hN)
            (Nat.pow_pos (a := 3) (n := expSumR (b1 :: tail)) (by decide)))
        have ha1 : (N + 1) ^ b.r * ((N + 1) ^ conSumR (b1 :: tail) *
              2 ^ expSumR (b1 :: tail) * (2 ^ r_end * u_end - 1)) =
            ((N + 1) ^ b.r * (N + 1) ^ conSumR (b1 :: tail)) *
              2 ^ expSumR (b1 :: tail) * (2 ^ r_end * u_end - 1) := by ac_rfl
        have ha2 : (N + 1) ^ b.r * (N ^ conSumR (b1 :: tail) *
              3 ^ expSumR (b1 :: tail) * blockX b1) =
            (N ^ conSumR (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              ((N + 1) ^ b.r * blockX b1) := by ac_rfl
        have ha3 : (N ^ conSumR (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              (N ^ b.r * blockX b) =
            (N ^ b.r * N ^ conSumR (b1 :: tail)) *
              3 ^ expSumR (b1 :: tail) * blockX b := by ac_rfl
        rw [ha1, ha2] at h1
        rw [ha3] at h2
        exact Nat.lt_trans h1 h2

private theorem cycle_per_odd_step_contractive_17_7 {N : Nat}
    (hN150 : 150 ≤ N)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hstep_con : ∀ b ∈ b0 :: bs, 3 ^ b.r < 2 ^ (b.r + b.e) → ∀ x_next : Nat,
      2 ^ (b.r + b.e) * x_next = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) →
      (N + 1) ^ b.r * x_next < N ^ b.r * blockX b) :
    17 * conSumR (b0 :: bs) < 7 * N * expSumR (b0 :: bs) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hprod := validChain_per_odd_step_product (by omega : 1 ≤ N)
    (b0 :: bs) b0.r b0.u hcyc hb0.1 hb0.2.2 hpos hstep_con b0 bs rfl
  have hx_eq : 2 ^ b0.r * b0.u - 1 = blockX b0 := rfl
  rw [hx_eq] at hprod
  have hlt : (N + 1) ^ conSumR (b0 :: bs) * 2 ^ expSumR (b0 :: bs) <
      N ^ conSumR (b0 :: bs) * 3 ^ expSumR (b0 :: bs) :=
    Nat.lt_of_mul_lt_mul_right hprod
  let C := conSumR (b0 :: bs)
  let S := expSumR (b0 :: bs)
  rcases Nat.lt_or_ge (17 * C) (7 * N * S) with hok | hbad
  · exact hok
  · exfalso
    have hpow17 : ((N + 1) ^ C * 2 ^ S) ^ 17 < (N ^ C * 3 ^ S) ^ 17 :=
      pow_lt_pow_left_r2b hlt (by decide)
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul (N + 1) C 17, ← Nat.pow_mul N C 17,
        ← Nat.pow_mul 2 S 17, ← Nat.pow_mul 3 S 17] at hpow17
    have hpow17_mul10 : 10 ^ (7 * S) * ((N + 1) ^ (C * 17) * 2 ^ (S * 17)) <
        10 ^ (7 * S) * (N ^ (C * 17) * 3 ^ (S * 17)) :=
      Nat.mul_lt_mul_of_pos_left hpow17 (Nat.pow_pos (by decide))
    have hC17_ge : N * (7 * S) ≤ C * 17 := by
      have h1 : N * (7 * S) = 7 * N * S := by ac_rfl
      have h2 : C * 17 = 17 * C := by ac_rfl
      omega
    have h27 := pow_succ_ge_27_div_10_mul_pow hN150
    have h27_S : 27 ^ (7 * S) * N ^ (N * (7 * S)) ≤ 10 ^ (7 * S) * (N + 1) ^ (N * (7 * S)) := by
      have hp := Nat.pow_le_pow_left h27 (7 * S)
      rw [Nat.mul_pow 27 (N ^ N) (7 * S), Nat.mul_pow 10 ((N + 1) ^ N) (7 * S),
          ← Nat.pow_mul N N (7 * S), ← Nat.pow_mul (N + 1) N (7 * S)] at hp
      exact hp
    let d := C * 17 - N * (7 * S)
    have hsplit : C * 17 = N * (7 * S) + d := by dsimp only [d]; omega
    have hN_le : N ^ d ≤ (N + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    have hbig : 27 ^ (7 * S) * N ^ (C * 17) ≤ 10 ^ (7 * S) * (N + 1) ^ (C * 17) := by
      rw [hsplit, Nat.pow_add N, Nat.pow_add (N + 1)]
      have hm := Nat.mul_le_mul h27_S hN_le
      have hL : 27 ^ (7 * S) * N ^ (N * (7 * S)) * N ^ d =
          27 ^ (7 * S) * (N ^ (N * (7 * S)) * N ^ d) := by ac_rfl
      have hR : 10 ^ (7 * S) * (N + 1) ^ (N * (7 * S)) * (N + 1) ^ d =
          10 ^ (7 * S) * ((N + 1) ^ (N * (7 * S)) * (N + 1) ^ d) := by ac_rfl
      rwa [hL, hR] at hm
    have hbase : 10 ^ 7 * 3 ^ 17 ≤ 27 ^ 7 * 2 ^ 17 := by decide
    have hbase_S : 10 ^ (7 * S) * 3 ^ (S * 17) ≤ 27 ^ (7 * S) * 2 ^ (S * 17) := by
      have hp := Nat.pow_le_pow_left hbase S
      rw [Nat.mul_pow (10 ^ 7) (3 ^ 17) S, Nat.mul_pow (27 ^ 7) (2 ^ 17) S,
          ← Nat.pow_mul 10 7 S, ← Nat.pow_mul 3 17 S,
          ← Nat.pow_mul 27 7 S, ← Nat.pow_mul 2 17 S,
          Nat.mul_comm 17 S] at hp
      exact hp
    have hcomb1 : 10 ^ (7 * S) * (N ^ (C * 17) * 3 ^ (S * 17)) ≤
        N ^ (C * 17) * (27 ^ (7 * S) * 2 ^ (S * 17)) := by
      have hm := Nat.mul_le_mul_left (N ^ (C * 17)) hbase_S
      have hL : N ^ (C * 17) * (10 ^ (7 * S) * 3 ^ (S * 17)) =
          10 ^ (7 * S) * (N ^ (C * 17) * 3 ^ (S * 17)) := by ac_rfl
      rwa [hL] at hm
    have hcomb2 : N ^ (C * 17) * (27 ^ (7 * S) * 2 ^ (S * 17)) ≤
        10 ^ (7 * S) * ((N + 1) ^ (C * 17) * 2 ^ (S * 17)) := by
      have hm := Nat.mul_le_mul_right (2 ^ (S * 17)) hbig
      have hL : 27 ^ (7 * S) * N ^ (C * 17) * 2 ^ (S * 17) =
          N ^ (C * 17) * (27 ^ (7 * S) * 2 ^ (S * 17)) := by ac_rfl
      have hR : 10 ^ (7 * S) * (N + 1) ^ (C * 17) * 2 ^ (S * 17) =
          10 ^ (7 * S) * ((N + 1) ^ (C * 17) * 2 ^ (S * 17)) := by ac_rfl
      rwa [hL, hR] at hm
    have hcontra := Nat.le_trans hcomb1 hcomb2
    omega

-- Concrete band-margin dispatchers (all 12 rows from blueprint §3.4)

private theorem r2b1a_band_step_shrink
    {b : Block} {x_min x_next : Nat}
    (hr1 : 1 ≤ b.r) (hbr : b.r ≤ 65)
    (hxm : 308707388 ≤ x_min) (hxb : x_min ≤ blockX b)
    (hcon : 3 ^ b.r < 2 ^ (b.r + b.e))
    (htr : 2 ^ (b.r + b.e) * x_next = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r)) :
    (3700 + 1) ^ b.r * x_next < 3700 ^ b.r * blockX b := by
  have hx1 : 1 ≤ x_min := by omega
  apply contractive_per_odd_step_shrink hx1 hxb _ htr
  rcases Nat.lt_or_ge b.r 17 with h16 | h17
  · -- Band 1: 1..16 via m19_milestone (c = 19)
    have hmarg := farey_milestone_cold_margin m19_milestone b hr1 h16 hcon
    exact contractive_per_odd_step_from_delta (X0 := 308707388) (r_hi := 16) (c_eff := 19)
      hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
  · rcases Nat.lt_or_ge b.r 41 with h40 | h41
    · -- Band 2: 17..40 via m41_milestone (c = 40)
      have hmarg := farey_milestone_cold_margin m41_milestone b hr1 h40 hcon
      exact contractive_per_odd_step_from_delta (X0 := 308707388) (r_hi := 40) (c_eff := 40)
        hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
    · rcases Nat.eq_or_lt_of_le h41 with hr41 | h42
      · -- Band 3: r = 41 via farey_milestone_94 (c = 87)
        have hmarg := farey_milestone_cold_margin farey_milestone_94 b hr1 (by omega) hcon
        exact contractive_per_odd_step_from_delta (X0 := 308707388) (r_hi := 41) (c_eff := 87)
          hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
      · -- Band 4a: 42..65 (≤ 81) via shifted cold margin (c_eff = 28)
        have hmarg := farey_band_shifted_cold_margin
          (pU := 65) (qU := 41) (cU := 87)
          (pU' := 46) (qU' := 29) (R' := 53) (R'' := 41) (c' := 40)
          (pL' := 19) (qL' := 12) (c_eff := 28)
          (by decide) (by decide)
          farey_milestone_94.hmargin farey_milestone_94.hltTwo
          low53 farey_milestone_94.bracket.hL
          m41_milestone.best m41_milestone.hmargin
          (by decide) b h42 (by omega) (by omega) hcon
        exact contractive_per_odd_step_from_delta (X0 := 308707388) (r_hi := 81) (c_eff := 28)
          hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)

private theorem r2b2_40_49_band_step_shrink
    {b : Block} {x_min x_next : Nat}
    (hr1 : 1 ≤ b.r) (hbr : b.r ≤ 176)
    (hxm : 984572891246 ≤ x_min) (hxb : x_min ≤ blockX b)
    (hcon : 3 ^ b.r < 2 ^ (b.r + b.e))
    (htr : 2 ^ (b.r + b.e) * x_next = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r)) :
    (180000 + 1) ^ b.r * x_next < 180000 ^ b.r * blockX b := by
  have hx1 : 1 ≤ x_min := by omega
  apply contractive_per_odd_step_shrink hx1 hxb _ htr
  rcases Nat.lt_or_ge b.r 94 with h93 | h94
  · have hmarg := farey_milestone_cold_margin farey_milestone_94 b hr1 h93 hcon
    exact contractive_per_odd_step_from_delta (X0 := 984572891246) (r_hi := 93) (c_eff := 87)
      hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
  · have hmarg := farey_milestone_cold_margin farey_milestone_971 b hr1 (by omega) hcon
    exact contractive_per_odd_step_from_delta (X0 := 984572891246) (r_hi := 176) (c_eff := 978)
      hr1 hxm (by decide) hbr (by decide) hmarg (by decide) (by decide)

private theorem r2b2_50_61_band_step_shrink
    {b : Block} {x_min x_next : Nat}
    (hr1 : 1 ≤ b.r) (hbr : b.r ≤ 219)
    (hxm : 294401826925108 ≤ x_min) (hxb : x_min ≤ blockX b)
    (hcon : 3 ^ b.r < 2 ^ (b.r + b.e))
    (htr : 2 ^ (b.r + b.e) * x_next = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r)) :
    (215000 + 1) ^ b.r * x_next < 215000 ^ b.r * blockX b := by
  have hx1 : 1 ≤ x_min := by omega
  apply contractive_per_odd_step_shrink hx1 hxb _ htr
  rcases Nat.lt_or_ge b.r 94 with h93 | h94
  · have hmarg := farey_milestone_cold_margin farey_milestone_94 b hr1 h93 hcon
    exact contractive_per_odd_step_from_delta (X0 := 294401826925108) (r_hi := 93) (c_eff := 87)
      hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
  · have hmarg := farey_milestone_cold_margin farey_milestone_971 b hr1 (by omega) hcon
    exact contractive_per_odd_step_from_delta (X0 := 294401826925108) (r_hi := 219) (c_eff := 978)
      hr1 hxm (by decide) hbr (by decide) hmarg (by decide) (by decide)

private theorem r2b2_62_454_band_step_shrink
    {b : Block} {x_min x_next : Nat}
    (hr1 : 1 ≤ b.r) (hbr : b.r ≤ 1635)
    (hxm : 1252079937961456250 ≤ x_min) (hxb : x_min ≤ blockX b)
    (hcon : 3 ^ b.r < 2 ^ (b.r + b.e))
    (htr : 2 ^ (b.r + b.e) * x_next = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r)) :
    (1000000 + 1) ^ b.r * x_next < 1000000 ^ b.r * blockX b := by
  have hx1 : 1 ≤ x_min := by omega
  apply contractive_per_odd_step_shrink hx1 hxb _ htr
  rcases Nat.lt_or_ge b.r 94 with h93 | h94
  · have hmarg := farey_milestone_cold_margin farey_milestone_94 b hr1 h93 hcon
    exact contractive_per_odd_step_from_delta (X0 := 1252079937961456250) (r_hi := 93) (c_eff := 87)
      hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
  · rcases Nat.lt_or_ge b.r 971 with h970 | h971
    · have hmarg := farey_milestone_cold_margin farey_milestone_971 b hr1 h970 hcon
      exact contractive_per_odd_step_from_delta (X0 := 1252079937961456250) (r_hi := 970) (c_eff := 978)
        hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
    · rcases Nat.eq_or_lt_of_le h971 with hr971 | h972
      · have hmarg := farey_milestone_cold_margin farey_milestone_1636 b hr1 (by omega) hcon
        exact contractive_per_odd_step_from_delta (X0 := 1252079937961456250) (r_hi := 971) (c_eff := 1022)
          hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
      · have hsum_lt : 2 ^ (1539 + 569) < 3 ^ (971 + 359) := by
          rw [show (1539 + 569 : Nat) = 2108 from rfl, show (971 + 359 : Nat) = 1330 from rfl]
          exact pow2_2108_lt_pow3_1330
        have hmarg := farey_band_shifted_cold_margin
          (pU := 1539) (qU := 971) (cU := 1022)
          (pU' := 485) (qU' := 306) (R' := 665) (R'' := 971) (c' := 978)
          (pL' := 569) (qL' := 359) (c_eff := 500)
          (by decide) (by decide)
          farey_milestone_1636.hmargin farey_milestone_1636.hltTwo
          low665 hsum_lt
          farey_milestone_971.best farey_milestone_971.hmargin
          (by decide) b h972 (by omega) (by omega) hcon
        exact contractive_per_odd_step_from_delta (X0 := 1252079937961456250) (r_hi := 1635) (c_eff := 500)
          hr1 hxm (by decide) hbr (by decide) hmarg (by decide) (by decide)

/-! ## Section 4: Target `R2b-1a` (`P_exp = 1`, `308,707,388 ≤ x_min`) -/

/-- **Zero-Rhin Mid-Region `P_exp = 1` Exclusion (`308,707,388 ≤ x_min`, `len2 ≤ 817`)**:
    Without any Rhin/Baker irrationality measure, no closed `ValidChain` with
    `expansiveBlockCount = 1`, `308707388 ≤ blockX b0`, and `len2 (blockX b0) ≤ 817` exists. -/
theorem no_true_unimodal_cycle_308M_to_817_unconditional
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP1 : expansiveBlockCount (b0 :: bs) = 1)
    (hxm : 308707388 ≤ blockX b0)
    (hL : len2 (blockX b0) ≤ 817) : False := by
  rcases Nat.lt_or_ge (blockX b0) 1670000000000 with hlt1670 | hge1670
  · have hb0 := hpos b0 (List.mem_cons_self _ _)
    have hx0_pos : 1 ≤ blockX b0 := blockX_pos_of_pos_r2b hb0
    have hL41 : len2 (blockX b0) ≤ 41 := by
      have hpow41 : blockX b0 < 2 ^ 41 := Nat.lt_of_lt_of_le hlt1670 (by decide)
      exact len2_le_of_lt_pow2_r2b hx0_pos hpow41
    have hSexp_5r := unimodal_expSumR_and_five_mul_r_le_r2b b0 bs hpos hcyc hP1
    have hbr65 : ∀ b ∈ b0 :: bs, b.r ≤ 65 := fun b hb => by
      have := hSexp_5r.2 b hb
      omega
    have hcon := cycle_per_odd_step_contractive_17_7 (N := 3700) (by decide) b0 bs hpos hcyc
      (fun b hb hcon_b x_next htr =>
        r2b1a_band_step_shrink (hpos b hb).1 (hbr65 b hb) hxm (hmin b hb) hcon_b htr)
    have hsumR_split := sumR_eq_expSumR_add_conSumR (b0 :: bs) (fun b hb => (hpos b hb).1)
    have hio := validChain_iterT_and_oddCount bs b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
    have hS1 : 1 ≤ oddCount (sumRE (b0 :: bs)) (blockX b0) := by
      rw [hio.2]; simp only [sumR]; omega
    have hall_min : ∀ j < sumRE (b0 :: bs), blockX b0 ≤ iterT j (blockX b0) :=
      fun j _ => cycle_blockX_min_all_iterT b0 bs hpos hcyc hmin j
    rcases Nat.lt_or_ge (blockX b0) 1447694887 with hlt1 | hge1
    · have hL31 : len2 (blockX b0) ≤ 31 :=
        len2_le_of_lt_pow2_r2b hx0_pos (Nat.lt_of_lt_of_le hlt1 (by decide))
      have hSexp_le : expSumR (b0 :: bs) ≤ 31 := by omega
      have hC_le : 17 * conSumR (b0 :: bs) < 7 * 3700 * 31 := by
        have hm := Nat.mul_le_mul_left (7 * 3700) hSexp_le
        omega
      have hcone := cycle_hercher_cone_47468 hio.1 hS1 hxm hall_min
      have hS_ge : 47468 ≤ sumR (b0 :: bs) := by rw [← hio.2]; exact hcone.2.2.2.1
      omega
    · rcases Nat.lt_or_ge (blockX b0) 7216126485 with hlt2 | hge2
      · have hL33 : len2 (blockX b0) ≤ 33 :=
          len2_le_of_lt_pow2_r2b hx0_pos (Nat.lt_of_lt_of_le hlt2 (by decide))
        have hSexp_le : expSumR (b0 :: bs) ≤ 33 := by omega
        have hC_le : 17 * conSumR (b0 :: bs) < 7 * 3700 * 33 := by
          have hm := Nat.mul_le_mul_left (7 * 3700) hSexp_le
          omega
        have hcone := nontrivial_cycle_hercher_positive_cone farey_milestone_79335 (by decide)
          hio.1 hS1 (by omega) hall_min (by omega)
        have hS_ge : 79335 ≤ sumR (b0 :: bs) := by rw [← hio.2]; exact hcone.2.2.2.1
        omega
      · rcases Nat.lt_or_ge (blockX b0) 984572891246 with hlt3 | hge3
        · have hL40 : len2 (blockX b0) ≤ 40 :=
            len2_le_of_lt_pow2_r2b hx0_pos (Nat.lt_of_lt_of_le hlt3 (by decide))
          have hSexp_le : expSumR (b0 :: bs) ≤ 40 := by omega
          have hC_le : 17 * conSumR (b0 :: bs) < 7 * 3700 * 40 := by
            have hm := Nat.mul_le_mul_left (7 * 3700) hSexp_le
            omega
          have hcone := nontrivial_cycle_hercher_positive_cone farey_milestone_190537_r2b (by decide)
            hio.1 hS1 (by omega) hall_min (by omega)
          have hS_ge : 190537 ≤ sumR (b0 :: bs) := by rw [← hio.2]; exact hcone.2.2.2.1
          omega
        · have hSexp_le : expSumR (b0 :: bs) ≤ 41 := by omega
          have hC_le : 17 * conSumR (b0 :: bs) < 7 * 3700 * 41 := by
            have hm := Nat.mul_le_mul_left (7 * 3700) hSexp_le
            omega
          have hcone := eliahou_1993_exact_positive_cone_2pow40 hio.1 hS1 hge3 hall_min
          have hS_ge : 10781274 ≤ sumR (b0 :: bs) := by rw [← hio.2]; exact hcone.2.2.2.1
          omega
  · exact no_true_unimodal_cycle_mid_unconditional b0 bs hpos hcyc hmin hP1 hge1670 hL

/-- **Master `R2b-1a` (`ValidChain` form)**:
    Under `Log23IrrationalityMeasure 14 458`, there is no closed `ValidChain` of arbitrary block
    count `m ≥ 1` with `expansiveBlockCount = 1` and `308707388 ≤ blockX b0`. -/
theorem no_true_unimodal_cycle_ge_308M_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP1 : expansiveBlockCount (b0 :: bs) = 1)
    (hxm : 308707388 ≤ blockX b0) : False := by
  have h407 := true_unimodal_len2_le_407_of_log23 hlog b0 bs hpos hcyc hmin hP1
  exact no_true_unimodal_cycle_308M_to_817_unconditional b0 bs hpos hcyc hmin hP1 hxm (by omega)

set_option exponentiation.threshold 5000 in
private theorem pow2_25_mul_pow14_lt_pow2_sub_one_r2b :
    ∀ L : Nat, 971 ≤ L → 2 ^ 25 * L ^ 14 < 2 ^ (L - 1) := by
  apply nat_le_ind_r2b (P := fun L => 2 ^ 25 * L ^ 14 < 2 ^ (L - 1)) 971
  · have h971 : (971 : Nat) ≤ 2 ^ 10 := by decide
    have hpow14 := Nat.pow_le_pow_left h971 14
    rw [← Nat.pow_mul 2 10 14, show (10 * 14 : Nat) = 140 from rfl] at hpow14
    have h1 : 2 ^ 25 * 971 ^ 14 ≤ 2 ^ 25 * 2 ^ 140 := Nat.mul_le_mul_left (2 ^ 25) hpow14
    rw [← Nat.pow_add 2 25 140, show (25 + 140 : Nat) = 165 from rfl] at h1
    have hlt : 2 ^ 165 < 2 ^ (971 - 1) :=
      pow2_lt_pow2_of_lt_r2b (by decide : 165 < 971 - 1)
    exact Nat.lt_of_le_of_lt h1 hlt
  · intro k hk ih
    exact pow2_step_of_pow14_r2b (2 ^ 25) k (by omega) ih

/-- **Master `R2b-1a` (`iterT` form)**:
    Under `Log23IrrationalityMeasure 14 458`, any nontrivial `iterT` cycle whose minimum element
    satisfies `308707388 ≤ n` yields a closed `ValidChain` with `2 ≤ expansiveBlockCount (b0 :: rest)`. -/
theorem iterT_cycle_ge_308M_expansiveBlockCount_ge_two
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hn : 308707388 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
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
    rcases validChain_mem_blockX_is_iterT_r2b b0 rest hpos hvc b hb with ⟨j, hj, hiter⟩
    rw [← hn_blockX] at hiter ⊢
    rw [← hiter]
    exact hmin j (by omega)
  have hP2 : 2 ≤ expansiveBlockCount (b0 :: rest) := by
    rcases Nat.lt_or_ge (expansiveBlockCount (b0 :: rest)) 2 with hlt2 | hok
    · exfalso
      have hP0_or_1 : expansiveBlockCount (b0 :: rest) = 0 ∨ expansiveBlockCount (b0 :: rest) = 1 := by omega
      rcases hP0_or_1 with hP0 | hP1
      · have hS0 : expSumR (b0 :: rest) = 0 := expSumR_eq_zero_of_expCount_eq_zero_r2b (b0 :: rest) hP0
        have hrmax := cycle_every_block_r_le_expSumR_add_len2 b0 rest hpos hvc
        rw [hS0, Nat.zero_add] at hrmax
        rcases Nat.lt_or_ge (len2 (blockX b0)) 971 with hL970 | hL971
        · have hbr : ∀ b ∈ b0 :: rest, b.r < 971 := fun b hb => by
            have := hrmax b hb; omega
          have hcon := cycle_farey_bounded_r_contractive_sharp_17_7 (M := 100000) (a := 979)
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
          have hdom := pow2_25_mul_pow14_lt_pow2_sub_one_r2b L hL971
          have hge2D : 2 * (458 * (2 * (expSumR (b0 :: rest) + len2 (blockX b0))) ^ 14 + 1) ≤ blockX b0 := by
            rw [hS0]
            exact Nat.le_trans h2D0_le (Nat.le_trans (Nat.le_of_lt hdom) hpow2_lo)
          have hstep := cycle_contractive_and_step_bounds_of_log23 hlog b0 rest hpos hvc hmin_blocks hge2D
          have h1 := hstep.2.1
          omega
      · exact no_true_unimodal_cycle_ge_308M_of_log23 hlog b0 rest hpos hvc hmin_blocks hP1 (by omega)
    · exact hok
  exact ⟨b0, rest, hn_blockX, hpos, hsumRE, hvc, hP2⟩

/-! ## Section 5: Target `R2b-2` (`P_exp = 2`, arbitrary `m ≥ 2`, `984,572,891,246 ≤ x_min`) -/

private theorem baker_u2_domination :
    ∀ L : Nat, 450 ≤ L → 1070 + 2142 * (1 + 458 * (8259 * L ^ 2) ^ 14) < 2 ^ (L - 1) := by
  apply nat_le_ind_r2b (P := fun L => 1070 + 2142 * (1 + 458 * (8259 * L ^ 2) ^ 14) < 2 ^ (L - 1)) 450
  · have hbase : 1070 + 2142 * (1 + 458 * (8259 * 450 ^ 2) ^ 14) < 2 ^ 225 * 2 ^ 224 := by
      decide
    rw [← Nat.pow_add 2 225 224, show (225 + 224 : Nat) = 450 - 1 from rfl] at hbase
    exact hbase
  · intro k hk ih
    have hpow_rewrite : ∀ n : Nat, (8259 * n ^ 2) ^ 14 = 8259 ^ 14 * n ^ 28 := by
      intro n
      rw [Nat.mul_pow, ← Nat.pow_mul n 2 14]
    have h_alg : ∀ n : Nat,
        1070 + 2142 * (1 + 458 * (8259 * n ^ 2) ^ 14) =
          (1070 + 2142) + (2142 * 458 * 8259 ^ 14) * n ^ 28 := by
      intro n
      rw [hpow_rewrite n, Nat.mul_add, Nat.mul_one]
      ac_rfl
    rw [h_alg (k + 1)]
    rw [h_alg k] at ih
    exact baker_step_of_pow28_r2b (1070 + 2142) (2142 * 458 * 8259 ^ 14) k (by omega) ih

private theorem baker_m47468_domination :
    ∀ L : Nat, 545 ≤ L → 59362 + 118726 * (1 + 458 * (457589 * L ^ 2) ^ 14) < 2 ^ (L - 1) := by
  apply nat_le_ind_r2b (P := fun L => 59362 + 118726 * (1 + 458 * (457589 * L ^ 2) ^ 14) < 2 ^ (L - 1)) 545
  · have hbase : 59362 + 118726 * (1 + 458 * (457589 * 545 ^ 2) ^ 14) < 2 ^ 250 * 2 ^ 250 * 2 ^ 44 := by
      decide
    rw [← Nat.pow_add 2 250 250, ← Nat.pow_add 2 (250 + 250) 44,
        show (250 + 250 + 44 : Nat) = 545 - 1 from rfl] at hbase
    exact hbase
  · intro k hk ih
    have hpow_rewrite : ∀ n : Nat, (457589 * n ^ 2) ^ 14 = 457589 ^ 14 * n ^ 28 := by
      intro n
      rw [Nat.mul_pow, ← Nat.pow_mul n 2 14]
    have h_alg : ∀ n : Nat,
        59362 + 118726 * (1 + 458 * (457589 * n ^ 2) ^ 14) =
          (59362 + 118726) + (118726 * 458 * 457589 ^ 14) * n ^ 28 := by
      intro n
      rw [hpow_rewrite n, Nat.mul_add, Nat.mul_one]
      ac_rfl
    rw [h_alg (k + 1)]
    rw [h_alg k] at ih
    exact baker_step_of_pow28_r2b (59362 + 118726) (118726 * 458 * 457589 ^ 14) k (by omega) ih

set_option exponentiation.threshold 5000 in
private theorem pow2_890_mul_pow_238_lt_pow2_sub_one :
    ∀ L : Nat, 4096 ≤ L → 2 ^ 890 * L ^ 238 < 2 ^ (L - 1) := by
  apply nat_le_ind_r2b (P := fun L => 2 ^ 890 * L ^ 238 < 2 ^ (L - 1)) 4096
  · have h4096 : (4096 : Nat) = 2 ^ 12 := rfl
    rw [h4096, ← Nat.pow_mul 2 12 238, ← Nat.pow_add 2 890 (12 * 238)]
    exact pow2_lt_pow2_of_lt_r2b (by decide : 890 + 12 * 238 < 4096 - 1)
  · intro k hk ih
    exact pow2_step_of_pow238_r2b (2 ^ 890) k (by omega) ih

set_option exponentiation.threshold 5000 in
/-- **High-Region Bound (`Log23IrrationalityMeasure 14 458`, no `x_min` lower bound)**:
    Any rotated closed `ValidChain` with `expansiveBlockCount = 2` satisfies `len2 (blockX b0) ≤ 449`. -/
theorem two_peak_len2_le_449_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP2 : expansiveBlockCount (b0 :: bs) = 2) :
    len2 (blockX b0) ≤ 449 := by
  let L := len2 (blockX b0)
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := blockX_pos_of_pos_r2b hb0
  have hpow2_lo : 2 ^ (L - 1) ≤ blockX b0 := (pow2_len2_bounds hx0_pos).2.1
  have h5exp_and_5r := two_peak_expSumR_and_five_mul_r_le b0 bs hpos hcyc hP2
  have h5Sexp_le : 5 * expSumR (b0 :: bs) ≤ 13 * L := h5exp_and_5r.1
  have h5r_le : ∀ b ∈ b0 :: bs, 5 * b.r ≤ 18 * L := h5exp_and_5r.2
  have hlen_split := contractiveBlockCount_add_expansiveBlockCount (b0 :: bs) (fun b hb => (hpos b hb).1)
  have hsumRE_2 : sumRE (b0 :: bs) ≤ 2 * sumR (b0 :: bs) := cycle_sumRE_le_two_mul_sumR b0 bs hpos hcyc
  rcases Nat.lt_or_ge L 450 with hok | h450
  · exact Nat.le_of_lt_succ hok
  · exfalso
    rcases Nat.lt_or_ge L 639 with h638 | h639
    · -- Subregion H1: 450 ≤ L ≤ 638 via farey_milestone_2301 (c = 1070)
      have hbr : ∀ b ∈ b0 :: bs, b.r < 2301 := fun b hb => by
        have := h5r_le b hb
        omega
      have hxb_ge : 1000000 * 1070 ≤ blockX b0 := by
        have hpow_31 : 2 ^ 31 ≤ blockX b0 :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 31 ≤ L - 1)) hpow2_lo
        have h1 : 1000000 * 1070 ≤ 2 ^ 31 := by decide
        exact Nat.le_trans h1 hpow_31
      have hcon := cycle_farey_bounded_r_contractive_sharp_17_7 (M := 1000000) (a := 1071)
        farey_milestone_2301 (by decide) (by decide) (by decide) b0 bs hpos hcyc hmin hbr hxb_ge
      have hlen_le : (b0 :: bs).length ≤ 1147 * L := by
        have h1 : 85 * contractiveBlockCount (b0 :: bs) < 7 * 1071 * (13 * L) := by
          have hm := Nat.mul_le_mul_left (7 * 1071) h5Sexp_le
          omega
        omega
      have h5sumR : 5 * sumR (b0 :: bs) ≤ (b0 :: bs).length * (18 * L) := by
        have hind : ∀ l : List Block, (∀ b ∈ l, 5 * b.r ≤ 18 * L) → 5 * sumR l ≤ l.length * (18 * L) := by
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
      have hsumRE_le : sumRE (b0 :: bs) ≤ 8259 * L ^ 2 := by
        have h1 : 5 * sumR (b0 :: bs) ≤ (1147 * L) * (18 * L) :=
          Nat.le_trans h5sumR (Nat.mul_le_mul_right (18 * L) hlen_le)
        have h2 : (1147 * L) * (18 * L) = 20646 * L ^ 2 := by
          rw [Nat.pow_two]; ac_rfl
        have h3 : 5 * sumRE (b0 :: bs) ≤ 2 * (5 * sumR (b0 :: bs)) := by omega
        have h4 : 2 * (20646 * L ^ 2) ≤ 5 * (8259 * L ^ 2) := by omega
        omega
      have hhot_le : hotBlockCount 1070 (b0 :: bs) ≤ 2 := by
        have hcold : ∀ b ∈ b0 :: bs, 3 ^ b.r < 2 ^ (b.r + b.e) → IsColdBlock 1070 b :=
          fun b hb hcon_b =>
            farey_contractive_is_cold (pU := 2593) (qU := 1636) (R := 2301) (c := 1070)
              farey_milestone_2301.best farey_milestone_2301.hmargin
              b (hpos b hb).1 (hbr b hb) hcon_b
        have hle := hotBlockCount_le_expansiveBlockCount_of_cold 1070 (b0 :: bs)
          (fun b hb => (hpos b hb).1) hcold
        omega
      have hbaker := multi_hot_block_baker_bound 1070 b0 bs hlog hpos hcyc hmin
      have hpow14 : (sumRE (b0 :: bs)) ^ 14 ≤ (8259 * L ^ 2) ^ 14 :=
        Nat.pow_le_pow_left hsumRE_le 14
      have hmul_hot : (1070 + 1) * hotBlockCount 1070 (b0 :: bs) ≤ 2142 := by omega
      have hrhs_le : 1070 + (1070 + 1) * hotBlockCount 1070 (b0 :: bs) * (1 + 458 * (sumRE (b0 :: bs)) ^ 14) ≤
          1070 + 2142 * (1 + 458 * (8259 * L ^ 2) ^ 14) := by
        have h1 : 1 + 458 * (sumRE (b0 :: bs)) ^ 14 ≤ 1 + 458 * (8259 * L ^ 2) ^ 14 := by
          have := Nat.mul_le_mul_left 458 hpow14
          omega
        have hm := Nat.mul_le_mul hmul_hot h1
        omega
      have hdom := baker_u2_domination L h450
      omega
    · rcases Nat.lt_or_ge L 4096 with h4095 | h4096
      · -- Subregion H2: 545 ≤ L ≤ 13185 (covers 639 ≤ L ≤ 4095) via farey_milestone_47468 (c = 59362)
        have h545 : 545 ≤ L := by omega
        have hbr : ∀ b ∈ b0 :: bs, b.r < 47468 := fun b hb => by
          have := h5r_le b hb
          omega
        have hxb_ge : 1000000 * 59362 ≤ blockX b0 := by
          have hpow_36 : 2 ^ 36 ≤ blockX b0 :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 36 ≤ L - 1)) hpow2_lo
          have h1 : 1000000 * 59362 ≤ 2 ^ 36 := by decide
          exact Nat.le_trans h1 hpow_36
        have hcon := cycle_farey_bounded_r_contractive_sharp_17_7 (M := 1000000) (a := 59363)
          farey_milestone_47468 (by decide) (by decide) (by decide) b0 bs hpos hcyc hmin hbr hxb_ge
        have hlen_le : (b0 :: bs).length ≤ 63554 * L := by
          have h1 : 85 * contractiveBlockCount (b0 :: bs) < 7 * 59363 * (13 * L) := by
            have hm := Nat.mul_le_mul_left (7 * 59363) h5Sexp_le
            omega
          omega
        have h5sumR : 5 * sumR (b0 :: bs) ≤ (b0 :: bs).length * (18 * L) := by
          have hind : ∀ l : List Block, (∀ b ∈ l, 5 * b.r ≤ 18 * L) → 5 * sumR l ≤ l.length * (18 * L) := by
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
        have hsumRE_le : sumRE (b0 :: bs) ≤ 457589 * L ^ 2 := by
          have h1 : 5 * sumR (b0 :: bs) ≤ (63554 * L) * (18 * L) :=
            Nat.le_trans h5sumR (Nat.mul_le_mul_right (18 * L) hlen_le)
          have h2 : (63554 * L) * (18 * L) = 1143972 * L ^ 2 := by
            rw [Nat.pow_two]; ac_rfl
          have h3 : 5 * sumRE (b0 :: bs) ≤ 2 * (5 * sumR (b0 :: bs)) := by omega
          have h4 : 2 * (1143972 * L ^ 2) ≤ 5 * (457589 * L ^ 2) := by omega
          omega
        have hhot_le : hotBlockCount 59362 (b0 :: bs) ≤ 2 := by
          have hcold : ∀ b ∈ b0 :: bs, 3 ^ b.r < 2 ^ (b.r + b.e) → IsColdBlock 59362 b :=
            fun b hb hcon_b =>
              farey_contractive_is_cold (pU := 24727) (qU := 15601) (R := 47468) (c := 59362)
                farey_milestone_47468.best farey_milestone_47468.hmargin
                b (hpos b hb).1 (hbr b hb) hcon_b
          have hle := hotBlockCount_le_expansiveBlockCount_of_cold 59362 (b0 :: bs)
            (fun b hb => (hpos b hb).1) hcold
          omega
        have hbaker := multi_hot_block_baker_bound 59362 b0 bs hlog hpos hcyc hmin
        have hpow14 : (sumRE (b0 :: bs)) ^ 14 ≤ (457589 * L ^ 2) ^ 14 :=
          Nat.pow_le_pow_left hsumRE_le 14
        have hmul_hot : (59362 + 1) * hotBlockCount 59362 (b0 :: bs) ≤ 118726 := by omega
        have hrhs_le : 59362 + (59362 + 1) * hotBlockCount 59362 (b0 :: bs) * (1 + 458 * (sumRE (b0 :: bs)) ^ 14) ≤
            59362 + 118726 * (1 + 458 * (457589 * L ^ 2) ^ 14) := by
          have h1 : 1 + 458 * (sumRE (b0 :: bs)) ^ 14 ≤ 1 + 458 * (457589 * L ^ 2) ^ 14 := by
            have := Nat.mul_le_mul_left 458 hpow14
            omega
          have hm := Nat.mul_le_mul hmul_hot h1
          omega
        have hdom := baker_m47468_domination L h545
        omega
      · -- Subregion H3: 4096 ≤ L via adaptive Rhin D + multi_hot_block_baker_bound
        let R_max := expSumR (b0 :: bs) + L
        let D := 458 * (2 * R_max) ^ 14 + 1
        have hL_pos : 1 ≤ L := by omega
        have hpowL14_pos : 1 ≤ L ^ 14 := Nat.pow_pos hL_pos
        have hSexp_3L : expSumR (b0 :: bs) ≤ 3 * L := by omega
        have hRmax_le : R_max ≤ 4 * L := by dsimp only [R_max]; omega
        have h2R_le : 2 * R_max ≤ 2 ^ 3 * L := by
          have : 2 * (4 * L) = 2 ^ 3 * L := by
            rw [show (2 ^ 3 : Nat) = 8 by decide, ← Nat.mul_assoc]
          omega
        have h2R_pow14 : (2 * R_max) ^ 14 ≤ 2 ^ 42 * L ^ 14 := by
          have hp := Nat.pow_le_pow_left h2R_le 14
          rw [Nat.mul_pow (2 ^ 3) L 14, ← Nat.pow_mul 2 3 14] at hp
          exact hp
        have hD_le : D ≤ 2 ^ 52 * L ^ 14 := by
          dsimp only [D]
          have h1 : 458 * (2 * R_max) ^ 14 ≤ 458 * (2 ^ 42 * L ^ 14) :=
            Nat.mul_le_mul_left 458 h2R_pow14
          have h2 : 458 * (2 ^ 42 * L ^ 14) + 1 ≤ 459 * (2 ^ 42 * L ^ 14) := by
            have : 1 ≤ 2 ^ 42 * L ^ 14 := Nat.mul_pos (Nat.pow_pos (by decide)) hpowL14_pos
            omega
          have h3 : 459 * (2 ^ 42 * L ^ 14) ≤ 2 ^ 10 * (2 ^ 42 * L ^ 14) :=
            Nat.mul_le_mul_right _ (by decide : 459 ≤ 2 ^ 10)
          have h4 : 2 ^ 10 * (2 ^ 42 * L ^ 14) = 2 ^ 52 * L ^ 14 := by
            rw [← Nat.mul_assoc, ← Nat.pow_add 2 10 42]
          omega
        have hdom_4096 := pow2_890_mul_pow_238_lt_pow2_sub_one L h4096
        have hpowL_mono : L ^ 14 ≤ L ^ 238 := Nat.pow_le_pow_right hL_pos (by decide)
        have h2D_le : 2 * D ≤ 2 ^ 53 * L ^ 14 := by
          have h1 : 2 * D ≤ 2 * (2 ^ 52 * L ^ 14) := Nat.mul_le_mul_left 2 hD_le
          have h2 : 2 * (2 ^ 52 * L ^ 14) = 2 ^ 53 * L ^ 14 := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ 52), ← Nat.pow_succ 2 52]
          omega
        have h2D_lt_dom : 2 * D < 2 ^ (L - 1) := by
          have h1 : 2 ^ 53 * L ^ 14 ≤ 2 ^ 890 * L ^ 238 :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)) hpowL_mono
          exact Nat.lt_of_le_of_lt (Nat.le_trans h2D_le h1) hdom_4096
        have hge2D : 2 * D ≤ blockX b0 := Nat.le_trans (Nat.le_of_lt h2D_lt_dom) hpow2_lo
        have hstep_bounds := cycle_contractive_and_step_bounds_of_log23 hlog b0 bs hpos hcyc hmin hge2D
        have h2D2_le : 2 * D + 2 ≤ 2 ^ 54 * L ^ 14 := by
          have h1 : 2 * D + 2 ≤ 2 ^ 53 * L ^ 14 + 2 := by omega
          have h2 : 2 ≤ 2 ^ 53 * L ^ 14 := by
            have : 1 ≤ 2 ^ 52 * L ^ 14 := Nat.mul_pos (Nat.pow_pos (by decide)) hpowL14_pos
            have : 2 ^ 53 * L ^ 14 = 2 * (2 ^ 52 * L ^ 14) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ 52), ← Nat.pow_succ 2 52]
            omega
          have h3 : 2 ^ 53 * L ^ 14 + 2 ^ 53 * L ^ 14 = 2 ^ 54 * L ^ 14 := by
            rw [Nat.pow_succ 2 53]; omega
          omega
        have hsumR_le : sumR (b0 :: bs) ≤ 2 ^ 58 * L ^ 16 := by
          have h1 : sumR (b0 :: bs) ≤ (2 * D + 2) * expSumR (b0 :: bs) * R_max :=
            hstep_bounds.2.2.2.2.1
          have h2 : (2 * D + 2) * expSumR (b0 :: bs) * R_max ≤
              (2 ^ 54 * L ^ 14) * (3 * L) * (4 * L) :=
            Nat.mul_le_mul (Nat.mul_le_mul h2D2_le hSexp_3L) hRmax_le
          have h3 : (2 ^ 54 * L ^ 14) * (3 * L) * (4 * L) = (12 * 2 ^ 54) * L ^ 16 := by
            have hexpL : L ^ 14 * (L * L) = L ^ 16 := by
              rw [← Nat.mul_assoc, ← Nat.pow_succ L 14, ← Nat.pow_succ L 15]
            have halg : ∀ a : Nat, (a * L ^ 14) * (3 * L) * (4 * L) = (12 * a) * (L ^ 14 * (L * L)) := by
              intro a
              calc (a * L ^ 14) * (3 * L) * (4 * L)
                  = (3 * 4 * a) * (L ^ 14 * (L * L)) := by ac_rfl
                _ = (12 * a) * (L ^ 14 * (L * L)) := rfl
            rw [halg, hexpL]
          have h4 : (12 * 2 ^ 54) * L ^ 16 ≤ 2 ^ 58 * L ^ 16 := by
            have hc12 : 12 * 2 ^ 54 ≤ 2 ^ 58 := by
              have : 12 ≤ 2 ^ 4 := by decide
              have hm := Nat.mul_le_mul_right (2 ^ 54) this
              rwa [← Nat.pow_add 2 4 54] at hm
            exact Nat.mul_le_mul_right (L ^ 16) hc12
          exact Nat.le_trans h1 (Nat.le_trans h2 (h3 ▸ h4))
        have hsumRE_le : sumRE (b0 :: bs) ≤ 2 ^ 59 * L ^ 16 := by
          have h1 : sumRE (b0 :: bs) ≤ 2 * (2 ^ 58 * L ^ 16) :=
            Nat.le_trans hsumRE_2 (Nat.mul_le_mul_left 2 hsumR_le)
          have h2 : 2 * (2 ^ 58 * L ^ 16) = 2 ^ 59 * L ^ 16 := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ 58), ← Nat.pow_succ 2 58]
          omega
        have hrmax_all := cycle_every_block_r_le_expSumR_add_len2 b0 bs hpos hcyc
        have hhot_eq : hotBlockCount D (b0 :: bs) = 2 := by
          rw [← hP2]
          exact hotBlockCount_D_eq_expansiveBlockCount hlog (b0 :: bs)
            (fun b hb => ⟨(hpos b hb).1, (hpos b hb).2.1, hrmax_all b hb⟩)
        have hbaker := multi_hot_block_baker_bound D b0 bs hlog hpos hcyc hmin
        rw [hhot_eq] at hbaker
        have hpow_sumRE : (sumRE (b0 :: bs)) ^ 14 ≤ 2 ^ 826 * L ^ 224 := by
          have hp := Nat.pow_le_pow_left hsumRE_le 14
          rw [Nat.mul_pow (2 ^ 59) (L ^ 16) 14, ← Nat.pow_mul 2 59 14, ← Nat.pow_mul L 16 14,
              show (59 * 14 : Nat) = 826 from rfl, show (16 * 14 : Nat) = 224 from rfl] at hp
          exact hp
        have hfac_le : 1 + 458 * (sumRE (b0 :: bs)) ^ 14 ≤ 2 ^ 835 * L ^ 224 := by
          have hpow2_L224_pos : 1 ≤ 2 ^ 826 * L ^ 224 :=
            Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hL_pos)
          have h1 : 1 + 458 * (sumRE (b0 :: bs)) ^ 14 ≤ 459 * (2 ^ 826 * L ^ 224) := by
            have := Nat.mul_le_mul_left 458 hpow_sumRE
            omega
          have h2 : 459 * (2 ^ 826 * L ^ 224) ≤ 2 ^ 9 * (2 ^ 826 * L ^ 224) :=
            Nat.mul_le_mul_right _ (by decide : 459 ≤ 2 ^ 9)
          have h3 : 2 ^ 9 * (2 ^ 826 * L ^ 224) = 2 ^ 835 * L ^ 224 := by
            rw [← Nat.mul_assoc, ← Nat.pow_add 2 9 826]
          omega
        have hD1_le : D + 1 ≤ 2 ^ 53 * L ^ 14 := by
          have : 1 ≤ 2 ^ 52 * L ^ 14 := Nat.mul_pos (Nat.pow_pos (by decide)) hpowL14_pos
          have : 2 ^ 53 * L ^ 14 = 2 * (2 ^ 52 * L ^ 14) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ 52), ← Nat.pow_succ 2 52]
          omega
        have hterm2 : (D + 1) * 2 * (1 + 458 * (sumRE (b0 :: bs)) ^ 14) ≤ 2 ^ 889 * L ^ 238 := by
          have hm := Nat.mul_le_mul (Nat.mul_le_mul hD1_le (by decide : 2 ≤ 2 ^ 1)) hfac_le
          rw [pow2_add_mul_powL_r2b 53 1 835 14 224 L,
              show (53 + 1 + 835 : Nat) = 889 from rfl, show (14 + 224 : Nat) = 238 from rfl] at hm
          exact hm
        have hterm1 : D ≤ 2 ^ 889 * L ^ 238 := by
          have hm := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 52 ≤ 889)) hpowL_mono
          exact Nat.le_trans hD_le hm
        have htotal : D + (D + 1) * 2 * (1 + 458 * (sumRE (b0 :: bs)) ^ 14) ≤ 2 ^ 890 * L ^ 238 := by
          have hadd := pow2_add_self_mul_r2b 889 238 L
          rw [show (889 + 1 : Nat) = 890 from rfl] at hadd
          exact Nat.le_trans (Nat.add_le_add hterm1 hterm2) (Nat.le_of_eq hadd)
        have hle_dom : blockX b0 < 2 ^ (L - 1) :=
          Nat.lt_of_le_of_lt (Nat.le_trans hbaker htotal) hdom_4096
        exact Nat.not_le_of_gt hle_dom hpow2_lo

/-- **Unconditional Zero-Rhin `P_exp = 2` Exclusion (`984,572,891,246 ≤ x_min`, `len2 ≤ 454`)**:
    Closes the `[398, 431)` gap unconditionally with zero Rhin. -/
theorem no_two_peak_cycle_mid_unconditional
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP2 : expansiveBlockCount (b0 :: bs) = 2)
    (hxm : 984572891246 ≤ blockX b0)
    (hL : len2 (blockX b0) ≤ 454) : False := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := blockX_pos_of_pos_r2b hb0
  have h5exp_and_5r := two_peak_expSumR_and_five_mul_r_le b0 bs hpos hcyc hP2
  have h5Sexp_le : 5 * expSumR (b0 :: bs) ≤ 13 * len2 (blockX b0) := h5exp_and_5r.1
  have h5r_le : ∀ b ∈ b0 :: bs, 5 * b.r ≤ 18 * len2 (blockX b0) := h5exp_and_5r.2
  have hsumR_split := sumR_eq_expSumR_add_conSumR (b0 :: bs) (fun b hb => (hpos b hb).1)
  have hio := validChain_iterT_and_oddCount bs b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hS1 : 1 ≤ oddCount (sumRE (b0 :: bs)) (blockX b0) := by
    rw [hio.2]; simp only [sumR]; omega
  have hall_min : ∀ j < sumRE (b0 :: bs), blockX b0 ≤ iterT j (blockX b0) :=
    fun j _ => cycle_blockX_min_all_iterT b0 bs hpos hcyc hmin j
  rcases Nat.lt_or_ge (blockX b0) 294401826925108 with hlt1 | hge1
  · -- Region [40..49]: N = 180,000 vs Eliahou 1993 positive cone (10,781,274)
    have hL49 : len2 (blockX b0) ≤ 49 :=
      len2_le_of_lt_pow2_r2b hx0_pos (Nat.lt_of_lt_of_le hlt1 (by decide))
    have hSexp_le : expSumR (b0 :: bs) ≤ 127 := by omega
    have hbr176 : ∀ b ∈ b0 :: bs, b.r ≤ 176 := fun b hb => by
      have := h5r_le b hb; omega
    have hcon := cycle_per_odd_step_contractive_17_7 (N := 180000) (by decide) b0 bs hpos hcyc
      (fun b hb hcon_b x_next htr =>
        r2b2_40_49_band_step_shrink (hpos b hb).1 (hbr176 b hb) hxm (hmin b hb) hcon_b htr)
    have hC_le : 17 * conSumR (b0 :: bs) < 7 * 180000 * 127 := by
      have hm := Nat.mul_le_mul_left (7 * 180000) hSexp_le
      omega
    have hcone := eliahou_1993_exact_positive_cone_2pow40 hio.1 hS1 hxm hall_min
    have hS_ge : 10781274 ≤ sumR (b0 :: bs) := by rw [← hio.2]; exact hcone.2.2.2.1
    omega
  · rcases Nat.lt_or_ge (blockX b0) 1252079937961456250 with hlt2 | hge2
    · -- Region [50..61]: N = 215,000 vs 102M positive cone (64,497,107)
      have hL61 : len2 (blockX b0) ≤ 61 :=
        len2_le_of_lt_pow2_r2b hx0_pos (Nat.lt_of_lt_of_le hlt2 (by decide))
      have hSexp_le : expSumR (b0 :: bs) ≤ 158 := by omega
      have hbr219 : ∀ b ∈ b0 :: bs, b.r ≤ 219 := fun b hb => by
        have := h5r_le b hb; omega
      have hcon := cycle_per_odd_step_contractive_17_7 (N := 215000) (by decide) b0 bs hpos hcyc
        (fun b hb hcon_b x_next htr =>
          r2b2_50_61_band_step_shrink (hpos b hb).1 (hbr219 b hb) hge1 (hmin b hb) hcon_b htr)
      have hC_le : 17 * conSumR (b0 :: bs) < 7 * 215000 * 158 := by
        have hm := Nat.mul_le_mul_left (7 * 215000) hSexp_le
        omega
      have hcone := cycle_hercher_cone_102M hio.1 hS1 hge1 hall_min
      have hS_ge : 64497107 ≤ sumR (b0 :: bs) := by rw [← hio.2]; exact hcone.2.2.2.1
      omega
    · -- Region [62..454]: N = 1,000,000 vs 987M positive cone (623,217,985)
      have hSexp_le : expSumR (b0 :: bs) ≤ 1180 := by omega
      have hbr1635 : ∀ b ∈ b0 :: bs, b.r ≤ 1635 := fun b hb => by
        have := h5r_le b hb; omega
      have hcon := cycle_per_odd_step_contractive_17_7 (N := 1000000) (by decide) b0 bs hpos hcyc
        (fun b hb hcon_b x_next htr =>
          r2b2_62_454_band_step_shrink (hpos b hb).1 (hbr1635 b hb) hge2 (hmin b hb) hcon_b htr)
      have hC_le : 17 * conSumR (b0 :: bs) < 7 * 1000000 * 1180 := by
        have hm := Nat.mul_le_mul_left (7 * 1000000) hSexp_le
        omega
      have hcone := cycle_hercher_cone_987M hio.1 hS1 hge2 hall_min
      have hS_ge : 623217985 ≤ sumR (b0 :: bs) := by rw [← hio.2]; exact hcone.2.2.2.1
      omega

/-- **Master `R2b-2` (`ValidChain` form WITHOUT `hmin`, via internal cyclic rotation)**:
    Under `Log23IrrationalityMeasure 14 458`, there is no closed `ValidChain` of arbitrary block
    count `m ≥ 2` with `expansiveBlockCount = 2` and `∀ b ∈ b0 :: bs, 984572891246 ≤ blockX b`. -/
theorem no_two_peak_cycle_ge_984G_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hP2 : expansiveBlockCount (b0 :: bs) = 2)
    (hxm_all : ∀ b ∈ b0 :: bs, 984572891246 ≤ blockX b) : False := by
  rcases validChain_rotate_to_min_blockX b0 bs hpos hcyc with
    ⟨b_min, rest, hvc', hmem_to, _, hpos', hmin', hP_eq, _, _, _⟩
  have hP2' : expansiveBlockCount (b_min :: rest) = 2 := by omega
  have hxm' : 984572891246 ≤ blockX b_min :=
    hxm_all b_min (hmem_to b_min (List.mem_cons_self _ _))
  have h449 := two_peak_len2_le_449_of_log23 hlog b_min rest hpos' hvc' hmin' hP2'
  exact no_two_peak_cycle_mid_unconditional b_min rest hpos' hvc' hmin' hP2' hxm' (by omega)

/-- **Master `R2b-2` (`ValidChain` form WITH `hmin`)**:
    Immediate corollary of `no_two_peak_cycle_ge_984G_of_log23`. -/
theorem no_two_peak_cycle_ge_984G_min_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP2 : expansiveBlockCount (b0 :: bs) = 2)
    (hxm : 984572891246 ≤ blockX b0) : False :=
  no_two_peak_cycle_ge_984G_of_log23 hlog b0 bs hpos hcyc hP2
    (fun b hb => Nat.le_trans hxm (hmin b hb))

/-- **Master `R2b-2` (`iterT` form)**:
    Under `Log23IrrationalityMeasure 14 458`, any nontrivial `iterT` cycle whose minimum element
    satisfies `984572891246 ≤ n` yields a closed `ValidChain` with `3 ≤ expansiveBlockCount (b0 :: rest)`. -/
theorem iterT_cycle_ge_984G_expansiveBlockCount_ge_three
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hn : 984572891246 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    ∃ (b0 : Block) (rest : List Block),
      n = blockX b0 ∧
      (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
      sumRE (b0 :: rest) = k ∧
      ValidChain (b0 :: rest) b0.r b0.u ∧
      3 ≤ expansiveBlockCount (b0 :: rest) := by
  rcases iterT_cycle_ge_308M_expansiveBlockCount_ge_two hlog (by omega) hk hcyc hmin with
    ⟨b0, rest, hn_eq, hpos, hsumRE, hvc, hP2_ge⟩
  have hmin_blocks : ∀ b ∈ b0 :: rest, blockX b0 ≤ blockX b := by
    intro b hb
    rcases validChain_mem_blockX_is_iterT_r2b b0 rest hpos hvc b hb with ⟨j, hj, hiter⟩
    rw [← hn_eq] at hiter ⊢
    rw [← hiter]
    exact hmin j (by omega)
  have hP3 : 3 ≤ expansiveBlockCount (b0 :: rest) := by
    rcases Nat.lt_or_ge (expansiveBlockCount (b0 :: rest)) 3 with hlt3 | hok
    · exfalso
      have hP2 : expansiveBlockCount (b0 :: rest) = 2 := by omega
      exact no_two_peak_cycle_ge_984G_min_of_log23 hlog b0 rest hpos hvc hmin_blocks hP2 (by omega)
    · exact hok
  exact ⟨b0, rest, hn_eq, hpos, hsumRE, hvc, hP3⟩

end CollatzResearch
