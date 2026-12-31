import CollatzResearch.TwoPeakAndLowThresholdNonexistence

/-!
# Target R3: Uniform Few-Peaks Non-Existence (`P_exp ≤ f(L₂)`, Arbitrary `m`)

`判定：缩小 R` — Strictly excludes previously unexcluded nontrivial Collatz cycles of arbitrary
block count `m` in the following regimes (conditional on `Log23IrrationalityMeasure 14 458`,
Rhin 1987, which is passed everywhere as an explicit hypothesis and never declared as an `axiom`):

1. **Fixed `P` Exclusions**:
   - `P_exp = 3` for `1,252,079,937,961,456,250 ≤ x_min` (`< 2^{61}`, via `987M_adv15`,
     `R = 6,586,818,670`).
   - `P_exp = 4` and `P_exp = 5` for `216,903,977,904,651,231,344 ≤ x_min` (`< 2^{68}`, via
     `idx22_adv9` certified in `D24 = 10^{24}`, `R = 72,057,431,991`, `c_D24 = 98,790,017,808`).
   - Combined with Barina's computational verification (`< 2^{68}`), every nontrivial Collatz cycle
     under `Log23IrrationalityMeasure 14 458` satisfies `6 ≤ P_exp`.
2. **Uniform Logarithmic Family (`P_exp ≤ (p/q) · log₂ L₂`, encoded as `2^(q*P_exp) ≤ L₂^p`)**:
   - `no_cycle_few_peaks_of_log23`: for every `(p, q)` with `1 ≤ q`, there is an explicit `X`
     above which no cycle satisfies `2^(q * P_exp) ≤ L₂^p` (effective non-existence counterpart of
     Brox 2000, who proved ineffective finiteness for `δ < 2 log|Γ|` descents).
   - `no_cycle_log2_peaks_ge_2pow975_of_log23`: `2^P_exp ≤ L₂` excluded for `2^{975} ≤ x_min`.
   - `no_cycle_4_9_log2_peaks_ge_1252P_of_log23`: `2^(9 * P_exp) ≤ L₂^4` excluded for
     `1,252,079,937,961,456,250 ≤ x_min`.
   - `no_cycle_5_8_log2_peaks_ge_216P_of_log23`: `2^(8 * P_exp) ≤ L₂^5` excluded for
     `216,903,977,904,651,231,344 ≤ x_min`.
3. **Explicit Linear Frontier (`P_exp < L₂ / 163.52`)**:
   - `no_cycle_sublinear_peaks_ge_2pow931706_of_log23`: `4088 * P_exp < 25 * L₂` excluded for
     `2^{931706} ≤ x_min` (`L₂ ≥ 931,707`), making `L₁` in `cycle_expBlockCount_sharp_linear_in_len2_of_log23`
     completely explicit.

## Literature Calibration
- **Brox (2000)** (*Collatz cycles with few descents*, Acta Arith. 92): proved ineffective
  finiteness for cycles with `δ(Γ) < 2 log|Γ|` descents (measuring expansive transitions, whereas
  repo `P_exp = expansiveBlockCount` counts expansive blocks `(b.r, b.e)` with `2^(b.r+b.e) < 3^b.r`).
  Under `Log23IrrationalityMeasure 14 458`, R3 strengthens logarithmic finiteness to effective
  non-existence above explicit `X(p, q)` and extends the explicit threshold all the way to the
  linear frontier `P_exp < L₂ / 163.52` at `2^{931706}`.
- **Hercher (2023)** (`m ≤ 91`) & **Barina** (`x_min < 2^{68}`): all R3 theorems hold for
  **arbitrary block count `m`** (far beyond `m ≤ 91`), and the `P = 3, 4, 5` thresholds lie strictly
  below `2^{68}`.

Pure `Init` Lean 4 formalization (zero `Mathlib`, zero `sorry`, zero `native_decide`, zero custom
axioms, zero large-range enumeration).
-/

namespace CollatzResearch

/-! ## Section 1: Pure `Nat` Helpers, Cyclic Rotation, `D24` Farey Milestones, and Per-Odd-Step Contraction Engine -/

private theorem nat_pow_add_one_mul_sub_le_r3 (a j : Nat) (hj : j ≤ a) :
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

private theorem pow_add_one_le_two_mul_pow_r3 {L j : Nat} (hj : 1 ≤ j) (h2j : 2 * j ≤ L) :
    (L + 1) ^ j ≤ 2 * L ^ j := by
  have hbern := nat_pow_add_one_mul_sub_le_r3 L j (by omega)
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

private theorem pow2_lt_pow2_of_lt_r3 {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have h2 : 2 ^ a < 2 ^ (a + 1) := by
    have hpos : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) (Nat.le_of_eq (Nat.two_mul (2 ^ a)).symm)
  exact Nat.lt_of_lt_of_le h2 h1

private theorem lt_of_pow2_lt_pow2_r3 {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · exfalso
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    omega

private theorem pow_lt_pow_left_r3 {a b : Nat} (hlt : a < b) :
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

private theorem le_of_pow_le_pow_r3 {a b n : Nat} (hn : 1 ≤ n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hlt | hok
  · exfalso
    exact Nat.not_le_of_gt (pow_lt_pow_left_r3 hlt hn) h
  · exact hok

private theorem nat_le_ind_r3 {P : Nat → Prop} (base : Nat)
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

private theorem pow2_step_of_pow_gen {C d k : Nat} (hd1 : 1 ≤ d) (h2d : 2 * d ≤ k)
    (ih : C * k ^ d < 2 ^ (k - 1)) :
    C * (k + 1) ^ d < 2 ^ ((k + 1) - 1) := by
  have hstep : (k + 1) ^ d ≤ 2 * k ^ d :=
    pow_add_one_le_two_mul_pow_r3 hd1 h2d
  have hmul : C * (k + 1) ^ d ≤ 2 * (C * k ^ d) := by
    have hm := Nat.mul_le_mul_left C hstep
    have ha : C * (2 * k ^ d) = 2 * (C * k ^ d) := by ac_rfl
    omega
  have hk1 : (k + 1) - 1 = (k - 1) + 1 := by omega
  have hpow_eq : 2 ^ ((k + 1) - 1) = 2 * 2 ^ (k - 1) := by
    rw [hk1, Nat.pow_succ, Nat.mul_comm]
  rw [hpow_eq]
  omega

private theorem baker_step_of_pow_gen {B C d k : Nat} (hd1 : 1 ≤ d) (h2d : 2 * d ≤ k)
    (ih : B + C * k ^ d < 2 ^ (k - 1)) :
    B + C * (k + 1) ^ d < 2 ^ ((k + 1) - 1) := by
  have hstep : (k + 1) ^ d ≤ 2 * k ^ d :=
    pow_add_one_le_two_mul_pow_r3 hd1 h2d
  have hmul : C * (k + 1) ^ d ≤ 2 * (C * k ^ d) := by
    have hm := Nat.mul_le_mul_left C hstep
    have ha : C * (2 * k ^ d) = 2 * (C * k ^ d) := by ac_rfl
    omega
  have hk1 : (k + 1) - 1 = (k - 1) + 1 := by omega
  have hpow : 2 ^ ((k + 1) - 1) = 2 * 2 ^ (k - 1) := by
    rw [hk1, Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  omega

private theorem pow2_step_of_pow14_r3 (C k : Nat) (hk : 28 ≤ k)
    (ih : C * k ^ 14 < 2 ^ (k - 1)) :
    C * (k + 1) ^ 14 < 2 ^ ((k + 1) - 1) :=
  pow2_step_of_pow_gen (by decide) (by omega) ih

private theorem pow2_add_mul_powL_r3 (e1 e2 e3 u v L : Nat) :
    (2 ^ e1 * L ^ u) * 2 ^ e2 * (2 ^ e3 * L ^ v) = 2 ^ (e1 + e2 + e3) * L ^ (u + v) := by
  have halg : ∀ a b c x y : Nat, (a * x) * b * (c * y) = (a * b * c) * (x * y) := by
    intro a b c x y; ac_rfl
  rw [halg, ← Nat.pow_add 2 e1 e2, ← Nat.pow_add 2 (e1 + e2) e3, ← Nat.pow_add L u v]

private theorem pow2_add_self_mul_r3 (e u L : Nat) :
    2 ^ e * L ^ u + 2 ^ e * L ^ u = 2 ^ (e + 1) * L ^ u := by
  have htwo : ∀ x : Nat, x + x = 2 * x := fun x => by omega
  rw [htwo (2 ^ e * L ^ u), ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ e), ← Nat.pow_succ 2 e]

private theorem blockX_pos_of_pos_r3 {b : Block} (hb : 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) :
    1 ≤ blockX b := by
  dsimp only [blockX]
  have h2p : 2 ≤ 2 ^ b.r := by
    have : 2 ^ 1 ≤ 2 ^ b.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb.1
    simpa using this
  have hm : 2 * 1 ≤ 2 ^ b.r * b.u := Nat.mul_le_mul h2p hb.2.2
  omega

private theorem len2_le_of_lt_pow2_r3 {x k : Nat} (hx : 1 ≤ x) (hlt : x < 2 ^ k) :
    len2 x ≤ k := by
  have hlo := (pow2_len2_bounds hx).2.1
  have hpow : 2 ^ (len2 x - 1) < 2 ^ k := Nat.lt_of_le_of_lt hlo hlt
  have hlt_exp := lt_of_pow2_lt_pow2_r3 hpow
  omega

private theorem sumR_le_len_mul_max_r3 (M : Nat) :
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

private def conSumR_r3 : List Block → Nat
  | [] => 0
  | b :: bs => (if 3 ^ b.r < 2 ^ (b.r + b.e) then b.r else 0) + conSumR_r3 bs

private theorem sumR_eq_expSumR_add_conSumR_r3 :
    ∀ bs : List Block, (∀ b ∈ bs, 1 ≤ b.r) →
      sumR bs = expSumR bs + conSumR_r3 bs := by
  intro bs
  induction bs with
  | nil => intro _; simp [sumR, expSumR, conSumR_r3]
  | cons b rest ih =>
    intro hall
    have hb := hall b (List.mem_cons_self _ _)
    have hrec := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    have hne := pow2_ne_pow3_of_pos (e := b.e) hb
    simp only [sumR, expSumR, conSumR_r3]
    by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
    · have hnot : ¬ (3 ^ b.r < 2 ^ (b.r + b.e)) := by omega
      simp only [hexp, hnot, ↓reduceIte, Nat.zero_add]
      omega
    · have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by omega
      simp only [hexp, hcon, ↓reduceIte, Nat.zero_add]
      omega

private theorem sumR_append_r3 (xs ys : List Block) :
    sumR (xs ++ ys) = sumR xs + sumR ys := by
  induction xs with
  | nil => simp [sumR]
  | cons x rest ih =>
    change x.r + sumR (rest ++ ys) = (x.r + sumR rest) + sumR ys
    rw [ih]; omega

private theorem sumRE_append_r3 (xs ys : List Block) :
    sumRE (xs ++ ys) = sumRE xs + sumRE ys := by
  induction xs with
  | nil => simp [sumRE]
  | cons x rest ih =>
    change (x.r + x.e) + sumRE (rest ++ ys) = ((x.r + x.e) + sumRE rest) + sumRE ys
    rw [ih]; omega

private theorem expSumR_append_r3 (xs ys : List Block) :
    expSumR (xs ++ ys) = expSumR xs + expSumR ys := by
  induction xs with
  | nil => simp [expSumR]
  | cons x rest ih =>
    change (if 2 ^ (x.r + x.e) < 3 ^ x.r then x.r else 0) + expSumR (rest ++ ys) =
      ((if 2 ^ (x.r + x.e) < 3 ^ x.r then x.r else 0) + expSumR rest) + expSumR ys
    rw [ih]; omega

private theorem expansiveBlockCount_append_r3 (xs ys : List Block) :
    expansiveBlockCount (xs ++ ys) = expansiveBlockCount xs + expansiveBlockCount ys := by
  induction xs with
  | nil => simp [expansiveBlockCount]
  | cons x rest ih =>
    change (if 2 ^ (x.r + x.e) < 3 ^ x.r then 1 else 0) + expansiveBlockCount (rest ++ ys) =
      ((if 2 ^ (x.r + x.e) < 3 ^ x.r then 1 else 0) + expansiveBlockCount rest) + expansiveBlockCount ys
    rw [ih]; omega

private theorem expSumR_eq_zero_of_expCount_eq_zero_r3 :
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

private theorem exists_min_blockX_split_r3 :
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

private theorem validChain_rotate_to_min_blockX_r3 (b0 : Block) (bs : List Block)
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
  rcases exists_min_blockX_split_r3 bs b0 with ⟨pref, b_min, suff, heq_list, hmin_all⟩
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
      rw [hrot_eq, expansiveBlockCount_append_r3, Nat.add_comm,
          ← expansiveBlockCount_append_r3, ← hsplit_eq]
    have hexpSum_eq : expSumR (b_min :: rest) = expSumR (b0 :: bs) := by
      rw [hrot_eq, expSumR_append_r3, Nat.add_comm, ← expSumR_append_r3, ← hsplit_eq]
    have hsumR_eq : sumR (b_min :: rest) = sumR (b0 :: bs) := by
      rw [hrot_eq, sumR_append_r3, Nat.add_comm, ← sumR_append_r3, ← hsplit_eq]
    have hsumRE_eq : sumRE (b_min :: rest) = sumRE (b0 :: bs) := by
      rw [hrot_eq, sumRE_append_r3, Nat.add_comm, ← sumRE_append_r3, ← hsplit_eq]
    exact ⟨b_min, rest, hrot_vc, hmem_to, hmem_from, hpos', hmin',
      hP_eq, hexpSum_eq, hsumR_eq, hsumRE_eq⟩

private theorem hotBlockCount_le_expansiveBlockCount_of_cold_r3 (c : Nat) :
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

private theorem validChain_mem_blockX_is_iterT_r3 (b0 : Block) (bs : List Block)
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

/-! ### `Pow23Bracket` `D24` Extensions & New Public `FareyMilestone`s (`2966`, `3631`, `5626`, `6956`, `9616`, `10946`, `987M_adv15`, `idx22_adv9`) -/

private theorem p23_mul_r3 {p1 q1 p2 q2 p3 q3 D lo1 hi1 lo2 hi2 lo3 hi3 : Nat}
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

private theorem p23_lt_one_r3 {p q D lo hi : Nat}
    (hb : Pow23Bracket p q D lo hi) (hhi : hi < D) : 2 ^ p < 3 ^ q := by
  have h1 := Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (a := 3) (n := q) (by decide))
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hb.hhi h1)

private theorem p23_gt_one_r3 {p q D lo hi : Nat}
    (hb : Pow23Bracket p q D lo hi) (hlo : D < lo) : 3 ^ q < 2 ^ p := by
  have h1 := Nat.mul_lt_mul_of_pos_right hlo (Nat.pow_pos (a := 3) (n := q) (by decide))
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h1 hb.hlo)

private theorem p23_lt_two_r3 {p q D lo hi : Nat}
    (hb : Pow23Bracket p q D lo hi) (hhi : hi < 2 * D) : 2 ^ p < 2 * 3 ^ q := by
  have h1 := Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (a := 3) (n := q) (by decide))
  have h2 : (2 * D) * 3 ^ q = D * (2 * 3 ^ q) := by ac_rfl
  rw [h2] at h1
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hb.hhi h1)

private theorem p23_cold_margin_r3 {p q D lo hi c : Nat}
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

private theorem advance_milestone_r3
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
  have hU : 3 ^ qU' < 2 ^ pU' := p23_gt_one_r3 hbU hUgt
  have sU : FareyBracket pL qL pU' qU' ∧ IsBestUpperUpTo pU' qU' (qL + qU') := by
    subst hpU; subst hqU
    exact farey_tower_repeat_U tU hm.bracket hbest0 hU
  have hL : 2 ^ pL' < 3 ^ qL' := p23_lt_one_r3 hbL hLlt
  have sL : FareyBracket pL' qL' pU' qU' ∧ IsBestUpperUpTo pU' qU' R' := by
    subst hpL; subst hqL; subst hR'
    exact farey_tower_repeat_L tL sU.1 sU.2 hL
  exact ⟨sL.1, sL.2, hR', p23_cold_margin_r3 hD hbU hcm, p23_lt_two_r3 hbU hlt2⟩

private theorem advance_milestone_U_r3
    {pL qL pU qU R c tU pU' qU' R' c' D loU hiU : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (hD : 0 < D)
    (hpU : pU + tU * pL = pU') (hqU : qU + tU * qL = qU')
    (hR' : qL + qU' = R')
    (hbU : Pow23Bracket pU' qU' D loU hiU)
    (hUgt : D < loU) (hcm : (c' + 1) * D ≤ c' * loU) (hlt2 : hiU < 2 * D) :
    FareyMilestone pL qL pU' qU' R' c' := by
  have hbest0 : IsBestUpperUpTo pU qU (qL + qU) := by rw [hm.hR]; exact hm.best
  have hU : 3 ^ qU' < 2 ^ pU' := p23_gt_one_r3 hbU hUgt
  subst hpU; subst hqU; subst hR'
  have sU := farey_tower_repeat_U tU hm.bracket hbest0 hU
  exact ⟨sU.1, sU.2, rfl, p23_cold_margin_r3 hD hbU hcm, p23_lt_two_r3 hbU hlt2⟩

private theorem advance_milestone_L_r3
    {pL qL pU qU R c tL pL' qL' R' D loL hiL : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (hpL : pL + tL * pU = pL') (hqL : qL + tL * qU = qL')
    (hR' : qL' + qU = R')
    (hbL : Pow23Bracket pL' qL' D loL hiL)
    (hLlt : hiL < D) :
    FareyMilestone pL' qL' pU qU R' c := by
  have hbest0 : IsBestUpperUpTo pU qU (qL + qU) := by rw [hm.hR]; exact hm.best
  have hL : 2 ^ pL' < 3 ^ qL' := p23_lt_one_r3 hbL hLlt
  subst hpL; subst hqL; subst hR'
  have sL := farey_tower_repeat_L tL hm.bracket hbest0 hL
  exact ⟨sL.1, sL.2, rfl, hm.hmargin, hm.hltTwo⟩

private abbrev D24_r3 : Nat := 1000000000000000000000000

private theorem b24_19_12_r3 : Pow23Bracket 19 12 D24_r3 986540368545144239906217 986540368545144239906218 := ⟨by decide, by decide⟩
private theorem b24_8_5_r3 : Pow23Bracket 8 5 D24_r3 1053497942386831275720164 1053497942386831275720165 := ⟨by decide, by decide⟩
private theorem b24_38_24_r3 : Pow23Bracket 38 24 D24_r3 973261898769189022397501 973261898769189022397504 :=
  p23_mul_r3 (by decide) rfl rfl b24_19_12_r3 b24_19_12_r3 (by decide) (by decide)
private theorem b24_57_36_r3 : Pow23Bracket 57 36 D24_r3 960162152302702603251801 960162152302702603251806 :=
  p23_mul_r3 (by decide) rfl rfl b24_38_24_r3 b24_19_12_r3 (by decide) (by decide)
private theorem b24_65_41_r3 : Pow23Bracket 65 41 D24_r3 1011528851808608503837287 1011528851808608503837294 :=
  p23_mul_r3 (by decide) rfl rfl b24_57_36_r3 b24_8_5_r3 (by decide) (by decide)
private theorem b24_84_53_r3 : Pow23Bracket 84 53 D24_r3 997914046257311226005978 997914046257311226005987 :=
  p23_mul_r3 (by decide) rfl rfl b24_65_41_r3 b24_19_12_r3 (by decide) (by decide)
private theorem b24_168_106_r3 : Pow23Bracket 168 106 D24_r3 995832443717639089315900 995832443717639089315919 :=
  p23_mul_r3 (by decide) rfl rfl b24_84_53_r3 b24_84_53_r3 (by decide) (by decide)
private theorem b24_336_212_r3 : Pow23Bracket 336 212 D24_r3 991682255960644824526501 991682255960644824526540 :=
  p23_mul_r3 (by decide) rfl rfl b24_168_106_r3 b24_168_106_r3 (by decide) (by decide)
private theorem b24_420_265_r3 : Pow23Bracket 420 265 D24_r3 989613652647265670701808 989613652647265670701857 :=
  p23_mul_r3 (by decide) rfl rfl b24_336_212_r3 b24_84_53_r3 (by decide) (by decide)
private theorem b24_485_306_r3 : Pow23Bracket 485 306 D24_r3 1001022761796411767220802 1001022761796411767220859 :=
  p23_mul_r3 (by decide) rfl rfl b24_420_265_r3 b24_65_41_r3 (by decide) (by decide)
private theorem b24_970_612_r3 : Pow23Bracket 970 612 D24_r3 1002046569634515733866784 1002046569634515733866899 :=
  p23_mul_r3 (by decide) rfl rfl b24_485_306_r3 b24_485_306_r3 (by decide) (by decide)
private theorem b24_1054_665_r3 : Pow23Bracket 1054 665 D24_r3 999956346842238168581403 999956346842238168581528 :=
  p23_mul_r3 (by decide) rfl rfl b24_970_612_r3 b24_84_53_r3 (by decide) (by decide)
private theorem b24_2108_1330_r3 : Pow23Bracket 2108 1330 D24_r3 999912695590074519742148 999912695590074519742399 :=
  p23_mul_r3 (by decide) rfl rfl b24_1054_665_r3 b24_1054_665_r3 (by decide) (by decide)
private theorem b24_3162_1995_r3 : Pow23Bracket 3162 1995 D24_r3 999869046243425868104141 999869046243425868104518 :=
  p23_mul_r3 (by decide) rfl rfl b24_1054_665_r3 b24_2108_1330_r3 (by decide) (by decide)
private theorem b24_3647_2301_r3 : Pow23Bracket 3647 2301 D24_r3 1000891674105338314696533 1000891674105338314696969 :=
  p23_mul_r3 (by decide) rfl rfl b24_485_306_r3 b24_3162_1995_r3 (by decide) (by decide)
private theorem b24_4216_2660_r3 : Pow23Bracket 4216 2660 D24_r3 999825398802209031920591 999825398802209031921094 :=
  p23_mul_r3 (by decide) rfl rfl b24_2108_1330_r3 b24_2108_1330_r3 (by decide) (by decide)
private theorem b24_4701_2966_r3 : Pow23Bracket 4701 2966 D24_r3 1000847982023186090804597 1000847982023186090805159 :=
  p23_mul_r3 (by decide) rfl rfl b24_485_306_r3 b24_4216_2660_r3 (by decide) (by decide)
private theorem b24_7378_4655_r3 : Pow23Bracket 7378 4655 D24_r3 999694467910317653095021 999694467910317653095902 :=
  p23_mul_r3 (by decide) rfl rfl b24_3162_1995_r3 b24_4216_2660_r3 (by decide) (by decide)
private theorem b24_7863_4961_r3 : Pow23Bracket 7863 4961 D24_r3 1000716917220180515357533 1000716917220180515358473 :=
  p23_mul_r3 (by decide) rfl rfl b24_485_306_r3 b24_7378_4655_r3 (by decide) (by decide)
private theorem b24_8432_5320_r3 : Pow23Bracket 8432 5320 D24_r3 999650828089996333881938 999650828089996333882945 :=
  p23_mul_r3 (by decide) rfl rfl b24_4216_2660_r3 b24_4216_2660_r3 (by decide) (by decide)
private theorem b24_9486_5985_r3 : Pow23Bracket 9486 5985 D24_r3 999607190174690975853380 999607190174690975854513 :=
  p23_mul_r3 (by decide) rfl rfl b24_1054_665_r3 b24_8432_5320_r3 (by decide) (by decide)
private theorem b24_9971_6291_r3 : Pow23Bracket 9971 6291 D24_r3 1000629550220220161824180 1000629550220220161825372 :=
  p23_mul_r3 (by decide) rfl rfl b24_485_306_r3 b24_9486_5985_r3 (by decide) (by decide)
private theorem b24_5270_3325_r3 : Pow23Bracket 5270 3325 D24_r3 999781753266340833075854 999781753266340833076483 :=
  p23_mul_r3 (by decide) rfl rfl b24_1054_665_r3 b24_4216_2660_r3 (by decide) (by decide)
private theorem b24_13702_8645_r3 : Pow23Bracket 13702 8645 D24_r3 999432657561966010790514 999432657561966010792150 :=
  p23_mul_r3 (by decide) rfl rfl b24_5270_3325_r3 b24_8432_5320_r3 (by decide) (by decide)
private theorem b24_14187_8951_r3 : Pow23Bracket 14187 8951 D24_r3 1000454839102206673736784 1000454839102206673738479 :=
  p23_mul_r3 (by decide) rfl rfl b24_485_306_r3 b24_13702_8645_r3 (by decide) (by decide)
private theorem b24_15810_9975_r3 : Pow23Bracket 15810 9975 D24_r3 999345402683537308773437 999345402683537308775326 :=
  p23_mul_r3 (by decide) rfl rfl b24_7378_4655_r3 b24_8432_5320_r3 (by decide) (by decide)
private theorem b24_16295_10281_r3 : Pow23Bracket 16295 10281 D24_r3 1000367494982821764290075 1000367494982821764292024 :=
  p23_mul_r3 (by decide) rfl rfl b24_485_306_r3 b24_15810_9975_r3 (by decide) (by decide)
private theorem b24_16864_10640_r3 : Pow23Bracket 16864 10640 D24_r3 999301778101015403372186 999301778101015403374201 :=
  p23_mul_r3 (by decide) rfl rfl b24_8432_5320_r3 b24_8432_5320_r3 (by decide) (by decide)
private theorem b24_21080_13300_r3 : Pow23Bracket 21080 13300 D24_r3 999127298813604321887667 999127298813604321890185 :=
  p23_mul_r3 (by decide) rfl rfl b24_16864_10640_r3 b24_4216_2660_r3 (by decide) (by decide)
private theorem b24_23188_14630_r3 : Pow23Bracket 23188 14630 D24_r3 999040070594340961171051 999040070594340961173821 :=
  p23_mul_r3 (by decide) rfl rfl b24_21080_13300_r3 b24_2108_1330_r3 (by decide) (by decide)
private theorem b24_24242_15295_r3 : Pow23Bracket 24242 15295 D24_r3 998996459340528915207545 998996459340528915210441 :=
  p23_mul_r3 (by decide) rfl rfl b24_23188_14630_r3 b24_1054_665_r3 (by decide) (by decide)
private theorem b24_24727_15601_r3 : Pow23Bracket 24727 15601 D24_r3 1000018194753893029532106 1000018194753893029535063 :=
  p23_mul_r3 (by decide) rfl rfl b24_24242_15295_r3 b24_485_306_r3 (by decide) (by decide)
private theorem b24_49454_31202_r3 : Pow23Bracket 49454 31202 D24_r3 1000036389838835128292125 1000036389838835128298040 :=
  p23_mul_r3 (by decide) rfl rfl b24_24727_15601_r3 b24_24727_15601_r3 (by decide) (by decide)
private theorem b24_50508_31867_r3 : Pow23Bracket 50508 31867 D24_r3 999992735092541921276053 999992735092541921282093 :=
  p23_mul_r3 (by decide) rfl rfl b24_49454_31202_r3 b24_1054_665_r3 (by decide) (by decide)
private theorem b24_101016_63734_r3 : Pow23Bracket 101016 63734 D24_r3 999985470237862722926553 999985470237862722938634 :=
  p23_mul_r3 (by decide) rfl rfl b24_50508_31867_r3 b24_50508_31867_r3 (by decide) (by decide)
private theorem b24_125743_79335_r3 : Pow23Bracket 125743 79335 D24_r3 1000003664727390306246643 1000003664727390306261683 :=
  p23_mul_r3 (by decide) rfl rfl b24_101016_63734_r3 b24_24727_15601_r3 (by decide) (by decide)
private theorem b24_176251_111202_r3 : Pow23Bracket 176251 111202 D24_r3 999996399793308322173034 999996399793308322194115 :=
  p23_mul_r3 (by decide) rfl rfl b24_50508_31867_r3 b24_125743_79335_r3 (by decide) (by decide)
private theorem b24_301994_190537_r3 : Pow23Bracket 301994 190537 D24_r3 1000000064507504852345921 1000000064507504852382043 :=
  p23_mul_r3 (by decide) rfl rfl b24_125743_79335_r3 b24_176251_111202_r3 (by decide) (by decide)
private theorem b24_603988_381074_r3 : Pow23Bracket 603988 381074 D24_r3 1000000129015013865910024 1000000129015013865982269 :=
  p23_mul_r3 (by decide) rfl rfl b24_301994_190537_r3 b24_301994_190537_r3 (by decide) (by decide)
private theorem b24_1207976_762148_r3 : Pow23Bracket 1207976 762148 D24_r3 1000000258030044376693850 1000000258030044376838341 :=
  p23_mul_r3 (by decide) rfl rfl b24_603988_381074_r3 b24_603988_381074_r3 (by decide) (by decide)
private theorem b24_2415952_1524296_r3 : Pow23Bracket 2415952 1524296 D24_r3 1000000516060155332891501 1000000516060155333180484 :=
  p23_mul_r3 (by decide) rfl rfl b24_1207976_762148_r3 b24_1207976_762148_r3 (by decide) (by decide)
private theorem b24_4831904_3048592_r3 : Pow23Bracket 4831904 3048592 D24_r3 1000001032120576983866924 1000001032120576984444891 :=
  p23_mul_r3 (by decide) rfl rfl b24_2415952_1524296_r3 b24_2415952_1524296_r3 (by decide) (by decide)
private theorem b24_9663808_6097184_r3 : Pow23Bracket 9663808 6097184 D24_r3 1000002064242219240619281 1000002064242219241775217 :=
  p23_mul_r3 (by decide) rfl rfl b24_4831904_3048592_r3 b24_4831904_3048592_r3 (by decide) (by decide)
private theorem b24_14495712_9145776_r3 : Pow23Bracket 14495712 9145776 D24_r3 1000003096364926771356562 1000003096364926773090468 :=
  p23_mul_r3 (by decide) rfl rfl b24_9663808_6097184_r3 b24_4831904_3048592_r3 (by decide) (by decide)
private theorem b24_15703688_9907924_r3 : Pow23Bracket 15703688 9907924 D24_r3 1000003354395770103229873 1000003354395770105108272 :=
  p23_mul_r3 (by decide) rfl rfl b24_14495712_9145776_r3 b24_1207976_762148_r3 (by decide) (by decide)
private theorem b24_16307676_10288998_r3 : Pow23Bracket 16307676 10288998 D24_r3 1000003483411216736556688 1000003483411216738507334 :=
  p23_mul_r3 (by decide) rfl rfl b24_15703688_9907924_r3 b24_603988_381074_r3 (by decide) (by decide)
private theorem b24_16609670_10479535_r3 : Pow23Bracket 16609670 10479535 D24_r3 1000003547918946295068575 1000003547918946297055344 :=
  p23_mul_r3 (by decide) rfl rfl b24_16307676_10288998_r3 b24_301994_190537_r3 (by decide) (by decide)
private theorem b24_16785921_10590737_r3 : Pow23Bracket 16785921 10590737 D24_r3 999999947699481375709626 999999947699481377717470 :=
  p23_mul_r3 (by decide) rfl rfl b24_16609670_10479535_r3 b24_176251_111202_r3 (by decide) (by decide)
private theorem b24_17087915_10781274_r3 : Pow23Bracket 17087915 10781274 D24_r3 1000000012206982854279588 1000000012206982856323555 :=
  p23_mul_r3 (by decide) rfl rfl b24_301994_190537_r3 b24_16785921_10590737_r3 (by decide) (by decide)
private theorem b24_34175830_21562548_r3 : Pow23Bracket 34175830 21562548 D24_r3 1000000024413965857569606 1000000024413965861657541 :=
  p23_mul_r3 (by decide) rfl rfl b24_17087915_10781274_r3 b24_17087915_10781274_r3 (by decide) (by decide)
private theorem b24_68351660_43125096_r3 : Pow23Bracket 68351660 43125096 D24_r3 1000000048827932311180940 1000000048827932319356812 :=
  p23_mul_r3 (by decide) rfl rfl b24_34175830_21562548_r3 b24_34175830_21562548_r3 (by decide) (by decide)
private theorem b24_85137581_53715833_r3 : Pow23Bracket 85137581 53715833 D24_r3 999999996527411133164382 999999996527411143348099 :=
  p23_mul_r3 (by decide) rfl rfl b24_16785921_10590737_r3 b24_68351660_43125096_r3 (by decide) (by decide)
private theorem b24_170275162_107431666_r3 : Pow23Bracket 170275162 107431666 D24_r3 999999993054822278387637 999999993054822298755072 :=
  p23_mul_r3 (by decide) rfl rfl b24_85137581_53715833_r3 b24_85137581_53715833_r3 (by decide) (by decide)
private theorem b24_255412743_161147499_r3 : Pow23Bracket 255412743 161147499 D24_r3 999999989582233435669765 999999989582233466220918 :=
  p23_mul_r3 (by decide) rfl rfl b24_170275162_107431666_r3 b24_85137581_53715833_r3 (by decide) (by decide)
private theorem b24_272500658_171928773_r3 : Pow23Bracket 272500658 171928773 D24_r3 1000000001789216162779855 1000000001789216195374976 :=
  p23_mul_r3 (by decide) rfl rfl b24_17087915_10781274_r3 b24_255412743_161147499_r3 (by decide) (by decide)
private theorem b24_357638239_225644606_r3 : Pow23Bracket 357638239 225644606 D24_r3 999999998316627289731024 999999998316627332509863 :=
  p23_mul_r3 (by decide) rfl rfl b24_85137581_53715833_r3 b24_272500658_171928773_r3 (by decide) (by decide)
private theorem b24_630138897_397573379_r3 : Pow23Bracket 630138897 397573379 D24_r3 1000000000105843449498961 1000000000105843524872922 :=
  p23_mul_r3 (by decide) rfl rfl b24_272500658_171928773_r3 b24_357638239_225644606_r3 (by decide) (by decide)
private theorem b24_1260277794_795146758_r3 : Pow23Bracket 1260277794 795146758 D24_r3 1000000000211686899009124 1000000000211687049757047 :=
  p23_mul_r3 (by decide) rfl rfl b24_630138897_397573379_r3 b24_630138897_397573379_r3 (by decide) (by decide)
private theorem b24_1890416691_1192720137_r3 : Pow23Bracket 1890416691 1192720137 D24_r3 1000000000317530348530490 1000000000317530574652375 :=
  p23_mul_r3 (by decide) rfl rfl b24_630138897_397573379_r3 b24_1260277794_795146758_r3 (by decide) (by decide)
private theorem b24_2520555588_1590293516_r3 : Pow23Bracket 2520555588 1590293516 D24_r3 1000000000423373798063059 1000000000423374099558906 :=
  p23_mul_r3 (by decide) rfl rfl b24_1260277794_795146758_r3 b24_1260277794_795146758_r3 (by decide) (by decide)
private theorem b24_4410972279_2783013653_r3 : Pow23Bracket 4410972279 2783013653 D24_r3 1000000000740904146727983 1000000000740904674345716 :=
  p23_mul_r3 (by decide) rfl rfl b24_1890416691_1192720137_r3 b24_2520555588_1590293516_r3 (by decide) (by decide)
private theorem b24_5041111176_3180587032_r3 : Pow23Bracket 5041111176 3180587032 D24_r3 1000000000846747596305363 1000000000846748199297058 :=
  p23_mul_r3 (by decide) rfl rfl b24_2520555588_1590293516_r3 b24_2520555588_1590293516_r3 (by decide) (by decide)
private theorem b24_9452083455_5963600685_r3 : Pow23Bracket 9452083455 5963600685 D24_r3 1000000001587651743660704 1000000001587652874270134 :=
  p23_mul_r3 (by decide) rfl rfl b24_4410972279_2783013653_r3 b24_5041111176_3180587032_r3 (by decide) (by decide)
private theorem b24_9809721694_6189245291_r3 : Pow23Bracket 9809721694 6189245291 D24_r3 999999999904279030719118 999999999904280204107386 :=
  p23_mul_r3 (by decide) rfl rfl b24_357638239_225644606_r3 b24_9452083455_5963600685_r3 (by decide) (by decide)
private theorem b24_10439860591_6586818670_r3 : Pow23Bracket 10439860591 6586818670 D24_r3 1000000000010122480207947 1000000000010123728970177 :=
  p23_mul_r3 (by decide) rfl rfl b24_630138897_397573379_r3 b24_9809721694_6189245291_r3 (by decide) (by decide)
private theorem b24_20879721182_13173637340_r3 : Pow23Bracket 20879721182 13173637340 D24_r3 1000000000020244960415996 1000000000020247457940457 :=
  p23_mul_r3 (by decide) rfl rfl b24_10439860591_6586818670_r3 b24_10439860591_6586818670_r3 (by decide) (by decide)
private theorem b24_41759442364_26347274680_r3 : Pow23Bracket 41759442364 26347274680 D24_r3 1000000000040489920832401 1000000000040494915881324 :=
  p23_mul_r3 (by decide) rfl rfl b24_20879721182_13173637340_r3 b24_20879721182_13173637340_r3 (by decide) (by decide)
private theorem b24_83518884728_52694549360_r3 : Pow23Bracket 83518884728 52694549360 D24_r3 1000000000080979841666441 1000000000080989831764288 :=
  p23_mul_r3 (by decide) rfl rfl b24_41759442364_26347274680_r3 b24_41759442364_26347274680_r3 (by decide) (by decide)
private theorem b24_93958745319_59281368030_r3 : Pow23Bracket 93958745319 59281368030 D24_r3 1000000000091102321875207 1000000000091113560735285 :=
  p23_mul_r3 (by decide) rfl rfl b24_10439860591_6586818670_r3 b24_83518884728_52694549360_r3 (by decide) (by decide)
private theorem b24_103768467013_65470613321_r3 : Pow23Bracket 103768467013 65470613321 D24_r3 999999999995381352585604 999999999995393764833950 :=
  p23_mul_r3 (by decide) rfl rfl b24_9809721694_6189245291_r3 b24_93958745319_59281368030_r3 (by decide) (by decide)

/-- Intermediate `FareyMilestone` (`R = 2,966`, `c = 1,122`). -/
theorem farey_milestone_2966 :
    FareyMilestone 1054 665 3647 2301 2966 1122 :=
  advance_milestone_U_r3 (tU := 3) farey_milestone_971 (by decide)
    rfl rfl rfl b24_3647_2301_r3 (by decide) (by decide) (by decide)

/-- Intermediate `FareyMilestone` (`R = 3,631`, `c = 1,180`). -/
theorem farey_milestone_3631 :
    FareyMilestone 1054 665 4701 2966 3631 1180 :=
  advance_milestone_U_r3 (tU := 4) farey_milestone_971 (by decide)
    rfl rfl rfl b24_4701_2966_r3 (by decide) (by decide) (by decide)

/-- Intermediate `FareyMilestone` (`R = 5,626`, `c = 1,395`). -/
theorem farey_milestone_5626 :
    FareyMilestone 1054 665 7863 4961 5626 1395 :=
  advance_milestone_U_r3 (tU := 7) farey_milestone_971 (by decide)
    rfl rfl rfl b24_7863_4961_r3 (by decide) (by decide) (by decide)

/-- Intermediate `FareyMilestone` (`R = 6,956`, `c = 1,589`). -/
theorem farey_milestone_6956 :
    FareyMilestone 1054 665 9971 6291 6956 1589 :=
  advance_milestone_U_r3 (tU := 9) farey_milestone_971 (by decide)
    rfl rfl rfl b24_9971_6291_r3 (by decide) (by decide) (by decide)

/-- Intermediate `FareyMilestone` (`R = 9,616`, `c = 2,199`). -/
theorem farey_milestone_9616 :
    FareyMilestone 1054 665 14187 8951 9616 2199 :=
  advance_milestone_U_r3 (tU := 13) farey_milestone_971 (by decide)
    rfl rfl rfl b24_14187_8951_r3 (by decide) (by decide) (by decide)

/-- Intermediate `FareyMilestone` (`R = 10,946`, `c = 2,722`). -/
theorem farey_milestone_10946 :
    FareyMilestone 1054 665 16295 10281 10946 2722 :=
  advance_milestone_U_r3 (tU := 15) farey_milestone_971 (by decide)
    rfl rfl rfl b24_16295_10281_r3 (by decide) (by decide) (by decide)

/-- **`987M_adv15` Farey Milestone (`R = 6,586,818,670`, `c = 9,447,915,811`)**:
    Obtained by `tL = 15` left-advances from `farey_milestone_623217985`, keeping `(pU, qU, c)`
    unchanged (so the zero-Rhin threshold remains `1,252,079,937,961,456,250`). -/
theorem farey_milestone_987M_adv15 :
    FareyMilestone 9809721694 6189245291 630138897 397573379 6586818670 9447915811 :=
  advance_milestone_L_r3 (tL := 15) farey_milestone_623217985
    rfl rfl rfl b24_9809721694_6189245291_r3 (by decide)

/-- **`idx22_adv9` Farey Milestone (`R = 72,057,431,991`, `D24`-certified `c = 98,790,017,808`)**:
    Obtained by `tU = 1, tL = 9` from `farey_milestone_987M_adv15`, certifying zero-Rhin cone
    `72,057,431,991 ≤ sumR` above `X_D24 = 216,903,977,904,651,231,344 < 2^{68}`. -/
theorem farey_milestone_idx22_adv9 :
    FareyMilestone 103768467013 65470613321 10439860591 6586818670 72057431991 98790017808 :=
  advance_milestone_r3 (tU := 1) (tL := 9) farey_milestone_987M_adv15 (by decide)
    rfl rfl rfl rfl rfl b24_10439860591_6586818670_r3 b24_103768467013_65470613321_r3
    (by decide) (by decide) (by decide) (by decide)

/-! ### Per-Odd-Step Farey Contraction Engine (`17 * conSumR < 7 * N * expSumR`) -/

private theorem farey_milestone_cold_margin_r3 {pL qL pU qU R c : Nat}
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

private theorem contractive_per_odd_step_from_margin_r3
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

private theorem contractive_per_odd_step_from_delta_r3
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
  exact contractive_per_odd_step_from_margin_r3 hr1 hc1 hr_hi hrN hmarg hstep

private theorem contractive_per_odd_step_shrink_r3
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

private theorem validChain_per_odd_step_product_r3 {N : Nat} (hN : 1 ≤ N) :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      (∀ b ∈ bs, 3 ^ b.r < 2 ^ (b.r + b.e) → ∀ x_next : Nat,
        2 ^ (b.r + b.e) * x_next = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) →
        (N + 1) ^ b.r * x_next < N ^ b.r * blockX b) →
      ∀ b0 rest, bs = b0 :: rest →
      (N + 1) ^ conSumR_r3 bs * 2 ^ expSumR bs * (2 ^ r_end * u_end - 1) <
        N ^ conSumR_r3 bs * 3 ^ expSumR bs * blockX b0 := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hpos hstep_con b0 rest' heq
    cases heq
    have hb := hpos b (List.mem_cons_self _ _)
    have hxb_pos : 1 ≤ blockX b := blockX_pos_of_pos_r3 hb
    cases rest with
    | nil =>
      rcases hvc with ⟨_, htr⟩
      have hxtr := block_x_transition_eq hb.2.2 hu_end htr
      simp only [conSumR_r3, expSumR, Nat.add_zero]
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
      have hc_cons : conSumR_r3 (b :: b1 :: tail) =
          (if 3 ^ b.r < 2 ^ (b.r + b.e) then b.r else 0) + conSumR_r3 (b1 :: tail) := rfl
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
          (Nat.mul_pos (Nat.pow_pos (a := N) (n := conSumR_r3 (b1 :: tail)) hN)
            (Nat.pow_pos (a := 3) (n := expSumR (b1 :: tail)) (by decide)))
        have ha1 : 2 ^ b.r * ((N + 1) ^ conSumR_r3 (b1 :: tail) *
              2 ^ expSumR (b1 :: tail) * (2 ^ r_end * u_end - 1)) =
            (N + 1) ^ conSumR_r3 (b1 :: tail) * (2 ^ b.r * 2 ^ expSumR (b1 :: tail)) *
              (2 ^ r_end * u_end - 1) := by ac_rfl
        have ha2 : 2 ^ b.r * (N ^ conSumR_r3 (b1 :: tail) *
              3 ^ expSumR (b1 :: tail) * blockX b1) =
            (N ^ conSumR_r3 (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              (2 ^ b.r * blockX b1) := by ac_rfl
        have ha3 : (N ^ conSumR_r3 (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              (3 ^ b.r * blockX b) =
            N ^ conSumR_r3 (b1 :: tail) * (3 ^ b.r * 3 ^ expSumR (b1 :: tail)) *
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
          (Nat.mul_pos (Nat.pow_pos (a := N) (n := conSumR_r3 (b1 :: tail)) hN)
            (Nat.pow_pos (a := 3) (n := expSumR (b1 :: tail)) (by decide)))
        have ha1 : (N + 1) ^ b.r * ((N + 1) ^ conSumR_r3 (b1 :: tail) *
              2 ^ expSumR (b1 :: tail) * (2 ^ r_end * u_end - 1)) =
            ((N + 1) ^ b.r * (N + 1) ^ conSumR_r3 (b1 :: tail)) *
              2 ^ expSumR (b1 :: tail) * (2 ^ r_end * u_end - 1) := by ac_rfl
        have ha2 : (N + 1) ^ b.r * (N ^ conSumR_r3 (b1 :: tail) *
              3 ^ expSumR (b1 :: tail) * blockX b1) =
            (N ^ conSumR_r3 (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              ((N + 1) ^ b.r * blockX b1) := by ac_rfl
        have ha3 : (N ^ conSumR_r3 (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              (N ^ b.r * blockX b) =
            (N ^ b.r * N ^ conSumR_r3 (b1 :: tail)) *
              3 ^ expSumR (b1 :: tail) * blockX b := by ac_rfl
        rw [ha1, ha2] at h1
        rw [ha3] at h2
        exact Nat.lt_trans h1 h2

private theorem cycle_per_odd_step_contractive_17_7_r3 {N : Nat}
    (hN150 : 150 ≤ N)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hstep_con : ∀ b ∈ b0 :: bs, 3 ^ b.r < 2 ^ (b.r + b.e) → ∀ x_next : Nat,
      2 ^ (b.r + b.e) * x_next = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) →
      (N + 1) ^ b.r * x_next < N ^ b.r * blockX b) :
    17 * conSumR_r3 (b0 :: bs) < 7 * N * expSumR (b0 :: bs) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hprod := validChain_per_odd_step_product_r3 (by omega : 1 ≤ N)
    (b0 :: bs) b0.r b0.u hcyc hb0.1 hb0.2.2 hpos hstep_con b0 bs rfl
  have hx_eq : 2 ^ b0.r * b0.u - 1 = blockX b0 := rfl
  rw [hx_eq] at hprod
  have hlt : (N + 1) ^ conSumR_r3 (b0 :: bs) * 2 ^ expSumR (b0 :: bs) <
      N ^ conSumR_r3 (b0 :: bs) * 3 ^ expSumR (b0 :: bs) :=
    Nat.lt_of_mul_lt_mul_right hprod
  let C := conSumR_r3 (b0 :: bs)
  let S := expSumR (b0 :: bs)
  rcases Nat.lt_or_ge (17 * C) (7 * N * S) with hok | hbad
  · exact hok
  · exfalso
    have hpow17 : ((N + 1) ^ C * 2 ^ S) ^ 17 < (N ^ C * 3 ^ S) ^ 17 :=
      pow_lt_pow_left_r3 hlt (by decide)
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

/-! ### Reusable Generic Rhin Engines (Finite Farey Band + Adaptive `H3` + `P_exp ≥ 1`) -/

set_option exponentiation.threshold 5000 in
private theorem pow2_25_mul_pow14_lt_pow2_sub_one_r3 :
    ∀ L : Nat, 971 ≤ L → 2 ^ 25 * L ^ 14 < 2 ^ (L - 1) := by
  apply nat_le_ind_r3 (P := fun L => 2 ^ 25 * L ^ 14 < 2 ^ (L - 1)) 971
  · have h971 : (971 : Nat) ≤ 2 ^ 10 := by decide
    have hpow14 := Nat.pow_le_pow_left h971 14
    rw [← Nat.pow_mul 2 10 14, show (10 * 14 : Nat) = 140 from rfl] at hpow14
    have h1 : 2 ^ 25 * 971 ^ 14 ≤ 2 ^ 25 * 2 ^ 140 := Nat.mul_le_mul_left (2 ^ 25) hpow14
    rw [← Nat.pow_add 2 25 140, show (25 + 140 : Nat) = 165 from rfl] at h1
    have hlt : 2 ^ 165 < 2 ^ (971 - 1) :=
      pow2_lt_pow2_of_lt_r3 (by decide : 165 < 971 - 1)
    exact Nat.lt_of_le_of_lt h1 hlt
  · intro k hk ih
    exact pow2_step_of_pow14_r3 (2 ^ 25) k (by omega) ih

private theorem expansiveBlockCount_pos_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hxm : 97800000 ≤ blockX b0) :
    1 ≤ expansiveBlockCount (b0 :: bs) := by
  rcases Nat.lt_or_ge (expansiveBlockCount (b0 :: bs)) 1 with h0 | h1
  · exfalso
    have hP0 : expansiveBlockCount (b0 :: bs) = 0 := by omega
    have hS0 : expSumR (b0 :: bs) = 0 := expSumR_eq_zero_of_expCount_eq_zero_r3 (b0 :: bs) hP0
    have hrmax := cycle_every_block_r_le_expSumR_add_len2 b0 bs hpos hcyc
    rw [hS0, Nat.zero_add] at hrmax
    rcases Nat.lt_or_ge (len2 (blockX b0)) 971 with hL970 | hL971
    · have hbr : ∀ b ∈ b0 :: bs, b.r < 971 := fun b hb => by
        have := hrmax b hb; omega
      have hcon := cycle_farey_bounded_r_contractive_sharp_17_7 (M := 100000) (a := 979)
        farey_milestone_971 (by decide) (by decide) (by decide) b0 bs hpos hcyc hmin hbr (by omega)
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
      have hdom := pow2_25_mul_pow14_lt_pow2_sub_one_r3 L hL971
      have hge2D : 2 * (458 * (2 * (expSumR (b0 :: bs) + len2 (blockX b0))) ^ 14 + 1) ≤ blockX b0 := by
        rw [hS0]
        exact Nat.le_trans h2D0_le (Nat.le_trans (Nat.le_of_lt hdom) hpow2_lo)
      have hstep := cycle_contractive_and_step_bounds_of_log23 hlog b0 bs hpos hcyc hmin hge2D
      have h1 := hstep.2.1
      omega
  · exact h1

private theorem rhin_farey_band_contradiction
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    {pL qL pU qU R c M a P s_num s_den r_num r_den K_RE L_min L_max : Nat}
    (hmil : FareyMilestone pL qL pU qU R c)
    (hM : 1 ≤ M) (ha150 : 150 ≤ a)
    (ha_step : (a + 1) * (M * c + 1) ≤ a * (M * (c + 1)))
    (hs_den_pos : 1 ≤ s_den) (hr_den_pos : 1 ≤ r_den)
    (hL_lo : L_min ≤ len2 (blockX b0)) (hL_hi : len2 (blockX b0) ≤ L_max)
    (hMc : M * c ≤ 2 ^ (L_min - 1))
    (hP_le : expansiveBlockCount (b0 :: bs) ≤ P)
    (hSexp : s_den * expSumR (b0 :: bs) ≤ s_num * len2 (blockX b0))
    (hRmax : r_den * (expSumR (b0 :: bs) + len2 (blockX b0)) ≤ r_num * len2 (blockX b0))
    (hR_lt : r_num * L_max < r_den * R)
    (hK_RE : 2 * (17 * s_den * P + 7 * a * s_num) * r_num ≤ 17 * s_den * r_den * K_RE)
    (h56 : 56 ≤ L_min)
    (hBase : c + (c + 1) * P * (1 + 458 * (K_RE * L_min ^ 2) ^ 14) < 2 ^ (L_min - 1)) :
    False := by
  let L := len2 (blockX b0)
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := blockX_pos_of_pos_r3 hb0
  have hL_pos : 1 ≤ L := (pow2_len2_bounds hx0_pos).1
  have hpow2_lo : 2 ^ (L - 1) ≤ blockX b0 := (pow2_len2_bounds hx0_pos).2.1
  have hrmax_all := cycle_every_block_r_le_expSumR_add_len2 b0 bs hpos hcyc
  have hbr : ∀ b ∈ b0 :: bs, b.r < R := by
    intro b hb
    have h1 : r_den * b.r ≤ r_den * (expSumR (b0 :: bs) + L) := Nat.mul_le_mul_left r_den (hrmax_all b hb)
    have h2 : r_num * L ≤ r_num * L_max := Nat.mul_le_mul_left r_num hL_hi
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans hRmax h2)) hR_lt)
  have hxb_ge : M * c ≤ blockX b0 := by
    have hpow_le : 2 ^ (L_min - 1) ≤ 2 ^ (L - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact Nat.le_trans hMc (Nat.le_trans hpow_le hpow2_lo)
  have hcon := cycle_farey_bounded_r_contractive_sharp_17_7 hmil hM ha150 ha_step
    b0 bs hpos hcyc hmin hbr hxb_ge
  have hlen_split := contractiveBlockCount_add_expansiveBlockCount (b0 :: bs) (fun b hb => (hpos b hb).1)
  have hlen_le : 17 * s_den * (b0 :: bs).length ≤ (17 * s_den * P + 7 * a * s_num) * L := by
    have h1 : 17 * s_den * contractiveBlockCount (b0 :: bs) < 7 * a * (s_den * expSumR (b0 :: bs)) := by
      have ha1 : 17 * s_den * contractiveBlockCount (b0 :: bs) = s_den * (17 * contractiveBlockCount (b0 :: bs)) := by ac_rfl
      have ha2 : 7 * a * (s_den * expSumR (b0 :: bs)) = s_den * (7 * a * expSumR (b0 :: bs)) := by ac_rfl
      rw [ha1, ha2]
      exact Nat.mul_lt_mul_of_pos_left hcon hs_den_pos
    have h2 : 7 * a * (s_den * expSumR (b0 :: bs)) ≤ 7 * a * (s_num * L) :=
      Nat.mul_le_mul_left (7 * a) hSexp
    have h3 : 17 * s_den * expansiveBlockCount (b0 :: bs) ≤ 17 * s_den * P :=
      Nat.mul_le_mul_left (17 * s_den) hP_le
    have h4 : 17 * s_den * P ≤ 17 * s_den * P * L := Nat.le_mul_of_pos_right _ hL_pos
    have hlen_eq : (b0 :: bs).length = contractiveBlockCount (b0 :: bs) + expansiveBlockCount (b0 :: bs) :=
      hlen_split.symm
    rw [hlen_eq, Nat.mul_add]
    have ha3 : 7 * a * (s_num * L) = 7 * a * s_num * L := by ac_rfl
    have hc_le : 17 * s_den * contractiveBlockCount (b0 :: bs) ≤ 7 * a * s_num * L := by
      omega
    have hp_le2 : 17 * s_den * expansiveBlockCount (b0 :: bs) ≤ 17 * s_den * P * L :=
      Nat.le_trans h3 h4
    rw [Nat.add_mul, Nat.add_comm (17 * s_den * P * L)]
    exact Nat.add_le_add hc_le hp_le2
  have hsumR_mul : sumR (b0 :: bs) ≤ (b0 :: bs).length * (expSumR (b0 :: bs) + L) :=
    sumR_le_len_mul_max_r3 (expSumR (b0 :: bs) + L) (b0 :: bs) hrmax_all
  have hsumRE_2 := cycle_sumRE_le_two_mul_sumR b0 bs hpos hcyc
  have hsumRE_le : sumRE (b0 :: bs) ≤ K_RE * L ^ 2 := by
    have h1 : (17 * s_den * r_den) * sumR (b0 :: bs) ≤
        (17 * s_den * (b0 :: bs).length) * (r_den * (expSumR (b0 :: bs) + L)) := by
      have ha : (17 * s_den * r_den) * sumR (b0 :: bs) ≤
          (17 * s_den * r_den) * ((b0 :: bs).length * (expSumR (b0 :: bs) + L)) :=
        Nat.mul_le_mul_left _ hsumR_mul
      have hb : (17 * s_den * r_den) * ((b0 :: bs).length * (expSumR (b0 :: bs) + L)) =
          (17 * s_den * (b0 :: bs).length) * (r_den * (expSumR (b0 :: bs) + L)) := by ac_rfl
      omega
    have h2 : (17 * s_den * (b0 :: bs).length) * (r_den * (expSumR (b0 :: bs) + L)) ≤
        ((17 * s_den * P + 7 * a * s_num) * L) * (r_num * L) :=
      Nat.mul_le_mul hlen_le hRmax
    have h3 : ((17 * s_den * P + 7 * a * s_num) * L) * (r_num * L) =
        ((17 * s_den * P + 7 * a * s_num) * r_num) * L ^ 2 := by
      rw [Nat.pow_two]; ac_rfl
    have h4 : (17 * s_den * r_den) * sumRE (b0 :: bs) ≤
        2 * ((17 * s_den * r_den) * sumR (b0 :: bs)) := by
      have hm := Nat.mul_le_mul_left (17 * s_den * r_den) hsumRE_2
      have ha : (17 * s_den * r_den) * (2 * sumR (b0 :: bs)) =
          2 * ((17 * s_den * r_den) * sumR (b0 :: bs)) := by ac_rfl
      omega
    have h5 : 2 * (((17 * s_den * P + 7 * a * s_num) * r_num) * L ^ 2) ≤
        (17 * s_den * r_den) * (K_RE * L ^ 2) := by
      have hm := Nat.mul_le_mul_right (L ^ 2) hK_RE
      have ha1 : 2 * (((17 * s_den * P + 7 * a * s_num) * r_num) * L ^ 2) =
          (2 * (17 * s_den * P + 7 * a * s_num) * r_num) * L ^ 2 := by ac_rfl
      have ha2 : (17 * s_den * r_den) * (K_RE * L ^ 2) =
          (17 * s_den * r_den * K_RE) * L ^ 2 := by ac_rfl
      rw [ha1, ha2]
      exact hm
    have hpos_coeff : 0 < 17 * s_den * r_den := Nat.mul_pos (Nat.mul_pos (by decide) hs_den_pos) hr_den_pos
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h4 (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans h1 (h3 ▸ h2))) h5)) hpos_coeff
  have hhot_le : hotBlockCount c (b0 :: bs) ≤ P := by
    have hcold : ∀ b ∈ b0 :: bs, 3 ^ b.r < 2 ^ (b.r + b.e) → IsColdBlock c b :=
      fun b hb hcon_b =>
        farey_contractive_is_cold hmil.best hmil.hmargin b (hpos b hb).1 (hbr b hb) hcon_b
    have hle := hotBlockCount_le_expansiveBlockCount_of_cold_r3 c (b0 :: bs)
      (fun b hb => (hpos b hb).1) hcold
    omega
  have hbaker := multi_hot_block_baker_bound c b0 bs hlog hpos hcyc hmin
  have hpow14 : (sumRE (b0 :: bs)) ^ 14 ≤ K_RE ^ 14 * L ^ 28 := by
    have hp := Nat.pow_le_pow_left hsumRE_le 14
    rw [Nat.mul_pow K_RE (L ^ 2) 14, ← Nat.pow_mul L 2 14] at hp
    exact hp
  have hrhs_le : c + (c + 1) * hotBlockCount c (b0 :: bs) * (1 + 458 * (sumRE (b0 :: bs)) ^ 14) ≤
      (c + (c + 1) * P) + ((c + 1) * P * 458 * K_RE ^ 14) * L ^ 28 := by
    have hmul_hot : (c + 1) * hotBlockCount c (b0 :: bs) ≤ (c + 1) * P :=
      Nat.mul_le_mul_left (c + 1) hhot_le
    have h1 : 1 + 458 * (sumRE (b0 :: bs)) ^ 14 ≤ 1 + 458 * (K_RE ^ 14 * L ^ 28) := by
      have := Nat.mul_le_mul_left 458 hpow14
      omega
    have hm := Nat.mul_le_mul hmul_hot h1
    rw [Nat.mul_add ((c + 1) * P) 1 _] at hm
    have ha : (c + 1) * P * (458 * (K_RE ^ 14 * L ^ 28)) =
        ((c + 1) * P * 458 * K_RE ^ 14) * L ^ 28 := by ac_rfl
    omega
  have hdom : ∀ k : Nat, L_min ≤ k →
      (c + (c + 1) * P) + ((c + 1) * P * 458 * K_RE ^ 14) * k ^ 28 < 2 ^ (k - 1) := by
    apply nat_le_ind_r3 (P := fun k => (c + (c + 1) * P) + ((c + 1) * P * 458 * K_RE ^ 14) * k ^ 28 < 2 ^ (k - 1)) L_min
    · have halg : (c + (c + 1) * P) + ((c + 1) * P * 458 * K_RE ^ 14) * L_min ^ 28 =
          c + (c + 1) * P * (1 + 458 * (K_RE * L_min ^ 2) ^ 14) := by
        rw [Nat.mul_pow K_RE (L_min ^ 2) 14, ← Nat.pow_mul L_min 2 14, Nat.mul_add, Nat.mul_one]
        ac_rfl
      rw [halg]
      exact hBase
    · intro k hk ih
      exact baker_step_of_pow_gen (by decide) (by omega) ih
  have hlt := hdom L hL_lo
  omega

private theorem h3_adaptive_rhin_contradiction
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    {P_cap k_S k_R k_P exp_tot L_base L_pow2 : Nat}
    (hP_cap : expansiveBlockCount (b0 :: bs) ≤ P_cap)
    (hSexp : expSumR (b0 :: bs) ≤ 2 ^ k_S * len2 (blockX b0))
    (hRmax : expSumR (b0 :: bs) + len2 (blockX b0) ≤ 2 ^ k_R * len2 (blockX b0))
    (hP_pow2 : P_cap ≤ 2 ^ k_P)
    (hexp_tot : 9 + 14 * (k_R + 1) + 2 + k_P + 9 + 14 * (9 + 14 * (k_R + 1) + 3 + k_S + k_R) = exp_tot)
    (hL_ge : L_base ≤ len2 (blockX b0))
    (hL_476 : 476 ≤ L_base)
    (hL_le_pow : L_base ≤ 2 ^ L_pow2)
    (hlt_exp : exp_tot + L_pow2 * 238 < L_base - 1) :
    False := by
  let L := len2 (blockX b0)
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := blockX_pos_of_pos_r3 hb0
  have hL_pos : 1 ≤ L := (pow2_len2_bounds hx0_pos).1
  have hpow2_lo : 2 ^ (L - 1) ≤ blockX b0 := (pow2_len2_bounds hx0_pos).2.1
  have hpowL14_pos : 1 ≤ L ^ 14 := Nat.pow_pos hL_pos
  have hsumRE_2 := cycle_sumRE_le_two_mul_sumR b0 bs hpos hcyc
  let R_max := expSumR (b0 :: bs) + L
  let D := 458 * (2 * R_max) ^ 14 + 1
  let exp_D := 9 + 14 * (k_R + 1)
  let exp_RE := exp_D + 3 + k_S + k_R
  let exp_fac := 9 + 14 * exp_RE
  have h2R_le : 2 * R_max ≤ 2 ^ (k_R + 1) * L := by
    have hm := Nat.mul_le_mul_left 2 hRmax
    have ha : 2 * (2 ^ k_R * L) = 2 ^ (k_R + 1) * L := by
      rw [Nat.pow_succ 2 k_R]; ac_rfl
    exact Nat.le_trans hm (Nat.le_of_eq ha)
  have h2R_pow14 : (2 * R_max) ^ 14 ≤ 2 ^ (14 * (k_R + 1)) * L ^ 14 := by
    have hp := Nat.pow_le_pow_left h2R_le 14
    rw [Nat.mul_pow (2 ^ (k_R + 1)) L 14, ← Nat.pow_mul 2 (k_R + 1) 14, Nat.mul_comm (k_R + 1) 14] at hp
    exact hp
  have hD_le : D ≤ 2 ^ exp_D * L ^ 14 := by
    dsimp only [D, exp_D]
    have h1 : 458 * (2 * R_max) ^ 14 ≤ 458 * (2 ^ (14 * (k_R + 1)) * L ^ 14) :=
      Nat.mul_le_mul_left 458 h2R_pow14
    have h2 : 458 * (2 ^ (14 * (k_R + 1)) * L ^ 14) + 1 ≤ 459 * (2 ^ (14 * (k_R + 1)) * L ^ 14) := by
      have : 1 ≤ 2 ^ (14 * (k_R + 1)) * L ^ 14 := Nat.mul_pos (Nat.pow_pos (by decide)) hpowL14_pos
      omega
    have h3 : 459 * (2 ^ (14 * (k_R + 1)) * L ^ 14) ≤ 2 ^ 9 * (2 ^ (14 * (k_R + 1)) * L ^ 14) :=
      Nat.mul_le_mul_right _ (by decide : 459 ≤ 2 ^ 9)
    have h4 : 2 ^ 9 * (2 ^ (14 * (k_R + 1)) * L ^ 14) = 2 ^ (9 + 14 * (k_R + 1)) * L ^ 14 := by
      rw [← Nat.mul_assoc, ← Nat.pow_add 2 9 (14 * (k_R + 1))]
    omega
  have hdom : ∀ k : Nat, L_base ≤ k → 2 ^ exp_tot * k ^ 238 < 2 ^ (k - 1) := by
    apply nat_le_ind_r3 (P := fun k => 2 ^ exp_tot * k ^ 238 < 2 ^ (k - 1)) L_base
    · have hpow238 : L_base ^ 238 ≤ 2 ^ (L_pow2 * 238) := by
        have hp := Nat.pow_le_pow_left hL_le_pow 238
        rwa [← Nat.pow_mul 2 L_pow2 238] at hp
      have h1 : 2 ^ exp_tot * L_base ^ 238 ≤ 2 ^ (exp_tot + L_pow2 * 238) := by
        have hm := Nat.mul_le_mul_left (2 ^ exp_tot) hpow238
        rwa [← Nat.pow_add 2 exp_tot (L_pow2 * 238)] at hm
      exact Nat.lt_of_le_of_lt h1 (pow2_lt_pow2_of_lt_r3 hlt_exp)
    · intro k hk ih
      exact pow2_step_of_pow_gen (by decide) (by omega) ih
  have hdom_L := hdom L hL_ge
  have hpowL_mono : L ^ 14 ≤ L ^ 238 := Nat.pow_le_pow_right hL_pos (by decide)
  have h2D_le : 2 * D ≤ 2 ^ (exp_D + 1) * L ^ 14 := by
    have h1 : 2 * D ≤ 2 * (2 ^ exp_D * L ^ 14) := Nat.mul_le_mul_left 2 hD_le
    have h2 : 2 * (2 ^ exp_D * L ^ 14) = 2 ^ (exp_D + 1) * L ^ 14 := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ exp_D), ← Nat.pow_succ 2 exp_D]
    omega
  have hexpD1_le : exp_D + 1 ≤ exp_tot := by
    rw [← hexp_tot]
    dsimp only [exp_D]
    omega
  have h2D_lt_dom : 2 * D < 2 ^ (L - 1) := by
    have h1 : 2 ^ (exp_D + 1) * L ^ 14 ≤ 2 ^ exp_tot * L ^ 238 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hexpD1_le) hpowL_mono
    exact Nat.lt_of_le_of_lt (Nat.le_trans h2D_le h1) hdom_L
  have hge2D : 2 * D ≤ blockX b0 := Nat.le_trans (Nat.le_of_lt h2D_lt_dom) hpow2_lo
  have hstep_bounds := cycle_contractive_and_step_bounds_of_log23 hlog b0 bs hpos hcyc hmin hge2D
  have h2D2_le : 2 * D + 2 ≤ 2 ^ (exp_D + 2) * L ^ 14 := by
    have h1 : 2 * D + 2 ≤ 2 ^ (exp_D + 1) * L ^ 14 + 2 := by omega
    have h2 : 2 ≤ 2 ^ (exp_D + 1) * L ^ 14 := by
      have hpos1 : 1 ≤ 2 ^ exp_D * L ^ 14 := Nat.mul_pos (Nat.pow_pos (by decide)) hpowL14_pos
      have hpow_eq : 2 ^ (exp_D + 1) * L ^ 14 = 2 * (2 ^ exp_D * L ^ 14) := by
        rw [Nat.pow_succ 2 exp_D]; ac_rfl
      omega
    have h3 : 2 ^ (exp_D + 1) * L ^ 14 + 2 ^ (exp_D + 1) * L ^ 14 = 2 ^ (exp_D + 2) * L ^ 14 := by
      rw [Nat.pow_succ 2 (exp_D + 1), Nat.mul_comm (2 ^ (exp_D + 1)) 2, Nat.mul_assoc]
      omega
    omega
  have hsumR_le : sumR (b0 :: bs) ≤ 2 ^ (exp_D + 2 + k_S + k_R) * L ^ 16 := by
    have h1 := hstep_bounds.2.2.2.2.1
    have h2 : (2 * D + 2) * expSumR (b0 :: bs) * R_max ≤
        (2 ^ (exp_D + 2) * L ^ 14) * (2 ^ k_S * L) * (2 ^ k_R * L) :=
      Nat.mul_le_mul (Nat.mul_le_mul h2D2_le hSexp) hRmax
    have h3 : (2 ^ (exp_D + 2) * L ^ 14) * (2 ^ k_S * L) * (2 ^ k_R * L) =
        2 ^ (exp_D + 2 + k_S + k_R) * L ^ 16 := by
      calc (2 ^ (exp_D + 2) * L ^ 14) * (2 ^ k_S * L) * (2 ^ k_R * L)
          = (2 ^ (exp_D + 2) * 2 ^ k_S * 2 ^ k_R) * (L ^ 14 * L * L) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ = 2 ^ (exp_D + 2 + k_S + k_R) * L ^ 16 := by
            rw [← Nat.pow_add 2 (exp_D + 2) k_S, ← Nat.pow_add 2 (exp_D + 2 + k_S) k_R,
                ← Nat.pow_succ L 14, ← Nat.pow_succ L 15]
    exact Nat.le_trans h1 (h3 ▸ h2)
  have hsumRE_le : sumRE (b0 :: bs) ≤ 2 ^ exp_RE * L ^ 16 := by
    have h1 : sumRE (b0 :: bs) ≤ 2 * (2 ^ (exp_D + 2 + k_S + k_R) * L ^ 16) :=
      Nat.le_trans hsumRE_2 (Nat.mul_le_mul_left 2 hsumR_le)
    have h2 : 2 * (2 ^ (exp_D + 2 + k_S + k_R) * L ^ 16) = 2 ^ exp_RE * L ^ 16 := by
      have hord : (exp_D + 2 + k_S + k_R) + 1 = exp_RE := by dsimp only [exp_RE]; omega
      rw [← hord, Nat.pow_succ 2 (exp_D + 2 + k_S + k_R),
          Nat.mul_comm (2 ^ (exp_D + 2 + k_S + k_R)) 2, Nat.mul_assoc]
    exact Nat.le_trans h1 (Nat.le_of_eq h2)
  have hrmax_all := cycle_every_block_r_le_expSumR_add_len2 b0 bs hpos hcyc
  have hhot_eq : hotBlockCount D (b0 :: bs) = expansiveBlockCount (b0 :: bs) :=
    hotBlockCount_D_eq_expansiveBlockCount hlog (b0 :: bs)
      (fun b hb => ⟨(hpos b hb).1, (hpos b hb).2.1, hrmax_all b hb⟩)
  have hbaker := multi_hot_block_baker_bound D b0 bs hlog hpos hcyc hmin
  rw [hhot_eq] at hbaker
  have hpow_sumRE : (sumRE (b0 :: bs)) ^ 14 ≤ 2 ^ (14 * exp_RE) * L ^ 224 := by
    have hp := Nat.pow_le_pow_left hsumRE_le 14
    rw [Nat.mul_pow (2 ^ exp_RE) (L ^ 16) 14, ← Nat.pow_mul 2 exp_RE 14, ← Nat.pow_mul L 16 14,
        Nat.mul_comm exp_RE 14, show (16 * 14 : Nat) = 224 from rfl] at hp
    exact hp
  have hfac_le : 1 + 458 * (sumRE (b0 :: bs)) ^ 14 ≤ 2 ^ exp_fac * L ^ 224 := by
    have hpow2_L224_pos : 1 ≤ 2 ^ (14 * exp_RE) * L ^ 224 :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hL_pos)
    have h1 : 1 + 458 * (sumRE (b0 :: bs)) ^ 14 ≤ 459 * (2 ^ (14 * exp_RE) * L ^ 224) := by
      have := Nat.mul_le_mul_left 458 hpow_sumRE
      omega
    have h2 : 459 * (2 ^ (14 * exp_RE) * L ^ 224) ≤ 2 ^ 9 * (2 ^ (14 * exp_RE) * L ^ 224) :=
      Nat.mul_le_mul_right _ (by decide : 459 ≤ 2 ^ 9)
    have h3 : 2 ^ 9 * (2 ^ (14 * exp_RE) * L ^ 224) = 2 ^ exp_fac * L ^ 224 := by
      dsimp only [exp_fac]
      rw [← Nat.mul_assoc, ← Nat.pow_add 2 9 (14 * exp_RE)]
    omega
  have hD1_le : D + 1 ≤ 2 ^ (exp_D + 1) * L ^ 14 := by
    have : 1 ≤ 2 ^ exp_D * L ^ 14 := Nat.mul_pos (Nat.pow_pos (by decide)) hpowL14_pos
    have : 2 ^ (exp_D + 1) * L ^ 14 = 2 * (2 ^ exp_D * L ^ 14) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ exp_D), ← Nat.pow_succ 2 exp_D]
    omega
  have hP_le2 : expansiveBlockCount (b0 :: bs) ≤ 2 ^ k_P := Nat.le_trans hP_cap hP_pow2
  have hterm2 : (D + 1) * expansiveBlockCount (b0 :: bs) * (1 + 458 * (sumRE (b0 :: bs)) ^ 14) ≤
      2 ^ (exp_D + 1 + k_P + exp_fac) * L ^ 238 := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul hD1_le hP_le2) hfac_le
    rw [pow2_add_mul_powL_r3 (exp_D + 1) k_P exp_fac 14 224 L,
        show (14 + 224 : Nat) = 238 from rfl] at hm
    exact hm
  have hexp_eq : exp_D + 1 + k_P + exp_fac + 1 = exp_tot := by
    dsimp only [exp_D, exp_RE, exp_fac] at *
    omega
  have hterm1 : D ≤ 2 ^ (exp_D + 1 + k_P + exp_fac) * L ^ 238 := by
    have hle_e : exp_D ≤ exp_D + 1 + k_P + exp_fac := by omega
    have hm := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hle_e) hpowL_mono
    exact Nat.le_trans hD_le hm
  have htotal : D + (D + 1) * expansiveBlockCount (b0 :: bs) * (1 + 458 * (sumRE (b0 :: bs)) ^ 14) ≤
      2 ^ exp_tot * L ^ 238 := by
    have hadd := pow2_add_self_mul_r3 (exp_D + 1 + k_P + exp_fac) 238 L
    rw [hexp_eq] at hadd
    exact Nat.le_trans (Nat.add_le_add hterm1 hterm2) (Nat.le_of_eq hadd)
  have hle_dom : blockX b0 < 2 ^ (L - 1) :=
    Nat.lt_of_le_of_lt (Nat.le_trans hbaker htotal) hdom_L
  exact Nat.not_le_of_gt hle_dom hpow2_lo

/-! ## Section 2: Fixed `P = 3, 4, 5` Arbitrary-`m` Non-Existence Theorems -/

private theorem three_peak_expSumR_and_r_le (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hP3 : expansiveBlockCount (b0 :: bs) = 3) :
    25 * expSumR (b0 :: bs) ≤ 129 * len2 (blockX b0) ∧
    25 * (expSumR (b0 :: bs) + len2 (blockX b0)) ≤ 154 * len2 (blockX b0) ∧
    (∀ b ∈ b0 :: bs, 25 * b.r ≤ 154 * len2 (blockX b0)) := by
  have h85 := cycle_expSumR_sharp_pow85_bound b0 bs hpos hcyc
  rw [hP3] at h85
  have hSexp : 25 * expSumR (b0 :: bs) ≤ 129 * len2 (blockX b0) := by
    have h5c : 5 ^ 3 = 125 := by decide
    have h8c : 8 ^ 3 = 512 := by decide
    rw [h5c, h8c] at h85
    omega
  have hrmax := cycle_every_block_r_le_expSumR_add_len2 b0 bs hpos hcyc
  refine ⟨hSexp, by omega, fun b hb => ?_⟩
  have hbr := hrmax b hb
  omega

set_option exponentiation.threshold 5000 in
/-- **High-Region Bound (`P_exp = 3`, `Log23IrrationalityMeasure 14 458`)**:
    Any rotated closed `ValidChain` with `expansiveBlockCount = 3` satisfies `len2 (blockX b0) ≤ 478`. -/
theorem three_peak_len2_le_478_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP3 : expansiveBlockCount (b0 :: bs) = 3) :
    len2 (blockX b0) ≤ 478 := by
  let L := len2 (blockX b0)
  have hbounds := three_peak_expSumR_and_r_le b0 bs hpos hcyc hP3
  rcases Nat.lt_or_ge L 479 with hok | h479
  · exact Nat.le_of_lt_succ hok
  · exfalso
    rcases Nat.lt_or_ge L 482 with h481 | h482
    · exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
        (M := 1000000) (a := 1123) (P := 3) (s_num := 129) (s_den := 25)
        (r_num := 154) (r_den := 25) (K_RE := 29434) (L_min := 479) (L_max := 481)
        farey_milestone_2966 (by decide) (by decide) (by decide) (by decide) (by decide)
        h479 (by omega) (by decide) (by omega) hbounds.1 hbounds.2.1
        (by decide) (by decide) (by decide) (by decide)
    · rcases Nat.lt_or_ge L 590 with h589 | h590
      · exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
          (M := 1000000) (a := 1181) (P := 3) (s_num := 129) (s_den := 25)
          (r_num := 154) (r_den := 25) (K_RE := 30952) (L_min := 480) (L_max := 589)
          farey_milestone_3631 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by omega) (by omega) (by decide) (by omega) hbounds.1 hbounds.2.1
          (by decide) (by decide) (by decide) (by decide)
      · rcases Nat.lt_or_ge L 4096 with h4095 | h4096
        · exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
            (M := 1000000) (a := 59363) (P := 3) (s_num := 129) (s_den := 25)
            (r_num := 154) (r_den := 25) (K_RE := 1553946) (L_min := 572) (L_max := 7705)
            farey_milestone_47468 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by decide) (by omega) hbounds.1 hbounds.2.1
            (by decide) (by decide) (by decide) (by decide)
        · exact h3_adaptive_rhin_contradiction hlog b0 bs hpos hcyc hmin
            (P_cap := 3) (k_S := 3) (k_R := 3) (k_P := 2) (exp_tot := 1114)
            (L_base := 4096) (L_pow2 := 12)
            (by omega) (by omega) (by omega) (by decide) (by decide) h4096
            (by decide) (by decide) (by decide)

private theorem p3_bottom_band_step_shrink
    {b : Block} {x_min x_next : Nat}
    (hr1 : 1 ≤ b.r) (hbr : b.r ≤ 2944)
    (hxm : 1252079937961456250 ≤ x_min) (hxb : x_min ≤ blockX b)
    (hcon : 3 ^ b.r < 2 ^ (b.r + b.e))
    (htr : 2 ^ (b.r + b.e) * x_next = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r)) :
    (3306113 + 1) ^ b.r * x_next < 3306113 ^ b.r * blockX b := by
  have hx1 : 1 ≤ x_min := by omega
  apply contractive_per_odd_step_shrink_r3 hx1 hxb _ htr
  rcases Nat.lt_or_ge b.r 94 with h93 | h94
  · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_94 b hr1 h93 hcon
    exact contractive_per_odd_step_from_delta_r3 (X0 := 1252079937961456250) (r_hi := 93) (c_eff := 87)
      hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
  · rcases Nat.lt_or_ge b.r 971 with h970 | h971
    · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_971 b hr1 h970 hcon
      exact contractive_per_odd_step_from_delta_r3 (X0 := 1252079937961456250) (r_hi := 970) (c_eff := 978)
        hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
    · rcases Nat.lt_or_ge b.r 1636 with h1635 | h1636
      · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_1636 b hr1 h1635 hcon
        exact contractive_per_odd_step_from_delta_r3 (X0 := 1252079937961456250) (r_hi := 1635) (c_eff := 1022)
          hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
      · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_2966 b hr1 (by omega) hcon
        exact contractive_per_odd_step_from_delta_r3 (X0 := 1252079937961456250) (r_hi := 2944) (c_eff := 1122)
          hr1 hxm (by decide) hbr (by decide) hmarg (by decide) (by decide)

private theorem no_three_peak_cycle_mid_unconditional
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP3 : expansiveBlockCount (b0 :: bs) = 3)
    (hxm : 1252079937961456250 ≤ blockX b0)
    (hL : len2 (blockX b0) ≤ 478) : False := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hbounds := three_peak_expSumR_and_r_le b0 bs hpos hcyc hP3
  have hSexp_le : expSumR (b0 :: bs) ≤ 2466 := by
    have := hbounds.1
    omega
  have hbr2944 : ∀ b ∈ b0 :: bs, b.r ≤ 2944 := fun b hb => by
    have := hbounds.2.2 b hb
    omega
  have hcon := cycle_per_odd_step_contractive_17_7_r3 (N := 3306113) (by decide) b0 bs hpos hcyc
    (fun b hb hcon_b x_next htr =>
      p3_bottom_band_step_shrink (hpos b hb).1 (hbr2944 b hb) hxm (hmin b hb) hcon_b htr)
  have hsumR_split := sumR_eq_expSumR_add_conSumR_r3 (b0 :: bs) (fun b hb => (hpos b hb).1)
  have hC_le : 17 * conSumR_r3 (b0 :: bs) < 7 * 3306113 * 2466 := by
    have hm := Nat.mul_le_mul_left (7 * 3306113) hSexp_le
    omega
  have hio := validChain_iterT_and_oddCount bs b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hS1 : 1 ≤ oddCount (sumRE (b0 :: bs)) (blockX b0) := by
    rw [hio.2]; simp only [sumR]; omega
  have hall_min : ∀ j < sumRE (b0 :: bs), blockX b0 ≤ iterT j (blockX b0) :=
    fun j _ => cycle_blockX_min_all_iterT b0 bs hpos hcyc hmin j
  have hcone := nontrivial_cycle_hercher_positive_cone farey_milestone_987M_adv15 (by decide)
    hio.1 hS1 (by omega) hall_min (by omega)
  have hS_ge : 6586818670 ≤ sumR (b0 :: bs) := by rw [← hio.2]; exact hcone.2.2.2.1
  omega

/-- **Master `P_exp = 3` (`ValidChain` form without `hmin`, via internal cyclic rotation)**:
    Under `Log23IrrationalityMeasure 14 458`, there is no closed `ValidChain` of arbitrary block
    count `m ≥ 3` with `expansiveBlockCount = 3` and `∀ b ∈ b0 :: bs, 1252079937961456250 ≤ blockX b`. -/
theorem no_cycle_expansiveBlockCount_eq_3_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hP3 : expansiveBlockCount (b0 :: bs) = 3)
    (hxm_all : ∀ b ∈ b0 :: bs, 1252079937961456250 ≤ blockX b) : False := by
  rcases validChain_rotate_to_min_blockX_r3 b0 bs hpos hcyc with
    ⟨b_min, rest, hvc', hmem_to, _, hpos', hmin', hP_eq, _, _, _⟩
  have hP3' : expansiveBlockCount (b_min :: rest) = 3 := by omega
  have hxm' : 1252079937961456250 ≤ blockX b_min :=
    hxm_all b_min (hmem_to b_min (List.mem_cons_self _ _))
  have h478 := three_peak_len2_le_478_of_log23 hlog b_min rest hpos' hvc' hmin' hP3'
  exact no_three_peak_cycle_mid_unconditional b_min rest hpos' hvc' hmin' hP3' hxm' h478

/-- **Master `P_exp = 3` (`ValidChain` form with `hmin`)**:
    Under `Log23IrrationalityMeasure 14 458`, no rotated closed `ValidChain` with `expansiveBlockCount = 3`
    and `1252079937961456250 ≤ blockX b0` exists. -/
theorem no_cycle_expansiveBlockCount_eq_3_min_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP3 : expansiveBlockCount (b0 :: bs) = 3)
    (hxm : 1252079937961456250 ≤ blockX b0) : False :=
  no_cycle_expansiveBlockCount_eq_3_of_log23 hlog b0 bs hpos hcyc hP3
    (fun b hb => Nat.le_trans hxm (hmin b hb))

private theorem four_peak_expSumR_and_r_le (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hP4 : expansiveBlockCount (b0 :: bs) = 4) :
    125 * expSumR (b0 :: bs) ≤ 1157 * len2 (blockX b0) ∧
    125 * (expSumR (b0 :: bs) + len2 (blockX b0)) ≤ 1282 * len2 (blockX b0) ∧
    (∀ b ∈ b0 :: bs, 125 * b.r ≤ 1282 * len2 (blockX b0)) := by
  have h85 := cycle_expSumR_sharp_pow85_bound b0 bs hpos hcyc
  rw [hP4] at h85
  have hSexp : 125 * expSumR (b0 :: bs) ≤ 1157 * len2 (blockX b0) := by
    have h5q : 5 ^ 4 = 625 := by decide
    have h8q : 8 ^ 4 = 4096 := by decide
    rw [h5q, h8q] at h85
    omega
  have hrmax := cycle_every_block_r_le_expSumR_add_len2 b0 bs hpos hcyc
  refine ⟨hSexp, by omega, fun b hb => ?_⟩
  have hbr := hrmax b hb
  omega

set_option exponentiation.threshold 5000 in
/-- **High-Region Bound (`P_exp = 4`, `Log23IrrationalityMeasure 14 458`)**:
    Any rotated closed `ValidChain` with `expansiveBlockCount = 4` satisfies `len2 (blockX b0) ≤ 508`. -/
theorem four_peak_len2_le_508_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP4 : expansiveBlockCount (b0 :: bs) = 4) :
    len2 (blockX b0) ≤ 508 := by
  let L := len2 (blockX b0)
  have hbounds := four_peak_expSumR_and_r_le b0 bs hpos hcyc hP4
  rcases Nat.lt_or_ge L 509 with hok | h509
  · exact Nat.le_of_lt_succ hok
  · exfalso
    rcases Nat.lt_or_ge L 549 with h548 | h549
    · exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
        (M := 1000000) (a := 1396) (P := 4) (s_num := 1157) (s_den := 125)
        (r_num := 1282) (r_den := 125) (K_RE := 109218) (L_min := 509) (L_max := 548)
        farey_milestone_5626 (by decide) (by decide) (by decide) (by decide) (by decide)
        h509 (by omega) (by decide) (by omega) hbounds.1 hbounds.2.1
        (by decide) (by decide) (by decide) (by decide)
    · rcases Nat.lt_or_ge L 679 with h678 | h679
      · exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
          (M := 1000000) (a := 1590) (P := 4) (s_num := 1157) (s_den := 125)
          (r_num := 1282) (r_den := 125) (K_RE := 124384) (L_min := 548) (L_max := 678)
          farey_milestone_6956 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by omega) (by omega) (by decide) (by omega) hbounds.1 hbounds.2.1
          (by decide) (by decide) (by decide) (by decide)
      · rcases Nat.lt_or_ge L 4500 with h4499 | h4500
        · exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
            (M := 1000000) (a := 59363) (P := 4) (s_num := 1157) (s_den := 125)
            (r_num := 1282) (r_den := 125) (K_RE := 4640920) (L_min := 596) (L_max := 4628)
            farey_milestone_47468 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by decide) (by omega) hbounds.1 hbounds.2.1
            (by decide) (by decide) (by decide) (by decide)
        · exact h3_adaptive_rhin_contradiction hlog b0 bs hpos hcyc hmin
            (P_cap := 4) (k_S := 4) (k_R := 4) (k_P := 2) (exp_tot := 1352)
            (L_base := 4500) (L_pow2 := 13)
            (by omega) (by omega) (by omega) (by decide) (by decide) h4500
            (by decide) (by decide) (by decide)

private theorem p4_bottom_band_step_shrink
    {b : Block} {x_min x_next : Nat}
    (hr1 : 1 ≤ b.r) (hbr : b.r ≤ 5210)
    (hxm : 216903977904651231344 ≤ x_min) (hxb : x_min ≤ blockX b)
    (hcon : 3 ^ b.r < 2 ^ (b.r + b.e))
    (htr : 2 ^ (b.r + b.e) * x_next = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r)) :
    (7273161 + 1) ^ b.r * x_next < 7273161 ^ b.r * blockX b := by
  have hx1 : 1 ≤ x_min := by omega
  apply contractive_per_odd_step_shrink_r3 hx1 hxb _ htr
  rcases Nat.lt_or_ge b.r 94 with h93 | h94
  · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_94 b hr1 h93 hcon
    exact contractive_per_odd_step_from_delta_r3 (X0 := 216903977904651231344) (r_hi := 93) (c_eff := 87)
      hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
  · rcases Nat.lt_or_ge b.r 971 with h970 | h971
    · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_971 b hr1 h970 hcon
      exact contractive_per_odd_step_from_delta_r3 (X0 := 216903977904651231344) (r_hi := 970) (c_eff := 978)
        hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
    · rcases Nat.lt_or_ge b.r 1636 with h1635 | h1636
      · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_1636 b hr1 h1635 hcon
        exact contractive_per_odd_step_from_delta_r3 (X0 := 216903977904651231344) (r_hi := 1635) (c_eff := 1022)
          hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
      · rcases Nat.lt_or_ge b.r 2966 with h2965 | h2966
        · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_2966 b hr1 h2965 hcon
          exact contractive_per_odd_step_from_delta_r3 (X0 := 216903977904651231344) (r_hi := 2965) (c_eff := 1122)
            hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
        · rcases Nat.lt_or_ge b.r 3631 with h3630 | h3631
          · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_3631 b hr1 h3630 hcon
            exact contractive_per_odd_step_from_delta_r3 (X0 := 216903977904651231344) (r_hi := 3630) (c_eff := 1180)
              hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
          · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_5626 b hr1 (by omega) hcon
            exact contractive_per_odd_step_from_delta_r3 (X0 := 216903977904651231344) (r_hi := 5210) (c_eff := 1395)
              hr1 hxm (by decide) hbr (by decide) hmarg (by decide) (by decide)

private theorem no_four_peak_cycle_mid_unconditional
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP4 : expansiveBlockCount (b0 :: bs) = 4)
    (hxm : 216903977904651231344 ≤ blockX b0)
    (hL : len2 (blockX b0) ≤ 508) : False := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hbounds := four_peak_expSumR_and_r_le b0 bs hpos hcyc hP4
  have hSexp_le : expSumR (b0 :: bs) ≤ 4702 := by
    have := hbounds.1
    omega
  have hbr5210 : ∀ b ∈ b0 :: bs, b.r ≤ 5210 := fun b hb => by
    have := hbounds.2.2 b hb
    omega
  have hcon := cycle_per_odd_step_contractive_17_7_r3 (N := 7273161) (by decide) b0 bs hpos hcyc
    (fun b hb hcon_b x_next htr =>
      p4_bottom_band_step_shrink (hpos b hb).1 (hbr5210 b hb) hxm (hmin b hb) hcon_b htr)
  have hsumR_split := sumR_eq_expSumR_add_conSumR_r3 (b0 :: bs) (fun b hb => (hpos b hb).1)
  have hC_le : 17 * conSumR_r3 (b0 :: bs) < 7 * 7273161 * 4702 := by
    have hm := Nat.mul_le_mul_left (7 * 7273161) hSexp_le
    omega
  have hio := validChain_iterT_and_oddCount bs b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hS1 : 1 ≤ oddCount (sumRE (b0 :: bs)) (blockX b0) := by
    rw [hio.2]; simp only [sumR]; omega
  have hall_min : ∀ j < sumRE (b0 :: bs), blockX b0 ≤ iterT j (blockX b0) :=
    fun j _ => cycle_blockX_min_all_iterT b0 bs hpos hcyc hmin j
  have hcone := nontrivial_cycle_hercher_positive_cone farey_milestone_idx22_adv9 (by decide)
    hio.1 hS1 (by omega) hall_min (by omega)
  have hS_ge : 72057431991 ≤ sumR (b0 :: bs) := by rw [← hio.2]; exact hcone.2.2.2.1
  omega

/-- **Master `P_exp = 4` (`ValidChain` form without `hmin`, via internal cyclic rotation)**:
    Under `Log23IrrationalityMeasure 14 458`, there is no closed `ValidChain` of arbitrary block
    count `m ≥ 4` with `expansiveBlockCount = 4` and
    `∀ b ∈ b0 :: bs, 216903977904651231344 ≤ blockX b` (`< 2^{68}`). -/
theorem no_cycle_expansiveBlockCount_eq_4_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hP4 : expansiveBlockCount (b0 :: bs) = 4)
    (hxm_all : ∀ b ∈ b0 :: bs, 216903977904651231344 ≤ blockX b) : False := by
  rcases validChain_rotate_to_min_blockX_r3 b0 bs hpos hcyc with
    ⟨b_min, rest, hvc', hmem_to, _, hpos', hmin', hP_eq, _, _, _⟩
  have hP4' : expansiveBlockCount (b_min :: rest) = 4 := by omega
  have hxm' : 216903977904651231344 ≤ blockX b_min :=
    hxm_all b_min (hmem_to b_min (List.mem_cons_self _ _))
  have h508 := four_peak_len2_le_508_of_log23 hlog b_min rest hpos' hvc' hmin' hP4'
  exact no_four_peak_cycle_mid_unconditional b_min rest hpos' hvc' hmin' hP4' hxm' h508

/-- **Master `P_exp = 4` (`ValidChain` form with `hmin`)**. -/
theorem no_cycle_expansiveBlockCount_eq_4_min_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP4 : expansiveBlockCount (b0 :: bs) = 4)
    (hxm : 216903977904651231344 ≤ blockX b0) : False :=
  no_cycle_expansiveBlockCount_eq_4_of_log23 hlog b0 bs hpos hcyc hP4
    (fun b hb => Nat.le_trans hxm (hmin b hb))

private theorem five_peak_expSumR_and_r_le (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hP5 : expansiveBlockCount (b0 :: bs) = 5) :
    625 * expSumR (b0 :: bs) ≤ 9881 * len2 (blockX b0) ∧
    625 * (expSumR (b0 :: bs) + len2 (blockX b0)) ≤ 10506 * len2 (blockX b0) ∧
    (∀ b ∈ b0 :: bs, 625 * b.r ≤ 10506 * len2 (blockX b0)) := by
  have h85 := cycle_expSumR_sharp_pow85_bound b0 bs hpos hcyc
  rw [hP5] at h85
  have hSexp : 625 * expSumR (b0 :: bs) ≤ 9881 * len2 (blockX b0) := by
    have h5p : 5 ^ 5 = 3125 := by decide
    have h8p : 8 ^ 5 = 32768 := by decide
    rw [h5p, h8p] at h85
    omega
  have hrmax := cycle_every_block_r_le_expSumR_add_len2 b0 bs hpos hcyc
  refine ⟨hSexp, by omega, fun b hb => ?_⟩
  have hbr := hrmax b hb
  omega

set_option exponentiation.threshold 5000 in
/-- **High-Region Bound (`P_exp = 5`, `Log23IrrationalityMeasure 14 458`)**:
    Any rotated closed `ValidChain` with `expansiveBlockCount = 5` satisfies `len2 (blockX b0) ≤ 541`. -/
theorem five_peak_len2_le_541_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP5 : expansiveBlockCount (b0 :: bs) = 5) :
    len2 (blockX b0) ≤ 541 := by
  let L := len2 (blockX b0)
  have hbounds := five_peak_expSumR_and_r_le b0 bs hpos hcyc hP5
  rcases Nat.lt_or_ge L 542 with hok | h542
  · exact Nat.le_of_lt_succ hok
  · exfalso
    rcases Nat.lt_or_ge L 572 with h571 | h572
    · exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
        (M := 1000000) (a := 2200) (P := 5) (s_num := 9881) (s_den := 625)
        (r_num := 10506) (r_den := 625) (K_RE := 481651) (L_min := 542) (L_max := 571)
        farey_milestone_9616 (by decide) (by decide) (by decide) (by decide) (by decide)
        h542 (by omega) (by decide) (by omega) hbounds.1 hbounds.2.1
        (by decide) (by decide) (by decide) (by decide)
    · rcases Nat.lt_or_ge L 652 with h651 | h652
      · exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
          (M := 1000000) (a := 2723) (P := 5) (s_num := 9881) (s_den := 625)
          (r_num := 10506) (r_den := 625) (K_RE := 596112) (L_min := 571) (L_max := 651)
          farey_milestone_10946 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by omega) (by omega) (by decide) (by omega) hbounds.1 hbounds.2.1
          (by decide) (by decide) (by decide) (by decide)
      · rcases Nat.lt_or_ge L 2824 with h2823 | h2824
        · exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
            (M := 1000000) (a := 59363) (P := 5) (s_num := 9881) (s_den := 625)
            (r_num := 10506) (r_den := 625) (K_RE := 12992085) (L_min := 619) (L_max := 2823)
            farey_milestone_47468 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by decide) (by omega) hbounds.1 hbounds.2.1
            (by decide) (by decide) (by decide) (by decide)
        · rcases Nat.lt_or_ge L 8192 with h8191 | h8192
          · exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
              (M := 100000000) (a := 15502074) (P := 5) (s_num := 9881) (s_den := 625)
              (r_num := 10506) (r_den := 625) (K_RE := 3392713623) (L_min := 747) (L_max := 10000)
              farey_milestone_10781274 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by omega) (by omega) (by decide) (by omega) hbounds.1 hbounds.2.1
              (by decide) (by decide) (by decide) (by decide)
          · exact h3_adaptive_rhin_contradiction hlog b0 bs hpos hcyc hmin
              (P_cap := 5) (k_S := 4) (k_R := 5) (k_P := 3) (exp_tot := 1577)
              (L_base := 8192) (L_pow2 := 13)
              (by omega) (by omega) (by omega) (by decide) (by decide) h8192
              (by decide) (by decide) (by decide)

private theorem p5_bottom_band_step_shrink
    {b : Block} {x_min x_next : Nat}
    (hr1 : 1 ≤ b.r) (hbr : b.r ≤ 9093)
    (hxm : 216903977904651231344 ≤ x_min) (hxb : x_min ≤ blockX b)
    (hcon : 3 ^ b.r < 2 ^ (b.r + b.e))
    (htr : 2 ^ (b.r + b.e) * x_next = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r)) :
    (20004601 + 1) ^ b.r * x_next < 20004601 ^ b.r * blockX b := by
  have hx1 : 1 ≤ x_min := by omega
  apply contractive_per_odd_step_shrink_r3 hx1 hxb _ htr
  rcases Nat.lt_or_ge b.r 94 with h93 | h94
  · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_94 b hr1 h93 hcon
    exact contractive_per_odd_step_from_delta_r3 (X0 := 216903977904651231344) (r_hi := 93) (c_eff := 87)
      hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
  · rcases Nat.lt_or_ge b.r 971 with h970 | h971
    · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_971 b hr1 h970 hcon
      exact contractive_per_odd_step_from_delta_r3 (X0 := 216903977904651231344) (r_hi := 970) (c_eff := 978)
        hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
    · rcases Nat.lt_or_ge b.r 1636 with h1635 | h1636
      · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_1636 b hr1 h1635 hcon
        exact contractive_per_odd_step_from_delta_r3 (X0 := 216903977904651231344) (r_hi := 1635) (c_eff := 1022)
          hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
      · rcases Nat.lt_or_ge b.r 2966 with h2965 | h2966
        · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_2966 b hr1 h2965 hcon
          exact contractive_per_odd_step_from_delta_r3 (X0 := 216903977904651231344) (r_hi := 2965) (c_eff := 1122)
            hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
        · rcases Nat.lt_or_ge b.r 3631 with h3630 | h3631
          · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_3631 b hr1 h3630 hcon
            exact contractive_per_odd_step_from_delta_r3 (X0 := 216903977904651231344) (r_hi := 3630) (c_eff := 1180)
              hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
          · rcases Nat.lt_or_ge b.r 5626 with h5625 | h5626
            · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_5626 b hr1 h5625 hcon
              exact contractive_per_odd_step_from_delta_r3 (X0 := 216903977904651231344) (r_hi := 5625) (c_eff := 1395)
                hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
            · rcases Nat.lt_or_ge b.r 6956 with h6955 | h6956
              · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_6956 b hr1 h6955 hcon
                exact contractive_per_odd_step_from_delta_r3 (X0 := 216903977904651231344) (r_hi := 6955) (c_eff := 1589)
                  hr1 hxm (by decide) (by omega) (by decide) hmarg (by decide) (by decide)
              · have hmarg := farey_milestone_cold_margin_r3 farey_milestone_9616 b hr1 (by omega) hcon
                exact contractive_per_odd_step_from_delta_r3 (X0 := 216903977904651231344) (r_hi := 9093) (c_eff := 2199)
                  hr1 hxm (by decide) hbr (by decide) hmarg (by decide) (by decide)

private theorem no_five_peak_cycle_mid_unconditional
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP5 : expansiveBlockCount (b0 :: bs) = 5)
    (hxm : 216903977904651231344 ≤ blockX b0)
    (hL : len2 (blockX b0) ≤ 541) : False := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hbounds := five_peak_expSumR_and_r_le b0 bs hpos hcyc hP5
  have hSexp_le : expSumR (b0 :: bs) ≤ 8552 := by
    have := hbounds.1
    omega
  have hbr9093 : ∀ b ∈ b0 :: bs, b.r ≤ 9093 := fun b hb => by
    have := hbounds.2.2 b hb
    omega
  have hcon := cycle_per_odd_step_contractive_17_7_r3 (N := 20004601) (by decide) b0 bs hpos hcyc
    (fun b hb hcon_b x_next htr =>
      p5_bottom_band_step_shrink (hpos b hb).1 (hbr9093 b hb) hxm (hmin b hb) hcon_b htr)
  have hsumR_split := sumR_eq_expSumR_add_conSumR_r3 (b0 :: bs) (fun b hb => (hpos b hb).1)
  have hC_le : 17 * conSumR_r3 (b0 :: bs) < 7 * 20004601 * 8552 := by
    have hm := Nat.mul_le_mul_left (7 * 20004601) hSexp_le
    omega
  have hio := validChain_iterT_and_oddCount bs b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hS1 : 1 ≤ oddCount (sumRE (b0 :: bs)) (blockX b0) := by
    rw [hio.2]; simp only [sumR]; omega
  have hall_min : ∀ j < sumRE (b0 :: bs), blockX b0 ≤ iterT j (blockX b0) :=
    fun j _ => cycle_blockX_min_all_iterT b0 bs hpos hcyc hmin j
  have hcone := nontrivial_cycle_hercher_positive_cone farey_milestone_idx22_adv9 (by decide)
    hio.1 hS1 (by omega) hall_min (by omega)
  have hS_ge : 72057431991 ≤ sumR (b0 :: bs) := by rw [← hio.2]; exact hcone.2.2.2.1
  omega

/-- **Master `P_exp = 5` (`ValidChain` form without `hmin`, via internal cyclic rotation)**:
    Under `Log23IrrationalityMeasure 14 458`, there is no closed `ValidChain` of arbitrary block
    count `m ≥ 5` with `expansiveBlockCount = 5` and
    `∀ b ∈ b0 :: bs, 216903977904651231344 ≤ blockX b` (`< 2^{68}`). -/
theorem no_cycle_expansiveBlockCount_eq_5_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hP5 : expansiveBlockCount (b0 :: bs) = 5)
    (hxm_all : ∀ b ∈ b0 :: bs, 216903977904651231344 ≤ blockX b) : False := by
  rcases validChain_rotate_to_min_blockX_r3 b0 bs hpos hcyc with
    ⟨b_min, rest, hvc', hmem_to, _, hpos', hmin', hP_eq, _, _, _⟩
  have hP5' : expansiveBlockCount (b_min :: rest) = 5 := by omega
  have hxm' : 216903977904651231344 ≤ blockX b_min :=
    hxm_all b_min (hmem_to b_min (List.mem_cons_self _ _))
  have h541 := five_peak_len2_le_541_of_log23 hlog b_min rest hpos' hvc' hmin' hP5'
  exact no_five_peak_cycle_mid_unconditional b_min rest hpos' hvc' hmin' hP5' hxm' h541

/-- **Master `P_exp = 5` (`ValidChain` form with `hmin`)**. -/
theorem no_cycle_expansiveBlockCount_eq_5_min_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hP5 : expansiveBlockCount (b0 :: bs) = 5)
    (hxm : 216903977904651231344 ≤ blockX b0) : False :=
  no_cycle_expansiveBlockCount_eq_5_of_log23 hlog b0 bs hpos hcyc hP5
    (fun b hb => Nat.le_trans hxm (hmin b hb))

/-! ## Section 3: Uniform Logarithmic Family `P_exp ≤ (p/q) · log₂ L₂` (`2^(q * P_exp) ≤ L₂^p`) -/

private theorem pow8_25_le_pow5_25_mul_pow2_17_r3 : 8 ^ 25 ≤ 5 ^ 25 * 2 ^ 17 := by
  have hstep : 2048 * 32 ≤ 3125 * 21 := by decide
  have hpow5 := Nat.pow_le_pow_left hstep 5
  rw [Nat.mul_pow 2048 32 5, Nat.mul_pow 3125 21 5] at hpow5
  have hratio : 8 * 21 ^ 5 ≤ 32 ^ 5 := by decide
  have h8 : 8 * 2048 ^ 5 * 21 ^ 5 ≤ 3125 ^ 5 * 21 ^ 5 := by
    have ha : 8 * 2048 ^ 5 * 21 ^ 5 = 2048 ^ 5 * (8 * 21 ^ 5) := by ac_rfl
    rw [ha]
    exact Nat.le_trans (Nat.mul_le_mul_left (2048 ^ 5) hratio) hpow5
  have h258_le : 2 ^ 58 ≤ 5 ^ 25 := by
    have h2eq : 2 ^ 58 = 8 * 2048 ^ 5 := by
      have h2048 : (2048 : Nat) = 2 ^ 11 := by decide
      have h8eq : (8 : Nat) = 2 ^ 3 := by decide
      rw [h2048, h8eq, ← Nat.pow_mul 2 11 5, ← Nat.pow_add 2 3 (11 * 5)]
    have h5eq : 5 ^ 25 = 3125 ^ 5 := by
      have h3125 : (3125 : Nat) = 5 ^ 5 := by decide
      rw [h3125, ← Nat.pow_mul 5 5 5]
    rw [h2eq, h5eq]
    rw [Nat.mul_comm (8 * 2048 ^ 5), Nat.mul_comm (3125 ^ 5)] at h8
    exact Nat.le_of_mul_le_mul_left h8 (by decide)
  have h825 : 8 ^ 25 = 2 ^ 58 * 2 ^ 17 := by
    have h8eq : (8 : Nat) = 2 ^ 3 := by decide
    rw [h8eq, ← Nat.pow_mul 2 3 25, ← Nat.pow_add 2 58 17]
  rw [h825]
  exact Nat.mul_le_mul_right (2 ^ 17) h258_le

private theorem few_peaks_rmax_poly_bound {R P L p q : Nat}
    (h85 : 5 ^ P * (3 * R) ≤ 8 ^ P * (5 * L))
    (hP : 2 ^ (q * P) ≤ L ^ p) :
    (3 * R) ^ (25 * q) ≤ 5 ^ (25 * q) * L ^ (25 * q + 17 * p) := by
  have hp25q := Nat.pow_le_pow_left h85 (25 * q)
  rw [Nat.mul_pow (5 ^ P) (3 * R) (25 * q), Nat.mul_pow (8 ^ P) (5 * L) (25 * q),
      ← Nat.pow_mul 5 P (25 * q), ← Nat.pow_mul 8 P (25 * q), Nat.mul_pow 5 L (25 * q)] at hp25q
  have h8_le : 8 ^ (P * (25 * q)) ≤ 5 ^ (P * (25 * q)) * 2 ^ (17 * (q * P)) := by
    have h1 : 8 ^ (P * (25 * q)) = (8 ^ 25) ^ (q * P) := by
      rw [← Nat.pow_mul 8 25 (q * P)]
      congr 1; ac_rfl
    have h2 : (5 ^ 25 * 2 ^ 17) ^ (q * P) = 5 ^ (P * (25 * q)) * 2 ^ (17 * (q * P)) := by
      rw [Nat.mul_pow (5 ^ 25) (2 ^ 17) (q * P), ← Nat.pow_mul 5 25 (q * P),
          ← Nat.pow_mul 2 17 (q * P), Nat.mul_comm 25 (q * P), Nat.mul_assoc q P 25,
          Nat.mul_comm q (P * 25), Nat.mul_assoc P 25 q]
    rw [h1, ← h2]
    exact Nat.pow_le_pow_left pow8_25_le_pow5_25_mul_pow2_17_r3 (q * P)
  have h2_le : 2 ^ (17 * (q * P)) ≤ L ^ (17 * p) := by
    have hp17 := Nat.pow_le_pow_left hP 17
    rw [← Nat.pow_mul 2 (q * P) 17, Nat.mul_comm (q * P) 17, ← Nat.pow_mul L p 17, Nat.mul_comm p 17] at hp17
    exact hp17
  have h8_poly : 8 ^ (P * (25 * q)) ≤ 5 ^ (P * (25 * q)) * L ^ (17 * p) :=
    Nat.le_trans h8_le (Nat.mul_le_mul_left _ h2_le)
  have hcomb := Nat.le_trans hp25q (Nat.mul_le_mul_right (5 ^ (25 * q) * L ^ (25 * q)) h8_poly)
  have hR_re : 5 ^ (P * (25 * q)) * L ^ (17 * p) * (5 ^ (25 * q) * L ^ (25 * q)) =
      5 ^ (P * (25 * q)) * (5 ^ (25 * q) * L ^ (25 * q + 17 * p)) := by
    rw [Nat.pow_add L (25 * q) (17 * p)]
    ac_rfl
  rw [hR_re] at hcomb
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))

private theorem cycle_xmin_poly_bound_explicit_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    let K_D := C₁ * 2 ^ A + 1
    let K_k := 12 * K_D
    let C_master := 2 * K_D + 2 * K_D * (1 + C₁) * K_k ^ A
    1 ≤ C_master ∧
      ∀ (b0 : Block) (bs : List Block),
        (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
        ValidChain (b0 :: bs) b0.r b0.u →
        (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
        blockX b0 ≤ C_master * (expSumR (b0 :: bs) + len2 (blockX b0)) ^ (A ^ 2 + 3 * A + 1) := by
  let K_D := C₁ * 2 ^ A + 1
  let K_k := 12 * K_D
  let C_master := 2 * K_D + 2 * K_D * (1 + C₁) * K_k ^ A
  have hKD1 : 1 ≤ K_D := by dsimp only [K_D]; omega
  have hKk1 : 1 ≤ K_k := by dsimp only [K_k]; omega
  refine ⟨by omega, ?_⟩
  intro b0 bs hpos hcyc hmin
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := blockX_pos_of_pos_r3 hb0
  let R := expSumR (b0 :: bs) + len2 (blockX b0)
  let D := C₁ * (2 * R) ^ A + 1
  have hR1 : 1 ≤ R := by
    have hL1 := (pow2_len2_bounds hx0_pos).1
    dsimp only [R]; omega
  have hD_le : D ≤ K_D * R ^ A := by
    dsimp only [D, K_D]
    rw [Nat.mul_pow 2 R A, Nat.add_mul, Nat.one_mul]
    have h1 : 1 ≤ R ^ A := Nat.pow_pos hR1
    have ha : C₁ * (2 ^ A * R ^ A) = C₁ * 2 ^ A * R ^ A := by ac_rfl
    omega
  have hExp_ge : A ≤ A ^ 2 + 3 * A + 1 := by omega
  have hRA_le_E : R ^ A ≤ R ^ (A ^ 2 + 3 * A + 1) := Nat.pow_le_pow_right hR1 hExp_ge
  rcases Nat.lt_or_ge (blockX b0) (2 * D) with hlt2D | hge2D
  · have h1 : blockX b0 ≤ 2 * K_D * R ^ A := by
      have hm := Nat.mul_le_mul_left 2 hD_le
      have ha : 2 * (K_D * R ^ A) = 2 * K_D * R ^ A := by ac_rfl
      omega
    have h2 : 2 * K_D * R ^ A ≤ C_master * R ^ A :=
      Nat.mul_le_mul_right _ (by dsimp only [C_master]; omega)
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.mul_le_mul_left C_master hRA_le_E))
  · have hstep := cycle_contractive_and_step_bounds_of_log23 hlog b0 bs hpos hcyc hmin hge2D
    have hrmax := cycle_every_block_r_le_expSumR_add_len2 b0 bs hpos hcyc
    have hhot_eq : hotBlockCount D (b0 :: bs) = expansiveBlockCount (b0 :: bs) :=
      hotBlockCount_D_eq_expansiveBlockCount (R_max := R) hlog (b0 :: bs)
        (fun b hb => ⟨(hpos b hb).1, (hpos b hb).2.1, hrmax b hb⟩)
    have hbak := multi_hot_block_baker_bound D b0 bs hlog hpos hcyc hmin
    rw [hhot_eq] at hbak
    have hp_le_R : expansiveBlockCount (b0 :: bs) ≤ R := by
      have hp := expansiveBlockCount_le_expSumR (b0 :: bs) (fun b hb => (hpos b hb).1)
      dsimp only [R]; omega
    have hSexp_le_R : expSumR (b0 :: bs) ≤ R := by dsimp only [R]; omega
    have h2D2_le : 2 * D + 2 ≤ 4 * K_D * R ^ A := by
      have h1 : 1 ≤ D := by dsimp only [D]; omega
      have h2 : 2 * D + 2 ≤ 4 * D := by omega
      have h3 := Nat.mul_le_mul_left 4 hD_le
      have ha : 4 * (K_D * R ^ A) = 4 * K_D * R ^ A := by ac_rfl
      omega
    have hk_le : sumRE (b0 :: bs) ≤ K_k * R ^ (A + 2) := by
      have hk1 := hstep.2.2.2.2.2
      have h1 : 3 * (2 * D + 2) * expSumR (b0 :: bs) * R ≤
          3 * (4 * K_D * R ^ A) * R * R := by
        have hm1 : 3 * (2 * D + 2) ≤ 3 * (4 * K_D * R ^ A) := Nat.mul_le_mul_left 3 h2D2_le
        have hm2 := Nat.mul_le_mul hm1 hSexp_le_R
        exact Nat.mul_le_mul_right R hm2
      have h2 : 3 * (4 * K_D * R ^ A) * R * R = K_k * R ^ (A + 2) := by
        dsimp only [K_k]
        have hR2 : R ^ (A + 2) = R ^ A * R * R := by
          rw [Nat.pow_add R A 2, Nat.pow_two]; ac_rfl
        have h34 : 3 * 4 = 12 := rfl
        calc
          3 * (4 * K_D * R ^ A) * R * R = (3 * 4) * K_D * (R ^ A * R * R) := by ac_rfl
          _ = 12 * K_D * R ^ (A + 2) := by rw [h34, hR2]
      exact Nat.le_trans hk1 (by rw [← h2]; exact h1)
    have hkA_le : (sumRE (b0 :: bs)) ^ A ≤ K_k ^ A * R ^ (A * (A + 2)) := by
      have h1 := Nat.pow_le_pow_left hk_le A
      rw [Nat.mul_pow K_k (R ^ (A + 2)) A, ← Nat.pow_mul R (A + 2) A, Nat.mul_comm (A + 2) A] at h1
      exact h1
    have hterm1 : 1 + C₁ * (sumRE (b0 :: bs)) ^ A ≤ (1 + C₁) * K_k ^ A * R ^ (A * (A + 2)) := by
      have hpos_rhs : 1 ≤ K_k ^ A * R ^ (A * (A + 2)) :=
        Nat.mul_pos (Nat.pow_pos hKk1) (Nat.pow_pos hR1)
      have h1 : C₁ * (sumRE (b0 :: bs)) ^ A ≤ C₁ * (K_k ^ A * R ^ (A * (A + 2))) :=
        Nat.mul_le_mul_left C₁ hkA_le
      have h2 : (1 + C₁) * K_k ^ A * R ^ (A * (A + 2)) =
          K_k ^ A * R ^ (A * (A + 2)) + C₁ * (K_k ^ A * R ^ (A * (A + 2))) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; ac_rfl
      omega
    have hterm2 : (D + 1) * expansiveBlockCount (b0 :: bs) * (1 + C₁ * (sumRE (b0 :: bs)) ^ A) ≤
        2 * K_D * (1 + C₁) * K_k ^ A * R ^ (A ^ 2 + 3 * A + 1) := by
      have hD1_le : D + 1 ≤ 2 * K_D * R ^ A := by
        have h1 : 1 ≤ K_D * R ^ A := Nat.mul_pos hKD1 (Nat.pow_pos hR1)
        have ha : 2 * K_D * R ^ A = 2 * (K_D * R ^ A) := by ac_rfl
        omega
      have hDR_le : (D + 1) * expansiveBlockCount (b0 :: bs) ≤ 2 * K_D * R ^ (A + 1) := by
        have hm := Nat.mul_le_mul hD1_le hp_le_R
        have hEq : 2 * K_D * R ^ A * R = 2 * K_D * R ^ (A + 1) := by
          rw [Nat.pow_succ R A]; ac_rfl
        rwa [hEq] at hm
      have hm2 := Nat.mul_le_mul hDR_le hterm1
      have hEq2 : 2 * K_D * R ^ (A + 1) * ((1 + C₁) * K_k ^ A * R ^ (A * (A + 2))) =
          2 * K_D * (1 + C₁) * K_k ^ A * R ^ (A ^ 2 + 3 * A + 1) := by
        have hExp : (A + 1) + A * (A + 2) = A ^ 2 + 3 * A + 1 := by
          rw [Nat.pow_two, Nat.mul_add]
          omega
        rw [← hExp, Nat.pow_add R (A + 1) (A * (A + 2))]
        ac_rfl
      rwa [hEq2] at hm2
    have hD_le_E : D ≤ 2 * K_D * R ^ (A ^ 2 + 3 * A + 1) := by
      have h1 : D ≤ 2 * K_D * R ^ A := by
        have hpos_r : 1 ≤ K_D * R ^ A := Nat.mul_pos hKD1 (Nat.pow_pos hR1)
        have ha : 2 * K_D * R ^ A = 2 * (K_D * R ^ A) := by ac_rfl
        omega
      have h2 : 2 * K_D * R ^ A ≤ 2 * K_D * R ^ (A ^ 2 + 3 * A + 1) :=
        Nat.mul_le_mul_left (2 * K_D) hRA_le_E
      exact Nat.le_trans h1 h2
    have hsp : C_master * R ^ (A ^ 2 + 3 * A + 1) =
        2 * K_D * R ^ (A ^ 2 + 3 * A + 1) +
        2 * K_D * (1 + C₁) * K_k ^ A * R ^ (A ^ 2 + 3 * A + 1) := by
      dsimp only [C_master]; rw [Nat.add_mul]
    exact Nat.le_trans hbak (by rw [hsp]; exact Nat.add_le_add hD_le_E hterm2)

set_option exponentiation.threshold 5000 in
private theorem few_peaks_poly_rhin_explicit
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    {p q M L_base L_pow2 : Nat} (hq : 1 ≤ q)
    (hP : 2 ^ (q * expansiveBlockCount (b0 :: bs)) ≤ (len2 (blockX b0)) ^ p)
    (hM_deg : 239 * (25 * q + 17 * p) ≤ 25 * q * M)
    (hL_ge : L_base ≤ len2 (blockX b0))
    (hM1 : 1 ≤ M) (h2M : 2 * M ≤ L_base)
    (hL_le_pow : L_base ≤ 2 ^ L_pow2)
    (hlt_exp : 958 + L_pow2 * M < L_base - 1) :
    False := by
  let L := len2 (blockX b0)
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := blockX_pos_of_pos_r3 hb0
  have hL_pos : 1 ≤ L := (pow2_len2_bounds hx0_pos).1
  have hpow2_lo : 2 ^ (L - 1) ≤ blockX b0 := (pow2_len2_bounds hx0_pos).2.1
  let K_D := 458 * 2 ^ 14 + 1
  let K_k := 12 * K_D
  let C_master := 2 * K_D + 2 * K_D * (1 + 458) * K_k ^ 14
  have hmaster := (cycle_xmin_poly_bound_explicit_of_log23 hlog).2 b0 bs hpos hcyc hmin
  have hExp14 : 14 ^ 2 + 3 * 14 + 1 = 239 := by decide
  rw [hExp14] at hmaster
  have hC5_le : C_master * 5 ^ 239 ≤ 2 ^ 958 := by decide
  let R_max := expSumR (b0 :: bs) + L
  have h85_raw := cycle_expSumR_sharp_pow85_bound b0 bs hpos hcyc
  have h85 : 5 ^ expansiveBlockCount (b0 :: bs) * (3 * R_max) ≤
      8 ^ expansiveBlockCount (b0 :: bs) * (5 * L) := by
    have hle : 3 * R_max ≤ 3 * expSumR (b0 :: bs) + 5 * L := by
      dsimp only [R_max]; rw [Nat.mul_add]; omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ hle) h85_raw
  have hR_poly := few_peaks_rmax_poly_bound h85 hP
  have hL_pow : (2 ^ (L - 1)) ^ (25 * q) ≤ (2 ^ 958 * L ^ M) ^ (25 * q) := by
    have h1 : (2 ^ (L - 1)) ^ (25 * q) ≤ (C_master * R_max ^ 239) ^ (25 * q) :=
      Nat.pow_le_pow_left (Nat.le_trans hpow2_lo hmaster) (25 * q)
    have h3_pos : 1 ≤ 3 ^ (25 * q * 239) := Nat.pow_pos (by decide)
    have h2 : (C_master * R_max ^ 239) ^ (25 * q) ≤
        3 ^ (25 * q * 239) * (C_master * R_max ^ 239) ^ (25 * q) :=
      Nat.le_mul_of_pos_left _ h3_pos
    have h3 : 3 ^ (25 * q * 239) * (C_master * R_max ^ 239) ^ (25 * q) =
        C_master ^ (25 * q) * ((3 * R_max) ^ (25 * q)) ^ 239 := by
      rw [Nat.mul_pow C_master (R_max ^ 239) (25 * q), ← Nat.pow_mul R_max 239 (25 * q),
          ← Nat.pow_mul (3 * R_max) (25 * q) 239, Nat.mul_pow 3 R_max (25 * q * 239)]
      ac_rfl
    have h4 : C_master ^ (25 * q) * ((3 * R_max) ^ (25 * q)) ^ 239 ≤
        C_master ^ (25 * q) * (5 ^ (25 * q) * L ^ (25 * q + 17 * p)) ^ 239 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR_poly 239)
    have h5 : C_master ^ (25 * q) * (5 ^ (25 * q) * L ^ (25 * q + 17 * p)) ^ 239 =
        (C_master * 5 ^ 239) ^ (25 * q) * L ^ (239 * (25 * q + 17 * p)) := by
      rw [Nat.mul_pow (5 ^ (25 * q)) (L ^ (25 * q + 17 * p)) 239,
          ← Nat.pow_mul 5 (25 * q) 239, ← Nat.pow_mul L (25 * q + 17 * p) 239,
          Nat.mul_pow C_master (5 ^ 239) (25 * q), ← Nat.pow_mul 5 239 (25 * q),
          Nat.mul_comm (25 * q) 239, Nat.mul_comm 239 (25 * q + 17 * p)]
      ac_rfl
    have h6 : (C_master * 5 ^ 239) ^ (25 * q) * L ^ (239 * (25 * q + 17 * p)) ≤
        (2 ^ 958) ^ (25 * q) * L ^ (25 * q * M) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hC5_le (25 * q)) (Nat.pow_le_pow_right hL_pos hM_deg)
    have h7 : (2 ^ 958) ^ (25 * q) * L ^ (25 * q * M) = (2 ^ 958 * L ^ M) ^ (25 * q) := by
      rw [Nat.mul_pow (2 ^ 958) (L ^ M) (25 * q), ← Nat.pow_mul L M (25 * q), Nat.mul_comm M (25 * q)]
    exact Nat.le_trans h1 (Nat.le_trans h2 (by rw [h3]; exact Nat.le_trans h4 (by rw [h5, ← h7]; exact h6)))
  have h2_le : 2 ^ (L - 1) ≤ 2 ^ 958 * L ^ M :=
    le_of_pow_le_pow_r3 (by omega : 1 ≤ 25 * q) hL_pow
  have hdom : ∀ k : Nat, L_base ≤ k → 2 ^ 958 * k ^ M < 2 ^ (k - 1) := by
    apply nat_le_ind_r3 (P := fun k => 2 ^ 958 * k ^ M < 2 ^ (k - 1)) L_base
    · have hpowM : L_base ^ M ≤ 2 ^ (L_pow2 * M) := by
        have hp := Nat.pow_le_pow_left hL_le_pow M
        rwa [← Nat.pow_mul 2 L_pow2 M] at hp
      have h1 : 2 ^ 958 * L_base ^ M ≤ 2 ^ (958 + L_pow2 * M) := by
        have hm := Nat.mul_le_mul_left (2 ^ 958) hpowM
        rwa [← Nat.pow_add 2 958 (L_pow2 * M)] at hm
      exact Nat.lt_of_le_of_lt h1 (pow2_lt_pow2_of_lt_r3 hlt_exp)
    · intro k hk ih
      exact pow2_step_of_pow_gen hM1 (by omega) ih
  have hlt := hdom L hL_ge
  omega

set_option exponentiation.threshold 5000 in
/-- **Uniform Logarithmic Few-Peaks Non-Existence (Effective Brox Counterpart, ∀ `p, q`)**:
    Under `Log23IrrationalityMeasure 14 458`, for every rational slope `p / q` (`1 ≤ q`),
    there exists an explicit threshold `X ≥ 1` above which no rotated closed `ValidChain` of
    arbitrary block count `m` satisfies `2 ^ (q * P_exp) ≤ L₂ ^ p`. -/
theorem no_cycle_few_peaks_of_log23
    (hlog : Log23IrrationalityMeasure 14 458) (p q : Nat) (hq : 1 ≤ q) :
    ∃ X : Nat, 1 ≤ X ∧ ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
      X ≤ blockX b0 →
      2 ^ (q * expansiveBlockCount (b0 :: bs)) ≤ (len2 (blockX b0)) ^ p →
      False := by
  let M := 239 * (25 * q + 17 * p) + 1
  rcases exists_pow2_gt_mul_pow M (2 ^ 958) with ⟨L₀, hL₀⟩
  let L_base := max L₀ (2 * M + 2)
  refine ⟨2 ^ L_base, Nat.pow_pos (by decide), ?_⟩
  intro b0 bs hpos hcyc hmin hxm hP
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := blockX_pos_of_pos_r3 hb0
  have hL_ge : L_base ≤ len2 (blockX b0) := by
    have hlt := (pow2_len2_bounds hx0_pos).2.2
    have hpow : 2 ^ L_base < 2 ^ len2 (blockX b0) := Nat.lt_of_le_of_lt hxm hlt
    exact Nat.le_of_lt (lt_of_pow2_lt_pow2_r3 hpow)
  let L := len2 (blockX b0)
  have hL_pos : 1 ≤ L := (pow2_len2_bounds hx0_pos).1
  have hpow2_lo : 2 ^ (L - 1) ≤ blockX b0 := (pow2_len2_bounds hx0_pos).2.1
  let K_D := 458 * 2 ^ 14 + 1
  let K_k := 12 * K_D
  let C_master := 2 * K_D + 2 * K_D * (1 + 458) * K_k ^ 14
  have hmaster := (cycle_xmin_poly_bound_explicit_of_log23 hlog).2 b0 bs hpos hcyc hmin
  have hExp14 : 14 ^ 2 + 3 * 14 + 1 = 239 := by decide
  rw [hExp14] at hmaster
  have hC5_le : C_master * 5 ^ 239 ≤ 2 ^ 958 := by decide
  let R_max := expSumR (b0 :: bs) + L
  have h85_raw := cycle_expSumR_sharp_pow85_bound b0 bs hpos hcyc
  have h85 : 5 ^ expansiveBlockCount (b0 :: bs) * (3 * R_max) ≤
      8 ^ expansiveBlockCount (b0 :: bs) * (5 * L) := by
    have hle : 3 * R_max ≤ 3 * expSumR (b0 :: bs) + 5 * L := by
      dsimp only [R_max]; rw [Nat.mul_add]; omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ hle) h85_raw
  have hR_poly := few_peaks_rmax_poly_bound h85 hP
  have hM_deg : 239 * (25 * q + 17 * p) ≤ 25 * q * M := by
    dsimp only [M]
    have h1 : 1 * (239 * (25 * q + 17 * p)) ≤ (25 * q) * (239 * (25 * q + 17 * p) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hL_pow : (2 ^ (L - 1)) ^ (25 * q) ≤ (2 ^ 958 * L ^ M) ^ (25 * q) := by
    have h1 : (2 ^ (L - 1)) ^ (25 * q) ≤ (C_master * R_max ^ 239) ^ (25 * q) :=
      Nat.pow_le_pow_left (Nat.le_trans hpow2_lo hmaster) (25 * q)
    have h3_pos : 1 ≤ 3 ^ (25 * q * 239) := Nat.pow_pos (by decide)
    have h2 : (C_master * R_max ^ 239) ^ (25 * q) ≤
        3 ^ (25 * q * 239) * (C_master * R_max ^ 239) ^ (25 * q) :=
      Nat.le_mul_of_pos_left _ h3_pos
    have h3 : 3 ^ (25 * q * 239) * (C_master * R_max ^ 239) ^ (25 * q) =
        C_master ^ (25 * q) * ((3 * R_max) ^ (25 * q)) ^ 239 := by
      rw [Nat.mul_pow C_master (R_max ^ 239) (25 * q), ← Nat.pow_mul R_max 239 (25 * q),
          ← Nat.pow_mul (3 * R_max) (25 * q) 239, Nat.mul_pow 3 R_max (25 * q * 239)]
      ac_rfl
    have h4 : C_master ^ (25 * q) * ((3 * R_max) ^ (25 * q)) ^ 239 ≤
        C_master ^ (25 * q) * (5 ^ (25 * q) * L ^ (25 * q + 17 * p)) ^ 239 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR_poly 239)
    have h5 : C_master ^ (25 * q) * (5 ^ (25 * q) * L ^ (25 * q + 17 * p)) ^ 239 =
        (C_master * 5 ^ 239) ^ (25 * q) * L ^ (239 * (25 * q + 17 * p)) := by
      rw [Nat.mul_pow (5 ^ (25 * q)) (L ^ (25 * q + 17 * p)) 239,
          ← Nat.pow_mul 5 (25 * q) 239, ← Nat.pow_mul L (25 * q + 17 * p) 239,
          Nat.mul_pow C_master (5 ^ 239) (25 * q), ← Nat.pow_mul 5 239 (25 * q),
          Nat.mul_comm (25 * q) 239, Nat.mul_comm 239 (25 * q + 17 * p)]
      ac_rfl
    have h6 : (C_master * 5 ^ 239) ^ (25 * q) * L ^ (239 * (25 * q + 17 * p)) ≤
        (2 ^ 958) ^ (25 * q) * L ^ (25 * q * M) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hC5_le (25 * q)) (Nat.pow_le_pow_right hL_pos hM_deg)
    have h7 : (2 ^ 958) ^ (25 * q) * L ^ (25 * q * M) = (2 ^ 958 * L ^ M) ^ (25 * q) := by
      rw [Nat.mul_pow (2 ^ 958) (L ^ M) (25 * q), ← Nat.pow_mul L M (25 * q), Nat.mul_comm M (25 * q)]
    exact Nat.le_trans h1 (Nat.le_trans h2 (by rw [h3]; exact Nat.le_trans h4 (by rw [h5, ← h7]; exact h6)))
  have h2_le : 2 ^ (L - 1) ≤ 2 ^ 958 * L ^ M :=
    le_of_pow_le_pow_r3 (by omega : 1 ≤ 25 * q) hL_pow
  have hL0_le : L₀ ≤ L := by
    have : L₀ ≤ L_base := Nat.le_max_left _ _
    omega
  have hlt := hL₀ L hL0_le
  omega

private theorem log2_band_pow85_le {b0 : Block} {bs : List Block} {P : Nat}
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hP : expansiveBlockCount (b0 :: bs) ≤ P)
    {s_num s_den r_num r_den : Nat}
    (hs_eq : s_num = 8 ^ P - 5 ^ P)
    (hden_eq : s_den = 3 * 5 ^ (P - 1))
    (hr_eq : r_num = s_num + s_den)
    (hrd_eq : r_den = s_den)
    (hP1 : 1 ≤ P) :
    s_den * expSumR (b0 :: bs) ≤ s_num * len2 (blockX b0) ∧
    r_den * (expSumR (b0 :: bs) + len2 (blockX b0)) ≤ r_num * len2 (blockX b0) := by
  have h85 := cycle_expSumR_sharp_pow85_bound b0 bs hpos hcyc
  let Q := expansiveBlockCount (b0 :: bs)
  have h85' : 5 ^ Q * (3 * expSumR (b0 :: bs) + 5 * len2 (blockX b0)) ≤
      8 ^ Q * (5 * len2 (blockX b0)) := h85
  have h58_mono : 5 ^ P * (3 * expSumR (b0 :: bs) + 5 * len2 (blockX b0)) ≤
      8 ^ P * (5 * len2 (blockX b0)) := by
    let d := P - Q
    have hd : P = Q + d := by dsimp only [d]; omega
    have h5le8 : 5 ^ d ≤ 8 ^ d := Nat.pow_le_pow_left (by decide : 5 ≤ 8) d
    have hmul := Nat.mul_le_mul_left (5 ^ d) h85'
    have hL : 5 ^ d * (5 ^ Q * (3 * expSumR (b0 :: bs) + 5 * len2 (blockX b0))) =
        5 ^ P * (3 * expSumR (b0 :: bs) + 5 * len2 (blockX b0)) := by
      rw [hd, Nat.pow_add 5 Q d]; ac_rfl
    have hR : 5 ^ d * (8 ^ Q * (5 * len2 (blockX b0))) ≤
        8 ^ P * (5 * len2 (blockX b0)) := by
      have hm := Nat.mul_le_mul_right (8 ^ Q * (5 * len2 (blockX b0))) h5le8
      have hR1 : 8 ^ d * (8 ^ Q * (5 * len2 (blockX b0))) = 8 ^ P * (5 * len2 (blockX b0)) := by
        rw [hd, Nat.pow_add 8 Q d]; ac_rfl
      omega
    exact Nat.le_trans (by rw [← hL]; exact hmul) hR
  have h5_split : 5 ^ P = 5 * 5 ^ (P - 1) := by
    have hp : P = (P - 1) + 1 := by omega
    conv => lhs; rw [hp, Nat.pow_succ, Nat.mul_comm]
  have h5_le_8 : 5 ^ P ≤ 8 ^ P := Nat.pow_le_pow_left (by decide : 5 ≤ 8) P
  have hS : s_den * expSumR (b0 :: bs) ≤ s_num * len2 (blockX b0) := by
    rw [hs_eq, hden_eq]
    have h1 : 5 * (3 * 5 ^ (P - 1) * expSumR (b0 :: bs)) + 5 * (5 ^ P * len2 (blockX b0)) =
        5 ^ P * (3 * expSumR (b0 :: bs) + 5 * len2 (blockX b0)) := by
      rw [h5_split, Nat.mul_add]; ac_rfl
    have h2 : 8 ^ P * (5 * len2 (blockX b0)) =
        5 * (8 ^ P * len2 (blockX b0)) := by ac_rfl
    have hmul_sub : (8 ^ P - 5 ^ P) * len2 (blockX b0) + 5 ^ P * len2 (blockX b0) =
        8 ^ P * len2 (blockX b0) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h5_le_8]
    have h3 : 5 * (3 * 5 ^ (P - 1) * expSumR (b0 :: bs)) + 5 * (5 ^ P * len2 (blockX b0)) ≤
        5 * ((8 ^ P - 5 ^ P) * len2 (blockX b0)) + 5 * (5 ^ P * len2 (blockX b0)) := by
      have hR_eq : 5 * ((8 ^ P - 5 ^ P) * len2 (blockX b0)) + 5 * (5 ^ P * len2 (blockX b0)) =
          5 * (8 ^ P * len2 (blockX b0)) := by
        rw [← Nat.mul_add, hmul_sub]
      rw [h1, hR_eq, ← h2]
      exact h58_mono
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right h3) (by decide)
  refine ⟨hS, ?_⟩
  rw [hr_eq, hrd_eq, Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add_right hS _

set_option exponentiation.threshold 5000 in
/-- **Uniform `c = 1` (`P_exp ≤ log₂ L₂`, `2^975 ≤ blockX b0`)**:
    Under `Log23IrrationalityMeasure 14 458`, no rotated closed `ValidChain` of arbitrary block
    count `m` satisfies `2 ^ 975 ≤ blockX b0` and `2 ^ expansiveBlockCount (b0 :: bs) ≤ len2 (blockX b0)`. -/
theorem no_cycle_log2_peaks_ge_2pow975_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hxm : 2 ^ 975 ≤ blockX b0)
    (hP : 2 ^ expansiveBlockCount (b0 :: bs) ≤ len2 (blockX b0)) : False := by
  let L := len2 (blockX b0)
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := blockX_pos_of_pos_r3 hb0
  have hL976 : 976 ≤ L := by
    have hlt := (pow2_len2_bounds hx0_pos).2.2
    have hpow : 2 ^ 975 < 2 ^ L := Nat.lt_of_le_of_lt hxm hlt
    exact lt_of_pow2_lt_pow2_r3 hpow
  rcases Nat.lt_or_ge L 1024 with h1023 | h1024
  · have hP9 : expansiveBlockCount (b0 :: bs) ≤ 9 := by
      rcases Nat.lt_or_ge (expansiveBlockCount (b0 :: bs)) 10 with hok | hge
      · omega
      · exfalso
        have h1 : 2 ^ 10 ≤ 2 ^ expansiveBlockCount (b0 :: bs) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) hge
        omega
    have hbd := log2_band_pow85_le hpos hcyc hP9 (s_num := 8^9 - 5^9) (s_den := 3 * 5^8)
      (r_num := (8^9 - 5^9) + 3 * 5^8) (r_den := 3 * 5^8) rfl rfl rfl rfl (by decide)
    exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
      (M := 100000000000) (a := 9447915812) (P := 9)
      (s_num := 8^9 - 5^9) (s_den := 3 * 5^8) (r_num := (8^9 - 5^9) + 3 * 5^8) (r_den := 3 * 5^8)
      (K_RE := 99993265938952) (L_min := 976) (L_max := 1023)
      farey_milestone_623217985 (by decide) (by decide) (by decide) (by decide) (by decide)
      hL976 (by omega) (by decide) hP9 hbd.1 hbd.2
      (by decide) (by decide) (by decide) (by decide)
  · rcases Nat.lt_or_ge L 2048 with h2047 | h2048
    · have hP10 : expansiveBlockCount (b0 :: bs) ≤ 10 := by
        rcases Nat.lt_or_ge (expansiveBlockCount (b0 :: bs)) 11 with hok | hge
        · omega
        · exfalso
          have h1 : 2 ^ 11 ≤ 2 ^ expansiveBlockCount (b0 :: bs) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) hge
          omega
      have hbd := log2_band_pow85_le hpos hcyc hP10 (s_num := 8^10 - 5^10) (s_den := 3 * 5^9)
        (r_num := (8^10 - 5^10) + 3 * 5^9) (r_den := 3 * 5^9) rfl rfl rfl rfl (by decide)
      exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
        (M := 100000000000) (a := 9447915812) (P := 10)
        (s_num := 8^10 - 5^10) (s_den := 3 * 5^9) (r_num := (8^10 - 5^10) + 3 * 5^9) (r_den := 3 * 5^9)
        (K_RE := 257965417782623) (L_min := 1024) (L_max := 2047)
        farey_milestone_623217985 (by decide) (by decide) (by decide) (by decide) (by decide)
        h1024 (by omega) (by decide) hP10 hbd.1 hbd.2
        (by decide) (by decide) (by decide) (by decide)
    · rcases Nat.lt_or_ge L 4096 with h4095 | h4096
      · have hP11 : expansiveBlockCount (b0 :: bs) ≤ 11 := by
          rcases Nat.lt_or_ge (expansiveBlockCount (b0 :: bs)) 12 with hok | hge
          · omega
          · exfalso
            have h1 : 2 ^ 12 ≤ 2 ^ expansiveBlockCount (b0 :: bs) :=
              Nat.pow_le_pow_right (by decide : 0 < 2) hge
            omega
        have hbd := log2_band_pow85_le hpos hcyc hP11 (s_num := 8^11 - 5^11) (s_den := 3 * 5^10)
          (r_num := (8^11 - 5^11) + 3 * 5^10) (r_den := 3 * 5^10) rfl rfl rfl rfl (by decide)
        exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
          (M := 100000000000) (a := 9447915812) (P := 11)
          (s_num := 8^11 - 5^11) (s_den := 3 * 5^10) (r_num := (8^11 - 5^11) + 3 * 5^10) (r_den := 3 * 5^10)
          (K_RE := 663571812551417) (L_min := 2048) (L_max := 4095)
          farey_milestone_623217985 (by decide) (by decide) (by decide) (by decide) (by decide)
          h2048 (by omega) (by decide) hP11 hbd.1 hbd.2
          (by decide) (by decide) (by decide) (by decide)
      · rcases Nat.lt_or_ge L 8192 with h8191 | h8192
        · have hP12 : expansiveBlockCount (b0 :: bs) ≤ 12 := by
            rcases Nat.lt_or_ge (expansiveBlockCount (b0 :: bs)) 13 with hok | hge
            · omega
            · exfalso
              have h1 : 2 ^ 13 ≤ 2 ^ expansiveBlockCount (b0 :: bs) :=
                Nat.pow_le_pow_right (by decide : 0 < 2) hge
              omega
          have hbd := log2_band_pow85_le hpos hcyc hP12 (s_num := 8^12 - 5^12) (s_den := 3 * 5^11)
            (r_num := (8^12 - 5^12) + 3 * 5^11) (r_den := 3 * 5^11) rfl rfl rfl rfl (by decide)
          exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
            (M := 100000000000) (a := 9447915812) (P := 12)
            (s_num := 8^12 - 5^12) (s_den := 3 * 5^11) (r_num := (8^12 - 5^12) + 3 * 5^11) (r_den := 3 * 5^11)
            (K_RE := 1703840480837714) (L_min := 4096) (L_max := 8191)
            farey_milestone_623217985 (by decide) (by decide) (by decide) (by decide) (by decide)
            h4096 (by omega) (by decide) hP12 hbd.1 hbd.2
            (by decide) (by decide) (by decide) (by decide)
        · exact few_peaks_poly_rhin_explicit hlog b0 bs hpos hcyc hmin
            (p := 1) (q := 1) (M := 402) (L_base := 8192) (L_pow2 := 13)
            (by decide) (by simpa using hP) (by decide) h8192 (by decide) (by decide) (by decide) (by decide)

set_option exponentiation.threshold 5000 in
/-- **Uniform `c = 4/9` (`P_exp ≤ (4/9) · log₂ L₂`, `1,252,079,937,961,456,250 ≤ blockX b0`)**:
    Under `Log23IrrationalityMeasure 14 458`, no rotated closed `ValidChain` of arbitrary block
    count `m` satisfies `1252079937961456250 ≤ blockX b0` and `2 ^ (9 * P_exp) ≤ L₂ ^ 4`. -/
theorem no_cycle_4_9_log2_peaks_ge_1252P_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hxm : 1252079937961456250 ≤ blockX b0)
    (hP : 2 ^ (9 * expansiveBlockCount (b0 :: bs)) ≤ (len2 (blockX b0)) ^ 4) : False := by
  let L := len2 (blockX b0)
  have hP_pos : 1 ≤ expansiveBlockCount (b0 :: bs) :=
    expansiveBlockCount_pos_of_log23 hlog b0 bs hpos hcyc hmin (by omega)
  rcases Nat.lt_or_ge L 8192 with h8191 | h8192
  · have hP5 : expansiveBlockCount (b0 :: bs) ≤ 5 := by
      rcases Nat.lt_or_ge (expansiveBlockCount (b0 :: bs)) 6 with hok | hge
      · omega
      · exfalso
        have h1 : 2 ^ 54 ≤ 2 ^ (9 * expansiveBlockCount (b0 :: bs)) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have h2 : (len2 (blockX b0)) ^ 4 < 8192 ^ 4 := pow_lt_pow_left_r3 h8191 (by decide)
        have h3 : 8192 ^ 4 < 2 ^ 54 := by decide
        omega
    have hP_cases : expansiveBlockCount (b0 :: bs) = 1 ∨
        expansiveBlockCount (b0 :: bs) = 2 ∨
        expansiveBlockCount (b0 :: bs) = 3 ∨
        expansiveBlockCount (b0 :: bs) = 4 ∨
        expansiveBlockCount (b0 :: bs) = 5 := by omega
    rcases hP_cases with h1 | h2 | h3 | h4 | h5
    · exact no_true_unimodal_cycle_ge_308M_of_log23 hlog b0 bs hpos hcyc hmin h1 (by omega)
    · exact no_two_peak_cycle_ge_984G_min_of_log23 hlog b0 bs hpos hcyc hmin h2 (by omega)
    · exact no_cycle_expansiveBlockCount_eq_3_min_of_log23 hlog b0 bs hpos hcyc hmin h3 hxm
    · have h508 := four_peak_len2_le_508_of_log23 hlog b0 bs hpos hcyc hmin h4
      have h1 : 2 ^ 36 ≤ 2 ^ (9 * expansiveBlockCount (b0 :: bs)) := by rw [h4]; decide
      have h2 : (len2 (blockX b0)) ^ 4 ≤ 508 ^ 4 := Nat.pow_le_pow_left h508 4
      have h3 : 508 ^ 4 < 2 ^ 36 := by decide
      omega
    · have h541 := five_peak_len2_le_541_of_log23 hlog b0 bs hpos hcyc hmin h5
      have h1 : 2 ^ 45 ≤ 2 ^ (9 * expansiveBlockCount (b0 :: bs)) := by rw [h5]; decide
      have h2 : (len2 (blockX b0)) ^ 4 ≤ 541 ^ 4 := Nat.pow_le_pow_left h541 4
      have h3 : 541 ^ 4 < 2 ^ 45 := by decide
      omega
  · exact few_peaks_poly_rhin_explicit hlog b0 bs hpos hcyc hmin
      (p := 4) (q := 9) (M := 312) (L_base := 8192) (L_pow2 := 13)
      (by decide) hP (by decide) h8192 (by decide) (by decide) (by decide) (by decide)

set_option exponentiation.threshold 5000 in
/-- **Uniform `c = 5/8` (`P_exp ≤ (5/8) · log₂ L₂`, `216,903,977,904,651,231,344 ≤ blockX b0`)**:
    Under `Log23IrrationalityMeasure 14 458`, no rotated closed `ValidChain` of arbitrary block
    count `m` satisfies `216903977904651231344 ≤ blockX b0` and `2 ^ (8 * P_exp) ≤ L₂ ^ 5`. -/
theorem no_cycle_5_8_log2_peaks_ge_216P_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hxm : 216903977904651231344 ≤ blockX b0)
    (hP : 2 ^ (8 * expansiveBlockCount (b0 :: bs)) ≤ (len2 (blockX b0)) ^ 5) : False := by
  let L := len2 (blockX b0)
  have hP_pos : 1 ≤ expansiveBlockCount (b0 :: bs) :=
    expansiveBlockCount_pos_of_log23 hlog b0 bs hpos hcyc hmin (by omega)
  rcases Nat.lt_or_ge L 777 with h776 | h777
  · have hP5 : expansiveBlockCount (b0 :: bs) ≤ 5 := by
      rcases Nat.lt_or_ge (expansiveBlockCount (b0 :: bs)) 6 with hok | hge
      · omega
      · exfalso
        have h1 : 2 ^ 48 ≤ 2 ^ (8 * expansiveBlockCount (b0 :: bs)) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have h2 : (len2 (blockX b0)) ^ 5 ≤ 776 ^ 5 := Nat.pow_le_pow_left (by omega : L ≤ 776) 5
        have h3 : 776 ^ 5 < 2 ^ 48 := by decide
        omega
    have hP_cases : expansiveBlockCount (b0 :: bs) = 1 ∨
        expansiveBlockCount (b0 :: bs) = 2 ∨
        expansiveBlockCount (b0 :: bs) = 3 ∨
        expansiveBlockCount (b0 :: bs) = 4 ∨
        expansiveBlockCount (b0 :: bs) = 5 := by omega
    rcases hP_cases with h1 | h2 | h3 | h4 | h5
    · exact no_true_unimodal_cycle_ge_308M_of_log23 hlog b0 bs hpos hcyc hmin h1 (by omega)
    · exact no_two_peak_cycle_ge_984G_min_of_log23 hlog b0 bs hpos hcyc hmin h2 (by omega)
    · exact no_cycle_expansiveBlockCount_eq_3_min_of_log23 hlog b0 bs hpos hcyc hmin h3 (by omega)
    · exact no_cycle_expansiveBlockCount_eq_4_min_of_log23 hlog b0 bs hpos hcyc hmin h4 hxm
    · exact no_cycle_expansiveBlockCount_eq_5_min_of_log23 hlog b0 bs hpos hcyc hmin h5 hxm
  · rcases Nat.lt_or_ge L 2048 with h2047 | h2048
    · have hP6 : expansiveBlockCount (b0 :: bs) ≤ 6 := by
        rcases Nat.lt_or_ge (expansiveBlockCount (b0 :: bs)) 7 with hok | hge
        · omega
        · exfalso
          have h1 : 2 ^ 56 ≤ 2 ^ (8 * expansiveBlockCount (b0 :: bs)) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have h2 : (len2 (blockX b0)) ^ 5 < 2048 ^ 5 := pow_lt_pow_left_r3 h2047 (by decide)
          have h3 : 2048 ^ 5 < 2 ^ 56 := by decide
          omega
      have hbd := log2_band_pow85_le hpos hcyc hP6 (s_num := 8^6 - 5^6) (s_den := 3 * 5^5)
        (r_num := (8^6 - 5^6) + 3 * 5^5) (r_den := 3 * 5^5) rfl rfl rfl rfl (by decide)
      exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
        (M := 100000000) (a := 15502074) (P := 6)
        (s_num := 8^6 - 5^6) (s_den := 3 * 5^5) (r_num := (8^6 - 5^6) + 3 * 5^5) (r_den := 3 * 5^5)
        (K_RE := 9162983048) (L_min := 777) (L_max := 2047)
        farey_milestone_10781274 (by decide) (by decide) (by decide) (by decide) (by decide)
        h777 (by omega) (by decide) hP6 hbd.1 hbd.2
        (by decide) (by decide) (by decide) (by decide)
    · rcases Nat.lt_or_ge L 4096 with h4095 | h4096
      · have hP7 : expansiveBlockCount (b0 :: bs) ≤ 7 := by
          rcases Nat.lt_or_ge (expansiveBlockCount (b0 :: bs)) 8 with hok | hge
          · omega
          · exfalso
            have h1 : 2 ^ 64 ≤ 2 ^ (8 * expansiveBlockCount (b0 :: bs)) :=
              Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            have h2 : (len2 (blockX b0)) ^ 5 < 4096 ^ 5 := pow_lt_pow_left_r3 h4095 (by decide)
            have h3 : 4096 ^ 5 < 2 ^ 64 := by decide
            omega
        have hbd := log2_band_pow85_le hpos hcyc hP7 (s_num := 8^7 - 5^7) (s_den := 3 * 5^6)
          (r_num := (8^7 - 5^7) + 3 * 5^6) (r_den := 3 * 5^6) rfl rfl rfl rfl (by decide)
        exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
          (M := 100000000) (a := 15502074) (P := 7)
          (s_num := 8^7 - 5^7) (s_den := 3 * 5^6) (r_num := (8^7 - 5^7) + 3 * 5^6) (r_den := 3 * 5^6)
          (K_RE := 24234731494) (L_min := 2048) (L_max := 4095)
          farey_milestone_10781274 (by decide) (by decide) (by decide) (by decide) (by decide)
          h2048 (by omega) (by decide) hP7 hbd.1 hbd.2
          (by decide) (by decide) (by decide) (by decide)
      · rcases Nat.lt_or_ge L 8192 with h8191 | h8192
        · have hP8 : expansiveBlockCount (b0 :: bs) ≤ 8 := by
            rcases Nat.lt_or_ge (expansiveBlockCount (b0 :: bs)) 9 with hok | hge
            · omega
            · exfalso
              have h1 : 2 ^ 72 ≤ 2 ^ (8 * expansiveBlockCount (b0 :: bs)) :=
                Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              have h2 : (len2 (blockX b0)) ^ 5 < 8192 ^ 5 := pow_lt_pow_left_r3 h8191 (by decide)
              have h3 : 8192 ^ 5 < 2 ^ 72 := by decide
              omega
          have hbd := log2_band_pow85_le hpos hcyc hP8 (s_num := 8^8 - 5^8) (s_den := 3 * 5^7)
            (r_num := (8^8 - 5^8) + 3 * 5^7) (r_den := 3 * 5^7) rfl rfl rfl rfl (by decide)
          exact rhin_farey_band_contradiction hlog b0 bs hpos hcyc hmin
            (M := 100000000) (a := 15502074) (P := 8)
            (s_num := 8^8 - 5^8) (s_den := 3 * 5^7) (r_num := (8^8 - 5^8) + 3 * 5^7) (r_den := 3 * 5^7)
            (K_RE := 63298181431) (L_min := 4096) (L_max := 8191)
            farey_milestone_10781274 (by decide) (by decide) (by decide) (by decide) (by decide)
            h4096 (by omega) (by decide) hP8 hbd.1 hbd.2
            (by decide) (by decide) (by decide) (by decide)
        · exact few_peaks_poly_rhin_explicit hlog b0 bs hpos hcyc hmin
            (p := 5) (q := 8) (M := 341) (L_base := 8192) (L_pow2 := 13)
            (by decide) hP (by decide) h8192 (by decide) (by decide) (by decide) (by decide)

/-! ## Section 4: Explicit Linear Frontier (`4088 * P_exp < 25 * L₂` at `2^{931706} ≤ x_min`) -/

private def Pow2PowR3 (X p hi e : Nat) : Prop := X ^ p ≤ hi * 2 ^ e
private def PowBoundR3 (Bpow L e : Nat) : Prop := Bpow * L ^ e < 2 ^ (25 * L)
private def PowGe25R3 (Bpow L e : Nat) : Prop := 2 ^ (25 * L) ≤ Bpow * L ^ e

private theorem powBound_not_powGe25_r3 {Bpow L e : Nat}
    (h1 : PowBoundR3 Bpow L e) (h2 : PowGe25R3 Bpow L e) : False :=
  Nat.not_le_of_gt h1 h2

private def r3Cmaster : Nat :=
  let K_D := 458 * 2 ^ 14 + 1
  let K_k := 12 * K_D
  2 * K_D + 2 * K_D * (1 + 458) * K_k ^ 14

private theorem p2_sq_le_r3 {X p p2 hi e hi' s e' : Nat}
    (hp : p + p = p2) (h1 : Pow2PowR3 X p hi e)
    (hm : hi * hi ≤ hi' * 2 ^ s) (he : e + e + s = e') :
    Pow2PowR3 X p2 hi' e' := by
  dsimp only [Pow2PowR3] at h1 ⊢
  rw [← hp, Nat.pow_add X p p]
  have hsq := Nat.mul_le_mul h1 h1
  have ha : hi * 2 ^ e * (hi * 2 ^ e) = (hi * hi) * (2 ^ e * 2 ^ e) := by ac_rfl
  rw [ha] at hsq
  have hm2 := Nat.mul_le_mul_right (2 ^ e * 2 ^ e) hm
  have hb : hi' * 2 ^ s * (2 ^ e * 2 ^ e) = hi' * 2 ^ (e + e + s) := by
    rw [Nat.mul_assoc, ← Nat.pow_add 2 e e, ← Nat.pow_add 2 s (e + e), Nat.add_comm s (e + e)]
  rw [hb, he] at hm2
  exact Nat.le_trans hsq hm2

private theorem p2_mul_le_r3 {X p1 p2 p3 hi1 e1 hi2 e2 hi3 s e3 : Nat}
    (hp : p1 + p2 = p3) (h1 : Pow2PowR3 X p1 hi1 e1) (h2 : Pow2PowR3 X p2 hi2 e2)
    (hm : hi1 * hi2 ≤ hi3 * 2 ^ s) (he : e1 + e2 + s = e3) :
    Pow2PowR3 X p3 hi3 e3 := by
  dsimp only [Pow2PowR3] at h1 h2 ⊢
  rw [← hp, Nat.pow_add X p1 p2]
  have hmul := Nat.mul_le_mul h1 h2
  have ha : hi1 * 2 ^ e1 * (hi2 * 2 ^ e2) = (hi1 * hi2) * (2 ^ e1 * 2 ^ e2) := by ac_rfl
  rw [ha] at hmul
  have hm2 := Nat.mul_le_mul_right (2 ^ e1 * 2 ^ e2) hm
  have hb : hi3 * 2 ^ s * (2 ^ e1 * 2 ^ e2) = hi3 * 2 ^ (e1 + e2 + s) := by
    rw [Nat.mul_assoc, ← Nat.pow_add 2 e1 e2, ← Nat.pow_add 2 s (e1 + e2), Nat.add_comm s (e1 + e2)]
  rw [hb, he] at hm2
  exact Nat.le_trans hmul hm2

private theorem p2_mul_prod_le_r3 {A B hi1 e1 hi2 e2 hi3 s e3 : Nat}
    (h1 : A ≤ hi1 * 2 ^ e1) (h2 : B ≤ hi2 * 2 ^ e2)
    (hm : hi1 * hi2 ≤ hi3 * 2 ^ s) (he : e1 + e2 + s = e3) :
    A * B ≤ hi3 * 2 ^ e3 := by
  have hmul := Nat.mul_le_mul h1 h2
  have ha : hi1 * 2 ^ e1 * (hi2 * 2 ^ e2) = (hi1 * hi2) * (2 ^ e1 * 2 ^ e2) := by ac_rfl
  rw [ha] at hmul
  have hm2 := Nat.mul_le_mul_right (2 ^ e1 * 2 ^ e2) hm
  have hb : hi3 * 2 ^ s * (2 ^ e1 * 2 ^ e2) = hi3 * 2 ^ (e1 + e2 + s) := by
    rw [Nat.mul_assoc, ← Nat.pow_add 2 e1 e2, ← Nat.pow_add 2 s (e1 + e2), Nat.add_comm s (e1 + e2)]
  rw [hb, he] at hm2
  exact Nat.le_trans hmul hm2

private theorem B_lin_pow_4088_upper_abstract (B : Nat)
    (hB_1 : Pow2PowR3 B 1 13604330255294363666 895) :
    Pow2PowR3 B 4088 10166977341457712127 3918533 := by
  have hB_2 : Pow2PowR3 B 2 10033087733834394184 1854 :=
    p2_sq_le_r3 rfl hB_1 (by decide : 13604330255294363666 * 13604330255294363666 ≤ 10033087733834394184 * 2 ^ 64) rfl
  have hB_4 : Pow2PowR3 B 4 10913888008917918917 3771 :=
    p2_sq_le_r3 rfl hB_2 (by decide : 10033087733834394184 * 10033087733834394184 ≤ 10913888008917918917 * 2 ^ 63) rfl
  have hB_8 : Pow2PowR3 B 8 12914252075623803487 7605 :=
    p2_sq_le_r3 rfl hB_4 (by decide : 10913888008917918917 * 10913888008917918917 ≤ 12914252075623803487 * 2 ^ 63) rfl
  have hB_16 : Pow2PowR3 B 16 18082096873718428592 15273 :=
    p2_sq_le_r3 rfl hB_8 (by decide : 12914252075623803487 * 12914252075623803487 ≤ 18082096873718428592 * 2 ^ 63) rfl
  have hB_32 : Pow2PowR3 B 32 17724657860707623279 30610 :=
    p2_sq_le_r3 rfl hB_16 (by decide : 18082096873718428592 * 18082096873718428592 ≤ 17724657860707623279 * 2 ^ 64) rfl
  have hB_64 : Pow2PowR3 B 64 17030837259074509985 61284 :=
    p2_sq_le_r3 rfl hB_32 (by decide : 17724657860707623279 * 17724657860707623279 ≤ 17030837259074509985 * 2 ^ 64) rfl
  have hB_128 : Pow2PowR3 B 128 15723610442368598624 122632 :=
    p2_sq_le_r3 rfl hB_64 (by decide : 17030837259074509985 * 17030837259074509985 ≤ 15723610442368598624 * 2 ^ 64) rfl
  have hB_256 : Pow2PowR3 B 256 13402469528252401521 245328 :=
    p2_sq_le_r3 rfl hB_128 (by decide : 15723610442368598624 * 15723610442368598624 ≤ 13402469528252401521 * 2 ^ 64) rfl
  have hB_512 : Pow2PowR3 B 512 9737555242159988746 490720 :=
    p2_sq_le_r3 rfl hB_256 (by decide : 13402469528252401521 * 13402469528252401521 ≤ 9737555242159988746 * 2 ^ 64) rfl
  have hB_1024 : Pow2PowR3 B 1024 10280403058147879881 981503 :=
    p2_sq_le_r3 rfl hB_512 (by decide : 9737555242159988746 * 9737555242159988746 ≤ 10280403058147879881 * 2 ^ 63) rfl
  have hB_2048 : Pow2PowR3 B 2048 11458573568936948544 1963069 :=
    p2_sq_le_r3 rfl hB_1024 (by decide : 10280403058147879881 * 10280403058147879881 ≤ 11458573568936948544 * 2 ^ 63) rfl
  have hB_24 : Pow2PowR3 B 24 12658968767060571381 22942 :=
    p2_mul_le_r3 rfl hB_8 hB_16 (by decide : 12914252075623803487 * 18082096873718428592 ≤ 12658968767060571381 * 2 ^ 64) rfl
  have hB_56 : Pow2PowR3 B 56 12163441383962971249 53616 :=
    p2_mul_le_r3 rfl hB_24 hB_32 (by decide : 12658968767060571381 * 17724657860707623279 ≤ 12163441383962971249 * 2 ^ 64) rfl
  have hB_120 : Pow2PowR3 B 120 11229818654870501585 114964 :=
    p2_mul_le_r3 rfl hB_56 hB_64 (by decide : 12163441383962971249 * 17030837259074509985 ≤ 11229818654870501585 * 2 ^ 64) rfl
  have hB_248 : Pow2PowR3 B 248 9572057440710157120 237660 :=
    p2_mul_le_r3 rfl hB_120 hB_128 (by decide : 11229818654870501585 * 15723610442368598624 ≤ 9572057440710157120 * 2 ^ 64) rfl
  have hB_504 : Pow2PowR3 B 504 13909143820631019995 483051 :=
    p2_mul_le_r3 rfl hB_248 hB_256 (by decide : 9572057440710157120 * 13402469528252401521 ≤ 13909143820631019995 * 2 ^ 63) rfl
  have hB_1016 : Pow2PowR3 B 1016 14684548751080087729 973834 :=
    p2_mul_le_r3 rfl hB_504 hB_512 (by decide : 13909143820631019995 * 9737555242159988746 ≤ 14684548751080087729 * 2 ^ 63) rfl
  have hB_2040 : Pow2PowR3 B 2040 16367449917980828133 1955400 :=
    p2_mul_le_r3 rfl hB_1016 hB_1024 (by decide : 14684548751080087729 * 10280403058147879881 ≤ 16367449917980828133 * 2 ^ 63) rfl
  exact p2_mul_le_r3 rfl hB_2040 hB_2048 (by decide : 16367449917980828133 * 11458573568936948544 ≤ 10166977341457712127 * 2 ^ 64) rfl

private theorem L_931707_pow_977032_upper :
    Pow2PowR3 931707 977032 12729983435285988447 19374009 := by
  have hL_1 : Pow2PowR3 931707 1 931707 0 := by
    dsimp only [Pow2PowR3]
    decide
  have hL_2 : Pow2PowR3 931707 2 868077933849 0 :=
    p2_sq_le_r3 rfl hL_1 (by decide : 931707 * 931707 ≤ 868077933849 * 2 ^ 0) rfl
  have hL_4 : Pow2PowR3 931707 4 11498402393120556946 16 :=
    p2_sq_le_r3 rfl hL_2 (by decide : 868077933849 * 868077933849 ≤ 11498402393120556946 * 2 ^ 16) rfl
  have hL_8 : Pow2PowR3 931707 8 14334590111493111863 95 :=
    p2_sq_le_r3 rfl hL_4 (by decide : 11498402393120556946 * 11498402393120556946 ≤ 14334590111493111863 * 2 ^ 63) rfl
  have hL_16 : Pow2PowR3 931707 16 11139118797520942083 254 :=
    p2_sq_le_r3 rfl hL_8 (by decide : 14334590111493111863 * 14334590111493111863 ≤ 11139118797520942083 * 2 ^ 64) rfl
  have hL_32 : Pow2PowR3 931707 32 13452777041789631476 571 :=
    p2_sq_le_r3 rfl hL_16 (by decide : 11139118797520942083 * 11139118797520942083 ≤ 13452777041789631476 * 2 ^ 63) rfl
  have hL_64 : Pow2PowR3 931707 64 9810794219996382295 1206 :=
    p2_sq_le_r3 rfl hL_32 (by decide : 13452777041789631476 * 13452777041789631476 ≤ 9810794219996382295 * 2 ^ 64) rfl
  have hL_128 : Pow2PowR3 931707 128 10435628406022404601 2475 :=
    p2_sq_le_r3 rfl hL_64 (by decide : 9810794219996382295 * 9810794219996382295 ≤ 10435628406022404601 * 2 ^ 63) rfl
  have hL_256 : Pow2PowR3 931707 256 11807215386458383879 5013 :=
    p2_sq_le_r3 rfl hL_128 (by decide : 10435628406022404601 * 10435628406022404601 ≤ 11807215386458383879 * 2 ^ 63) rfl
  have hL_512 : Pow2PowR3 931707 512 15114898827149484564 10089 :=
    p2_sq_le_r3 rfl hL_256 (by decide : 11807215386458383879 * 11807215386458383879 ≤ 15114898827149484564 * 2 ^ 63) rfl
  have hL_1024 : Pow2PowR3 931707 1024 12384850445264654343 20242 :=
    p2_sq_le_r3 rfl hL_512 (by decide : 15114898827149484564 * 15114898827149484564 ≤ 12384850445264654343 * 2 ^ 64) rfl
  have hL_2048 : Pow2PowR3 931707 2048 16629983040766198120 40547 :=
    p2_sq_le_r3 rfl hL_1024 (by decide : 12384850445264654343 * 12384850445264654343 ≤ 16629983040766198120 * 2 ^ 63) rfl
  have hL_4096 : Pow2PowR3 931707 4096 14992149011831398737 81158 :=
    p2_sq_le_r3 rfl hL_2048 (by decide : 16629983040766198120 * 16629983040766198120 ≤ 14992149011831398737 * 2 ^ 64) rfl
  have hL_8192 : Pow2PowR3 931707 8192 12184509694222592313 162380 :=
    p2_sq_le_r3 rfl hL_4096 (by decide : 14992149011831398737 * 14992149011831398737 ≤ 12184509694222592313 * 2 ^ 64) rfl
  have hL_16384 : Pow2PowR3 931707 16384 16096312270108844139 324823 :=
    p2_sq_le_r3 rfl hL_8192 (by decide : 12184509694222592313 * 12184509694222592313 ≤ 16096312270108844139 * 2 ^ 63) rfl
  have hL_32768 : Pow2PowR3 931707 32768 14045365819657871035 649710 :=
    p2_sq_le_r3 rfl hL_16384 (by decide : 16096312270108844139 * 16096312270108844139 ≤ 14045365819657871035 * 2 ^ 64) rfl
  have hL_65536 : Pow2PowR3 931707 65536 10694152866205136624 1299484 :=
    p2_sq_le_r3 rfl hL_32768 (by decide : 14045365819657871035 * 14045365819657871035 ≤ 10694152866205136624 * 2 ^ 64) rfl
  have hL_131072 : Pow2PowR3 931707 131072 12399467902713229944 2599031 :=
    p2_sq_le_r3 rfl hL_65536 (by decide : 10694152866205136624 * 10694152866205136624 ≤ 12399467902713229944 * 2 ^ 63) rfl
  have hL_262144 : Pow2PowR3 931707 262144 16669261920268825138 5198125 :=
    p2_sq_le_r3 rfl hL_131072 (by decide : 12399467902713229944 * 12399467902713229944 ≤ 16669261920268825138 * 2 ^ 63) rfl
  have hL_524288 : Pow2PowR3 931707 524288 15063053504522716849 10396314 :=
    p2_sq_le_r3 rfl hL_262144 (by decide : 16669261920268825138 * 16669261920268825138 ≤ 15063053504522716849 * 2 ^ 64) rfl
  have hL_136 : Pow2PowR3 931707 136 16218629711395292750 2633 :=
    p2_mul_le_r3 rfl hL_8 hL_128 (by decide : 14334590111493111863 * 10435628406022404601 ≤ 16218629711395292750 * 2 ^ 63) rfl
  have hL_2184 : Pow2PowR3 931707 2184 14621308560862578172 43244 :=
    p2_mul_le_r3 rfl hL_136 hL_2048 (by decide : 16218629711395292750 * 16629983040766198120 ≤ 14621308560862578172 * 2 ^ 64) rfl
  have hL_10376 : Pow2PowR3 931707 10376 9657719280442321195 205688 :=
    p2_mul_le_r3 rfl hL_2184 hL_8192 (by decide : 14621308560862578172 * 12184509694222592313 ≤ 9657719280442321195 * 2 ^ 64) rfl
  have hL_26760 : Pow2PowR3 931707 26760 16854320169878033822 530574 :=
    p2_mul_le_r3 rfl hL_10376 hL_16384 (by decide : 9657719280442321195 * 16096312270108844139 ≤ 16854320169878033822 * 2 ^ 63) rfl
  have hL_59528 : Pow2PowR3 931707 59528 12832892974590442173 1180348 :=
    p2_mul_le_r3 rfl hL_26760 hL_32768 (by decide : 16854320169878033822 * 14045365819657871035 ≤ 12832892974590442173 * 2 ^ 64) rfl
  have hL_190600 : Pow2PowR3 931707 190600 17251938217559909500 3779442 :=
    p2_mul_le_r3 rfl hL_59528 hL_131072 (by decide : 12832892974590442173 * 12399467902713229944 ≤ 17251938217559909500 * 2 ^ 63) rfl
  have hL_452744 : Pow2PowR3 931707 452744 15589584570138802863 8977631 :=
    p2_mul_le_r3 rfl hL_190600 hL_262144 (by decide : 17251938217559909500 * 16669261920268825138 ≤ 15589584570138802863 * 2 ^ 64) rfl
  exact p2_mul_le_r3 rfl hL_452744 hL_524288 (by decide : 15589584570138802863 * 15063053504522716849 ≤ 12729983435285988447 * 2 ^ 64) rfl

private theorem p2_mul_prod_lt_r3 {A pA B pB hi1 e1 hi2 e2 hi3 s : Nat}
    (h1 : Pow2PowR3 A pA hi1 e1) (h2 : Pow2PowR3 B pB hi2 e2)
    (hm : hi1 * hi2 ≤ hi3 * 2 ^ s) (hc : hi3 < 2 ^ 64)
    (ht : 64 + (e1 + e2 + s) < 25 * B) :
    PowBoundR3 (A ^ pA) B pB := by
  dsimp only [Pow2PowR3] at h1 h2
  dsimp only [PowBoundR3]
  have hprod := p2_mul_prod_le_r3 h1 h2 hm rfl
  have h1' := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (a := 2) (n := e1 + e2 + s) (by decide))
  have h2' : 2 ^ 64 * 2 ^ (e1 + e2 + s) = 2 ^ (64 + (e1 + e2 + s)) := by
    rw [← Nat.pow_add 2 64 (e1 + e2 + s)]
  have h3' : 2 ^ (64 + (e1 + e2 + s)) < 2 ^ (25 * B) := pow2_lt_pow2_of_lt_r3 ht
  exact Nat.lt_of_le_of_lt hprod (Nat.lt_trans h1' (h2' ▸ h3'))

set_option exponentiation.threshold 5000 in
private theorem linear_931707_base_lt :
    PowBoundR3 ((2 * r3Cmaster * 5 ^ 239) ^ 4088) 931707 977032 := by
  let B_lin := 2 * r3Cmaster * 5 ^ 239
  have hB_1 : Pow2PowR3 B_lin 1 13604330255294363666 895 := by
    dsimp only [Pow2PowR3, B_lin, r3Cmaster]
    rw [Nat.pow_one]
    decide
  have hB_4088 := B_lin_pow_4088_upper_abstract B_lin hB_1
  have hL_977032 := L_931707_pow_977032_upper
  exact p2_mul_prod_lt_r3 hB_4088 hL_977032
    (by decide : 10166977341457712127 * 12729983435285988447 ≤ 14032335747330375937 * 2 ^ 63)
    (by decide) (by decide)

private theorem linear_931707_step_ind (Bpow e977 e1 e2 : Nat)
    (he : e977 = e1 * 24 + e2) (he1 : 1 ≤ e1) (he1_le : 2 * e1 ≤ 931707)
    (he2 : 1 ≤ e2) (he2_le : 2 * e2 ≤ 931707)
    (hbase : PowBoundR3 Bpow 931707 e977) :
    ∀ L : Nat, 931707 ≤ L → PowBoundR3 Bpow L e977 := by
  dsimp only [PowBoundR3] at hbase ⊢
  apply nat_le_ind_r3 (P := fun L => Bpow * L ^ e977 < 2 ^ (25 * L)) 931707
  · exact hbase
  · intro k hk ih
    have h1 : (k + 1) ^ e1 ≤ 2 * k ^ e1 :=
      pow_add_one_le_two_mul_pow_r3 he1 (Nat.le_trans he1_le hk)
    have h2 : (k + 1) ^ e2 ≤ 2 * k ^ e2 :=
      pow_add_one_le_two_mul_pow_r3 he2 (Nat.le_trans he2_le hk)
    have h24 : (k + 1) ^ (e1 * 24) ≤ 2 ^ 24 * k ^ (e1 * 24) := by
      have hp := Nat.pow_le_pow_left h1 24
      rwa [Nat.mul_pow 2 (k ^ e1) 24, ← Nat.pow_mul (k + 1) e1 24, ← Nat.pow_mul k e1 24] at hp
    have hstep_L : (k + 1) ^ e977 ≤ 2 ^ 25 * k ^ e977 := by
      rw [he, Nat.pow_add (k + 1), Nat.pow_add k]
      have hm := Nat.mul_le_mul h24 h2
      have hR : 2 ^ 24 * k ^ (e1 * 24) * (2 * k ^ e2) =
          2 ^ 25 * (k ^ (e1 * 24) * k ^ e2) := by
        rw [Nat.pow_succ 2 24]; ac_rfl
      exact Nat.le_trans hm (Nat.le_of_eq hR)
    have hmul := Nat.mul_le_mul_left Bpow hstep_L
    have ha : Bpow * (2 ^ 25 * k ^ e977) = 2 ^ 25 * (Bpow * k ^ e977) := by ac_rfl
    have hpow : 2 ^ (25 * (k + 1)) = 2 ^ 25 * 2 ^ (25 * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add 2 (25 * k) 25, Nat.mul_comm (2 ^ (25 * k)) (2 ^ 25)]
    rw [ha] at hmul
    rw [hpow]
    exact Nat.lt_of_le_of_lt hmul (Nat.mul_lt_mul_of_pos_left ih (Nat.pow_pos (by decide)))

set_option exponentiation.threshold 5000 in
private theorem linear_931707_all_ge :
    ∀ L : Nat, 931707 ≤ L → PowBoundR3 ((2 * r3Cmaster * 5 ^ 239) ^ 4088) L 977032 :=
  linear_931707_step_ind ((2 * r3Cmaster * 5 ^ 239) ^ 4088) 977032 39081 39088
    (by decide) (by decide) (by decide) (by decide) (by decide) linear_931707_base_lt

set_option exponentiation.threshold 7000 in
private theorem sublinear_931707_alg (C_master pow5_239 L P R e977 e_rhs : Nat)
    (hpow5 : pow5_239 = 5 ^ 239)
    (he_rhs : 25 * 239 * 4088 = e_rhs)
    (he977 : e977 * 25 = e_rhs)
    (hL1 : 1 ≤ L)
    (h2L : 2 ^ (L - 1) ≤ C_master * R ^ 239)
    (h85 : 5 ^ P * (3 * R) ≤ 8 ^ P * (5 * L))
    (hP : 4088 * P < 25 * L) :
    PowGe25R3 ((2 * C_master * pow5_239) ^ 4088) L e977 := by
  dsimp only [PowGe25R3]
  let B_lin := 2 * C_master * pow5_239
  let C1 := B_lin ^ 25
  have h2L_full : 2 ^ L ≤ 2 * C_master * R ^ 239 := by
    have hsp : 2 ^ L = 2 * 2 ^ (L - 1) := by
      have h : L = (L - 1) + 1 := by omega
      conv => lhs; rw [h, Nat.pow_succ, Nat.mul_comm]
    rw [hsp, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 h2L
  have hstep2 : 5 ^ (239 * P) * 2 ^ L ≤ B_lin * L ^ 239 * 8 ^ (239 * P) := by
    have h3E_pos : 1 ≤ 3 ^ 239 := Nat.pow_pos (by decide)
    have hmul := Nat.mul_le_mul_left ((5 ^ P * 3) ^ 239) h2L_full
    have hL_le : 5 ^ (239 * P) * 2 ^ L ≤ (5 ^ P * 3) ^ 239 * 2 ^ L := by
      rw [Nat.mul_pow (5 ^ P) 3 239, ← Nat.pow_mul 5 P 239, Nat.mul_comm P 239]
      have h1 : 5 ^ (239 * P) * 1 ≤ 5 ^ (239 * P) * 3 ^ 239 := Nat.mul_le_mul_left _ h3E_pos
      rw [Nat.mul_one] at h1
      exact Nat.mul_le_mul_right (2 ^ L) h1
    have hR_le : (5 ^ P * 3) ^ 239 * (2 * C_master * R ^ 239) ≤ B_lin * L ^ 239 * 8 ^ (239 * P) := by
      have hpow := Nat.pow_le_pow_left h85 239
      rw [Nat.mul_pow (8 ^ P) (5 * L) 239, Nat.mul_pow 5 L 239, ← Nat.pow_mul 8 P 239, Nat.mul_comm P 239,
          ← hpow5] at hpow
      have hL_eq : (5 ^ P * 3) ^ 239 * (2 * C_master * R ^ 239) = 2 * C_master * (5 ^ P * (3 * R)) ^ 239 := by
        rw [Nat.mul_pow (5 ^ P) 3 239, Nat.mul_pow (5 ^ P) (3 * R) 239, Nat.mul_pow 3 R 239]
        ac_rfl
      have hR_eq : 2 * C_master * (8 ^ (239 * P) * (pow5_239 * L ^ 239)) = B_lin * L ^ 239 * 8 ^ (239 * P) := by
        dsimp only [B_lin]
        ac_rfl
      rw [hL_eq, ← hR_eq]
      exact Nat.mul_le_mul_left (2 * C_master) hpow
    exact Nat.le_trans hL_le (Nat.le_trans hmul hR_le)
  have hstep3 : 2 ^ (25 * L) ≤ C1 * L ^ (25 * 239) * 2 ^ (17 * 239 * P) := by
    have hp25 := Nat.pow_le_pow_left hstep2 25
    rw [Nat.mul_pow (5 ^ (239 * P)) (2 ^ L) 25, ← Nat.pow_mul 5 (239 * P) 25, ← Nat.pow_mul 2 L 25,
        Nat.mul_pow (B_lin * L ^ 239) (8 ^ (239 * P)) 25,
        Nat.mul_pow B_lin (L ^ 239) 25, ← Nat.pow_mul L 239 25, ← Nat.pow_mul 8 (239 * P) 25] at hp25
    have h825 : 8 ^ (239 * P * 25) ≤ 5 ^ (239 * P * 25) * 2 ^ (17 * 239 * P) := by
      have h1 : 8 ^ (239 * P * 25) = (8 ^ 25) ^ (239 * P) := by
        rw [← Nat.pow_mul 8 25 (239 * P), Nat.mul_comm 25 (239 * P)]
      have h2 : (5 ^ 25 * 2 ^ 17) ^ (239 * P) = 5 ^ (239 * P * 25) * 2 ^ (17 * 239 * P) := by
        rw [Nat.mul_pow (5 ^ 25) (2 ^ 17) (239 * P), ← Nat.pow_mul 5 25 (239 * P),
            ← Nat.pow_mul 2 17 (239 * P), Nat.mul_comm 25 (239 * P), Nat.mul_assoc 17 239 P]
      rw [h1, ← h2]
      exact Nat.pow_le_pow_left pow8_25_le_pow5_25_mul_pow2_17_r3 (239 * P)
    have hcomb := Nat.le_trans hp25 (Nat.mul_le_mul_left _ h825)
    have hR_re : B_lin ^ 25 * L ^ (239 * 25) * (5 ^ (239 * P * 25) * 2 ^ (17 * 239 * P)) =
        5 ^ (239 * P * 25) * (C1 * L ^ (25 * 239) * 2 ^ (17 * 239 * P)) := by
      dsimp only [C1]
      rw [Nat.mul_comm 239 25]
      ac_rfl
    have hL_re : 5 ^ (239 * P * 25) * 2 ^ (L * 25) = 5 ^ (239 * P * 25) * 2 ^ (25 * L) := by
      rw [Nat.mul_comm L 25]
    rw [hL_re, hR_re] at hcomb
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))
  have hstep4 := Nat.pow_le_pow_left hstep3 4088
  rw [← Nat.pow_mul 2 (25 * L) 4088, Nat.mul_pow (C1 * L ^ (25 * 239)) (2 ^ (17 * 239 * P)) 4088,
      Nat.mul_pow C1 (L ^ (25 * 239)) 4088, ← Nat.pow_mul L (25 * 239) 4088,
      ← Nat.pow_mul 2 (17 * 239 * P) 4088, he_rhs] at hstep4
  have hexp_le : 17 * 239 * P * 4088 ≤ 17 * 239 * (25 * L) := by
    have h1 : 17 * 239 * P * 4088 = 17 * 239 * (4088 * P) := by ac_rfl
    rw [h1]
    exact Nat.mul_le_mul_left (17 * 239) (Nat.le_of_lt hP)
  have h2_le : 2 ^ (17 * 239 * P * 4088) ≤ 2 ^ (17 * 239 * (25 * L)) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hexp_le
  have hL_split : 25 * L * 4088 = 625 * L + 17 * 239 * (25 * L) := by
    rw [show (4088 : Nat) = 25 + 17 * 239 from rfl, Nat.mul_add]
    have h625 : 25 * L * 25 = 625 * L := by
      rw [Nat.mul_assoc, Nat.mul_comm L 25, ← Nat.mul_assoc, show (25 * 25 : Nat) = 625 from rfl]
    rw [h625, Nat.mul_comm (25 * L) (17 * 239)]
  rw [hL_split, Nat.pow_add 2 (625 * L) (17 * 239 * (25 * L))] at hstep4
  have hcomb := Nat.le_trans hstep4 (Nat.mul_le_mul_left _ h2_le)
  rw [Nat.mul_comm (2 ^ (625 * L)), Nat.mul_comm (C1 ^ 4088 * L ^ e_rhs)] at hcomb
  have hcancel : 2 ^ (625 * L) ≤ C1 ^ 4088 * L ^ e_rhs :=
    Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))
  have h25th_eq : (2 ^ (25 * L)) ^ 25 = 2 ^ (625 * L) := by
    rw [← Nat.pow_mul 2 (25 * L) 25, Nat.mul_assoc, Nat.mul_comm L 25, ← Nat.mul_assoc,
        show (25 * 25 : Nat) = 625 from rfl]
  have hRHS_eq : (B_lin ^ 4088 * L ^ e977) ^ 25 = C1 ^ 4088 * L ^ e_rhs := by
    dsimp only [C1]
    rw [Nat.mul_pow (B_lin ^ 4088) (L ^ e977) 25,
        ← Nat.pow_mul B_lin 4088 25, ← Nat.pow_mul B_lin 25 4088, Nat.mul_comm 4088 25,
        ← Nat.pow_mul L e977 25, he977]
  have hpow25 : (2 ^ (25 * L)) ^ 25 ≤ (B_lin ^ 4088 * L ^ e977) ^ 25 := by
    rw [h25th_eq, hRHS_eq]; exact hcancel
  exact le_of_pow_le_pow_r3 (by decide : 1 ≤ 25) hpow25

set_option exponentiation.threshold 5000 in
/-- **Explicit Linear Frontier (`4088 * P_exp < 25 * L₂`, `2^{931706} ≤ blockX b0`)**:
    Under `Log23IrrationalityMeasure 14 458`, no rotated closed `ValidChain` of arbitrary block
    count `m` satisfies `2 ^ 931706 ≤ blockX b0` and `4088 * expansiveBlockCount (b0 :: bs) < 25 * len2 (blockX b0)`.
    Proves `C₁^K · L^(25·E·K) < 2^(625·L)` directly at `L ≥ 931,707` without `2^(L-1)` weakening. -/
theorem no_cycle_sublinear_peaks_ge_2pow931706_of_log23
    (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hxm : 2 ^ 931706 ≤ blockX b0)
    (hP : 4088 * expansiveBlockCount (b0 :: bs) < 25 * len2 (blockX b0)) : False := by
  let L := len2 (blockX b0)
  let P := expansiveBlockCount (b0 :: bs)
  let R := expSumR (b0 :: bs) + L
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := blockX_pos_of_pos_r3 hb0
  have hL931707 : 931707 ≤ L := by
    have hlt := (pow2_len2_bounds hx0_pos).2.2
    have hpow : 2 ^ 931706 < 2 ^ L := Nat.lt_of_le_of_lt hxm hlt
    exact lt_of_pow2_lt_pow2_r3 hpow
  have hpow2_lo : 2 ^ (L - 1) ≤ blockX b0 := (pow2_len2_bounds hx0_pos).2.1
  have hmaster := (cycle_xmin_poly_bound_explicit_of_log23 hlog).2 b0 bs hpos hcyc hmin
  have hExp14 : 14 ^ 2 + 3 * 14 + 1 = 239 := by decide
  rw [hExp14] at hmaster
  have h2L : 2 ^ (L - 1) ≤ r3Cmaster * R ^ 239 := Nat.le_trans hpow2_lo hmaster
  have h85_raw := cycle_expSumR_sharp_pow85_bound b0 bs hpos hcyc
  have h85 : 5 ^ P * (3 * R) ≤ 8 ^ P * (5 * L) := by
    have hle : 3 * R ≤ 3 * expSumR (b0 :: bs) + 5 * L := by
      dsimp only [R]; rw [Nat.mul_add]; omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ hle) h85_raw
  have h25L := sublinear_931707_alg r3Cmaster (5 ^ 239) L P R 977032 24425800 rfl (by decide) (by decide)
    (Nat.le_trans (by decide : 1 ≤ 931707) hL931707) h2L h85 hP
  have hdom := linear_931707_all_ge L hL931707
  exact powBound_not_powGe25_r3 hdom h25L

/-! ## Section 5: Public `iterT` Corollaries -/

private theorem two_le_pow2_of_pos_r3 {e : Nat} (he : 1 ≤ e) : 2 ≤ 2 ^ e := by
  have h : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  simpa using h

private theorem iterT_min_cycle_with_block_min
    {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    ∃ (b0 : Block) (rest : List Block),
      n = blockX b0 ∧
      (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
      sumRE (b0 :: rest) = k ∧
      ValidChain (b0 :: rest) b0.r b0.u ∧
      (∀ b ∈ b0 :: rest, blockX b0 ≤ blockX b) := by
  rcases iterT_min_cycle_to_validChain hn hk hcyc hmin with
    ⟨b0, rest, hn_eq, hpos, _, hsumRE, hvc, _⟩
  have hn_blockX : n = blockX b0 := hn_eq
  have hmin_blocks : ∀ b ∈ b0 :: rest, blockX b0 ≤ blockX b := by
    intro b hb
    rcases validChain_mem_blockX_is_iterT_r3 b0 rest hpos hvc b hb with ⟨j, hj, hiter⟩
    rw [← hn_blockX] at hiter ⊢
    rw [← hiter]
    exact hmin j (by omega)
  exact ⟨b0, rest, hn_blockX, hpos, hsumRE, hvc, hmin_blocks⟩

/-- **Public `iterT` Corollary 1 (`P_exp ≥ 4` for `1,252,079,937,961,456,250 ≤ n`)**:
    Under `Log23IrrationalityMeasure 14 458`, any minimal nontrivial `iterT` cycle with
    `1252079937961456250 ≤ n` has `4 ≤ expansiveBlockCount (b0 :: rest)`. -/
theorem iterT_cycle_ge_1252P_expansiveBlockCount_ge_4
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hn : 1252079937961456250 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    ∃ (b0 : Block) (rest : List Block),
      n = blockX b0 ∧
      (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
      sumRE (b0 :: rest) = k ∧
      ValidChain (b0 :: rest) b0.r b0.u ∧
      4 ≤ expansiveBlockCount (b0 :: rest) := by
  rcases iterT_cycle_ge_984G_expansiveBlockCount_ge_three hlog (by omega) hk hcyc hmin with
    ⟨b0, rest, hn_eq, hpos, hsumRE, hvc, hP3_ge⟩
  have hmin_blocks : ∀ b ∈ b0 :: rest, blockX b0 ≤ blockX b := by
    intro b hb
    rcases validChain_mem_blockX_is_iterT_r3 b0 rest hpos hvc b hb with ⟨j, hj, hiter⟩
    rw [← hn_eq] at hiter ⊢
    rw [← hiter]
    exact hmin j (by omega)
  have hP4 : 4 ≤ expansiveBlockCount (b0 :: rest) := by
    rcases Nat.lt_or_ge (expansiveBlockCount (b0 :: rest)) 4 with hlt4 | hok
    · exfalso
      have hP3 : expansiveBlockCount (b0 :: rest) = 3 := by omega
      exact no_cycle_expansiveBlockCount_eq_3_min_of_log23 hlog b0 rest hpos hvc hmin_blocks hP3 (by omega)
    · exact hok
  exact ⟨b0, rest, hn_eq, hpos, hsumRE, hvc, hP4⟩

/-- **Public `iterT` Corollary 2 (`P_exp ≥ 6` for `216,903,977,904,651,231,344 ≤ n < 2^{68}`)**:
    Under `Log23IrrationalityMeasure 14 458`, any minimal nontrivial `iterT` cycle with
    `216903977904651231344 ≤ n` has `6 ≤ expansiveBlockCount (b0 :: rest)`.
    Combined with Barina (`< 2^{68}`), every nontrivial Collatz cycle has `6 ≤ P_exp`. -/
theorem iterT_cycle_ge_216P_expansiveBlockCount_ge_6
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hn : 216903977904651231344 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    ∃ (b0 : Block) (rest : List Block),
      n = blockX b0 ∧
      (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
      sumRE (b0 :: rest) = k ∧
      ValidChain (b0 :: rest) b0.r b0.u ∧
      6 ≤ expansiveBlockCount (b0 :: rest) := by
  rcases iterT_cycle_ge_1252P_expansiveBlockCount_ge_4 hlog (by omega) hk hcyc hmin with
    ⟨b0, rest, hn_eq, hpos, hsumRE, hvc, hP4_ge⟩
  have hmin_blocks : ∀ b ∈ b0 :: rest, blockX b0 ≤ blockX b := by
    intro b hb
    rcases validChain_mem_blockX_is_iterT_r3 b0 rest hpos hvc b hb with ⟨j, hj, hiter⟩
    rw [← hn_eq] at hiter ⊢
    rw [← hiter]
    exact hmin j (by omega)
  have hP6 : 6 ≤ expansiveBlockCount (b0 :: rest) := by
    rcases Nat.lt_or_ge (expansiveBlockCount (b0 :: rest)) 6 with hlt6 | hok
    · exfalso
      have h4_or_5 : expansiveBlockCount (b0 :: rest) = 4 ∨ expansiveBlockCount (b0 :: rest) = 5 := by omega
      rcases h4_or_5 with hP4 | hP5
      · exact no_cycle_expansiveBlockCount_eq_4_min_of_log23 hlog b0 rest hpos hvc hmin_blocks hP4 (by omega)
      · exact no_cycle_expansiveBlockCount_eq_5_min_of_log23 hlog b0 rest hpos hvc hmin_blocks hP5 (by omega)
    · exact hok
  exact ⟨b0, rest, hn_eq, hpos, hsumRE, hvc, hP6⟩

/-- **Public `iterT` Corollary 3 (`P_exp > log₂(len2 n)` for `2^{975} ≤ n`)**:
    Under `Log23IrrationalityMeasure 14 458`, any minimal nontrivial `iterT` cycle with
    `2 ^ 975 ≤ n` satisfies `len2 n < 2 ^ expansiveBlockCount (b0 :: rest)`. -/
theorem iterT_cycle_ge_2pow975_expansiveBlockCount_gt_log2
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hn : 2 ^ 975 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    ∃ (b0 : Block) (rest : List Block),
      n = blockX b0 ∧
      (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
      sumRE (b0 :: rest) = k ∧
      ValidChain (b0 :: rest) b0.r b0.u ∧
      len2 n < 2 ^ expansiveBlockCount (b0 :: rest) := by
  have hn2 : 2 ≤ n :=
    Nat.le_trans (two_le_pow2_of_pos_r3 (by decide : 1 ≤ 975)) hn
  rcases iterT_min_cycle_with_block_min hn2 hk hcyc hmin with
    ⟨b0, rest, hn_eq, hpos, hsumRE, hvc, hmin_blocks⟩
  have hgt : len2 n < 2 ^ expansiveBlockCount (b0 :: rest) := by
    rcases Nat.lt_or_ge (len2 n) (2 ^ expansiveBlockCount (b0 :: rest)) with hok | hbad
    · exact hok
    · exfalso
      rw [hn_eq] at hbad
      exact no_cycle_log2_peaks_ge_2pow975_of_log23 hlog b0 rest hpos hvc hmin_blocks (hn_eq ▸ hn) hbad
  exact ⟨b0, rest, hn_eq, hpos, hsumRE, hvc, hgt⟩

/-- **Public `iterT` Corollary 4 (`P_exp > (4/9) · log₂(len2 n)` for `1,252,079,937,961,456,250 ≤ n`)**:
    Under `Log23IrrationalityMeasure 14 458`, any minimal nontrivial `iterT` cycle with
    `1252079937961456250 ≤ n` satisfies `(len2 n) ^ 4 < 2 ^ (9 * expansiveBlockCount (b0 :: rest))`. -/
theorem iterT_cycle_ge_1252P_expansiveBlockCount_gt_4_9_log2
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hn : 1252079937961456250 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    ∃ (b0 : Block) (rest : List Block),
      n = blockX b0 ∧
      (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
      sumRE (b0 :: rest) = k ∧
      ValidChain (b0 :: rest) b0.r b0.u ∧
      (len2 n) ^ 4 < 2 ^ (9 * expansiveBlockCount (b0 :: rest)) := by
  rcases iterT_min_cycle_with_block_min (by omega : 2 ≤ n) hk hcyc hmin with
    ⟨b0, rest, hn_eq, hpos, hsumRE, hvc, hmin_blocks⟩
  have hgt : (len2 n) ^ 4 < 2 ^ (9 * expansiveBlockCount (b0 :: rest)) := by
    rcases Nat.lt_or_ge ((len2 n) ^ 4) (2 ^ (9 * expansiveBlockCount (b0 :: rest))) with hok | hbad
    · exact hok
    · exfalso
      rw [hn_eq] at hbad
      exact no_cycle_4_9_log2_peaks_ge_1252P_of_log23 hlog b0 rest hpos hvc hmin_blocks (by omega) hbad
  exact ⟨b0, rest, hn_eq, hpos, hsumRE, hvc, hgt⟩

/-- **Public `iterT` Corollary 5 (`25 * len2 n ≤ 4088 * P_exp` for `2^{931706} ≤ n`)**:
    Under `Log23IrrationalityMeasure 14 458`, any minimal nontrivial `iterT` cycle with
    `2 ^ 931706 ≤ n` satisfies `25 * len2 n ≤ 4088 * expansiveBlockCount (b0 :: rest)`. -/
theorem iterT_cycle_ge_2pow931706_expansiveBlockCount_linear
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hn : 2 ^ 931706 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    ∃ (b0 : Block) (rest : List Block),
      n = blockX b0 ∧
      (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
      sumRE (b0 :: rest) = k ∧
      ValidChain (b0 :: rest) b0.r b0.u ∧
      25 * len2 n ≤ 4088 * expansiveBlockCount (b0 :: rest) := by
  have hn2 : 2 ≤ n :=
    Nat.le_trans (two_le_pow2_of_pos_r3 (by decide : 1 ≤ 931706)) hn
  rcases iterT_min_cycle_with_block_min hn2 hk hcyc hmin with
    ⟨b0, rest, hn_eq, hpos, hsumRE, hvc, hmin_blocks⟩
  have hlin : 25 * len2 n ≤ 4088 * expansiveBlockCount (b0 :: rest) := by
    rcases Nat.lt_or_ge (4088 * expansiveBlockCount (b0 :: rest)) (25 * len2 n) with hbad | hok
    · exfalso
      rw [hn_eq] at hbad
      exact no_cycle_sublinear_peaks_ge_2pow931706_of_log23 hlog b0 rest hpos hvc hmin_blocks (hn_eq ▸ hn) hbad
    · exact hok
  exact ⟨b0, rest, hn_eq, hpos, hsumRE, hvc, hlin⟩

end CollatzResearch
