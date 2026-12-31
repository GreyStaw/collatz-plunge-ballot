import CollatzResearch.Core
import CollatzResearch.BlockCircuit
import CollatzResearch.BlockCircuitAdvanced
import CollatzResearch.BlockCircuitGeneral
import CollatzResearch.BlockCircuitExact
import CollatzResearch.Half1Reduction
import CollatzResearch.WaveCocycleLTE
import CollatzResearch.WaveCyclotomicRepulsion
import CollatzResearch.FiniteFieldLoopAndCarry

namespace CollatzResearch

/-!
# Round 10 综合模块：波浪和 (2,3)-adic 头尾对偶锁、等 r 商约简定理与 E_K 汉明权/游程天花板

本模块全部在纯 Lean 4 内核中（零 Mathlib、零 `sorry`、**零穷举法**）形式化以下综合结构性定理：
1. **波浪和的精确 $(2, 3)$-adic 头尾对偶锁（覆盖任意块数 `m ≥ 1`）**：
   - `waveSum_odd`：`waveSum (b0 :: rest) % 2 = 1`（恒为奇数）；
   - `waveSum_not_dvd3`：`waveSum (b0 :: rest) % 3 ≠ 0`（恒不被 3 整除）；
   - `waveSum_head_2adic_lock`：`waveSum (b0 :: rest) % 2^(b0.r) = 3^(sumR (b0 :: rest)) % 2^(b0.r)`（2-adic 首块锁）；
   - `waveSum_tail_3adic_lock`：`3^(b_last.r) ∣ (waveSum (pref ++ [b_last]) + 2^(sumRE pref + b_last.r))`（3-adic 尾块锁）。
2. **纯初等 Euclid 互素整除引理与等奇数游程商约简定理（覆盖任意 `m ≥ 1`）**：
   - `euclid_coprime_dvd`：对称强归纳证明无依赖版 Euclid 互素整除引理；
   - `constant_r_coprime_dvd_blockX`：若闭合循环满足 `∀ b, b.r = r` 且 `(3^r - 2^r)` 与 `2^k - 3^S` 互素，则 `(3^r - 2^r) ∣ blockX b0`；
   - `constant_r_reduced_transition`：令 `v = blockX b / (3^r - 2^r)`，则每个块跃迁约化为常偏移 `+1` 方程 `2^(r + b.e) * v' = 3^r * v + 1`。
3. **块起点精确汉明权公式与半壁 I 选票轨道汉明权/下步游程天花板**：
   - `hammingWeight_blockX`：`s₂(2^r * u - 1) = s₂(u - 1) + r`（对一切 `r, u ≥ 1`）；
   - `pow2_hammingWeight_le_succ`：`2^(s₂(n)) ≤ n + 1`（对一切 `n : Nat`）；
   - `inEK_hammingWeight_ceiling` 与 `inEK_next_odd_run_ceiling`：
     对一切 `K ≥ 1` 与 `n ∈ E_K`，精确给出 `T^K(n)` 的汉明权与后续奇数游程长 `r` 的指数天花板！
-/

/-! ## 第一节：波浪和的精确 (2, 3)-adic 头尾对偶锁 -/

private theorem pow3_odd_r10 (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem pow2_not_dvd3_r10 (k : Nat) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem pow2_le_pow3_r10 (r : Nat) : 2 ^ r ≤ 3 ^ r :=
  Nat.pow_le_pow_left (by decide) r

/-- **1a. 波浪和恒奇定理**：对任意非空块表（`∀ b, 1 ≤ b.r ∧ 1 ≤ b.e`），`waveSum` 恒为奇数。 -/
theorem waveSum_odd (b0 : Block) (rest : List Block)
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) :
    waveSum (b0 :: rest) % 2 = 1 := by
  have hb0 := hall b0 (List.mem_cons_self _ _)
  have h2r_even : 2 ^ b0.r % 2 = 0 := by
    have : b0.r = (b0.r - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have h3r_odd := pow3_odd_r10 b0.r
  have hle := pow2_le_pow3_r10 b0.r
  have hdiff_odd : (3 ^ b0.r - 2 ^ b0.r) % 2 = 1 := by omega
  have h3rem_odd := pow3_odd_r10 (sumR rest)
  have hfirst_odd : (3 ^ sumR rest * (3 ^ b0.r - 2 ^ b0.r)) % 2 = 1 := by
    rw [Nat.mul_mod, h3rem_odd, hdiff_odd]
  have h2re_even : 2 ^ (b0.r + b0.e) % 2 = 0 := by
    have : b0.r + b0.e = (b0.r + b0.e - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have hsec_even : (2 ^ (b0.r + b0.e) * waveSum rest) % 2 = 0 := by
    rw [Nat.mul_mod, h2re_even]; simp
  change (3 ^ sumR rest * (3 ^ b0.r - 2 ^ b0.r) + 2 ^ (b0.r + b0.e) * waveSum rest) % 2 = 1
  omega

/-- **1b. 波浪和恒不被 3 整除定理**：对任意非空块表（`∀ b, 1 ≤ b.r ∧ 1 ≤ b.e`），`3 ∤ waveSum`。 -/
theorem waveSum_not_dvd3 :
    ∀ (rest : List Block) (b0 : Block),
      (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) →
      waveSum (b0 :: rest) % 3 ≠ 0 := by
  intro rest
  induction rest with
  | nil =>
    intro b0 hall
    have hb0 := hall b0 (List.mem_cons_self _ _)
    have h3r_div3 : 3 ^ b0.r % 3 = 0 := by
      have : b0.r = (b0.r - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have h2r_n3 := pow2_not_dvd3_r10 b0.r
    have hle := pow2_le_pow3_r10 b0.r
    change (3 ^ 0 * (3 ^ b0.r - 2 ^ b0.r) + 2 ^ (b0.r + b0.e) * 0) % 3 ≠ 0
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.add_zero]
    omega
  | cons b1 rs ih =>
    intro b0 hall
    have hb1 := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
    have hall_tail : ∀ b ∈ b1 :: rs, 1 ≤ b.r ∧ 1 ≤ b.e :=
      fun b hb => hall b (List.mem_cons_of_mem _ hb)
    have htail_n3 := ih b1 hall_tail
    have hS_tail : 1 ≤ sumR (b1 :: rs) := by
      change 1 ≤ b1.r + sumR rs; omega
    have h3tail_div3 : 3 ^ sumR (b1 :: rs) % 3 = 0 := by
      have : sumR (b1 :: rs) = (sumR (b1 :: rs) - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hfirst_div3 : (3 ^ sumR (b1 :: rs) * (3 ^ b0.r - 2 ^ b0.r)) % 3 = 0 := by
      rw [Nat.mul_mod, h3tail_div3]; simp
    have h2re_n3 := pow2_not_dvd3_r10 (b0.r + b0.e)
    have hsec_n3 : (2 ^ (b0.r + b0.e) * waveSum (b1 :: rs)) % 3 ≠ 0 := by
      rw [Nat.mul_mod]
      have h1 : 2 ^ (b0.r + b0.e) % 3 = 1 ∨ 2 ^ (b0.r + b0.e) % 3 = 2 := by omega
      have h2 : waveSum (b1 :: rs) % 3 = 1 ∨ waveSum (b1 :: rs) % 3 = 2 := by omega
      rcases h1 with a | a <;> rcases h2 with b | b <;> rw [a, b] <;> decide
    change (3 ^ sumR (b1 :: rs) * (3 ^ b0.r - 2 ^ b0.r) +
        2 ^ (b0.r + b0.e) * waveSum (b1 :: rs)) % 3 ≠ 0
    omega

/-- **1c. 2-adic 首块精确同余锁**：
    对任意非空块表 `b0 :: rest`，`waveSum (b0 :: rest) ≡ 3^(sumR (b0 :: rest)) (mod 2^(b0.r))`！ -/
theorem waveSum_head_2adic_lock (b0 : Block) (rest : List Block) :
    waveSum (b0 :: rest) % 2 ^ b0.r = 3 ^ sumR (b0 :: rest) % 2 ^ b0.r := by
  have hle := pow2_le_pow3_r10 b0.r
  have hsplit : 3 ^ sumR (b0 :: rest) =
      3 ^ sumR rest * (3 ^ b0.r - 2 ^ b0.r) + 2 ^ b0.r * 3 ^ sumR rest := by
    change 3 ^ (b0.r + sumR rest) = _
    rw [Nat.pow_add, Nat.mul_sub_left_distrib]
    have hmul_le : 3 ^ sumR rest * 2 ^ b0.r ≤ 3 ^ sumR rest * 3 ^ b0.r :=
      Nat.mul_le_mul_left _ hle
    have h1 : 3 ^ b0.r * 3 ^ sumR rest = 3 ^ sumR rest * 3 ^ b0.r := by ac_rfl
    have h2 : 2 ^ b0.r * 3 ^ sumR rest = 3 ^ sumR rest * 2 ^ b0.r := by ac_rfl
    omega
  have hws : waveSum (b0 :: rest) =
      3 ^ sumR rest * (3 ^ b0.r - 2 ^ b0.r) + 2 ^ b0.r * (2 ^ b0.e * waveSum rest) := by
    change 3 ^ sumR rest * (3 ^ b0.r - 2 ^ b0.r) + 2 ^ (b0.r + b0.e) * waveSum rest = _
    rw [Nat.pow_add, Nat.mul_assoc]
  rw [hws, hsplit, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]

/-- **1d. 3-adic 尾块精确整除锁**：
    对任意以 `b_last` 结尾的非空块表 `pref ++ [b_last]`，
      `3^(b_last.r) ∣ (waveSum (pref ++ [b_last]) + 2^(sumRE pref + b_last.r))`！ -/
theorem waveSum_tail_3adic_lock (pref : List Block) (b_last : Block) :
    3 ^ b_last.r ∣ (waveSum (pref ++ [b_last]) + 2 ^ (sumRE pref + b_last.r)) := by
  rw [waveSum_append]
  have hsr : sumR [b_last] = b_last.r := by simp [sumR]
  have hws : waveSum [b_last] = 3 ^ b_last.r - 2 ^ b_last.r := by simp [waveSum, sumR]
  rw [hsr, hws]
  have hle := pow2_le_pow3_r10 b_last.r
  have hsum :
      3 ^ b_last.r * waveSum pref + 2 ^ sumRE pref * (3 ^ b_last.r - 2 ^ b_last.r) +
        2 ^ (sumRE pref + b_last.r) =
      3 ^ b_last.r * (waveSum pref + 2 ^ sumRE pref) := by
    rw [Nat.pow_add, Nat.mul_sub_left_distrib, Nat.mul_add]
    have hml : 2 ^ sumRE pref * 2 ^ b_last.r ≤ 2 ^ sumRE pref * 3 ^ b_last.r :=
      Nat.mul_le_mul_left _ hle
    have hc : 3 ^ b_last.r * 2 ^ sumRE pref = 2 ^ sumRE pref * 3 ^ b_last.r := by ac_rfl
    omega
  exact ⟨waveSum pref + 2 ^ sumRE pref, hsum⟩

/-! ## 第二节：无依赖 Euclid 互素整除引理与等 r 商约简定理 -/

private theorem euclid_symm :
    ∀ (s a b c q : Nat), a + b = s →
      (∀ d : Nat, d ∣ a → d ∣ b → d = 1) →
      a * q = b * c → a ∣ c ∧ b ∣ q := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
    intro a b c q hsum hcop heq
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := hcop b (Nat.dvd_zero b) (Nat.dvd_refl b)
      subst hb1
      simp at heq
      exact ⟨by rw [← heq]; exact Nat.dvd_refl 0, Nat.one_dvd q⟩
    · by_cases hb0 : b = 0
      · subst hb0
        have ha1 : a = 1 := hcop a (Nat.dvd_refl a) (Nat.dvd_zero a)
        subst ha1
        simp at heq
        exact ⟨Nat.one_dvd c, by rw [heq]; exact Nat.dvd_refl 0⟩
      · by_cases hab : a = b
        · subst hab
          have ha1 : a = 1 := hcop a (Nat.dvd_refl a) (Nat.dvd_refl a)
          subst ha1
          exact ⟨Nat.one_dvd c, Nat.one_dvd q⟩
        · by_cases hlt : a < b
          · -- a < b: 设 b' = b - a，则 a * (q - c) = b' * c
            have hle_cq : c ≤ q := by
              by_cases hbad : q < c
              · have h1 : a * q ≤ b * q := Nat.mul_le_mul_right q (Nat.le_of_lt hlt)
                have h2 : b * q < b * c := Nat.mul_lt_mul_of_pos_left hbad (by omega : 0 < b)
                omega
              · omega
            have hcop' : ∀ d : Nat, d ∣ a → d ∣ (b - a) → d = 1 := by
              intro d hda hdb'
              have hdb : d ∣ b := by
                have h := Nat.dvd_add hdb' hda
                rwa [Nat.sub_add_cancel (Nat.le_of_lt hlt)] at h
              exact hcop d hda hdb
            have heq' : a * (q - c) = (b - a) * c := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
              have h1 : a * c ≤ a * q := Nat.mul_le_mul_left a hle_cq
              have h2 : a * c ≤ b * c := Nat.mul_le_mul_right c (Nat.le_of_lt hlt)
              omega
            have hrec := ih (a + (b - a)) (by omega) a (b - a) c (q - c) rfl hcop' heq'
            rcases hrec.1 with ⟨t, ht⟩
            refine ⟨⟨t, ht⟩, ⟨t, ?_⟩⟩
            have hsub : a * (q - c) = a * ((b - a) * t) := by
              rw [heq', ht]; ac_rfl
            have hcan : q - c = (b - a) * t := Nat.eq_of_mul_eq_mul_left (by omega) hsub
            rw [Nat.mul_sub_right_distrib] at hcan
            have hle_at : a * t ≤ b * t := Nat.mul_le_mul_right t (Nat.le_of_lt hlt)
            omega
          · -- b < a: 对称，设 a' = a - b，则 (a - b) * q = b * (c - q)
            have hgt : b < a := by omega
            have hle_qc : q ≤ c := by
              by_cases hbad : c < q
              · have h1 : b * c ≤ a * c := Nat.mul_le_mul_right c (Nat.le_of_lt hgt)
                have h2 : a * c < a * q := Nat.mul_lt_mul_of_pos_left hbad (by omega : 0 < a)
                omega
              · omega
            have hcop' : ∀ d : Nat, d ∣ (a - b) → d ∣ b → d = 1 := by
              intro d hda' hdb
              have hda : d ∣ a := by
                have h := Nat.dvd_add hda' hdb
                rwa [Nat.sub_add_cancel (Nat.le_of_lt hgt)] at h
              exact hcop d hda hdb
            have heq' : (a - b) * q = b * (c - q) := by
              rw [Nat.mul_sub_right_distrib, Nat.mul_sub_left_distrib]
              have h1 : b * q ≤ a * q := Nat.mul_le_mul_right q (Nat.le_of_lt hgt)
              have h2 : b * q ≤ b * c := Nat.mul_le_mul_left b hle_qc
              omega
            have hrec := ih ((a - b) + b) (by omega) (a - b) b (c - q) q rfl hcop' heq'
            rcases hrec.2 with ⟨t, ht⟩
            refine ⟨⟨t, ?_⟩, ⟨t, ht⟩⟩
            have hsub : b * (c - q) = b * ((a - b) * t) := by
              rw [← heq', ht]; ac_rfl
            have hcan : c - q = (a - b) * t := Nat.eq_of_mul_eq_mul_left (by omega) hsub
            rw [Nat.mul_sub_right_distrib] at hcan
            have hle_bt : b * t ≤ a * t := Nat.mul_le_mul_right t (Nat.le_of_lt hgt)
            omega

/-- **2a. 无依赖 Euclid 互素整除引理**：若 `a` 与 `b` 互素且 `a ∣ b * c`，则 `a ∣ c`。 -/
theorem euclid_coprime_dvd {a b c : Nat}
    (hcop : ∀ d : Nat, d ∣ a → d ∣ b → d = 1)
    (hdvd : a ∣ b * c) : a ∣ c := by
  rcases hdvd with ⟨q, hq⟩
  exact (euclid_symm (a + b) a b c q rfl hcop hq.symm).1

/-- **2b. 等奇数游程循环因子锁死定理（覆盖任意块数 `m ≥ 1`）**：
    若闭合 `m`-块循环所有块具有相同奇数游程长 `r`（`∀ b, b.r = r`），
    且 `3^r - 2^r` 与 `2^k - 3^S` 互素，则 `(3^r - 2^r) ∣ blockX b0`！ -/
theorem constant_r_coprime_dvd_blockX (r : Nat) (b0 : Block) (bs : List Block)
    (hu0 : 1 ≤ b0.u)
    (hconst : ∀ b ∈ b0 :: bs, b.r = r)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hcop : ∀ d : Nat, d ∣ (3 ^ r - 2 ^ r) →
      d ∣ (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) → d = 1) :
    (3 ^ r - 2 ^ r) ∣ blockX b0 := by
  have hlt := (m_block_cramer_master b0 bs hcyc).2
  have hweq := m_block_wave_sum_cycle_eq b0 bs hu0 hcyc
  have hdvdW : (3 ^ r - 2 ^ r) ∣ waveSum (b0 :: bs) := constant_r_waveSum_dvd r (b0 :: bs) hconst
  have hmul_eq : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * blockX b0 = waveSum (b0 :: bs) := by
    rw [Nat.mul_sub_right_distrib]
    have hle : 3 ^ sumR (b0 :: bs) * blockX b0 ≤ 2 ^ sumRE (b0 :: bs) * blockX b0 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    change 2 ^ sumRE (b0 :: bs) * (2 ^ b0.r * b0.u - 1) -
        3 ^ sumR (b0 :: bs) * (2 ^ b0.r * b0.u - 1) = waveSum (b0 :: bs)
    omega
  rw [← hmul_eq] at hdvdW
  exact euclid_coprime_dvd hcop hdvdW

/-- **2c. 等奇数游程商约简定理**：
    在奇数游程长为 `r ≥ 1` 的块跃迁中，若 `(3^r - 2^r) ∣ blockX b` 且 `(3^r - 2^r) ∣ (2^r' * u' - 1)`，
    记商 `v = blockX b / (3^r - 2^r)` 与 `v' = (2^r' * u' - 1) / (3^r - 2^r)`，
    则块跃迁精确约简为常偏移 `+1` 的广义 Collatz 方程：`2^(r + b.e) * v' = 3^r * v + 1`！ -/
theorem constant_r_reduced_transition {r e r' u u' : Nat}
    (hr : 1 ≤ r) (he : 1 ≤ e) (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (htr : 2 ^ (e + r') * u' + 1 = 3 ^ r * u + 2 ^ e)
    (hd1 : (3 ^ r - 2 ^ r) ∣ (2 ^ r * u - 1))
    (hd2 : (3 ^ r - 2 ^ r) ∣ (2 ^ r' * u' - 1)) :
    2 ^ (r + e) * ((2 ^ r' * u' - 1) / (3 ^ r - 2 ^ r)) =
      3 ^ r * ((2 ^ r * u - 1) / (3 ^ r - 2 ^ r)) + 1 := by
  have hpos_m : 0 < 3 ^ r - 2 ^ r := by
    have hlt : ∀ n : Nat, 1 ≤ n → 2 ^ n < 3 ^ n := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro _
        cases n with
        | zero => decide
        | succ n' =>
          have := ih (by omega)
          rw [Nat.pow_succ, Nat.pow_succ]; omega
    have := hlt r hr
    omega
  have hid := sawtooth_prefix_identity ⟨r, e, u⟩ [] r' u' hu hu' ⟨he, htr⟩
  simp only [sumRE, sumR, waveSum, Nat.add_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_zero] at hid
  have hm1 := Nat.mul_div_cancel' hd1
  have hm2 := Nat.mul_div_cancel' hd2
  have hmul : (3 ^ r - 2 ^ r) * (2 ^ (r + e) * ((2 ^ r' * u' - 1) / (3 ^ r - 2 ^ r))) =
      (3 ^ r - 2 ^ r) * (3 ^ r * ((2 ^ r * u - 1) / (3 ^ r - 2 ^ r)) + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hL : (3 ^ r - 2 ^ r) * (2 ^ (r + e) * ((2 ^ r' * u' - 1) / (3 ^ r - 2 ^ r))) =
        2 ^ (r + e) * ((3 ^ r - 2 ^ r) * ((2 ^ r' * u' - 1) / (3 ^ r - 2 ^ r))) := by ac_rfl
    have hR : (3 ^ r - 2 ^ r) * (3 ^ r * ((2 ^ r * u - 1) / (3 ^ r - 2 ^ r))) =
        3 ^ r * ((3 ^ r - 2 ^ r) * ((2 ^ r * u - 1) / (3 ^ r - 2 ^ r))) := by ac_rfl
    rw [hL, hR, hm1, hm2]
    exact hid
  exact Nat.eq_of_mul_eq_mul_left hpos_m hmul

/-! ## 第三节：块起点精确汉明权公式与半壁 I 汉明权/游程天花板 -/

/-- **3a. 块起点精确汉明权公式**：对任意 `r : Nat` 与 `u ≥ 1`，`s₂(2^r * u - 1) = s₂(u - 1) + r`。 -/
theorem hammingWeight_blockX (r : Nat) :
    ∀ u : Nat, 1 ≤ u → hammingWeight (2 ^ r * u - 1) = hammingWeight (u - 1) + r := by
  induction r with
  | zero => intro u _; simp
  | succ r ih =>
    intro u hu
    have h2r : 1 ≤ 2 ^ r * u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have hsplit : 2 ^ (r + 1) * u - 1 = 2 * (2 ^ r * u - 1) + 1 := by
      rw [Nat.pow_succ]
      have : 2 ^ r * 2 * u = 2 * (2 ^ r * u) := by ac_rfl
      rw [this]; omega
    rw [hsplit, hammingWeight_two_mul_add_one, ih u hu]
    omega

/-- **3b. 汉明权指数下界**：对任意自然数 `n`，`2^(s₂(n)) ≤ n + 1`（全 1 数 `2^L - 1` 取等）。 -/
theorem pow2_hammingWeight_le_succ :
    ∀ n : Nat, 2 ^ hammingWeight n ≤ n + 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0; rw [hammingWeight_zero]; decide
    · have hlt : n / 2 < n := by omega
      have hrec := ih (n / 2) hlt
      by_cases hpar : n % 2 = 0
      · have hq : n = 2 * (n / 2) := by omega
        have hhw : hammingWeight n = hammingWeight (n / 2) := by
          conv => lhs; rw [hq]
          exact hammingWeight_two_mul (n / 2)
        rw [hhw]
        omega
      · have hq : n = 2 * (n / 2) + 1 := by omega
        have hhw : hammingWeight n = hammingWeight (n / 2) + 1 := by
          conv => lhs; rw [hq]
          exact hammingWeight_two_mul_add_one (n / 2)
        rw [hhw, Nat.pow_succ]
        omega

/-- **3c. 半壁 I 选票轨道汉明权天花板**：
    对任意 `K ≥ 1` 与 `n ∈ E_K`，精确成立：
      `2^(K + 1) * (2^(s₂(T^K(n))) - 1) < (2 * n + S_K(n)) * 3^(S_K(n))`。 -/
theorem inEK_hammingWeight_ceiling (K n : Nat) (hK : 1 ≤ K) (hIn : InEK K n) :
    2 ^ (K + 1) * (2 ^ hammingWeight (iterT K n) - 1) <
      (2 * n + oddCount K n) * 3 ^ oddCount K n := by
  have horb := inEK_orbit_upper_bound K n hK hIn
  have hhw := pow2_hammingWeight_le_succ (iterT K n)
  have hle : 2 ^ hammingWeight (iterT K n) - 1 ≤ iterT K n := by omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) horb

/-- **3d. 半壁 I 下一步奇数游程长精确天花板**：
    对任意 `K ≥ 1`、`n ∈ E_K` 与 `iterT K n + 1 = 2^r * u`（`u ≥ 1`），精确成立：
      `2^(K + 1) * (2^r - 1) < (2 * n + S_K(n)) * 3^(S_K(n))`。 -/
theorem inEK_next_odd_run_ceiling (K n r u : Nat) (hK : 1 ≤ K) (hIn : InEK K n)
    (hu : 1 ≤ u) (hrun : iterT K n + 1 = 2 ^ r * u) :
    2 ^ (K + 1) * (2 ^ r - 1) < (2 * n + oddCount K n) * 3 ^ oddCount K n := by
  have horb := inEK_orbit_upper_bound K n hK hIn
  have h2r_le : 2 ^ r ≤ 2 ^ r * u := Nat.le_mul_of_pos_right _ hu
  have hle : 2 ^ r - 1 ≤ iterT K n := by omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) horb

/-! ## 第四节：全扩张块排除与 3-adic 最小估值精确锁等定理（覆盖任意 m ≥ 1） -/

private theorem pow2_sumRE_le_pow3_sumR :
    ∀ bs : List Block, (∀ b ∈ bs, 2 ^ (b.r + b.e) ≤ 3 ^ b.r) →
      2 ^ sumRE bs ≤ 3 ^ sumR bs := by
  intro bs
  induction bs with
  | nil => intro _; simp [sumRE, sumR]
  | cons b rest ih =>
    intro hall
    have hb := hall b (List.mem_cons_self _ _)
    have hrest := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    change 2 ^ ((b.r + b.e) + sumRE rest) ≤ 3 ^ (b.r + sumR rest)
    rw [Nat.pow_add 2 (b.r + b.e) (sumRE rest), Nat.pow_add 3 b.r (sumR rest)]
    exact Nat.mul_le_mul hb hrest

/-- **4a. 全扩张块循环不可能定理（任意 m ≥ 1，纯反证）**：
    若所有块均满足 `2^(b.r + b.e) ≤ 3^(b.r)`（例如全 `e_i = 1` 且全 `r_i ≥ 2`），
    则不可能构成闭合正整数 `3n+1` 循环（直接导出 `2^k ≤ 3^S`，与 `3^S < 2^k` 矛盾！）。 -/
theorem no_cycle_all_expansive_blocks (b0 : Block) (bs : List Block)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hexp : ∀ b ∈ b0 :: bs, 2 ^ (b.r + b.e) ≤ 3 ^ b.r) : False := by
  have hlt := (m_block_cramer_master b0 bs hcyc).2
  have hle := pow2_sumRE_le_pow3_sumR (b0 :: bs) hexp
  omega

/-- 推论：全 `e_i = 1` 且全 `r_i ≥ 2` 的任意 `m`-块正整数 `3n+1` 循环不存在。 -/
theorem no_cycle_all_e1_r_ge2 (b0 : Block) (bs : List Block)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (he1 : ∀ b ∈ b0 :: bs, b.e = 1 ∧ 2 ≤ b.r) : False := by
  apply no_cycle_all_expansive_blocks b0 bs hcyc
  intro b hb
  have ⟨he, hr⟩ := he1 b hb
  rw [he]
  have h2lt3 : ∀ r : Nat, 2 ≤ r → 2 ^ (r + 1) ≤ 3 ^ r := by
    intro r
    induction r with
    | zero => intro h; omega
    | succ r ih =>
      intro hr'
      cases r with
      | zero => omega
      | succ r' =>
        cases r' with
        | zero => decide
        | succ r'' =>
          have hprev := ih (by omega)
          rw [Nat.pow_succ 2 (r'' + 1 + 1 + 1), Nat.pow_succ 3 (r'' + 1 + 1)]
          omega
  exact h2lt3 b.r hr

/-- **4b. 3-adic 最小估值精确锁等定理（无共振取消！）**：
    在块跃迁 `2^(2*a + r') * u' + 1 = 3^r * u + 2^(2*a)`（`r ≥ 1`, `a ≥ 1`, `v ≥ 1`）中，
    若入点 `u` 满足 `3^v ∣ u` 而出点 `u'` 精确取到极小估值 `ExactV3 v u'`（例如整条闭合循环上估值最小块的前驱跃迁），
    则必精确锁等 `ExactV3 (v - 1) a`（即 `v₃(u') = 1 + v₃(e)`，绝不发生共振取消！）。 -/
theorem block_transition_min_v3_exact_eq {r a r' u u' v : Nat}
    (hr : 1 ≤ r) (ha : 1 ≤ a) (hv : 1 ≤ v)
    (hu : 3 ^ v ∣ u) (hu' : ExactV3 v u')
    (htr : 2 ^ (2 * a + r') * u' + 1 = 3 ^ r * u + 2 ^ (2 * a)) :
    ExactV3 (v - 1) a := by
  have h2a_pos : 1 ≤ 2 ^ (2 * a) := Nat.pow_pos (by decide)
  have heq : 2 ^ (2 * a + r') * u' = 3 ^ r * u + (2 ^ (2 * a) - 1) := by omega
  have h3ru_vs : 3 ^ (v + 1) ∣ 3 ^ r * u := by
    rcases hu with ⟨t, ht⟩
    have h3r : 3 ^ r = 3 * 3 ^ (r - 1) := by
      have hr_split : r = 1 + (r - 1) := by omega
      conv => lhs; rw [hr_split, Nat.pow_add, Nat.pow_one]
    refine ⟨3 ^ (r - 1) * t, ?_⟩
    rw [ht, h3r, Nat.pow_succ]; ac_rfl
  have h3ru_v : 3 ^ v ∣ 3 ^ r * u := by
    rcases h3ru_vs with ⟨t, ht⟩
    refine ⟨3 * t, ?_⟩
    rw [ht, Nat.pow_succ]; ac_rfl
  have hlhs_v : 3 ^ v ∣ 2 ^ (2 * a + r') * u' := by
    rcases hu'.1 with ⟨t, ht⟩
    exact ⟨2 ^ (2 * a + r') * t, by rw [ht]; ac_rfl⟩
  have hlhs_nvs : ¬ (3 ^ (v + 1) ∣ 2 ^ (2 * a + r') * u') := by
    intro hbad
    apply hu'.2
    -- 由 pow3_dvd_of_pow2_mul 推出 3^(v+1) ∣ u'
    have hcop : ∀ d : Nat, d ∣ 3 ^ (v + 1) → d ∣ 2 ^ (2 * a + r') → d = 1 := by
      intro d hd3 hd2
      have hd_odd : d % 2 = 1 := by
        rcases hd3 with ⟨q, hq⟩
        have h3odd := pow3_odd_r10 (v + 1)
        have hmod : (d * q) % 2 = ((d % 2) * (q % 2)) % 2 := Nat.mul_mod d q 2
        rw [← hq, h3odd] at hmod
        by_cases h0 : d % 2 = 0
        · rw [h0] at hmod; simp at hmod
        · omega
      rcases hd2 with ⟨q, hq⟩
      have hpow2 : ∀ k x : Nat, d ∣ 2 ^ k * x → d ∣ x := by
        intro k
        induction k with
        | zero => intro x hx; simpa using hx
        | succ k ih =>
          intro x hx
          have hstep : d ∣ 2 * (2 ^ k * x) := by
            rw [Nat.pow_succ] at hx
            have : 2 ^ k * 2 * x = 2 * (2 ^ k * x) := by ac_rfl
            rwa [← this]
          rcases hstep with ⟨m, hm⟩
          have hm_ev : m % 2 = 0 := by
            have hmod := Nat.mul_mod d m 2
            have h0 : (d * m) % 2 = 0 := by rw [← hm]; omega
            rw [hd_odd] at hmod; omega
          have hm_eq : m = 2 * (m / 2) := by omega
          rw [hm_eq] at hm
          have h2m : d * (2 * (m / 2)) = 2 * (d * (m / 2)) := by ac_rfl
          rw [h2m] at hm
          exact ih x ⟨m / 2, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hm⟩
      have hd1 : d ∣ 1 := hpow2 (2 * a + r') 1 ⟨q, by simpa using hq⟩
      rcases hd1 with ⟨q1, hq1⟩
      cases d with
      | zero => simp at hq1
      | succ d' =>
        cases d' with
        | zero => rfl
        | succ d'' =>
          cases q1 with
          | zero => simp at hq1
          | succ q1' =>
            have hle : d'' + 2 ≤ (d'' + 2) * (q1' + 1) := Nat.le_mul_of_pos_right _ (by omega)
            change 1 = (d'' + 2) * (q1' + 1) at hq1
            omega
    exact euclid_coprime_dvd hcop hbad
  -- 推出 ExactV3 v (2^(2*a) - 1)
  have hE_exact : ExactV3 v (2 ^ (2 * a) - 1) := by
    constructor
    · rcases hlhs_v with ⟨x, hx⟩
      rcases h3ru_v with ⟨y, hy⟩
      refine ⟨x - y, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    · intro hbad
      apply hlhs_nvs
      rw [heq]
      exact Nat.dvd_add h3ru_vs hbad
  have hv_eq : (v - 1) + 1 = v := by omega
  rw [← hv_eq] at hE_exact
  exact (lte_3_exactV3 (v - 1) a ha).mpr hE_exact

end CollatzResearch
