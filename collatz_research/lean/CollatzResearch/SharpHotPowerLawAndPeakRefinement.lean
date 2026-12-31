import CollatzResearch.Base3CarryConservationAndDualBudget

/-!
# Round 25（半壁 II 指数坍缩 8 倍与 `3^5 < 2^8` 峰值锐化）：`c`-热游程线性幂律 `S_hot(c) ≥ c₀ x_min^(1/29)`、任意固定 `P`-热块有限性与 `L / 20.7` / `L / 163.5` 峰值下界

本模块完全在纯 Lean 4 内核（仅依赖 `Init`，零 Mathlib、零 `sorry`、零穷举、零 `PolyMinEKGrowth`）中，
联合 Module 28（一般 `c`-冷块均匀收缩）、Module 30（零冷度自适应 Rhin 理论）与 Module 31（无条件精确 `sumRE ≤ 2 * sumR`），
实现半壁 II 两项重大定量突破（涉及 Rhin 1987 `Log23IrrationalityMeasure A C₁` 的定理均保持参数显式化，可取已严谨证明的 `A = 14, C₁ = 458`）：

1. **无条件 `3^5 < 2^8` 五次幂增长律与 `(8/5)^P` 指数天花板（零 Rhin！）**：
   - `block_add_one_pow5_le`：由 `2^r * (x' + 1) ≤ 3^r * (x + 1)` 与 `3^5 ≤ 2^8` 推出 `(x' + 1)^5 ≤ 2^(3*r) * (x + 1)^5`；
   - `cycle_expSumR_sharp_pow85_bound`：对一切闭合循环，无条件成立
     `5 ^ expansiveBlockCount (b0 :: bs) * (3 * expSumR (b0 :: bs) + 5 * len2 (blockX b0)) ≤ 8 ^ expansiveBlockCount (b0 :: bs) * (5 * len2 (blockX b0))`；
   - `cycle_hotCSumR_sharp_pow85_bound`：对一切 `c ≥ 1` 且 `c ≤ blockX b0` 的闭合循环，无条件成立
     `5 ^ hotBlockCount c (b0 :: bs) * (3 * hotCSumR c (b0 :: bs) + 5 * len2 (blockX b0)) ≤ 8 ^ hotBlockCount c (b0 :: bs) * (5 * len2 (blockX b0))`！
2. **`c`-热游程 8 倍指数坍缩：线性指数 `2*A + 1 = 29` 万能主不等式**：
   - `cycle_xmin_linear_exp_bound_in_hotCSumR_of_log23`：对一切 `c ≥ 1`（特别对 `1 ≤ c ≤ 26` 无条件覆盖全部非平凡循环！），
     存在仅依赖 `(A, C₁, c)` 的显式常数 `C_c`，使一切满足 `c + 1 ≤ blockX b0` 的闭合循环满足：
       `blockX b0 ≤ C_c * (hotCSumR c (b0 :: bs) + len2 (blockX b0)) ^ (2 * A + 1)`
     （在 Rhin 1987 `A = 14` 下指数从 Module 30 的 `239` 坍缩 8.2 倍至 **`29`**！）。
3. **五大旗舰定理**：
   - `cycle_hot26_sumR_power_law_of_log23` & `cycle_hot1_sumR_power_law_of_log23`：
     一切高位长非平凡循环均被迫满足 `blockX b0 ≤ C_pow * (hotCSumR 26 (b0 :: bs)) ^ (2 * A + 1)`（即 `S_hot(26) ≥ c₂₆ * x_min^(1/29)`，同样对 `S_hot(1)` 成立！）；
   - `cycle_hot26_blockCount_linear_in_len2_of_log23`：结合纯 `Nat` 恒等式 `8^25 ≤ 5^25 * 2^17`，
     一切高位长非平凡循环被迫满足 `25 * len2 (blockX b0) ≤ (17 * (2 * A + 1) + 25) * hotBlockCount 26 (b0 :: bs)`
     （Rhin 1987 `A = 14` 下即 `25 * L ≤ 518 * hotBlockCount 26`，亦即 **`hotBlockCount 26 ≥ L / 20.72`**, 较 Round 24 锐化 **11.6 倍**！）；
   - `cycle_expBlockCount_sharp_linear_in_len2_of_log23`：无任何 `c`-冷度假设，将 Round 24 的
     `expansiveBlockCount ≥ L / 240` 锐化 1.47 倍至 `25 * len2 (blockX b0) ≤ (17 * (A^2 + 3*A + 1) + 25) * expansiveBlockCount (b0 :: bs)`
     （Rhin 1987 `A = 14` 下即 `25 * L ≤ 4088 * P_exp`, **`P_exp ≥ L / 163.52`**！）；
   - `bounded_hot26_block_cycles_finite_of_log23`：对**任意固定 `P : Nat`**，全部含至多 `P` 个 `26`-热块（对尾块 `b.r` 零限制、无需 `Pairwise` 去重！）的非平凡闭合循环构造性完全有限，且 `m, sumR, sumRE` 均为 `L₀` 的显式多项式上界！
-/

namespace CollatzResearch

/-! ## 第一节：无条件 `3^5 < 2^8` 五次幂增长律与 `(8/5)^P` 精确天花板 -/

private theorem pow3_pow5_le_pow2_pow8 (r : Nat) : (3 ^ r) ^ 5 ≤ 2 ^ (8 * r) := by
  rw [← Nat.pow_mul 3 r 5, Nat.mul_comm r 5, Nat.pow_mul 3 5 r]
  have hbase : 3 ^ 5 ≤ 2 ^ 8 := by decide
  have h1 := Nat.pow_le_pow_left hbase r
  rwa [← Nat.pow_mul 2 8 r] at h1

/-- **1a. 五次幂精确块增长界（由 `3^5 = 243 < 256 = 2^8` 导出）**：
    对任意 `e ≥ 1, x' ≥ 1` 的块跃迁，精确成立 `(x' + 1) ^ 5 ≤ 2 ^ (3 * r) * (x + 1) ^ 5`。 -/
theorem block_add_one_pow5_le {r e x x' : Nat} (he : 1 ≤ e) (hx' : 1 ≤ x')
    (htr : 2 ^ (r + e) * x' = 3 ^ r * x + (3 ^ r - 2 ^ r)) :
    (x' + 1) ^ 5 ≤ 2 ^ (3 * r) * (x + 1) ^ 5 := by
  have hgrow := block_add_one_growth_bound he hx' htr
  have hpow5 := Nat.pow_le_pow_left hgrow 5
  rw [Nat.mul_pow (2 ^ r) (x' + 1) 5, Nat.mul_pow (3 ^ r) (x + 1) 5] at hpow5
  have h35 := pow3_pow5_le_pow2_pow8 r
  have h8eq : 2 ^ (8 * r) = (2 ^ r) ^ 5 * 2 ^ (3 * r) := by
    rw [← Nat.pow_mul 2 r 5, ← Nat.pow_add 2 (r * 5) (3 * r)]
    congr 1; omega
  have hle : (2 ^ r) ^ 5 * (x' + 1) ^ 5 ≤ (2 ^ r) ^ 5 * (2 ^ (3 * r) * (x + 1) ^ 5) := by
    have h1 := Nat.mul_le_mul_right ((x + 1) ^ 5) h35
    rw [h8eq, Nat.mul_assoc] at h1
    exact Nat.le_trans hpow5 h1
  exact Nat.le_of_mul_le_mul_left hle (Nat.pow_pos (Nat.pow_pos (by decide)))

private theorem five_mul_r_le_of_pow5_le_pow2 {b : Block} {E : Nat}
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

private theorem validChain_exp_pow85_bound :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ∀ b0 rest E, bs = b0 :: rest →
        (blockX b0 + 1) ^ 5 ≤ 2 ^ E →
        5 ^ expansiveBlockCount bs * (3 * expSumR bs + E) ≤ 8 ^ expansiveBlockCount bs * E := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hpos b0 rest' E heq hE
    cases heq
    have hb := hpos b (List.mem_cons_self _ _)
    have h5r : 5 * b.r ≤ E := five_mul_r_le_of_pow5_le_pow2 hb.2.2 hE
    cases rest with
    | nil =>
      simp only [expansiveBlockCount, expSumR, Nat.add_zero]
      by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
      · simp only [hexp, ↓reduceIte, Nat.pow_one]
        rw [Nat.mul_add]
        have h15 : 5 * (3 * b.r) = 3 * (5 * b.r) := by ac_rfl
        omega
      · simp only [hexp, ↓reduceIte, Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.zero_add]
        exact Nat.le_refl E
    | cons b1 tail =>
      rcases hvc with ⟨_, htr, hrest⟩
      have hb1 := hpos b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hxtr : 2 ^ (b.r + b.e) * blockX b1 = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) :=
        block_x_transition_eq hb.2.2 hb1.2.2 htr
      have hx1_pos : 1 ≤ blockX b1 := by
        dsimp only [blockX]
        have h2p : 2 ≤ 2 ^ b1.r := by
          have : 2 ^ 1 ≤ 2 ^ b1.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb1.1
          simpa using this
        have hm : 2 * 1 ≤ 2 ^ b1.r * b1.u := Nat.mul_le_mul h2p hb1.2.2
        omega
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
        have hexpC : expansiveBlockCount (b :: b1 :: tail) = 1 + expansiveBlockCount (b1 :: tail) := by
          simp only [expansiveBlockCount, hexp, ↓reduceIte]
        rw [hexpR, hexpC]
        have h5step : 5 * (3 * b.r + E) ≤ 8 * E := by
          rw [Nat.mul_add]
          have h15 : 5 * (3 * b.r) = 3 * (5 * b.r) := by ac_rfl
          omega
        have hmul5 := Nat.mul_le_mul_left 5 hrec
        have hL : 5 * (5 ^ expansiveBlockCount (b1 :: tail) * (3 * expSumR (b1 :: tail) + (3 * b.r + E))) =
            5 ^ (1 + expansiveBlockCount (b1 :: tail)) * (3 * (b.r + expSumR (b1 :: tail)) + E) := by
          have hp5 : 5 * 5 ^ expansiveBlockCount (b1 :: tail) = 5 ^ (1 + expansiveBlockCount (b1 :: tail)) := by
            rw [Nat.add_comm 1 _, Nat.pow_succ]; ac_rfl
          have hadd : 3 * expSumR (b1 :: tail) + (3 * b.r + E) = 3 * (b.r + expSumR (b1 :: tail)) + E := by
            rw [Nat.mul_add]; omega
          rw [← Nat.mul_assoc, hp5, hadd]
        have hR : 5 * (8 ^ expansiveBlockCount (b1 :: tail) * (3 * b.r + E)) ≤
            8 ^ (1 + expansiveBlockCount (b1 :: tail)) * E := by
          have ha : 5 * (8 ^ expansiveBlockCount (b1 :: tail) * (3 * b.r + E)) =
              8 ^ expansiveBlockCount (b1 :: tail) * (5 * (3 * b.r + E)) := by ac_rfl
          have hp8 : 8 ^ expansiveBlockCount (b1 :: tail) * (8 * E) =
              8 ^ (1 + expansiveBlockCount (b1 :: tail)) * E := by
            rw [Nat.add_comm 1 _, Nat.pow_succ]; ac_rfl
          rw [ha, ← hp8]
          exact Nat.mul_le_mul_left _ h5step
        exact Nat.le_trans (by rw [← hL]; exact hmul5) hR
      · have hne := pow2_ne_pow3_of_pos (e := b.e) hb.1
        have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by omega
        have hle := contractive_block_nonincreasing hb.1 hcon hxtr
        have hE1 : (blockX b1 + 1) ^ 5 ≤ 2 ^ E :=
          Nat.le_trans (Nat.pow_le_pow_left (by omega : blockX b1 + 1 ≤ blockX b + 1) 5) hE
        have hrec := ih r_end u_end hrest hr_end hu_end hpos_tail b1 tail E rfl hE1
        have hexpR : expSumR (b :: b1 :: tail) = expSumR (b1 :: tail) := by
          simp only [expSumR, hexp, ↓reduceIte, Nat.zero_add]
        have hexpC : expansiveBlockCount (b :: b1 :: tail) = expansiveBlockCount (b1 :: tail) := by
          simp only [expansiveBlockCount, hexp, ↓reduceIte, Nat.zero_add]
        rw [hexpR, hexpC]
        exact hrec

/-- **1b. 无条件 `(8/5)^P` 斜率扩张游程精细指数界（零 Rhin！）**：
    对一切闭合循环，`5 ^ P_exp * (3 * expSumR + 5 * L) ≤ 8 ^ P_exp * (5 * L)`！ -/
theorem cycle_expSumR_sharp_pow85_bound (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    5 ^ expansiveBlockCount (b0 :: bs) * (3 * expSumR (b0 :: bs) + 5 * len2 (blockX b0)) ≤
      8 ^ expansiveBlockCount (b0 :: bs) * (5 * len2 (blockX b0)) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := by
    dsimp only [blockX]
    have h2p : 2 ≤ 2 ^ b0.r := by
      have : 2 ^ 1 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb0.1
      simpa using this
    have hm : 2 * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul h2p hb0.2.2
    omega
  have hlt := (pow2_len2_bounds hx0_pos).2.2
  have hE : (blockX b0 + 1) ^ 5 ≤ 2 ^ (5 * len2 (blockX b0)) := by
    have h1 := Nat.pow_le_pow_left (by omega : blockX b0 + 1 ≤ 2 ^ len2 (blockX b0)) 5
    rwa [← Nat.pow_mul 2 (len2 (blockX b0)) 5, Nat.mul_comm (len2 (blockX b0)) 5] at h1
  exact validChain_exp_pow85_bound (b0 :: bs) b0.r b0.u hcyc hb0.1 hb0.2.2 hpos
    b0 bs (5 * len2 (blockX b0)) rfl hE

private theorem validChain_hotC_pow85_bound (c : Nat) :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ c ≤ blockX b) →
      ∀ b0 rest E, bs = b0 :: rest →
        (blockX b0 + 1) ^ 5 ≤ 2 ^ E →
        5 ^ hotBlockCount c bs * (3 * hotCSumR c bs + E) ≤ 8 ^ hotBlockCount c bs * E := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hpos b0 rest' E heq hE
    cases heq
    have hb := hpos b (List.mem_cons_self _ _)
    have h5r : 5 * b.r ≤ E := five_mul_r_le_of_pow5_le_pow2 hb.2.2.1 hE
    cases rest with
    | nil =>
      simp only [hotBlockCount, hotCSumR, Nat.add_zero]
      by_cases hcold : (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e)
      · simp only [hcold, ↓reduceIte, Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.zero_add]
        exact Nat.le_refl E
      · simp only [hcold, ↓reduceIte, Nat.pow_one]
        rw [Nat.mul_add]
        have h15 : 5 * (3 * b.r) = 3 * (5 * b.r) := by ac_rfl
        omega
    | cons b1 tail =>
      rcases hvc with ⟨_, htr, hrest⟩
      have hb1 := hpos b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hxtr : 2 ^ (b.r + b.e) * blockX b1 = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) :=
        block_x_transition_eq hb.2.2.1 hb1.2.2.1 htr
      have hx1_pos : 1 ≤ blockX b1 := by
        dsimp only [blockX]
        have h2p : 2 ≤ 2 ^ b1.r := by
          have : 2 ^ 1 ≤ 2 ^ b1.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb1.1
          simpa using this
        have hm : 2 * 1 ≤ 2 ^ b1.r * b1.u := Nat.mul_le_mul h2p hb1.2.2.1
        omega
      have hpos_tail : ∀ x ∈ b1 :: tail, 1 ≤ x.r ∧ 1 ≤ x.e ∧ 1 ≤ x.u ∧ c ≤ blockX x :=
        fun x hx => hpos x (List.mem_cons_of_mem _ hx)
      by_cases hcold : (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e)
      · have hle := cold_c_block_nonincreasing hb.1 hb.2.2.2 hcold hxtr
        have hE1 : (blockX b1 + 1) ^ 5 ≤ 2 ^ E :=
          Nat.le_trans (Nat.pow_le_pow_left (by omega : blockX b1 + 1 ≤ blockX b + 1) 5) hE
        have hrec := ih r_end u_end hrest hr_end hu_end hpos_tail b1 tail E rfl hE1
        have hhotR : hotCSumR c (b :: b1 :: tail) = hotCSumR c (b1 :: tail) := by
          simp only [hotCSumR, hcold, ↓reduceIte, Nat.zero_add]
        have hhotC : hotBlockCount c (b :: b1 :: tail) = hotBlockCount c (b1 :: tail) := by
          simp only [hotBlockCount, hcold, ↓reduceIte, Nat.zero_add]
        rw [hhotR, hhotC]
        exact hrec
      · have hgrow := block_add_one_pow5_le hb.2.1 hx1_pos hxtr
        have hE1 : (blockX b1 + 1) ^ 5 ≤ 2 ^ (3 * b.r + E) := by
          rw [Nat.pow_add 2 (3 * b.r) E]
          exact Nat.le_trans hgrow (Nat.mul_le_mul_left (2 ^ (3 * b.r)) hE)
        have hrec := ih r_end u_end hrest hr_end hu_end hpos_tail b1 tail (3 * b.r + E) rfl hE1
        have hhotR : hotCSumR c (b :: b1 :: tail) = b.r + hotCSumR c (b1 :: tail) := by
          simp only [hotCSumR, hcold, ↓reduceIte]
        have hhotC : hotBlockCount c (b :: b1 :: tail) = 1 + hotBlockCount c (b1 :: tail) := by
          simp only [hotBlockCount, hcold, ↓reduceIte]
        rw [hhotR, hhotC]
        have h5step : 5 * (3 * b.r + E) ≤ 8 * E := by
          rw [Nat.mul_add]
          have h15 : 5 * (3 * b.r) = 3 * (5 * b.r) := by ac_rfl
          omega
        have hmul5 := Nat.mul_le_mul_left 5 hrec
        have hL : 5 * (5 ^ hotBlockCount c (b1 :: tail) * (3 * hotCSumR c (b1 :: tail) + (3 * b.r + E))) =
            5 ^ (1 + hotBlockCount c (b1 :: tail)) * (3 * (b.r + hotCSumR c (b1 :: tail)) + E) := by
          have hp5 : 5 * 5 ^ hotBlockCount c (b1 :: tail) = 5 ^ (1 + hotBlockCount c (b1 :: tail)) := by
            rw [Nat.add_comm 1 _, Nat.pow_succ]; ac_rfl
          have hadd : 3 * hotCSumR c (b1 :: tail) + (3 * b.r + E) = 3 * (b.r + hotCSumR c (b1 :: tail)) + E := by
            rw [Nat.mul_add]; omega
          rw [← Nat.mul_assoc, hp5, hadd]
        have hR : 5 * (8 ^ hotBlockCount c (b1 :: tail) * (3 * b.r + E)) ≤
            8 ^ (1 + hotBlockCount c (b1 :: tail)) * E := by
          have ha : 5 * (8 ^ hotBlockCount c (b1 :: tail) * (3 * b.r + E)) =
              8 ^ hotBlockCount c (b1 :: tail) * (5 * (3 * b.r + E)) := by ac_rfl
          have hp8 : 8 ^ hotBlockCount c (b1 :: tail) * (8 * E) =
              8 ^ (1 + hotBlockCount c (b1 :: tail)) * E := by
            rw [Nat.add_comm 1 _, Nat.pow_succ]; ac_rfl
          rw [ha, ← hp8]
          exact Nat.mul_le_mul_left _ h5step
        exact Nat.le_trans (by rw [← hL]; exact hmul5) hR

/-- **1c. 无条件 `(8/5)^p` 一般 `c`-热游程精细指数界（零 Rhin！）**：
    对一切 `c ≥ 1` 与满足 `c ≤ blockX b0` 的闭合循环，无条件成立：
      `5 ^ hotBlockCount c (b0 :: bs) * (3 * hotCSumR c (b0 :: bs) + 5 * L) ≤ 8 ^ hotBlockCount c (b0 :: bs) * (5 * L)`！ -/
theorem cycle_hotCSumR_sharp_pow85_bound (c : Nat) (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hge : c ≤ blockX b0) :
    5 ^ hotBlockCount c (b0 :: bs) * (3 * hotCSumR c (b0 :: bs) + 5 * len2 (blockX b0)) ≤
      8 ^ hotBlockCount c (b0 :: bs) * (5 * len2 (blockX b0)) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := by
    dsimp only [blockX]
    have h2p : 2 ≤ 2 ^ b0.r := by
      have : 2 ^ 1 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb0.1
      simpa using this
    have hm : 2 * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul h2p hb0.2.2
    omega
  have hlt := (pow2_len2_bounds hx0_pos).2.2
  have hE : (blockX b0 + 1) ^ 5 ≤ 2 ^ (5 * len2 (blockX b0)) := by
    have h1 := Nat.pow_le_pow_left (by omega : blockX b0 + 1 ≤ 2 ^ len2 (blockX b0)) 5
    rwa [← Nat.pow_mul 2 (len2 (blockX b0)) 5, Nat.mul_comm (len2 (blockX b0)) 5] at h1
  have hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ c ≤ blockX b := fun b hb =>
    let hp := hpos b hb
    ⟨hp.1, hp.2.1, hp.2.2, Nat.le_trans hge (hmin b hb)⟩
  exact validChain_hotC_pow85_bound c (b0 :: bs) b0.r b0.u hcyc hb0.1 hb0.2.2 hall
    b0 bs (5 * len2 (blockX b0)) rfl hE

/-! ## 第二节：8 倍指数坍缩 — `c`-热游程线性指数 `2*A + 1 = 29` 万能主不等式 -/

private theorem sumR_le_len_mul_max_r25 (M : Nat) :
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

/-- **2a. `c`-热游程线性指数 `2*A + 1` 万能主不等式（Rhin 1987 `A = 14 ⇒ 2*A + 1 = 29`！）**：
    在 `Log23IrrationalityMeasure A C₁` 下，对任意 `c ≥ 1`，显式存在常数 `C_c ≥ 1`，
    使**一切**满足 `c + 1 ≤ blockX b0` 的闭合循环均满足：
      `blockX b0 ≤ C_c * (hotCSumR c (b0 :: bs) + len2 (blockX b0)) ^ (2 * A + 1)`！ -/
theorem cycle_xmin_linear_exp_bound_in_hotCSumR_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (c : Nat) (hc : 1 ≤ c) :
    ∃ C_c : Nat, 1 ≤ C_c ∧
      ∀ (b0 : Block) (bs : List Block),
        (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
        ValidChain (b0 :: bs) b0.r b0.u →
        (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
        c + 1 ≤ blockX b0 →
        blockX b0 ≤ C_c * (hotCSumR c (b0 :: bs) + len2 (blockX b0)) ^ (2 * A + 1) := by
  let Kc := 3 * c * len2 (c + 2)
  let B := 2 * (Kc + 1)
  let C_c := c + (c + 1) * (1 + C₁) * B ^ A
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  refine ⟨C_c, by dsimp only [C_c]; omega, ?_⟩
  intro b0 bs hpos hcyc hmin hge
  let R := hotCSumR c (b0 :: bs) + len2 (blockX b0)
  have hL1 : 1 ≤ len2 (blockX b0) := (pow2_len2_bounds (by omega : 1 ≤ blockX b0)).1
  have hR1 : 1 ≤ R := by dsimp only [R]; omega
  have hp_le : hotBlockCount c (b0 :: bs) ≤ hotCSumR c (b0 :: bs) :=
    hotBlockCount_le_hotCSumR c (b0 :: bs) (fun b hb => (hpos b hb).1)
  have hmc_lt : coldCCount c (b0 :: bs) < Kc * hotCSumR c (b0 :: bs) :=
    cycle_cold_c_linear_bound hc b0 bs hpos hcyc hmin hge
  have hm_le : (b0 :: bs).length ≤ (Kc + 1) * R := by
    have hlen_eq := coldCCount_add_hotBlockCount c (b0 :: bs)
    have h1 : (b0 :: bs).length ≤ (Kc + 1) * hotCSumR c (b0 :: bs) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_left (Kc + 1) (by dsimp only [R]; omega))
  have hrmax : ∀ b ∈ b0 :: bs, b.r ≤ R := fun b hb =>
    cycle_every_block_r_le_hot_add_len2 hc b0 bs hpos hcyc hmin (by omega) b hb
  have hS_le : sumR (b0 :: bs) ≤ (Kc + 1) * R ^ 2 := by
    have h1 := sumR_le_len_mul_max_r25 R (b0 :: bs) hrmax
    have h2 : (b0 :: bs).length * R ≤ (Kc + 1) * R * R := Nat.mul_le_mul_right R hm_le
    have h3 : (Kc + 1) * R * R = (Kc + 1) * R ^ 2 := by rw [Nat.pow_two]; ac_rfl
    exact Nat.le_trans h1 (by rw [← h3]; exact h2)
  have hk_le : sumRE (b0 :: bs) ≤ B * R ^ 2 := by
    have h1 := cycle_sumRE_le_two_mul_sumR b0 bs hpos hcyc
    have h2 := Nat.mul_le_mul_left 2 hS_le
    have h3 : 2 * ((Kc + 1) * R ^ 2) = B * R ^ 2 := by dsimp only [B]; ac_rfl
    omega
  have hkA_le : (sumRE (b0 :: bs)) ^ A ≤ B ^ A * R ^ (2 * A) := by
    have h1 := Nat.pow_le_pow_left hk_le A
    rw [Nat.mul_pow B (R ^ 2) A, ← Nat.pow_mul R 2 A] at h1
    exact h1
  have hterm1 : 1 + C₁ * (sumRE (b0 :: bs)) ^ A ≤ (1 + C₁) * B ^ A * R ^ (2 * A) := by
    have hpos_r : 1 ≤ B ^ A * R ^ (2 * A) := Nat.mul_pos (Nat.pow_pos hB1) (Nat.pow_pos hR1)
    have h1 : C₁ * (sumRE (b0 :: bs)) ^ A ≤ C₁ * (B ^ A * R ^ (2 * A)) :=
      Nat.mul_le_mul_left C₁ hkA_le
    have h2 : (1 + C₁) * B ^ A * R ^ (2 * A) =
        B ^ A * R ^ (2 * A) + C₁ * (B ^ A * R ^ (2 * A)) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; ac_rfl
    omega
  have hp_le_R : hotBlockCount c (b0 :: bs) ≤ R := by dsimp only [R]; omega
  have hterm2 : (c + 1) * hotBlockCount c (b0 :: bs) * (1 + C₁ * (sumRE (b0 :: bs)) ^ A) ≤
      (c + 1) * (1 + C₁) * B ^ A * R ^ (2 * A + 1) := by
    have h1 : (c + 1) * hotBlockCount c (b0 :: bs) ≤ (c + 1) * R := Nat.mul_le_mul_left (c + 1) hp_le_R
    have h2 := Nat.mul_le_mul h1 hterm1
    have hEq : (c + 1) * R * ((1 + C₁) * B ^ A * R ^ (2 * A)) =
        (c + 1) * (1 + C₁) * B ^ A * R ^ (2 * A + 1) := by
      rw [Nat.pow_succ R (2 * A)]; ac_rfl
    rwa [hEq] at h2
  have hbak := multi_hot_block_baker_bound c b0 bs hlog hpos hcyc hmin
  have hc_le : c ≤ c * R ^ (2 * A + 1) := Nat.le_mul_of_pos_right c (Nat.pow_pos hR1)
  have hsp : C_c * R ^ (2 * A + 1) =
      c * R ^ (2 * A + 1) + (c + 1) * (1 + C₁) * B ^ A * R ^ (2 * A + 1) := by
    dsimp only [C_c]; rw [Nat.add_mul]
  exact Nat.le_trans hbak (by rw [hsp]; exact Nat.add_le_add hc_le hterm2)

/-! ## 第三节：五大旗舰定理（线性指数 `1/29` 幂律、`L/20.7` 与 `L/163.5` 峰值锐化及任意 `P`-热块有限性） -/

/-- **3a. 旗舰定理 1：一般非平凡循环 `26`-热游程线性指数幂律下界（Rhin 1987 `A = 14 ⇒ 1/29`！）**：
    对一切高位长非平凡 Collatz 循环（`L₀ ≤ len2 (blockX b0)`），
      `blockX b0 ≤ C_pow * (hotCSumR 26 (b0 :: bs)) ^ (2 * A + 1)`！ -/
theorem cycle_hot26_sumR_power_law_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ L₀ C_pow : Nat, 1 ≤ C_pow ∧
      ∀ (b0 : Block) (bs : List Block),
        (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
        ValidChain (b0 :: bs) b0.r b0.u →
        1 < blockX b0 →
        (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
        L₀ ≤ len2 (blockX b0) →
        blockX b0 ≤ C_pow * (hotCSumR 26 (b0 :: bs)) ^ (2 * A + 1) := by
  rcases cycle_xmin_linear_exp_bound_in_hotCSumR_of_log23 hlog 26 (by decide) with ⟨C₂₆, hC1, hmaster⟩
  let E := 2 * A + 1
  let C_pow := C₂₆ * 2 ^ E
  rcases exists_pow2_gt_mul_pow E C_pow with ⟨L₀, hL₀⟩
  refine ⟨L₀, C_pow, Nat.mul_pos hC1 (Nat.pow_pos (by decide)), ?_⟩
  intro b0 bs hpos hcyc hnt hmin hL_ge
  have hge27 := (nontrivial_cycle_min_ge_27 b0 bs hpos hcyc hnt hmin).2.2.2
  let L := len2 (blockX b0)
  have hL_bds := pow2_len2_bounds (by omega : 1 ≤ blockX b0)
  have hm := hmaster b0 bs hpos hcyc hmin hge27
  have hL_le_H : L ≤ hotCSumR 26 (b0 :: bs) := by
    rcases Nat.lt_or_ge (hotCSumR 26 (b0 :: bs)) L with hlt | hge
    · exfalso
      have hsum : hotCSumR 26 (b0 :: bs) + L ≤ 2 * L := by omega
      have hpow := Nat.pow_le_pow_left hsum E
      rw [Nat.mul_pow 2 L E] at hpow
      have hmul := Nat.mul_le_mul_left C₂₆ hpow
      have ha : C₂₆ * (2 ^ E * L ^ E) = C_pow * L ^ E := by dsimp only [C_pow]; ac_rfl
      rw [ha] at hmul
      have hgt := hL₀ L hL_ge
      have h2L : 2 ^ (L - 1) ≤ blockX b0 := hL_bds.2.1
      have hchain : 2 ^ (L - 1) ≤ C_pow * L ^ E := Nat.le_trans h2L (Nat.le_trans hm hmul)
      omega
    · exact hge
  have hsum_le : hotCSumR 26 (b0 :: bs) + L ≤ 2 * hotCSumR 26 (b0 :: bs) := by omega
  have hpow := Nat.pow_le_pow_left hsum_le E
  rw [Nat.mul_pow 2 (hotCSumR 26 (b0 :: bs)) E] at hpow
  have hmul := Nat.mul_le_mul_left C₂₆ hpow
  have ha : C₂₆ * (2 ^ E * (hotCSumR 26 (b0 :: bs)) ^ E) =
      C_pow * (hotCSumR 26 (b0 :: bs)) ^ E := by dsimp only [C_pow]; ac_rfl
  rw [ha] at hmul
  exact Nat.le_trans hm hmul

/-- **3b. 旗舰定理 2：一般非平凡循环 `1`-热游程线性指数幂律下界（Rhin 1987 `A = 14 ⇒ 1/29`！）**： -/
theorem cycle_hot1_sumR_power_law_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ L₀ C_pow : Nat, 1 ≤ C_pow ∧
      ∀ (b0 : Block) (bs : List Block),
        (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
        ValidChain (b0 :: bs) b0.r b0.u →
        1 < blockX b0 →
        (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
        L₀ ≤ len2 (blockX b0) →
        blockX b0 ≤ C_pow * (hotCSumR 1 (b0 :: bs)) ^ (2 * A + 1) := by
  rcases cycle_xmin_linear_exp_bound_in_hotCSumR_of_log23 hlog 1 (by decide) with ⟨C₁', hC1, hmaster⟩
  let E := 2 * A + 1
  let C_pow := C₁' * 2 ^ E
  rcases exists_pow2_gt_mul_pow E C_pow with ⟨L₀, hL₀⟩
  refine ⟨L₀, C_pow, Nat.mul_pos hC1 (Nat.pow_pos (by decide)), ?_⟩
  intro b0 bs hpos hcyc hnt hmin hL_ge
  have hge27 := (nontrivial_cycle_min_ge_27 b0 bs hpos hcyc hnt hmin).2.2.2
  let L := len2 (blockX b0)
  have hL_bds := pow2_len2_bounds (by omega : 1 ≤ blockX b0)
  have hm := hmaster b0 bs hpos hcyc hmin (by omega)
  have hL_le_H : L ≤ hotCSumR 1 (b0 :: bs) := by
    rcases Nat.lt_or_ge (hotCSumR 1 (b0 :: bs)) L with hlt | hge
    · exfalso
      have hsum : hotCSumR 1 (b0 :: bs) + L ≤ 2 * L := by omega
      have hpow := Nat.pow_le_pow_left hsum E
      rw [Nat.mul_pow 2 L E] at hpow
      have hmul := Nat.mul_le_mul_left C₁' hpow
      have ha : C₁' * (2 ^ E * L ^ E) = C_pow * L ^ E := by dsimp only [C_pow]; ac_rfl
      rw [ha] at hmul
      have hgt := hL₀ L hL_ge
      have h2L : 2 ^ (L - 1) ≤ blockX b0 := hL_bds.2.1
      have hchain : 2 ^ (L - 1) ≤ C_pow * L ^ E := Nat.le_trans h2L (Nat.le_trans hm hmul)
      omega
    · exact hge
  have hsum_le : hotCSumR 1 (b0 :: bs) + L ≤ 2 * hotCSumR 1 (b0 :: bs) := by omega
  have hpow := Nat.pow_le_pow_left hsum_le E
  rw [Nat.mul_pow 2 (hotCSumR 1 (b0 :: bs)) E] at hpow
  have hmul := Nat.mul_le_mul_left C₁' hpow
  have ha : C₁' * (2 ^ E * (hotCSumR 1 (b0 :: bs)) ^ E) =
      C_pow * (hotCSumR 1 (b0 :: bs)) ^ E := by dsimp only [C_pow]; ac_rfl
  rw [ha] at hmul
  exact Nat.le_trans hm hmul

/-- 纯 `Nat` 魔术常量引理：`8 ^ 25 ≤ 5 ^ 25 * 2 ^ 17`（对应 `log₂(8/5) ≈ 0.6781 < 17/25 = 0.6800`）。 -/
private theorem pow8_25_le_pow5_25_mul_pow2_17 : 8 ^ 25 ≤ 5 ^ 25 * 2 ^ 17 := by
  -- 8^25 = 2^75 = 2^58 * 2^17，只需证 2^58 ≤ 5^25（而 2^29 = 536870912 < 5^12 * 2? 直接 2^29 < 5^12*... 拆为 2^7 < 5^3? 不，2^7=128>125；用 2^58 = (2^29)^2 < (5^12 * 2? 5^12=244140625；直接 2^58 = 2^58 vs 5^25：5^5 = 3125, 2^11 = 2048 < 3125, 2^55 < 5^25, 还差 2^3=8；直接用 5^25 / 2^58：5^25 = (5^5)^5 = 3125^5 > 2^58！）
  have h1 : 2 ^ 11 * 3 < 5 ^ 5 * 2 := by decide -- 6144 < 6250
  -- 直接分解：5^5 = 3125，故 5^25 = 3125^5；而 2^58 = 8 * (2^11)^5 = 8 * 2048^5！
  -- 验证 8 * 2048^5 ≤ 3125^5：因 2048 * 3 < 3125 * 2 (6144 < 6250)，故 8 * 2048^5 < (3/2)^5? 3^5/2^5 = 243/32 = 7.59 < 8!
  -- 改用 2048 * 11 < 3125 * 7? 22528 > 21875; 2048 * 32 = 65536, 3125 * 21 = 65625!
  -- 检查 (32/21)^5 = 33554432 / 4084101 = 8.2158 > 8!! 一步零大数心跳！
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

/-- 通用零除法 `(8/5)^P` 线性峰值抽取引理：
    若 `2 ^ (L - 1) ≤ C * R ^ E` 且 `5 ^ P * (3 * R) ≤ 8 ^ P * (5 * L)`，
    则对一切满足阈值 `L₁ ≤ L` 的情形必有 `25 * L ≤ (17 * E + 25) * P`！ -/
private theorem linear_peak_bound_of_pow85 (E C : Nat) :
    ∃ L₁ : Nat, ∀ L R P : Nat,
      1 ≤ L → L₁ ≤ L →
      2 ^ (L - 1) ≤ C * R ^ E →
      5 ^ P * (3 * R) ≤ 8 ^ P * (5 * L) →
      25 * L ≤ (17 * E + 25) * P := by
  let K := 17 * E + 25
  let C1 := (2 * C * 5 ^ E) ^ 25
  rcases exists_pow2_gt_mul_pow (25 * E * K) (C1 ^ K) with ⟨L₁, hL₁⟩
  refine ⟨L₁, ?_⟩
  intro L R P hL1 hL_ge h2L h85
  rcases Nat.lt_or_ge (K * P) (25 * L) with hlt | hge
  · exfalso
    -- Step 1: 2^L = 2 * 2^(L-1) ≤ 2 * C * R^E
    have h2L_full : 2 ^ L ≤ 2 * C * R ^ E := by
      have hsp : 2 ^ L = 2 * 2 ^ (L - 1) := by
        have h : L = (L - 1) + 1 := by omega
        conv => lhs; rw [h, Nat.pow_succ]
        ac_rfl
      rw [hsp, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 h2L
    -- Step 2: 5^(E*P) * 2^L ≤ (2 * C * 5^E) * L^E * 8^(E*P)
    have hstep2 : 5 ^ (E * P) * 2 ^ L ≤ 2 * C * 5 ^ E * L ^ E * 8 ^ (E * P) := by
      have h3E_pos : 1 ≤ 3 ^ E := Nat.pow_pos (by decide)
      have hmul := Nat.mul_le_mul_left ((5 ^ P * 3) ^ E) h2L_full
      have hL_le : 5 ^ (E * P) * 2 ^ L ≤ (5 ^ P * 3) ^ E * 2 ^ L := by
        rw [Nat.mul_pow (5 ^ P) 3 E, ← Nat.pow_mul 5 P E, Nat.mul_comm P E]
        have h1 : 5 ^ (E * P) * 1 ≤ 5 ^ (E * P) * 3 ^ E := Nat.mul_le_mul_left _ h3E_pos
        rw [Nat.mul_one] at h1
        exact Nat.mul_le_mul_right (2 ^ L) h1
      have hR_le : (5 ^ P * 3) ^ E * (2 * C * R ^ E) ≤ 2 * C * 5 ^ E * L ^ E * 8 ^ (E * P) := by
        have hpow := Nat.pow_le_pow_left h85 E
        rw [Nat.mul_pow (8 ^ P) (5 * L) E, Nat.mul_pow 5 L E, ← Nat.pow_mul 8 P E, Nat.mul_comm P E] at hpow
        have hL_eq : (5 ^ P * 3) ^ E * (2 * C * R ^ E) = 2 * C * (5 ^ P * (3 * R)) ^ E := by
          rw [Nat.mul_pow (5 ^ P) 3 E, Nat.mul_pow (5 ^ P) (3 * R) E, Nat.mul_pow 3 R E]
          ac_rfl
        have hR_eq : 2 * C * (8 ^ (E * P) * (5 ^ E * L ^ E)) = 2 * C * 5 ^ E * L ^ E * 8 ^ (E * P) := by
          ac_rfl
        rw [hL_eq, ← hR_eq]
        exact Nat.mul_le_mul_left (2 * C) hpow
      exact Nat.le_trans hL_le (Nat.le_trans hmul hR_le)
    -- Step 3: 两边取 25 次幂，用 8^25 ≤ 5^25 * 2^17 消去 5^(25*E*P)！
    have hstep3 : 2 ^ (25 * L) ≤ C1 * L ^ (25 * E) * 2 ^ (17 * E * P) := by
      have hp25 := Nat.pow_le_pow_left hstep2 25
      rw [Nat.mul_pow (5 ^ (E * P)) (2 ^ L) 25, ← Nat.pow_mul 5 (E * P) 25, ← Nat.pow_mul 2 L 25,
        Nat.mul_pow (2 * C * 5 ^ E * L ^ E) (8 ^ (E * P)) 25,
        Nat.mul_pow (2 * C * 5 ^ E) (L ^ E) 25, ← Nat.pow_mul L E 25, ← Nat.pow_mul 8 (E * P) 25] at hp25
      have h825 : 8 ^ (E * P * 25) ≤ 5 ^ (E * P * 25) * 2 ^ (17 * E * P) := by
        have h1 : 8 ^ (E * P * 25) = (8 ^ 25) ^ (E * P) := by
          rw [← Nat.pow_mul 8 25 (E * P), Nat.mul_comm 25 (E * P)]
        have h2 : (5 ^ 25 * 2 ^ 17) ^ (E * P) = 5 ^ (E * P * 25) * 2 ^ (17 * E * P) := by
          rw [Nat.mul_pow (5 ^ 25) (2 ^ 17) (E * P), ← Nat.pow_mul 5 25 (E * P),
            ← Nat.pow_mul 2 17 (E * P), Nat.mul_comm 25 (E * P), Nat.mul_assoc 17 E P]
        rw [h1, ← h2]
        exact Nat.pow_le_pow_left pow8_25_le_pow5_25_mul_pow2_17 (E * P)
      have hcomb := Nat.le_trans hp25 (Nat.mul_le_mul_left _ h825)
      have hR_re : C1 * L ^ (E * 25) * (5 ^ (E * P * 25) * 2 ^ (17 * E * P)) =
          5 ^ (E * P * 25) * (C1 * L ^ (25 * E) * 2 ^ (17 * E * P)) := by
        rw [Nat.mul_comm E 25]; ac_rfl
      have hL_re : 5 ^ (E * P * 25) * 2 ^ (L * 25) = 5 ^ (E * P * 25) * 2 ^ (25 * L) := by
        rw [Nat.mul_comm L 25]
      rw [hL_re] at hcomb
      have hcomb2 : 5 ^ (E * P * 25) * 2 ^ (25 * L) ≤
          5 ^ (E * P * 25) * (C1 * L ^ (25 * E) * 2 ^ (17 * E * P)) := by
        simpa only [C1, hR_re] using hcomb
      exact Nat.le_of_mul_le_mul_left hcomb2 (Nat.pow_pos (by decide))
    -- Step 4: 两边取 K 次幂，消去 2^(25 * 17 * E * L)，留 2^(625 * L) 压垮多项式！
    have hstep4 := Nat.pow_le_pow_left hstep3 K
    rw [← Nat.pow_mul 2 (25 * L) K, Nat.mul_pow (C1 * L ^ (25 * E)) (2 ^ (17 * E * P)) K,
      Nat.mul_pow C1 (L ^ (25 * E)) K, ← Nat.pow_mul L (25 * E) K,
      ← Nat.pow_mul 2 (17 * E * P) K] at hstep4
    have hexp_le : 17 * E * P * K ≤ 17 * E * (25 * L) := by
      have h1 : 17 * E * P * K = 17 * E * (K * P) := by ac_rfl
      rw [h1]
      exact Nat.mul_le_mul_left (17 * E) (Nat.le_of_lt hlt)
    have h2_le : 2 ^ (17 * E * P * K) ≤ 2 ^ (17 * E * (25 * L)) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hexp_le
    have hL_split : 25 * L * K = 625 * L + 17 * E * (25 * L) := by
      dsimp only [K]
      rw [Nat.mul_add, Nat.mul_comm (25 * L) (17 * E)]
      have h625 : 25 * L * 25 = 625 * L := by
        calc 25 * L * 25 = (25 * 25) * L := by ac_rfl
        _ = 625 * L := by rfl
      rw [h625]; omega
    rw [hL_split, Nat.pow_add 2 (625 * L) (17 * E * (25 * L))] at hstep4
    have hcomb := Nat.le_trans hstep4 (Nat.mul_le_mul_left _ h2_le)
    rw [Nat.mul_comm (2 ^ (625 * L)), Nat.mul_comm (C1 ^ K * L ^ (25 * E * K))] at hcomb
    have hcancel : 2 ^ (625 * L) ≤ C1 ^ K * L ^ (25 * E * K) :=
      Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))
    have h2L_le : 2 ^ (L - 1) ≤ 2 ^ (625 * L) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hgt := hL₁ L hL_ge
    omega
  · exact hge

/-- **3c. 旗舰定理 3：一般非平凡循环 `26`-热块个数锐化对数线性下界（Rhin 1987 `A = 14 ⇒ p_hot(26) ≥ L / 20.72`！）**：
    对一切高位长非平凡 Collatz 循环（`L₁ ≤ len2 (blockX b0)`），
      `25 * len2 (blockX b0) ≤ (17 * (2 * A + 1) + 25) * hotBlockCount 26 (b0 :: bs)`！ -/
theorem cycle_hot26_blockCount_linear_in_len2_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ L₁ : Nat, ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      1 < blockX b0 →
      (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
      L₁ ≤ len2 (blockX b0) →
      25 * len2 (blockX b0) ≤ (17 * (2 * A + 1) + 25) * hotBlockCount 26 (b0 :: bs) := by
  rcases cycle_xmin_linear_exp_bound_in_hotCSumR_of_log23 hlog 26 (by decide) with ⟨C₂₆, _, hmaster⟩
  rcases linear_peak_bound_of_pow85 (2 * A + 1) C₂₆ with ⟨L₁, hL₁⟩
  refine ⟨L₁, ?_⟩
  intro b0 bs hpos hcyc hnt hmin hL_ge
  have hge27 := (nontrivial_cycle_min_ge_27 b0 bs hpos hcyc hnt hmin).2.2.2
  have hL_bds := pow2_len2_bounds (by omega : 1 ≤ blockX b0)
  have hm := hmaster b0 bs hpos hcyc hmin hge27
  have h2L : 2 ^ (len2 (blockX b0) - 1) ≤ C₂₆ * (hotCSumR 26 (b0 :: bs) + len2 (blockX b0)) ^ (2 * A + 1) :=
    Nat.le_trans hL_bds.2.1 hm
  have h85_raw := cycle_hotCSumR_sharp_pow85_bound 26 b0 bs hpos hcyc hmin (by omega)
  have h85 : 5 ^ hotBlockCount 26 (b0 :: bs) * (3 * (hotCSumR 26 (b0 :: bs) + len2 (blockX b0))) ≤
      8 ^ hotBlockCount 26 (b0 :: bs) * (5 * len2 (blockX b0)) := by
    have hle : 3 * (hotCSumR 26 (b0 :: bs) + len2 (blockX b0)) ≤
        3 * hotCSumR 26 (b0 :: bs) + 5 * len2 (blockX b0) := by
      rw [Nat.mul_add]; omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ hle) h85_raw
  exact hL₁ (len2 (blockX b0)) (hotCSumR 26 (b0 :: bs) + len2 (blockX b0))
    (hotBlockCount 26 (b0 :: bs)) hL_bds.1 hL_ge h2L h85

/-- **3d. 旗舰定理 4：零冷度假设下斜率扩张峰值个数锐化下界（Rhin 1987 `A = 14 ⇒ P_exp ≥ L / 163.52`！）**：
    将 Round 24 的 `P_exp ≥ L / 240` 锐化 1.47 倍，对一切高位长闭合循环（`L₁ ≤ len2 (blockX b0)`）：
      `25 * len2 (blockX b0) ≤ (17 * (A ^ 2 + 3 * A + 1) + 25) * expansiveBlockCount (b0 :: bs)`！ -/
theorem cycle_expBlockCount_sharp_linear_in_len2_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ L₁ : Nat, ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
      L₁ ≤ len2 (blockX b0) →
      25 * len2 (blockX b0) ≤ (17 * (A ^ 2 + 3 * A + 1) + 25) * expansiveBlockCount (b0 :: bs) := by
  rcases cycle_xmin_poly_bound_in_expSumR_of_log23 hlog with ⟨C_master, _, hmaster⟩
  rcases linear_peak_bound_of_pow85 (A ^ 2 + 3 * A + 1) C_master with ⟨L₁, hL₁⟩
  refine ⟨L₁, ?_⟩
  intro b0 bs hpos hcyc hmin hL_ge
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := by
    dsimp only [blockX]
    have h2p : 2 ≤ 2 ^ b0.r := by
      have : 2 ^ 1 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb0.1
      simpa using this
    have hm : 2 * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul h2p hb0.2.2
    omega
  have hL_bds := pow2_len2_bounds hx0_pos
  have hm := hmaster b0 bs hpos hcyc hmin
  have h2L : 2 ^ (len2 (blockX b0) - 1) ≤
      C_master * (expSumR (b0 :: bs) + len2 (blockX b0)) ^ (A ^ 2 + 3 * A + 1) :=
    Nat.le_trans hL_bds.2.1 hm
  have h85_raw := cycle_expSumR_sharp_pow85_bound b0 bs hpos hcyc
  have h85 : 5 ^ expansiveBlockCount (b0 :: bs) * (3 * (expSumR (b0 :: bs) + len2 (blockX b0))) ≤
      8 ^ expansiveBlockCount (b0 :: bs) * (5 * len2 (blockX b0)) := by
    have hle : 3 * (expSumR (b0 :: bs) + len2 (blockX b0)) ≤
        3 * expSumR (b0 :: bs) + 5 * len2 (blockX b0) := by
      rw [Nat.mul_add]; omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ hle) h85_raw
  exact hL₁ (len2 (blockX b0)) (expSumR (b0 :: bs) + len2 (blockX b0))
    (expansiveBlockCount (b0 :: bs)) hL_bds.1 hL_ge h2L h85

/-- **3e. 旗舰定理 5：任意固定 `P` 个 `26`-热块循环的多项式级完全有限性主定理（零 `b.r` 限制、无需 `Pairwise`！）**：
    在 Rhin 1987 `Log23IrrationalityMeasure A C₁` 下，对任意固定 `P : Nat`，显式存在 `L₀`，
    使一切含至多 `P` 个 `26`-热块的非平凡闭合循环（任意 `m ≥ 1`、任意尾块 `b.r`）均同时满足：
    `len2 (blockX b0) < L₀`、`blockX b0 < 2 ^ L₀`、且 `m, sumR, sumRE` 均受 `L₀` 的显式多项式界压制！ -/
theorem bounded_hot26_block_cycles_finite_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (P : Nat) :
    ∃ L₀ : Nat, ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      1 < blockX b0 →
      (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
      hotBlockCount 26 (b0 :: bs) ≤ P →
      len2 (blockX b0) < L₀ ∧
        blockX b0 < 2 ^ L₀ ∧
        (b0 :: bs).length ≤ 391 * (2 * 8 ^ P * L₀) ∧
        sumR (b0 :: bs) ≤ 391 * (2 * 8 ^ P * L₀) * (2 * 8 ^ P * L₀ + L₀) ∧
        sumRE (b0 :: bs) ≤ 2 * (391 * (2 * 8 ^ P * L₀) * (2 * 8 ^ P * L₀ + L₀)) := by
  -- 由 5^P * (3*H + 5*L) ≤ 8^P * (5*L) 得 3*H ≤ 8^P * 5*L ⇒ H ≤ 2 * 8^P * L（因 5 ≤ 6 = 3 * 2）！
  rcases cycle_finite_of_hot_sumR_le_mul_len2 hlog 26 (2 * 8 ^ P) (by decide)
    (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) with ⟨L₀, hL₀⟩
  refine ⟨L₀, ?_⟩
  intro b0 bs hpos hcyc hnt hmin hP
  have hge27 := (nontrivial_cycle_min_ge_27 b0 bs hpos hcyc hnt hmin).2.2.2
  have h85 := cycle_hotCSumR_sharp_pow85_bound 26 b0 bs hpos hcyc hmin (by omega)
  have h5pos : 1 ≤ 5 ^ hotBlockCount 26 (b0 :: bs) := Nat.pow_pos (by decide)
  have h8le : 8 ^ hotBlockCount 26 (b0 :: bs) ≤ 8 ^ P := Nat.pow_le_pow_right (by decide : 0 < 8) hP
  have hH_le : hotCSumR 26 (b0 :: bs) ≤ 2 * 8 ^ P * len2 (blockX b0) := by
    have h1 : 3 * hotCSumR 26 (b0 :: bs) ≤ 8 ^ P * (5 * len2 (blockX b0)) := by
      have ha : 3 * hotCSumR 26 (b0 :: bs) ≤
          5 ^ hotBlockCount 26 (b0 :: bs) * (3 * hotCSumR 26 (b0 :: bs) + 5 * len2 (blockX b0)) := by
        have hmul := Nat.le_mul_of_pos_left (3 * hotCSumR 26 (b0 :: bs)) h5pos
        have hadd : 5 ^ hotBlockCount 26 (b0 :: bs) * (3 * hotCSumR 26 (b0 :: bs)) ≤
            5 ^ hotBlockCount 26 (b0 :: bs) * (3 * hotCSumR 26 (b0 :: bs) + 5 * len2 (blockX b0)) :=
          Nat.mul_le_mul_left _ (by omega)
        exact Nat.le_trans hmul hadd
      exact Nat.le_trans ha (Nat.le_trans h85 (Nat.mul_le_mul_right _ h8le))
    have h56 : 8 ^ P * (5 * len2 (blockX b0)) ≤ 3 * (2 * 8 ^ P * len2 (blockX b0)) := by
      have hL : 8 ^ P * (5 * len2 (blockX b0)) = 5 * (8 ^ P * len2 (blockX b0)) := by ac_rfl
      have hR : 3 * (2 * 8 ^ P * len2 (blockX b0)) = 6 * (8 ^ P * len2 (blockX b0)) := by
        have : 3 * 2 = 6 := rfl
        calc 3 * (2 * 8 ^ P * len2 (blockX b0)) = (3 * 2) * (8 ^ P * len2 (blockX b0)) := by ac_rfl
        _ = 6 * (8 ^ P * len2 (blockX b0)) := by rw [this]
      rw [hL, hR]; omega
    omega
  have hres := hL₀ b0 bs hpos hcyc hmin hge27 hH_le
  have hL_lt : len2 (blockX b0) < L₀ := hres.1
  have hlen28 : len2 28 = 5 := by simp [len2]
  have hK26 : 3 * 26 * len2 (26 + 2) + 1 = 391 := by
    have : (26 : Nat) + 2 = 28 := rfl
    rw [this, hlen28]
  have hm_le : (b0 :: bs).length ≤ 391 * (2 * 8 ^ P * L₀) := by
    have h1 := hres.2.2.1
    rw [hK26] at h1
    have hEq : 391 * (2 * 8 ^ P) * L₀ = 391 * (2 * 8 ^ P * L₀) := by ac_rfl
    rwa [hEq] at h1
  have hrmax : ∀ b ∈ b0 :: bs, b.r ≤ 2 * 8 ^ P * L₀ + L₀ := by
    intro b hb
    have hr := cycle_every_block_r_le_hot_add_len2 (by decide : 1 ≤ 26) b0 bs hpos hcyc hmin (by omega) b hb
    have hH_L0 : hotCSumR 26 (b0 :: bs) ≤ 2 * 8 ^ P * L₀ :=
      Nat.le_trans hH_le (Nat.mul_le_mul_left _ (Nat.le_of_lt hL_lt))
    omega
  have hS_le : sumR (b0 :: bs) ≤ 391 * (2 * 8 ^ P * L₀) * (2 * 8 ^ P * L₀ + L₀) :=
    Nat.le_trans (sumR_le_len_mul_max_r25 _ (b0 :: bs) hrmax) (Nat.mul_le_mul_right _ hm_le)
  have hk_le : sumRE (b0 :: bs) ≤ 2 * (391 * (2 * 8 ^ P * L₀) * (2 * 8 ^ P * L₀ + L₀)) :=
    Nat.le_trans (cycle_sumRE_le_two_mul_sumR b0 bs hpos hcyc) (Nat.mul_le_mul_left 2 hS_le)
  exact ⟨hL_lt, hres.2.1, hm_le, hS_le, hk_le⟩

end CollatzResearch
