import CollatzResearch.ExactCarryAutomatonAndWaterfalls

/-!
# Round 20：单调收缩块定理、全局 `m < 2 S_hot` 破障碍 VI 定理与任意 `m` 单峰循环有限性

本模块完全非穷举、纯代数地推进半壁 II（队列 A2）的五项核心结构突破：

1. **单调收缩块定理与上升块精确缺口**：
   - `contractive_block_nonincreasing`：任意斜率收缩块（`3^r < 2^(r+e)`）在整数上恒满足 `x' ≤ x`
     （绝不可能严格上升，即使只上升 1 也不行！）；
   - `contractive_block_strict_descent_of_ne`：非不动点的奇-奇收缩跃迁必满足 `x' + 2 ≤ x`
     且 `2 * 2^(r+e) + (3^r - 2^r) ≤ (2^(r+e) - 3^r) * x`；
   - `upward_block_must_be_expansive`：任意上升块（`x < x'`）必扩张（`2^(r+e) < 3^r`），
     且奇-奇上升强制 `3^r + 2^r ≤ (3^r - 2^(r+e)) * x'`；
   - `single_expansive_block_min_at_head`：仅含 1 个扩张块的任意 `m`-块循环自动单峰（极小值在 `b0`）。
2. **循环全局极小值无穷举抬升 `11 ≤ x_min` 与全 `10`-冷块无限混合族无解**：
   - `nontrivial_cycle_min_ge_eleven`：联合 `7 ≤ x_min`、`x_min ≠ 7`、`3 ∤ x_min` 与奇偶性，
     纯结构证出一切非平凡循环满足 `11 ≤ x_min`（零穷举！）；
   - `no_nontrivial_cycle_all_c10_cold`：排除全部由任意 `10`-冷块混编而成的任意 `m`-块循环。
3. **自适应三路望远镜界（`p_exp` vs `p_near(c)` 分离）**：
   - `multi_hot_block_3way_bound`：把 `c`-热块细分为扩张块（`p_exp`）与近渐近收缩块（`p_near(c)`），
     彻底剥除全部收缩热块的 `(c + 1)` 系数：
     `(2^k - 3^S) * x_min ≤ c * (2^k - 3^S) + ((c + 1) * p_exp + p_near(c)) * 2^k`。
4. **正面击穿障碍 VI：任意 `m`-块循环的全局块数线性控制定理（无条件！）**：
   - `cold1_block_shift_contraction`：一切 `1`-冷块（任意 `r, e`！）均满足 `4 * (x' - 1) ≤ 3 * (x - 1)`；
   - `hot1_block_shift_bound`：一切 `e ≥ 1, x ≥ 3` 的块均满足 `2^r * (x' - 1) < 3^r * (x - 1)`；
   - `cycle_cold1_lt_three_halves_hot1` & `cycle_total_blocks_lt_two_hot1_sumR`：
     对**一切**非平凡 `m`-块循环，无条件成立 `2 * m_cold(1) < 3 * S_hot(1)` 且 **`m < 2 * S_hot(1)`**！
5. **任意 `m ≥ 1` 的 `(r₀; 1, ..., 1)` 单高游程块尾循环完全有限性定理（仅依赖 `Log23IrrationalityMeasure A C₁`，零穷举！）**：
   - 精确范围说明：本节假设 `∀ b ∈ bs, b.r = 1`（一个任意 `r₀`-块 + 任意多个 `r = 1` 尾块，
     覆盖全部任意块数 `m ≥ 1`；注：含 `r ≥ 2` 收缩尾块如 `(2,2)`、`(3,2)` 的更广单扩张块循环尚未被本条覆盖）；
   - `unimodal_tail_and_steps_bound`（`2 * L < 3 * r₀` 与 `k ≤ 5 * r₀`）；
   - `unimodal_exp_vs_poly_baker_bound`（`2^(r₀ - 1) * u₀ ≤ C₁ * (5 * r₀)^A`）；
   - `two_block_r1_exp_vs_poly_baker_bound`（`2^r₀ * u₀ < 4 * C₁ * (2 * r₀ + 2)^A`）；
   - `unimodal_cycles_finite_of_log23`：构造性显式给出上界 `R₀(A, C₁)`，对任意 `(A, C₁)`
     （特别在 Rhin 1987 已严谨证明的有效参数 `A = 14, C₁ = 458` 下）同时锁死该无限族的 `r₀, m, k, x₀`！
-/

namespace CollatzResearch

private theorem pow_lt_pow_left_r20 {a b : Nat} (hab : a < b) :
    ∀ n : Nat, 1 ≤ n → a ^ n < b ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    cases n with
    | zero => simpa using hab
    | succ k =>
      have hk := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ (k + 1) * a ≤ a ^ (k + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt hab)
      have h2 : a ^ (k + 1) * b < b ^ (k + 1) * b :=
        Nat.mul_lt_mul_of_pos_right hk (by omega)
      exact Nat.lt_of_le_of_lt h1 h2

/-! ## 第一节：单调收缩块定理与上升块扩张强制性 -/

/-- **1a. 单调收缩块定理**：
    任意斜率收缩块（`3^r < 2^(r + e)`）在自然数跃迁 `2^(r+e) * x' = 3^r * x + (3^r - 2^r)` 下
    恒满足 `x' ≤ x`（绝不可能严格上升！）。 -/
theorem contractive_block_nonincreasing {r e x x' : Nat} (hr : 1 ≤ r)
    (hcontr : 3 ^ r < 2 ^ (r + e))
    (htr : 2 ^ (r + e) * x' = 3 ^ r * x + (3 ^ r - 2 ^ r)) :
    x' ≤ x := by
  have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
  have h2pos : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
  rcases Nat.lt_or_ge x x' with hlt | hge
  · have h1 : x + 1 ≤ x' := hlt
    have hmul1 : 2 ^ (r + e) * (x + 1) ≤ 2 ^ (r + e) * x' :=
      Nat.mul_le_mul_left (2 ^ (r + e)) h1
    have hmul2 : 3 ^ r * (x + 1) < 2 ^ (r + e) * (x + 1) :=
      Nat.mul_lt_mul_of_pos_right hcontr (by omega)
    have h3exp : 3 ^ r * (x + 1) = 3 ^ r * x + 3 ^ r := by
      rw [Nat.mul_add, Nat.mul_one]
    have _ := hr
    omega
  · exact hge

/-- **1b. 非不动点奇-奇收缩块严格下降 `≥ 2` 与固定点下界**：
    若收缩块满足 `x ≠ x'` 且 `x, x'` 皆奇，则 `x' + 2 ≤ x` 且
    `2 * 2^(r + e) + (3^r - 2^r) ≤ (2^(r + e) - 3^r) * x`。 -/
theorem contractive_block_strict_descent_of_ne {r e x x' : Nat} (hr : 1 ≤ r)
    (hcontr : 3 ^ r < 2 ^ (r + e)) (hne : x ≠ x')
    (hx_odd : x % 2 = 1) (hx'_odd : x' % 2 = 1)
    (htr : 2 ^ (r + e) * x' = 3 ^ r * x + (3 ^ r - 2 ^ r)) :
    x' + 2 ≤ x ∧ 2 * 2 ^ (r + e) + (3 ^ r - 2 ^ r) ≤ (2 ^ (r + e) - 3 ^ r) * x := by
  have hle := contractive_block_nonincreasing hr hcontr htr
  have hdrop : x' + 2 ≤ x := by omega
  have hmul : 2 ^ (r + e) * (x' + 2) ≤ 2 ^ (r + e) * x :=
    Nat.mul_le_mul_left (2 ^ (r + e)) hdrop
  rw [Nat.mul_add, htr] at hmul
  rw [Nat.mul_sub_right_distrib]
  have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
  have hcomm : 2 ^ (r + e) * 2 = 2 * 2 ^ (r + e) := Nat.mul_comm _ _
  omega

/-- **1c. 上升块必扩张定理与精确下缺口**：
    若块跃迁严格上升（`x < x'`），则必为扩张块（`2^(r+e) < 3^r`）；
    若 `x, x'` 皆奇（故 `x + 2 ≤ x'`），则更强地满足 `3^r + 2^r ≤ (3^r - 2^(r+e)) * x'`！ -/
theorem upward_block_must_be_expansive {r e x x' : Nat} (hr : 1 ≤ r)
    (hup : x < x') (htr : 2 ^ (r + e) * x' = 3 ^ r * x + (3 ^ r - 2 ^ r)) :
    2 ^ (r + e) < 3 ^ r := by
  have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
  have h2pos : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
  rcases Nat.lt_or_ge (2 ^ (r + e)) (3 ^ r) with hlt | hge
  · exact hlt
  · have hmul1 : 3 ^ r * x' ≤ 2 ^ (r + e) * x' := Nat.mul_le_mul_right x' hge
    have hmul2 : 3 ^ r * (x + 1) ≤ 3 ^ r * x' := Nat.mul_le_mul_left (3 ^ r) hup
    rw [Nat.mul_add, Nat.mul_one] at hmul2
    have _ := hr
    omega

theorem upward_odd_block_gap {r e x x' : Nat} (hr : 1 ≤ r)
    (hup : x < x') (hx_odd : x % 2 = 1) (hx'_odd : x' % 2 = 1)
    (htr : 2 ^ (r + e) * x' = 3 ^ r * x + (3 ^ r - 2 ^ r)) :
    2 ^ (r + e) < 3 ^ r ∧ 3 ^ r + 2 ^ r ≤ (3 ^ r - 2 ^ (r + e)) * x' := by
  have hexp := upward_block_must_be_expansive hr hup htr
  have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
  have hstep : x + 2 ≤ x' := by omega
  have hmul : 3 ^ r * (x + 2) ≤ 3 ^ r * x' := Nat.mul_le_mul_left (3 ^ r) hstep
  rw [Nat.mul_add] at hmul
  rw [Nat.mul_sub_right_distrib]
  have hcomm : 3 ^ r * 2 = 2 * 3 ^ r := Nat.mul_comm _ _
  omega

/-- 辅助：沿全部为斜率收缩块的合法链，终点 `x_end ≤` 链中每一个块起点。 -/
private theorem contractive_chain_end_le_all :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ 3 ^ b.r < 2 ^ (b.r + b.e)) →
      ∀ b ∈ bs, 2 ^ r_end * u_end - 1 ≤ blockX b := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ hb; cases hb
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hall
    have hb_prop := hall b (List.mem_cons_self _ _)
    cases rest with
    | nil =>
      rcases hvc with ⟨_, htr⟩
      have hxtr := block_x_transition_eq hb_prop.2.2.1 hu_end htr
      have hle := contractive_block_nonincreasing hb_prop.1 hb_prop.2.2.2 hxtr
      intro x hx
      cases hx with
      | head => exact hle
      | tail _ hnil => cases hnil
    | cons b1 tail =>
      rcases hvc with ⟨_, htr, hrest⟩
      have hb1_prop := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hxtr := block_x_transition_eq hb_prop.2.2.1 hb1_prop.2.2.1 htr
      have hle_b1 := contractive_block_nonincreasing hb_prop.1 hb_prop.2.2.2 hxtr
      have hall_tail : ∀ x ∈ b1 :: tail, 1 ≤ x.r ∧ 1 ≤ x.e ∧ 1 ≤ x.u ∧ 3 ^ x.r < 2 ^ (x.r + x.e) :=
        fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hrec := ih r_end u_end hrest hr_end hu_end hall_tail
      have hend_le_b1 := hrec b1 (List.mem_cons_self _ _)
      intro x hx
      cases hx with
      | head => exact Nat.le_trans hend_le_b1 hle_b1
      | tail _ hmem => exact hrec x hmem

/-- **1d. 单扩张块循环自动极小在首块定理**：
    任意 `m`-块闭合循环 `b0 :: bs`，只要尾链 `bs` 全部为斜率收缩块（任意 `r_t, e_t` 满足 `3^r < 2^(r+e)`），
    则 `blockX b0` 自动为全局极小块起点（整个尾链单调下降回 `b0`）！ -/
theorem single_expansive_block_min_at_head (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (htail_contr : ∀ b ∈ bs, 3 ^ b.r < 2 ^ (b.r + b.e)) :
    ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  cases bs with
  | nil =>
    intro b hb
    cases hb with
    | head => exact Nat.le_refl _
    | tail _ hnil => cases hnil
  | cons b1 tail =>
    rcases hcyc with ⟨_, _, hrest⟩
    have hall_tail : ∀ b ∈ b1 :: tail, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ 3 ^ b.r < 2 ^ (b.r + b.e) :=
      fun b hb =>
        let hp := hpos b (List.mem_cons_of_mem _ hb)
        ⟨hp.1, hp.2.1, hp.2.2, htail_contr b hb⟩
    have hmin_tail := contractive_chain_end_le_all (b1 :: tail) b0.r b0.u hrest hb0.1 hb0.2.2 hall_tail
    intro b hb
    cases hb with
    | head => exact Nat.le_refl _
    | tail _ hmem => exact hmin_tail b hmem

/-! ## 第二节：全局极小值无穷举抬升 `11 ≤ x_min` 与全 `10`-冷块无限混合族排除 -/

/-- **2a. 非平凡闭合循环极小块起点 `11 ≤ blockX b0`（零穷举，纯结构！）**：
    联合 `nontrivial_cycle_min_ge_seven`（`7 ≤ x₀`）、`nontrivial_cycle_no_seven`（`x₀ ≠ 7`）、
    `cycle_no_element_dvd3`（`3 ∤ x₀`，排除 `9`）及奇偶性，无条件证出 `11 ≤ x₀`！ -/
theorem nontrivial_cycle_min_ge_eleven (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hnt : 1 < blockX b0)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) :
    11 ≤ blockX b0 := by
  have hge7 := nontrivial_cycle_min_ge_seven b0 bs hpos hcyc hnt hmin
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have htraj := validChain_trajectory_eq_waveSum b0 bs b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hiter : iterT (sumRE (b0 :: bs)) (blockX b0) = blockX b0 := htraj.1
  have hodd_cnt : oddCount (sumRE (b0 :: bs)) (blockX b0) = sumR (b0 :: bs) := htraj.2.1
  have hsumR_pos : 1 ≤ sumR (b0 :: bs) := by simp only [sumR]; omega
  have hodd1 : 1 ≤ oddCount (sumRE (b0 :: bs)) (blockX b0) := by omega
  have hne7 : blockX b0 ≠ 7 := by
    intro h7
    rw [h7] at hiter
    have hk1 : 1 ≤ sumRE (b0 :: bs) := by simp only [sumRE]; omega
    have hcyc_mul : ∀ m : Nat, iterT (m * sumRE (b0 :: bs)) 7 = 7 := by
      intro m
      induction m with
      | zero => simp [iterT]
      | succ m ihm =>
        rw [Nat.add_mul, Nat.one_mul, iterT_add, ihm, hiter]
    have h11 : iterT 11 7 = 1 := by decide
    have hbound1 : ∀ d : Nat, iterT d 1 ≤ 2 := by
      intro d
      have hmod : ∀ q r : Nat, r < 2 → iterT (2 * q + r) 1 = iterT r 1 := by
        intro q
        induction q with
        | zero => intro r _; simp
        | succ q ihq =>
          intro r hr
          have h2 : iterT 2 1 = 1 := by decide
          have heq : 2 * (q + 1) + r = 2 + (2 * q + r) := by omega
          rw [heq, iterT_add, h2, ihq r hr]
      have hd : d = 2 * (d / 2) + d % 2 := by omega
      rw [hd, hmod (d / 2) (d % 2) (by omega)]
      have hm : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases hm with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
    have h11k := hcyc_mul 11
    have hsplit : 11 * sumRE (b0 :: bs) = 11 + (11 * sumRE (b0 :: bs) - 11) := by omega
    rw [hsplit, iterT_add, h11] at h11k
    have hle2 := hbound1 (11 * sumRE (b0 :: bs) - 11)
    omega
  have hnd3 : ¬ (3 ∣ blockX b0) := by
    have h := cycle_no_element_dvd3 hiter hodd1 0
    simpa [iterT] using h
  have hodd_x : blockX b0 % 2 = 1 := by
    dsimp only [blockX]
    have hr' : b0.r = (b0.r - 1) + 1 := by omega
    have hpow : 2 ^ b0.r = 2 * 2 ^ (b0.r - 1) := by
      have : 2 ^ b0.r = 2 ^ ((b0.r - 1) + 1) := by rw [← hr']
      rw [this, Nat.pow_succ]; ac_rfl
    have hpos_m : 1 ≤ 2 ^ (b0.r - 1) * b0.u := Nat.mul_pos (Nat.pow_pos (by decide)) hb0.2.2
    rw [hpow, Nat.mul_assoc]; omega
  -- x₀ ≥ 7 奇，x₀ ≠ 7，3 ∤ x₀（排除 9）⇒ x₀ ≥ 11！
  have hne9 : blockX b0 ≠ 9 := by
    intro h9; apply hnd3; rw [h9]; exact ⟨3, rfl⟩
  omega

/-- **2b. 全 `10`-冷块无限混合族循环排除定理（任意 `m ≥ 1`，零穷举！）**：
    任意由 `10`-冷块（`11 * 3^r ≤ 2^r + 10 * 2^(r+e)`，覆盖全部 `(1, e≥1)`、`(2, e≥2)`、
    `(3, e≥2)`、`(4, e≥3)`、`(6, e≥4)`、`(8, e≥5)`、`(10, e≥6)` 等无限族）混编而成的
    非平凡闭合循环均不存在！ -/
theorem no_nontrivial_cycle_all_c10_cold (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hnt : 1 < blockX b0)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hcold : ∀ b ∈ b0 :: bs, IsColdBlock 10 b) :
    False := by
  have hle10 := cycle_x0_le_of_all_c_cold 10 b0 bs hpos hcyc hcold
  have hge11 := nontrivial_cycle_min_ge_eleven b0 bs hpos hcyc hnt hmin
  omega

/-! ## 第三节：自适应三路望远镜界（`p_exp` vs `p_near(c)` 彻底分离） -/

/-- 统计块表中的斜率扩张块（`2^(r + e) < 3^r`）个数 `p_exp`。 -/
def expansiveBlockCount : List Block → Nat
  | [] => 0
  | b :: bs => (if 2 ^ (b.r + b.e) < 3 ^ b.r then 1 else 0) + expansiveBlockCount bs

/-- 统计块表中的近渐近收缩 `c`-热块（`3^r ≤ 2^(r + e)` 且非 `c`-冷块）个数 `p_near(c)`。 -/
def nearContractiveHotCount (c : Nat) : List Block → Nat
  | [] => 0
  | b :: bs =>
      (if (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e) then 0
       else if 2 ^ (b.r + b.e) < 3 ^ b.r then 0 else 1) + nearContractiveHotCount c bs

/-- 辅助引理：三路分离的后缀净热部上界。
    关键：收缩热块满足 `3^r ≤ 2^(r+e)`，故 `(c+1)*3^r - (2^r + c*2^(r+e)) ≤ 3^r - 2^r < 3^r`，
    权重系数从 `c + 1` 严格降至 **`1`**！ -/
private theorem waveHot_sub_waveCold_le_3way (c : Nat) :
    ∀ bs : List Block,
      (∀ (b : Block) (rest : List Block),
        (∃ pref : List Block, pref ++ (b :: rest) = bs) →
        3 ^ sumR (b :: rest) ≤ 2 ^ sumRE (b :: rest)) →
      waveHot c bs ≤
        waveCold c bs +
          ((c + 1) * expansiveBlockCount bs + nearContractiveHotCount c bs) * 2 ^ sumRE bs := by
  intro bs
  induction bs with
  | nil => intro _; simp [waveHot, waveCold, expansiveBlockCount, nearContractiveHotCount]
  | cons b rest ih =>
    intro hsuff
    have hfull : 3 ^ sumR (b :: rest) ≤ 2 ^ sumRE (b :: rest) :=
      hsuff b rest ⟨[], rfl⟩
    have hrest_suff : ∀ (b' : Block) (r' : List Block),
        (∃ pref : List Block, pref ++ (b' :: r') = rest) →
        3 ^ sumR (b' :: r') ≤ 2 ^ sumRE (b' :: r') := by
      intro b' r' ⟨pref, hp⟩
      exact hsuff b' r' ⟨b :: pref, by simp [hp]⟩
    have hrec := ih hrest_suff
    have hmul_rec := Nat.mul_le_mul_left (2 ^ (b.r + b.e)) hrec
    rw [Nat.mul_add] at hmul_rec
    have hpow_re : 2 ^ (b.r + b.e) * 2 ^ sumRE rest = 2 ^ sumRE (b :: rest) := by
      simp only [sumRE, Nat.pow_add]
    have hpow_r : 3 ^ sumR rest * 3 ^ b.r = 3 ^ sumR (b :: rest) := by
      simp only [sumR, Nat.pow_add]; ac_rfl
    have hterm_rec :
        2 ^ (b.r + b.e) *
          (((c + 1) * expansiveBlockCount rest + nearContractiveHotCount c rest) * 2 ^ sumRE rest) =
        ((c + 1) * expansiveBlockCount rest + nearContractiveHotCount c rest) * 2 ^ sumRE (b :: rest) := by
      rw [← hpow_re]; ac_rfl
    rw [hterm_rec] at hmul_rec
    simp only [waveHot, waveCold, expansiveBlockCount, nearContractiveHotCount]
    by_cases hcold : (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e)
    · -- c-冷块：完全擦除（贡献 ≤ 0）
      have hhead : 3 ^ sumR rest * ((c + 1) * 3 ^ b.r) ≤
          3 ^ sumR rest * (2 ^ b.r + c * 2 ^ (b.r + b.e)) :=
        Nat.mul_le_mul_left _ hcold
      have hnot_exp : ¬ (2 ^ (b.r + b.e) < 3 ^ b.r) := by
        rcases Nat.lt_or_ge (2 ^ (b.r + b.e)) (3 ^ b.r) with hlt | hge
        · have hm : c * 2 ^ (b.r + b.e) ≤ c * 3 ^ b.r := Nat.mul_le_mul_left c (Nat.le_of_lt hlt)
          have h1 : (c + 1) * 3 ^ b.r = c * 3 ^ b.r + 3 ^ b.r := by
            rw [Nat.add_mul, Nat.one_mul]
          rcases Nat.eq_zero_or_pos b.r with hr0 | hrpos
          · rw [hr0] at hlt
            have h1p : 1 ≤ 2 ^ (0 + b.e) := Nat.pow_pos (by decide)
            have h30 : 3 ^ 0 = 1 := rfl
            omega
          · have h2lt3 : 2 ^ b.r < 3 ^ b.r := pow_lt_pow_left_r20 (by decide : 2 < 3) b.r hrpos
            omega
        · omega
      simp only [hcold, hnot_exp, ↓reduceIte, Nat.zero_add]
      omega
    · by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
      · -- 扩张块：贡献系数 (c + 1)
        simp only [hcold, hexp, ↓reduceIte]
        have hhead : 3 ^ sumR rest * ((c + 1) * 3 ^ b.r) ≤ (c + 1) * 2 ^ sumRE (b :: rest) := by
          have heq : 3 ^ sumR rest * ((c + 1) * 3 ^ b.r) = (c + 1) * 3 ^ sumR (b :: rest) := by
            rw [← hpow_r]; ac_rfl
          rw [heq]
          exact Nat.mul_le_mul_left (c + 1) hfull
        have hdist : ((c + 1) * (1 + expansiveBlockCount rest) + (0 + nearContractiveHotCount c rest)) *
              2 ^ sumRE (b :: rest) =
            (c + 1) * 2 ^ sumRE (b :: rest) +
              ((c + 1) * expansiveBlockCount rest + nearContractiveHotCount c rest) * 2 ^ sumRE (b :: rest) := by
          have hlin : (c + 1) * (1 + expansiveBlockCount rest) + (0 + nearContractiveHotCount c rest) =
              (c + 1) + ((c + 1) * expansiveBlockCount rest + nearContractiveHotCount c rest) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [hlin, Nat.add_mul]
        rw [hdist]
        omega
      · -- 近渐近收缩 c-热块：3^r ≤ 2^(r+e)，故系数严格降为 1（无 (c+1)！）
        simp only [hcold, hexp, ↓reduceIte, Nat.zero_add]
        have hcontr : 3 ^ b.r ≤ 2 ^ (b.r + b.e) := by omega
        have hc_cancel : c * 3 ^ b.r ≤ c * 2 ^ (b.r + b.e) := Nat.mul_le_mul_left c hcontr
        have hnet : (c + 1) * 3 ^ b.r ≤ (2 ^ b.r + c * 2 ^ (b.r + b.e)) + 3 ^ b.r := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add_right (Nat.le_trans hc_cancel (Nat.le_add_left _ _)) (3 ^ b.r)
        have hhead_net : 3 ^ sumR rest * ((c + 1) * 3 ^ b.r) ≤
            3 ^ sumR rest * (2 ^ b.r + c * 2 ^ (b.r + b.e)) + 2 ^ sumRE (b :: rest) := by
          have hm := Nat.mul_le_mul_left (3 ^ sumR rest) hnet
          rw [Nat.mul_add, hpow_r] at hm
          omega
        have hdist : ((c + 1) * expansiveBlockCount rest + (1 + nearContractiveHotCount c rest)) *
              2 ^ sumRE (b :: rest) =
            2 ^ sumRE (b :: rest) +
              ((c + 1) * expansiveBlockCount rest + nearContractiveHotCount c rest) * 2 ^ sumRE (b :: rest) := by
          have h1 : (c + 1) * expansiveBlockCount rest + (1 + nearContractiveHotCount c rest) =
              1 + ((c + 1) * expansiveBlockCount rest + nearContractiveHotCount c rest) := by omega
          rw [h1, Nat.add_mul, Nat.one_mul]
        rw [hdist]
        omega

/-- **3a. 自适应三路望远镜全局界（`p_exp` 与 `p_near(c)` 彻底分离！）**：
    对任意 `m ≥ 1` 闭合循环旋转至极小块起点 `x_min = blockX b0`，任意阈值 `c` 满足：
      `(2^k - 3^S) * x_min ≤ c * (2^k - 3^S) + ((c + 1) * p_exp + p_near(c)) * 2^k`！ -/
theorem multi_hot_block_3way_bound (c : Nat) (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) :
    (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * blockX b0 ≤
      c * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) +
        ((c + 1) * expansiveBlockCount (b0 :: bs) + nearContractiveHotCount c (b0 :: bs)) *
          2 ^ sumRE (b0 :: bs) := by
  have hb0 := hpos b0 (List.mem_cons_self b0 bs)
  have hwave := m_block_wave_sum_cycle_eq b0 bs hb0.2.2 hcyc
  have hlt : 3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs) := by
    have htraj := validChain_trajectory_eq_waveSum b0 bs b0.r b0.u hcyc hpos hb0.1 hb0.2.2
    have hgb := cycle_growth_bound htraj.1 (by rw [htraj.2.1]; simp only [sumR]; omega)
    rwa [htraj.2.1] at hgb
  have hW_eq : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * blockX b0 = waveSum (b0 :: bs) := by
    rw [Nat.mul_sub_right_distrib]
    have hle : 3 ^ sumR (b0 :: bs) * blockX b0 ≤ 2 ^ sumRE (b0 :: bs) * blockX b0 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    dsimp only [blockX] at hle ⊢
    omega
  have hsuff : ∀ (b : Block) (rest : List Block),
      (∃ pref : List Block, pref ++ (b :: rest) = b0 :: bs) →
      3 ^ sumR (b :: rest) ≤ 2 ^ sumRE (b :: rest) := by
    intro b rest ⟨pref, hpref⟩
    have hb_mem : b ∈ b0 :: bs := by
      rw [← hpref]; exact List.mem_append_right pref (List.mem_cons_self b rest)
    have hb_pos := hpos b hb_mem
    have hval_suf : ValidChain (b :: rest) b0.r b0.u := by
      have haux : ∀ (p : List Block) (s : List Block),
          ValidChain (p ++ s) b0.r b0.u → s ≠ [] → ValidChain s b0.r b0.u := by
        intro p
        induction p with
        | nil => intro s hs _; exact hs
        | cons a t ihp =>
          intro s hs hne
          cases t with
          | nil =>
            cases s with
            | nil => exact absurd rfl hne
            | cons s0 sr => exact hs.2.2
          | cons t0 tr =>
            exact ihp s hs.2.2 hne
      exact haux pref (b :: rest) (by rwa [hpref]) (by simp)
    have hb_min : 2 ^ b0.r * b0.u - 1 ≤ 2 ^ b.r * b.u - 1 := hmin b hb_mem
    exact Nat.le_of_lt (cycle_min_suffix_ballot b rest b0.r b0.u hb_pos.1 hb_pos.2.2 hb0.2.2 hval_suf hb_min)
  have h3w := waveHot_sub_waveCold_le_3way c (b0 :: bs) hsuff
  have htele := waveSum_c_shifted_telescoping c (b0 :: bs)
  have hc_sub : c * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) =
      c * 2 ^ sumRE (b0 :: bs) - c * 3 ^ sumR (b0 :: bs) :=
    Nat.mul_sub_left_distrib c _ _
  have hcle : c * 3 ^ sumR (b0 :: bs) ≤ c * 2 ^ sumRE (b0 :: bs) :=
    Nat.mul_le_mul_left c (Nat.le_of_lt hlt)
  rw [hW_eq, hc_sub]
  omega

/-! ## 第四节：正面击穿障碍 VI — 全局块数 `m < 2 * S_hot(1)` 无条件定理 -/

private theorem pow2_le_two_mul_pow3 : ∀ r : Nat, 1 ≤ r → 2 ^ r ≤ 2 * 3 ^ (r - 1) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _
    cases r with
    | zero => decide
    | succ k =>
      have hk := ih (by omega)
      have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ac_rfl
      have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ]; ac_rfl
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at hk
      rw [h2, show k + 2 - 1 = k + 1 by omega, h3]
      omega

/-- **4a. 任意 `1`-冷块满足 `4 * 3^(r - 1) ≤ 2^(r + e)` 与严格 `3/4` 移位收缩 `4 * (x' - 1) ≤ 3 * (x - 1)`**！ -/
theorem cold1_block_shift_contraction {r e x x' : Nat} (hr : 1 ≤ r)
    (hcold : 2 * 3 ^ r ≤ 2 ^ r + 2 ^ (r + e))
    (htr : 2 ^ (r + e) * x' = 3 ^ r * x + (3 ^ r - 2 ^ r)) :
    4 * 3 ^ (r - 1) ≤ 2 ^ (r + e) ∧ 4 * (x' - 1) ≤ 3 * (x - 1) := by
  have hpow23 := pow2_le_two_mul_pow3 r hr
  have hr' : r = (r - 1) + 1 := by omega
  have h3r : 3 ^ r = 3 * 3 ^ (r - 1) := by
    have : 3 ^ r = 3 ^ ((r - 1) + 1) := by rw [← hr']
    rw [this, Nat.pow_succ]; ac_rfl
  have h4le : 4 * 3 ^ (r - 1) ≤ 2 ^ (r + e) := by omega
  refine ⟨h4le, ?_⟩
  rcases Nat.eq_zero_or_pos x' with hx'0 | hx'pos
  · subst hx'0; simp
  · have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
    have hxpos : 1 ≤ x := by
      rcases Nat.eq_zero_or_pos x with hx0 | hxp
      · subst hx0; rw [Nat.mul_zero, Nat.zero_add] at htr
        have h3pos : 1 ≤ 3 ^ (r - 1) := Nat.pow_pos (by decide)
        have hcontr : 3 ^ r < 2 ^ (r + e) := by omega
        have : 2 ^ (r + e) ≤ 2 ^ (r + e) * x' := Nat.le_mul_of_pos_right _ hx'pos
        omega
      · exact hxp
    -- 2^(r+e) * (x' - 1) ≤ 3^r * (x - 1)
    have hshift : 2 ^ (r + e) * (x' - 1) ≤ 3 ^ r * (x - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_sub_left_distrib, Nat.mul_one, htr]
      omega
    have hmul : 4 * 3 ^ (r - 1) * (x' - 1) ≤ 2 ^ (r + e) * (x' - 1) :=
      Nat.mul_le_mul_right (x' - 1) h4le
    have hcomb : 3 ^ (r - 1) * (4 * (x' - 1)) ≤ 3 ^ (r - 1) * (3 * (x - 1)) := by
      have hl : 3 ^ (r - 1) * (4 * (x' - 1)) = 4 * 3 ^ (r - 1) * (x' - 1) := by ac_rfl
      have hr2 : 3 ^ (r - 1) * (3 * (x - 1)) = 3 ^ r * (x - 1) := by rw [h3r]; ac_rfl
      rw [hl, hr2]
      exact Nat.le_trans hmul hshift
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))

/-- **4b. 任意 `e ≥ 1, x ≥ 3` 块的移位上升界**：
    `2^r * (x' - 1) < 3^r * (x - 1)`（完全吸收 `x + 1` 的 `+1` 常数项！）。 -/
theorem hot1_block_shift_bound {r e x x' : Nat} (he : 1 ≤ e) (hx3 : 3 ≤ x)
    (htr : 2 ^ (r + e) * x' = 3 ^ r * x + (3 ^ r - 2 ^ r)) :
    2 ^ r * (x' - 1) < 3 ^ r * (x - 1) := by
  have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
  have h2pos : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
  have h2e : 2 ≤ 2 ^ e := by
    have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
    simpa using this
  have hpow : 2 * 2 ^ r ≤ 2 ^ (r + e) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ r)]
    exact Nat.mul_le_mul_right (2 ^ r) h2e
  have h1 : 2 * (2 ^ r * (x' - 1)) ≤ 2 ^ (r + e) * (x' - 1) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (x' - 1) hpow
  have h2 : 2 ^ (r + e) * (x' - 1) < 3 ^ r * (x + 1) := by
    have hle : 2 ^ (r + e) * (x' - 1) ≤ 2 ^ (r + e) * x' :=
      Nat.mul_le_mul_left _ (Nat.sub_le x' 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h3 : 3 ^ r * (x + 1) ≤ 2 * (3 ^ r * (x - 1)) := by
    have hlin : x + 1 ≤ 2 * (x - 1) := by omega
    have hm := Nat.mul_le_mul_left (3 ^ r) hlin
    have ha : 3 ^ r * (2 * (x - 1)) = 2 * (3 ^ r * (x - 1)) := by ac_rfl
    omega
  omega

/-- `1`-冷块计数 `m_cold(1)`。 -/
def cold1Count : List Block → Nat
  | [] => 0
  | b :: bs => (if 2 * 3 ^ b.r ≤ 2 ^ b.r + 2 ^ (b.r + b.e) then 1 else 0) + cold1Count bs

/-- `1`-热块的奇数游程总和 `S_hot(1)`。 -/
def hot1SumR : List Block → Nat
  | [] => 0
  | b :: bs => (if 2 * 3 ^ b.r ≤ 2 ^ b.r + 2 ^ (b.r + b.e) then 0 else b.r) + hot1SumR bs

private theorem cold1_add_hot1_eq_len :
    ∀ bs : List Block, cold1Count bs + hotBlockCount 1 bs = bs.length := by
  intro bs
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [cold1Count, hotBlockCount, List.length_cons]
    have h1 : (1 + 1) * 3 ^ b.r = 2 * 3 ^ b.r := by omega
    have h2 : 1 * 2 ^ (b.r + b.e) = 2 ^ (b.r + b.e) := Nat.one_mul _
    rw [h1, h2]
    by_cases hc : 2 * 3 ^ b.r ≤ 2 ^ b.r + 2 ^ (b.r + b.e) <;>
      simp only [hc, ↓reduceIte] <;> omega

private theorem two_mul_hotBlockCount1_le_hot1SumR :
    ∀ bs : List Block, (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e) →
      2 * hotBlockCount 1 bs ≤ hot1SumR bs := by
  intro bs
  induction bs with
  | nil => intro _; simp [hotBlockCount, hot1SumR]
  | cons b rest ih =>
    intro hall
    have hb := hall b (List.mem_cons_self _ _)
    have hrec := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [hotBlockCount, hot1SumR]
    have h1 : (1 + 1) * 3 ^ b.r = 2 * 3 ^ b.r := by omega
    have h2 : 1 * 2 ^ (b.r + b.e) = 2 ^ (b.r + b.e) := Nat.one_mul _
    rw [h1, h2]
    by_cases hc : 2 * 3 ^ b.r ≤ 2 ^ b.r + 2 ^ (b.r + b.e)
    · simp only [hc, ↓reduceIte]; omega
    · simp only [hc, ↓reduceIte]
      -- r = 1, e ≥ 1 必为 1-冷块，故 1-热块必有 b.r ≥ 2！
      have hr2 : 2 ≤ b.r := by
        rcases Nat.lt_or_ge b.r 2 with hlt | hge
        · have hr1 : b.r = 1 := by omega
          have h2e : 4 ≤ 2 ^ (1 + b.e) := by
            have : 2 ^ 2 ≤ 2 ^ (1 + b.e) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            simpa using this
          rw [hr1] at hc
          simp only [Nat.pow_one] at hc
          omega
        · exact hge
      omega

/-- 辅助：沿合法块链累积 `4^(m_cold) * 2^(S_hot) * (x_end - 1) ≤ 3^(m_cold + S_hot) * (x_0 - 1)`，
    且只要含至少 1 个 `1`-热块就严格 `<`！ -/
private theorem validChain_shift_product_bound :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ 3 ≤ blockX b) →
      ∀ b0 rest, bs = b0 :: rest →
      (4 ^ cold1Count bs * 2 ^ hot1SumR bs * (2 ^ r_end * u_end - 1 - 1) ≤
        3 ^ (cold1Count bs + hot1SumR bs) * (blockX b0 - 1)) ∧
      (1 ≤ hotBlockCount 1 bs →
        4 ^ cold1Count bs * 2 ^ hot1SumR bs * (2 ^ r_end * u_end - 1 - 1) <
          3 ^ (cold1Count bs + hot1SumR bs) * (blockX b0 - 1)) := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hall b0 rest' heq
    cases heq
    have hb := hall b (List.mem_cons_self _ _)
    have h1 : (1 + 1) * 3 ^ b.r = 2 * 3 ^ b.r := by omega
    have h2 : 1 * 2 ^ (b.r + b.e) = 2 ^ (b.r + b.e) := Nat.one_mul _
    cases rest with
    | nil =>
      rcases hvc with ⟨_, htr⟩
      have hxtr := block_x_transition_eq hb.2.2.1 hu_end htr
      simp only [cold1Count, hot1SumR, hotBlockCount, Nat.add_zero, h1, h2]
      by_cases hc : 2 * 3 ^ b.r ≤ 2 ^ b.r + 2 ^ (b.r + b.e)
      · simp only [hc, ↓reduceIte, Nat.pow_one, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
        have hstep := (cold1_block_shift_contraction hb.1 hc hxtr).2
        exact ⟨hstep, fun h0 => by omega⟩
      · simp only [hc, ↓reduceIte, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
        have hstep := hot1_block_shift_bound hb.2.1 hb.2.2.2 hxtr
        exact ⟨Nat.le_of_lt hstep, fun _ => hstep⟩
    | cons b1 tail =>
      rcases hvc with ⟨_, htr, hrest⟩
      have hb1 := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hxtr := block_x_transition_eq hb.2.2.1 hb1.2.2.1 htr
      have hall_tail : ∀ x ∈ b1 :: tail, 1 ≤ x.r ∧ 1 ≤ x.e ∧ 1 ≤ x.u ∧ 3 ≤ blockX x :=
        fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hrec := ih r_end u_end hrest hr_end hu_end hall_tail b1 tail rfl
      have hcold_cons : cold1Count (b :: b1 :: tail) =
          (if 2 * 3 ^ b.r ≤ 2 ^ b.r + 2 ^ (b.r + b.e) then 1 else 0) + cold1Count (b1 :: tail) := rfl
      have hhotR_cons : hot1SumR (b :: b1 :: tail) =
          (if 2 * 3 ^ b.r ≤ 2 ^ b.r + 2 ^ (b.r + b.e) then 0 else b.r) + hot1SumR (b1 :: tail) := rfl
      have hhotC_cons : hotBlockCount 1 (b :: b1 :: tail) =
          (if 2 * 3 ^ b.r ≤ 2 ^ b.r + 2 ^ (b.r + b.e) then 0 else 1) + hotBlockCount 1 (b1 :: tail) := by
        show (if (1 + 1) * 3 ^ b.r ≤ 2 ^ b.r + 1 * 2 ^ (b.r + b.e) then 0 else 1) + hotBlockCount 1 (b1 :: tail) = _
        rw [h1, h2]
      rw [hcold_cons, hhotR_cons, hhotC_cons]
      by_cases hc : 2 * 3 ^ b.r ≤ 2 ^ b.r + 2 ^ (b.r + b.e)
      · simp only [hc, ↓reduceIte, Nat.zero_add]
        have hstep : 4 * (blockX b1 - 1) ≤ 3 * (blockX b - 1) :=
          (cold1_block_shift_contraction hb.1 hc hxtr).2
        have hpow4 : 4 ^ (1 + cold1Count (b1 :: tail)) = 4 * 4 ^ cold1Count (b1 :: tail) := by
          rw [Nat.pow_add, Nat.pow_one]
        have hpow3 : 3 ^ (1 + cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) =
            3 * 3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) := by
          have : 1 + cold1Count (b1 :: tail) + hot1SumR (b1 :: tail) =
              1 + (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) := by omega
          rw [this, Nat.pow_add, Nat.pow_one]
        rw [hpow4, hpow3]
        constructor
        · have hm1 := Nat.mul_le_mul_left 4 hrec.1
          have hm2 := Nat.mul_le_mul_left (3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail))) hstep
          have ha1 : 4 * 4 ^ cold1Count (b1 :: tail) * 2 ^ hot1SumR (b1 :: tail) * (2 ^ r_end * u_end - 1 - 1) =
              4 * (4 ^ cold1Count (b1 :: tail) * 2 ^ hot1SumR (b1 :: tail) * (2 ^ r_end * u_end - 1 - 1)) := by ac_rfl
          have ha2 : 4 * (3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) * (blockX b1 - 1)) =
              3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) * (4 * (blockX b1 - 1)) := by ac_rfl
          have ha3 : 3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) * (3 * (blockX b - 1)) =
              3 * 3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) * (blockX b - 1) := by ac_rfl
          rw [ha1]; rw [ha2] at hm1; rw [ha3] at hm2
          exact Nat.le_trans hm1 hm2
        · intro hhot
          have hm1 := Nat.mul_lt_mul_of_pos_left (hrec.2 hhot) (by decide : 0 < 4)
          have hm2 := Nat.mul_le_mul_left (3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail))) hstep
          have ha1 : 4 * 4 ^ cold1Count (b1 :: tail) * 2 ^ hot1SumR (b1 :: tail) * (2 ^ r_end * u_end - 1 - 1) =
              4 * (4 ^ cold1Count (b1 :: tail) * 2 ^ hot1SumR (b1 :: tail) * (2 ^ r_end * u_end - 1 - 1)) := by ac_rfl
          have ha2 : 4 * (3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) * (blockX b1 - 1)) =
              3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) * (4 * (blockX b1 - 1)) := by ac_rfl
          have ha3 : 3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) * (3 * (blockX b - 1)) =
              3 * 3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) * (blockX b - 1) := by ac_rfl
          rw [ha1]; rw [ha2] at hm1; rw [ha3] at hm2
          exact Nat.lt_of_lt_of_le hm1 hm2
      · simp only [hc, ↓reduceIte, Nat.zero_add]
        have hstep := hot1_block_shift_bound hb.2.1 hb.2.2.2 hxtr
        have hpow2 : 2 ^ (b.r + hot1SumR (b1 :: tail)) = 2 ^ b.r * 2 ^ hot1SumR (b1 :: tail) :=
          Nat.pow_add 2 b.r _
        have hpow3 : 3 ^ (cold1Count (b1 :: tail) + (b.r + hot1SumR (b1 :: tail))) =
            3 ^ b.r * 3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) := by
          have : cold1Count (b1 :: tail) + (b.r + hot1SumR (b1 :: tail)) =
              b.r + (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) := by omega
          rw [this, Nat.pow_add]
        rw [hpow2, hpow3]
        have hstrict :
            4 ^ cold1Count (b1 :: tail) * (2 ^ b.r * 2 ^ hot1SumR (b1 :: tail)) * (2 ^ r_end * u_end - 1 - 1) <
            3 ^ b.r * 3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) * (blockX b - 1) := by
          have hm1 := Nat.mul_le_mul_left (2 ^ b.r) hrec.1
          have hm2 := Nat.mul_lt_mul_of_pos_left hstep
            (Nat.pow_pos (a := 3) (n := cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) (by decide))
          have ha1 : 4 ^ cold1Count (b1 :: tail) * (2 ^ b.r * 2 ^ hot1SumR (b1 :: tail)) * (2 ^ r_end * u_end - 1 - 1) =
              2 ^ b.r * (4 ^ cold1Count (b1 :: tail) * 2 ^ hot1SumR (b1 :: tail) * (2 ^ r_end * u_end - 1 - 1)) := by ac_rfl
          have ha2 : 2 ^ b.r * (3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) * (blockX b1 - 1)) =
              3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) * (2 ^ b.r * (blockX b1 - 1)) := by ac_rfl
          have ha3 : 3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) * (3 ^ b.r * (blockX b - 1)) =
              3 ^ b.r * 3 ^ (cold1Count (b1 :: tail) + hot1SumR (b1 :: tail)) * (blockX b - 1) := by ac_rfl
          rw [ha1]; rw [ha2] at hm1; rw [ha3] at hm2
          exact Nat.lt_of_le_of_lt hm1 hm2
        exact ⟨Nat.le_of_lt hstrict, fun _ => hstrict⟩

/-- 辅助：由 `4^L * 2^R < 3^(L + R)` 纯自然数推出 `2 * L < 3 * R`（因 `4^3 * 2^2 = 256 > 243 = 3^5`）。 -/
private theorem pow4_pow2_lt_pow3_imp_two_mul_lt_three_mul {L R : Nat}
    (hlt : 4 ^ L * 2 ^ R < 3 ^ (L + R)) : 2 * L < 3 * R := by
  rcases Nat.lt_or_ge (2 * L) (3 * R) with hok | hge
  · exact hok
  · -- 平方两边并利用 256 > 243 导出矛盾
    have hsq : (4 ^ L * 2 ^ R) * (4 ^ L * 2 ^ R) < 3 ^ (L + R) * 3 ^ (L + R) := by
      have hposL : 0 < 4 ^ L * 2 ^ R :=
        Nat.mul_pos (Nat.pow_pos (a := 4) (n := L) (by decide)) (Nat.pow_pos (a := 2) (n := R) (by decide))
      have h1 := Nat.mul_lt_mul_of_pos_right hlt hposL
      have h2 := Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (a := 3) (n := L + R) (by decide))
      exact Nat.lt_trans h1 h2
    have hlhs : (4 ^ L * 2 ^ R) * (4 ^ L * 2 ^ R) = 4 ^ (2 * L) * 2 ^ (2 * R) := by
      have h4 : 4 ^ (2 * L) = 4 ^ L * 4 ^ L := by
        rw [show 2 * L = L + L by omega, Nat.pow_add]
      have h2 : 2 ^ (2 * R) = 2 ^ R * 2 ^ R := by
        rw [show 2 * R = R + R by omega, Nat.pow_add]
      rw [h4, h2]; ac_rfl
    have hrhs : 3 ^ (L + R) * 3 ^ (L + R) = 3 ^ (2 * L + 2 * R) := by
      rw [← Nat.pow_add, show L + R + (L + R) = 2 * L + 2 * R by omega]
    rw [hlhs, hrhs] at hsq
    let d := 2 * L - 3 * R
    have h2L : 2 * L = 3 * R + d := by omega
    rw [h2L] at hsq
    have hpowL : 4 ^ (3 * R + d) * 2 ^ (2 * R) = 256 ^ R * 4 ^ d := by
      rw [Nat.pow_add]
      have h43 : 4 ^ (3 * R) = 64 ^ R := by rw [Nat.pow_mul]
      have h22 : 2 ^ (2 * R) = 4 ^ R := by rw [Nat.pow_mul]
      have h64 : 64 ^ R * 4 ^ R = 256 ^ R := by rw [← Nat.mul_pow]
      rw [h43, h22, ← h64]; ac_rfl
    have hpowR : 3 ^ (3 * R + d + 2 * R) = 243 ^ R * 3 ^ d := by
      rw [show 3 * R + d + 2 * R = 5 * R + d by omega, Nat.pow_add]
      have h35 : 3 ^ (5 * R) = 243 ^ R := by rw [Nat.pow_mul]
      rw [h35]
    rw [hpowL, hpowR] at hsq
    have h256 : 243 ^ R ≤ 256 ^ R := Nat.pow_le_pow_left (by decide : 243 ≤ 256) R
    have h43d : 3 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by decide : 3 ≤ 4) d
    have hge_prod : 243 ^ R * 3 ^ d ≤ 256 ^ R * 4 ^ d := Nat.mul_le_mul h256 h43d
    omega

/-- **4c. 正面击穿障碍 VI：全局块数 `m < 2 * S_hot(1)` 无条件定理（任意 `m ≥ 1`！）**：
    对**一切**非平凡闭合 `m`-块循环（旋转至全局极小块起点 `b0`），无条件成立：
    1. `4^(m_cold(1)) * 2^(S_hot(1)) < 3^(m_cold(1) + S_hot(1))`；
    2. `2 * m_cold(1) < 3 * S_hot(1)`；
    3. **总块数线性锁死**：`(b0 :: bs).length < 2 * hot1SumR (b0 :: bs)`！ -/
theorem cycle_total_blocks_lt_two_hot1_sumR (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hnt : 1 < blockX b0)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) :
    4 ^ cold1Count (b0 :: bs) * 2 ^ hot1SumR (b0 :: bs) <
        3 ^ (cold1Count (b0 :: bs) + hot1SumR (b0 :: bs)) ∧
      2 * cold1Count (b0 :: bs) < 3 * hot1SumR (b0 :: bs) ∧
      (b0 :: bs).length < 2 * hot1SumR (b0 :: bs) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hge7 := nontrivial_cycle_min_ge_seven b0 bs hpos hcyc hnt hmin
  have hall3 : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ 3 ≤ blockX b := by
    intro b hb
    have hp := hpos b hb
    have hm := hmin b hb
    exact ⟨hp.1, hp.2.1, hp.2.2, by omega⟩
  -- 必含至少 1 个 1-热块（否则全 1-冷迫使 blockX b0 ≤ 1，与 hnt 矛盾）
  have hhot_pos : 1 ≤ hotBlockCount 1 (b0 :: bs) := by
    rcases Nat.eq_zero_or_pos (hotBlockCount 1 (b0 :: bs)) with hz | hp
    · exfalso
      have hall_cold : ∀ b ∈ b0 :: bs, IsColdBlock 1 b := by
        have haux : ∀ l : List Block, hotBlockCount 1 l = 0 → ∀ b ∈ l, IsColdBlock 1 b := by
          intro l
          induction l with
          | nil => intro _ _ hb; cases hb
          | cons a t ihl =>
            intro h0 b hb
            simp only [hotBlockCount] at h0
            by_cases hc : (1 + 1) * 3 ^ a.r ≤ 2 ^ a.r + 1 * 2 ^ (a.r + a.e)
            · simp only [hc, ↓reduceIte, Nat.zero_add] at h0
              cases hb with
              | head => exact hc
              | tail _ hm => exact ihl h0 b hm
            · simp only [hc, ↓reduceIte] at h0; omega
        exact haux (b0 :: bs) hz
      have hle1 := cycle_x0_le_of_all_c_cold 1 b0 bs hpos hcyc hall_cold
      omega
    · exact hp
  have hprod := (validChain_shift_product_bound (b0 :: bs) b0.r b0.u hcyc hb0.1 hb0.2.2 hall3 b0 bs rfl).2 hhot_pos
  have hcancel : 4 ^ cold1Count (b0 :: bs) * 2 ^ hot1SumR (b0 :: bs) <
      3 ^ (cold1Count (b0 :: bs) + hot1SumR (b0 :: bs)) :=
    Nat.lt_of_mul_lt_mul_right hprod
  have hlin := pow4_pow2_lt_pow3_imp_two_mul_lt_three_mul hcancel
  have hlen := cold1_add_hot1_eq_len (b0 :: bs)
  have h2p := two_mul_hotBlockCount1_le_hot1SumR (b0 :: bs)
    (fun b hb => ⟨(hpos b hb).1, (hpos b hb).2.1⟩)
  exact ⟨hcancel, hlin, by omega⟩

/-! ## 第五节：任意 `m ≥ 1` 单峰循环的完全有限性定理（零穷举！） -/

/-- **5a. 任意 `m` 单峰循环尾链长度与总步数无条件线性界**：
    对一切非平凡单峰循环 `b0 :: bs`（`∀ b ∈ bs, b.r = 1`，任意长度 `m = bs.length + 1`）：
    1. `2 * bs.length < 3 * b0.r`；
    2. `sumR (b0 :: bs) = b0.r + bs.length` 且 `2 * sumR (b0 :: bs) < 5 * b0.r`；
    3. 总步数 `sumRE (b0 :: bs) ≤ 5 * b0.r`！ -/
theorem unimodal_tail_and_steps_bound (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hnt : 1 < blockX b0)
    (htail_r1 : ∀ b ∈ bs, b.r = 1) :
    2 * bs.length < 3 * b0.r ∧
      sumRE (b0 :: bs) ≤ 5 * b0.r ∧
      2 ≤ b0.r := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  -- 尾块 r = 1 必斜率收缩，故 b0 自动为全局极小值，且 b0.r ≥ 2
  have htail_contr : ∀ b ∈ bs, 3 ^ b.r < 2 ^ (b.r + b.e) := by
    intro b hb
    have hr1 := htail_r1 b hb
    have he1 := (hpos b (List.mem_cons_of_mem _ hb)).2.1
    rw [hr1]
    have h4 : 4 ≤ 2 ^ (1 + b.e) := by
      have : 2 ^ 2 ≤ 2 ^ (1 + b.e) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      simpa using this
    simp only [Nat.pow_one]; omega
  have hmin := single_expansive_block_min_at_head b0 bs hpos hcyc htail_contr
  have htail_cold1 : ∀ b ∈ bs, IsColdBlock 1 b := by
    intro b hb
    have hr1 := htail_r1 b hb
    have he1 := (hpos b (List.mem_cons_of_mem _ hb)).2.1
    unfold IsColdBlock; rw [hr1]
    have h4 : 4 ≤ 2 ^ (1 + b.e) := by
      have : 2 ^ 2 ≤ 2 ^ (1 + b.e) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      simpa using this
    simp only [Nat.pow_one]; omega
  have hge7 := nontrivial_cycle_min_ge_seven b0 bs hpos hcyc hnt hmin
  have hb0_hot : ¬ IsColdBlock 1 b0 := by
    intro hc0
    have hall_c : ∀ b ∈ b0 :: bs, IsColdBlock 1 b := by
      intro b hb
      cases hb with
      | head => exact hc0
      | tail _ hm => exact htail_cold1 b hm
    have hle1 := cycle_x0_le_of_all_c_cold 1 b0 bs hpos hcyc hall_c
    omega
  have hr2 : 2 ≤ b0.r := by
    rcases Nat.lt_or_ge b0.r 2 with hlt | hge
    · exfalso
      apply hb0_hot
      unfold IsColdBlock
      have hr1 : b0.r = 1 := by omega
      rw [hr1]
      have h4 : 4 ≤ 2 ^ (1 + b0.e) := by
        have : 2 ^ 2 ≤ 2 ^ (1 + b0.e) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        simpa using this
      simp only [Nat.pow_one]; omega
    · exact hge
  -- 计算 cold1Count (b0 :: bs) = bs.length 与 hot1SumR (b0 :: bs) = b0.r
  have hcold_tail : ∀ l : List Block, (∀ b ∈ l, IsColdBlock 1 b) →
      cold1Count l = l.length ∧ hot1SumR l = 0 := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons a t ihl =>
      intro hc
      have ha := hc a (List.mem_cons_self _ _)
      have hrec := ihl (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      unfold IsColdBlock at ha
      have ha' : 2 * 3 ^ a.r ≤ 2 ^ a.r + 2 ^ (a.r + a.e) := by omega
      simp only [cold1Count, hot1SumR, List.length_cons, ha', ↓reduceIte]
      omega
  have hct := hcold_tail bs htail_cold1
  have hb0_not_cold' : ¬ (2 * 3 ^ b0.r ≤ 2 ^ b0.r + 2 ^ (b0.r + b0.e)) := by
    intro h; apply hb0_hot; unfold IsColdBlock; omega
  have hcold_full : cold1Count (b0 :: bs) = bs.length := by
    simp only [cold1Count, hb0_not_cold', ↓reduceIte, Nat.zero_add]; exact hct.1
  have hhot_full : hot1SumR (b0 :: bs) = b0.r := by
    simp only [hot1SumR, hb0_not_cold', ↓reduceIte]; rw [hct.2, Nat.add_zero]
  have hglobal := cycle_total_blocks_lt_two_hot1_sumR b0 bs hpos hcyc hnt hmin
  have hL : 2 * bs.length < 3 * b0.r := by
    rw [hcold_full, hhot_full] at hglobal
    exact hglobal.2.1
  -- 计算 sumR (b0 :: bs) = b0.r + bs.length
  have hsumR_tail : ∀ l : List Block, (∀ b ∈ l, b.r = 1) → sumR l = l.length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ihl =>
      intro hr1
      simp only [sumR, List.length_cons]
      have ha := hr1 a (List.mem_cons_self _ _)
      have ht := ihl (fun x hx => hr1 x (List.mem_cons_of_mem _ hx))
      omega
  have hS : sumR (b0 :: bs) = b0.r + bs.length := by
    simp only [sumR]; rw [hsumR_tail bs htail_r1]
  -- 由 single_1hot_block_exp_gap_and_unique_k 得 2^(k - 1) < 3^S < 2^(2*S)，故 k ≤ 2*S ≤ 5*r₀！
  have hgap := single_1hot_block_exp_gap_and_unique_k b0 bs hpos hr2 hcyc htail_cold1
  have h3lt4 : 3 ^ sumR (b0 :: bs) < 2 ^ (2 * sumR (b0 :: bs)) := by
    have h4 : 2 ^ (2 * sumR (b0 :: bs)) = 4 ^ sumR (b0 :: bs) := by
      rw [Nat.pow_mul]
    rw [h4]
    exact pow_lt_pow_left_r20 (by decide : 3 < 4) _ (by omega)
  have hpow_lt : 2 ^ (sumRE (b0 :: bs) - 1) < 2 ^ (2 * sumR (b0 :: bs)) :=
    Nat.lt_trans hgap.2.1 h3lt4
  have hk_lt : sumRE (b0 :: bs) - 1 < 2 * sumR (b0 :: bs) := by
    rcases Nat.lt_or_ge (sumRE (b0 :: bs) - 1) (2 * sumR (b0 :: bs)) with hok | hge
    · exact hok
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
      omega
  refine ⟨hL, ?_, hr2⟩
  omega

/-- **5b. 任意 `m` 单峰循环的指数-多项式 Baker 挤压主定理**：
    只要存在无理测度 `Log23IrrationalityMeasure A C₁`，一切非平凡单峰循环（任意块数 `m ≥ 1`！）均满足：
      `2^(b0.r - 1) * b0.u ≤ C₁ * (5 * b0.r)^A`！ -/
theorem unimodal_exp_vs_poly_baker_bound {A C₁ : Nat} (b0 : Block) (bs : List Block)
    (hlog : Log23IrrationalityMeasure A C₁)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hnt : 1 < blockX b0)
    (htail_r1 : ∀ b ∈ bs, b.r = 1) :
    2 ^ (b0.r - 1) * b0.u ≤ C₁ * (5 * b0.r) ^ A := by
  have htb := unimodal_tail_and_steps_bound b0 bs hpos hcyc hnt htail_r1
  have hr2 := htb.2.2
  have hk_le := htb.2.1
  have htail_cold1 : ∀ b ∈ bs, IsColdBlock 1 b := by
    intro b hb
    have hr1 := htail_r1 b hb
    have he1 := (hpos b (List.mem_cons_of_mem _ hb)).2.1
    unfold IsColdBlock; rw [hr1]
    have h4 : 4 ≤ 2 ^ (1 + b.e) := by
      have : 2 ^ 2 ≤ 2 ^ (1 + b.e) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      simpa using this
    simp only [Nat.pow_one]; omega
  have hgap := single_1hot_block_exp_gap_and_unique_k b0 bs hpos hr2 hcyc htail_cold1
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hk2 : 2 ≤ sumRE (b0 :: bs) := by simp only [sumRE]; omega
  have hS1 : 1 ≤ sumR (b0 :: bs) := by simp only [sumR]; omega
  have hbak := hlog.2 (sumRE (b0 :: bs)) (sumR (b0 :: bs)) hk2 hS1 hgap.2.2
  have hlt_prod :
      (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (2 ^ (b0.r - 1) * b0.u - 1) <
      (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (C₁ * (sumRE (b0 :: bs)) ^ A) := by
    have hcomm : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (C₁ * (sumRE (b0 :: bs)) ^ A) =
        C₁ * (sumRE (b0 :: bs)) ^ A * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) := by ac_rfl
    rw [hcomm]
    exact Nat.lt_of_lt_of_le hgap.1 hbak
  have hlt_u : 2 ^ (b0.r - 1) * b0.u - 1 < C₁ * (sumRE (b0 :: bs)) ^ A :=
    Nat.lt_of_mul_lt_mul_left hlt_prod
  have hpow_mono : (sumRE (b0 :: bs)) ^ A ≤ (5 * b0.r) ^ A :=
    Nat.pow_le_pow_left hk_le A
  have hmul_mono : C₁ * (sumRE (b0 :: bs)) ^ A ≤ C₁ * (5 * b0.r) ^ A :=
    Nat.mul_le_mul_left C₁ hpow_mono
  have hpos_lhs : 1 ≤ 2 ^ (b0.r - 1) * b0.u :=
    Nat.mul_pos (Nat.pow_pos (by decide)) hb0.2.2
  omega

/-- **5c. 混合 2-块族 `[(r₀, e₀), (1, e₁)]` 锐化指数-多项式 Baker 挤压定理**：
    对一切混合 2-块循环，直接给出 `2^r₀ * u₀ < 4 * C₁ * (2 * r₀ + 2)^A`！ -/
theorem two_block_r1_exp_vs_poly_baker_bound {A C₁ r₀ e₀ e₁ u₀ u₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁)
    (hr₀ : 1 ≤ r₀) (he₀ : 1 ≤ e₀) (he₁ : 1 ≤ e₁) (hu₀ : 1 ≤ u₀)
    (htr0 : 2 ^ (e₀ + 1) * u₁ + 1 = 3 ^ r₀ * u₀ + 2 ^ e₀)
    (htr1 : 2 ^ (e₁ + r₀) * u₀ + 1 = 3 ^ 1 * u₁ + 2 ^ e₁) :
    2 ^ r₀ * u₀ < 4 * C₁ * (2 * r₀ + 2) ^ A := by
  have hcol := two_block_r1_exact_collapse he₀ he₁ htr0 htr1
  let S := r₀ + 1
  let k := r₀ + 1 + e₀ + e₁
  have hlt : 3 ^ S < 2 ^ k := hcol.1
  have heq : (2 ^ k - 3 ^ S) * u₀ = 2 ^ (1 + e₀ + e₁) + 2 ^ e₀ - 3 := hcol.2
  -- 2^(1+e₀+e₁) + 2^e₀ - 3 < 2^(2 + e₀ + e₁)
  have h2e_le : 2 ^ e₀ ≤ 2 ^ (1 + e₀ + e₁) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hrhs_lt : (2 ^ k - 3 ^ S) * u₀ < 2 * 2 ^ (1 + e₀ + e₁) := by
    have hpos_e : 4 ≤ 2 ^ (1 + e₀ + e₁) := by
      have : 2 ^ 2 ≤ 2 ^ (1 + e₀ + e₁) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      simpa using this
    omega
  -- 证 2^(k - 1) < 3^S（从而 k ≤ 2*S = 2*r₀ + 2 且 2^r₀ * (2 * 2^(1+e₀+e₁)) < 4 * 3^S！）
  have hhalf_lt : 2 ^ (k - 1) < 3 ^ S := by
    -- 因 (2^k - 3^S) ≤ (2^k - 3^S) * u₀ < 2^(2 + e₀ + e₁) = 2^(k - r₀ + 1) ≤ 2^k / 2?
    -- 若 r₀ ≥ 2 则 2^(2+e₀+e₁) ≤ 2^(k-1)，故 2^k - 3^S < 2^(k-1) ⇒ 2^(k-1) < 3^S！
    -- 若 r₀ = 1，直接由 2^(1+e₀+e₁) + 2^e₀ - 3 < 2^(2+e₀+e₁) = 2^k，检查 2^(k-1) < 9:
    rcases Nat.lt_or_ge r₀ 2 with hr1 | hr2
    · have hreq : r₀ = 1 := by omega
      have hS9 : 3 ^ S = 9 := by dsimp only [S]; rw [hreq]
      have hk1_eq : k - 1 = 1 + e₀ + e₁ := by omega
      have hpow_k : 2 ^ k = 2 * 2 ^ (1 + e₀ + e₁) := by
        have : k = (1 + e₀ + e₁) + 1 := by omega
        rw [this, Nat.pow_succ]; ac_rfl
      have hle_u : 2 ^ k - 3 ^ S ≤ (2 ^ k - 3 ^ S) * u₀ := Nat.le_mul_of_pos_right _ hu₀
      have h4e0 : 4 * 2 ^ e₀ ≤ 2 ^ (1 + e₀ + e₁) := by
        have h1 : 2 ^ (1 + e₀ + e₁) = 2 ^ (1 + e₁) * 2 ^ e₀ := by
          rw [show 1 + e₀ + e₁ = (1 + e₁) + e₀ by omega, Nat.pow_add]
        have h4 : 4 ≤ 2 ^ (1 + e₁) := by
          have : 2 ^ 2 ≤ 2 ^ (1 + e₁) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          simpa using this
        rw [h1]; exact Nat.mul_le_mul_right _ h4
      have h3e0 : 3 * 2 ^ e₀ + 3 ≤ 9 := by omega
      have he0_1 : e₀ = 1 := by
        rcases Nat.lt_or_ge e₀ 2 with h | h
        · omega
        · have : 4 ≤ 2 ^ e₀ := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) h; simpa using this
          omega
      have h2e0_eq : 2 ^ e₀ = 2 := by rw [he0_1]
      rw [hk1_eq]
      omega
    · -- r₀ ≥ 2：2 * 2^(1+e₀+e₁) = 2^(2+e₀+e₁) ≤ 2^(k - 1)！
      have hle_u : 2 ^ k - 3 ^ S ≤ (2 ^ k - 3 ^ S) * u₀ := Nat.le_mul_of_pos_right _ hu₀
      have hle_half : 2 * 2 ^ (1 + e₀ + e₁) ≤ 2 ^ (k - 1) := by
        have hpow : 2 * 2 ^ (1 + e₀ + e₁) = 2 ^ (2 + e₀ + e₁) := by
          have : 2 + e₀ + e₁ = (1 + e₀ + e₁) + 1 := by omega
          rw [this, Nat.pow_succ]; ac_rfl
        rw [hpow]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ]
        ac_rfl
      omega
  -- 由 2^(k-1) < 3^S 得 k ≤ 2*S = 2*r₀ + 2 与 2^r₀ * (2 * 2^(1+e₀+e₁)) = 4 * 2^(k-1) < 4 * 3^S！
  have hk_le : k ≤ 2 * r₀ + 2 := by
    have h3lt4 : 3 ^ S < 2 ^ (2 * S) := by
      have : 2 ^ (2 * S) = 4 ^ S := by rw [Nat.pow_mul]
      rw [this]; exact pow_lt_pow_left_r20 (by decide : 3 < 4) S (by omega)
    have hpow_lt : 2 ^ (k - 1) < 2 ^ (2 * S) := Nat.lt_trans hhalf_lt h3lt4
    rcases Nat.lt_or_ge (k - 1) (2 * S) with hok | hge
    · omega
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) hge; omega
  have hmul_lt : 2 ^ r₀ * ((2 ^ k - 3 ^ S) * u₀) < 4 * 3 ^ S := by
    have hm := Nat.mul_lt_mul_of_pos_left hrhs_lt (Nat.pow_pos (a := 2) (n := r₀) (by decide))
    have hpow_eq : 2 ^ r₀ * (2 * 2 ^ (1 + e₀ + e₁)) = 4 * 2 ^ (k - 1) := by
      have hk1 : k - 1 = r₀ + e₀ + e₁ := by omega
      rw [hk1]
      have h1 : 2 ^ (1 + e₀ + e₁) = 2 * 2 ^ (e₀ + e₁) := by
        rw [show 1 + e₀ + e₁ = (e₀ + e₁) + 1 by omega, Nat.pow_succ]; ac_rfl
      have h2 : 2 ^ (r₀ + e₀ + e₁) = 2 ^ r₀ * 2 ^ (e₀ + e₁) := by
        rw [show r₀ + e₀ + e₁ = r₀ + (e₀ + e₁) by omega, Nat.pow_add]
      rw [h1, h2]
      have h22 : 2 ^ r₀ * (2 * (2 * 2 ^ (e₀ + e₁))) = 2 * 2 * (2 ^ r₀ * 2 ^ (e₀ + e₁)) := by ac_rfl
      rw [h22]
    rw [hpow_eq] at hm
    omega
  have hbak := hlog.2 k S (by omega) (by omega) hlt
  have hpow_mono : k ^ A ≤ (2 * r₀ + 2) ^ A := Nat.pow_le_pow_left hk_le A
  have h4bak : 4 * 3 ^ S ≤ (2 ^ k - 3 ^ S) * (4 * C₁ * (2 * r₀ + 2) ^ A) := by
    have h1 := Nat.mul_le_mul_left 4 hbak
    have h2 : 4 * (C₁ * k ^ A * (2 ^ k - 3 ^ S)) ≤
        4 * (C₁ * (2 * r₀ + 2) ^ A * (2 ^ k - 3 ^ S)) := by
      apply Nat.mul_le_mul_left 4
      apply Nat.mul_le_mul_right (2 ^ k - 3 ^ S)
      exact Nat.mul_le_mul_left C₁ hpow_mono
    have ha : 4 * (C₁ * (2 * r₀ + 2) ^ A * (2 ^ k - 3 ^ S)) =
        (2 ^ k - 3 ^ S) * (4 * C₁ * (2 * r₀ + 2) ^ A) := by ac_rfl
    rw [ha] at h2
    exact Nat.le_trans h1 h2
  have hcomb : (2 ^ k - 3 ^ S) * (2 ^ r₀ * u₀) <
      (2 ^ k - 3 ^ S) * (4 * C₁ * (2 * r₀ + 2) ^ A) := by
    have ha : (2 ^ k - 3 ^ S) * (2 ^ r₀ * u₀) = 2 ^ r₀ * ((2 ^ k - 3 ^ S) * u₀) := by ac_rfl
    rw [ha]
    exact Nat.lt_of_lt_of_le hmul_lt h4bak
  exact Nat.lt_of_mul_lt_mul_left hcomb

/-- 构造性纯 `Nat` 指数胜过任意多项式引理（零 Mathlib）：
    对任意 `A, C : Nat`，显式存在阈值 `R₀`，使一切 `r ≥ R₀` 满足 `C * (5 * r)^A < 2^(r - 1)`。 -/
theorem exists_pow2_gt_mul_five_pow (A C : Nat) :
    ∃ R₀ : Nat, ∀ r : Nat, R₀ ≤ r → C * (5 * r) ^ A < 2 ^ (r - 1) := by
  have hlt_pow2 : ∀ t : Nat, t < 2 ^ t := by
    intro t
    induction t with
    | zero => decide
    | succ t iht =>
      have hpos : 1 ≤ 2 ^ t := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
  let N := 2 * (A + 1)
  let Q₀ := C * (5 * N) ^ A + 2
  refine ⟨N * Q₀, ?_⟩
  intro r hr
  let q := r / N
  have hN_pos : 1 ≤ N := by omega
  have hdiv_mod : N * q + r % N = r := Nat.div_add_mod r N
  have hmod_lt : r % N < N := Nat.mod_lt r hN_pos
  have hq_ge : Q₀ ≤ q := by
    rcases Nat.lt_or_ge q Q₀ with hlt | hge
    · have h1 : q + 1 ≤ Q₀ := hlt
      have h2 : N * (q + 1) ≤ N * Q₀ := Nat.mul_le_mul_left N h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    · exact hge
  have hr_lt : r < N * (q + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hr_ge : N * q ≤ r := by omega
  -- 1) 上界：5 * r ≤ 5 * N * (q + 1)，且 q + 1 ≤ 2^q（因 q ≥ 2）
  have hq1_le : q + 1 ≤ 2 ^ q := by
    have := hlt_pow2 q; omega
  have hpoly_le : C * (5 * r) ^ A ≤ (C * (5 * N) ^ A) * (2 ^ q) ^ A := by
    have h5r : 5 * r ≤ (5 * N) * (q + 1) := by
      have : 5 * r ≤ 5 * (N * (q + 1)) := Nat.mul_le_mul_left 5 (Nat.le_of_lt hr_lt)
      have ha : 5 * (N * (q + 1)) = (5 * N) * (q + 1) := by ac_rfl
      omega
    have hpow1 : (5 * r) ^ A ≤ (5 * N) ^ A * (q + 1) ^ A := by
      have h := Nat.pow_le_pow_left h5r A
      rw [Nat.mul_pow (5 * N) (q + 1) A] at h
      exact h
    have hpow2 : (q + 1) ^ A ≤ (2 ^ q) ^ A := Nat.pow_le_pow_left hq1_le A
    have hpow3 : (5 * N) ^ A * (q + 1) ^ A ≤ (5 * N) ^ A * (2 ^ q) ^ A :=
      Nat.mul_le_mul_left _ hpow2
    have hcomb := Nat.mul_le_mul_left C (Nat.le_trans hpow1 hpow3)
    have ha : C * ((5 * N) ^ A * (2 ^ q) ^ A) = (C * (5 * N) ^ A) * (2 ^ q) ^ A := by ac_rfl
    omega
  -- 2) 下界：C * (5*N)^A < 2^q ≤ 2^(N*q - 1 - A*q)
  have hcoeff_lt : C * (5 * N) ^ A < 2 ^ q :=
    Nat.lt_of_le_of_lt (by omega : C * (5 * N) ^ A ≤ q) (hlt_pow2 q)
  have hexp_le : A * q + q ≤ r - 1 := by
    have hNq : N * q = 2 * (A * q) + 2 * q := by
      dsimp only [N]
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
    omega
  have h2q_split : 2 ^ (A * q + q) = (2 ^ q) ^ A * 2 ^ q := by
    rw [Nat.pow_add, Nat.mul_comm A q, Nat.pow_mul]
  have hpow_ge : (2 ^ q) ^ A * 2 ^ q ≤ 2 ^ (r - 1) := by
    rw [← h2q_split]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hexp_le
  have hstrict : (C * (5 * N) ^ A) * (2 ^ q) ^ A < (2 ^ q) ^ A * 2 ^ q := by
    rw [Nat.mul_comm ((2 ^ q) ^ A) (2 ^ q)]
    exact Nat.mul_lt_mul_of_pos_right hcoeff_lt (Nat.pow_pos (Nat.pow_pos (by decide)))
  exact Nat.lt_of_le_of_lt hpoly_le (Nat.lt_of_lt_of_le hstrict hpow_ge)

/-- **5d. 任意 `m ≥ 1` 的 `(r₀; 1, ..., 1)` 循环完全有限性主定理（在 Rhin 1987 条件下，零穷举！）**：
    在 Rhin 1987 已严谨证明的线性对数形式条件 `Log23IrrationalityMeasure A C₁`（可取 `A = 14, C₁ = 458`；
    本定理对任意 `(A, C₁)` 参数化成立，未在 Lean 内核内从头形式化 Rhin 1987）下，显式存在常数 `R₀`，
    使**一切**任意块数 `m ≥ 1`、形如 `(r₀; 1, ..., 1)`（即 `∀ b ∈ bs, b.r = 1`；不含 `r ≥ 2` 收缩尾块）的
    非平凡闭合循环同时满足：
    1. `b0.r < R₀`；
    2. 总块数 `m = bs.length + 1 < 2 * R₀`；
    3. 总步数 `k = sumRE (b0 :: bs) < 5 * R₀`；
    4. 极小元素 `blockX b0 < 2 * C₁ * (5 * R₀)^A`！ -/
theorem unimodal_cycles_finite_of_log23 {A C₁ : Nat} (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ R₀ : Nat, ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      1 < blockX b0 →
      (∀ b ∈ bs, b.r = 1) →
      b0.r < R₀ ∧ (b0 :: bs).length < 2 * R₀ ∧
        sumRE (b0 :: bs) < 5 * R₀ ∧ blockX b0 < 2 * C₁ * (5 * R₀) ^ A := by
  rcases exists_pow2_gt_mul_five_pow A C₁ with ⟨R₀, hR₀⟩
  refine ⟨R₀ + 1, ?_⟩
  intro b0 bs hpos hcyc hnt htail_r1
  have htb := unimodal_tail_and_steps_bound b0 bs hpos hcyc hnt htail_r1
  have hbak := unimodal_exp_vs_poly_baker_bound b0 bs hlog hpos hcyc hnt htail_r1
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hr_lt : b0.r < R₀ + 1 := by
    rcases Nat.lt_or_ge b0.r R₀ with hlt | hge
    · omega
    · have hgt := hR₀ b0.r hge
      have h1 : 2 ^ (b0.r - 1) ≤ 2 ^ (b0.r - 1) * b0.u := Nat.le_mul_of_pos_right _ hb0.2.2
      omega
  have hlen_lt : (b0 :: bs).length < 2 * (R₀ + 1) := by
    simp only [List.length_cons]; omega
  have hk_lt : sumRE (b0 :: bs) < 5 * (R₀ + 1) := by omega
  have hx_lt : blockX b0 < 2 * C₁ * (5 * (R₀ + 1)) ^ A := by
    dsimp only [blockX]
    have hpow2 : 2 ^ b0.r = 2 * 2 ^ (b0.r - 1) := by
      have hr' : b0.r = (b0.r - 1) + 1 := by omega
      have : 2 ^ b0.r = 2 ^ ((b0.r - 1) + 1) := by rw [← hr']
      rw [this, Nat.pow_succ]; ac_rfl
    have h2x : 2 ^ b0.r * b0.u = 2 * (2 ^ (b0.r - 1) * b0.u) := by rw [hpow2]; ac_rfl
    have hmono : (5 * b0.r) ^ A ≤ (5 * (R₀ + 1)) ^ A :=
      Nat.pow_le_pow_left (by omega) A
    have hmul : 2 * (C₁ * (5 * b0.r) ^ A) ≤ 2 * C₁ * (5 * (R₀ + 1)) ^ A := by
      have h1 := Nat.mul_le_mul_left (2 * C₁) hmono
      have ha : 2 * (C₁ * (5 * b0.r) ^ A) = 2 * C₁ * (5 * b0.r) ^ A := by ac_rfl
      omega
    have hpos_x : 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_pos (Nat.pow_pos (by decide)) hb0.2.2
    omega
  exact ⟨hr_lt, hlen_lt, hk_lt, hx_lt⟩

end CollatzResearch
