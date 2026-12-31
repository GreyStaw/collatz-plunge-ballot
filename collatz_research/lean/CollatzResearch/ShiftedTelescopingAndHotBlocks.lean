import CollatzResearch.AdelicHeightAndCarryRefinement
import CollatzResearch.Half1Reduction

namespace CollatzResearch

/-!
# Round 15: $c$-移位望远镜主恒等式、热块数 $m$-无关界（突破障碍 VI）与精确 2-块坍缩

本模块全部证明均采用纯结构归纳、代数恒等式与构造性反证法，**零穷举、零 Mathlib 依赖、零 `sorryAx`**
（仅依赖 Lean 标准公理，零 `sorryAx`）：

1. **$c$-移位波浪和望远镜主恒等式** (`waveSum_c_shifted_telescoping`)：
   对任意块表 `bs : List Block` 与任意常数 `c : Nat`，精确成立：
     `waveSum bs + c * 3^(sumR bs) + waveCold c bs = c * 2^(sumRE bs) + waveHot c bs`。
2. **极小元素 `≥ 7` 与全 $c$-冷块循环无解主定理** (`nontrivial_cycle_min_ge_seven`,
   `cycle_x0_le_of_all_c_cold`, `no_nontrivial_cycle_all_c6_cold`)：
   任何非平凡闭合 $m$-块循环极小起点必满足 `7 ≤ blockX b0`；
   若每块皆为 $6$-冷块（`7 * 3^r ≤ 2^r + 6 * 2^(r+e)`，覆盖全部 `(1, e≥1)`、`(2, e≥2)`、
   `(3, e≥2)`、`(4, e≥3)`、`(6, e≥4)` 的任意混合！），则非平凡循环不存在。
3. **正面突破障碍 VI：单热块与多热块 $m$-无关界** (`single_hot_block_m_independent_bound`,
   `single_1hot_block_exp_gap_and_unique_k`, `single_hot_block_baker_bound`,
   `multi_hot_block_m_independent_bound`, `multi_hot_block_baker_bound`)：
   彻底摆脱 Simons–de Weger 的线性 $m$ 依赖，单 $1$-热块给出指数间隙与总步数 $k$ 唯一性，
   多热块将总块数 $m$ 替换为仅统计 $c$-热块数 `hotBlockCount c (b0 :: bs)`。
4. **混合 2-块族 `[(r₀, e₀), (1, e₁)]` 精确坍缩与总偶游程唯一性**
   (`two_block_r1_exact_collapse`, `two_block_r1_unique_total_e`)。
5. **一般连续相同 `(r, e)^d`-块固定点移位因子分解** (`fixed_point_shift_contractive_chain`,
   `fixed_point_shift_expansive_chain`, `r1_e1_run_exact_divisibility`)。
-/

-- ============================================================================
-- Section 1: $c$-移位波浪和望远镜主恒等式
-- ============================================================================

/-- 块 `b` 为 `c`-冷块（其有理不动点 `x*_{r,e} ≤ c`，对 `c`-移位望远镜贡献非正）。 -/
def IsColdBlock (c : Nat) (b : Block) : Prop :=
  (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e)

/-- `c`-移位望远镜热部波浪和（每块权 `(c + 1) * 3^r`）。 -/
def waveHot (c : Nat) : List Block → Nat
  | [] => 0
  | b :: bs =>
      3 ^ sumR bs * ((c + 1) * 3 ^ b.r) + 2 ^ (b.r + b.e) * waveHot c bs

/-- `c`-移位望远镜冷部波浪和（每块权 `2^r + c * 2^(r+e)`）。 -/
def waveCold (c : Nat) : List Block → Nat
  | [] => 0
  | b :: bs =>
      3 ^ sumR bs * (2 ^ b.r + c * 2 ^ (b.r + b.e)) + 2 ^ (b.r + b.e) * waveCold c bs

private theorem pow2_le_pow3_local (r : Nat) : 2 ^ r ≤ 3 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have h1 : 2 ^ r * 2 ≤ 3 ^ r * 2 := Nat.mul_le_mul_right 2 ih
    have h2 : 3 ^ r * 2 ≤ 3 ^ r * 3 := Nat.mul_le_mul_left (3 ^ r) (by decide)
    exact Nat.le_trans h1 h2

private theorem pow2_lt_pow3_local {r : Nat} (hr : 1 ≤ r) : 2 ^ r < 3 ^ r := by
  cases r with
  | zero => omega
  | succ r =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have hle : 2 ^ r ≤ 3 ^ r := pow2_le_pow3_local r
    have hpos : 0 < 3 ^ r := Nat.pow_pos (by decide)
    omega

/-- 辅助引理：任何合法闭合块链均满足 `3^(sumR) < 2^(sumRE)` 且 `2^(sumRE) * blockX b0 = 3^(sumR) * blockX b0 + waveSum`。 -/
private theorem cycle_wave_and_lt (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs) ∧
      2 ^ sumRE (b0 :: bs) * blockX b0 = 3 ^ sumR (b0 :: bs) * blockX b0 + waveSum (b0 :: bs) := by
  have hb0 := hpos b0 (List.mem_cons_self b0 bs)
  have heq : 2 ^ sumRE (b0 :: bs) * blockX b0 =
      3 ^ sumR (b0 :: bs) * blockX b0 + waveSum (b0 :: bs) := by
    unfold blockX
    exact m_block_wave_sum_cycle_eq b0 bs hb0.2.2 hcyc
  have hw_pos : 0 < waveSum (b0 :: bs) := by
    simp only [waveSum]
    have h3p : 0 < 3 ^ sumR bs := Nat.pow_pos (by decide)
    have hlt23 : 2 ^ b0.r < 3 ^ b0.r := pow2_lt_pow3_local hb0.1
    have hmul : 0 < 3 ^ sumR bs * (3 ^ b0.r - 2 ^ b0.r) := Nat.mul_pos h3p (by omega)
    omega
  have hx0_pos : 0 < blockX b0 := by
    unfold blockX
    have h2p : 2 ≤ 2 ^ b0.r := by
      have hsplit : b0.r = (b0.r - 1) + 1 := by omega
      rw [hsplit, Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ (b0.r - 1) := Nat.pow_pos (by decide)
      omega
    have hm : 2 * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul h2p hb0.2.2
    omega
  have hmul_lt : 3 ^ sumR (b0 :: bs) * blockX b0 < 2 ^ sumRE (b0 :: bs) * blockX b0 := by omega
  exact ⟨Nat.lt_of_mul_lt_mul_right hmul_lt, heq⟩

/-- **1a. $c$-移位波浪和望远镜主恒等式**（纯自然数、零截断减法、对一切块表与一切 `c` 成立）：
    `waveSum bs + c * 3^(sumR bs) + waveCold c bs = c * 2^(sumRE bs) + waveHot c bs`。 -/
theorem waveSum_c_shifted_telescoping (c : Nat) :
    ∀ bs : List Block,
      waveSum bs + c * 3 ^ sumR bs + waveCold c bs =
        c * 2 ^ sumRE bs + waveHot c bs := by
  intro bs
  induction bs with
  | nil =>
    simp [waveSum, waveHot, waveCold, sumR, sumRE]
  | cons b bs ih =>
    simp only [waveSum, waveHot, waveCold, sumR, sumRE]
    have h23 : 2 ^ b.r ≤ 3 ^ b.r := pow2_le_pow3_local b.r
    have hcoeff : (3 ^ b.r - 2 ^ b.r) + c * 3 ^ b.r + (2 ^ b.r + c * 2 ^ (b.r + b.e)) =
        (c + 1) * 3 ^ b.r + c * 2 ^ (b.r + b.e) := by
      have hsub : (3 ^ b.r - 2 ^ b.r) + 2 ^ b.r = 3 ^ b.r := Nat.sub_add_cancel h23
      have hsucc : (c + 1) * 3 ^ b.r = c * 3 ^ b.r + 3 ^ b.r := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have hpow3 : c * 3 ^ (b.r + sumR bs) = 3 ^ sumR bs * (c * 3 ^ b.r) := by
      rw [Nat.pow_add]; ac_rfl
    have hpow2 : c * 2 ^ (b.r + b.e + sumRE bs) = 2 ^ (b.r + b.e) * (c * 2 ^ sumRE bs) := by
      rw [Nat.pow_add]; ac_rfl
    have hih_scaled :
        2 ^ (b.r + b.e) * waveSum bs + 2 ^ (b.r + b.e) * (c * 3 ^ sumR bs) +
          2 ^ (b.r + b.e) * waveCold c bs =
        2 ^ (b.r + b.e) * (c * 2 ^ sumRE bs) + 2 ^ (b.r + b.e) * waveHot c bs := by
      have h := congrArg (fun t => 2 ^ (b.r + b.e) * t) ih
      dsimp only at h
      simp only [Nat.mul_add] at h
      exact h
    have hcross : 3 ^ sumR bs * (c * 2 ^ (b.r + b.e)) = 2 ^ (b.r + b.e) * (c * 3 ^ sumR bs) := by
      ac_rfl
    have hhead :
        3 ^ sumR bs * (3 ^ b.r - 2 ^ b.r) + c * 3 ^ (b.r + sumR bs) +
          3 ^ sumR bs * (2 ^ b.r + c * 2 ^ (b.r + b.e)) =
        3 ^ sumR bs * ((c + 1) * 3 ^ b.r) + 2 ^ (b.r + b.e) * (c * 3 ^ sumR bs) := by
      rw [hpow3, ← Nat.mul_add, ← Nat.mul_add, hcoeff, Nat.mul_add, hcross]
    rw [hpow2]
    omega

/-- **1b. 全 $c$-冷块列表满足 `waveHot c bs ≤ waveCold c bs`**。 -/
theorem waveHot_le_waveCold_of_all_cold (c : Nat) :
    ∀ bs : List Block, (∀ b ∈ bs, IsColdBlock c b) → waveHot c bs ≤ waveCold c bs := by
  intro bs hall
  induction bs with
  | nil => simp [waveHot, waveCold]
  | cons b bs ih =>
    simp only [waveHot, waveCold]
    have hb : IsColdBlock c b := hall b (List.mem_cons_self b bs)
    have hbs : ∀ x ∈ bs, IsColdBlock c x := fun x hx => hall x (List.mem_cons_of_mem b hx)
    have h1 : 3 ^ sumR bs * ((c + 1) * 3 ^ b.r) ≤
        3 ^ sumR bs * (2 ^ b.r + c * 2 ^ (b.r + b.e)) :=
      Nat.mul_le_mul_left _ hb
    have h2 : 2 ^ (b.r + b.e) * waveHot c bs ≤ 2 ^ (b.r + b.e) * waveCold c bs :=
      Nat.mul_le_mul_left _ (ih hbs)
    exact Nat.add_le_add h1 h2

/-- **1c. 任意块表的全 $c$-冷块尺寸上界**：
    若闭合 $m$-块循环每个块都是 $c$-冷块，则起点 `blockX b0 ≤ c`。 -/
theorem cycle_x0_le_of_all_c_cold (c : Nat) (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hcold : ∀ b ∈ b0 :: bs, IsColdBlock c b) :
    blockX b0 ≤ c := by
  have hwave := cycle_wave_and_lt b0 bs hpos hcyc
  have hlt : 3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs) := hwave.1
  have heq : 2 ^ sumRE (b0 :: bs) * blockX b0 =
      3 ^ sumR (b0 :: bs) * blockX b0 + waveSum (b0 :: bs) := hwave.2
  have htele := waveSum_c_shifted_telescoping c (b0 :: bs)
  have hhc := waveHot_le_waveCold_of_all_cold c (b0 :: bs) hcold
  have hW_le : waveSum (b0 :: bs) + c * 3 ^ sumR (b0 :: bs) ≤ c * 2 ^ sumRE (b0 :: bs) := by
    omega
  have hD_pos : 0 < 2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs) := by omega
  have hmul : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * blockX b0 ≤
      (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * c := by
    rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
    have hle1 : 3 ^ sumR (b0 :: bs) * blockX b0 ≤ 2 ^ sumRE (b0 :: bs) * blockX b0 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    have hle2 : 3 ^ sumR (b0 :: bs) * c ≤ 2 ^ sumRE (b0 :: bs) * c :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    have hc1 : c * 3 ^ sumR (b0 :: bs) = 3 ^ sumR (b0 :: bs) * c := Nat.mul_comm _ _
    have hc2 : c * 2 ^ sumRE (b0 :: bs) = 2 ^ sumRE (b0 :: bs) * c := Nat.mul_comm _ _
    omega
  exact Nat.le_of_mul_le_mul_left hmul hD_pos

/-- 辅助引理：合法循环链的第一块若满足极小性且非平凡 `1 < blockX b0`，则必有 `2 ≤ b0.r`。 -/
private theorem min_block_r_ge_two (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hnt : 1 < blockX b0)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) :
    2 ≤ b0.r := by
  have hb0 := hpos b0 (List.mem_cons_self b0 bs)
  rcases Nat.lt_or_ge b0.r 2 with hlt2 | hge2
  · have hr1 : b0.r = 1 := by omega
    cases bs with
    | nil =>
      have htr : 2 ^ (b0.e + b0.r) * b0.u + 1 = 3 ^ b0.r * b0.u + 2 ^ b0.e := hcyc.2
      have htr' : 2 ^ (b0.e + 1) * b0.u + 1 = 3 ^ 1 * b0.u + 2 ^ b0.e := by
        simpa [hr1] using htr
      have hnt' : 3 ≤ 2 ^ 1 * b0.u - 1 := by unfold blockX at hnt; rw [hr1] at hnt; omega
      have hdesc := r1_block_strict_descent (e := b0.e) (r' := 1) (u := b0.u) (u' := b0.u)
        hb0.2.1 hb0.2.2 hb0.2.2 hnt' htr'
      omega
    | cons b1 rest =>
      have hb1 := hpos b1 (List.mem_cons_of_mem b0 (List.mem_cons_self b1 rest))
      have htr : 2 ^ (b0.e + b1.r) * b1.u + 1 = 3 ^ b0.r * b0.u + 2 ^ b0.e := hcyc.2.1
      have htr' : 2 ^ (b0.e + b1.r) * b1.u + 1 = 3 ^ 1 * b0.u + 2 ^ b0.e := by
        simpa [hr1] using htr
      have hnt' : 3 ≤ 2 ^ 1 * b0.u - 1 := by unfold blockX at hnt; rw [hr1] at hnt; omega
      have hdesc := r1_block_strict_descent (e := b0.e) (r' := b1.r) (u := b0.u) (u' := b1.u)
        hb0.2.1 hb0.2.2 hb1.2.2 hnt' htr'
      have hle : blockX b0 ≤ blockX b1 :=
        hmin b1 (List.mem_cons_of_mem b0 (List.mem_cons_self b1 rest))
      unfold blockX at hle
      rw [hr1] at hle
      omega
  · exact hge2

/-- **1d. 任意非平凡闭合循环的极小块起点满足 `7 ≤ blockX b0`**（纯代数，零穷举！）：
    极小性迫使 `b0.r ≥ 2`（故 `4 ∣ (x₀ + 1)`），且由 `cycle_no_element_dvd3` 得 `3 ∤ x₀`，
    故 `x₀ ≠ 3`，立得 `7 ≤ x₀`！ -/
theorem nontrivial_cycle_min_ge_seven (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hnt : 1 < blockX b0)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) :
    7 ≤ blockX b0 := by
  have hr2 : 2 ≤ b0.r := min_block_r_ge_two b0 bs hpos hcyc hnt hmin
  have hb0 := hpos b0 (List.mem_cons_self b0 bs)
  have htraj := validChain_trajectory_eq_waveSum b0 bs b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  dsimp only at htraj
  have hiter_eq : iterT (sumRE (b0 :: bs)) (blockX b0) = blockX b0 := by
    unfold blockX; exact htraj.1
  have hS_pos : 1 ≤ oddCount (sumRE (b0 :: bs)) (blockX b0) := by
    unfold blockX; rw [htraj.2.1]; simp only [sumR]; omega
  have hnd3 : ¬ (3 ∣ blockX b0) := by
    have h := cycle_no_element_dvd3 hiter_eq hS_pos 0
    simpa [iterT] using h
  have h4dvd : 4 ∣ (blockX b0 + 1) := by
    have hsplit : b0.r = 2 + (b0.r - 2) := by omega
    unfold blockX
    have hpos1 : 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_pos (Nat.pow_pos (by decide)) hb0.2.2
    rw [Nat.sub_add_cancel hpos1]
    conv => rhs; rw [hsplit, Nat.pow_add]
    exact ⟨2 ^ (b0.r - 2) * b0.u, by rw [show (2 : Nat) ^ 2 = 4 by decide]; ac_rfl⟩
  rcases h4dvd with ⟨q, hq⟩
  have hq_ne0 : q ≠ 0 := by omega
  have hq_ne1 : q ≠ 1 := by
    intro h1; subst h1
    have hx3 : blockX b0 = 3 := by omega
    exact hnd3 (by rw [hx3]; exact ⟨1, by decide⟩)
  omega

/-- **1e. 全 $6$-冷块非平凡循环无解主定理**（覆盖任意 $m \ge 1$，零穷举）：
    若闭合 $m$-块循环旋转至极小块起点，且每个块满足 `7 * 3^r ≤ 2^r + 6 * 2^(r+e)`
    （包含全部 `(1, e≥1)`、`(2, e≥2)`、`(3, e≥2)`、`(4, e≥3)`、`(6, e≥4)` 的任意混合！），
    则不可能为非平凡循环。 -/
theorem no_nontrivial_cycle_all_c6_cold (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hnt : 1 < blockX b0)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hcold : ∀ b ∈ b0 :: bs, IsColdBlock 6 b) :
    False := by
  have hge7 : 7 ≤ blockX b0 := nontrivial_cycle_min_ge_seven b0 bs hpos hcyc hnt hmin
  have hle6 : blockX b0 ≤ 6 := cycle_x0_le_of_all_c_cold 6 b0 bs hpos hcyc hcold
  omega

-- ============================================================================
-- Section 2: 正面突破障碍 VI — 单热块与多热块 $m$-无关界
-- ============================================================================

/-- **2a. 单 $c$-热块 $m$-无关精确主界**（对任意 $m \ge 1$ 成立！）：
    若闭合 $m$-块循环 `b0 :: bs` 的全部尾块 `b ∈ bs` 皆为 $c$-冷块，则无论 $m$ 有多大，精确成立：
      `(2^k - 3^S) * x₀ + 3^(S - r₀) * (2^r₀ + c * 2^(r₀+e₀)) ≤ c * (2^k - 3^S) + (c + 1) * 3^S`。 -/
theorem single_hot_block_m_independent_bound (c : Nat) (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (htail_cold : ∀ b ∈ bs, IsColdBlock c b) :
    (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * blockX b0 +
        3 ^ sumR bs * (2 ^ b0.r + c * 2 ^ (b0.r + b0.e)) ≤
      c * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) + (c + 1) * 3 ^ sumR (b0 :: bs) := by
  have hwave := cycle_wave_and_lt b0 bs hpos hcyc
  have hlt : 3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs) := hwave.1
  have hW_eq : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * blockX b0 = waveSum (b0 :: bs) := by
    have h := hwave.2
    rw [Nat.mul_sub_right_distrib]
    have hle : 3 ^ sumR (b0 :: bs) * blockX b0 ≤ 2 ^ sumRE (b0 :: bs) * blockX b0 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    omega
  have htele := waveSum_c_shifted_telescoping c (b0 :: bs)
  have htail_le : waveHot c bs ≤ waveCold c bs := waveHot_le_waveCold_of_all_cold c bs htail_cold
  have htail_scaled : 2 ^ (b0.r + b0.e) * waveHot c bs ≤ 2 ^ (b0.r + b0.e) * waveCold c bs :=
    Nat.mul_le_mul_left _ htail_le
  simp only [waveHot, waveCold] at htele
  have hhead_hot : 3 ^ sumR bs * ((c + 1) * 3 ^ b0.r) = (c + 1) * 3 ^ sumR (b0 :: bs) := by
    simp only [sumR]; rw [Nat.pow_add]; ac_rfl
  rw [hhead_hot] at htele
  have hc_sub : c * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) =
      c * 2 ^ sumRE (b0 :: bs) - c * 3 ^ sumR (b0 :: bs) := Nat.mul_sub_left_distrib _ _ _
  have hc_le : c * 3 ^ sumR (b0 :: bs) ≤ c * 2 ^ sumRE (b0 :: bs) :=
    Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
  rw [hW_eq, hc_sub]
  omega

/-- **2b. 单 $1$-热块 $m$-无关指数间隙与总步数 $k$ 唯一性主定理**：
    对**一切**单 $1$-热块 $m$-块循环（含全部任意 $m \ge 1$ 单峰循环 `∀ b ∈ bs, b.r = 1`，
    以及任意混入 `(2, e≥2)`、`(3, e≥3)` 等 $1$-冷尾块的循环！），当 `b0.r ≥ 2` 时无条件成立：
    1. 指数级 $m$-无关间隙：`(2^k - 3^S) * (2^(r₀-1) * u₀ - 1) < 3^S`；
    2. 总步数 $k$ 唯一锁死：`2^(k - 1) < 3^S ∧ 3^S < 2^k`！ -/
theorem single_1hot_block_exp_gap_and_unique_k (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hr2 : 2 ≤ b0.r)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (htail_cold : ∀ b ∈ bs, IsColdBlock 1 b) :
    (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (2 ^ (b0.r - 1) * b0.u - 1) <
        3 ^ sumR (b0 :: bs) ∧
      2 ^ (sumRE (b0 :: bs) - 1) < 3 ^ sumR (b0 :: bs) ∧
      3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs) := by
  have hb0 := hpos b0 (List.mem_cons_self b0 bs)
  have hwave := cycle_wave_and_lt b0 bs hpos hcyc
  have hlt : 3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs) := hwave.1
  have hmain := single_hot_block_m_independent_bound 1 b0 bs hpos hcyc htail_cold
  have hterm_pos : 0 < 3 ^ sumR bs * (2 ^ b0.r + 1 * 2 ^ (b0.r + b0.e)) := by
    have h3p : 0 < 3 ^ sumR bs := Nat.pow_pos (by decide)
    have h2p : 0 < 2 ^ b0.r := Nat.pow_pos (by decide)
    exact Nat.mul_pos h3p (by omega)
  have hstrict : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * blockX b0 <
      (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) + 2 * 3 ^ sumR (b0 :: bs) := by
    omega
  have hpow_split : 2 ^ b0.r = 2 * 2 ^ (b0.r - 1) := by
    have h : b0.r = (b0.r - 1) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ]
    ac_rfl
  have hhalf_ge2 : 2 ≤ 2 ^ (b0.r - 1) * b0.u := by
    have hp : 2 ≤ 2 ^ (b0.r - 1) := by
      have hsplit : b0.r - 1 = (b0.r - 2) + 1 := by omega
      rw [hsplit, Nat.pow_succ]
      have hpos' : 1 ≤ 2 ^ (b0.r - 2) := Nat.pow_pos (by decide)
      omega
    have hm : 2 * 1 ≤ 2 ^ (b0.r - 1) * b0.u := Nat.mul_le_mul hp hb0.2.2
    omega
  have hx0_eq : blockX b0 = 2 * (2 ^ (b0.r - 1) * b0.u - 1) + 1 := by
    unfold blockX
    rw [hpow_split, Nat.mul_assoc]
    omega
  rw [hx0_eq, Nat.mul_add, Nat.mul_one] at hstrict
  have hgap : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (2 ^ (b0.r - 1) * b0.u - 1) <
      3 ^ sumR (b0 :: bs) := by
    have hmul2 : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (2 * (2 ^ (b0.r - 1) * b0.u - 1)) =
        2 * ((2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (2 ^ (b0.r - 1) * b0.u - 1)) := by
      ac_rfl
    omega
  have hD_lt_3S : 2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs) < 3 ^ sumR (b0 :: bs) := by
    have hle : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * 1 ≤
        (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (2 ^ (b0.r - 1) * b0.u - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hk_ge1 : 1 ≤ sumRE (b0 :: bs) := by simp only [sumRE]; omega
  have h2k_eq : 2 ^ sumRE (b0 :: bs) = 2 * 2 ^ (sumRE (b0 :: bs) - 1) := by
    have h : sumRE (b0 :: bs) = (sumRE (b0 :: bs) - 1) + 1 := by omega
    conv => lhs; rw [h, Nat.pow_succ]
    ac_rfl
  have hlower : 2 ^ (sumRE (b0 :: bs) - 1) < 3 ^ sumR (b0 :: bs) := by omega
  exact ⟨hgap, hlower, hlt⟩

/-- **2c. 单 $c$-热块循环联立 `Log23IrrationalityMeasure A C₁` 的 $m$-无关多项式界**：
    对任意 $m \ge 1$ 的单 $c$-热块循环，在 Rhin 1987 有效线性对数形式界（`A = 14, C₁ = 458`，
    本定理对任意 `(A, C₁)` 参数化成立）下直接锁定：
      `blockX b0 < c + (c + 1) * C₁ * k ^ A`（彻底摆脱 $m$ 依赖！）。 -/
theorem single_hot_block_baker_bound {A C₁ : Nat} (c : Nat) (b0 : Block) (bs : List Block)
    (hBaker : Log23IrrationalityMeasure A C₁)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (htail_cold : ∀ b ∈ bs, IsColdBlock c b) :
    blockX b0 < c + (c + 1) * C₁ * (sumRE (b0 :: bs)) ^ A := by
  have hb0 := hpos b0 (List.mem_cons_self b0 bs)
  have hwave := cycle_wave_and_lt b0 bs hpos hcyc
  have hlt : 3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs) := hwave.1
  have hk2 : 2 ≤ sumRE (b0 :: bs) := by simp only [sumRE]; omega
  have hS1 : 1 ≤ sumR (b0 :: bs) := by simp only [sumR]; omega
  have hB : 3 ^ sumR (b0 :: bs) ≤
      C₁ * (sumRE (b0 :: bs)) ^ A * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) :=
    hBaker.2 (sumRE (b0 :: bs)) (sumR (b0 :: bs)) hk2 hS1 hlt
  have hmain := single_hot_block_m_independent_bound c b0 bs hpos hcyc htail_cold
  have hterm_pos : 0 < 3 ^ sumR bs * (2 ^ b0.r + c * 2 ^ (b0.r + b0.e)) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (by have := Nat.pow_pos (a := 2) (n := b0.r) (by decide); omega)
  have hstrict : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * blockX b0 <
      c * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) + (c + 1) * 3 ^ sumR (b0 :: bs) := by
    omega
  have hB_scaled : (c + 1) * 3 ^ sumR (b0 :: bs) ≤
      (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * ((c + 1) * C₁ * (sumRE (b0 :: bs)) ^ A) := by
    have h := Nat.mul_le_mul_left (c + 1) hB
    have hr : (c + 1) * (C₁ * (sumRE (b0 :: bs)) ^ A * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs))) =
        (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * ((c + 1) * C₁ * (sumRE (b0 :: bs)) ^ A) := by
      ac_rfl
    omega
  have hmul_lt : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * blockX b0 <
      (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (c + (c + 1) * C₁ * (sumRE (b0 :: bs)) ^ A) := by
    rw [Nat.mul_add]
    have hc : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * c =
        c * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) := Nat.mul_comm _ _
    omega
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-- 列表中非 `c`-冷块（即 `c`-热块）的精确计数。 -/
def hotBlockCount (c : Nat) : List Block → Nat
  | [] => 0
  | b :: bs =>
      (if (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e) then 0 else 1) + hotBlockCount c bs

/-- 辅助引理：沿任意满足“每个非空后缀皆位于 log₂3 上方（`3^(sumR suff) ≤ 2^(sumRE suff)`）”的块链，
    热部超出冷部的净增量被 `(c + 1) * hotBlockCount c bs * 2^(sumRE bs)` 统一压制！ -/
private theorem waveHot_sub_waveCold_le_hotCount (c : Nat) :
    ∀ bs : List Block,
      (∀ (b : Block) (rest : List Block),
        (∃ pref : List Block, pref ++ (b :: rest) = bs) →
        3 ^ sumR (b :: rest) ≤ 2 ^ sumRE (b :: rest)) →
      waveHot c bs ≤ waveCold c bs + (c + 1) * hotBlockCount c bs * 2 ^ sumRE bs := by
  intro bs hsuff
  induction bs with
  | nil => simp [waveHot, waveCold, hotBlockCount]
  | cons b bs ih =>
    have hsuff_bs : ∀ (b' : Block) (rest : List Block),
        (∃ pref : List Block, pref ++ (b' :: rest) = bs) →
        3 ^ sumR (b' :: rest) ≤ 2 ^ sumRE (b' :: rest) := by
      intro b' rest ⟨pref, hpref⟩
      exact hsuff b' rest ⟨b :: pref, by simp [hpref]⟩
    have hih := ih hsuff_bs
    have hih_scaled : 2 ^ (b.r + b.e) * waveHot c bs ≤
        2 ^ (b.r + b.e) * waveCold c bs +
          (c + 1) * hotBlockCount c bs * 2 ^ (b.r + b.e + sumRE bs) := by
      have h := Nat.mul_le_mul_left (2 ^ (b.r + b.e)) hih
      rw [Nat.mul_add] at h
      have hpow : 2 ^ (b.r + b.e) * ((c + 1) * hotBlockCount c bs * 2 ^ sumRE bs) =
          (c + 1) * hotBlockCount c bs * 2 ^ (b.r + b.e + sumRE bs) := by
        rw [Nat.pow_add (a := 2) (b.r + b.e) (sumRE bs)]; ac_rfl
      rwa [hpow] at h
    simp only [waveHot, waveCold, hotBlockCount, sumRE]
    by_cases hcold : (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e)
    · simp only [hcold, ite_true, Nat.zero_add]
      have hhead : 3 ^ sumR bs * ((c + 1) * 3 ^ b.r) ≤
          3 ^ sumR bs * (2 ^ b.r + c * 2 ^ (b.r + b.e)) :=
        Nat.mul_le_mul_left _ hcold
      omega
    · simp only [hcold, ite_false]
      have hballot : 3 ^ sumR (b :: bs) ≤ 2 ^ sumRE (b :: bs) :=
        hsuff b bs ⟨[], rfl⟩
      have hhead_le : 3 ^ sumR bs * ((c + 1) * 3 ^ b.r) ≤
          (c + 1) * 2 ^ (b.r + b.e + sumRE bs) := by
        have hlhs : 3 ^ sumR bs * ((c + 1) * 3 ^ b.r) = (c + 1) * 3 ^ sumR (b :: bs) := by
          simp only [sumR]; rw [Nat.pow_add]; ac_rfl
        rw [hlhs]
        exact Nat.mul_le_mul_left (c + 1) (by simpa [sumRE] using hballot)
      have hsplit : (c + 1) * (1 + hotBlockCount c bs) * 2 ^ (b.r + b.e + sumRE bs) =
          (c + 1) * 2 ^ (b.r + b.e + sumRE bs) +
            (c + 1) * hotBlockCount c bs * 2 ^ (b.r + b.e + sumRE bs) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      omega

/-- 辅助引理：`ValidChain (pref ++ suff) r_end u_end` 对任意非空后缀保持 `ValidChain suff r_end u_end`。 -/
private theorem validChain_suffix :
    ∀ (pref : List Block) (b : Block) (rest : List Block) (r_end u_end : Nat),
      ValidChain (pref ++ (b :: rest)) r_end u_end →
      ValidChain (b :: rest) r_end u_end := by
  intro pref
  induction pref with
  | nil => intro b rest r_end u_end h; exact h
  | cons p ps ih =>
    intro b rest r_end u_end h
    cases ps with
    | nil =>
      exact h.2.2
    | cons p2 ps' =>
      have h2 : ValidChain ((p2 :: ps') ++ (b :: rest)) r_end u_end := h.2.2
      exact ih b rest r_end u_end h2

/-- **2d. 多热块 $m$-无关全局上界主定理（正面突破障碍 VI！）**：
    对**任意**块数 $m \ge 1$ 的闭合循环旋转至全局极小块起点 `x_min = blockX b0`，
    记 `p = hotBlockCount c (b0 :: bs)` 为循环中 $c$-热块（非 $c$-冷块）的个数（所有 $r=1$、
    `(2, e≥2)`、`(3, e≥2)` 等 $c$-冷块彻底消失不计入 `p`！），精确成立：
      `(2^k - 3^S) * x_min ≤ c * (2^k - 3^S) + (c + 1) * p * 2^k`！ -/
theorem multi_hot_block_m_independent_bound (c : Nat) (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) :
    (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * blockX b0 ≤
      c * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) +
        (c + 1) * hotBlockCount c (b0 :: bs) * 2 ^ sumRE (b0 :: bs) := by
  have hb0 := hpos b0 (List.mem_cons_self b0 bs)
  have hwave := cycle_wave_and_lt b0 bs hpos hcyc
  have hlt : 3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs) := hwave.1
  have hW_eq : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * blockX b0 = waveSum (b0 :: bs) := by
    have h := hwave.2
    rw [Nat.mul_sub_right_distrib]
    have hle : 3 ^ sumR (b0 :: bs) * blockX b0 ≤ 2 ^ sumRE (b0 :: bs) * blockX b0 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    omega
  have hsuff : ∀ (b : Block) (rest : List Block),
      (∃ pref : List Block, pref ++ (b :: rest) = b0 :: bs) →
      3 ^ sumR (b :: rest) ≤ 2 ^ sumRE (b :: rest) := by
    intro b rest ⟨pref, hpref⟩
    have hb_mem : b ∈ b0 :: bs := by
      rw [← hpref]; exact List.mem_append_right pref (List.mem_cons_self b rest)
    have hb_pos := hpos b hb_mem
    have hval_suf : ValidChain (b :: rest) b0.r b0.u :=
      validChain_suffix pref b rest b0.r b0.u (by rwa [hpref])
    have hb_min : 2 ^ b0.r * b0.u - 1 ≤ 2 ^ b.r * b.u - 1 := hmin b hb_mem
    exact Nat.le_of_lt (cycle_min_suffix_ballot b rest b0.r b0.u hb_pos.1 hb_pos.2.2 hb0.2.2 hval_suf hb_min)
  have hhot_le := waveHot_sub_waveCold_le_hotCount c (b0 :: bs) hsuff
  have htele := waveSum_c_shifted_telescoping c (b0 :: bs)
  have hc_sub : c * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) =
      c * 2 ^ sumRE (b0 :: bs) - c * 3 ^ sumR (b0 :: bs) := Nat.mul_sub_left_distrib _ _ _
  have hc_le : c * 3 ^ sumR (b0 :: bs) ≤ c * 2 ^ sumRE (b0 :: bs) :=
    Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
  rw [hW_eq, hc_sub]
  omega

/-- **2e. 多热块 $m$-无关 Rhin 线性对数形式尺寸界**：
    在 `Log23IrrationalityMeasure A C₁`（Rhin 1987 有效界 `A = 14, C₁ = 458`，全参数化）下，任意 $m$-块循环极小元素满足：
      `x_min ≤ c + (c + 1) * hotBlockCount c (b0 :: bs) * (1 + C₁ * k ^ A)`
    （完全摆脱总块数 $m$ 的线性依赖，仅依赖 $c$-热块数 `p`！）。 -/
theorem multi_hot_block_baker_bound {A C₁ : Nat} (c : Nat) (b0 : Block) (bs : List Block)
    (hBaker : Log23IrrationalityMeasure A C₁)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) :
    blockX b0 ≤ c + (c + 1) * hotBlockCount c (b0 :: bs) * (1 + C₁ * (sumRE (b0 :: bs)) ^ A) := by
  have hb0 := hpos b0 (List.mem_cons_self b0 bs)
  have hwave := cycle_wave_and_lt b0 bs hpos hcyc
  have hlt : 3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs) := hwave.1
  have hk2 : 2 ≤ sumRE (b0 :: bs) := by simp only [sumRE]; omega
  have hS1 : 1 ≤ sumR (b0 :: bs) := by simp only [sumR]; omega
  have hB : 3 ^ sumR (b0 :: bs) ≤
      C₁ * (sumRE (b0 :: bs)) ^ A * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) :=
    hBaker.2 (sumRE (b0 :: bs)) (sumR (b0 :: bs)) hk2 hS1 hlt
  have h2k_le : 2 ^ sumRE (b0 :: bs) ≤
      (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (1 + C₁ * (sumRE (b0 :: bs)) ^ A) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hcomm : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (C₁ * (sumRE (b0 :: bs)) ^ A) =
        C₁ * (sumRE (b0 :: bs)) ^ A * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) := Nat.mul_comm _ _
    omega
  have hmain := multi_hot_block_m_independent_bound c b0 bs hpos hcyc hmin
  have hD_pos : 0 < 2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs) := by omega
  have hscaled : (c + 1) * hotBlockCount c (b0 :: bs) * 2 ^ sumRE (b0 :: bs) ≤
      (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) *
        ((c + 1) * hotBlockCount c (b0 :: bs) * (1 + C₁ * (sumRE (b0 :: bs)) ^ A)) := by
    have h := Nat.mul_le_mul_left ((c + 1) * hotBlockCount c (b0 :: bs)) h2k_le
    have hr : (c + 1) * hotBlockCount c (b0 :: bs) *
        ((2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * (1 + C₁ * (sumRE (b0 :: bs)) ^ A)) =
        (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) *
        ((c + 1) * hotBlockCount c (b0 :: bs) * (1 + C₁ * (sumRE (b0 :: bs)) ^ A)) := by
      ac_rfl
    omega
  have hmul_le : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * blockX b0 ≤
      (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) *
        (c + (c + 1) * hotBlockCount c (b0 :: bs) * (1 + C₁ * (sumRE (b0 :: bs)) ^ A)) := by
    rw [Nat.mul_add]
    have hc : (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * c =
        c * (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) := Nat.mul_comm _ _
    omega
  exact Nat.le_of_mul_le_mul_left hmul_le hD_pos

-- ============================================================================
-- Section 3: 混合 2-块族 `[(r₀, e₀), (1, e₁)]` 精确坍缩与总偶游程唯一性
-- ============================================================================

/-- **3a. 混合 2-块族 `[(r₀, e₀), (1, e₁)]` 精确标量坍缩恒等式**：
    对任意 `r₀ ≥ 1, e₀ ≥ 1, e₁ ≥ 1` 构成的 2-块闭合循环，中间交叉项完全相消，精确成立：
      `(2^(r₀ + 1 + e₀ + e₁) - 3^(r₀ + 1)) * u₀ = 2^(1 + e₀ + e₁) + 2^e₀ - 3`！ -/
theorem two_block_r1_exact_collapse {r₀ e₀ e₁ u₀ u₁ : Nat}
    (he₀ : 1 ≤ e₀) (he₁ : 1 ≤ e₁)
    (htr0 : 2 ^ (e₀ + 1) * u₁ + 1 = 3 ^ r₀ * u₀ + 2 ^ e₀)
    (htr1 : 2 ^ (e₁ + r₀) * u₀ + 1 = 3 ^ 1 * u₁ + 2 ^ e₁) :
    3 ^ (r₀ + 1) < 2 ^ (r₀ + 1 + e₀ + e₁) ∧
      (2 ^ (r₀ + 1 + e₀ + e₁) - 3 ^ (r₀ + 1)) * u₀ = 2 ^ (1 + e₀ + e₁) + 2 ^ e₀ - 3 := by
  let b0 : Block := ⟨r₀, e₀, u₀⟩
  let b1 : Block := ⟨1, e₁, u₁⟩
  have hcyc : ValidChain [b0, b1] b0.r b0.u := ⟨he₀, htr0, he₁, htr1⟩
  have hcm := m_block_cramer_master b0 [b1] hcyc
  have heq_raw := hcm.1
  have hS : sumR [b0, b1] = r₀ + 1 := by simp [sumR, b0, b1]
  have hk : sumRE [b0, b1] = r₀ + 1 + e₀ + e₁ := by simp [sumRE, b0, b1]; omega
  have hdelta_raw : chainDelta [b0, b1] = 3 ^ 1 * (2 ^ e₀ - 1) + 2 ^ (e₀ + 1) * (2 ^ e₁ - 1) := by
    simp [chainDelta, sumR, b0, b1]
  rw [hS, hk, hdelta_raw] at heq_raw
  dsimp only [b0] at heq_raw
  have h2e0_ge2 : 2 ≤ 2 ^ e₀ := by
    have hs : e₀ = (e₀ - 1) + 1 := by omega
    rw [hs, Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := e₀ - 1) (by decide); omega
  have h2e1_ge2 : 2 ≤ 2 ^ e₁ := by
    have hs : e₁ = (e₁ - 1) + 1 := by omega
    rw [hs, Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := e₁ - 1) (by decide); omega
  have hdelta : 3 ^ 1 * (2 ^ e₀ - 1) + 2 ^ (e₀ + 1) * (2 ^ e₁ - 1) =
      2 ^ (1 + e₀ + e₁) + 2 ^ e₀ - 3 := by
    have hp1 : 2 ^ (e₀ + 1) = 2 * 2 ^ e₀ := by rw [Nat.pow_succ]; ac_rfl
    have hp2 : 2 ^ (e₀ + 1) * 2 ^ e₁ = 2 ^ (1 + e₀ + e₁) := by
      rw [← Nat.pow_add]; congr 1; omega
    have ha : 3 ^ 1 * (2 ^ e₀ - 1) = 3 * 2 ^ e₀ - 3 := by
      rw [Nat.pow_one, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hb : 2 ^ (e₀ + 1) * (2 ^ e₁ - 1) = 2 ^ (1 + e₀ + e₁) - 2 * 2 ^ e₀ := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, hp2, hp1]
    have hle1 : 2 * 2 ^ e₀ ≤ 2 ^ (1 + e₀ + e₁) := by
      rw [← hp2, hp1]
      have h1 : 2 * 2 ^ e₀ * 1 ≤ 2 * 2 ^ e₀ * 2 ^ e₁ :=
        Nat.mul_le_mul_left (2 * 2 ^ e₀) (show 1 ≤ 2 ^ e₁ by omega)
      omega
    rw [ha, hb]; omega
  rw [hdelta] at heq_raw
  have hrhs_pos : 0 < 2 ^ (1 + e₀ + e₁) + 2 ^ e₀ - 3 := by
    have hp : 8 ≤ 2 ^ (1 + e₀ + e₁) := by
      have h3 : 3 ≤ 1 + e₀ + e₁ := by omega
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) h3
      simpa using h
    omega
  have hmul_lt : 3 ^ (r₀ + 1) * u₀ < 2 ^ (r₀ + 1 + e₀ + e₁) * u₀ := by omega
  have hlt : 3 ^ (r₀ + 1) < 2 ^ (r₀ + 1 + e₀ + e₁) := Nat.lt_of_mul_lt_mul_right hmul_lt
  refine ⟨hlt, ?_⟩
  rw [Nat.mul_sub_right_distrib]
  have hle : 3 ^ (r₀ + 1) * u₀ ≤ 2 ^ (r₀ + 1 + e₀ + e₁) * u₀ :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
  omega

/-- **3b. 混合 2-块族 `[(r₀, e₀), (1, e₁)]` 总偶数游程 `E = e₀ + e₁` 唯一性定理**：
    对一切 `r₀ ≥ 2`，满足坍缩间隙 `3^(r₀+1) < 2^(r₀+1+E) ∧ 2^(r₀+1+E) - 3^(r₀+1) ≤ 2^(1+E) + 2^(E-1)`
    的总偶游程 `E` 至多唯一！ -/
theorem two_block_r1_unique_total_e {r₀ E₁ E₂ : Nat}
    (hr₀ : 2 ≤ r₀) (hE₁ : 2 ≤ E₁) (hE₂ : 2 ≤ E₂)
    (hlt1 : 3 ^ (r₀ + 1) < 2 ^ (r₀ + 1 + E₁))
    (hgap1 : 2 ^ (r₀ + 1 + E₁) - 3 ^ (r₀ + 1) ≤ 2 ^ (1 + E₁) + 2 ^ (E₁ - 1))
    (hlt2 : 3 ^ (r₀ + 1) < 2 ^ (r₀ + 1 + E₂))
    (hgap2 : 2 ^ (r₀ + 1 + E₂) - 3 ^ (r₀ + 1) ≤ 2 ^ (1 + E₂) + 2 ^ (E₂ - 1)) :
    E₁ = E₂ := by
  have hno_lt : ∀ a b : Nat, 2 ≤ a → 2 ≤ b → a < b →
      3 ^ (r₀ + 1) < 2 ^ (r₀ + 1 + a) →
      2 ^ (r₀ + 1 + b) - 3 ^ (r₀ + 1) ≤ 2 ^ (1 + b) + 2 ^ (b - 1) → False := by
    intro a b _ hb hab hlta hgapb
    have hle_ab : r₀ + 1 + a ≤ r₀ + b := by omega
    have hp1 : 2 ^ (r₀ + 1 + a) ≤ 2 ^ (r₀ + b) := Nat.pow_le_pow_right (by decide) hle_ab
    have hhalf : 2 ^ (r₀ + 1 + b) = 2 * 2 ^ (r₀ + b) := by
      have h : r₀ + 1 + b = (r₀ + b) + 1 := by omega
      rw [h, Nat.pow_succ]; ac_rfl
    have h4 : 4 * 2 ^ b ≤ 2 ^ (r₀ + b) := by
      rw [Nat.pow_add]
      have h4le : 4 ≤ 2 ^ r₀ := by
        have h : 2 ^ 2 ≤ 2 ^ r₀ := Nat.pow_le_pow_right (by decide) hr₀
        simpa using h
      exact Nat.mul_le_mul_right (2 ^ b) h4le
    have h2b1 : 2 ^ (1 + b) = 2 * 2 ^ b := by
      rw [Nat.pow_add, Nat.pow_one]
    have h2bm : 2 ^ (b - 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rcases Nat.lt_trichotomy E₁ E₂ with hlt | heq | hgt
  · exact False.elim (hno_lt E₁ E₂ hE₁ hE₂ hlt hlt1 hgap2)
  · exact heq
  · exact False.elim (hno_lt E₂ E₁ hE₂ hE₁ hgt hlt2 hgap1)

-- ============================================================================
-- Section 4: 一般连续相同 `(r, e)^d`-块链的固定点移位因子分解
-- ============================================================================

/-- 沿 `d` 个连续相同 `(r, e)`-块的精确 $x$-坐标链定义。 -/
def ConstBlockChain (r e : Nat) : Nat → Nat → Nat → Prop
  | 0, x₀, x_end => x₀ = x_end
  | d + 1, x₀, x_end =>
      ∃ x₁ : Nat, 2 ^ (r + e) * x₁ = 3 ^ r * x₀ + (3 ^ r - 2 ^ r) ∧
        ConstBlockChain r e d x₁ x_end

/-- **4a. 收缩型连续相同 `(r, e)^d`-块精确固定点移位因子分解**：
    若 `3^r < 2^(r+e)`，记 `Δ = 2^(r+e) - 3^r`，`w = 3^r - 2^r`，
    则沿任意 `d` 步 `(r, e)` 链精确成立：
      `2^(d*(r+e)) * (Δ * x_d) + 3^(d*r) * w = 3^(d*r) * (Δ * x₀) + 2^(d*(r+e)) * w`。 -/
theorem fixed_point_shift_contractive_chain {r e : Nat}
    (hlt : 3 ^ r < 2 ^ (r + e)) :
    ∀ (d x₀ x_d : Nat), ConstBlockChain r e d x₀ x_d →
      2 ^ (d * (r + e)) * ((2 ^ (r + e) - 3 ^ r) * x_d) + 3 ^ (d * r) * (3 ^ r - 2 ^ r) =
        3 ^ (d * r) * ((2 ^ (r + e) - 3 ^ r) * x₀) + 2 ^ (d * (r + e)) * (3 ^ r - 2 ^ r) := by
  intro d
  induction d with
  | zero =>
    intro x₀ x_d h
    simp only [ConstBlockChain] at h
    subst h
    simp
  | succ d ih =>
    intro x₀ x_d ⟨x₁, hstep, hrest⟩
    have hih := ih x₁ x_d hrest
    have h1 : 2 ^ (r + e) * ((2 ^ (r + e) - 3 ^ r) * x₁) + 3 ^ r * (3 ^ r - 2 ^ r) =
        3 ^ r * ((2 ^ (r + e) - 3 ^ r) * x₀) + 2 ^ (r + e) * (3 ^ r - 2 ^ r) := by
      have hmul := congrArg (fun t => (2 ^ (r + e) - 3 ^ r) * t) hstep
      dsimp only at hmul
      have hl : (2 ^ (r + e) - 3 ^ r) * (2 ^ (r + e) * x₁) =
          2 ^ (r + e) * ((2 ^ (r + e) - 3 ^ r) * x₁) := by ac_rfl
      have hr : (2 ^ (r + e) - 3 ^ r) * (3 ^ r * x₀ + (3 ^ r - 2 ^ r)) =
          3 ^ r * ((2 ^ (r + e) - 3 ^ r) * x₀) + (2 ^ (r + e) - 3 ^ r) * (3 ^ r - 2 ^ r) := by
        rw [Nat.mul_add]; congr 1; ac_rfl
      have hmul' : 2 ^ (r + e) * ((2 ^ (r + e) - 3 ^ r) * x₁) =
          3 ^ r * ((2 ^ (r + e) - 3 ^ r) * x₀) + (2 ^ (r + e) - 3 ^ r) * (3 ^ r - 2 ^ r) := by
        rw [← hl, hmul, hr]
      have hsub : (2 ^ (r + e) - 3 ^ r) * (3 ^ r - 2 ^ r) =
          2 ^ (r + e) * (3 ^ r - 2 ^ r) - 3 ^ r * (3 ^ r - 2 ^ r) :=
        Nat.mul_sub_right_distrib _ _ _
      rw [hsub] at hmul'
      have hle : 3 ^ r * (3 ^ r - 2 ^ r) ≤ 2 ^ (r + e) * (3 ^ r - 2 ^ r) :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
      omega
    have hA : 2 ^ (r + e) * (2 ^ (d * (r + e)) * ((2 ^ (r + e) - 3 ^ r) * x_d)) +
        2 ^ (r + e) * (3 ^ (d * r) * (3 ^ r - 2 ^ r)) =
        2 ^ (r + e) * (3 ^ (d * r) * ((2 ^ (r + e) - 3 ^ r) * x₁)) +
        2 ^ (r + e) * (2 ^ (d * (r + e)) * (3 ^ r - 2 ^ r)) := by
      rw [← Nat.mul_add (2 ^ (r + e)), ← Nat.mul_add (2 ^ (r + e)), hih]
    have hB : 3 ^ (d * r) * (2 ^ (r + e) * ((2 ^ (r + e) - 3 ^ r) * x₁)) +
        3 ^ (d * r) * (3 ^ r * (3 ^ r - 2 ^ r)) =
        3 ^ (d * r) * (3 ^ r * ((2 ^ (r + e) - 3 ^ r) * x₀)) +
        3 ^ (d * r) * (2 ^ (r + e) * (3 ^ r - 2 ^ r)) := by
      rw [← Nat.mul_add (3 ^ (d * r)), ← Nat.mul_add (3 ^ (d * r)), h1]
    have hp2 : 2 ^ (r + e) * 2 ^ (d * (r + e)) = 2 ^ ((d + 1) * (r + e)) := by
      rw [← Nat.pow_add]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
    have hp3 : 3 ^ (d * r) * 3 ^ r = 3 ^ ((d + 1) * r) := by
      rw [← Nat.pow_add]; congr 1; rw [Nat.add_mul, Nat.one_mul]
    have hmid1 : 2 ^ (r + e) * (3 ^ (d * r) * ((2 ^ (r + e) - 3 ^ r) * x₁)) =
        3 ^ (d * r) * (2 ^ (r + e) * ((2 ^ (r + e) - 3 ^ r) * x₁)) := by ac_rfl
    have hmid2 : 2 ^ (r + e) * (3 ^ (d * r) * (3 ^ r - 2 ^ r)) =
        3 ^ (d * r) * (2 ^ (r + e) * (3 ^ r - 2 ^ r)) := by ac_rfl
    have hL1 : 2 ^ (r + e) * (2 ^ (d * (r + e)) * ((2 ^ (r + e) - 3 ^ r) * x_d)) =
        2 ^ ((d + 1) * (r + e)) * ((2 ^ (r + e) - 3 ^ r) * x_d) := by
      rw [← Nat.mul_assoc, hp2]
    have hL2 : 3 ^ (d * r) * (3 ^ r * (3 ^ r - 2 ^ r)) =
        3 ^ ((d + 1) * r) * (3 ^ r - 2 ^ r) := by
      rw [← Nat.mul_assoc, hp3]
    have hR1 : 3 ^ (d * r) * (3 ^ r * ((2 ^ (r + e) - 3 ^ r) * x₀)) =
        3 ^ ((d + 1) * r) * ((2 ^ (r + e) - 3 ^ r) * x₀) := by
      rw [← Nat.mul_assoc, hp3]
    have hR2 : 2 ^ (r + e) * (2 ^ (d * (r + e)) * (3 ^ r - 2 ^ r)) =
        2 ^ ((d + 1) * (r + e)) * (3 ^ r - 2 ^ r) := by
      rw [← Nat.mul_assoc, hp2]
    rw [hL1, hmid2, hmid1, hR2] at hA
    rw [hL2, hR1] at hB
    omega

/-- **4b. 扩张型连续相同 `(r, e)^d`-块精确固定点移位因子分解**：
    若 `2^(r+e) < 3^r`，记 `Δ = 3^r - 2^(r+e)`，`w = 3^r - 2^r`，
    则沿任意 `d` 步 `(r, e)` 链精确成立：
      `2^(d*(r+e)) * (Δ * x_d + w) = 3^(d*r) * (Δ * x₀ + w)`！ -/
theorem fixed_point_shift_expansive_chain {r e : Nat}
    (hlt : 2 ^ (r + e) < 3 ^ r) :
    ∀ (d x₀ x_d : Nat), ConstBlockChain r e d x₀ x_d →
      2 ^ (d * (r + e)) * ((3 ^ r - 2 ^ (r + e)) * x_d + (3 ^ r - 2 ^ r)) =
        3 ^ (d * r) * ((3 ^ r - 2 ^ (r + e)) * x₀ + (3 ^ r - 2 ^ r)) := by
  intro d
  induction d with
  | zero =>
    intro x₀ x_d h
    simp only [ConstBlockChain] at h
    subst h
    simp
  | succ d ih =>
    intro x₀ x_d ⟨x₁, hstep, hrest⟩
    have hih := ih x₁ x_d hrest
    have h1 : 2 ^ (r + e) * ((3 ^ r - 2 ^ (r + e)) * x₁ + (3 ^ r - 2 ^ r)) =
        3 ^ r * ((3 ^ r - 2 ^ (r + e)) * x₀ + (3 ^ r - 2 ^ r)) := by
      have hmul := congrArg (fun t => (3 ^ r - 2 ^ (r + e)) * t) hstep
      dsimp only at hmul
      have hl : (3 ^ r - 2 ^ (r + e)) * (2 ^ (r + e) * x₁) =
          2 ^ (r + e) * ((3 ^ r - 2 ^ (r + e)) * x₁) := by ac_rfl
      have hr : (3 ^ r - 2 ^ (r + e)) * (3 ^ r * x₀ + (3 ^ r - 2 ^ r)) =
          3 ^ r * ((3 ^ r - 2 ^ (r + e)) * x₀) + (3 ^ r - 2 ^ (r + e)) * (3 ^ r - 2 ^ r) := by
        rw [Nat.mul_add]; congr 1; ac_rfl
      have hmul' : 2 ^ (r + e) * ((3 ^ r - 2 ^ (r + e)) * x₁) =
          3 ^ r * ((3 ^ r - 2 ^ (r + e)) * x₀) + (3 ^ r - 2 ^ (r + e)) * (3 ^ r - 2 ^ r) := by
        rw [← hl, hmul, hr]
      have hsub : (3 ^ r - 2 ^ (r + e)) * (3 ^ r - 2 ^ r) =
          3 ^ r * (3 ^ r - 2 ^ r) - 2 ^ (r + e) * (3 ^ r - 2 ^ r) :=
        Nat.mul_sub_right_distrib _ _ _
      rw [hsub] at hmul'
      have hle : 2 ^ (r + e) * (3 ^ r - 2 ^ r) ≤ 3 ^ r * (3 ^ r - 2 ^ r) :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
      rw [Nat.mul_add (2 ^ (r + e)), Nat.mul_add (3 ^ r)]
      omega
    have hA := congrArg (fun t => 2 ^ (r + e) * t) hih
    have hB := congrArg (fun t => 3 ^ (d * r) * t) h1
    dsimp only at hA hB
    have hp2 : 2 ^ (r + e) * 2 ^ (d * (r + e)) = 2 ^ ((d + 1) * (r + e)) := by
      rw [← Nat.pow_add]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
    have hp3 : 3 ^ (d * r) * 3 ^ r = 3 ^ ((d + 1) * r) := by
      rw [← Nat.pow_add]; congr 1; rw [Nat.add_mul, Nat.one_mul]
    calc 2 ^ ((d + 1) * (r + e)) * ((3 ^ r - 2 ^ (r + e)) * x_d + (3 ^ r - 2 ^ r))
        = 2 ^ (r + e) * (2 ^ (d * (r + e)) * ((3 ^ r - 2 ^ (r + e)) * x_d + (3 ^ r - 2 ^ r))) := by
          rw [← Nat.mul_assoc, hp2]
      _ = 2 ^ (r + e) * (3 ^ (d * r) * ((3 ^ r - 2 ^ (r + e)) * x₁ + (3 ^ r - 2 ^ r))) := hA
      _ = 3 ^ (d * r) * (2 ^ (r + e) * ((3 ^ r - 2 ^ (r + e)) * x₁ + (3 ^ r - 2 ^ r))) := by ac_rfl
      _ = 3 ^ (d * r) * (3 ^ r * ((3 ^ r - 2 ^ (r + e)) * x₀ + (3 ^ r - 2 ^ r))) := hB
      _ = 3 ^ ((d + 1) * r) * ((3 ^ r - 2 ^ (r + e)) * x₀ + (3 ^ r - 2 ^ r)) := by
          rw [← Nat.mul_assoc, hp3]

/-- 辅助引理：任意 `2^a` 与 `3^b` 互素（`∀ d, d ∣ 2^a → d ∣ 3^b → d = 1`）。 -/
private theorem coprime_pow2_pow3 : ∀ (a b d : Nat), d ∣ 2 ^ a → d ∣ 3 ^ b → d = 1 := by
  intro a b d h2 h3
  have hd_odd : d % 2 = 1 := by
    have h3odd_gen : ∀ m : Nat, 3 ^ m % 2 = 1 := by
      intro m; induction m with
      | zero => decide
      | succ m ih =>
        rw [Nat.pow_succ, Nat.mul_mod, ih]
    have h3odd : 3 ^ b % 2 = 1 := h3odd_gen b
    rcases h3 with ⟨q, hq⟩
    have : (d * q) % 2 = 1 := by omega
    by_cases h0 : d % 2 = 0
    · rcases Nat.dvd_of_mod_eq_zero h0 with ⟨k, hk⟩
      rw [hk] at this
      have : (2 * (k * q)) % 2 = 0 := by omega
      have hmul : 2 * k * q = 2 * (k * q) := by ac_rfl
      omega
    · omega
  -- 任意奇数整除 2^a 必等于 1（对 a 归纳）
  have hodd_dvd_pow2 : ∀ (n k : Nat), k % 2 = 1 → k ∣ 2 ^ n → k = 1 := by
    intro n
    induction n with
    | zero =>
      intro k _ hk
      exact Nat.eq_one_of_dvd_one hk
    | succ n ih =>
      intro k hk_odd hk_dvd
      have hcop : ∀ g : Nat, g ∣ k → g ∣ 2 → g = 1 := by
        intro g hgk hg2
        have hle : g ≤ 2 := Nat.le_of_dvd (by decide) hg2
        have hg_ne0 : g ≠ 0 := by intro h0; subst h0; rcases hg2 with ⟨q, hq⟩; omega
        have hg_ne2 : g ≠ 2 := by
          intro h2g; subst h2g
          rcases hgk with ⟨q, hq⟩; omega
        omega
      have hk_dvd' : k ∣ 2 * 2 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm] at hk_dvd; exact hk_dvd
      exact ih k hk_odd (euclid_coprime_dvd hcop hk_dvd')
  exact hodd_dvd_pow2 a d hd_odd h2

/-- **4c. 任意循环内连续 $d$ 个 `(1, 1)`-块的精确 $(4^d, 3^d)$ 整除与指数尺寸锁**：
    若任意 Collatz 轨道或循环内包含 `d` 个连续 `(r=1, e=1)`-块 `x₀ → ... → x_d`（`1 < x₀, 1 < x_d`），
    则 `4^d * (x_d - 1) = 3^d * (x₀ - 1)`，故 `4^d ∣ (x₀ - 1)`、`3^d ∣ (x_d - 1)`，
    直接迫使 `4^d + 1 ≤ x₀` 与 `3^d + 1 ≤ x_d`！ -/
theorem r1_e1_run_exact_divisibility {d x₀ x_d : Nat}
    (hchain : ConstBlockChain 1 1 d x₀ x_d)
    (hx0 : 1 < x₀) (hxd : 1 < x_d) :
    4 ^ d * (x_d - 1) = 3 ^ d * (x₀ - 1) ∧
      4 ^ d ∣ (x₀ - 1) ∧ 3 ^ d ∣ (x_d - 1) ∧
      4 ^ d + 1 ≤ x₀ ∧ 3 ^ d + 1 ≤ x_d := by
  have hbase := fixed_point_shift_contractive_chain (r := 1) (e := 1) (by decide) d x₀ x_d hchain
  have h4d_gen : ∀ n : Nat, 2 ^ (n * (1 + 1)) = 4 ^ n := by
    intro n; induction n with
    | zero => decide
    | succ n ih =>
      have he : (n + 1) * (1 + 1) = n * (1 + 1) + 2 := by omega
      rw [he, Nat.pow_add, Nat.pow_succ, ih]; rfl
  have h4d := h4d_gen d
  simp only [Nat.pow_one, show (2 : Nat) ^ (1 + 1) - 3 = 1 by decide,
    show (3 : Nat) - 2 = 1 by decide, Nat.one_mul, Nat.mul_one, h4d] at hbase
  have heq : 4 ^ d * (x_d - 1) = 3 ^ d * (x₀ - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_one]
    have h1 : 4 ^ d ≤ 4 ^ d * x_d := by
      have := Nat.mul_le_mul_left (4 ^ d) (show 1 ≤ x_d by omega); omega
    have h2 : 3 ^ d ≤ 3 ^ d * x₀ := by
      have := Nat.mul_le_mul_left (3 ^ d) (show 1 ≤ x₀ by omega); omega
    omega
  have hcop43 : ∀ g : Nat, g ∣ 4 ^ d → g ∣ 3 ^ d → g = 1 := by
    intro g hg4 hg3
    rw [← h4d] at hg4
    exact coprime_pow2_pow3 (d * (1 + 1)) d g hg4 hg3
  have hdvd4 : 4 ^ d ∣ (x₀ - 1) :=
    euclid_coprime_dvd hcop43 ⟨x_d - 1, heq.symm⟩
  have hdvd3 : 3 ^ d ∣ (x_d - 1) :=
    euclid_coprime_dvd (fun g hg3 hg4 => hcop43 g hg4 hg3) ⟨x₀ - 1, heq⟩
  have hge4 : 4 ^ d ≤ x₀ - 1 := Nat.le_of_dvd (by omega) hdvd4
  have hge3 : 3 ^ d ≤ x_d - 1 := Nat.le_of_dvd (by omega) hdvd3
  exact ⟨heq, hdvd4, hdvd3, by omega, by omega⟩

end CollatzResearch
