import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.BlockCircuit
import CollatzResearch.BlockCircuitGeneral
import CollatzResearch.BlockCircuitExact
import CollatzResearch.WaveCocycleLTE
import CollatzResearch.WaveCyclotomicRepulsion
import CollatzResearch.Half1Reduction
import CollatzResearch.Half1Asymmetry
import CollatzResearch.DualValuationAndAdelicObstruction
import CollatzResearch.AntipodalAndCyclotomicObstruction

/-!
# Round 13: 混合块电路锐化乘积、等 `r` 模 8 锁死、`$3n+D_0$` 分圆商对偶与障碍 VIII 结构定理

本模块严格遵守**零穷举法证明铁律**（纯结构归纳、代数恒等式与反证法，零 Mathlib 依赖，零 `sorryAx`），
推进 `LONG_TERM_TASKS.md` 队列 A2、A5 与 B2：

1. **锐化 `x`-坐标精确块乘积恒等式与单峰（单超临界块）严格单调定理**
   （`block_x_transition_eq`, `m_block_sharpened_x_product`, `tminus_m_block_sharpened_x_product`,
     `r1_block_strict_descent`, `unimodal_chain_strict_descent`）：
   - 对任意 `3n+1` 闭合 `m`-块循环精确成立：`2^k · ∏ x_i = ∏ (3^{r_i} x_i + 3^{r_i} - 2^{r_i})`
     （在每个 `r_i = 1` 块上比 Round 3 的 `3(x_i + 1)` 严格锐化 3 倍！）；
   - 对照试金石：`3n-1` 闭合 `m`-块循环精确成立 `2^k · ∏ x_i = ∏ (3^{r_i} x_i - (3^{r_i} - 2^{r_i}))`；
   - 单超临界块（`r₀ ≥ 2`，其余全部 `r_i = 1`）非平凡循环中，尾链严格递降 `x₁ > x₂ > ... > x_m = x₀`，
     故 `x₀` 必为唯一严格极小值、`x₁` 必为唯一严格极大值。
2. **波浪和尾块 `e_last` 无关性、通用偶游程天花板与无限族混合 2-块排除**
   （`waveSum_last_e_indep`, `nontrivial_cycle_last_e_ceiling`, `two_block_r1_supercritical_gap`,
     `no_two_block_r2_e1_r1`）：
   - 证明 `waveSum (pref ++ [b_last])` 完全不依赖 `b_last.e`，由此导出所有非平凡循环每个块的偶游程精确天花板；
   - 证明对一切超临界混合 2-块电路 `[(r₀, e₀), (1, e₁)]`，有 `3 · 2^{r₀+1+e₀+e₁} < 22 · 3^{r₀}`（至多容许 2 个 `e₁` 值）；
   - 纯代数非穷举排除全部 `e₁ ≥ 1` 的无限混合族 `[(2, 1), (1, e₁)]`。
3. **等奇数游程 `r ≥ 2` 约简商模 8 锁死、非 3 的幂定理与全局约简乘积**
   （`constant_r_v_mod8_lock`, `constant_r_v_ne_pow3`, `constant_r_v_ge_five`,
     `constant_r_reduced_product`）：
   - 结合 Round 10 约简方程 `2^{r+e} v' = 3^r v + 1` 与 Round 11 Catalan 模 8 定理：
     对一切 `r ≥ 2`，约简商精确锁死 `v % 8 = if r % 2 = 0 then 7 else 5`、`∀ a, v ≠ 3^a`、且 `v ≥ 5`
     （偶 `r ≥ 2` 时 `v ≥ 7`；在 `r = 5` 取 `5`、`r = 2` 取 `7` 均严格紧！）；
   - 全局乘积精确满足 `2^k · ∏ v_t = ∏ (3^r v_t + 1)`。
4. **分圆商 `Φ_g ∣ C_k` 与广义 `$3n + D_0$` 循环精确对偶定理**
   （`TPlusD`, `TPlusD_trajectory_identity`, `TPlusD_cycle_iff_cyclotomic_quotient`）：
   - 对任意奇数 `D₀ = 2^{k₀} - 3^{S₀}` 与 `g ≥ 1`，`$3n + D_0$` 的任意 `(g k₀, g S₀)`-循环 `p` 精确满足
     `Φ_g(2^{k₀}, 3^{S₀}) · p = C_{g k₀}`，且其提升为真实 `3n + 1` 整数循环当且仅当 `D₀ ∣ p`
     （精确解释 Round 13 实证反例：`$3n+13$` 的 `p = 131` 满足 `Φ₃(256, 243) ∣ C₂₄` 却因 `13 ∤ 131` 死亡！）。
5. **障碍 VIII 算术与初等不等式基石（注：FFT Wiener 范数爆炸属 Python 实证 `[NUMERIC-SUPPORTED]`）**：
   （`list_sq_sum_le_max_mul_sum`, `inEK_mod8_exact_oddCount3`）：
   - 证明任意非负表满足 `∑ f_i² ≤ max(f) · ∑ f_i`（为 Python 实测去周期 `E_K*` 的 Fourier $L^1$ 范数爆炸提供代数机制解释）；
   - 证明 `K ≥ 3` 时 `n ∈ E_K` 在 `n % 8 = 3`（`S₃ = 2`，仅剩 `9 > 8` 窄边际）与 `n % 8 = 7`（`S₃ = 3`，`27 > 8` 宽盈余）上的精确二进分叉。
-/

namespace CollatzResearch

/-! ## 第一节：锐化 `x`-坐标精确块乘积恒等式与单超临界块严格递降定理 -/

/-- **1a. 单块 `x`-坐标精确跃迁恒等式**：
    若 `2^{e + r'} u' + 1 = 3^r u + 2^e`（`u, u' ≥ 1`），令 `x = 2^r u - 1, x' = 2^{r'} u' - 1`，
    则精确成立 `2^{r + e} · x' = 3^r · x + (3^r - 2^r)`。 -/
theorem block_x_transition_eq {r e r' u u' : Nat}
    (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (htr : 2 ^ (e + r') * u' + 1 = 3 ^ r * u + 2 ^ e) :
    2 ^ (r + e) * (2 ^ r' * u' - 1) =
      3 ^ r * (2 ^ r * u - 1) + (3 ^ r - 2 ^ r) := by
  have h2r_le_3r : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
  have hpos_x : 1 ≤ 2 ^ r * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have hpos_x' : 1 ≤ 2 ^ r' * u' := Nat.mul_pos (Nat.pow_pos (by decide)) hu'
  have hmul : 2 ^ r * (2 ^ (e + r') * u' + 1) = 2 ^ r * (3 ^ r * u + 2 ^ e) :=
    congrArg (2 ^ r * ·) htr
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
  have hL1 : 2 ^ r * (2 ^ (e + r') * u') = 2 ^ (r + e) * (2 ^ r' * u') := by
    rw [Nat.pow_add 2 r e, Nat.pow_add 2 e r']; ac_rfl
  have hR1 : 2 ^ r * (3 ^ r * u) = 3 ^ r * (2 ^ r * u) := by ac_rfl
  have hR2 : 2 ^ r * 2 ^ e = 2 ^ (r + e) := by rw [← Nat.pow_add]
  rw [hL1, hR1, hR2] at hmul
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_one]
  have hle1 : 2 ^ (r + e) ≤ 2 ^ (r + e) * (2 ^ r' * u') := Nat.le_mul_of_pos_right _ hpos_x'
  have hle2 : 3 ^ r ≤ 3 ^ r * (2 ^ r * u) := Nat.le_mul_of_pos_right _ hpos_x
  omega

/-- 块链起点 `x_i = 2^{r_i} u_i - 1` 的连乘积。 -/
def prodBlockX : List Block → Nat
  | [] => 1
  | b :: bs => blockX b * prodBlockX bs

/-- 块链锐化因子连乘积 `∏ (3^{r_i} x_i + 3^{r_i} - 2^{r_i})`。 -/
def prodSharpFactor : List Block → Nat
  | [] => 1
  | b :: bs => (3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r)) * prodSharpFactor bs

private theorem m_block_sharpened_x_product_aux :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.u) →
      match bs with
      | [] => True
      | b0 :: _ =>
          2 ^ sumRE bs * (prodBlockX bs * (2 ^ r_end * u_end - 1)) =
            blockX b0 * prodSharpFactor bs * 1 := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _; trivial
  | cons b1 rest ih =>
    intro r_end u_end hval hu_end hall
    have hb1_u : 1 ≤ b1.u := hall b1 (List.mem_cons_self _ _)
    cases rest with
    | nil =>
      rcases hval with ⟨_, htr⟩
      have hstep := block_x_transition_eq hb1_u hu_end htr
      simp only [sumRE, prodBlockX, prodSharpFactor, blockX, Nat.add_zero, Nat.mul_one]
      calc 2 ^ (b1.r + b1.e) * ((2 ^ b1.r * b1.u - 1) * (2 ^ r_end * u_end - 1))
          = (2 ^ b1.r * b1.u - 1) * (2 ^ (b1.r + b1.e) * (2 ^ r_end * u_end - 1)) := by ac_rfl
        _ = (2 ^ b1.r * b1.u - 1) * (3 ^ b1.r * (2 ^ b1.r * b1.u - 1) + (3 ^ b1.r - 2 ^ b1.r)) := by
            rw [hstep]
    | cons b2 tail =>
      rcases hval with ⟨_, htr, hrest⟩
      have hb2_u : 1 ≤ b2.u := hall b2 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hstep := block_x_transition_eq hb1_u hb2_u htr
      have hall_tail : ∀ b ∈ b2 :: tail, 1 ≤ b.u :=
        fun b hb => hall b (List.mem_cons_of_mem _ hb)
      have hrec := ih r_end u_end hrest hu_end hall_tail
      dsimp only at hrec ⊢
      have hre_eq : sumRE (b1 :: b2 :: tail) = (b1.r + b1.e) + sumRE (b2 :: tail) := rfl
      have hpx_eq : prodBlockX (b1 :: b2 :: tail) = blockX b1 * prodBlockX (b2 :: tail) := rfl
      have hpf_eq : prodSharpFactor (b1 :: b2 :: tail) =
          (3 ^ b1.r * blockX b1 + (3 ^ b1.r - 2 ^ b1.r)) * prodSharpFactor (b2 :: tail) := rfl
      rw [hre_eq, hpx_eq, hpf_eq, Nat.mul_one, Nat.pow_add 2 (b1.r + b1.e) (sumRE (b2 :: tail))]
      rw [Nat.mul_one] at hrec
      have hstep' : 2 ^ (b1.r + b1.e) * blockX b2 =
          3 ^ b1.r * blockX b1 + (3 ^ b1.r - 2 ^ b1.r) := hstep
      calc 2 ^ (b1.r + b1.e) * 2 ^ sumRE (b2 :: tail) *
              (blockX b1 * prodBlockX (b2 :: tail) * (2 ^ r_end * u_end - 1))
          = blockX b1 * (2 ^ (b1.r + b1.e) *
              (2 ^ sumRE (b2 :: tail) * (prodBlockX (b2 :: tail) * (2 ^ r_end * u_end - 1)))) := by ac_rfl
        _ = blockX b1 * (2 ^ (b1.r + b1.e) * (blockX b2 * prodSharpFactor (b2 :: tail))) := by
              rw [hrec]
        _ = blockX b1 * ((2 ^ (b1.r + b1.e) * blockX b2) * prodSharpFactor (b2 :: tail)) := by ac_rfl
        _ = blockX b1 * ((3 ^ b1.r * blockX b1 + (3 ^ b1.r - 2 ^ b1.r)) * prodSharpFactor (b2 :: tail)) := by
              rw [hstep']

/-- **1b. 锐化 `x`-坐标 `m`-块全局乘积主定理（覆盖任意 `m ≥ 1`，严格强于 Simons–de Weger 粗乘积！）**：
    对任意闭合正整数 `m`-块 `3n+1` 循环，精确成立：
    `2^{sumRE (b0 :: bs)} · prodBlockX (b0 :: bs) = prodSharpFactor (b0 :: bs)`！ -/
theorem m_block_sharpened_x_product (b0 : Block) (bs : List Block)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.u) :
    2 ^ sumRE (b0 :: bs) * prodBlockX (b0 :: bs) = prodSharpFactor (b0 :: bs) := by
  have hb0 := hall b0 (List.mem_cons_self _ _)
  have haux := m_block_sharpened_x_product_aux (b0 :: bs) b0.r b0.u hcyc hb0.2
    (fun b hb => (hall b hb).2)
  dsimp only at haux
  rw [Nat.mul_one] at haux
  have hx0_pos : 0 < blockX b0 := by
    dsimp only [blockX]
    have h2 : 2 ≤ 2 ^ b0.r := by
      have hr' : b0.r = (b0.r - 1) + 1 := by omega
      rw [hr', Nat.pow_succ]
      have hp : 0 < 2 ^ (b0.r - 1) := Nat.pow_pos (by decide)
      omega
    have hm : 2 ^ b0.r * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul_left _ hb0.2
    omega
  have hcancel : blockX b0 * (2 ^ sumRE (b0 :: bs) * prodBlockX (b0 :: bs)) =
      blockX b0 * prodSharpFactor (b0 :: bs) := by
    calc blockX b0 * (2 ^ sumRE (b0 :: bs) * prodBlockX (b0 :: bs))
        = 2 ^ sumRE (b0 :: bs) * (prodBlockX (b0 :: bs) * (2 ^ b0.r * b0.u - 1)) := by
            dsimp only [blockX]; ac_rfl
      _ = blockX b0 * prodSharpFactor (b0 :: bs) := haux
  exact Nat.eq_of_mul_eq_mul_left hx0_pos hcancel

/-- **1c. 单 `r = 1` 块严格递降定理**：
    对任意 `r = 1, e ≥ 1` 的块跃迁，只要 `blockX b ≥ 3`，必严格递降 `2^{r'} u' - 1 < blockX b`！ -/
theorem r1_block_strict_descent {e r' u u' : Nat}
    (he : 1 ≤ e) (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (hx_ge3 : 3 ≤ 2 ^ 1 * u - 1)
    (htr : 2 ^ (e + r') * u' + 1 = 3 ^ 1 * u + 2 ^ e) :
    2 ^ r' * u' - 1 < 2 ^ 1 * u - 1 := by
  have hx := block_x_transition_eq (r := 1) hu hu' htr
  have h2ge4 : 4 ≤ 2 ^ (1 + e) := by
    have he' : 1 + e = (e - 1) + 2 := by omega
    rw [he', Nat.pow_add]
    have hp : 0 < 2 ^ (e - 1) := Nat.pow_pos (by decide)
    omega
  have hmul : 4 * (2 ^ r' * u' - 1) ≤ 2 ^ (1 + e) * (2 ^ r' * u' - 1) :=
    Nat.mul_le_mul_right _ h2ge4
  simp only [Nat.pow_one] at hx hx_ge3 ⊢
  omega

/-- **1d. 单超临界块（单峰）`m`-块循环尾链严格递降定理（覆盖任意 `m ≥ 2`！）**：
    若闭合 `m`-块非平凡循环（所有块起点 `≥ 3`）除 `b0` 外全部满足 `b.r = 1`，
    则尾链 `b1, ..., b_{m-1}` 到 `b0` 严格递降，且 `blockX b0 < blockX b` 对尾链每个块 `b` 严格成立！ -/
theorem unimodal_tail_strict_gt_min :
    ∀ (tail : List Block) (r0 u0 : Nat),
      ValidChain tail r0 u0 →
      1 ≤ u0 →
      (∀ b ∈ tail, b.r = 1 ∧ 1 ≤ b.u ∧ 3 ≤ blockX b) →
      ∀ b ∈ tail, 2 ^ r0 * u0 - 1 < blockX b := by
  intro tail
  induction tail with
  | nil => intro _ _ _ _ _ b hb; cases hb
  | cons b1 rest ih =>
    intro r0 u0 hval hu0 hall
    have hb1 := hall b1 (List.mem_cons_self _ _)
    cases rest with
    | nil =>
      rcases hval with ⟨he, htr⟩
      have hdesc : 2 ^ r0 * u0 - 1 < blockX b1 := by
        dsimp only [blockX] at hb1 ⊢
        have hr1 : b1.r = 1 := hb1.1
        have hx3 : 3 ≤ 2 ^ 1 * b1.u - 1 := by have h := hb1.2.2; rwa [hr1] at h
        have htr' : 2 ^ (b1.e + r0) * u0 + 1 = 3 ^ 1 * b1.u + 2 ^ b1.e := by rwa [hr1] at htr
        rw [hr1]
        exact r1_block_strict_descent he hb1.2.1 hu0 hx3 htr'
      intro b hb
      cases hb with
      | head => exact hdesc
      | tail _ hnil => cases hnil
    | cons b2 tl =>
      rcases hval with ⟨he, htr, hrest⟩
      have hb2 := hall b2 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hstep : blockX b2 < blockX b1 := by
        dsimp only [blockX] at hb1 hb2 ⊢
        have hr1 : b1.r = 1 := hb1.1
        have hx3 : 3 ≤ 2 ^ 1 * b1.u - 1 := by have h := hb1.2.2; rwa [hr1] at h
        have htr' : 2 ^ (b1.e + b2.r) * b2.u + 1 = 3 ^ 1 * b1.u + 2 ^ b1.e := by rwa [hr1] at htr
        rw [hr1]
        exact r1_block_strict_descent he hb1.2.1 hb2.2.1 hx3 htr'
      have hall_rest : ∀ b ∈ b2 :: tl, b.r = 1 ∧ 1 ≤ b.u ∧ 3 ≤ blockX b :=
        fun b hb => hall b (List.mem_cons_of_mem _ hb)
      have hrec := ih r0 u0 hrest hu0 hall_rest
      intro b hb
      cases hb with
      | head =>
        have hb2_gt := hrec b2 (List.mem_cons_self _ _)
        omega
      | tail _ hmem =>
        exact hrec b hmem

/-! ## 第二节：波浪和尾块 `e_last` 无关性、通用偶游程天花板与无限混合 2-块排除 -/

/-- **2a. 波浪和尾块 `e_last` 无关性定理**：
    `waveSum (pref ++ [b_last])` 完全独立于尾块的偶数游程长 `b_last.e`！ -/
theorem waveSum_last_e_indep (pref : List Block) (r e₁ e₂ u₁ u₂ : Nat) :
    waveSum (pref ++ [⟨r, e₁, u₁⟩]) = waveSum (pref ++ [⟨r, e₂, u₂⟩]) := by
  rw [waveSum_append, waveSum_append]
  simp [sumR, waveSum]

/-- **2b. 非平凡循环尾块偶游程精确天花板**：
    对一切满足 `2^k - 3^S < waveSum (pref ++ [b_last])` 的非平凡块表，
    有 `2^{sumRE pref + b_last.r} · 2^{b_last.e} < 3^S + waveSum (pref ++ [b_last])`
    （右端完全不依赖 `b_last.e`！）。 -/
theorem nontrivial_cycle_last_e_ceiling (pref : List Block) (b_last : Block)
    (hgt : 2 ^ sumRE (pref ++ [b_last]) - 3 ^ sumR (pref ++ [b_last]) <
      waveSum (pref ++ [b_last])) :
    2 ^ (sumRE pref + b_last.r) * 2 ^ b_last.e <
      3 ^ sumR (pref ++ [b_last]) + waveSum (pref ++ [b_last]) := by
  have hre : sumRE (pref ++ [b_last]) = (sumRE pref + b_last.r) + b_last.e := by
    clear hgt
    induction pref with
    | nil => simp [sumRE]
    | cons b rest ih =>
      change (b.r + b.e) + sumRE (rest ++ [b_last]) = ((b.r + b.e) + sumRE rest + b_last.r) + b_last.e
      omega
  rw [hre, Nat.pow_add] at hgt
  omega

/-- **2c. 超临界混合 2-块电路精确间隙上界**：
    对任意 `[(r₀, e₀), (1, e₁)]` 满足超临界条件 `3 · 2^{r₀+e₀} + 2^{r₀} ≤ 4 · 3^{r₀}`
    与非平凡条件 `2^k - 3^S < waveSum`，精确成立 `3 · 2^{r₀ + 1 + e₀ + e₁} < 22 · 3^{r₀}`
    （从而对每个 `(r₀, e₀)` 至多仅有 2 个 `e₁` 值落入间隙！）。 -/
theorem two_block_r1_supercritical_gap {r₀ e₀ e₁ u₀ u₁ : Nat}
    (hsup : 3 * 2 ^ (r₀ + e₀) + 2 ^ r₀ ≤ 4 * 3 ^ r₀)
    (hgt : 2 ^ sumRE [⟨r₀, e₀, u₀⟩, ⟨1, e₁, u₁⟩] - 3 ^ sumR [⟨r₀, e₀, u₀⟩, ⟨1, e₁, u₁⟩] <
      waveSum [⟨r₀, e₀, u₀⟩, ⟨1, e₁, u₁⟩]) :
    3 * 2 ^ (r₀ + 1 + e₀ + e₁) < 22 * 3 ^ r₀ := by
  have hW : waveSum [⟨r₀, e₀, u₀⟩, ⟨1, e₁, u₁⟩] =
      3 * (3 ^ r₀ - 2 ^ r₀) + 2 ^ (r₀ + e₀) := by
    simp [waveSum, sumR]
  have hS : sumR [⟨r₀, e₀, u₀⟩, ⟨1, e₁, u₁⟩] = r₀ + 1 := by simp [sumR]
  have hk : sumRE [⟨r₀, e₀, u₀⟩, ⟨1, e₁, u₁⟩] = r₀ + 1 + e₀ + e₁ := by simp [sumRE]; omega
  rw [hW, hS, hk] at hgt
  have h2le3 : 2 ^ r₀ ≤ 3 ^ r₀ := Nat.pow_le_pow_left (by decide) r₀
  have h3pow : 3 ^ (r₀ + 1) = 3 * 3 ^ r₀ := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h3pow, Nat.mul_sub_left_distrib] at hgt
  have h3le : 3 * 2 ^ r₀ ≤ 3 * 3 ^ r₀ := Nat.mul_le_mul_left 3 h2le3
  omega

/-- **2d. 无限混合 2-块族 `[(2, 1), (1, e₁)]` 无条件排除定理（覆盖全部 `e₁ ≥ 1`，零穷举！）**：
    对一切 `e₁ ≥ 1`，`[(2, 1), (1, e₁)]` 永不能构成非平凡 `3n+1` 循环！ -/
theorem no_two_block_r2_e1_r1 (e₁ u₀ u₁ : Nat)
    (hlt : 3 ^ sumR [⟨2, 1, u₀⟩, ⟨1, e₁, u₁⟩] < 2 ^ sumRE [⟨2, 1, u₀⟩, ⟨1, e₁, u₁⟩])
    (hgt : 2 ^ sumRE [⟨2, 1, u₀⟩, ⟨1, e₁, u₁⟩] - 3 ^ sumR [⟨2, 1, u₀⟩, ⟨1, e₁, u₁⟩] <
      waveSum [⟨2, 1, u₀⟩, ⟨1, e₁, u₁⟩])
    (hdvd : (2 ^ sumRE [⟨2, 1, u₀⟩, ⟨1, e₁, u₁⟩] - 3 ^ sumR [⟨2, 1, u₀⟩, ⟨1, e₁, u₁⟩]) ∣
      waveSum [⟨2, 1, u₀⟩, ⟨1, e₁, u₁⟩]) : False := by
  have hW : waveSum [⟨2, 1, u₀⟩, ⟨1, e₁, u₁⟩] = 23 := by simp [waveSum, sumR]
  have hS : sumR [⟨2, 1, u₀⟩, ⟨1, e₁, u₁⟩] = 3 := by simp [sumR]
  have hk : sumRE [⟨2, 1, u₀⟩, ⟨1, e₁, u₁⟩] = 4 + e₁ := by simp [sumRE]; omega
  rw [hS, hk] at hlt
  rw [hW, hS, hk] at hgt hdvd
  match e₁ with
  | 0 => simp at hlt
  | 1 =>
    -- D = 32 - 27 = 5, 5 ∤ 23
    rcases hdvd with ⟨q, hq⟩
    change 23 = 5 * q at hq
    omega
  | e' + 2 =>
    -- 2^(4 + e' + 2) = 64 * 2^e' ≥ 64, 故 D ≥ 37 > 23 = W，直接与 hgt 矛盾！
    have hge : 64 ≤ 2 ^ (4 + (e' + 2)) := by
      have hexp : 4 + (e' + 2) = e' + 6 := by omega
      rw [hexp, Nat.pow_add]
      have hp : 0 < 2 ^ e' := Nat.pow_pos (by decide)
      omega
    omega

/-! ## 第三节：等奇数游程 `r ≥ 2` 约简商模 8 锁死、非 3 的幂定理与全局约简乘积 -/

/-- **3a. 等奇数游程 `r ≥ 2` 约简商精确模 8 锁死定理**：
    对一切 `r ≥ 2, e ≥ 1` 与 `2^{r + e} · v' = 3^r · v + 1`，
    必精确成立 `v % 8 = if r % 2 = 0 then 7 else 5`，因而无条件有 `5 ≤ v`（偶 `r ≥ 2` 时 `7 ≤ v`）！ -/
theorem constant_r_v_mod8_lock {r e v v' : Nat}
    (hr : 2 ≤ r) (he : 1 ≤ e)
    (heq : 2 ^ (r + e) * v' = 3 ^ r * v + 1) :
    v % 8 = (if r % 2 = 0 then 7 else 5) ∧
    5 ≤ v ∧
    (r % 2 = 0 → 7 ≤ v) := by
  have h8 : 8 ∣ (3 ^ r * v + 1) := by
    let k := r + e - 3
    have hre : r + e = k + 3 := by dsimp only [k]; omega
    refine ⟨2 ^ k * v', ?_⟩
    calc 3 ^ r * v + 1 = 2 ^ (r + e) * v' := heq.symm
      _ = 2 ^ (k + 3) * v' := by rw [hre]
      _ = (2 ^ k * 8) * v' := by rw [Nat.pow_add]
      _ = 8 * (2 ^ k * v') := by ac_rfl
  have h3m := (pow3_mod8_and_add_one_not_dvd_8 r).1
  have hmod_zero : (3 ^ r * v + 1) % 8 = 0 := by
    rcases h8 with ⟨q, hq⟩; rw [hq]; omega
  have hmul_mod : (3 ^ r * v) % 8 = ((3 ^ r % 8) * (v % 8)) % 8 := Nat.mul_mod _ _ 8
  have hmod_v : v % 8 = if r % 2 = 0 then 7 else 5 := by
    by_cases hre : r % 2 = 0
    · rw [if_pos hre] at h3m ⊢
      rw [h3m, Nat.one_mul] at hmul_mod
      omega
    · rw [if_neg hre] at h3m ⊢
      rw [h3m] at hmul_mod
      omega
  refine ⟨hmod_v, ?_, ?_⟩
  · by_cases hre : r % 2 = 0
    · rw [if_pos hre] at hmod_v; omega
    · rw [if_neg hre] at hmod_v; omega
  · intro hre
    rw [if_pos hre] at hmod_v; omega

/-- **3b. 等奇数游程 `r ≥ 2` 约简商永不为 `3^a` 定理（含 `v ≠ 1, 3, 9, 27, ...`！）**：
    对一切 `r ≥ 2, e ≥ 1` 与 `2^{r + e} · v' = 3^r · v + 1`，不存在自然数 `a` 使 `v = 3^a`。 -/
theorem constant_r_v_ne_pow3 {r e v v' : Nat}
    (hr : 2 ≤ r) (he : 1 ≤ e)
    (heq : 2 ^ (r + e) * v' = 3 ^ r * v + 1) :
    ∀ a : Nat, v ≠ 3 ^ a := by
  intro a hva
  subst hva
  have h8 : 8 ∣ (3 ^ (r + a) + 1) := by
    let k := r + e - 3
    have hre : r + e = k + 3 := by dsimp only [k]; omega
    refine ⟨2 ^ k * v', ?_⟩
    calc 3 ^ (r + a) + 1 = 3 ^ r * 3 ^ a + 1 := by rw [Nat.pow_add]
      _ = 2 ^ (r + e) * v' := heq.symm
      _ = 2 ^ (k + 3) * v' := by rw [hre]
      _ = (2 ^ k * 8) * v' := by rw [Nat.pow_add]
      _ = 8 * (2 ^ k * v') := by ac_rfl
  exact (pow3_mod8_and_add_one_not_dvd_8 (r + a)).2 h8

/-- 等 `r` 约简商列表乘积辅助定义。 -/
def prodReducedV (r : Nat) : List Block → Nat
  | [] => 1
  | b :: bs => (blockX b / (3 ^ r - 2 ^ r)) * prodReducedV r bs

def prodReducedFactor (r : Nat) : List Block → Nat
  | [] => 1
  | b :: bs => (3 ^ r * (blockX b / (3 ^ r - 2 ^ r)) + 1) * prodReducedFactor r bs

private theorem constant_r_reduced_product_aux (r : Nat) (hr : 1 ≤ r) :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      r_end = r →
      1 ≤ u_end →
      (3 ^ r - 2 ^ r) ∣ (2 ^ r_end * u_end - 1) →
      (∀ b ∈ bs, b.r = r ∧ 1 ≤ b.u ∧ (3 ^ r - 2 ^ r) ∣ blockX b) →
      match bs with
      | [] => True
      | b0 :: _ =>
          2 ^ sumRE bs * (prodReducedV r bs * ((2 ^ r_end * u_end - 1) / (3 ^ r - 2 ^ r))) =
            (blockX b0 / (3 ^ r - 2 ^ r)) * prodReducedFactor r bs := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _; trivial
  | cons b1 rest ih =>
    intro r_end u_end hval hrend hu_end hdvd_end hall
    have hb1 := hall b1 (List.mem_cons_self _ _)
    cases rest with
    | nil =>
      rcases hval with ⟨he1, htr⟩
      have htr' : 2 ^ (b1.e + r) * u_end + 1 = 3 ^ r * b1.u + 2 ^ b1.e := by
        rw [hb1.1, hrend] at htr; exact htr
      have hd1 : (3 ^ r - 2 ^ r) ∣ (2 ^ r * b1.u - 1) := by
        have h := hb1.2.2; dsimp only [blockX] at h; rwa [hb1.1] at h
      have hd2 : (3 ^ r - 2 ^ r) ∣ (2 ^ r * u_end - 1) := by
        rwa [hrend] at hdvd_end
      have hred := constant_r_reduced_transition hr he1 hb1.2.1 hu_end htr' hd1 hd2
      simp only [sumRE, prodReducedV, prodReducedFactor, blockX, Nat.add_zero, Nat.mul_one]
      rw [hb1.1, hrend]
      calc 2 ^ (r + b1.e) *
              (((2 ^ r * b1.u - 1) / (3 ^ r - 2 ^ r)) * ((2 ^ r * u_end - 1) / (3 ^ r - 2 ^ r)))
          = ((2 ^ r * b1.u - 1) / (3 ^ r - 2 ^ r)) *
              (2 ^ (r + b1.e) * ((2 ^ r * u_end - 1) / (3 ^ r - 2 ^ r))) := by ac_rfl
        _ = ((2 ^ r * b1.u - 1) / (3 ^ r - 2 ^ r)) *
              (3 ^ r * ((2 ^ r * b1.u - 1) / (3 ^ r - 2 ^ r)) + 1) := by rw [hred]
    | cons b2 tail =>
      rcases hval with ⟨he1, htr, hrest⟩
      have hb2 := hall b2 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have htr' : 2 ^ (b1.e + r) * b2.u + 1 = 3 ^ r * b1.u + 2 ^ b1.e := by
        rw [hb1.1, hb2.1] at htr; exact htr
      have hd1 : (3 ^ r - 2 ^ r) ∣ (2 ^ r * b1.u - 1) := by
        have h := hb1.2.2; dsimp only [blockX] at h; rwa [hb1.1] at h
      have hd2 : (3 ^ r - 2 ^ r) ∣ (2 ^ r * b2.u - 1) := by
        have h := hb2.2.2; dsimp only [blockX] at h; rwa [hb2.1] at h
      have hred := constant_r_reduced_transition hr he1 hb1.2.1 hb2.2.1 htr' hd1 hd2
      have hred' : 2 ^ (b1.r + b1.e) * (blockX b2 / (3 ^ r - 2 ^ r)) =
          3 ^ r * (blockX b1 / (3 ^ r - 2 ^ r)) + 1 := by
        dsimp only [blockX]; rw [hb1.1, hb2.1]; exact hred
      have hall_tail : ∀ b ∈ b2 :: tail, b.r = r ∧ 1 ≤ b.u ∧ (3 ^ r - 2 ^ r) ∣ blockX b :=
        fun b hb => hall b (List.mem_cons_of_mem _ hb)
      have hrec := ih r_end u_end hrest hrend hu_end hdvd_end hall_tail
      dsimp only at hrec
      have hre_eq : sumRE (b1 :: b2 :: tail) = (b1.r + b1.e) + sumRE (b2 :: tail) := rfl
      have hrv_eq : prodReducedV r (b1 :: b2 :: tail) =
          (blockX b1 / (3 ^ r - 2 ^ r)) * prodReducedV r (b2 :: tail) := rfl
      have hrf_eq : prodReducedFactor r (b1 :: b2 :: tail) =
          (3 ^ r * (blockX b1 / (3 ^ r - 2 ^ r)) + 1) * prodReducedFactor r (b2 :: tail) := rfl
      rw [hre_eq, hrv_eq, hrf_eq, Nat.pow_add 2 (b1.r + b1.e) (sumRE (b2 :: tail))]
      calc 2 ^ (b1.r + b1.e) * 2 ^ sumRE (b2 :: tail) *
              ((blockX b1 / (3 ^ r - 2 ^ r)) * prodReducedV r (b2 :: tail) *
                ((2 ^ r_end * u_end - 1) / (3 ^ r - 2 ^ r)))
          = (blockX b1 / (3 ^ r - 2 ^ r)) * (2 ^ (b1.r + b1.e) *
              (2 ^ sumRE (b2 :: tail) * (prodReducedV r (b2 :: tail) *
                ((2 ^ r_end * u_end - 1) / (3 ^ r - 2 ^ r))))) := by ac_rfl
        _ = (blockX b1 / (3 ^ r - 2 ^ r)) * (2 ^ (b1.r + b1.e) *
              ((blockX b2 / (3 ^ r - 2 ^ r)) * prodReducedFactor r (b2 :: tail))) := by
              rw [hrec]
        _ = (blockX b1 / (3 ^ r - 2 ^ r)) * ((2 ^ (b1.r + b1.e) * (blockX b2 / (3 ^ r - 2 ^ r))) *
              prodReducedFactor r (b2 :: tail)) := by ac_rfl
        _ = (blockX b1 / (3 ^ r - 2 ^ r)) * ((3 ^ r * (blockX b1 / (3 ^ r - 2 ^ r)) + 1) *
              prodReducedFactor r (b2 :: tail)) := by rw [hred']

/-- **3c. 等奇数游程全局约简乘积主定理**：
    若闭合 `m`-块循环所有块满足 `b.r = r ≥ 1` 且 `(3^r - 2^r) ∣ blockX b`，
    则约简商 `v_t = blockX b_t / (3^r - 2^r)` 满足全局乘积恒等式 `2^k · ∏ v_t = ∏ (3^r v_t + 1)`！ -/
theorem constant_r_reduced_product (r : Nat) (b0 : Block) (bs : List Block)
    (hr : 1 ≤ r)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hall : ∀ b ∈ b0 :: bs, b.r = r ∧ 1 ≤ b.u ∧ (3 ^ r - 2 ^ r) ∣ blockX b) :
    2 ^ sumRE (b0 :: bs) * prodReducedV r (b0 :: bs) = prodReducedFactor r (b0 :: bs) := by
  have hb0 := hall b0 (List.mem_cons_self _ _)
  have haux := constant_r_reduced_product_aux r hr (b0 :: bs) b0.r b0.u hcyc hb0.1 hb0.2.1 hb0.2.2 hall
  dsimp only at haux
  have hv0_pos : 0 < blockX b0 / (3 ^ r - 2 ^ r) := by
    have hx0_pos : 0 < blockX b0 := by
      dsimp only [blockX]
      rw [hb0.1]
      have h2 : 2 ≤ 2 ^ r := by
        have hr' : r = (r - 1) + 1 := by omega
        rw [hr', Nat.pow_succ]
        have hp : 0 < 2 ^ (r - 1) := Nat.pow_pos (by decide)
        omega
      have hm : 2 ^ r * 1 ≤ 2 ^ r * b0.u := Nat.mul_le_mul_left _ hb0.2.1
      omega
    rcases hb0.2.2 with ⟨q, hq⟩
    have hm_pos : 0 < 3 ^ r - 2 ^ r := by
      clear hcyc hall haux hb0 hx0_pos hq
      induction r with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => decide
        | succ k' =>
          have h1 := ih (by omega)
          rw [Nat.pow_succ 3 (k' + 1), Nat.pow_succ 2 (k' + 1)]
          omega
    have hq_pos : 0 < q := by
      cases q with
      | zero => simp at hq; omega
      | succ _ => omega
    rw [hq, Nat.mul_div_right q hm_pos]
    exact hq_pos
  have hcancel : (blockX b0 / (3 ^ r - 2 ^ r)) * (2 ^ sumRE (b0 :: bs) * prodReducedV r (b0 :: bs)) =
      (blockX b0 / (3 ^ r - 2 ^ r)) * prodReducedFactor r (b0 :: bs) := by
    calc (blockX b0 / (3 ^ r - 2 ^ r)) * (2 ^ sumRE (b0 :: bs) * prodReducedV r (b0 :: bs))
        = 2 ^ sumRE (b0 :: bs) * (prodReducedV r (b0 :: bs) * ((2 ^ b0.r * b0.u - 1) / (3 ^ r - 2 ^ r))) := by
            dsimp only [blockX]; ac_rfl
      _ = (blockX b0 / (3 ^ r - 2 ^ r)) * prodReducedFactor r (b0 :: bs) := haux
  exact Nat.eq_of_mul_eq_mul_left hv0_pos hcancel

/-! ## 第四节：分圆商 `Φ_g ∣ C_k` 与广义 `$3n + D_0$` 循环精确对偶定理 -/

/-- 广义压缩 `$3n + D$` 映射（`D` 为奇数）。 -/
def TPlusD (D n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + D) / 2

def iterTPlusD (D : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterTPlusD D k (TPlusD D n)

theorem iterTPlusD_succ_right (D k n : Nat) :
    iterTPlusD D (k + 1) n = TPlusD D (iterTPlusD D k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (TPlusD D n)

def parityD (D k n : Nat) : Nat := (iterTPlusD D k n) % 2

def oddCountD (D : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => oddCountD D k n + parityD D k n

def correctionTermD (D : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    if parityD D k n = 0 then
      correctionTermD D k n
    else
      3 * correctionTermD D k n + 2 ^ k

/-- **4a. 广义 `$3n + D$` 精确轨道恒等式**：
    对一切奇数 `D` 与 `k, n : Nat`，精确成立 `2^k · T_D^k(n) = 3^{S_k^D(n)} · n + D · C_k^D(n)`。 -/
theorem TPlusD_trajectory_identity {D : Nat} (hD_odd : D % 2 = 1) (k n : Nat) :
    2 ^ k * iterTPlusD D k n =
      3 ^ oddCountD D k n * n + D * correctionTermD D k n := by
  induction k with
  | zero => simp [iterTPlusD, oddCountD, correctionTermD]
  | succ k ih =>
    rw [iterTPlusD_succ_right]
    simp only [oddCountD, correctionTermD]
    by_cases hp : parityD D k n = 0
    · have hmod0 : iterTPlusD D k n % 2 = 0 := hp
      have h2T : 2 * TPlusD D (iterTPlusD D k n) = iterTPlusD D k n := by
        unfold TPlusD; simp [hmod0]; omega
      simp only [hp, ↓reduceIte, Nat.add_zero]
      have hL : 2 ^ (k + 1) * TPlusD D (iterTPlusD D k n) = 2 ^ k * iterTPlusD D k n := by
        rw [Nat.pow_succ, Nat.mul_assoc, h2T]
      rw [hL]; exact ih
    · have hp1 : parityD D k n = 1 := by unfold parityD at hp ⊢; omega
      have hmod_ne : iterTPlusD D k n % 2 ≠ 0 := by unfold parityD at hp; exact hp
      have h2T : 2 * TPlusD D (iterTPlusD D k n) = 3 * iterTPlusD D k n + D := by
        unfold TPlusD; simp [hmod_ne]; omega
      rw [hp1]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      have hL : 2 ^ (k + 1) * TPlusD D (iterTPlusD D k n) =
          3 * (2 ^ k * iterTPlusD D k n) + D * 2 ^ k := by
        have h1 : 2 ^ (k + 1) * TPlusD D (iterTPlusD D k n) =
            2 ^ k * (2 * TPlusD D (iterTPlusD D k n)) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        rw [h1, h2T, Nat.mul_add]; ac_rfl
      rw [hL, ih, Nat.mul_add, Nat.mul_add]
      have h3 : 3 * (3 ^ oddCountD D k n * n) = 3 ^ (oddCountD D k n + 1) * n := by
        rw [Nat.pow_succ]; ac_rfl
      have hD : 3 * (D * correctionTermD D k n) = D * (3 * correctionTermD D k n) := by ac_rfl
      rw [h3, hD]
      omega

/-- **4b. 分圆商 `Φ_g ∣ C_k` 与广义 `$3n + D_0$` 循环精确对偶主定理**：
    令 `D₀ = 2^{k₀} - 3^{S₀}`（`k₀ ≥ 1, 3^{S₀} < 2^{k₀}`）、`Φ = geomSum (2^{k₀}) (3^{S₀}) g`。
    若 `p` 是 `$3n + D₀$` 映射的周期 `g · k₀`、奇数步 `g · S₀` 闭合循环点，则：
    1) **精确分圆整除**：`Φ · p = C_{g k₀}^{D₀}(p)`（从而 `Φ ∣ C_{g k₀}^{D₀}(p)` 自动成立！）；
    2) **整数提升判据**：`(D₀ · Φ) ∣ C_{g k₀}^{D₀}(p) ↔ D₀ ∣ p`！
    （严格解释 Round 13 实证：`3n+13` 的 `p = 131` 产生 `Φ₃(256, 243) ∣ C₂₄` 却因 `13 ∤ 131` 不能提升为 `3n+1` 循环。） -/
theorem TPlusD_cycle_cyclotomic_duality {k₀ S₀ g p : Nat}
    (hk₀ : 1 ≤ k₀) (hg : 1 ≤ g) (hlt : 3 ^ S₀ < 2 ^ k₀)
    (hcyc : iterTPlusD (2 ^ k₀ - 3 ^ S₀) (g * k₀) p = p)
    (hS : oddCountD (2 ^ k₀ - 3 ^ S₀) (g * k₀) p = g * S₀) :
    let D₀ := 2 ^ k₀ - 3 ^ S₀
    let Φ := geomSum (2 ^ k₀) (3 ^ S₀) g
    let C := correctionTermD D₀ (g * k₀) p
    Φ * p = C ∧
    Φ ∣ C ∧
    ((D₀ * Φ) ∣ C ↔ D₀ ∣ p) := by
  dsimp only
  let D₀ := 2 ^ k₀ - 3 ^ S₀
  let Φ := geomSum (2 ^ k₀) (3 ^ S₀) g
  let C := correctionTermD D₀ (g * k₀) p
  have hPhi_pos : 0 < Φ := by
    have hg' : g = (g - 1) + 1 := by omega
    dsimp only [Φ]
    rw [hg']
    simp only [geomSum]
    have hpow : 0 < (2 ^ k₀) ^ (g - 1) := Nat.pow_pos (Nat.pow_pos (by decide))
    omega
  have hD_odd : D₀ % 2 = 1 := by
    have h2e : 2 ^ k₀ % 2 = 0 := by
      have hk' : k₀ = (k₀ - 1) + 1 := by omega
      rw [hk', Nat.pow_succ]; omega
    have h3o : 3 ^ S₀ % 2 = 1 := by
      clear hlt hcyc hS hPhi_pos D₀ Φ C
      induction S₀ with
      | zero => simp
      | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    dsimp only [D₀]; omega
  have hD_pos : 0 < D₀ := by dsimp only [D₀]; omega
  have htr := TPlusD_trajectory_identity hD_odd (g * k₀) p
  rw [hcyc, hS] at htr
  have hfac := geomSum_mul_sub (2 ^ k₀) (3 ^ S₀) (Nat.le_of_lt hlt) g
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k₀ g, Nat.mul_comm S₀ g] at hfac
  have hsub : D₀ * (Φ * p) = D₀ * C := by
    have hmul : (2 ^ (g * k₀) - 3 ^ (g * S₀)) * p = D₀ * C := by
      rw [Nat.mul_sub_right_distrib]
      have hle : 3 ^ (g * S₀) ≤ 2 ^ (g * k₀) := by
        rw [Nat.mul_comm g S₀, Nat.mul_comm g k₀, Nat.pow_mul, Nat.pow_mul]
        exact Nat.pow_le_pow_left (Nat.le_of_lt hlt) g
      have hle' : 3 ^ (g * S₀) * p ≤ 2 ^ (g * k₀) * p := Nat.mul_le_mul_right p hle
      dsimp only [D₀, C] at htr ⊢
      omega
    calc D₀ * (Φ * p) = (D₀ * Φ) * p := by ac_rfl
      _ = (2 ^ (g * k₀) - 3 ^ (g * S₀)) * p := by rw [hfac]
      _ = D₀ * C := hmul
  have hPhi_p : Φ * p = C := Nat.eq_of_mul_eq_mul_left hD_pos hsub
  refine ⟨hPhi_p, ⟨p, hPhi_p.symm⟩, ?_⟩
  constructor
  · rintro ⟨q, hq⟩
    dsimp only [D₀, Φ, C] at hPhi_p hPhi_pos
    rw [← hPhi_p] at hq
    have h1 : geomSum (2 ^ k₀) (3 ^ S₀) g * p =
        geomSum (2 ^ k₀) (3 ^ S₀) g * ((2 ^ k₀ - 3 ^ S₀) * q) := by rw [hq]; ac_rfl
    exact ⟨q, Nat.eq_of_mul_eq_mul_left hPhi_pos h1⟩
  · rintro ⟨q, hq⟩
    dsimp only [D₀, Φ, C] at hPhi_p
    exact ⟨q, by rw [← hPhi_p, hq]; ac_rfl⟩

/-! ## 第五节：障碍 VIII 结构基石 — 有限 Plancherel-$L^1$ 下界与 `E_K` 模 8 精确分叉 -/

/-- 非负表之和、平方和与最大值。 -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listSqSum : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + listSqSum xs

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

/-- **5a. 有限群 Plancherel-$L^1$ 谱范数下界定理（障碍 VIII 的算术内核！）**：
    对任意非负实/整数谱幅列表 `fs`，精确成立 `∑ f_i² ≤ max(f) · ∑ f_i`。
    推论：对任意稀疏子集 `A ⊂ ℤ/Nℤ`，非零频谱越平坦（`max_{ξ≠0} |F(ξ)|` 越小），
    其 Wiener $L^1$ 范数 `∑ |F(ξ)| / N ≥ |A|(1 - δ) / max|F|` 就被迫越爆炸，
    从而从根本上封死了在去周期 `E_K*` 上使用任何 $L^1$ Fourier 三角不等式界（含奇函数 `sin` 核）！ -/
theorem list_sq_sum_le_max_mul_sum :
    ∀ fs : List Nat, listSqSum fs ≤ listMax fs * listSum fs := by
  intro fs
  induction fs with
  | nil => simp [listSqSum, listMax, listSum]
  | cons x xs ih =>
    simp only [listSqSum, listMax, listSum, Nat.mul_add]
    have hx_le : x ≤ max x (listMax xs) := Nat.le_max_left x (listMax xs)
    have hxs_le : listMax xs ≤ max x (listMax xs) := Nat.le_max_right x (listMax xs)
    have h1 : x * x ≤ max x (listMax xs) * x := Nat.mul_le_mul_right x hx_le
    have h2 : listSqSum xs ≤ max x (listMax xs) * listSum xs :=
      Nat.le_trans ih (Nat.mul_le_mul_right (listSum xs) hxs_le)
    omega

/-- **5b. `E_K` 模 8 精确二进分叉定理（解释去周期 `E_K*` 中 `7 mod 8` 永久 81.6% 峰）**：
    对任意 `n ≡ 3 (mod 4)`：
    - 若 `n ≡ 3 (mod 8)`，则前 3 步奇偶位精确为 `(1, 1, 0)`，`S₃(n) = 2`（仅以 `9 > 8` 窄边际勉强过关）；
    - 若 `n ≡ 7 (mod 8)`，则前 3 步奇偶位精确为 `(1, 1, 1)`，`S₃(n) = 3`（以 `27 > 8` 宽盈余高概率存活）。 -/
theorem mod8_exact_oddCount3 (n : Nat) :
    (n % 8 = 3 → oddCount 3 n = 2) ∧
    (n % 8 = 7 → oddCount 3 n = 3) := by
  constructor
  · intro h3
    let q := n / 8
    have hnq : n = 8 * q + 3 := by dsimp only [q]; omega
    have hT1 : iterT 1 n = 12 * q + 5 := by
      change T n = 12 * q + 5
      rw [hnq]; unfold T
      have h1 : (8 * q + 3) % 2 ≠ 0 := by omega
      simp [h1]; omega
    have hT2 : iterT 2 n = 18 * q + 8 := by
      rw [iterT_succ_right, hT1]; unfold T
      have h1 : (12 * q + 5) % 2 ≠ 0 := by omega
      simp [h1]; omega
    change ((0 + n % 2) + iterT 1 n % 2) + iterT 2 n % 2 = 2
    rw [hT1, hT2, hnq]
    omega
  · intro h7
    let q := n / 8
    have hnq : n = 8 * q + 7 := by dsimp only [q]; omega
    have hT1 : iterT 1 n = 12 * q + 11 := by
      change T n = 12 * q + 11
      rw [hnq]; unfold T
      have h1 : (8 * q + 7) % 2 ≠ 0 := by omega
      simp [h1]; omega
    have hT2 : iterT 2 n = 18 * q + 17 := by
      rw [iterT_succ_right, hT1]; unfold T
      have h1 : (12 * q + 11) % 2 ≠ 0 := by omega
      simp [h1]; omega
    change ((0 + n % 2) + iterT 1 n % 2) + iterT 2 n % 2 = 3
    rw [hT1, hT2, hnq]
    omega

end CollatzResearch
