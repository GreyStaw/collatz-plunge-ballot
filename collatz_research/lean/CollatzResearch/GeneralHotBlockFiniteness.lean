import CollatzResearch.Half1CarryBudgetAndConstantRPullback

/-!
# Round 22：一般 `c`-冷块移位收缩、全局块 `r` 天花板与无尾块限制的单热块有限性主定理

本模块完全在纯 Lean 4 内核（仅依赖 `Init`，零 Mathlib、零 `sorry`、零穷举）中完成半壁 II 队列 A1 的关键突破，
将 Round 20 仅限 `∀ b ∈ bs, b.r = 1` 的有限性定理彻底推广为**对尾块 `b.r` 无任何限制**的一般 `c`-冷块理论：

1. **一般 `c`-冷块均匀移位收缩与自动斜率收缩** (`cold_c_block_shift_contraction`, `cold_c_block_is_contractive`, `cold_c_block_nonincreasing`)：
   - 对**一切** `c ≥ 1, r ≥ 1` 与任意 `c`-冷块 `(c + 1) * 3^r ≤ 2^r + c * 2^(r + e)`：
     - `(3 * c + 1) * 3^r ≤ 3 * c * 2^(r + e)`（从而自动满足斜率收缩 `3^r < 2^(r + e)`）；
     - `(3 * c + 1) * (x' - c) ≤ 3 * c * (x - c)`（对每个固定 `c` 具有严格远离 `1` 的均匀收缩因子 `3c / (3c + 1)`！）；
     - 当 `c ≤ x` 时非增 `x' ≤ x`。
2. **一般 `c`-热块移位上升界与纯 `Nat` Bernoulli 下界** (`hot_c_block_shift_bound`, `pow_succ_ge_two_mul_pow`)：
   - 对一切 `c ≥ 1, e ≥ 1, c + 1 ≤ x`：`2 * 2^r * (x' - c) < (c + 2) * 3^r * (x - c)`；
   - 纯 `Nat` Bernoulli：`∀ a ≥ 1, 2 * a ^ a ≤ (a + 1) ^ a`。
3. **全局 `c`-冷块线性压制主定理（任意 `c ≥ 1`、任意 `m`、无条件！）** (`cycle_cold_c_linear_bound`)：
   - 对一切满足 `c + 1 ≤ blockX b0`（从而对一切 `1 ≤ c ≤ 10` 无条件成立！）的非平凡闭合循环：
     `coldCCount c (b0 :: bs) < 3 * c * len2 (c + 2) * hotCSumR c (b0 :: bs)`！
4. **全局每块 `r` 天花板与步数线界** (`block_add_one_growth_bound`, `cycle_every_block_r_le_hot_add_len2`, `cycle_sumRE_lt_two_sumR_add_len`)：
   - 任意循环中**每一个**块 `b ∈ b0 :: bs`（无论热块还是冷块，尾块 `b.r` 完全不受限！）均满足：
     `b.r ≤ hotCSumR c (b0 :: bs) + len2 (blockX b0)`；
   - 任意闭合循环无条件满足 `sumRE (b0 :: bs) < 2 * sumR (b0 :: bs) + (b0 :: bs).length`。
5. **超对数热游程有限性总定理与两大旗舰推论**（参数化于 Rhin 1987 已严谨证明的 `Log23IrrationalityMeasure A C₁`，可取 `A = 14, C₁ = 458`；未在 Lean 内核从头形式化 Rhin 1987）：
   - `cycle_finite_of_hot_sumR_le_mul_len2`：对任意 `c ≥ 1, λ ≥ 1`，所有满足 `hotCSumR c (b0 :: bs) ≤ λ * len2 (blockX b0)` 的循环均显式有限；
   - **旗舰推论 1** `single_c_hot_block_cycles_finite_of_log23`：对一切 `1 ≤ c ≤ 10`，全部任意块数 `m ≥ 1`、尾链 `∀ b ∈ bs, IsColdBlock c b`（**对尾块 `b.r` 零限制！**混合任意大的 `(1, e≥1), (2, e≥2), (3, e≥2), (4, e≥3), (6, e≥4), (8, e≥5), (10, e≥6), ...` 冷块）的非平凡循环均完全有限！
   - **旗舰推论 2** `cycle_hot10_sumR_super_logarithmic`：对一切 `λ ≥ 1`，存在显式阈值 `L₀`，使一切满足 `L₀ ≤ len2 (blockX b0)` 的非平凡 Collatz 循环（任意 `m`、任意热块数 `p`、任意 `(r_t, e_t)`）必满足 `λ * len2 (blockX b0) < hotCSumR 10 (b0 :: bs)`（即 `S_hot(10) / log₂(x_min) → ∞`）！
-/

namespace CollatzResearch

/-! ## 第一节：一般 `c`-冷块均匀移位收缩与 `c`-热块移位上升界 -/

private theorem three_mul_pow2_le_two_mul_pow3 :
    ∀ r : Nat, 1 ≤ r → 3 * 2 ^ r ≤ 2 * 3 ^ r := by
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
      have h3 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [Nat.pow_succ]; ac_rfl
      rw [h2, h3]
      omega

/-- **1a. 一般 `c`-冷块均匀移位收缩主定理（对一切 `c ≥ 1, r ≥ 1`）**：
    若 `(c + 1) * 3^r ≤ 2^r + c * 2^(r + e)` 且 `2^(r + e) * x' = 3^r * x + (3^r - 2^r)`，则：
    1. `(3 * c + 1) * 3^r ≤ 3 * c * 2^(r + e)`；
    2. `(3 * c + 1) * (x' - c) ≤ 3 * c * (x - c)`！ -/
theorem cold_c_block_shift_contraction {c r e x x' : Nat} (hr : 1 ≤ r)
    (hcold : (c + 1) * 3 ^ r ≤ 2 ^ r + c * 2 ^ (r + e))
    (htr : 2 ^ (r + e) * x' = 3 ^ r * x + (3 ^ r - 2 ^ r)) :
    (3 * c + 1) * 3 ^ r ≤ 3 * c * 2 ^ (r + e) ∧
      (3 * c + 1) * (x' - c) ≤ 3 * c * (x - c) := by
  have h23 := three_mul_pow2_le_two_mul_pow3 r hr
  have h3cold : 3 * ((c + 1) * 3 ^ r) ≤ 3 * (2 ^ r + c * 2 ^ (r + e)) :=
    Nat.mul_le_mul_left 3 hcold
  have hL : 3 * ((c + 1) * 3 ^ r) = (3 * c + 1) * 3 ^ r + 2 * 3 ^ r := by
    have h1 : 3 * (c + 1) = (3 * c + 1) + 2 := by omega
    rw [← Nat.mul_assoc, h1, Nat.add_mul]
  have hR : 3 * (2 ^ r + c * 2 ^ (r + e)) = 3 * 2 ^ r + 3 * c * 2 ^ (r + e) := by
    rw [Nat.mul_add, Nat.mul_assoc]
  have hslope : (3 * c + 1) * 3 ^ r ≤ 3 * c * 2 ^ (r + e) := by omega
  refine ⟨hslope, ?_⟩
  rcases Nat.lt_or_ge x' (c + 1) with hx'le | hx'gt
  · have hsub0 : x' - c = 0 := by omega
    rw [hsub0, Nat.mul_zero]
    exact Nat.zero_le _
  · have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
    have hx_ge : c ≤ x := by
      rcases Nat.lt_or_ge x c with hxlt | hok
      · have hx1_le : x + 1 ≤ c := by omega
        have h3mul : 3 ^ r * (x + 1) ≤ c * 3 ^ r := by
          rw [Nat.mul_comm c (3 ^ r)]
          exact Nat.mul_le_mul_left (3 ^ r) hx1_le
        have hcc : c * 3 ^ r ≤ (c + 1) * 3 ^ r := Nat.mul_le_mul_right _ (by omega)
        have hre_ge : 2 ^ (r + e) * (c + 1) ≤ 2 ^ (r + e) * x' :=
          Nat.mul_le_mul_left _ hx'gt
        have hre_split : 2 ^ (r + e) * (c + 1) = c * 2 ^ (r + e) + 2 ^ (r + e) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ (r + e)) c]
        have h3_split : 3 ^ r * (x + 1) = 3 ^ r * x + 3 ^ r := by
          rw [Nat.mul_add, Nat.mul_one]
        have hre_pos : 1 ≤ 2 ^ (r + e) := Nat.pow_pos (by decide)
        omega
      · exact hok
    -- 2^(r+e) * (x' - c) ≤ 3^r * (x - c)
    have hshift : 2 ^ (r + e) * (x' - c) ≤ 3 ^ r * (x - c) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, htr]
      have hcomm1 : 2 ^ (r + e) * c = c * 2 ^ (r + e) := Nat.mul_comm _ _
      have hcomm2 : 3 ^ r * c = c * 3 ^ r := Nat.mul_comm _ _
      have hc1 : (c + 1) * 3 ^ r = c * 3 ^ r + 3 ^ r := by rw [Nat.add_mul, Nat.one_mul]
      have hc_le_x : c * 3 ^ r ≤ 3 ^ r * x := by
        rw [Nat.mul_comm c (3 ^ r)]; exact Nat.mul_le_mul_left _ hx_ge
      rw [hcomm1, hcomm2]
      omega
    have hmul : (3 * c + 1) * 3 ^ r * (x' - c) ≤ 3 * c * 2 ^ (r + e) * (x' - c) :=
      Nat.mul_le_mul_right (x' - c) hslope
    have hcomb : 3 ^ r * ((3 * c + 1) * (x' - c)) ≤ 3 ^ r * (3 * c * (x - c)) := by
      have hl : 3 ^ r * ((3 * c + 1) * (x' - c)) = (3 * c + 1) * 3 ^ r * (x' - c) := by ac_rfl
      have hm : 3 * c * 2 ^ (r + e) * (x' - c) = 3 * c * (2 ^ (r + e) * (x' - c)) := by ac_rfl
      have hr2 : 3 ^ r * (3 * c * (x - c)) = 3 * c * (3 ^ r * (x - c)) := by ac_rfl
      rw [hl, hr2]
      exact Nat.le_trans hmul (by rw [hm]; exact Nat.mul_le_mul_left (3 * c) hshift)
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))

/-- **1b. 任意 `c`-冷块（`c ≥ 1, r ≥ 1`）自动为斜率收缩块 `3^r < 2^(r + e)`**！ -/
theorem cold_c_block_is_contractive {c : Nat} {b : Block} (hr : 1 ≤ b.r)
    (hcold : IsColdBlock c b) :
    3 ^ b.r < 2 ^ (b.r + b.e) := by
  have h23 := three_mul_pow2_le_two_mul_pow3 b.r hr
  have h3cold : 3 * ((c + 1) * 3 ^ b.r) ≤ 3 * (2 ^ b.r + c * 2 ^ (b.r + b.e)) :=
    Nat.mul_le_mul_left 3 hcold
  have hL : 3 * ((c + 1) * 3 ^ b.r) = 3 * c * 3 ^ b.r + 3 * 3 ^ b.r := by
    have h1 : 3 * (c + 1) = 3 * c + 3 := by omega
    rw [← Nat.mul_assoc, h1, Nat.add_mul]
  have hR : 3 * (2 ^ b.r + c * 2 ^ (b.r + b.e)) = 3 * 2 ^ b.r + 3 * c * 2 ^ (b.r + b.e) := by
    rw [Nat.mul_add, Nat.mul_assoc]
  have hpos : 1 ≤ 3 ^ b.r := Nat.pow_pos (by decide)
  have hlt : 3 * c * 3 ^ b.r < 3 * c * 2 ^ (b.r + b.e) := by omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- **1c. 任意 `c`-冷块（`c ≥ 1, r ≥ 1`）在 `c ≤ x` 时必非增 `x' ≤ x`**！ -/
theorem cold_c_block_nonincreasing {c r e x x' : Nat} (hr : 1 ≤ r)
    (hx : c ≤ x)
    (hcold : (c + 1) * 3 ^ r ≤ 2 ^ r + c * 2 ^ (r + e))
    (htr : 2 ^ (r + e) * x' = 3 ^ r * x + (3 ^ r - 2 ^ r)) :
    x' ≤ x := by
  have hsh := (cold_c_block_shift_contraction hr hcold htr).2
  rcases Nat.lt_or_ge x' (c + 1) with hle | hgt
  · omega
  · have hmul : 3 * c * (x' - c) < (3 * c + 1) * (x' - c) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hlt : 3 * c * (x' - c) < 3 * c * (x - c) := Nat.lt_of_lt_of_le hmul hsh
    have hsub : x' - c < x - c := Nat.lt_of_mul_lt_mul_left hlt
    omega

/-- **1d. 一般 `c`-热块移位上升界**：
    对一切 `c ≥ 1, e ≥ 1, c + 1 ≤ x`，精确成立 `2 * 2^r * (x' - c) < (c + 2) * 3^r * (x - c)`！ -/
theorem hot_c_block_shift_bound {c r e x x' : Nat} (he : 1 ≤ e) (hx : c + 1 ≤ x)
    (htr : 2 ^ (r + e) * x' = 3 ^ r * x + (3 ^ r - 2 ^ r)) :
    2 * 2 ^ r * (x' - c) < (c + 2) * 3 ^ r * (x - c) := by
  have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
  have h2pos : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
  have h2e : 2 ≤ 2 ^ e := by
    have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
    simpa using this
  have hpow : 2 * 2 ^ r ≤ 2 ^ (r + e) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ r)]
    exact Nat.mul_le_mul_right (2 ^ r) h2e
  have h1 : 2 * 2 ^ r * (x' - c) ≤ 2 ^ (r + e) * (x' - c) :=
    Nat.mul_le_mul_right (x' - c) hpow
  have h2 : 2 ^ (r + e) * (x' - c) < 3 ^ r * (x + 1) := by
    have hle : 2 ^ (r + e) * (x' - c) ≤ 2 ^ (r + e) * x' :=
      Nat.mul_le_mul_left _ (Nat.sub_le x' c)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hlin : x + 1 ≤ (c + 2) * (x - c) := by
    have h1x : 1 ≤ x - c := by omega
    have hmul : (c + 1) * 1 ≤ (c + 1) * (x - c) := Nat.mul_le_mul_left (c + 1) h1x
    have hsp : (c + 2) * (x - c) = (c + 1) * (x - c) + (x - c) := by
      have : c + 2 = (c + 1) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    omega
  have h3 : 3 ^ r * (x + 1) ≤ (c + 2) * 3 ^ r * (x - c) := by
    have hm := Nat.mul_le_mul_left (3 ^ r) hlin
    have ha : 3 ^ r * ((c + 2) * (x - c)) = (c + 2) * 3 ^ r * (x - c) := by ac_rfl
    omega
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)

/-- **1e. 纯 `Nat` Bernoulli 下界（零减法、零实数）**：对一切 `a ≥ 1`，`2 * a^a ≤ (a + 1)^a`。 -/
theorem pow_succ_ge_two_mul_pow {a : Nat} (ha : 1 ≤ a) :
    2 * a ^ a ≤ (a + 1) ^ a := by
  have haux : ∀ k : Nat, a ^ k * (a + k) ≤ (a + 1) ^ k * a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (a + 1) * (a ^ k * (a + k)) ≤ (a + 1) * ((a + 1) ^ k * a) :=
        Nat.mul_le_mul_left (a + 1) ih
      have hR : (a + 1) * ((a + 1) ^ k * a) = (a + 1) ^ (k + 1) * a := by
        rw [Nat.pow_succ]; ac_rfl
      have hquad : a * (a + (k + 1)) ≤ (a + 1) * (a + k) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.mul_add]
        have hc : a * k = k * a := Nat.mul_comm a k
        omega
      have hL : a ^ (k + 1) * (a + (k + 1)) ≤ (a + 1) * (a ^ k * (a + k)) := by
        have hm := Nat.mul_le_mul_left (a ^ k) hquad
        have hl : a ^ k * (a * (a + (k + 1))) = a ^ (k + 1) * (a + (k + 1)) := by
          rw [Nat.pow_succ]; ac_rfl
        have hr : a ^ k * ((a + 1) * (a + k)) = (a + 1) * (a ^ k * (a + k)) := by ac_rfl
        rw [hl, hr] at hm
        exact hm
      exact Nat.le_trans hL (by rw [← hR]; exact h1)
  have hka := haux a
  have hL : a ^ a * (a + a) = a * (2 * a ^ a) := by
    have : a + a = 2 * a := by omega
    rw [this]; ac_rfl
  have hR : (a + 1) ^ a * a = a * (a + 1) ^ a := Nat.mul_comm _ _
  rw [hL, hR] at hka
  exact Nat.le_of_mul_le_mul_left hka (by omega)

/-! ## 第二节：一般 `c`-冷块全局线性压制主定理（任意 `c ≥ 1`，无条件！） -/

/-- `c`-冷块计数 `m_cold(c)`。 -/
def coldCCount (c : Nat) : List Block → Nat
  | [] => 0
  | b :: bs => (if (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e) then 1 else 0) + coldCCount c bs

/-- `c`-热块的奇数游程总和 `S_hot(c)`。 -/
def hotCSumR (c : Nat) : List Block → Nat
  | [] => 0
  | b :: bs => (if (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e) then 0 else b.r) + hotCSumR c bs

theorem coldCCount_add_hotBlockCount (c : Nat) :
    ∀ bs : List Block, coldCCount c bs + hotBlockCount c bs = bs.length := by
  intro bs
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [coldCCount, hotBlockCount, List.length_cons]
    by_cases hc : (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e) <;>
      simp only [hc, ↓reduceIte] <;> omega

theorem hotBlockCount_le_hotCSumR (c : Nat) :
    ∀ bs : List Block, (∀ b ∈ bs, 1 ≤ b.r) → hotBlockCount c bs ≤ hotCSumR c bs := by
  intro bs
  induction bs with
  | nil => intro _; simp [hotBlockCount, hotCSumR]
  | cons b rest ih =>
    intro hall
    have hb := hall b (List.mem_cons_self _ _)
    have hrec := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [hotBlockCount, hotCSumR]
    by_cases hc : (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e) <;>
      simp only [hc, ↓reduceIte] <;> omega

/-- 辅助：沿合法块链累积一般 `c`-移位收缩/上升乘积界。 -/
private theorem validChain_shift_c_product_bound (c : Nat) (hc : 1 ≤ c) :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ c + 1 ≤ blockX b) →
      ∀ b0 rest, bs = b0 :: rest →
      ((3 * c + 1) ^ coldCCount c bs * 2 ^ (hotCSumR c bs + hotBlockCount c bs) *
          (2 ^ r_end * u_end - 1 - c) ≤
        (3 * c) ^ coldCCount c bs * 3 ^ hotCSumR c bs * (c + 2) ^ hotBlockCount c bs *
          (blockX b0 - c)) ∧
      (1 ≤ hotBlockCount c bs →
        (3 * c + 1) ^ coldCCount c bs * 2 ^ (hotCSumR c bs + hotBlockCount c bs) *
            (2 ^ r_end * u_end - 1 - c) <
          (3 * c) ^ coldCCount c bs * 3 ^ hotCSumR c bs * (c + 2) ^ hotBlockCount c bs *
            (blockX b0 - c)) := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hall b0 rest' heq
    cases heq
    have hb := hall b (List.mem_cons_self _ _)
    cases rest with
    | nil =>
      rcases hvc with ⟨_, htr⟩
      have hxtr : 2 ^ (b.r + b.e) * (2 ^ r_end * u_end - 1) =
          3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) :=
        block_x_transition_eq hb.2.2.1 hu_end htr
      simp only [coldCCount, hotCSumR, hotBlockCount, Nat.add_zero]
      by_cases hcold : (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e)
      · simp only [hcold, ↓reduceIte, Nat.zero_add, Nat.pow_one, Nat.pow_zero, Nat.mul_one]
        have hstep := (cold_c_block_shift_contraction hb.1 hcold hxtr).2
        exact ⟨hstep, fun h0 => by omega⟩
      · simp only [hcold, ↓reduceIte, Nat.pow_zero, Nat.one_mul, Nat.pow_one]
        have hstep := hot_c_block_shift_bound hb.2.1 hb.2.2.2 hxtr
        have hL : 2 ^ (b.r + 1) * (2 ^ r_end * u_end - 1 - c) =
            2 * 2 ^ b.r * (2 ^ r_end * u_end - 1 - c) := by
          rw [Nat.pow_succ]; ac_rfl
        have hR : 3 ^ b.r * (c + 2) * (blockX b - c) =
            (c + 2) * 3 ^ b.r * (blockX b - c) := by ac_rfl
        rw [hL, hR]
        exact ⟨Nat.le_of_lt hstep, fun _ => hstep⟩
    | cons b1 tail =>
      rcases hvc with ⟨_, htr, hrest⟩
      have hb1 := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hxtr : 2 ^ (b.r + b.e) * blockX b1 = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) :=
        block_x_transition_eq hb.2.2.1 hb1.2.2.1 htr
      have hall_tail : ∀ x ∈ b1 :: tail, 1 ≤ x.r ∧ 1 ≤ x.e ∧ 1 ≤ x.u ∧ c + 1 ≤ blockX x :=
        fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hrec := ih r_end u_end hrest hr_end hu_end hall_tail b1 tail rfl
      have hcold_cons : coldCCount c (b :: b1 :: tail) =
          (if (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e) then 1 else 0) +
            coldCCount c (b1 :: tail) := rfl
      have hhotR_cons : hotCSumR c (b :: b1 :: tail) =
          (if (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e) then 0 else b.r) +
            hotCSumR c (b1 :: tail) := rfl
      have hhotP_cons : hotBlockCount c (b :: b1 :: tail) =
          (if (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e) then 0 else 1) +
            hotBlockCount c (b1 :: tail) := rfl
      rw [hcold_cons, hhotR_cons, hhotP_cons]
      by_cases hcold : (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e)
      · simp only [hcold, ↓reduceIte, Nat.zero_add]
        have hstep := (cold_c_block_shift_contraction hb.1 hcold hxtr).2
        have hpow_l : (3 * c + 1) ^ (1 + coldCCount c (b1 :: tail)) =
            (3 * c + 1) * (3 * c + 1) ^ coldCCount c (b1 :: tail) := by
          rw [Nat.add_comm 1 _, Nat.pow_succ]; ac_rfl
        have hpow_r : (3 * c) ^ (1 + coldCCount c (b1 :: tail)) =
            (3 * c) * (3 * c) ^ coldCCount c (b1 :: tail) := by
          rw [Nat.add_comm 1 _, Nat.pow_succ]; ac_rfl
        rw [hpow_l, hpow_r]
        have hle_chain :
            (3 * c + 1) * (3 * c + 1) ^ coldCCount c (b1 :: tail) *
              2 ^ (hotCSumR c (b1 :: tail) + hotBlockCount c (b1 :: tail)) *
              (2 ^ r_end * u_end - 1 - c) ≤
            (3 * c) * (3 * c) ^ coldCCount c (b1 :: tail) *
              3 ^ hotCSumR c (b1 :: tail) * (c + 2) ^ hotBlockCount c (b1 :: tail) *
              (blockX b - c) := by
          have h1 := Nat.mul_le_mul_left (3 * c + 1) hrec.1
          have h2 := Nat.mul_le_mul_left
            ((3 * c) ^ coldCCount c (b1 :: tail) * 3 ^ hotCSumR c (b1 :: tail) *
              (c + 2) ^ hotBlockCount c (b1 :: tail)) hstep
          have ha1 : (3 * c + 1) * ((3 * c + 1) ^ coldCCount c (b1 :: tail) *
              2 ^ (hotCSumR c (b1 :: tail) + hotBlockCount c (b1 :: tail)) *
              (2 ^ r_end * u_end - 1 - c)) =
            (3 * c + 1) * (3 * c + 1) ^ coldCCount c (b1 :: tail) *
              2 ^ (hotCSumR c (b1 :: tail) + hotBlockCount c (b1 :: tail)) *
              (2 ^ r_end * u_end - 1 - c) := by ac_rfl
          have ha2 : (3 * c + 1) * ((3 * c) ^ coldCCount c (b1 :: tail) *
              3 ^ hotCSumR c (b1 :: tail) * (c + 2) ^ hotBlockCount c (b1 :: tail) *
              (blockX b1 - c)) =
            ((3 * c) ^ coldCCount c (b1 :: tail) * 3 ^ hotCSumR c (b1 :: tail) *
              (c + 2) ^ hotBlockCount c (b1 :: tail)) * ((3 * c + 1) * (blockX b1 - c)) := by
            ac_rfl
          have ha3 : ((3 * c) ^ coldCCount c (b1 :: tail) * 3 ^ hotCSumR c (b1 :: tail) *
              (c + 2) ^ hotBlockCount c (b1 :: tail)) * (3 * c * (blockX b - c)) =
            (3 * c) * (3 * c) ^ coldCCount c (b1 :: tail) *
              3 ^ hotCSumR c (b1 :: tail) * (c + 2) ^ hotBlockCount c (b1 :: tail) *
              (blockX b - c) := by ac_rfl
          rw [ha1, ha2] at h1
          rw [ha3] at h2
          exact Nat.le_trans h1 h2
        refine ⟨hle_chain, ?_⟩
        intro hhot_pos
        have h1 := Nat.mul_lt_mul_of_pos_left (hrec.2 hhot_pos) (by omega : 0 < 3 * c + 1)
        have h2 := Nat.mul_le_mul_left
          ((3 * c) ^ coldCCount c (b1 :: tail) * 3 ^ hotCSumR c (b1 :: tail) *
            (c + 2) ^ hotBlockCount c (b1 :: tail)) hstep
        have ha1 : (3 * c + 1) * ((3 * c + 1) ^ coldCCount c (b1 :: tail) *
            2 ^ (hotCSumR c (b1 :: tail) + hotBlockCount c (b1 :: tail)) *
            (2 ^ r_end * u_end - 1 - c)) =
          (3 * c + 1) * (3 * c + 1) ^ coldCCount c (b1 :: tail) *
            2 ^ (hotCSumR c (b1 :: tail) + hotBlockCount c (b1 :: tail)) *
            (2 ^ r_end * u_end - 1 - c) := by ac_rfl
        have ha2 : (3 * c + 1) * ((3 * c) ^ coldCCount c (b1 :: tail) *
            3 ^ hotCSumR c (b1 :: tail) * (c + 2) ^ hotBlockCount c (b1 :: tail) *
            (blockX b1 - c)) =
          ((3 * c) ^ coldCCount c (b1 :: tail) * 3 ^ hotCSumR c (b1 :: tail) *
            (c + 2) ^ hotBlockCount c (b1 :: tail)) * ((3 * c + 1) * (blockX b1 - c)) := by
          ac_rfl
        have ha3 : ((3 * c) ^ coldCCount c (b1 :: tail) * 3 ^ hotCSumR c (b1 :: tail) *
            (c + 2) ^ hotBlockCount c (b1 :: tail)) * (3 * c * (blockX b - c)) =
          (3 * c) * (3 * c) ^ coldCCount c (b1 :: tail) *
            3 ^ hotCSumR c (b1 :: tail) * (c + 2) ^ hotBlockCount c (b1 :: tail) *
            (blockX b - c) := by ac_rfl
        rw [ha1, ha2] at h1
        rw [ha3] at h2
        exact Nat.lt_of_lt_of_le h1 h2
      · simp only [hcold, ↓reduceIte, Nat.zero_add]
        have hstep := hot_c_block_shift_bound hb.2.1 hb.2.2.2 hxtr
        have hpow2 : 2 ^ ((b.r + hotCSumR c (b1 :: tail)) + (1 + hotBlockCount c (b1 :: tail))) =
            (2 * 2 ^ b.r) * 2 ^ (hotCSumR c (b1 :: tail) + hotBlockCount c (b1 :: tail)) := by
          have hexp : (b.r + hotCSumR c (b1 :: tail)) + (1 + hotBlockCount c (b1 :: tail)) =
              (b.r + 1) + (hotCSumR c (b1 :: tail) + hotBlockCount c (b1 :: tail)) := by omega
          rw [hexp, Nat.pow_add, Nat.pow_succ]; ac_rfl
        have hpow3 : 3 ^ (b.r + hotCSumR c (b1 :: tail)) =
            3 ^ b.r * 3 ^ hotCSumR c (b1 :: tail) := Nat.pow_add 3 _ _
        have hpowc : (c + 2) ^ (1 + hotBlockCount c (b1 :: tail)) =
            (c + 2) * (c + 2) ^ hotBlockCount c (b1 :: tail) := by
          rw [Nat.add_comm 1 _, Nat.pow_succ]; ac_rfl
        rw [hpow2, hpow3, hpowc]
        have hpos_coeff : 0 < (3 * c) ^ coldCCount c (b1 :: tail) *
            3 ^ hotCSumR c (b1 :: tail) * (c + 2) ^ hotBlockCount c (b1 :: tail) :=
          Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide)))
            (Nat.pow_pos (by omega))
        have h1 := Nat.mul_le_mul_left (2 * 2 ^ b.r) hrec.1
        have h2 := Nat.mul_lt_mul_of_pos_left hstep hpos_coeff
        have ha1 : (2 * 2 ^ b.r) * ((3 * c + 1) ^ coldCCount c (b1 :: tail) *
            2 ^ (hotCSumR c (b1 :: tail) + hotBlockCount c (b1 :: tail)) *
            (2 ^ r_end * u_end - 1 - c)) =
          (3 * c + 1) ^ coldCCount c (b1 :: tail) *
            ((2 * 2 ^ b.r) * 2 ^ (hotCSumR c (b1 :: tail) + hotBlockCount c (b1 :: tail))) *
            (2 ^ r_end * u_end - 1 - c) := by ac_rfl
        have ha2 : (2 * 2 ^ b.r) * ((3 * c) ^ coldCCount c (b1 :: tail) *
            3 ^ hotCSumR c (b1 :: tail) * (c + 2) ^ hotBlockCount c (b1 :: tail) *
            (blockX b1 - c)) =
          ((3 * c) ^ coldCCount c (b1 :: tail) * 3 ^ hotCSumR c (b1 :: tail) *
            (c + 2) ^ hotBlockCount c (b1 :: tail)) * (2 * 2 ^ b.r * (blockX b1 - c)) := by
          ac_rfl
        have ha3 : ((3 * c) ^ coldCCount c (b1 :: tail) * 3 ^ hotCSumR c (b1 :: tail) *
            (c + 2) ^ hotBlockCount c (b1 :: tail)) * ((c + 2) * 3 ^ b.r * (blockX b - c)) =
          (3 * c) ^ coldCCount c (b1 :: tail) * (3 ^ b.r * 3 ^ hotCSumR c (b1 :: tail)) *
            ((c + 2) * (c + 2) ^ hotBlockCount c (b1 :: tail)) * (blockX b - c) := by ac_rfl
        rw [ha1, ha2] at h1
        rw [ha3] at h2
        have hlt := Nat.lt_of_le_of_lt h1 h2
        exact ⟨Nat.le_of_lt hlt, fun _ => hlt⟩

/-- **2a. 一般 `c`-冷块全局线性压制主定理（任意 `c ≥ 1`、任意 `m`、无条件！）**：
    对一切满足 `c + 1 ≤ blockX b0` 且旋转至极小块起点的闭合循环：
      `coldCCount c (b0 :: bs) < 3 * c * len2 (c + 2) * hotCSumR c (b0 :: bs)`！
    对所有 `1 ≤ c ≤ 10`，由 `nontrivial_cycle_min_ge_eleven`（`11 ≤ blockX b0`），
    `c + 1 ≤ blockX b0` 无条件自动满足！ -/
theorem cycle_cold_c_linear_bound {c : Nat} (hc : 1 ≤ c) (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hge : c + 1 ≤ blockX b0) :
    coldCCount c (b0 :: bs) < 3 * c * len2 (c + 2) * hotCSumR c (b0 :: bs) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ c + 1 ≤ blockX b := by
    intro b hb
    have hp := hpos b hb
    have hm := hmin b hb
    exact ⟨hp.1, hp.2.1, hp.2.2, by omega⟩
  -- 必有至少 1 个 c-热块（否则由 cycle_x0_le_of_all_c_cold 得 blockX b0 ≤ c，矛盾！）
  have hhot_pos : 1 ≤ hotBlockCount c (b0 :: bs) := by
    by_cases h0 : hotBlockCount c (b0 :: bs) = 0
    · exfalso
      have hall_cold : ∀ b ∈ b0 :: bs, IsColdBlock c b := by
        have haux : ∀ l : List Block, hotBlockCount c l = 0 → ∀ b ∈ l, IsColdBlock c b := by
          intro l
          induction l with
          | nil => intro _ _ h; cases h
          | cons x xs ihx =>
            intro hz b hb
            simp only [hotBlockCount] at hz
            by_cases hxc : (c + 1) * 3 ^ x.r ≤ 2 ^ x.r + c * 2 ^ (x.r + x.e)
            · simp only [hxc, ↓reduceIte, Nat.zero_add] at hz
              cases hb with
              | head => exact hxc
              | tail _ hmem => exact ihx hz b hmem
            · simp only [hxc, ↓reduceIte] at hz; omega
        exact haux (b0 :: bs) h0
      have hle_c := cycle_x0_le_of_all_c_cold c b0 bs hpos hcyc hall_cold
      omega
    · omega
  have hprod := (validChain_shift_c_product_bound c hc (b0 :: bs) b0.r b0.u hcyc hb0.1 hb0.2.2 hall
    b0 bs rfl).2 hhot_pos
  have hx_eq : 2 ^ b0.r * b0.u - 1 - c = blockX b0 - c := rfl
  rw [hx_eq] at hprod
  have hlt : (3 * c + 1) ^ coldCCount c (b0 :: bs) *
        2 ^ (hotCSumR c (b0 :: bs) + hotBlockCount c (b0 :: bs)) <
      (3 * c) ^ coldCCount c (b0 :: bs) * 3 ^ hotCSumR c (b0 :: bs) *
        (c + 2) ^ hotBlockCount c (b0 :: bs) :=
    Nat.lt_of_mul_lt_mul_right hprod
  let m_c := coldCCount c (b0 :: bs)
  let S_h := hotCSumR c (b0 :: bs)
  let p_h := hotBlockCount c (b0 :: bs)
  have hp_le_S : p_h ≤ S_h :=
    hotBlockCount_le_hotCSumR c (b0 :: bs) (fun b hb => (hpos b hb).1)
  -- 关键上界：3^S_h * (c + 2)^p_h ≤ 2^(S_h + p_h) * 2^(len2 (c + 2) * S_h)
  have hrhs_le : 3 ^ S_h * (c + 2) ^ p_h ≤ 2 ^ (S_h + p_h) * 2 ^ (len2 (c + 2) * S_h) := by
    have h2_le_c2 : 2 ^ (S_h - p_h) ≤ (c + 2) ^ (S_h - p_h) :=
      Nat.pow_le_pow_left (by omega : 2 ≤ c + 2) (S_h - p_h)
    have hstep1 : 2 ^ (S_h - p_h) * (c + 2) ^ p_h ≤ (c + 2) ^ S_h := by
      have hm := Nat.mul_le_mul_right ((c + 2) ^ p_h) h2_le_c2
      have hcomb : (c + 2) ^ (S_h - p_h) * (c + 2) ^ p_h = (c + 2) ^ S_h := by
        rw [← Nat.pow_add, show S_h - p_h + p_h = S_h by omega]
      rwa [hcomb] at hm
    have hstep2 : 2 ^ (S_h - p_h) * (3 ^ S_h * (c + 2) ^ p_h) ≤ (3 * (c + 2)) ^ S_h := by
      have hm := Nat.mul_le_mul_left (3 ^ S_h) hstep1
      have hl : 3 ^ S_h * (2 ^ (S_h - p_h) * (c + 2) ^ p_h) =
          2 ^ (S_h - p_h) * (3 ^ S_h * (c + 2) ^ p_h) := by ac_rfl
      rw [hl, ← Nat.mul_pow] at hm
      exact hm
    have hc2_lt : c + 2 < 2 ^ len2 (c + 2) := (pow2_len2_bounds (by omega : 1 ≤ c + 2)).2.2
    have hbase : 3 * (c + 2) ≤ 4 * 2 ^ len2 (c + 2) := by
      have h1 : 3 * (c + 2) ≤ 4 * (c + 2) := Nat.mul_le_mul_right (c + 2) (by decide)
      have h2 : 4 * (c + 2) ≤ 4 * 2 ^ len2 (c + 2) := Nat.mul_le_mul_left 4 (Nat.le_of_lt hc2_lt)
      exact Nat.le_trans h1 h2
    have hstep3 : (3 * (c + 2)) ^ S_h ≤ 2 ^ (S_h - p_h) * (2 ^ (S_h + p_h) * 2 ^ (len2 (c + 2) * S_h)) := by
      have hm := Nat.pow_le_pow_left hbase S_h
      rw [Nat.mul_pow 4 (2 ^ len2 (c + 2)) S_h] at hm
      have h4pow : 4 ^ S_h = 2 ^ (S_h - p_h) * 2 ^ (S_h + p_h) := by
        have h42 : (4 : Nat) = 2 ^ 2 := rfl
        rw [h42, ← Nat.pow_mul, show 2 * S_h = (S_h - p_h) + (S_h + p_h) by omega, Nat.pow_add]
      have hlenpow : (2 ^ len2 (c + 2)) ^ S_h = 2 ^ (len2 (c + 2) * S_h) := by
        rw [← Nat.pow_mul]
      rw [h4pow, hlenpow, Nat.mul_assoc] at hm
      exact hm
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hstep2 hstep3) (Nat.pow_pos (by decide))
  -- 反证：若 3 * c * len2 (c + 2) * S_h ≤ m_c，由 Bernoulli 推出矛盾！
  rcases Nat.lt_or_ge m_c (3 * c * len2 (c + 2) * S_h) with hok | hge_mc
  · exact hok
  · exfalso
    let a := 3 * c
    let K := len2 (c + 2) * S_h
    have ha1 : 1 ≤ a := by omega
    have haK_le : a * K ≤ m_c := by
      have : a * K = 3 * c * len2 (c + 2) * S_h := by dsimp only [a, K]; ac_rfl
      omega
    have hbern : 2 * a ^ a ≤ (a + 1) ^ a := pow_succ_ge_two_mul_pow ha1
    have hbernK : 2 ^ K * a ^ (a * K) ≤ (a + 1) ^ (a * K) := by
      have hm := Nat.pow_le_pow_left hbern K
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hm
      exact hm
    have hrem : a ^ (m_c - a * K) ≤ (a + 1) ^ (m_c - a * K) :=
      Nat.pow_le_pow_left (by omega : a ≤ a + 1) (m_c - a * K)
    have hmc_pow : 2 ^ K * a ^ m_c ≤ (a + 1) ^ m_c := by
      have h1 := Nat.mul_le_mul hbernK hrem
      have hL : 2 ^ K * a ^ (a * K) * a ^ (m_c - a * K) = 2 ^ K * a ^ m_c := by
        rw [Nat.mul_assoc, ← Nat.pow_add, show a * K + (m_c - a * K) = m_c by omega]
      have hR : (a + 1) ^ (a * K) * (a + 1) ^ (m_c - a * K) = (a + 1) ^ m_c := by
        rw [← Nat.pow_add, show a * K + (m_c - a * K) = m_c by omega]
      rw [hL, hR] at h1
      exact h1
    have hcontr1 : a ^ m_c * (3 ^ S_h * (c + 2) ^ p_h) ≤
        a ^ m_c * (2 ^ (S_h + p_h) * 2 ^ K) :=
      Nat.mul_le_mul_left (a ^ m_c) hrhs_le
    have hcontr2 : a ^ m_c * (2 ^ (S_h + p_h) * 2 ^ K) ≤
        (a + 1) ^ m_c * 2 ^ (S_h + p_h) := by
      have hm := Nat.mul_le_mul_right (2 ^ (S_h + p_h)) hmc_pow
      have hL : 2 ^ K * a ^ m_c * 2 ^ (S_h + p_h) = a ^ m_c * (2 ^ (S_h + p_h) * 2 ^ K) := by
        ac_rfl
      rw [hL] at hm
      exact hm
    have hcontr := Nat.le_trans hcontr1 hcontr2
    have hlt' : (a + 1) ^ m_c * 2 ^ (S_h + p_h) < a ^ m_c * (3 ^ S_h * (c + 2) ^ p_h) := by
      have hR : a ^ m_c * (3 ^ S_h * (c + 2) ^ p_h) = a ^ m_c * 3 ^ S_h * (c + 2) ^ p_h := by ac_rfl
      rw [hR]
      exact hlt
    omega

/-! ## 第三节：全局每块 `r` 天花板与步数线界 -/

/-- **3a. 普遍块增长界（对任意块 `e ≥ 1, x' ≥ 1` 成立）**：
    `2^r * (x' + 1) ≤ 3^r * (x + 1)`。 -/
theorem block_add_one_growth_bound {r e x x' : Nat} (he : 1 ≤ e) (hx' : 1 ≤ x')
    (htr : 2 ^ (r + e) * x' = 3 ^ r * x + (3 ^ r - 2 ^ r)) :
    2 ^ r * (x' + 1) ≤ 3 ^ r * (x + 1) := by
  have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
  have h2e : 2 ≤ 2 ^ e := by
    have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
    simpa using this
  have hpow : 2 * 2 ^ r ≤ 2 ^ (r + e) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ r)]
    exact Nat.mul_le_mul_right (2 ^ r) h2e
  have h1 : 2 ^ r * (x' + 1) ≤ 2 ^ r * (2 * x') := Nat.mul_le_mul_left _ (by omega)
  have h2 : 2 ^ r * (2 * x') ≤ 2 ^ (r + e) * x' := by
    have ha : 2 ^ r * (2 * x') = 2 * 2 ^ r * x' := by ac_rfl
    rw [ha]; exact Nat.mul_le_mul_right x' hpow
  have h3 : 2 ^ (r + e) * x' ≤ 3 ^ r * (x + 1) := by
    rw [htr, Nat.mul_add, Nat.mul_one]; omega
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

/-- 辅助：沿合法块链，每个块的 `blockX b + 1` 被首块 `(3/2)^(hotCSumR c bs) * (blockX b0 + 1)` 压制。 -/
private theorem validChain_blockX_add_one_bound (c : Nat) (hc : 1 ≤ c) :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ c ≤ blockX b) →
      ∀ b0 rest, bs = b0 :: rest →
      ∀ b ∈ bs, 2 ^ hotCSumR c bs * (blockX b + 1) ≤ 3 ^ hotCSumR c bs * (blockX b0 + 1) := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons b_hd rest ih =>
    intro r_end u_end hvc hr_end hu_end hall b0 rest' heq b hb
    cases heq
    have hhd := hall b_hd (List.mem_cons_self _ _)
    cases hb with
    | head =>
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
    | tail _ hmem =>
      cases rest with
      | nil => cases hmem
      | cons b1 tail =>
        rcases hvc with ⟨_, htr, hrest⟩
        have hb1 := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
        have hxtr : 2 ^ (b_hd.r + b_hd.e) * blockX b1 =
            3 ^ b_hd.r * blockX b_hd + (3 ^ b_hd.r - 2 ^ b_hd.r) :=
          block_x_transition_eq hhd.2.2.1 hb1.2.2.1 htr
        have hall_tail : ∀ x ∈ b1 :: tail, 1 ≤ x.r ∧ 1 ≤ x.e ∧ 1 ≤ x.u ∧ c ≤ blockX x :=
          fun x hx => hall x (List.mem_cons_of_mem _ hx)
        have hrec := ih r_end u_end hrest hr_end hu_end hall_tail b1 tail rfl b hmem
        have hhotR_cons : hotCSumR c (b_hd :: b1 :: tail) =
            (if (c + 1) * 3 ^ b_hd.r ≤ 2 ^ b_hd.r + c * 2 ^ (b_hd.r + b_hd.e) then 0 else b_hd.r) +
              hotCSumR c (b1 :: tail) := rfl
        rw [hhotR_cons]
        by_cases hcold : (c + 1) * 3 ^ b_hd.r ≤ 2 ^ b_hd.r + c * 2 ^ (b_hd.r + b_hd.e)
        · simp only [hcold, ↓reduceIte, Nat.zero_add]
          have hni := cold_c_block_nonincreasing hhd.1 hhd.2.2.2 hcold hxtr
          have hm : 3 ^ hotCSumR c (b1 :: tail) * (blockX b1 + 1) ≤
              3 ^ hotCSumR c (b1 :: tail) * (blockX b_hd + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          exact Nat.le_trans hrec hm
        · simp only [hcold, ↓reduceIte]
          rw [Nat.pow_add, Nat.pow_add]
          have hx1_pos : 1 ≤ blockX b1 := by omega
          have hgr := block_add_one_growth_bound hhd.2.1 hx1_pos hxtr
          have h1 := Nat.mul_le_mul_left (2 ^ b_hd.r) hrec
          have h2 := Nat.mul_le_mul_left (3 ^ hotCSumR c (b1 :: tail)) hgr
          have ha1 : 2 ^ b_hd.r * (2 ^ hotCSumR c (b1 :: tail) * (blockX b + 1)) =
              2 ^ b_hd.r * 2 ^ hotCSumR c (b1 :: tail) * (blockX b + 1) := by ac_rfl
          have ha2 : 2 ^ b_hd.r * (3 ^ hotCSumR c (b1 :: tail) * (blockX b1 + 1)) =
              3 ^ hotCSumR c (b1 :: tail) * (2 ^ b_hd.r * (blockX b1 + 1)) := by ac_rfl
          have ha3 : 3 ^ hotCSumR c (b1 :: tail) * (3 ^ b_hd.r * (blockX b_hd + 1)) =
              3 ^ b_hd.r * 3 ^ hotCSumR c (b1 :: tail) * (blockX b_hd + 1) := by ac_rfl
          rw [ha1, ha2] at h1
          rw [ha3] at h2
          exact Nat.le_trans h1 h2

/-- **3b. 全局每块 `r` 天花板主定理（对循环中所有热块与冷块无例外成立！）**：
    对一切满足 `c ≤ blockX b0`（`c ≥ 1`）的闭合循环（旋转至极小块 `b0`），循环中**每一个**块 `b ∈ b0 :: bs`
    的奇数游程长度均满足：
      `b.r ≤ hotCSumR c (b0 :: bs) + len2 (blockX b0)`！ -/
theorem cycle_every_block_r_le_hot_add_len2 {c : Nat} (hc : 1 ≤ c) (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hge : c ≤ blockX b0) :
    ∀ b ∈ b0 :: bs, b.r ≤ hotCSumR c (b0 :: bs) + len2 (blockX b0) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ c ≤ blockX b := by
    intro b hb
    have hp := hpos b hb
    have hm := hmin b hb
    exact ⟨hp.1, hp.2.1, hp.2.2, by omega⟩
  intro b hb
  have hbd := validChain_blockX_add_one_bound c hc (b0 :: bs) b0.r b0.u hcyc hb0.1 hb0.2.2 hall
    b0 bs rfl b hb
  let S_h := hotCSumR c (b0 :: bs)
  -- 3^S_h ≤ 4^S_h = 2^S_h * 2^S_h
  have h3le4 : 3 ^ S_h ≤ 2 ^ S_h * 2 ^ S_h := by
    have h1 : 3 ^ S_h ≤ 4 ^ S_h := Nat.pow_le_pow_left (by decide : 3 ≤ 4) S_h
    have h4 : 4 ^ S_h = 2 ^ S_h * 2 ^ S_h := by
      have : (4 : Nat) = 2 * 2 := rfl
      rw [this, Nat.mul_pow]
    rwa [h4] at h1
  have hx_add1 : blockX b + 1 ≤ 2 ^ S_h * (blockX b0 + 1) := by
    have hm : 3 ^ S_h * (blockX b0 + 1) ≤ (2 ^ S_h * 2 ^ S_h) * (blockX b0 + 1) :=
      Nat.mul_le_mul_right _ h3le4
    have hcomb := Nat.le_trans hbd hm
    rw [Nat.mul_assoc] at hcomb
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))
  have hb_pos := hpos b hb
  have h2r_le : 2 ^ b.r ≤ blockX b + 1 := by
    dsimp only [blockX]
    have hpos_m : 1 ≤ 2 ^ b.r * b.u := Nat.mul_pos (Nat.pow_pos (by decide)) hb_pos.2.2
    have hle_u : 2 ^ b.r ≤ 2 ^ b.r * b.u := Nat.le_mul_of_pos_right _ hb_pos.2.2
    omega
  have hx0_lt : blockX b0 < 2 ^ len2 (blockX b0) :=
    (pow2_len2_bounds (by omega : 1 ≤ blockX b0)).2.2
  have hpow_le : 2 ^ b.r ≤ 2 ^ (S_h + len2 (blockX b0)) := by
    rw [Nat.pow_add]
    have h1 := Nat.le_trans h2r_le hx_add1
    have h2 : 2 ^ S_h * (blockX b0 + 1) ≤ 2 ^ S_h * 2 ^ len2 (blockX b0) :=
      Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_trans h1 h2
  rcases Nat.lt_or_ge b.r (S_h + len2 (blockX b0) + 1) with hok | hgt
  · omega
  · exfalso
    have hpow_gt : 2 ^ (S_h + len2 (blockX b0) + 1) ≤ 2 ^ b.r :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hgt
    have hdouble : 2 ^ (S_h + len2 (blockX b0) + 1) = 2 * 2 ^ (S_h + len2 (blockX b0)) := by
      rw [Nat.pow_succ]; ac_rfl
    have hpos2 : 1 ≤ 2 ^ (S_h + len2 (blockX b0)) := Nat.pow_pos (by decide)
    omega

/-- 辅助：沿任意合法块链，`2^(sumRE bs) * x_end < 2^(bs.length) * 3^(sumR bs) * x_start`。 -/
private theorem validChain_sumRE_product_lt :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ∀ b0 rest, bs = b0 :: rest →
      2 ^ sumRE bs * (2 ^ r_end * u_end - 1) <
        2 ^ bs.length * 3 ^ sumR bs * blockX b0 := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hpos b0 rest' heq
    cases heq
    have hb := hpos b (List.mem_cons_self _ _)
    have h2le3 : 2 ^ b.r ≤ 3 ^ b.r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) b.r
    have h2pos : 1 ≤ 2 ^ b.r := Nat.pow_pos (by decide)
    have hbx_pos : 1 ≤ blockX b := by
      dsimp only [blockX]
      have h1 : 2 ≤ 2 ^ b.r := by
        have : 2 ^ 1 ≤ 2 ^ b.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb.1
        simpa using this
      have h2 : 2 ^ b.r ≤ 2 ^ b.r * b.u := Nat.le_mul_of_pos_right _ hb.2.2
      omega
    cases rest with
    | nil =>
      rcases hvc with ⟨_, htr⟩
      have hxtr : 2 ^ (b.r + b.e) * (2 ^ r_end * u_end - 1) =
          3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) :=
        block_x_transition_eq hb.2.2 hu_end htr
      simp only [sumRE, sumR, List.length_singleton, Nat.add_zero, Nat.pow_one]
      have h1 : 2 ^ (b.r + b.e) * (2 ^ r_end * u_end - 1) < 3 ^ b.r * (blockX b + 1) := by
        rw [hxtr, Nat.mul_add, Nat.mul_one]; omega
      have h2 : 3 ^ b.r * (blockX b + 1) ≤ 2 * 3 ^ b.r * blockX b := by
        have hm := Nat.mul_le_mul_left (3 ^ b.r) (by omega : blockX b + 1 ≤ 2 * blockX b)
        have ha : 3 ^ b.r * (2 * blockX b) = 2 * 3 ^ b.r * blockX b := by ac_rfl
        omega
      exact Nat.lt_of_lt_of_le h1 h2
    | cons b1 tail =>
      rcases hvc with ⟨_, htr, hrest⟩
      have hb1 := hpos b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hxtr : 2 ^ (b.r + b.e) * blockX b1 = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) :=
        block_x_transition_eq hb.2.2 hb1.2.2 htr
      have hstep : 2 ^ (b.r + b.e) * blockX b1 < 2 * 3 ^ b.r * blockX b := by
        have h1 : 2 ^ (b.r + b.e) * blockX b1 < 3 ^ b.r * (blockX b + 1) := by
          rw [hxtr, Nat.mul_add, Nat.mul_one]; omega
        have h2 : 3 ^ b.r * (blockX b + 1) ≤ 2 * 3 ^ b.r * blockX b := by
          have hm := Nat.mul_le_mul_left (3 ^ b.r) (by omega : blockX b + 1 ≤ 2 * blockX b)
          have ha : 3 ^ b.r * (2 * blockX b) = 2 * 3 ^ b.r * blockX b := by ac_rfl
          omega
        exact Nat.lt_of_lt_of_le h1 h2
      have hrec := ih r_end u_end hrest hr_end hu_end
        (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) b1 tail rfl
      have hRE : sumRE (b :: b1 :: tail) = (b.r + b.e) + sumRE (b1 :: tail) := rfl
      have hR : sumR (b :: b1 :: tail) = b.r + sumR (b1 :: tail) := rfl
      have hlen : (b :: b1 :: tail).length = (b1 :: tail).length + 1 := rfl
      rw [hRE, hR, hlen, Nat.pow_add 2 (b.r + b.e), Nat.pow_add 3 b.r, Nat.pow_succ 2]
      have h1 := Nat.mul_lt_mul_of_pos_left hrec (Nat.pow_pos (a := 2) (n := b.r + b.e) (by decide))
      have h2 := Nat.mul_lt_mul_of_pos_left hstep
        (Nat.mul_pos (Nat.pow_pos (a := 2) (n := (b1 :: tail).length) (by decide))
          (Nat.pow_pos (a := 3) (n := sumR (b1 :: tail)) (by decide)))
      have ha1 : 2 ^ (b.r + b.e) * (2 ^ sumRE (b1 :: tail) * (2 ^ r_end * u_end - 1)) =
          2 ^ (b.r + b.e) * 2 ^ sumRE (b1 :: tail) * (2 ^ r_end * u_end - 1) := by ac_rfl
      have ha2 : 2 ^ (b.r + b.e) * (2 ^ (b1 :: tail).length * 3 ^ sumR (b1 :: tail) * blockX b1) =
          (2 ^ (b1 :: tail).length * 3 ^ sumR (b1 :: tail)) * (2 ^ (b.r + b.e) * blockX b1) := by
        ac_rfl
      have ha3 : (2 ^ (b1 :: tail).length * 3 ^ sumR (b1 :: tail)) * (2 * 3 ^ b.r * blockX b) =
          2 ^ (b1 :: tail).length * 2 * (3 ^ b.r * 3 ^ sumR (b1 :: tail)) * blockX b := by ac_rfl
      rw [ha1, ha2] at h1
      rw [ha3] at h2
      exact Nat.lt_trans h1 h2

/-- **3c. 任意闭合循环总步数无条件线性界**：
    对一切闭合循环 `b0 :: bs`，无条件成立 `sumRE (b0 :: bs) < 2 * sumR (b0 :: bs) + (b0 :: bs).length`！ -/
theorem cycle_sumRE_lt_two_sumR_add_len (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    sumRE (b0 :: bs) < 2 * sumR (b0 :: bs) + (b0 :: bs).length := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hprod := validChain_sumRE_product_lt (b0 :: bs) b0.r b0.u hcyc hb0.1 hb0.2.2 hpos b0 bs rfl
  have hx_eq : 2 ^ b0.r * b0.u - 1 = blockX b0 := rfl
  rw [hx_eq] at hprod
  have hlt : 2 ^ sumRE (b0 :: bs) < 2 ^ (b0 :: bs).length * 3 ^ sumR (b0 :: bs) :=
    Nat.lt_of_mul_lt_mul_right hprod
  have h3le4 : 3 ^ sumR (b0 :: bs) ≤ 2 ^ (2 * sumR (b0 :: bs)) := by
    have h1 : 3 ^ sumR (b0 :: bs) ≤ 4 ^ sumR (b0 :: bs) :=
      Nat.pow_le_pow_left (by decide : 3 ≤ 4) _
    have h4 : 4 ^ sumR (b0 :: bs) = 2 ^ (2 * sumR (b0 :: bs)) := by
      have : (4 : Nat) = 2 ^ 2 := rfl
      rw [this, ← Nat.pow_mul]
    rwa [h4] at h1
  have hpow_lt : 2 ^ sumRE (b0 :: bs) < 2 ^ (2 * sumR (b0 :: bs) + (b0 :: bs).length) := by
    have hsplit : 2 ^ (2 * sumR (b0 :: bs) + (b0 :: bs).length) =
        2 ^ (b0 :: bs).length * 2 ^ (2 * sumR (b0 :: bs)) := by
      rw [Nat.add_comm, Nat.pow_add]
    rw [hsplit]
    have hle := Nat.mul_le_mul_left (2 ^ (b0 :: bs).length) h3le4
    exact Nat.lt_of_lt_of_le hlt hle
  rcases Nat.lt_or_ge (sumRE (b0 :: bs)) (2 * sumR (b0 :: bs) + (b0 :: bs).length) with hok | hge
  · exact hok
  · exfalso
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    omega

/-! ## 第四节：超对数热游程有限性总定理与无尾块限制的单热块有限性 -/

/-- **4a. 构造性纯 `Nat` 指数胜过任意次数多项式引理（零 Mathlib）**：
    对一切次数 `D` 与常数 `C`，显式存在阈值 `L₀`，使一切 `L ≥ L₀` 满足 `C * L^D < 2^(L - 1)`。 -/
theorem exists_pow2_gt_mul_pow (D C : Nat) :
    ∃ L₀ : Nat, ∀ L : Nat, L₀ ≤ L → C * L ^ D < 2 ^ (L - 1) := by
  have hlt_pow2 : ∀ t : Nat, t < 2 ^ t := by
    intro t
    induction t with
    | zero => decide
    | succ t iht =>
      have hpos : 1 ≤ 2 ^ t := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
  let N := 2 * (D + 1)
  let Q₀ := C * N ^ D + 2
  refine ⟨N * Q₀, ?_⟩
  intro L hL
  let q := L / N
  have hN_pos : 1 ≤ N := by omega
  have hdiv_mod : N * q + L % N = L := Nat.div_add_mod L N
  have hmod_lt : L % N < N := Nat.mod_lt L hN_pos
  have hq_ge : Q₀ ≤ q := by
    rcases Nat.lt_or_ge q Q₀ with hlt | hge
    · have h1 : q + 1 ≤ Q₀ := hlt
      have h2 : N * (q + 1) ≤ N * Q₀ := Nat.mul_le_mul_left N h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    · exact hge
  have hL_lt : L < N * (q + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hq1_le : q + 1 ≤ 2 ^ q := by
    have := hlt_pow2 q; omega
  have hpoly_le : C * L ^ D ≤ (C * N ^ D) * (2 ^ q) ^ D := by
    have hpow1 : L ^ D ≤ N ^ D * (q + 1) ^ D := by
      have h := Nat.pow_le_pow_left (Nat.le_of_lt hL_lt) D
      rw [Nat.mul_pow N (q + 1) D] at h
      exact h
    have hpow2 : N ^ D * (q + 1) ^ D ≤ N ^ D * (2 ^ q) ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq1_le D)
    have hcomb := Nat.mul_le_mul_left C (Nat.le_trans hpow1 hpow2)
    have ha : C * (N ^ D * (2 ^ q) ^ D) = (C * N ^ D) * (2 ^ q) ^ D := by ac_rfl
    omega
  have hcoeff_lt : C * N ^ D < 2 ^ q :=
    Nat.lt_of_le_of_lt (by omega : C * N ^ D ≤ q) (hlt_pow2 q)
  have hexp_le : D * q + q ≤ L - 1 := by
    have hNq : N * q = 2 * (D * q) + 2 * q := by
      dsimp only [N]
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
    omega
  have h2q_split : 2 ^ (D * q + q) = (2 ^ q) ^ D * 2 ^ q := by
    rw [Nat.pow_add, Nat.mul_comm D q, Nat.pow_mul]
  have hpow_ge : (2 ^ q) ^ D * 2 ^ q ≤ 2 ^ (L - 1) := by
    rw [← h2q_split]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hexp_le
  have hstrict : (C * N ^ D) * (2 ^ q) ^ D < (2 ^ q) ^ D * 2 ^ q := by
    rw [Nat.mul_comm ((2 ^ q) ^ D) (2 ^ q)]
    exact Nat.mul_lt_mul_of_pos_right hcoeff_lt (Nat.pow_pos (Nat.pow_pos (by decide)))
  exact Nat.lt_of_le_of_lt hpoly_le (Nat.lt_of_lt_of_le hstrict hpow_ge)

private theorem sumR_le_len_mul_max (M : Nat) :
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

/-- **4b. 超对数热游程有限性总定理（在 Rhin 1987 `Log23IrrationalityMeasure A C₁` 条件下，零穷举！）**：
    对任意 `c ≥ 1, λ ≥ 1`，显式存在阈值 `L₀`，使**一切**满足：
    - `c + 1 ≤ blockX b0`（对所有 `1 ≤ c ≤ 10` 无条件满足）；
    - `hotCSumR c (b0 :: bs) ≤ λ * len2 (blockX b0)`
    的任意 `m`-块非平凡闭合循环（任意热块个数 `p`、任意尾块 `b.r`）均同时满足：
    1. `len2 (blockX b0) < L₀`；
    2. `blockX b0 < 2 ^ L₀`；
    3. 总块数 `m ≤ (3 * c * len2 (c + 2) + 1) * λ * L₀`；
    4. 总奇数步 `S ≤ (3 * c * len2 (c + 2) + 1) * λ * (λ + 1) * L₀ ^ 2`；
    5. 总步数 `k ≤ 3 * (3 * c * len2 (c + 2) + 1) * λ * (λ + 1) * L₀ ^ 2`！ -/
theorem cycle_finite_of_hot_sumR_le_mul_len2 {A C₁ : Nat} (hlog : Log23IrrationalityMeasure A C₁)
    (c lam : Nat) (hc : 1 ≤ c) (hlam : 1 ≤ lam) :
    ∃ L₀ : Nat, ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
      c + 1 ≤ blockX b0 →
      hotCSumR c (b0 :: bs) ≤ lam * len2 (blockX b0) →
      len2 (blockX b0) < L₀ ∧
        blockX b0 < 2 ^ L₀ ∧
        (b0 :: bs).length ≤ (3 * c * len2 (c + 2) + 1) * lam * L₀ ∧
        sumR (b0 :: bs) ≤ (3 * c * len2 (c + 2) + 1) * lam * (lam + 1) * L₀ ^ 2 ∧
        sumRE (b0 :: bs) ≤ 3 * (3 * c * len2 (c + 2) + 1) * lam * (lam + 1) * L₀ ^ 2 := by
  let Kc := 3 * c * len2 (c + 2)
  let B := 3 * (Kc + 1) * lam * (lam + 1)
  let Ceff := c + (c + 1) * lam * (1 + C₁) * B ^ A
  rcases exists_pow2_gt_mul_pow (2 * A + 1) Ceff with ⟨L₀, hL₀⟩
  refine ⟨L₀ + 1, ?_⟩
  intro b0 bs hpos hcyc hmin hge hhot_le
  let L := len2 (blockX b0)
  have hL_bds := pow2_len2_bounds (by omega : 1 ≤ blockX b0)
  have hL1 : 1 ≤ L := hL_bds.1
  have hB1 : 1 ≤ B := by
    dsimp only [B]
    have h1 : 1 ≤ 3 * (Kc + 1) := by omega
    have h2 : 1 ≤ 3 * (Kc + 1) * lam := Nat.mul_pos h1 hlam
    exact Nat.mul_pos h2 (by omega)
  -- 1) p ≤ lam * L
  have hp_le : hotBlockCount c (b0 :: bs) ≤ lam * L :=
    Nat.le_trans (hotBlockCount_le_hotCSumR c (b0 :: bs) (fun b hb => (hpos b hb).1)) hhot_le
  -- 2) m_cold < Kc * hotCSumR ≤ Kc * lam * L
  have hmc_lt : coldCCount c (b0 :: bs) < Kc * hotCSumR c (b0 :: bs) :=
    cycle_cold_c_linear_bound hc b0 bs hpos hcyc hmin hge
  have hmc_le : coldCCount c (b0 :: bs) ≤ Kc * (lam * L) :=
    Nat.le_trans (Nat.le_of_lt hmc_lt) (Nat.mul_le_mul_left Kc hhot_le)
  -- 3) m = m_cold + p ≤ (Kc + 1) * lam * L
  have hm_le : (b0 :: bs).length ≤ (Kc + 1) * lam * L := by
    have hlen_eq := coldCCount_add_hotBlockCount c (b0 :: bs)
    have hsp : (Kc + 1) * lam * L = Kc * (lam * L) + lam * L := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc]
    omega
  -- 4) ∀ b, b.r ≤ (lam + 1) * L ⇒ sumR ≤ (Kc + 1) * lam * (lam + 1) * L^2
  have hrmax : ∀ b ∈ b0 :: bs, b.r ≤ (lam + 1) * L := by
    intro b hb
    have hr : b.r ≤ hotCSumR c (b0 :: bs) + L :=
      cycle_every_block_r_le_hot_add_len2 hc b0 bs hpos hcyc hmin (by omega) b hb
    have hhot_L : hotCSumR c (b0 :: bs) ≤ lam * L := hhot_le
    have hsp : (lam + 1) * L = lam * L + L := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hS_le : sumR (b0 :: bs) ≤ (Kc + 1) * lam * (lam + 1) * L ^ 2 := by
    have h1 := sumR_le_len_mul_max ((lam + 1) * L) (b0 :: bs) hrmax
    have h2 : (b0 :: bs).length * ((lam + 1) * L) ≤ ((Kc + 1) * lam * L) * ((lam + 1) * L) :=
      Nat.mul_le_mul_right _ hm_le
    have h3 : ((Kc + 1) * lam * L) * ((lam + 1) * L) = (Kc + 1) * lam * (lam + 1) * L ^ 2 := by
      rw [Nat.pow_two]; ac_rfl
    exact Nat.le_trans h1 (by rw [← h3]; exact h2)
  -- 5) sumRE < 2 * sumR + m ≤ B * L^2
  have hk_le : sumRE (b0 :: bs) ≤ B * L ^ 2 := by
    have h1 := cycle_sumRE_lt_two_sumR_add_len b0 bs hpos hcyc
    have hm_le_sq : (Kc + 1) * lam * L ≤ (Kc + 1) * lam * (lam + 1) * L ^ 2 := by
      have hL_le : L ≤ (lam + 1) * L ^ 2 := by
        have h1L : 1 ≤ (lam + 1) * L := Nat.mul_pos (by omega) hL1
        have hsq : L ^ 2 = L * L := Nat.pow_two L
        rw [hsq]
        have hm := Nat.mul_le_mul_right L h1L
        have ha : (lam + 1) * L * L = (lam + 1) * (L * L) := by ac_rfl
        omega
      have hm := Nat.mul_le_mul_left ((Kc + 1) * lam) hL_le
      have ha : (Kc + 1) * lam * ((lam + 1) * L ^ 2) = (Kc + 1) * lam * (lam + 1) * L ^ 2 := by
        ac_rfl
      omega
    have hB_eq : B * L ^ 2 =
        2 * ((Kc + 1) * lam * (lam + 1) * L ^ 2) + (Kc + 1) * lam * (lam + 1) * L ^ 2 := by
      dsimp only [B]
      have : 3 * (Kc + 1) * lam * (lam + 1) =
          2 * ((Kc + 1) * lam * (lam + 1)) + (Kc + 1) * lam * (lam + 1) := by
        have h3 : 3 * (Kc + 1) = 2 * (Kc + 1) + (Kc + 1) := by omega
        rw [h3, Nat.add_mul, Nat.add_mul]; ac_rfl
      rw [this, Nat.add_mul]
      ac_rfl
    omega
  -- 6) Rhin 线性对数形式界：blockX b0 ≤ Ceff * L^(2*A + 1)
  have hbak := multi_hot_block_baker_bound c b0 bs hlog hpos hcyc hmin
  have hLpow_pos : 1 ≤ L ^ (2 * A + 1) := Nat.pow_pos (by omega)
  have hBA_pos : 1 ≤ B ^ A * L ^ (2 * A) :=
    Nat.mul_pos (Nat.pow_pos hB1) (Nat.pow_pos (by omega))
  have hkA_le : (sumRE (b0 :: bs)) ^ A ≤ B ^ A * L ^ (2 * A) := by
    have h1 := Nat.pow_le_pow_left hk_le A
    rw [Nat.mul_pow, ← Nat.pow_mul] at h1
    exact h1
  have hterm1 : 1 + C₁ * (sumRE (b0 :: bs)) ^ A ≤ (1 + C₁) * (B ^ A * L ^ (2 * A)) := by
    have h1 : C₁ * (sumRE (b0 :: bs)) ^ A ≤ C₁ * (B ^ A * L ^ (2 * A)) :=
      Nat.mul_le_mul_left C₁ hkA_le
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hterm2 : (c + 1) * hotBlockCount c (b0 :: bs) * (1 + C₁ * (sumRE (b0 :: bs)) ^ A) ≤
      (c + 1) * lam * (1 + C₁) * B ^ A * L ^ (2 * A + 1) := by
    have h1 : (c + 1) * hotBlockCount c (b0 :: bs) ≤ (c + 1) * (lam * L) :=
      Nat.mul_le_mul_left (c + 1) hp_le
    have h2 := Nat.mul_le_mul h1 hterm1
    have hR : (c + 1) * (lam * L) * ((1 + C₁) * (B ^ A * L ^ (2 * A))) =
        (c + 1) * lam * (1 + C₁) * B ^ A * L ^ (2 * A + 1) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hR] at h2
    exact h2
  have hx_poly : blockX b0 ≤ Ceff * L ^ (2 * A + 1) := by
    have hc_le : c ≤ c * L ^ (2 * A + 1) := Nat.le_mul_of_pos_right c hLpow_pos
    have hsp : Ceff * L ^ (2 * A + 1) =
        c * L ^ (2 * A + 1) + (c + 1) * lam * (1 + C₁) * B ^ A * L ^ (2 * A + 1) := by
      dsimp only [Ceff]; rw [Nat.add_mul]
    omega
  -- 7) 指数压垮多项式：L < L₀ + 1！
  have hL_lt : L < L₀ + 1 := by
    rcases Nat.lt_or_ge L L₀ with hlt | hge_L
    · omega
    · have hgt := hL₀ L hge_L
      have h2L : 2 ^ (L - 1) ≤ blockX b0 := hL_bds.2.1
      omega
  have hx_lt : blockX b0 < 2 ^ (L₀ + 1) := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hL_lt)
    exact Nat.lt_of_lt_of_le hL_bds.2.2 hpow
  have hL_le : L ≤ L₀ + 1 := Nat.le_of_lt hL_lt
  have hLsq_le : L ^ 2 ≤ (L₀ + 1) ^ 2 := Nat.pow_le_pow_left hL_le 2
  refine ⟨hL_lt, hx_lt, ?_, ?_, ?_⟩
  · exact Nat.le_trans hm_le (Nat.mul_le_mul_left _ hL_le)
  · exact Nat.le_trans hS_le (Nat.mul_le_mul_left _ hLsq_le)
  · exact Nat.le_trans hk_le (Nat.mul_le_mul_left _ hLsq_le)

private theorem hotCSumR_eq_zero_of_all_cold (c : Nat) :
    ∀ bs : List Block, (∀ b ∈ bs, IsColdBlock c b) → hotCSumR c bs = 0 := by
  intro bs
  induction bs with
  | nil => intro _; rfl
  | cons b rest ih =>
    intro hall
    have hb := hall b (List.mem_cons_self _ _)
    have hrec := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [hotCSumR]
    have hc : (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e) := hb
    simp only [hc, ↓reduceIte, Nat.zero_add]
    exact hrec

/-- **4c. 旗舰推论 1：任意 `m ≥ 1`、尾链全为 `c`-冷块（对尾块 `b.r` 零限制！）的循环完全有限性主定理**：
    在 Rhin 1987 已严谨证明的条件 `Log23IrrationalityMeasure A C₁`（可取 `A = 14, C₁ = 458`）下，
    对一切 `1 ≤ c ≤ 10`，显式存在常数 `L₀`，使**一切**任意块数 `m ≥ 1`、任意尾块 `(r_t, e_t)` 只要满足
    `∀ b ∈ bs, IsColdBlock c b`（如 `c = 10` 时涵盖全部 `(1, e≥1), (2, e≥2), (3, e≥2), (4, e≥3), (6, e≥4), (8, e≥5), (10, e≥6), ...` 任意混编！）
    的非平凡闭合循环均同时满足：
    1. `len2 (blockX b0) < L₀` 与 `blockX b0 < 2 ^ L₀`；
    2. 总块数 `m ≤ (3 * c * len2 (c + 2) + 1) * L₀`；
    3. 总奇数步 `S ≤ 2 * (3 * c * len2 (c + 2) + 1) * L₀ ^ 2`；
    4. 总步数 `k ≤ 6 * (3 * c * len2 (c + 2) + 1) * L₀ ^ 2`！
    （注意：无需假设 `blockX b0` 极小，也无需任何 `b.r = 1` 限制！） -/
theorem single_c_hot_block_cycles_finite_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (c : Nat) (hc1 : 1 ≤ c) (hc10 : c ≤ 10) :
    ∃ L₀ : Nat, ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      1 < blockX b0 →
      (∀ b ∈ bs, IsColdBlock c b) →
      len2 (blockX b0) < L₀ ∧
        blockX b0 < 2 ^ L₀ ∧
        (b0 :: bs).length ≤ (3 * c * len2 (c + 2) + 1) * L₀ ∧
        sumR (b0 :: bs) ≤ 2 * (3 * c * len2 (c + 2) + 1) * L₀ ^ 2 ∧
        sumRE (b0 :: bs) ≤ 6 * (3 * c * len2 (c + 2) + 1) * L₀ ^ 2 := by
  rcases cycle_finite_of_hot_sumR_le_mul_len2 hlog c 1 hc1 (by decide) with ⟨L₀, hL₀⟩
  refine ⟨L₀, ?_⟩
  intro b0 bs hpos hcyc hnt htail_cold
  -- 1) 尾链全为 c-冷块 ⇒ 尾链全为斜率收缩块 ⇒ blockX b0 自动为全局极小块起点！
  have htail_contr : ∀ b ∈ bs, 3 ^ b.r < 2 ^ (b.r + b.e) := by
    intro b hb
    exact cold_c_block_is_contractive (hpos b (List.mem_cons_of_mem _ hb)).1 (htail_cold b hb)
  have hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b :=
    single_expansive_block_min_at_head b0 bs hpos hcyc htail_contr
  -- 2) 由 nontrivial_cycle_min_ge_eleven 得 11 ≤ blockX b0，故 c + 1 ≤ blockX b0！
  have hge11 := nontrivial_cycle_min_ge_eleven b0 bs hpos hcyc hnt hmin
  -- 3) hotCSumR c (b0 :: bs) ≤ b0.r ≤ len2 (blockX b0) = 1 * len2 (blockX b0)
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hhot_tail : hotCSumR c bs = 0 := hotCSumR_eq_zero_of_all_cold c bs htail_cold
  have hhot_le_r0 : hotCSumR c (b0 :: bs) ≤ b0.r := by
    simp only [hotCSumR, hhot_tail, Nat.add_zero]
    by_cases hc0 : (c + 1) * 3 ^ b0.r ≤ 2 ^ b0.r + c * 2 ^ (b0.r + b0.e) <;>
      simp only [hc0, ↓reduceIte] <;> omega
  have hr0_le_L : b0.r ≤ len2 (blockX b0) := by
    have hx0_lt : blockX b0 < 2 ^ len2 (blockX b0) :=
      (pow2_len2_bounds (by omega : 1 ≤ blockX b0)).2.2
    have h2r_le : 2 ^ b0.r ≤ blockX b0 + 1 := by
      dsimp only [blockX]
      have h1 : 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_pos (Nat.pow_pos (by decide)) hb0.2.2
      have h2 : 2 ^ b0.r ≤ 2 ^ b0.r * b0.u := Nat.le_mul_of_pos_right _ hb0.2.2
      omega
    have hpow_le : 2 ^ b0.r ≤ 2 ^ len2 (blockX b0) := Nat.le_trans h2r_le (by omega)
    rcases Nat.lt_or_ge b0.r (len2 (blockX b0) + 1) with hok | hgt
    · omega
    · exfalso
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
      have hdouble : 2 ^ (len2 (blockX b0) + 1) = 2 * 2 ^ len2 (blockX b0) := by
        rw [Nat.pow_succ]; ac_rfl
      have hpos2 : 1 ≤ 2 ^ len2 (blockX b0) := Nat.pow_pos (by decide)
      omega
  have hhot_le : hotCSumR c (b0 :: bs) ≤ 1 * len2 (blockX b0) := by
    rw [Nat.one_mul]; exact Nat.le_trans hhot_le_r0 hr0_le_L
  have hres := hL₀ b0 bs hpos hcyc hmin (by omega) hhot_le
  refine ⟨hres.1, hres.2.1, ?_, ?_, ?_⟩
  · simpa [Nat.mul_one] using hres.2.2.1
  · have hS := hres.2.2.2.1
    have hEq : (3 * c * len2 (c + 2) + 1) * 1 * (1 + 1) * L₀ ^ 2 =
        2 * (3 * c * len2 (c + 2) + 1) * L₀ ^ 2 := by ac_rfl
    rwa [hEq] at hS
  · have hk := hres.2.2.2.2
    have hEq : 3 * (3 * c * len2 (c + 2) + 1) * 1 * (1 + 1) * L₀ ^ 2 =
        6 * (3 * c * len2 (c + 2) + 1) * L₀ ^ 2 := by
      have : 3 * (3 * c * len2 (c + 2) + 1) * 1 * (1 + 1) =
          6 * (3 * c * len2 (c + 2) + 1) := by omega
      rw [this]
    rwa [hEq] at hk

/-- **4d. 旗舰推论 2：一般非平凡 Collatz 循环的超对数 `10`-热游程必然性主定理**：
    在 Rhin 1987 已严谨证明的条件 `Log23IrrationalityMeasure A C₁`（可取 `A = 14, C₁ = 458`）下，
    对**一切**倍数 `λ ≥ 1`，显式存在阈值 `L₀`，使**一切**任意块数 `m`、任意热块数 `p`、任意 `(r_t, e_t)`
    且极小位长 `L₀ ≤ len2 (blockX b0)` 的非平凡 Collatz 循环均被迫满足：
      `λ * len2 (blockX b0) < hotCSumR 10 (b0 :: bs)`！
    （即任何高极小值的非平凡 Collatz 循环中，`10`-热块的奇数游程总和相对于 `log₂(x_min)` 必趋于 `+∞`！） -/
theorem cycle_hot10_sumR_super_logarithmic {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (lam : Nat) (hlam : 1 ≤ lam) :
    ∃ L₀ : Nat, ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      1 < blockX b0 →
      (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
      L₀ ≤ len2 (blockX b0) →
      lam * len2 (blockX b0) < hotCSumR 10 (b0 :: bs) := by
  rcases cycle_finite_of_hot_sumR_le_mul_len2 hlog 10 lam (by decide) hlam with ⟨L₀, hL₀⟩
  refine ⟨L₀, ?_⟩
  intro b0 bs hpos hcyc hnt hmin hL_ge
  rcases Nat.lt_or_ge (lam * len2 (blockX b0)) (hotCSumR 10 (b0 :: bs)) with hok | hle
  · exact hok
  · exfalso
    have hge11 := nontrivial_cycle_min_ge_eleven b0 bs hpos hcyc hnt hmin
    have hres := hL₀ b0 bs hpos hcyc hmin hge11 hle
    omega

end CollatzResearch
