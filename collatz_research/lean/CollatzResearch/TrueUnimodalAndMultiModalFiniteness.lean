import CollatzResearch.ConstantRPullbackTowerAndDivergentTail

/-!
# Round 24（半壁 II 终极突破）：彻底摆脱 `c`-冷块限制的任意 `P`-扩张块循环有限性、幂律扩张游程下界与对数线性峰值下界

本模块完全在纯 Lean 4 内核（仅依赖 `Init`，零 Mathlib、零 `sorry`、零穷举、零 `PolyMinEKGrowth`）中完成半壁 II 的决定性跃迁，
彻底移除 Round 20（`∀ b ∈ bs, b.r = 1`）与 Round 22–23（`IsColdBlock c b`）的一切人工尾块限制，
仅依赖已严谨证明的 Rhin 1987 线性对数形式界 `Log23IrrationalityMeasure A C₁`（参数化，可取已证明的有效参数 `A = 14, C₁ = 458`；
未在 Lean 内核从头形式化 Rhin 1987）：

1. **无条件结构天花板（零 Rhin！）**：
   - `cycle_every_block_r_le_expSumR_add_len2` 与 `cycle_every_blockX_lt_pow2_expSumR_add_len2`：
     对**一切**合法闭合循环，每个块（无论扩张还是收缩）均满足
     `b.r ≤ expSumR (b0 :: bs) + len2 (blockX b0)` 且 `blockX b < 2 ^ (expSumR (b0 :: bs) + len2 (blockX b0))`；
   - `cycle_expSumR_add_len2_le_pow2_expCount_mul_len2`：记 `P = expansiveBlockCount (b0 :: bs)` 为斜率扩张块（`2^(r+e) < 3^r`）个数，
     无条件成立 `expSumR (b0 :: bs) + len2 (blockX b0) ≤ 2 ^ P * len2 (blockX b0)`！
2. **Rhin 诱发全收缩块自动 `D`-冷化与均匀收缩（零 `c`-冷假设！）**：
   - 取自适应阈值 `D := C₁ * (2 * R_max) ^ A + 1`（`R_max = expSumR + len2(x_min)`），
     `contractive_block_rhin_slope_and_dcold` 证明循环中**每一个**斜率收缩块（`3^r < 2^(r+e)`，哪怕是极贴近 `log₂ 3` 的连分数逼近！）
     均自动满足 `(D + 1) * 3^r ≤ D * 2^(r + e)`、自动为 `D`-冷块（`IsColdBlock D b`），
     从而 `hotBlockCount D (b0 :: bs) = expansiveBlockCount (b0 :: bs)`；
     且在 `2 * D ≤ x` 时满足均匀严格收缩 `(2 * D + 2) * x' < (2 * D + 1) * x`！
   - `cycle_contractive_and_step_bounds_of_log23`：当 `2 * D ≤ blockX b0` 时，
     `contractiveBlockCount < (2 * D + 1) * expSumR`，总块数 `m ≤ (2 * D + 2) * expSumR`，
     `sumR ≤ (2 * D + 2) * expSumR * R_max`，`sumRE ≤ 3 * (2 * D + 2) * expSumR * R_max`！
3. **万能主不等式（对一切闭合循环无例外成立！）**：
   - `cycle_xmin_poly_bound_in_expSumR_of_log23`：存在仅依赖 `(A, C₁)` 的显式常数 `C_master`，
     使**一切**闭合 Collatz 循环（旋转至极小块起点 `blockX b0`）满足：
       `blockX b0 ≤ C_master * (expSumR (b0 :: bs) + len2 (blockX b0)) ^ (A ^ 2 + 3 * A + 1)`！
4. **五大旗舰推论（Rhin 1987 `A = 14 ⇒ A² + 3A + 1 = 239`）**：
   - `bounded_exp_block_cycles_finite_of_log23`：对**任意固定 `P : Nat`**，全部含至多 `P` 个斜率扩张块、
     其余为任意多个任意 `(r_t, e_t)` 斜率收缩块的简单闭合循环（任意块数 `m ≥ 1`）**构造性完全有限**！
   - `true_unimodal_cycles_finite_of_log23`：**真单峰循环完全有限性主定理**（尾链仅需 `∀ b ∈ bs, 3^b.r < 2^(b.r + b.e)`，
     零 `b.r` 限制、零 `IsColdBlock c` 限制、无需 `hmin` 假设）！
   - `cycle_expSumR_power_law_lower_bound_of_log23`：**幂律扩张游程下界主定理**：对一切高位长循环 `L₀ ≤ len2 (blockX b0)`，
     `blockX b0 ≤ C_pow * (expSumR (b0 :: bs)) ^ (A ^ 2 + 3 * A + 1)`
     （即 `S_exp ≥ c₀ * x_min^(1 / 239)`，从 Round 23 的超对数 `ω(log x_min)` 一举跃升至 `x_min` 的正幂下界！）
   - `cycle_expBlockCount_linear_in_len2_of_log23`：**对数线性峰值个数下界主定理**：对一切高位长循环 `L₁ ≤ len2 (blockX b0)`，
     `len2 (blockX b0) ≤ (A ^ 2 + 3 * A + 2) * expansiveBlockCount (b0 :: bs)`
     （即扩张峰值个数 `P_exp ≥ len2(x_min) / 240 = Ω(log₂ x_min)`！）
   - `cycle_poly_log_expSumR_finite_of_log23`：对任意次数 `d` 与倍数 `λ ≥ 1`，全部满足
     `expSumR ≤ λ * (len2 (blockX b0)) ^ d` 的闭合循环均构造性有限！
-/

namespace CollatzResearch

/-! ## 第一节：斜率扩张游程和 `expSumR` 与斜率收缩块计数 `contractiveBlockCount` -/

/-- 块表中全部斜率扩张块（`2^(r + e) < 3^r`）的奇数游程总和 `S_exp`。 -/
def expSumR : List Block → Nat
  | [] => 0
  | b :: bs => (if 2 ^ (b.r + b.e) < 3 ^ b.r then b.r else 0) + expSumR bs

/-- 块表中全部斜率收缩块（`3^r < 2^(r + e)`）的计数 `C_con`。 -/
def contractiveBlockCount : List Block → Nat
  | [] => 0
  | b :: bs => (if 3 ^ b.r < 2 ^ (b.r + b.e) then 1 else 0) + contractiveBlockCount bs

private theorem pow3_mod2_eq_one_r24 : ∀ r : Nat, 3 ^ r % 2 = 1 := by
  intro r
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ]
    omega

/-- **1a. 正奇数次 3 的幂恒不等于 2 的幂**：`1 ≤ r → 2^(r + e) ≠ 3^r`。 -/
theorem pow2_ne_pow3_of_pos {r e : Nat} (hr : 1 ≤ r) :
    2 ^ (r + e) ≠ 3 ^ r := by
  intro heq
  have hre : 1 ≤ r + e := by omega
  have hsplit : r + e = (r + e - 1) + 1 := by omega
  have h2even : 2 ^ (r + e) % 2 = 0 := by
    rw [hsplit, Nat.pow_succ]
    omega
  have h3odd := pow3_mod2_eq_one_r24 r
  omega

/-- **1b. 收缩块与扩张块互补分解**：`contractiveBlockCount bs + expansiveBlockCount bs = bs.length`。 -/
theorem contractiveBlockCount_add_expansiveBlockCount :
    ∀ bs : List Block, (∀ b ∈ bs, 1 ≤ b.r) →
      contractiveBlockCount bs + expansiveBlockCount bs = bs.length := by
  intro bs
  induction bs with
  | nil => intro _; rfl
  | cons b rest ih =>
    intro hall
    have hb := hall b (List.mem_cons_self _ _)
    have hrec := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    have hne := pow2_ne_pow3_of_pos (e := b.e) hb
    simp only [contractiveBlockCount, expansiveBlockCount, List.length_cons]
    by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
    · have hnot : ¬ (3 ^ b.r < 2 ^ (b.r + b.e)) := by omega
      simp only [hexp, hnot, ↓reduceIte]
      omega
    · have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by omega
      simp only [hexp, hcon, ↓reduceIte]
      omega

/-- **1c. 扩张块个数受扩张游程总和压制**：`expansiveBlockCount bs ≤ expSumR bs`。 -/
theorem expansiveBlockCount_le_expSumR :
    ∀ bs : List Block, (∀ b ∈ bs, 1 ≤ b.r) →
      expansiveBlockCount bs ≤ expSumR bs := by
  intro bs
  induction bs with
  | nil => intro _; simp [expansiveBlockCount, expSumR]
  | cons b rest ih =>
    intro hall
    have hb := hall b (List.mem_cons_self _ _)
    have hrec := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [expansiveBlockCount, expSumR]
    by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r <;>
      simp only [hexp, ↓reduceIte] <;> omega

/-! ## 第二节：无条件每块 `r` / `blockX` 天花板与 `S_exp + L ≤ 2^P * L` 指数界（零 Rhin！） -/

private theorem block_r_le_of_add_one_le_pow2 {b : Block} {E : Nat}
    (hu : 1 ≤ b.u) (hle : blockX b + 1 ≤ 2 ^ E) :
    b.r ≤ E := by
  have h2r_le : 2 ^ b.r ≤ blockX b + 1 := by
    dsimp only [blockX]
    have h1 : 1 ≤ 2 ^ b.r * b.u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    have h2 : 2 ^ b.r ≤ 2 ^ b.r * b.u := Nat.le_mul_of_pos_right _ hu
    omega
  have hpow : 2 ^ b.r ≤ 2 ^ E := Nat.le_trans h2r_le hle
  rcases Nat.lt_or_ge b.r (E + 1) with hok | hgt
  · omega
  · exfalso
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
    have hd : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [Nat.pow_succ]; ac_rfl
    have hpos : 1 ≤ 2 ^ E := Nat.pow_pos (by decide)
    omega

private theorem block_add_one_le_pow2_mul {r e x x' : Nat}
    (he : 1 ≤ e) (hx' : 1 ≤ x')
    (htr : 2 ^ (r + e) * x' = 3 ^ r * x + (3 ^ r - 2 ^ r)) :
    x' + 1 ≤ 2 ^ r * (x + 1) := by
  have hgrow := block_add_one_growth_bound he hx' htr
  have h34 : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by decide : 3 ≤ 4) r
  have h4eq : 4 ^ r = 2 ^ r * 2 ^ r := by
    have : (4 : Nat) = 2 * 2 := rfl
    rw [this, Nat.mul_pow]
  have hle : 2 ^ r * (x' + 1) ≤ 2 ^ r * (2 ^ r * (x + 1)) := by
    have h1 := Nat.mul_le_mul_right (x + 1) h34
    rw [h4eq, Nat.mul_assoc] at h1
    exact Nat.le_trans hgrow h1
  exact Nat.le_of_mul_le_mul_left hle (Nat.pow_pos (by decide))

private theorem validChain_exp_r_and_pow2_bound :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ∀ b0 rest E, bs = b0 :: rest →
        blockX b0 + 1 ≤ 2 ^ E →
        (∀ b ∈ bs, b.r ≤ expSumR bs + E ∧ blockX b + 1 ≤ 2 ^ (expSumR bs + E)) ∧
          expSumR bs + E ≤ 2 ^ expansiveBlockCount bs * E := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hpos b0 rest' E heq hE
    cases heq
    have hb := hpos b (List.mem_cons_self _ _)
    have hbr_le_E : b.r ≤ E := block_r_le_of_add_one_le_pow2 hb.2.2 hE
    cases rest with
    | nil =>
      simp only [expSumR, expansiveBlockCount, Nat.add_zero]
      by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
      · simp only [hexp, ↓reduceIte, Nat.pow_one]
        refine ⟨?_, by omega⟩
        intro x hx
        cases hx with
        | head =>
          exact ⟨by omega, Nat.le_trans hE (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))⟩
        | tail _ hnil => cases hnil
      · simp only [hexp, ↓reduceIte, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
        refine ⟨?_, Nat.le_refl E⟩
        intro x hx
        cases hx with
        | head => exact ⟨hbr_le_E, hE⟩
        | tail _ hnil => cases hnil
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
      · have hgrow := block_add_one_le_pow2_mul hb.2.1 hx1_pos hxtr
        have hE1 : blockX b1 + 1 ≤ 2 ^ (b.r + E) := by
          rw [Nat.pow_add]
          exact Nat.le_trans hgrow (Nat.mul_le_mul_left (2 ^ b.r) hE)
        have hrec := ih r_end u_end hrest hr_end hu_end hpos_tail b1 tail (b.r + E) rfl hE1
        have hexpR : expSumR (b :: b1 :: tail) = b.r + expSumR (b1 :: tail) := by
          simp only [expSumR, hexp, ↓reduceIte]
        have hexpC : expansiveBlockCount (b :: b1 :: tail) = 1 + expansiveBlockCount (b1 :: tail) := by
          simp only [expansiveBlockCount, hexp, ↓reduceIte]
        rw [hexpR, hexpC]
        refine ⟨?_, ?_⟩
        · intro x hx
          cases hx with
          | head =>
            exact ⟨by omega, Nat.le_trans hE (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))⟩
          | tail _ hmem =>
            have hx_le := hrec.1 x hmem
            have heqE : expSumR (b1 :: tail) + (b.r + E) = b.r + expSumR (b1 :: tail) + E := by omega
            rw [heqE] at hx_le
            exact hx_le
        · have h1 : b.r + expSumR (b1 :: tail) + E = expSumR (b1 :: tail) + (b.r + E) := by omega
          rw [h1]
          have h2 : 2 ^ expansiveBlockCount (b1 :: tail) * (b.r + E) ≤
              2 ^ expansiveBlockCount (b1 :: tail) * (2 * E) :=
            Nat.mul_le_mul_left _ (by omega)
          have h3 : 2 ^ expansiveBlockCount (b1 :: tail) * (2 * E) =
              2 ^ (1 + expansiveBlockCount (b1 :: tail)) * E := by
            rw [Nat.add_comm 1 _, Nat.pow_succ]; ac_rfl
          exact Nat.le_trans hrec.2 (by rw [← h3]; exact h2)
      · have hne := pow2_ne_pow3_of_pos (e := b.e) hb.1
        have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by omega
        have hle := contractive_block_nonincreasing hb.1 hcon hxtr
        have hE1 : blockX b1 + 1 ≤ 2 ^ E := by omega
        have hrec := ih r_end u_end hrest hr_end hu_end hpos_tail b1 tail E rfl hE1
        have hexpR : expSumR (b :: b1 :: tail) = expSumR (b1 :: tail) := by
          simp only [expSumR, hexp, ↓reduceIte, Nat.zero_add]
        have hexpC : expansiveBlockCount (b :: b1 :: tail) = expansiveBlockCount (b1 :: tail) := by
          simp only [expansiveBlockCount, hexp, ↓reduceIte, Nat.zero_add]
        rw [hexpR, hexpC]
        refine ⟨?_, hrec.2⟩
        intro x hx
        cases hx with
        | head =>
          exact ⟨by omega, Nat.le_trans hE (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))⟩
        | tail _ hmem => exact hrec.1 x hmem

/-- **2a. 无条件每块 `r` 与 `blockX` 全局天花板定理（零 Rhin、零 `c`-冷限制！）**：
    任意合法闭合循环中，每一个块 `b ∈ b0 :: bs` 均同时满足：
    1. `b.r ≤ expSumR (b0 :: bs) + len2 (blockX b0)`；
    2. `blockX b < 2 ^ (expSumR (b0 :: bs) + len2 (blockX b0))`！ -/
theorem cycle_every_block_r_and_x_bound (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    ∀ b ∈ b0 :: bs,
      b.r ≤ expSumR (b0 :: bs) + len2 (blockX b0) ∧
        blockX b < 2 ^ (expSumR (b0 :: bs) + len2 (blockX b0)) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := by
    dsimp only [blockX]
    have h2p : 2 ≤ 2 ^ b0.r := by
      have : 2 ^ 1 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb0.1
      simpa using this
    have hm : 2 * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul h2p hb0.2.2
    omega
  have hlt := (pow2_len2_bounds hx0_pos).2.2
  have hall := (validChain_exp_r_and_pow2_bound (b0 :: bs) b0.r b0.u hcyc hb0.1 hb0.2.2 hpos
    b0 bs (len2 (blockX b0)) rfl (by omega)).1
  intro b hb
  have h := hall b hb
  exact ⟨h.1, by omega⟩

theorem cycle_every_block_r_le_expSumR_add_len2 (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    ∀ b ∈ b0 :: bs, b.r ≤ expSumR (b0 :: bs) + len2 (blockX b0) :=
  fun b hb => (cycle_every_block_r_and_x_bound b0 bs hpos hcyc b hb).1

/-- **2b. 无条件扩张游程-峰值指数界定理（零 Rhin！）**：
    对一切闭合循环，无条件成立：
      `expSumR (b0 :: bs) + len2 (blockX b0) ≤ 2 ^ expansiveBlockCount (b0 :: bs) * len2 (blockX b0)`！ -/
theorem cycle_expSumR_add_len2_le_pow2_expCount_mul_len2 (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    expSumR (b0 :: bs) + len2 (blockX b0) ≤
      2 ^ expansiveBlockCount (b0 :: bs) * len2 (blockX b0) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := by
    dsimp only [blockX]
    have h2p : 2 ≤ 2 ^ b0.r := by
      have : 2 ^ 1 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb0.1
      simpa using this
    have hm : 2 * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul h2p hb0.2.2
    omega
  have hlt := (pow2_len2_bounds hx0_pos).2.2
  exact (validChain_exp_r_and_pow2_bound (b0 :: bs) b0.r b0.u hcyc hb0.1 hb0.2.2 hpos
    b0 bs (len2 (blockX b0)) rfl (by omega)).2

/-! ## 第三节：Rhin 诱发全收缩块自动 `D`-冷化、均匀收缩与收缩块计数压制 -/

/-- **3a. 斜率收缩块的 Rhin 自适应 `D`-冷化与均匀严格收缩引理**：
    在 `Log23IrrationalityMeasure A C₁` 下，对任意满足 `b.r ≤ R_max` 的斜率收缩块（`3^r < 2^(r+e)`），
    令 `D := C₁ * (2 * R_max) ^ A + 1`，则自动成立：
    1. `(D + 1) * 3 ^ b.r ≤ D * 2 ^ (b.r + b.e)`；
    2. `IsColdBlock D b`；
    3. 对任意满足 `2 * D ≤ x` 的跃迁 `2^(r+e) * x' = 3^r * x + (3^r - 2^r)`，
       严格收缩 `(2 * D + 2) * x' < (2 * D + 1) * x`！ -/
theorem contractive_block_rhin_slope_and_dcold {A C₁ R_max : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) {b : Block}
    (hr : 1 ≤ b.r) (he : 1 ≤ b.e) (hcon : 3 ^ b.r < 2 ^ (b.r + b.e)) (hrmax : b.r ≤ R_max) :
    let D := C₁ * (2 * R_max) ^ A + 1
    (D + 1) * 3 ^ b.r ≤ D * 2 ^ (b.r + b.e) ∧
      IsColdBlock D b ∧
      (∀ x x' : Nat, 2 * D ≤ x →
        2 ^ (b.r + b.e) * x' = 3 ^ b.r * x + (3 ^ b.r - 2 ^ b.r) →
        (2 * D + 2) * x' < (2 * D + 1) * x) := by
  intro D
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  have hslope : (D + 1) * 3 ^ b.r ≤ D * 2 ^ (b.r + b.e) := by
    rcases Nat.lt_or_ge (2 ^ (b.r + b.e)) (2 * 3 ^ b.r) with hsmall | hbig
    · have h34 : 3 ^ b.r ≤ 2 ^ (2 * b.r) := by
        have h1 : 3 ^ b.r ≤ 4 ^ b.r := Nat.pow_le_pow_left (by decide : 3 ≤ 4) b.r
        have h4 : 4 ^ b.r = 2 ^ (2 * b.r) := by
          have : (4 : Nat) = 2 ^ 2 := rfl
          rw [this, ← Nat.pow_mul]
        rwa [h4] at h1
      have h2lt : 2 ^ (b.r + b.e) < 2 ^ (2 * b.r + 1) := by
        have h2p : 2 ^ (2 * b.r + 1) = 2 * 2 ^ (2 * b.r) := by rw [Nat.pow_succ]; ac_rfl
        omega
      have hre_le : b.r + b.e ≤ 2 * b.r := by
        rcases Nat.lt_or_ge (b.r + b.e) (2 * b.r + 1) with hok | hgt
        · omega
        · exfalso
          have h := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
          omega
      have hre_le_R : b.r + b.e ≤ 2 * R_max := by omega
      have hB := hlog.2 (b.r + b.e) b.r (by omega) hr hcon
      have hpowA : (b.r + b.e) ^ A ≤ (2 * R_max) ^ A := Nat.pow_le_pow_left hre_le_R A
      have hC_le_D : C₁ * (b.r + b.e) ^ A ≤ D := by
        have hm := Nat.mul_le_mul_left C₁ hpowA
        dsimp only [D]; omega
      have hD_gap : 3 ^ b.r ≤ D * (2 ^ (b.r + b.e) - 3 ^ b.r) :=
        Nat.le_trans hB (Nat.mul_le_mul_right _ hC_le_D)
      rw [Nat.mul_sub_left_distrib] at hD_gap
      have hDle : D * 3 ^ b.r ≤ D * 2 ^ (b.r + b.e) := Nat.mul_le_mul_left D (Nat.le_of_lt hcon)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · have h1 : (D + 1) * 3 ^ b.r ≤ (D + D) * 3 ^ b.r := Nat.mul_le_mul_right _ (by omega)
      have h2 : (D + D) * 3 ^ b.r = D * (2 * 3 ^ b.r) := by
        have : D + D = D * 2 := by omega
        rw [this, Nat.mul_assoc]
      exact Nat.le_trans h1 (by rw [h2]; exact Nat.mul_le_mul_left D hbig)
  have hcold : IsColdBlock D b := by
    unfold IsColdBlock
    exact Nat.le_trans hslope (Nat.le_add_left _ _)
  refine ⟨hslope, hcold, ?_⟩
  intro x x' hx htr
  have h2le3 : 2 ^ b.r ≤ 3 ^ b.r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) b.r
  have h2pos : 1 ≤ 2 ^ b.r := Nat.pow_pos (by decide)
  have hlt1 : 2 ^ (b.r + b.e) * x' < 3 ^ b.r * (x + 1) := by
    rw [htr, Nat.mul_add, Nat.mul_one]
    omega
  have hx_step : 2 * D * (x + 1) ≤ (2 * D + 1) * x := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega
  have hpos_scale : 0 < 2 * D * (D + 1) := Nat.mul_pos (by omega) (by omega)
  have hmul1 : 2 * D * (D + 1) * (2 ^ (b.r + b.e) * x') <
      2 * D * (D + 1) * (3 ^ b.r * (x + 1)) :=
    Nat.mul_lt_mul_of_pos_left hlt1 hpos_scale
  have hmid : 2 * D * (D + 1) * (3 ^ b.r * (x + 1)) ≤
      (D + 1) * 3 ^ b.r * ((2 * D + 1) * x) := by
    have ha : 2 * D * (D + 1) * (3 ^ b.r * (x + 1)) =
        (D + 1) * 3 ^ b.r * (2 * D * (x + 1)) := by ac_rfl
    rw [ha]
    exact Nat.mul_le_mul_left _ hx_step
  have hmul2 : (D + 1) * 3 ^ b.r * ((2 * D + 1) * x) ≤
      D * 2 ^ (b.r + b.e) * ((2 * D + 1) * x) :=
    Nat.mul_le_mul_right _ hslope
  have hcomb := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hmul1 hmid) hmul2
  have hL : 2 * D * (D + 1) * (2 ^ (b.r + b.e) * x') =
      (D * 2 ^ (b.r + b.e)) * ((2 * D + 2) * x') := by
    have h2d : 2 * (D + 1) = 2 * D + 2 := by omega
    calc
      2 * D * (D + 1) * (2 ^ (b.r + b.e) * x')
          = (D * 2 ^ (b.r + b.e)) * (2 * (D + 1) * x') := by ac_rfl
      _ = (D * 2 ^ (b.r + b.e)) * ((2 * D + 2) * x') := by rw [h2d]
  rw [hL] at hcomb
  exact Nat.lt_of_mul_lt_mul_left hcomb

/-- **3b. 扩张块直接无移位上升界**：对任意 `e ≥ 1, x ≥ 1`，`2 ^ r * x' < 3 ^ r * x`。 -/
theorem expansive_block_x_mul_bound {r e x x' : Nat} (he : 1 ≤ e) (hx : 1 ≤ x)
    (htr : 2 ^ (r + e) * x' = 3 ^ r * x + (3 ^ r - 2 ^ r)) :
    2 ^ r * x' < 3 ^ r * x := by
  have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
  have h2pos : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
  have h2e : 2 ≤ 2 ^ e := by
    have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
    simpa using this
  have hpow : 2 * 2 ^ r ≤ 2 ^ (r + e) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ r)]
    exact Nat.mul_le_mul_right (2 ^ r) h2e
  have h1 : 2 * (2 ^ r * x') ≤ 2 ^ (r + e) * x' := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right x' hpow
  have h2 : 2 ^ (r + e) * x' < 3 ^ r * (x + 1) := by
    rw [htr, Nat.mul_add, Nat.mul_one]; omega
  have h3 : 3 ^ r * (x + 1) ≤ 2 * (3 ^ r * x) := by
    have hm := Nat.mul_le_mul_left (3 ^ r) (by omega : x + 1 ≤ 2 * x)
    have ha : 3 ^ r * (2 * x) = 2 * (3 ^ r * x) := by ac_rfl
    omega
  omega

/-- **3c. `D`-热块数与斜率扩张块数精确相等**：
    取 `D = C₁ * (2 * R_max) ^ A + 1`，当链中每块满足 `b.r ≤ R_max` 时，
    `hotBlockCount D bs = expansiveBlockCount bs`（收缩块全冷、扩张块全热！）。 -/
theorem hotBlockCount_D_eq_expansiveBlockCount {A C₁ R_max : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∀ bs : List Block,
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ b.r ≤ R_max) →
      hotBlockCount (C₁ * (2 * R_max) ^ A + 1) bs = expansiveBlockCount bs := by
  let D := C₁ * (2 * R_max) ^ A + 1
  intro bs
  induction bs with
  | nil => intro _; rfl
  | cons b rest ih =>
    intro hall
    have hb := hall b (List.mem_cons_self _ _)
    have hrec := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [hotBlockCount, expansiveBlockCount]
    by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
    · have hnot_cold : ¬ ((D + 1) * 3 ^ b.r ≤ 2 ^ b.r + D * 2 ^ (b.r + b.e)) := by
        have h2lt3 : 2 ^ b.r < 3 ^ b.r := by
          have h1 : 2 ^ 1 < 3 ^ 1 := by decide
          rcases Nat.eq_or_lt_of_le hb.1 with hr1 | hr2
          · rw [← hr1]; exact h1
          · have h2le3 : 2 ^ (b.r - 1) ≤ 3 ^ (b.r - 1) := Nat.pow_le_pow_left (by decide : 2 ≤ 3) _
            have hsp : b.r = (b.r - 1) + 1 := by omega
            have hpos3 : 1 ≤ 3 ^ (b.r - 1) := Nat.pow_pos (by decide)
            rw [hsp, Nat.pow_succ, Nat.pow_succ]; omega
        have hDmul : D * 2 ^ (b.r + b.e) < D * 3 ^ b.r :=
          Nat.mul_lt_mul_of_pos_left hexp (by dsimp only [D]; omega)
        rw [Nat.add_mul, Nat.one_mul]
        omega
      change (if (D + 1) * 3 ^ b.r ≤ 2 ^ b.r + D * 2 ^ (b.r + b.e) then 0 else 1) +
          hotBlockCount D rest =
        (if 2 ^ (b.r + b.e) < 3 ^ b.r then 1 else 0) + expansiveBlockCount rest
      simp only [hnot_cold, hexp, ↓reduceIte]
      exact congrArg (1 + ·) hrec
    · have hne := pow2_ne_pow3_of_pos (e := b.e) hb.1
      have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by omega
      have hcold : (D + 1) * 3 ^ b.r ≤ 2 ^ b.r + D * 2 ^ (b.r + b.e) :=
        (contractive_block_rhin_slope_and_dcold hlog hb.1 hb.2.1 hcon hb.2.2).2.1
      change (if (D + 1) * 3 ^ b.r ≤ 2 ^ b.r + D * 2 ^ (b.r + b.e) then 0 else 1) +
          hotBlockCount D rest =
        (if 2 ^ (b.r + b.e) < 3 ^ b.r then 1 else 0) + expansiveBlockCount rest
      simp only [hcold, hexp, ↓reduceIte, Nat.zero_add]
      exact hrec

private theorem validChain_rhin_contractive_product {A C₁ R_max : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    let D := C₁ * (2 * R_max) ^ A + 1
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ b.r ≤ R_max ∧ 2 * D ≤ blockX b) →
      ∀ b0 rest, bs = b0 :: rest →
      (2 * D + 2) ^ contractiveBlockCount bs * 2 ^ expSumR bs * (2 ^ r_end * u_end - 1) <
        (2 * D + 1) ^ contractiveBlockCount bs * 3 ^ expSumR bs * blockX b0 := by
  intro D bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hall b0 rest' heq
    cases heq
    have hb := hall b (List.mem_cons_self _ _)
    have hD1 : 1 ≤ D := by dsimp only [D]; omega
    cases rest with
    | nil =>
      rcases hvc with ⟨_, htr⟩
      have hxtr := block_x_transition_eq hb.2.2.1 hu_end htr
      simp only [contractiveBlockCount, expSumR, Nat.add_zero]
      by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
      · have hnot : ¬ (3 ^ b.r < 2 ^ (b.r + b.e)) := by omega
        simp only [hexp, hnot, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
        exact expansive_block_x_mul_bound hb.2.1 (by omega) hxtr
      · have hne := pow2_ne_pow3_of_pos (e := b.e) hb.1
        have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by omega
        simp only [hexp, hcon, ↓reduceIte, Nat.pow_one, Nat.pow_zero, Nat.mul_one]
        exact (contractive_block_rhin_slope_and_dcold hlog hb.1 hb.2.1 hcon hb.2.2.2.1).2.2
          (blockX b) (2 ^ r_end * u_end - 1) hb.2.2.2.2 hxtr
    | cons b1 tail =>
      rcases hvc with ⟨_, htr, hrest⟩
      have hb1 := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hxtr : 2 ^ (b.r + b.e) * blockX b1 = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) :=
        block_x_transition_eq hb.2.2.1 hb1.2.2.1 htr
      have hall_tail : ∀ x ∈ b1 :: tail, 1 ≤ x.r ∧ 1 ≤ x.e ∧ 1 ≤ x.u ∧ x.r ≤ R_max ∧ 2 * D ≤ blockX x :=
        fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hrec := ih r_end u_end hrest hr_end hu_end hall_tail b1 tail rfl
      have hc_cons : contractiveBlockCount (b :: b1 :: tail) =
          (if 3 ^ b.r < 2 ^ (b.r + b.e) then 1 else 0) + contractiveBlockCount (b1 :: tail) := rfl
      have he_cons : expSumR (b :: b1 :: tail) =
          (if 2 ^ (b.r + b.e) < 3 ^ b.r then b.r else 0) + expSumR (b1 :: tail) := rfl
      rw [hc_cons, he_cons]
      by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
      · have hnot : ¬ (3 ^ b.r < 2 ^ (b.r + b.e)) := by omega
        simp only [hexp, hnot, ↓reduceIte, Nat.zero_add]
        have hstep := expansive_block_x_mul_bound hb.2.1 (by omega) hxtr
        rw [Nat.pow_add 2 b.r, Nat.pow_add 3 b.r]
        have h1 := Nat.mul_lt_mul_of_pos_left hrec (Nat.pow_pos (a := 2) (n := b.r) (by decide))
        have h2 := Nat.mul_lt_mul_of_pos_left hstep
          (Nat.mul_pos (Nat.pow_pos (a := 2 * D + 1) (n := contractiveBlockCount (b1 :: tail)) (by omega))
            (Nat.pow_pos (a := 3) (n := expSumR (b1 :: tail)) (by decide)))
        have ha1 : 2 ^ b.r * ((2 * D + 2) ^ contractiveBlockCount (b1 :: tail) *
              2 ^ expSumR (b1 :: tail) * (2 ^ r_end * u_end - 1)) =
            (2 * D + 2) ^ contractiveBlockCount (b1 :: tail) * (2 ^ b.r * 2 ^ expSumR (b1 :: tail)) *
              (2 ^ r_end * u_end - 1) := by ac_rfl
        have ha2 : 2 ^ b.r * ((2 * D + 1) ^ contractiveBlockCount (b1 :: tail) *
              3 ^ expSumR (b1 :: tail) * blockX b1) =
            ((2 * D + 1) ^ contractiveBlockCount (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              (2 ^ b.r * blockX b1) := by ac_rfl
        have ha3 : ((2 * D + 1) ^ contractiveBlockCount (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              (3 ^ b.r * blockX b) =
            (2 * D + 1) ^ contractiveBlockCount (b1 :: tail) * (3 ^ b.r * 3 ^ expSumR (b1 :: tail)) *
              blockX b := by ac_rfl
        rw [ha1, ha2] at h1
        rw [ha3] at h2
        exact Nat.lt_trans h1 h2
      · have hne := pow2_ne_pow3_of_pos (e := b.e) hb.1
        have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by omega
        simp only [hexp, hcon, ↓reduceIte, Nat.zero_add]
        have hstep := (contractive_block_rhin_slope_and_dcold hlog hb.1 hb.2.1 hcon hb.2.2.2.1).2.2
          (blockX b) (blockX b1) hb.2.2.2.2 hxtr
        rw [Nat.add_comm 1 _, Nat.pow_succ (2 * D + 2), Nat.pow_succ (2 * D + 1)]
        have h1 := Nat.mul_lt_mul_of_pos_left hrec (by omega : 0 < 2 * D + 2)
        have h2 := Nat.mul_lt_mul_of_pos_left hstep
          (Nat.mul_pos (Nat.pow_pos (a := 2 * D + 1) (n := contractiveBlockCount (b1 :: tail)) (by omega))
            (Nat.pow_pos (a := 3) (n := expSumR (b1 :: tail)) (by decide)))
        have ha1 : (2 * D + 2) * ((2 * D + 2) ^ contractiveBlockCount (b1 :: tail) *
              2 ^ expSumR (b1 :: tail) * (2 ^ r_end * u_end - 1)) =
            (2 * D + 2) ^ contractiveBlockCount (b1 :: tail) * (2 * D + 2) *
              2 ^ expSumR (b1 :: tail) * (2 ^ r_end * u_end - 1) := by ac_rfl
        have ha2 : (2 * D + 2) * ((2 * D + 1) ^ contractiveBlockCount (b1 :: tail) *
              3 ^ expSumR (b1 :: tail) * blockX b1) =
            ((2 * D + 1) ^ contractiveBlockCount (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              ((2 * D + 2) * blockX b1) := by ac_rfl
        have ha3 : ((2 * D + 1) ^ contractiveBlockCount (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              ((2 * D + 1) * blockX b) =
            (2 * D + 1) ^ contractiveBlockCount (b1 :: tail) * (2 * D + 1) *
              3 ^ expSumR (b1 :: tail) * blockX b := by ac_rfl
        rw [ha1, ha2] at h1
        rw [ha3] at h2
        exact Nat.lt_trans h1 h2

private theorem sumR_le_len_mul_max_r24 (M : Nat) :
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

/-- **3d. Rhin 自适应收缩块计数与全局步数压制主定理**：
    对任意闭合循环 `b0 :: bs`（极小块起点 `blockX b0`），记 `R_max = expSumR + len2(x_min)`、
    `D = C₁ * (2 * R_max) ^ A + 1`，只要 `2 * D ≤ blockX b0`，立即成立：
    1. `1 ≤ expSumR (b0 :: bs)` 且 `1 ≤ expansiveBlockCount (b0 :: bs)`；
    2. `contractiveBlockCount (b0 :: bs) < (2 * D + 1) * expSumR (b0 :: bs)`；
    3. `(b0 :: bs).length ≤ (2 * D + 2) * expSumR (b0 :: bs)`；
    4. `sumR (b0 :: bs) ≤ (2 * D + 2) * expSumR (b0 :: bs) * R_max`；
    5. `sumRE (b0 :: bs) ≤ 3 * (2 * D + 2) * expSumR (b0 :: bs) * R_max`！ -/
theorem cycle_contractive_and_step_bounds_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hge2D : 2 * (C₁ * (2 * (expSumR (b0 :: bs) + len2 (blockX b0))) ^ A + 1) ≤ blockX b0) :
    let R_max := expSumR (b0 :: bs) + len2 (blockX b0)
    let D := C₁ * (2 * R_max) ^ A + 1
    1 ≤ expSumR (b0 :: bs) ∧
      1 ≤ expansiveBlockCount (b0 :: bs) ∧
      contractiveBlockCount (b0 :: bs) < (2 * D + 1) * expSumR (b0 :: bs) ∧
      (b0 :: bs).length ≤ (2 * D + 2) * expSumR (b0 :: bs) ∧
      sumR (b0 :: bs) ≤ (2 * D + 2) * expSumR (b0 :: bs) * R_max ∧
      sumRE (b0 :: bs) ≤ 3 * (2 * D + 2) * expSumR (b0 :: bs) * R_max := by
  intro R_max D
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  have hrmax : ∀ b ∈ b0 :: bs, b.r ≤ R_max :=
    cycle_every_block_r_le_expSumR_add_len2 b0 bs hpos hcyc
  have hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ b.r ≤ R_max ∧ 2 * D ≤ blockX b := by
    intro b hb
    have hp := hpos b hb
    have hm := hmin b hb
    exact ⟨hp.1, hp.2.1, hp.2.2, hrmax b hb, Nat.le_trans hge2D hm⟩
  have hprod := validChain_rhin_contractive_product (R_max := R_max) hlog (b0 :: bs) b0.r b0.u
    hcyc hb0.1 hb0.2.2 hall b0 bs rfl
  have hx_eq : 2 ^ b0.r * b0.u - 1 = blockX b0 := rfl
  rw [hx_eq] at hprod
  have hlt : (2 * D + 2) ^ contractiveBlockCount (b0 :: bs) * 2 ^ expSumR (b0 :: bs) <
      (2 * D + 1) ^ contractiveBlockCount (b0 :: bs) * 3 ^ expSumR (b0 :: bs) :=
    Nat.lt_of_mul_lt_mul_right hprod
  have hSexp_pos : 1 ≤ expSumR (b0 :: bs) := by
    rcases Nat.eq_zero_or_pos (expSumR (b0 :: bs)) with h0 | hposS
    · exfalso
      rw [h0, Nat.pow_zero, Nat.mul_one, Nat.mul_one] at hlt
      have hle := Nat.pow_le_pow_left (by omega : 2 * D + 1 ≤ 2 * D + 2)
        (contractiveBlockCount (b0 :: bs))
      omega
    · exact hposS
  have hPexp_pos : 1 ≤ expansiveBlockCount (b0 :: bs) := by
    rcases Nat.eq_zero_or_pos (expansiveBlockCount (b0 :: bs)) with h0 | hposP
    · exfalso
      have hzero : ∀ l : List Block, expansiveBlockCount l = 0 → expSumR l = 0 := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons x xs ihx =>
          intro hz
          simp only [expansiveBlockCount] at hz
          simp only [expSumR]
          by_cases hx : 2 ^ (x.r + x.e) < 3 ^ x.r
          · simp only [hx, ↓reduceIte] at hz; omega
          · simp only [hx, ↓reduceIte] at hz ⊢
            exact Nat.zero_add _ ▸ ihx (by omega)
      have := hzero (b0 :: bs) h0
      omega
    · exact hposP
  have hcon_lt : contractiveBlockCount (b0 :: bs) < (2 * D + 1) * expSumR (b0 :: bs) := by
    let a := 2 * D + 1
    let C := contractiveBlockCount (b0 :: bs)
    let S := expSumR (b0 :: bs)
    rcases Nat.lt_or_ge C (a * S) with hok | hge
    · exact hok
    · exfalso
      have hbern : 2 * a ^ a ≤ (a + 1) ^ a := pow_succ_ge_two_mul_pow (by omega : 1 ≤ a)
      have hpowS : 2 ^ S * a ^ (a * S) ≤ (a + 1) ^ (a * S) := by
        have h1 := Nat.pow_le_pow_left hbern S
        rw [Nat.mul_pow 2 (a ^ a) S, ← Nat.pow_mul a a S, ← Nat.pow_mul (a + 1) a S] at h1
        exact h1
      have hrem_le : a ^ (C - a * S) ≤ (a + 1) ^ (C - a * S) :=
        Nat.pow_le_pow_left (by omega : a ≤ a + 1) (C - a * S)
      have hsplit : a * S + (C - a * S) = C := by omega
      have h2C : 2 ^ S * a ^ C ≤ (a + 1) ^ C := by
        have hm := Nat.mul_le_mul hpowS hrem_le
        have hL : 2 ^ S * a ^ (a * S) * a ^ (C - a * S) = 2 ^ S * a ^ C := by
          rw [Nat.mul_assoc, ← Nat.pow_add a, hsplit]
        have hR : (a + 1) ^ (a * S) * (a + 1) ^ (C - a * S) = (a + 1) ^ C := by
          rw [← Nat.pow_add (a + 1), hsplit]
        rw [hL, hR] at hm
        exact hm
      have h4C : 4 ^ S * a ^ C ≤ (a + 1) ^ C * 2 ^ S := by
        have hm := Nat.mul_le_mul_right (2 ^ S) h2C
        have h4 : 4 ^ S = 2 ^ S * 2 ^ S := by
          have : (4 : Nat) = 2 * 2 := rfl
          rw [this, Nat.mul_pow]
        have hL : 2 ^ S * a ^ C * 2 ^ S = 4 ^ S * a ^ C := by rw [h4]; ac_rfl
        rwa [hL] at hm
      have h34 : 3 ^ S ≤ 4 ^ S := Nat.pow_le_pow_left (by decide : 3 ≤ 4) S
      have h3le4 : a ^ C * 3 ^ S ≤ 4 ^ S * a ^ C := by
        rw [Nat.mul_comm (4 ^ S) (a ^ C)]
        exact Nat.mul_le_mul_left (a ^ C) h34
      have ha1 : a + 1 = 2 * D + 2 := rfl
      rw [ha1] at h4C
      have hcontra : a ^ C * 3 ^ S < a ^ C * 3 ^ S :=
        Nat.lt_of_le_of_lt (Nat.le_trans h3le4 h4C) hlt
      exact Nat.lt_irrefl _ hcontra
  have hlen_le : (b0 :: bs).length ≤ (2 * D + 2) * expSumR (b0 :: bs) := by
    have hsum := contractiveBlockCount_add_expansiveBlockCount (b0 :: bs) (fun b hb => (hpos b hb).1)
    have hp_le := expansiveBlockCount_le_expSumR (b0 :: bs) (fun b hb => (hpos b hb).1)
    have hsp : (2 * D + 2) * expSumR (b0 :: bs) =
        (2 * D + 1) * expSumR (b0 :: bs) + expSumR (b0 :: bs) := by
      have : 2 * D + 2 = (2 * D + 1) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    omega
  have hS_le : sumR (b0 :: bs) ≤ (2 * D + 2) * expSumR (b0 :: bs) * R_max :=
    Nat.le_trans (sumR_le_len_mul_max_r24 R_max (b0 :: bs) hrmax)
      (Nat.mul_le_mul_right R_max hlen_le)
  have hR_pos : 1 ≤ R_max := by
    have hx0_pos : 1 ≤ blockX b0 := by omega
    have hL1 := (pow2_len2_bounds hx0_pos).1
    dsimp only [R_max]; omega
  have hlen_le_S : (b0 :: bs).length ≤ (2 * D + 2) * expSumR (b0 :: bs) * R_max :=
    Nat.le_trans hlen_le (Nat.le_mul_of_pos_right _ hR_pos)
  have hk_lt := cycle_sumRE_lt_two_sumR_add_len b0 bs hpos hcyc
  have hk_le : sumRE (b0 :: bs) ≤ 3 * (2 * D + 2) * expSumR (b0 :: bs) * R_max := by
    have h3 : 3 * (2 * D + 2) * expSumR (b0 :: bs) * R_max =
        2 * ((2 * D + 2) * expSumR (b0 :: bs) * R_max) +
          (2 * D + 2) * expSumR (b0 :: bs) * R_max := by
      have : 3 * (2 * D + 2) = 2 * (2 * D + 2) + (2 * D + 2) := by omega
      rw [this, Nat.add_mul, Nat.add_mul]
      have ha : 2 * (2 * D + 2) * expSumR (b0 :: bs) * R_max =
          2 * ((2 * D + 2) * expSumR (b0 :: bs) * R_max) := by ac_rfl
      rw [ha]
    omega
  exact ⟨hSexp_pos, hPexp_pos, hcon_lt, hlen_le, hS_le, hk_le⟩

/-! ## 第四节：万能多项式主不等式与五大旗舰定理 -/

/-- **4a. 万能主不等式（零冷度假设、零尾块限制、零块数限制、覆盖一切闭合循环！）**：
    在 Rhin 1987 已严谨证明的条件 `Log23IrrationalityMeasure A C₁`（可取 `A = 14, C₁ = 458`）下，
    显式存在仅依赖 `(A, C₁)` 的常数 `C_master`（`1 ≤ C_master`），使**一切**闭合 Collatz 循环
    （旋转至极小块起点 `blockX b0`）均满足：
      `blockX b0 ≤ C_master * (expSumR (b0 :: bs) + len2 (blockX b0)) ^ (A ^ 2 + 3 * A + 1)`！ -/
theorem cycle_xmin_poly_bound_in_expSumR_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ C_master : Nat, 1 ≤ C_master ∧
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
  refine ⟨C_master, by dsimp only [C_master]; omega, ?_⟩
  intro b0 bs hpos hcyc hmin
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := by
    dsimp only [blockX]
    have h2p : 2 ≤ 2 ^ b0.r := by
      have : 2 ^ 1 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb0.1
      simpa using this
    have hm : 2 * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul h2p hb0.2.2
    omega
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
    have hD1_le : D + 1 ≤ 2 * K_D * R ^ A := by
      have h1 : 1 ≤ D := by dsimp only [D]; omega
      have h2 : D + 1 ≤ 2 * D := by omega
      have h3 := Nat.mul_le_mul_left 2 hD_le
      have ha : 2 * (K_D * R ^ A) = 2 * K_D * R ^ A := by ac_rfl
      omega
    have hprod_term : (D + 1) * expansiveBlockCount (b0 :: bs) * (1 + C₁ * (sumRE (b0 :: bs)) ^ A) ≤
        2 * K_D * (1 + C₁) * K_k ^ A * R ^ (A ^ 2 + 3 * A + 1) := by
      have h1 : (D + 1) * expansiveBlockCount (b0 :: bs) ≤ 2 * K_D * R ^ A * R :=
        Nat.mul_le_mul hD1_le hp_le_R
      have h2 := Nat.mul_le_mul h1 hterm1
      have hExp_eq : A + 1 + A * (A + 2) = A ^ 2 + 3 * A + 1 := by
        rw [Nat.pow_two, Nat.mul_add]
        have h3A : 3 * A = A + A * 2 := by omega
        omega
      have hR_comb : R ^ A * R * R ^ (A * (A + 2)) = R ^ (A ^ 2 + 3 * A + 1) := by
        rw [← Nat.pow_succ R A, ← Nat.pow_add R (A + 1) (A * (A + 2)), hExp_eq]
      have hEq : 2 * K_D * R ^ A * R * ((1 + C₁) * K_k ^ A * R ^ (A * (A + 2))) =
          2 * K_D * (1 + C₁) * K_k ^ A * R ^ (A ^ 2 + 3 * A + 1) := by
        calc
          2 * K_D * R ^ A * R * ((1 + C₁) * K_k ^ A * R ^ (A * (A + 2)))
              = 2 * K_D * (1 + C₁) * K_k ^ A * (R ^ A * R * R ^ (A * (A + 2))) := by ac_rfl
          _ = 2 * K_D * (1 + C₁) * K_k ^ A * R ^ (A ^ 2 + 3 * A + 1) := by rw [hR_comb]
      rwa [hEq] at h2
    have hD_term : D ≤ 2 * K_D * R ^ (A ^ 2 + 3 * A + 1) := by
      have h1 : D ≤ 2 * K_D * R ^ A := by
        have h2 : K_D * R ^ A ≤ 2 * K_D * R ^ A := by
          have : K_D ≤ 2 * K_D := by omega
          exact Nat.mul_le_mul_right _ this
        exact Nat.le_trans hD_le h2
      exact Nat.le_trans h1 (Nat.mul_le_mul_left (2 * K_D) hRA_le_E)
    have hCsp : C_master * R ^ (A ^ 2 + 3 * A + 1) =
        2 * K_D * R ^ (A ^ 2 + 3 * A + 1) +
          2 * K_D * (1 + C₁) * K_k ^ A * R ^ (A ^ 2 + 3 * A + 1) := by
      dsimp only [C_master]
      rw [Nat.add_mul]
    exact Nat.le_trans hbak (by rw [hCsp]; exact Nat.add_le_add hD_term hprod_term)

private def removeVal (v : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => if a = v then removeVal v as else a :: removeVal v as

private theorem mem_removeVal {v x : Nat} :
    ∀ {xs : List Nat}, x ∈ removeVal v xs → x ∈ xs ∧ x ≠ v := by
  intro xs
  induction xs with
  | nil => intro h; cases h
  | cons a as ih =>
    intro h
    simp only [removeVal] at h
    by_cases ha : a = v
    · simp only [ha, ↓reduceIte] at h
      have hr := ih h
      exact ⟨List.mem_cons_of_mem _ hr.1, hr.2⟩
    · simp only [ha, ↓reduceIte] at h
      cases h with
      | head => exact ⟨List.mem_cons_self _ _, ha⟩
      | tail _ hmem =>
        have hr := ih hmem
        exact ⟨List.mem_cons_of_mem _ hr.1, hr.2⟩

private theorem removeVal_eq_self {v : Nat} :
    ∀ {xs : List Nat}, (∀ x ∈ xs, x ≠ v) → removeVal v xs = xs := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons a as ih =>
    intro hall
    have ha : a ≠ v := hall a (List.mem_cons_self _ _)
    simp only [removeVal, ha, ↓reduceIte]
    rw [ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

/-- 辅助（纯 `Init` 鸽笼原理）：若无重复自然数列表的所有元素严格小于 `N`，则列表长度 `≤ N`。 -/
private theorem pairwise_ne_length_le_of_lt :
    ∀ (N : Nat) (l : List Nat),
      l.Pairwise (· ≠ ·) → (∀ x ∈ l, x < N) → l.length ≤ N := by
  intro N
  induction N with
  | zero =>
    intro l _ hlt
    cases l with
    | nil => exact Nat.le_refl 0
    | cons x _ =>
      have := hlt x (List.mem_cons_self _ _)
      omega
  | succ N ih =>
    intro l hpw hlt
    have hrem_pw : ∀ (xs : List Nat), xs.Pairwise (· ≠ ·) →
        (removeVal N xs).Pairwise (· ≠ ·) := by
      intro xs hp
      induction xs with
      | nil => exact List.Pairwise.nil
      | cons a as iha =>
        cases hp with
        | cons hhead htail =>
          simp only [removeVal]
          by_cases ha : a = N
          · simp only [ha, ↓reduceIte]; exact iha htail
          · simp only [ha, ↓reduceIte]
            refine List.Pairwise.cons ?_ (iha htail)
            intro y hy
            exact hhead y (mem_removeVal hy).1
    have hrem_len : ∀ (xs : List Nat), xs.Pairwise (· ≠ ·) →
        xs.length ≤ (removeVal N xs).length + 1 := by
      intro xs hp
      induction xs with
      | nil => simp [removeVal]
      | cons a as iha =>
        cases hp with
        | cons hhead htail =>
          simp only [removeVal, List.length_cons]
          by_cases ha : a = N
          · simp only [ha, ↓reduceIte]
            rw [removeVal_eq_self (fun y hy => by have := hhead y hy; omega)]
            exact Nat.le_refl _
          · simp only [ha, ↓reduceIte, List.length_cons]
            have := iha htail
            omega
    have hlt' : ∀ x ∈ removeVal N l, x < N := by
      intro x hx
      have hm := mem_removeVal hx
      have hxl := hlt x hm.1
      omega
    have hrec := ih (removeVal N l) (hrem_pw l hpw) hlt'
    have hlen := hrem_len l hpw
    omega

/-- **4b. 旗舰定理 1：任意固定扩张块数 `P` 的 `P`-峰循环构造性完全有限性主定理**：
    在 Rhin 1987 `Log23IrrationalityMeasure A C₁` 下，对**任意固定 `P : Nat`**，
    显式存在 `L₀`，使**一切**含至多 `P` 个斜率扩张块、其余为任意多个任意 `(r_t, e_t)` 斜率收缩块的闭合循环
    （**零 `c`-冷假设、零尾块 `b.r` 限制、任意总块数 `m ≥ 1`**）均满足：
    1. `len2 (blockX b0) < L₀` 且 `blockX b0 < 2 ^ L₀`；
    2. `expSumR (b0 :: bs) ≤ 2 ^ P * L₀`；
    3. 全循环每个块均受限：`∀ b ∈ b0 :: bs, b.r ≤ 2 ^ P * L₀ ∧ blockX b < 2 ^ (2 ^ P * L₀)`；
    4. 且若循环为简单循环（块起点互异 `((b0 :: bs).map blockX).Pairwise (· ≠ ·)`），
       则总块数 `m ≤ 2 ^ (2 ^ P * L₀)`、总奇数步 `S ≤ 2 ^ (2 ^ P * L₀) * (2 ^ P * L₀)`、
       总步数 `k ≤ 3 * 2 ^ (2 ^ P * L₀) * (2 ^ P * L₀)` 全显式有限！ -/
theorem bounded_exp_block_cycles_finite_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (P : Nat) :
    ∃ L₀ : Nat, ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
      expansiveBlockCount (b0 :: bs) ≤ P →
      len2 (blockX b0) < L₀ ∧
        blockX b0 < 2 ^ L₀ ∧
        expSumR (b0 :: bs) ≤ 2 ^ P * L₀ ∧
        (∀ b ∈ b0 :: bs, b.r ≤ 2 ^ P * L₀ ∧ blockX b < 2 ^ (2 ^ P * L₀)) ∧
        (((b0 :: bs).map blockX).Pairwise (· ≠ ·) →
          (b0 :: bs).length ≤ 2 ^ (2 ^ P * L₀) ∧
          sumR (b0 :: bs) ≤ 2 ^ (2 ^ P * L₀) * (2 ^ P * L₀) ∧
          sumRE (b0 :: bs) ≤ 3 * 2 ^ (2 ^ P * L₀) * (2 ^ P * L₀)) := by
  rcases cycle_xmin_poly_bound_in_expSumR_of_log23 hlog with ⟨C_master, _, hmaster⟩
  let E := A ^ 2 + 3 * A + 1
  rcases exists_pow2_gt_mul_pow E (C_master * (2 ^ P) ^ E) with ⟨L₁, hL₁⟩
  let L₀ := L₁ + 1
  refine ⟨L₀, ?_⟩
  intro b0 bs hpos hcyc hmin hP
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := by
    dsimp only [blockX]
    have h2p : 2 ≤ 2 ^ b0.r := by
      have : 2 ^ 1 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb0.1
      simpa using this
    have hm : 2 * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul h2p hb0.2.2
    omega
  let L := len2 (blockX b0)
  have hL_bds := pow2_len2_bounds hx0_pos
  have hL1 : 1 ≤ L := hL_bds.1
  have hR_le : expSumR (b0 :: bs) + L ≤ 2 ^ P * L := by
    have h1 := cycle_expSumR_add_len2_le_pow2_expCount_mul_len2 b0 bs hpos hcyc
    have h2 : 2 ^ expansiveBlockCount (b0 :: bs) ≤ 2 ^ P :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hP
    exact Nat.le_trans h1 (Nat.mul_le_mul_right L h2)
  have hx_poly : blockX b0 ≤ C_master * (2 ^ P) ^ E * L ^ E := by
    have hm := hmaster b0 bs hpos hcyc hmin
    have hpow := Nat.pow_le_pow_left hR_le E
    rw [Nat.mul_pow (2 ^ P) L E] at hpow
    have hmul := Nat.mul_le_mul_left C_master hpow
    have ha : C_master * ((2 ^ P) ^ E * L ^ E) = C_master * (2 ^ P) ^ E * L ^ E := by ac_rfl
    rw [ha] at hmul
    exact Nat.le_trans hm hmul
  have hL_lt : L < L₀ := by
    rcases Nat.lt_or_ge L L₁ with hlt | hge
    · dsimp only [L₀]; omega
    · exfalso
      have hgt := hL₁ L hge
      have h2L : 2 ^ (L - 1) ≤ blockX b0 := hL_bds.2.1
      omega
  have hx_lt : blockX b0 < 2 ^ L₀ := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hL_lt)
    exact Nat.lt_of_lt_of_le hL_bds.2.2 hpow
  have hR_le_L0 : expSumR (b0 :: bs) + L ≤ 2 ^ P * L₀ :=
    Nat.le_trans hR_le (Nat.mul_le_mul_left (2 ^ P) (Nat.le_of_lt hL_lt))
  have hall_rx := cycle_every_block_r_and_x_bound b0 bs hpos hcyc
  have hall_bnd : ∀ b ∈ b0 :: bs, b.r ≤ 2 ^ P * L₀ ∧ blockX b < 2 ^ (2 ^ P * L₀) := by
    intro b hb
    have h := hall_rx b hb
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hR_le_L0
    exact ⟨Nat.le_trans h.1 hR_le_L0, Nat.lt_of_lt_of_le h.2 hpow⟩
  refine ⟨hL_lt, hx_lt, by omega, hall_bnd, ?_⟩
  intro hpw
  have hlt_map : ∀ x ∈ (b0 :: bs).map blockX, x < 2 ^ (2 ^ P * L₀) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    exact (hall_bnd b hb).2
  have hlen_le : (b0 :: bs).length ≤ 2 ^ (2 ^ P * L₀) := by
    have h := pairwise_ne_length_le_of_lt (2 ^ (2 ^ P * L₀)) ((b0 :: bs).map blockX) hpw hlt_map
    simpa [List.length_map] using h
  have hS_le : sumR (b0 :: bs) ≤ 2 ^ (2 ^ P * L₀) * (2 ^ P * L₀) :=
    Nat.le_trans (sumR_le_len_mul_max_r24 (2 ^ P * L₀) (b0 :: bs) (fun b hb => (hall_bnd b hb).1))
      (Nat.mul_le_mul_right _ hlen_le)
  have hk_lt := cycle_sumRE_lt_two_sumR_add_len b0 bs hpos hcyc
  have hPL0_pos : 1 ≤ 2 ^ P * L₀ := Nat.mul_pos (Nat.pow_pos (by decide)) (by dsimp only [L₀]; omega)
  have hlen_le_S : (b0 :: bs).length ≤ 2 ^ (2 ^ P * L₀) * (2 ^ P * L₀) :=
    Nat.le_trans hlen_le (Nat.le_mul_of_pos_right _ hPL0_pos)
  have hk_le : sumRE (b0 :: bs) ≤ 3 * 2 ^ (2 ^ P * L₀) * (2 ^ P * L₀) := by
    have h3 : 3 * 2 ^ (2 ^ P * L₀) * (2 ^ P * L₀) =
        2 * (2 ^ (2 ^ P * L₀) * (2 ^ P * L₀)) + 2 ^ (2 ^ P * L₀) * (2 ^ P * L₀) := by
      have : 3 * 2 ^ (2 ^ P * L₀) = 2 * 2 ^ (2 ^ P * L₀) + 2 ^ (2 ^ P * L₀) := by omega
      rw [this, Nat.add_mul]; ac_rfl
    omega
  exact ⟨hlen_le, hS_le, hk_le⟩

/-- **4c. 旗舰定理 2：真单峰循环完全有限性主定理（零 `b.r` 限制、零 `c`-冷限制、零 `hmin` 假设！）**：
    在 Rhin 1987 `Log23IrrationalityMeasure A C₁` 下，对**一切**任意块数 `m ≥ 1`、
    尾链全部为任意斜率收缩块（`∀ b ∈ bs, 3 ^ b.r < 2 ^ (b.r + b.e)`，允许包含任意锋利的
    `log₂ 3` 连分数收缩块如 `(29, 17)`, `(41, 24)`, `(53, 31)`, ...！）的闭合循环，
    显式存在常数 `L₀`，同时锁死 `len2 (blockX b0) < L₀`、`blockX b0 < 2 ^ L₀`、
    每块 `b.r ≤ 2 * L₀`、`blockX b < 2 ^ (2 * L₀)`，并对简单循环锁死 `m, sumR, sumRE`！ -/
theorem true_unimodal_cycles_finite_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ L₀ : Nat, ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      (∀ b ∈ bs, 3 ^ b.r < 2 ^ (b.r + b.e)) →
      len2 (blockX b0) < L₀ ∧
        blockX b0 < 2 ^ L₀ ∧
        (∀ b ∈ b0 :: bs, b.r ≤ 2 * L₀ ∧ blockX b < 2 ^ (2 * L₀)) ∧
        (((b0 :: bs).map blockX).Pairwise (· ≠ ·) →
          (b0 :: bs).length ≤ 2 ^ (2 * L₀) ∧
          sumR (b0 :: bs) ≤ 2 ^ (2 * L₀) * (2 * L₀) ∧
          sumRE (b0 :: bs) ≤ 3 * 2 ^ (2 * L₀) * (2 * L₀)) := by
  rcases bounded_exp_block_cycles_finite_of_log23 hlog 1 with ⟨L₀, hL₀⟩
  refine ⟨L₀, ?_⟩
  intro b0 bs hpos hcyc htail_contr
  have hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b :=
    single_expansive_block_min_at_head b0 bs hpos hcyc htail_contr
  have htail_exp0 : expansiveBlockCount bs = 0 := by
    have haux : ∀ l : List Block, (∀ b ∈ l, 3 ^ b.r < 2 ^ (b.r + b.e)) →
        expansiveBlockCount l = 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x xs ihx =>
        intro hall
        have hx := hall x (List.mem_cons_self _ _)
        have hnot : ¬ (2 ^ (x.r + x.e) < 3 ^ x.r) := by omega
        simp only [expansiveBlockCount, hnot, ↓reduceIte, Nat.zero_add]
        exact ihx (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    exact haux bs htail_contr
  have hP1 : expansiveBlockCount (b0 :: bs) ≤ 1 := by
    simp only [expansiveBlockCount, htail_exp0, Nat.add_zero]
    by_cases h0 : 2 ^ (b0.r + b0.e) < 3 ^ b0.r <;> simp only [h0, ↓reduceIte] <;> omega
  have hres := hL₀ b0 bs hpos hcyc hmin hP1
  rw [Nat.pow_one] at hres
  exact ⟨hres.1, hres.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

/-- **4d. 旗舰定理 3：一般非平凡循环的幂律扩张游程下界主定理**：
    在 Rhin 1987 `Log23IrrationalityMeasure A C₁`（`A = 14 ⇒ A² + 3A + 1 = 239`）下，
    显式存在仅依赖 `(A, C₁)` 的常数 `L₀, C_pow`，使**一切**满足 `L₀ ≤ len2 (blockX b0)` 的闭合循环
    （任意块数 `m`、任意扩张块数 `P`、任意 `(r_t, e_t)`）均被迫满足：
      `blockX b0 ≤ C_pow * (expSumR (b0 :: bs)) ^ (A ^ 2 + 3 * A + 1)`！
    （即扩张游程总和必须按 `x_min` 的正幂增长：`S_exp ≥ c₀ * x_min^(1 / (A² + 3A + 1))`！） -/
theorem cycle_expSumR_power_law_lower_bound_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ L₀ C_pow : Nat, 1 ≤ C_pow ∧
      ∀ (b0 : Block) (bs : List Block),
        (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
        ValidChain (b0 :: bs) b0.r b0.u →
        (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
        L₀ ≤ len2 (blockX b0) →
        blockX b0 ≤ C_pow * (expSumR (b0 :: bs)) ^ (A ^ 2 + 3 * A + 1) := by
  rcases cycle_xmin_poly_bound_in_expSumR_of_log23 hlog with ⟨C_master, hC1, hmaster⟩
  let E := A ^ 2 + 3 * A + 1
  let C_pow := C_master * 2 ^ E
  rcases exists_pow2_gt_mul_pow E C_pow with ⟨L₀, hL₀⟩
  refine ⟨L₀, C_pow, Nat.mul_pos hC1 (Nat.pow_pos (by decide)), ?_⟩
  intro b0 bs hpos hcyc hmin hL_ge
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := by
    dsimp only [blockX]
    have h2p : 2 ≤ 2 ^ b0.r := by
      have : 2 ^ 1 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb0.1
      simpa using this
    have hm : 2 * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul h2p hb0.2.2
    omega
  let L := len2 (blockX b0)
  have hL_bds := pow2_len2_bounds hx0_pos
  have hm := hmaster b0 bs hpos hcyc hmin
  have hL_le_Sexp : L ≤ expSumR (b0 :: bs) := by
    rcases Nat.lt_or_ge (expSumR (b0 :: bs)) L with hlt | hge
    · exfalso
      have hsum : expSumR (b0 :: bs) + L ≤ 2 * L := by omega
      have hpow := Nat.pow_le_pow_left hsum E
      rw [Nat.mul_pow 2 L E] at hpow
      have hmul := Nat.mul_le_mul_left C_master hpow
      have ha : C_master * (2 ^ E * L ^ E) = C_pow * L ^ E := by dsimp only [C_pow]; ac_rfl
      rw [ha] at hmul
      have hgt := hL₀ L hL_ge
      have h2L : 2 ^ (L - 1) ≤ blockX b0 := hL_bds.2.1
      have hchain : 2 ^ (L - 1) ≤ C_pow * L ^ E := Nat.le_trans h2L (Nat.le_trans hm hmul)
      omega
    · exact hge
  have hsum_le : expSumR (b0 :: bs) + L ≤ 2 * expSumR (b0 :: bs) := by omega
  have hpow := Nat.pow_le_pow_left hsum_le E
  rw [Nat.mul_pow 2 (expSumR (b0 :: bs)) E] at hpow
  have hmul := Nat.mul_le_mul_left C_master hpow
  have ha : C_master * (2 ^ E * (expSumR (b0 :: bs)) ^ E) =
      C_pow * (expSumR (b0 :: bs)) ^ E := by dsimp only [C_pow]; ac_rfl
  rw [ha] at hmul
  exact Nat.le_trans hm hmul

/-- **4e. 旗舰定理 4：一般非平凡循环的对数线性扩张峰值个数下界主定理**：
    在 Rhin 1987 `Log23IrrationalityMeasure A C₁`（`A = 14 ⇒ A² + 3A + 2 = 240`）下，
    显式存在仅依赖 `(A, C₁)` 的阈值 `L₁`，使**一切**满足 `L₁ ≤ len2 (blockX b0)` 的闭合循环均被迫满足：
      `len2 (blockX b0) ≤ (A ^ 2 + 3 * A + 2) * expansiveBlockCount (b0 :: bs)`！
    （即任何高极小值循环必含至少 `Ω(log₂ x_min)` 个不同的斜率扩张峰！） -/
theorem cycle_expBlockCount_linear_in_len2_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ L₁ : Nat, ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
      L₁ ≤ len2 (blockX b0) →
      len2 (blockX b0) ≤ (A ^ 2 + 3 * A + 2) * expansiveBlockCount (b0 :: bs) := by
  rcases cycle_xmin_poly_bound_in_expSumR_of_log23 hlog with ⟨C_master, _, hmaster⟩
  let E := A ^ 2 + 3 * A + 1
  rcases exists_pow2_gt_mul_pow (E * (E + 1)) (C_master ^ (E + 1)) with ⟨L₁, hL₁⟩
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
  let L := len2 (blockX b0)
  let P := expansiveBlockCount (b0 :: bs)
  have hL_bds := pow2_len2_bounds hx0_pos
  have hE1 : A ^ 2 + 3 * A + 2 = E + 1 := rfl
  rw [hE1]
  rcases Nat.lt_or_ge ((E + 1) * P) L with hlt | hge
  · exfalso
    have hP_le : (E + 1) * P ≤ L - 1 := by omega
    have hR_le : expSumR (b0 :: bs) + L ≤ 2 ^ P * L :=
      cycle_expSumR_add_len2_le_pow2_expCount_mul_len2 b0 bs hpos hcyc
    have hm := hmaster b0 bs hpos hcyc hmin
    have h2L : 2 ^ (L - 1) ≤ blockX b0 := hL_bds.2.1
    have hstep1 : 2 ^ (L - 1) ≤ C_master * L ^ E * 2 ^ (E * P) := by
      have hpow := Nat.pow_le_pow_left hR_le E
      rw [Nat.mul_pow (2 ^ P) L E, ← Nat.pow_mul 2 P E, Nat.mul_comm P E] at hpow
      have hmul := Nat.mul_le_mul_left C_master hpow
      have ha : C_master * (2 ^ (E * P) * L ^ E) = C_master * L ^ E * 2 ^ (E * P) := by ac_rfl
      rw [ha] at hmul
      exact Nat.le_trans h2L (Nat.le_trans hm hmul)
    -- 两边同取 (E + 1) 次幂，消去 2^(E * (L - 1))，零除法！
    have hpowE1 := Nat.pow_le_pow_left hstep1 (E + 1)
    rw [← Nat.pow_mul 2 (L - 1) (E + 1), Nat.mul_pow (C_master * L ^ E) (2 ^ (E * P)) (E + 1),
      Nat.mul_pow C_master (L ^ E) (E + 1), ← Nat.pow_mul L E (E + 1),
      ← Nat.pow_mul 2 (E * P) (E + 1)] at hpowE1
    have hEP_le : E * P * (E + 1) ≤ E * (L - 1) := by
      have h1 : E * P * (E + 1) = E * ((E + 1) * P) := by ac_rfl
      rw [h1]
      exact Nat.mul_le_mul_left E hP_le
    have h2EP_le : 2 ^ (E * P * (E + 1)) ≤ 2 ^ (E * (L - 1)) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hEP_le
    have hL_split : (L - 1) * (E + 1) = (L - 1) + E * (L - 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (L - 1) E]; omega
    rw [hL_split, Nat.pow_add 2 (L - 1) (E * (L - 1))] at hpowE1
    have hcomb : 2 ^ (L - 1) * 2 ^ (E * (L - 1)) ≤
        C_master ^ (E + 1) * L ^ (E * (E + 1)) * 2 ^ (E * (L - 1)) :=
      Nat.le_trans hpowE1 (Nat.mul_le_mul_left _ h2EP_le)
    have hcancel : 2 ^ (L - 1) ≤ C_master ^ (E + 1) * L ^ (E * (E + 1)) := by
      rw [Nat.mul_comm (2 ^ (L - 1)), Nat.mul_comm (C_master ^ (E + 1) * L ^ (E * (E + 1)))] at hcomb
      exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))
    have hgt := hL₁ L hL_ge
    omega
  · exact hge

/-- **4f. 旗舰定理 5：任意多对数扩张游程（`expSumR ≤ λ * L^d`）循环完全有限性主定理**：
    在 Rhin 1987 `Log23IrrationalityMeasure A C₁` 下，对任意次数 `d : Nat` 与倍数 `λ ≥ 1`，
    全部满足 `expSumR (b0 :: bs) ≤ λ * (len2 (blockX b0)) ^ d` 的闭合循环
    （零 `c`-冷限制、零尾块限制）均显式有限！ -/
theorem cycle_poly_log_expSumR_finite_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (d lam : Nat) :
    ∃ L₀ : Nat, ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
      expSumR (b0 :: bs) ≤ lam * (len2 (blockX b0)) ^ d →
      len2 (blockX b0) < L₀ ∧
        blockX b0 < 2 ^ L₀ ∧
        (∀ b ∈ b0 :: bs, b.r ≤ (lam + 1) * L₀ ^ (d + 1) ∧ blockX b < 2 ^ ((lam + 1) * L₀ ^ (d + 1))) := by
  rcases cycle_xmin_poly_bound_in_expSumR_of_log23 hlog with ⟨C_master, _, hmaster⟩
  let E := A ^ 2 + 3 * A + 1
  rcases exists_pow2_gt_mul_pow ((d + 1) * E) (C_master * (lam + 1) ^ E) with ⟨L₁, hL₁⟩
  let L₀ := L₁ + 1
  refine ⟨L₀, ?_⟩
  intro b0 bs hpos hcyc hmin hpoly_exp
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := by
    dsimp only [blockX]
    have h2p : 2 ≤ 2 ^ b0.r := by
      have : 2 ^ 1 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb0.1
      simpa using this
    have hm : 2 * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul h2p hb0.2.2
    omega
  let L := len2 (blockX b0)
  have hL_bds := pow2_len2_bounds hx0_pos
  have hL1 : 1 ≤ L := hL_bds.1
  have hLd_le : L ^ d ≤ L ^ (d + 1) := Nat.pow_le_pow_right hL1 (by omega)
  have hL_le_d1 : L ≤ L ^ (d + 1) := by
    have : L ^ 1 ≤ L ^ (d + 1) := Nat.pow_le_pow_right hL1 (by omega)
    simpa using this
  have hR_le : expSumR (b0 :: bs) + L ≤ (lam + 1) * L ^ (d + 1) := by
    have hpe : expSumR (b0 :: bs) ≤ lam * L ^ d := hpoly_exp
    have h1 : lam * L ^ d ≤ lam * L ^ (d + 1) := Nat.mul_le_mul_left lam hLd_le
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hx_poly : blockX b0 ≤ C_master * (lam + 1) ^ E * L ^ ((d + 1) * E) := by
    have hm := hmaster b0 bs hpos hcyc hmin
    have hpow := Nat.pow_le_pow_left hR_le E
    rw [Nat.mul_pow (lam + 1) (L ^ (d + 1)) E, ← Nat.pow_mul L (d + 1) E] at hpow
    have hmul := Nat.mul_le_mul_left C_master hpow
    have ha : C_master * ((lam + 1) ^ E * L ^ ((d + 1) * E)) =
        C_master * (lam + 1) ^ E * L ^ ((d + 1) * E) := by ac_rfl
    rw [ha] at hmul
    exact Nat.le_trans hm hmul
  have hL_lt : L < L₀ := by
    rcases Nat.lt_or_ge L L₁ with hlt | hge
    · dsimp only [L₀]; omega
    · exfalso
      have hgt := hL₁ L hge
      have h2L : 2 ^ (L - 1) ≤ blockX b0 := hL_bds.2.1
      omega
  have hx_lt : blockX b0 < 2 ^ L₀ := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hL_lt)
    exact Nat.lt_of_lt_of_le hL_bds.2.2 hpow
  have hR_le_L0 : expSumR (b0 :: bs) + L ≤ (lam + 1) * L₀ ^ (d + 1) :=
    Nat.le_trans hR_le (Nat.mul_le_mul_left (lam + 1) (Nat.pow_le_pow_left (Nat.le_of_lt hL_lt) (d + 1)))
  have hall_rx := cycle_every_block_r_and_x_bound b0 bs hpos hcyc
  refine ⟨hL_lt, hx_lt, ?_⟩
  intro b hb
  have h := hall_rx b hb
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hR_le_L0
  exact ⟨Nat.le_trans h.1 hR_le_L0, Nat.lt_of_lt_of_le h.2 hpow⟩

end CollatzResearch
