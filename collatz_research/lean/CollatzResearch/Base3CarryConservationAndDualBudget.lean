import CollatzResearch.TrueUnimodalAndMultiModalFiniteness

/-!
# Round 24（无条件三进制进位与双进制耦合）：两步三进制溢出强制律、精确循环 `k ≤ 2*S`、残数紧进位界与发散尾双进制同步预算

本模块完全在纯 Lean 4 内核（仅依赖 `Init`，零 Mathlib、零 `sorry`、零穷举、**零 Rhin、零 `PolyMinEKGrowth`**）中
建立完全无条件的三进制与双进制耦合结构定律，直接承接 `DualBaseCarryAndConstantRPullback.lean` 与
`ConstantRPullbackTowerAndDivergentTail.lean`：

1. **两步三进制溢出强制律（对一切 `y ≥ 1` 无条件成立！）**：
   - `ovf3_next_eq_one_of_zero`：`ovf3 y = 0 → ovf3 (T y) = 1`（任意正整数轨道上绝不可能连续两步出现 `ovf3 = 0`！）；
   - `trajectory_k_le_two_mul_orbitOvf3Sum_add_one`：对一切 `k, n`（`1 ≤ n`），
     `k ≤ 2 * orbitOvf3Sum k n + 1`；
   - `trajectory_two_len3_add_k_le`：联立 `trajectory_len3_overflow_conservation`，对一切 `k, n ≥ 1` 无条件成立
     `2 * len3 (iterT k n) + k ≤ 2 * len3 n + 2 * oddCount k n + 1`
     （$5n+1$ 试金石检验：在 $5n+1$ 发散候选 `n = 7, k = 500` 上 `2*S - k = -16` 而 `2*(L₃(T^k) - L₃(7)) = +78`，彻底失效！）；
   - `cycle_k_le_two_mul_oddCount` 与 `cycle_sumRE_le_two_mul_sumR`：对**一切**闭合 Collatz 循环（无任何假设！），
     精确成立 **`k ≤ 2 * oddCount k n`** 与 **`sumRE (b0 :: bs) ≤ 2 * sumR (b0 :: bs)`**
     （彻底消去 Round 22 `sumRE < 2 * sumR + m` 的 `+ m` 余项，且在平凡循环 `1 → 2 → 1` 上 `2 = 2 * 1` 精确取等！）。
2. **三进制加倍进位 `τ₃` 与溢出 `ovf₃` 的精确桥接及模 3 / 模 9 残数紧下界**：
   - `len3_two_mul_add_c_le_doubleCarry3Aux`：对一切 `1 ≤ y, c ≤ 1`，精确成立
     `len3 (2 * y + c) ≤ len3 y + doubleCarry3Aux y c`；
   - `ovf3_le_doubleCarry3`：对一切 `y : Nat`，`ovf3 y ≤ doubleCarry3 y`；
   - `doubleCarry3_ge_one_add_ovf3_of_mod3_eq2`：对一切 `3 ≤ y, y % 3 = 2`（自动覆盖一切 `n ≥ 3` 奇数步到达点 `T(n)`！），
     `1 + ovf3 y ≤ doubleCarry3 y`；
   - `doubleCarry3_ge_two_add_ovf3_of_mod9`：对一切 `9 ≤ y, (y % 9 = 5 ∨ y % 9 = 8)`
     （自动覆盖一切 `n ≥ 7, n % 3 ≠ 1` 奇数步到达点 `T(n)`！），`2 + ovf3 y ≤ doubleCarry3 y`！
3. **无条件三进制数字和-长度预算与闭合循环 `3*S` / `5*S + 2*S_{≢1} + 2*E_{≡1}` 下界**：
   - `trajectory_base3_digit_length_budget`：对一切 `k, n`，
     `digitSum3 n + 2 * len3 n + 3 * oddCount k n ≤ digitSum3 (iterT k n) + 2 * len3 (iterT k n) + orbitS3Sum k n`；
   - `cycle_base3_s3_ge_three_oddCount`：对一切闭合循环，`3 * oddCount k n ≤ orbitS3Sum k n`
     （平凡循环 `1 → 2 → 1` 上 `3 = 3` 精确取等，$3n-1$ 循环 `1 → 1` 上 `3 > 1` 失效！）；
   - `orbit_all_ge7_base3_tight_budget` & `nontrivial_cycle_base3_tight_s3_bound`：
     对一切全程 `≥ 7` 的轨道段与一切非平凡循环，精确成立
     `5 * S + 2 * S_{≢1 mod 3} + 2 * E_{≡1 mod 3} ≤ orbitS3Sum` 预算！
4. **半壁 I 零乞题发散尾极小值双进制同步主定理 (`tail_minimum_dual_base_budget`)**：
   - 对一切发散尾极小值 `n₀ ≥ 2`（自动 `27 ≤ n₀`）与一切时刻 `k : Nat`，同时锁定四条无条件守恒/预算不等式
     （二进制 `2*L₂` 进位上界 + 三进制两步 `2*L₃ + k` 界 + 三进制加倍进位线性增长 `k ≤ 2 * orbitTau3Sum + 1` +
     三进制 `5*S + 2*S_{≢1} + 2*E_{≡1}` 残数紧下界）！
-/

namespace CollatzResearch

/-! ## 第一节：三进制位长幂界与两步三进制溢出强制律 -/

private theorem len3_step_r24 (n : Nat) (hn : 0 < n) :
    len3 n = 1 + len3 (n / 3) := by
  cases n with
  | zero => omega
  | succ m => rw [len3]

private theorem doubleCarry3Aux_step_r24 (n c : Nat) (hn : 0 < n) :
    doubleCarry3Aux n c =
      (2 * (n % 3) + c) / 3 + doubleCarry3Aux (n / 3) ((2 * (n % 3) + c) / 3) := by
  cases n with
  | zero => omega
  | succ m => rw [doubleCarry3Aux]

/-- **1a. 三进制位长精确幂界**：对一切 `1 ≤ n`，`1 ≤ len3 n ∧ 3 ^ (len3 n - 1) ≤ n ∧ n < 3 ^ len3 n`。 -/
theorem pow3_len3_bounds :
    ∀ {n : Nat}, 1 ≤ n → 1 ≤ len3 n ∧ 3 ^ (len3 n - 1) ≤ n ∧ n < 3 ^ len3 n := by
  have hstrong : ∀ N n, n ≤ N → 1 ≤ n →
      1 ≤ len3 n ∧ 3 ^ (len3 n - 1) ≤ n ∧ n < 3 ^ len3 n := by
    intro N
    induction N with
    | zero => intro n hN hn; omega
    | succ N ih =>
      intro n hN hn
      rw [len3_step_r24 n (by omega)]
      rcases Nat.lt_or_ge n 3 with hlt3 | hge3
      · have hdiv0 : n / 3 = 0 := by omega
        rw [hdiv0]
        simp only [len3, Nat.add_zero, Nat.sub_self, Nat.pow_zero, Nat.pow_one]
        omega
      · have hq1 : 1 ≤ n / 3 := by omega
        have hqN : n / 3 ≤ N := by omega
        have hrec := ih (n / 3) hqN hq1
        have hL1 : 1 ≤ len3 (n / 3) := hrec.1
        have hsub : 1 + len3 (n / 3) - 1 = (len3 (n / 3) - 1) + 1 := by omega
        have hadd : 1 + len3 (n / 3) = len3 (n / 3) + 1 := by omega
        refine ⟨by omega, ?_, ?_⟩
        · rw [hsub, Nat.pow_succ]
          have hmul := Nat.mul_le_mul_right 3 hrec.2.1
          omega
        · rw [hadd, Nat.pow_succ]
          have hmul : 3 * (n / 3) + 3 ≤ 3 ^ len3 (n / 3) * 3 := by
            have h1 : n / 3 + 1 ≤ 3 ^ len3 (n / 3) := hrec.2.2
            have hm := Nat.mul_le_mul_right 3 h1
            rw [Nat.add_mul, Nat.one_mul] at hm
            omega
          omega
  intro n hn
  exact hstrong n n (Nat.le_refl n) hn

/-- 辅助：`n < 3 ^ m → len3 n ≤ m`。 -/
theorem len3_le_of_lt_pow3 : ∀ {m n : Nat}, n < 3 ^ m → len3 n ≤ m := by
  intro m
  induction m with
  | zero =>
    intro n hn
    have h0 : n = 0 := by simp at hn; omega
    rw [h0]; simp [len3]
  | succ m ih =>
    intro n hn
    cases n with
    | zero => simp [len3]
    | succ n' =>
      rw [len3_step_r24 (n' + 1) (by omega)]
      rw [Nat.pow_succ] at hn
      have hq : (n' + 1) / 3 < 3 ^ m := by omega
      have hrec := ih hq
      omega

/-- **1b. 两步三进制溢出强制律（对一切 `y ≥ 1` 无条件成立！）**：
    若 `ovf3 y = 0`，则必有 `ovf3 (T y) = 1`；等价地 `1 ≤ ovf3 y + ovf3 (T y)`！ -/
theorem ovf3_next_eq_one_of_zero {y : Nat} (hy : 1 ≤ y) (h0 : ovf3 y = 0) :
    ovf3 (T y) = 1 := by
  have hb_y := pow3_len3_bounds hy
  let L := len3 y
  have hL1 : 1 ≤ L := hb_y.1
  have h2y_len : len3 (2 * y) = L := by
    have hb2 := len3_two_mul_bounds y
    unfold ovf3 at h0
    dsimp only [L]; omega
  have h2y_lt : 2 * y < 3 ^ L := by
    have hb2y := pow3_len3_bounds (by omega : 1 ≤ 2 * y)
    rw [h2y_len] at hb2y
    exact hb2y.2.2
  have hbT := len3_two_mul_bounds (T y)
  by_cases hpar : y % 2 = 0
  · -- 偶数步：2 * T y = y，且 4 * T y = 2 * y < 3 ^ L = 3 * 3^(L - 1) < 4 * 3^(L - 1) ⇒ T y < 3^(L - 1)
    have h2T : 2 * T y = y := by
      unfold T; simp only [hpar, ite_true]; omega
    have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := by
      have hs : L = (L - 1) + 1 := by omega
      conv => lhs; rw [hs, Nat.pow_succ]
      ac_rfl
    have hTy_lt : T y < 3 ^ (L - 1) := by
      have hpos : 1 ≤ 3 ^ (L - 1) := Nat.pow_pos (by decide)
      omega
    have hlenT : len3 (T y) ≤ len3 y - 1 := len3_le_of_lt_pow3 hTy_lt
    unfold ovf3 at hbT ⊢
    rw [h2T] at hbT ⊢
    omega
  · -- 奇数步：2 * T y = 3 * y + 1，故 len3 (2 * T y) = L + 1 且 4 * T y = 6 * y + 2 < 4 * 3 ^ L ⇒ T y < 3 ^ L
    have h2T : 2 * T y = 3 * y + 1 := by
      unfold T; simp only [show y % 2 ≠ 0 by omega, ite_false]; omega
    have hTy_lt : T y < 3 ^ L := by
      have hpos : 1 ≤ 3 ^ L := Nat.pow_pos (by decide)
      omega
    have hlenT : len3 (T y) ≤ len3 y := len3_le_of_lt_pow3 hTy_lt
    unfold ovf3 at hbT ⊢
    rw [h2T, len3_three_mul_add_one] at hbT ⊢
    omega

theorem ovf3_add_next_ge_one {y : Nat} (hy : 1 ≤ y) :
    1 ≤ ovf3 y + ovf3 (T y) := by
  have hb := len3_two_mul_bounds y
  rcases Nat.eq_zero_or_pos (ovf3 y) with h0 | hpos
  · have h1 := ovf3_next_eq_one_of_zero hy h0; omega
  · omega

/-! ## 第二节：普遍轨道 `k ≤ 2 * orbitOvf3Sum + 1`、`2*L₃ + k ≤ 2*L₃(n) + 2*S + 1` 与闭合循环精确 `k ≤ 2*S` -/

private theorem iterT_pos_r24 : ∀ (k n : Nat), 1 ≤ n → 1 ≤ iterT k n := by
  intro k
  induction k with
  | zero => intro n hn; exact hn
  | succ k ih =>
    intro n hn
    have hT : 1 ≤ T n := by
      unfold T
      by_cases hp : n % 2 = 0
      · simp only [hp, ite_true]; omega
      · simp only [hp, ite_false]; omega
    exact ih (T n) hT

private theorem iterT_succ_right_r24 (k n : Nat) : iterT (k + 1) n = T (iterT k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [iterT]; exact ih (T n)

/-- **2a. 普遍轨道三进制溢出线性下界主定理（零假设！）**：
    对一切 `k, n`（`1 ≤ n`），精确保证：
      `k + ovf3 (iterT k n) ≤ 2 * orbitOvf3Sum k n + 1`，特别 `k ≤ 2 * orbitOvf3Sum k n + 1`！ -/
theorem trajectory_k_le_two_mul_orbitOvf3Sum_add_one {k n : Nat} (hn : 1 ≤ n) :
    k + ovf3 (iterT k n) ≤ 2 * orbitOvf3Sum k n + 1 ∧ k ≤ 2 * orbitOvf3Sum k n + 1 := by
  have hmain : ∀ m : Nat, m + ovf3 (iterT m n) ≤ 2 * orbitOvf3Sum m n + 1 := by
    intro m
    induction m with
    | zero =>
      simp only [iterT, orbitOvf3Sum, Nat.zero_add, Nat.mul_zero]
      exact (len3_two_mul_bounds n).2.2
    | succ m ih =>
      simp only [orbitOvf3Sum]
      cases m with
      | zero =>
        simp only [orbitOvf3Sum, Nat.zero_add]
        omega
      | succ m' =>
        have hpos_prev := iterT_pos_r24 (m' + 1) n hn
        have hpair := ovf3_add_next_ge_one hpos_prev
        rw [← iterT_succ_right_r24 (m' + 1) n] at hpair
        omega
  have hm := hmain k
  exact ⟨hm, by omega⟩

/-- **2b. 普遍轨道三进制长度-奇数步线性耦合界（零 Rhin、零 `PolyMinEKGrowth`，在 `5n+1` 上彻底失效！）**：
    对一切 `k, n`（`1 ≤ n`），无条件成立：
      `2 * len3 (iterT k n) + k ≤ 2 * len3 n + 2 * oddCount k n + 1`！ -/
theorem trajectory_two_len3_add_k_le {k n : Nat} (hn : 1 ≤ n) :
    2 * len3 (iterT k n) + k ≤ 2 * len3 n + 2 * oddCount k n + 1 := by
  have hlen3 := trajectory_len3_overflow_conservation k n
  have hovf := (trajectory_k_le_two_mul_orbitOvf3Sum_add_one (k := k) hn).2
  omega

/-- **2c. 闭合 Collatz 循环精确 `k ≤ 2 * S` 主定理（无条件、零 `+1`、零 `+m`！）**：
    对一切闭合循环（`1 ≤ n, iterT k n = n`），精确成立 `k ≤ 2 * oddCount k n`！
    （平凡循环 `1 → 2 → 1` 上 `2 = 2 * 1` 精确取等！） -/
theorem cycle_k_le_two_mul_oddCount {k n : Nat} (hn : 1 ≤ n) (hcyc : iterT k n = n) :
    k ≤ 2 * oddCount k n := by
  -- 令 sumPrev j = ∑_{i=0}^{j-1} ovf3 (iterT i n)，由两步强制律得 j ≤ sumPrev j + orbitOvf3Sum j n
  have hpair_sum : ∀ m : Nat,
      m + ovf3 (iterT m n) ≤ ovf3 n + 2 * orbitOvf3Sum m n := by
    intro m
    induction m with
    | zero => simp [iterT, orbitOvf3Sum]
    | succ m ih =>
      simp only [orbitOvf3Sum]
      have hpos := iterT_pos_r24 m n hn
      have hpair := ovf3_add_next_ge_one hpos
      rw [← iterT_succ_right_r24 m n] at hpair
      omega
  have hk := hpair_sum k
  rw [hcyc] at hk
  have hcyc_ovf := cycle_len3_overflow_conservation hcyc
  omega

/-- **2d. 闭合块循环总步数精确 `sumRE ≤ 2 * sumR` 主定理（彻底消去 Round 22 的 `+ m` 项！）**： -/
theorem cycle_sumRE_le_two_mul_sumR (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    sumRE (b0 :: bs) ≤ 2 * sumR (b0 :: bs) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have htraj := validChain_trajectory_eq_waveSum b0 bs b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hx0_pos : 1 ≤ blockX b0 := by
    dsimp only [blockX]
    have h2p : 2 ≤ 2 ^ b0.r := by
      have : 2 ^ 1 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb0.1
      simpa using this
    have hm : 2 * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul h2p hb0.2.2
    omega
  have hk := cycle_k_le_two_mul_oddCount hx0_pos htraj.1
  have hS : oddCount (sumRE (b0 :: bs)) (blockX b0) = sumR (b0 :: bs) := htraj.2.1
  rw [hS] at hk
  exact hk

/-! ## 第三节：三进制加倍进位 `τ₃` 与 `ovf₃` 精确桥接及模 3 / 模 9 残数紧下界 -/

/-- **3a. 带进位输入的三进制加倍位长-进位主引理（对一切 `1 ≤ y, c ≤ 1`）**：
    `len3 (2 * y + c) ≤ len3 y + doubleCarry3Aux y c`！ -/
theorem len3_two_mul_add_c_le_doubleCarry3Aux :
    ∀ {y c : Nat}, 1 ≤ y → c ≤ 1 →
      len3 (2 * y + c) ≤ len3 y + doubleCarry3Aux y c := by
  have hstrong : ∀ N y c, y ≤ N → 1 ≤ y → c ≤ 1 →
      len3 (2 * y + c) ≤ len3 y + doubleCarry3Aux y c := by
    intro N
    induction N with
    | zero => intro y _ hN hy _; omega
    | succ N ih =>
      intro y c hN hy hc
      rcases Nat.lt_or_ge y 3 with hlt3 | hge3
      · have hy_cases : y = 1 ∨ y = 2 := by omega
        have hc_cases : c = 0 ∨ c = 1 := by omega
        rcases hy_cases with rfl | rfl <;> rcases hc_cases with rfl | rfl
        · simp [len3, doubleCarry3Aux]
        · simp [len3, doubleCarry3Aux]
        · simp [len3, doubleCarry3Aux]
        · simp [len3, doubleCarry3Aux]
      · let q := y / 3
        let r := y % 3
        let c' := (2 * r + c) / 3
        let d := (2 * r + c) % 3
        have hq1 : 1 ≤ q := by dsimp only [q]; omega
        have hqN : q ≤ N := by dsimp only [q]; omega
        have hc'1 : c' ≤ 1 := by dsimp only [c', r]; omega
        have hrec := ih q c' hqN hq1 hc'1
        have hdiv : (2 * y + c) / 3 = 2 * q + c' := by dsimp only [q, r, c']; omega
        have hlen_lhs : len3 (2 * y + c) = 1 + len3 (2 * q + c') := by
          rw [len3_step_r24 (2 * y + c) (by omega), hdiv]
        have hlen_y : len3 y = 1 + len3 q := len3_step_r24 y (by omega)
        have hcar_y : doubleCarry3Aux y c = c' + doubleCarry3Aux q c' :=
          doubleCarry3Aux_step_r24 y c (by omega)
        rw [hlen_lhs, hlen_y, hcar_y]
        omega
  intro y c hy hc
  exact hstrong y y c (Nat.le_refl y) hy hc

/-- **3b. 三进制溢出受加倍进位控制**：对一切 `y : Nat`，`ovf3 y ≤ doubleCarry3 y`。 -/
theorem ovf3_le_doubleCarry3 (y : Nat) : ovf3 y ≤ doubleCarry3 y := by
  cases y with
  | zero => simp [ovf3, len3, doubleCarry3, doubleCarry3Aux]
  | succ m =>
    have h := len3_two_mul_add_c_le_doubleCarry3Aux (y := m + 1) (c := 0) (by omega) (by decide)
    rw [Nat.add_zero] at h
    unfold ovf3 doubleCarry3
    omega

/-- **3c. 模 3 = 2 紧三进制进位下界**：对一切 `3 ≤ y` 且 `y % 3 = 2`，`1 + ovf3 y ≤ doubleCarry3 y`！ -/
theorem doubleCarry3_ge_one_add_ovf3_of_mod3_eq2 {y : Nat} (hy3 : 3 ≤ y) (hmod : y % 3 = 2) :
    1 + ovf3 y ≤ doubleCarry3 y := by
  let q := y / 3
  have hq1 : 1 ≤ q := by dsimp only [q]; omega
  have hrec := len3_two_mul_add_c_le_doubleCarry3Aux (y := q) (c := 1) hq1 (by decide)
  have hdiv : (2 * y) / 3 = 2 * q + 1 := by dsimp only [q]; omega
  have hlen_2y : len3 (2 * y) = 1 + len3 (2 * q + 1) := by
    rw [len3_step_r24 (2 * y) (by omega), hdiv]
  have hlen_y : len3 y = 1 + len3 q := len3_step_r24 y (by omega)
  have hcar : doubleCarry3 y = 1 + doubleCarry3Aux q 1 := by
    unfold doubleCarry3
    rw [doubleCarry3Aux_step_r24 y 0 (by omega)]
    have hc' : (2 * (y % 3) + 0) / 3 = 1 := by omega
    rw [hc']
  unfold ovf3
  rw [hlen_2y, hlen_y, hcar]
  omega

/-- **3d. 模 9 ∈ {5, 8} 紧三进制双进位下界**：
    对一切 `9 ≤ y` 且 `y % 9 = 5 ∨ y % 9 = 8`，`2 + ovf3 y ≤ doubleCarry3 y`！ -/
theorem doubleCarry3_ge_two_add_ovf3_of_mod9 {y : Nat} (hy9 : 9 ≤ y)
    (hmod9 : y % 9 = 5 ∨ y % 9 = 8) :
    2 + ovf3 y ≤ doubleCarry3 y := by
  have hq3 : 3 ≤ y / 3 := by omega
  have hq2_1 : 1 ≤ (y / 3) / 3 := by omega
  have hy_mod3 : y % 3 = 2 := by omega
  have hq_mod3 : (y / 3) % 3 = 1 ∨ (y / 3) % 3 = 2 := by omega
  have hrec := len3_two_mul_add_c_le_doubleCarry3Aux (y := (y / 3) / 3) (c := 1) hq2_1 (by decide)
  have hdiv1 : (2 * y) / 3 = 2 * (y / 3) + 1 := by omega
  have hdiv2 : (2 * (y / 3) + 1) / 3 = 2 * ((y / 3) / 3) + 1 := by omega
  have hlen_2y : len3 (2 * y) = 2 + len3 (2 * ((y / 3) / 3) + 1) := by
    rw [len3_step_r24 (2 * y) (by omega), hdiv1, len3_step_r24 (2 * (y / 3) + 1) (by omega), hdiv2]
    omega
  have hlen_y : len3 y = 2 + len3 ((y / 3) / 3) := by
    rw [len3_step_r24 y (by omega), len3_step_r24 (y / 3) (by omega)]
    omega
  have hcar : doubleCarry3 y = 2 + doubleCarry3Aux ((y / 3) / 3) 1 := by
    unfold doubleCarry3
    rw [doubleCarry3Aux_step_r24 y 0 (by omega)]
    have hc1 : (2 * (y % 3) + 0) / 3 = 1 := by omega
    rw [hc1, doubleCarry3Aux_step_r24 (y / 3) 1 (by omega)]
    have hc2 : (2 * ((y / 3) % 3) + 1) / 3 = 1 := by omega
    rw [hc2]; omega
  unfold ovf3
  rw [hlen_2y, hlen_y, hcar]
  omega

/-! ## 第四节：无条件三进制数字和-长度预算、闭合循环紧界与发散尾双进制同步主定理 -/

/-- 沿轨道前 `k` 步的奇数且 `≢ 1 (mod 3)` 步数计数 `S_{≢1 mod 3}`。 -/
def countOddMod3Ne1 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
      countOddMod3Ne1 k n +
        if iterT k n % 2 = 1 ∧ iterT k n % 3 ≠ 1 then 1 else 0

/-- 沿轨道前 `k` 步的偶数且 `≡ 1 (mod 3)` 步数计数 `E_{≡1 mod 3}`。 -/
def countEvenMod3Eq1 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
      countEvenMod3Eq1 k n +
        if iterT k n % 2 = 0 ∧ iterT k n % 3 = 1 then 1 else 0

private theorem orbitOvf3Sum_le_orbitTau3Sum (k n : Nat) :
    orbitOvf3Sum k n ≤ orbitTau3Sum k n := by
  induction k with
  | zero => simp [orbitOvf3Sum, orbitTau3Sum]
  | succ k ih =>
    simp only [orbitOvf3Sum, orbitTau3Sum]
    have h := ovf3_le_doubleCarry3 (iterT (k + 1) n)
    omega

/-- **4a. 普遍轨道无条件三进制数字和-长度预算主定理（零假设！）**：
    对一切 `k, n ∈ ℕ`，精确成立：
      `digitSum3 n + 2 * len3 n + 3 * oddCount k n ≤ digitSum3 (iterT k n) + 2 * len3 (iterT k n) + orbitS3Sum k n`！ -/
theorem trajectory_base3_digit_length_budget (k n : Nat) :
    digitSum3 n + 2 * len3 n + 3 * oddCount k n ≤
      digitSum3 (iterT k n) + 2 * len3 (iterT k n) + orbitS3Sum k n := by
  have hcons := trajectory_base3_conservation k n
  have hlen := trajectory_len3_overflow_conservation k n
  have hle := orbitOvf3Sum_le_orbitTau3Sum k n
  omega

/-- **4b. 闭合循环无条件 `3 * S ≤ orbitS3Sum` 主定理（平凡循环 `1→2→1` 精确取等，`3n-1` 循环 `1→1` 失效！）**： -/
theorem cycle_base3_s3_ge_three_oddCount {k n : Nat} (hcyc : iterT k n = n) :
    3 * oddCount k n ≤ orbitS3Sum k n := by
  have h := trajectory_base3_digit_length_budget k n
  rw [hcyc] at h
  omega

private theorem orbitTau3Sum_ge_tight_all_ge7 (k n : Nat)
    (hge7 : ∀ j < k, 7 ≤ iterT j n) :
    orbitOvf3Sum k n + oddCount k n + countOddMod3Ne1 k n + countEvenMod3Eq1 k n ≤
      orbitTau3Sum k n := by
  induction k with
  | zero => simp [orbitOvf3Sum, oddCount, countOddMod3Ne1, countEvenMod3Eq1, orbitTau3Sum]
  | succ k ih =>
    have hprev := ih (fun j hj => hge7 j (by omega))
    have hx7 : 7 ≤ iterT k n := hge7 k (by omega)
    simp only [orbitOvf3Sum, oddCount, parity, countOddMod3Ne1, countEvenMod3Eq1, orbitTau3Sum]
    rw [iterT_succ_right_r24 k n]
    generalize iterT k n = x at hx7 ⊢
    by_cases hodd : x % 2 = 1
    · have h2T : 2 * T x = 3 * x + 1 := by
        unfold T; simp only [show x % 2 ≠ 0 by omega, ite_false]; omega
      have hTge11 : 11 ≤ T x := by omega
      have hTmod3 : T x % 3 = 2 := by omega
      have hnot_even : ¬ (x % 2 = 0 ∧ x % 3 = 1) := by omega
      by_cases hne1 : x % 3 ≠ 1
      · have hTmod9 : T x % 9 = 5 ∨ T x % 9 = 8 := by omega
        have hstep := doubleCarry3_ge_two_add_ovf3_of_mod9 (by omega : 9 ≤ T x) hTmod9
        have hcond : x % 2 = 1 ∧ x % 3 ≠ 1 := ⟨hodd, hne1⟩
        rw [if_pos hcond, if_neg hnot_even]
        omega
      · have hstep := doubleCarry3_ge_one_add_ovf3_of_mod3_eq2 (by omega : 3 ≤ T x) hTmod3
        have hnot_cond : ¬ (x % 2 = 1 ∧ x % 3 ≠ 1) := by omega
        rw [if_neg hnot_cond, if_neg hnot_even]
        omega
    · have heven : x % 2 = 0 := by omega
      have h2T : 2 * T x = x := by
        unfold T; simp only [heven, ite_true]; omega
      have hTge3 : 3 ≤ T x := by omega
      have hnot_odd : ¬ (x % 2 = 1 ∧ x % 3 ≠ 1) := by omega
      by_cases hmod1 : x % 3 = 1
      · have hTmod3 : T x % 3 = 2 := by omega
        have hstep := doubleCarry3_ge_one_add_ovf3_of_mod3_eq2 hTge3 hTmod3
        have hcond : x % 2 = 0 ∧ x % 3 = 1 := ⟨heven, hmod1⟩
        rw [if_neg hnot_odd, if_pos hcond]
        omega
      · have hstep := ovf3_le_doubleCarry3 (T x)
        have hnot_cond : ¬ (x % 2 = 0 ∧ x % 3 = 1) := by omega
        rw [if_neg hnot_odd, if_neg hnot_cond]
        omega

/-- **4c. 全程 `≥ 7` 轨道段三进制残数紧预算主定理（零 Rhin、零 `PolyMinEKGrowth`！）**：
    只要前 `k` 步均满足 `7 ≤ iterT j n`，即精确成立：
      `digitSum3 n + 2 * len3 n + 5 * oddCount k n + 2 * countOddMod3Ne1 k n + 2 * countEvenMod3Eq1 k n ≤`
      `  digitSum3 (iterT k n) + 2 * len3 (iterT k n) + orbitS3Sum k n`！ -/
theorem orbit_all_ge7_base3_tight_budget {k n : Nat} (hge7 : ∀ j < k, 7 ≤ iterT j n) :
    digitSum3 n + 2 * len3 n + 5 * oddCount k n + 2 * countOddMod3Ne1 k n + 2 * countEvenMod3Eq1 k n ≤
      digitSum3 (iterT k n) + 2 * len3 (iterT k n) + orbitS3Sum k n := by
  have hcons := trajectory_base3_conservation k n
  have hlen := trajectory_len3_overflow_conservation k n
  have htight := orbitTau3Sum_ge_tight_all_ge7 k n hge7
  omega

/-- **4d. 非平凡闭合循环三进制残数紧下界**：
    对一切全程 `≥ 7` 的闭合循环（涵盖一切非平凡循环！），精确成立：
      `5 * oddCount k n + 2 * countOddMod3Ne1 k n + 2 * countEvenMod3Eq1 k n ≤ orbitS3Sum k n`！ -/
theorem nontrivial_cycle_base3_tight_s3_bound {k n : Nat} (hcyc : iterT k n = n)
    (hge7 : ∀ j < k, 7 ≤ iterT j n) :
    5 * oddCount k n + 2 * countOddMod3Ne1 k n + 2 * countEvenMod3Eq1 k n ≤ orbitS3Sum k n := by
  have h := orbit_all_ge7_base3_tight_budget hge7
  rw [hcyc] at h
  omega

/-- **4e. 普遍轨道三进制加倍进位线性增长定理（零假设！）**：
    对一切 `k, n`（`1 ≤ n`），精确成立 `k ≤ 2 * orbitTau3Sum k n + 1`！ -/
theorem trajectory_k_le_two_mul_orbitTau3Sum_add_one {k n : Nat} (hn : 1 ≤ n) :
    k ≤ 2 * orbitTau3Sum k n + 1 := by
  have h1 := (trajectory_k_le_two_mul_orbitOvf3Sum_add_one (k := k) hn).2
  have h2 := orbitOvf3Sum_le_orbitTau3Sum k n
  omega

/-- **4f. 零乞题半壁 I 发散尾极小值双进制同步主定理（零 `PolyMinEKGrowth`、零 Rhin！）**：
    对**一切**发散尾极小值 `n₀ ≥ 2`（自动 `27 ≤ n₀`）与**一切**步数 `k : Nat`，同时锁定四条无条件结构律：
    1. 二进制进位与 `2 * L₂` 上界预算：`s₂(T^k n₀) + 2*L₂(T^k n₀) + k + S_k ≤ s₂(n₀) + 2*L₂(n₀) + orbitS2Sum k n₀ + 1`；
    2. 三进制两步溢出 `2 * L₃ + k` 界：`2 * L₃(T^k n₀) + k ≤ 2 * L₃(n₀) + 2 * S_k + 1`；
    3. 三进制加倍进位线性增长界：`k ≤ 2 * orbitTau3Sum k n₀ + 1`；
    4. 三进制残数紧数字和与 `2 * L₃` 下界预算：
       `s₃(n₀) + 2*L₃(n₀) + 5*S_k + 2*S_{≢1} + 2*E_{≡1} ≤ s₃(T^k n₀) + 2*L₃(T^k n₀) + orbitS3Sum k n₀`！ -/
theorem tail_minimum_dual_base_budget {n₀ : Nat} (hn2 : 2 ≤ n₀) (htm : IsTailMinimum n₀) (k : Nat) :
    (hammingWeight (iterT k n₀) + 2 * len2 (iterT k n₀) + k + oddCount k n₀ ≤
        hammingWeight n₀ + 2 * len2 n₀ + orbitS2Sum k n₀ + 1) ∧
      (2 * len3 (iterT k n₀) + k ≤ 2 * len3 n₀ + 2 * oddCount k n₀ + 1) ∧
      (k ≤ 2 * orbitTau3Sum k n₀ + 1) ∧
      (digitSum3 n₀ + 2 * len3 n₀ + 5 * oddCount k n₀ +
          2 * countOddMod3Ne1 k n₀ + 2 * countEvenMod3Eq1 k n₀ ≤
        digitSum3 (iterT k n₀) + 2 * len3 (iterT k n₀) + orbitS3Sum k n₀) := by
  have hge27 := (tail_minimum_ge2_mod32_and_ge27 hn2 htm).2.2.2
  have hge7 : ∀ j < k, 7 ≤ iterT j n₀ := by
    intro j _
    cases j with
    | zero => simpa [iterT] using (by omega : 7 ≤ n₀)
    | succ j' =>
      have hlt := htm.2 (j' + 1) (by omega)
      omega
  refine ⟨(tail_minimum_carry_and_len2_budget hn2 htm k).2,
    trajectory_two_len3_add_k_le (by omega),
    trajectory_k_le_two_mul_orbitTau3Sum_add_one (by omega),
    orbit_all_ge7_base3_tight_budget hge7⟩

end CollatzResearch
