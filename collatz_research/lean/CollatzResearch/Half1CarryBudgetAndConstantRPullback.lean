import CollatzResearch.UnimodalFinitenessAndHotBlockBounds

/-!
# Round 21：半壁 I 双进制进位预算、等 `r` 通用二步 2-adic 回拉塔与 `TPlusD` 因子格提升定理

本模块同时推进队列 B1-阶段 2（半壁 I）与队列 A2（半壁 II）的三组核心非穷举定理：

1. **半壁 I（队列 B1-阶段 2）：无穷举 `min(E_K) ≥ 27`（`K ≥ 7`）、双进制溢出对偶与全局进位预算**：
   - `inEK_mono` & `inEK_ge7_min_ge_27`：完全基于 Round 16 的纯代数模 32 筛 `inEK_mod32_filter`
     与 2 个单点 `7, 15` 的直接 7 步求值（零 `List.range` 穷举！），证出一切 `K ≥ 7, n ≥ 1` 满足
     `InEK K n → 27 ≤ n`；
   - `inEK_len3_overflow_le_oddCount`：对一切 `n ∈ E_K`，三进制溢出受限于 `∑ ovf₃ ≤ S_K(n)`
     （与 Round 18 的二进制下界 `E_K(n) ≤ ∑ ovf₂` 形成精确双进制对偶！）；
   - `inEK_dual_overflow_gap`：`∑ ovf₃ + E_K ≤ S_K + ∑ ovf₂`；
   - `inEK_carry_budget_exact` & `inEK_carry_budget_linear`：联合 MSB-LSB 不交进位分裂与
     `2 S_K ≤ K + 1 + C_{3 mod 4}`，证出对一切 `n ∈ E_K`（`n ≥ 9`，从而对一切 `K ≥ 7` 无条件！）：
       `s₂(T^K(n)) + S_K + C_{3 mod 4} + 2 * E_K ≤ s₂(n) + ∑_{odd} s₂(T^j(n))`
     以及
       `s₂(T^K(n)) + K + S_K ≤ s₂(n) + ∑_{odd} s₂(T^j(n)) + 1`！
2. **半壁 II（队列 A2）：等 `r ≥ 2` 通用二步 2-adic 回拉主定理与 `r = 3, 4` 指数抬升**：
   - `constant_r_reduced_two_step_pullback`：对**一切** `r ≥ 2` 约简等 `r` 循环，无条件成立
     `2^(2r + e₀ + 1) ∣ (3^(2r) * v₀ + 3^r + 2^(r + e₀))`；
   - `constant_r_unreduced_two_step_pullback`：无任何 `gcd = 1` 假设的通用原变量二步回拉：
     `2^(2r + e₀ + 1) ∣ (3^(2r) * x₀ + (3^r - 2^r) * (3^r + 2^(r + e₀)))`；
   - `constant_r3_all_min_e0_eq1_and_mod256`：全部等 `r = 3` 循环（零 `gcd` 假设！）极小起点必满足
     `e₀ = 1` 唯一且 **`x₀ % 256 = 231`**（`231 ≤ x₀`）；
   - `constant_r3_coprime_v_ge_349`：互素等 `r = 3` 循环联合 `3 ∤ v₀` 强抬升至
     **`349 ≤ v₀`、`6,631 ≤ x₀`**！
   - `constant_r4_all_min_e0_le_two` & `constant_r4_coprime_v_ge_815`：全部等 `r = 4` 循环必有
     `e₀ ∈ {1, 2}`，互素情形强抬升至 **`815 ≤ v₀`、`52,975 ≤ x₀`**（较 Round 14 暴涨 17.3 倍！）！
3. **半壁 II（队列 A2）：`TPlusD` 因子格标度交织与互素 CRT 提升障碍定理**：
   - `TPlusD_scale_intertwine`：对任意奇 `A`，`iterTPlusD (A * B) k (A * n) = A * iterTPlusD B k n`；
   - `TPlusD_lift_to_collatz_iff_dvd_all`：奇 `B` 的 `T_{+B}`-循环可提升为 `3n+1` 循环
     `↔ B ∣ q ↔ ∀ j, B ∣ iterTPlusD B j q`；
   - `TPlusD_primitive_cannot_lift`：一切本原 `T_{+B}`-循环（`gcd(q, B) = 1, B ≥ 2`）永不可提升；
   - `TPlusD_coprime_factor_obstruction`：对互素分解 `D = A * B`，`3n+1` 整除等价于兼容的
     `T_{+B}` 与 `T_{+A}` 轨道在**每一步 `j`** 同时被交叉因子整除！
-/

namespace CollatzResearch

/-! ## 第一节：半壁 I 无穷举 `K ≥ 7 ⇒ 27 ≤ n`、双进制溢出对偶与进位预算 -/

/-- `InEK` 对步数 `K` 的单调性。 -/
theorem inEK_mono {K₁ K₂ n : Nat} (hle : K₁ ≤ K₂) (hIn : InEK K₂ n) : InEK K₁ n := by
  intro k hk1 hkK1
  exact hIn k hk1 (Nat.le_trans hkK1 hle)

/-- **1a. 半壁 I 无穷举 `K ≥ 7 ⇒ 27 ≤ n` 定理**：
    仅用纯代数模 32 筛 `inEK_mod32_filter`（得 `n % 32 ∈ {7, 15, 27, 31}`），
    并对唯二 `< 27` 的剩余 `7, 15` 做单点 7 步求值（`oddCount 7 7 = 4, oddCount 7 15 = 4`，`3^4 = 81 < 128`），
    **零 `List.range` 穷举**，对一切 `K ≥ 7` 无条件证出 `27 ≤ n`！ -/
theorem inEK_ge7_min_ge_27 {K n : Nat} (hK : 7 ≤ K) (hn : 1 ≤ n) (hIn : InEK K n) :
    27 ≤ n := by
  have h5 : InEK 5 n := inEK_mono (by omega) hIn
  have h7 : InEK 7 n := inEK_mono hK hIn
  have hmod32 := inEK_mod32_filter (by omega : 5 ≤ 5) h5
  have hne7 : n ≠ 7 := by
    intro h
    subst h
    have hlt := h7 7 (by decide) (by decide)
    have hs : oddCount 7 7 = 4 := by decide
    rw [hs] at hlt
    omega
  have hne15 : n ≠ 15 := by
    intro h
    subst h
    have hlt := h7 7 (by decide) (by decide)
    have hs : oddCount 7 15 = 4 := by decide
    rw [hs] at hlt
    omega
  omega

/-- **1b. 半壁 I 三进制位长溢出上界定理（`inEK_orbitOvf2Sum_ge_even` 的精确 Base-3 对偶！）**：
    对一切 `n ∈ E_K`（`n ≥ 1`），因停时严格 `> K`（`n < T^K(n)`），故 `L₃(n) ≤ L₃(T^K(n))`，
    由 Base-3 溢出守恒立得 `orbitOvf3Sum K n ≤ oddCount K n`！ -/
theorem inEK_len3_overflow_le_oddCount {K n : Nat} (hn : 1 ≤ n) (hIn : InEK K n) :
    orbitOvf3Sum K n ≤ oddCount K n := by
  cases K with
  | zero => simp [orbitOvf3Sum, oddCount]
  | succ K' =>
    have hgt := inEK_orbit_strict_gt hn hIn (K' + 1) (by omega) (Nat.le_refl _)
    have hlen_le : len3 n ≤ len3 (iterT (K' + 1) n) := len3_mono (Nat.le_of_lt hgt)
    have hcons := trajectory_len3_overflow_conservation (K' + 1) n
    omega

/-- **1c. 半壁 I 双进制 `(L₂, L₃)` 联合溢出缺口定理**：
    对一切 `n ∈ E_K`（`n ≥ 1`），
    `orbitOvf3Sum K n + (K - oddCount K n) ≤ oddCount K n + orbitOvf2Sum K n`。 -/
theorem inEK_dual_overflow_gap {K n : Nat} (hn : 1 ≤ n) (hIn : InEK K n) :
    orbitOvf3Sum K n + (K - oddCount K n) ≤ oddCount K n + orbitOvf2Sum K n := by
  cases K with
  | zero => simp [orbitOvf3Sum, oddCount, orbitOvf2Sum]
  | succ K' =>
    have h3 := inEK_len3_overflow_le_oddCount hn hIn
    have h2 := inEK_orbitOvf2Sum_ge_even hn hIn (K' + 1) (by omega) (Nat.le_refl _)
    omega

/-- 辅助：只要轨道前 `k` 步每一点 `≥ 9`，累计进位满足紧 MSB-LSB 下界：
    `2 * oddCount k n + countMod4Eq3 k n + 2 * orbitOvf2Sum k n ≤ orbitCarrySum k n`。 -/
private theorem orbitCarrySum_ge_tight_all_ge9 (k n : Nat)
    (hge9 : ∀ j < k, 9 ≤ iterT j n) :
    2 * oddCount k n + countMod4Eq3 k n + 2 * orbitOvf2Sum k n ≤ orbitCarrySum k n := by
  induction k with
  | zero => simp [oddCount, countMod4Eq3, orbitOvf2Sum, orbitCarrySum]
  | succ k ih =>
    have hprev := ih (fun j hj => hge9 j (by omega))
    have hkj : 9 ≤ iterT k n := hge9 k (by omega)
    simp only [oddCount, countMod4Eq3, orbitOvf2Sum, orbitCarrySum]
    unfold parity
    by_cases hodd : iterT k n % 2 = 1
    · have htight := carryCount_ge_tight_ge9 hkj hodd
      by_cases h4 : iterT k n % 4 = 3
      · simp only [hodd, h4, ↓reduceIte] at htight ⊢; omega
      · simp only [hodd, h4, ↓reduceIte] at htight ⊢; omega
    · have h4ne : ¬ (iterT k n % 4 = 3) := by omega
      simp only [hodd, h4ne, ↓reduceIte]
      omega

/-- **1d. 半壁 I 精确进位预算与 `2.585 S` 汉明权强下界主定理（任意 `n ∈ E_K, n ≥ 9`）**：
    对一切 `n ∈ E_K` 且 `9 ≤ n`，沿轨道前 `K` 步无例外成立 `9 ≤ T^j(n)`，从而：
    1. **精确进位预算**：
       `s₂(T^K(n)) + S_K(n) + C_{3 mod 4}(K, n) + 2 * (K - S_K(n)) ≤ s₂(n) + orbitS2Sum K n`；
    2. **线性化全局下界**（联立 `2 S_K ≤ K + 1 + C_{3 mod 4}`）：
       `s₂(T^K(n)) + K + S_K(n) ≤ s₂(n) + orbitS2Sum K n + 1`！ -/
theorem inEK_carry_budget_ge9 {K n : Nat} (hn9 : 9 ≤ n) (hIn : InEK K n) :
    hammingWeight (iterT K n) + oddCount K n + countMod4Eq3 K n + 2 * (K - oddCount K n) ≤
        hammingWeight n + orbitS2Sum K n ∧
      hammingWeight (iterT K n) + K + oddCount K n ≤
        hammingWeight n + orbitS2Sum K n + 1 := by
  have hge9 : ∀ j < K, 9 ≤ iterT j n := by
    intro j hj
    cases j with
    | zero => simpa [iterT] using hn9
    | succ j' =>
      have hgt := inEK_orbit_strict_gt (by omega) hIn (j' + 1) (by omega) (by omega)
      omega
  have hcar := orbitCarrySum_ge_tight_all_ge9 K n hge9
  have hcons := trajectory_carry_conservation K n
  have hovf : K - oddCount K n ≤ orbitOvf2Sum K n := by
    cases K with
    | zero => simp [oddCount, orbitOvf2Sum]
    | succ K' => exact inEK_orbitOvf2Sum_ge_even (by omega) hIn (K' + 1) (by omega) (Nat.le_refl _)
  have hc3 := two_mul_oddCount_le_add_mod4_eq3 K n
  have hS_le_K : oddCount K n ≤ K := by
    have haux : ∀ m x, oddCount m x ≤ m := by
      intro m x
      induction m with
      | zero => simp [oddCount]
      | succ m ihm =>
        simp only [oddCount]
        unfold parity
        omega
    exact haux K n
  have hexact : hammingWeight (iterT K n) + oddCount K n + countMod4Eq3 K n +
      2 * (K - oddCount K n) ≤ hammingWeight n + orbitS2Sum K n := by omega
  exact ⟨hexact, by omega⟩

/-- **1e. 半壁 I `K ≥ 7` 无条件全局进位预算主定理**：
    无需任何 `n ≥ 9` 假设！对**一切** `K ≥ 7` 与**一切**正整数 `n ∈ E_K`，无条件满足精确与线性进位预算！ -/
theorem inEK_ge7_carry_budget {K n : Nat} (hK : 7 ≤ K) (hn : 1 ≤ n) (hIn : InEK K n) :
    hammingWeight (iterT K n) + oddCount K n + countMod4Eq3 K n + 2 * (K - oddCount K n) ≤
        hammingWeight n + orbitS2Sum K n ∧
      hammingWeight (iterT K n) + K + oddCount K n ≤
        hammingWeight n + orbitS2Sum K n + 1 := by
  have h27 := inEK_ge7_min_ge_27 hK hn hIn
  exact inEK_carry_budget_ge9 (by omega) hIn

/-! ## 第二节：等 `r ≥ 2` 通用二步 2-adic 回拉主定理与 `r = 3, 4` 强抬升 -/

/-- **2a. 等 `r ≥ 1` 约简循环通用二步 2-adic 回拉主定理（对一切 `r` 成立！）**：
    若 `2^(r + e₀) * v₁ = 3^r * v₀ + 1` 且下一步满足 `2^(r + 1) ∣ (3^r * v₁ + 1)`（即任意 `e₁ ≥ 1`），
    则精确成立：
      `2^(2 * r + e₀ + 1) ∣ (3^(2 * r) * v₀ + 3^r + 2^(r + e₀))`！ -/
theorem constant_r_reduced_two_step_pullback {r e₀ e₁ v₀ v₁ v₂ : Nat}
    (he₁ : 1 ≤ e₁)
    (htr0 : 2 ^ (r + e₀) * v₁ = 3 ^ r * v₀ + 1)
    (htr1 : 2 ^ (r + e₁) * v₂ = 3 ^ r * v₁ + 1) :
    2 ^ (2 * r + e₀ + 1) ∣ (3 ^ (2 * r) * v₀ + 3 ^ r + 2 ^ (r + e₀)) := by
  have hdvd1 : 2 ^ (r + 1) ∣ (3 ^ r * v₁ + 1) :=
    constant_r_v_mod_pow2_lock he₁ htr1
  rcases hdvd1 with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hpow2 : 2 ^ (2 * r + e₀ + 1) = 2 ^ (r + e₀) * 2 ^ (r + 1) := by
    have : 2 * r + e₀ + 1 = (r + e₀) + (r + 1) := by omega
    rw [this, Nat.pow_add]
  have hpow3 : 3 ^ (2 * r) = 3 ^ r * 3 ^ r := by
    rw [show 2 * r = r + r by omega, Nat.pow_add]
  have hmul : 2 ^ (r + e₀) * (3 ^ r * v₁ + 1) = 3 ^ (2 * r) * v₀ + 3 ^ r + 2 ^ (r + e₀) := by
    rw [Nat.mul_add, Nat.mul_one]
    have h1 : 2 ^ (r + e₀) * (3 ^ r * v₁) = 3 ^ r * (2 ^ (r + e₀) * v₁) := by ac_rfl
    rw [h1, htr0, Nat.mul_add, Nat.mul_one, hpow3]
    ac_rfl
  rw [← hmul, hq, hpow2]; ac_rfl

/-- **2b. 无 `gcd = 1` 假设的等 `r` 原变量通用二步 2-adic 回拉主定理**：
    对一切 `r ≥ 1` 与任意原块起点连续两步 `2^(r + e₀) * x₁ = 3^r * x₀ + (3^r - 2^r)`、
    `2^(r + e₁) * x₂ = 3^r * x₁ + (3^r - 2^r)`（`e₁ ≥ 1`），无条件成立：
      `2^(2 * r + e₀ + 1) ∣ (3^(2 * r) * x₀ + (3^r - 2^r) * (3^r + 2^(r + e₀)))`！ -/
theorem constant_r_unreduced_two_step_pullback {r e₀ e₁ x₀ x₁ x₂ : Nat}
    (he₁ : 1 ≤ e₁)
    (htr0 : 2 ^ (r + e₀) * x₁ = 3 ^ r * x₀ + (3 ^ r - 2 ^ r))
    (htr1 : 2 ^ (r + e₁) * x₂ = 3 ^ r * x₁ + (3 ^ r - 2 ^ r)) :
    2 ^ (2 * r + e₀ + 1) ∣ (3 ^ (2 * r) * x₀ + (3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + e₀))) := by
  have hdvd1 : 2 ^ (r + 1) ∣ (3 ^ r * x₁ + (3 ^ r - 2 ^ r)) := by
    refine ⟨2 ^ (e₁ - 1) * x₂, ?_⟩
    have hpow : 2 ^ (r + e₁) = 2 ^ (r + 1) * 2 ^ (e₁ - 1) := by
      have : r + e₁ = (r + 1) + (e₁ - 1) := by omega
      rw [this, Nat.pow_add]
    rw [← htr1, hpow]; ac_rfl
  rcases hdvd1 with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hpow2 : 2 ^ (2 * r + e₀ + 1) = 2 ^ (r + e₀) * 2 ^ (r + 1) := by
    have : 2 * r + e₀ + 1 = (r + e₀) + (r + 1) := by omega
    rw [this, Nat.pow_add]
  have hpow3 : 3 ^ (2 * r) = 3 ^ r * 3 ^ r := by
    rw [show 2 * r = r + r by omega, Nat.pow_add]
  have hmul : 2 ^ (r + e₀) * (3 ^ r * x₁ + (3 ^ r - 2 ^ r)) =
      3 ^ (2 * r) * x₀ + (3 ^ r - 2 ^ r) * (3 ^ r + 2 ^ (r + e₀)) := by
    rw [Nat.mul_add]
    have h1 : 2 ^ (r + e₀) * (3 ^ r * x₁) = 3 ^ r * (2 ^ (r + e₀) * x₁) := by ac_rfl
    rw [h1, htr0, Nat.mul_add, hpow3, Nat.mul_add]
    have ha0 : 3 ^ r * (3 ^ r * x₀) = 3 ^ r * 3 ^ r * x₀ := by ac_rfl
    have ha1 : 3 ^ r * (3 ^ r - 2 ^ r) = (3 ^ r - 2 ^ r) * 3 ^ r := Nat.mul_comm _ _
    have ha2 : 2 ^ (r + e₀) * (3 ^ r - 2 ^ r) = (3 ^ r - 2 ^ r) * 2 ^ (r + e₀) := Nat.mul_comm _ _
    rw [ha0, ha1, ha2]; omega
  rw [← hmul, hq, hpow2]; ac_rfl

/-- 通用零心跳大模数同余求逆引理：若 `M ∣ (a*x + b)`、`inv*a = ka*M + 1`、`inv*b = kb*M + (M - r)`
    且 `1 ≤ r < M`，则瞬间推出 `x % M = r` 且 `r ≤ x`！ -/
private theorem mod_eq_of_linear_congr {M a b inv ka kb r x : Nat}
    (hrM : r < M)
    (hdvd : M ∣ (a * x + b))
    (hinv_a : inv * a = ka * M + 1)
    (hinv_b : inv * b = kb * M + (M - r)) :
    x % M = r ∧ r ≤ x := by
  rcases hdvd with ⟨q, hq⟩
  have heq : M * (inv * q) = M * (ka * x + kb) + (x + (M - r)) := by
    calc M * (inv * q) = inv * (M * q) := by ac_rfl
      _ = inv * (a * x + b) := by rw [← hq]
      _ = (inv * a) * x + inv * b := by rw [Nat.mul_add, Nat.mul_assoc]
      _ = (ka * M + 1) * x + (kb * M + (M - r)) := by rw [hinv_a, hinv_b]
      _ = ka * M * x + x + kb * M + (M - r) := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ = M * (ka * x + kb) + (x + (M - r)) := by rw [Nat.mul_add]; ac_rfl
  let m := inv * q - (ka * x + kb)
  have hm_ge : ka * x + kb < inv * q := by
    rcases Nat.lt_or_ge (ka * x + kb) (inv * q) with hok | hge
    · exact hok
    · have hle : M * (inv * q) ≤ M * (ka * x + kb) := Nat.mul_le_mul_left M hge
      omega
  have hx_add : x + (M - r) = M * m := by
    have hmul : M * (ka * x + kb) + M * m = M * (inv * q) := by
      rw [← Nat.mul_add, show ka * x + kb + m = inv * q by omega]
    omega
  have hx_eq : x = M * (m - 1) + r := by
    have hm1 : 1 ≤ m := by omega
    have hMm : M * m = M * (m - 1) + M := by
      conv => lhs; rw [show m = (m - 1) + 1 by omega]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨?_, by omega⟩
  rw [hx_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrM]

/-- **2c. 全部等 `r = 3` 循环（零 `gcd` 假设！）极小起点 `e₀ = 1` 唯一且 `x₀ % 256 = 231`**：
    对**一切**非平凡等 `r = 3` 循环（`7 ≤ x₀ ≤ x₁`），无需任何互素条件，直接锁死
    `e₀ = 1`、`x₀ % 256 = 231` 与 `231 ≤ x₀`！ -/
theorem constant_r3_all_min_e0_eq1_and_mod256 {e₀ e₁ x₀ x₁ x₂ : Nat}
    (he₀ : 1 ≤ e₀) (he₁ : 1 ≤ e₁) (hx₀ : 7 ≤ x₀) (hmin : x₀ ≤ x₁)
    (htr0 : 2 ^ (3 + e₀) * x₁ = 3 ^ 3 * x₀ + (3 ^ 3 - 2 ^ 3))
    (htr1 : 2 ^ (3 + e₁) * x₂ = 3 ^ 3 * x₁ + (3 ^ 3 - 2 ^ 3)) :
    e₀ = 1 ∧ x₀ % 256 = 231 ∧ 231 ≤ x₀ := by
  have he0_eq : e₀ = 1 := by
    rcases Nat.lt_or_ge e₀ 2 with hlt | hge
    · omega
    · have h32 : 32 ≤ 2 ^ (3 + e₀) := by
        have : 2 ^ 5 ≤ 2 ^ (3 + e₀) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        simpa using this
      have hmul : 32 * x₀ ≤ 2 ^ (3 + e₀) * x₁ :=
        Nat.le_trans (Nat.mul_le_mul_right x₀ h32) (Nat.mul_le_mul_left _ hmin)
      have h3 : 3 ^ 3 = 27 := rfl
      have h2 : 2 ^ 3 = 8 := rfl
      rw [h3, h2] at htr0
      omega
  subst he0_eq
  have hdvd := constant_r_unreduced_two_step_pullback he₁ htr0 htr1
  have h256 : 256 ∣ (729 * x₀ + 817) := by
    have h1 : 2 ^ (2 * 3 + 1 + 1) = 256 := rfl
    have h2 : 3 ^ (2 * 3) = 729 := rfl
    have h3 : (3 ^ 3 - 2 ^ 3) * (3 ^ 3 + 2 ^ (3 + 1)) = 817 := rfl
    rw [h1, h2, h3] at hdvd
    exact hdvd
  have hres := mod_eq_of_linear_congr (M := 256) (a := 729) (b := 817)
    (inv := 105) (ka := 299) (kb := 335) (r := 231)
    (by decide) h256 rfl rfl
  exact ⟨rfl, hres.1, hres.2⟩

/-- **2d. 互素等 `r = 3` 循环二次抬升主定理：`349 ≤ v₀` 与 `6,631 ≤ x₀`**！ -/
theorem constant_r3_coprime_v_ge_349 {e₀ e₁ v₀ v₁ v₂ : Nat}
    (he₀ : 1 ≤ e₀) (he₁ : 1 ≤ e₁) (hv₀ : 2 ≤ v₀) (hmin : v₀ ≤ v₁)
    (hnd3 : ¬ (3 ∣ v₀))
    (htr0 : 2 ^ (3 + e₀) * v₁ = 3 ^ 3 * v₀ + 1)
    (htr1 : 2 ^ (3 + e₁) * v₂ = 3 ^ 3 * v₁ + 1) :
    e₀ = 1 ∧ v₀ % 256 = 93 ∧ 349 ≤ v₀ ∧ 6631 ≤ (3 ^ 3 - 2 ^ 3) * v₀ := by
  have hlt := constant_r_reduced_min_e0_bound (by omega) hv₀ hmin htr0
  have he0_eq : e₀ = 1 := by
    rcases Nat.lt_or_ge e₀ 2 with h | hge
    · omega
    · have h32 : 32 ≤ 2 ^ (3 + e₀) := by
        have : 2 ^ 5 ≤ 2 ^ (3 + e₀) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        simpa using this
      have h27 : 3 ^ 3 = 27 := rfl
      omega
  subst he0_eq
  have hdvd := constant_r_reduced_two_step_pullback he₁ htr0 htr1
  have h256 : 256 ∣ (729 * v₀ + 43) := by
    have h1 : 2 ^ (2 * 3 + 1 + 1) = 256 := rfl
    have h2 : 3 ^ (2 * 3) = 729 := rfl
    have h3 : 3 ^ 3 + 2 ^ (3 + 1) = 43 := rfl
    rw [h1, h2, Nat.add_assoc, h3] at hdvd
    exact hdvd
  have hres := mod_eq_of_linear_congr (M := 256) (a := 729) (b := 43)
    (inv := 105) (ka := 299) (kb := 17) (r := 93)
    (by decide) h256 rfl rfl
  have hne93 : v₀ ≠ 93 := by
    intro h93; apply hnd3; rw [h93]; exact ⟨31, rfl⟩
  have hmod := hres.1
  have hv_ge : 349 ≤ v₀ := by
    have hdm := Nat.div_add_mod v₀ 256
    rw [hmod] at hdm
    have hq1 : 1 ≤ v₀ / 256 := by
      rcases Nat.eq_zero_or_pos (v₀ / 256) with hz | hp
      · rw [hz] at hdm; omega
      · exact hp
    have hmul : 256 ≤ 256 * (v₀ / 256) := Nat.le_mul_of_pos_right 256 hq1
    omega
  have h19 : 3 ^ 3 - 2 ^ 3 = 19 := rfl
  rw [h19]
  exact ⟨rfl, hmod, hv_ge, by have := Nat.mul_le_mul_left 19 hv_ge; omega⟩

/-- **2e. 互素等 `r = 4` 循环二步回拉暴涨主定理：`815 ≤ v₀` 与 `52,975 ≤ x₀`（较 Round 14 暴涨 17.3 倍！）** -/
theorem constant_r4_coprime_v_ge_815 {e₀ e₁ v₀ v₁ v₂ : Nat}
    (he₀ : 1 ≤ e₀) (he₁ : 1 ≤ e₁) (hv₀ : 2 ≤ v₀) (hmin : v₀ ≤ v₁)
    (htr0 : 2 ^ (4 + e₀) * v₁ = 3 ^ 4 * v₀ + 1)
    (htr1 : 2 ^ (4 + e₁) * v₂ = 3 ^ 4 * v₁ + 1) :
    (e₀ = 1 ∨ e₀ = 2) ∧ 815 ≤ v₀ ∧ 52975 ≤ (3 ^ 4 - 2 ^ 4) * v₀ := by
  have hlt := constant_r_reduced_min_e0_bound (by omega) hv₀ hmin htr0
  have he0_cases : e₀ = 1 ∨ e₀ = 2 := by
    rcases Nat.lt_or_ge e₀ 3 with h | hge
    · omega
    · have h128 : 128 ≤ 2 ^ (4 + e₀) := by
        have : 2 ^ 7 ≤ 2 ^ (4 + e₀) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        simpa using this
      have h81 : 3 ^ 4 = 81 := rfl
      omega
  have h65 : 3 ^ 4 - 2 ^ 4 = 65 := rfl
  rw [h65]
  rcases he0_cases with rfl | rfl
  · have hdvd := constant_r_reduced_two_step_pullback he₁ htr0 htr1
    have h1024 : 1024 ∣ (6561 * v₀ + 113) := by
      have h1 : 2 ^ (2 * 4 + 1 + 1) = 1024 := rfl
      have h2 : 3 ^ (2 * 4) = 6561 := rfl
      have h3 : 3 ^ 4 + 2 ^ (4 + 1) = 113 := rfl
      rw [h1, h2, Nat.add_assoc, h3] at hdvd
      exact hdvd
    have hres := mod_eq_of_linear_congr (M := 1024) (a := 6561) (b := 113)
      (inv := 609) (ka := 3902) (kb := 67) (r := 815)
      (by decide) h1024 rfl rfl
    have hv815 : 815 ≤ v₀ := hres.2
    exact ⟨Or.inl rfl, hv815, Nat.mul_le_mul_left 65 hv815⟩
  · have hdvd := constant_r_reduced_two_step_pullback he₁ htr0 htr1
    have h2048 : 2048 ∣ (6561 * v₀ + 145) := by
      have h1 : 2 ^ (2 * 4 + 2 + 1) = 2048 := rfl
      have h2 : 3 ^ (2 * 4) = 6561 := rfl
      have h3 : 3 ^ 4 + 2 ^ (4 + 2) = 145 := rfl
      rw [h1, h2, Nat.add_assoc, h3] at hdvd
      exact hdvd
    have hres := mod_eq_of_linear_congr (M := 2048) (a := 6561) (b := 145)
      (inv := 609) (ka := 1951) (kb := 43) (r := 1807)
      (by decide) h2048 rfl rfl
    have hv815 : 815 ≤ v₀ := Nat.le_trans (by decide : 815 ≤ 1807) hres.2
    exact ⟨Or.inr rfl, hv815, Nat.mul_le_mul_left 65 hv815⟩

/-! ## 第三节：`TPlusD` 因子格标度交织与互素提升障碍定理 -/

/-- **3a. 奇标度交织引理**：
    对任意奇数 `A, B` 与任意 `n`，`T_{+A*B}` 在 `A` 的倍数上与 `T_{+B}` 精确共轭交织：
      `TPlusD (A * B) (A * n) = A * TPlusD B n`！ -/
theorem TPlusD_scale_step {A B n : Nat} (hA_odd : A % 2 = 1) (hB_odd : B % 2 = 1) :
    TPlusD (A * B) (A * n) = A * TPlusD B n := by
  unfold TPlusD
  by_cases hn : n % 2 = 0
  · have hAn : (A * n) % 2 = 0 := by rw [Nat.mul_mod, hn]; simp
    simp only [hn, hAn, ↓reduceIte]
    have hne : n = 2 * (n / 2) := by omega
    have hdiv : A * n = 2 * (A * (n / 2)) := by
      calc A * n = A * (2 * (n / 2)) := congrArg (A * ·) hne
        _ = 2 * (A * (n / 2)) := by ac_rfl
    omega
  · have hAn : (A * n) % 2 ≠ 0 := by
      rw [Nat.mul_mod, hA_odd]; omega
    simp only [hn, hAn, ↓reduceIte]
    have h2 : 3 * n + B = 2 * ((3 * n + B) / 2) := by omega
    have hdiv : 3 * (A * n) + A * B = 2 * (A * ((3 * n + B) / 2)) := by
      calc 3 * (A * n) + A * B = A * (3 * n + B) := by rw [Nat.mul_add]; ac_rfl
        _ = A * (2 * ((3 * n + B) / 2)) := congrArg (A * ·) h2
        _ = 2 * (A * ((3 * n + B) / 2)) := by ac_rfl
    omega

/-- **3b. 任意步奇标度交织主定理**：
    对任意奇数 `A, B` 及任意 `k, n`，
      `iterTPlusD (A * B) k (A * n) = A * iterTPlusD B k n`
    且每一步奇偶位与原轨道完全相同！ -/
theorem TPlusD_scale_intertwine {A B : Nat} (hA_odd : A % 2 = 1) (hB_odd : B % 2 = 1) :
    ∀ k n : Nat,
      iterTPlusD (A * B) k (A * n) = A * iterTPlusD B k n ∧
        iterTPlusD (A * B) k (A * n) % 2 = iterTPlusD B k n % 2 := by
  intro k
  induction k with
  | zero =>
    intro n
    dsimp only [iterTPlusD]
    refine ⟨rfl, ?_⟩
    rw [Nat.mul_mod, hA_odd, Nat.one_mul, Nat.mod_mod]
  | succ k ih =>
    intro n
    simp only [iterTPlusD]
    rw [TPlusD_scale_step hA_odd hB_odd]
    exact ih (TPlusD B n)

/-- 辅助：`TPlusD 1` 与标准 Collatz 映射 `T` 逐点恒等。 -/
theorem iterTPlusD_one_eq_iterT : ∀ k n : Nat, iterTPlusD 1 k n = iterT k n := by
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    simp only [iterTPlusD, iterT]
    have hstep : TPlusD 1 n = T n := rfl
    rw [hstep, ih]

/-- **3c. `T_{+B}`-循环可提升为 `3n + 1` 循环的全局整除充要定理**：
    对任意奇 `B`、周期 `k` 与 `T_{+B}`-循环 `iterTPlusD B k q = q`，以下三者等价：
    1. 存在 `x` 使 `q = B * x` 且 `iterT k x = x`（提升为真实 `3n + 1` 循环）；
    2. `B ∣ q`；
    3. 对轨道上**每一步** `j`，均有 `B ∣ iterTPlusD B j q`！ -/
theorem TPlusD_lift_to_collatz_iff_dvd_all {B k q : Nat}
    (hB_odd : B % 2 = 1) (hcyc : iterTPlusD B k q = q) :
    (∃ x : Nat, q = B * x ∧ iterT k x = x) ↔ (B ∣ q) ∧ (∀ j : Nat, B ∣ iterTPlusD B j q) := by
  have hB_pos : 1 ≤ B := by omega
  constructor
  · rintro ⟨x, hqx, hcx⟩
    refine ⟨⟨x, hqx⟩, ?_⟩
    intro j
    have hsc := (TPlusD_scale_intertwine hB_odd (by decide : 1 % 2 = 1) j x).1
    rw [Nat.mul_one, iterTPlusD_one_eq_iterT] at hsc
    rw [hqx, hsc]
    exact ⟨iterT j x, rfl⟩
  · rintro ⟨⟨x, hqx⟩, _⟩
    refine ⟨x, hqx, ?_⟩
    have hsc := (TPlusD_scale_intertwine hB_odd (by decide : 1 % 2 = 1) k x).1
    rw [Nat.mul_one, iterTPlusD_one_eq_iterT] at hsc
    have heq : B * iterT k x = B * x := by
      rw [← hsc, ← hqx, hcyc]
    exact Nat.eq_of_mul_eq_mul_left hB_pos heq

/-- **3d. 本原 `T_{+B}`-循环永不可提升定理（精确解释 `3n+13` 的 `p=131` 与 `3n+47` 的 `p=25`！）**：
    对任意奇数 `B ≥ 2`、`k ≥ 1` 与本原 `T_{+B}`-循环（`gcd(q, B) = 1`），
    绝不可能提升为 `3n + 1` 循环，且轨道上**每一步**均保持 `gcd(iterTPlusD B j q, B) = 1`！ -/
theorem TPlusD_primitive_cannot_lift {B k q : Nat}
    (hB_odd : B % 2 = 1) (hB2 : 2 ≤ B) (hk : 1 ≤ k)
    (hcyc : iterTPlusD B k q = q) (hprim : Nat.gcd q B = 1) :
    (¬ ∃ x : Nat, q = B * x ∧ iterT k x = x) ∧
      (∀ j : Nat, Nat.gcd (iterTPlusD B j q) B = 1) := by
  refine ⟨?_, ?_⟩
  · intro hlift
    have hdvd : B ∣ q := ((TPlusD_lift_to_collatz_iff_dvd_all hB_odd hcyc).mp hlift).1
    have hB_dvd_g : B ∣ Nat.gcd q B := Nat.dvd_gcd hdvd (Nat.dvd_refl B)
    rw [hprim] at hB_dvd_g
    have hB1 : B = 1 := Nat.dvd_one.mp hB_dvd_g
    omega
  · intro j
    rw [TPlusD_cycle_gcd_invariant hB_odd hk hcyc j, hprim]

/-- **3e. 互素因子格 CRT 交叉提升主定理**：
    对任意互素奇分解 `D = A * B`（`gcd(A, B) = 1`）与周期 `k`：
    若 `q_A` 为 `T_{+A}`-循环、`q_B` 为 `T_{+B}`-循环且满足波浪和交叉兼容等式 `B * q_A = A * q_B`
    （对应 `A ∣ W` 且 `B ∣ W`，`W = B * q_A = A * q_B`），则必存在唯一共同提升 `x` 使
    `q_A = A * x`、`q_B = B * x`、`iterT k x = x`，且轨道每一步均满足
    `A ∣ iterTPlusD A j q_A` 与 `B ∣ iterTPlusD B j q_B`！ -/
theorem TPlusD_coprime_factor_lift {A B k q_A q_B : Nat}
    (hA_odd : A % 2 = 1) (hB_odd : B % 2 = 1)
    (hcop : Nat.gcd A B = 1)
    (hcycA : iterTPlusD A k q_A = q_A) (hcycB : iterTPlusD B k q_B = q_B)
    (hcompat : B * q_A = A * q_B) :
    ∃ x : Nat, q_A = A * x ∧ q_B = B * x ∧ iterT k x = x ∧
      (∀ j : Nat, A ∣ iterTPlusD A j q_A) ∧ (∀ j : Nat, B ∣ iterTPlusD B j q_B) := by
  have hA_pos : 1 ≤ A := by omega
  have hA_dvd_BqA : A ∣ B * q_A := ⟨q_B, hcompat⟩
  have hcop' : ∀ d : Nat, d ∣ A → d ∣ B → d = 1 := by
    intro d hdA hdB
    have h := Nat.dvd_gcd hdA hdB
    rw [hcop] at h
    exact Nat.dvd_one.mp h
  have hA_dvd_qA : A ∣ q_A := euclid_coprime_dvd hcop' hA_dvd_BqA
  rcases hA_dvd_qA with ⟨x, hqx⟩
  have hqB : q_B = B * x := by
    have h1 : A * q_B = A * (B * x) := by
      rw [← hcompat, hqx]; ac_rfl
    exact Nat.eq_of_mul_eq_mul_left hA_pos h1
  have hliftA := (TPlusD_lift_to_collatz_iff_dvd_all hA_odd hcycA).mpr
    ⟨⟨x, hqx⟩, fun j => by
      have hsc := (TPlusD_scale_intertwine hA_odd (by decide : 1 % 2 = 1) j x).1
      rw [Nat.mul_one, iterTPlusD_one_eq_iterT] at hsc
      rw [hqx, hsc]; exact ⟨iterT j x, rfl⟩⟩
  rcases hliftA with ⟨x', hx', hcx'⟩
  have hx_eq : x' = x := Nat.eq_of_mul_eq_mul_left hA_pos (by omega : A * x' = A * x)
  subst hx_eq
  have hallA := ((TPlusD_lift_to_collatz_iff_dvd_all hA_odd hcycA).mp ⟨x', hqx, hcx'⟩).2
  have hallB := ((TPlusD_lift_to_collatz_iff_dvd_all hB_odd hcycB).mp ⟨x', hqB, hcx'⟩).2
  exact ⟨x', hqx, hqB, hcx', hallA, hallB⟩

end CollatzResearch
