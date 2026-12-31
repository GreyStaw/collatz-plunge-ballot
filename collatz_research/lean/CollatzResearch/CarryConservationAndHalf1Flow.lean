import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.BlockCircuit
import CollatzResearch.BlockCircuitGeneral
import CollatzResearch.BlockCircuitExact
import CollatzResearch.WaveCyclotomicRepulsion
import CollatzResearch.Half1Reduction
import CollatzResearch.FiniteFieldLoopAndCarry
import CollatzResearch.DualValuationAndAdelicObstruction
import CollatzResearch.AntipodalAndCyclotomicObstruction

/-!
# Round 12: 精确二进制进位守恒定律、高比特进位超额与半壁 I `3n-1` 预周期下界定理

本模块严格遵守**零穷举法证明铁律**（纯结构归纳、代数恒等式与反证法，零 Mathlib 依赖，零 `sorryAx`），
统一推进半壁 II（队列 A2）与半壁 I（队列 B1-阶段2）：

1. **精确 Kummer 进位计数与 `3n+1` vs `3n-1` 精确 `+1 / 0` 符号不对称**
   （`carryCount`, `hammingWeight_T_odd`, `hammingWeight_TMinus_odd`）：
   - 对一切奇数 `x`：
     - `3n+1`：`s₂(T(x)) + κ₊(x) = 2·s₂(x) + 1`（`κ₊(x) = carryCount (2x+1) x`）；
     - `3n-1`：`s₂(T₋(x)) + κ₋(x) = 2·s₂(x)`（`κ₋(x) = carryCount (2x-1) x`，严格少 `+1`！）。
2. **双路进位精确下界（尾零瀑布 + 尾 1 瀑布）**
   （`carryCount_ge_pow2_dvd_odd_odd`, `carryCount_three_mul_add_one_ge_pow2`, `carryCount_blockX_ge_r_add_one`）：
   - 对任意奇对 `A, B` 与 `2^a ∣ (A + B)`，必有 `a ≤ carryCount A B`（每个尾零强制产生一次进位！）；
   - 对任意块起点 `x = 2^r · u - 1`（`r ≥ 1, u` 奇），精确证出 `r + 1 ≤ carryCount (2x+1) x`！
3. **全局轨道 & 循环进位守恒主定理与非平凡循环严格高比特进位超额**
   （`trajectory_carry_conservation`, `cycle_carry_conservation`, `tminus_cycle_carry_conservation`,
     `block_orbitCarrySum_ge`, `nontrivial_cycle_high_carry_excess`）：
   - 对一切轨道长度 `k` 与起点 `n`：`s₂(T^k(n)) + ∑ κ₊ = s₂(n) + ∑ s₂ + S_k(n)`；
   - 对一切闭合 `3n+1` 循环：`∑ κ₊ = ∑ s₂ + S_k`；对照 `3n-1` 循环：`∑ κ₋ = ∑ s₂`；
   - 结合 `nontrivial_cycle_has_supercritical_block`，对一切非平凡 `m`-块循环（任意 `m ≥ 1`）证出：
     `∑ s₂ ≥ (k - S) + ∑ (triSum r_t + (r_t - 1)) ≥ (k - S) + 2`
     （而在平凡循环 `n = 1` 处精确取等 `s₂(1) = 1 = k - S`，零高比特进位超额！）。
4. **半壁 I 锐化指数天花板与 `3n-1` 预周期下界定理**
   （`pow2_sub_one_inEK_of_pow3_gt`, `tminus_trajectory_identity`,
     `inEKMinus_correctionTerm_upper_bound`, `tminus_inEK_orbit_lower_bound`）：
   - 只要 `2^K < 3^m`，则 `2^m - 1 ∈ E_K`（给出 `min(E_K) ≤ 2^{⌊K log₃ 2⌋+1} - 1` 且 `E_K` 恒非空）；
   - 对一切 `z ≥ 1` 与 `z ∈ E_K^{(-)}`（`3n-1` 严格选票集），无条件成立：
     `2 · z < 2 · T₋^K(z) + S_K^{(-)}(z)`，
     严格解释了实验观测中大整数 `z` 无法在 `< 2(z - c)` 个奇数步内落入 `{1, 5, 17}` 而不跌出 `E_K^{(-)}`！
-/

namespace CollatzResearch

/-! ## 第一节：精确 Kummer 进位计数与 `3n+1` vs `3n-1` 符号不对称 -/

/-- 二进制加法精确总进位数（Kummer 进位恒等式：`κ(a, b) = s₂(a) + s₂(b) - s₂(a + b)`）。 -/
def carryCount (a b : Nat) : Nat :=
  hammingWeight a + hammingWeight b - hammingWeight (a + b)

/-- Kummer 进位精确恒等式：`s₂(a + b) + κ(a, b) = s₂(a) + s₂(b)`。 -/
theorem hammingWeight_add_eq_carry (a b : Nat) :
    hammingWeight (a + b) + carryCount a b = hammingWeight a + hammingWeight b := by
  have hle := hammingWeight_add_le a b
  unfold carryCount
  omega

/-- **1a. `3n+1` 奇数步精确进位恒等式**：`s₂(3x + 1) + κ(2x + 1, x) = 2·s₂(x) + 1`。 -/
theorem hammingWeight_three_mul_add_one (x : Nat) :
    hammingWeight (3 * x + 1) + carryCount (2 * x + 1) x = 2 * hammingWeight x + 1 := by
  have hsplit : 3 * x + 1 = (2 * x + 1) + x := by omega
  rw [hsplit, hammingWeight_add_eq_carry, hammingWeight_two_mul_add_one]
  omega

/-- `3n+1` 单步奇数汉明权方程：`s₂(T(x)) + κ(2x + 1, x) = 2·s₂(x) + 1`。 -/
theorem hammingWeight_T_odd {x : Nat} (hodd : x % 2 = 1) :
    hammingWeight (T x) + carryCount (2 * x + 1) x = 2 * hammingWeight x + 1 := by
  have h2T : 2 * T x = 3 * x + 1 := by
    have h := step_identity x
    rw [hodd] at h
    simpa using h
  have hhw : hammingWeight (3 * x + 1) = hammingWeight (T x) := by
    rw [← h2T, hammingWeight_two_mul]
  rw [← hhw]
  exact hammingWeight_three_mul_add_one x

/-- `3n+1` 单步偶数汉明权不变性：`s₂(T(x)) = s₂(x)`。 -/
theorem hammingWeight_T_even {x : Nat} (heven : x % 2 = 0) :
    hammingWeight (T x) = hammingWeight x := by
  have h2T : 2 * T x = x := by
    have h := step_identity x
    rw [heven] at h
    simpa using h
  conv => rhs; rw [← h2T, hammingWeight_two_mul]

/-- **1b. `3n-1` 奇数步精确进位恒等式（精确揭示 `+1` vs `0` 符号不对称！）**：
    对一切奇数 `x`，`s₂(3x - 1) + κ(2x - 1, x) = 2·s₂(x)`（严格比 `3n+1` 少 `+1`！）。 -/
theorem hammingWeight_three_mul_sub_one_odd {x : Nat} (hodd : x % 2 = 1) :
    hammingWeight (3 * x - 1) + carryCount (2 * x - 1) x = 2 * hammingWeight x := by
  let m := x / 2
  have hx : x = 2 * m + 1 := by dsimp only [m]; omega
  have h2xm1 : 2 * x - 1 = 2 * (2 * m) + 1 := by omega
  have hhw_2xm1 : hammingWeight (2 * x - 1) = hammingWeight x := by
    rw [h2xm1, hammingWeight_two_mul_add_one, hammingWeight_two_mul]
    rw [hx, hammingWeight_two_mul_add_one]
  have hsplit : 3 * x - 1 = (2 * x - 1) + x := by omega
  rw [hsplit, hammingWeight_add_eq_carry, hhw_2xm1]
  omega

/-- `3n-1` 单步奇数汉明权方程：`s₂(T₋(x)) + κ(2x - 1, x) = 2·s₂(x)`。 -/
theorem hammingWeight_TMinus_odd {x : Nat} (hodd : x % 2 = 1) :
    hammingWeight (TMinus x) + carryCount (2 * x - 1) x = 2 * hammingWeight x := by
  have h2T : 2 * TMinus x = 3 * x - 1 := by
    unfold TMinus
    have hne : x % 2 ≠ 0 := by omega
    simp [hne]
    omega
  have hhw : hammingWeight (3 * x - 1) = hammingWeight (TMinus x) := by
    rw [← h2T, hammingWeight_two_mul]
  rw [← hhw]
  exact hammingWeight_three_mul_sub_one_odd hodd

/-- `3n-1` 单步偶数汉明权不变性：`s₂(T₋(x)) = s₂(x)`。 -/
theorem hammingWeight_TMinus_even {x : Nat} (heven : x % 2 = 0) :
    hammingWeight (TMinus x) = hammingWeight x := by
  have h2T : 2 * TMinus x = x := by
    unfold TMinus
    simp [heven]
    omega
  conv => rhs; rw [← h2T, hammingWeight_two_mul]

/-! ## 第二节：双路进位下界定理（尾零进位瀑布 & 尾 1 游程进位瀑布） -/

/-- **2a. 尾零进位瀑布定理**：
    对一切 `a : Nat` 与奇数 `A, B`，若 `2^a ∣ (A + B)`，则 `a ≤ carryCount A B`！
    （二进制加法中两个奇数相加得到的每一个尾零都必然强制触发一次进位。） -/
theorem carryCount_ge_pow2_dvd_odd_odd :
    ∀ a A B : Nat, A % 2 = 1 → B % 2 = 1 → 2 ^ a ∣ (A + B) → a ≤ carryCount A B := by
  intro a
  induction a with
  | zero =>
    intro _ _ _ _ _
    exact Nat.zero_le _
  | succ a ih =>
    intro A B hA hB hdvd
    let q := A / 2
    let r := B / 2
    have hAeq : A = 2 * q + 1 := by dsimp only [q]; omega
    have hBeq : B = 2 * r + 1 := by dsimp only [r]; omega
    have hsum : A + B = 2 * (q + r + 1) := by omega
    have hhwA : hammingWeight A = hammingWeight q + 1 := by
      rw [hAeq, hammingWeight_two_mul_add_one]
    have hhwB : hammingWeight B = hammingWeight r + 1 := by
      rw [hBeq, hammingWeight_two_mul_add_one]
    have hhwAB : hammingWeight (A + B) = hammingWeight (q + r + 1) := by
      rw [hsum, hammingWeight_two_mul]
    cases a with
    | zero =>
      -- a = 0 ⇒ 目标 1 ≤ carryCount A B
      have h1 := hammingWeight_succ_le (q + r)
      have h2 := hammingWeight_add_le q r
      unfold carryCount
      rw [hhwA, hhwB, hhwAB]
      omega
    | succ a' =>
      -- 2^(a'+2) ∣ 2*(q+r+1) ⇒ 2^(a'+1) ∣ (q+r+1)，故 q+r+1 为偶，q 与 r 奇偶相反！
      have hdvd' : 2 ^ (a' + 1) ∣ (q + r + 1) := by
        rcases hdvd with ⟨t, ht⟩
        rw [hsum, Nat.pow_succ, Nat.mul_comm (2 ^ (a' + 1)) 2, Nat.mul_assoc] at ht
        exact ⟨t, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ht⟩
      have heven : (q + r + 1) % 2 = 0 := by
        rcases hdvd' with ⟨t, ht⟩
        rw [ht, Nat.pow_succ]
        have h2 : 2 ^ a' * 2 * t = 2 * (2 ^ a' * t) := by ac_rfl
        rw [h2]; omega
      by_cases hq_even : q % 2 = 0
      · -- q 偶、r 奇 ⇒ q + 1 为奇且 s₂(q + 1) = s₂(q) + 1 精确成立！
        have hr_odd : r % 2 = 1 := by omega
        have hq1_odd : (q + 1) % 2 = 1 := by omega
        have hq1_hw : hammingWeight (q + 1) = hammingWeight q + 1 := by
          have hq2 : q = 2 * (q / 2) := by omega
          have hq2' : q + 1 = 2 * (q / 2) + 1 := by omega
          rw [hq2', hammingWeight_two_mul_add_one]
          conv => rhs; rw [hq2, hammingWeight_two_mul]
        have hsum' : (q + 1) + r = q + r + 1 := by omega
        have hrec := ih (q + 1) r hq1_odd hr_odd (by rwa [hsum'])
        have hcc_eq : carryCount A B = carryCount (q + 1) r + 1 := by
          unfold carryCount
          rw [hhwA, hhwB, hhwAB, hq1_hw, hsum']
          have hle := hammingWeight_add_le (q + 1) r
          rw [hsum'] at hle
          rw [hq1_hw] at hle
          omega
        omega
      · -- q 奇、r 偶 ⇒ r + 1 为奇且 s₂(r + 1) = s₂(r) + 1 精确成立！
        have hq_odd : q % 2 = 1 := by omega
        have hr_even : r % 2 = 0 := by omega
        have hr1_odd : (r + 1) % 2 = 1 := by omega
        have hr1_hw : hammingWeight (r + 1) = hammingWeight r + 1 := by
          have hr2 : r = 2 * (r / 2) := by omega
          have hr2' : r + 1 = 2 * (r / 2) + 1 := by omega
          rw [hr2', hammingWeight_two_mul_add_one]
          conv => rhs; rw [hr2, hammingWeight_two_mul]
        have hsum' : q + (r + 1) = q + r + 1 := by omega
        have hrec := ih q (r + 1) hq_odd hr1_odd (by rwa [hsum'])
        have hcc_eq : carryCount A B = carryCount q (r + 1) + 1 := by
          unfold carryCount
          rw [hhwA, hhwB, hhwAB, hr1_hw, hsum']
          have hle := hammingWeight_add_le q (r + 1)
          rw [hsum'] at hle
          rw [hr1_hw] at hle
          omega
        omega

/-- **2b. `3n+1` 尾零进位下界**：对任意奇数 `x`，若 `2^a ∣ (3x + 1)`，则 `a ≤ κ(2x+1, x)`。 -/
theorem carryCount_three_mul_add_one_ge_pow2 {x a : Nat}
    (hodd : x % 2 = 1) (hdvd : 2 ^ a ∣ (3 * x + 1)) :
    a ≤ carryCount (2 * x + 1) x := by
  have h1 : (2 * x + 1) % 2 = 1 := by omega
  have hsum : (2 * x + 1) + x = 3 * x + 1 := by omega
  exact carryCount_ge_pow2_dvd_odd_odd a (2 * x + 1) x h1 hodd (by rwa [hsum])

/-- **2c. `3n-1` 尾零进位下界**：对任意奇数 `x`，若 `2^a ∣ (3x - 1)`，则 `a ≤ κ(2x-1, x)`。 -/
theorem carryCount_three_mul_sub_one_ge_pow2 {x a : Nat}
    (hodd : x % 2 = 1) (hdvd : 2 ^ a ∣ (3 * x - 1)) :
    a ≤ carryCount (2 * x - 1) x := by
  have h1 : (2 * x - 1) % 2 = 1 := by omega
  have hsum : (2 * x - 1) + x = 3 * x - 1 := by omega
  exact carryCount_ge_pow2_dvd_odd_odd a (2 * x - 1) x h1 hodd (by rwa [hsum])

/-- **2d. 块起点尾 1 游程进位精确公式与下界**：
    对一切 `r ≥ 1` 与奇数 `u = 2m + 1`，令 `x = 2^r · u - 1`，精确成立：
    `carryCount (2x + 1) x = (r + 1) + carryCount (2m + 1) m`，特别地 `r + 1 ≤ carryCount (2x + 1) x`！ -/
theorem carryCount_blockX_exact {r u : Nat} (hr : 1 ≤ r) (hu_odd : u % 2 = 1) :
    let x := 2 ^ r * u - 1
    let m := u / 2
    carryCount (2 * x + 1) x = (r + 1) + carryCount (2 * m + 1) m ∧
    r + 1 ≤ carryCount (2 * x + 1) x := by
  dsimp only
  let x := 2 ^ r * u - 1
  let m := u / 2
  have hu_eq : u = 2 * m + 1 := by dsimp only [m]; omega
  have hu_pos : 1 ≤ u := by omega
  have hhw_x : hammingWeight x = hammingWeight m + r := by
    have h := hammingWeight_blockX r u hu_pos
    have hum : u - 1 = 2 * m := by omega
    rw [hum, hammingWeight_two_mul] at h
    exact h
  have h3x1 : 3 * x + 1 = 2 * (2 ^ (r - 1) * (3 * u) - 1) := by
    have hr' : r = (r - 1) + 1 := by omega
    have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv => lhs; rw [hr', Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (r - 1) * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu_pos
    dsimp only [x]
    rw [h2r]
    have h1 : 2 * 2 ^ (r - 1) * u = 2 * (2 ^ (r - 1) * u) := by ac_rfl
    have h2 : 2 ^ (r - 1) * (3 * u) = 3 * (2 ^ (r - 1) * u) := by ac_rfl
    rw [h1, h2]
    omega
  have hhw_3x1 : hammingWeight (3 * x + 1) = hammingWeight (3 * m + 1) + (r - 1) := by
    rw [h3x1, hammingWeight_two_mul]
    have h := hammingWeight_blockX (r - 1) (3 * u) (by omega)
    have h3u : 3 * u - 1 = 2 * (3 * m + 1) := by omega
    rw [h3u, hammingWeight_two_mul] at h
    exact h
  have hmain := hammingWeight_three_mul_add_one x
  have hm_id := hammingWeight_three_mul_add_one m
  have heq : carryCount (2 * x + 1) x = (r + 1) + carryCount (2 * m + 1) m := by
    rw [hhw_x, hhw_3x1] at hmain
    omega
  dsimp only [x, m] at heq
  exact ⟨heq, by omega⟩

/-! ## 第三节：全局轨道 & 循环进位守恒主定理与非平凡循环高比特进位超额 -/

/-- 轨道前 `k` 步中所有奇数步的汉明权总和 `∑_{j<k, b_j=1} s₂(T^j(n))`。 -/
def orbitS2Sum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    orbitS2Sum k n + if parity k n = 1 then hammingWeight (iterT k n) else 0

/-- 轨道前 `k` 步中所有奇数步的总进位数 `∑_{j<k, b_j=1} κ₊(T^j(n))`。 -/
def orbitCarrySum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    orbitCarrySum k n +
      if parity k n = 1 then carryCount (2 * iterT k n + 1) (iterT k n) else 0

/-- `orbitCarrySum` 可加性：`orbitCarrySum (k₁ + k₂) n = orbitCarrySum k₁ n + orbitCarrySum k₂ (T^{k₁}(n))`。 -/
theorem orbitCarrySum_add (k₁ k₂ n : Nat) :
    orbitCarrySum (k₁ + k₂) n = orbitCarrySum k₁ n + orbitCarrySum k₂ (iterT k₁ n) := by
  induction k₂ with
  | zero => simp [orbitCarrySum]
  | succ k₂ ih =>
    have h1 : k₁ + (k₂ + 1) = (k₁ + k₂) + 1 := by omega
    rw [h1]
    simp only [orbitCarrySum]
    have hp : parity (k₁ + k₂) n = parity k₂ (iterT k₁ n) := by
      unfold parity; rw [iterT_add]
    rw [ih, hp, iterT_add]
    omega

/-- **3a. 普遍轨道进位守恒定律（对一切 `k, n : Nat` 精确成立！）**：
    `s₂(T^k(n)) + orbitCarrySum k n = s₂(n) + orbitS2Sum k n + oddCount k n`。 -/
theorem trajectory_carry_conservation (k n : Nat) :
    hammingWeight (iterT k n) + orbitCarrySum k n =
      hammingWeight n + orbitS2Sum k n + oddCount k n := by
  induction k with
  | zero => simp [iterT, orbitCarrySum, orbitS2Sum, oddCount]
  | succ k ih =>
    rw [iterT_succ_right]
    simp only [orbitCarrySum, orbitS2Sum, oddCount]
    by_cases hodd : parity k n = 1
    · have hmod : iterT k n % 2 = 1 := hodd
      have hstep := hammingWeight_T_odd hmod
      simp only [hodd, ↓reduceIte]
      omega
    · have heven : iterT k n % 2 = 0 := by unfold parity at hodd; omega
      have hpar0 : parity k n = 0 := heven
      have hstep := hammingWeight_T_even heven
      simp only [hodd, ↓reduceIte, hpar0, Nat.add_zero]
      rw [hstep]
      exact ih

/-- **3b. 闭合 `3n+1` 循环精确进位守恒主定理**：
    对一切闭合循环 `iterT k n = n`，有 `orbitCarrySum k n = orbitS2Sum k n + oddCount k n`！ -/
theorem cycle_carry_conservation {k n : Nat} (hcyc : iterT k n = n) :
    orbitCarrySum k n = orbitS2Sum k n + oddCount k n := by
  have h := trajectory_carry_conservation k n
  rw [hcyc] at h
  omega

/-- `3n-1` 轨道前 `k` 步奇数步汉明权总和与总进位数。 -/
def parityMinus (k n : Nat) : Nat := (iterTMinus k n) % 2

def orbitS2SumMinus : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    orbitS2SumMinus k n + if parityMinus k n = 1 then hammingWeight (iterTMinus k n) else 0

def orbitCarrySumMinus : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    orbitCarrySumMinus k n +
      if parityMinus k n = 1 then carryCount (2 * iterTMinus k n - 1) (iterTMinus k n) else 0

theorem iterTMinus_succ_right (k n : Nat) :
    iterTMinus (k + 1) n = TMinus (iterTMinus k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (TMinus n)

/-- **3c. 对照试金石：`3n-1` 轨道与闭合循环精确进位守恒定律（无 `+ oddCount` 项！）**：
    对一切 `3n-1` 闭合循环 `iterTMinus k n = n`，精确成立 `orbitCarrySumMinus k n = orbitS2SumMinus k n`。 -/
theorem tminus_trajectory_carry_conservation (k n : Nat) :
    hammingWeight (iterTMinus k n) + orbitCarrySumMinus k n =
      hammingWeight n + orbitS2SumMinus k n := by
  induction k with
  | zero => simp [iterTMinus, orbitCarrySumMinus, orbitS2SumMinus]
  | succ k ih =>
    rw [iterTMinus_succ_right]
    simp only [orbitCarrySumMinus, orbitS2SumMinus]
    by_cases hodd : parityMinus k n = 1
    · have hmod : iterTMinus k n % 2 = 1 := hodd
      have hstep := hammingWeight_TMinus_odd hmod
      simp only [hodd, ↓reduceIte]
      omega
    · have heven : iterTMinus k n % 2 = 0 := by unfold parityMinus at hodd; omega
      have hstep := hammingWeight_TMinus_even heven
      simp only [hodd, ↓reduceIte, Nat.add_zero]
      rw [hstep]
      exact ih

theorem tminus_cycle_carry_conservation {k n : Nat} (hcyc : iterTMinus k n = n) :
    orbitCarrySumMinus k n = orbitS2SumMinus k n := by
  have h := tminus_trajectory_carry_conservation k n
  rw [hcyc] at h
  omega

/-- 辅助：沿长度为 `r` 的奇数游程 `x = 2^r * u - 1` 前 `t ≤ r` 步的精确形态。 -/
private theorem odd_run_step_exact (r u : Nat) (hu : 1 ≤ u) :
    ∀ t, t ≤ r → iterT t (2 ^ r * u - 1) = 2 ^ (r - t) * (3 ^ t * u) - 1 := by
  intro t
  induction t with
  | zero => intro _; simp [iterT]
  | succ t ih =>
    intro hle
    rw [iterT_succ_right, ih (by omega)]
    have hrt : r - t = (r - (t + 1)) + 1 := by omega
    have hpow2 : 2 ^ (r - t) = 2 * 2 ^ (r - (t + 1)) := by
      rw [hrt, Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (r - (t + 1)) * (3 ^ t * u) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) hu)
    have hval : 2 ^ (r - t) * (3 ^ t * u) - 1 = 2 * (2 ^ (r - (t + 1)) * (3 ^ t * u) - 1) + 1 := by
      rw [hpow2]
      have ha : 2 * 2 ^ (r - (t + 1)) * (3 ^ t * u) = 2 * (2 ^ (r - (t + 1)) * (3 ^ t * u)) := by ac_rfl
      rw [ha]; omega
    rw [hval, T_odd]
    have h3 : 3 ^ (t + 1) * u = 3 * (3 ^ t * u) := by rw [Nat.pow_succ]; ac_rfl
    have hmul : 2 ^ (r - (t + 1)) * (3 ^ (t + 1) * u) = 3 * (2 ^ (r - (t + 1)) * (3 ^ t * u)) := by
      rw [h3]; ac_rfl
    rw [hmul]
    omega

/-- 辅助：块前 `r - 1` 个奇数步累计进位下界 `∑_{j=0}^{r-2} (r - j + 1)`。 -/
private theorem odd_run_prefix_carry_ge (u : Nat) (hu_odd : u % 2 = 1) :
    ∀ r t, t ≤ r →
      (∀ d, d < t → 2 ≤ r - d) →
      t * (r + 1) - triSum t ≤ orbitCarrySum t (2 ^ r * u - 1) := by
  intro r t
  induction t with
  | zero => intro _ _; simp [triSum, orbitCarrySum]
  | succ t ih =>
    intro hle hge2
    have hprev := ih (by omega) (fun d hd => hge2 d (by omega))
    have hrt_ge2 : 2 ≤ r - t := hge2 t (by omega)
    have hu_pos : 1 ≤ u := by omega
    have hstep_val := odd_run_step_exact r u hu_pos t (by omega)
    have h3u_odd : (3 ^ t * u) % 2 = 1 := by
      have h3o : 3 ^ t % 2 = 1 := by
        clear hle hge2 hprev hrt_ge2 hstep_val ih
        induction t with
        | zero => simp
        | succ m ihm => rw [Nat.pow_succ, Nat.mul_mod, ihm]
      rw [Nat.mul_mod, h3o, hu_odd]
    have hx_odd : parity t (2 ^ r * u - 1) = 1 := by
      unfold parity
      rw [hstep_val]
      have h2e : 2 ^ (r - t) % 2 = 0 := by
        have h1 : r - t = (r - t - 1) + 1 := by omega
        rw [h1, Nat.pow_succ]; omega
      have hpos : 1 ≤ 2 ^ (r - t) * (3 ^ t * u) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) hu_pos)
      have hmul_e : (2 ^ (r - t) * (3 ^ t * u)) % 2 = 0 := by
        rw [Nat.mul_mod, h2e]; simp
      omega
    have hcc := (carryCount_blockX_exact (by omega : 1 ≤ r - t) h3u_odd).2
    simp only [orbitCarrySum, hx_odd, ↓reduceIte, hstep_val]
    have htri : triSum (t + 1) = triSum t + t := rfl
    have hle_tri : triSum t ≤ t * (r + 1) := by
      clear hprev hstep_val h3u_odd hx_odd hcc ih
      have : ∀ k, k ≤ r → triSum k ≤ k * (r + 1) := by
        intro k
        induction k with
        | zero => intro _; simp [triSum]
        | succ k ihk =>
          intro hkr
          have h1 := ihk (by omega)
          change triSum k + k ≤ (k + 1) * (r + 1)
          rw [Nat.add_mul, Nat.one_mul]
          omega
      exact this t (by omega)
    rw [htri, Nat.add_mul, Nat.one_mul]
    omega

/-- 辅助：`triSum n + triSum (n + 1) = n * n`。 -/
private theorem triSum_add_succ (n : Nat) :
    triSum n + triSum (n + 1) = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (triSum n + n) + (triSum (n + 1) + (n + 1)) = (n + 1) * (n + 1)
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- **3d. 单块累计进位精确超额下界定理**：
    对任意块 `(r, e)`（`r ≥ 1, e ≥ 1`）与奇数 `u` 满足 `2^e ∣ (3^r * u - 1)`，
    块内总进位精确满足：`(r + e) + triSum r + (r - 1) ≤ orbitCarrySum (r + e) (2^r * u - 1)`！ -/
theorem block_orbitCarrySum_ge {r e u : Nat} (hr : 1 ≤ r)
    (hu_odd : u % 2 = 1) (heven_run : 2 ^ e ∣ (3 ^ r * u - 1)) :
    (r + e) + triSum r + (r - 1) ≤ orbitCarrySum (r + e) (2 ^ r * u - 1) := by
  have hu_pos : 1 ≤ u := by omega
  have hpref := odd_run_prefix_carry_ge u hu_odd r (r - 1) (by omega) (fun d hd => by omega)
  -- 第 r - 1 步（最后一步奇数步）进位 ≥ e + 1
  have hlast_val := odd_run_step_exact r u hu_pos (r - 1) (by omega)
  have hrm : r - (r - 1) = 1 := by omega
  rw [hrm, Nat.pow_one] at hlast_val
  have hlast_odd : parity (r - 1) (2 ^ r * u - 1) = 1 := by
    unfold parity; rw [hlast_val]
    have hpos : 1 ≤ 3 ^ (r - 1) * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu_pos
    omega
  have hlast_dvd : 2 ^ (e + 1) ∣ (3 * iterT (r - 1) (2 ^ r * u - 1) + 1) := by
    rw [hlast_val]
    have h3r : 3 * (2 * (3 ^ (r - 1) * u) - 1) + 1 = 2 * (3 ^ r * u - 1) := by
      have hr' : r = (r - 1) + 1 := by omega
      have hpow : 3 ^ r = 3 * 3 ^ (r - 1) := by
        conv => lhs; rw [hr', Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 3 ^ (r - 1) * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu_pos
      rw [hpow]
      have ha : 3 * 3 ^ (r - 1) * u = 3 * (3 ^ (r - 1) * u) := by ac_rfl
      rw [ha]; omega
    rw [h3r]
    rcases heven_run with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [hq, Nat.pow_succ]; ac_rfl
  have hlast_cc : e + 1 ≤ carryCount (2 * iterT (r - 1) (2 ^ r * u - 1) + 1)
      (iterT (r - 1) (2 ^ r * u - 1)) :=
    carryCount_three_mul_add_one_ge_pow2 hlast_odd hlast_dvd
  have hsplit_r : r = (r - 1) + 1 := by omega
  have hcc_r : orbitCarrySum r (2 ^ r * u - 1) =
      orbitCarrySum (r - 1) (2 ^ r * u - 1) +
      carryCount (2 * iterT (r - 1) (2 ^ r * u - 1) + 1) (iterT (r - 1) (2 ^ r * u - 1)) := by
    conv => lhs; arg 1; rw [hsplit_r]
    simp only [orbitCarrySum, hlast_odd, ↓reduceIte]
  have hmon : orbitCarrySum r (2 ^ r * u - 1) ≤ orbitCarrySum (r + e) (2 ^ r * u - 1) := by
    rw [orbitCarrySum_add]; omega
  -- 精确恒等式：triSum (r - 1) + triSum r = (r - 1)^2，
  -- 而 (r - 1) * (r + 1) = (r - 1)^2 + 2*(r - 1)，
  -- 故 (r - 1) * (r + 1) - triSum (r - 1) + (e + 1) = (r + e) + triSum r + (r - 1)！
  have htri := triSum_add_succ (r - 1)
  rw [← hsplit_r] at htri
  have hmul_expand : (r - 1) * (r + 1) = (r - 1) * (r - 1) + 2 * (r - 1) := by
    have hr1 : r + 1 = (r - 1) + 2 := by omega
    rw [hr1, Nat.mul_add, Nat.mul_comm (r - 1) 2]
  omega

/-- 块链高比特进位超额总和：`∑_{b ∈ bs} (triSum b.r + (b.r - 1))`。 -/
def chainCarryExcess : List Block → Nat
  | [] => 0
  | b :: rest => (triSum b.r + (b.r - 1)) + chainCarryExcess rest

/-- 沿任意合法块链的累计进位下界：`sumRE bs + chainCarryExcess bs ≤ orbitCarrySum (sumRE bs) x₀`。 -/
theorem validChain_orbitCarrySum_ge :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ b.u % 2 = 1) →
      ∀ b0 rest, bs = b0 :: rest →
      sumRE bs + chainCarryExcess bs ≤ orbitCarrySum (sumRE bs) (blockX b0) := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hu_end hall b0 rest' heq
    cases heq
    have hb_prop := hall b (List.mem_cons_self _ _)
    have hr : 1 ≤ b.r := hb_prop.1
    have hu_odd : b.u % 2 = 1 := hb_prop.2
    have hu_pos : 1 ≤ b.u := by omega
    cases rest with
    | nil =>
      rcases hvc with ⟨he, htr⟩
      have heven_run : 2 ^ b.e ∣ (3 ^ b.r * b.u - 1) := by
        refine ⟨2 ^ r_end * u_end - 1, ?_⟩
        have hpos1 : 1 ≤ 2 ^ r_end * u_end :=
          Nat.mul_pos (Nat.pow_pos (by decide)) hu_end
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_add]
        omega
      have hblk := block_orbitCarrySum_ge hr hu_odd heven_run
      simp only [sumRE, chainCarryExcess, blockX, Nat.add_zero]
      omega
    | cons b1 tail =>
      rcases hvc with ⟨he, htr, hrest⟩
      have hb1_prop := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hb1_u : 1 ≤ b1.u := by omega
      have heven_run : 2 ^ b.e ∣ (3 ^ b.r * b.u - 1) := by
        refine ⟨blockX b1, ?_⟩
        have hpos1 : 1 ≤ 2 ^ b1.r * b1.u := Nat.mul_pos (Nat.pow_pos (by decide)) hb1_u
        dsimp only [blockX]
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_add]
        omega
      have hblk := block_orbitCarrySum_ge hr hu_odd heven_run
      have hnext_x : iterT (b.r + b.e) (blockX b) = blockX b1 := by
        have hodd_step := odd_run_step_exact b.r b.u hu_pos b.r (Nat.le_refl _)
        rw [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at hodd_step
        have hpos1 : 1 ≤ 2 ^ b1.r * b1.u := Nat.mul_pos (Nat.pow_pos (by decide)) hb1_u
        have hmul_x : 2 ^ b.e * blockX b1 = 3 ^ b.r * b.u - 1 := by
          dsimp only [blockX]
          rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_add]
          omega
        have heven_iter : ∀ e y, iterT e (2 ^ e * y) = y := by
          intro e
          induction e with
          | zero => intro y; simp [iterT]
          | succ e ihe =>
            intro y
            have h1 : 2 ^ (e + 1) * y = 2 * (2 ^ e * y) := by rw [Nat.pow_succ]; ac_rfl
            have hstep : iterT (e + 1) (2 ^ (e + 1) * y) = iterT e (T (2 ^ (e + 1) * y)) := rfl
            rw [hstep, h1, T_even, ihe y]
        rw [iterT_add]
        change iterT b.e (iterT b.r (2 ^ b.r * b.u - 1)) = blockX b1
        rw [hodd_step, ← hmul_x, heven_iter]
      have hall_tail : ∀ x ∈ b1 :: tail, 1 ≤ x.r ∧ x.u % 2 = 1 :=
        fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hrec := ih r_end u_end hrest hu_end hall_tail b1 tail rfl
      have hsumRE : sumRE (b :: b1 :: tail) = (b.r + b.e) + sumRE (b1 :: tail) := rfl
      have hcex : chainCarryExcess (b :: b1 :: tail) =
          (triSum b.r + (b.r - 1)) + chainCarryExcess (b1 :: tail) := rfl
      rw [hsumRE, hcex, orbitCarrySum_add, hnext_x]
      change (b.r + b.e) + sumRE (b1 :: tail) + ((triSum b.r + (b.r - 1)) + chainCarryExcess (b1 :: tail)) ≤
        orbitCarrySum (b.r + b.e) (2 ^ b.r * b.u - 1) + orbitCarrySum (sumRE (b1 :: tail)) (blockX b1)
      omega

/-- 辅助：只要块表中存在至少一块 `b.r ≥ 2`，则 `2 ≤ chainCarryExcess bs`。 -/
private theorem chainCarryExcess_ge_two_of_exists_r_ge2 :
    ∀ bs : List Block, (∃ b ∈ bs, 2 ≤ b.r) → 2 ≤ chainCarryExcess bs := by
  intro bs
  induction bs with
  | nil => rintro ⟨_, h, _⟩; cases h
  | cons b rest ih =>
    rintro ⟨x, hx, hxr⟩
    simp only [chainCarryExcess]
    cases hx with
    | head =>
      have htri : 1 ≤ triSum b.r := by
        have hr' : b.r = (b.r - 2) + 2 := by omega
        rw [hr']
        clear ih hxr
        induction (b.r - 2) with
        | zero => decide
        | succ k ihk =>
          change 1 ≤ triSum (k + 2) + (k + 2)
          omega
      omega
    | tail _ hmem =>
      have := ih ⟨x, hmem, hxr⟩
      omega

/-- **3e. 非平凡 `m`-块循环全局汉明权与严格高比特进位超额主定理（任意 `m ≥ 1`，零穷举！）**：
    对一切非平凡闭合正整数 `m`-块循环（每块 `r ≥ 1, e ≥ 1, u` 奇，且块起点 `≥ 3`）：
    1) `orbitS2Sum k x₀ ≥ (k - S) + chainCarryExcess (b0 :: bs)`；
    2) **严格高比特进位超额**：`2 ≤ chainCarryExcess (b0 :: bs)` 且 `orbitS2Sum k x₀ ≥ (k - S) + 2`！
    （对照：平凡循环 `n = 1` 恰满足 `orbitS2Sum 2 1 = 1 = 2 - 1`，高比特进位超额为 `0`！） -/
theorem nontrivial_cycle_high_carry_excess (b0 : Block) (bs : List Block)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ b.u % 2 = 1)
    (hge3 : ∀ b ∈ b0 :: bs, 3 ≤ blockX b) :
    let k := sumRE (b0 :: bs)
    let S := sumR (b0 :: bs)
    let x₀ := blockX b0
    (k - S) + chainCarryExcess (b0 :: bs) ≤ orbitS2Sum k x₀ ∧
    2 ≤ chainCarryExcess (b0 :: bs) ∧
    (k - S) + 2 ≤ orbitS2Sum k x₀ := by
  have hb0 := hall b0 (List.mem_cons_self _ _)
  have hall_pos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u := by
    intro b hb
    have h := hall b hb
    exact ⟨h.1, h.2.1, by omega⟩
  have htr_unif := validChain_trajectory_eq_waveSum b0 bs b0.r b0.u hcyc hall_pos hb0.1 (by omega)
  have hcons := cycle_carry_conservation htr_unif.1
  have hall_ru : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ b.u % 2 = 1 := fun b hb =>
    ⟨(hall b hb).1, (hall b hb).2.2⟩
  have hcc_ge := validChain_orbitCarrySum_ge (b0 :: bs) b0.r b0.u hcyc (by omega) hall_ru b0 bs rfl
  have hsup := nontrivial_cycle_has_supercritical_block b0 bs hall_pos hge3 hcyc
  obtain ⟨b_s, hb_mem, _, hbr2, _⟩ := hsup
  have hex_ge2 : 2 ≤ chainCarryExcess (b0 :: bs) :=
    chainCarryExcess_ge_two_of_exists_r_ge2 (b0 :: bs) ⟨b_s, hb_mem, hbr2⟩
  dsimp only
  dsimp only [blockX] at hcc_ge ⊢
  rw [htr_unif.2.1] at hcons
  have hS_le_k : sumR (b0 :: bs) ≤ sumRE (b0 :: bs) := by
    clear hcyc hall hge3 hb0 hall_pos htr_unif hcons hall_ru hcc_ge hex_ge2 hb_mem hbr2
    induction (b0 :: bs) with
    | nil => simp [sumR, sumRE]
    | cons b r ih => simp [sumR, sumRE]; omega
  omega

/-! ## 第四节：半壁 I 锐化指数天花板与 `3n-1` 预周期下界定理 -/

/-- 辅助：`oddCount` 对步长单调非减。 -/
private theorem oddCount_mono {j₁ j₂ n : Nat} (hle : j₁ ≤ j₂) :
    oddCount j₁ n ≤ oddCount j₂ n := by
  have h : j₂ = j₁ + (j₂ - j₁) := by omega
  rw [h, oddCount_add]
  omega

/-- **4a. 半壁 I 正侧全 1 锐化天花板定理**：
    对一切 `K ≥ 1` 与 `m ≥ 1`，只要 `2^K < 3^m`，则正整数 `2^m - 1` 必然属于 `E_K`！
    （立得 `E_K` 对一切 `K ≥ 1` 非空，且 `min(E_K) ≤ 2^{⌊K log₃ 2⌋ + 1} - 1`。） -/
theorem pow2_sub_one_inEK_of_pow3_gt {K m : Nat} (hgt : 2 ^ K < 3 ^ m) :
    InEK K (2 ^ m - 1) := by
  -- 前 m 步每步均为奇数步，故 ∀ t ≤ m, oddCount t (2^m - 1) = t
  have hodd_m : ∀ t, t ≤ m → oddCount t (2 ^ m - 1) = t := by
    intro t
    induction t with
    | zero => intro _; simp [oddCount]
    | succ t ih =>
      intro hle
      simp only [oddCount]
      rw [ih (by omega)]
      have hval := odd_run_step_exact m 1 (by decide) t (by omega)
      rw [Nat.mul_one, Nat.mul_one] at hval
      have hp : parity t (2 ^ m - 1) = 1 := by
        unfold parity; rw [hval]
        have h2e : 2 ^ (m - t) % 2 = 0 := by
          have h1 : m - t = (m - t - 1) + 1 := by omega
          rw [h1, Nat.pow_succ]; omega
        have hpos : 1 ≤ 2 ^ (m - t) * 3 ^ t :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
        have hm2 : (2 ^ (m - t) * 3 ^ t) % 2 = 0 := by
          rw [Nat.mul_mod, h2e]; simp
        omega
      rw [hp]
  intro j hj1 hjK
  by_cases hjm : j ≤ m
  · rw [hodd_m j hjm]
    -- 2^j < 3^j 对一切 j ≥ 1 成立
    clear hgt hodd_m hjK hjm
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero => decide
      | succ j' =>
        have hprev := ih (by omega)
        rw [Nat.pow_succ 2 (j' + 1), Nat.pow_succ 3 (j' + 1)]
        have hpos : 0 < 2 ^ (j' + 1) := Nat.pow_pos (by decide)
        omega
  · have hmj : m ≤ j := by omega
    have hS_ge : m ≤ oddCount j (2 ^ m - 1) := by
      have hmon := oddCount_mono (n := 2 ^ m - 1) hmj
      rw [hodd_m m (Nat.le_refl m)] at hmon
      exact hmon
    have h2le : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hjK
    have h3le : 3 ^ m ≤ 3 ^ oddCount j (2 ^ m - 1) := Nat.pow_le_pow_right (by decide) hS_ge
    omega

/-- `3n-1` 奇数步计数与校正和及严格选票集 `InEKMinus`。 -/
def oddCountMinus : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => oddCountMinus k n + parityMinus k n

def correctionTermMinus : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    if parityMinus k n = 0 then
      correctionTermMinus k n
    else
      3 * correctionTermMinus k n + 2 ^ k

def InEKMinus (K n : Nat) : Prop :=
  ∀ j : Nat, 1 ≤ j → j ≤ K → 2 ^ j < 3 ^ oddCountMinus j n

/-- 辅助：`1 ≤ n → 1 ≤ iterTMinus k n`。 -/
private theorem iterTMinus_pos (k : Nat) {n : Nat} (hn : 1 ≤ n) : 1 ≤ iterTMinus k n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [iterTMinus_succ_right]
    unfold TMinus
    by_cases h : iterTMinus k n % 2 = 0
    · simp [h]; omega
    · simp [h]; omega

/-- **4b. `3n-1` 精确轨道恒等式（免减法纯 Nat 版）**：
    对一切 `k : Nat` 与 `n ≥ 1`，精确成立 `2^k · T₋^k(n) + C_k^{(-)}(n) = 3^{S_k^{(-)}(n)} · n`。 -/
theorem tminus_trajectory_identity (k : Nat) {n : Nat} (hn : 1 ≤ n) :
    2 ^ k * iterTMinus k n + correctionTermMinus k n = 3 ^ oddCountMinus k n * n := by
  induction k with
  | zero => simp [iterTMinus, correctionTermMinus, oddCountMinus]
  | succ k ih =>
    rw [iterTMinus_succ_right]
    have hpos := iterTMinus_pos k hn
    simp only [oddCountMinus, correctionTermMinus]
    by_cases hp : parityMinus k n = 0
    · have hmod0 : iterTMinus k n % 2 = 0 := hp
      have h2T : 2 * TMinus (iterTMinus k n) = iterTMinus k n := by
        unfold TMinus; simp [hmod0]; omega
      simp only [hp, ↓reduceIte, Nat.add_zero]
      have hL : 2 ^ (k + 1) * TMinus (iterTMinus k n) = 2 ^ k * iterTMinus k n := by
        rw [Nat.pow_succ, Nat.mul_assoc, h2T]
      rw [hL]
      exact ih
    · have hp1 : parityMinus k n = 1 := by unfold parityMinus at hp ⊢; omega
      have hmod_ne : iterTMinus k n % 2 ≠ 0 := by unfold parityMinus at hp; exact hp
      have h2T : 2 * TMinus (iterTMinus k n) + 1 = 3 * iterTMinus k n := by
        unfold TMinus; simp [hmod_ne]; omega
      rw [hp1]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      have hL : 2 ^ (k + 1) * TMinus (iterTMinus k n) + 2 ^ k = 3 * (2 ^ k * iterTMinus k n) := by
        have h1 : 2 ^ (k + 1) * TMinus (iterTMinus k n) + 2 ^ k =
            2 ^ k * (2 * TMinus (iterTMinus k n) + 1) := by
          rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]; ac_rfl
        rw [h1, h2T]; ac_rfl
      have hmul3 := congrArg (3 * ·) ih
      dsimp only at hmul3
      rw [Nat.mul_add] at hmul3
      have hR : 3 * (3 ^ oddCountMinus k n * n) = 3 ^ (oddCountMinus k n + 1) * n := by
        rw [Nat.pow_succ]; ac_rfl
      rw [hR] at hmul3
      omega

/-- **4c. `3n-1` 选票校正和锐化上界**：对一切 `K ≥ 1` 与 `InEKMinus K z`，
    `2 · C_K^{(-)}(z) < S_K^{(-)}(z) · 3^{S_K^{(-)}(z)}`（与 `3n+1` 共享完全相同的锐化界！）。 -/
theorem inEKMinus_correctionTerm_upper_bound (K z : Nat) (hK : 1 ≤ K) (hIn : InEKMinus K z) :
    2 * correctionTermMinus K z < oddCountMinus K z * 3 ^ oddCountMinus K z := by
  induction K with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h1 := hIn 1 (by decide) (by decide)
      have hoc : oddCountMinus 1 z = z % 2 := by simp [oddCountMinus, parityMinus, iterTMinus]
      have hz_odd : z % 2 = 1 := by
        rw [hoc] at h1
        by_cases h0 : z % 2 = 0
        · rw [h0] at h1; simp at h1
        · omega
      have hct : correctionTermMinus 1 z = 1 := by
        simp [correctionTermMinus, parityMinus, iterTMinus, hz_odd]
      rw [hoc, hz_odd, hct]
      decide
    | succ k' =>
      have hIn_prev : InEKMinus (k' + 1) z := fun j hj1 hjk => hIn j hj1 (by omega)
      have hprev := ih (by omega) hIn_prev
      have hstep_bound := hIn (k' + 2) (by omega) (by omega)
      by_cases hpar : parityMinus (k' + 1) z = 0
      · have hoc_eq : oddCountMinus (k' + 2) z = oddCountMinus (k' + 1) z := by
          change oddCountMinus (k' + 1) z + parityMinus (k' + 1) z = oddCountMinus (k' + 1) z
          rw [hpar, Nat.add_zero]
        have hct_eq : correctionTermMinus (k' + 2) z = correctionTermMinus (k' + 1) z := by
          change (if parityMinus (k' + 1) z = 0 then correctionTermMinus (k' + 1) z
                  else 3 * correctionTermMinus (k' + 1) z + 2 ^ (k' + 1)) =
                 correctionTermMinus (k' + 1) z
          simp [hpar]
        rw [hoc_eq, hct_eq]
        exact hprev
      · have hpar1 : parityMinus (k' + 1) z = 1 := by unfold parityMinus at hpar ⊢; omega
        have hoc_eq : oddCountMinus (k' + 2) z = oddCountMinus (k' + 1) z + 1 := by
          change oddCountMinus (k' + 1) z + parityMinus (k' + 1) z = oddCountMinus (k' + 1) z + 1
          rw [hpar1]
        have hct_eq : correctionTermMinus (k' + 2) z =
            3 * correctionTermMinus (k' + 1) z + 2 ^ (k' + 1) := by
          change (if parityMinus (k' + 1) z = 0 then correctionTermMinus (k' + 1) z
                  else 3 * correctionTermMinus (k' + 1) z + 2 ^ (k' + 1)) =
                 3 * correctionTermMinus (k' + 1) z + 2 ^ (k' + 1)
          simp [hpar1]
        rw [hoc_eq] at hstep_bound ⊢
        rw [hct_eq]
        have h3mul : 3 * (2 * correctionTermMinus (k' + 1) z) <
            oddCountMinus (k' + 1) z * 3 ^ (oddCountMinus (k' + 1) z + 1) := by
          have hm := Nat.mul_lt_mul_of_pos_left hprev (by decide : 0 < 3)
          have hR : 3 * (oddCountMinus (k' + 1) z * 3 ^ oddCountMinus (k' + 1) z) =
              oddCountMinus (k' + 1) z * 3 ^ (oddCountMinus (k' + 1) z + 1) := by
            rw [Nat.pow_succ]; ac_rfl
          rw [hR] at hm
          exact hm
        have h2pow : 2 * 2 ^ (k' + 1) = 2 ^ (k' + 2) := by
          rw [Nat.pow_succ 2 (k' + 1), Nat.mul_comm]
        rw [Nat.mul_add, h2pow, Nat.add_mul, Nat.one_mul]
        have hcomm : 2 * (3 * correctionTermMinus (k' + 1) z) =
            3 * (2 * correctionTermMinus (k' + 1) z) := by ac_rfl
        rw [hcomm]
        omega

/-- **4d. `3n-1` 选票轨道线性下降壁垒定理（解释 0/200,000 预周期负侧锚点消失现象！）**：
    对一切 `K ≥ 1`、`z ≥ 1` 与 `z ∈ E_K^{(-)}`，无条件成立：
      `2 · z < 2 · T₋^K(z) + S_K^{(-)}(z)`！
    推论：任何大整数 `z` 若要在落入小循环节点 `c ∈ {1, 5, 17}` 的全程停留在 `E_K^{(-)}` 中，
    至少必须经历 `S_K^{(-)}(z) > 2(z - c)` 个奇数步（从而 `K > 2(z - c)`）！ -/
theorem tminus_inEK_orbit_lower_bound (K z : Nat) (hK : 1 ≤ K) (hz : 1 ≤ z)
    (hIn : InEKMinus K z) :
    2 * z < 2 * iterTMinus K z + oddCountMinus K z := by
  have hpos := iterTMinus_pos K hz
  by_cases hle : 2 * z ≤ oddCountMinus K z
  · omega
  · have hlt_S : oddCountMinus K z < 2 * z := by omega
    have htr := tminus_trajectory_identity K hz
    have hck := inEKMinus_correctionTerm_upper_bound K z hK hIn
    have hbal := hIn K hK (Nat.le_refl K)
    have h2tr : 2 ^ (K + 1) * iterTMinus K z + 2 * correctionTermMinus K z =
        2 * z * 3 ^ oddCountMinus K z := by
      have hm := congrArg (2 * ·) htr
      dsimp only at hm
      rw [Nat.mul_add] at hm
      have hL : 2 * (2 ^ K * iterTMinus K z) = 2 ^ (K + 1) * iterTMinus K z := by
        rw [Nat.pow_succ]; ac_rfl
      have hR : 2 * (3 ^ oddCountMinus K z * z) = 2 * z * 3 ^ oddCountMinus K z := by ac_rfl
      rw [hL, hR] at hm
      exact hm
    have hdiff_lt : (2 * z - oddCountMinus K z) * 3 ^ oddCountMinus K z <
        2 ^ (K + 1) * iterTMinus K z := by
      rw [Nat.mul_sub_right_distrib]
      have hle_mul : oddCountMinus K z * 3 ^ oddCountMinus K z ≤
          2 * z * 3 ^ oddCountMinus K z := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt_S)
      omega
    have hpow_lt : (2 * z - oddCountMinus K z) * 2 ^ K <
        (2 * z - oddCountMinus K z) * 3 ^ oddCountMinus K z :=
      Nat.mul_lt_mul_of_pos_left hbal (by omega)
    have h2K_lt : (2 * z - oddCountMinus K z) * 2 ^ K < (2 * iterTMinus K z) * 2 ^ K := by
      have hR : 2 ^ (K + 1) * iterTMinus K z = (2 * iterTMinus K z) * 2 ^ K := by
        rw [Nat.pow_succ]; ac_rfl
      rw [hR] at hdiff_lt
      exact Nat.lt_trans hpow_lt hdiff_lt
    have hcancel := Nat.lt_of_mul_lt_mul_right h2K_lt
    omega

end CollatzResearch
