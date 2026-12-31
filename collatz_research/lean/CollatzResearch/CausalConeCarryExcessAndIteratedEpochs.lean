import CollatzResearch.DiagonalTransducerAnd2DBinaryTernaryConservation

/-!
# Round 29（半壁 I + 半壁 II — 模块 40）：二维因果锥非溢出进位超额、子对角线模 27 锁与迭代因果锥纪元累加主定理

本模块完全在纯 Lean 4 内核（仅依赖 `Init`，零 Mathlib、零 `sorry`、零 `native_decide`、零穷举）中，
**100% 无条件（零 Rhin 1987、零 `PolyMinEKGrowth`！）**推进路线 **P1-第二阶段**，揭示 Stérin–Woods 二维对角转换器的
深层非溢出三进制进位超额机制：

1. **第一节：二维前/后因果锥普遍非溢出进位超额主定理**
   （`subDiagOvf3Sum_ge_hammingWeight_mod`, `len3_mul_pow3_add_eq`,
     `trajectory_pre_cone_len3_and_ovf3_exact`, `upperGridTau3Sum_ge_len3_diff`,
     `upperGrid_len2_s3_lower_bound`, `trajectory_pre_cone_carry_excess`,
     `trajectory_post_cone_carry_excess`, `trajectory_universal_2d_carry_excess`,
     `trajectory_post_cone_3S_2s2_budget`, `cycle_2d_hamming_s3_bound`）：
   - **子对角线汉明权下界**：对一切 `k, n : Nat`，`s₂(n % 2^k) ≤ subDiagOvf3Sum k n ≤ subDiagTau3Sum k n`；
   - **前因果锥精确位长与溢出独立定律**：对一切 `1 ≤ n` 与 `k < len2 n`，
     `len3 (iterT k n) = len3 (n / 2^k) + oddCount k n` 且 **`orbitOvf3Sum k n + len3 (n / 2^k) = len3 n`**
     （在跨过 `L₂(n)` 前，三进制溢出总和完全不依赖 Collatz 动力学，精确由 `n` 的二进制右移决定！）；
   - **前/后因果锥普遍非溢出进位超额**：
     - `k < len2 n`：`orbitOvf3Sum k n + s₂(n % 2^k) ≤ orbitTau3Sum k n`（零 `+1` 损失！）；
     - `len2 n - 1 ≤ k`：**`orbitOvf3Sum k n + (s₂(n) - 1) ≤ orbitTau3Sum k n`**；
     - 任意 `k, 1 ≤ n`：`orbitOvf3Sum k n + s₂(n % 2^k) ≤ orbitTau3Sum k n + 1`！
   - **闭合循环 2D 汉明-三进制界**：任意闭合循环 `iterT k n = n`（`1 ≤ n`）满足
     `3 * oddCount k n + 2 * s₂(n % 2^k) ≤ orbitS3Sum k n + 2`（在 `n = 1, k = 2` 处精确取等 `5 = 5`；当 `k < len2 n` 时零 `+2` 损失！）。

2. **第二节：子对角线模 27 精确同余锁与全整数 `bonus27 ≤ doubleCarry3` 耦合**
   （`subDiagRem_mod_pow3_eq`, `subDiagRem_mod27_eq`, `bonus27_le_doubleCarry3`, `subDiag_mod27_carry_coupling`）：
   - 只要 `m ≤ oddCount k n`，`subDiagRem k n % 3^m = iterT k n % 3^m`（特别地 `3 ≤ oddCount k n ⇒ R_k % 27 = T^k n % 27`）；
   - 对**一切** `y : Nat`（含 `0 ≤ y < 27`）无条件成立 `bonus27 y ≤ doubleCarry3 y`；
   - 一旦 `3 ≤ oddCount k n`，`bonus27 (iterT k n) ≤ doubleCarry3 (subDiagRem k n)`，且当 `27 ≤ subDiagRem k n` 时
     `bonus27 (iterT k n) + ovf3 (subDiagRem k n) ≤ doubleCarry3 (subDiagRem k n)`！

3. **第三节：迭代因果锥纪元累加主定理与发散尾极小值超线性进位缺陷**
   （`epochStep`, `epochNode`, `epochTotalTime`, `epochS2DefectSum`,
     `iterated_causal_cone_carry_excess_master`, `iterated_causal_cone_telescoping_s3_master`,
     `tail_minimum_iterated_epochs_strict_growth`）：
   - 沿连续不重叠因果锥纪元 `x_{j+1} = T^{L₂(x_j) - 1}(x_j)` 迭代 `m` 个纪元，各纪元的 2D 汉明权缺陷 `s₂(x_j) - 1`
     无损耗累加进全轨道非溢出三进制进位超额与望远镜三进制总预算：
     `orbitOvf3Sum (epochTotalTime m n₀) n₀ + epochS2DefectSum m n₀ ≤ orbitTau3Sum (epochTotalTime m n₀) n₀`；
   - 对一切发散尾极小值 `IsTailMinimum n₀`：每个纪元节点均 `≥ n₀ ≥ 27`，时间每纪元严格推进 `≥ max 4 (L₂(n₀) - 1)` 步，
     且每个奇数纪元节点严格注入 `≥ 1` 的非溢出三进制进位超额！
-/

namespace CollatzResearch

/-! ## 第一节：二维前/后因果锥普遍非溢出进位超额主定理 -/

/-- **1a. 子对角线溢出与进位恒不低于输入截断汉明权（100% 无条件，对一切 `k, n`！）**：
    `s₂(n % 2^k) ≤ subDiagOvf3Sum k n ≤ subDiagTau3Sum k n`！ -/
theorem subDiagOvf3Sum_ge_hammingWeight_mod (k n : Nat) :
    hammingWeight (n % 2 ^ k) ≤ subDiagOvf3Sum k n ∧
    subDiagOvf3Sum k n ≤ subDiagTau3Sum k n := by
  have hovf := diagonal_subgrid_ovf3_lower_bound k n
  have hlen : len3 (subDiagRem k n) ≤ oddCount k n :=
    len3_le_of_lt_pow3 (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  exact ⟨by omega, subDiagOvf3Sum_le_subDiagTau3Sum k n⟩

/-- **1b. 三进制无重叠块位长精确可加公式**：
    若 `1 ≤ q` 且 `r < 3^m`，则 `len3 (q * 3^m + r) = len3 q + m`！ -/
theorem len3_mul_pow3_add_eq :
    ∀ (m q r : Nat), 1 ≤ q → r < 3 ^ m → len3 (q * 3 ^ m + r) = len3 q + m := by
  intro m
  induction m with
  | zero =>
    intro q r _ hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    simp
  | succ m ih =>
    intro q r hq hr
    have hr_div_lt : r / 3 < 3 ^ m := by
      rw [Nat.pow_succ] at hr; omega
    have hmul3 : q * (3 ^ m * 3) = 3 * (q * 3 ^ m) := by ac_rfl
    have hfull : q * 3 ^ (m + 1) + r = 3 * (q * 3 ^ m + r / 3) + r % 3 := by
      rw [Nat.pow_succ, hmul3]; omega
    have hpos : 0 < q * 3 ^ (m + 1) + r := by
      have hp : 1 ≤ 3 ^ (m + 1) := Nat.pow_pos (by decide)
      have hm : 1 ≤ q * 3 ^ (m + 1) := Nat.mul_pos hq hp
      omega
    have hdiv : (q * 3 ^ (m + 1) + r) / 3 = q * 3 ^ m + r / 3 := by
      rw [hfull]; omega
    have hstep : len3 (q * 3 ^ (m + 1) + r) = 1 + len3 ((q * 3 ^ (m + 1) + r) / 3) := by
      cases h : q * 3 ^ (m + 1) + r with
      | zero => omega
      | succ t => rw [len3]
    rw [hstep, hdiv, ih q (r / 3) hq hr_div_lt]
    omega

private theorem div_pos_of_le {a b : Nat} (hle : b ≤ a) (hpos : 0 < b) : 1 ≤ a / b := by
  rcases Nat.eq_zero_or_pos (a / b) with h0 | hp
  · exfalso
    have hs := Nat.div_add_mod a b
    have hm := Nat.mod_lt a hpos
    rw [h0, Nat.mul_zero, Nat.zero_add] at hs
    omega
  · exact hp

/-- 辅助：若 `1 ≤ n` 且 `k < len2 n`，则 `1 ≤ n / 2^k`。 -/
private theorem div_pow2_pos_of_lt_len2 {k n : Nat} (hn : 1 ≤ n) (hk : k < len2 n) :
    1 ≤ n / 2 ^ k := by
  have hb := pow2_len2_bounds hn
  have hpow : 2 ^ k ≤ 2 ^ (len2 n - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hle : 2 ^ k ≤ n := Nat.le_trans hpow hb.2.1
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  exact div_pos_of_le hle hpos

private theorem div_eq_one_of_bounds {a b : Nat} (h1 : b ≤ a) (h2 : a < 2 * b) : a / b = 1 := by
  have hpos : 0 < b := by omega
  have hge1 : 1 ≤ a / b := div_pos_of_le h1 hpos
  rcases Nat.lt_or_ge (a / b) 2 with hlt | hge2
  · omega
  · exfalso
    have hmul : b * 2 ≤ b * (a / b) := Nat.mul_le_mul_left b hge2
    have hsplit := Nat.div_add_mod a b
    omega

/-- **1c. 前因果锥精确位长与三进制溢出动力学无关定律**：
    对一切 `1 ≤ n` 与 `k < len2 n`：
    1. `len3 (iterT k n) = len3 (n / 2^k) + oddCount k n`；
    2. **`orbitOvf3Sum k n + len3 (n / 2^k) = len3 n`**！ -/
theorem trajectory_pre_cone_len3_and_ovf3_exact {k n : Nat} (hn : 1 ≤ n) (hk : k < len2 n) :
    len3 (iterT k n) = len3 (n / 2 ^ k) + oddCount k n ∧
    orbitOvf3Sum k n + len3 (n / 2 ^ k) = len3 n := by
  have hq_pos : 1 ≤ n / 2 ^ k := div_pow2_pos_of_lt_len2 hn hk
  have hq_eq := diagonal_base3_quotient_zero k n
  have hsplit : iterT k n = (n / 2 ^ k) * 3 ^ oddCount k n + iterT k n % 3 ^ oddCount k n := by
    have h := Nat.div_add_mod (iterT k n) (3 ^ oddCount k n)
    rw [hq_eq, Nat.mul_comm] at h
    omega
  have hlen : len3 (iterT k n) = len3 (n / 2 ^ k) + oddCount k n := by
    conv => lhs; rw [hsplit]
    exact len3_mul_pow3_add_eq (oddCount k n) (n / 2 ^ k)
      (iterT k n % 3 ^ oddCount k n) hq_pos (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have hcons := trajectory_len3_overflow_conservation k n
  exact ⟨hlen, by omega⟩

/-- **1d. 上三角格点进位控制位长下降（`k < len2 n`）**：
    对一切 `1 ≤ n` 与 `k < len2 n`，`len3 n ≤ len3 (n / 2^k) + upperGridTau3Sum k n`！ -/
theorem upperGridTau3Sum_ge_len3_diff {k n : Nat} (hn : 1 ≤ n) (hk : k < len2 n) :
    len3 n ≤ len3 (n / 2 ^ k) + upperGridTau3Sum k n := by
  induction k with
  | zero =>
    simp [upperGridTau3Sum]
  | succ k ih =>
    have hrec := ih (by omega)
    simp only [upperGridTau3Sum]
    have hq_pos : 1 ≤ n / 2 ^ (k + 1) := div_pow2_pos_of_lt_len2 hn hk
    have hq_rel : n / 2 ^ k = 2 * (n / 2 ^ (k + 1)) + (n / 2 ^ k) % 2 := by
      have h := Nat.div_add_mod (n / 2 ^ k) 2
      have hdiv : (n / 2 ^ k) / 2 = n / 2 ^ (k + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      rw [hdiv] at h
      omega
    have hstep := len3_two_mul_add_c_le_doubleCarry3Aux hq_pos (by omega : (n / 2 ^ k) % 2 ≤ 1)
    rw [← hq_rel] at hstep
    omega

/-- **1e. 上三角全位长进位与数字和下界（`k = len2 n`）**：
    对一切 `1 ≤ n`：
    1. `len3 n ≤ 1 + upperGridTau3Sum (len2 n) n`；
    2. `digitSum3 n + 2 * len3 n ≤ hammingWeight n + upperGridS3Sum (len2 n) n + 2`！ -/
theorem upperGrid_len2_s3_lower_bound {n : Nat} (hn : 1 ≤ n) :
    len3 n ≤ 1 + upperGridTau3Sum (len2 n) n ∧
    digitSum3 n + 2 * len3 n ≤ hammingWeight n + upperGridS3Sum (len2 n) n + 2 := by
  have hb := pow2_len2_bounds hn
  have hlt : len2 n - 1 < len2 n := by omega
  have hpre := upperGridTau3Sum_ge_len3_diff hn hlt
  have hq1 : n / 2 ^ (len2 n - 1) = 1 := by
    have hpow : 2 ^ len2 n = 2 * 2 ^ (len2 n - 1) := by
      have hs : len2 n = (len2 n - 1) + 1 := by omega
      conv => lhs; rw [hs, Nat.pow_succ]
      ac_rfl
    have h1 := hb.2.1
    have h2 := hb.2.2
    rw [hpow] at h2
    exact div_eq_one_of_bounds h1 h2
  have hlen1 : len3 (n / 2 ^ (len2 n - 1)) = 1 := by
    rw [hq1]; simp [len3]
  have hstep_le : upperGridTau3Sum (len2 n - 1) n ≤ upperGridTau3Sum (len2 n) n := by
    have hs : len2 n = (len2 n - 1) + 1 := by omega
    conv => rhs; rw [hs]
    simp only [upperGridTau3Sum]
    omega
  have htau : len3 n ≤ 1 + upperGridTau3Sum (len2 n) n := by omega
  have hupp := upper_grid_binary_ternary_conservation (len2 n) n
  have hn_lt : n < 2 ^ len2 n := hb.2.2
  have hdiv0 : n / 2 ^ len2 n = 0 := Nat.div_eq_of_lt hn_lt
  have hmodn : n % 2 ^ len2 n = n := Nat.mod_eq_of_lt hn_lt
  rw [hdiv0, hmodn] at hupp
  simp only [digitSum3] at hupp
  exact ⟨htau, by omega⟩

/-- **1f. 前因果锥精确非溢出三进制进位超额主定理（零 `+1` 损失！）**：
    对一切 `1 ≤ n` 与 `k < len2 n`：
      `orbitOvf3Sum k n + s₂(n % 2^k) ≤ orbitTau3Sum k n`！ -/
theorem trajectory_pre_cone_carry_excess {k n : Nat} (hn : 1 ≤ n) (hk : k < len2 n) :
    orbitOvf3Sum k n + hammingWeight (n % 2 ^ k) ≤ orbitTau3Sum k n := by
  have hex := (trajectory_pre_cone_len3_and_ovf3_exact hn hk).2
  have hupp := upperGridTau3Sum_ge_len3_diff hn hk
  have hsub := (subDiagOvf3Sum_ge_hammingWeight_mod k n)
  have hsplit := (diagonal_orbit_s3_and_tau3_exact_split k n).2
  omega

/-- 辅助：全轨道非溢出进位超额 `orbitTau3Sum - orbitOvf3Sum` 随步数单调递增。 -/
private theorem orbit_carry_excess_mono {k₁ k₂ n : Nat} (hle : k₁ ≤ k₂) :
    orbitTau3Sum k₁ n + orbitOvf3Sum k₂ n ≤ orbitOvf3Sum k₁ n + orbitTau3Sum k₂ n := by
  have hdiff : ∀ d : Nat,
      orbitTau3Sum k₁ n + orbitOvf3Sum (k₁ + d) n ≤
        orbitOvf3Sum k₁ n + orbitTau3Sum (k₁ + d) n := by
    intro d
    induction d with
    | zero => simp; omega
    | succ d ih =>
      have hs : k₁ + (d + 1) = (k₁ + d) + 1 := by omega
      rw [hs]
      simp only [orbitOvf3Sum, orbitTau3Sum]
      have hstep := ovf3_le_doubleCarry3 (iterT ((k₁ + d) + 1) n)
      omega
  have hk2 : k₂ = k₁ + (k₂ - k₁) := by omega
  rw [hk2]
  exact hdiff (k₂ - k₁)

/-- 辅助：对一切 `1 ≤ n`，`1 ≤ s₂(n)` 且 `s₂(n % 2^(len2 n - 1)) = s₂(n) - 1`。 -/
private theorem hammingWeight_mod_top_bit {n : Nat} (hn : 1 ≤ n) :
    1 ≤ hammingWeight n ∧ hammingWeight (n % 2 ^ (len2 n - 1)) = hammingWeight n - 1 := by
  have hb := pow2_len2_bounds hn
  have hpow : 2 ^ len2 n = 2 * 2 ^ (len2 n - 1) := by
    have hs : len2 n = (len2 n - 1) + 1 := by omega
    conv => lhs; rw [hs, Nat.pow_succ]
    ac_rfl
  have hpos : 0 < 2 ^ (len2 n - 1) := Nat.pow_pos (by decide)
  have h2 := hb.2.2
  rw [hpow] at h2
  have hq1 : n / 2 ^ (len2 n - 1) = 1 := div_eq_one_of_bounds hb.2.1 h2
  have hn_eq : n = 2 ^ (len2 n - 1) + n % 2 ^ (len2 n - 1) := by
    have hsplit := Nat.div_add_mod n (2 ^ (len2 n - 1))
    rw [hq1, Nat.mul_one] at hsplit
    omega
  have hhw_add : ∀ (m r : Nat), r < 2 ^ m → hammingWeight (2 ^ m + r) = 1 + hammingWeight r := by
    intro m
    induction m with
    | zero =>
      intro r hr
      have hr0 : r = 0 := by simp at hr; omega
      subst hr0
      simp only [Nat.pow_zero, Nat.add_zero, hammingWeight_zero]
      have h1 := hammingWeight_two_mul_add_one 0
      rw [hammingWeight_zero] at h1
      simpa using h1
    | succ m ih =>
      intro r hr
      have hr_div_lt : r / 2 < 2 ^ m := by rw [Nat.pow_succ] at hr; omega
      have hih := ih (r / 2) hr_div_lt
      have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ac_rfl
      by_cases hp : r % 2 = 0
      · have hA : 2 ^ (m + 1) + r = 2 * (2 ^ m + r / 2) := by rw [hpow2]; omega
        have hB : r = 2 * (r / 2) := by omega
        rw [hA, hammingWeight_two_mul, hih]
        conv => rhs; rw [hB, hammingWeight_two_mul]
      · have h1 : r % 2 = 1 := by omega
        have hA : 2 ^ (m + 1) + r = 2 * (2 ^ m + r / 2) + 1 := by rw [hpow2]; omega
        have hB : r = 2 * (r / 2) + 1 := by omega
        rw [hA, hammingWeight_two_mul_add_one, hih]
        conv => rhs; rw [hB, hammingWeight_two_mul_add_one]
        omega
  have hmod_lt : n % 2 ^ (len2 n - 1) < 2 ^ (len2 n - 1) := Nat.mod_lt n hpos
  have hhw : hammingWeight n = 1 + hammingWeight (n % 2 ^ (len2 n - 1)) := by
    conv => lhs; rw [hn_eq]
    exact hhw_add (len2 n - 1) (n % 2 ^ (len2 n - 1)) hmod_lt
  omega

/-- **1g. 跨因果锥普遍非溢出三进制进位超额主定理（对一切 `k ≥ len2 n - 1`！）**：
    对一切 `1 ≤ n` 与 `len2 n - 1 ≤ k`：
      `orbitOvf3Sum k n + (s₂(n) - 1) ≤ orbitTau3Sum k n`！ -/
theorem trajectory_post_cone_carry_excess {k n : Nat} (hn : 1 ≤ n) (hk : len2 n - 1 ≤ k) :
    orbitOvf3Sum k n + (hammingWeight n - 1) ≤ orbitTau3Sum k n := by
  have hb := pow2_len2_bounds hn
  have hpre := trajectory_pre_cone_carry_excess hn (by omega : len2 n - 1 < len2 n)
  have htop := (hammingWeight_mod_top_bit hn).2
  rw [htop] at hpre
  have hmono := orbit_carry_excess_mono (n := n) hk
  omega

/-- **1h. 全时域统一 2D 非溢出三进制进位超额主定理（对一切 `k, 1 ≤ n`，零 `k` 与 `len2 n` 限制！）**：
    `orbitOvf3Sum k n + s₂(n % 2^k) ≤ orbitTau3Sum k n + 1`！ -/
theorem trajectory_universal_2d_carry_excess {k n : Nat} (hn : 1 ≤ n) :
    orbitOvf3Sum k n + hammingWeight (n % 2 ^ k) ≤ orbitTau3Sum k n + 1 := by
  rcases Nat.lt_or_ge k (len2 n) with hlt | hge
  · have h := trajectory_pre_cone_carry_excess hn hlt
    omega
  · have h := trajectory_post_cone_carry_excess hn (by omega : len2 n - 1 ≤ k)
    have hn_lt : n < 2 ^ k := by
      have hb := (pow2_len2_bounds hn).2.2
      exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.mod_eq_of_lt hn_lt]
    have h1 := (hammingWeight_mod_top_bit hn).1
    omega

/-- **1i. 跨因果锥望远镜 `3S + 2(s₂ - 1)` 三进制总预算**：
    对一切 `1 ≤ n` 与 `len2 n - 1 ≤ k`：
      `3 * S_k(n) + 2 * (s₂(n) - 1) + s₃(n) + 2 * L₃(n) ≤ s₃(T^k n) + 2 * L₃(T^k n) + orbitS3Sum k n`！ -/
theorem trajectory_post_cone_3S_2s2_budget {k n : Nat} (hn : 1 ≤ n) (hk : len2 n - 1 ≤ k) :
    3 * oddCount k n + 2 * (hammingWeight n - 1) + digitSum3 n + 2 * len3 n ≤
      digitSum3 (iterT k n) + 2 * len3 (iterT k n) + orbitS3Sum k n := by
  have hcons := trajectory_base3_conservation k n
  have hovf := trajectory_len3_overflow_conservation k n
  have hex := trajectory_post_cone_carry_excess hn hk
  omega

/-- **1j. 闭合循环 2D 汉明-三进制精确下界（零 `k` 与 `len2 n` 限制，在 `n = 1, k = 2` 处精确取等 `5 = 5`！）**：
    对一切闭合循环 `iterT k n = n`（`1 ≤ n`）：
    1. `3 * oddCount k n + 2 * s₂(n % 2^k) ≤ orbitS3Sum k n + 2`；
    2. 若 `k < len2 n`，则零 `+2` 损失：`3 * oddCount k n + 2 * s₂(n % 2^k) ≤ orbitS3Sum k n`！ -/
theorem cycle_2d_hamming_s3_bound {k n : Nat} (hn : 1 ≤ n) (hcyc : iterT k n = n) :
    3 * oddCount k n + 2 * hammingWeight (n % 2 ^ k) ≤ orbitS3Sum k n + 2 ∧
    (k < len2 n → 3 * oddCount k n + 2 * hammingWeight (n % 2 ^ k) ≤ orbitS3Sum k n) := by
  have hs3 := cycle_base3_conservation hcyc
  have hovf := cycle_len3_overflow_conservation hcyc
  have huniv := trajectory_universal_2d_carry_excess (k := k) hn
  refine ⟨by omega, fun hlt => ?_⟩
  have hpre := trajectory_pre_cone_carry_excess hn hlt
  omega

/-! ## 第二节：子对角线模 27 精确同余锁与全整数 `bonus27 ≤ doubleCarry3` 耦合 -/

/-- **2a. 子对角线任意 3-幂同余锁**：
    只要 `m ≤ oddCount k n`，必有 `subDiagRem k n % 3^m = iterT k n % 3^m`！ -/
theorem subDiagRem_mod_pow3_eq {k m n : Nat} (hm : m ≤ oddCount k n) :
    subDiagRem k n % 3 ^ m = iterT k n % 3 ^ m := by
  unfold subDiagRem
  have hpow : 3 ^ oddCount k n = 3 ^ m * 3 ^ (oddCount k n - m) := by
    rw [← Nat.pow_add]
    congr 1; omega
  rw [hpow, Nat.mod_mul_right_mod]

/-- **2b. 子对角线模 27 同余锁**：
    只要 `3 ≤ oddCount k n`，`subDiagRem k n % 27 = iterT k n % 27`！ -/
theorem subDiagRem_mod27_eq {k n : Nat} (h3 : 3 ≤ oddCount k n) :
    subDiagRem k n % 27 = iterT k n % 27 := by
  have h := subDiagRem_mod_pow3_eq (k := k) (m := 3) (n := n) h3
  simpa using h

private theorem bonus27_eq_of_mod27_eq {a b : Nat} (h : a % 27 = b % 27) :
    bonus27 a = bonus27 b := by
  unfold bonus27
  have h0 : a % 3 = b % 3 := by omega
  have h1 : (a / 3) % 3 = (b / 3) % 3 := by omega
  have h2 : (a / 9) % 3 = (b / 9) % 3 := by omega
  simp only [h0, h1, h2]

private theorem doubleCarry3Aux_step_r29 (n c : Nat) (hn : 0 < n) :
    doubleCarry3Aux n c =
      (2 * (n % 3) + c) / 3 + doubleCarry3Aux (n / 3) ((2 * (n % 3) + c) / 3) := by
  cases n with
  | zero => omega
  | succ m => rw [doubleCarry3Aux]

/-- **2c. 全自然数模 27 进位红利下界（对一切 `y : Nat`，包括 `0 ≤ y < 27`，零穷举！）**：
    `bonus27 y ≤ doubleCarry3 y`！ -/
theorem bonus27_le_doubleCarry3 (y : Nat) : bonus27 y ≤ doubleCarry3 y := by
  unfold bonus27 doubleCarry3
  by_cases hy0 : y = 0
  · subst hy0; simp [doubleCarry3Aux]
  · have h1 := doubleCarry3Aux_step_r29 y 0 (by omega)
    let c1 := (2 * (y % 3)) / 3
    have hc1_eq : (2 * (y % 3) + 0) / 3 = c1 := by dsimp only [c1]; omega
    rw [hc1_eq] at h1
    by_cases hq1 : y / 3 = 0
    · have hq2 : y / 9 = 0 := by omega
      rw [hq1, hq2]
      rw [hq1] at h1
      simp only [doubleCarry3Aux, Nat.add_zero] at h1
      have hc20 : (2 * 0 + c1) / 3 = 0 := by dsimp only [c1]; omega
      dsimp only
      rw [h1]
      dsimp only [c1]
      omega
    · have h2 := doubleCarry3Aux_step_r29 (y / 3) c1 (by omega)
      have hdiv9 : (y / 3) / 3 = y / 9 := by omega
      rw [hdiv9] at h2
      let c2 := (2 * ((y / 3) % 3) + c1) / 3
      by_cases hq2 : y / 9 = 0
      · rw [hq2]
        rw [hq2] at h2
        simp only [doubleCarry3Aux, Nat.add_zero] at h2
        dsimp only
        rw [h1, h2]
        dsimp only [c1, c2]
        omega
      · have h3 := doubleCarry3Aux_step_r29 (y / 9) c2 (by omega)
        dsimp only
        rw [h1, h2, h3]
        dsimp only [c1, c2]
        omega

/-- **2d. 子对角线模 27 进位耦合定理（100% 无条件！）**：
    一旦 `3 ≤ oddCount k n`：
    1. `bonus27 (iterT k n) ≤ doubleCarry3 (subDiagRem k n)`；
    2. 若 `27 ≤ subDiagRem k n`，则 `bonus27 (iterT k n) + ovf3 (subDiagRem k n) ≤ doubleCarry3 (subDiagRem k n)`！ -/
theorem subDiag_mod27_carry_coupling {k n : Nat} (h3 : 3 ≤ oddCount k n) :
    bonus27 (iterT k n) ≤ doubleCarry3 (subDiagRem k n) ∧
    (27 ≤ subDiagRem k n →
      bonus27 (iterT k n) + ovf3 (subDiagRem k n) ≤ doubleCarry3 (subDiagRem k n)) := by
  have hmod := subDiagRem_mod27_eq h3
  have hbeq : bonus27 (iterT k n) = bonus27 (subDiagRem k n) :=
    bonus27_eq_of_mod27_eq hmod.symm
  rw [hbeq]
  exact ⟨bonus27_le_doubleCarry3 (subDiagRem k n),
    fun hge27 => bonus27_add_ovf3_le_doubleCarry3 hge27⟩

/-! ## 第三节：迭代因果锥纪元累加主定理与发散尾极小值超线性进位缺陷 -/

/-- 单纪元因果锥步长 `len2 x - 1`。 -/
def epochStep (x : Nat) : Nat := len2 x - 1

/-- 第 `m` 个迭代因果锥纪元的轨道节点 `x_m`。 -/
def epochNode : Nat → Nat → Nat
  | 0, n₀ => n₀
  | m + 1, n₀ => iterT (epochStep (epochNode m n₀)) (epochNode m n₀)

/-- 前 `m` 个迭代因果锥纪元的累计总步数 `K_m = ∑_{j=0}^{m-1} (len2 x_j - 1)`。 -/
def epochTotalTime : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, n₀ => epochTotalTime m n₀ + epochStep (epochNode m n₀)

/-- 前 `m` 个迭代因果锥纪元的累计 2D 汉明权进位缺陷 `∑_{j=0}^{m-1} (s₂(x_j) - 1)`。 -/
def epochS2DefectSum : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, n₀ => epochS2DefectSum m n₀ + (hammingWeight (epochNode m n₀) - 1)

private theorem orbitOvf3Sum_add (k₁ k₂ n : Nat) :
    orbitOvf3Sum (k₁ + k₂) n = orbitOvf3Sum k₁ n + orbitOvf3Sum k₂ (iterT k₁ n) := by
  induction k₂ with
  | zero => simp [orbitOvf3Sum]
  | succ k₂ ih =>
    have hs : k₁ + (k₂ + 1) = (k₁ + k₂) + 1 := by omega
    rw [hs]
    simp only [orbitOvf3Sum]
    rw [ih, ← iterT_add, Nat.add_assoc, hs]

private theorem orbitTau3Sum_add (k₁ k₂ n : Nat) :
    orbitTau3Sum (k₁ + k₂) n = orbitTau3Sum k₁ n + orbitTau3Sum k₂ (iterT k₁ n) := by
  induction k₂ with
  | zero => simp [orbitTau3Sum]
  | succ k₂ ih =>
    have hs : k₁ + (k₂ + 1) = (k₁ + k₂) + 1 := by omega
    rw [hs]
    simp only [orbitTau3Sum]
    rw [ih, ← iterT_add, Nat.add_assoc, hs]

/-- **3a. 迭代因果锥节点与累计步数精确一致性**：`epochNode m n₀ = iterT (epochTotalTime m n₀) n₀`。 -/
theorem epochNode_eq_iterT (m n₀ : Nat) :
    epochNode m n₀ = iterT (epochTotalTime m n₀) n₀ := by
  induction m with
  | zero => simp [epochNode, epochTotalTime, iterT]
  | succ m ih =>
    simp only [epochNode, epochTotalTime]
    rw [ih, ← iterT_add, Nat.add_comm]

/-- **3b. 迭代因果锥非溢出进位缺陷无损耗累加主定理（100% 无条件，对一切 `m, 1 ≤ n₀`！）**：
    沿 `m` 个连续不重叠因果锥纪元，全轨道非溢出三进制进位超额至少吸纳全部纪元起点汉明权缺陷之和：
      `orbitOvf3Sum (epochTotalTime m n₀) n₀ + epochS2DefectSum m n₀ ≤ orbitTau3Sum (epochTotalTime m n₀) n₀`！ -/
theorem iterated_causal_cone_carry_excess_master (m : Nat) {n₀ : Nat} (hn₀ : 1 ≤ n₀) :
    orbitOvf3Sum (epochTotalTime m n₀) n₀ + epochS2DefectSum m n₀ ≤
      orbitTau3Sum (epochTotalTime m n₀) n₀ := by
  induction m with
  | zero =>
    simp [epochTotalTime, epochS2DefectSum, orbitOvf3Sum, orbitTau3Sum]
  | succ m ih =>
    simp only [epochTotalTime, epochS2DefectSum]
    rw [orbitOvf3Sum_add, orbitTau3Sum_add, ← epochNode_eq_iterT m n₀]
    have hxm_pos : 1 ≤ epochNode m n₀ := by
      rw [epochNode_eq_iterT]
      exact iterT_pos _ hn₀
    have hstep := trajectory_post_cone_carry_excess (k := epochStep (epochNode m n₀)) hxm_pos
      (Nat.le_refl _)
    omega

/-- **3c. 迭代因果锥望远镜三进制总预算主定理（100% 无条件，对一切 `m, 1 ≤ n₀`！）**：
    `3 * S_{K_m}(n₀) + 2 * epochS2DefectSum m n₀ + s₃(n₀) + 2 * L₃(n₀) ≤ s₃(x_m) + 2 * L₃(x_m) + orbitS3Sum K_m n₀`！ -/
theorem iterated_causal_cone_telescoping_s3_master (m : Nat) {n₀ : Nat} (hn₀ : 1 ≤ n₀) :
    3 * oddCount (epochTotalTime m n₀) n₀ + 2 * epochS2DefectSum m n₀ +
        digitSum3 n₀ + 2 * len3 n₀ ≤
      digitSum3 (epochNode m n₀) + 2 * len3 (epochNode m n₀) +
        orbitS3Sum (epochTotalTime m n₀) n₀ := by
  have hcons := trajectory_base3_conservation (epochTotalTime m n₀) n₀
  have hovf := trajectory_len3_overflow_conservation (epochTotalTime m n₀) n₀
  have hex := iterated_causal_cone_carry_excess_master m hn₀
  rw [← epochNode_eq_iterT m n₀] at hcons hovf
  omega

/-- 辅助：一切奇合/奇整数 `x ≥ 3` 均非 2 的幂，故 `2 ≤ hammingWeight x`。 -/
private theorem hammingWeight_ge_two_of_odd_ge3 {x : Nat} (hx3 : 3 ≤ x) (hodd : x % 2 = 1) :
    2 ≤ hammingWeight x := by
  have hq : 1 ≤ x / 2 := by omega
  have h1 := (hammingWeight_mod_top_bit hq).1
  have hsplit : x = 2 * (x / 2) + 1 := by omega
  conv => rhs; rw [hsplit]
  rw [hammingWeight_two_mul_add_one]
  omega

/-- **3d. 发散尾极小值迭代因果锥严格时间推进与奇节点正缺陷定理（100% 无条件！）**：
    对一切发散尾极小值 `IsTailMinimum n₀`：
    1. `27 ≤ n₀` 且对一切纪元 `m`，`n₀ ≤ epochNode m n₀`、`27 ≤ epochNode m n₀`、
       `max 4 (len2 n₀ - 1) ≤ epochStep (epochNode m n₀)`；
    2. 累计步数严格线性增长：`m * (len2 n₀ - 1) ≤ epochTotalTime m n₀` 且 `4 * m ≤ epochTotalTime m n₀`；
    3. 每个奇数纪元节点严格贡献正非溢出进位缺陷 `1 ≤ hammingWeight (epochNode m n₀) - 1`！ -/
theorem tail_minimum_iterated_epochs_strict_growth {n₀ : Nat} (hmin : IsTailMinimum n₀) :
    27 ≤ n₀ ∧
    (∀ m : Nat,
      n₀ ≤ epochNode m n₀ ∧
      27 ≤ epochNode m n₀ ∧
      4 ≤ epochStep (epochNode m n₀) ∧
      len2 n₀ - 1 ≤ epochStep (epochNode m n₀) ∧
      m * (len2 n₀ - 1) ≤ epochTotalTime m n₀ ∧
      4 * m ≤ epochTotalTime m n₀) ∧
    (∀ m : Nat, epochNode m n₀ % 2 = 1 → 1 ≤ hammingWeight (epochNode m n₀) - 1) := by
  have hne1 : n₀ ≠ 1 := by
    intro h1
    subst h1
    have h2 : iterT 2 1 = 1 := by decide
    have hlt := hmin.2 2 (by decide)
    omega
  have hge2 : 2 ≤ n₀ := by have := hmin.1; omega
  have hge27 : 27 ≤ n₀ := (tail_minimum_ge2_mod32_and_ge27 hge2 hmin).2.2.2
  have hlen27 : 5 ≤ len2 27 := by
    have h2 : 2 ^ 4 ≤ 27 := by decide
    have hlt := (pow2_len2_bounds (by decide : 1 ≤ 27)).2.2
    rcases Nat.lt_or_ge (len2 27) 5 with hbad | hok
    · exfalso
      have hp : 2 ^ len2 27 ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    · exact hok
  have hge_all : ∀ m : Nat, n₀ ≤ epochNode m n₀ := by
    intro m
    rw [epochNode_eq_iterT]
    rcases Nat.eq_zero_or_pos (epochTotalTime m n₀) with h0 | hpos
    · rw [h0]; simp [iterT]
    · exact Nat.le_of_lt (hmin.2 _ hpos)
  have hstep_all : ∀ m : Nat, 4 ≤ epochStep (epochNode m n₀) ∧ len2 n₀ - 1 ≤ epochStep (epochNode m n₀) := by
    intro m
    have h1 := hge_all m
    have h2 : 27 ≤ epochNode m n₀ := Nat.le_trans hge27 h1
    have hl1 : len2 n₀ ≤ len2 (epochNode m n₀) := len2_mono h1
    have hl2 : len2 27 ≤ len2 (epochNode m n₀) := len2_mono h2
    unfold epochStep
    omega
  have htime_all : ∀ m : Nat, m * (len2 n₀ - 1) ≤ epochTotalTime m n₀ ∧ 4 * m ≤ epochTotalTime m n₀ := by
    intro m
    induction m with
    | zero => simp [epochTotalTime]
    | succ m ih =>
      simp only [epochTotalTime]
      have hs := hstep_all m
      have hmul : (m + 1) * (len2 n₀ - 1) = m * (len2 n₀ - 1) + (len2 n₀ - 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  refine ⟨hge27, fun m => ?_, fun m hodd => ?_⟩
  · have h1 := hge_all m
    have h2 := Nat.le_trans hge27 h1
    have hs := hstep_all m
    have ht := htime_all m
    exact ⟨h1, h2, hs.1, hs.2, ht.1, ht.2⟩
  · have h27 : 27 ≤ epochNode m n₀ := Nat.le_trans hge27 (hge_all m)
    have hhw := hammingWeight_ge_two_of_odd_ge3 (by omega) hodd
    omega

end CollatzResearch
