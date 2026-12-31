import CollatzResearch.Mod27PotentialsAndMod16CrossBaseMaster
import CollatzResearch.FareyTowerAndZeroRhinCycleExclusion

/-!
# Round 28：Stérin–Woods 二维二-三进制对角转换器精确守恒律、因果锥与 `3S + 3s₂` 预算

本模块完全在纯 Lean 4 内核（仅依赖 `Init`，零 Mathlib、零 `sorry`、零 `native_decide`、零穷举）中，
**100% 无条件（零 Rhin 1987、零 `PolyMinEKGrowth`！）**建立考拉兹映射的二维二进制–三进制对角转换器
（Stérin–Woods / 2D CQCA 因果锥）精确算术理论：

1. **第一节：二维对角精确商不变量、二-三进制校正项对偶与发散尾极小值早期奇数步强迫**
   （`diagonal_base3_quotient_eq`, `diagonal_base3_quotient_zero`, `correctionTerm_diagonal_duality`,
     `trajectory_causal_cone_lt_pow3`, `cycle_diagonal_quotient_and_mod_lock`,
     `tail_minimum_causal_cone_early_odd_forcing`）：
   - **二维对角商不变量**：对一切 `k, m₀, n : Nat`，
     `iterT k n / 3 ^ (m₀ + oddCount k n) = n / (2 ^ k * 3 ^ m₀)`！
     该恒等式精确依赖 `+1` 的防溢出界 `3*r + 1 < 3*(2*3^m)`（在 `3n+3, 3n+5, 5n+1` 上首步即失效）。
   - **校正项对偶**：对一切 `k, n`，`correctionTerm k n + (n % 2 ^ k) * 3 ^ oddCount k n = 2 ^ k * (iterT k n % 3 ^ oddCount k n)`。
   - **因果锥天花板**：一旦 `len2 n ≤ k`，必有 `iterT k n < 3 ^ oddCount k n` 且 `len3 (iterT k n) ≤ oddCount k n`。
   - **循环同余锁**：任何闭合循环 `iterT k n = n` 满足 `∀ m₀, n / 3 ^ (m₀ + S) = n / (2 ^ k * 3 ^ m₀)` 且 `n % 2 ^ k ≤ n % 3 ^ S < 3 ^ S`。
   - **尾极小值早期奇数步强迫**：对一切严格尾极小值 `IsTailMinimum n₀`（发散轨道的必然子结构），
     在因果锥入口 `k = len2 n₀` 处无条件成立：
     `2 ^ (len2 n₀ - 1) < 3 ^ oddCount (len2 n₀) n₀`，
     从而由 Farey 里程碑立得 `41 * (len2 n₀ - 1) < 65 * oddCount (len2 n₀) n₀` 与
     **`15601 * (len2 n₀ - 1) < 24727 * oddCount (len2 n₀) n₀`**，且对一切 `k ≥ len2 n₀` 有 `len3 n₀ ≤ len3 (iterT k n₀) ≤ oddCount k n₀`。

2. **第二节：二维子对角线与上三角格点精确二-三进制守恒律及全轨迹无余项进位分解**
   （`subDiagRem`, `subDiagS3Sum`, `subDiagTau3Sum`, `upperGridS3Sum`, `upperGridTau3Sum`,
     `diagonal_s3_additive_split`, `diagonal_subgrid_step_eq`,
     `diagonal_subgrid_base3_s2_conservation`, `trajectory_causal_cone_subgrid_s2_conservation`,
     `upper_grid_binary_ternary_conservation`, `diagonal_orbit_s3_and_tau3_exact_split`）：
   - 对一切 `k, n`，三进制数字和沿对角切分无进位精确可加：
     `s₃(T^k n) = s₃(⌊n / 2^k⌋) + s₃(R_k(n))`（`R_k(n) = T^k n % 3^{S_k(n)}`）。
   - **子对角线二-三进制精确守恒律**：
     `s₃(R_k) + ∑_{t=1}^k s₃(R_t) = 2 * ∑_{t=1}^k τ₃(R_t) + S_k(n) + s₂(n % 2^k)`；
     进入因果锥 `len2 n ≤ k` 后精确化为：
     `s₃(T^k n) + subDiagS3Sum k n = 2 * subDiagTau3Sum k n + oddCount k n + s₂(n)`！
   - **上三角纯数制转换精确守恒律**：
     `s₃(n) + 2 * upperGridTau3Sum k n = s₂(n % 2^k) + s₃(n / 2^k) + upperGridS3Sum k n`！
   - **全轨迹三进制数字和与进位的精确零余项直和分解**：
     `orbitS3Sum k n = upperGridS3Sum k n + subDiagS3Sum k n` 且
     **`orbitTau3Sum k n = upperGridTau3Sum k n + subDiagTau3Sum k n`**！

3. **第三节：无条件子对角线溢出下界与 `3S + 3s₂` 因果锥总预算（在平凡循环 `n = 1` 处精确取等！）**
   （`subDiagOvf3Sum`, `diagonal_subgrid_ovf3_lower_bound`, `subDiagOvf3Sum_le_subDiagTau3Sum`,
     `diagonal_subgrid_3S_3s2_budget`, `subDiagS3Sum_le_orbitS3Sum`,
     `trajectory_causal_cone_3S_3s2_master`, `cycle_causal_cone_3S_3s2_bound`）：
   - `oddCount k n + hammingWeight (n % 2 ^ k) ≤ len3 (subDiagRem k n) + subDiagOvf3Sum k n`；
   - `3 * oddCount k n + 3 * hammingWeight (n % 2 ^ k) ≤ digitSum3 (subDiagRem k n) + 2 * len3 (subDiagRem k n) + subDiagS3Sum k n`；
   - 进入因果锥 `len2 n ≤ k` 后：
     `3 * oddCount k n + 3 * hammingWeight n ≤ digitSum3 (iterT k n) + 2 * len3 (iterT k n) + subDiagS3Sum k n`
     （且右端 `subDiagS3Sum k n ≤ orbitS3Sum k n`），在平凡循环 `n = 1` 的任意倍周期处精确取等 `6 = 6, 9 = 9, ...`！
-/

namespace CollatzResearch

/-! ## 第一节：二维对角精确商不变量、因果锥与尾极小值早期奇数步强迫 -/

/-- 辅助：单步 Collatz 映射的三进制对角商不变量。 -/
private theorem step_diagonal_base3_quotient (x m : Nat) :
    T x / 3 ^ (m + x % 2) = x / (2 * 3 ^ m) := by
  by_cases hpar : x % 2 = 0
  · have hT : T x = x / 2 := by
      unfold T
      simp only [hpar, ite_true]
    rw [hpar, Nat.add_zero, hT, Nat.div_div_eq_div_mul]
  · have hodd : x % 2 = 1 := by omega
    have hT : T x = (3 * x + 1) / 2 := by
      unfold T
      simp only [hpar, ite_false]
    rw [hodd, hT, Nat.div_div_eq_div_mul]
    let M := 2 * 3 ^ m
    have h3m_pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
    have hM_pos : 0 < M := by dsimp only [M]; omega
    have h3M_eq : 2 * 3 ^ (m + 1) = 3 * M := by
      dsimp only [M]; rw [Nat.pow_succ]; ac_rfl
    rw [h3M_eq]
    have hx_split : x = M * (x / M) + x % M := by
      have h := Nat.div_add_mod x M
      omega
    have hr_lt : x % M < M := Nat.mod_lt x hM_pos
    have hnum : 3 * x + 1 = (3 * M) * (x / M) + (3 * (x % M) + 1) := by
      conv => lhs; rw [hx_split]
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 3 M, Nat.mul_assoc]
      ac_rfl
    have hrem_lt : 3 * (x % M) + 1 < 3 * M := by omega
    rw [hnum, Nat.mul_add_div (by omega : 0 < 3 * M), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]

/-- **1a. 二维对角精确商不变量主定理（Stérin–Woods 转换器全局商守恒）**：
    对一切 `k, m₀, n : Nat`，
      `iterT k n / 3 ^ (m₀ + oddCount k n) = n / (2 ^ k * 3 ^ m₀)`！ -/
theorem diagonal_base3_quotient_eq (k m₀ n : Nat) :
    iterT k n / 3 ^ (m₀ + oddCount k n) = n / (2 ^ k * 3 ^ m₀) := by
  induction k with
  | zero =>
    simp [iterT, oddCount]
  | succ k ih =>
    rw [iterT_succ_right]
    have hodd_eq : m₀ + oddCount (k + 1) n = (m₀ + oddCount k n) + (iterT k n) % 2 := by
      simp only [oddCount, parity]
      omega
    rw [hodd_eq, step_diagonal_base3_quotient]
    have hdiv_swap :
        iterT k n / (2 * 3 ^ (m₀ + oddCount k n)) =
          (iterT k n / 3 ^ (m₀ + oddCount k n)) / 2 := by
      rw [Nat.mul_comm 2 (3 ^ (m₀ + oddCount k n)), ← Nat.div_div_eq_div_mul]
    rw [hdiv_swap, ih, Nat.div_div_eq_div_mul]
    have hden : 2 ^ k * 3 ^ m₀ * 2 = 2 ^ (k + 1) * 3 ^ m₀ := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hden]

/-- **1b. 主对角线商不变量（`m₀ = 0`）**：
    对一切 `k, n : Nat`，`iterT k n / 3 ^ oddCount k n = n / 2 ^ k`！ -/
theorem diagonal_base3_quotient_zero (k n : Nat) :
    iterT k n / 3 ^ oddCount k n = n / 2 ^ k := by
  simpa using diagonal_base3_quotient_eq k 0 n

/-- **1c. 精确二-三进制校正项对偶恒等式**：
    对一切 `k, n : Nat`，
      `correctionTerm k n + (n % 2 ^ k) * 3 ^ oddCount k n = 2 ^ k * (iterT k n % 3 ^ oddCount k n)`！ -/
theorem correctionTerm_diagonal_duality (k n : Nat) :
    correctionTerm k n + (n % 2 ^ k) * 3 ^ oddCount k n =
      2 ^ k * (iterT k n % 3 ^ oddCount k n) := by
  have hid := trajectory_identity k n
  have hq := diagonal_base3_quotient_zero k n
  have hT_split : iterT k n = 3 ^ oddCount k n * (n / 2 ^ k) + iterT k n % 3 ^ oddCount k n := by
    have h := Nat.div_add_mod (iterT k n) (3 ^ oddCount k n)
    rw [hq] at h
    omega
  have hn_split : n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := by
    have h := Nat.div_add_mod n (2 ^ k)
    omega
  have hlhs : 2 ^ k * iterT k n =
      2 ^ k * (3 ^ oddCount k n * (n / 2 ^ k)) + 2 ^ k * (iterT k n % 3 ^ oddCount k n) := by
    conv => lhs; rw [hT_split]
    rw [Nat.mul_add]
  have hrhs : 3 ^ oddCount k n * n =
      2 ^ k * (3 ^ oddCount k n * (n / 2 ^ k)) + (n % 2 ^ k) * 3 ^ oddCount k n := by
    have h0 : 3 ^ oddCount k n * n = 3 ^ oddCount k n * (2 ^ k * (n / 2 ^ k) + n % 2 ^ k) :=
      congrArg (3 ^ oddCount k n * ·) hn_split
    rw [h0, Nat.mul_add]
    have h1 : 3 ^ oddCount k n * (2 ^ k * (n / 2 ^ k)) =
        2 ^ k * (3 ^ oddCount k n * (n / 2 ^ k)) := by ac_rfl
    have h2 : 3 ^ oddCount k n * (n % 2 ^ k) = (n % 2 ^ k) * 3 ^ oddCount k n := by ac_rfl
    rw [h1, h2]
  rw [hlhs, hrhs] at hid
  omega

/-- 辅助：若 `len2 n ≤ k`，则 `n < 2 ^ k`（对一切 `n : Nat`，包含 `n = 0`）。 -/
private theorem lt_pow2_of_len2_le {k n : Nat} (hk : len2 n ≤ k) : n < 2 ^ k := by
  cases n with
  | zero => exact Nat.pow_pos (by decide)
  | succ m =>
    have hb := (pow2_len2_bounds (by omega : 1 ≤ m + 1)).2.2
    have hpow : 2 ^ len2 (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact Nat.lt_of_lt_of_le hb hpow

/-- **1d. 二维因果锥天花板定理**：
    只要步数跨越输入位长 `len2 n ≤ k`，轨迹值严格落入三进制因果锥：
      `iterT k n < 3 ^ oddCount k n ∧ len3 (iterT k n) ≤ oddCount k n`！ -/
theorem trajectory_causal_cone_lt_pow3 {k n : Nat} (hk : len2 n ≤ k) :
    iterT k n < 3 ^ oddCount k n ∧ len3 (iterT k n) ≤ oddCount k n := by
  have hn_lt : n < 2 ^ k := lt_pow2_of_len2_le hk
  have hq0 : iterT k n / 3 ^ oddCount k n = 0 := by
    rw [diagonal_base3_quotient_zero, Nat.div_eq_of_lt hn_lt]
  have hlt : iterT k n < 3 ^ oddCount k n := by
    have hmod_lt : iterT k n % 3 ^ oddCount k n < 3 ^ oddCount k n :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hsplit := Nat.div_add_mod (iterT k n) (3 ^ oddCount k n)
    rw [hq0, Nat.mul_zero, Nat.zero_add] at hsplit
    rw [← hsplit]
    exact hmod_lt
  exact ⟨hlt, len3_le_of_lt_pow3 hlt⟩

/-- **1e. 闭合循环的对角商锁与二-三进制余数不等式**：
    对一切闭合循环 `iterT k n = n`：
    1. 对一切 `m₀`，`n / 3 ^ (m₀ + oddCount k n) = n / (2 ^ k * 3 ^ m₀)`；
    2. 精确余数等式与单调锁：`n % 3 ^ oddCount k n = (2 ^ k - 3 ^ oddCount k n) * (n / 2 ^ k) + n % 2 ^ k`
       （当 `1 ≤ n`）且无条件成立 `n % 2 ^ k ≤ n % 3 ^ oddCount k n < 3 ^ oddCount k n`！ -/
theorem cycle_diagonal_quotient_and_mod_lock {k n : Nat} (hcyc : iterT k n = n) :
    (∀ m₀ : Nat, n / 3 ^ (m₀ + oddCount k n) = n / (2 ^ k * 3 ^ m₀)) ∧
    n % 2 ^ k ≤ n % 3 ^ oddCount k n ∧
    n % 3 ^ oddCount k n < 3 ^ oddCount k n := by
  have hall : ∀ m₀ : Nat, n / 3 ^ (m₀ + oddCount k n) = n / (2 ^ k * 3 ^ m₀) := by
    intro m₀
    have h := diagonal_base3_quotient_eq k m₀ n
    rw [hcyc] at h
    exact h
  have hlt3 : n % 3 ^ oddCount k n < 3 ^ oddCount k n :=
    Nat.mod_lt _ (Nat.pow_pos (by decide))
  refine ⟨hall, ?_, hlt3⟩
  cases n with
  | zero =>
    simp
  | succ m =>
    have hq : (m + 1) / 3 ^ oddCount k (m + 1) = (m + 1) / 2 ^ k := by
      have h := diagonal_base3_quotient_zero k (m + 1)
      rw [hcyc] at h
      exact h
    have hid := trajectory_identity k (m + 1)
    rw [hcyc] at hid
    have h3le2 : 3 ^ oddCount k (m + 1) ≤ 2 ^ k := by
      rcases Nat.lt_or_ge (2 ^ k) (3 ^ oddCount k (m + 1)) with hgt | h
      · exfalso
        have hlt := Nat.mul_lt_mul_of_pos_right hgt (by omega : 0 < m + 1)
        omega
      · exact h
    have hsplit2 := Nat.div_add_mod (m + 1) (2 ^ k)
    have hsplit3 := Nat.div_add_mod (m + 1) (3 ^ oddCount k (m + 1))
    rw [hq] at hsplit3
    have hq_mul : 3 ^ oddCount k (m + 1) * ((m + 1) / 2 ^ k) ≤ 2 ^ k * ((m + 1) / 2 ^ k) :=
      Nat.mul_le_mul_right _ h3le2
    omega

/-- 辅助：由 `3 ^ qU < 2 ^ pU` 与 `2 ^ L < 3 ^ S` 推出严格有理下界 `qU * L < pU * S`（零浮点、纯 `Nat`）。 -/
private theorem rational_lower_of_pow2_lt_pow3 {pU qU L S : Nat}
    (hU : 3 ^ qU < 2 ^ pU) (h : 2 ^ L < 3 ^ S) :
    qU * L < pU * S := by
  have hS_pos : 1 ≤ S := by
    cases S with
    | zero =>
      have h1 : 1 ≤ 2 ^ L := Nat.pow_pos (by decide)
      simp at h
      omega
    | succ _ => omega
  cases qU with
  | zero =>
    cases pU with
    | zero => simp at hU
    | succ p' =>
      have hpos : 0 < (p' + 1) * S := Nat.mul_pos (by omega) hS_pos
      simpa using hpos
  | succ q' =>
    have hqU_pos : 1 ≤ q' + 1 := by omega
    rcases Nat.lt_or_ge ((q' + 1) * L) (pU * S) with hok | hge
    · exact hok
    · exfalso
      -- 由 3^(q'+1) < 2^pU 与 S ≥ 1 得 3^((q'+1) * S) < 2^(pU * S) ≤ 2^((q'+1) * L)
      have hpow_strict : ∀ a b m : Nat, 1 ≤ m → a < b → a ^ m < b ^ m := by
        intro a b m hm hab
        induction m with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => simpa using hab
          | succ m' =>
            have hrec := ih (by omega)
            rw [Nat.pow_succ, Nat.pow_succ]
            exact Nat.mul_lt_mul_of_lt_of_le hrec (Nat.le_of_lt hab) (by omega)
      have h1 : (3 ^ (q' + 1)) ^ S < (2 ^ pU) ^ S := hpow_strict _ _ S hS_pos hU
      rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
      have h2 : 2 ^ (pU * S) ≤ 2 ^ ((q' + 1) * L) := Nat.pow_le_pow_right (by decide) hge
      have h3 : (2 ^ L) ^ (q' + 1) < (3 ^ S) ^ (q' + 1) := hpow_strict _ _ (q' + 1) hqU_pos h
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm L (q' + 1), Nat.mul_comm S (q' + 1)] at h3
      omega

/-- **1f. 发散尾极小值因果锥早期奇数步强迫主定理（100% 无条件，零 Rhin、零 `PolyMinEKGrowth`！）**：
    对一切严格尾极小值 `n₀`（`IsTailMinimum n₀`）：
    1. 在因果锥入口 `k = len2 n₀` 处，`2 ^ (len2 n₀ - 1) < 3 ^ oddCount (len2 n₀) n₀`；
    2. 立即给出精确线性下界 `41 * (len2 n₀ - 1) < 65 * oddCount (len2 n₀) n₀` 与
       **`15601 * (len2 n₀ - 1) < 24727 * oddCount (len2 n₀) n₀`**（超精密 `0.63092975+` 奇数密度强迫！）；
    3. 对一切 `k ≥ len2 n₀`，`len3 n₀ ≤ len3 (iterT k n₀) ≤ oddCount k n₀`！ -/
theorem tail_minimum_causal_cone_early_odd_forcing {n₀ : Nat} (hmin : IsTailMinimum n₀) :
    2 ^ (len2 n₀ - 1) < 3 ^ oddCount (len2 n₀) n₀ ∧
    41 * (len2 n₀ - 1) < 65 * oddCount (len2 n₀) n₀ ∧
    15601 * (len2 n₀ - 1) < 24727 * oddCount (len2 n₀) n₀ ∧
    ∀ k : Nat, len2 n₀ ≤ k → len3 n₀ ≤ len3 (iterT k n₀) ∧ len3 (iterT k n₀) ≤ oddCount k n₀ := by
  have hb2 := pow2_len2_bounds hmin.1
  have hgt : n₀ < iterT (len2 n₀) n₀ := hmin.2 (len2 n₀) hb2.1
  have hcone0 := trajectory_causal_cone_lt_pow3 (k := len2 n₀) (n := n₀) (Nat.le_refl _)
  have hpow : 2 ^ (len2 n₀ - 1) < 3 ^ oddCount (len2 n₀) n₀ :=
    Nat.lt_of_le_of_lt hb2.2.1 (Nat.lt_trans hgt hcone0.1)
  have h41 : 41 * (len2 n₀ - 1) < 65 * oddCount (len2 n₀) n₀ :=
    rational_lower_of_pow2_lt_pow3 farey_milestone_94.bracket.hU hpow
  have h15601 : 15601 * (len2 n₀ - 1) < 24727 * oddCount (len2 n₀) n₀ :=
    rational_lower_of_pow2_lt_pow3 farey_milestone_47468.bracket.hU hpow
  refine ⟨hpow, h41, h15601, ?_⟩
  intro k hk
  have hk1 : 1 ≤ k := Nat.le_trans hb2.1 hk
  have hlt := hmin.2 k hk1
  have hcone := trajectory_causal_cone_lt_pow3 hk
  exact ⟨len3_mono (Nat.le_of_lt hlt), hcone.2⟩

/-! ## 第二节：二维子对角线与上三角格点精确二-三进制守恒律及全轨迹无余项进位分解 -/

/-- 第 `k` 步的子对角线三进制余数 `R_k(n) = T^k(n) % 3^{S_k(n)}`（位于二维因果锥内）。 -/
def subDiagRem (k n : Nat) : Nat :=
  iterT k n % 3 ^ oddCount k n

/-- 前 `k` 步子对角线余数的三进制数字和累计 `∑_{t=1}^k s₃(R_t(n))`。 -/
def subDiagS3Sum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => subDiagS3Sum k n + digitSum3 (subDiagRem (k + 1) n)

/-- 前 `k` 步子对角线余数的三进制加倍进位累计 `∑_{t=1}^k τ₃(R_t(n))`。 -/
def subDiagTau3Sum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => subDiagTau3Sum k n + doubleCarry3 (subDiagRem (k + 1) n)

/-- 前 `k` 步上三角二进制商序列 `q_t = ⌊n / 2^t⌋` 的三进制数字和累计 `∑_{t=1}^k s₃(⌊n / 2^t⌋)`。 -/
def upperGridS3Sum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => upperGridS3Sum k n + digitSum3 (n / 2 ^ (k + 1))

/-- 前 `k` 步上三角二进制商序列带输入位 `b_{t-1} = ⌊n / 2^{t-1}⌋ % 2` 的三进制加倍进位累计
    `∑_{t=1}^k τ₃(⌊n / 2^t⌋; b_{t-1})`。 -/
def upperGridTau3Sum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => upperGridTau3Sum k n + doubleCarry3Aux (n / 2 ^ (k + 1)) ((n / 2 ^ k) % 2)

/-- 辅助：三进制无重叠块数字和精确可加性：`r < 3^m → s₃(q * 3^m + r) = s₃(q) + s₃(r)`。 -/
private theorem digitSum3_mul_pow3_add :
    ∀ (m q r : Nat), r < 3 ^ m → digitSum3 (q * 3 ^ m + r) = digitSum3 q + digitSum3 r := by
  intro m
  induction m with
  | zero =>
    intro q r hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    simp [digitSum3]
  | succ m ih =>
    intro q r hr
    have hr_div_lt : r / 3 < 3 ^ m := by
      rw [Nat.pow_succ] at hr
      omega
    have hr_split : r = 3 * (r / 3) + r % 3 := by omega
    have hfull : q * 3 ^ (m + 1) + r = 3 * (q * 3 ^ m + r / 3) + r % 3 := by
      rw [Nat.pow_succ]
      have hmul : q * (3 ^ m * 3) = 3 * (q * 3 ^ m) := by ac_rfl
      rw [hmul]; omega
    have hrem_cases : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    have hih := ih q (r / 3) hr_div_lt
    rcases hrem_cases with h0 | h1 | h2
    · have hA : q * 3 ^ (m + 1) + r = 3 * (q * 3 ^ m + r / 3) := by omega
      have hB : r = 3 * (r / 3) := by omega
      rw [hA, digitSum3_three_mul, hih]
      conv => rhs; rw [hB, digitSum3_three_mul]
    · have hA : q * 3 ^ (m + 1) + r = 3 * (q * 3 ^ m + r / 3) + 1 := by omega
      have hB : r = 3 * (r / 3) + 1 := by omega
      rw [hA, digitSum3_three_mul_add_one, hih]
      conv => rhs; rw [hB, digitSum3_three_mul_add_one]
      omega
    · have hA : q * 3 ^ (m + 1) + r = 3 * (q * 3 ^ m + r / 3) + 2 := by omega
      have hB : r = 3 * (r / 3) + 2 := by omega
      rw [hA, digitSum3_three_mul_add_two, hih]
      conv => rhs; rw [hB, digitSum3_three_mul_add_two]
      omega

/-- 辅助：二进制无重叠块汉明权精确可加性：`r < 2^m → s₂(q * 2^m + r) = s₂(q) + s₂(r)`。 -/
private theorem hammingWeight_mul_pow2_add :
    ∀ (m q r : Nat), r < 2 ^ m → hammingWeight (q * 2 ^ m + r) = hammingWeight q + hammingWeight r := by
  intro m
  induction m with
  | zero =>
    intro q r hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    simp [hammingWeight_zero]
  | succ m ih =>
    intro q r hr
    have hr_div_lt : r / 2 < 2 ^ m := by
      rw [Nat.pow_succ] at hr
      omega
    have hih := ih q (r / 2) hr_div_lt
    have hmul2 : q * (2 ^ m * 2) = 2 * (q * 2 ^ m) := by ac_rfl
    by_cases hp : r % 2 = 0
    · have hA : q * 2 ^ (m + 1) + r = 2 * (q * 2 ^ m + r / 2) := by
        rw [Nat.pow_succ, hmul2]; omega
      have hB : r = 2 * (r / 2) := by omega
      rw [hA, hammingWeight_two_mul, hih]
      conv => rhs; rw [hB, hammingWeight_two_mul]
    · have h1 : r % 2 = 1 := by omega
      have hA : q * 2 ^ (m + 1) + r = 2 * (q * 2 ^ m + r / 2) + 1 := by
        rw [Nat.pow_succ, hmul2]; omega
      have hB : r = 2 * (r / 2) + 1 := by omega
      rw [hA, hammingWeight_two_mul_add_one, hih]
      conv => rhs; rw [hB, hammingWeight_two_mul_add_one]
      omega

/-- 辅助：`s₂(n % 2^(k+1)) = s₂(n % 2^k) + (n / 2^k) % 2`。 -/
private theorem hammingWeight_mod_pow2_succ (k n : Nat) :
    hammingWeight (n % 2 ^ (k + 1)) = hammingWeight (n % 2 ^ k) + (n / 2 ^ k) % 2 := by
  have hmod_split : n % 2 ^ (k + 1) = ((n / 2 ^ k) % 2) * 2 ^ k + n % 2 ^ k := by
    have h1 := Nat.div_add_mod n (2 ^ k)
    have h2 := Nat.div_add_mod (n / 2 ^ k) 2
    have hq_eq : (n / 2 ^ k) / 2 = n / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    have hlt : ((n / 2 ^ k) % 2) * 2 ^ k + n % 2 ^ k < 2 ^ (k + 1) := by
      have hm1 : (n / 2 ^ k) % 2 ≤ 1 := by omega
      have hm2 : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have hmul : ((n / 2 ^ k) % 2) * 2 ^ k ≤ 2 ^ k := by
        have := Nat.mul_le_mul_right (2 ^ k) hm1
        simpa using this
      omega
    have hn_eq : n = 2 ^ (k + 1) * (n / 2 ^ (k + 1)) + (((n / 2 ^ k) % 2) * 2 ^ k + n % 2 ^ k) := by
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      rw [← hq_eq, hpow]
      have hmul : 2 ^ k * (n / 2 ^ k) =
          2 ^ k * 2 * ((n / 2 ^ k) / 2) + ((n / 2 ^ k) % 2) * 2 ^ k := by
        conv => lhs; rw [← h2]
        rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm (2 ^ k) ((n / 2 ^ k) % 2)]
      omega
    have hmod_full := Nat.div_add_mod n (2 ^ (k + 1))
    omega
  rw [hmod_split, hammingWeight_mul_pow2_add k ((n / 2 ^ k) % 2) (n % 2 ^ k)
    (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
  have hb_hw : hammingWeight ((n / 2 ^ k) % 2) = (n / 2 ^ k) % 2 := by
    by_cases h0 : (n / 2 ^ k) % 2 = 0
    · rw [h0, hammingWeight_zero]
    · have h1 : (n / 2 ^ k) % 2 = 1 := by omega
      rw [h1]
      simpa [hammingWeight_zero] using hammingWeight_two_mul_add_one 0
  rw [hb_hw, Nat.add_comm]

/-- 辅助：带进位 `c ≤ 1` 的精确三进制 Kummer 加倍进位恒等式。 -/
private theorem digitSum3_two_mul_add_c_local :
    ∀ (y c : Nat), c ≤ 1 →
      digitSum3 (2 * y + c) + 2 * doubleCarry3Aux y c = 2 * digitSum3 y + c := by
  have hstrong : ∀ N y c, y ≤ N → c ≤ 1 →
      digitSum3 (2 * y + c) + 2 * doubleCarry3Aux y c = 2 * digitSum3 y + c := by
    intro N
    induction N with
    | zero =>
      intro y c hy hc
      have hy0 : y = 0 := by omega
      subst hy0
      cases c with
      | zero => simp [digitSum3, doubleCarry3Aux]
      | succ c' =>
        have hc0 : c' = 0 := by omega
        subst hc0
        simp [digitSum3, doubleCarry3Aux]
    | succ N ih =>
      intro y c hy hc
      cases y with
      | zero =>
        cases c with
        | zero => simp [digitSum3, doubleCarry3Aux]
        | succ c' =>
          have hc0 : c' = 0 := by omega
          subst hc0
          simp [digitSum3, doubleCarry3Aux]
      | succ m =>
        let q := (m + 1) / 3
        let r := (m + 1) % 3
        let c' := (2 * r + c) / 3
        let d := (2 * r + c) % 3
        have hih := ih q c' (by dsimp only [q]; omega) (by dsimp only [c', r]; omega)
        have hy_split : 2 * (m + 1) + c = 3 * (2 * q + c') + d := by
          dsimp only [q, r, c', d]; omega
        have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by dsimp only [d]; omega
        have hds_lhs : digitSum3 (2 * (m + 1) + c) = d + digitSum3 (2 * q + c') := by
          rw [hy_split]
          rcases hd_cases with h0 | h1 | h2
          · rw [h0, Nat.add_zero, Nat.zero_add]; exact digitSum3_three_mul _
          · rw [h1, digitSum3_three_mul_add_one]; omega
          · rw [h2, digitSum3_three_mul_add_two]; omega
        have hds_y : digitSum3 (m + 1) = r + digitSum3 q := by
          rw [digitSum3]
        have hcar : doubleCarry3Aux (m + 1) c = c' + doubleCarry3Aux q c' := by
          rw [doubleCarry3Aux]
        have hd_eq : d + 3 * c' = 2 * r + c := by dsimp only [c', d]; omega
        rw [hds_lhs, hds_y, hcar]
        omega
  intro y c hc
  exact hstrong y y c (Nat.le_refl y) hc

/-- **2a. 对角切分三进制数字和无进位精确可加恒等式**：
    对一切 `k, n : Nat`，`s₃(T^k n) = s₃(⌊n / 2^k⌋) + s₃(R_k(n))`！ -/
theorem diagonal_s3_additive_split (k n : Nat) :
    digitSum3 (iterT k n) = digitSum3 (n / 2 ^ k) + digitSum3 (subDiagRem k n) := by
  unfold subDiagRem
  have hq := diagonal_base3_quotient_zero k n
  have hsplit : iterT k n = (n / 2 ^ k) * 3 ^ oddCount k n + iterT k n % 3 ^ oddCount k n := by
    have h := Nat.div_add_mod (iterT k n) (3 ^ oddCount k n)
    rw [hq, Nat.mul_comm] at h
    omega
  conv => lhs; rw [hsplit]
  exact digitSum3_mul_pow3_add (oddCount k n) (n / 2 ^ k) (iterT k n % 3 ^ oddCount k n)
    (Nat.mod_lt _ (Nat.pow_pos (by decide)))

/-- **2b. 二维子对角线单步转换器精确递推方程**：
    对一切 `k, n : Nat`，
      `2 * R_{k+1}(n) = ((n / 2^k) % 2) * 3^{S_{k+1}(n)} + 3^{parity k n} * R_k(n) + parity k n`！ -/
theorem diagonal_subgrid_step_eq (k n : Nat) :
    2 * subDiagRem (k + 1) n =
      ((n / 2 ^ k) % 2) * 3 ^ oddCount (k + 1) n +
        (3 ^ parity k n * subDiagRem k n + parity k n) := by
  unfold subDiagRem
  have hstep := step_identity (iterT k n)
  rw [← iterT_succ_right k n] at hstep
  have hq0 := diagonal_base3_quotient_zero k n
  have hq1 := diagonal_base3_quotient_zero (k + 1) n
  have hq_rel : n / 2 ^ k = 2 * (n / 2 ^ (k + 1)) + (n / 2 ^ k) % 2 := by
    have h := Nat.div_add_mod (n / 2 ^ k) 2
    have hdiv : (n / 2 ^ k) / 2 = n / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [hdiv] at h
    omega
  have hx0 : iterT k n = 3 ^ oddCount k n * (n / 2 ^ k) + iterT k n % 3 ^ oddCount k n := by
    have h := Nat.div_add_mod (iterT k n) (3 ^ oddCount k n)
    rw [hq0] at h
    omega
  have hx1 : iterT (k + 1) n =
      3 ^ oddCount (k + 1) n * (n / 2 ^ (k + 1)) + iterT (k + 1) n % 3 ^ oddCount (k + 1) n := by
    have h := Nat.div_add_mod (iterT (k + 1) n) (3 ^ oddCount (k + 1) n)
    rw [hq1] at h
    omega
  have hpow3 : 3 ^ parity k n * 3 ^ oddCount k n = 3 ^ oddCount (k + 1) n := by
    simp only [oddCount]
    rw [Nat.pow_add, Nat.mul_comm]
  have hpar_eq : iterT k n % 2 = parity k n := rfl
  rw [hpar_eq] at hstep
  have hlhs : 2 * iterT (k + 1) n =
      2 * (3 ^ oddCount (k + 1) n * (n / 2 ^ (k + 1))) +
        2 * (iterT (k + 1) n % 3 ^ oddCount (k + 1) n) := by
    conv => lhs; rw [hx1]
    rw [Nat.mul_add]
  have hrhs : 3 ^ parity k n * iterT k n + parity k n =
      2 * (3 ^ oddCount (k + 1) n * (n / 2 ^ (k + 1))) +
        (((n / 2 ^ k) % 2) * 3 ^ oddCount (k + 1) n +
          (3 ^ parity k n * (iterT k n % 3 ^ oddCount k n) + parity k n)) := by
    conv => lhs; rw [hx0, hq_rel]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have hA : 3 ^ parity k n * (3 ^ oddCount k n * (2 * (n / 2 ^ (k + 1)))) =
        2 * (3 ^ oddCount (k + 1) n * (n / 2 ^ (k + 1))) := by
      rw [← hpow3]; ac_rfl
    have hB : 3 ^ parity k n * (3 ^ oddCount k n * ((n / 2 ^ k) % 2)) =
        ((n / 2 ^ k) % 2) * 3 ^ oddCount (k + 1) n := by
      rw [← hpow3]; ac_rfl
    rw [hA, hB]
    omega
  rw [hlhs, hrhs] at hstep
  omega

/-- 辅助：子对角线单步内项严格小于 `3 ^ S_{k+1}`。 -/
private theorem subDiag_inner_lt_pow3 (k n : Nat) :
    3 ^ parity k n * subDiagRem k n + parity k n < 3 ^ oddCount (k + 1) n := by
  have hR_lt : subDiagRem k n < 3 ^ oddCount k n :=
    Nat.mod_lt _ (Nat.pow_pos (by decide))
  simp only [oddCount]
  by_cases hp : parity k n = 0
  · simp [hp, hR_lt]
  · have hp1 : parity k n = 1 := by unfold parity at hp ⊢; omega
    rw [hp1, Nat.pow_add, Nat.pow_one]
    omega

/-- **2c. 二维子对角线二-三进制精确守恒主定理（100% 无条件，对一切 `k, n : Nat`！）**：
    `s₃(R_k(n)) + subDiagS3Sum k n = 2 * subDiagTau3Sum k n + oddCount k n + s₂(n % 2^k)`！ -/
theorem diagonal_subgrid_base3_s2_conservation (k n : Nat) :
    digitSum3 (subDiagRem k n) + subDiagS3Sum k n =
      2 * subDiagTau3Sum k n + oddCount k n + hammingWeight (n % 2 ^ k) := by
  induction k with
  | zero =>
    simp [subDiagRem, subDiagS3Sum, subDiagTau3Sum, oddCount, digitSum3, hammingWeight_zero, Nat.mod_one]
  | succ k ih =>
    have hstep_eq := diagonal_subgrid_step_eq k n
    have hkummer := digitSum3_two_mul_add_carry (subDiagRem (k + 1) n)
    rw [hstep_eq] at hkummer
    have hsplit := digitSum3_mul_pow3_add (oddCount (k + 1) n) ((n / 2 ^ k) % 2)
      (3 ^ parity k n * subDiagRem k n + parity k n) (subDiag_inner_lt_pow3 k n)
    rw [hsplit] at hkummer
    have hb_s3 : digitSum3 ((n / 2 ^ k) % 2) = (n / 2 ^ k) % 2 := by
      by_cases h0 : (n / 2 ^ k) % 2 = 0
      · rw [h0]; simp [digitSum3]
      · have h1 : (n / 2 ^ k) % 2 = 1 := by omega
        rw [h1]
        simp [digitSum3]
    have hinner_s3 : digitSum3 (3 ^ parity k n * subDiagRem k n + parity k n) =
        digitSum3 (subDiagRem k n) + parity k n := by
      by_cases hp : parity k n = 0
      · simp [hp]
      · have hp1 : parity k n = 1 := by unfold parity at hp ⊢; omega
        rw [hp1, Nat.pow_one, digitSum3_three_mul_add_one]
    rw [hb_s3, hinner_s3] at hkummer
    simp only [subDiagS3Sum, subDiagTau3Sum, oddCount]
    rw [hammingWeight_mod_pow2_succ]
    omega

/-- **2d. 因果锥内子对角线精确二-三进制守恒定律**：
    只要 `len2 n ≤ k`，全输入汉明权 `s₂(n)` 精确注入三进制子对角线守恒方程：
      `s₃(T^k n) + subDiagS3Sum k n = 2 * subDiagTau3Sum k n + oddCount k n + s₂(n)`！ -/
theorem trajectory_causal_cone_subgrid_s2_conservation {k n : Nat} (hk : len2 n ≤ k) :
    digitSum3 (iterT k n) + subDiagS3Sum k n =
      2 * subDiagTau3Sum k n + oddCount k n + hammingWeight n := by
  have hcons := diagonal_subgrid_base3_s2_conservation k n
  have hn_lt : n < 2 ^ k := lt_pow2_of_len2_le hk
  have hcone := (trajectory_causal_cone_lt_pow3 hk).1
  have hrem_eq : subDiagRem k n = iterT k n := by
    unfold subDiagRem
    exact Nat.mod_eq_of_lt hcone
  have hmod_eq : n % 2 ^ k = n := Nat.mod_eq_of_lt hn_lt
  rw [hrem_eq, hmod_eq] at hcons
  exact hcons

/-- **2e. 上三角纯数制转换精确守恒定律（对一切 `k, n : Nat`！）**：
    `s₃(n) + 2 * upperGridTau3Sum k n = s₂(n % 2^k) + s₃(⌊n / 2^k⌋) + upperGridS3Sum k n`！ -/
theorem upper_grid_binary_ternary_conservation (k n : Nat) :
    digitSum3 n + 2 * upperGridTau3Sum k n =
      hammingWeight (n % 2 ^ k) + digitSum3 (n / 2 ^ k) + upperGridS3Sum k n := by
  induction k with
  | zero =>
    simp [upperGridTau3Sum, upperGridS3Sum, hammingWeight_zero, Nat.mod_one]
  | succ k ih =>
    simp only [upperGridTau3Sum, upperGridS3Sum]
    rw [hammingWeight_mod_pow2_succ]
    have hq_rel : n / 2 ^ k = 2 * (n / 2 ^ (k + 1)) + (n / 2 ^ k) % 2 := by
      have h := Nat.div_add_mod (n / 2 ^ k) 2
      have hdiv : (n / 2 ^ k) / 2 = n / 2 ^ (k + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      rw [hdiv] at h
      omega
    have hk := digitSum3_two_mul_add_c_local (n / 2 ^ (k + 1)) ((n / 2 ^ k) % 2) (by omega)
    rw [← hq_rel] at hk
    omega

/-- **2f. 全轨迹三进制数字和与进位的精确零余项直和分解定理**：
    对一切 `k, n : Nat`：
    1. `orbitS3Sum k n = upperGridS3Sum k n + subDiagS3Sum k n`；
    2. **`orbitTau3Sum k n = upperGridTau3Sum k n + subDiagTau3Sum k n`**！
    （全轨迹的每一次三进制加倍进位精确分解为上三角纯数制转换进位与下三角因果锥动力学进位之和！） -/
theorem diagonal_orbit_s3_and_tau3_exact_split (k n : Nat) :
    orbitS3Sum k n = upperGridS3Sum k n + subDiagS3Sum k n ∧
    orbitTau3Sum k n = upperGridTau3Sum k n + subDiagTau3Sum k n := by
  have hs3 : ∀ m : Nat, orbitS3Sum m n = upperGridS3Sum m n + subDiagS3Sum m n := by
    intro m
    induction m with
    | zero => simp [orbitS3Sum, upperGridS3Sum, subDiagS3Sum]
    | succ m ih =>
      simp only [orbitS3Sum, upperGridS3Sum, subDiagS3Sum]
      have hsp := diagonal_s3_additive_split (m + 1) n
      omega
  have hs3_k := hs3 k
  have htraj := trajectory_base3_conservation k n
  have hsub := diagonal_subgrid_base3_s2_conservation k n
  have hupp := upper_grid_binary_ternary_conservation k n
  have htop := diagonal_s3_additive_split k n
  exact ⟨hs3_k, by omega⟩

/-! ## 第三节：无条件子对角线溢出下界与 `3S + 3s₂` 因果锥总预算 -/

/-- 前 `k` 步子对角线余数的三进制加倍位长溢出累计 `∑_{t=1}^k ovf₃(R_t(n))`。 -/
def subDiagOvf3Sum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => subDiagOvf3Sum k n + ovf3 (subDiagRem (k + 1) n)

/-- 辅助：`len3 (3 ^ m) = m + 1`。 -/
private theorem len3_pow3 (m : Nat) : len3 (3 ^ m) = m + 1 := by
  induction m with
  | zero =>
    simp [len3]
  | succ m ih =>
    have hpos : 0 < 3 ^ (m + 1) := Nat.pow_pos (by decide)
    have hstep : len3 (3 ^ (m + 1)) = 1 + len3 (3 ^ (m + 1) / 3) := by
      cases h : 3 ^ (m + 1) with
      | zero => omega
      | succ t => rw [len3]
    have hdiv : 3 ^ (m + 1) / 3 = 3 ^ m := by
      rw [Nat.pow_succ]
      exact Nat.mul_div_cancel (3 ^ m) (by decide)
    rw [hstep, hdiv, ih]
    omega

/-- **3a. 无条件子对角线位长溢出下界定理（对一切 `k, n : Nat`！）**：
    `oddCount k n + s₂(n % 2^k) ≤ len3 (subDiagRem k n) + subDiagOvf3Sum k n`！ -/
theorem diagonal_subgrid_ovf3_lower_bound (k n : Nat) :
    oddCount k n + hammingWeight (n % 2 ^ k) ≤
      len3 (subDiagRem k n) + subDiagOvf3Sum k n := by
  induction k with
  | zero =>
    simp [oddCount, hammingWeight_zero, subDiagRem, subDiagOvf3Sum, len3, Nat.mod_one]
  | succ k ih =>
    simp only [oddCount, subDiagOvf3Sum]
    rw [hammingWeight_mod_pow2_succ]
    have hmono : len3 (subDiagRem (k + 1) n) ≤ len3 (2 * subDiagRem (k + 1) n) :=
      len3_mono (by omega)
    have hovf_eq : len3 (subDiagRem (k + 1) n) + ovf3 (subDiagRem (k + 1) n) =
        len3 (2 * subDiagRem (k + 1) n) := by
      unfold ovf3
      omega
    have hstep_len :
        len3 (subDiagRem k n) + parity k n + (n / 2 ^ k) % 2 ≤
          len3 (2 * subDiagRem (k + 1) n) := by
      rw [diagonal_subgrid_step_eq]
      have hR_le : len3 (subDiagRem k n) ≤ oddCount k n :=
        len3_le_of_lt_pow3 (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      by_cases hb : (n / 2 ^ k) % 2 = 0
      · rw [hb, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        by_cases hp : parity k n = 0
        · simp [hp]
        · have hp1 : parity k n = 1 := by unfold parity at hp ⊢; omega
          rw [hp1, Nat.pow_one, len3_three_mul_add_one]
          exact Nat.le_refl _
      · have hb1 : (n / 2 ^ k) % 2 = 1 := by omega
        rw [hb1, Nat.one_mul]
        have hge : 3 ^ oddCount (k + 1) n ≤
            3 ^ oddCount (k + 1) n + (3 ^ parity k n * subDiagRem k n + parity k n) := by omega
        have hlen_ge := len3_mono hge
        rw [len3_pow3] at hlen_ge
        have hodd_def : oddCount (k + 1) n = oddCount k n + parity k n := rfl
        omega
    omega

/-- **3b. 子对角线溢出累计不超过进位累计**：`subDiagOvf3Sum k n ≤ subDiagTau3Sum k n`。 -/
theorem subDiagOvf3Sum_le_subDiagTau3Sum (k n : Nat) :
    subDiagOvf3Sum k n ≤ subDiagTau3Sum k n := by
  induction k with
  | zero => simp [subDiagOvf3Sum, subDiagTau3Sum]
  | succ k ih =>
    simp only [subDiagOvf3Sum, subDiagTau3Sum]
    have hstep := ovf3_le_doubleCarry3 (subDiagRem (k + 1) n)
    omega

/-- **3c. 二维子对角线 `3S + 3s₂` 总预算定理（100% 无条件，对一切 `k, n : Nat`！）**：
    `3 * oddCount k n + 3 * s₂(n % 2^k) ≤ s₃(R_k(n)) + 2 * L₃(R_k(n)) + subDiagS3Sum k n`！ -/
theorem diagonal_subgrid_3S_3s2_budget (k n : Nat) :
    3 * oddCount k n + 3 * hammingWeight (n % 2 ^ k) ≤
      digitSum3 (subDiagRem k n) + 2 * len3 (subDiagRem k n) + subDiagS3Sum k n := by
  have hcons := diagonal_subgrid_base3_s2_conservation k n
  have hovf := diagonal_subgrid_ovf3_lower_bound k n
  have hle := subDiagOvf3Sum_le_subDiagTau3Sum k n
  omega

/-- **3d. 子对角线三进制数字和累计不超过全轨道三进制数字和累计**：
    `subDiagS3Sum k n ≤ orbitS3Sum k n`。 -/
theorem subDiagS3Sum_le_orbitS3Sum (k n : Nat) :
    subDiagS3Sum k n ≤ orbitS3Sum k n := by
  have h := (diagonal_orbit_s3_and_tau3_exact_split k n).1
  omega

/-- **3e. 因果锥 `3S + 3s₂` 总预算主定理（100% 无条件，在 `n = 1` 平凡循环处精确取等！）**：
    只要 `len2 n ≤ k`，同时成立：
    1. `3 * oddCount k n + 3 * s₂(n) ≤ s₃(T^k n) + 2 * L₃(T^k n) + subDiagS3Sum k n`；
    2. `3 * oddCount k n + 3 * s₂(n) ≤ s₃(T^k n) + 2 * L₃(T^k n) + orbitS3Sum k n`！ -/
theorem trajectory_causal_cone_3S_3s2_master {k n : Nat} (hk : len2 n ≤ k) :
    3 * oddCount k n + 3 * hammingWeight n ≤
      digitSum3 (iterT k n) + 2 * len3 (iterT k n) + subDiagS3Sum k n ∧
    3 * oddCount k n + 3 * hammingWeight n ≤
      digitSum3 (iterT k n) + 2 * len3 (iterT k n) + orbitS3Sum k n := by
  have hbud := diagonal_subgrid_3S_3s2_budget k n
  have hn_lt : n < 2 ^ k := lt_pow2_of_len2_le hk
  have hcone := (trajectory_causal_cone_lt_pow3 hk).1
  have hrem_eq : subDiagRem k n = iterT k n := by
    unfold subDiagRem
    exact Nat.mod_eq_of_lt hcone
  have hmod_eq : n % 2 ^ k = n := Nat.mod_eq_of_lt hn_lt
  rw [hrem_eq, hmod_eq] at hbud
  have hsub_le := subDiagS3Sum_le_orbitS3Sum k n
  exact ⟨hbud, by omega⟩

/-- **3f. 闭合循环进入因果锥后的 `3S + 3s₂` 精确下界**：
    对一切闭合循环 `iterT k n = n` 且 `len2 n ≤ k`：
    `len3 n ≤ oddCount k n` 且 `3 * oddCount k n + 3 * s₂(n) ≤ s₃(n) + 2 * L₃(n) + subDiagS3Sum k n`！ -/
theorem cycle_causal_cone_3S_3s2_bound {k n : Nat} (hcyc : iterT k n = n) (hk : len2 n ≤ k) :
    len3 n ≤ oddCount k n ∧
    3 * oddCount k n + 3 * hammingWeight n ≤
      digitSum3 n + 2 * len3 n + subDiagS3Sum k n := by
  have hcone := trajectory_causal_cone_lt_pow3 hk
  have hbud := (trajectory_causal_cone_3S_3s2_master hk).1
  rw [hcyc] at hcone hbud
  exact ⟨hcone.2, hbud⟩

end CollatzResearch
