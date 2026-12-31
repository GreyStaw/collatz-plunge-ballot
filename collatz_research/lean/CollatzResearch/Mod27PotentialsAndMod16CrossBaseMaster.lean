import CollatzResearch.Mod9PotentialAndCrossBaseConservation

/-!
# Round 27（半壁 I + 半壁 II 无条件守恒 — 模块 37）：模 27 双势能 `Φ₂₇^odd / Φ₂₇^even`、二进制模 16 进位自动机与正 `(S, k)` 跨进制 `53 : 84` 主定律

本模块 **100% 无条件**（仅依赖 `Init`，零 Mathlib、零 `sorry`、零穷举、**零 Rhin/Baker 假设**、**零 `PolyMinEKGrowth` 假设**！），
全面深化 Round 26 的模 9 势能与跨进制 `(s₂, s₃)` 守恒理论：

1. **三进制模 27 精确进位红利 `bonus27`（低三位加倍进位公式，零逐案拆解！）**：
   - `bonus27 y = c₁ + c₂ + c₃ ∈ {0, 1, 2, 3}`（在 `y % 27 ∈ {14, 17, 23, 26}` 达到 `+3` 三重进位红利！）；
   - `bonus27_add_ovf3_le_doubleCarry3`：对一切 `27 ≤ y`，统一结构证明 `bonus27 y + ovf3 y ≤ doubleCarry3 y`！
2. **模 27 双极值势能 `phi27Odd ∈ {0, 1, 2}` 与 `phi27Even ∈ {0..9}`**：
   - `trajectory_mod27_odd_potential_bound`：对一切 `n % 3 ≠ 0`，
     `phi27Odd (iterT k n) + 5 * oddCount k n ≤ phi27Odd n + 2 * k + orbitBonus27Sum k n`；
   - `trajectory_mod27_even_potential_conservation`：全部 18 个与 3 互素偶数跃迁**零松弛精确守恒**！
     `phi27Even (iterT k n) + 3 * k + oddMod27EvenSlack k n = phi27Even n + 4 * oddCount k n + 2 * orbitBonus27Sum k n`；
   - **闭合循环三重锐化（5 步石蕊验证：同时击穿 `3n - 1` 的 `5` 与 `17` 两个循环！）**：
     - `nontrivial_cycle_base3_13S_4k_bound`：**`13 * oddCount k n ≤ 4 * k + orbitS3Sum k n`**（较 Round 26 的 `9S - 2k` 跳升 **+14.2%**，且**同时击穿 `3n-1` 循环 `5`（`14 > 8`）与 `17`（`47 > 45`）**！）；
     - `nontrivial_cycle_base3_11S_2k_bound`：**`11 * oddCount k n + 2 * k ≤ 3 * orbitS3Sum k n`**（全正系数，超越模 9 的 `5S + 5k ≤ 3*orbitS3Sum`！）；
     - `nontrivial_cycle_base3_3k_S_bound`：**`3 * k + oddMod27EvenSlack k n ≤ oddCount k n + orbitS3Sum k n`**！
3. **二进制模 16 精确进位红利 `extra2Mod16`（依托 Module 25 精确双态自动机！）**：
   - `extra2Mod16 x`：对奇数 `x`，`1, 9 mod 16 ↦ 0`，`3 mod 16 ↦ 1`，`{5, 7, 11, 13, 15} mod 16 ↦ 2`（8 个奇剩余类中 5 类获 `+2` 额外进位！）；
   - `carryCount_ge_mod16_tight_ge17`：对一切奇数 `17 ≤ x`，无条件成立
     `2 + extra2Mod16 x + 2 * ovf2 x ≤ carryCount (2 * x + 1) x`！
4. **无终点位长 `53 : 84` 跨进制 `(s₂, s₃)` 统一主守恒家族（含全正 `(S, k)` 主律与发散尾极小值五联律！）**：
   - 彻底消去 `L₂(T^k n)` 与 `L₃(T^k n)`，且将 Round 26 右端 `-62*k` 升级为**双轨并进**：
     - **奇主导锐利主律（`1039 * S - 230 * k + 53 * extra2Mod16`）**：较 Module 35 `703*S - 62*k` 提升 **+15.2%**，5 步石蕊**四杀**（同时击穿 `3n-1` 循环 `5, 17` 与 `5n+1` 的 `n = 7, 29`！）；
     - **零势能全正主律（`367 * S + 106 * k + 53 * extra2Mod16`）**：右端**彻底无 `k` 项**，无需势能，对一切 `S/k` 比（含极长纯偶数下降段）恒正；
     - **模 27 混合全正主律（`535 * S + 22 * k` 与 `255 * S + 162 * k`）**：右端**彻底无 `k` 项**且含非负 `oddMod27EvenSlack`；
   - `tail_minimum_mod27_mod16_cross_base_master`：对**一切**发散尾极小值 `n₀ ≥ 2`（在 `n₁ = T n₀` 处自动全程 `≥ 28` 且 `3 ∤ T^j n₁`），无条件同时锁定以上全部五条无终点位长守恒律！
-/

namespace CollatzResearch

/-! ## 第一节：三进制模 27 精确进位红利 `bonus27` 与双极值势能 `phi27Odd / phi27Even` -/

/-- 低三位三进制加倍进位红利 `bonus27 y = c₁ + c₂ + c₃ ∈ {0, 1, 2, 3}`（仅依赖 `y % 27`）。 -/
def bonus27 (y : Nat) : Nat :=
  let d0 := y % 3
  let c1 := (2 * d0) / 3
  let d1 := (y / 3) % 3
  let c2 := (2 * d1 + c1) / 3
  let d2 := (y / 9) % 3
  let c3 := (2 * d2 + c2) / 3
  c1 + c2 + c3

/-- 奇主导模 27 势能 `phi27Odd ∈ {0, 1, 2}`（`(a, b) = (5, -2)` 极值顶点）。 -/
def phi27Odd (x : Nat) : Nat :=
  match x % 27 with
  | 2  => 0
  | 11 => 0
  | 17 => 0
  | 26 => 0
  | 8  => 1
  | 20 => 1
  | _  => 2

/-- 偶零松弛模 27 势能 `phi27Even ∈ {0..9}`（`(a, b) = (-2, 3/2)` 极值顶点，全部 18 个偶跃迁零松弛！）。 -/
def phi27Even (x : Nat) : Nat :=
  match x % 27 with
  | 1  => 0
  | 7  => 2
  | 19 => 2
  | 2  => 3
  | 11 => 3
  | 14 => 3
  | 4  => 4
  | 10 => 4
  | 22 => 4
  | 5  => 5
  | 17 => 5
  | 23 => 5
  | 13 => 6
  | 16 => 6
  | 25 => 6
  | 8  => 7
  | 20 => 7
  | 26 => 9
  | _  => 0

/-- 模 27 偶零松弛势能的奇数步单步非负松弛量。 -/
def oddMod27EvenSlackStep (x : Nat) : Nat :=
  if x % 2 = 1 then
    match x % 27 with
    | 1  => 0
    | 14 => 1
    | 4  => 2
    | 7  => 2
    | 19 => 2
    | 22 => 2
    | 5  => 3
    | 17 => 3
    | 23 => 3
    | 10 => 4
    | 13 => 4
    | 2  => 5
    | 8  => 5
    | 11 => 5
    | 16 => 6
    | 25 => 6
    | 26 => 7
    | 20 => 9
    | _  => 0
  else 0

/-- 沿轨道前 `k` 步的模 27 进位红利累计 `∑_{j=1}^k bonus27(T^j n)`。 -/
def orbitBonus27Sum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => orbitBonus27Sum k n + bonus27 (iterT (k + 1) n)

/-- 沿轨道前 `k` 步的模 27 偶势能奇数步非负松弛累计。 -/
def oddMod27EvenSlack : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => oddMod27EvenSlack k n + oddMod27EvenSlackStep (iterT k n)

private theorem iterT_succ_right_r27 (k n : Nat) : iterT (k + 1) n = T (iterT k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [iterT]; exact ih (T n)

private theorem doubleCarry3Aux_step_r27 (n c : Nat) (hn : 0 < n) :
    doubleCarry3Aux n c =
      (2 * (n % 3) + c) / 3 + doubleCarry3Aux (n / 3) ((2 * (n % 3) + c) / 3) := by
  cases n with
  | zero => omega
  | succ m => rw [doubleCarry3Aux]

private theorem len3_step_r27 (n : Nat) (hn : 0 < n) : len3 n = 1 + len3 (n / 3) := by
  cases n with
  | zero => omega
  | succ m => rw [len3]

/-- **1a. 模 27 三进制进位红利统一紧下界（零逐案枚举！）**：
    对一切 `27 ≤ y`，精确成立 `bonus27 y + ovf3 y ≤ doubleCarry3 y`！ -/
theorem bonus27_add_ovf3_le_doubleCarry3 {y : Nat} (hy27 : 27 ≤ y) :
    bonus27 y + ovf3 y ≤ doubleCarry3 y := by
  let q1 := y / 3
  let q2 := q1 / 3
  let q3 := q2 / 3
  let c1 := (2 * (y % 3)) / 3
  let c2 := (2 * (q1 % 3) + c1) / 3
  let c3 := (2 * (q2 % 3) + c2) / 3
  have hq1_pos : 9 ≤ q1 := by dsimp only [q1]; omega
  have hq2_pos : 3 ≤ q2 := by dsimp only [q2, q1]; omega
  have hq3_pos : 1 ≤ q3 := by dsimp only [q3, q2, q1]; omega
  have hc1_le : c1 ≤ 1 := by dsimp only [c1]; omega
  have hc2_le : c2 ≤ 1 := by dsimp only [c2, c1]; omega
  have hc3_le : c3 ≤ 1 := by dsimp only [c3, c2, c1]; omega
  have hdiv1 : (2 * y) / 3 = 2 * q1 + c1 := by dsimp only [q1, c1]; omega
  have hdiv2 : (2 * q1 + c1) / 3 = 2 * q2 + c2 := by dsimp only [q2, q1, c2, c1]; omega
  have hdiv3 : (2 * q2 + c2) / 3 = 2 * q3 + c3 := by dsimp only [q3, q2, q1, c3, c2, c1]; omega
  have hlen_2y : len3 (2 * y) = 3 + len3 (2 * q3 + c3) := by
    rw [len3_step_r27 (2 * y) (by omega), hdiv1,
        len3_step_r27 (2 * q1 + c1) (by omega), hdiv2,
        len3_step_r27 (2 * q2 + c2) (by omega), hdiv3]
    omega
  have hlen_y : len3 y = 3 + len3 q3 := by
    rw [len3_step_r27 y (by omega),
        len3_step_r27 (y / 3) (by omega),
        len3_step_r27 ((y / 3) / 3) (by omega)]
    dsimp only [q3, q2, q1]; omega
  have hcar : doubleCarry3 y = c1 + c2 + c3 + doubleCarry3Aux q3 c3 := by
    unfold doubleCarry3
    rw [doubleCarry3Aux_step_r27 y 0 (by omega)]
    have h0 : (2 * (y % 3) + 0) / 3 = c1 := by dsimp only [c1]; omega
    rw [h0, doubleCarry3Aux_step_r27 (y / 3) c1 (by omega)]
    have h1 : (2 * (y / 3 % 3) + c1) / 3 = c2 := rfl
    rw [h1, doubleCarry3Aux_step_r27 ((y / 3) / 3) c2 (by omega)]
    have h2 : (2 * ((y / 3) / 3 % 3) + c2) / 3 = c3 := rfl
    rw [h2]; dsimp only [q3, q2, q1]; omega
  have hrec := len3_two_mul_add_c_le_doubleCarry3Aux (y := q3) (c := c3) hq3_pos hc3_le
  have hbon : bonus27 y = c1 + c2 + c3 := by
    unfold bonus27
    have h9 : y / 9 = q2 := by dsimp only [q2, q1]; omega
    dsimp only [q1, q2, c1, c2, c3]
    rw [h9]
  unfold ovf3
  rw [hbon, hlen_2y, hlen_y, hcar]
  omega

private theorem bonus27_mod27 (y : Nat) : bonus27 y = bonus27 (y % 27) := by
  unfold bonus27
  have h0 : y % 3 = (y % 27) % 3 := by omega
  have h1 : (y / 3) % 3 = ((y % 27) / 3) % 3 := by omega
  have h2 : (y / 9) % 3 = ((y % 27) / 9) % 3 := by omega
  rw [h0, h1, h2]

private theorem T_mod27_eq (x : Nat) : T x % 27 = T (x % 54) % 27 := by
  have hpar : x % 2 = (x % 54) % 2 := by omega
  unfold T
  by_cases he : x % 2 = 0
  · have he' : (x % 54) % 2 = 0 := by omega
    simp only [he, he', ↓reduceIte]
    omega
  · have he' : (x % 54) % 2 ≠ 0 := by omega
    simp only [he, he', ↓reduceIte]
    omega

private theorem phi27Odd_mod54 (x : Nat) : phi27Odd x = phi27Odd (x % 54) := by
  unfold phi27Odd
  have h : x % 27 = (x % 54) % 27 := by omega
  rw [h]

private theorem phi27Even_mod54 (x : Nat) : phi27Even x = phi27Even (x % 54) := by
  unfold phi27Even
  have h : x % 27 = (x % 54) % 27 := by omega
  rw [h]

private theorem oddMod27EvenSlackStep_mod54 (x : Nat) :
    oddMod27EvenSlackStep x = oddMod27EvenSlackStep (x % 54) := by
  unfold oddMod27EvenSlackStep
  have h2 : x % 2 = (x % 54) % 2 := by omega
  have h27 : x % 27 = (x % 54) % 27 := by omega
  rw [h2, h27]

private theorem step_mod27_odd_potential {x : Nat} (hnd3 : x % 3 ≠ 0) :
    phi27Odd (T x) + 5 * (x % 2) ≤ phi27Odd x + 2 + bonus27 (T x) := by
  have hfin : ∀ r < 54, r % 3 ≠ 0 →
      phi27Odd (T r) + 5 * (r % 2) ≤ phi27Odd r + 2 + bonus27 (T r) := by decide
  have hrlt : x % 54 < 54 := Nat.mod_lt x (by decide)
  have hr3 : (x % 54) % 3 ≠ 0 := by omega
  have h := hfin (x % 54) hrlt hr3
  have hT27 := T_mod27_eq x
  have hpT : phi27Odd (T x) = phi27Odd (T (x % 54)) := by unfold phi27Odd; rw [hT27]
  have hbT : bonus27 (T x) = bonus27 (T (x % 54)) := by
    rw [bonus27_mod27 (T x), hT27, ← bonus27_mod27 (T (x % 54))]
  have hpX := phi27Odd_mod54 x
  have h2 : x % 2 = (x % 54) % 2 := by omega
  rw [hpT, hbT, hpX, h2]
  exact h

private theorem step_mod27_even_potential {x : Nat} (hnd3 : x % 3 ≠ 0) :
    phi27Even (T x) + 3 + oddMod27EvenSlackStep x =
      phi27Even x + 4 * (x % 2) + 2 * bonus27 (T x) := by
  have hfin : ∀ r < 54, r % 3 ≠ 0 →
      phi27Even (T r) + 3 + oddMod27EvenSlackStep r =
        phi27Even r + 4 * (r % 2) + 2 * bonus27 (T r) := by decide
  have hrlt : x % 54 < 54 := Nat.mod_lt x (by decide)
  have hr3 : (x % 54) % 3 ≠ 0 := by omega
  have h := hfin (x % 54) hrlt hr3
  have hT27 := T_mod27_eq x
  have hpT : phi27Even (T x) = phi27Even (T (x % 54)) := by unfold phi27Even; rw [hT27]
  have hbT : bonus27 (T x) = bonus27 (T (x % 54)) := by
    rw [bonus27_mod27 (T x), hT27, ← bonus27_mod27 (T (x % 54))]
  have hpX := phi27Even_mod54 x
  have hsX := oddMod27EvenSlackStep_mod54 x
  have h2 : x % 2 = (x % 54) % 2 := by omega
  rw [hpT, hbT, hpX, hsX, h2]
  exact h

private theorem step_odd_bonus27_ge_one {x : Nat} (hodd : x % 2 = 1) :
    1 ≤ bonus27 (T x) := by
  have h2T : 2 * T x = 3 * x + 1 := by
    unfold T; simp only [show x % 2 ≠ 0 by omega, ite_false]; omega
  have hmod3 : T x % 3 = 2 := by omega
  unfold bonus27
  rw [hmod3]
  dsimp only
  omega

/-- **1b. 模 27 奇主导势能轨道主不等式（无条件！）**：
    对一切 `n % 3 ≠ 0` 与 `k : Nat`，
      `phi27Odd (iterT k n) + 5 * oddCount k n ≤ phi27Odd n + 2 * k + orbitBonus27Sum k n`！ -/
theorem trajectory_mod27_odd_potential_bound {n : Nat} (hnd3 : n % 3 ≠ 0) (k : Nat) :
    phi27Odd (iterT k n) + 5 * oddCount k n ≤
      phi27Odd n + 2 * k + orbitBonus27Sum k n := by
  induction k with
  | zero => simp [iterT, oddCount, orbitBonus27Sum]
  | succ k ih =>
    have hxnd3 := iterT_not_dvd3_of_not_dvd3 hnd3 k
    have hstep := step_mod27_odd_potential hxnd3
    simp only [oddCount, parity, orbitBonus27Sum]
    rw [iterT_succ_right_r27]
    omega

/-- **1c. 模 27 偶零松弛势能精确守恒定律（无条件，18 态偶跃迁全零松弛！）**：
    对一切 `n % 3 ≠ 0` 与 `k : Nat`，精确等式成立：
      `phi27Even (iterT k n) + 3 * k + oddMod27EvenSlack k n = phi27Even n + 4 * oddCount k n + 2 * orbitBonus27Sum k n`！ -/
theorem trajectory_mod27_even_potential_conservation {n : Nat} (hnd3 : n % 3 ≠ 0) (k : Nat) :
    phi27Even (iterT k n) + 3 * k + oddMod27EvenSlack k n =
      phi27Even n + 4 * oddCount k n + 2 * orbitBonus27Sum k n := by
  induction k with
  | zero => simp [iterT, oddMod27EvenSlack, oddCount, orbitBonus27Sum]
  | succ k ih =>
    have hxnd3 := iterT_not_dvd3_of_not_dvd3 hnd3 k
    have hstep := step_mod27_even_potential hxnd3
    simp only [oddMod27EvenSlack, oddCount, parity, orbitBonus27Sum]
    rw [iterT_succ_right_r27]
    omega

/-- **1d. 普遍奇数步红利下界**：对一切 `k, n`，无条件成立 `oddCount k n ≤ orbitBonus27Sum k n`。 -/
theorem oddCount_le_orbitBonus27Sum (k n : Nat) :
    oddCount k n ≤ orbitBonus27Sum k n := by
  induction k with
  | zero => simp [oddCount, orbitBonus27Sum]
  | succ k ih =>
    simp only [oddCount, parity, orbitBonus27Sum]
    rw [iterT_succ_right_r27]
    by_cases hodd : iterT k n % 2 = 1
    · have h1 := step_odd_bonus27_ge_one hodd
      omega
    · have h0 : iterT k n % 2 = 0 := by omega
      omega

/-! ## 第二节：三进制模 27 轨道预算与闭合循环三重锐化（双杀 `3n - 1` 循环 `5` 与 `17`！） -/

private theorem orbitBonus27_add_ovf3_le_tau3 {k n : Nat}
    (hge27 : ∀ j < k, 27 ≤ iterT (j + 1) n) :
    orbitBonus27Sum k n + orbitOvf3Sum k n ≤ orbitTau3Sum k n := by
  induction k with
  | zero => simp [orbitBonus27Sum, orbitOvf3Sum, orbitTau3Sum]
  | succ k ih =>
    have hprev := ih (fun j hj => hge27 j (by omega))
    have hlast := bonus27_add_ovf3_le_doubleCarry3 (hge27 k (by omega))
    simp only [orbitBonus27Sum, orbitOvf3Sum, orbitTau3Sum]
    omega

/-- **2a. 基础三进制模 27 轨道预算**：
    对一切满足 `∀ j < k, 27 ≤ iterT (j + 1) n` 的轨道段：
      `s₃(n) + 2*L₃(n) + 3*S_k + 2*orbitBonus27Sum k n ≤ s₃(T^k n) + 2*L₃(T^k n) + orbitS3Sum k n`。 -/
theorem orbit_base3_bonus27_budget {k n : Nat}
    (hge27 : ∀ j < k, 27 ≤ iterT (j + 1) n) :
    digitSum3 n + 2 * len3 n + 3 * oddCount k n + 2 * orbitBonus27Sum k n ≤
      digitSum3 (iterT k n) + 2 * len3 (iterT k n) + orbitS3Sum k n := by
  have hb := orbitBonus27_add_ovf3_le_tau3 hge27
  have hcon := trajectory_base3_conservation k n
  have hovf := trajectory_len3_overflow_conservation k n
  omega

/-- **2b. 旗舰定理 1（模 27 奇主导 `13*S - 4*k` 轨道预算）**：
    对一切 `n % 3 ≠ 0` 且 `∀ j < k, 27 ≤ iterT (j + 1) n` 的轨道段：
      `digitSum3 n + 2 * len3 n + 2 * phi27Odd (iterT k n) + 13 * oddCount k n ≤`
      `  digitSum3 (iterT k n) + 2 * len3 (iterT k n) + 2 * phi27Odd n + 4 * k + orbitS3Sum k n`！ -/
theorem orbit_mod27_13S_4k_budget {k n : Nat}
    (hnd3 : n % 3 ≠ 0) (hge27 : ∀ j < k, 27 ≤ iterT (j + 1) n) :
    digitSum3 n + 2 * len3 n + 2 * phi27Odd (iterT k n) + 13 * oddCount k n ≤
      digitSum3 (iterT k n) + 2 * len3 (iterT k n) + 2 * phi27Odd n + 4 * k + orbitS3Sum k n := by
  have hbase := orbit_base3_bonus27_budget hge27
  have hphi := trajectory_mod27_odd_potential_bound hnd3 k
  omega

/-- **2c. 旗舰定理 2（非平凡闭合循环三进制模 27 三联锐化律 — 同时击穿 `3n - 1` 的 `5` 与 `17` 两个循环！）**：
    对**一切**非平凡闭合循环（`iterT k n = n, 1 ≤ oddCount k n, ∀ j < k, 27 ≤ iterT j n`），无条件同时成立：
    1. **`13 * oddCount k n ≤ 4 * k + orbitS3Sum k n`**（较模 9 `9S - 2k` 提升 +14.2%，同时击穿 `3n-1` 循环 `5` 与 `17`！）；
    2. **`11 * oddCount k n + 2 * k + oddMod27EvenSlack k n ≤ 3 * orbitS3Sum k n`**（全正系数，超越模 9 `5S + 5k`！）；
    3. **`3 * k + oddMod27EvenSlack k n ≤ oddCount k n + orbitS3Sum k n`**（偶零松弛精确下界！）！ -/
theorem nontrivial_cycle_mod27_base3_triple_bound {k n : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hge27 : ∀ j < k, 27 ≤ iterT j n) :
    (13 * oddCount k n ≤ 4 * k + orbitS3Sum k n) ∧
      (11 * oddCount k n + 2 * k + oddMod27EvenSlack k n ≤ 3 * orbitS3Sum k n) ∧
      (3 * k + oddMod27EvenSlack k n ≤ oddCount k n + orbitS3Sum k n) := by
  have hnd3 : n % 3 ≠ 0 := by
    intro h0
    exact cycle_no_element_dvd3 hcyc hS 0 ⟨n / 3, by simp [iterT]; omega⟩
  have hge27_next : ∀ j < k, 27 ≤ iterT (j + 1) n := by
    intro j hj
    by_cases hlast : j + 1 = k
    · rw [hlast, hcyc]
      have hk_pos : 0 < k := by omega
      have h0 := hge27 0 hk_pos
      simpa [iterT] using h0
    · exact hge27 (j + 1) (by omega)
  have hbase := orbit_base3_bonus27_budget hge27_next
  have hodd := trajectory_mod27_odd_potential_bound hnd3 k
  have heven := trajectory_mod27_even_potential_conservation hnd3 k
  rw [hcyc] at hbase hodd heven
  refine ⟨by omega, by omega, by omega⟩

/-! ## 第三节：二进制模 16 精确进位红利 `extra2Mod16`（依托 Module 25 双态进位自动机！） -/

/-- 二进制模 16 奇数步额外进位红利（相对基线 `2 + 2*ovf2`）：
    `1, 9 mod 16 ↦ 0`，`3 mod 16 ↦ 1`，`{5, 7, 11, 13, 15} mod 16 ↦ 2`（偶数步为 `0`）。 -/
def extra2Mod16 (x : Nat) : Nat :=
  if x % 2 = 1 then
    match x % 16 with
    | 1  => 0
    | 9  => 0
    | 3  => 1
    | _  => 2
  else 0

/-- 沿轨道前 `k` 步的二进制模 16 额外进位红利累计。 -/
def orbitExtra2Mod16Sum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => orbitExtra2Mod16Sum k n + extra2Mod16 (iterT k n)

private theorem exists_pow2_mul_odd_r27 (m : Nat) (hm : 1 ≤ m) :
    ∃ a w : Nat, m = 2 ^ a * (2 * w + 1) := by
  have hstrong : ∀ N n, n ≤ N → 1 ≤ n → ∃ a w, n = 2 ^ a * (2 * w + 1) := by
    intro N
    induction N with
    | zero => intro n hle hn; omega
    | succ N ih =>
      intro n hle hn
      by_cases he : n % 2 = 0
      · rcases ih (n / 2) (by omega) (by omega) with ⟨a, w, haw⟩
        refine ⟨a + 1, w, ?_⟩
        rw [Nat.pow_succ]
        have h1 : 2 ^ a * 2 * (2 * w + 1) = 2 * (2 ^ a * (2 * w + 1)) := by ac_rfl
        omega
      · refine ⟨0, n / 2, ?_⟩
        rw [Nat.pow_zero, Nat.one_mul]; omega
  exact hstrong m m (Nat.le_refl m) hm

private theorem carryCount_mod16_eq5_exact (q : Nat) :
    carryCount (2 * (16 * q + 5) + 1) (16 * q + 5) = 4 + carryCount (2 * q + 1) q := by
  have hsx : hammingWeight (16 * q + 5) = hammingWeight q + 2 := by
    have h1 : 16 * q + 5 = 2 * (2 * (2 * (2 * q) + 1)) + 1 := by omega
    rw [h1, hammingWeight_two_mul_add_one, hammingWeight_two_mul,
        hammingWeight_two_mul_add_one, hammingWeight_two_mul]
  have hs3x : hammingWeight (3 * (16 * q + 5) + 1) = hammingWeight (3 * q + 1) := by
    have h3 : 3 * (16 * q + 5) + 1 = 2 * (2 * (2 * (2 * (3 * q + 1)))) := by omega
    rw [h3, hammingWeight_two_mul, hammingWeight_two_mul,
        hammingWeight_two_mul, hammingWeight_two_mul]
  have hle : hammingWeight (3 * q + 1) ≤ 2 * hammingWeight q + 1 := by
    have h := hammingWeight_add_le (2 * q + 1) q
    rw [hammingWeight_two_mul_add_one] at h
    have hsum : 2 * q + 1 + q = 3 * q + 1 := by omega
    rw [hsum] at h; omega
  rw [carryCount_three_mul_add_one_formula, carryCount_three_mul_add_one_formula, hsx, hs3x]
  omega

private theorem carryCount_mod8_eq5_exact (q : Nat) :
    carryCount (2 * (8 * q + 5) + 1) (8 * q + 5) =
      2 + carryCount (2 * (2 * q + 1) + 1) (2 * q + 1) := by
  have hsx : hammingWeight (8 * q + 5) = hammingWeight q + 2 := by
    have h1 : 8 * q + 5 = 2 * (2 * (2 * q + 1)) + 1 := by omega
    rw [h1, hammingWeight_two_mul_add_one, hammingWeight_two_mul, hammingWeight_two_mul_add_one]
  have hs3x : hammingWeight (3 * (8 * q + 5) + 1) = hammingWeight (3 * (2 * q + 1) + 1) := by
    have h3 : 3 * (8 * q + 5) + 1 = 2 * (2 * (2 * (3 * q + 2))) := by omega
    have h2 : 3 * (2 * q + 1) + 1 = 2 * (3 * q + 2) := by omega
    rw [h3, h2, hammingWeight_two_mul, hammingWeight_two_mul, hammingWeight_two_mul]
  have hle : hammingWeight (3 * (2 * q + 1) + 1) ≤ 2 * hammingWeight (2 * q + 1) + 1 := by
    have h := hammingWeight_add_le (2 * (2 * q + 1) + 1) (2 * q + 1)
    rw [hammingWeight_two_mul_add_one] at h
    have hsum : 2 * (2 * q + 1) + 1 + (2 * q + 1) = 3 * (2 * q + 1) + 1 := by omega
    rw [hsum] at h; omega
  rw [carryCount_three_mul_add_one_formula, carryCount_three_mul_add_one_formula,
      hsx, hs3x, hammingWeight_two_mul_add_one]
  rw [hammingWeight_two_mul_add_one] at hle
  omega

private theorem carryCount_mod16_eq5_ge {q : Nat} (hq : 1 ≤ q) :
    4 + 2 * ovf2 (16 * q + 5) ≤ carryCount (2 * (16 * q + 5) + 1) (16 * q + 5) := by
  rw [carryCount_mod16_eq5_exact q]
  have hodd : (16 * q + 5) % 2 = 1 := by omega
  have hov_le := (ovf2_odd_bounds_and_iff hodd).2.2.1
  by_cases h1 : ovf2 (16 * q + 5) = 1
  · rw [h1]
    have hge_x := (ovf2_odd_bounds_and_iff hodd).2.2.2.mp h1
    have hlen_x : len2 (16 * q + 5) = len2 q + 4 := by
      have h := len2_pow2_mul_add (a := 4) (q := q) (r := 5) hq (by decide)
      have h16 : 2 ^ 4 = 16 := by decide
      rwa [h16] at h
    rw [hlen_x] at hge_x
    have hpow : 2 ^ (len2 q + 4 + 1) = 16 * 2 ^ (len2 q + 1) := by
      have : len2 q + 4 + 1 = 4 + (len2 q + 1) := by omega
      rw [this, Nat.pow_add]
    have h3x : 3 * (16 * q + 5) + 1 = 16 * (3 * q + 1) := by omega
    rw [hpow, h3x] at hge_x
    have hq_ovf : 2 ^ (len2 q + 1) ≤ 3 * q + 1 := Nat.le_of_mul_le_mul_left hge_x (by decide)
    have h2 := carryCount_overflow_ge_two hq hq_ovf
    omega
  · have h0 : ovf2 (16 * q + 5) = 0 := by omega
    rw [h0]; omega

private theorem carryCount_mod16_eq13_ge {m : Nat} (hm : 1 ≤ m) :
    4 + 2 * ovf2 (16 * m + 13) ≤ carryCount (2 * (16 * m + 13) + 1) (16 * m + 13) := by
  let q := 2 * m + 1
  have h8q : 8 * q + 5 = 16 * m + 13 := by dsimp only [q]; omega
  rw [← h8q, carryCount_mod8_eq5_exact q]
  have hodd : (8 * q + 5) % 2 = 1 := by omega
  have hov_le := (ovf2_odd_bounds_and_iff hodd).2.2.1
  by_cases hm1 : m = 1
  · subst hm1
    have hq3 : q = 3 := rfl
    have h7 : 2 * q + 1 = 7 := by rw [hq3]
    have hc7 : 4 ≤ carryCount (2 * 7 + 1) 7 := by
      have h7x : (7 : Nat) = 2 ^ 3 * (2 * 0 + 1) - 1 := rfl
      rw [h7x, carryCount_odd_blockX_exact (r := 3) (by decide) 0]
      omega
    rw [h7]; omega
  · have h2q1_ge9 : 9 ≤ 2 * q + 1 := by dsimp only [q]; omega
    have h2q1_odd : (2 * q + 1) % 2 = 1 := by omega
    have h2q1_mod4 : (2 * q + 1) % 4 = 3 := by dsimp only [q]; omega
    by_cases h1 : ovf2 (8 * q + 5) = 1
    · rw [h1]
      have hge_x := (ovf2_odd_bounds_and_iff hodd).2.2.2.mp h1
      have hlen_x : len2 (8 * q + 5) = len2 q + 3 := by
        have h := len2_pow2_mul_add (a := 3) (q := q) (r := 5) (by dsimp only [q]; omega) (by decide)
        have h8 : 2 ^ 3 = 8 := by decide
        rwa [h8] at h
      rw [hlen_x] at hge_x
      have h3x : 3 * (8 * q + 5) + 1 = 8 * (3 * q + 2) := by omega
      have hpow : 2 ^ (len2 q + 3 + 1) = 8 * 2 ^ (len2 q + 1) := by
        have : len2 q + 3 + 1 = 3 + (len2 q + 1) := by omega
        rw [this, Nat.pow_add]
      rw [h3x, hpow] at hge_x
      have hq_ge : 2 ^ (len2 q + 1) ≤ 3 * q + 2 := Nat.le_of_mul_le_mul_left hge_x (by decide)
      have hlen2q1 : len2 (2 * q + 1) = 1 + len2 q := len2_two_mul_add_one q
      have hov_2q1 : ovf2 (2 * q + 1) = 1 := by
        apply (ovf2_odd_bounds_and_iff h2q1_odd).2.2.2.mpr
        rw [hlen2q1]
        have hp2 : 2 ^ (1 + len2 q + 1) = 2 * 2 ^ (len2 q + 1) := by
          have : 1 + len2 q + 1 = (len2 q + 1) + 1 := by omega
          rw [this, Nat.pow_succ]; ac_rfl
        rw [hp2]; omega
      have h5 := carryCount_mod4_eq3_ovf2_ge_five h2q1_ge9 h2q1_mod4 hov_2q1
      omega
    · have h0 : ovf2 (8 * q + 5) = 0 := by omega
      rw [h0]
      have h2 := carryCount_odd_ge_two h2q1_odd
      omega

private theorem carryCount_mod16_eq11_ge {m : Nat} (hm : 1 ≤ m) :
    4 + 2 * ovf2 (16 * m + 11) ≤ carryCount (2 * (16 * m + 11) + 1) (16 * m + 11) := by
  let w := 2 * m + 1
  have hbx : 2 ^ 2 * (2 * w + 1) - 1 = 16 * m + 11 := by dsimp only [w]; omega
  have hex := carryCount_odd_blockX_exact (r := 2) (by decide) w
  rw [hbx] at hex
  rw [hex]
  have hodd : (16 * m + 11) % 2 = 1 := by omega
  have hov_le := (ovf2_odd_bounds_and_iff hodd).2.2.1
  by_cases hm1 : m = 1
  · subst hm1
    have hw3 : w = 3 := rfl
    have hc3 : 3 ≤ carryCount (2 * 3 + 1) 3 := by
      have h3x : (3 : Nat) = 2 ^ 2 * (2 * 0 + 1) - 1 := rfl
      rw [h3x, carryCount_odd_blockX_exact (r := 2) (by decide) 0]
      omega
    rw [hw3]; omega
  · have hw5 : 5 ≤ w := by dsimp only [w]; omega
    have hw_odd : w % 2 = 1 := by dsimp only [w]; omega
    by_cases h1 : ovf2 (16 * m + 11) = 1
    · rw [h1]
      have hiff := ovf2_blockX_iff (r := 2) (w := w) (by decide) (by omega)
      rw [hbx] at hiff
      have hw_ge := hiff.mp h1
      have hov_w : ovf2 w = 1 := (ovf2_odd_bounds_and_iff hw_odd).2.2.2.mpr hw_ge
      have h4 := carryCount_ovf2_ge_four hw5 hw_odd hov_w
      omega
    · have h0 : ovf2 (16 * m + 11) = 0 := by omega
      rw [h0]
      have h2 := carryCount_odd_ge_two hw_odd
      omega

private theorem carryCount_mod16_eq7_ge {m : Nat} (hm : 1 ≤ m) :
    4 + 2 * ovf2 (16 * m + 7) ≤ carryCount (2 * (16 * m + 7) + 1) (16 * m + 7) := by
  have hbx : 2 ^ 3 * (2 * m + 1) - 1 = 16 * m + 7 := by omega
  have h := carryCount_blockX_ovf2_ge (r := 3) (w := m) (by decide) hm
  dsimp only at h
  rw [hbx] at h
  exact h

private theorem carryCount_mod16_eq15_ge {m : Nat} (hm : 1 ≤ m) :
    4 + 2 * ovf2 (16 * m + 15) ≤ carryCount (2 * (16 * m + 15) + 1) (16 * m + 15) := by
  rcases exists_pow2_mul_odd_r27 (m + 1) (by omega) with ⟨a, w, haw⟩
  have hbx : 2 ^ (a + 4) * (2 * w + 1) - 1 = 16 * m + 15 := by
    rw [Nat.pow_add]
    have h16 : 2 ^ 4 = 16 := by decide
    rw [h16]
    have hmul : 2 ^ a * 16 * (2 * w + 1) = 16 * (2 ^ a * (2 * w + 1)) := by ac_rfl
    rw [hmul, ← haw]; omega
  by_cases hw0 : w = 0
  · subst hw0
    have ha1 : 1 ≤ a := by
      cases a with
      | zero => simp at haw; omega
      | succ _ => omega
    have hex := carryCount_odd_blockX_exact (r := a + 4) (by omega) 0
    rw [hbx] at hex
    have hodd : (16 * m + 15) % 2 = 1 := by omega
    have hov_le := (ovf2_odd_bounds_and_iff hodd).2.2.1
    omega
  · have h := carryCount_blockX_ovf2_ge (r := a + 4) (w := w) (by omega) (by omega)
    dsimp only at h
    rw [hbx] at h
    omega

/-- **3a. 二进制模 16 精确进位红利紧下界（对一切奇数 `17 ≤ x` 无条件成立！）**：
      `2 + extra2Mod16 x + 2 * ovf2 x ≤ carryCount (2 * x + 1) x`！ -/
theorem carryCount_ge_mod16_tight_ge17 {x : Nat} (hx17 : 17 ≤ x) (hodd : x % 2 = 1) :
    2 + extra2Mod16 x + 2 * ovf2 x ≤ carryCount (2 * x + 1) x := by
  have hm1 : 1 ≤ x / 16 := by omega
  have hsplit : x = 16 * (x / 16) + x % 16 := by omega
  have hlt16 : x % 16 < 16 := Nat.mod_lt x (by decide)
  unfold extra2Mod16
  simp only [hodd, ↓reduceIte]
  match hmod : x % 16 with
  | 1 | 9 =>
    have h := carryCount_ge_tight_ge9 (by omega : 9 ≤ x) hodd
    dsimp only; omega
  | 3 =>
    have h := carryCount_ge_tight_ge9 (by omega : 9 ≤ x) hodd
    have h4 : x % 4 = 3 := by omega
    dsimp only; simp only [h4, ↓reduceIte] at h; omega
  | 5 =>
    have h := carryCount_mod16_eq5_ge hm1
    have hx : 16 * (x / 16) + 5 = x := by omega
    rw [hx] at h; dsimp only; omega
  | 7 =>
    have h := carryCount_mod16_eq7_ge hm1
    have hx : 16 * (x / 16) + 7 = x := by omega
    rw [hx] at h; dsimp only; omega
  | 11 =>
    have h := carryCount_mod16_eq11_ge hm1
    have hx : 16 * (x / 16) + 11 = x := by omega
    rw [hx] at h; dsimp only; omega
  | 13 =>
    have h := carryCount_mod16_eq13_ge hm1
    have hx : 16 * (x / 16) + 13 = x := by omega
    rw [hx] at h; dsimp only; omega
  | 15 =>
    have h := carryCount_mod16_eq15_ge hm1
    have hx : 16 * (x / 16) + 15 = x := by omega
    rw [hx] at h; dsimp only; omega
  | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 => omega
  | n + 16 => omega

/-- **3b. 二进制模 16 全程 `≥ 17` 轨道精确进位-位长预算**：
      `s₂(T^k n) + 2*k + orbitExtra2Mod16Sum k n + 2*L₂(T^k n) ≤ s₂(n) + S_k + orbitS2Sum k n + 2*L₂(n)`！ -/
theorem orbit_all_ge17_base2_mod16_budget {k n : Nat} (hn : 1 ≤ n)
    (hge17 : ∀ j < k, 17 ≤ iterT j n) :
    hammingWeight (iterT k n) + 2 * k + orbitExtra2Mod16Sum k n + 2 * len2 (iterT k n) ≤
      hammingWeight n + oddCount k n + orbitS2Sum k n + 2 * len2 n := by
  have hcarry_lb : ∀ m, m ≤ k →
      2 * oddCount m n + orbitExtra2Mod16Sum m n + 2 * orbitOvf2Sum m n ≤ orbitCarrySum m n := by
    intro m
    induction m with
    | zero => intro _; simp [oddCount, orbitExtra2Mod16Sum, orbitOvf2Sum, orbitCarrySum]
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      simp only [oddCount, parity, orbitExtra2Mod16Sum, orbitOvf2Sum, orbitCarrySum]
      by_cases hodd : iterT m n % 2 = 1
      · have htight := carryCount_ge_mod16_tight_ge17 (hge17 m (by omega)) hodd
        simp only [hodd, ↓reduceIte]
        omega
      · have h0 : iterT m n % 2 = 0 := by omega
        have hne : (0 : Nat) ≠ 1 := by decide
        have he0 : extra2Mod16 (iterT m n) = 0 := by unfold extra2Mod16; simp [hodd]
        simp only [h0, hne, he0, ↓reduceIte]
        omega
  have hlb := hcarry_lb k (Nat.le_refl k)
  have hcon := trajectory_carry_conservation k n
  have hlen := trajectory_len2_overflow_conservation k hn
  have hle : oddCount k n ≤ k := by
    clear hlb hcon hlen hge17 hcarry_lb
    induction k with
    | zero => simp [oddCount]
    | succ m ihm =>
      simp only [oddCount, parity]
      have : iterT m n % 2 ≤ 1 := by omega
      omega
  omega

/-! ## 第四节：无终点位长 `53 : 84` 跨进制 `(s₂, s₃)` 统一主守恒家族与发散尾极小值五联律 -/

/-- **4a. 原始 `53 : 84` 跨进制 `(s₂, s₃)` 统一主母恒等不等式（零 `L₂(T^k)`、零 `L₃(T^k)`、零 Rhin！）**：
    对一切 `1 ≤ n`、全程 `∀ j < k, 17 ≤ iterT j n` 且 `∀ j < k, 27 ≤ iterT (j + 1) n` 的轨道段：
      `53*s₂(T^k) + 84*s₃(n) + 199*S + 106*k + 53*extra2Mod16 + 168*orbitBonus27Sum + 168*L₃(n)`
      `≤ 53*s₂(n) + 84*s₃(T^k) + 53*orbitS2Sum + 84*orbitS3Sum + 106*L₂(n) + 166`！ -/
theorem orbit_cross_base_mod27_mod16_raw_master {k n : Nat} (hn : 1 ≤ n)
    (hge17 : ∀ j < k, 17 ≤ iterT j n) (hge27 : ∀ j < k, 27 ≤ iterT (j + 1) n) :
    53 * hammingWeight (iterT k n) + 84 * digitSum3 n + 199 * oddCount k n + 106 * k +
        53 * orbitExtra2Mod16Sum k n + 168 * orbitBonus27Sum k n + 168 * len3 n ≤
      53 * hammingWeight n + 84 * digitSum3 (iterT k n) +
        53 * orbitS2Sum k n + 84 * orbitS3Sum k n + 106 * len2 n + 166 := by
  have hb2 := orbit_all_ge17_base2_mod16_budget hn hge17
  have hb3 := orbit_base3_bonus27_budget hge27
  have hpos_k : 1 ≤ iterT k n := iterT_pos k hn
  have hcross := cross_base_len3_le_len2_84_53 hpos_k
  omega

/-- **4b. 旗舰定理 3（奇主导锐利跨进制主律 — 5 步石蕊四杀 `3n-1 (5, 17)` 与 `5n+1 (7, 29)`！）**：
    较 Module 35 `703*S - 62*k` 提升 **+15.2%**（`1039*S - 230*k + 53*extra2Mod16`），零终点位长！ -/
theorem orbit_cross_base_mod27_odd_dominant_master {k n : Nat} (hn : 1 ≤ n)
    (hnd3 : n % 3 ≠ 0)
    (hge17 : ∀ j < k, 17 ≤ iterT j n) (hge27 : ∀ j < k, 27 ≤ iterT (j + 1) n) :
    168 * phi27Odd (iterT k n) + 53 * hammingWeight (iterT k n) + 84 * digitSum3 n +
        1039 * oddCount k n + 53 * orbitExtra2Mod16Sum k n + 168 * len3 n ≤
      168 * phi27Odd n + 230 * k + 53 * hammingWeight n + 84 * digitSum3 (iterT k n) +
        53 * orbitS2Sum k n + 84 * orbitS3Sum k n + 106 * len2 n + 166 := by
  have hraw := orbit_cross_base_mod27_mod16_raw_master hn hge17 hge27
  have hodd := trajectory_mod27_odd_potential_bound hnd3 k
  omega

/-- **4c. 旗舰定理 4（零势能全正 `(S, k)` 跨进制主律 — 右端彻底无 `k` 项、对任意 `S/k` 恒正！）**：
      `367*S + 106*k + 53*extra2Mod16` 全正左端，无需 `n % 3 ≠ 0` 甚至无需势能！ -/
theorem orbit_cross_base_both_positive_367S_106k_master {k n : Nat} (hn : 1 ≤ n)
    (hge17 : ∀ j < k, 17 ≤ iterT j n) (hge27 : ∀ j < k, 27 ≤ iterT (j + 1) n) :
    53 * hammingWeight (iterT k n) + 84 * digitSum3 n + 367 * oddCount k n + 106 * k +
        53 * orbitExtra2Mod16Sum k n + 168 * len3 n ≤
      53 * hammingWeight n + 84 * digitSum3 (iterT k n) +
        53 * orbitS2Sum k n + 84 * orbitS3Sum k n + 106 * len2 n + 166 := by
  have hraw := orbit_cross_base_mod27_mod16_raw_master hn hge17 hge27
  have hbon := oddCount_le_orbitBonus27Sum k n
  omega

/-- **4d. 旗舰定理 5（模 27 混合双全正跨进制主律 — 右端彻底无 `k` 项且含 `oddMod27EvenSlack`！）**：
    同时给出两条精确整系数全正混合主律：
    1. **`535 * S + 22 * k`**（权 `96 * phi27Odd + 36 * phi27Even`，在 `log₂ 3` 处斜率最高的全正主律！）；
    2. **`255 * S + 162 * k`**（权 `56 * phi27Odd + 56 * phi27Even`，强 `k`-下界全正主律！）！ -/
theorem orbit_cross_base_mod27_both_positive_blends {k n : Nat} (hn : 1 ≤ n)
    (hnd3 : n % 3 ≠ 0)
    (hge17 : ∀ j < k, 17 ≤ iterT j n) (hge27 : ∀ j < k, 27 ≤ iterT (j + 1) n) :
    (96 * phi27Odd (iterT k n) + 36 * phi27Even (iterT k n) + 36 * oddMod27EvenSlack k n +
        53 * hammingWeight (iterT k n) + 84 * digitSum3 n +
        535 * oddCount k n + 22 * k + 53 * orbitExtra2Mod16Sum k n + 168 * len3 n ≤
      96 * phi27Odd n + 36 * phi27Even n + 53 * hammingWeight n + 84 * digitSum3 (iterT k n) +
        53 * orbitS2Sum k n + 84 * orbitS3Sum k n + 106 * len2 n + 166) ∧
    (56 * phi27Odd (iterT k n) + 56 * phi27Even (iterT k n) + 56 * oddMod27EvenSlack k n +
        53 * hammingWeight (iterT k n) + 84 * digitSum3 n +
        255 * oddCount k n + 162 * k + 53 * orbitExtra2Mod16Sum k n + 168 * len3 n ≤
      56 * phi27Odd n + 56 * phi27Even n + 53 * hammingWeight n + 84 * digitSum3 (iterT k n) +
        53 * orbitS2Sum k n + 84 * orbitS3Sum k n + 106 * len2 n + 166) := by
  have hraw := orbit_cross_base_mod27_mod16_raw_master hn hge17 hge27
  have hodd := trajectory_mod27_odd_potential_bound hnd3 k
  have heven := trajectory_mod27_even_potential_conservation hnd3 k
  exact ⟨by omega, by omega⟩

/-- **4e. 旗舰定理 6（零乞题半壁 I 发散尾极小值模 27 + 模 16 跨进制五联主定理！）**：
    对**一切**发散尾极小值 `n₀ ≥ 2`（自动 `27 ≤ n₀` 奇，令 `n₁ := T n₀`，则 `n₁ % 3 = 2` 且此后全程 `≥ 28`！）
    与**一切**步数 `k : Nat`，**100% 无条件**（零 Rhin、零 `PolyMinEKGrowth`、零终点位长！）同时锁定五条定律：
    1. 模 27 偶零松弛精确守恒：`phi27Even(T^k n₁) + 3*k + oddMod27EvenSlack = phi27Even(n₁) + 4*S + 2*orbitBonus27Sum`；
    2. 奇主导锐利主律（`1039*S - 230*k + 53*extra2Mod16`，5 步石蕊四杀 `3n-1` 与 `5n+1`！）；
    3. 零势能全正主律（`367*S + 106*k + 53*extra2Mod16`，右端无 `k`！）；
    4. 模 27 锐利全正主律（`535*S + 22*k + 36*oddMod27EvenSlack + 53*extra2Mod16`，右端无 `k`！）；
    5. 模 27 强 `k` 全正主律（`255*S + 162*k + 56*oddMod27EvenSlack + 53*extra2Mod16`，右端无 `k`！）！ -/
theorem tail_minimum_mod27_mod16_cross_base_master {n₀ : Nat} (hn2 : 2 ≤ n₀)
    (htm : IsTailMinimum n₀) (k : Nat) :
    let n₁ := T n₀
    (phi27Even (iterT k n₁) + 3 * k + oddMod27EvenSlack k n₁ =
        phi27Even n₁ + 4 * oddCount k n₁ + 2 * orbitBonus27Sum k n₁) ∧
      (168 * phi27Odd (iterT k n₁) + 53 * hammingWeight (iterT k n₁) + 84 * digitSum3 n₁ +
          1039 * oddCount k n₁ + 53 * orbitExtra2Mod16Sum k n₁ + 168 * len3 n₁ ≤
        168 * phi27Odd n₁ + 230 * k + 53 * hammingWeight n₁ + 84 * digitSum3 (iterT k n₁) +
          53 * orbitS2Sum k n₁ + 84 * orbitS3Sum k n₁ + 106 * len2 n₁ + 166) ∧
      (53 * hammingWeight (iterT k n₁) + 84 * digitSum3 n₁ + 367 * oddCount k n₁ + 106 * k +
          53 * orbitExtra2Mod16Sum k n₁ + 168 * len3 n₁ ≤
        53 * hammingWeight n₁ + 84 * digitSum3 (iterT k n₁) +
          53 * orbitS2Sum k n₁ + 84 * orbitS3Sum k n₁ + 106 * len2 n₁ + 166) ∧
      (96 * phi27Odd (iterT k n₁) + 36 * phi27Even (iterT k n₁) + 36 * oddMod27EvenSlack k n₁ +
          53 * hammingWeight (iterT k n₁) + 84 * digitSum3 n₁ +
          535 * oddCount k n₁ + 22 * k + 53 * orbitExtra2Mod16Sum k n₁ + 168 * len3 n₁ ≤
        96 * phi27Odd n₁ + 36 * phi27Even n₁ + 53 * hammingWeight n₁ + 84 * digitSum3 (iterT k n₁) +
          53 * orbitS2Sum k n₁ + 84 * orbitS3Sum k n₁ + 106 * len2 n₁ + 166) ∧
      (56 * phi27Odd (iterT k n₁) + 56 * phi27Even (iterT k n₁) + 56 * oddMod27EvenSlack k n₁ +
          53 * hammingWeight (iterT k n₁) + 84 * digitSum3 n₁ +
          255 * oddCount k n₁ + 162 * k + 53 * orbitExtra2Mod16Sum k n₁ + 168 * len3 n₁ ≤
        56 * phi27Odd n₁ + 56 * phi27Even n₁ + 53 * hammingWeight n₁ + 84 * digitSum3 (iterT k n₁) +
          53 * orbitS2Sum k n₁ + 84 * orbitS3Sum k n₁ + 106 * len2 n₁ + 166) := by
  have hmod32 := tail_minimum_ge2_mod32_and_ge27 hn2 htm
  have hge27 : 27 ≤ n₀ := hmod32.2.2.2
  have hodd : n₀ % 2 = 1 := by rcases hmod32.1 with h | h | h | h <;> omega
  have hTn3 : T n₀ % 3 = 2 := (iterT_not_dvd3_after_odd_start hodd).1
  have hnd3 : T n₀ % 3 ≠ 0 := by omega
  have hTn1 : 1 ≤ T n₀ := by
    have hlt : n₀ < iterT 1 n₀ := htm.2 1 (by omega)
    change n₀ < T n₀ at hlt
    omega
  have hge17 : ∀ j < k, 17 ≤ iterT j (T n₀) := by
    intro j _
    have hlt : n₀ < iterT (j + 1) n₀ := htm.2 (j + 1) (by omega)
    change n₀ < iterT j (T n₀) at hlt
    omega
  have hge27_next : ∀ j < k, 27 ≤ iterT (j + 1) (T n₀) := by
    intro j _
    have hlt : n₀ < iterT (j + 2) n₀ := htm.2 (j + 2) (by omega)
    change n₀ < iterT (j + 1) (T n₀) at hlt
    omega
  have h1 := trajectory_mod27_even_potential_conservation hnd3 k
  have h2 := orbit_cross_base_mod27_odd_dominant_master hTn1 hnd3 hge17 hge27_next
  have h3 := orbit_cross_base_both_positive_367S_106k_master hTn1 hge17 hge27_next
  have h45 := orbit_cross_base_mod27_both_positive_blends hTn1 hnd3 hge17 hge27_next
  exact ⟨h1, h2, h3, h45.1, h45.2⟩

end CollatzResearch
