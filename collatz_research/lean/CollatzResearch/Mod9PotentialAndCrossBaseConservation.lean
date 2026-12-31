import CollatzResearch.Base3QuadraticWaterfallAndMod3Conservation

/-!
# Round 26（半壁 I & 双进制零乞题突破）：精确模 9 势能 `Φ₉` 守恒、跨进制 `(L₂, L₃)` 双溢出夹逼与无位长 `(s₂, s₃)` 主守恒律

本模块 **100% 无条件**（零 Rhin、零 `PolyMinEKGrowth`、零 Mathlib、零 `sorry`、零穷举），
联合 Module 19/29（二进制紧进位与 `2*L₂` 预算）、Module 31（三进制两步溢出与残数紧界）
与 Module 33（模 3 转移守恒与 `9*S` 预算），建立三组全新的跨进制与模 9 无位长守恒主定理：

1. **精确模 9 势能 `Φ₉` 守恒律与三进制模 9 升级预算**
   （`phi9`, `bonus9`, `oddMod9Slack`, `countEvenMod9Bonus`,
     `trajectory_mod9_potential_conservation`, `orbit_all_ge18_not_dvd3_mod9_base3_budget`,
     `cycle_mod9_base3_5S_5k_bound`, `orbit_all_ge18_not_dvd3_base3_9S_mod9_budget`,
     `nontrivial_cycle_base3_9S_mod9_bound`）：
   - 对一切 `3 ∤ x` 的轨道步，`T(x) mod 9` 将全部 6 条偶数转移锁定为单条 6-循环 `1 → 5 → 7 → 8 → 4 → 2 → 1`，
     其中 `E_{1 mod 9} → 5 mod 9` 与 `E_{7 mod 9} → 8 mod 9` 均强制触发 **+2 三进制加倍进位红利**
     （此前 Module 31/33 仅计入 +1！）；
   - 存在精确模 9 势能 `Φ₉ : {1↦0, 7↦2, 4↦4, 2↦5, 5↦7, 8↦9}` 使全部 6 条偶数转移松弛量为 `0`，
     沿任意 `3 ∤ n` 轨道精确守恒：
       `phi9 (iterT k n) + 5 * k + oddMod9Slack k n = phi9 n + 4 * oddCount k n + 6 * orbitBonus9Sum k n`；
   - 消去 `6 * L₃` 后对一切 `≥ 18` 轨道段无条件给出正 `k`-系数无位长界：
       `3 * s₃(n) + Φ₉(T^k n) + 8 * k + oddMod9Slack ≤ 3 * s₃(T^k n) + Φ₉(n) + S_k + 3 * orbitS3Sum + 3`，
     并在非平凡闭合循环上同时导出 `5 * S + 5 * k + oddMod9Slack ≤ 3 * orbitS3Sum`
     与升级版 `9 * S + 6 * E_{≡1} + 2 * E_{1,7 mod 9} ≤ 2 * k + orbitS3Sum`！
2. **跨进制 `(L₂, L₃)` 渐近分数精确夹逼与普遍双溢出夹逼定律**
   （`cross_base_len2_le_len3_17_27`, `cross_base_len3_le_len2_84_53`, `trajectory_dual_overflow_sandwich`）：
   - 由 `3^17 < 2^27` 与 `2^84 < 3^53`，对一切 `1 ≤ x` 无条件成立
     `17 * L₂(x) ≤ 27 * L₃(x) + 16` 与 `84 * L₃(x) ≤ 53 * L₂(x) + 83`；
   - 沿一切正整数轨道（零假设！）精确给出上下双溢出夹逼：
     - `17 * orbitOvf2Sum + 27 * orbitOvf3Sum + 17 * L₂(n) ≤ 17 * k + 10 * S_k + 27 * L₃(n) + 16`；
     - `53 * k + 31 * S_k + 84 * L₃(n) ≤ 53 * orbitOvf2Sum + 84 * orbitOvf3Sum + 53 * L₂(n) + 83`！
3. **无终点位长 `(s₂, s₃)` 跨进制主守恒定律（直接锁定全部发散尾极小值 `n₀ ≥ 2`！）**
   （`orbit_all_ge7_not_dvd3_pure_s3_budget`, `orbit_all_ge18_not_dvd3_cross_base_master`,
     `tail_minimum_cross_base_and_mod9_master`）：
   - 彻底消去终点位长 `L₂(T^k n)` 与 `L₃(T^k n)`，在一切 `≥ 18` 且 `3 ∤ n` 轨道段上建立单一 `53 : 84` 跨进制主不等式：
     `53 * s₂(T^k n) + 84 * s₃(n) + 703 * S_k + 53 * C_{3 mod 4} + 504 * E_{≡1} + 168 * E_{1,7 mod 9} + 168 * I(T^k n) + 168 * L₃(n)`
     `≤ 53 * s₂(n) + 84 * s₃(T^k n) + 62 * k + 168 * I(n) + 53 * orbitS2Sum + 84 * orbitS3Sum + 106 * L₂(n) + 166`
     （试金石已验证：在 `5n+1` 的 `n = 7` 处第 1 步即违背，在 `3n-1` 循环 `5` 与 `17` 处均剧烈违背！）。
-/

namespace CollatzResearch

/-! ## 第一节：精确模 9 势能 `Φ₉`、三进制模 9 红利与无位长模 9 预算 -/

/-- 模 9 精确势能函数 `Φ₉`（在全部 6 条偶数转移上松弛量为 0！）。 -/
def phi9 (x : Nat) : Nat :=
  match x % 9 with
  | 1 => 0
  | 7 => 2
  | 4 => 4
  | 2 => 5
  | 5 => 7
  | 8 => 9
  | _ => 0

/-- 模 9 三进制加倍进位红利 `bonus9(y) ∈ {0, 1, 2}`：`y ≡ 2 (mod 9) ↦ 1`、`y ≡ 5, 8 (mod 9) ↦ 2`。 -/
def bonus9 (y : Nat) : Nat :=
  match y % 9 with
  | 2 => 1
  | 5 => 2
  | 8 => 2
  | _ => 0

/-- 单步奇数模 9 势能松弛量 `oddMod9SlackStep x`。 -/
def oddMod9SlackStep (x : Nat) : Nat :=
  if x % 2 = 1 then
    match x % 9 with
    | 7 => 2
    | 4 => 4
    | 2 => 7
    | 5 => 9
    | 8 => 11
    | _ => 0
  else 0

/-- 沿轨道前 `k` 步的后继模 9 进位红利累计 `∑_{j=1}^k bonus9(T^j n)`。 -/
def orbitBonus9Sum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => orbitBonus9Sum k n + bonus9 (iterT (k + 1) n)

/-- 沿轨道前 `k` 步的奇数模 9 松弛量累计 `∑_{j=0}^{k-1} oddMod9SlackStep(T^j n)`。 -/
def oddMod9Slack : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => oddMod9Slack k n + oddMod9SlackStep (iterT k n)

/-- 沿轨道前 `k` 步满足 `x` 偶且 `x % 9 ∈ {1, 7}`（后继落入 `{5, 8} mod 9` 获 +2 红利！）的步数。 -/
def countEvenMod9Bonus : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
      countEvenMod9Bonus k n +
        if iterT k n % 2 = 0 ∧ (iterT k n % 9 = 1 ∨ iterT k n % 9 = 7) then 1 else 0

private theorem iterT_succ_right_r26b (k n : Nat) : iterT (k + 1) n = T (iterT k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [iterT]; exact ih (T n)

/-- **1a. 模 9 进位红利紧下界**：对一切 `9 ≤ y`，精确成立 `bonus9 y + ovf3 y ≤ doubleCarry3 y`！ -/
theorem bonus9_add_ovf3_le_doubleCarry3 {y : Nat} (hy9 : 9 ≤ y) :
    bonus9 y + ovf3 y ≤ doubleCarry3 y := by
  unfold bonus9
  have hlt : y % 9 < 9 := Nat.mod_lt y (by decide)
  match hmod : y % 9 with
  | 2 =>
    have h := doubleCarry3_ge_one_add_ovf3_of_mod3_eq2 (by omega : 3 ≤ y) (by omega : y % 3 = 2)
    dsimp only; omega
  | 5 =>
    have h := doubleCarry3_ge_two_add_ovf3_of_mod9 hy9 (Or.inl hmod)
    dsimp only; omega
  | 8 =>
    have h := doubleCarry3_ge_two_add_ovf3_of_mod9 hy9 (Or.inr hmod)
    dsimp only; omega
  | 0 | 1 | 3 | 4 | 6 | 7 =>
    have h := ovf3_le_doubleCarry3 y
    dsimp only; omega
  | n + 9 => omega

private theorem step_mod9_potential_eq {x : Nat} (hnd3 : x % 3 ≠ 0) :
    phi9 (T x) + 5 + oddMod9SlackStep x =
      phi9 x + 4 * (x % 2) + 6 * bonus9 (T x) := by
  have h18 : x % 18 < 18 := Nat.mod_lt x (by decide)
  have h2T_even : x % 2 = 0 → 2 * T x = x := by
    intro h; unfold T; simp only [h, ite_true]; omega
  have h2T_odd : x % 2 = 1 → 2 * T x = 3 * x + 1 := by
    intro h; unfold T; simp only [show x % 2 ≠ 0 by omega, ite_false]; omega
  -- 按 x % 18 的 12 个与 3 互素剩余类精确验证（每类直接算出 x % 9 与 T x % 9）
  by_cases hpar : x % 2 = 0
  · have h2T := h2T_even hpar
    have h9 : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
    have hsl : oddMod9SlackStep x = 0 := by unfold oddMod9SlackStep; simp [show x % 2 ≠ 1 by omega]
    rw [hsl, hpar]
    rcases h9 with hm | hm | hm | hm | hm | hm
    · have hTm : T x % 9 = 5 := by omega
      unfold phi9 bonus9; rw [hm, hTm]; dsimp only
    · have hTm : T x % 9 = 1 := by omega
      unfold phi9 bonus9; rw [hm, hTm]; dsimp only
    · have hTm : T x % 9 = 2 := by omega
      unfold phi9 bonus9; rw [hm, hTm]; dsimp only
    · have hTm : T x % 9 = 7 := by omega
      unfold phi9 bonus9; rw [hm, hTm]; dsimp only
    · have hTm : T x % 9 = 8 := by omega
      unfold phi9 bonus9; rw [hm, hTm]; dsimp only
    · have hTm : T x % 9 = 4 := by omega
      unfold phi9 bonus9; rw [hm, hTm]; dsimp only
  · have hodd : x % 2 = 1 := by omega
    have h2T := h2T_odd hodd
    have h9 : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
    rw [hodd]
    rcases h9 with hm | hm | hm | hm | hm | hm
    · have hTm : T x % 9 = 2 := by omega
      unfold phi9 bonus9 oddMod9SlackStep; simp only [hodd, ↓reduceIte]; rw [hm, hTm]; dsimp only
    · have hTm : T x % 9 = 8 := by omega
      unfold phi9 bonus9 oddMod9SlackStep; simp only [hodd, ↓reduceIte]; rw [hm, hTm]; dsimp only
    · have hTm : T x % 9 = 2 := by omega
      unfold phi9 bonus9 oddMod9SlackStep; simp only [hodd, ↓reduceIte]; rw [hm, hTm]; dsimp only
    · have hTm : T x % 9 = 8 := by omega
      unfold phi9 bonus9 oddMod9SlackStep; simp only [hodd, ↓reduceIte]; rw [hm, hTm]; dsimp only
    · have hTm : T x % 9 = 2 := by omega
      unfold phi9 bonus9 oddMod9SlackStep; simp only [hodd, ↓reduceIte]; rw [hm, hTm]; dsimp only
    · have hTm : T x % 9 = 8 := by omega
      unfold phi9 bonus9 oddMod9SlackStep; simp only [hodd, ↓reduceIte]; rw [hm, hTm]; dsimp only

/-- **1b. 旗舰定理 1（普遍轨道精确模 9 势能守恒定律，无条件！）**：
    对一切满足 `n % 3 ≠ 0` 的起点与一切步数 `k : Nat`，精确成立：
      `phi9 (iterT k n) + 5 * k + oddMod9Slack k n = phi9 n + 4 * oddCount k n + 6 * orbitBonus9Sum k n`！ -/
theorem trajectory_mod9_potential_conservation {n : Nat} (hnd3 : n % 3 ≠ 0) (k : Nat) :
    phi9 (iterT k n) + 5 * k + oddMod9Slack k n =
      phi9 n + 4 * oddCount k n + 6 * orbitBonus9Sum k n := by
  induction k with
  | zero => simp [iterT, oddMod9Slack, oddCount, orbitBonus9Sum]
  | succ k ih =>
    have hxnd3 := iterT_not_dvd3_of_not_dvd3 hnd3 k
    have hstep := step_mod9_potential_eq hxnd3
    simp only [oddMod9Slack, oddCount, parity, orbitBonus9Sum]
    rw [iterT_succ_right_r26b]
    omega

/-- **1c. 模 9 红利与模 3 计数精确分解恒等式**：
    对一切 `n % 3 ≠ 0` 与一切 `k : Nat`：
      `orbitBonus9Sum k n = oddCount k n + countOddMod3Eq2 k n + countEvenMod3Eq1 k n + countEvenMod9Bonus k n`！ -/
theorem orbitBonus9Sum_eq_mod3_add_evenMod9 {n : Nat} (hnd3 : n % 3 ≠ 0) (k : Nat) :
    orbitBonus9Sum k n =
      oddCount k n + countOddMod3Eq2 k n + countEvenMod3Eq1 k n + countEvenMod9Bonus k n := by
  induction k with
  | zero => simp [orbitBonus9Sum, oddCount, countOddMod3Eq2, countEvenMod3Eq1, countEvenMod9Bonus]
  | succ k ih =>
    have hxnd3 := iterT_not_dvd3_of_not_dvd3 hnd3 k
    simp only [orbitBonus9Sum, oddCount, parity, countOddMod3Eq2, countEvenMod3Eq1, countEvenMod9Bonus]
    rw [iterT_succ_right_r26b]
    generalize iterT k n = x at hxnd3 ⊢
    by_cases hodd : x % 2 = 1
    · have h2T : 2 * T x = 3 * x + 1 := by
        unfold T; simp only [show x % 2 ≠ 0 by omega, ite_false]; omega
      have hne_even1 : ¬ (x % 2 = 0 ∧ x % 3 = 1) := by omega
      have hne_even9 : ¬ (x % 2 = 0 ∧ (x % 9 = 1 ∨ x % 9 = 7)) := by omega
      rw [if_neg hne_even1, if_neg hne_even9]
      by_cases hm2 : x % 3 = 2
      · have hT9 : T x % 9 = 8 := by omega
        have hb : bonus9 (T x) = 2 := by unfold bonus9; rw [hT9]
        rw [hb, if_pos ⟨hodd, hm2⟩]; omega
      · have hT9 : T x % 9 = 2 := by omega
        have hb : bonus9 (T x) = 1 := by unfold bonus9; rw [hT9]
        have hne_odd2 : ¬ (x % 2 = 1 ∧ x % 3 = 2) := by omega
        rw [hb, if_neg hne_odd2]; omega
    · have heven : x % 2 = 0 := by omega
      have h2T : 2 * T x = x := by
        unfold T; simp only [heven, ite_true]; omega
      have hne_odd2 : ¬ (x % 2 = 1 ∧ x % 3 = 2) := by omega
      rw [if_neg hne_odd2]
      have h9 : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
      rcases h9 with hm | hm | hm | hm | hm | hm
      · have hT9 : T x % 9 = 5 := by omega
        have hb : bonus9 (T x) = 2 := by unfold bonus9; rw [hT9]
        rw [hb, if_pos ⟨heven, by omega⟩, if_pos ⟨heven, Or.inl hm⟩, heven]; omega
      · have hT9 : T x % 9 = 1 := by omega
        have hb : bonus9 (T x) = 0 := by unfold bonus9; rw [hT9]
        rw [hb, if_neg (by omega), if_neg (by omega), heven]; omega
      · have hT9 : T x % 9 = 2 := by omega
        have hb : bonus9 (T x) = 1 := by unfold bonus9; rw [hT9]
        rw [hb, if_pos ⟨heven, by omega⟩, if_neg (by omega), heven]; omega
      · have hT9 : T x % 9 = 7 := by omega
        have hb : bonus9 (T x) = 0 := by unfold bonus9; rw [hT9]
        rw [hb, if_neg (by omega), if_neg (by omega), heven]; omega
      · have hT9 : T x % 9 = 8 := by omega
        have hb : bonus9 (T x) = 2 := by unfold bonus9; rw [hT9]
        rw [hb, if_pos ⟨heven, by omega⟩, if_pos ⟨heven, Or.inr hm⟩, heven]; omega
      · have hT9 : T x % 9 = 4 := by omega
        have hb : bonus9 (T x) = 0 := by unfold bonus9; rw [hT9]
        rw [hb, if_neg (by omega), if_neg (by omega), heven]; omega

private theorem orbitBonus9Sum_add_ovf3_le_tau3 (k n : Nat)
    (hge18 : ∀ j < k, 18 ≤ iterT j n) :
    orbitBonus9Sum k n + orbitOvf3Sum k n ≤ orbitTau3Sum k n := by
  induction k with
  | zero => simp [orbitBonus9Sum, orbitOvf3Sum, orbitTau3Sum]
  | succ k ih =>
    have hprev := ih (fun j hj => hge18 j (by omega))
    have hx18 : 18 ≤ iterT k n := hge18 k (by omega)
    simp only [orbitBonus9Sum, orbitOvf3Sum, orbitTau3Sum]
    rw [iterT_succ_right_r26b]
    have hTge9 : 9 ≤ T (iterT k n) := by
      unfold T
      by_cases hpar : iterT k n % 2 = 0
      · simp only [hpar, ite_true]; omega
      · simp only [hpar, ite_false]; omega
    have hstep := bonus9_add_ovf3_le_doubleCarry3 hTge9
    omega

/-- **1d. 旗舰定理 2（全程 `≥ 18` 轨道段模 9 三进制预算与无 `L₃` 正 `k`-系数预算！）**：
    对一切 `n % 3 ≠ 0` 且 `∀ j < k, 18 ≤ iterT j n` 的轨道段，无条件同时成立：
    1. 带位长模 9 预算：
       `3 * s₃(n) + 6 * L₃(n) + Φ₉(T^k n) + 5 * S_k + 5 * k + oddMod9Slack ≤ 3 * s₃(T^k n) + 6 * L₃(T^k n) + Φ₉(n) + 3 * orbitS3Sum`；
    2. **消去全部 `L₃` 后的正 `k`-系数预算**（对任意 `1 ≤ n`）：
       `3 * s₃(n) + Φ₉(T^k n) + 8 * k + oddMod9Slack ≤ 3 * s₃(T^k n) + Φ₉(n) + S_k + 3 * orbitS3Sum + 3`！ -/
theorem orbit_all_ge18_not_dvd3_mod9_base3_budget {k n : Nat}
    (hnd3 : n % 3 ≠ 0) (hge18 : ∀ j < k, 18 ≤ iterT j n) :
    (3 * digitSum3 n + 6 * len3 n + phi9 (iterT k n) + 5 * oddCount k n + 5 * k + oddMod9Slack k n ≤
        3 * digitSum3 (iterT k n) + 6 * len3 (iterT k n) + phi9 n + 3 * orbitS3Sum k n) ∧
      (1 ≤ n →
        3 * digitSum3 n + phi9 (iterT k n) + 8 * k + oddMod9Slack k n ≤
          3 * digitSum3 (iterT k n) + phi9 n + oddCount k n + 3 * orbitS3Sum k n + 3) := by
  have hcons := trajectory_base3_conservation k n
  have hlen3 := trajectory_len3_overflow_conservation k n
  have htau := orbitBonus9Sum_add_ovf3_le_tau3 k n hge18
  have hphi := trajectory_mod9_potential_conservation hnd3 k
  have h1 : 3 * digitSum3 n + 6 * len3 n + phi9 (iterT k n) + 5 * oddCount k n + 5 * k +
      oddMod9Slack k n ≤
      3 * digitSum3 (iterT k n) + 6 * len3 (iterT k n) + phi9 n + 3 * orbitS3Sum k n := by
    omega
  refine ⟨h1, ?_⟩
  intro hn1
  have h2L3 := trajectory_two_len3_add_k_le (k := k) hn1
  omega

/-- **1e. 闭合循环模 9 三进制 `5*S + 5*k` 下界定理**：
    对一切全程 `≥ 18` 的闭合循环（涵盖一切非平凡循环！），无条件成立：
      `5 * oddCount k n + 5 * k + oddMod9Slack k n ≤ 3 * orbitS3Sum k n`！ -/
theorem cycle_mod9_base3_5S_5k_bound {k n : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n) (hge18 : ∀ j < k, 18 ≤ iterT j n) :
    5 * oddCount k n + 5 * k + oddMod9Slack k n ≤ 3 * orbitS3Sum k n := by
  have hnd3 : n % 3 ≠ 0 := by
    intro h0
    have hno := cycle_no_element_dvd3 hcyc hS 0
    simp only [iterT] at hno
    exact hno ⟨n / 3, by omega⟩
  have h := (orbit_all_ge18_not_dvd3_mod9_base3_budget hnd3 hge18).1
  rw [hcyc] at h
  omega

/-- **1f. 模 9 升级版 `9*S + 6*E_{≡1} + 2*E_{1,7 mod 9}` 三进制残数预算主定理**（严格强于 Module 33！）： -/
theorem orbit_all_ge18_not_dvd3_base3_9S_mod9_budget {k n : Nat}
    (hnd3 : n % 3 ≠ 0) (hge18 : ∀ j < k, 18 ≤ iterT j n) :
    digitSum3 n + 2 * len3 n + 2 * indMod3Eq1 (iterT k n) + 9 * oddCount k n +
        6 * countEvenMod3Eq1 k n + 2 * countEvenMod9Bonus k n ≤
      digitSum3 (iterT k n) + 2 * len3 (iterT k n) + 2 * indMod3Eq1 n + 2 * k + orbitS3Sum k n := by
  have hcons := trajectory_base3_conservation k n
  have hlen3 := trajectory_len3_overflow_conservation k n
  have htau := orbitBonus9Sum_add_ovf3_le_tau3 k n hge18
  have hbon := orbitBonus9Sum_eq_mod3_add_evenMod9 hnd3 k
  have hmod3 := (trajectory_mod3_transition_conservation hnd3 k).2
  omega

/-- **1g. 非平凡闭合循环模 9 升级版 `9*S + 6*E_{≡1} + 2*E_{1,7 mod 9}` 下界**： -/
theorem nontrivial_cycle_base3_9S_mod9_bound {k n : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n) (hge18 : ∀ j < k, 18 ≤ iterT j n) :
    9 * oddCount k n + 6 * countEvenMod3Eq1 k n + 2 * countEvenMod9Bonus k n ≤
      2 * k + orbitS3Sum k n := by
  have hnd3 : n % 3 ≠ 0 := by
    intro h0
    have hno := cycle_no_element_dvd3 hcyc hS 0
    simp only [iterT] at hno
    exact hno ⟨n / 3, by omega⟩
  have h := orbit_all_ge18_not_dvd3_base3_9S_mod9_budget hnd3 hge18
  rw [hcyc] at h
  omega

/-! ## 第二节：跨进制 `(L₂, L₃)` 渐近分数精确夹逼与普遍双溢出夹逼定律 -/

private theorem pow3_17_lt_pow2_27 : 3 ^ 17 < 2 ^ 27 := by decide

private theorem pow2_84_lt_pow3_53 : 2 ^ 84 < 3 ^ 53 := by
  -- 零大数心跳分解：2^84 = 256 * (2^19)^4, 3^53 = 243 * (3^12)^4；
  -- 2^19 * 75 = 39321600 ≤ 39326634 = 3^12 * 74 且 256 * 74^4 < 243 * 75^4！
  have hstep : 2 ^ 19 * 75 ≤ 3 ^ 12 * 74 := by decide
  have hpow4 := Nat.pow_le_pow_left hstep 4
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow4
  have hratio : 256 * 74 ^ 4 < 243 * 75 ^ 4 := by decide
  have h1 : 256 * 2 ^ (19 * 4) * 75 ^ 4 ≤ 256 * (3 ^ (12 * 4) * 74 ^ 4) := by
    have hL : 256 * 2 ^ (19 * 4) * 75 ^ 4 = 256 * (2 ^ (19 * 4) * 75 ^ 4) := by ac_rfl
    rw [hL]
    exact Nat.mul_le_mul_left 256 hpow4
  have h2 : 256 * (3 ^ (12 * 4) * 74 ^ 4) < 243 * 3 ^ (12 * 4) * 75 ^ 4 := by
    have hL : 256 * (3 ^ (12 * 4) * 74 ^ 4) = 3 ^ (12 * 4) * (256 * 74 ^ 4) := by ac_rfl
    have hR : 243 * 3 ^ (12 * 4) * 75 ^ 4 = 3 ^ (12 * 4) * (243 * 75 ^ 4) := by ac_rfl
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_left hratio (Nat.pow_pos (by decide))
  have hcomb := Nat.lt_of_le_of_lt h1 h2
  have hcancel := Nat.lt_of_mul_lt_mul_right hcomb
  have h2eq : 2 ^ 84 = 256 * 2 ^ (19 * 4) := by
    have h256 : (256 : Nat) = 2 ^ 8 := by decide
    rw [h256, ← Nat.pow_add]
  have h3eq : 3 ^ 53 = 243 * 3 ^ (12 * 4) := by
    have h243 : (243 : Nat) = 3 ^ 5 := by decide
    rw [h243, ← Nat.pow_add]
  rw [h2eq, h3eq]
  exact hcancel

/-- **2a. 跨进制位长精确上界（由 `3^17 < 2^27`）**：对一切 `1 ≤ x`，`17 * len2 x ≤ 27 * len3 x + 16`。 -/
theorem cross_base_len2_le_len3_17_27 {x : Nat} (hx : 1 ≤ x) :
    17 * len2 x ≤ 27 * len3 x + 16 := by
  have hb2 := pow2_len2_bounds hx
  have hb3 := pow3_len3_bounds hx
  rcases Nat.lt_or_ge (27 * len3 x + 16) (17 * len2 x) with hgt | hok
  · exfalso
    have hexp : 27 * len3 x ≤ 17 * (len2 x - 1) := by omega
    have h1 : (3 ^ 17) ^ len3 x ≤ (2 ^ 27) ^ len3 x :=
      Nat.pow_le_pow_left (Nat.le_of_lt pow3_17_lt_pow2_27) (len3 x)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
    have h2 : 2 ^ (27 * len3 x) ≤ 2 ^ (17 * (len2 x - 1)) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hexp
    have h3 : 2 ^ (17 * (len2 x - 1)) ≤ x ^ 17 := by
      rw [Nat.mul_comm 17 (len2 x - 1), Nat.pow_mul]
      exact Nat.pow_le_pow_left hb2.2.1 17
    have h4 : x ^ 17 < (3 ^ len3 x) ^ 17 := by
      have hpos : 0 < x := by omega
      have hlt := hb3.2.2
      clear h1 h2 h3
      have hpow_lt : ∀ m : Nat, 1 ≤ m → x ^ m < (3 ^ len3 x) ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero => simpa using hlt
          | succ m' =>
            have hrec := ihm (by omega)
            rw [Nat.pow_succ, Nat.pow_succ]
            exact Nat.mul_lt_mul_of_lt_of_le hrec (Nat.le_of_lt hlt) (Nat.pow_pos (by decide))
      exact hpow_lt 17 (by decide)
    rw [← Nat.pow_mul, Nat.mul_comm (len3 x) 17] at h4
    omega
  · exact hok

/-- **2b. 跨进制位长精确下界（由 `2^84 < 3^53`）**：对一切 `1 ≤ x`，`84 * len3 x ≤ 53 * len2 x + 83`。 -/
theorem cross_base_len3_le_len2_84_53 {x : Nat} (hx : 1 ≤ x) :
    84 * len3 x ≤ 53 * len2 x + 83 := by
  have hb2 := pow2_len2_bounds hx
  have hb3 := pow3_len3_bounds hx
  rcases Nat.lt_or_ge (53 * len2 x + 83) (84 * len3 x) with hgt | hok
  · exfalso
    have hexp : 53 * len2 x ≤ 84 * (len3 x - 1) := by omega
    have h1 : (2 ^ 84) ^ len2 x ≤ (3 ^ 53) ^ len2 x :=
      Nat.pow_le_pow_left (Nat.le_of_lt pow2_84_lt_pow3_53) (len2 x)
    -- 改为 3^(53*(len3 x - 1)) ≤ x^53 < 2^(53*len2 x) ≤ 2^(84*(len3 x - 1)) < 3^(53*(len3 x - 1))!
    have hlow : (2 ^ 84) ^ (len3 x - 1) ≤ (3 ^ 53) ^ (len3 x - 1) :=
      Nat.pow_le_pow_left (Nat.le_of_lt pow2_84_lt_pow3_53) (len3 x - 1)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at hlow
    have h2 : 2 ^ (53 * len2 x) ≤ 2 ^ (84 * (len3 x - 1)) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hexp
    have h3 : (3 ^ (len3 x - 1)) ^ 53 ≤ x ^ 53 := Nat.pow_le_pow_left hb3.2.1 53
    rw [← Nat.pow_mul, Nat.mul_comm (len3 x - 1) 53] at h3
    have h4 : x ^ 53 < (2 ^ len2 x) ^ 53 := by
      have hlt := hb2.2.2
      clear h1 hlow h2 h3
      have hpow_lt : ∀ m : Nat, 1 ≤ m → x ^ m < (2 ^ len2 x) ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero => simpa using hlt
          | succ m' =>
            have hrec := ihm (by omega)
            rw [Nat.pow_succ, Nat.pow_succ]
            exact Nat.mul_lt_mul_of_lt_of_le hrec (Nat.le_of_lt hlt) (Nat.pow_pos (by decide))
      exact hpow_lt 53 (by decide)
    rw [← Nat.pow_mul, Nat.mul_comm (len2 x) 53] at h4
    omega
  · exact hok

private theorem iterT_pos_r26b : ∀ (k n : Nat), 1 ≤ n → 1 ≤ iterT k n := by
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

private theorem oddCount_le_k_r26b (k n : Nat) : oddCount k n ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih => simp only [oddCount, parity]; omega

/-- **2c. 旗舰定理 3（普遍轨道跨进制双溢出精确夹逼主定理，零假设！）**：
    对一切 `k, n : Nat`（`1 ≤ n`），无条件同时成立：
    1. 上夹逼：`17 * orbitOvf2Sum k n + 27 * orbitOvf3Sum k n + 17 * len2 n ≤ 17 * k + 10 * oddCount k n + 27 * len3 n + 16`；
    2. 下夹逼：`53 * k + 31 * oddCount k n + 84 * len3 n ≤ 53 * orbitOvf2Sum k n + 84 * orbitOvf3Sum k n + 53 * len2 n + 83`！ -/
theorem trajectory_dual_overflow_sandwich {k n : Nat} (hn : 1 ≤ n) :
    (17 * orbitOvf2Sum k n + 27 * orbitOvf3Sum k n + 17 * len2 n ≤
        17 * k + 10 * oddCount k n + 27 * len3 n + 16) ∧
      (53 * k + 31 * oddCount k n + 84 * len3 n ≤
        53 * orbitOvf2Sum k n + 84 * orbitOvf3Sum k n + 53 * len2 n + 83) := by
  have hpos_k := iterT_pos_r26b k n hn
  have hle_k := oddCount_le_k_r26b k n
  have h2 := trajectory_len2_overflow_conservation k hn
  have h3 := trajectory_len3_overflow_conservation k n
  have hcb1 := cross_base_len2_le_len3_17_27 hpos_k
  have hcb2 := cross_base_len3_le_len2_84_53 hpos_k
  exact ⟨by omega, by omega⟩

/-! ## 第三节：无终点位长 `(s₂, s₃)` 跨进制主守恒定律与发散尾极小值四联律 -/

/-- **3a. 旗舰定理 4（纯三进制零 `L₃` 轨道预算，两端彻底不含位长项！）**：
    对一切 `1 ≤ n`、`n % 3 ≠ 0` 且全程 `∀ j < k, 7 ≤ iterT j n` 的轨道段，无条件成立：
      `digitSum3 n + 2 * indMod3Eq1 (iterT k n) + 7 * oddCount k n + 6 * countEvenMod3Eq1 k n ≤`
      `  digitSum3 (iterT k n) + 2 * indMod3Eq1 n + k + orbitS3Sum k n + 1`！ -/
theorem orbit_all_ge7_not_dvd3_pure_s3_budget {k n : Nat} (hn : 1 ≤ n)
    (hnd3 : n % 3 ≠ 0) (hge7 : ∀ j < k, 7 ≤ iterT j n) :
    digitSum3 n + 2 * indMod3Eq1 (iterT k n) + 7 * oddCount k n + 6 * countEvenMod3Eq1 k n ≤
      digitSum3 (iterT k n) + 2 * indMod3Eq1 n + k + orbitS3Sum k n + 1 := by
  have h9S := orbit_all_ge7_not_dvd3_base3_9S_budget hnd3 hge7
  have h2L3 := trajectory_two_len3_add_k_le (k := k) hn
  omega

/-- **3b. 模 9 强化版纯三进制零 `L₃` 轨道预算**（全程 `≥ 18`）： -/
theorem orbit_all_ge18_not_dvd3_pure_s3_mod9_budget {k n : Nat} (hn : 1 ≤ n)
    (hnd3 : n % 3 ≠ 0) (hge18 : ∀ j < k, 18 ≤ iterT j n) :
    digitSum3 n + 2 * indMod3Eq1 (iterT k n) + 7 * oddCount k n +
        6 * countEvenMod3Eq1 k n + 2 * countEvenMod9Bonus k n ≤
      digitSum3 (iterT k n) + 2 * indMod3Eq1 n + k + orbitS3Sum k n + 1 := by
  have h9S := orbit_all_ge18_not_dvd3_base3_9S_mod9_budget hnd3 hge18
  have h2L3 := trajectory_two_len3_add_k_le (k := k) hn
  omega

/-- **3c. 旗舰定理 5（无终点位长 `53 : 84` 跨进制 `(s₂, s₃)` 主守恒定律！）**：
    对一切 `1 ≤ n`、`n % 3 ≠ 0` 且全程 `∀ j < k, 18 ≤ iterT j n` 的轨道段，
    将 `84 * L₃(T^k n) ≤ 53 * L₂(T^k n) + 83` 与二进制 `2*L₂` 预算、三进制模 9 `9*S` 预算精确对消，
    彻底消去终点位长 `L₂(T^k n)` 与 `L₃(T^k n)`，无条件成立：
      `53 * s₂(T^k n) + 84 * s₃(n) + 703 * S_k + 53 * C_{3 mod 4} + 504 * E_{≡1} + 168 * E_{1,7 mod 9} + 168 * I(T^k n) + 168 * L₃(n)`
      `≤ 53 * s₂(n) + 84 * s₃(T^k n) + 62 * k + 168 * I(n) + 53 * orbitS2Sum + 84 * orbitS3Sum + 106 * L₂(n) + 166`！ -/
theorem orbit_all_ge18_not_dvd3_cross_base_master {k n : Nat} (hn : 1 ≤ n)
    (hnd3 : n % 3 ≠ 0) (hge18 : ∀ j < k, 18 ≤ iterT j n) :
    53 * hammingWeight (iterT k n) + 84 * digitSum3 n + 703 * oddCount k n +
        53 * countMod4Eq3 k n + 504 * countEvenMod3Eq1 k n + 168 * countEvenMod9Bonus k n +
        168 * indMod3Eq1 (iterT k n) + 168 * len3 n ≤
      53 * hammingWeight n + 84 * digitSum3 (iterT k n) + 62 * k +
        168 * indMod3Eq1 n + 53 * orbitS2Sum k n + 84 * orbitS3Sum k n +
        106 * len2 n + 166 := by
  have hge9 : ∀ j < k, 9 ≤ iterT j n := fun j hj => by have := hge18 j hj; omega
  have hbase2 := (orbit_all_ge9_carry_and_len2_budget hn hge9).1
  have hbase3 := orbit_all_ge18_not_dvd3_base3_9S_mod9_budget hnd3 hge18
  have hpos_k := iterT_pos_r26b k n hn
  have hcross := cross_base_len3_le_len2_84_53 hpos_k
  have hle_k := oddCount_le_k_r26b k n
  omega

/-- **3d. 旗舰定理 6（零乞题半壁 I 发散尾极小值跨进制与模 9 四联主定理！）**：
    对**一切**发散尾极小值 `n₀ ≥ 2`（自动 `27 ≤ n₀` 奇，令 `n₁ := T n₀`，则 `n₁ % 3 = 2`、
    `indMod3Eq1 n₁ = 0` 且此后全程 `∀ j, 28 ≤ iterT j n₁`！）与**一切**步数 `k : Nat`，
    无条件（零 Rhin、零 `PolyMinEKGrowth`！）同时锁定四条无终点位长定律：
    1. 精确模 9 势能守恒：`phi9 (T^k n₁) + 5*k + oddMod9Slack = phi9 n₁ + 4*S + 6*orbitBonus9Sum`；
    2. 无位长正 `k`-系数模 9 预算：`3*s₃(n₁) + Φ₉(T^k n₁) + 8*k + oddMod9Slack ≤ 3*s₃(T^k n₁) + Φ₉(n₁) + S + 3*orbitS3Sum + 3`；
    3. 零偏移无位长三进制模 9 预算：`s₃(n₁) + 2*I(T^k n₁) + 7*S + 6*E_{≡1} + 2*E_{1,7 mod 9} ≤ s₃(T^k n₁) + k + orbitS3Sum + 1`；
    4. 零偏移无终点位长 `53 : 84` 跨进制 `(s₂, s₃)` 主守恒律：
       `53*s₂(T^k n₁) + 84*s₃(n₁) + 703*S + 53*C_{3 mod 4} + 504*E_{≡1} + 168*E_{1,7 mod 9} + 168*I(T^k n₁) + 168*L₃(n₁)`
       `≤ 53*s₂(n₁) + 84*s₃(T^k n₁) + 62*k + 53*orbitS2Sum + 84*orbitS3Sum + 106*L₂(n₁) + 166`！ -/
theorem tail_minimum_cross_base_and_mod9_master {n₀ : Nat} (hn2 : 2 ≤ n₀) (htm : IsTailMinimum n₀) (k : Nat) :
    let n₁ := T n₀
    (phi9 (iterT k n₁) + 5 * k + oddMod9Slack k n₁ =
        phi9 n₁ + 4 * oddCount k n₁ + 6 * orbitBonus9Sum k n₁) ∧
      (3 * digitSum3 n₁ + phi9 (iterT k n₁) + 8 * k + oddMod9Slack k n₁ ≤
        3 * digitSum3 (iterT k n₁) + phi9 n₁ + oddCount k n₁ + 3 * orbitS3Sum k n₁ + 3) ∧
      (digitSum3 n₁ + 2 * indMod3Eq1 (iterT k n₁) + 7 * oddCount k n₁ +
          6 * countEvenMod3Eq1 k n₁ + 2 * countEvenMod9Bonus k n₁ ≤
        digitSum3 (iterT k n₁) + k + orbitS3Sum k n₁ + 1) ∧
      (53 * hammingWeight (iterT k n₁) + 84 * digitSum3 n₁ + 703 * oddCount k n₁ +
          53 * countMod4Eq3 k n₁ + 504 * countEvenMod3Eq1 k n₁ + 168 * countEvenMod9Bonus k n₁ +
          168 * indMod3Eq1 (iterT k n₁) + 168 * len3 n₁ ≤
        53 * hammingWeight n₁ + 84 * digitSum3 (iterT k n₁) + 62 * k +
          53 * orbitS2Sum k n₁ + 84 * orbitS3Sum k n₁ + 106 * len2 n₁ + 166) := by
  have hmod32 := tail_minimum_ge2_mod32_and_ge27 hn2 htm
  have hge27 : 27 ≤ n₀ := hmod32.2.2.2
  have hodd : n₀ % 2 = 1 := by rcases hmod32.1 with h | h | h | h <;> omega
  have hTn3 : T n₀ % 3 = 2 := (iterT_not_dvd3_after_odd_start hodd).1
  have hnd3 : T n₀ % 3 ≠ 0 := by omega
  have hI0 : indMod3Eq1 (T n₀) = 0 := by unfold indMod3Eq1; simp [show T n₀ % 3 ≠ 1 by omega]
  have hTn1 : 1 ≤ T n₀ := by
    have hlt : n₀ < iterT 1 n₀ := htm.2 1 (by omega)
    change n₀ < T n₀ at hlt
    omega
  have hge18 : ∀ j < k, 18 ≤ iterT j (T n₀) := by
    intro j _
    have hlt : n₀ < iterT (j + 1) n₀ := htm.2 (j + 1) (by omega)
    change n₀ < iterT j (T n₀) at hlt
    omega
  have h1 := trajectory_mod9_potential_conservation hnd3 k
  have h2 := (orbit_all_ge18_not_dvd3_mod9_base3_budget hnd3 hge18).2 hTn1
  have h3 := orbit_all_ge18_not_dvd3_pure_s3_mod9_budget hTn1 hnd3 hge18
  have h4 := orbit_all_ge18_not_dvd3_cross_base_master hTn1 hnd3 hge18
  rw [hI0] at h3 h4
  refine ⟨h1, h2, by omega, by omega⟩

end CollatzResearch
