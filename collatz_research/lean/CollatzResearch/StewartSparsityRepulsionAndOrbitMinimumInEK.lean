import CollatzResearch.CausalConeCarryExcessAndIteratedEpochs
import CollatzResearch.HercherPositiveConeAndParadoxicalObstruction

/-!
# Round 30（半壁 I & 全猜想大统一）：统一轨道极小值 `IsOrbitMinimum`、`5 ≤ s₂(n₀)` 无穷举锁、
# 双向 Stewart 双进制稀疏排斥 × 迭代因果锥与显式 Rhin 多项式长 `InEK` 强迫

本模块（Module 42）在 100% 纯 Lean 4 内核（仅 `Init`，零 Mathlib、零 `sorryAx`、零穷举法证明）中
完成四组核心结构突破：

1. **全猜想统一轨道极小值 `IsOrbitMinimum` 与二进制间隙精确收缩定律（100% 无条件）**：
   - 定义 `IsOrbitMinimum n₀ := 2 ≤ n₀ ∧ ∀ k, n₀ ≤ iterT k n₀`，统一涵盖全部发散尾极小值
     （`IsTailMinimum n₀`）与全部旋转至极小值的非平凡循环（零 `hsim`！），并证出全等价定理
     `collatz_iff_no_orbit_minimum : CollatzConjecture ↔ ∀ n₀, ¬ IsOrbitMinimum n₀`；
   - 精确二进制零隙收缩律 `binary_gap_two_step_contraction`：
     `iterT (2*j) (c*2^m + 1) = 3^j * c * 2^(m - 2*j) + 1 ∧ oddCount (2*j) (c*2^m + 1) = j`；
   - `s₂(x) = 2` 因果锥指数坍缩定理 `s2_eq_two_causal_cone_collapse`：
     `x = 2^a + 2^b` 在 `a` 步内坍缩至 `3^((a-b)/2)+1` 或 `3^((a-b)/2+1)+2`（与 `3n-1` 爆发为 `3^a+1` 截然反向！）；
   - `no_pow2_on_orbit_minimum`：轨道极小值整条轨道绝不经过任何 2 的幂（`2 ≤ hammingWeight (iterT j n₀)`）；
   - **`orbit_minimum_hammingWeight_ge_five`（100% 无条件、零穷举！）**：
     由模 32 / 模 128 筛 + 3 个精确代数根（`27, 39, 71`）直接证出一切轨道极小值满足
     **`5 ≤ hammingWeight n₀ ∧ 31 ≤ n₀`**（直杀 `3n-1` 的 `s₂ = 2` 循环 `5, 17`！），
     将迭代因果锥非溢出进位缺陷全线升级至**全纪元节点（偶+奇）无损耗 `m + 3 ≤ epochS2DefectSum m n₀`**！

2. **二进制截断 `InEK` 遗传与全轨道极小值零 Rhin 千万/近十亿步 `InEK`（100% 无条件）**：
   - `inEK_iff_mod_pow2` 与 `inEK_truncation_prefix`：`InEK K n ↔ InEK K (n % 2^K)`；
   - `orbit_minimum_inEK_of_farey_milestone` & `orbit_minimum_inEK_17M_and_987M`：
     零 Rhin、零 `hsim` 同步强制发散尾极小值与非平凡循环极小值落入 `InEK 17087914`（`< 2^40`）与 `InEK 987777135`（`< 2^61`）。

3. **显式 Rhin 1987 (`Log23IrrationalityMeasure A C₁`, `A = 14, C₁ = 458`) 下的零 `PolyMinEKGrowth` 多项式长 `InEK` 强迫**：
   - `strict_growth_rhin_power_law` & `orbit_minimum_poly_inEK_of_log23`：
     **无需假定 `PolyMinEKGrowth`**，仅凭显式 Rhin 1987，任何轨道极小值 `IsOrbitMinimum n₀`
     （发散尾或非平凡循环）自动满足 **`C₁ * K^(A+1) ≤ 2 * n₀ → InEK K n₀`**；
   - `orbit_minimum_inEK_exceeds_causal_cone_of_log23`：
     超过显式阈值 `L₀` 后，`InEK` 保持长度 `K ~ n₀^(1/15)` 指数级超越自身因果锥宽度 `len2 n₀`，
     全程同时受 `2^k < 3^S` 与 `iterT k n₀ < 3^S` 双重夹逼！

4. **P3 × P1 深度耦合：双向 Stewart (1980) 双进制顶隙/顶游程不确定性原理 × 迭代因果锥纪元**：
   - 显式定义 `TwoSidedLog23IrrationalityMeasure A C₁`（Rhin 1987 *Progr. Math.* 71, p. 160
     绝对值界 `|k log 2 - S log 3| > 1/(458 k^14)` 的完整双侧形式，精确同参数 `A = 14, C₁ = 458`）；
   - 将 Round 28 的顶隙排斥推广至三进制首位数字 `1` 与 `2` 全覆盖（仅用单侧 `Log23IrrationalityMeasure`！）；
   - 证出适用于一切 `x ≥ 8` 的**双向 Stewart 双进制顶隙不确定性原理**与**顶满位游程不确定性原理**，
     并耦合至 `IsOrbitMinimum n₀` 的每一个迭代因果锥纪元节点 `epochNode m n₀`！
-/

namespace CollatzResearch

/-! ## 第一节：全猜想统一轨道极小值 `IsOrbitMinimum`、二进制零隙收缩与 `5 ≤ hammingWeight n₀` -/

/-- **1a. 统一轨道极小值定义**：`n₀ ≥ 2` 且整条正向轨道永不低于 `n₀`。
    同时涵盖全部发散尾极小值（半壁 I）与全部旋转至极小值的非平凡闭合循环（半壁 II，零 `hsim`）。 -/
def IsOrbitMinimum (n₀ : Nat) : Prop :=
  2 ≤ n₀ ∧ ∀ k : Nat, n₀ ≤ iterT k n₀

/-- 发散尾极小值自动为统一轨道极小值。 -/
theorem tail_minimum_is_orbit_minimum {n₀ : Nat} (htm : IsTailMinimum n₀) :
    IsOrbitMinimum n₀ := by
  have hne1 : n₀ ≠ 1 := by
    intro h1
    subst h1
    have h2 : iterT 2 1 = 1 := by decide
    have hlt := htm.2 2 (by decide)
    omega
  refine ⟨by have := htm.1; omega, fun k => ?_⟩
  cases k with
  | zero => simp [iterT]
  | succ k' => exact Nat.le_of_lt (htm.2 (k' + 1) (by omega))

private theorem iterT_mod_period {k n : Nat} (hcyc : iterT k n = n) :
    ∀ j : Nat, iterT j n = iterT (j % k) n := by
  have hmul : ∀ q : Nat, iterT (q * k) n = n := by
    intro q
    induction q with
    | zero => simp [iterT]
    | succ q ih =>
      have hs : (q + 1) * k = q * k + k := by rw [Nat.add_mul, Nat.one_mul]
      rw [hs, iterT_add, ih, hcyc]
  intro j
  have hdiv : j = (j / k) * k + j % k := by
    have h := Nat.div_add_mod j k
    rw [Nat.mul_comm k (j / k)] at h
    omega
  conv => lhs; rw [hdiv]
  rw [iterT_add, hmul (j / k)]

/-- 旋转至极小值的非平凡闭合循环自动为统一轨道极小值（零 `hsim`！）。 -/
theorem nontrivial_cycle_min_is_orbit_minimum {k n₀ : Nat}
    (hk : 1 ≤ k) (hcyc : iterT k n₀ = n₀)
    (hn2 : 2 ≤ n₀) (hmin : ∀ j < k, n₀ ≤ iterT j n₀) :
    IsOrbitMinimum n₀ := by
  refine ⟨hn2, fun j => ?_⟩
  rw [iterT_mod_period hcyc j]
  exact hmin (j % k) (Nat.mod_lt j (by omega))

private theorem exists_min_nat_pred (P : Nat → Prop) :
    ∀ m : Nat, P m → ∃ m₀ : Nat, P m₀ ∧ ∀ y : Nat, P y → m₀ ≤ y := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hlt : ∃ y : Nat, y < m ∧ P y
    · rcases hlt with ⟨y, hym, hy⟩
      exact ih y hym hy
    · refine ⟨m, hm, fun y hy => ?_⟩
      rcases Nat.lt_or_ge y m with hbad | hok
      · exfalso; exact hlt ⟨y, hbad, hy⟩
      · exact hok

/-- **1b. 全考拉兹猜想与无轨道极小值的精确逻辑等价**：
    `CollatzConjecture ↔ ∀ n₀, ¬ IsOrbitMinimum n₀`！ -/
theorem collatz_iff_no_orbit_minimum :
    CollatzConjecture ↔ ∀ n₀ : Nat, ¬ IsOrbitMinimum n₀ := by
  constructor
  · intro hcol n₀ horb
    rcases hcol n₀ (by have h2 := horb.1; omega) with ⟨k, hk⟩
    have hge := horb.2 k
    have h2 := horb.1
    omega
  · intro hno n hn
    apply Classical.byContradiction
    intro hne_all
    have hne : ∀ k : Nat, iterT k n ≠ 1 := by
      intro k hk
      exact hne_all ⟨k, hk⟩
    let P : Nat → Prop := fun m => ∃ k : Nat, iterT k n = m
    have hPn : P n := ⟨0, rfl⟩
    rcases exists_min_nat_pred P n hPn with ⟨n₀, ⟨k₀, hk₀⟩, hleast⟩
    have hpos : 1 ≤ n₀ := by
      rw [← hk₀]
      exact iterT_pos k₀ hn
    have hne1 : n₀ ≠ 1 := by
      rw [← hk₀]
      exact hne k₀
    have horb : IsOrbitMinimum n₀ := by
      refine ⟨by omega, fun j => ?_⟩
      apply hleast (iterT j n₀)
      refine ⟨k₀ + j, ?_⟩
      rw [iterT_add, hk₀]
    exact hno n₀ horb

/-- **1c. 精确二进制零隙两步收缩主定律（100% 无条件！）**：
    对一切 `c, m, j : Nat` 满足 `2 * j ≤ m`：
      `iterT (2 * j) (c * 2 ^ m + 1) = 3 ^ j * c * 2 ^ (m - 2 * j) + 1`
    且 `oddCount (2 * j) (c * 2 ^ m + 1) = j`！
    （在 `3n-1` 下 `2^m + 1` 按 `3^j * 2^(m-j) + 1` 指数爆炸，在 `5n+1` 下 `+1` 立即破坏为 `+3`，
      此律是 `3n+1` 独有的低位 `1 ↔ 2` 收缩通道！） -/
theorem binary_gap_two_step_contraction (c m j : Nat) (hjm : 2 * j ≤ m) :
    iterT (2 * j) (c * 2 ^ m + 1) = 3 ^ j * c * 2 ^ (m - 2 * j) + 1 ∧
    oddCount (2 * j) (c * 2 ^ m + 1) = j := by
  induction j with
  | zero =>
    simp [iterT, oddCount]
  | succ j ih =>
    have hjm' : 2 * j ≤ m := by omega
    rcases ih hjm' with ⟨hval, hodd⟩
    have hrem : 2 ≤ m - 2 * j := by omega
    let r := m - 2 * j - 2
    have hms : m - 2 * j = r + 2 := by omega
    have hms2 : m - 2 * (j + 1) = r := by omega
    let x := 3 ^ j * c * 2 ^ (m - 2 * j) + 1
    have h2pow : 2 ^ (m - 2 * j) = 4 * 2 ^ r := by
      rw [hms, Nat.pow_add 2 r 2]
      have h4 : 2 ^ 2 = 4 := rfl
      rw [h4, Nat.mul_comm (2 ^ r) 4]
    have hx_eq : x = 4 * (3 ^ j * c * 2 ^ r) + 1 := by
      dsimp only [x]
      rw [h2pow]
      have ha : 3 ^ j * c * (4 * 2 ^ r) = 4 * (3 ^ j * c * 2 ^ r) := by ac_rfl
      omega
    have hstep1_odd : x % 2 = 1 := by omega
    have hTx : T x = 2 * (3 * (3 ^ j * c * 2 ^ r) + 1) := by
      unfold T
      have hne0 : ¬ (x % 2 = 0) := by omega
      simp only [hne0, ↓reduceIte]
      omega
    have hTx_even : T x % 2 = 0 := by omega
    have hTTx : T (T x) = 3 ^ (j + 1) * c * 2 ^ r + 1 := by
      rw [hTx]
      unfold T
      have hdiv2 : (2 * (3 * (3 ^ j * c * 2 ^ r) + 1)) % 2 = 0 := by omega
      simp only [hdiv2, ↓reduceIte]
      rw [Nat.mul_div_right _ (by decide : 0 < 2), Nat.pow_succ]
      have ha : 3 * (3 ^ j * c * 2 ^ r) = 3 ^ j * 3 * c * 2 ^ r := by ac_rfl
      omega
    have h2s : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    have hval_new : iterT (2 * (j + 1)) (c * 2 ^ m + 1) =
        3 ^ (j + 1) * c * 2 ^ (m - 2 * (j + 1)) + 1 := by
      conv => lhs; rw [h2s]
      rw [iterT_succ_right, iterT_succ_right, hval]
      change T (T x) = _
      rw [hTTx, hms2]
    have hodd_new : oddCount (2 * (j + 1)) (c * 2 ^ m + 1) = j + 1 := by
      rw [h2s]
      simp only [oddCount, parity]
      rw [iterT_succ_right, hval]
      change oddCount (2 * j) (c * 2 ^ m + 1) + x % 2 + T x % 2 = j + 1
      rw [hodd, hstep1_odd, hTx_even]
    exact ⟨hval_new, hodd_new⟩

private theorem iterT_pow2_mul (b z : Nat) :
    iterT b (z * 2 ^ b) = z := by
  induction b with
  | zero => simp [iterT]
  | succ b ih =>
    have hsplit : z * 2 ^ (b + 1) = (z * 2 ^ b) * 2 := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have hev : (z * 2 ^ (b + 1)) % 2 = 0 := by omega
    have hT : T (z * 2 ^ (b + 1)) = z * 2 ^ b := by
      unfold T
      simp only [hev, ↓reduceIte]
      rw [hsplit, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [iterT, hT, ih]

/-- **1d. `s₂(x) = 2` 因果锥指数坍缩主定理（100% 无条件！）**：
    对一切二进制恰好含两位 `1` 的整数 `x = 2^a + 2^b`（`b < a`, `d = a - b`）：
    1. 沿因果锥宽度 `a = len2 x - 1` 精确坍缩至 `3^(d/2) + 1`（`d` 偶）或 `3^(d/2 + 1) + 2`（`d` 奇）；
    2. 只要 `2 ≤ d`，在 `b + 2` 步内即严格跌破自身：`iterT (b + 2) x < x`！ -/
theorem s2_eq_two_causal_cone_collapse {a b : Nat} (hba : b < a) :
    let x := 2 ^ a + 2 ^ b
    let d := a - b
    (d % 2 = 0 → iterT a x = 3 ^ (d / 2) + 1) ∧
    (d % 2 = 1 → iterT a x = 3 ^ (d / 2 + 1) + 2) ∧
    (2 ≤ d → iterT (b + 2) x < x) := by
  intro x d
  have hx_fac : x = (2 ^ d + 1) * 2 ^ b := by
    dsimp only [x, d]
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add 2 (a - b) b]
    have hs : a - b + b = a := by omega
    rw [hs]
  have hxb : iterT b x = 2 ^ d + 1 := by
    rw [hx_fac, iterT_pow2_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro hev
    have h2j : 2 * (d / 2) = d := by omega
    have hsplit : a = b + 2 * (d / 2) := by dsimp only [d]; omega
    rw [hsplit, iterT_add, hxb]
    have hbg := (binary_gap_two_step_contraction 1 d (d / 2) (by omega)).1
    simp only [Nat.one_mul, Nat.mul_one] at hbg
    have hrem : d - 2 * (d / 2) = 0 := by omega
    rw [hrem, Nat.pow_zero, Nat.mul_one] at hbg
    exact hbg
  · intro hodd
    have h2j : 2 * (d / 2) + 1 = d := by omega
    have hsplit : a = (b + 2 * (d / 2)) + 1 := by dsimp only [d]; omega
    rw [hsplit, iterT_add, iterT_add, hxb]
    have hbg := (binary_gap_two_step_contraction 1 d (d / 2) (by omega)).1
    simp only [Nat.one_mul, Nat.mul_one] at hbg
    have hrem : d - 2 * (d / 2) = 1 := by omega
    rw [hrem, Nat.pow_one] at hbg
    rw [hbg]
    have hy_odd : (3 ^ (d / 2) * 2 + 1) % 2 = 1 := by omega
    simp only [iterT, T, hy_odd]
    have hne : ¬ (1 = 0) := by decide
    simp only [hne, ↓reduceIte]
    rw [Nat.pow_succ]
    omega
  · intro hd2
    rw [iterT_add, hxb]
    have hbg := (binary_gap_two_step_contraction 1 d 1 hd2).1
    simp only [Nat.one_mul, Nat.mul_one, Nat.pow_one] at hbg
    rw [hbg]
    have hpow_d : 2 ^ d = 4 * 2 ^ (d - 2) := by
      have hs : d = (d - 2) + 2 := by omega
      conv => lhs; rw [hs, Nat.pow_add 2 (d - 2) 2]
      have h4 : 2 ^ 2 = 4 := rfl
      rw [h4, Nat.mul_comm (2 ^ (d - 2)) 4]
    have h2ge1 : 1 ≤ 2 ^ (d - 2) := Nat.pow_pos (by decide)
    have h2b_ge1 : 1 ≤ 2 ^ b := Nat.pow_pos (by decide)
    have hlt1 : 3 * 2 ^ (d - 2) + 1 < 2 ^ d + 1 := by omega
    have hle2 : 2 ^ d + 1 ≤ x := by
      have hda : 2 ^ d ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [d]; omega)
      dsimp only [x]; omega
    omega

/-- 辅助：若 `1 ≤ n` 且 `hammingWeight n = 1`，则 `∃ t, n = 2 ^ t`。 -/
private theorem exists_pow2_of_hammingWeight_eq_one :
    ∀ n : Nat, hammingWeight n = 1 → ∃ t : Nat, n = 2 ^ t := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hw
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [hammingWeight_zero] at hw; omega
    · rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · have hq_lt : n / 2 < n := Nat.div_lt_self hn_pos (by decide)
        have hsp : n = 2 * (n / 2) := by omega
        have hwq : hammingWeight (n / 2) = 1 := by
          conv at hw => lhs; rw [hsp, hammingWeight_two_mul]
          exact hw
        rcases ih (n / 2) hq_lt hwq with ⟨t, ht⟩
        refine ⟨t + 1, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, ← ht]
        exact hsp
      · have hsp : n = 2 * (n / 2) + 1 := by omega
        have hwq : hammingWeight (n / 2) = 0 := by
          conv at hw => lhs; rw [hsp, hammingWeight_two_mul_add_one]
          omega
        have hq0 : n / 2 = 0 := by
          rcases Nat.eq_zero_or_pos (n / 2) with h0 | hpos
          · exact h0
          · exfalso
            have h1 : 1 ≤ hammingWeight (n / 2) := by
              have hle : 2 ^ hammingWeight (n / 2) ≤ n / 2 + 1 := pow2_hammingWeight_le_succ (n / 2)
              rcases Nat.mod_two_eq_zero_or_one (n / 2) with _ | _
              · exact Nat.pos_of_ne_zero (by
                  intro hz
                  have : ∀ x : Nat, hammingWeight x = 0 → x = 0 := by
                    intro x
                    induction x using Nat.strongRecOn with
                    | ind x ihx =>
                      intro hx0
                      rcases Nat.eq_zero_or_pos x with rfl | hxpos
                      · rfl
                      · rcases Nat.mod_two_eq_zero_or_one x with hxev | hxodd
                        · have hsx : x = 2 * (x / 2) := by omega
                          have hxq : hammingWeight (x / 2) = 0 := by
                            conv at hx0 => lhs; rw [hsx, hammingWeight_two_mul]
                            exact hx0
                          have := ihx (x / 2) (Nat.div_lt_self hxpos (by decide)) hxq
                          omega
                        · have hsx : x = 2 * (x / 2) + 1 := by omega
                          conv at hx0 => lhs; rw [hsx, hammingWeight_two_mul_add_one]
                          omega
                  have := this (n / 2) hz
                  omega)
              · exact Nat.pos_of_ne_zero (by
                  intro hz
                  have hsx : n / 2 = 2 * ((n / 2) / 2) + 1 := by omega
                  conv at hz => lhs; rw [hsx, hammingWeight_two_mul_add_one]
                  omega)
            omega
        refine ⟨0, ?_⟩
        rw [Nat.pow_zero]; omega

private theorem hammingWeight_pos_of_pos : ∀ x : Nat, 1 ≤ x → 1 ≤ hammingWeight x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    rcases Nat.mod_two_eq_zero_or_one x with hev | hodd
    · have hq_pos : 1 ≤ x / 2 := by omega
      have hsp : x = 2 * (x / 2) := by omega
      conv => rhs; rw [hsp, hammingWeight_two_mul]
      exact ih (x / 2) (Nat.div_lt_self hx (by decide)) hq_pos
    · have hsp : x = 2 * (x / 2) + 1 := by omega
      conv => rhs; rw [hsp, hammingWeight_two_mul_add_one]
      omega

/-- **1e. 轨道极小值全轨道无 2 的幂定理（100% 无条件！）**：
    对一切 `IsOrbitMinimum n₀` 与任意步 `j : Nat`（无论奇偶！），
    必有 **`2 ≤ hammingWeight (iterT j n₀)`**！ -/
theorem no_pow2_on_orbit_minimum {n₀ : Nat} (horb : IsOrbitMinimum n₀) (j : Nat) :
    2 ≤ hammingWeight (iterT j n₀) := by
  have hx_ge2 : 2 ≤ iterT j n₀ := Nat.le_trans horb.1 (horb.2 j)
  have hhw1 : 1 ≤ hammingWeight (iterT j n₀) := hammingWeight_pos_of_pos _ (by omega)
  rcases Nat.lt_or_ge (hammingWeight (iterT j n₀)) 2 with hlt | hok
  · exfalso
    have h1 : hammingWeight (iterT j n₀) = 1 := by omega
    rcases exists_pow2_of_hammingWeight_eq_one (iterT j n₀) h1 with ⟨t, ht⟩
    have hreach1 : iterT (j + t) n₀ = 1 := by
      rw [iterT_add, ht]
      have h1t : 1 * 2 ^ t = 2 ^ t := Nat.one_mul (2 ^ t)
      rw [← h1t, iterT_pow2_mul]
    have hge := horb.2 (j + t)
    have h2 := horb.1
    omega
  · exact hok

private theorem hammingWeight_add_mul_pow2 :
    ∀ (k q r : Nat), r < 2 ^ k →
      hammingWeight (q * 2 ^ k + r) = hammingWeight q + hammingWeight r := by
  intro k
  induction k with
  | zero =>
    intro q r hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    simp [hammingWeight_zero]
  | succ k ih =>
    intro q r hr
    have hr2 : r / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at hr; omega
    rcases Nat.mod_two_eq_zero_or_one r with hev | hodd
    · have hL : q * 2 ^ (k + 1) + r = 2 * (q * 2 ^ k + r / 2) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (q * 2 ^ k) 2]; omega
      have hR : r = 2 * (r / 2) := by omega
      rw [hL, hammingWeight_two_mul, ih q (r / 2) hr2]
      conv => rhs; rw [hR, hammingWeight_two_mul]
    · have hL : q * 2 ^ (k + 1) + r = 2 * (q * 2 ^ k + r / 2) + 1 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (q * 2 ^ k) 2]; omega
      have hR : r = 2 * (r / 2) + 1 := by omega
      rw [hL, hammingWeight_two_mul_add_one, ih q (r / 2) hr2]
      conv => rhs; rw [hR, hammingWeight_two_mul_add_one]
      omega

private theorem hammingWeight_7 : hammingWeight 7 = 3 := by
  have h1 : (7 : Nat) = 2 * 3 + 1 := rfl
  have h2 : (3 : Nat) = 2 * 1 + 1 := rfl
  have h3 : (1 : Nat) = 2 * 0 + 1 := rfl
  rw [h1, hammingWeight_two_mul_add_one, h2, hammingWeight_two_mul_add_one,
      h3, hammingWeight_two_mul_add_one, hammingWeight_zero]

private theorem hammingWeight_15 : hammingWeight 15 = 4 := by
  have h1 : (15 : Nat) = 2 * 7 + 1 := rfl
  rw [h1, hammingWeight_two_mul_add_one, hammingWeight_7]

private theorem hammingWeight_27 : hammingWeight 27 = 4 := by
  have h1 : (27 : Nat) = 2 * 13 + 1 := rfl
  have h2 : (13 : Nat) = 2 * 6 + 1 := rfl
  have h3 : (6 : Nat) = 2 * 3 := rfl
  have h4 : (3 : Nat) = 2 * 1 + 1 := rfl
  have h5 : (1 : Nat) = 2 * 0 + 1 := rfl
  rw [h1, hammingWeight_two_mul_add_one, h2, hammingWeight_two_mul_add_one,
      h3, hammingWeight_two_mul, h4, hammingWeight_two_mul_add_one,
      h5, hammingWeight_two_mul_add_one, hammingWeight_zero]

private theorem hammingWeight_31 : hammingWeight 31 = 5 := by
  have h1 : (31 : Nat) = 2 * 15 + 1 := rfl
  rw [h1, hammingWeight_two_mul_add_one, hammingWeight_15]

/-- **1f. 旗舰定理：一切轨道极小值无条件满足 `5 ≤ hammingWeight n₀ ∧ 31 ≤ n₀`（零穷举、零 Rhin！）**：
    由模 32 / 模 128 代数筛（Module 29）加三个精确代数根（`27, 39, 71`）一次性排除全部 `s₂ ≤ 4` 的
    发散尾极小值与非平凡循环极小值（直接击杀 `3n-1` 的 `s₂ = 2` 循环极小值 `5, 17`！）！ -/
theorem orbit_minimum_hammingWeight_ge_five {n₀ : Nat} (horb : IsOrbitMinimum n₀) :
    5 ≤ hammingWeight n₀ ∧ 31 ≤ n₀ := by
  have hmod := orbit_min_ge_two_mod32_and_ge27 horb.1 horb.2
  have hmod32 := hmod.1
  have hne128_7 := hmod.2.1
  have hge27 := hmod.2.2.2
  have hne27 : n₀ ≠ 27 := by
    intro h27
    subst h27
    have hdrop : iterT 59 27 = 23 := by
      have h59 : (59 : Nat) = (20 + 20) + 19 := rfl
      have hs1 : iterT 20 27 = 395 := by decide
      have hs2 : iterT 20 395 = 1822 := by decide
      have hs3 : iterT 19 1822 = 23 := by decide
      rw [h59, iterT_add, iterT_add, hs1, hs2, hs3]
    have hge := horb.2 59
    omega
  have hge31 : 31 ≤ n₀ := by omega
  have hsplit : n₀ = (n₀ / 32) * 32 + n₀ % 32 := by omega
  have hhw_split : hammingWeight n₀ = hammingWeight (n₀ / 32) + hammingWeight (n₀ % 32) := by
    conv => lhs; rw [hsplit]
    exact hammingWeight_add_mul_pow2 5 (n₀ / 32) (n₀ % 32) (by omega)
  have hhw5 : 5 ≤ hammingWeight n₀ := by
    rcases hmod32 with h7 | h15 | h27 | h31
    · -- n₀ % 32 = 7, so n₀ = 32 * q + 7 with q ≥ 1 and q % 4 ≠ 0 (since n₀ % 128 ≠ 7)
      rw [h7, hammingWeight_7] at hhw_split
      have hq_pos : 1 ≤ n₀ / 32 := by omega
      have hhw_q1 : 1 ≤ hammingWeight (n₀ / 32) := hammingWeight_pos_of_pos _ hq_pos
      rcases Nat.lt_or_ge (hammingWeight (n₀ / 32)) 2 with hq_lt2 | hq_ge2
      · exfalso
        have hq_eq1 : hammingWeight (n₀ / 32) = 1 := by omega
        rcases exists_pow2_of_hammingWeight_eq_one (n₀ / 32) hq_eq1 with ⟨t, ht⟩
        cases t with
        | zero =>
          have hn39 : n₀ = 39 := by simp at ht; omega
          subst hn39
          have hdrop : iterT 8 39 = 38 := by decide
          have hge := horb.2 8
          omega
        | succ t' =>
          cases t' with
          | zero =>
            have hn71 : n₀ = 71 := by simp at ht; omega
            subst hn71
            have hdrop : iterT 51 71 = 61 := by
              have h51 : (51 : Nat) = (20 + 20) + 11 := rfl
              have hs1 : iterT 20 71 = 334 := by decide
              have hs2 : iterT 20 334 = 4616 := by decide
              have hs3 : iterT 11 4616 = 61 := by decide
              rw [h51, iterT_add, iterT_add, hs1, hs2, hs3]
            have hge := horb.2 51
            omega
          | succ t'' =>
            have h4dvd : 4 ∣ (n₀ / 32) := by
              rw [ht, Nat.pow_succ, Nat.pow_succ]
              exact ⟨2 ^ t'', by omega⟩
            rcases h4dvd with ⟨c, hc⟩
            have h128 : n₀ % 128 = 7 := by omega
            exact hne128_7 h128
      · omega
    · -- n₀ % 32 = 15, n₀ ≥ 31 ⇒ n₀ / 32 ≥ 1
      rw [h15, hammingWeight_15] at hhw_split
      have hq_pos : 1 ≤ n₀ / 32 := by omega
      have hhw_q1 : 1 ≤ hammingWeight (n₀ / 32) := hammingWeight_pos_of_pos _ hq_pos
      omega
    · -- n₀ % 32 = 27, n₀ ≥ 31 ⇒ n₀ / 32 ≥ 1
      rw [h27, hammingWeight_27] at hhw_split
      have hq_pos : 1 ≤ n₀ / 32 := by omega
      have hhw_q1 : 1 ≤ hammingWeight (n₀ / 32) := hammingWeight_pos_of_pos _ hq_pos
      omega
    · -- n₀ % 32 = 31 ⇒ hammingWeight 31 = 5
      rw [h31, hammingWeight_31] at hhw_split
      omega
  exact ⟨hhw5, hge31⟩

/-- **1g. 迭代因果锥全纪元（奇+偶）无损耗进位超额主定理（100% 无条件！）**：
    升级 Module 40（原仅奇节点贡献 `≥ 1`）：对一切 `IsOrbitMinimum n₀` 与任意纪元数 `m`：
    1. 每个纪元节点（无论奇偶！）均注入 `≥ 1` 非溢出进位缺陷，且首纪元注入 `≥ 4`：
       **`m ≤ epochS2DefectSum m n₀`** 且 **`1 ≤ m → m + 3 ≤ epochS2DefectSum m n₀`**；
    2. 全轨道非溢出三进制进位超额同步吸纳该全纪元线性下界：
       **`orbitOvf3Sum (epochTotalTime m n₀) n₀ + m ≤ orbitTau3Sum (epochTotalTime m n₀) n₀`**
       且 `1 ≤ m → orbitOvf3Sum (epochTotalTime m n₀) n₀ + (m + 3) ≤ orbitTau3Sum (epochTotalTime m n₀) n₀`！ -/
theorem orbit_minimum_iterated_epochs_all_defect_master {n₀ : Nat}
    (horb : IsOrbitMinimum n₀) (m : Nat) :
    m ≤ epochS2DefectSum m n₀ ∧
    (1 ≤ m → m + 3 ≤ epochS2DefectSum m n₀) ∧
    orbitOvf3Sum (epochTotalTime m n₀) n₀ + m ≤ orbitTau3Sum (epochTotalTime m n₀) n₀ ∧
    (1 ≤ m → orbitOvf3Sum (epochTotalTime m n₀) n₀ + (m + 3) ≤ orbitTau3Sum (epochTotalTime m n₀) n₀) := by
  have hdef : ∀ k : Nat, k ≤ epochS2DefectSum k n₀ ∧ (1 ≤ k → k + 3 ≤ epochS2DefectSum k n₀) := by
    intro k
    induction k with
    | zero => simp [epochS2DefectSum]
    | succ k ih =>
      simp only [epochS2DefectSum]
      have hnode_hw : 2 ≤ hammingWeight (epochNode k n₀) := by
        rw [epochNode_eq_iterT]
        exact no_pow2_on_orbit_minimum horb (epochTotalTime k n₀)
      cases k with
      | zero =>
        simp only [epochNode, epochS2DefectSum]
        have h5 := (orbit_minimum_hammingWeight_ge_five horb).1
        exact ⟨by omega, fun _ => by omega⟩
      | succ k' =>
        have hk' := ih.2 (by omega)
        exact ⟨by omega, fun _ => by omega⟩
  have hn1 : 1 ≤ n₀ := by have h2 := horb.1; omega
  have hmaster := iterated_causal_cone_carry_excess_master m hn1
  have hm := hdef m
  exact ⟨hm.1, hm.2, by omega, fun h1 => by have := hm.2 h1; omega⟩

/-! ## 第二节：二进制截断 `InEK` 遗传与统一轨道极小值零 Rhin 千万/近十亿步 `InEK` -/

private theorem oddCount_mod_pow2_eq {k K n : Nat} (hkK : k ≤ K) :
    oddCount k (n % 2 ^ K) = oddCount k n := by
  have hsplit : n = n % 2 ^ K + (n / 2 ^ K) * 2 ^ K := by
    have h := Nat.div_add_mod n (2 ^ K)
    rw [Nat.mul_comm (2 ^ K) (n / 2 ^ K)] at h
    omega
  have hpar := (iterT_add_mul_pow2 K (n / 2 ^ K) (n % 2 ^ K)).1
  rw [← hsplit] at hpar
  have haux : ∀ m : Nat, m ≤ K → oddCount m n = oddCount m (n % 2 ^ K) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ihm =>
      intro hmK
      simp only [oddCount]
      rw [ihm (by omega), hpar m (by omega)]
  exact (haux k hkK).symm

/-- **2a. `InEK` 2-adic 截断精确充要定理（100% 无条件！）**：
    `InEK K n ↔ InEK K (n % 2 ^ K)`！ -/
theorem inEK_iff_mod_pow2 (K n : Nat) :
    InEK K n ↔ InEK K (n % 2 ^ K) := by
  constructor
  · intro hIn k hk1 hkK
    rw [oddCount_mod_pow2_eq hkK]
    exact hIn k hk1 hkK
  · intro hIn k hk1 hkK
    have h := hIn k hk1 hkK
    rwa [oddCount_mod_pow2_eq hkK] at h

/-- **2b. `InEK` 二进制前缀截断遗传定理（100% 无条件！）**：
    若 `InEK K n` 且 `m ≤ K`，则一切低 `m` 位截断 `n % 2^m` 均必满足 `InEK m (n % 2^m)`！ -/
theorem inEK_truncation_prefix {K m n : Nat} (hmK : m ≤ K) (hIn : InEK K n) :
    InEK m (n % 2 ^ m) := by
  rw [← inEK_iff_mod_pow2 m n]
  exact inEK_mono hmK hIn

private theorem oddCount_pos_of_orbit_minimum {n₀ k : Nat}
    (horb : IsOrbitMinimum n₀) (hk : 1 ≤ k) : 1 ≤ oddCount k n₀ := by
  have hodd0 : n₀ % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one n₀ with h0 | h1
    · exfalso
      have hT : iterT 1 n₀ = n₀ / 2 := by simp [iterT, T, h0]
      have hge := horb.2 1
      have h2 := horb.1
      omega
    · exact h1
  have hmono : ∀ a b, a ≤ b → oddCount a n₀ ≤ oddCount b n₀ := by
    intro a b hab
    have hd : ∀ d, oddCount a n₀ ≤ oddCount (a + d) n₀ := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hs : a + (d + 1) = (a + d) + 1 := by omega
        rw [hs]; simp only [oddCount]; omega
    have hb : b = a + (b - a) := by omega
    rw [hb]; exact hd (b - a)
  have h1 : oddCount 1 n₀ = 1 := by simp [oddCount, parity, iterT, hodd0]
  have hle := hmono 1 k hk
  omega

private theorem pow2_ne_pow3_r30 {k S : Nat} (hS : 1 ≤ S) : 2 ^ k ≠ 3 ^ S := by
  have hodd_all : ∀ m : Nat, 3 ^ m % 2 = 1 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  intro heq
  have hodd := hodd_all S
  cases k with
  | zero =>
    simp only [Nat.pow_zero] at heq
    have h3ge : 3 ^ 1 ≤ 3 ^ S := Nat.pow_le_pow_right (by decide : 0 < 3) hS
    omega
  | succ k' =>
    have heven : (2 ^ (k' + 1)) % 2 = 0 := by rw [Nat.pow_succ, Nat.mul_mod_left]
    rw [heq] at heven
    omega

/-- **2c. 统一轨道极小值零 Rhin Farey 里程碑 `InEK` 强迫主定理（同步涵盖发散尾与非平凡循环、零 `hsim`！）**：
    对一切 `IsOrbitMinimum n₀` 与 `FareyMilestone pL qL pU qU R c`（`1 ≤ c`），
    只要 `qU * (c + 1) ≤ 3 * n₀`：
    1. 无条件强制 **`InEK (pL + pU - 1) n₀`**；
    2. 一旦在任意 `k ≥ 1` 处发生 `3 ^ oddCount k n₀ < 2 ^ k`，`(k, oddCount k n₀)` 必落入精确 Hercher 正整锥！ -/
theorem orbit_minimum_inEK_of_farey_milestone {pL qL pU qU R c n₀ : Nat}
    (hm : FareyMilestone pL qL pU qU R c) (hc1 : 1 ≤ c)
    (horb : IsOrbitMinimum n₀) (hthr : qU * (c + 1) ≤ 3 * n₀) :
    InEK (pL + pU - 1) n₀ ∧
    ∀ k : Nat, 1 ≤ k → 3 ^ oddCount k n₀ < 2 ^ k →
      (∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ k = a * pU + b * pL ∧ oddCount k n₀ = a * qU + b * qL) ∧
      R ≤ oddCount k n₀ ∧ pL + pU ≤ k := by
  have hcone_step : ∀ k : Nat, 1 ≤ k → 3 ^ oddCount k n₀ < 2 ^ k →
      (∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ k = a * pU + b * pL ∧ oddCount k n₀ = a * qU + b * qL) ∧
      R ≤ oddCount k n₀ ∧ pL + pU ≤ k := by
    intro k hk hslope
    have hS := oddCount_pos_of_orbit_minimum horb hk
    have hn1 : 1 ≤ n₀ := by have h2 := horb.1; omega
    have hstrict : 2 ^ k * n₀ ^ oddCount k n₀ < (3 * n₀ + 1) ^ oddCount k n₀ :=
      trajectory_min_growth_strict_of_paradoxical_or_nontrivial_cycle
        hn1 hn1 (fun j _ => horb.2 j) (Or.inr ⟨horb.2 k, horb.1, hS⟩)
    have hres := hercher_positive_cone_of_strict_growth hm hc1 hS hslope hstrict hthr
    exact ⟨hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩
  refine ⟨?_, hcone_step⟩
  intro k hk1 hk_le
  have hS := oddCount_pos_of_orbit_minimum horb hk1
  have hne := pow2_ne_pow3_r30 (k := k) hS
  rcases Nat.lt_or_ge (2 ^ k) (3 ^ oddCount k n₀) with hok | hge
  · exact hok
  · exfalso
    have hslope : 3 ^ oddCount k n₀ < 2 ^ k := by omega
    have hk_ge := (hcone_step k hk1 hslope).2.2
    omega

/-- **2d. 旗舰推论：一切轨道极小值（发散尾或非平凡循环）零 Rhin 强制 `InEK 17M` 与 `InEK 987M`**：
    - `984,572,891,246 ≤ n₀`（`< 2^40`）⇒ **`InEK 17087914 n₀`**；
    - `1,252,079,937,961,456,250 ≤ n₀`（`< 2^61`）⇒ **`InEK 987777135 n₀`**！ -/
theorem orbit_minimum_inEK_17M_and_987M {n₀ : Nat} (horb : IsOrbitMinimum n₀) :
    (984572891246 ≤ n₀ → InEK 17087914 n₀) ∧
    (1252079937961456250 ≤ n₀ → InEK 987777135 n₀) := by
  constructor
  · intro h
    exact (orbit_minimum_inEK_of_farey_milestone farey_milestone_10781274 (by decide) horb (by omega)).1
  · intro h
    exact (orbit_minimum_inEK_of_farey_milestone farey_milestone_623217985 (by decide) horb (by omega)).1

/-! ## 第三节：显式 Rhin 1987（零 `PolyMinEKGrowth`！）下的多项式长 `InEK` 强迫主定理 -/

/-- **3a. 严格增长核 × 逆 Bernoulli × Rhin 1987 零 `hsim` 通用幂律主引理**：
    仅需单侧 Rhin 1987 (`Log23IrrationalityMeasure A C₁`, `1 ≤ A`) 与 `2^k * xmin^S < (3*xmin + 1)^S`：
    1. `2 * xmin < C₁ * k ^ A * S ∨ 3 * xmin ≤ 2 * S`；
    2. 只要 `S ≤ k`，无分叉直接成立 **`2 * xmin < C₁ * k ^ (A + 1)`**！ -/
theorem strict_growth_rhin_power_law {A C₁ k S xmin : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (hA : 1 ≤ A)
    (hS : 1 ≤ S) (h3lt2 : 3 ^ S < 2 ^ k) (hxm : 2 ≤ xmin)
    (hpow : 2 ^ k * xmin ^ S < (3 * xmin + 1) ^ S) :
    (2 * xmin < C₁ * k ^ A * S ∨ xmin ≤ S) ∧
    (S ≤ k → 2 * xmin < C₁ * k ^ (A + 1)) := by
  have hC1 : 1 ≤ C₁ := hlog.1
  have hk2 : 2 ≤ k := by
    have h3ge : 3 ≤ 3 ^ S := by
      have : 3 ^ 1 ≤ 3 ^ S := Nat.pow_le_pow_right (by decide : 0 < 3) hS
      simpa using this
    rcases Nat.lt_or_ge k 2 with hlt | hok
    · exfalso
      have h2le : 2 ^ k ≤ 2 := by
        cases k with
        | zero => decide
        | succ k' =>
          have hk0 : k' = 0 := by omega
          subst hk0; decide
      omega
    · exact hok
  have hdisj : 2 * xmin < C₁ * k ^ A * S ∨ xmin ≤ S := by
    rcases Nat.lt_or_ge S xmin with hlt_S | hge_S
    · left
      have hrb := reverse_bernoulli_nat S (3 * xmin) 1 (by omega)
      simp only [Nat.mul_one] at hrb
      have hstep1 : 2 ^ k * xmin ^ S * (3 * xmin - S) < (3 * xmin) ^ (S + 1) :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpow (by omega : 0 < 3 * xmin - S)) hrb
      have hR : (3 * xmin) ^ (S + 1) = (3 * xmin * 3 ^ S) * xmin ^ S := by
        rw [Nat.pow_succ, Nat.mul_pow 3 xmin S]; ac_rfl
      have hL : 2 ^ k * xmin ^ S * (3 * xmin - S) = (2 ^ k * (3 * xmin - S)) * xmin ^ S := by ac_rfl
      rw [hL, hR] at hstep1
      have hlin1 : 2 ^ k * (3 * xmin - S) < 3 * xmin * 3 ^ S :=
        Nat.lt_of_mul_lt_mul_right hstep1
      have h2k_lt : 2 * 2 ^ k < 3 * 3 ^ S := by
        have h2x_le : 2 * xmin ≤ 3 * xmin - S := by omega
        have hmul := Nat.mul_le_mul_left (2 ^ k) h2x_le
        have hlt2 := Nat.lt_of_le_of_lt hmul hlin1
        have hL2 : 2 ^ k * (2 * xmin) = xmin * (2 * 2 ^ k) := by ac_rfl
        have hR2 : 3 * xmin * 3 ^ S = xmin * (3 * 3 ^ S) := by ac_rfl
        rw [hL2, hR2] at hlt2
        exact Nat.lt_of_mul_lt_mul_left hlt2
      have hdiff_lt : 3 * xmin * (2 ^ k - 3 ^ S) < 2 ^ k * S := by
        have hsub : 2 ^ k * (3 * xmin - S) + 2 ^ k * S = 2 ^ k * (3 * xmin) := by
          rw [← Nat.mul_add]; congr 1; omega
        have hsub2 : 3 * xmin * (2 ^ k - 3 ^ S) + 3 * xmin * 3 ^ S = 3 * xmin * 2 ^ k := by
          rw [← Nat.mul_add]; congr 1; omega
        have hcomm : 2 ^ k * (3 * xmin) = 3 * xmin * 2 ^ k := Nat.mul_comm _ _
        omega
      have h6lt : 6 * xmin * (2 ^ k - 3 ^ S) < 3 * 3 ^ S * S := by
        have h1 : 2 * (3 * xmin * (2 ^ k - 3 ^ S)) < 2 * (2 ^ k * S) :=
          Nat.mul_lt_mul_of_pos_left hdiff_lt (by decide)
        have h2 : 2 * (2 ^ k * S) < (3 * 3 ^ S) * S := by
          have ha : 2 * (2 ^ k * S) = (2 * 2 ^ k) * S := by ac_rfl
          rw [ha]
          exact Nat.mul_lt_mul_of_pos_right h2k_lt (by omega)
        have h3 : 2 * (3 * xmin * (2 ^ k - 3 ^ S)) = 6 * xmin * (2 ^ k - 3 ^ S) := by
          have : 6 = 2 * 3 := rfl
          rw [this]; ac_rfl
        rw [h3] at h1
        exact Nat.lt_trans h1 h2
      have h2lt : 2 * xmin * (2 ^ k - 3 ^ S) < 3 ^ S * S := by
        have hL3 : 6 * xmin * (2 ^ k - 3 ^ S) = 3 * (2 * xmin * (2 ^ k - 3 ^ S)) := by
          have : 6 = 3 * 2 := rfl
          rw [this]; ac_rfl
        have hR3 : 3 * 3 ^ S * S = 3 * (3 ^ S * S) := by ac_rfl
        rw [hL3, hR3] at h6lt
        exact Nat.lt_of_mul_lt_mul_left h6lt
      have hrhin := hlog.2 k S hk2 hS h3lt2
      have hrhin_S : 3 ^ S * S ≤ (C₁ * k ^ A * S) * (2 ^ k - 3 ^ S) := by
        have hm := Nat.mul_le_mul_right S hrhin
        have ha : C₁ * k ^ A * (2 ^ k - 3 ^ S) * S = (C₁ * k ^ A * S) * (2 ^ k - 3 ^ S) := by ac_rfl
        rwa [ha] at hm
      have hfin := Nat.lt_of_lt_of_le h2lt hrhin_S
      exact Nat.lt_of_mul_lt_mul_right hfin
    · right; exact hge_S
  refine ⟨hdisj, fun hSk => ?_⟩
  rcases hdisj with hmain | hbigS
  · have h1 : C₁ * k ^ A * S ≤ C₁ * k ^ A * k := Nat.mul_le_mul_left _ hSk
    have h2 : C₁ * k ^ A * k = C₁ * k ^ (A + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
    rw [h2] at h1
    exact Nat.lt_of_lt_of_le hmain h1
  · -- 2 ≤ xmin ≤ S ⇒ 9 ≤ 3^S < 2^k ⇒ 4 ≤ k, and 1 ≤ A ⇒ k^(A+1) ≥ k^2 ≥ 4*k ≥ 4*S ≥ 4*xmin > 2*xmin!
    have hS2 : 2 ≤ S := by omega
    have h3ge9 : 9 ≤ 3 ^ S := by
      have : 3 ^ 2 ≤ 3 ^ S := Nat.pow_le_pow_right (by decide : 0 < 3) hS2
      simpa using this
    have hk4 : 4 ≤ k := by
      rcases Nat.lt_or_ge k 4 with hlt4 | hok4
      · exfalso
        have h2le : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      · exact hok4
    have hk_pow : k * k ≤ k ^ (A + 1) := by
      have h2 : 2 ≤ A + 1 := by omega
      have hp := Nat.pow_le_pow_right (by omega : 1 ≤ k) h2
      simpa [Nat.pow_two] using hp
    have h4k_le : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk4
    have h4S_le : 4 * S ≤ 4 * k := Nat.mul_le_mul_left 4 hSk
    have hC1_le : k ^ (A + 1) ≤ C₁ * k ^ (A + 1) := Nat.le_mul_of_pos_left _ hC1
    omega

private theorem oddCount_le_steps (k n : Nat) : oddCount k n ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    simp only [oddCount, parity]
    omega

/-- **3b. 旗舰主定理：零 `PolyMinEKGrowth` 下一切轨道极小值的多项式长 `InEK` 强迫（显式 Rhin 1987）**：
    **无需假定 `PolyMinEKGrowth`**，仅在 Rhin 1987 已严谨证明的条件 `Log23IrrationalityMeasure A C₁`
    （`A = 14, C₁ = 458`）下，一切 `IsOrbitMinimum n₀`（发散尾极小值或非平凡循环极小值）
    均自动满足：对任意 `K` 只要 `C₁ * K ^ (A + 1) ≤ 2 * n₀`，必有 **`InEK K n₀`**！
    （即 **`K = ⌊(2 * n₀ / C₁) ^ (1 / 15)⌋ ⇒ InEK K n₀`**！） -/
theorem orbit_minimum_poly_inEK_of_log23 {A C₁ n₀ K : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (hA : 1 ≤ A)
    (horb : IsOrbitMinimum n₀) (hK : C₁ * K ^ (A + 1) ≤ 2 * n₀) :
    InEK K n₀ := by
  intro k hk1 hkK
  have hS := oddCount_pos_of_orbit_minimum horb hk1
  have hne := pow2_ne_pow3_r30 (k := k) hS
  rcases Nat.lt_or_ge (2 ^ k) (3 ^ oddCount k n₀) with hok | hge
  · exact hok
  · exfalso
    have hslope : 3 ^ oddCount k n₀ < 2 ^ k := by omega
    have hn1 : 1 ≤ n₀ := by have h2 := horb.1; omega
    have hstrict : 2 ^ k * n₀ ^ oddCount k n₀ < (3 * n₀ + 1) ^ oddCount k n₀ :=
      trajectory_min_growth_strict_of_paradoxical_or_nontrivial_cycle
        hn1 hn1 (fun j _ => horb.2 j) (Or.inr ⟨horb.2 k, horb.1, hS⟩)
    have hSk : oddCount k n₀ ≤ k := oddCount_le_steps k n₀
    have hlt := (strict_growth_rhin_power_law hlog hA hS hslope horb.1 hstrict).2 hSk
    have hpow_le : C₁ * k ^ (A + 1) ≤ C₁ * K ^ (A + 1) :=
      Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left hkK (A + 1))
    omega

/-- **3c. 旗舰推论：大轨道极小值的 `InEK` 保持窗口指数级超越自身因果锥宽度 `len2 n₀`（显式 Rhin 1987）**：
    显式存在阈值 `L₀`，使一切满足 `L₀ ≤ len2 n₀` 的 `IsOrbitMinimum n₀` 均同时满足：
    1. **`InEK (len2 n₀) n₀`**（整段初始因果锥内零下降选票！）；
    2. 对一切满足 `len2 n₀ ≤ k` 且 `C₁ * k ^ (A + 1) ≤ 2 * n₀` 的后因果锥步数 `k`：
       **`2 ^ k < 3 ^ oddCount k n₀ ∧ iterT k n₀ < 3 ^ oddCount k n₀ ∧ len3 (iterT k n₀) ≤ oddCount k n₀`**！ -/
theorem orbit_minimum_inEK_exceeds_causal_cone_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (hA : 1 ≤ A) :
    ∃ L₀ : Nat, ∀ n₀ : Nat, IsOrbitMinimum n₀ → L₀ ≤ len2 n₀ →
      InEK (len2 n₀) n₀ ∧
      ∀ k : Nat, len2 n₀ ≤ k → C₁ * k ^ (A + 1) ≤ 2 * n₀ →
        2 ^ k < 3 ^ oddCount k n₀ ∧
        iterT k n₀ < 3 ^ oddCount k n₀ ∧
        len3 (iterT k n₀) ≤ oddCount k n₀ := by
  rcases exists_pow2_gt_mul_pow (A + 1) C₁ with ⟨L₀, hL₀⟩
  refine ⟨L₀, fun n₀ horb hL_ge => ?_⟩
  have hn1 : 1 ≤ n₀ := by have := horb.1; omega
  have h2L := (pow2_len2_bounds hn1).2.1
  have hgt := hL₀ (len2 n₀) hL_ge
  have hC_le : C₁ * (len2 n₀) ^ (A + 1) ≤ 2 * n₀ := by omega
  have hInL : InEK (len2 n₀) n₀ := orbit_minimum_poly_inEK_of_log23 hlog hA horb hC_le
  refine ⟨hInL, fun k hk_ge hk_poly => ?_⟩
  have hInK : InEK k n₀ := orbit_minimum_poly_inEK_of_log23 hlog hA horb hk_poly
  have hL1 : 1 ≤ len2 n₀ := (pow2_len2_bounds hn1).1
  have h2lt3 : 2 ^ k < 3 ^ oddCount k n₀ := hInK k (by omega) (Nat.le_refl k)
  have hcone := trajectory_causal_cone_lt_pow3 (n := n₀) hk_ge
  exact ⟨h2lt3, hcone.1, hcone.2⟩

/-! ## 第四节：P3 × P1 深度耦合 — 双向 Stewart 双进制顶隙/顶游程排斥 × 迭代因果锥纪元 -/

/-- **4a. 显式双侧 Rhin 1987 无理数测度条件（外挂条件，未在 Lean 内核内从头证明）**：
    G. Rhin (1987, *Progr. Math.* 71, p. 160；Simons–de Weger 2005 Lemma 5) 证明的是绝对值双侧界
    `|k log 2 - S log 3| > exp(-13.3 * (0.46057 + log max(k, S)))`，故在完全相同的有效参数
    **`A = 14, C₁ = 458`** 下同时给出 `3^S < 2^k` 与 `2^k < 3^S` 双侧多项式分离！
    （注：`2^k < 3^S` 时若 `k ≤ S` 则 `3^S ≥ 3^k ≥ 2 * 2^k` 自动成立 `2^k ≤ 3^S - 2^k`；
      若 `S < k` 则 `max(k, S) = k` 直接应用 Rhin 绝对值界。） -/
def TwoSidedLog23IrrationalityMeasure (A C₁ : Nat) : Prop :=
  Log23IrrationalityMeasure A C₁ ∧
  ∀ k S : Nat, 2 ≤ k → 1 ≤ S → 2 ^ k < 3 ^ S →
    2 ^ k ≤ C₁ * k ^ A * (3 ^ S - 2 ^ k)

private theorem len2_ge_of_ge8 {x : Nat} (hx8 : 8 ≤ x) : 4 ≤ len2 x := by
  have hb2 := pow2_len2_bounds (by omega : 1 ≤ x)
  rcases Nat.lt_or_ge (len2 x) 4 with hlt | hok
  · exfalso
    have hp : 2 ^ len2 x ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have h2x := hb2.2.2
    omega
  · exact hok

private theorem len3_ge_of_ge4 {x : Nat} (hx4 : 4 ≤ x) : 2 ≤ len3 x := by
  have hb3 := pow3_len3_bounds (by omega : 1 ≤ x)
  rcases Nat.lt_or_ge (len3 x) 2 with hlt | hok
  · exfalso
    have hp : 3 ^ len3 x ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    have h3x := hb3.2.2
    omega
  · exact hok

private theorem top_digit3_eq_one_or_two {x : Nat} (hx1 : 1 ≤ x) :
    x / 3 ^ (len3 x - 1) = 1 ∨ x / 3 ^ (len3 x - 1) = 2 := by
  have hb3 := pow3_len3_bounds hx1
  have h1 := hb3.1
  have hlo := hb3.2.1
  have hhi := hb3.2.2
  have h3pow : 3 ^ len3 x = 3 * 3 ^ (len3 x - 1) := by
    have hs : len3 x = (len3 x - 1) + 1 := by omega
    conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm _ 3]
  have hpos : 0 < 3 ^ (len3 x - 1) := Nat.pow_pos (by decide)
  have hq1 : 1 ≤ x / 3 ^ (len3 x - 1) := by
    have hdiv := Nat.div_add_mod x (3 ^ (len3 x - 1))
    have hmod := Nat.mod_lt x hpos
    rcases Nat.eq_zero_or_pos (x / 3 ^ (len3 x - 1)) with hz | hp
    · rw [hz, Nat.mul_zero, Nat.zero_add] at hdiv; omega
    · exact hp
  have hq3 : x / 3 ^ (len3 x - 1) < 3 := by
    have hdiv := Nat.div_add_mod x (3 ^ (len3 x - 1))
    rcases Nat.lt_or_ge (x / 3 ^ (len3 x - 1)) 3 with hok | hge
    · exact hok
    · exfalso
      have hm := Nat.mul_le_mul_left (3 ^ (len3 x - 1)) hge
      rw [Nat.mul_comm (3 ^ (len3 x - 1)) 3] at hm
      omega
  omega

/-- **4b. 单侧 Rhin 下三进制首位数字 `1` 与 `2` 全覆盖顶隙排斥定理**：
    仅用单侧 `Log23IrrationalityMeasure A C₁`，将 Round 28 的 `stewart_top_base3_gap_repulsion_of_log23`
    无条件拓宽至三进制最高位为 `1` 与 `2` 的全部整数 `8 ≤ x`！ -/
theorem stewart_top_base3_gap_repulsion_both_digits_of_log23 {A C₁ x : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (hx8 : 8 ≤ x)
    (hlt : (x / 3 ^ (len3 x - 1)) * 3 ^ (len3 x - 1) < 2 ^ (len2 x - 1)) :
    (x / 3 ^ (len3 x - 1)) * 3 ^ (len3 x - 1) ≤
      C₁ * (len2 x - 1) ^ A * (x % 3 ^ (len3 x - 1)) := by
  have hb2 := pow2_len2_bounds (by omega : 1 ≤ x)
  have hL2 := len2_ge_of_ge8 hx8
  have hL3 := len3_ge_of_ge4 (by omega : 4 ≤ x)
  have hdiv_mod : (x / 3 ^ (len3 x - 1)) * 3 ^ (len3 x - 1) + x % 3 ^ (len3 x - 1) = x := by
    have h := Nat.div_add_mod x (3 ^ (len3 x - 1))
    rw [Nat.mul_comm (3 ^ (len3 x - 1)) (x / 3 ^ (len3 x - 1))] at h
    exact h
  have hd := top_digit3_eq_one_or_two (by omega : 1 ≤ x)
  rcases hd with hd1 | hd2
  · rw [hd1, Nat.one_mul] at hlt hdiv_mod ⊢
    have hrhin := hlog.2 (len2 x - 1) (len3 x - 1) (by omega) (by omega) hlt
    have hdiff : 2 ^ (len2 x - 1) - 3 ^ (len3 x - 1) ≤ x % 3 ^ (len3 x - 1) := by
      have h2le := hb2.2.1
      omega
    exact Nat.le_trans hrhin (Nat.mul_le_mul_left _ hdiff)
  · rw [hd2] at hlt hdiv_mod ⊢
    have h2split : 2 ^ (len2 x - 1) = 2 * 2 ^ (len2 x - 2) := by
      have hs : len2 x - 1 = (len2 x - 2) + 1 := by omega
      conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm _ 2]
    have hlt' : 3 ^ (len3 x - 1) < 2 ^ (len2 x - 2) := by omega
    have hrhin := hlog.2 (len2 x - 2) (len3 x - 1) (by omega) (by omega) hlt'
    have hpow_mono : (len2 x - 2) ^ A ≤ (len2 x - 1) ^ A :=
      Nat.pow_le_pow_left (by omega) A
    have hrhin2 : 2 * 3 ^ (len3 x - 1) ≤
        C₁ * (len2 x - 1) ^ A * (2 ^ (len2 x - 1) - 2 * 3 ^ (len3 x - 1)) := by
      have hm := Nat.mul_le_mul_left 2 hrhin
      have hsub : 2 * (2 ^ (len2 x - 2) - 3 ^ (len3 x - 1)) =
          2 ^ (len2 x - 1) - 2 * 3 ^ (len3 x - 1) := by omega
      have hR1 : 2 * (C₁ * (len2 x - 2) ^ A * (2 ^ (len2 x - 2) - 3 ^ (len3 x - 1))) =
          C₁ * (len2 x - 2) ^ A * (2 ^ (len2 x - 1) - 2 * 3 ^ (len3 x - 1)) := by
        rw [← hsub]; ac_rfl
      rw [hR1] at hm
      exact Nat.le_trans hm (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C₁ hpow_mono))
    have hdiff : 2 ^ (len2 x - 1) - 2 * 3 ^ (len3 x - 1) ≤ x % 3 ^ (len3 x - 1) := by
      have h2le := hb2.2.1
      omega
    exact Nat.le_trans hrhin2 (Nat.mul_le_mul_left _ hdiff)

/-- **4c. 旗舰定理：双向 Stewart 双进制顶隙不确定性原理（覆盖一切整数 `8 ≤ x`！）**：
    在双侧 Rhin 1987 (`TwoSidedLog23IrrationalityMeasure A C₁`, `A = 14, C₁ = 458`) 下，
    对**一切**整数 `8 ≤ x`，其二进制顶尾 `x - 2^(L₂-1)` 与三进制顶尾 `x % 3^(L₃-1)` 必至少其一巨大：
      `x < 2 * C₁ * (len2 x - 1) ^ A * (x - 2 ^ (len2 x - 1))`
      `∨ x < 3 * C₁ * (len2 x - 1) ^ A * (x % 3 ^ (len3 x - 1))`！ -/
theorem stewart_two_sided_top_gap_uncertainty {A C₁ x : Nat}
    (hlog : TwoSidedLog23IrrationalityMeasure A C₁) (hx8 : 8 ≤ x) :
    x < 2 * C₁ * (len2 x - 1) ^ A * (x - 2 ^ (len2 x - 1)) ∨
    x < 3 * C₁ * (len2 x - 1) ^ A * (x % 3 ^ (len3 x - 1)) := by
  have hb2 := pow2_len2_bounds (by omega : 1 ≤ x)
  have hb3 := pow3_len3_bounds (by omega : 1 ≤ x)
  have hL2 := len2_ge_of_ge8 hx8
  have hL3 := len3_ge_of_ge4 (by omega : 4 ≤ x)
  have h2x_lt : x < 2 * 2 ^ (len2 x - 1) := by
    have hs : len2 x = (len2 x - 1) + 1 := by omega
    have hhi := hb2.2.2
    rw [hs, Nat.pow_succ, Nat.mul_comm _ 2] at hhi
    exact hhi
  have h3x_lt : x < 3 * 3 ^ (len3 x - 1) := by
    have hs : len3 x = (len3 x - 1) + 1 := by omega
    have hhi := hb3.2.2
    rw [hs, Nat.pow_succ, Nat.mul_comm _ 3] at hhi
    exact hhi
  have hdiv_mod : (x / 3 ^ (len3 x - 1)) * 3 ^ (len3 x - 1) + x % 3 ^ (len3 x - 1) = x := by
    have h := Nat.div_add_mod x (3 ^ (len3 x - 1))
    rw [Nat.mul_comm (3 ^ (len3 x - 1)) (x / 3 ^ (len3 x - 1))] at h
    exact h
  have hd := top_digit3_eq_one_or_two (by omega : 1 ≤ x)
  let top3 := (x / 3 ^ (len3 x - 1)) * 3 ^ (len3 x - 1)
  have hne : top3 ≠ 2 ^ (len2 x - 1) := by
    dsimp only [top3]
    rcases hd with hd1 | hd2
    · rw [hd1, Nat.one_mul]
      exact fun heq => pow2_ne_pow3_r30 (by omega : 1 ≤ len3 x - 1) heq.symm
    · rw [hd2]
      have h2split : 2 ^ (len2 x - 1) = 2 * 2 ^ (len2 x - 2) := by
        have hs : len2 x - 1 = (len2 x - 2) + 1 := by omega
        conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm _ 2]
      intro heq
      rw [h2split] at heq
      have hcancel : 3 ^ (len3 x - 1) = 2 ^ (len2 x - 2) := by omega
      exact pow2_ne_pow3_r30 (by omega : 1 ≤ len3 x - 1) hcancel.symm
  rcases Nat.lt_or_ge top3 (2 ^ (len2 x - 1)) with hlt | hge
  · right
    have hrep := stewart_top_base3_gap_repulsion_both_digits_of_log23 hlog.1 hx8 hlt
    have h3top : 3 ^ (len3 x - 1) ≤ top3 := by
      dsimp only [top3]
      rcases hd with hd1 | hd2
      · rw [hd1, Nat.one_mul]; exact Nat.le_refl _
      · rw [hd2]; omega
    have hmul := Nat.mul_le_mul_left 3 (Nat.le_trans h3top hrep)
    have ha : 3 * (C₁ * (len2 x - 1) ^ A * (x % 3 ^ (len3 x - 1))) =
        3 * C₁ * (len2 x - 1) ^ A * (x % 3 ^ (len3 x - 1)) := by ac_rfl
    rw [ha] at hmul
    exact Nat.lt_of_lt_of_le h3x_lt hmul
  · left
    have h2lt : 2 ^ (len2 x - 1) < top3 := by omega
    have h2le_rhin : 2 ^ (len2 x - 1) ≤ C₁ * (len2 x - 1) ^ A * (top3 - 2 ^ (len2 x - 1)) := by
      dsimp only [top3] at h2lt ⊢
      rcases hd with hd1 | hd2
      · rw [hd1, Nat.one_mul] at h2lt ⊢
        exact hlog.2 (len2 x - 1) (len3 x - 1) (by omega) (by omega) h2lt
      · rw [hd2] at h2lt ⊢
        have h2split : 2 ^ (len2 x - 1) = 2 * 2 ^ (len2 x - 2) := by
          have hs : len2 x - 1 = (len2 x - 2) + 1 := by omega
          conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm _ 2]
        have hlt' : 2 ^ (len2 x - 2) < 3 ^ (len3 x - 1) := by omega
        have hrhin := hlog.2 (len2 x - 2) (len3 x - 1) (by omega) (by omega) hlt'
        have hpow_mono : (len2 x - 2) ^ A ≤ (len2 x - 1) ^ A :=
          Nat.pow_le_pow_left (by omega) A
        have hm := Nat.mul_le_mul_left 2 hrhin
        have hsub : 2 * (3 ^ (len3 x - 1) - 2 ^ (len2 x - 2)) =
            2 * 3 ^ (len3 x - 1) - 2 ^ (len2 x - 1) := by omega
        have hR1 : 2 * (C₁ * (len2 x - 2) ^ A * (3 ^ (len3 x - 1) - 2 ^ (len2 x - 2))) =
            C₁ * (len2 x - 2) ^ A * (2 * 3 ^ (len3 x - 1) - 2 ^ (len2 x - 1)) := by
          rw [← hsub]; ac_rfl
        rw [← h2split, hR1] at hm
        exact Nat.le_trans hm (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C₁ hpow_mono))
    have hdiff : top3 - 2 ^ (len2 x - 1) ≤ x - 2 ^ (len2 x - 1) := by
      dsimp only [top3]; omega
    have hcomb := Nat.mul_le_mul_left 2 (Nat.le_trans h2le_rhin (Nat.mul_le_mul_left _ hdiff))
    have ha : 2 * (C₁ * (len2 x - 1) ^ A * (x - 2 ^ (len2 x - 1))) =
        2 * C₁ * (len2 x - 1) ^ A * (x - 2 ^ (len2 x - 1)) := by ac_rfl
    rw [ha] at hcomb
    exact Nat.lt_of_lt_of_le h2x_lt hcomb

/-- **4d. 旗舰定理：双向 Stewart 顶部满位游程（`1`-游程 vs `2`-游程）不确定性原理（一切 `4 ≤ x`！）**：
    在双侧 Rhin 1987 下，任何整数 `4 ≤ x` 均绝不可能同时贴近 `2^(L₂)`（超长二进制顶部 `1`-游程）
    与贴近 `3^(L₃)`（超长三进制顶部 `2`-游程）：
      `x < C₁ * (len2 x) ^ A * (2 ^ len2 x - x) ∨ x < C₁ * (len2 x) ^ A * (3 ^ len3 x - x)`！ -/
theorem stewart_two_sided_top_run_uncertainty {A C₁ x : Nat}
    (hlog : TwoSidedLog23IrrationalityMeasure A C₁) (hx4 : 4 ≤ x) :
    x < C₁ * (len2 x) ^ A * (2 ^ len2 x - x) ∨
    x < C₁ * (len2 x) ^ A * (3 ^ len3 x - x) := by
  have hb2 := pow2_len2_bounds (by omega : 1 ≤ x)
  have hb3 := pow3_len3_bounds (by omega : 1 ≤ x)
  have hL2 : 3 ≤ len2 x := by
    rcases Nat.lt_or_ge (len2 x) 3 with hlt | hok
    · exfalso
      have hp : 2 ^ len2 x ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h2x := hb2.2.2
      omega
    · exact hok
  have hL3 := len3_ge_of_ge4 hx4
  have hne := pow2_ne_pow3_r30 (k := len2 x) (S := len3 x) (by omega)
  rcases Nat.lt_or_ge (3 ^ len3 x) (2 ^ len2 x) with h3lt2 | h2le3
  · left
    have hrhin := hlog.1.2 (len2 x) (len3 x) (by omega) (by omega) h3lt2
    have hdiff : 2 ^ len2 x - 3 ^ len3 x ≤ 2 ^ len2 x - x := by
      have h3x := hb3.2.2; omega
    have hle := Nat.le_trans hrhin (Nat.mul_le_mul_left _ hdiff)
    exact Nat.lt_of_lt_of_le hb3.2.2 hle
  · right
    have h2lt3 : 2 ^ len2 x < 3 ^ len3 x := by omega
    have hrhin := hlog.2 (len2 x) (len3 x) (by omega) (by omega) h2lt3
    have hdiff : 3 ^ len3 x - 2 ^ len2 x ≤ 3 ^ len3 x - x := by
      have h2x := hb2.2.2; omega
    have hle := Nat.le_trans hrhin (Nat.mul_le_mul_left _ hdiff)
    exact Nat.lt_of_lt_of_le hb2.2.2 hle

/-- **4e. P1 × P3 终极耦合定理：迭代因果锥全纪元节点的非溢出进位缺陷与双向 Stewart 双重排斥**：
    对一切 `IsOrbitMinimum n₀`（发散尾极小值或非平凡循环极小值）及任意纪元 `m : Nat`，
    纪元节点 `x = epochNode m n₀` 同时满足：
    1. `31 ≤ x` 且严格注入正非溢出进位缺陷 `1 ≤ hammingWeight x - 1`；
    2. 双向 Stewart 双进制顶隙不确定性原理（绝不可同时具有超长二/三进制顶零隙）；
    3. 双向 Stewart 顶部满位游程不确定性原理（绝不可同时贴近 `2^(L₂)` 与 `3^(L₃)`）！ -/
theorem orbit_minimum_epoch_stewart_and_carry_coupling {A C₁ n₀ : Nat}
    (hlog : TwoSidedLog23IrrationalityMeasure A C₁)
    (horb : IsOrbitMinimum n₀) (m : Nat) :
    let x := epochNode m n₀
    31 ≤ x ∧
    1 ≤ hammingWeight x - 1 ∧
    (x < 2 * C₁ * (len2 x - 1) ^ A * (x - 2 ^ (len2 x - 1)) ∨
     x < 3 * C₁ * (len2 x - 1) ^ A * (x % 3 ^ (len3 x - 1))) ∧
    (x < C₁ * (len2 x) ^ A * (2 ^ len2 x - x) ∨
     x < C₁ * (len2 x) ^ A * (3 ^ len3 x - x)) := by
  intro x
  have h31_n0 := (orbit_minimum_hammingWeight_ge_five horb).2
  have hge_n0 : n₀ ≤ x := by
    dsimp only [x]
    rw [epochNode_eq_iterT]
    exact horb.2 (epochTotalTime m n₀)
  have hx31 : 31 ≤ x := Nat.le_trans h31_n0 hge_n0
  have hhw2 : 2 ≤ hammingWeight x := by
    dsimp only [x]
    rw [epochNode_eq_iterT]
    exact no_pow2_on_orbit_minimum horb (epochTotalTime m n₀)
  exact ⟨hx31, by omega,
    stewart_two_sided_top_gap_uncertainty hlog (by omega),
    stewart_two_sided_top_run_uncertainty hlog (by omega)⟩

end CollatzResearch
