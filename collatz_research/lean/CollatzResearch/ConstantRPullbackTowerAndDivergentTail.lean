import CollatzResearch.GeneralHotBlockFiniteness

/-!
# Round 22–23：通用 `$d$-步` 等 `r` 2-adic 回拉塔、`27 ≤ x_min` 无穷举抬升与零乞题半壁 I 尾极小值定律

本模块完全在纯 Lean 4 内核（仅依赖 `Init`，零 Mathlib、零 `sorry`、零穷举）中完成三大推进：

1. **半壁 II（队列 A2）：通用 `$d$-步` 等 `r` 2-adic 回拉塔与零心跳三步分支强抬升 (`r = 2, 5, 6, 7`)**：
   - `constant_r_d_step_identity` & `constant_r_d_step_pullback`：对**一切**步数 `d = es.length`、一切 `r ≥ 1` 与
     一切尾步下界 `k_tail ≤ e_next`，精确建立：
       `2^((d + 1) * r + sumNatList es + k_tail) ∣ (3^((d + 1) * r) * v₀ + (3^r * constRWave r es + 2^(d * r + sumNatList es)))`；
   - `constant_r_unreduced_d_step_identity` & `constant_r_unreduced_d_step_pullback`：无 `gcd = 1` 假设的通用原变量版本；
   - 基于 `e₁ = 1` vs `2 ≤ e₁` 结构的**三步分支零心跳强抬升**：
     - `constant_r2_coprime_three_step_v_ge_191`：`191 ≤ v₀` 与 **`955 ≤ 5 * v₀`**（较二步 127 再涨 1.5 倍）；
     - `constant_r5_coprime_three_step_v_ge_389`：`389 ≤ v₀` 与 **`82,079 ≤ 211 * v₀`**；
     - `constant_r6_coprime_three_step_v_ge_6679`：`6,679 ≤ v₀` 与 **`4,441,535 ≤ 665 * v₀`**；
     - `constant_r7_coprime_three_step_v_ge_20189`：`20,189 ≤ v₀` 与 **`41,569,151 ≤ 2,059 * v₀`**！
2. **统一轨道极小值代数模 32 / 模 128 筛、`27 ≤ x_min` 无穷举抬升与 `c ≤ 26` 终极推广**：
   - `orbit_min_ge_two_mod32_and_ge27`：仅凭 `iterT_add_mul_pow2`（零 `PolyMinEKGrowth`、零 Rhin、零穷举！），
     对**一切**满足 `2 ≤ n₀ ∧ ∀ k, n₀ ≤ iterT k n₀` 的轨道极小值（同时涵盖全部发散尾极小值与全部非平凡循环极小值！）证出：
     `n₀ % 32 ∈ {7, 15, 27, 31}`、`n₀ % 128 ≠ 7`、`n₀ % 128 ≠ 15` 且 **`27 ≤ n₀`**！
   - `cycle_blockX_min_all_iterT` & `nontrivial_cycle_min_ge_27`：任意旋转至极小块的非平凡 Collatz 循环满足
     `∀ k, blockX b0 ≤ iterT k (blockX b0)`，从而 **`27 ≤ blockX b0`**（较 Round 20 的 `11` 抬升 2.45 倍！）；
   - `no_nontrivial_cycle_all_c26_cold`：排除一切任意 `m` 的全 `26`-冷块混编循环；
   - `single_c_hot_block_cycles_finite_of_log23_le26`：在 Rhin 1987 (`Log23IrrationalityMeasure A C₁`) 下，
     将无尾块 `b.r` 限制的单 `c`-热块循环完全有限性直接扩展至 **`1 ≤ c ≤ 26`**！
   - `cycle_hot26_sumR_super_logarithmic`：在 Rhin 1987 下，任意非平凡循环必满足 **`S_hot(26) / log₂(x_min) → ∞`**！
3. **半壁 I（队列 B1，零乞题：绝不使用 `PolyMinEKGrowth`、绝不依赖 Rhin！）**：
   - `orbit_all_ge9_carry_and_len2_budget` & `tail_minimum_carry_and_len2_budget`：对一切发散尾极小值 `n₀ ≥ 2`
     及**一切**步数 `k : Nat`，无条件成立精确与线性化 `2 * L₂` + 进位预算：
       `s₂(T^k n₀) + 2 * L₂(T^k n₀) + (2 * k - S_k) + C_{3 mod 4} ≤ s₂(n₀) + 2 * L₂(n₀) + ∑_{odd} s₂(T^j n₀)`
       与 `s₂(T^k n₀) + 2 * L₂(T^k n₀) + k + S_k ≤ s₂(n₀) + 2 * L₂(n₀) + ∑_{odd} s₂(T^j n₀) + 1`；
   - `divergent_orbit_dual_overflow_unbounded`：任何发散轨道（`1 ≤ n ∧ ¬ EventuallyPeriodicOrbit n`）同时满足
     二进制溢出净超额 `∑ ovf₂ - E_k → +∞` 与三进制非溢出净超额 `S_k - ∑ ovf₃ → +∞`！
-/

namespace CollatzResearch

/-! ## 第一节：通用 `$d$-步` 等 `r` 2-adic 回拉塔与零心跳三步分支强抬升 -/

/-- 自然数列表求和（用于记录 `$d$-步` 等 `r` 链上的偶游程总和 `∑ e_i`）。 -/
def sumNatList : List Nat → Nat
  | [] => 0
  | e :: es => e + sumNatList es

/-- 等 `r` 约简链的通用 `$d$-步` 波浪和 `W_r(e₀, ..., e_{d-1})`。 -/
def constRWave (r : Nat) : List Nat → Nat
  | [] => 0
  | e :: es => 3 ^ (es.length * r) + 2 ^ (r + e) * constRWave r es

/-- 约简等 `r` 块链谓词：沿 `es` 逐步满足 `2^(r + e_i) * v_{i+1} = 3^r * v_i + 1`。 -/
def ConstRChain (r : Nat) : List Nat → Nat → Nat → Prop
  | [], v₀, v_end => v₀ = v_end
  | e :: es, v₀, v_end =>
      1 ≤ e ∧ ∃ v₁ : Nat, 2 ^ (r + e) * v₁ = 3 ^ r * v₀ + 1 ∧ ConstRChain r es v₁ v_end

/-- 无 `gcd` 假设的原变量等 `r` 块链谓词：逐步满足 `2^(r + e_i) * x_{i+1} = 3^r * x_i + (3^r - 2^r)`。 -/
def ConstRUnreducedChain (r : Nat) : List Nat → Nat → Nat → Prop
  | [], x₀, x_end => x₀ = x_end
  | e :: es, x₀, x_end =>
      1 ≤ e ∧ ∃ x₁ : Nat,
        2 ^ (r + e) * x₁ = 3 ^ r * x₀ + (3 ^ r - 2 ^ r) ∧ ConstRUnreducedChain r es x₁ x_end

/-- **1a. 通用 `$d$-步` 约简等 `r` 线性波浪恒等式**：
    对任意 `r` 与任意步序列 `es`，若 `ConstRChain r es v₀ v_end`，则精确成立：
      `2^(es.length * r + sumNatList es) * v_end = 3^(es.length * r) * v₀ + constRWave r es`！ -/
theorem constant_r_d_step_identity (r : Nat) :
    ∀ (es : List Nat) (v₀ v_end : Nat),
      ConstRChain r es v₀ v_end →
      2 ^ (es.length * r + sumNatList es) * v_end =
        3 ^ (es.length * r) * v₀ + constRWave r es := by
  intro es
  induction es with
  | nil =>
    intro v₀ v_end h
    simp only [ConstRChain] at h
    subst h
    simp [sumNatList, constRWave]
  | cons e es ih =>
    intro v₀ v_end h
    rcases h with ⟨_, v₁, htr, hrest⟩
    have hrec := ih v₁ v_end hrest
    simp only [List.length_cons, sumNatList, constRWave]
    have hexp2 : (es.length + 1) * r + (e + sumNatList es) =
        (r + e) + (es.length * r + sumNatList es) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hexp3 : (es.length + 1) * r = es.length * r + r := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hexp2, Nat.pow_add, Nat.mul_assoc, hrec, Nat.mul_add]
    have hcomm : 2 ^ (r + e) * (3 ^ (es.length * r) * v₁) =
        3 ^ (es.length * r) * (2 ^ (r + e) * v₁) := by ac_rfl
    rw [hcomm, htr, Nat.mul_add, Nat.mul_one, hexp3, Nat.pow_add 3 (es.length * r) r]
    have hmul3 : 3 ^ (es.length * r) * (3 ^ r * v₀) =
        3 ^ (es.length * r) * 3 ^ r * v₀ := by ac_rfl
    rw [hmul3, Nat.add_assoc]

/-- **1b. 通用 `$d$-步` 约简等 `r` 2-adic 回拉主定理（统一覆盖任意 `d` 与任意尾步下界 `k_tail ≤ e_next`！）**：
    若 `ConstRChain r es v₀ v_d` 且后继步满足 `2^(r + e_next) * v_next = 3^r * v_d + 1`（`k_tail ≤ e_next`），则：
      `2^((es.length + 1) * r + sumNatList es + k_tail) ∣
        (3^((es.length + 1) * r) * v₀ + (3^r * constRWave r es + 2^(es.length * r + sumNatList es)))`！ -/
theorem constant_r_d_step_pullback {r k_tail e_next v₀ v_d v_next : Nat} {es : List Nat}
    (hchain : ConstRChain r es v₀ v_d)
    (hk : k_tail ≤ e_next)
    (hnext : 2 ^ (r + e_next) * v_next = 3 ^ r * v_d + 1) :
    2 ^ ((es.length + 1) * r + sumNatList es + k_tail) ∣
      (3 ^ ((es.length + 1) * r) * v₀ +
        (3 ^ r * constRWave r es + 2 ^ (es.length * r + sumNatList es))) := by
  have hid := constant_r_d_step_identity r es v₀ v_d hchain
  have hdvd_next : 2 ^ (r + k_tail) ∣ (3 ^ r * v_d + 1) := by
    refine ⟨2 ^ (e_next - k_tail) * v_next, ?_⟩
    have hexp : r + e_next = (r + k_tail) + (e_next - k_tail) := by omega
    rw [← hnext, hexp, Nat.pow_add]; ac_rfl
  rcases hdvd_next with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hpow2 : 2 ^ ((es.length + 1) * r + sumNatList es + k_tail) =
      2 ^ (es.length * r + sumNatList es) * 2 ^ (r + k_tail) := by
    have hexp : (es.length + 1) * r + sumNatList es + k_tail =
        (es.length * r + sumNatList es) + (r + k_tail) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hexp, Nat.pow_add]
  have hpow3 : 3 ^ ((es.length + 1) * r) = 3 ^ r * 3 ^ (es.length * r) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
  have hmul : 2 ^ (es.length * r + sumNatList es) * (3 ^ r * v_d + 1) =
      3 ^ ((es.length + 1) * r) * v₀ +
        (3 ^ r * constRWave r es + 2 ^ (es.length * r + sumNatList es)) := by
    rw [Nat.mul_add, Nat.mul_one]
    have h1 : 2 ^ (es.length * r + sumNatList es) * (3 ^ r * v_d) =
        3 ^ r * (2 ^ (es.length * r + sumNatList es) * v_d) := by ac_rfl
    rw [h1, hid, Nat.mul_add, hpow3]
    have h2 : 3 ^ r * (3 ^ (es.length * r) * v₀) = 3 ^ r * 3 ^ (es.length * r) * v₀ := by ac_rfl
    rw [h2, Nat.add_assoc]
  rw [← hmul, hq, hpow2]; ac_rfl

/-- **1c. 通用 `$d$-步` 无 `gcd` 假设原变量等 `r` 线性波浪恒等式**：
    `2^(es.length * r + sumNatList es) * x_end = 3^(es.length * r) * x₀ + (3^r - 2^r) * constRWave r es`。 -/
theorem constant_r_unreduced_d_step_identity (r : Nat) :
    ∀ (es : List Nat) (x₀ x_end : Nat),
      ConstRUnreducedChain r es x₀ x_end →
      2 ^ (es.length * r + sumNatList es) * x_end =
        3 ^ (es.length * r) * x₀ + (3 ^ r - 2 ^ r) * constRWave r es := by
  intro es
  induction es with
  | nil =>
    intro x₀ x_end h
    simp only [ConstRUnreducedChain] at h
    subst h
    simp [sumNatList, constRWave]
  | cons e es ih =>
    intro x₀ x_end h
    rcases h with ⟨_, x₁, htr, hrest⟩
    have hrec := ih x₁ x_end hrest
    simp only [List.length_cons, sumNatList, constRWave]
    have hexp2 : (es.length + 1) * r + (e + sumNatList es) =
        (r + e) + (es.length * r + sumNatList es) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hexp3 : (es.length + 1) * r = es.length * r + r := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hexp2, Nat.pow_add, Nat.mul_assoc, hrec, Nat.mul_add]
    have hcomm : 2 ^ (r + e) * (3 ^ (es.length * r) * x₁) =
        3 ^ (es.length * r) * (2 ^ (r + e) * x₁) := by ac_rfl
    rw [hcomm, htr, Nat.mul_add, hexp3, Nat.pow_add 3 (es.length * r) r, Nat.mul_add]
    have h1 : 3 ^ (es.length * r) * (3 ^ r * x₀) = 3 ^ (es.length * r) * 3 ^ r * x₀ := by ac_rfl
    have h2 : 3 ^ (es.length * r) * (3 ^ r - 2 ^ r) = (3 ^ r - 2 ^ r) * 3 ^ (es.length * r) :=
      Nat.mul_comm _ _
    have h3 : 2 ^ (r + e) * ((3 ^ r - 2 ^ r) * constRWave r es) =
        (3 ^ r - 2 ^ r) * (2 ^ (r + e) * constRWave r es) := by ac_rfl
    rw [h1, h2, h3, Nat.add_assoc]

/-- **1d. 通用 `$d$-步` 无 `gcd` 假设原变量等 `r` 2-adic 回拉主定理**。 -/
theorem constant_r_unreduced_d_step_pullback {r k_tail e_next x₀ x_d x_next : Nat} {es : List Nat}
    (hchain : ConstRUnreducedChain r es x₀ x_d)
    (hk : k_tail ≤ e_next)
    (hnext : 2 ^ (r + e_next) * x_next = 3 ^ r * x_d + (3 ^ r - 2 ^ r)) :
    2 ^ ((es.length + 1) * r + sumNatList es + k_tail) ∣
      (3 ^ ((es.length + 1) * r) * x₀ +
        (3 ^ r - 2 ^ r) * (3 ^ r * constRWave r es + 2 ^ (es.length * r + sumNatList es))) := by
  have hid := constant_r_unreduced_d_step_identity r es x₀ x_d hchain
  have hdvd_next : 2 ^ (r + k_tail) ∣ (3 ^ r * x_d + (3 ^ r - 2 ^ r)) := by
    refine ⟨2 ^ (e_next - k_tail) * x_next, ?_⟩
    have hexp : r + e_next = (r + k_tail) + (e_next - k_tail) := by omega
    rw [← hnext, hexp, Nat.pow_add]; ac_rfl
  rcases hdvd_next with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hpow2 : 2 ^ ((es.length + 1) * r + sumNatList es + k_tail) =
      2 ^ (es.length * r + sumNatList es) * 2 ^ (r + k_tail) := by
    have hexp : (es.length + 1) * r + sumNatList es + k_tail =
        (es.length * r + sumNatList es) + (r + k_tail) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hexp, Nat.pow_add]
  have hpow3 : 3 ^ ((es.length + 1) * r) = 3 ^ r * 3 ^ (es.length * r) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
  have hmul : 2 ^ (es.length * r + sumNatList es) * (3 ^ r * x_d + (3 ^ r - 2 ^ r)) =
      3 ^ ((es.length + 1) * r) * x₀ +
        (3 ^ r - 2 ^ r) * (3 ^ r * constRWave r es + 2 ^ (es.length * r + sumNatList es)) := by
    rw [Nat.mul_add]
    have h1 : 2 ^ (es.length * r + sumNatList es) * (3 ^ r * x_d) =
        3 ^ r * (2 ^ (es.length * r + sumNatList es) * x_d) := by ac_rfl
    rw [h1, hid, Nat.mul_add, hpow3, Nat.mul_add]
    have ha0 : 3 ^ r * (3 ^ (es.length * r) * x₀) = 3 ^ r * 3 ^ (es.length * r) * x₀ := by ac_rfl
    have ha1 : 3 ^ r * ((3 ^ r - 2 ^ r) * constRWave r es) =
        (3 ^ r - 2 ^ r) * (3 ^ r * constRWave r es) := by ac_rfl
    have ha2 : 2 ^ (es.length * r + sumNatList es) * (3 ^ r - 2 ^ r) =
        (3 ^ r - 2 ^ r) * 2 ^ (es.length * r + sumNatList es) := Nat.mul_comm _ _
    rw [ha0, ha1, ha2, Nat.add_assoc]
  rw [← hmul, hq, hpow2]; ac_rfl

/-- 零心跳大模数同余求逆引理（独立复用于本模块的三步回拉强抬升）。 -/
private theorem mod_eq_of_linear_congr_r22 {M a b inv ka kb r x : Nat}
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

/-- 辅助：三步分支回拉通用封装（`e₁ = 1` 给模 `2^(3r + e₀ + 2)`，`2 ≤ e₁` 给模 `2^(2r + e₀ + 2)`）。 -/
private theorem constant_r_three_step_branch {r e₀ e₁ e₂ v₀ v₁ v₂ v₃ : Nat}
    (he₀ : 1 ≤ e₀) (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂)
    (htr0 : 2 ^ (r + e₀) * v₁ = 3 ^ r * v₀ + 1)
    (htr1 : 2 ^ (r + e₁) * v₂ = 3 ^ r * v₁ + 1)
    (htr2 : 2 ^ (r + e₂) * v₃ = 3 ^ r * v₂ + 1) :
    (e₁ = 1 ∧ 2 ^ (3 * r + e₀ + 2) ∣
        (3 ^ (3 * r) * v₀ + (3 ^ (2 * r) + 3 ^ r * 2 ^ (r + e₀) + 2 ^ (2 * r + e₀ + 1)))) ∨
    (2 ≤ e₁ ∧ 2 ^ (2 * r + e₀ + 2) ∣
        (3 ^ (2 * r) * v₀ + (3 ^ r + 2 ^ (r + e₀)))) := by
  rcases Nat.lt_or_ge e₁ 2 with h1 | hge2
  · have he1 : e₁ = 1 := by omega
    subst he1
    left
    refine ⟨rfl, ?_⟩
    have hch : ConstRChain r [e₀, 1] v₀ v₂ :=
      ⟨he₀, v₁, htr0, by decide, v₂, htr1, rfl⟩
    have hpb := constant_r_d_step_pullback hch he₂ htr2
    simp only [List.length_cons, List.length_nil, sumNatList, constRWave, Nat.add_zero,
      Nat.zero_mul, Nat.pow_zero, Nat.mul_zero, Nat.one_mul, Nat.mul_one] at hpb
    have hE2 : (0 + 1 + 1 + 1) * r + (e₀ + 1) + 1 = 3 * r + e₀ + 2 := by omega
    have hE3 : (0 + 1 + 1 + 1) * r = 3 * r := by omega
    have hE2m : (0 + 1 + 1) * r + (e₀ + 1) = 2 * r + e₀ + 1 := by omega
    have hW : 3 ^ r * (3 ^ ((0 + 1) * r) + 2 ^ (r + e₀)) = 3 ^ (2 * r) + 3 ^ r * 2 ^ (r + e₀) := by
      have h1r : (0 + 1) * r = r := by omega
      have h2r : 2 * r = r + r := by omega
      rw [h1r, h2r, Nat.pow_add 3 r r, Nat.mul_add]
    rw [hE2, hE3, hE2m, hW] at hpb
    exact hpb
  · right
    refine ⟨hge2, ?_⟩
    have hch : ConstRChain r [e₀] v₀ v₁ := ⟨he₀, v₁, htr0, rfl⟩
    have hpb := constant_r_d_step_pullback hch hge2 htr1
    simp only [List.length_cons, List.length_nil, sumNatList, constRWave, Nat.add_zero,
      Nat.zero_mul, Nat.pow_zero, Nat.mul_zero, Nat.one_mul, Nat.mul_one] at hpb
    have hE2 : (0 + 1 + 1) * r + e₀ + 2 = 2 * r + e₀ + 2 := by omega
    have hE3 : (0 + 1 + 1) * r = 2 * r := by omega
    have hE2m : (0 + 1) * r + e₀ = r + e₀ := by omega
    rw [hE2, hE3, hE2m] at hpb
    exact hpb

/-- **1e. 互素等 `r = 2` 循环三步分支抬升主定理：`191 ≤ v₀` 与 `955 ≤ 5 * v₀`（较二步 127 再抬 1.5 倍！）** -/
theorem constant_r2_coprime_three_step_v_ge_191 {e₀ e₁ e₂ v₀ v₁ v₂ v₃ : Nat}
    (he₀ : 1 ≤ e₀) (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂)
    (hv₀ : 2 ≤ v₀) (hmin : v₀ ≤ v₁) (hnd3 : ¬ (3 ∣ v₀))
    (htr0 : 2 ^ (2 + e₀) * v₁ = 3 ^ 2 * v₀ + 1)
    (htr1 : 2 ^ (2 + e₁) * v₂ = 3 ^ 2 * v₁ + 1)
    (htr2 : 2 ^ (2 + e₂) * v₃ = 3 ^ 2 * v₂ + 1) :
    e₀ = 1 ∧ 191 ≤ v₀ ∧ 955 ≤ (3 ^ 2 - 2 ^ 2) * v₀ := by
  have hlt := constant_r_reduced_min_e0_bound (by omega) hv₀ hmin htr0
  have he0_eq : e₀ = 1 := by
    rcases Nat.lt_or_ge e₀ 2 with h | hge
    · omega
    · have h16 : 16 ≤ 2 ^ (2 + e₀) := by
        have : 2 ^ 4 ≤ 2 ^ (2 + e₀) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        simpa using this
      have h9 : 3 ^ 2 = 9 := rfl
      omega
  subst he0_eq
  have h5 : 3 ^ 2 - 2 ^ 2 = 5 := rfl
  rw [h5]
  rcases constant_r_three_step_branch he₀ he₁ he₂ htr0 htr1 htr2 with ⟨_, hA⟩ | ⟨_, hB⟩
  · have hdvd : 512 ∣ (729 * v₀ + 217) := by
      have h1 : 2 ^ (3 * 2 + 1 + 2) = 512 := rfl
      have h2 : 3 ^ (3 * 2) = 729 := rfl
      have h3 : 3 ^ (2 * 2) + 3 ^ 2 * 2 ^ (2 + 1) + 2 ^ (2 * 2 + 1 + 1) = 217 := rfl
      rw [h1, h2, h3] at hA; exact hA
    have hres := mod_eq_of_linear_congr_r22 (M := 512) (a := 729) (b := 217)
      (inv := 361) (ka := 514) (kb := 153) (r := 511) (by decide) hdvd rfl rfl
    have hv : 191 ≤ v₀ := Nat.le_trans (by decide : 191 ≤ 511) hres.2
    exact ⟨rfl, hv, Nat.mul_le_mul_left 5 hv⟩
  · have hdvd : 128 ∣ (81 * v₀ + 17) := by
      have h1 : 2 ^ (2 * 2 + 1 + 2) = 128 := rfl
      have h2 : 3 ^ (2 * 2) = 81 := rfl
      have h3 : 3 ^ 2 + 2 ^ (2 + 1) = 17 := rfl
      rw [h1, h2, h3] at hB; exact hB
    have hres := mod_eq_of_linear_congr_r22 (M := 128) (a := 81) (b := 17)
      (inv := 49) (ka := 31) (kb := 6) (r := 63) (by decide) hdvd rfl rfl
    have hne63 : v₀ ≠ 63 := by
      intro h63; apply hnd3; rw [h63]; exact ⟨21, rfl⟩
    have hv : 191 ≤ v₀ := by
      have hdm := Nat.div_add_mod v₀ 128
      rw [hres.1] at hdm
      have hq1 : 1 ≤ v₀ / 128 := by
        rcases Nat.eq_zero_or_pos (v₀ / 128) with hz | hp
        · rw [hz] at hdm; omega
        · exact hp
      have hmul : 128 ≤ 128 * (v₀ / 128) := Nat.le_mul_of_pos_right 128 hq1
      omega
    exact ⟨rfl, hv, Nat.mul_le_mul_left 5 hv⟩

/-- **1f. 互素等 `r = 5` 循环三步分支抬升主定理：`389 ≤ v₀` 与 `82,079 ≤ 211 * v₀`**！ -/
theorem constant_r5_coprime_three_step_v_ge_389 {e₀ e₁ e₂ v₀ v₁ v₂ v₃ : Nat}
    (he₀ : 1 ≤ e₀) (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂)
    (hv₀ : 2 ≤ v₀) (hmin : v₀ ≤ v₁)
    (htr0 : 2 ^ (5 + e₀) * v₁ = 3 ^ 5 * v₀ + 1)
    (htr1 : 2 ^ (5 + e₁) * v₂ = 3 ^ 5 * v₁ + 1)
    (htr2 : 2 ^ (5 + e₂) * v₃ = 3 ^ 5 * v₂ + 1) :
    (e₀ = 1 ∨ e₀ = 2) ∧ 389 ≤ v₀ ∧ 82079 ≤ (3 ^ 5 - 2 ^ 5) * v₀ := by
  have hlt := constant_r_reduced_min_e0_bound (by omega) hv₀ hmin htr0
  have he0_cases : e₀ = 1 ∨ e₀ = 2 := by
    rcases Nat.lt_or_ge e₀ 3 with h | hge
    · omega
    · have h256 : 256 ≤ 2 ^ (5 + e₀) := by
        have : 2 ^ 8 ≤ 2 ^ (5 + e₀) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        simpa using this
      have h243 : 3 ^ 5 = 243 := rfl
      omega
  have h211 : 3 ^ 5 - 2 ^ 5 = 211 := rfl
  rw [h211]
  rcases he0_cases with rfl | rfl
  · rcases constant_r_three_step_branch he₀ he₁ he₂ htr0 htr1 htr2 with ⟨_, hA⟩ | ⟨_, hB⟩
    · have hdvd : 262144 ∣ (14348907 * v₀ + 78697) := by
        have h1 : 2 ^ (3 * 5 + 1 + 2) = 262144 := rfl
        have h2 : 3 ^ (3 * 5) = 14348907 := rfl
        have h3 : 3 ^ (2 * 5) + 3 ^ 5 * 2 ^ (5 + 1) + 2 ^ (2 * 5 + 1 + 1) = 78697 := rfl
        rw [h1, h2, h3] at hA; exact hA
      have hres := mod_eq_of_linear_congr_r22 (M := 262144) (a := 14348907) (b := 78697)
        (inv := 207427) (ka := 11353877) (kb := 62270) (r := 86405) (by decide) hdvd rfl rfl
      have hv : 389 ≤ v₀ := Nat.le_trans (by decide : 389 ≤ 86405) hres.2
      exact ⟨Or.inl rfl, hv, Nat.mul_le_mul_left 211 hv⟩
    · have hdvd : 8192 ∣ (59049 * v₀ + 307) := by
        have h1 : 2 ^ (2 * 5 + 1 + 2) = 8192 := rfl
        have h2 : 3 ^ (2 * 5) = 59049 := rfl
        have h3 : 3 ^ 5 + 2 ^ (5 + 1) = 307 := rfl
        rw [h1, h2, h3] at hB; exact hB
      have hres := mod_eq_of_linear_congr_r22 (M := 8192) (a := 59049) (b := 307)
        (inv := 7577) (ka := 54616) (kb := 283) (r := 389) (by decide) hdvd rfl rfl
      exact ⟨Or.inl rfl, hres.2, Nat.mul_le_mul_left 211 hres.2⟩
  · rcases constant_r_three_step_branch he₀ he₁ he₂ htr0 htr1 htr2 with ⟨_, hA⟩ | ⟨_, hB⟩
    · have hdvd : 524288 ∣ (14348907 * v₀ + 98345) := by
        have h1 : 2 ^ (3 * 5 + 2 + 2) = 524288 := rfl
        have h2 : 3 ^ (3 * 5) = 14348907 := rfl
        have h3 : 3 ^ (2 * 5) + 3 ^ 5 * 2 ^ (5 + 2) + 2 ^ (2 * 5 + 2 + 1) = 98345 := rfl
        rw [h1, h2, h3] at hA; exact hA
      have hres := mod_eq_of_linear_congr_r22 (M := 524288) (a := 14348907) (b := 98345)
        (inv := 469571) (ka := 12851392) (kb := 88081) (r := 375621) (by decide) hdvd rfl rfl
      have hv : 389 ≤ v₀ := Nat.le_trans (by decide : 389 ≤ 375621) hres.2
      exact ⟨Or.inr rfl, hv, Nat.mul_le_mul_left 211 hv⟩
    · have hdvd : 16384 ∣ (59049 * v₀ + 371) := by
        have h1 : 2 ^ (2 * 5 + 2 + 2) = 16384 := rfl
        have h2 : 3 ^ (2 * 5) = 59049 := rfl
        have h3 : 3 ^ 5 + 2 ^ (5 + 2) = 371 := rfl
        rw [h1, h2, h3] at hB; exact hB
      have hres := mod_eq_of_linear_congr_r22 (M := 16384) (a := 59049) (b := 371)
        (inv := 7577) (ka := 27308) (kb := 171) (r := 6981) (by decide) hdvd rfl rfl
      have hv : 389 ≤ v₀ := Nat.le_trans (by decide : 389 ≤ 6981) hres.2
      exact ⟨Or.inr rfl, hv, Nat.mul_le_mul_left 211 hv⟩

/-- **1g. 互素等 `r = 6` 循环三步分支强抬升主定理：`6,679 ≤ v₀` 与 `4,441,535 ≤ 665 * v₀`**！ -/
theorem constant_r6_coprime_three_step_v_ge_6679 {e₀ e₁ e₂ v₀ v₁ v₂ v₃ : Nat}
    (he₀ : 1 ≤ e₀) (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂)
    (hv₀ : 2 ≤ v₀) (hmin : v₀ ≤ v₁)
    (htr0 : 2 ^ (6 + e₀) * v₁ = 3 ^ 6 * v₀ + 1)
    (htr1 : 2 ^ (6 + e₁) * v₂ = 3 ^ 6 * v₁ + 1)
    (htr2 : 2 ^ (6 + e₂) * v₃ = 3 ^ 6 * v₂ + 1) :
    (e₀ = 1 ∨ e₀ = 2 ∨ e₀ = 3) ∧ 6679 ≤ v₀ ∧ 4441535 ≤ (3 ^ 6 - 2 ^ 6) * v₀ := by
  have hlt := constant_r_reduced_min_e0_bound (by omega) hv₀ hmin htr0
  have he0_cases : e₀ = 1 ∨ e₀ = 2 ∨ e₀ = 3 := by
    rcases Nat.lt_or_ge e₀ 4 with h | hge
    · omega
    · have h1024 : 1024 ≤ 2 ^ (6 + e₀) := by
        have : 2 ^ 10 ≤ 2 ^ (6 + e₀) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        simpa using this
      have h729 : 3 ^ 6 = 729 := rfl
      omega
  have h665 : 3 ^ 6 - 2 ^ 6 = 665 := rfl
  rw [h665]
  rcases he0_cases with rfl | rfl | rfl
  · rcases constant_r_three_step_branch he₀ he₁ he₂ htr0 htr1 htr2 with ⟨_, hA⟩ | ⟨_, hB⟩
    · have hdvd : 2097152 ∣ (387420489 * v₀ + 641137) := by
        have h1 : 2 ^ (3 * 6 + 1 + 2) = 2097152 := rfl
        have h2 : 3 ^ (3 * 6) = 387420489 := rfl
        have h3 : 3 ^ (2 * 6) + 3 ^ 6 * 2 ^ (6 + 1) + 2 ^ (2 * 6 + 1 + 1) = 641137 := rfl
        rw [h1, h2, h3] at hA; exact hA
      have hres := mod_eq_of_linear_congr_r22 (M := 2097152) (a := 387420489) (b := 641137)
        (inv := 405753) (ka := 74957383) (kb := 124045) (r := 55831) (by decide) hdvd rfl rfl
      have hv : 6679 ≤ v₀ := Nat.le_trans (by decide : 6679 ≤ 55831) hres.2
      exact ⟨Or.inl rfl, hv, Nat.mul_le_mul_left 665 hv⟩
    · have hdvd : 32768 ∣ (531441 * v₀ + 857) := by
        have h1 : 2 ^ (2 * 6 + 1 + 2) = 32768 := rfl
        have h2 : 3 ^ (2 * 6) = 531441 := rfl
        have h3 : 3 ^ 6 + 2 ^ (6 + 1) = 857 := rfl
        rw [h1, h2, h3] at hB; exact hB
      have hres := mod_eq_of_linear_congr_r22 (M := 32768) (a := 531441) (b := 857)
        (inv := 29969) (ka := 486046) (kb := 783) (r := 6679) (by decide) hdvd rfl rfl
      exact ⟨Or.inl rfl, hres.2, Nat.mul_le_mul_left 665 hres.2⟩
  · rcases constant_r_three_step_branch he₀ he₁ he₂ htr0 htr1 htr2 with ⟨_, hA⟩ | ⟨_, hB⟩
    · have hdvd : 4194304 ∣ (387420489 * v₀ + 750833) := by
        have h1 : 2 ^ (3 * 6 + 2 + 2) = 4194304 := rfl
        have h2 : 3 ^ (3 * 6) = 387420489 := rfl
        have h3 : 3 ^ (2 * 6) + 3 ^ 6 * 2 ^ (6 + 2) + 2 ^ (2 * 6 + 2 + 1) = 750833 := rfl
        rw [h1, h2, h3] at hA; exact hA
      have hres := mod_eq_of_linear_congr_r22 (M := 4194304) (a := 387420489) (b := 750833)
        (inv := 2502905) (ka := 231188936) (kb := 448051) (r := 2625943) (by decide) hdvd rfl rfl
      have hv : 6679 ≤ v₀ := Nat.le_trans (by decide : 6679 ≤ 2625943) hres.2
      exact ⟨Or.inr (Or.inl rfl), hv, Nat.mul_le_mul_left 665 hv⟩
    · have hdvd : 65536 ∣ (531441 * v₀ + 985) := by
        have h1 : 2 ^ (2 * 6 + 2 + 2) = 65536 := rfl
        have h2 : 3 ^ (2 * 6) = 531441 := rfl
        have h3 : 3 ^ 6 + 2 ^ (6 + 2) = 985 := rfl
        rw [h1, h2, h3] at hB; exact hB
      have hres := mod_eq_of_linear_congr_r22 (M := 65536) (a := 531441) (b := 985)
        (inv := 29969) (ka := 243023) (kb := 450) (r := 37271) (by decide) hdvd rfl rfl
      have hv : 6679 ≤ v₀ := Nat.le_trans (by decide : 6679 ≤ 37271) hres.2
      exact ⟨Or.inr (Or.inl rfl), hv, Nat.mul_le_mul_left 665 hv⟩
  · rcases constant_r_three_step_branch he₀ he₁ he₂ htr0 htr1 htr2 with ⟨_, hA⟩ | ⟨_, hB⟩
    · have hdvd : 8388608 ∣ (387420489 * v₀ + 970225) := by
        have h1 : 2 ^ (3 * 6 + 3 + 2) = 8388608 := rfl
        have h2 : 3 ^ (3 * 6) = 387420489 := rfl
        have h3 : 3 ^ (2 * 6) + 3 ^ 6 * 2 ^ (6 + 3) + 2 ^ (2 * 6 + 3 + 1) = 970225 := rfl
        rw [h1, h2, h3] at hA; exact hA
      have hres := mod_eq_of_linear_congr_r22 (M := 8388608) (a := 387420489) (b := 970225)
        (inv := 2502905) (ka := 115594468) (kb := 289485) (r := 3571863) (by decide) hdvd rfl rfl
      have hv : 6679 ≤ v₀ := Nat.le_trans (by decide : 6679 ≤ 3571863) hres.2
      exact ⟨Or.inr (Or.inr rfl), hv, Nat.mul_le_mul_left 665 hv⟩
    · have hdvd : 131072 ∣ (531441 * v₀ + 1241) := by
        have h1 : 2 ^ (2 * 6 + 3 + 2) = 131072 := rfl
        have h2 : 3 ^ (2 * 6) = 531441 := rfl
        have h3 : 3 ^ 6 + 2 ^ (6 + 3) = 1241 := rfl
        rw [h1, h2, h3] at hB; exact hB
      have hres := mod_eq_of_linear_congr_r22 (M := 131072) (a := 531441) (b := 1241)
        (inv := 95505) (ka := 387232) (kb := 904) (r := 98455) (by decide) hdvd rfl rfl
      have hv : 6679 ≤ v₀ := Nat.le_trans (by decide : 6679 ≤ 98455) hres.2
      exact ⟨Or.inr (Or.inr rfl), hv, Nat.mul_le_mul_left 665 hv⟩

/-- **1h. 互素等 `r = 7` 循环三步分支强抬升主定理：`20,189 ≤ v₀` 与 `41,569,151 ≤ 2,059 * v₀`**！ -/
theorem constant_r7_coprime_three_step_v_ge_20189 {e₀ e₁ e₂ v₀ v₁ v₂ v₃ : Nat}
    (he₀ : 1 ≤ e₀) (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂)
    (hv₀ : 2 ≤ v₀) (hmin : v₀ ≤ v₁)
    (htr0 : 2 ^ (7 + e₀) * v₁ = 3 ^ 7 * v₀ + 1)
    (htr1 : 2 ^ (7 + e₁) * v₂ = 3 ^ 7 * v₁ + 1)
    (htr2 : 2 ^ (7 + e₂) * v₃ = 3 ^ 7 * v₂ + 1) :
    (e₀ = 1 ∨ e₀ = 2 ∨ e₀ = 3 ∨ e₀ = 4) ∧ 20189 ≤ v₀ ∧ 41569151 ≤ (3 ^ 7 - 2 ^ 7) * v₀ := by
  have hlt := constant_r_reduced_min_e0_bound (by omega) hv₀ hmin htr0
  have he0_cases : e₀ = 1 ∨ e₀ = 2 ∨ e₀ = 3 ∨ e₀ = 4 := by
    rcases Nat.lt_or_ge e₀ 5 with h | hge
    · omega
    · have h4096 : 4096 ≤ 2 ^ (7 + e₀) := by
        have : 2 ^ 12 ≤ 2 ^ (7 + e₀) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        simpa using this
      have h2187 : 3 ^ 7 = 2187 := rfl
      omega
  have h2059 : 3 ^ 7 - 2 ^ 7 = 2059 := rfl
  rw [h2059]
  rcases he0_cases with rfl | rfl | rfl | rfl
  · rcases constant_r_three_step_branch he₀ he₁ he₂ htr0 htr1 htr2 with ⟨_, hA⟩ | ⟨_, hB⟩
    · have hdvd : 16777216 ∣ (10460353203 * v₀ + 5408377) := by
        have h1 : 2 ^ (3 * 7 + 1 + 2) = 16777216 := rfl
        have h2 : 3 ^ (3 * 7) = 10460353203 := rfl
        have h3 : 3 ^ (2 * 7) + 3 ^ 7 * 2 ^ (7 + 1) + 2 ^ (2 * 7 + 1 + 1) = 5408377 := rfl
        rw [h1, h2, h3] at hA; exact hA
      have hres := mod_eq_of_linear_congr_r22 (M := 16777216) (a := 10460353203) (b := 5408377)
        (inv := 8170619) (ka := 5094263591) (kb := 2633916) (r := 6559709) (by decide) hdvd rfl rfl
      have hv : 20189 ≤ v₀ := Nat.le_trans (by decide : 20189 ≤ 6559709) hres.2
      exact ⟨Or.inl rfl, hv, Nat.mul_le_mul_left 2059 hv⟩
    · have hdvd : 131072 ∣ (4782969 * v₀ + 2443) := by
        have h1 : 2 ^ (2 * 7 + 1 + 2) = 131072 := rfl
        have h2 : 3 ^ (2 * 7) = 4782969 := rfl
        have h3 : 3 ^ 7 + 2 ^ (7 + 1) = 2443 := rfl
        rw [h1, h2, h3] at hB; exact hB
      have hres := mod_eq_of_linear_congr_r22 (M := 131072) (a := 4782969) (b := 2443)
        (inv := 97993) (ka := 3575878) (kb := 1826) (r := 71645) (by decide) hdvd rfl rfl
      have hv : 20189 ≤ v₀ := Nat.le_trans (by decide : 20189 ≤ 71645) hres.2
      exact ⟨Or.inl rfl, hv, Nat.mul_le_mul_left 2059 hv⟩
  · rcases constant_r_three_step_branch he₀ he₁ he₂ htr0 htr1 htr2 with ⟨_, hA⟩ | ⟨_, hB⟩
    · have hdvd : 33554432 ∣ (10460353203 * v₀ + 6033785) := by
        have h1 : 2 ^ (3 * 7 + 2 + 2) = 33554432 := rfl
        have h2 : 3 ^ (3 * 7) = 10460353203 := rfl
        have h3 : 3 ^ (2 * 7) + 3 ^ 7 * 2 ^ (7 + 2) + 2 ^ (2 * 7 + 2 + 1) = 6033785 := rfl
        rw [h1, h2, h3] at hA; exact hA
      have hres := mod_eq_of_linear_congr_r22 (M := 33554432) (a := 10460353203) (b := 6033785)
        (inv := 24947835) (ka := 7777308397) (kb := 4486139) (r := 6967005) (by decide) hdvd rfl rfl
      have hv : 20189 ≤ v₀ := Nat.le_trans (by decide : 20189 ≤ 6967005) hres.2
      exact ⟨Or.inr (Or.inl rfl), hv, Nat.mul_le_mul_left 2059 hv⟩
    · have hdvd : 262144 ∣ (4782969 * v₀ + 2699) := by
        have h1 : 2 ^ (2 * 7 + 2 + 2) = 262144 := rfl
        have h2 : 3 ^ (2 * 7) = 4782969 := rfl
        have h3 : 3 ^ 7 + 2 ^ (7 + 2) = 2699 := rfl
        rw [h1, h2, h3] at hB; exact hB
      have hres := mod_eq_of_linear_congr_r22 (M := 262144) (a := 4782969) (b := 2699)
        (inv := 97993) (ka := 1787939) (kb := 1008) (r := 20189) (by decide) hdvd rfl rfl
      exact ⟨Or.inr (Or.inl rfl), hres.2, Nat.mul_le_mul_left 2059 hres.2⟩
  · rcases constant_r_three_step_branch he₀ he₁ he₂ htr0 htr1 htr2 with ⟨_, hA⟩ | ⟨_, hB⟩
    · have hdvd : 67108864 ∣ (10460353203 * v₀ + 7284601) := by
        have h1 : 2 ^ (3 * 7 + 3 + 2) = 67108864 := rfl
        have h2 : 3 ^ (3 * 7) = 10460353203 := rfl
        have h3 : 3 ^ (2 * 7) + 3 ^ 7 * 2 ^ (7 + 3) + 2 ^ (2 * 7 + 3 + 1) = 7284601 := rfl
        rw [h1, h2, h3] at hA; exact hA
      have hres := mod_eq_of_linear_congr_r22 (M := 67108864) (a := 10460353203) (b := 7284601)
        (inv := 58502267) (ka := 9118830800) (kb := 6350363) (r := 41336029) (by decide) hdvd rfl rfl
      have hv : 20189 ≤ v₀ := Nat.le_trans (by decide : 20189 ≤ 41336029) hres.2
      exact ⟨Or.inr (Or.inr (Or.inl rfl)), hv, Nat.mul_le_mul_left 2059 hv⟩
    · have hdvd : 524288 ∣ (4782969 * v₀ + 3211) := by
        have h1 : 2 ^ (2 * 7 + 3 + 2) = 524288 := rfl
        have h2 : 3 ^ (2 * 7) = 4782969 := rfl
        have h3 : 3 ^ 7 + 2 ^ (7 + 3) = 3211 := rfl
        rw [h1, h2, h3] at hB; exact hB
      have hres := mod_eq_of_linear_congr_r22 (M := 524288) (a := 4782969) (b := 3211)
        (inv := 360137) (ka := 3285454) (kb := 2205) (r := 179421) (by decide) hdvd rfl rfl
      have hv : 20189 ≤ v₀ := Nat.le_trans (by decide : 20189 ≤ 179421) hres.2
      exact ⟨Or.inr (Or.inr (Or.inl rfl)), hv, Nat.mul_le_mul_left 2059 hv⟩
  · rcases constant_r_three_step_branch he₀ he₁ he₂ htr0 htr1 htr2 with ⟨_, hA⟩ | ⟨_, hB⟩
    · have hdvd : 134217728 ∣ (10460353203 * v₀ + 9786233) := by
        have h1 : 2 ^ (3 * 7 + 4 + 2) = 134217728 := rfl
        have h2 : 3 ^ (3 * 7) = 10460353203 := rfl
        have h3 : 3 ^ (2 * 7) + 3 ^ 7 * 2 ^ (7 + 4) + 2 ^ (2 * 7 + 4 + 1) = 9786233 := rfl
        rw [h1, h2, h3] at hA; exact hA
      have hres := mod_eq_of_linear_congr_r22 (M := 134217728) (a := 10460353203) (b := 9786233)
        (inv := 58502267) (ka := 4559415400) (kb := 4265582) (r := 42965213) (by decide) hdvd rfl rfl
      have hv : 20189 ≤ v₀ := Nat.le_trans (by decide : 20189 ≤ 42965213) hres.2
      exact ⟨Or.inr (Or.inr (Or.inr rfl)), hv, Nat.mul_le_mul_left 2059 hv⟩
    · have hdvd : 1048576 ∣ (4782969 * v₀ + 4235) := by
        have h1 : 2 ^ (2 * 7 + 4 + 2) = 1048576 := rfl
        have h2 : 3 ^ (2 * 7) = 4782969 := rfl
        have h3 : 3 ^ 7 + 2 ^ (7 + 4) = 4235 := rfl
        rw [h1, h2, h3] at hB; exact hB
      have hres := mod_eq_of_linear_congr_r22 (M := 1048576) (a := 4782969) (b := 4235)
        (inv := 360137) (ka := 1642727) (kb := 1454) (r := 497885) (by decide) hdvd rfl rfl
      have hv : 20189 ≤ v₀ := Nat.le_trans (by decide : 20189 ≤ 497885) hres.2
      exact ⟨Or.inr (Or.inr (Or.inr rfl)), hv, Nat.mul_le_mul_left 2059 hv⟩

/-! ## 第二节：统一轨道极小值模 32 / 模 128 代数筛、`27 ≤ x_min` 与 `c ≤ 26` 推广 -/

/-- 严格尾极小值谓词（发散轨道的必然子结构，完全不涉及 `PolyMinEKGrowth` 或 Rhin）。 -/
def IsTailMinimum (n₀ : Nat) : Prop :=
  1 ≤ n₀ ∧ ∀ k : Nat, 1 ≤ k → n₀ < iterT k n₀

/-- 辅助：若剩余 `r < 2^d` 满足 `iterT d r < r` 且 `3^(oddCount d r) ≤ 2^d`，则整条剩余类 `n % 2^d = r` 必在 `d` 步内严格下降！ -/
private theorem orbit_min_ne_mod_pow2 {n₀ d r : Nat}
    (hmin : ∀ k : Nat, n₀ ≤ iterT k n₀)
    (hlt_r : iterT d r < r)
    (hslope : 3 ^ oddCount d r ≤ 2 ^ d) :
    n₀ % 2 ^ d ≠ r := by
  intro hmod
  have hdiv : n₀ = r + (n₀ / 2 ^ d) * 2 ^ d := by
    have h := Nat.div_add_mod n₀ (2 ^ d)
    rw [hmod, Nat.mul_comm] at h; omega
  have hstep := (iterT_add_mul_pow2 d (n₀ / 2 ^ d) r).2
  rw [← hdiv] at hstep
  have hmul : (n₀ / 2 ^ d) * 3 ^ oddCount d r ≤ (n₀ / 2 ^ d) * 2 ^ d :=
    Nat.mul_le_mul_left _ hslope
  have hle := hmin d
  omega

/-- **2a. 统一轨道极小值代数模 32 / 模 128 筛与 `27 ≤ n₀` 主定理（零穷举、零 `PolyMinEKGrowth`、零 Rhin！）**：
    对**一切**满足 `2 ≤ n₀ ∧ ∀ k, n₀ ≤ iterT k n₀` 的正整数（同时覆盖一切发散尾极小值与一切非平凡 Collatz 循环极小值！）：
    1. `n₀ % 32 ∈ {7, 15, 27, 31}`；
    2. `n₀ % 128 ≠ 7` 且 `n₀ % 128 ≠ 15`；
    3. **`27 ≤ n₀`**！ -/
theorem orbit_min_ge_two_mod32_and_ge27 {n₀ : Nat} (hn2 : 2 ≤ n₀)
    (hmin : ∀ k : Nat, n₀ ≤ iterT k n₀) :
    (n₀ % 32 = 7 ∨ n₀ % 32 = 15 ∨ n₀ % 32 = 27 ∨ n₀ % 32 = 31) ∧
      n₀ % 128 ≠ 7 ∧ n₀ % 128 ≠ 15 ∧ 27 ≤ n₀ := by
  -- 1) 必奇：n₀ % 2 = 1
  have hodd : n₀ % 2 = 1 := by
    rcases Nat.eq_zero_or_pos (n₀ % 2) with h0 | h1
    · exfalso
      have hstep : iterT 1 n₀ = n₀ / 2 := by simp [iterT, T, h0]
      have hle := hmin 1
      omega
    · omega
  -- 2) 必 ≡ 3 (mod 4)：因 1 + 4q (q ≥ 1) 两步后为 1 + 3q < 1 + 4q
  have hmod4 : n₀ % 4 = 3 := by
    by_cases h1 : n₀ % 4 = 1
    · exfalso
      have hq : 1 ≤ n₀ / 4 := by omega
      have hdiv : n₀ = 1 + (n₀ / 4) * 2 ^ 2 := by
        have h := Nat.div_add_mod n₀ 4
        have h4 : 2 ^ 2 = 4 := rfl
        rw [h1] at h
        rw [h4]; omega
      have hstep := (iterT_add_mul_pow2 2 (n₀ / 4) 1).2
      rw [← hdiv] at hstep
      have hval1 : iterT 2 1 = 1 := by decide
      have hval2 : oddCount 2 1 = 1 := by decide
      rw [hval1, hval2] at hstep
      have hle := hmin 2
      omega
    · omega
  -- 3) 排除 3 mod 16（4 步：3 → 2, 3^2 = 9 ≤ 16）
  have hne3 : n₀ % 16 ≠ 3 := by
    have h := orbit_min_ne_mod_pow2 (d := 4) (r := 3) hmin (by decide) (by decide)
    simpa using h
  -- 4) 排除 11, 23 mod 32（5 步：11 → 10, 23 → 20, 3^3 = 27 ≤ 32）
  have hne11 : n₀ % 32 ≠ 11 := by
    have h := orbit_min_ne_mod_pow2 (d := 5) (r := 11) hmin (by decide) (by decide)
    simpa using h
  have hne23 : n₀ % 32 ≠ 23 := by
    have h := orbit_min_ne_mod_pow2 (d := 5) (r := 23) hmin (by decide) (by decide)
    simpa using h
  -- 5) 排除 7, 15 mod 128（7 步：7 → 5, 15 → 10, 3^4 = 81 ≤ 128）
  have hne7_128 : n₀ % 128 ≠ 7 := by
    have h := orbit_min_ne_mod_pow2 (d := 7) (r := 7) hmin (by decide) (by decide)
    simpa using h
  have hne15_128 : n₀ % 128 ≠ 15 := by
    have h := orbit_min_ne_mod_pow2 (d := 7) (r := 15) hmin (by decide) (by decide)
    simpa using h
  refine ⟨by omega, hne7_128, hne15_128, by omega⟩

/-- **2b. 任意发散尾极小值 `n₀ ≥ 2` 的直接模 32 / 模 128 与 `27 ≤ n₀` 推论（零 `PolyMinEKGrowth`！）** -/
theorem tail_minimum_ge2_mod32_and_ge27 {n₀ : Nat} (hn2 : 2 ≤ n₀) (htm : IsTailMinimum n₀) :
    (n₀ % 32 = 7 ∨ n₀ % 32 = 15 ∨ n₀ % 32 = 27 ∨ n₀ % 32 = 31) ∧
      n₀ % 128 ≠ 7 ∧ n₀ % 128 ≠ 15 ∧ 27 ≤ n₀ := by
  apply orbit_min_ge_two_mod32_and_ge27 hn2
  intro k
  cases k with
  | zero => exact Nat.le_refl n₀
  | succ k' => exact Nat.le_of_lt (htm.2 (k' + 1) (by omega))

/-- 辅助：单块内部每一步均满足 `min(x, y) ≤ iterT j x` 且 `iterT (r + e) x = y`。 -/
private theorem single_block_iterT_and_min {r e u r' u' M : Nat}
    (hu : 1 ≤ u) (hr' : 1 ≤ r') (hu' : 1 ≤ u')
    (htr : 2 ^ (e + r') * u' + 1 = 3 ^ r * u + 2 ^ e)
    (hMx : M ≤ 2 ^ r * u - 1) (hMy : M ≤ 2 ^ r' * u' - 1) :
    iterT (r + e) (2 ^ r * u - 1) = 2 ^ r' * u' - 1 ∧
      ∀ j : Nat, j ≤ r + e → M ≤ iterT j (2 ^ r * u - 1) := by
  have hxpos : 1 ≤ 2 ^ r * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have hypos : 1 ≤ 2 ^ r' * u' := Nat.mul_pos (Nat.pow_pos (by decide)) hu'
  have hx1 : (2 ^ r * u - 1) + 1 = 2 ^ r * u := by omega
  have hodd_r := odd_run_exact r hu hx1
  have heven_eq : iterT r (2 ^ r * u - 1) = 2 ^ e * (2 ^ r' * u' - 1) := by
    have hmul : 2 ^ e * (2 ^ r' * u' - 1) + 2 ^ e = 2 ^ (e + r') * u' := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_add]
      have hle : 2 ^ e ≤ 2 ^ (e + r') * u' := by
        have h1 : 2 ^ e ≤ 2 ^ (e + r') := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hu')
      omega
    omega
  have hend : iterT (r + e) (2 ^ r * u - 1) = 2 ^ r' * u' - 1 := by
    rw [iterT_add, heven_eq]
    exact even_run_exact e rfl
  refine ⟨hend, ?_⟩
  intro j hj
  rcases Nat.lt_or_ge j (r + 1) with hjr | hjgt
  · -- j ≤ r：奇数上升游程，iterT j x ≥ x ≥ M
    have hsplit : (2 ^ r * u - 1) + 1 = 2 ^ j * (2 ^ (r - j) * u) := by
      rw [hx1, ← Nat.mul_assoc, ← Nat.pow_add, show j + (r - j) = r by omega]
    have hupos : 1 ≤ 2 ^ (r - j) * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    have hodd_j := odd_run_exact j hupos hsplit
    have h2le3 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide : 2 ≤ 3) j
    have hge : 2 ^ j * (2 ^ (r - j) * u) ≤ 3 ^ j * (2 ^ (r - j) * u) :=
      Nat.mul_le_mul_right _ h2le3
    omega
  · -- r < j ≤ r + e：偶数下降游程，iterT j x = 2^(e - (j - r)) * y ≥ y ≥ M
    let s := j - r
    have hjs : j = r + s := by omega
    rw [hjs, iterT_add, heven_eq]
    have hsplit : 2 ^ e * (2 ^ r' * u' - 1) = 2 ^ s * (2 ^ (e - s) * (2 ^ r' * u' - 1)) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, show s + (e - s) = e by omega]
    rw [even_run_exact s hsplit]
    have hpos2 : 1 ≤ 2 ^ (e - s) := Nat.pow_pos (by decide)
    have hle : 2 ^ r' * u' - 1 ≤ 2 ^ (e - s) * (2 ^ r' * u' - 1) :=
      Nat.le_mul_of_pos_left _ hpos2
    omega

/-- 辅助：沿合法块链每一步中间点均不小于最小块值 `M`。 -/
private theorem validChain_iterT_ge_min (M : Nat) :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ M ≤ blockX b) →
      M ≤ 2 ^ r_end * u_end - 1 →
      ∀ b0 rest, bs = b0 :: rest →
      iterT (sumRE bs) (blockX b0) = 2 ^ r_end * u_end - 1 ∧
        ∀ j : Nat, j ≤ sumRE bs → M ≤ iterT j (blockX b0) := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hall hMend b0 rest' heq
    cases heq
    have hb := hall b (List.mem_cons_self _ _)
    cases rest with
    | nil =>
      rcases hvc with ⟨_, htr⟩
      simp only [sumRE, Nat.add_zero]
      exact single_block_iterT_and_min hb.2.2.1 hr_end hu_end htr hb.2.2.2 hMend
    | cons b1 tail =>
      rcases hvc with ⟨_, htr, hrest⟩
      have hb1 := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hstep : iterT (b.r + b.e) (blockX b) = blockX b1 ∧
          ∀ j : Nat, j ≤ b.r + b.e → M ≤ iterT j (blockX b) :=
        single_block_iterT_and_min hb.2.2.1 hb1.1 hb1.2.2.1 htr hb.2.2.2 hb1.2.2.2
      have hrec := ih r_end u_end hrest hr_end hu_end
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hMend b1 tail rfl
      have hRE : sumRE (b :: b1 :: tail) = (b.r + b.e) + sumRE (b1 :: tail) := rfl
      rw [hRE]
      refine ⟨?_, ?_⟩
      · rw [iterT_add, hstep.1, hrec.1]
      · intro j hj
        rcases Nat.lt_or_ge j (b.r + b.e + 1) with hj1 | hj2
        · exact hstep.2 j (by omega)
        · have hsp : j = (b.r + b.e) + (j - (b.r + b.e)) := by omega
          rw [hsp, iterT_add, hstep.1]
          exact hrec.2 (j - (b.r + b.e)) (by omega)

/-- **2c. 任意闭合循环极小块起点为全轨道全局极小值定理**：
    对任意闭合块循环 `b0 :: bs`，若 `∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b`，
    则对**一切**步数 `k : Nat`，均有 `blockX b0 ≤ iterT k (blockX b0)`！ -/
theorem cycle_blockX_min_all_iterT (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) :
    ∀ k : Nat, blockX b0 ≤ iterT k (blockX b0) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ blockX b0 ≤ blockX b := by
    intro b hb
    have hp := hpos b hb
    exact ⟨hp.1, hp.2.1, hp.2.2, hmin b hb⟩
  have hchain := validChain_iterT_ge_min (blockX b0) (b0 :: bs) b0.r b0.u hcyc hb0.1 hb0.2.2
    hall (Nat.le_refl _) b0 bs rfl
  let P := sumRE (b0 :: bs)
  have hP_pos : 0 < P := by
    dsimp only [P, sumRE]; omega
  have hper : iterT P (blockX b0) = blockX b0 := hchain.1
  have hmul_per : ∀ q : Nat, iterT (q * P) (blockX b0) = blockX b0 := by
    intro q
    induction q with
    | zero => simp [iterT]
    | succ q ihq =>
      rw [Nat.add_mul, Nat.one_mul, iterT_add, ihq, hper]
  intro k
  have hdiv : k = (k / P) * P + k % P := by
    have h := Nat.div_add_mod k P
    rw [Nat.mul_comm] at h; omega
  have hrem_lt : k % P < P := Nat.mod_lt k hP_pos
  rw [hdiv, iterT_add, hmul_per (k / P)]
  exact hchain.2 (k % P) (Nat.le_of_lt hrem_lt)

/-- **2d. 非平凡闭合循环极小值无穷举抬升至 `27 ≤ blockX b0`（较 Round 20 的 `11` 抬升 2.45 倍！）**：
    对**一切**非平凡闭合块循环（旋转至极小块 `b0`），无条件满足：
      `blockX b0 % 32 ∈ {7, 15, 27, 31}`、`blockX b0 % 128 ≠ 7`、`blockX b0 % 128 ≠ 15` 且 **`27 ≤ blockX b0`**！ -/
theorem nontrivial_cycle_min_ge_27 (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hnt : 1 < blockX b0)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) :
    (blockX b0 % 32 = 7 ∨ blockX b0 % 32 = 15 ∨ blockX b0 % 32 = 27 ∨ blockX b0 % 32 = 31) ∧
      blockX b0 % 128 ≠ 7 ∧ blockX b0 % 128 ≠ 15 ∧ 27 ≤ blockX b0 := by
  exact orbit_min_ge_two_mod32_and_ge27 (by omega) (cycle_blockX_min_all_iterT b0 bs hpos hcyc hmin)

/-- **2e. 全 `26`-冷块无限混合族循环排除主定理（任意 `m ≥ 1`，零穷举！）**：
    任意由 `26`-冷块（`27 * 3^r ≤ 2^r + 26 * 2^(r + e)`）混编而成的非平凡闭合循环均不存在！ -/
theorem no_nontrivial_cycle_all_c26_cold (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hnt : 1 < blockX b0)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hcold : ∀ b ∈ b0 :: bs, IsColdBlock 26 b) :
    False := by
  have hle26 := cycle_x0_le_of_all_c_cold 26 b0 bs hpos hcyc hcold
  have hge27 := (nontrivial_cycle_min_ge_27 b0 bs hpos hcyc hnt hmin).2.2.2
  omega

/-- **2f. 旗舰推论 1 终极扩展：任意 `1 ≤ c ≤ 26`、无尾块 `b.r` 限制的单 `c`-热块循环完全有限性主定理**！ -/
theorem single_c_hot_block_cycles_finite_of_log23_le26 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (c : Nat) (hc1 : 1 ≤ c) (hc26 : c ≤ 26) :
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
  have htail_contr : ∀ b ∈ bs, 3 ^ b.r < 2 ^ (b.r + b.e) := fun b hb =>
    cold_c_block_is_contractive (hpos b (List.mem_cons_of_mem _ hb)).1 (htail_cold b hb)
  have hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b :=
    single_expansive_block_min_at_head b0 bs hpos hcyc htail_contr
  have hge27 := (nontrivial_cycle_min_ge_27 b0 bs hpos hcyc hnt hmin).2.2.2
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hhot_tail : hotCSumR c bs = 0 := by
    have haux : ∀ l : List Block, (∀ b ∈ l, IsColdBlock c b) → hotCSumR c l = 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x xs ihx =>
        intro hall
        have hx : (c + 1) * 3 ^ x.r ≤ 2 ^ x.r + c * 2 ^ (x.r + x.e) := hall x (List.mem_cons_self _ _)
        simp only [hotCSumR, hx, ↓reduceIte, Nat.zero_add]
        exact ihx (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    exact haux bs htail_cold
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

/-- **2g. 旗舰推论 2 终极扩展：任意非平凡循环必满足 `S_hot(26) / log₂(x_min) → ∞`**！ -/
theorem cycle_hot26_sumR_super_logarithmic {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (lam : Nat) (hlam : 1 ≤ lam) :
    ∃ L₀ : Nat, ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      1 < blockX b0 →
      (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
      L₀ ≤ len2 (blockX b0) →
      lam * len2 (blockX b0) < hotCSumR 26 (b0 :: bs) := by
  rcases cycle_finite_of_hot_sumR_le_mul_len2 hlog 26 lam (by decide) hlam with ⟨L₀, hL₀⟩
  refine ⟨L₀, ?_⟩
  intro b0 bs hpos hcyc hnt hmin hL_ge
  rcases Nat.lt_or_ge (lam * len2 (blockX b0)) (hotCSumR 26 (b0 :: bs)) with hok | hle
  · exact hok
  · exfalso
    have hge27 := (nontrivial_cycle_min_ge_27 b0 bs hpos hcyc hnt hmin).2.2.2
    have hres := hL₀ b0 bs hpos hcyc hmin hge27 hle
    omega

/-! ## 第三节：零乞题半壁 I 直接发散尾极小值 `2*L₂` 进位预算与双进制溢出发散定理 -/

private theorem orbitCarrySum_ge_tight_all_ge9_r22 (k n : Nat)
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

private theorem oddCount_le_k_r22 (k n : Nat) : oddCount k n ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    simp only [oddCount, parity]
    omega

/-- **3a. 普遍轨道 `≥ 9` 段精确 `2 * L₂` + 进位预算主定理（零 `PolyMinEKGrowth`、零 Rhin！）**：
    对任意 `k, n`（`1 ≤ n`），只要前 `k` 步轨道停留在 `≥ 9`（`∀ j < k, 9 ≤ iterT j n`），即精确满足：
    1. `s₂(T^k n) + 2 * L₂(T^k n) + (2 * k - S_k) + C_{3 mod 4} ≤ s₂(n) + 2 * L₂(n) + orbitS2Sum k n`；
    2. `s₂(T^k n) + 2 * L₂(T^k n) + k + S_k ≤ s₂(n) + 2 * L₂(n) + orbitS2Sum k n + 1`！ -/
theorem orbit_all_ge9_carry_and_len2_budget {k n : Nat} (hn : 1 ≤ n)
    (hge9 : ∀ j < k, 9 ≤ iterT j n) :
    hammingWeight (iterT k n) + 2 * len2 (iterT k n) + (2 * k - oddCount k n) + countMod4Eq3 k n ≤
        hammingWeight n + 2 * len2 n + orbitS2Sum k n ∧
      hammingWeight (iterT k n) + 2 * len2 (iterT k n) + k + oddCount k n ≤
        hammingWeight n + 2 * len2 n + orbitS2Sum k n + 1 := by
  have hcar := orbitCarrySum_ge_tight_all_ge9_r22 k n hge9
  have hcons := trajectory_carry_conservation k n
  have hlen2 := trajectory_len2_overflow_conservation k hn
  have hc3 := two_mul_oddCount_le_add_mod4_eq3 k n
  have hSle := oddCount_le_k_r22 k n
  have hexact : hammingWeight (iterT k n) + 2 * len2 (iterT k n) + (2 * k - oddCount k n) +
      countMod4Eq3 k n ≤ hammingWeight n + 2 * len2 n + orbitS2Sum k n := by omega
  exact ⟨hexact, by omega⟩

/-- **3b. 发散尾极小值全时域 `2 * L₂` + 进位预算主定理（零 `PolyMinEKGrowth`、零 Rhin！）**：
    对**一切**发散尾极小值 `n₀ ≥ 2`（自动有 `27 ≤ n₀`，从而全轨道 `∀ j, 9 ≤ iterT j n₀`！）与**一切**步数 `k : Nat`，
    精确与线性化 `2 * L₂` + 进位预算无条件成立！ -/
theorem tail_minimum_carry_and_len2_budget {n₀ : Nat} (hn2 : 2 ≤ n₀) (htm : IsTailMinimum n₀)
    (k : Nat) :
    hammingWeight (iterT k n₀) + 2 * len2 (iterT k n₀) + (2 * k - oddCount k n₀) +
        countMod4Eq3 k n₀ ≤ hammingWeight n₀ + 2 * len2 n₀ + orbitS2Sum k n₀ ∧
      hammingWeight (iterT k n₀) + 2 * len2 (iterT k n₀) + k + oddCount k n₀ ≤
        hammingWeight n₀ + 2 * len2 n₀ + orbitS2Sum k n₀ + 1 := by
  have hge27 := (tail_minimum_ge2_mod32_and_ge27 hn2 htm).2.2.2
  have hge9 : ∀ j < k, 9 ≤ iterT j n₀ := by
    intro j _
    cases j with
    | zero => simpa [iterT] using (by omega : 9 ≤ n₀)
    | succ j' =>
      have hlt := htm.2 (j' + 1) (by omega)
      omega
  exact orbit_all_ge9_carry_and_len2_budget (by omega) hge9

private theorem len2_pow2_eq : ∀ m : Nat, len2 (2 ^ m) = m + 1 := by
  intro m
  induction m with
  | zero => simp [len2]
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ac_rfl
    rw [hpow, len2_two_mul (Nat.pow_pos (by decide)), ih]; omega

private theorem len3_three_mul {x : Nat} (hx : 1 ≤ x) : len3 (3 * x) = 1 + len3 x := by
  cases h : 3 * x with
  | zero => omega
  | succ m =>
    rw [len3]
    have hd : (m + 1) / 3 = x := by omega
    rw [hd]

private theorem len3_pow3_eq : ∀ m : Nat, len3 (3 ^ m) = m + 1 := by
  intro m
  induction m with
  | zero => simp [len3]
  | succ m ih =>
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ]; ac_rfl
    rw [hpow, len3_three_mul (Nat.pow_pos (by decide)), ih]; omega

/-- **3c. 零乞题半壁 I 发散轨道双进制溢出双发散定理（零 `PolyMinEKGrowth`、零 Rhin！）**：
    对**一切**发散轨道（`1 ≤ n ∧ ¬ EventuallyPeriodicOrbit n`）与任意阈值 `M : Nat`，
    必存在时刻 `K`，使一切 `k ≥ K` 同时满足：
    1. 二进制溢出净超额 `M + (k - oddCount k n) ≤ orbitOvf2Sum k n`；
    2. 三进制非溢出净超额 `M + orbitOvf3Sum k n ≤ oddCount k n`！ -/
theorem divergent_orbit_dual_overflow_unbounded {n : Nat} (hn : 1 ≤ n)
    (hdiv : ¬ EventuallyPeriodicOrbit n) (M : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      M + (k - oddCount k n) ≤ orbitOvf2Sum k n ∧
        M + orbitOvf3Sum k n ≤ oddCount k n := by
  let B := max (2 ^ (M + len2 n)) (3 ^ (M + len3 n))
  rcases unbounded_diverges_to_inf hdiv B with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  intro k hk
  have hgeB := hK k hk
  have hge2 : 2 ^ (M + len2 n) ≤ iterT k n := Nat.le_trans (Nat.le_max_left _ _) hgeB
  have hge3 : 3 ^ (M + len3 n) ≤ iterT k n := Nat.le_trans (Nat.le_max_right _ _) hgeB
  have hL2 : M + len2 n + 1 ≤ len2 (iterT k n) := by
    have h := len2_mono hge2
    rwa [len2_pow2_eq] at h
  have hL3 : M + len3 n + 1 ≤ len3 (iterT k n) := by
    have h := len3_mono hge3
    rwa [len3_pow3_eq] at h
  have hc2 := trajectory_len2_overflow_conservation k hn
  have hc3 := trajectory_len3_overflow_conservation k n
  exact ⟨by omega, by omega⟩

end CollatzResearch
