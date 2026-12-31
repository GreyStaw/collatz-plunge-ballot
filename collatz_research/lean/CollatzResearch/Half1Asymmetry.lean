import CollatzResearch.Core
import CollatzResearch.BlockCircuit
import CollatzResearch.Half1Reduction

namespace CollatzResearch

/-!
# 半壁 I 障碍 VII：E_K 在 0 (mod 2^K) 两侧的极度不对称性与无符号 Fourier 幅值界 No-Go 定理

Round 4 已证明：将 Rhin（1987，有效指数 `13.3`，对应 `A = 14, C₁ = 458`）的线性对数形式界与
强猜想 `PolyMinEKGrowth 14`（`min(E_K ∩ ℤ_{>0}) > (K+1)^16`）结合，可推出半壁 I（无发散轨道）
及非平凡循环极小元素的统一上界（注：此前误标为 `A = 8` / `(K+1)^10`，已按审计修正）。

然而，本模块在纯 Lean 4 内核中（零 Mathlib、零 `sorry`）揭示并严格证明了一个意想不到的深层结构障碍
（**障碍 VII**）：
1. `two_pow_sub_one_inEK`：对**一切** `K ≥ 1`，`2^K - 1 ∈ E_K`（对应 2-adic 整数 `-1` 的无限全奇轨道）。
2. `two_pow_sub_five_inEK`：对**一切** `K ≥ 3`，`2^K - 5 ∈ E_K`（对应 3n-1 活体循环 `-5` 的无限周期轨道）。
3. `countEKNeg_ge_one` & `countEKNeg_ge_two`：在负侧短窗口 `[2^K - M, 2^K - 1]` 中，
   对任意 `K ≥ 3, M ≥ 5`，`E_K` 至少包含 2 个点（实测含 `-1, -5, -17` 等至少 3 个点），
   而在正侧短窗口 `[1, M]` 中当 `M < min(E_K)` 时为 0 个点！
4. **无符号 Fourier 幅值界 No-Go 定理**（`symmetric_window_bound_nogo`）：
   由于 `[1, M]` 与 `[2^K - M, 2^K - 1]` 在 `ℤ/2^Kℤ` 上互为取反平移，二者的 Fourier 变换**逐频模长完全相等**
   （`|\widehat{1_{[1,M]}}(\xi)| = |\widehat{1_{[-M,-1]}}(\xi)|`）。
   因此，任何仅依赖无符号幅值上界（三角不等式 / Parseval / L^p 谱幅值）来估计窗口点数的工具，
   若同时界住正侧与负侧窗口，其上界必恒 `≥ 2`，**绝对无法证出正侧窗口为 0（`< 1`）**！
   换言之：攻克 `PolyMinEKGrowth` 的新工具必须**相位敏感**，能够区分高位全 `0`（正整数）与高位全 `1`（负整数）！
-/

private theorem pow2_lt_pow3 {k : Nat} (hk : 1 ≤ k) : 2 ^ k < 3 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have hprev := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      omega

private theorem pow8_le_pow9 (q : Nat) : 8 ^ q ≤ 9 ^ q :=
  Nat.pow_le_pow_left (by decide) q

private theorem pow8_lt_pow9 {q : Nat} (hq : 1 ≤ q) : 8 ^ q < 9 ^ q := by
  induction q with
  | zero => omega
  | succ q ih =>
    cases q with
    | zero => decide
    | succ q' =>
      have hprev := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      omega

private theorem pow2_three_mul (q : Nat) : 2 ^ (3 * q) = 8 ^ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have : 3 * (q + 1) = 3 * q + 3 := by omega
    rw [this, Nat.pow_add, ih, Nat.pow_succ]; rfl

private theorem pow3_two_mul (q : Nat) : 3 ^ (2 * q) = 9 ^ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have : 2 * (q + 1) = 2 * q + 2 := by omega
    rw [this, Nat.pow_add, ih, Nat.pow_succ]; rfl

/-! ## 第一节：2^K - 1 恒在 E_K 中（一切 K ≥ 1） -/

private theorem iterT_two_pow_sub_one (K j : Nat) (hj : j ≤ K) :
    iterT j (2 ^ K - 1) + 1 = 3 ^ j * 2 ^ (K - j) := by
  have h2K : 1 ≤ 2 ^ K := Nat.pow_pos (by decide)
  have hx : (2 ^ K - 1) + 1 = 2 ^ j * 2 ^ (K - j) := by
    rw [← Nat.pow_add]
    have : j + (K - j) = K := by omega
    rw [this]; omega
  exact odd_run_exact j (Nat.pow_pos (by decide)) hx

private theorem oddCount_two_pow_sub_one (K k : Nat) (hk : k ≤ K) :
    oddCount k (2 ^ K - 1) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := iterT_two_pow_sub_one K k (by omega)
    have h2pos : 1 ≤ K - k := by omega
    have h2even : 2 ^ (K - k) % 2 = 0 := by
      have : K - k = (K - k - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hrhs_even : (3 ^ k * 2 ^ (K - k)) % 2 = 0 := by
      rw [Nat.mul_mod, h2even]; simp
    have hpar : parity k (2 ^ K - 1) = 1 := by
      unfold parity; omega
    unfold oddCount
    rw [hprev, hpar]

/-- **1. 负侧贴边定理 I**：对任意 `K ≥ 1`，`2^K - 1 ∈ E_K`。 -/
theorem two_pow_sub_one_inEK (K : Nat) (_hK : 1 ≤ K) :
    InEK K (2 ^ K - 1) := by
  intro k hk1 hkK
  rw [oddCount_two_pow_sub_one K k hkK]
  exact pow2_lt_pow3 hk1

/-! ## 第二节：2^K - 5 恒在 E_K 中（一切 K ≥ 3） -/

private theorem iterT_step_8M_sub_5 (M : Nat) (hM : 1 ≤ M) :
    (8 * M - 5) % 2 = 1 ∧
    T (8 * M - 5) = 12 * M - 7 ∧
    (12 * M - 7) % 2 = 1 ∧
    T (12 * M - 7) = 18 * M - 10 ∧
    (18 * M - 10) % 2 = 0 ∧
    T (18 * M - 10) = 9 * M - 5 := by
  have h1 : (8 * M - 5) % 2 = 1 := by omega
  have h2 : T (8 * M - 5) = 12 * M - 7 := by
    unfold T; simp [h1]; omega
  have h3 : (12 * M - 7) % 2 = 1 := by omega
  have h4 : T (12 * M - 7) = 18 * M - 10 := by
    unfold T; simp [h3]; omega
  have h5 : (18 * M - 10) % 2 = 0 := by omega
  have h6 : T (18 * M - 10) = 9 * M - 5 := by
    unfold T; simp [h5]; omega
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem iterT_three_mul_sub_five (K : Nat) (hK : 3 ≤ K) :
    ∀ q : Nat, 3 * q ≤ K →
      iterT (3 * q) (2 ^ K - 5) + 5 = 9 ^ q * 2 ^ (K - 3 * q) ∧
      oddCount (3 * q) (2 ^ K - 5) = 2 * q := by
  intro q
  induction q with
  | zero =>
    intro _
    have h2K : 8 ≤ 2 ^ K := by
      have : 2 ^ 3 ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK
      simpa using this
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.pow_zero, Nat.one_mul, iterT, oddCount]
    exact ⟨by omega, trivial⟩
  | succ q ih =>
    intro hq
    have hprev := ih (by omega)
    let M := 9 ^ q * 2 ^ (K - 3 * (q + 1))
    have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have h8M : 9 ^ q * 2 ^ (K - 3 * q) = 8 * M := by
      dsimp only [M]
      have hexp : K - 3 * q = (K - 3 * (q + 1)) + 3 := by omega
      rw [hexp, Nat.pow_add]
      change 9 ^ q * (2 ^ (K - 3 * (q + 1)) * 8) = 8 * (9 ^ q * 2 ^ (K - 3 * (q + 1)))
      ac_rfl
    have hx_eq : iterT (3 * q) (2 ^ K - 5) = 8 * M - 5 := by omega
    have hst := iterT_step_8M_sub_5 M hM_pos
    have hx1 : iterT (3 * q + 1) (2 ^ K - 5) = 12 * M - 7 := by
      rw [iterT_succ_right, hx_eq, hst.2.1]
    have hx2 : iterT (3 * q + 2) (2 ^ K - 5) = 18 * M - 10 := by
      rw [iterT_succ_right, hx1, hst.2.2.2.1]
    have hx3 : iterT (3 * (q + 1)) (2 ^ K - 5) = 9 * M - 5 := by
      have : 3 * (q + 1) = (3 * q + 2) + 1 := by omega
      rw [this, iterT_succ_right, hx2, hst.2.2.2.2.2]
    have h9M : 9 * M = 9 ^ (q + 1) * 2 ^ (K - 3 * (q + 1)) := by
      dsimp only [M]; rw [Nat.pow_succ]; ac_rfl
    have hpar0 : parity (3 * q) (2 ^ K - 5) = 1 := by
      unfold parity; rw [hx_eq]; exact hst.1
    have hpar1 : parity (3 * q + 1) (2 ^ K - 5) = 1 := by
      unfold parity; rw [hx1]; exact hst.2.2.1
    have hpar2 : parity (3 * q + 2) (2 ^ K - 5) = 0 := by
      unfold parity; rw [hx2]; exact hst.2.2.2.2.1
    have hoc3 : oddCount (3 * (q + 1)) (2 ^ K - 5) = 2 * (q + 1) := by
      have : 3 * (q + 1) = (3 * q + 2) + 1 := by omega
      rw [this]
      unfold oddCount
      rw [hpar2]
      unfold oddCount
      rw [hpar1]
      unfold oddCount
      rw [hpar0, hprev.2]
      omega
    exact ⟨by rw [hx3, ← h9M]; omega, hoc3⟩

/-- **2. 负侧贴边定理 II**：对任意 `K ≥ 3`，`2^K - 5 ∈ E_K`。 -/
theorem two_pow_sub_five_inEK (K : Nat) (hK : 3 ≤ K) :
    InEK K (2 ^ K - 5) := by
  intro k hk1 hkK
  let q := k / 3
  let r := k % 3
  have hkr : k = 3 * q + r := by dsimp only [q, r]; omega
  have hr_lt : r < 3 := by dsimp only [r]; omega
  have h3q_le : 3 * q ≤ K := by omega
  have hbase := iterT_three_mul_sub_five K hK q h3q_le
  by_cases hr0 : r = 0
  · have hkq : k = 3 * q := by omega
    have hq_pos : 1 ≤ q := by omega
    rw [hkq, hbase.2, pow2_three_mul, pow3_two_mul]
    exact pow8_lt_pow9 hq_pos
  · by_cases hr1 : r = 1
    · have hkq : k = 3 * q + 1 := by omega
      have hge1 : 1 ≤ K - 3 * q := by omega
      -- iterT (3q) (2^K - 5) = 9^q * 2^(K-3q) - 5 为奇数
      have h2even : 2 ^ (K - 3 * q) % 2 = 0 := by
        have : K - 3 * q = (K - 3 * q - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      have hbig : 5 < 9 ^ q * 2 ^ (K - 3 * q) := by
        by_cases hq0 : q = 0
        · rw [hq0, Nat.mul_zero, Nat.sub_zero, Nat.pow_zero, Nat.one_mul]
          have h23 : 2 ^ 3 ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK
          exact Nat.lt_of_lt_of_le (by decide : 5 < 2 ^ 3) h23
        · have h9 : 9 ≤ 9 ^ q := by
            have : 9 ^ 1 ≤ 9 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using this
          have h2 : 2 ≤ 2 ^ (K - 3 * q) := by
            have : 2 ^ 1 ≤ 2 ^ (K - 3 * q) := Nat.pow_le_pow_right (by decide) hge1
            simpa using this
          have hmul : 9 * 2 ≤ 9 ^ q * 2 ^ (K - 3 * q) := Nat.mul_le_mul h9 h2
          omega
      have hrhs_even : (9 ^ q * 2 ^ (K - 3 * q)) % 2 = 0 := by
        rw [Nat.mul_mod, h2even]; simp
      have hpar0 : parity (3 * q) (2 ^ K - 5) = 1 := by
        unfold parity; omega
      rw [hkq]
      unfold oddCount
      rw [hbase.2, hpar0, Nat.pow_succ, Nat.pow_succ, pow2_three_mul, pow3_two_mul]
      have hle := pow8_le_pow9 q
      have hpos : 1 ≤ 9 ^ q := Nat.pow_pos (by decide)
      omega
    · have hr2 : r = 2 := by omega
      have hkq : k = 3 * q + 2 := by omega
      have hge2 : 2 ≤ K - 3 * q := by omega
      let N := 9 ^ q * 2 ^ (K - 3 * q - 2)
      have hN_ge2 : 2 ≤ N := by
        dsimp only [N]
        by_cases hq0 : q = 0
        · rw [hq0, Nat.mul_zero, Nat.sub_zero, Nat.pow_zero, Nat.one_mul]
          have : 2 ^ 1 ≤ 2 ^ (K - 2) := Nat.pow_le_pow_right (by decide) (by omega)
          simpa using this
        · have h9 : 9 ≤ 9 ^ q := by
            have : 9 ^ 1 ≤ 9 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using this
          have h1 : 1 ≤ 2 ^ (K - 3 * q - 2) := Nat.pow_pos (by decide)
          have := Nat.mul_le_mul h9 h1
          omega
      have h4N : 9 ^ q * 2 ^ (K - 3 * q) = 4 * N := by
        dsimp only [N]
        have hexp : K - 3 * q = (K - 3 * q - 2) + 2 := by omega
        rw [hexp, Nat.pow_add]
        change 9 ^ q * (2 ^ (K - 3 * q - 2) * 4) = 4 * (9 ^ q * 2 ^ (K - 3 * q - 2))
        ac_rfl
      have hx0 : iterT (3 * q) (2 ^ K - 5) = 4 * N - 5 := by omega
      have hpar0 : parity (3 * q) (2 ^ K - 5) = 1 := by
        unfold parity; rw [hx0]; omega
      have hx1 : iterT (3 * q + 1) (2 ^ K - 5) = 6 * N - 7 := by
        rw [iterT_succ_right, hx0]
        unfold T
        have hodd : (4 * N - 5) % 2 = 1 := by omega
        simp [hodd]; omega
      have hpar1 : parity (3 * q + 1) (2 ^ K - 5) = 1 := by
        unfold parity; rw [hx1]; omega
      rw [hkq]
      change 2 ^ ((3 * q + 1) + 1) < 3 ^ oddCount ((3 * q + 1) + 1) (2 ^ K - 5)
      unfold oddCount
      rw [hpar1]
      unfold oddCount
      rw [hpar0, hbase.2]
      have h2exp : 2 ^ ((3 * q + 1) + 1) = 4 * 8 ^ q := by
        rw [Nat.pow_succ, Nat.pow_succ, pow2_three_mul]; omega
      have h3exp : 3 ^ (2 * q + 1 + 1) = 9 * 9 ^ q := by
        rw [Nat.pow_succ, Nat.pow_succ, pow3_two_mul]; omega
      rw [h2exp, h3exp]
      have hle := pow8_le_pow9 q
      have hpos : 1 ≤ 9 ^ q := Nat.pow_pos (by decide)
      omega

/-! ## 第三节：正/负侧窗口精确计数与无符号 Fourier 幅值界 No-Go 定理 -/

/-- `InEK K n` 的可计算布尔判定器。 -/
def inEKBool (K n : Nat) : Bool :=
  (List.range K).all fun j =>
    let k := j + 1
    decide (2 ^ k < 3 ^ oddCount k n)

theorem inEKBool_iff_InEK (K n : Nat) : inEKBool K n = true ↔ InEK K n := by
  unfold inEKBool InEK
  rw [List.all_eq_true]
  constructor
  · intro h k hk1 hkK
    have hmem : k - 1 ∈ List.range K := List.mem_range.mpr (by omega)
    have hdec := h (k - 1) hmem
    have hadd : k - 1 + 1 = k := by omega
    rw [hadd, decide_eq_true_eq] at hdec
    exact hdec
  · intro h j hj
    have hjlt : j < K := List.mem_range.mp hj
    rw [decide_eq_true_eq]
    exact h (j + 1) (by omega) (by omega)

/-- 正侧短窗口 `[1, M]` 中落入 `E_K` 的整数个数。 -/
def countEKPos (K M : Nat) : Nat :=
  ((List.range M).filter fun j => inEKBool K (j + 1)).length

/-- 负侧短窗口 `[2^K - M, 2^K - 1]` 中落入 `E_K` 的整数个数（按距离 `m = 1..M` 计数）。 -/
def countEKNeg (K M : Nat) : Nat :=
  ((List.range M).filter fun j => inEKBool K (2 ^ K - (j + 1))).length

private theorem filter_length_ge_one {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (a : α), a ∈ xs → p a = true → 1 ≤ (xs.filter p).length := by
  intro xs
  induction xs with
  | nil => intro a ha; simp at ha
  | cons x rest ih =>
    intro a ha hpa
    simp only [List.mem_cons] at ha
    simp only [List.filter]
    rcases ha with rfl | hmem
    · rw [hpa]; simp
    · cases hpx : p x
      · exact ih a hmem hpa
      · simp

private theorem filter_length_ge_two {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (a b : α), a ≠ b → a ∈ xs → b ∈ xs →
      p a = true → p b = true → 2 ≤ (xs.filter p).length := by
  intro xs
  induction xs with
  | nil => intro a b _ ha; simp at ha
  | cons x rest ih =>
    intro a b hab ha hb hpa hpb
    simp only [List.mem_cons] at ha hb
    simp only [List.filter]
    rcases ha with rfl | hma
    · rcases hb with rfl | hmb
      · exact absurd rfl hab
      · rw [hpa]
        have h1 := filter_length_ge_one p rest b hmb hpb
        simp; omega
    · rcases hb with rfl | hmb
      · rw [hpb]
        have h1 := filter_length_ge_one p rest a hma hpa
        simp; omega
      · cases hpx : p x
        · exact ih a b hab hma hmb hpa hpb
        · have h2 := ih a b hab hma hmb hpa hpb
          simp; omega

/-- 负侧窗口 `[2^K - M, 2^K - 1]` 对一切 `K ≥ 1, M ≥ 1` 至少含 1 点（即 `2^K - 1`）。 -/
theorem countEKNeg_ge_one (K M : Nat) (hK : 1 ≤ K) (hM : 1 ≤ M) :
    1 ≤ countEKNeg K M := by
  unfold countEKNeg
  apply filter_length_ge_one _ (List.range M) 0
  · exact List.mem_range.mpr (by omega)
  · exact (inEKBool_iff_InEK K (2 ^ K - 1)).mpr (two_pow_sub_one_inEK K hK)

/-- 负侧窗口 `[2^K - M, 2^K - 1]` 对一切 `K ≥ 3, M ≥ 5` 至少含 2 点（即 `2^K - 1` 与 `2^K - 5`）。 -/
theorem countEKNeg_ge_two (K M : Nat) (hK : 3 ≤ K) (hM : 5 ≤ M) :
    2 ≤ countEKNeg K M := by
  unfold countEKNeg
  apply filter_length_ge_two _ (List.range M) 0 4 (by decide)
  · exact List.mem_range.mpr (by omega)
  · exact List.mem_range.mpr (by omega)
  · exact (inEKBool_iff_InEK K (2 ^ K - 1)).mpr (two_pow_sub_one_inEK K (by omega))
  · exact (inEKBool_iff_InEK K (2 ^ K - 5)).mpr (two_pow_sub_five_inEK K hK)

/-- **3. 对称窗口上界抽象 No-Go 定理（障碍 VII 组合核）**：
    任何同时支配正侧窗口 `[1, M]` 与负侧窗口 `[2^K - M, 2^K - 1]` 的对称上界 `B K M`，
    由已证负侧下界 `2 ≤ countEKNeg K M`（`2^K - 1, 2^K - 5 ∈ E_K`）立即迫使对所有 `K ≥ 3, M ≥ 5`
    有 `2 ≤ B K M`，因而绝不可能通过 `B K M < 1` 证出 `countEKPos K M = 0`。
    注：Lean 本条形式化的是抽象序推论与 `2 ≤ countEKNeg K M`；"无符号 Fourier 幅值界满足对称性
    `|\widehat{1_{[1,M]}}(\xi)| = |\widehat{1_{[-M,-1]}}(\xi)|`" 属数学层应用桥梁，未在 Lean 内形式化 DFT。 -/
theorem symmetric_window_bound_nogo (B : Nat → Nat → Nat)
    (hsym : ∀ K M, countEKPos K M ≤ B K M ∧ countEKNeg K M ≤ B K M)
    (K M : Nat) (hK : 3 ≤ K) (hM : 5 ≤ M) :
    2 ≤ B K M := by
  have hneg := countEKNeg_ge_two K M hK hM
  have hle := (hsym K M).2
  omega

/-- **4. E_K 与其取反集在 ℤ/2^Kℤ 上完全不相交定理**（解释 Round 7 实测 0/7495 对称对及 50/50 Re/Im 能量分裂）：
    对一切 `K ≥ 2` 及任意 `1 ≤ r < 2^K`，`r` 与 `2^K - r` 绝不可能同时属于 `E_K`（因 `E_K ⊆ {n ≡ 3 (mod 4)}`）。 -/
theorem inEK_mod4_eq3 {K n : Nat} (hK : 2 ≤ K) (hIn : InEK K n) : n % 4 = 3 := by
  have h1 := hIn 1 (by decide) (by omega)
  have h2 := hIn 2 (by decide) hK
  -- 从 2^1 < 3^(oddCount 1 n) 得 n % 2 = 1；从 2^2 < 3^(oddCount 2 n) 得 T(n) % 2 = 1
  have hoc1 : oddCount 1 n = n % 2 := by
    simp [oddCount, parity, iterT]
  have hn_odd : n % 2 = 1 := by
    rw [hoc1] at h1
    by_cases h0 : n % 2 = 0
    · rw [h0] at h1; simp at h1
    · omega
  have hoc2 : oddCount 2 n = 1 + T n % 2 := by
    change oddCount 1 n + parity 1 n = 1 + T n % 2
    rw [hoc1, hn_odd]
    simp [parity, iterT]
  have hTn_odd : T n % 2 = 1 := by
    rw [hoc2] at h2
    by_cases h0 : T n % 2 = 0
    · rw [h0] at h2; simp at h2
    · omega
  have hTn_eq : T n = (3 * n + 1) / 2 := by
    unfold T; simp [hn_odd]
  rw [hTn_eq] at hTn_odd
  omega

theorem EK_disjoint_neg {K r : Nat} (hK : 2 ≤ K) (hr : r < 2 ^ K) :
    ¬ (InEK K r ∧ InEK K (2 ^ K - r)) := by
  rintro ⟨hpos, hneg⟩
  have hr4 := inEK_mod4_eq3 hK hpos
  have hn4 := inEK_mod4_eq3 hK hneg
  have h2K_div4 : 2 ^ K % 4 = 0 := by
    have hsplit : K = (K - 2) + 2 := by omega
    rw [hsplit, Nat.pow_add]
    change (2 ^ (K - 2) * 4) % 4 = 0
    omega
  omega

end CollatzResearch
