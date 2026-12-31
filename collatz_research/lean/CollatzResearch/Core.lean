namespace CollatzResearch

/-- 压缩考拉兹映射 T(n)：偶数除以 2，奇数映射为 (3n + 1) / 2。 -/
def T (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- T 的 k 次迭代。 -/
def iterT : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterT k (T n)

/-- 考拉兹猜想（压缩形式）：每个正整数在有限步内到达 1。 -/
def CollatzConjecture : Prop :=
  ∀ n : Nat, 1 ≤ n → ∃ k : Nat, iterT k n = 1

/-- 步长关系：iterT (k + 1) n = T (iterT k n)。 -/
theorem iterT_succ_right (k n : Nat) : iterT (k + 1) n = T (iterT k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simpa [iterT] using ih (T n)

/-- 正整数在 T 下保持为正整数。 -/
theorem T_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ T n := by
  unfold T
  split
  · omega
  · omega

theorem iterT_pos (k : Nat) {n : Nat} (hn : 1 ≤ n) : 1 ≤ iterT k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (T_pos hn)

/-- T(1) = 2 且 T(2) = 1。 -/
theorem T_one : T 1 = 2 := by decide
theorem T_two : T 2 = 1 := by decide

/-- T(2m) = m 且 T(2m + 1) = 3m + 2。 -/
theorem T_even (m : Nat) : T (2 * m) = m := by
  unfold T
  have h : (2 * m) % 2 = 0 := by omega
  simp [h]

theorem T_odd (m : Nat) : T (2 * m + 1) = 3 * m + 2 := by
  unfold T
  have h : (2 * m + 1) % 2 ≠ 0 := by omega
  simp [h]
  omega

/-- 第 k 步奇偶位 b_k(n) ∈ {0, 1}。 -/
def parity (k n : Nat) : Nat :=
  (iterT k n) % 2

/-- 前 k 步（j = 0, ..., k-1）中奇数步的总数 S_k(n)。 -/
def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => oddCount k n + parity k n

/-- 精确轨迹恒等式中的校正和 C_k(n)：
    满足 2^k * T^k(n) = 3^(S_k(n)) * n + C_k(n)。 -/
def correctionTerm : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    if parity k n = 0 then
      correctionTerm k n
    else
      3 * correctionTerm k n + 2 ^ k

/-- 单步精确恒等式：2 * T(x) = 3^(x % 2) * x + (x % 2)。 -/
theorem step_identity (x : Nat) :
    2 * T x = 3 ^ (x % 2) * x + x % 2 := by
  unfold T
  by_cases h : x % 2 = 0
  · simp [h]
    omega
  · have h1 : x % 2 = 1 := by omega
    simp [h, h1]
    omega

/-- 核心桥梁定理（精确轨道恒等式）：
    对一切 k, n ∈ ℕ，有 2^k * T^k(n) = 3^(S_k(n)) * n + C_k(n)。
    这是连接 2-adic Bernstein 展开与阿基米德整性的精确代数基石。 -/
theorem trajectory_identity (k n : Nat) :
    2 ^ k * iterT k n = 3 ^ (oddCount k n) * n + correctionTerm k n := by
  induction k with
  | zero =>
    simp [iterT, oddCount, correctionTerm]
  | succ k ih =>
    rw [iterT_succ_right]
    have hstep := step_identity (iterT k n)
    have hpow2 : 2 ^ (k + 1) * T (iterT k n) = 2 ^ k * (2 * T (iterT k n)) := by
      rw [Nat.pow_succ]
      rw [Nat.mul_assoc]
    rw [hpow2, hstep]
    unfold oddCount correctionTerm
    by_cases hp : parity k n = 0
    · have hmod : iterT k n % 2 = 0 := hp
      simp [hp, hmod]
      exact ih
    · have hmod : iterT k n % 2 = 1 := by
        unfold parity at hp
        omega
      have hp1 : parity k n = 1 := hmod
      simp [hp, hp1, hmod, Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      have h3 : 2 ^ k * (3 * iterT k n) = 3 * (2 ^ k * iterT k n) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 3, Nat.mul_assoc]
      rw [h3, ih, Nat.mul_add]
      have hcomm : 3 * (3 ^ oddCount k n * n) = 3 ^ oddCount k n * (3 * n) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ oddCount k n), Nat.mul_assoc]
      rw [hcomm, Nat.add_assoc]

/-- 候选工具 III 桥接定义：在正整数上的 T-不变谓词。 -/
def IsTInvariant (P : Nat → Prop) : Prop :=
  ∀ n : Nat, 1 ≤ n → (P (T n) ↔ P n)

/-- 不变谓词的奇偶耦合方程刻画（对应生成函数泛函方程的系数条件）。 -/
theorem isTInvariant_iff_coupled (P : Nat → Prop) :
    IsTInvariant P ↔
      (∀ m : Nat, 1 ≤ m → (P (2 * m) ↔ P m)) ∧
      (∀ m : Nat, P (2 * m + 1) ↔ P (3 * m + 2)) := by
  constructor
  · intro h
    constructor
    · intro m hm
      have h2m : 1 ≤ 2 * m := by omega
      have := h (2 * m) h2m
      rw [T_even] at this
      exact this.symm
    · intro m
      have h2m1 : 1 ≤ 2 * m + 1 := by omega
      have := h (2 * m + 1) h2m1
      rw [T_odd] at this
      exact this.symm
  · rintro ⟨heven, hodd⟩ n hn
    by_cases hpar : n % 2 = 0
    · have hdecomp : n = 2 * (n / 2) := by omega
      have hm : 1 ≤ n / 2 := by omega
      rw [hdecomp, T_even]
      exact (heven (n / 2) hm).symm
    · have hdecomp : n = 2 * (n / 2) + 1 := by omega
      rw [hdecomp, T_odd]
      exact (hodd (n / 2)).symm

/-- 等价重述（算子核一维性 / 唯一连通分支）：
    考拉兹猜想 ⇔ 任意正整数上的 T-不变谓词必为常数。 -/
theorem collatz_iff_unique_invariant :
    CollatzConjecture ↔
      ∀ P : Nat → Prop, IsTInvariant P → ∀ n : Nat, 1 ≤ n → (P n ↔ P 1) := by
  constructor
  · intro hcol P hinv n hn
    obtain ⟨k, hk⟩ := hcol n hn
    have hiter : ∀ j x, 1 ≤ x → (P (iterT j x) ↔ P x) := by
      intro j
      induction j with
      | zero =>
        intro x _
        rfl
      | succ j ih =>
        intro x hx
        rw [iterT]
        exact (ih (T x) (T_pos hx)).trans (hinv x hx)
    have hEq := hiter k n hn
    rw [hk] at hEq
    exact hEq.symm
  · intro huniq n hn
    let ReachOne : Nat → Prop := fun x => ∃ k : Nat, iterT k x = 1
    have hinv : IsTInvariant ReachOne := by
      intro x hx
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, hk⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero =>
          simp [iterT] at hk
          subst hk
          refine ⟨1, ?_⟩
          simp [iterT, T_one, T_two]
        | succ k' =>
          exact ⟨k', hk⟩
    have h1 : ReachOne 1 := ⟨0, rfl⟩
    exact (huniq ReachOne hinv n hn).mpr h1

end CollatzResearch
