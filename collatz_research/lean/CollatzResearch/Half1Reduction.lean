import CollatzResearch.Core
import CollatzResearch.HalfDecomposition

namespace CollatzResearch

/-!
# 半壁 I 主归约定理：从“无发散轨道”归约至有限 2-adic 集合 E_K 的多项式最小元素下界

本模块在纯 Lean 4 内核中（零 Mathlib、零实数库、零 `sorry`）严格证明：
1. `bounded_iff_evPer_orbit`：轨道有界 ⇔ 轨道最终周期（内置纯自然数鸽巢原理）。
2. `unbounded_diverges_to_inf`：任何非最终周期轨道必趋于 +∞（不可能有有限下极限）。
3. `exists_tail_minimum_ge`：任何发散轨道都包含任意大的“尾极小值” n_* ≥ M，
   满足 ∀ k ≥ 1, n_* < T^k(n_*)。
4. `divergent_tail_growth_bound`：对任意尾极小值 n_*，精确满足
     ∀ k ≥ 1, 2^k * n_*^(S_k(n_*)) < (3 * n_* + 1)^(S_k(n_*))。
5. `bernoulli_nat_upper`：纯自然数 Bernoulli 上界
     ∀ S ≤ 3 * n, (3 * n + 1)^S * (3 * n - S) ≤ 3^S * n^S * (3 * n)。
6. `iterT_add_pow2` & `inEK_add_pow2`：T^k(n + 2^k) = T^k(n) + 3^(S_k(n))，
   从而 E_K := {n : ∀ 1 ≤ k ≤ K, 2^k < 3^(S_k(n))} 精确按模 2^K 周期。
7. `half1_of_log23_and_poly_min_EK`（**半壁 I 强充分条件定理 —— 注意非等价归约！**）：
   结合两条对数的线性形式下界（G. Rhin 1987, Progr. Math. 71, p. 160；Simons–de Weger 2005
   Lemma 5 引用 Λ > exp(-13.3 * (0.46057 + log S))，给出 A = 14, C₁ = 458；注：此前注释误写为
   "Baker 1966 / Rhin 1987 已证 A = 8"，已审计修正）与**未证强猜想**
   `PolyMinEKGrowth A`（∃ K₀, ∀ K ≥ K₀, min(E_K) > (K+1)^(A+2)，对 A = 14 即 (K+1)^16），
   可推出半壁 I（无发散轨道）。
   **防乞题警示（见 `cycle_min_le_of_log23_and_poly_min_EK`）**：`PolyMinEKGrowth A` 是
   **严格强于半壁 I 的定量停时猜想**——在可计算范围 K ≤ 172 内尚未出现正支持（如 K = 80 时
   min(E_80) = 703 ≪ 81^16），甚至全考拉兹猜想本身也未必蕴含它，且联立 Rhin 界会
   **同时统一界住一切非平凡循环的极小元素**！绝不可将其误述为"温和假设"或"半壁 I 的等价归约"。
8. `min_E7_eq_27`：内核实证 27 ∈ E_7 且 ∀ 1 ≤ n < 27, n ∉ E_7（Round 4 `decide` 有限核验；
   Round 21 `inEK_ge7_min_ge_27` 已改用模 32 代数筛 + 单点 7, 15 替代 `List.range`）。
-/

/-- 轨道有界定义。 -/
def BoundedOrbit (n : Nat) : Prop :=
  ∃ B : Nat, ∀ k : Nat, iterT k n ≤ B

private theorem iterT_add' (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih =>
    rw [Nat.succ_add, iterT, iterT, ih]

/-- 纯 Lean 4 自然数良序原理（不依赖 Mathlib 的 Nat.find）。 -/
private theorem nat_exists_least (P : Nat → Prop) (hEx : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨N, hN⟩ := hEx
  induction N using Nat.strongRecOn with
  | ind N ih =>
    cases Classical.em (∃ m, m < N ∧ P m) with
    | inl hlt =>
      rcases hlt with ⟨m, hm, hPm⟩
      exact ih m hm hPm
    | inr hnone =>
      exact ⟨N, hN, fun m hm hPm => hnone ⟨m, hm, hPm⟩⟩

/-- 纯自然数鸽巢原理：若 f : Nat → Nat 满足 ∀ i ≤ M, f i < M，
    则存在 0 ≤ i < j ≤ M 使得 f i = f j。 -/
private theorem pigeonhole_nat (M : Nat) :
    ∀ f : Nat → Nat, (∀ i, i ≤ M → f i < M) →
      ∃ i j, i < j ∧ j ≤ M ∧ f i = f j := by
  induction M with
  | zero =>
    intro f hf
    have := hf 0 (Nat.le_refl 0)
    omega
  | succ M ih =>
    intro f hf
    -- 检查在 0..M+1 中有多少个位置取值等于 M
    -- 若存在两个位置 i < j 取值均为 M，则直接完成；
    -- 否则至多 1 个位置取值为 M，将其跳过即压回 [0..M] 映入 [0..M-1]！
    by_cases hhit : ∃ a, a ≤ M + 1 ∧ f a = M
    · rcases hhit with ⟨a, ha_le, hfa⟩
      by_cases hhit2 : ∃ b, b ≤ M + 1 ∧ b ≠ a ∧ f b = M
      · rcases hhit2 with ⟨b, hb_le, hne, hfb⟩
        by_cases hlt : a < b
        · exact ⟨a, b, hlt, hb_le, by rw [hfa, hfb]⟩
        · exact ⟨b, a, by omega, ha_le, by rw [hfb, hfa]⟩
      · -- 唯一取值 M 的位置是 a；定义 g(i) = f(i) (i < a) 或 f(i+1) (i ≥ a)
        let g : Nat → Nat := fun i => if i < a then f i else f (i + 1)
        have hg : ∀ i, i ≤ M → g i < M := by
          intro i hi
          simp only [g]
          by_cases hia : i < a
          · simp only [hia, ite_true]
            have hlt := hf i (by omega)
            have hne : f i ≠ M := fun heq => hhit2 ⟨i, by omega, by omega, heq⟩
            omega
          · simp only [hia, ite_false]
            have hlt := hf (i + 1) (by omega)
            have hne : f (i + 1) ≠ M := fun heq => hhit2 ⟨i + 1, by omega, by omega, heq⟩
            omega
        obtain ⟨i, j, hij, hj_le, hgeq⟩ := ih g hg
        let pi := if i < a then i else i + 1
        let pj := if j < a then j else j + 1
        refine ⟨pi, pj, ?_, ?_, ?_⟩
        · simp only [pi, pj]
          split <;> split <;> omega
        · simp only [pj]
          split <;> omega
        · simp only [pi, pj]
          by_cases hia : i < a <;> by_cases hja : j < a <;>
            simp [g, hia, hja] at hgeq ⊢ <;> exact hgeq
    · -- 没有任何位置取值为 M，直接对前 M+1 项应用归纳假设
      have hf' : ∀ i, i ≤ M → f i < M := by
        intro i hi
        have hlt := hf i (by omega)
        have hne : f i ≠ M := fun heq => hhit ⟨i, by omega, heq⟩
        omega
      obtain ⟨i, j, hij, hj_le, heq⟩ := ih f hf'
      exact ⟨i, j, hij, by omega, heq⟩

/-- 1. 轨道有界 ⇔ 轨道最终周期。 -/
theorem bounded_iff_evPer_orbit (n : Nat) :
    BoundedOrbit n ↔ EventuallyPeriodicOrbit n := by
  constructor
  · rintro ⟨B, hB⟩
    have hf : ∀ i, i ≤ B + 1 → iterT i n < B + 1 := fun i _ => Nat.lt_succ_of_le (hB i)
    obtain ⟨i, j, hij, _, heq⟩ := pigeonhole_nat (B + 1) (fun k => iterT k n) hf
    refine ⟨i, j - i, by omega, ?_⟩
    have hadd : i + (j - i) = j := by omega
    rw [hadd]
    exact heq.symm
  · rintro ⟨N, p, hp, hper⟩
    -- 周期轨道只访问前 N + p 个值
    have hmax : ∀ L : Nat, ∃ B : Nat, ∀ k, k < L → iterT k n ≤ B := by
      intro L
      induction L with
      | zero => exact ⟨0, fun _ h => by omega⟩
      | succ L ih =>
        obtain ⟨B, hB⟩ := ih
        refine ⟨max B (iterT L n), fun k hk => ?_⟩
        by_cases hEq : k = L
        · subst hEq; exact Nat.le_max_right _ _
        · exact Nat.le_trans (hB k (by omega)) (Nat.le_max_left _ _)
    obtain ⟨B, hB⟩ := hmax (N + p)
    refine ⟨B, fun k => ?_⟩
    by_cases hk : k < N + p
    · exact hB k hk
    · -- 将 k 沿周期 p 折回 [N, N + p)
      have hfold : ∀ q r, iterT (N + q * p + r) n = iterT (N + r) n := by
        intro q
        induction q with
        | zero => intro r; simp
        | succ q ih =>
          intro r
          have h1 : N + (q + 1) * p + r = (N + p) + (q * p + r) := by
            rw [Nat.succ_mul]; omega
          have h2 : N + q * p + r = N + (q * p + r) := by omega
          rw [h1, iterT_add', hper, ← iterT_add', ← h2]
          exact ih r
      let d := k - N
      have hk_eq : k = N + (d / p) * p + (d % p) := by
        have hdiv : d = (d / p) * p + d % p := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod d p).symm
        omega
      rw [hk_eq, hfold]
      have hmod : d % p < p := Nat.mod_lt d (by omega)
      exact hB (N + d % p) (by omega)

/-- 2. 无界（非最终周期）轨道必严格发散至 +∞（无有限下极限）。 -/
theorem unbounded_diverges_to_inf {n : Nat} (hno : ¬ EventuallyPeriodicOrbit n) :
    ∀ M : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k → M ≤ iterT k n := by
  intro M
  apply Classical.byContradiction
  intro hnot
  have hstep : ∀ K : Nat, ∃ k : Nat, K ≤ k ∧ iterT k n < M := by
    intro K
    apply Classical.byContradiction
    intro hall
    apply hnot
    refine ⟨K, fun k hk => ?_⟩
    apply Classical.byContradiction
    intro hlt
    exact hall ⟨k, hk, by omega⟩
  let nextIdx : Nat → Nat := fun K => Classical.choose (hstep K)
  have hnext_ge : ∀ K, K ≤ nextIdx K := fun K => (Classical.choose_spec (hstep K)).1
  have hnext_lt : ∀ K, iterT (nextIdx K) n < M := fun K => (Classical.choose_spec (hstep K)).2
  let seq : Nat → Nat := Nat.rec (nextIdx 0) (fun _ acc => nextIdx (acc + 1))
  have hseq_mono : ∀ i j, i < j → seq i < seq j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      have hstep_gt : seq j < seq (j + 1) := by
        have := hnext_ge (seq j + 1)
        change seq j < nextIdx (seq j + 1)
        omega
      by_cases hEq : i = j
      · subst hEq; exact hstep_gt
      · exact Nat.lt_trans (ih (by omega)) hstep_gt
  have hseq_lt : ∀ i, i ≤ M → iterT (seq i) n < M := by
    intro i _
    cases i with
    | zero => exact hnext_lt 0
    | succ i => exact hnext_lt (seq i + 1)
  obtain ⟨i, j, hij, _, heq⟩ := pigeonhole_nat M (fun i => iterT (seq i) n) hseq_lt
  have hlt_idx : seq i < seq j := hseq_mono i j hij
  apply hno
  refine ⟨seq i, seq j - seq i, by omega, ?_⟩
  have hadd : seq i + (seq j - seq i) = seq j := by omega
  rw [hadd]
  exact heq.symm

/-- 3. 尾极小值存在定理：任何发散轨道包含任意大的尾极小值 n_* ≥ M，
    满足 ∀ k ≥ 1, n_* < T^k(n_*)。 -/
theorem exists_tail_minimum_ge {n : Nat} (hno : ¬ EventuallyPeriodicOrbit n) (M : Nat) :
    ∃ n₀ : Nat, M ≤ n₀ ∧ ∀ k : Nat, 1 ≤ k → n₀ < iterT k n₀ := by
  obtain ⟨K, hK⟩ := unbounded_diverges_to_inf hno M
  let InTail : Nat → Prop := fun v => ∃ k : Nat, K ≤ k ∧ iterT k n = v
  have hEx : ∃ v, InTail v := ⟨iterT K n, K, Nat.le_refl K, rfl⟩
  obtain ⟨n₀, ⟨k₀, hk₀_ge, hk₀_eq⟩, hleast⟩ := nat_exists_least InTail hEx
  refine ⟨n₀, ?_, ?_⟩
  · rw [← hk₀_eq]
    exact hK k₀ hk₀_ge
  · intro j hj
    have hj_in : InTail (iterT j n₀) := by
      refine ⟨k₀ + j, by omega, ?_⟩
      rw [iterT_add', hk₀_eq]
    have hle : n₀ ≤ iterT j n₀ := by
      apply Classical.byContradiction
      intro hlt
      exact hleast (iterT j n₀) (by omega) hj_in
    by_cases heq : n₀ = iterT j n₀
    · exfalso
      apply hno
      refine ⟨k₀, j, hj, ?_⟩
      rw [iterT_add', hk₀_eq]
      exact heq.symm
    · omega

/-- 4. 尾极小值精确乘法增长界：
    若 n ≥ 1 且 ∀ k ≥ 1, n < T^k(n)，则 ∀ k ≥ 1, 2^k * n^(S_k(n)) < (3*n + 1)^(S_k(n))。 -/
private theorem tail_step_prod_le {n : Nat} (hge : ∀ j : Nat, n ≤ iterT j n) (k : Nat) :
    2 ^ k * n ^ (oddCount k n) * iterT k n ≤ (3 * n + 1) ^ (oddCount k n) * n := by
  induction k with
  | zero =>
    simp [iterT, oddCount]
  | succ k ih =>
    rw [iterT_succ_right]
    have hstep := step_identity (iterT k n)
    unfold oddCount
    by_cases hp : parity k n = 0
    · have hmod : iterT k n % 2 = 0 := hp
      simp only [hp, Nat.add_zero]
      simp only [hmod, Nat.pow_zero, Nat.one_mul, Nat.add_zero] at hstep
      have hL : 2 ^ (k + 1) * n ^ oddCount k n * T (iterT k n) =
          2 ^ k * n ^ oddCount k n * (2 * T (iterT k n)) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [hL, hstep]
      exact ih
    · have hp1 : parity k n = 1 := by unfold parity at hp ⊢; omega
      have hmod : iterT k n % 2 = 1 := hp1
      simp only [hp1]
      simp only [hmod, Nat.pow_one] at hstep
      have hxk : n ≤ iterT k n := hge k
      have hlin : n * (3 * iterT k n + 1) ≤ (3 * n + 1) * iterT k n := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        have hcomm : n * (3 * iterT k n) = 3 * n * iterT k n := by ac_rfl
        rw [hcomm]
        omega
      have hL : 2 ^ (k + 1) * n ^ (oddCount k n + 1) * T (iterT k n) =
          (2 ^ k * n ^ oddCount k n) * (n * (2 * T (iterT k n))) := by
        rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
      rw [hL, hstep]
      have h1 : (2 ^ k * n ^ oddCount k n) * (n * (3 * iterT k n + 1)) ≤
          (2 ^ k * n ^ oddCount k n) * ((3 * n + 1) * iterT k n) :=
        Nat.mul_le_mul_left _ hlin
      have h2 : (2 ^ k * n ^ oddCount k n) * ((3 * n + 1) * iterT k n) =
          (3 * n + 1) * (2 ^ k * n ^ oddCount k n * iterT k n) := by ac_rfl
      have h3 : (3 * n + 1) * (2 ^ k * n ^ oddCount k n * iterT k n) ≤
          (3 * n + 1) * ((3 * n + 1) ^ oddCount k n * n) :=
        Nat.mul_le_mul_left _ ih
      have h4 : (3 * n + 1) * ((3 * n + 1) ^ oddCount k n * n) =
          (3 * n + 1) ^ (oddCount k n + 1) * n := by
        rw [Nat.pow_succ]; ac_rfl
      exact Nat.le_trans h1 (by rw [h2]; exact Nat.le_trans h3 (by rw [h4]; exact Nat.le_refl _))

theorem divergent_tail_growth_bound {n : Nat} (hn : 1 ≤ n)
    (hmin : ∀ k : Nat, 1 ≤ k → n < iterT k n) :
    ∀ k : Nat, 1 ≤ k → 2 ^ k * n ^ (oddCount k n) < (3 * n + 1) ^ (oddCount k n) := by
  intro k hk
  have hge : ∀ j : Nat, n ≤ iterT j n := by
    intro j
    cases j with
    | zero => exact Nat.le_refl n
    | succ j => exact Nat.le_of_lt (hmin (j + 1) (by omega))
  have hprod := tail_step_prod_le hge k
  have hpos : 0 < 2 ^ k * n ^ oddCount k n :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  have hstrict : 2 ^ k * n ^ oddCount k n * n < 2 ^ k * n ^ oddCount k n * iterT k n :=
    Nat.mul_lt_mul_of_pos_left (hmin k hk) hpos
  have hlt : 2 ^ k * n ^ oddCount k n * n < (3 * n + 1) ^ oddCount k n * n :=
    Nat.lt_of_lt_of_le hstrict hprod
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- 5. 纯自然数精确 Bernoulli 上界：
    对任意 S ≤ 3 * n，有 (3 * n + 1)^S * (3 * n - S) ≤ 3^S * n^S * (3 * n)。 -/
theorem bernoulli_nat_upper (n : Nat) :
    ∀ S : Nat, S ≤ 3 * n →
      (3 * n + 1) ^ S * (3 * n - S) ≤ 3 ^ S * n ^ S * (3 * n) := by
  intro S
  induction S with
  | zero =>
    intro _
    simp
  | succ S ih =>
    intro hle
    have hih := ih (by omega)
    have hquad : (3 * n + 1) * (3 * n - (S + 1)) ≤ 3 * n * (3 * n - S) := by
      have hsub : 3 * n - S = (3 * n - (S + 1)) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    have h1 : (3 * n + 1) ^ (S + 1) * (3 * n - (S + 1)) =
        (3 * n + 1) ^ S * ((3 * n + 1) * (3 * n - (S + 1))) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [h1]
    have h2 : (3 * n + 1) ^ S * ((3 * n + 1) * (3 * n - (S + 1))) ≤
        (3 * n + 1) ^ S * (3 * n * (3 * n - S)) :=
      Nat.mul_le_mul_left _ hquad
    have h3 : (3 * n + 1) ^ S * (3 * n * (3 * n - S)) =
        (3 * n) * ((3 * n + 1) ^ S * (3 * n - S)) := by ac_rfl
    have h4 : (3 * n) * ((3 * n + 1) ^ S * (3 * n - S)) ≤
        (3 * n) * (3 ^ S * n ^ S * (3 * n)) :=
      Nat.mul_le_mul_left _ hih
    have h5 : (3 * n) * (3 ^ S * n ^ S * (3 * n)) =
        3 ^ (S + 1) * n ^ (S + 1) * (3 * n) := by
      rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
    exact Nat.le_trans h2 (by rw [h3]; exact Nat.le_trans h4 (by rw [h5]; exact Nat.le_refl _))

/-- 6. 2-adic 存活集合 E_K：前 K 步全程满足 2^k < 3^(S_k(n))。 -/
def InEK (K n : Nat) : Prop :=
  ∀ k : Nat, 1 ≤ k → k ≤ K → 2 ^ k < 3 ^ (oddCount k n)

/-- 精确 2-adic 倍移抬升恒等式：T^d(x + m * 2^d) = T^d(x) + m * 3^(S_d(x))，
    且前 d 步奇偶位完全一致。 -/
theorem iterT_add_mul_pow2 (d : Nat) :
    ∀ (m x : Nat),
      (∀ j, j < d → parity j (x + m * 2 ^ d) = parity j x) ∧
      iterT d (x + m * 2 ^ d) = iterT d x + m * 3 ^ (oddCount d x) := by
  induction d with
  | zero =>
    intro m x
    exact ⟨fun _ hj => by omega, by simp [iterT, oddCount]⟩
  | succ d ihd =>
    intro m x
    have h2 : m * 2 ^ (d + 1) = 2 * (m * 2 ^ d) := by
      rw [Nat.pow_succ]; ac_rfl
    have hmod : (x + m * 2 ^ (d + 1)) % 2 = x % 2 := by
      rw [h2]; omega
    have hTstep : T (x + m * 2 ^ (d + 1)) = T x + (m * 3 ^ (x % 2)) * 2 ^ d := by
      unfold T
      rw [hmod]
      by_cases hx : x % 2 = 0
      · simp only [hx, ite_true, Nat.pow_zero, Nat.mul_one]
        rw [h2]; omega
      · have hx1 : x % 2 = 1 := by omega
        simp only [hx, ite_false]
        rw [hx1, Nat.pow_one]
        have h3 : 3 * (x + m * 2 ^ (d + 1)) + 1 = (3 * x + 1) + 2 * (m * 3 * 2 ^ d) := by
          rw [h2, Nat.mul_add]
          have : 3 * (2 * (m * 2 ^ d)) = 2 * (m * 3 * 2 ^ d) := by ac_rfl
          rw [this]; omega
        rw [h3]; omega
    have htail := ihd (m * 3 ^ (x % 2)) (T x)
    have hodd_shift : oddCount (d + 1) x = x % 2 + oddCount d (T x) := by
      clear htail hTstep hmod h2 ihd
      induction d generalizing x with
      | zero => simp [oddCount, parity, iterT]
      | succ d ihs =>
        have hpar_shift : parity (d + 1) x = parity d (T x) := rfl
        unfold oddCount
        rw [ihs x, hpar_shift, Nat.add_assoc]
    constructor
    · intro j hj
      cases j with
      | zero => exact hmod
      | succ j' =>
        have hp1 : parity (j' + 1) (x + m * 2 ^ (d + 1)) = parity j' (T (x + m * 2 ^ (d + 1))) := rfl
        have hp2 : parity (j' + 1) x = parity j' (T x) := rfl
        rw [hp1, hp2, hTstep]
        exact htail.1 j' (by omega)
    · rw [iterT, hTstep, htail.2, iterT, hodd_shift, Nat.pow_add]
      have : m * 3 ^ (x % 2) * 3 ^ oddCount d (T x) = m * (3 ^ (x % 2) * 3 ^ oddCount d (T x)) := by ac_rfl
      rw [this]

/-- 精确 2-adic 抬升恒等式（m = 1 特例）：T^k(n + 2^k) = T^k(n) + 3^(S_k(n))。 -/
theorem iterT_add_pow2 (k n : Nat) :
    (∀ j, j < k → parity j (n + 2 ^ k) = parity j n) ∧
    iterT k (n + 2 ^ k) = iterT k n + 3 ^ (oddCount k n) := by
  simpa [Nat.one_mul] using iterT_add_mul_pow2 k 1 n

/-- E_K 精确按模 2^K 周期：n + 2^K ∈ E_K ⇔ n ∈ E_K。 -/
theorem inEK_add_pow2 (K n : Nat) : InEK K (n + 2 ^ K) ↔ InEK K n := by
  have hpar := (iterT_add_pow2 K n).1
  have hS : ∀ k, k ≤ K → oddCount k (n + 2 ^ K) = oddCount k n := by
    intro k hk
    exact (oddCount_and_correction_eq_of_parity_eq k (n + 2 ^ K) n (fun j hj => hpar j (by omega))).1
  constructor
  · intro h k hk1 hkK
    have := h k hk1 hkK
    rwa [hS k hkK] at this
  · intro h k hk1 hkK
    rw [hS k hkK]
    exact h k hk1 hkK

/-- 7. 两条对数的有效线性形式多项式下界（外挂条件，未在 Lean 内核内从头证明）：
    由 G. Rhin (1987, Progr. Math. 71, p. 160；Simons–de Weger 2005 Lemma 5 逐字引用)
    已严谨证明 Λ = k·log 2 - S·log 3 > exp(-13.3 * (0.46057 + log S)) ≥ 1 / (458 * k^14)，
    配合 e^Λ - 1 > Λ 对一切 k ≥ 2, S ≥ 1, 3^S < 2^k 成立，故可严谨取 `A = 14, C₁ = 458`
    （保守形式 `C₁ = 916`）。
    **勘误**：此前误标为 "Baker 1966 / Rhin 1987 已证 A = 8"——Baker / LMN 给出的是
    exp(-C (log k)^2) 而非多项式 k^(-A)，Rhin 的 8.616 / 7.616 属 μ(log 3) 或大 H 渐近界，
    不可替代有效全范围指数 13.3（A = 14）。 -/
def Log23IrrationalityMeasure (A C₁ : Nat) : Prop :=
  1 ≤ C₁ ∧ ∀ k S : Nat, 2 ≤ k → 1 ≤ S → 3 ^ S < 2 ^ k →
    3 ^ S ≤ C₁ * k ^ A * (2 ^ k - 3 ^ S)

/-- 8. E_K 最小元素的多项式下界假设（`[CONJECTURE]` — **强充分条件，绝非温和假设！**）：
    等价于对一切 n ≥ 1 假定系数停时满足统一幂律上界 τ(n) ≤ max(K₀, n^(1/(A+2)))。
    **防乞题说明**：
    (1) 在全部可计算范围 K ≤ 172 内被数据反向压制（K=80 时 min(E_80) = 703，而 81^16 ≈ 3.4e30）；
    (2) 全考拉兹猜想本身仅蕴含 min(E_K) → ∞，并不自动蕴含本多项式速率；
    (3) 见下方 `cycle_min_le_of_log23_and_poly_min_EK`：联立 Rhin 界后本假设同时界死一切非平凡循环。 -/
def PolyMinEKGrowth (A : Nat) : Prop :=
  ∃ K₀ : Nat, ∀ K n : Nat, K₀ ≤ K → 1 ≤ n → InEK K n → (K + 1) ^ (A + 2) < n

private theorem pow3_odd (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem nat_le_self_pow (a : Nat) : ∀ b : Nat, 1 ≤ b → a ≤ a ^ b := by
  intro b hb
  cases b with
  | zero => omega
  | succ b' =>
    induction b' with
    | zero => simp
    | succ b'' ih =>
      rw [Nat.pow_succ]
      cases a with
      | zero => simp
      | succ a' =>
        have hpos : 1 ≤ a' + 1 := by omega
        have h1 : (a' + 1) ^ (b'' + 1) * 1 ≤ (a' + 1) ^ (b'' + 1) * (a' + 1) :=
          Nat.mul_le_mul_left _ hpos
        omega

/-- 9. **半壁 I 强充分条件定理（条件推论，非等价归约）**：
    给定 `Log23IrrationalityMeasure A C₁`（Rhin 1987 已严谨证出 `A = 14, C₁ = 458`）以及
    未证强猜想 `PolyMinEKGrowth A`（对 `A = 14` 即 `min(E_K) > (K + 1)^16`），
    可推出半壁 I（所有正整数轨道均最终周期，无发散轨道）。
    注意：下方的 `cycle_min_le_of_log23_and_poly_min_EK` 证明同一组假设实际上还同时给出了
    一切非平凡循环极小元素的统一上界，因此本定理只是单向充分条件，不可误作"温和归约"。 -/
theorem half1_of_log23_and_poly_min_EK {A C₁ : Nat}
    (hBaker : Log23IrrationalityMeasure A C₁)
    (hPoly : PolyMinEKGrowth A) :
    ∀ n : Nat, 1 ≤ n → EventuallyPeriodicParity n := by
  rcases hBaker with ⟨_, hBakerBound⟩
  rcases hPoly with ⟨K₀, hPolyBound⟩
  intro n _
  rw [evPer_parity_iff_evPer_orbit]
  apply Classical.byContradiction
  intro hno
  let K₁ := max (max K₀ C₁) 2
  let M := K₁ ^ (A + 2) + 1
  obtain ⟨n₀, hn₀_ge, hn₀_min⟩ := exists_tail_minimum_ge hno M
  have hn₀_pos : 1 ≤ n₀ := by omega
  -- 寻找最小 K 使 n₀ < (K + 1)^(A + 2)，从而精确有 K^(A+2) ≤ n₀ < (K + 1)^(A+2)
  have hExK : ∃ m : Nat, n₀ < (m + 1) ^ (A + 2) := by
    refine ⟨n₀, ?_⟩
    have hle1 : n₀ + 1 ≤ (n₀ + 1) ^ (A + 2) :=
      nat_le_self_pow (n₀ + 1) (A + 2) (by omega)
    omega
  obtain ⟨K, hK_upper, hK_least⟩ := nat_exists_least (fun m => n₀ < (m + 1) ^ (A + 2)) hExK
  have hK_lower : K ^ (A + 2) ≤ n₀ := by
    cases K with
    | zero =>
      rw [Nat.zero_pow (by omega : 0 < A + 2)]
      exact Nat.zero_le n₀
    | succ K' =>
      have hnot := hK_least K' (by omega)
      omega
  have hK_ge_K1 : K₁ ≤ K := by
    apply Classical.byContradiction
    intro hlt
    have hle_succ : K + 1 ≤ K₁ := by omega
    have hpow : (K + 1) ^ (A + 2) ≤ K₁ ^ (A + 2) := Nat.pow_le_pow_left hle_succ (A + 2)
    omega
  have hK_ge_K0 : K₀ ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_left K₀ C₁) (Nat.le_max_left _ 2)) hK_ge_K1
  have hK_ge_C1 : C₁ ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_right K₀ C₁) (Nat.le_max_left _ 2)) hK_ge_K1
  have hK_le_n0 : K ≤ n₀ :=
    Nat.le_trans (nat_le_self_pow K (A + 2) (by omega)) hK_lower
  -- 证明 n₀ ∈ E_K
  have hn0_in_EK : InEK K n₀ := by
    intro k hk1 hkK
    apply Classical.byContradiction
    intro hnot_lt
    let S := oddCount k n₀
    have hnot_lt_S : ¬ 2 ^ k < 3 ^ S := hnot_lt
    have hS_le_k : S ≤ k := by
      clear hnot_lt hnot_lt_S hkK hk1
      change oddCount k n₀ ≤ k
      induction k with
      | zero => simp [oddCount]
      | succ k ih =>
        unfold oddCount parity
        have : iterT k n₀ % 2 ≤ 1 := by omega
        omega
    have hS_le_K : S ≤ K := Nat.le_trans hS_le_k hkK
    have hS_le_n0 : S ≤ n₀ := Nat.le_trans hS_le_K hK_le_n0
    have hgrowth := divergent_tail_growth_bound hn₀_pos hn₀_min k hk1
    change 2 ^ k * n₀ ^ S < (3 * n₀ + 1) ^ S at hgrowth
    have hS_pos : 1 ≤ S := by
      apply Classical.byContradiction
      intro h0
      have hS0 : S = 0 := by omega
      rw [hS0, Nat.pow_zero, Nat.pow_zero, Nat.mul_one] at hgrowth
      have h2k : 2 ≤ 2 ^ k := by
        have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
        simpa using this
      omega
    have hk_ge2 : 2 ≤ k := by
      apply Classical.byContradiction
      intro hlt2
      have hk_eq1 : k = 1 := by omega
      have h2k_eq2 : 2 ^ k = 2 := by rw [hk_eq1]
      have h3S : 3 ≤ 3 ^ S := by
        have : 3 ^ 1 ≤ 3 ^ S := Nat.pow_le_pow_right (by decide) hS_pos
        simpa using this
      omega
    have hstrict_3S_lt_2k : 3 ^ S < 2 ^ k := by
      have h3odd := pow3_odd S
      have h2even : 2 ^ k % 2 = 0 := by
        have : k = (k - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      omega
    have hbern := bernoulli_nat_upper n₀ S (by omega)
    have hpos_sub : 0 < 3 * n₀ - S := by omega
    have hmul_lt : 2 ^ k * n₀ ^ S * (3 * n₀ - S) < (3 * n₀ + 1) ^ S * (3 * n₀ - S) :=
      Nat.mul_lt_mul_of_pos_right hgrowth hpos_sub
    have hcomb : 2 ^ k * n₀ ^ S * (3 * n₀ - S) < 3 ^ S * n₀ ^ S * (3 * n₀) :=
      Nat.lt_of_lt_of_le hmul_lt hbern
    have hL_re : 2 ^ k * n₀ ^ S * (3 * n₀ - S) = (2 ^ k * (3 * n₀ - S)) * n₀ ^ S := by ac_rfl
    have hR_re : 3 ^ S * n₀ ^ S * (3 * n₀) = (3 ^ S * (3 * n₀)) * n₀ ^ S := by ac_rfl
    rw [hL_re, hR_re] at hcomb
    have hmain : 2 ^ k * (3 * n₀ - S) < 3 ^ S * (3 * n₀) :=
      Nat.lt_of_mul_lt_mul_right hcomb
    -- 推导 2 * 2^k < 3 * 3^S
    have h2n_le : 2 * n₀ ≤ 3 * n₀ - S := by omega
    have h2k_2n : 2 ^ k * (2 * n₀) < 3 ^ S * (3 * n₀) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h2n_le) hmain
    have hratio : 2 * 2 ^ k < 3 * 3 ^ S := by
      have h1 : 2 ^ k * (2 * n₀) = (2 * 2 ^ k) * n₀ := by ac_rfl
      have h2 : 3 ^ S * (3 * n₀) = (3 * 3 ^ S) * n₀ := by ac_rfl
      rw [h1, h2] at h2k_2n
      exact Nat.lt_of_mul_lt_mul_right h2k_2n
    -- 推导 3 * n₀ * (2^k - 3^S) < 2^k * S
    have hgap_bound : 3 * n₀ * (2 ^ k - 3 ^ S) < 2 ^ k * S := by
      have hsub_le1 : 2 ^ k * S ≤ 2 ^ k * (3 * n₀) := Nat.mul_le_mul_left _ (by omega)
      have hsub_le2 : 3 * n₀ * 3 ^ S ≤ 3 * n₀ * 2 ^ k := Nat.mul_le_mul_left _ (Nat.le_of_lt hstrict_3S_lt_2k)
      rw [Nat.mul_sub_left_distrib] at hmain ⊢
      have h1 : 2 ^ k * (3 * n₀) = 3 * n₀ * 2 ^ k := by ac_rfl
      have h2 : 3 ^ S * (3 * n₀) = 3 * n₀ * 3 ^ S := by ac_rfl
      rw [h1, h2] at hmain
      omega
    -- 乘以 2 并用 2 * 2^k < 3 * 3^S 得 3 * (2 * n₀ * (2^k - 3^S)) < 3 * (3^S * S)
    have h3mul : 3 * (2 * n₀ * (2 ^ k - 3 ^ S)) < 3 * (3 ^ S * S) := by
      have hmul2 : 2 * (3 * n₀ * (2 ^ k - 3 ^ S)) < 2 * (2 ^ k * S) :=
        Nat.mul_lt_mul_of_pos_left hgap_bound (by decide)
      have h2S : 2 * (2 ^ k * S) < (3 * 3 ^ S) * S := by
        have : 2 * (2 ^ k * S) = (2 * 2 ^ k) * S := by ac_rfl
        rw [this]
        exact Nat.mul_lt_mul_of_pos_right hratio (by omega)
      have hL3 : 2 * (3 * n₀ * (2 ^ k - 3 ^ S)) = 3 * (2 * n₀ * (2 ^ k - 3 ^ S)) := by ac_rfl
      have hR3 : (3 * 3 ^ S) * S = 3 * (3 ^ S * S) := by ac_rfl
      rw [hL3] at hmul2
      rw [hR3] at h2S
      exact Nat.lt_trans hmul2 h2S
    have h2n_gap : 2 * n₀ * (2 ^ k - 3 ^ S) < 3 ^ S * S := Nat.lt_of_mul_lt_mul_left h3mul
    -- 代入 Baker-Rhin 无理测度：3^S ≤ C₁ * k^A * (2^k - 3^S)
    have hBR := hBakerBound k S hk_ge2 hS_pos hstrict_3S_lt_2k
    have hBR_S : 3 ^ S * S ≤ (C₁ * k ^ A * (2 ^ k - 3 ^ S)) * S :=
      Nat.mul_le_mul_right S hBR
    have hlt_BR : 2 * n₀ * (2 ^ k - 3 ^ S) < (C₁ * k ^ A * S) * (2 ^ k - 3 ^ S) := by
      have hre : (C₁ * k ^ A * (2 ^ k - 3 ^ S)) * S = (C₁ * k ^ A * S) * (2 ^ k - 3 ^ S) := by ac_rfl
      rw [← hre]
      exact Nat.lt_of_lt_of_le h2n_gap hBR_S
    have h2n_lt : 2 * n₀ < C₁ * k ^ A * S := Nat.lt_of_mul_lt_mul_right hlt_BR
    -- 由 k ≤ K, S ≤ K, C₁ ≤ K 得 C₁ * k^A * S ≤ K^(A+2) ≤ n₀，矛盾！
    have hkA_le : k ^ A ≤ K ^ A := Nat.pow_le_pow_left hkK A
    have hRHS_le1 : C₁ * k ^ A * S ≤ K * K ^ A * K := by
      have h1 : C₁ * k ^ A ≤ K * K ^ A := Nat.mul_le_mul hK_ge_C1 hkA_le
      exact Nat.mul_le_mul h1 hS_le_K
    have hKpow : K * K ^ A * K = K ^ (A + 2) := by
      rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
    rw [hKpow] at hRHS_le1
    omega
  -- 应用多项式下界得到 (K+1)^(A+2) < n₀，与 hK_upper 矛盾！
  have hcontra := hPolyBound K n₀ hK_ge_K0 hn₀_pos hn0_in_EK
  omega

private theorem le_of_mul_le_mul_right' {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c] at h
  exact Nat.le_of_mul_le_mul_left h hc

/-- 9b. **自审计防乞题定理（暴露 `PolyMinEKGrowth A` 严格过强，同时统辖半壁 II 循环极小值！）**：
    对任意满足 `∀ k, n₀ ≤ iterT k n₀` 的正整数 `n₀`（这**同时包含**一切发散轨道的尾极小值，
    以及**一切正整数纯循环（含全部非平凡循环）的全局极小元素**！），
    只要假定 `Log23IrrationalityMeasure A C₁` 与阈值 `K₀` 下的 `PolyMinEKGrowth A`，
    即自动迫使 `n₀ ≤ (max (max K₀ C₁) 2) ^ (A + 2)`！
    这从 Lean 内核层面严格证实：`PolyMinEKGrowth A` 并非半壁 I 的"温和等价归约"，
    而是同时消除发散轨道并将全部非平凡循环压入有限范围的强定量停时猜想。 -/
theorem cycle_min_le_of_log23_and_poly_min_EK {A C₁ K₀ n₀ : Nat}
    (hBaker : Log23IrrationalityMeasure A C₁)
    (hPoly : ∀ K n : Nat, K₀ ≤ K → 1 ≤ n → InEK K n → (K + 1) ^ (A + 2) < n)
    (hn₀_pos : 1 ≤ n₀)
    (hmin : ∀ k : Nat, n₀ ≤ iterT k n₀) :
    n₀ ≤ (max (max K₀ C₁) 2) ^ (A + 2) := by
  rcases hBaker with ⟨_, hBakerBound⟩
  let K₁ := max (max K₀ C₁) 2
  apply Classical.byContradiction
  intro hnot_le
  have hn₀_ge : K₁ ^ (A + 2) + 1 ≤ n₀ := by dsimp only [K₁]; omega
  have hExK : ∃ m : Nat, n₀ < (m + 1) ^ (A + 2) := by
    refine ⟨n₀, ?_⟩
    have hle1 : n₀ + 1 ≤ (n₀ + 1) ^ (A + 2) :=
      nat_le_self_pow (n₀ + 1) (A + 2) (by omega)
    omega
  obtain ⟨K, hK_upper, hK_least⟩ := nat_exists_least (fun m => n₀ < (m + 1) ^ (A + 2)) hExK
  have hK_lower : K ^ (A + 2) ≤ n₀ := by
    cases K with
    | zero =>
      rw [Nat.zero_pow (by omega : 0 < A + 2)]
      exact Nat.zero_le n₀
    | succ K' =>
      have hnot := hK_least K' (by omega)
      omega
  have hK_ge_K1 : K₁ ≤ K := by
    apply Classical.byContradiction
    intro hlt
    have hle_succ : K + 1 ≤ K₁ := by omega
    have hpow : (K + 1) ^ (A + 2) ≤ K₁ ^ (A + 2) := Nat.pow_le_pow_left hle_succ (A + 2)
    omega
  have hK_ge_K0 : K₀ ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_left K₀ C₁) (Nat.le_max_left _ 2)) hK_ge_K1
  have hK_ge_C1 : C₁ ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_right K₀ C₁) (Nat.le_max_left _ 2)) hK_ge_K1
  have hK_le_n0 : K ≤ n₀ :=
    Nat.le_trans (nat_le_self_pow K (A + 2) (by omega)) hK_lower
  have hn0_in_EK : InEK K n₀ := by
    intro k hk1 hkK
    apply Classical.byContradiction
    intro hnot_lt
    let S := oddCount k n₀
    have hnot_lt_S : ¬ 2 ^ k < 3 ^ S := hnot_lt
    have hS_le_k : S ≤ k := by
      clear hnot_lt hnot_lt_S hkK hk1
      change oddCount k n₀ ≤ k
      induction k with
      | zero => simp [oddCount]
      | succ k ih =>
        unfold oddCount parity
        have : iterT k n₀ % 2 ≤ 1 := by omega
        omega
    have hS_le_K : S ≤ K := Nat.le_trans hS_le_k hkK
    have hS_le_n0 : S ≤ n₀ := Nat.le_trans hS_le_K hK_le_n0
    have hprod := tail_step_prod_le hmin k
    have hgrowth_mul : 2 ^ k * n₀ ^ S * n₀ ≤ (3 * n₀ + 1) ^ S * n₀ :=
      Nat.le_trans (Nat.mul_le_mul_left _ (hmin k)) hprod
    have hgrowth : 2 ^ k * n₀ ^ S ≤ (3 * n₀ + 1) ^ S :=
      le_of_mul_le_mul_right' hgrowth_mul (by omega)
    have hS_pos : 1 ≤ S := by
      apply Classical.byContradiction
      intro h0
      have hS0 : S = 0 := by omega
      rw [hS0, Nat.pow_zero, Nat.pow_zero, Nat.mul_one] at hgrowth
      have h2k : 2 ≤ 2 ^ k := by
        have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
        simpa using this
      omega
    have hk_ge2 : 2 ≤ k := by
      apply Classical.byContradiction
      intro hlt2
      have hk_eq1 : k = 1 := by omega
      have h2k_eq2 : 2 ^ k = 2 := by rw [hk_eq1]
      have h3S : 3 ≤ 3 ^ S := by
        have : 3 ^ 1 ≤ 3 ^ S := Nat.pow_le_pow_right (by decide) hS_pos
        simpa using this
      omega
    have hstrict_3S_lt_2k : 3 ^ S < 2 ^ k := by
      have h3odd := pow3_odd S
      have h2even : 2 ^ k % 2 = 0 := by
        have : k = (k - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      omega
    have hbern := bernoulli_nat_upper n₀ S (by omega)
    have hmul_le : 2 ^ k * n₀ ^ S * (3 * n₀ - S) ≤ (3 * n₀ + 1) ^ S * (3 * n₀ - S) :=
      Nat.mul_le_mul_right _ hgrowth
    have hcomb : 2 ^ k * n₀ ^ S * (3 * n₀ - S) ≤ 3 ^ S * n₀ ^ S * (3 * n₀) :=
      Nat.le_trans hmul_le hbern
    have hL_re : 2 ^ k * n₀ ^ S * (3 * n₀ - S) = (2 ^ k * (3 * n₀ - S)) * n₀ ^ S := by ac_rfl
    have hR_re : 3 ^ S * n₀ ^ S * (3 * n₀) = (3 ^ S * (3 * n₀)) * n₀ ^ S := by ac_rfl
    rw [hL_re, hR_re] at hcomb
    have hmain : 2 ^ k * (3 * n₀ - S) ≤ 3 ^ S * (3 * n₀) :=
      le_of_mul_le_mul_right' hcomb (Nat.pow_pos (by omega))
    have h2n_le : 2 * n₀ ≤ 3 * n₀ - S := by omega
    have h2k_2n : 2 ^ k * (2 * n₀) ≤ 3 ^ S * (3 * n₀) :=
      Nat.le_trans (Nat.mul_le_mul_left _ h2n_le) hmain
    have hratio : 2 * 2 ^ k ≤ 3 * 3 ^ S := by
      have h1 : 2 ^ k * (2 * n₀) = (2 * 2 ^ k) * n₀ := by ac_rfl
      have h2 : 3 ^ S * (3 * n₀) = (3 * 3 ^ S) * n₀ := by ac_rfl
      rw [h1, h2] at h2k_2n
      exact le_of_mul_le_mul_right' h2k_2n (by omega)
    have hgap_bound : 3 * n₀ * (2 ^ k - 3 ^ S) ≤ 2 ^ k * S := by
      have hsub_le1 : 2 ^ k * S ≤ 2 ^ k * (3 * n₀) := Nat.mul_le_mul_left _ (by omega)
      have hsub_le2 : 3 * n₀ * 3 ^ S ≤ 3 * n₀ * 2 ^ k := Nat.mul_le_mul_left _ (Nat.le_of_lt hstrict_3S_lt_2k)
      rw [Nat.mul_sub_left_distrib] at hmain ⊢
      have h1 : 2 ^ k * (3 * n₀) = 3 * n₀ * 2 ^ k := by ac_rfl
      have h2 : 3 ^ S * (3 * n₀) = 3 * n₀ * 3 ^ S := by ac_rfl
      rw [h1, h2] at hmain
      omega
    have h3mul : 3 * (2 * n₀ * (2 ^ k - 3 ^ S)) ≤ 3 * (3 ^ S * S) := by
      have hmul2 : 2 * (3 * n₀ * (2 ^ k - 3 ^ S)) ≤ 2 * (2 ^ k * S) :=
        Nat.mul_le_mul_left 2 hgap_bound
      have h2S : 2 * (2 ^ k * S) ≤ (3 * 3 ^ S) * S := by
        have : 2 * (2 ^ k * S) = (2 * 2 ^ k) * S := by ac_rfl
        rw [this]
        exact Nat.mul_le_mul_right S hratio
      have hL3 : 2 * (3 * n₀ * (2 ^ k - 3 ^ S)) = 3 * (2 * n₀ * (2 ^ k - 3 ^ S)) := by ac_rfl
      have hR3 : (3 * 3 ^ S) * S = 3 * (3 ^ S * S) := by ac_rfl
      rw [hL3] at hmul2
      rw [hR3] at h2S
      exact Nat.le_trans hmul2 h2S
    have h2n_gap : 2 * n₀ * (2 ^ k - 3 ^ S) ≤ 3 ^ S * S :=
      Nat.le_of_mul_le_mul_left h3mul (by decide)
    have hBR := hBakerBound k S hk_ge2 hS_pos hstrict_3S_lt_2k
    have hBR_S : 3 ^ S * S ≤ (C₁ * k ^ A * (2 ^ k - 3 ^ S)) * S :=
      Nat.mul_le_mul_right S hBR
    have hle_BR : 2 * n₀ * (2 ^ k - 3 ^ S) ≤ (C₁ * k ^ A * S) * (2 ^ k - 3 ^ S) := by
      have hre : (C₁ * k ^ A * (2 ^ k - 3 ^ S)) * S = (C₁ * k ^ A * S) * (2 ^ k - 3 ^ S) := by ac_rfl
      rw [← hre]
      exact Nat.le_trans h2n_gap hBR_S
    have h2n_le_RHS : 2 * n₀ ≤ C₁ * k ^ A * S :=
      le_of_mul_le_mul_right' hle_BR (by omega)
    have hkA_le : k ^ A ≤ K ^ A := Nat.pow_le_pow_left hkK A
    have hRHS_le1 : C₁ * k ^ A * S ≤ K * K ^ A * K := by
      have h1 : C₁ * k ^ A ≤ K * K ^ A := Nat.mul_le_mul hK_ge_C1 hkA_le
      exact Nat.mul_le_mul h1 hS_le_K
    have hKpow : K * K ^ A * K = K ^ (A + 2) := by
      rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
    rw [hKpow] at hRHS_le1
    omega
  have hcontra := hPoly K n₀ hK_ge_K0 hn₀_pos hn0_in_EK
  omega

/-- 10. 内核实证：min(E_7) = 27（27 ∈ E_7 且 ∀ 1 ≤ n < 27, n ∉ E_7）。 -/
private def checkEK (K n : Nat) : Bool :=
  (List.range K).all fun j =>
    let k := j + 1
    decide (2 ^ k < 3 ^ oddCount k n)

private theorem checkEK_iff (K n : Nat) : checkEK K n = true ↔ InEK K n := by
  unfold checkEK InEK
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

theorem inEK_7_27 : InEK 7 27 := by
  rw [← checkEK_iff]
  decide

theorem min_E7_eq_27 : ∀ n : Nat, 1 ≤ n → n < 27 → ¬ InEK 7 n := by
  have hall : ((List.range 26).all fun j => !checkEK 7 (j + 1)) = true := by decide
  rw [List.all_eq_true] at hall
  intro n hn1 hn27 hIn
  have hmem : n - 1 ∈ List.range 26 := List.mem_range.mpr (by omega)
  have hfalse := hall (n - 1) hmem
  have hadd : n - 1 + 1 = n := by omega
  rw [hadd] at hfalse
  have htrue : checkEK 7 n = true := (checkEK_iff 7 n).mpr hIn
  rw [htrue] at hfalse
  simp at hfalse

end CollatzResearch
