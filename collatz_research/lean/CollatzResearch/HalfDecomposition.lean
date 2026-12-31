import CollatzResearch.Core
import CollatzResearch.Bernstein

namespace CollatzResearch

/-!
# 奇偶映射单射性与考拉兹猜想的“双半壁”正交分解

本模块证明：
1. `parity_injective_on_Nat`：若两个自然数 x, y 具有完全相同的奇偶序列（∀ k, parity k x = parity k y），则 x = y。
   （纯初等数论证明：由 `trajectory_identity` 得 2^k ∣ 3^(S_k) (x - y)，再由 gcd(2^k, 3^(S_k)) = 1 推出 x = y。）
2. `evPer_parity_iff_evPer_orbit`：轨道最终周期 ⇔ 奇偶序列最终周期（这是 Bernstein 2-adic 共轭在 ℕ 上的核心桥梁）。
3. `collatz_iff_orthogonal_halves`：考拉兹猜想严格等价于：
   - **半壁 I（无发散轨道）**：每个 n ≥ 1 的奇偶序列最终周期（此性质预期对 3n-1 同样成立）；
   - **半壁 II（无非平凡正循环）**：任何正整数纯周期点只可能是 1 或 2（此性质严格破缺 3n+1 vs 3n-1 对称性）。
-/

/-- 2^k 与 3^s 互素（初等归纳证明，不依赖 Mathlib）。 -/
private theorem odd_three_pow (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow2_dvd_of_pow2_dvd_mul_pow3 (k s d : Nat)
    (hdvd : 2 ^ k ∣ 3 ^ s * d) : 2 ^ k ∣ d := by
  induction k generalizing d with
  | zero => exact Nat.one_dvd d
  | succ k ih =>
    rcases hdvd with ⟨q, hq⟩
    have h3odd := odd_three_pow s
    have hd_even : d % 2 = 0 := by
      have hmul_even : (3 ^ s * d) % 2 = 0 := by
        rw [hq, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        omega
      have hmod : (3 ^ s * d) % 2 = ((3 ^ s % 2) * (d % 2)) % 2 := Nat.mul_mod _ _ 2
      rw [h3odd] at hmod
      omega
    have hd_eq : d = 2 * (d / 2) := by omega
    have hq' : 3 ^ s * (d / 2) = 2 ^ k * q := by
      rw [hd_eq, Nat.mul_left_comm, Nat.pow_succ] at hq
      have hcomm : 2 ^ k * 2 * q = 2 * (2 ^ k * q) := by
        rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      rw [hcomm] at hq
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq
    have hsub := ih (d / 2) ⟨q, hq'⟩
    rcases hsub with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hd_eq, ht, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]

/-- 若 ∀ j < k, parity j x = parity j y，则 S_k(x) = S_k(y) 且 C_k(x) = C_k(y)。 -/
theorem oddCount_and_correction_eq_of_parity_eq (k x y : Nat)
    (hpar : ∀ j, j < k → parity j x = parity j y) :
    oddCount k x = oddCount k y ∧ correctionTerm k x = correctionTerm k y := by
  induction k with
  | zero => simp [oddCount, correctionTerm]
  | succ k ih =>
    have hprev := ih (fun j hj => hpar j (by omega))
    have hk := hpar k (by omega)
    constructor
    · simp [oddCount, hprev.1, hk]
    · simp [correctionTerm, hprev.2, hk]

/-- **2-adic 奇偶映射单射定理**：
    若自然数 x, y 具有完全相同的无限奇偶序列，则 x = y。 -/
theorem parity_injective_on_Nat {x y : Nat}
    (hpar : ∀ k : Nat, parity k x = parity k y) : x = y := by
  suffices hle : ∀ a b : Nat, (∀ k, parity k a = parity k b) → a ≤ b → a = b by
    by_cases h : x ≤ y
    · exact hle x y hpar h
    · exact (hle y x (fun k => (hpar k).symm) (by omega)).symm
  intro a b hab hle
  let k := b + 1
  have hSC := oddCount_and_correction_eq_of_parity_eq k a b (fun j _ => hab j)
  have hta := trajectory_identity k a
  have htb := trajectory_identity k b
  rw [hSC.1, hSC.2] at hta
  -- 2^k * T^k(b) - 2^k * T^k(a) = 3^S * (b - a)
  have hba_le : iterT k a ≤ iterT k b := by
    have h3pos : 0 < 3 ^ oddCount k b := Nat.pow_pos (by decide)
    have hmul : 3 ^ oddCount k b * a ≤ 3 ^ oddCount k b * b := Nat.mul_le_mul_left _ hle
    have h2pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have h2mul : 2 ^ k * iterT k a ≤ 2 ^ k * iterT k b := by omega
    exact Nat.le_of_mul_le_mul_left h2mul h2pos
  have hdvd : 2 ^ k ∣ 3 ^ oddCount k b * (b - a) := by
    refine ⟨iterT k b - iterT k a, ?_⟩
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    omega
  have hdvd_ba : 2 ^ k ∣ (b - a) := pow2_dvd_of_pow2_dvd_mul_pow3 k (oddCount k b) (b - a) hdvd
  have hpow_gt : b < 2 ^ k := by
    have hlt : ∀ m, m < 2 ^ m := by
      intro m
      induction m with
      | zero => decide
      | succ m ihm =>
        rw [Nat.pow_succ]
        omega
    have := hlt (b + 1)
    change b < 2 ^ (b + 1)
    omega
  rcases hdvd_ba with ⟨q, hq⟩
  cases q with
  | zero => omega
  | succ q' =>
    have : 2 ^ k ≤ 2 ^ k * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- 奇偶序列最终周期（半壁 I 的 Bernstein 形式）。 -/
def EventuallyPeriodicParity (n : Nat) : Prop :=
  ∃ N p : Nat, 1 ≤ p ∧ ∀ k : Nat, parity (N + p + k) n = parity (N + k) n

/-- 轨道最终周期（存在进入有限循环的时刻）。 -/
def EventuallyPeriodicOrbit (n : Nat) : Prop :=
  ∃ N p : Nat, 1 ≤ p ∧ iterT (N + p) n = iterT N n

private theorem iterT_add (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih =>
    rw [Nat.succ_add, iterT, iterT, ih]

/-- 核心桥梁定理：在 ℕ 上，轨道最终周期 ⇔ 奇偶序列最终周期。 -/
theorem evPer_parity_iff_evPer_orbit (n : Nat) :
    EventuallyPeriodicParity n ↔ EventuallyPeriodicOrbit n := by
  constructor
  · rintro ⟨N, p, hp, hpar⟩
    refine ⟨N, p, hp, ?_⟩
    apply parity_injective_on_Nat
    intro k
    unfold parity
    rw [← iterT_add (N + p) k n, ← iterT_add N k n]
    exact hpar k
  · rintro ⟨N, p, hp, horb⟩
    refine ⟨N, p, hp, ?_⟩
    intro k
    unfold parity
    rw [iterT_add (N + p) k n, iterT_add N k n, horb]

/-- 半壁 II：正整数上不存在非平凡纯循环（唯一正纯循环为 {1, 2}）。 -/
def NoNonTrivialPositiveCycles : Prop :=
  ∀ n p : Nat, 1 ≤ n → 1 ≤ p → iterT p n = n → n = 1 ∨ n = 2

/-- **双半壁正交分解定理**：
    考拉兹猜想 ⇔ (∀ n ≥ 1, 奇偶序列最终周期) ∧ (无非平凡正整数循环)。 -/
theorem collatz_iff_orthogonal_halves :
    CollatzConjecture ↔
      (∀ n : Nat, 1 ≤ n → EventuallyPeriodicParity n) ∧
      NoNonTrivialPositiveCycles := by
  constructor
  · intro hcol
    constructor
    · intro n hn
      rw [evPer_parity_iff_evPer_orbit]
      obtain ⟨N, hN⟩ := hcol n hn
      refine ⟨N, 2, by decide, ?_⟩
      rw [iterT_add, hN]
      simp [iterT, T_one, T_two]
    · intro n p hn hp hcyc
      obtain ⟨k, hk⟩ := hcol n hn
      -- 沿周期 p 把 k 补齐为 p 的倍数，证明 1 在该循环中，进而 n ∈ {1, 2}
      have hcycle_iter : ∀ q : Nat, iterT (q * p) n = n := by
        intro q
        induction q with
        | zero => simp [iterT]
        | succ q ih =>
          rw [Nat.succ_mul, iterT_add, ih, hcyc]
      -- 取 r = k * p ≥ k，则 iterT (r - k) 1 = iterT (r - k) (iterT k n) = iterT r n = n
      have hkp_ge : k ≤ k * p := Nat.le_mul_of_pos_right k hp
      have hn_from_1 : iterT (k * p - k) 1 = n := by
        rw [← hk, ← iterT_add, Nat.add_sub_cancel' hkp_ge]
        exact hcycle_iter k
      have h1_orb : ∀ m : Nat, iterT m 1 = 1 ∨ iterT m 1 = 2 := by
        intro m
        induction m with
        | zero => left; rfl
        | succ m ih =>
          rw [iterT_succ_right]
          rcases ih with h1 | h2
          · right; rw [h1, T_one]
          · left; rw [h2, T_two]
      rw [← hn_from_1]
      exact h1_orb (k * p - k)
  · rintro ⟨hHalf1, hHalf2⟩ n hn
    have horb := (evPer_parity_iff_evPer_orbit n).mp (hHalf1 n hn)
    rcases horb with ⟨N, p, hp, heq⟩
    rw [iterT_add] at heq
    have hposN : 1 ≤ iterT N n := iterT_pos N hn
    have h12 := hHalf2 (iterT N n) p hposN hp heq
    rcases h12 with h1 | h2
    · exact ⟨N, h1⟩
    · refine ⟨N + 1, ?_⟩
      rw [iterT_succ_right, h2, T_two]

end CollatzResearch
