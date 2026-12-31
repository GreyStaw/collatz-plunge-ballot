import CollatzResearch.Core
import CollatzResearch.BlockCircuit
import CollatzResearch.BlockCircuitAdvanced

namespace CollatzResearch

/-!
# 路线 II-1 深挖：一般 m-块 Cramer 主定理、任意 m-块循环旋转整除等价与规范波浪和

本模块将 Round 3 的 m = 2 结果无损推广至**任意块数 m ≥ 1**（纯 Lean 4，零 Mathlib、零 `sorry`）：
1. `chainDelta`：任意 m-块电路的递归 Cramer 分子 Δ₀(r, e)。
2. `m_block_cramer_master`：任意闭合 m-块电路精确满足
     2^k * u₀ = 3^S * u₀ + Δ₀(r, e)  且  3^S < 2^k。
3. `m_block_rotation_identity`：对任意 m ≥ 2，将块表旋转一步所得 Δ₁ 精确满足多项式恒等式
     2^(e₀ + r₁) * Δ₁ + 3^S * (2^(e₀) - 1) = 3^(r₀) * Δ₀ + 2^k * (2^(e₀) - 1)。
4. `m_block_divisibility_shift_iff`：对任意 m ≥ 2，若 3^S < 2^k 且 r₀ ≥ 1，则
     (2^k - 3^S) ∣ Δ₀  ⇔  (2^k - 3^S) ∣ Δ₁
   从而把整个 m 维循环整除系统坍缩为单条标量整除关系！
5. `waveSum` & `m_block_wave_sum_identity`：定义规范块波浪和
     W(r, e) = ∑_{t=0}^{m-1} 2^(B_t) * 3^(R_rem(t)) * (3^(r_t) - 2^(r_t))，
   证明精确整环恒等式：
     2^(r₀) * Δ₀ + 3^S = 2^k + W(r, e)
   （从而对周期起点 x₀ = 2^(r₀) u₀ - 1 精确有 (2^k - 3^S) * x₀ = W(r, e)）。
6. `constant_r_waveSum_dvd`：若所有块奇数游程相等（∀ b, b.r = r），则 (3^r - 2^r) ∣ W(r, e)。
-/

/-- 任意 m-块电路的精确 Cramer 分子 Δ₀(r, e)。 -/
def chainDelta : List Block → Nat
  | [] => 0
  | [b] => 2 ^ b.e - 1
  | b₀ :: b₁ :: rest =>
      3 ^ sumR (b₁ :: rest) * (2 ^ b₀.e - 1) +
      2 ^ (b₀.e + b₁.r) * chainDelta (b₁ :: rest)

/-- 任意 m-块电路的规范波浪和 W(r, e) = ∑ 2^(B_t) 3^(R_rem(t)) (3^(r_t) - 2^(r_t))。 -/
def waveSum : List Block → Nat
  | [] => 0
  | b :: bs =>
      3 ^ sumR bs * (3 ^ b.r - 2 ^ b.r) +
      2 ^ (b.r + b.e) * waveSum bs

private theorem sumR_append_singleton (bs : List Block) (b0 : Block) :
    sumR (bs ++ [b0]) = sumR bs + b0.r := by
  induction bs with
  | nil => simp [sumR]
  | cons b rest ih =>
    change b.r + sumR (rest ++ [b0]) = (b.r + sumR rest) + b0.r
    rw [ih, Nat.add_assoc]

private theorem sumRE_append_singleton (bs : List Block) (b0 : Block) :
    sumRE (bs ++ [b0]) = sumRE bs + (b0.r + b0.e) := by
  induction bs with
  | nil => simp [sumRE]
  | cons b rest ih =>
    change (b.r + b.e) + sumRE (rest ++ [b0]) = ((b.r + b.e) + sumRE rest) + (b0.r + b0.e)
    rw [ih]
    omega

/-- 链式 Cramer 消元辅助引理：对任意非空合法块链 b0 :: bs，
    2^(sumRE (b0 :: bs) + r_end - b0.r) * u_end = 3^(sumR (b0 :: bs)) * b0.u + chainDelta (b0 :: bs)。 -/
private theorem chain_cramer_aux :
    ∀ (bs : List Block) (b0 : Block) (r_end u_end : Nat),
      ValidChain (b0 :: bs) r_end u_end →
      2 ^ (sumRE (b0 :: bs) + r_end - b0.r) * u_end =
        3 ^ sumR (b0 :: bs) * b0.u + chainDelta (b0 :: bs) := by
  intro bs
  induction bs with
  | nil =>
    intro b0 r_end u_end hvalid
    rcases hvalid with ⟨he0, heq0⟩
    have h2e : 1 ≤ 2 ^ b0.e := Nat.pow_pos (by decide)
    have hexp : sumRE [b0] + r_end - b0.r = b0.e + r_end := by
      simp [sumRE]; omega
    simp only [sumR, chainDelta, Nat.add_zero]
    rw [hexp]
    omega
  | cons b1 rest ih =>
    intro b0 r_end u_end hvalid
    rcases hvalid with ⟨he0, heq0, hrest⟩
    have h2e : 1 ≤ 2 ^ b0.e := Nat.pow_pos (by decide)
    have hf0 : 2 ^ (b0.e + b1.r) * b1.u = 3 ^ b0.r * b0.u + (2 ^ b0.e - 1) := by omega
    have htail := ih b1 r_end u_end hrest
    have hexp :
        sumRE (b0 :: b1 :: rest) + r_end - b0.r =
        (b0.e + b1.r) + (sumRE (b1 :: rest) + r_end - b1.r) := by
      simp only [sumRE]
      omega
    rw [hexp, Nat.pow_add, Nat.mul_assoc, htail, Nat.mul_add]
    have h1 : 2 ^ (b0.e + b1.r) * (3 ^ sumR (b1 :: rest) * b1.u) =
        3 ^ sumR (b1 :: rest) * (2 ^ (b0.e + b1.r) * b1.u) := by ac_rfl
    rw [h1, hf0, Nat.mul_add]
    have h2 : 3 ^ sumR (b1 :: rest) * (3 ^ b0.r * b0.u) =
        3 ^ sumR (b0 :: b1 :: rest) * b0.u := by
      have hsr : sumR (b0 :: b1 :: rest) = b0.r + sumR (b1 :: rest) := rfl
      rw [hsr, Nat.pow_add]; ac_rfl
    rw [h2, Nat.add_assoc]
    rfl

/-- 1. **一般 m-块 Cramer 主定理**：
    任意闭合 m-块正整数循环（首块 b0，链尾接回 b0，且 b0.u ≥ 1）精确满足：
      2^k * u₀ = 3^S * u₀ + Δ₀(r, e)   且   3^S < 2^k。 -/
theorem m_block_cramer_master (b0 : Block) (bs : List Block)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    2 ^ sumRE (b0 :: bs) * b0.u =
      3 ^ sumR (b0 :: bs) * b0.u + chainDelta (b0 :: bs) ∧
    3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs) := by
  have haux := chain_cramer_aux bs b0 b0.r b0.u hcyc
  have hexp : sumRE (b0 :: bs) + b0.r - b0.r = sumRE (b0 :: bs) := by omega
  rw [hexp] at haux
  have he0 : 1 ≤ b0.e := by
    cases bs with
    | nil => exact hcyc.1
    | cons _ _ => exact hcyc.1
  have h2e_ge2 : 2 ≤ 2 ^ b0.e := by
    have : 2 ^ 1 ≤ 2 ^ b0.e := Nat.pow_le_pow_right (by decide) he0
    simpa using this
  have hDelta_pos : 0 < chainDelta (b0 :: bs) := by
    cases bs with
    | nil =>
      simp only [chainDelta]; omega
    | cons b1 rest =>
      simp only [chainDelta]
      have h3p : 0 < 3 ^ sumR (b1 :: rest) := Nat.pow_pos (by decide)
      have hmul : 0 < 3 ^ sumR (b1 :: rest) * (2 ^ b0.e - 1) :=
        Nat.mul_pos h3p (by omega)
      omega
  have hlt : 3 ^ sumR (b0 :: bs) * b0.u < 2 ^ sumRE (b0 :: bs) * b0.u := by omega
  exact ⟨haux, Nat.lt_of_mul_lt_mul_right hlt⟩

/-- 尾接单块时的精确 Cramer 分子公式（用于证明一般循环旋转恒等式）。 -/
private theorem chainDelta_append_singleton (rest : List Block) :
    ∀ (b1 b0 : Block),
      chainDelta ((b1 :: rest) ++ [b0]) =
        3 ^ b0.r * chainDelta (b1 :: rest) +
        2 ^ (sumRE (b1 :: rest) + b0.r - b1.r) * (2 ^ b0.e - 1) := by
  induction rest with
  | nil =>
    intro b1 b0
    simp only [List.cons_append, List.nil_append, chainDelta, sumR, sumRE, Nat.add_zero]
    have hexp : b1.r + b1.e + b0.r - b1.r = b1.e + b0.r := by omega
    rw [hexp]
  | cons b2 rs ih =>
    intro b1 b0
    have hih := ih b2 b0
    have hstep_lhs :
        chainDelta ((b1 :: b2 :: rs) ++ [b0]) =
        3 ^ sumR ((b2 :: rs) ++ [b0]) * (2 ^ b1.e - 1) +
        2 ^ (b1.e + b2.r) * chainDelta ((b2 :: rs) ++ [b0]) := rfl
    have hstep_rhs :
        chainDelta (b1 :: b2 :: rs) =
        3 ^ sumR (b2 :: rs) * (2 ^ b1.e - 1) +
        2 ^ (b1.e + b2.r) * chainDelta (b2 :: rs) := rfl
    rw [hstep_lhs, hstep_rhs, hih, sumR_append_singleton, Nat.mul_add]
    have h1 : 3 ^ (sumR (b2 :: rs) + b0.r) * (2 ^ b1.e - 1) =
        3 ^ b0.r * (3 ^ sumR (b2 :: rs) * (2 ^ b1.e - 1)) := by
      rw [Nat.pow_add]; ac_rfl
    have h2 : 2 ^ (b1.e + b2.r) * (3 ^ b0.r * chainDelta (b2 :: rs)) =
        3 ^ b0.r * (2 ^ (b1.e + b2.r) * chainDelta (b2 :: rs)) := by ac_rfl
    have h3 : 2 ^ (b1.e + b2.r) * (2 ^ (sumRE (b2 :: rs) + b0.r - b2.r) * (2 ^ b0.e - 1)) =
        2 ^ (sumRE (b1 :: b2 :: rs) + b0.r - b1.r) * (2 ^ b0.e - 1) := by
      have hexp :
          (b1.e + b2.r) + (sumRE (b2 :: rs) + b0.r - b2.r) =
          sumRE (b1 :: b2 :: rs) + b0.r - b1.r := by
        have hre : sumRE (b1 :: b2 :: rs) = (b1.r + b1.e) + sumRE (b2 :: rs) := rfl
        have hre2 : sumRE (b2 :: rs) = (b2.r + b2.e) + sumRE rs := rfl
        omega
      rw [← Nat.mul_assoc, ← Nat.pow_add, hexp]
    rw [h1, h2, h3, Nat.mul_add, Nat.add_assoc]

/-- 2. **一般 m-块多项式旋转恒等式**（任意 m ≥ 2）：
    记 Δ₀ = chainDelta (b0 :: b1 :: rest)，Δ₁ = chainDelta ((b1 :: rest) ++ [b0])，
    则精确成立：
      2^(b0.e + b1.r) * Δ₁ + 3^S * (2^(b0.e) - 1) =
      3^(b0.r) * Δ₀ + 2^k * (2^(b0.e) - 1)。 -/
theorem m_block_rotation_identity (b0 b1 : Block) (rest : List Block) :
    2 ^ (b0.e + b1.r) * chainDelta ((b1 :: rest) ++ [b0]) +
      3 ^ sumR (b0 :: b1 :: rest) * (2 ^ b0.e - 1) =
    3 ^ b0.r * chainDelta (b0 :: b1 :: rest) +
      2 ^ sumRE (b0 :: b1 :: rest) * (2 ^ b0.e - 1) := by
  rw [chainDelta_append_singleton rest b1 b0, Nat.mul_add]
  have hA :
      2 ^ (b0.e + b1.r) * (2 ^ (sumRE (b1 :: rest) + b0.r - b1.r) * (2 ^ b0.e - 1)) =
      2 ^ sumRE (b0 :: b1 :: rest) * (2 ^ b0.e - 1) := by
    have hexp : (b0.e + b1.r) + (sumRE (b1 :: rest) + b0.r - b1.r) =
        sumRE (b0 :: b1 :: rest) := by
      simp only [sumRE]; omega
    rw [← Nat.mul_assoc, ← Nat.pow_add, hexp]
  rw [hA]
  change 2 ^ (b0.e + b1.r) * (3 ^ b0.r * chainDelta (b1 :: rest)) +
      2 ^ sumRE (b0 :: b1 :: rest) * (2 ^ b0.e - 1) +
      3 ^ sumR (b0 :: b1 :: rest) * (2 ^ b0.e - 1) =
    3 ^ b0.r * (3 ^ sumR (b1 :: rest) * (2 ^ b0.e - 1) +
      2 ^ (b0.e + b1.r) * chainDelta (b1 :: rest)) +
      2 ^ sumRE (b0 :: b1 :: rest) * (2 ^ b0.e - 1)
  rw [Nat.mul_add]
  have hS : 3 ^ b0.r * (3 ^ sumR (b1 :: rest) * (2 ^ b0.e - 1)) =
      3 ^ sumR (b0 :: b1 :: rest) * (2 ^ b0.e - 1) := by
    have hsr : sumR (b0 :: b1 :: rest) = b0.r + sumR (b1 :: rest) := rfl
    rw [hsr, Nat.pow_add]; ac_rfl
  have hMid : 2 ^ (b0.e + b1.r) * (3 ^ b0.r * chainDelta (b1 :: rest)) =
      3 ^ b0.r * (2 ^ (b0.e + b1.r) * chainDelta (b1 :: rest)) := by ac_rfl
  rw [hS, hMid]
  ac_rfl

/-- 互素消去与基础整除引理（纯 Lean 4 Init，零 Mathlib）。 -/
private theorem dvd_mul_left_of_dvd' {d a b : Nat} (h : d ∣ b) : d ∣ a * b := by
  rcases h with ⟨t, ht⟩
  exact ⟨a * t, by rw [ht]; ac_rfl⟩

private theorem dvd_of_dvd_add_right {d a b : Nat} (hsum : d ∣ a + b) (hb : d ∣ b) : d ∣ a := by
  rcases hsum with ⟨x, hx⟩
  rcases hb with ⟨y, hy⟩
  refine ⟨x - y, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem dvd_of_dvd_two_mul {D x : Nat} (hodd : D % 2 = 1) (hdvd : D ∣ 2 * x) : D ∣ x := by
  rcases hdvd with ⟨q, hq⟩
  have hq_even : q % 2 = 0 := by
    have hmod : (D * q) % 2 = ((D % 2) * (q % 2)) % 2 := Nat.mul_mod D q 2
    have h0 : (D * q) % 2 = 0 := by rw [← hq]; omega
    rw [hodd] at hmod
    omega
  refine ⟨q / 2, ?_⟩
  have hq_eq : q = 2 * (q / 2) := by omega
  rw [hq_eq] at hq
  have h2 : D * (2 * (q / 2)) = 2 * (D * (q / 2)) := by ac_rfl
  rw [h2] at hq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq

private theorem dvd_of_dvd_pow2_mul {D : Nat} (hodd : D % 2 = 1) :
    ∀ (a x : Nat), D ∣ 2 ^ a * x → D ∣ x := by
  intro a
  induction a with
  | zero => intro x h; simpa using h
  | succ a ih =>
    intro x h
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc] at h
    exact ih x (dvd_of_dvd_two_mul hodd h)

private theorem dvd_of_dvd_three_mul {D x : Nat} (h3 : D % 3 ≠ 0) (hdvd : D ∣ 3 * x) : D ∣ x := by
  rcases hdvd with ⟨q, hq⟩
  have hq_div3 : q % 3 = 0 := by
    have hmod : (D * q) % 3 = ((D % 3) * (q % 3)) % 3 := Nat.mul_mod D q 3
    have h0 : (D * q) % 3 = 0 := by rw [← hq]; omega
    have hc : D % 3 = 1 ∨ D % 3 = 2 := by omega
    rcases hc with h1 | h2
    · rw [h1] at hmod; omega
    · rw [h2] at hmod; omega
  refine ⟨q / 3, ?_⟩
  have hq_eq : q = 3 * (q / 3) := by omega
  rw [hq_eq] at hq
  have h3m : D * (3 * (q / 3)) = 3 * (D * (q / 3)) := by ac_rfl
  rw [h3m] at hq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hq

private theorem dvd_of_dvd_pow3_mul {D : Nat} (h3 : D % 3 ≠ 0) :
    ∀ (b x : Nat), D ∣ 3 ^ b * x → D ∣ x := by
  intro b
  induction b with
  | zero => intro x h; simpa using h
  | succ b ih =>
    intro x h
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ b) 3, Nat.mul_assoc] at h
    exact ih x (dvd_of_dvd_three_mul h3 h)

private theorem pow3_odd' (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem pow2_not_dvd3 (k : Nat) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- 3. **一般 m-块整除旋转等价定理**：
    对任意 m ≥ 2，只要 S = ∑ r_i ≥ 1 且 3^S < 2^k，记 D = 2^k - 3^S，则：
      D ∣ Δ₀  ⇔  D ∣ Δ₁。
    （归纳迭代可得：D 整除全部 m 个循环分子当且仅当 D 整除其中任意一个！） -/
theorem m_block_divisibility_shift_iff (b0 b1 : Block) (rest : List Block)
    (hS_pos : 1 ≤ sumR (b0 :: b1 :: rest))
    (hlt : 3 ^ sumR (b0 :: b1 :: rest) < 2 ^ sumRE (b0 :: b1 :: rest)) :
    let D := 2 ^ sumRE (b0 :: b1 :: rest) - 3 ^ sumR (b0 :: b1 :: rest)
    D ∣ chainDelta (b0 :: b1 :: rest) ↔ D ∣ chainDelta ((b1 :: rest) ++ [b0]) := by
  intro D
  have hrot := m_block_rotation_identity b0 b1 rest
  have hk_pos : 1 ≤ sumRE (b0 :: b1 :: rest) := by
    have : sumR (b0 :: b1 :: rest) ≤ sumRE (b0 :: b1 :: rest) := by
      clear hrot hlt hS_pos D
      induction (b0 :: b1 :: rest) with
      | nil => simp [sumR, sumRE]
      | cons x xs ih => simp only [sumR, sumRE]; omega
    omega
  have h2k_even : 2 ^ sumRE (b0 :: b1 :: rest) % 2 = 0 := by
    have : sumRE (b0 :: b1 :: rest) = (sumRE (b0 :: b1 :: rest) - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have h3S_odd : 3 ^ sumR (b0 :: b1 :: rest) % 2 = 1 := pow3_odd' _
  have hD_odd : D % 2 = 1 := by
    dsimp only [D]; omega
  have h3S_mod3 : 3 ^ sumR (b0 :: b1 :: rest) % 3 = 0 := by
    have : sumR (b0 :: b1 :: rest) = (sumR (b0 :: b1 :: rest) - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have h2k_mod3 : 2 ^ sumRE (b0 :: b1 :: rest) % 3 ≠ 0 := pow2_not_dvd3 _
  have hD_mod3 : D % 3 ≠ 0 := by
    dsimp only [D]; omega
  -- 从 hrot 导出：2^(b0.e + b1.r) * Δ₁ = 3^(b0.r) * Δ₀ + D * (2^(b0.e) - 1)
  have hrel :
      2 ^ (b0.e + b1.r) * chainDelta ((b1 :: rest) ++ [b0]) =
      3 ^ b0.r * chainDelta (b0 :: b1 :: rest) + D * (2 ^ b0.e - 1) := by
    dsimp only [D]
    rw [Nat.mul_sub_right_distrib]
    have hle : 3 ^ sumR (b0 :: b1 :: rest) * (2 ^ b0.e - 1) ≤
        2 ^ sumRE (b0 :: b1 :: rest) * (2 ^ b0.e - 1) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    omega
  constructor
  · intro hD0
    have hD_rhs : D ∣ 3 ^ b0.r * chainDelta (b0 :: b1 :: rest) + D * (2 ^ b0.e - 1) :=
      Nat.dvd_add (dvd_mul_left_of_dvd' hD0) (Nat.dvd_mul_right D _)
    rw [← hrel] at hD_rhs
    exact dvd_of_dvd_pow2_mul hD_odd (b0.e + b1.r) _ hD_rhs
  · intro hD1
    have hD_lhs : D ∣ 2 ^ (b0.e + b1.r) * chainDelta ((b1 :: rest) ++ [b0]) :=
      dvd_mul_left_of_dvd' hD1
    rw [hrel] at hD_lhs
    have hD_term : D ∣ 3 ^ b0.r * chainDelta (b0 :: b1 :: rest) :=
      dvd_of_dvd_add_right hD_lhs (Nat.dvd_mul_right D _)
    exact dvd_of_dvd_pow3_mul hD_mod3 b0.r _ hD_term

/-- 4. **规范波浪和精确恒等式**（任意 m ≥ 1）：
    对任意非空块表 b0 :: bs，精确成立：
      2^(b0.r) * chainDelta (b0 :: bs) + 3^(sumR (b0 :: bs)) =
      2^(sumRE (b0 :: bs)) + waveSum (b0 :: bs)。 -/
private theorem pow2_le_pow3 (r : Nat) : 2 ^ r ≤ 3 ^ r :=
  Nat.pow_le_pow_left (by decide) r

theorem m_block_wave_sum_identity :
    ∀ (bs : List Block) (b0 : Block),
      2 ^ b0.r * chainDelta (b0 :: bs) + 3 ^ sumR (b0 :: bs) =
        2 ^ sumRE (b0 :: bs) + waveSum (b0 :: bs) := by
  intro bs
  induction bs with
  | nil =>
    intro b0
    simp only [chainDelta, sumR, sumRE, waveSum, Nat.add_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_zero]
    have h2e : 1 ≤ 2 ^ b0.e := Nat.pow_pos (by decide)
    have hle : 2 ^ b0.r ≤ 3 ^ b0.r := pow2_le_pow3 b0.r
    have hmul : 2 ^ b0.r * (2 ^ b0.e - 1) + 2 ^ b0.r = 2 ^ (b0.r + b0.e) := by
      rw [Nat.pow_add]
      have : 2 ^ b0.r * (2 ^ b0.e - 1) + 2 ^ b0.r = 2 ^ b0.r * ((2 ^ b0.e - 1) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [this, show 2 ^ b0.e - 1 + 1 = 2 ^ b0.e by omega]
    omega
  | cons b1 rest ih =>
    intro b0
    have hih := ih b1
    have hcd : chainDelta (b0 :: b1 :: rest) =
        3 ^ sumR (b1 :: rest) * (2 ^ b0.e - 1) +
        2 ^ (b0.e + b1.r) * chainDelta (b1 :: rest) := rfl
    have hsr : sumR (b0 :: b1 :: rest) = b0.r + sumR (b1 :: rest) := rfl
    have hsre : sumRE (b0 :: b1 :: rest) = (b0.r + b0.e) + sumRE (b1 :: rest) := rfl
    have hws : waveSum (b0 :: b1 :: rest) =
        3 ^ sumR (b1 :: rest) * (3 ^ b0.r - 2 ^ b0.r) +
        2 ^ (b0.r + b0.e) * waveSum (b1 :: rest) := rfl
    rw [hcd, hsr, hsre, hws]
    rw [Nat.mul_add, Nat.pow_add 3 b0.r (sumR (b1 :: rest)),
        Nat.pow_add 2 (b0.r + b0.e) (sumRE (b1 :: rest))]
    have h2e : 1 ≤ 2 ^ b0.e := Nat.pow_pos (by decide)
    have hle : 2 ^ b0.r ≤ 3 ^ b0.r := pow2_le_pow3 b0.r
    -- 将第二项化为 2^(b0.r + b0.e) * (2^(b1.r) * chainDelta (b1 :: rest))
    have hmid :
        2 ^ b0.r * (2 ^ (b0.e + b1.r) * chainDelta (b1 :: rest)) =
        2 ^ (b0.r + b0.e) * (2 ^ b1.r * chainDelta (b1 :: rest)) := by
      rw [Nat.pow_add, Nat.pow_add]; ac_rfl
    rw [hmid]
    -- 将第一项化为 3^(sumR (b1 :: rest)) * (2^(b0.r + b0.e) - 2^(b0.r))
    have hfirst :
        2 ^ b0.r * (3 ^ sumR (b1 :: rest) * (2 ^ b0.e - 1)) +
          3 ^ sumR (b1 :: rest) * 2 ^ b0.r =
        2 ^ (b0.r + b0.e) * 3 ^ sumR (b1 :: rest) := by
      rw [Nat.pow_add]
      have : 2 ^ b0.r * (3 ^ sumR (b1 :: rest) * (2 ^ b0.e - 1)) +
          3 ^ sumR (b1 :: rest) * 2 ^ b0.r =
          3 ^ sumR (b1 :: rest) * (2 ^ b0.r * ((2 ^ b0.e - 1) + 1)) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]; ac_rfl
      rw [this, show 2 ^ b0.e - 1 + 1 = 2 ^ b0.e by omega]; ac_rfl
    have h3split :
        3 ^ b0.r * 3 ^ sumR (b1 :: rest) =
        3 ^ sumR (b1 :: rest) * (3 ^ b0.r - 2 ^ b0.r) + 3 ^ sumR (b1 :: rest) * 2 ^ b0.r := by
      rw [← Nat.mul_add, show 3 ^ b0.r - 2 ^ b0.r + 2 ^ b0.r = 3 ^ b0.r by omega]; ac_rfl
    have hih_scaled :
        2 ^ (b0.r + b0.e) * (2 ^ b1.r * chainDelta (b1 :: rest)) +
          2 ^ (b0.r + b0.e) * 3 ^ sumR (b1 :: rest) =
        2 ^ (b0.r + b0.e) * 2 ^ sumRE (b1 :: rest) +
          2 ^ (b0.r + b0.e) * waveSum (b1 :: rest) := by
      rw [← Nat.mul_add, ← Nat.mul_add, hih]
    omega

/-- 推论：对任意闭合 m-块电路，记循环首元素 x₀ = 2^(b0.r) * b0.u - 1，
    则精确成立 (2^k - 3^S) * x₀ = W(r, e)（无减法下溢形式）。 -/
theorem m_block_wave_sum_cycle_eq (b0 : Block) (bs : List Block)
    (hu0 : 1 ≤ b0.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    2 ^ sumRE (b0 :: bs) * (2 ^ b0.r * b0.u - 1) =
      3 ^ sumR (b0 :: bs) * (2 ^ b0.r * b0.u - 1) + waveSum (b0 :: bs) := by
  have hc := (m_block_cramer_master b0 bs hcyc).1
  have hw := m_block_wave_sum_identity bs b0
  have h2r_pos : 1 ≤ 2 ^ b0.r := Nat.pow_pos (by decide)
  have hx_ge : 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_pos h2r_pos (by omega)
  have hmul : 2 ^ b0.r * (2 ^ sumRE (b0 :: bs) * b0.u) =
      2 ^ b0.r * (3 ^ sumR (b0 :: bs) * b0.u + chainDelta (b0 :: bs)) :=
    congrArg (2 ^ b0.r * ·) hc
  rw [Nat.mul_add] at hmul
  have hL : 2 ^ b0.r * (2 ^ sumRE (b0 :: bs) * b0.u) =
      2 ^ sumRE (b0 :: bs) * (2 ^ b0.r * b0.u) := by ac_rfl
  have hR : 2 ^ b0.r * (3 ^ sumR (b0 :: bs) * b0.u) =
      3 ^ sumR (b0 :: bs) * (2 ^ b0.r * b0.u) := by ac_rfl
  rw [hL, hR] at hmul
  have hs1 : 2 ^ sumRE (b0 :: bs) * (2 ^ b0.r * b0.u - 1) + 2 ^ sumRE (b0 :: bs) =
      2 ^ sumRE (b0 :: bs) * (2 ^ b0.r * b0.u) := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hs2 : 3 ^ sumR (b0 :: bs) * (2 ^ b0.r * b0.u - 1) + 3 ^ sumR (b0 :: bs) =
      3 ^ sumR (b0 :: bs) * (2 ^ b0.r * b0.u) := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

/-- 5. **等奇数游程因子分解定理**：
    若所有块具有相同的奇数游程长 r（∀ b ∈ bs, b.r = r），则 (3^r - 2^r) ∣ waveSum bs。 -/
theorem constant_r_waveSum_dvd (r : Nat) :
    ∀ bs : List Block, (∀ b ∈ bs, b.r = r) → (3 ^ r - 2 ^ r) ∣ waveSum bs := by
  intro bs
  induction bs with
  | nil =>
    intro _
    exact ⟨0, by simp [waveSum]⟩
  | cons b rest ih =>
    intro hall
    have hbr : b.r = r := hall b (List.mem_cons_self b rest)
    have hrest : ∀ x ∈ rest, x.r = r := fun x hx => hall x (List.mem_cons_of_mem b hx)
    simp only [waveSum, hbr]
    exact Nat.dvd_add (Nat.dvd_mul_left _ _) (dvd_mul_left_of_dvd' (ih hrest))

end CollatzResearch
