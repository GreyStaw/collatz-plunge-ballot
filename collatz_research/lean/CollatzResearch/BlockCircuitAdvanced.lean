import CollatzResearch.Core
import CollatzResearch.BlockCircuit

namespace CollatzResearch

/-!
# 半壁 II 进阶定理：块电路丢番图刚性、Simons–de Weger 主不等式与 3-adic 传递律

本模块全部在纯 Lean 4 内核中（零 Mathlib、零 `sorry`）形式化以下半壁 II 核心定理：
1. `steiner_e_unique`：对任意 r ≥ 1，最多只有一个 e 满足 Steiner 间隙 3^r < 2^(r+e) < 3^r + 2^e。
2. `steiner_r1_unique` & `steiner_r2_impossible`：完全排除 r = 1（仅得 e=1, u=1）与 r = 2 的非平凡 1-cycle。
3. `two_block_cramer_equations` & `two_block_divisibility_identity`：
   2-块循环的精确 Cramer 公式及多项式整除等价恒等式
     2^(e₁+r₂) Δ₂ - 3^(r₁) Δ₁ = (2^k - 3^S)(2^(e₁) - 1)。
4. `m_block_simons_de_weger_ineq`：纯自然数版 Simons–de Weger m-cycle 主不等式
     2^(∑(r_i+e_i)) * x_min^m < 3^(∑ r_i) * (x_min + 1)^m。
5. `block_transition_gcd_dvd`：GCD 守恒定理（若 d ∣ u_i 且 d ∣ u_{i+1}，则 d ∣ (2^(e_i) - 1)）。
6. `block_transition_mod3_iff`：精确 3-adic 传递律（对 r_i ≥ 1，3 ∣ u_{i+1} ⇔ e_i 为偶数）。
-/

/-- 1. Steiner 指数唯一性：对任意 r ≥ 1，至多存在唯一 e 满足 3^r < 2^(r+e) < 3^r + 2^e。 -/
theorem steiner_e_unique {r e₁ e₂ : Nat} (hr : 1 ≤ r)
    (h1 : 3 ^ r < 2 ^ (r + e₁) ∧ 2 ^ (r + e₁) < 3 ^ r + 2 ^ e₁)
    (h2 : 3 ^ r < 2 ^ (r + e₂) ∧ 2 ^ (r + e₂) < 3 ^ r + 2 ^ e₂) :
    e₁ = e₂ := by
  suffices hno : ∀ a b : Nat, a < b →
      (3 ^ r < 2 ^ (r + a) ∧ 2 ^ (r + a) < 3 ^ r + 2 ^ a) →
      (3 ^ r < 2 ^ (r + b) ∧ 2 ^ (r + b) < 3 ^ r + 2 ^ b) → False by
    by_cases hlt : e₁ < e₂
    · exact absurd hlt (fun h => hno e₁ e₂ h h1 h2)
    · by_cases hgt : e₂ < e₁
      · exact absurd hgt (fun h => hno e₂ e₁ h h2 h1)
      · omega
  intro a b hab ha hb
  -- a + 1 ≤ b ⇒ 2 * 3^r < 2^(r + a + 1) ≤ 2^(r + b)
  have hle : r + a + 1 ≤ r + b := by omega
  have hpow_le : 2 ^ (r + a + 1) ≤ 2 ^ (r + b) := Nat.pow_le_pow_right (by decide) hle
  have h2_3r : 2 * 3 ^ r < 2 ^ (r + b) := by
    rw [Nat.pow_succ] at hpow_le
    omega
  -- 由 2^(r+b) < 3^r + 2^b，结合 2 * 3^r < 2^(r+b) 得 2^(r+b) < 2 * 2^b
  have hsplit : 2 ^ (r + b) = 2 ^ r * 2 ^ b := Nat.pow_add 2 r b
  have h2r_ge2 : 2 ≤ 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    simpa using this
  have h2b_ge : 2 * 2 ^ b ≤ 2 ^ r * 2 ^ b := Nat.mul_le_mul_right (2 ^ b) h2r_ge2
  rw [← hsplit] at h2b_ge
  omega

/-- 2a. r = 1 的 1-cycle 唯一解定理：必有 e = 1 且 u = 1。 -/
theorem steiner_r1_unique {e u : Nat} (he : 1 ≤ e) (hu : 1 ≤ u)
    (heq : 2 ^ (1 + e) * u + 1 = 3 ^ 1 * u + 2 ^ e) :
    e = 1 ∧ u = 1 := by
  have hpow : 2 ^ (1 + e) = 2 * 2 ^ e := by
    rw [Nat.pow_add, Nat.pow_one]
  rw [hpow, Nat.pow_one] at heq
  by_cases he1 : e = 1
  · subst he1
    have hu1 : u = 1 := by omega
    exact ⟨rfl, hu1⟩
  · have hge2 : 2 ≤ e := by omega
    have h2e_ge4 : 4 ≤ 2 ^ e := by
      have : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hge2
      simpa using this
    -- (2 * 2^e - 3) * u = 2^e - 1，但当 2^e ≥ 4 时 2 * 2^e - 3 > 2^e - 1，与 u ≥ 1 矛盾
    have hmul_le : (2 * 2 ^ e - 3) * 1 ≤ (2 * 2 ^ e - 3) * u :=
      Nat.mul_le_mul_left _ hu
    have hmul_eq : (2 * 2 ^ e - 3) * u = 2 ^ e - 1 := by
      rw [Nat.mul_sub_right_distrib]
      omega
    omega

/-- 2b. r = 2 的 1-cycle 不存在定理。 -/
theorem steiner_r2_impossible {e u : Nat} (he : 1 ≤ e) (hu : 1 ≤ u)
    (heq : 2 ^ (2 + e) * u + 1 = 3 ^ 2 * u + 2 ^ e) : False := by
  have hpow : 2 ^ (2 + e) = 4 * 2 ^ e := by
    rw [Nat.pow_add]
  rw [hpow] at heq
  by_cases he1 : e = 1
  · subst he1
    omega
  · have hge2 : 2 ≤ e := by omega
    have h2e_ge4 : 4 ≤ 2 ^ e := by
      have : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hge2
      simpa using this
    have hmul_le : (4 * 2 ^ e - 9) * 1 ≤ (4 * 2 ^ e - 9) * u :=
      Nat.mul_le_mul_left _ hu
    have hmul_eq : (4 * 2 ^ e - 9) * u = 2 ^ e - 1 := by
      rw [Nat.mul_sub_right_distrib]
      omega
    omega

/-- 3a. 2-块循环精确 Cramer 方程组（无减法下溢形式）：
    若 (r₁, e₁, u₁) 与 (r₂, e₂, u₂) 构成闭合 2-块电路，则：
      2^k * u₁ = 3^S * u₁ + 3^(r₂)*(2^(e₁)-1) + 2^(e₁+r₂)*(2^(e₂)-1)
      2^k * u₂ = 3^S * u₂ + 3^(r₁)*(2^(e₂)-1) + 2^(e₂+r₁)*(2^(e₁)-1)
    且 3^S < 2^k。 -/
theorem two_block_cramer_equations {r₁ e₁ u₁ r₂ e₂ u₂ : Nat}
    (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂)
    (h12 : 2 ^ (e₁ + r₂) * u₂ + 1 = 3 ^ r₁ * u₁ + 2 ^ e₁)
    (h21 : 2 ^ (e₂ + r₁) * u₁ + 1 = 3 ^ r₂ * u₂ + 2 ^ e₂) :
    (2 ^ (r₁ + r₂ + e₁ + e₂) * u₁ =
      3 ^ (r₁ + r₂) * u₁ + 3 ^ r₂ * (2 ^ e₁ - 1) + 2 ^ (e₁ + r₂) * (2 ^ e₂ - 1)) ∧
    (2 ^ (r₁ + r₂ + e₁ + e₂) * u₂ =
      3 ^ (r₁ + r₂) * u₂ + 3 ^ r₁ * (2 ^ e₂ - 1) + 2 ^ (e₂ + r₁) * (2 ^ e₁ - 1)) ∧
    3 ^ (r₁ + r₂) < 2 ^ (r₁ + r₂ + e₁ + e₂) := by
  have h2e1_ge2 : 2 ≤ 2 ^ e₁ := by
    have : 2 ^ 1 ≤ 2 ^ e₁ := Nat.pow_le_pow_right (by decide) he₁; simpa using this
  have h2e2_ge2 : 2 ≤ 2 ^ e₂ := by
    have : 2 ^ 1 ≤ 2 ^ e₂ := Nat.pow_le_pow_right (by decide) he₂; simpa using this
  have hf12 : 2 ^ (e₁ + r₂) * u₂ = 3 ^ r₁ * u₁ + (2 ^ e₁ - 1) := by omega
  have hf21 : 2 ^ (e₂ + r₁) * u₁ = 3 ^ r₂ * u₂ + (2 ^ e₂ - 1) := by omega
  have hcr1 : 2 ^ (r₁ + r₂ + e₁ + e₂) * u₁ =
      3 ^ (r₁ + r₂) * u₁ + 3 ^ r₂ * (2 ^ e₁ - 1) + 2 ^ (e₁ + r₂) * (2 ^ e₂ - 1) := by
    have hexp : r₁ + r₂ + e₁ + e₂ = (e₁ + r₂) + (e₂ + r₁) := by omega
    calc 2 ^ (r₁ + r₂ + e₁ + e₂) * u₁
        = 2 ^ (e₁ + r₂) * (2 ^ (e₂ + r₁) * u₁) := by
            rw [hexp, Nat.pow_add, Nat.mul_assoc]
      _ = 2 ^ (e₁ + r₂) * (3 ^ r₂ * u₂ + (2 ^ e₂ - 1)) := by rw [hf21]
      _ = 3 ^ r₂ * (2 ^ (e₁ + r₂) * u₂) + 2 ^ (e₁ + r₂) * (2 ^ e₂ - 1) := by
            rw [Nat.mul_add, Nat.mul_left_comm]
      _ = 3 ^ r₂ * (3 ^ r₁ * u₁ + (2 ^ e₁ - 1)) + 2 ^ (e₁ + r₂) * (2 ^ e₂ - 1) := by rw [hf12]
      _ = 3 ^ (r₁ + r₂) * u₁ + 3 ^ r₂ * (2 ^ e₁ - 1) + 2 ^ (e₁ + r₂) * (2 ^ e₂ - 1) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm r₂ r₁]
  have hcr2 : 2 ^ (r₁ + r₂ + e₁ + e₂) * u₂ =
      3 ^ (r₁ + r₂) * u₂ + 3 ^ r₁ * (2 ^ e₂ - 1) + 2 ^ (e₂ + r₁) * (2 ^ e₁ - 1) := by
    have hexp : r₁ + r₂ + e₁ + e₂ = (e₂ + r₁) + (e₁ + r₂) := by omega
    calc 2 ^ (r₁ + r₂ + e₁ + e₂) * u₂
        = 2 ^ (e₂ + r₁) * (2 ^ (e₁ + r₂) * u₂) := by
            rw [hexp, Nat.pow_add, Nat.mul_assoc]
      _ = 2 ^ (e₂ + r₁) * (3 ^ r₁ * u₁ + (2 ^ e₁ - 1)) := by rw [hf12]
      _ = 3 ^ r₁ * (2 ^ (e₂ + r₁) * u₁) + 2 ^ (e₂ + r₁) * (2 ^ e₁ - 1) := by
            rw [Nat.mul_add, Nat.mul_left_comm]
      _ = 3 ^ r₁ * (3 ^ r₂ * u₂ + (2 ^ e₂ - 1)) + 2 ^ (e₂ + r₁) * (2 ^ e₁ - 1) := by rw [hf21]
      _ = 3 ^ (r₁ + r₂) * u₂ + 3 ^ r₁ * (2 ^ e₂ - 1) + 2 ^ (e₂ + r₁) * (2 ^ e₁ - 1) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add]
  have hpos_rhs : 0 < 3 ^ r₂ * (2 ^ e₁ - 1) + 2 ^ (e₁ + r₂) * (2 ^ e₂ - 1) := by
    have h3pos : 0 < 3 ^ r₂ := Nat.pow_pos (by decide)
    have hmul : 0 < 3 ^ r₂ * (2 ^ e₁ - 1) := Nat.mul_pos h3pos (by omega)
    omega
  have hlt : 3 ^ (r₁ + r₂) * u₁ < 2 ^ (r₁ + r₂ + e₁ + e₂) * u₁ := by omega
  have hgrowth : 3 ^ (r₁ + r₂) < 2 ^ (r₁ + r₂ + e₁ + e₂) :=
    Nat.lt_of_mul_lt_mul_right hlt
  exact ⟨hcr1, hcr2, hgrowth⟩

/-- 3b. 2-块整除等价多项式恒等式（Z3 发现并由 Lean 严格证明）：
    记 Δ₁ = 3^(r₂)(2^(e₁)-1) + 2^(e₁+r₂)(2^(e₂)-1)，
        Δ₂ = 3^(r₁)(2^(e₂)-1) + 2^(e₂+r₁)(2^(e₁)-1)，
    则 2^(e₁+r₂) * Δ₂ + 3^(r₁+r₂) * (2^(e₁)-1) = 3^(r₁) * Δ₁ + 2^(r₁+r₂+e₁+e₂) * (2^(e₁)-1)。
    因此 (2^k - 3^S) ∣ Δ₁ ⇔ (2^k - 3^S) ∣ Δ₂ 自动等价。 -/
theorem two_block_divisibility_identity (r₁ e₁ r₂ e₂ : Nat) :
    2 ^ (e₁ + r₂) * (3 ^ r₁ * (2 ^ e₂ - 1) + 2 ^ (e₂ + r₁) * (2 ^ e₁ - 1)) +
      3 ^ (r₁ + r₂) * (2 ^ e₁ - 1) =
    3 ^ r₁ * (3 ^ r₂ * (2 ^ e₁ - 1) + 2 ^ (e₁ + r₂) * (2 ^ e₂ - 1)) +
      2 ^ (r₁ + r₂ + e₁ + e₂) * (2 ^ e₁ - 1) := by
  have hexp2 : (e₁ + r₂) + (e₂ + r₁) = r₁ + r₂ + e₁ + e₂ := by omega
  rw [Nat.mul_add, Nat.mul_add]
  rw [← Nat.mul_assoc (2 ^ (e₁ + r₂)) (2 ^ (e₂ + r₁)), ← Nat.pow_add, hexp2]
  rw [← Nat.mul_assoc (3 ^ r₁) (3 ^ r₂), ← Nat.pow_add]
  have hcomm1 : 2 ^ (e₁ + r₂) * (3 ^ r₁ * (2 ^ e₂ - 1)) =
      3 ^ r₁ * (2 ^ (e₁ + r₂) * (2 ^ e₂ - 1)) := by
    rw [Nat.mul_left_comm]
  rw [hcomm1]
  omega

/-- 4. 辅助函数：块列表的奇数步总数 ∑ r_i、乘积正性及每块下界谓词。 -/
def sumR : List Block → Nat
  | [] => 0
  | b :: bs => b.r + sumR bs

def AllMinBound (xmin : Nat) : List Block → Prop
  | [] => True
  | b :: bs => 1 ≤ b.u ∧ 2 ^ b.e * xmin ≤ 3 ^ b.r * b.u - 1 ∧ AllMinBound xmin bs

private theorem prodU_pos_of_allMin {xmin : Nat} :
    ∀ {bs : List Block}, AllMinBound xmin bs → 0 < prodU bs
  | [], _ => by decide
  | b :: bs, ⟨hu, _, hrest⟩ => by
    simp only [prodU]
    exact Nat.mul_pos (by omega) (prodU_pos_of_allMin hrest)

/-- 单块严格不等式：若 xmin ≥ 1 且 2^e * xmin ≤ 3^r * u - 1，
    则 xmin * (3^r * u + 2^e - 1) < (xmin + 1) * (3^r * u)。 -/
private theorem single_block_sdw_lt {r e u xmin : Nat} (hxmin : 1 ≤ xmin)
    (hbound : 2 ^ e * xmin ≤ 3 ^ r * u - 1) :
    xmin * (3 ^ r * u + 2 ^ e - 1) < (xmin + 1) * (3 ^ r * u) := by
  have h2e_pos : 1 ≤ 2 ^ e := Nat.pow_pos (by decide)
  have h1 : xmin * (3 ^ r * u + 2 ^ e - 1) + xmin = xmin * (3 ^ r * u) + xmin * 2 ^ e := by
    have : 3 ^ r * u + 2 ^ e - 1 + 1 = 3 ^ r * u + 2 ^ e := by omega
    calc xmin * (3 ^ r * u + 2 ^ e - 1) + xmin
        = xmin * (3 ^ r * u + 2 ^ e - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = xmin * (3 ^ r * u + 2 ^ e) := by rw [this]
      _ = xmin * (3 ^ r * u) + xmin * 2 ^ e := by rw [Nat.mul_add]
  have hcomm : xmin * 2 ^ e = 2 ^ e * xmin := Nat.mul_comm _ _
  have hrhs : (xmin + 1) * (3 ^ r * u) = xmin * (3 ^ r * u) + 3 ^ r * u := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- 列表归纳版本：对非空块列表 bs，
    xmin^(bs.length) * prodFactor bs < (xmin + 1)^(bs.length) * 3^(sumR bs) * prodU bs。 -/
private theorem list_sdw_lt {xmin : Nat} (hxmin : 1 ≤ xmin) :
    ∀ (b0 : Block) (bs : List Block),
      AllMinBound xmin (b0 :: bs) →
      xmin ^ (b0 :: bs).length * prodFactor (b0 :: bs) <
        (xmin + 1) ^ (b0 :: bs).length * 3 ^ sumR (b0 :: bs) * prodU (b0 :: bs) := by
  intro b0 bs
  induction bs generalizing b0 with
  | nil =>
    rintro ⟨_, hbound, _⟩
    simp only [List.length_singleton, Nat.pow_one, prodFactor, sumR, prodU, Nat.add_zero, Nat.mul_one]
    have hlt := single_block_sdw_lt hxmin hbound
    rw [Nat.mul_assoc]
    exact hlt
  | cons b1 rest ih =>
    rintro ⟨hu0, hbound0, hrest⟩
    have htail := ih b1 hrest
    have hhead := single_block_sdw_lt hxmin hbound0
    have hlen : (b0 :: b1 :: rest).length = (b1 :: rest).length + 1 := rfl
    rw [hlen, Nat.pow_succ, Nat.pow_succ]
    simp only [prodFactor, sumR, prodU]
    rw [Nat.pow_add]
    have hpos_head_rhs : 0 < (xmin + 1) * (3 ^ b0.r * b0.u) := by
      have h3pos : 0 < 3 ^ b0.r := Nat.pow_pos (by decide)
      exact Nat.mul_pos (by omega) (Nat.mul_pos h3pos (by omega))
    have hpos_tail_lhs : 0 < xmin ^ (b1 :: rest).length * prodFactor (b1 :: rest) := by
      have hxpow : 0 < xmin ^ (b1 :: rest).length := Nat.pow_pos (by omega)
      have hpf : ∀ l : List Block, AllMinBound xmin l → 0 < prodFactor l := by
        intro l
        induction l with
        | nil => intro _; decide
        | cons x xs ihx =>
          rintro ⟨hux, _, hxs⟩
          simp only [prodFactor]
          have h3p : 0 < 3 ^ x.r := Nat.pow_pos (by decide)
          have h2p : 1 ≤ 2 ^ x.e := Nat.pow_pos (by decide)
          have hf1 : 0 < 3 ^ x.r * x.u + 2 ^ x.e - 1 := by
            have : 1 ≤ 3 ^ x.r * x.u := Nat.mul_pos h3p (by omega)
            omega
          exact Nat.mul_pos hf1 (ihx hxs)
      exact Nat.mul_pos hxpow (hpf (b1 :: rest) hrest)
    have hmul_lt :
        (xmin * (3 ^ b0.r * b0.u + 2 ^ b0.e - 1)) *
          (xmin ^ (b1 :: rest).length * prodFactor (b1 :: rest)) <
        ((xmin + 1) * (3 ^ b0.r * b0.u)) *
          ((xmin + 1) ^ (b1 :: rest).length * 3 ^ sumR (b1 :: rest) * prodU (b1 :: rest)) := by
      have h1 :
          (xmin * (3 ^ b0.r * b0.u + 2 ^ b0.e - 1)) *
            (xmin ^ (b1 :: rest).length * prodFactor (b1 :: rest)) <
          ((xmin + 1) * (3 ^ b0.r * b0.u)) *
            (xmin ^ (b1 :: rest).length * prodFactor (b1 :: rest)) :=
        Nat.mul_lt_mul_of_pos_right hhead hpos_tail_lhs
      have h2 :
          ((xmin + 1) * (3 ^ b0.r * b0.u)) *
            (xmin ^ (b1 :: rest).length * prodFactor (b1 :: rest)) <
          ((xmin + 1) * (3 ^ b0.r * b0.u)) *
            ((xmin + 1) ^ (b1 :: rest).length * 3 ^ sumR (b1 :: rest) * prodU (b1 :: rest)) :=
        Nat.mul_lt_mul_of_pos_left htail hpos_head_rhs
      exact Nat.lt_trans h1 h2
    have hL :
        xmin ^ (b1 :: rest).length * xmin *
          ((3 ^ b0.r * b0.u + 2 ^ b0.e - 1) * prodFactor (b1 :: rest)) =
        (xmin * (3 ^ b0.r * b0.u + 2 ^ b0.e - 1)) *
          (xmin ^ (b1 :: rest).length * prodFactor (b1 :: rest)) := by
      ac_rfl
    have hR :
        (xmin + 1) ^ (b1 :: rest).length * (xmin + 1) * (3 ^ b0.r * 3 ^ sumR (b1 :: rest)) *
          (b0.u * prodU (b1 :: rest)) =
        ((xmin + 1) * (3 ^ b0.r * b0.u)) *
          ((xmin + 1) ^ (b1 :: rest).length * 3 ^ sumR (b1 :: rest) * prodU (b1 :: rest)) := by
      ac_rfl
    dsimp only [prodFactor, sumR, prodU] at hL hR hmul_lt
    rw [hL, hR]
    exact hmul_lt

/-- **纯自然数版 Simons–de Weger m-块循环主不等式**：
    对任意 m 块正整数循环（最小元素下界为 xmin ≥ 1），精确满足：
      2^(∑ (r_i + e_i)) * xmin^m < 3^(∑ r_i) * (xmin + 1)^m。 -/
theorem m_block_simons_de_weger_ineq (b0 : Block) (bs : List Block) (xmin : Nat)
    (hxmin : 1 ≤ xmin)
    (hbound : AllMinBound xmin (b0 :: bs))
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    2 ^ sumRE (b0 :: bs) * xmin ^ (b0 :: bs).length <
      3 ^ sumR (b0 :: bs) * (xmin + 1) ^ (b0 :: bs).length := by
  have hu0 : 1 ≤ b0.u := hbound.1
  have hprod := m_block_circuit_product b0 bs hu0 hcyc
  have hlt := list_sdw_lt hxmin b0 bs hbound
  rw [← hprod] at hlt
  have hpu_pos : 0 < prodU (b0 :: bs) := prodU_pos_of_allMin hbound
  have hL : xmin ^ (b0 :: bs).length * (2 ^ sumRE (b0 :: bs) * prodU (b0 :: bs)) =
      (2 ^ sumRE (b0 :: bs) * xmin ^ (b0 :: bs).length) * prodU (b0 :: bs) := by
    ac_rfl
  have hR : (xmin + 1) ^ (b0 :: bs).length * 3 ^ sumR (b0 :: bs) * prodU (b0 :: bs) =
      (3 ^ sumR (b0 :: bs) * (xmin + 1) ^ (b0 :: bs).length) * prodU (b0 :: bs) := by
    ac_rfl
  rw [hL, hR] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- 5. GCD 守恒定理：在任意块跃迁 2^(e+r') u' + 1 = 3^r u + 2^e 中，
    若 d ∣ u 且 d ∣ u'，则 d ∣ (2^e - 1)。 -/
theorem block_transition_gcd_dvd {d r e r' u u' : Nat}
    (hdu : d ∣ u) (hdu' : d ∣ u')
    (htr : 2 ^ (e + r') * u' + 1 = 3 ^ r * u + 2 ^ e) :
    d ∣ (2 ^ e - 1) := by
  rcases hdu with ⟨a, ha⟩
  rcases hdu' with ⟨b, hb⟩
  have h2e : 1 ≤ 2 ^ e := Nat.pow_pos (by decide)
  have hge : 3 ^ r * u ≤ 2 ^ (e + r') * u' := by omega
  have heq : 2 ^ e - 1 = 2 ^ (e + r') * u' - 3 ^ r * u := by omega
  rw [heq, ha, hb]
  refine ⟨2 ^ (e + r') * b - 3 ^ r * a, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  have h1 : d * (2 ^ (e + r') * b) = 2 ^ (e + r') * (d * b) := by ac_rfl
  have h2 : d * (3 ^ r * a) = 3 ^ r * (d * a) := by ac_rfl
  rw [h1, h2]

/-- 6. 精确 3-adic 传递律：
    在任意块跃迁 2^(e+r') u' + 1 = 3^r u + 2^e（r ≥ 1）中，
      3 ∣ u'  ⇔  e 为偶数。 -/
private theorem pow2_mod3 (n : Nat) :
    (n % 2 = 0 → 2 ^ n % 3 = 1) ∧ (n % 2 = 1 → 2 ^ n % 3 = 2) := by
  induction n with
  | zero =>
    constructor
    · intro _; decide
    · intro h; omega
  | succ n ih =>
    rw [Nat.pow_succ]
    constructor
    · intro h
      have hodd : n % 2 = 1 := by omega
      have h2 := ih.2 hodd
      omega
    · intro h
      have hev : n % 2 = 0 := by omega
      have h1 := ih.1 hev
      omega

theorem block_transition_mod3_iff {r e r' u u' : Nat} (hr : 1 ≤ r)
    (htr : 2 ^ (e + r') * u' + 1 = 3 ^ r * u + 2 ^ e) :
    u' % 3 = 0 ↔ e % 2 = 0 := by
  have h3dvd : (3 ^ r * u) % 3 = 0 := by
    have hpow : 3 ^ r = 3 * 3 ^ (r - 1) := by
      have : r = (r - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_assoc]
    omega
  have hmod_eq : (2 ^ (e + r') * u' + 1) % 3 = 2 ^ e % 3 := by
    rw [htr]
    omega
  have hcop : 2 ^ (e + r') % 3 = 1 ∨ 2 ^ (e + r') % 3 = 2 := by
    by_cases hpar : (e + r') % 2 = 0
    · left; exact (pow2_mod3 (e + r')).1 hpar
    · right; exact (pow2_mod3 (e + r')).2 (by omega)
  have hprod_mod : (2 ^ (e + r') * u') % 3 = ((2 ^ (e + r') % 3) * (u' % 3)) % 3 :=
    Nat.mul_mod _ _ 3
  constructor
  · intro hu'0
    rw [hu'0] at hprod_mod
    have h2e1 : 2 ^ e % 3 = 1 := by omega
    by_cases he : e % 2 = 0
    · exact he
    · have := (pow2_mod3 e).2 (by omega)
      omega
  · intro he0
    have h2e1 := (pow2_mod3 e).1 he0
    rcases hcop with hc1 | hc2
    · rw [hc1] at hprod_mod
      omega
    · rw [hc2] at hprod_mod
      omega

end CollatzResearch
