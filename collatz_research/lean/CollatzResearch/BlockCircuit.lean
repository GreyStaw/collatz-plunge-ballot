import CollatzResearch.Core

namespace CollatzResearch

/-!
# (n+1)-移位乘性游程、Steiner 1-Cycle 归约与 m-块循环乘积定理

本模块形式化半壁 II（排除正整数非平凡循环）的精确指数丢番图骨架：
1. 若 n + 1 = 2^r * u，则连续 r 步后精确满足 iterT r n + 1 = 3^r * u（纯乘性，无 +1 项！）。
2. 若随后连续除以 2^e 回到起点（Steiner 1-cycle），则精确满足：
     2^(r + e) * u + 1 = 3^r * u + 2^e
   以及指数间隙夹逼：
     3^r < 2^(r + e) < 3^r + 2^e。
3. 任意 m-块循环（块参数 (r_i, e_i, u_i) 满足 2^(e_i + r_{i+1}) u_{i+1} + 1 = 3^(r_i) u_i + 2^(e_i)）
   精确满足全局乘积恒等式：
     2^(∑ (r_i + e_i)) * ∏ u_i = ∏ (3^(r_i) * u_i + 2^(e_i) - 1)。
-/

/-- 单步 (n+1)-移位乘性恒等式：若 n + 1 = 2 * m，则 T(n) + 1 = 3 * m。 -/
theorem T_add_one_of_two_mul {n m : Nat} (h : n + 1 = 2 * m) :
    T n + 1 = 3 * m := by
  have hodd : n % 2 ≠ 0 := by omega
  unfold T
  simp [hodd]
  omega

/-- 连续 r 个奇数步的精确乘性定理：
    若 n + 1 = 2^r * u（u ≥ 1），则 iterT r n + 1 = 3^r * u。 -/
theorem odd_run_exact (r : Nat) :
    ∀ {n u : Nat}, 1 ≤ u → n + 1 = 2 ^ r * u → iterT r n + 1 = 3 ^ r * u := by
  induction r with
  | zero =>
    intro n u _ h
    simpa [iterT] using h
  | succ r ih =>
    intro n u hu h
    rw [iterT]
    have hpow : 2 ^ (r + 1) * u = 2 * (2 ^ r * u) := by
      rw [Nat.pow_succ]
      rw [Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc]
    rw [hpow] at h
    have hstep := T_add_one_of_two_mul h
    have hnext : T n + 1 = 2 ^ r * (3 * u) := by
      rw [hstep]
      rw [Nat.mul_comm 3 (2 ^ r * u), Nat.mul_assoc, Nat.mul_comm u 3]
    have h3u : 1 ≤ 3 * u := by omega
    have hres := ih h3u hnext
    rw [hres, Nat.pow_succ]
    rw [Nat.mul_assoc, Nat.mul_comm 3 u, ← Nat.mul_assoc]

/-- 连续 e 个偶数步的精确整除定理：若 x = 2^e * y，则 iterT e x = y。 -/
theorem even_run_exact (e : Nat) :
    ∀ {x y : Nat}, x = 2 ^ e * y → iterT e x = y := by
  induction e with
  | zero =>
    intro x y h
    simpa [iterT] using h
  | succ e ih =>
    intro x y h
    rw [iterT]
    have hpow : 2 ^ (e + 1) * y = 2 * (2 ^ e * y) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    rw [hpow] at h
    rw [h, T_even]
    exact ih rfl

/-- 单个完整 (r 奇, e 偶) 块的精确跃迁方程：
    若 x + 1 = 2^r * u（u ≥ 1），且经过 r 个奇数步后能被 2^e 整除到达 y（y + 1 = 2^r' * u'），
    则 2^(e + r') * u' + 1 = 3^r * u + 2^e。 -/
theorem block_transition_eq {r e r' u u' x y : Nat}
    (hu : 1 ≤ u)
    (hx : x + 1 = 2 ^ r * u)
    (heven : iterT r x = 2 ^ e * y)
    (hy : y + 1 = 2 ^ r' * u') :
    2 ^ (e + r') * u' + 1 = 3 ^ r * u + 2 ^ e := by
  have hodd := odd_run_exact r hu hx
  rw [heven] at hodd
  have hmul : 2 ^ e * (y + 1) = 2 ^ e * (2 ^ r' * u') := congrArg (2 ^ e * ·) hy
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_add] at hmul
  omega

/-- Steiner 1-Cycle 精确归约定理（零减法下溢形式）：
    若 (r, e, u) 构成一个 1-cycle（r ≥ 1, e ≥ 1, u ≥ 1, x + 1 = 2^r * u, iterT r x = 2^e * x），
    则：
    1) 精确丢番图方程：2^(r + e) * u + 1 = 3^r * u + 2^e
       （等价于 (2^(r+e) - 3^r) * u = 2^e - 1）
    2) 精确指数间隙夹逼：3^r < 2^(r + e) 且 2^(r + e) < 3^r + 2^e。 -/
theorem steiner_one_cycle_reduction {r e u x : Nat}
    (he : 1 ≤ e) (hu : 1 ≤ u)
    (hx : x + 1 = 2 ^ r * u)
    (hcyc : iterT r x = 2 ^ e * x) :
    (2 ^ (r + e) * u + 1 = 3 ^ r * u + 2 ^ e) ∧
    (3 ^ r < 2 ^ (r + e) ∧ 2 ^ (r + e) < 3 ^ r + 2 ^ e) := by
  have htr := block_transition_eq hu hx hcyc hx
  rw [Nat.add_comm e r] at htr
  have h2e_ge2 : 2 ≤ 2 ^ e := by
    have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
    simpa using this
  have hlt1 : 3 ^ r * u < 2 ^ (r + e) * u := by omega
  have hgt : 3 ^ r < 2 ^ (r + e) := Nat.lt_of_mul_lt_mul_right hlt1
  have hgap : 2 ^ (r + e) < 3 ^ r + 2 ^ e := by
    -- 由 (2^(r+e) - 3^r) * u = 2^e - 1 且 u ≥ 1，得 2^(r+e) - 3^r ≤ 2^e - 1 < 2^e
    have hmul_le : (2 ^ (r + e) - 3 ^ r) * 1 ≤ (2 ^ (r + e) - 3 ^ r) * u :=
      Nat.mul_le_mul_left _ hu
    have hmul_eq : (2 ^ (r + e) - 3 ^ r) * u = 2 ^ e - 1 := by
      rw [Nat.mul_sub_right_distrib]
      omega
    omega
  exact ⟨htr, hgt, hgap⟩

/-- m-块循环电路的一条块数据：(r_i, e_i, u_i)。 -/
structure Block where
  r : Nat
  e : Nat
  u : Nat

/-- 乘积辅助函数：将块链的乘积恒等式归纳到底层列表。 -/
def sumRE : List Block → Nat
  | [] => 0
  | b :: bs => (b.r + b.e) + sumRE bs

def prodU : List Block → Nat
  | [] => 1
  | b :: bs => b.u * prodU bs

def prodFactor : List Block → Nat
  | [] => 1
  | b :: bs => (3 ^ b.r * b.u + 2 ^ b.e - 1) * prodFactor bs

/-- 链式块乘积引理：若链表中每个块满足
    2^(e_i + r_{next}) * u_{next} = 3^(r_i) * u_i + 2^(e_i) - 1，
    则对任意链首尾 (r_head, u_head) 与 (r_tail, u_tail) 有精确乘积恒等式。 -/
def ValidChain : List Block → Nat → Nat → Prop
  | [], _, _ => True
  | [b], r_end, u_end =>
      1 ≤ b.e ∧ 2 ^ (b.e + r_end) * u_end + 1 = 3 ^ b.r * b.u + 2 ^ b.e
  | b₁ :: b₂ :: bs, r_end, u_end =>
      1 ≤ b₁.e ∧
      2 ^ (b₁.e + b₂.r) * b₂.u + 1 = 3 ^ b₁.r * b₁.u + 2 ^ b₁.e ∧
      ValidChain (b₂ :: bs) r_end u_end

private theorem chain_product_aux :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      match bs with
      | [] => True
      | b0 :: _ =>
          2 ^ (sumRE bs + r_end - b0.r) * (prodU bs * u_end) =
          b0.u * prodFactor bs := by
  intro bs
  induction bs with
  | nil =>
    intro _ _ _
    trivial
  | cons b₁ rest ih =>
    intro r_end u_end hvalid
    cases rest with
    | nil =>
      rcases hvalid with ⟨he1, heq1⟩
      have h2e : 1 ≤ 2 ^ b₁.e := Nat.pow_pos (by decide)
      have hsub : b₁.r + b₁.e + 0 + r_end - b₁.r = b₁.e + r_end := by omega
      simp only [sumRE, prodU, prodFactor, Nat.mul_one]
      rw [hsub]
      have hfac : 2 ^ (b₁.e + r_end) * u_end = 3 ^ b₁.r * b₁.u + 2 ^ b₁.e - 1 := by omega
      calc 2 ^ (b₁.e + r_end) * (b₁.u * u_end)
          = b₁.u * (2 ^ (b₁.e + r_end) * u_end) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (b₁.e + r_end)) b₁.u, Nat.mul_assoc]
        _ = b₁.u * (3 ^ b₁.r * b₁.u + 2 ^ b₁.e - 1) := by rw [hfac]
    | cons b₂ bs =>
      rcases hvalid with ⟨he1, heq1, hrest⟩
      have ih' := ih r_end u_end hrest
      simp only [sumRE, prodU, prodFactor] at ih' ⊢
      have hfac1 : 2 ^ (b₁.e + b₂.r) * b₂.u = 3 ^ b₁.r * b₁.u + 2 ^ b₁.e - 1 := by omega
      have hexp_sum :
          (b₁.r + b₁.e) + ((b₂.r + b₂.e) + sumRE bs) + r_end - b₁.r =
          (b₁.e + b₂.r) + ((b₂.r + b₂.e) + sumRE bs + r_end - b₂.r) := by omega
      rw [hexp_sum, Nat.pow_add]
      have hstep :
          2 ^ (b₁.e + b₂.r) * 2 ^ ((b₂.r + b₂.e) + sumRE bs + r_end - b₂.r) *
            (b₁.u * (b₂.u * prodU bs) * u_end) =
          b₁.u * (2 ^ (b₁.e + b₂.r) *
            (2 ^ ((b₂.r + b₂.e) + sumRE bs + r_end - b₂.r) * (b₂.u * prodU bs * u_end))) := by
        rw [Nat.mul_assoc (2 ^ (b₁.e + b₂.r)), Nat.mul_assoc b₁.u (b₂.u * prodU bs) u_end]
        rw [Nat.mul_left_comm (2 ^ ((b₂.r + b₂.e) + sumRE bs + r_end - b₂.r)) b₁.u (b₂.u * prodU bs * u_end)]
        rw [Nat.mul_left_comm (2 ^ (b₁.e + b₂.r)) b₁.u _]
      rw [hstep, ih']
      have hstep2 :
          b₁.u * (2 ^ (b₁.e + b₂.r) * (b₂.u * ((3 ^ b₂.r * b₂.u + 2 ^ b₂.e - 1) * prodFactor bs))) =
          b₁.u * ((2 ^ (b₁.e + b₂.r) * b₂.u) * ((3 ^ b₂.r * b₂.u + 2 ^ b₂.e - 1) * prodFactor bs)) := by
        rw [Nat.mul_assoc (2 ^ (b₁.e + b₂.r)) b₂.u _]
      rw [hstep2, hfac1]

/-- **全局 m-块循环精确乘积定理**：
    对任意闭合的 m-块正整数循环（首块为 b0，链尾接回 b0，且 b0.u ≥ 1），
    精确满足全局丢番图乘积恒等式：
      2^(∑ (r_i + e_i)) * ∏ u_i = ∏ (3^(r_i) * u_i + 2^(e_i) - 1)。 -/
theorem m_block_circuit_product (b0 : Block) (bs : List Block)
    (hu0 : 1 ≤ b0.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    2 ^ sumRE (b0 :: bs) * prodU (b0 :: bs) = prodFactor (b0 :: bs) := by
  have haux := chain_product_aux (b0 :: bs) b0.r b0.u hcyc
  dsimp only at haux
  have hexp : sumRE (b0 :: bs) + b0.r - b0.r = sumRE (b0 :: bs) := by omega
  rw [hexp] at haux
  have hcomm : 2 ^ sumRE (b0 :: bs) * (prodU (b0 :: bs) * b0.u) =
      b0.u * (2 ^ sumRE (b0 :: bs) * prodU (b0 :: bs)) := by
    rw [Nat.mul_comm (prodU (b0 :: bs)) b0.u, Nat.mul_left_comm]
  rw [hcomm] at haux
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < b0.u) haux

end CollatzResearch
