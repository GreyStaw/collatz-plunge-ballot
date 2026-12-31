import CollatzResearch.EliahouTightFareyAndBillionStepExclusion
import CollatzResearch.UnimodalFinitenessAndHotBlockBounds
import CollatzResearch.BlockCircuitExact

/-!
# 文献基准 1：Steiner (1977) —— 不存在非平凡 1-cycle

R. P. Steiner, "A theorem on the Syracuse problem", Proc. 7th Manitoba Conf. (1977)：
`3n+1` 映射唯一的 1-cycle（只有一个局部极小值，即一个块 = r 次奇步后接 e 次偶步）是平凡循环 `1 → 2 → 1`。

本文件给出两层结果：
* `steiner_unconditional_below`：**无任何外挂假设**，对 `r < 623,217,985` 成立；
* `steiner_no_nontrivial_one_cycle`：外挂 Rhin (1987) 有效无理测度 `Log23IrrationalityMeasure 14 458`，对一切 `r` 成立。

**诚实定位**：对 m = 1，决定性的步骤是经典的连分数 / 线性对数形式论证（Farey 证书即 `log₂ 3` 的
最佳上逼近认证）。本文件检验的是形式化管线的保真度，而非“新工具”的威力。

隔离约定：本文件不进入根导入 `CollatzResearch.lean`，用 `lake env lean Benchmarks/Steiner.lean` 单独编译。
-/

namespace CollatzBenchmarks

open CollatzResearch

/-! ## 第一节：1-cycle 方程与 Steiner 间隙 -/

/-- 一般间隙引理：若 `Q * P * u + 1 = T * u + P`（`u ≥ 1`, `P ≥ 2`），则 `T < Q * P < T + P`。 -/
theorem one_cycle_gap {Q T P u : Nat} (hu : 1 ≤ u) (hP : 2 ≤ P)
    (heq : Q * P * u + 1 = T * u + P) : T < Q * P ∧ Q * P < T + P := by
  constructor
  · apply Nat.lt_of_not_le
    intro h
    have : Q * P * u ≤ T * u := Nat.mul_le_mul_right u h
    omega
  · apply Nat.lt_of_not_le
    intro h
    have h1 : (T + P) * u ≤ Q * P * u := Nat.mul_le_mul_right u h
    have h2 : P ≤ P * u := Nat.le_mul_of_pos_right P (by omega)
    rw [Nat.add_mul] at h1
    omega

/-- 单块 `ValidChain` 的显式方程。 -/
theorem one_cycle_eq {b0 : Block} (hcyc : ValidChain [b0] b0.r b0.u) :
    1 ≤ b0.e ∧ 2 ^ b0.r * 2 ^ b0.e * b0.u + 1 = 3 ^ b0.r * b0.u + 2 ^ b0.e := by
  have h : 1 ≤ b0.e ∧ 2 ^ (b0.e + b0.r) * b0.u + 1 = 3 ^ b0.r * b0.u + 2 ^ b0.e := hcyc
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [Nat.pow_add, Nat.mul_comm (2 ^ b0.e) (2 ^ b0.r)] at h2
  exact h2

/-- 1-cycle 的 Steiner 间隙：`3^r < 2^r 2^e < 3^r + 2^e`。 -/
theorem one_cycle_gap_of_chain {b0 : Block} (hpos : 1 ≤ b0.r ∧ 1 ≤ b0.e ∧ 1 ≤ b0.u)
    (hcyc : ValidChain [b0] b0.r b0.u) :
    3 ^ b0.r < 2 ^ b0.r * 2 ^ b0.e ∧ 2 ^ b0.r * 2 ^ b0.e < 3 ^ b0.r + 2 ^ b0.e := by
  obtain ⟨he, heq⟩ := one_cycle_eq hcyc
  have hP : 2 ^ 1 ≤ 2 ^ b0.e := Nat.pow_le_pow_right (by decide) he
  exact one_cycle_gap hpos.2.2 (by simpa using hP) heq

/-- `2 ≤ r ≤ 6` 时 Steiner 间隙内不存在整数 `P`（连 2 的幂都不必用到）。 -/
theorem small_r_gap_impossible (r P : Nat) (hr2 : 2 ≤ r) (hr6 : r ≤ 6)
    (h1 : 3 ^ r < 2 ^ r * P) (h2 : 2 ^ r * P < 3 ^ r + P) : False := by
  obtain rfl | rfl | rfl | rfl | rfl : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  · rw [show (3 : Nat) ^ 2 = 9 from rfl, show (2 : Nat) ^ 2 = 4 from rfl] at h1 h2; omega
  · rw [show (3 : Nat) ^ 3 = 27 from rfl, show (2 : Nat) ^ 3 = 8 from rfl] at h1 h2; omega
  · rw [show (3 : Nat) ^ 4 = 81 from rfl, show (2 : Nat) ^ 4 = 16 from rfl] at h1 h2; omega
  · rw [show (3 : Nat) ^ 5 = 243 from rfl, show (2 : Nat) ^ 5 = 32 from rfl] at h1 h2; omega
  · rw [show (3 : Nat) ^ 6 = 729 from rfl, show (2 : Nat) ^ 6 = 64 from rfl] at h1 h2; omega

/-! ## 第二节：无条件层（`r < 623,217,985`，零 Rhin） -/

/-- **无条件 Steiner（`r < 623,217,985`）**：任何块长 `r < 623,217,985` 的 1-cycle 都是平凡循环。 -/
theorem steiner_unconditional_below (b0 : Block) (hpos : 1 ≤ b0.r ∧ 1 ≤ b0.e ∧ 1 ≤ b0.u)
    (hcyc : ValidChain [b0] b0.r b0.u) (hr : b0.r < 623217985) : blockX b0 = 1 := by
  have hgap := one_cycle_gap_of_chain hpos hcyc
  have hcon : 3 ^ b0.r < 2 ^ (b0.r + b0.e) := by rw [Nat.pow_add]; exact hgap.1
  have hpos' : ∀ b ∈ [b0], 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u := by
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact hpos
  have hxdef : blockX b0 = 2 ^ b0.r * b0.u - 1 := rfl
  have h2r : 2 ^ b0.r ≤ 2 ^ b0.r * b0.u := Nat.le_mul_of_pos_right _ (by omega)
  by_cases hr94 : b0.r < 94
  · have hm := farey_milestone_94
    have hcold : ∀ b ∈ [b0], IsColdBlock 87 b := by
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact farey_contractive_is_cold hm.best hm.hmargin b hpos.1 hr94 hcon
    have hx : blockX b0 ≤ 87 := cycle_x0_le_of_all_c_cold 87 b0 [] hpos' hcyc hcold
    have hr6 : b0.r ≤ 6 := by
      apply Nat.le_of_not_lt
      intro h
      have h7 : 2 ^ 7 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide) h
      have : (2 : Nat) ^ 7 = 128 := rfl
      omega
    by_cases hr1 : b0.r = 1
    · have h : 1 ≤ b0.e ∧ 2 ^ (b0.e + b0.r) * b0.u + 1 = 3 ^ b0.r * b0.u + 2 ^ b0.e := hcyc
      rw [hr1, Nat.add_comm b0.e 1] at h
      obtain ⟨_, hu1⟩ := steiner_r1_unique h.1 hpos.2.2 h.2
      rw [hxdef, hr1, hu1]
    · exact absurd (small_r_gap_impossible b0.r (2 ^ b0.e) (by omega) hr6 hgap.1 hgap.2) id
  · have hm := farey_milestone_623217985
    have hcold : ∀ b ∈ [b0], IsColdBlock 9447915811 b := by
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact farey_contractive_is_cold (pU := 630138897) (qU := 397573379) (R := 623217985)
        (c := 9447915811) hm.best hm.hmargin b hpos.1 hr hcon
    have hx : blockX b0 ≤ 9447915811 := cycle_x0_le_of_all_c_cold _ b0 [] hpos' hcyc hcold
    have h34 : 2 ^ 34 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide) (by omega)
    have : (2 : Nat) ^ 34 = 17179869184 := rfl
    omega

/-! ## 第三节：显式阈值引理（Rhin 层所需的唯一新算术） -/

/-- 纯 `Nat` 伯努利型不等式：`j ≤ a → (a + 1)^j * (a - j) ≤ a^(j + 1)`。 -/
theorem pow_succ_mul_sub_le (a : Nat) : ∀ j : Nat, j ≤ a → (a + 1) ^ j * (a - j) ≤ a ^ (j + 1)
  | 0, _ => by simp
  | j + 1, h => by
    have ih := pow_succ_mul_sub_le a j (by omega)
    obtain ⟨d, hd⟩ : ∃ d, a = j + 1 + d := ⟨a - (j + 1), by omega⟩
    have hs1 : a - (j + 1) = d := by omega
    have hs2 : a - j = d + 1 := by omega
    rw [hs2] at ih
    rw [hs1]
    have key : (a + 1) * d ≤ a * (d + 1) := by
      rw [Nat.add_mul, Nat.mul_add]
      omega
    calc (a + 1) ^ (j + 1) * d = (a + 1) ^ j * ((a + 1) * d) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (a + 1) ^ j * (a * (d + 1)) := Nat.mul_le_mul_left _ key
      _ = a * ((a + 1) ^ j * (d + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm ((a + 1) ^ j) a, Nat.mul_assoc]
      _ ≤ a * a ^ (j + 1) := Nat.mul_le_mul_left _ ih
      _ = a ^ (j + 1 + 1) := by rw [Nat.pow_succ a (j + 1), Nat.mul_comm]

/-- `r ≥ 28 → (r + 1)^14 ≤ 2 r^14`。 -/
theorem pow14_step (r : Nat) (hr : 28 ≤ r) : (r + 1) ^ 14 ≤ 2 * r ^ 14 := by
  have h := pow_succ_mul_sub_le r 14 (by omega)
  have h3 : (r + 1) ^ 14 * r ≤ 2 * r ^ 14 * r := by
    calc (r + 1) ^ 14 * r ≤ (r + 1) ^ 14 * (2 * (r - 14)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * ((r + 1) ^ 14 * (r - 14)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm ((r + 1) ^ 14) 2, Nat.mul_assoc]
      _ ≤ 2 * r ^ (14 + 1) := Nat.mul_le_mul_left _ h
      _ = 2 * r ^ 14 * r := by rw [Nat.pow_succ, Nat.mul_assoc]
  have h3' : r * (r + 1) ^ 14 ≤ r * (2 * r ^ 14) := by
    rw [Nat.mul_comm r, Nat.mul_comm r]; exact h3
  exact Nat.le_of_mul_le_mul_left h3' (by omega)

/-- **显式阈值**：对一切 `r ≥ 256`，`458 * (5 r)^14 < 2^(r - 1)`。基例由内核 GMP 算术判定，归纳步纯 `Nat`。 -/
theorem rhin_threshold (d : Nat) : 458 * (5 * (256 + d)) ^ 14 < 2 ^ (256 + d - 1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hstep := pow14_step (256 + d) (by omega)
    rw [Nat.mul_pow] at ih
    have e1 : (5 * (256 + (d + 1))) ^ 14 = 5 ^ 14 * (256 + d + 1) ^ 14 := Nat.mul_pow _ _ _
    have e3 : 2 ^ (256 + (d + 1) - 1) = 2 * 2 ^ (256 + d - 1) := by
      have : 256 + (d + 1) - 1 = (256 + d - 1) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [e1, e3]
    have h4 : 458 * (5 ^ 14 * (256 + d + 1) ^ 14) ≤ 2 * (458 * (5 ^ 14 * (256 + d) ^ 14)) := by
      calc 458 * (5 ^ 14 * (256 + d + 1) ^ 14)
          ≤ 458 * (5 ^ 14 * (2 * (256 + d) ^ 14)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hstep)
        _ = 2 * (458 * (5 ^ 14 * (256 + d) ^ 14)) := by
            rw [Nat.mul_left_comm (5 ^ 14) 2, Nat.mul_left_comm 458 2]
    omega

/-! ## 第四节：完整 Steiner 定理（Rhin 1987 条件） -/

/-- **Steiner (1977)，Rhin 条件版**：在 `Log23IrrationalityMeasure 14 458`（Rhin 1987 已证的有效界，
    本库作为外挂参数）下，任何 1-cycle 都是平凡循环 `blockX b0 = 1`。
    `r < 623,217,985` 部分不使用 `hlog`（见 `steiner_unconditional_below`）。 -/
theorem steiner_no_nontrivial_one_cycle (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (hpos : 1 ≤ b0.r ∧ 1 ≤ b0.e ∧ 1 ≤ b0.u)
    (hcyc : ValidChain [b0] b0.r b0.u) : blockX b0 = 1 := by
  by_cases hr : b0.r < 623217985
  · exact steiner_unconditional_below b0 hpos hcyc hr
  · exfalso
    have hpos' : ∀ b ∈ [b0], 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u := by
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact hpos
    have hxdef : blockX b0 = 2 ^ b0.r * b0.u - 1 := rfl
    have h2r : 2 ^ b0.r ≤ 2 ^ b0.r * b0.u := Nat.le_mul_of_pos_right _ (by omega)
    have h4 : 2 ^ 2 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide) (by omega)
    have hnt : 1 < blockX b0 := by
      have : (2 : Nat) ^ 2 = 4 := rfl
      omega
    have hb := unimodal_exp_vs_poly_baker_bound b0 [] hlog hpos' hcyc hnt
      (by intro b hb; simp at hb)
    have ht := rhin_threshold (b0.r - 256)
    have hr' : 256 + (b0.r - 256) = b0.r := by omega
    rw [hr'] at ht
    have hu : 2 ^ (b0.r - 1) ≤ 2 ^ (b0.r - 1) * b0.u := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-! ## 第五节：迭代映射形式的推论 -/

/-- **推论**：在 Rhin 条件下，任何非平凡 Collatz 循环（以其极小元 `n ≥ 2` 为起点）的块分解至少含两个块。 -/
theorem nontrivial_cycle_has_at_least_two_blocks (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    ∃ (b0 : Block) (rest : List Block), n = 2 ^ b0.r * b0.u - 1 ∧
      ValidChain (b0 :: rest) b0.r b0.u ∧ rest ≠ [] := by
  obtain ⟨b0, rest, hn0, hpos, _, _, hch, h3⟩ := iterT_min_cycle_to_validChain hn hk hcyc hmin
  refine ⟨b0, rest, hn0, hch, ?_⟩
  intro hnil
  subst hnil
  have h1 := steiner_no_nontrivial_one_cycle hlog b0 (hpos b0 (by simp)) hch
  have hx : blockX b0 = 2 ^ b0.r * b0.u - 1 := rfl
  omega

end CollatzBenchmarks
