import CollatzResearch.EliahouTightFareyAndBillionStepExclusion
import CollatzResearch.CycleValleyStratificationAndSharpZeroRhinForcing
import CollatzResearch.BlockCircuitExact

/-!
# 文献基准 2：Simons (2005) —— 不存在非平凡 2-cycle

J. L. Simons, "On the nonexistence of 2-cycles for the 3x+1 problem",
Math. Comp. 74 (2005), 1565–1572：
`3n+1` 映射在一切正整数 `n ≥ 2` 上不存在任何非平凡 2-块循环（2-cycle，即由两个块
`b0, b1` 组成的闭合 `ValidChain [b0, b1]`）。

本文件完全在纯 `Init` Lean 4 内核中形式化（零 Mathlib、零 `sorry`、零 `native_decide`、
零大区间或 `u` 穷举），且**不依赖 Barina `n < 2^68` 计算下界**，给出两层结果：
* `simons_unconditional_below_S` / `simons_unconditional_below_len2`：**无任何外挂假设**，
  分别对 `b0.r + b1.r < 623,217,985` 与 `len2 (blockX b0) ≤ 239,699,224` 成立；
* `simons_no_nontrivial_two_cycle` 与推论 `nontrivial_cycle_has_at_least_three_blocks`：
  外挂 Rhin (1987) 有效无理测度 `Log23IrrationalityMeasure 14 458`，对一切正整数
  2-块循环成立（任意非平凡循环的块数必 `≥ 3`）。

**诚实定位**：在数学文献中 `m = 2` 已被 Simons (2005)、Simons–de Weger (2005, `m ≤ 68`)
与 Hercher (2023, `m ≤ 91`) 覆盖；本工作严格缩小库内形式化残余集 `R`，补齐纯 `Init` 内核下
一般 `b1.r ≥ 1` 的 2-cycle 形式化空缺，并显式标注外部已证假设 `Log23IrrationalityMeasure 14 458`。

隔离约定：本文件不进入根导入 `CollatzResearch.lean`，用 `lake env lean Benchmarks/Simons2Cycle.lean` 单独编译。
-/

namespace CollatzBenchmarks

open CollatzResearch

/-! ## 第一节：自包含 1-cycle 约简引理（复用于 `blockX b0 = blockX b1` 退化情形） -/

private theorem one_cycle_gap {Q T P u : Nat} (hu : 1 ≤ u) (hP : 2 ≤ P)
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

private theorem one_cycle_eq {b0 : Block} (hcyc : ValidChain [b0] b0.r b0.u) :
    1 ≤ b0.e ∧ 2 ^ b0.r * 2 ^ b0.e * b0.u + 1 = 3 ^ b0.r * b0.u + 2 ^ b0.e := by
  have h : 1 ≤ b0.e ∧ 2 ^ (b0.e + b0.r) * b0.u + 1 = 3 ^ b0.r * b0.u + 2 ^ b0.e := hcyc
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [Nat.pow_add, Nat.mul_comm (2 ^ b0.e) (2 ^ b0.r)] at h2
  exact h2

private theorem one_cycle_gap_of_chain {b0 : Block} (hpos : 1 ≤ b0.r ∧ 1 ≤ b0.e ∧ 1 ≤ b0.u)
    (hcyc : ValidChain [b0] b0.r b0.u) :
    3 ^ b0.r < 2 ^ b0.r * 2 ^ b0.e ∧ 2 ^ b0.r * 2 ^ b0.e < 3 ^ b0.r + 2 ^ b0.e := by
  obtain ⟨he, heq⟩ := one_cycle_eq hcyc
  have hP : 2 ^ 1 ≤ 2 ^ b0.e := Nat.pow_le_pow_right (by decide) he
  exact one_cycle_gap hpos.2.2 (by simpa using hP) heq

private theorem small_r_gap_impossible (r P : Nat) (hr2 : 2 ≤ r) (hr6 : r ≤ 6)
    (h1 : 3 ^ r < 2 ^ r * P) (h2 : 2 ^ r * P < 3 ^ r + P) : False := by
  obtain rfl | rfl | rfl | rfl | rfl : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  · rw [show (3 : Nat) ^ 2 = 9 from rfl, show (2 : Nat) ^ 2 = 4 from rfl] at h1 h2; omega
  · rw [show (3 : Nat) ^ 3 = 27 from rfl, show (2 : Nat) ^ 3 = 8 from rfl] at h1 h2; omega
  · rw [show (3 : Nat) ^ 4 = 81 from rfl, show (2 : Nat) ^ 4 = 16 from rfl] at h1 h2; omega
  · rw [show (3 : Nat) ^ 5 = 243 from rfl, show (2 : Nat) ^ 5 = 32 from rfl] at h1 h2; omega
  · rw [show (3 : Nat) ^ 6 = 729 from rfl, show (2 : Nat) ^ 6 = 64 from rfl] at h1 h2; omega

private theorem one_cycle_unconditional_below (b0 : Block)
    (hpos : 1 ≤ b0.r ∧ 1 ≤ b0.e ∧ 1 ≤ b0.u)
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

private theorem pow_succ_mul_sub_le (a : Nat) :
    ∀ j : Nat, j ≤ a → (a + 1) ^ j * (a - j) ≤ a ^ (j + 1)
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

private theorem pow14_step (r : Nat) (hr : 28 ≤ r) : (r + 1) ^ 14 ≤ 2 * r ^ 14 := by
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

private theorem one_cycle_rhin_threshold (d : Nat) :
    458 * (5 * (256 + d)) ^ 14 < 2 ^ (256 + d - 1) := by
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

private theorem one_cycle_no_nontrivial (hlog : Log23IrrationalityMeasure 14 458)
    (b0 : Block) (hpos : 1 ≤ b0.r ∧ 1 ≤ b0.e ∧ 1 ≤ b0.u)
    (hcyc : ValidChain [b0] b0.r b0.u) : blockX b0 = 1 := by
  by_cases hr : b0.r < 623217985
  · exact one_cycle_unconditional_below b0 hpos hcyc hr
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
    have ht := one_cycle_rhin_threshold (b0.r - 256)
    have hr' : 256 + (b0.r - 256) = b0.r := by omega
    rw [hr'] at ht
    have hu : 2 ^ (b0.r - 1) ≤ 2 ^ (b0.r - 1) * b0.u := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-! ## 第二节：2-cycle 奇偶性、循环对称性与退化情形约简 -/

private theorem pow2_mul_odd_unique_local :
    ∀ (r1 u1 r2 u2 : Nat), u1 % 2 = 1 → u2 % 2 = 1 →
      2 ^ r1 * u1 = 2 ^ r2 * u2 → r1 = r2 ∧ u1 = u2 := by
  intro r1
  induction r1 with
  | zero =>
    intro u1 r2 u2 hu1 hu2 heq
    cases r2 with
    | zero => simpa using heq
    | succ r2' =>
      have hev : (2 ^ (r2' + 1) * u2) % 2 = 0 := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ r2') 2, Nat.mul_assoc]; omega
      simp at heq; omega
  | succ r1 ih =>
    intro u1 r2 u2 hu1 hu2 heq
    cases r2 with
    | zero =>
      have hev : (2 ^ (r1 + 1) * u1) % 2 = 0 := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ r1) 2, Nat.mul_assoc]; omega
      simp at heq; omega
    | succ r2' =>
      rw [Nat.pow_succ, Nat.pow_succ] at heq
      have hL : 2 ^ r1 * 2 * u1 = 2 * (2 ^ r1 * u1) := by ac_rfl
      have hR : 2 ^ r2' * 2 * u2 = 2 * (2 ^ r2' * u2) := by ac_rfl
      rw [hL, hR] at heq
      have hcan := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) heq
      have hres := ih u1 r2' u2 hu1 hu2 hcan
      exact ⟨by omega, hres.2⟩

private theorem pow3_mod2_eq_one (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem pow2_mod2_eq_zero {k : Nat} (hk : 1 ≤ k) : 2 ^ k % 2 = 0 := by
  have hk' : k = (k - 1) + 1 := by omega
  rw [hk', Nat.pow_succ]
  omega

private theorem validChain2_u_odd {b0 b1 : Block}
    (hr0 : 1 ≤ b0.r) (hr1 : 1 ≤ b1.r)
    (hcyc : ValidChain [b0, b1] b0.r b0.u) :
    b0.u % 2 = 1 ∧ b1.u % 2 = 1 := by
  rcases hcyc with ⟨he0, htr0, he1, htr1⟩
  have hmod0 : (2 ^ (b0.e + b1.r) * b1.u + 1) % 2 = (3 ^ b0.r * b0.u + 2 ^ b0.e) % 2 :=
    congrArg (· % 2) htr0
  have hmod1 : (2 ^ (b1.e + b0.r) * b0.u + 1) % 2 = (3 ^ b1.r * b1.u + 2 ^ b1.e) % 2 :=
    congrArg (· % 2) htr1
  have h2a : 2 ^ (b0.e + b1.r) % 2 = 0 := pow2_mod2_eq_zero (by omega)
  have h2b : 2 ^ b0.e % 2 = 0 := pow2_mod2_eq_zero he0
  have h2c : 2 ^ (b1.e + b0.r) % 2 = 0 := pow2_mod2_eq_zero (by omega)
  have h2d : 2 ^ b1.e % 2 = 0 := pow2_mod2_eq_zero he1
  have h3a : 3 ^ b0.r % 2 = 1 := pow3_mod2_eq_one b0.r
  have h3b : 3 ^ b1.r % 2 = 1 := pow3_mod2_eq_one b1.r
  simp only [Nat.add_mod, Nat.mul_mod, h2a, h2b, h2c, h2d, h3a, h3b,
    Nat.zero_mul, Nat.one_mul, Nat.zero_mod, Nat.zero_add, Nat.add_zero] at hmod0 hmod1
  omega

private theorem blockX_ge_one {b : Block} (hr : 1 ≤ b.r) (hu : 1 ≤ b.u) : 1 ≤ blockX b := by
  have h2 : 2 ≤ 2 ^ b.r := by
    have : 2 ^ 1 ≤ 2 ^ b.r := Nat.pow_le_pow_right (by decide) hr
    simpa using this
  have hmul : 2 ≤ 2 ^ b.r * b.u := Nat.le_trans h2 (Nat.le_mul_of_pos_right _ hu)
  dsimp only [blockX]
  omega

private theorem validChain2_swap {b0 b1 : Block}
    (hcyc : ValidChain [b0, b1] b0.r b0.u) :
    ValidChain [b1, b0] b1.r b1.u := by
  rcases hcyc with ⟨h1, h2, h3, h4⟩
  exact ⟨h3, h4, h1, h2⟩

private theorem validChain2_not_x1_eq_one {b0 b1 : Block}
    (hpos0 : 1 ≤ b0.r ∧ 1 ≤ b0.e ∧ 1 ≤ b0.u)
    (hpos1 : 1 ≤ b1.r ∧ 1 ≤ b1.e ∧ 1 ≤ b1.u)
    (hcyc : ValidChain [b0, b1] b0.r b0.u)
    (hx1 : blockX b1 = 1) : blockX b0 = 1 := by
  have hx1_def : blockX b1 = 2 ^ b1.r * b1.u - 1 := rfl
  have h2r1 : 1 ≤ 2 ^ b1.r * b1.u := Nat.mul_pos (Nat.pow_pos (by decide)) hpos1.2.2
  have hprod1 : 2 ^ b1.r * b1.u = 2 := by omega
  have hr1_eq : b1.r = 1 := by
    rcases Nat.lt_or_ge b1.r 2 with h1 | hge
    · omega
    · exfalso
      have h2pow : 4 ≤ 2 ^ b1.r := by
        have : 2 ^ 2 ≤ 2 ^ b1.r := Nat.pow_le_pow_right (by decide) hge
        simpa using this
      have hmul : 4 ≤ 2 ^ b1.r * b1.u := Nat.le_trans h2pow (Nat.le_mul_of_pos_right _ hpos1.2.2)
      omega
  have hu1_eq : b1.u = 1 := by
    rw [hr1_eq, Nat.pow_one] at hprod1
    omega
  have htr1 := hcyc.2.2.2
  rw [hr1_eq, hu1_eq, Nat.pow_one, Nat.mul_one] at htr1
  have he1_eq : b1.e = 1 := by
    rcases Nat.lt_or_ge b1.e 2 with h1 | he2
    · omega
    · exfalso
      have hpow_le : 2 ^ (b1.e + 1) ≤ 2 ^ (b1.e + b0.r) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hmul_le : 2 ^ (b1.e + 1) ≤ 2 ^ (b1.e + b0.r) * b0.u :=
        Nat.le_trans hpow_le (Nat.le_mul_of_pos_right _ hpos0.2.2)
      have hexp : 2 ^ (b1.e + 1) = 2 * 2 ^ b1.e := by rw [Nat.pow_succ, Nat.mul_comm]
      have h4 : 4 ≤ 2 ^ b1.e := by
        have : 2 ^ 2 ≤ 2 ^ b1.e := Nat.pow_le_pow_right (by decide) he2
        simpa using this
      omega
  rw [he1_eq, Nat.pow_one] at htr1
  have hpow0 : 2 ^ (1 + b0.r) = 2 * 2 ^ b0.r := by rw [Nat.pow_add, Nat.pow_one]
  rw [hpow0, Nat.mul_assoc] at htr1
  have hprod0 : 2 ^ b0.r * b0.u = 2 := by omega
  have hx0_def : blockX b0 = 2 ^ b0.r * b0.u - 1 := rfl
  omega

private theorem validChain2_eq_x_imp_one_cycle {b0 b1 : Block}
    (hpos0 : 1 ≤ b0.r ∧ 1 ≤ b0.e ∧ 1 ≤ b0.u)
    (hpos1 : 1 ≤ b1.r ∧ 1 ≤ b1.e ∧ 1 ≤ b1.u)
    (hcyc : ValidChain [b0, b1] b0.r b0.u)
    (heqx : blockX b0 = blockX b1) : ValidChain [b0] b0.r b0.u := by
  have h1 : 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_pos (Nat.pow_pos (by decide)) hpos0.2.2
  have h2 : 1 ≤ 2 ^ b1.r * b1.u := Nat.mul_pos (Nat.pow_pos (by decide)) hpos1.2.2
  have hx0_def : blockX b0 = 2 ^ b0.r * b0.u - 1 := rfl
  have hx1_def : blockX b1 = 2 ^ b1.r * b1.u - 1 := rfl
  have hprod : 2 ^ b0.r * b0.u = 2 ^ b1.r * b1.u := by omega
  obtain ⟨hu0, hu1⟩ := validChain2_u_odd hpos0.1 hpos1.1 hcyc
  obtain ⟨hr_eq, hu_eq⟩ := pow2_mul_odd_unique_local b0.r b0.u b1.r b1.u hu0 hu1 hprod
  refine ⟨hcyc.1, ?_⟩
  have htr0 := hcyc.2.1
  rw [← hr_eq, ← hu_eq] at htr0
  exact htr0

/-! ## 第三节：有序核心情形（`1 < blockX b0 < blockX b1`）与无条件线性上界 -/

private theorem pow_lt_pow_left_local {a b n : Nat} (hn : 1 ≤ n) (hlt : a < b) :
    a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hlt
    | succ k =>
      have hm := ih (by omega)
      rw [Nat.pow_succ a (k + 1), Nat.pow_succ b (k + 1)]
      have hpos : 0 < b ^ (k + 1) := Nat.pow_pos (by omega)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt hm))
        (Nat.mul_lt_mul_of_pos_left hlt hpos)

private theorem lt_of_pow2_lt_pow2_local {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  rcases Nat.lt_or_ge a b with hok | hge
  · exact hok
  · exfalso
    have hle : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    omega

private theorem le_of_pow2_le_pow2_local {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hlt | hok
  · exfalso
    have h1 : b + 1 ≤ a := hlt
    have h2 : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) h1
    have h3 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < 2 ^ b := Nat.pow_pos (by decide)
    omega
  · exact hok

private theorem pow3_le_pow2_five {r : Nat} : 3 ^ (5 * r) ≤ 2 ^ (8 * r) := by
  have hbase : 3 ^ 5 ≤ 2 ^ 8 := by decide
  rw [Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_le_pow_left hbase r

private theorem len2_le_of_lt_pow2 {x M : Nat} (hx : 1 ≤ x) (hlt : x < 2 ^ M) : len2 x ≤ M := by
  have hb := (pow2_len2_bounds hx).2.1
  have hpow : 2 ^ (len2 x - 1) < 2 ^ M := Nat.lt_of_le_of_lt hb hlt
  have hlt_exp := lt_of_pow2_lt_pow2_local hpow
  have h1 := (pow2_len2_bounds hx).1
  omega

/-- 核心结构与无条件 2-块线性上界（仅需 `1 < blockX b0 < blockX b1`）：
    同时导出 `b0` 扩张、`b1` 收缩、`11 ≤ x₀`、`3 ∤ x₀`、`2 ≤ b0.r`、`5*b0.e < 3*b0.r`、
    `x₀ % 4 = 3`、紧致 2-块不等式 `(2^k - 3^S) * x₀ < 2 * 3^S`、以及 `5*S ≤ 13*L₂`、`5*k ≤ 8*S + 4`。 -/
private theorem core_ordered_structure (b0 b1 : Block)
    (hpos0 : 1 ≤ b0.r ∧ 1 ≤ b0.e ∧ 1 ≤ b0.u)
    (hpos1 : 1 ≤ b1.r ∧ 1 ≤ b1.e ∧ 1 ≤ b1.u)
    (hcyc : ValidChain [b0, b1] b0.r b0.u)
    (hnt : 1 < blockX b0) (hlt : blockX b0 < blockX b1) :
    let S := b0.r + b1.r
    let k := b0.r + b0.e + b1.r + b1.e
    let x₀ := blockX b0
    let L₂ := len2 x₀
    2 ^ (b0.r + b0.e) < 3 ^ b0.r ∧
    3 ^ b1.r < 2 ^ (b1.r + b1.e) ∧
    11 ≤ x₀ ∧
    ¬ (3 ∣ x₀) ∧
    (2 ≤ b0.r ∧ 5 * b0.e < 3 * b0.r ∧ x₀ % 4 = 3) ∧
    3 ^ S < 2 ^ k ∧
    (2 ^ k - 3 ^ S) * x₀ < 2 * 3 ^ S ∧
    5 * k ≤ 8 * S + 4 ∧
    5 * S ≤ 13 * L₂ ∧
    (20 ≤ L₂ → 5 * k ≤ 21 * L₂) := by
  intro S k x₀ L₂
  have hpos : ∀ b ∈ [b0, b1], 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u := by
    intro b hb
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hpos0
    · exact hpos1
  have htr0 := block_x_transition_eq hpos0.2.2 hpos1.2.2 hcyc.2.1
  have hexp0 : 2 ^ (b0.r + b0.e) < 3 ^ b0.r :=
    upward_block_must_be_expansive hpos0.1 hlt htr0
  have hcramer := m_block_cramer_master b0 [b1] hcyc
  have hsumR : sumR [b0, b1] = S := by simp [sumR, S]
  have hsumRE : sumRE [b0, b1] = k := by simp [sumRE, k]; omega
  have h3lt2 : 3 ^ S < 2 ^ k := by rw [← hsumR, ← hsumRE]; exact hcramer.2
  have hcon1 : 3 ^ b1.r < 2 ^ (b1.r + b1.e) := by
    have hne := pow2_ne_pow3_of_pos (e := b1.e) hpos1.1
    rcases Nat.lt_or_ge (3 ^ b1.r) (2 ^ (b1.r + b1.e)) with hok | hge
    · exact hok
    · exfalso
      have hmul : 2 ^ (b0.r + b0.e) * 2 ^ (b1.r + b1.e) < 3 ^ b0.r * 3 ^ b1.r := by
        have hpos3 : 0 < 3 ^ b1.r := Nat.pow_pos (by decide)
        calc 2 ^ (b0.r + b0.e) * 2 ^ (b1.r + b1.e)
            ≤ 2 ^ (b0.r + b0.e) * 3 ^ b1.r := Nat.mul_le_mul_left _ hge
          _ < 3 ^ b0.r * 3 ^ b1.r := Nat.mul_lt_mul_of_pos_right hexp0 hpos3
      rw [← Nat.pow_add, ← Nat.pow_add] at hmul
      have hk_eq : b0.r + b0.e + (b1.r + b1.e) = k := by omega
      rw [hk_eq] at hmul
      change 2 ^ k < 3 ^ S at hmul
      omega
  have hmin : ∀ b ∈ [b0, b1], blockX b0 ≤ blockX b := by
    intro b hb
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact Nat.le_refl _
    · exact Nat.le_of_lt hlt
  have h11 : 11 ≤ x₀ := nontrivial_cycle_min_ge_eleven b0 [b1] hpos hcyc hnt hmin
  have hnd3 : ¬ (3 ∣ x₀) := by
    have htraj := validChain_trajectory_eq_waveSum b0 [b1] b0.r b0.u hcyc hpos hpos0.1 hpos0.2.2
    have hodd1 : 1 ≤ oddCount (sumRE [b0, b1]) x₀ := by
      have : oddCount (sumRE [b0, b1]) x₀ = sumR [b0, b1] := htraj.2.1
      rw [this, hsumR]
      omega
    have h := cycle_no_element_dvd3 htraj.1 hodd1 0
    simpa [iterT] using h
  have hslope_mod4 := expansive_block_slope_and_mod4 hpos0.1 hpos0.2.1 hpos0.2.2 hexp0
  have hwave_eq := m_block_wave_sum_cycle_eq b0 [b1] hpos0.2.2 hcyc
  rw [hsumRE, hsumR] at hwave_eq
  have hx0_def : x₀ = 2 ^ b0.r * b0.u - 1 := rfl
  have hwave_lt : waveSum [b0, b1] < 2 * 3 ^ S := by
    have hw_simp : waveSum [b0, b1] =
        3 ^ b1.r * (3 ^ b0.r - 2 ^ b0.r) + 2 ^ (b0.r + b0.e) * (3 ^ b1.r - 2 ^ b1.r) := by
      simp [waveSum, sumR]
    have h2r0_pos : 1 ≤ 2 ^ b0.r := Nat.pow_pos (by decide)
    have h2r1_pos : 1 ≤ 2 ^ b1.r := Nat.pow_pos (by decide)
    have h23_0 : 2 ^ b0.r ≤ 3 ^ b0.r := Nat.pow_le_pow_left (by decide) b0.r
    have h23_1 : 2 ^ b1.r ≤ 3 ^ b1.r := Nat.pow_le_pow_left (by decide) b1.r
    have h3r0_pos : 0 < 3 ^ b0.r := Nat.pow_pos (by decide)
    have h3r1_pos : 0 < 3 ^ b1.r := Nat.pow_pos (by decide)
    have ht1 : 3 ^ b1.r * (3 ^ b0.r - 2 ^ b0.r) < 3 ^ b1.r * 3 ^ b0.r :=
      Nat.mul_lt_mul_of_pos_left (by omega) h3r1_pos
    have ht2 : 2 ^ (b0.r + b0.e) * (3 ^ b1.r - 2 ^ b1.r) < 3 ^ b0.r * 3 ^ b1.r := by
      calc 2 ^ (b0.r + b0.e) * (3 ^ b1.r - 2 ^ b1.r)
          ≤ 3 ^ b0.r * (3 ^ b1.r - 2 ^ b1.r) := Nat.mul_le_mul_right _ (Nat.le_of_lt hexp0)
        _ < 3 ^ b0.r * 3 ^ b1.r := Nat.mul_lt_mul_of_pos_left (by omega) h3r0_pos
    have h3S : 3 ^ b1.r * 3 ^ b0.r = 3 ^ S := by rw [Nat.mul_comm, ← Nat.pow_add]
    have h3S' : 3 ^ b0.r * 3 ^ b1.r = 3 ^ S := by rw [← Nat.pow_add]
    rw [hw_simp]
    omega
  have hbound : (2 ^ k - 3 ^ S) * x₀ < 2 * 3 ^ S := by
    change 2 ^ k * x₀ = 3 ^ S * x₀ + waveSum [b0, b1] at hwave_eq
    rw [Nat.mul_sub_right_distrib]
    have hle : 3 ^ S * x₀ ≤ 2 ^ k * x₀ := Nat.mul_le_mul_right x₀ (Nat.le_of_lt h3lt2)
    omega
  have hk_S : 5 * k ≤ 8 * S + 4 := by
    have h3D : 3 * (2 ^ k - 3 ^ S) < 2 * 3 ^ S := by
      have : 3 * (2 ^ k - 3 ^ S) ≤ (2 ^ k - 3 ^ S) * x₀ := by
        rw [Nat.mul_comm 3]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hk1 : 1 ≤ k := by omega
    have h3_2k : 3 * 2 ^ k < 6 * 3 ^ S := by
      rw [Nat.mul_sub_left_distrib] at h3D
      have hle : 3 * 3 ^ S ≤ 3 * 2 ^ k := Nat.mul_le_mul_left 3 (Nat.le_of_lt h3lt2)
      omega
    have h2k_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk' : k = (k - 1) + 1 := by omega
      calc 2 ^ k = 2 ^ ((k - 1) + 1) := by rw [← hk']
        _ = 2 * 2 ^ (k - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2k_eq] at h3_2k
    have hhalf : 2 ^ (k - 1) < 3 ^ S := by omega
    have hpow5 : (2 ^ (k - 1)) ^ 5 < (3 ^ S) ^ 5 := pow_lt_pow_left_local (by decide) hhalf
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (k - 1) 5, Nat.mul_comm S 5] at hpow5
    have hpow5_le : 2 ^ (5 * (k - 1)) < 2 ^ (8 * S) := Nat.lt_of_lt_of_le hpow5 pow3_le_pow2_five
    have hexp_lt := lt_of_pow2_lt_pow2_local hpow5_le
    omega
  have hS_L2 : 5 * S ≤ 13 * L₂ := by
    have hx0_pos : 1 ≤ x₀ := by omega
    have hx0_lt_pow : x₀ < 2 ^ L₂ := (pow2_len2_bounds hx0_pos).2.2
    have hx0_le_pow : x₀ + 1 ≤ 2 ^ L₂ := hx0_lt_pow
    have hx0_add1 : x₀ + 1 = 2 ^ b0.r * b0.u := by
      have h2r : 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_pos (Nat.pow_pos (by decide)) hpos0.2.2
      dsimp only [x₀, blockX]
      omega
    have h2r0_le : 2 ^ b0.r ≤ 2 ^ L₂ := by
      have h1 : 2 ^ b0.r ≤ 2 ^ b0.r * b0.u := Nat.le_mul_of_pos_right _ hpos0.2.2
      omega
    have hr0_le : b0.r ≤ L₂ := le_of_pow2_le_pow2_local h2r0_le
    have hx1_pos : 1 ≤ blockX b1 := by omega
    have hgrow := block_add_one_growth_bound hpos0.2.1 hx1_pos htr0
    change 2 ^ b0.r * (blockX b1 + 1) ≤ 3 ^ b0.r * (x₀ + 1) at hgrow
    have hpow5 : (2 ^ b0.r * (blockX b1 + 1)) ^ 5 ≤ (3 ^ b0.r * (x₀ + 1)) ^ 5 :=
      Nat.pow_le_pow_left hgrow 5
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm b0.r 5] at hpow5
    have hrhs1 : 3 ^ (5 * b0.r) * (x₀ + 1) ^ 5 ≤ 2 ^ (8 * b0.r) * (2 ^ L₂) ^ 5 :=
      Nat.mul_le_mul pow3_le_pow2_five (Nat.pow_le_pow_left hx0_le_pow 5)
    have hrhs2 : 2 ^ (8 * b0.r) * (2 ^ L₂) ^ 5 = 2 ^ (5 * b0.r) * 2 ^ (3 * b0.r + 5 * L₂) := by
      rw [← Nat.pow_mul, Nat.mul_comm L₂ 5, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    rw [hrhs2] at hrhs1
    have hcan := Nat.le_of_mul_le_mul_left (Nat.le_trans hpow5 hrhs1) (Nat.pow_pos (by decide))
    have hx1_add1 : blockX b1 + 1 = 2 ^ b1.r * b1.u := by
      have h2r1 : 1 ≤ 2 ^ b1.r * b1.u := Nat.mul_pos (Nat.pow_pos (by decide)) hpos1.2.2
      dsimp only [blockX]; omega
    have h2r1_le : 2 ^ b1.r ≤ blockX b1 + 1 := by
      rw [hx1_add1]; exact Nat.le_mul_of_pos_right _ hpos1.2.2
    have h2r1_pow5 : 2 ^ (5 * b1.r) ≤ (blockX b1 + 1) ^ 5 := by
      rw [Nat.mul_comm 5 b1.r, Nat.pow_mul]
      exact Nat.pow_le_pow_left h2r1_le 5
    have hr1_le : 5 * b1.r ≤ 3 * b0.r + 5 * L₂ :=
      le_of_pow2_le_pow2_local (Nat.le_trans h2r1_pow5 hcan)
    dsimp only [S]
    omega
  refine ⟨hexp0, hcon1, h11, hnd3, hslope_mod4, h3lt2, hbound, hk_S, hS_L2, ?_⟩
  intro hL20
  omega

/-! ## 第四节：无条件 Farey 阶梯与 5-点符号排除 -/

private theorem farey_two_cycle_x0_lt {pL qL pU qU R c k S x₀ : Nat}
    (hm : FareyMilestone pL qL pU qU R c) (hS1 : 1 ≤ S) (hSR : S < R)
    (hlt : 3 ^ S < 2 ^ k) (hbound : (2 ^ k - 3 ^ S) * x₀ < 2 * 3 ^ S) :
    x₀ < 2 * c := by
  have hrat := hm.best k S hS1 hSR hlt
  have hmarg := hm.hmargin
  have h1 : (c + 1) * 3 ^ qU * 3 ^ S ≤ c * 2 ^ pU * 3 ^ S := Nat.mul_le_mul_right _ hmarg
  have h2 : c * (2 ^ pU * 3 ^ S) ≤ c * (2 ^ k * 3 ^ qU) := Nat.mul_le_mul_left c hrat
  have hL : (c + 1) * 3 ^ qU * 3 ^ S = 3 ^ qU * ((c + 1) * 3 ^ S) := by ac_rfl
  have hM : c * 2 ^ pU * 3 ^ S = c * (2 ^ pU * 3 ^ S) := by ac_rfl
  have hR : c * (2 ^ k * 3 ^ qU) = 3 ^ qU * (c * 2 ^ k) := by ac_rfl
  rw [hL, hM] at h1
  rw [hR] at h2
  have hle : (c + 1) * 3 ^ S ≤ c * 2 ^ k :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) (Nat.pow_pos (by decide))
  have hsub : 3 ^ S ≤ c * (2 ^ k - 3 ^ S) := by
    rw [Nat.mul_sub_left_distrib]
    have hle_ck : c * 3 ^ S ≤ c * 2 ^ k := Nat.mul_le_mul_left c (Nat.le_of_lt hlt)
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  have h2bound : 2 * 3 ^ S ≤ (2 ^ k - 3 ^ S) * (2 * c) := by
    have hmul : 2 * 3 ^ S ≤ 2 * (c * (2 ^ k - 3 ^ S)) := Nat.mul_le_mul_left 2 hsub
    have ha : 2 * (c * (2 ^ k - 3 ^ S)) = (2 ^ k - 3 ^ S) * (2 * c) := by ac_rfl
    omega
  have hD_pos : 0 < 2 ^ k - 3 ^ S := by omega
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hbound h2bound)

private theorem farey_milestone_17 : FareyMilestone 19 12 8 5 17 19 := by
  have s1 := farey_tower_repeat_L 1 farey_tower_base.1 farey_tower_base.2 (by decide)
  have s2 := farey_tower_repeat_U 2 s1.1 s1.2 (by decide)
  have s3 := farey_tower_repeat_L 2 s2.1 s2.2 (by decide)
  exact ⟨s3.1, s3.2, rfl, by decide, by decide⟩

private theorem farey_milestone_29 : FareyMilestone 19 12 27 17 29 26 := by
  have s1 := farey_tower_repeat_L 1 farey_tower_base.1 farey_tower_base.2 (by decide)
  have s2 := farey_tower_repeat_U 2 s1.1 s1.2 (by decide)
  have s3 := farey_tower_repeat_L 2 s2.1 s2.2 (by decide)
  have s4 := farey_tower_step_U s3.1 s3.2 (by decide)
  exact ⟨s4.1, s4.2, rfl, by decide, by decide⟩

private theorem farey_ladder_x0_le_37 {k S x₀ : Nat}
    (hS1 : 1 ≤ S) (hSR : S < 623217985) (hS_L2 : 5 * S ≤ 13 * len2 x₀)
    (hx0_pos : 1 ≤ x₀) (hlt : 3 ^ S < 2 ^ k)
    (hbound : (2 ^ k - 3 ^ S) * x₀ < 2 * 3 ^ S) : x₀ ≤ 37 := by
  have hx1 : x₀ < 2 * 9447915811 :=
    farey_two_cycle_x0_lt farey_milestone_623217985 hS1 hSR hlt hbound
  have hL1 : len2 x₀ ≤ 35 :=
    len2_le_of_lt_pow2 hx0_pos (Nat.lt_of_lt_of_le hx1 (by decide : 2 * 9447915811 ≤ 2 ^ 35))
  have hS94 : S < 94 := by omega
  have hx2 : x₀ < 2 * 87 :=
    farey_two_cycle_x0_lt farey_milestone_94 hS1 hS94 hlt hbound
  have hL2 : len2 x₀ ≤ 8 :=
    len2_le_of_lt_pow2 hx0_pos (Nat.lt_of_lt_of_le hx2 (by decide : 2 * 87 ≤ 2 ^ 8))
  have hS29 : S < 29 := by omega
  have hx3 : x₀ < 2 * 26 :=
    farey_two_cycle_x0_lt farey_milestone_29 hS1 hS29 hlt hbound
  have hL3 : len2 x₀ ≤ 6 :=
    len2_le_of_lt_pow2 hx0_pos (Nat.lt_of_lt_of_le hx3 (by decide : 2 * 26 ≤ 2 ^ 6))
  have hS17 : S < 17 := by omega
  have hx4 : x₀ < 2 * 19 :=
    farey_two_cycle_x0_lt farey_milestone_17 hS1 hS17 hlt hbound
  omega

private theorem core_ordered_below_S (b0 b1 : Block)
    (hpos0 : 1 ≤ b0.r ∧ 1 ≤ b0.e ∧ 1 ≤ b0.u)
    (hpos1 : 1 ≤ b1.r ∧ 1 ≤ b1.e ∧ 1 ≤ b1.u)
    (hcyc : ValidChain [b0, b1] b0.r b0.u)
    (hnt : 1 < blockX b0) (hlt : blockX b0 < blockX b1)
    (hS : b0.r + b1.r < 623217985) : False := by
  have hcore := core_ordered_structure b0 b1 hpos0 hpos1 hcyc hnt hlt
  obtain ⟨_, _, h11, hnd3, ⟨_, hslope, hmod4⟩, h3lt2, hbound, _, hS_L2, _⟩ := hcore
  have hx37 : blockX b0 ≤ 37 :=
    farey_ladder_x0_le_37 (by omega) hS hS_L2 (by omega) h3lt2 hbound
  have h5 : blockX b0 = 11 ∨ blockX b0 = 19 ∨ blockX b0 = 23 ∨ blockX b0 = 31 ∨ blockX b0 = 35 := by
    have hnd3' : blockX b0 % 3 ≠ 0 := by
      intro h0
      apply hnd3
      exact ⟨blockX b0 / 3, by omega⟩
    omega
  obtain ⟨hu0, hu1⟩ := validChain2_u_odd hpos0.1 hpos1.1 hcyc
  have hlock0 := (block_transition_dual_base_valley_lock hpos0.2.1 hpos1.2.2 hcyc.2.1).1
  have hlock1 := (block_transition_dual_base_valley_lock hpos1.2.1 hpos0.2.2 hcyc.2.2.2).1
  have hx0_eq : blockX b0 + 1 = 2 ^ b0.r * b0.u := by
    have : 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_pos (Nat.pow_pos (by decide)) hpos0.2.2
    dsimp only [blockX]; omega
  have hx1_eq : blockX b1 + 1 = 2 ^ b1.r * b1.u := by
    have : 1 ≤ 2 ^ b1.r * b1.u := Nat.mul_pos (Nat.pow_pos (by decide)) hpos1.2.2
    dsimp only [blockX]; omega
  have hx1_odd : blockX b1 % 2 = 1 := by
    have h2e : 2 ^ b1.r % 2 = 0 := pow2_mod2_eq_zero hpos1.1
    have hprod_even : (2 ^ b1.r * b1.u) % 2 = 0 := by rw [Nat.mul_mod, h2e]; omega
    have hpos_x1 : 1 ≤ 2 ^ b1.r * b1.u := Nat.mul_pos (Nat.pow_pos (by decide)) hpos1.2.2
    dsimp only [blockX]
    omega
  rcases h5 with hx | hx | hx | hx | hx
  · rw [hx] at hx0_eq hlock1
    have hdec : 2 ^ b0.r * b0.u = 2 ^ 2 * 3 := by omega
    obtain ⟨hr0, hu0_eq⟩ := pow2_mul_odd_unique_local b0.r b0.u 2 3 hu0 (by decide) hdec
    rw [hr0] at hslope
    rw [hr0, hu0_eq] at hlock0
    have he0 : b0.e = 1 := by omega
    rw [he0] at hlock0
    have hx1_val : blockX b1 = 13 := by
      have : 2 ^ 1 = 2 := rfl
      have : 3 ^ 2 = 9 := rfl
      omega
    rw [hx1_val] at hx1_eq
    have hdec1 : 2 ^ b1.r * b1.u = 2 ^ 1 * 7 := by omega
    obtain ⟨hr1, hu1_eq⟩ := pow2_mul_odd_unique_local b1.r b1.u 1 7 hu1 (by decide) hdec1
    rw [hr1, hu1_eq] at hlock1
    have hpow : 2 ^ b1.e * 11 = 20 := by
      have : 3 ^ 1 = 3 := rfl
      omega
    by_cases he1 : b1.e = 1
    · rw [he1] at hpow; omega
    · have h4 : 4 ≤ 2 ^ b1.e := by
        have : 2 ^ 2 ≤ 2 ^ b1.e := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      have hmul : 44 ≤ 2 ^ b1.e * 11 := by
        calc 44 = 4 * 11 := by decide
          _ ≤ 2 ^ b1.e * 11 := Nat.mul_le_mul_right 11 h4
      omega
  · rw [hx] at hx0_eq
    have hdec : 2 ^ b0.r * b0.u = 2 ^ 2 * 5 := by omega
    obtain ⟨hr0, hu0_eq⟩ := pow2_mul_odd_unique_local b0.r b0.u 2 5 hu0 (by decide) hdec
    rw [hr0] at hslope
    rw [hr0, hu0_eq] at hlock0
    have he0 : b0.e = 1 := by omega
    rw [he0] at hlock0
    have : 2 ^ 1 = 2 := rfl
    have : 3 ^ 2 = 9 := rfl
    omega
  · rw [hx] at hx0_eq
    have hdec : 2 ^ b0.r * b0.u = 2 ^ 3 * 3 := by omega
    obtain ⟨hr0, hu0_eq⟩ := pow2_mul_odd_unique_local b0.r b0.u 3 3 hu0 (by decide) hdec
    rw [hr0] at hslope
    rw [hr0, hu0_eq] at hlock0
    have he0 : b0.e = 1 := by omega
    rw [he0] at hlock0
    have : 2 ^ 1 = 2 := rfl
    have : 3 ^ 3 = 27 := rfl
    omega
  · rw [hx] at hx0_eq hlock1
    have hdec : 2 ^ b0.r * b0.u = 2 ^ 5 * 1 := by omega
    obtain ⟨hr0, hu0_eq⟩ := pow2_mul_odd_unique_local b0.r b0.u 5 1 hu0 (by decide) hdec
    rw [hr0] at hslope
    rw [hr0, hu0_eq] at hlock0
    have he0_cases : b0.e = 1 ∨ b0.e = 2 := by omega
    rcases he0_cases with he0 | he0
    · rw [he0] at hlock0
      have hx1_val : blockX b1 = 121 := by
        have : 2 ^ 1 = 2 := rfl
        have : 3 ^ 5 = 243 := rfl
        omega
      rw [hx1_val] at hx1_eq
      have hdec1 : 2 ^ b1.r * b1.u = 2 ^ 1 * 61 := by omega
      obtain ⟨hr1, hu1_eq⟩ := pow2_mul_odd_unique_local b1.r b1.u 1 61 hu1 (by decide) hdec1
      rw [hr1, hu1_eq] at hlock1
      have hpow : 2 ^ b1.e * 31 = 182 := by
        have : 3 ^ 1 = 3 := rfl
        omega
      by_cases he1 : b1.e ≤ 2
      · rcases (by omega : b1.e = 1 ∨ b1.e = 2) with he1_eq | he1_eq
        · rw [he1_eq] at hpow; omega
        · rw [he1_eq] at hpow; have : (2 : Nat) ^ 2 = 4 := rfl; omega
      · have h8 : 8 ≤ 2 ^ b1.e := by
          have : 2 ^ 3 ≤ 2 ^ b1.e := Nat.pow_le_pow_right (by decide) (by omega)
          simpa using this
        have hmul : 248 ≤ 2 ^ b1.e * 31 := by
          calc 248 = 8 * 31 := by decide
            _ ≤ 2 ^ b1.e * 31 := Nat.mul_le_mul_right 31 h8
        omega
    · rw [he0] at hlock0
      have : 2 ^ 2 = 4 := rfl
      have : 3 ^ 5 = 243 := rfl
      omega
  · rw [hx] at hx0_eq
    have hdec : 2 ^ b0.r * b0.u = 2 ^ 2 * 9 := by omega
    obtain ⟨hr0, hu0_eq⟩ := pow2_mul_odd_unique_local b0.r b0.u 2 9 hu0 (by decide) hdec
    rw [hr0] at hslope
    rw [hr0, hu0_eq] at hlock0
    have he0 : b0.e = 1 := by omega
    rw [he0] at hlock0
    have : 2 ^ 1 = 2 := rfl
    have : 3 ^ 2 = 9 := rfl
    omega

/-! ## 第五节：无条件 Simons 主定理与 Rhin 2-cycle 显式阈值 -/

/-- **无条件 Simons（`b0.r + b1.r < 623,217,985`，零 Rhin）**：
    任何满足 `b0.r + b1.r < 623,217,985` 的正整数 2-块循环均退化为平凡循环 `blockX b0 = 1`。 -/
theorem simons_unconditional_below_S (b0 b1 : Block)
    (hpos0 : 1 ≤ b0.r ∧ 1 ≤ b0.e ∧ 1 ≤ b0.u)
    (hpos1 : 1 ≤ b1.r ∧ 1 ≤ b1.e ∧ 1 ≤ b1.u)
    (hcyc : ValidChain [b0, b1] b0.r b0.u)
    (hS : b0.r + b1.r < 623217985) :
    blockX b0 = 1 := by
  by_cases hnt : 1 < blockX b0
  · by_cases hx1 : blockX b1 = 1
    · exact validChain2_not_x1_eq_one hpos0 hpos1 hcyc hx1
    · rcases Nat.lt_trichotomy (blockX b0) (blockX b1) with hlt | heq | hgt
      · exact absurd (core_ordered_below_S b0 b1 hpos0 hpos1 hcyc hnt hlt hS) id
      · exact one_cycle_unconditional_below b0 hpos0
          (validChain2_eq_x_imp_one_cycle hpos0 hpos1 hcyc heq) (by omega)
      · have hge1 : 1 ≤ blockX b1 := blockX_ge_one hpos1.1 hpos1.2.2
        have hnt1 : 1 < blockX b1 := by omega
        exact absurd (core_ordered_below_S b1 b0 hpos1 hpos0 (validChain2_swap hcyc) hnt1 hgt (by omega)) id
  · have hge1 : 1 ≤ blockX b0 := blockX_ge_one hpos0.1 hpos0.2.2
    omega

/-- **无条件 Simons（`len2 (blockX b0) ≤ 239,699,224`，零 Rhin）**：
    任何首块位长 `len2 (blockX b0) ≤ 239,699,224` 的正整数 2-块循环均退化为平凡循环。 -/
theorem simons_unconditional_below_len2 (b0 b1 : Block)
    (hpos0 : 1 ≤ b0.r ∧ 1 ≤ b0.e ∧ 1 ≤ b0.u)
    (hpos1 : 1 ≤ b1.r ∧ 1 ≤ b1.e ∧ 1 ≤ b1.u)
    (hcyc : ValidChain [b0, b1] b0.r b0.u)
    (hL : len2 (blockX b0) ≤ 239699224) :
    blockX b0 = 1 := by
  by_cases hnt : 1 < blockX b0
  · by_cases hx1 : blockX b1 = 1
    · exact validChain2_not_x1_eq_one hpos0 hpos1 hcyc hx1
    · rcases Nat.lt_trichotomy (blockX b0) (blockX b1) with hlt | heq | hgt
      · have hS_L2 := (core_ordered_structure b0 b1 hpos0 hpos1 hcyc hnt hlt).2.2.2.2.2.2.2.2.1
        have hS : b0.r + b1.r < 623217985 := by omega
        exact absurd (core_ordered_below_S b0 b1 hpos0 hpos1 hcyc hnt hlt hS) id
      · have hx0_add1 : blockX b0 + 1 = 2 ^ b0.r * b0.u := by
          have : 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_pos (Nat.pow_pos (by decide)) hpos0.2.2
          dsimp only [blockX]; omega
        have h2r : 2 ^ b0.r ≤ 2 ^ len2 (blockX b0) := by
          have h1 : 2 ^ b0.r ≤ blockX b0 + 1 := by
            rw [hx0_add1]; exact Nat.le_mul_of_pos_right _ hpos0.2.2
          have h2 := (pow2_len2_bounds (by omega : 1 ≤ blockX b0)).2.2
          omega
        have hr0 : b0.r ≤ len2 (blockX b0) := le_of_pow2_le_pow2_local h2r
        exact one_cycle_unconditional_below b0 hpos0
          (validChain2_eq_x_imp_one_cycle hpos0 hpos1 hcyc heq) (by omega)
      · have hge1 : 1 ≤ blockX b1 := blockX_ge_one hpos1.1 hpos1.2.2
        have hnt1 : 1 < blockX b1 := by omega
        have hL1 : len2 (blockX b1) ≤ len2 (blockX b0) := len2_mono (Nat.le_of_lt hgt)
        have hS_L2 :=
          (core_ordered_structure b1 b0 hpos1 hpos0 (validChain2_swap hcyc) hnt1 hgt).2.2.2.2.2.2.2.2.1
        have hS : b1.r + b0.r < 623217985 := by omega
        exact absurd (core_ordered_below_S b1 b0 hpos1 hpos0 (validChain2_swap hcyc) hnt1 hgt hS) id
  · have hge1 : 1 ≤ blockX b0 := blockX_ge_one hpos0.1 hpos0.2.2
    omega

/-- **2-cycle Rhin 显式阈值**：对一切 `L₂ ≥ 140`，`916 * (21 * L₂)^14 < 5^14 * 2^(L₂ - 1)`。
    基例 `L₂ = 140` 由内核 GMP 算术判定，归纳步纯 `Nat`。 -/
private theorem rhin_2cycle_threshold (d : Nat) :
    916 * (21 * (140 + d)) ^ 14 < 5 ^ 14 * 2 ^ (140 + d - 1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hstep := pow14_step (140 + d) (by omega)
    rw [Nat.mul_pow] at ih
    have e1 : (21 * (140 + (d + 1))) ^ 14 = 21 ^ 14 * (140 + d + 1) ^ 14 := Nat.mul_pow _ _ _
    have e3 : 2 ^ (140 + (d + 1) - 1) = 2 * 2 ^ (140 + d - 1) := by
      have : 140 + (d + 1) - 1 = (140 + d - 1) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [e1, e3]
    have h4 : 916 * (21 ^ 14 * (140 + d + 1) ^ 14) ≤
        2 * (916 * (21 ^ 14 * (140 + d) ^ 14)) := by
      calc 916 * (21 ^ 14 * (140 + d + 1) ^ 14)
          ≤ 916 * (21 ^ 14 * (2 * (140 + d) ^ 14)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hstep)
        _ = 2 * (916 * (21 ^ 14 * (140 + d) ^ 14)) := by
            rw [Nat.mul_left_comm (21 ^ 14) 2, Nat.mul_left_comm 916 2]
    have h5 : 5 ^ 14 * (2 * 2 ^ (140 + d - 1)) = 2 * (5 ^ 14 * 2 ^ (140 + d - 1)) := by
      rw [Nat.mul_left_comm (5 ^ 14) 2]
    rw [h5]
    omega

private theorem core_ordered_rhin_contradiction (hlog : Log23IrrationalityMeasure 14 458)
    (b0 b1 : Block)
    (hpos0 : 1 ≤ b0.r ∧ 1 ≤ b0.e ∧ 1 ≤ b0.u)
    (hpos1 : 1 ≤ b1.r ∧ 1 ≤ b1.e ∧ 1 ≤ b1.u)
    (hcyc : ValidChain [b0, b1] b0.r b0.u)
    (hnt : 1 < blockX b0) (hlt : blockX b0 < blockX b1) : False := by
  by_cases hS : b0.r + b1.r < 623217985
  · exact core_ordered_below_S b0 b1 hpos0 hpos1 hcyc hnt hlt hS
  · have hcore := core_ordered_structure b0 b1 hpos0 hpos1 hcyc hnt hlt
    obtain ⟨_, _, h11, _, _, h3lt2, hbound, _, hS_L2, hk_L2⟩ := hcore
    let S := b0.r + b1.r
    let k := b0.r + b0.e + b1.r + b1.e
    let x₀ := blockX b0
    let L₂ := len2 x₀
    change 3 ^ S < 2 ^ k at h3lt2
    change (2 ^ k - 3 ^ S) * x₀ < 2 * 3 ^ S at hbound
    change 5 * S ≤ 13 * L₂ at hS_L2
    change 20 ≤ L₂ → 5 * k ≤ 21 * L₂ at hk_L2
    have hS_ge : 623217985 ≤ S := by omega
    have hL140 : 140 ≤ L₂ := by omega
    have hk21 := hk_L2 (by omega)
    have hbak := hlog.2 k S (by omega) (by omega) h3lt2
    have hx0_lt : x₀ < 916 * k ^ 14 := by
      have h1 : 2 * 3 ^ S ≤ 2 * (458 * k ^ 14 * (2 ^ k - 3 ^ S)) := Nat.mul_le_mul_left 2 hbak
      have h2 : 2 * (458 * k ^ 14 * (2 ^ k - 3 ^ S)) = (2 ^ k - 3 ^ S) * (916 * k ^ 14) := by
        have h916 : 2 * 458 = 916 := by decide
        calc 2 * (458 * k ^ 14 * (2 ^ k - 3 ^ S))
            = (2 * 458) * k ^ 14 * (2 ^ k - 3 ^ S) := by ac_rfl
          _ = (2 ^ k - 3 ^ S) * (916 * k ^ 14) := by rw [h916]; ac_rfl
      have hD_pos : 0 < 2 ^ k - 3 ^ S := by omega
      exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hbound (by rw [← h2]; exact h1))
    have hpow5_x0 : 5 ^ 14 * 2 ^ (L₂ - 1) ≤ 5 ^ 14 * x₀ :=
      Nat.mul_le_mul_left _ (pow2_len2_bounds (by omega : 1 ≤ x₀)).2.1
    have hpow5_lt : 5 ^ 14 * x₀ < 916 * (5 * k) ^ 14 := by
      have hmul := Nat.mul_lt_mul_of_pos_left hx0_lt (Nat.pow_pos (a := 5) (n := 14) (by decide))
      have hrhs : 5 ^ 14 * (916 * k ^ 14) = 916 * (5 * k) ^ 14 := by
        rw [Nat.mul_pow]; ac_rfl
      rwa [hrhs] at hmul
    have hpow5_le : 916 * (5 * k) ^ 14 ≤ 916 * (21 * L₂) ^ 14 :=
      Nat.mul_le_mul_left 916 (Nat.pow_le_pow_left hk21 14)
    have ht := rhin_2cycle_threshold (L₂ - 140)
    have hL_eq : 140 + (L₂ - 140) = L₂ := by omega
    rw [hL_eq] at ht
    omega

/-- **Simons (2005)，Rhin 条件版**：在外部已证有效无理测度 `Log23IrrationalityMeasure 14 458`
    （Rhin 1987）下，任意正整数 2-块循环均为平凡循环 `blockX b0 = 1`（零 Barina `2^68` 下界）。 -/
theorem simons_no_nontrivial_two_cycle (hlog : Log23IrrationalityMeasure 14 458)
    (b0 b1 : Block)
    (hpos0 : 1 ≤ b0.r ∧ 1 ≤ b0.e ∧ 1 ≤ b0.u)
    (hpos1 : 1 ≤ b1.r ∧ 1 ≤ b1.e ∧ 1 ≤ b1.u)
    (hcyc : ValidChain [b0, b1] b0.r b0.u) :
    blockX b0 = 1 := by
  by_cases hnt : 1 < blockX b0
  · by_cases hx1 : blockX b1 = 1
    · exact validChain2_not_x1_eq_one hpos0 hpos1 hcyc hx1
    · rcases Nat.lt_trichotomy (blockX b0) (blockX b1) with hlt | heq | hgt
      · exact absurd (core_ordered_rhin_contradiction hlog b0 b1 hpos0 hpos1 hcyc hnt hlt) id
      · exact one_cycle_no_nontrivial hlog b0 hpos0
          (validChain2_eq_x_imp_one_cycle hpos0 hpos1 hcyc heq)
      · have hge1 : 1 ≤ blockX b1 := blockX_ge_one hpos1.1 hpos1.2.2
        have hnt1 : 1 < blockX b1 := by omega
        exact absurd (core_ordered_rhin_contradiction hlog b1 b0 hpos1 hpos0
          (validChain2_swap hcyc) hnt1 hgt) id
  · have hge1 : 1 ≤ blockX b0 := blockX_ge_one hpos0.1 hpos0.2.2
    omega

/-! ## 第六节：迭代映射形式的推论 -/

/-- **推论**：在 Rhin (1987) 条件 `Log23IrrationalityMeasure 14 458` 下，
    任何非平凡 Collatz 循环（以其极小元 `n ≥ 2` 为起点）的块分解至少含三个块（`2 ≤ rest.length`）。 -/
theorem nontrivial_cycle_has_at_least_three_blocks (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    ∃ (b0 : Block) (rest : List Block), n = 2 ^ b0.r * b0.u - 1 ∧
      ValidChain (b0 :: rest) b0.r b0.u ∧ 2 ≤ rest.length := by
  obtain ⟨b0, rest, hn0, hpos, _, _, hch, _⟩ := iterT_min_cycle_to_validChain hn hk hcyc hmin
  refine ⟨b0, rest, hn0, hch, ?_⟩
  cases rest with
  | nil =>
    exfalso
    have h1 := one_cycle_no_nontrivial hlog b0 (hpos b0 (by simp)) hch
    have hx : blockX b0 = 2 ^ b0.r * b0.u - 1 := rfl
    omega
  | cons b1 tail =>
    cases tail with
    | nil =>
      exfalso
      have h1 := simons_no_nontrivial_two_cycle hlog b0 b1
        (hpos b0 (by simp)) (hpos b1 (by simp)) hch
      have hx : blockX b0 = 2 ^ b0.r * b0.u - 1 := rfl
      omega
    | cons _ _ =>
      simp

end CollatzBenchmarks
