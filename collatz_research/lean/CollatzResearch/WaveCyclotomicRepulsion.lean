import CollatzResearch.Core
import CollatzResearch.BlockCircuit
import CollatzResearch.BlockCircuitAdvanced
import CollatzResearch.BlockCircuitGeneral
import CollatzResearch.BlockCircuitExact
import CollatzResearch.WaveCocycleLTE

namespace CollatzResearch

/-!
# Round 8：波浪和任意因子旋转不变性、一般 g-重分圆互素定理、无限族非穷举排除与周期阴影定量排斥定理

本模块全程在纯 Lean 4 内核中（零 Mathlib、零 `sorry`、**零穷举法**）证明以下四类一般结构性定理：
1. **波浪和直接旋转恒等式与任意因子旋转不变性**（`waveSum_rotateOne_identity`, `dvd_waveSum_rotateBlocks_iff`）：
   对任意 `m ≥ 1` 与任意因子 `M ∣ (2^k - 3^S)`（含任意素因子、素数幂、分圆因子），
   `M ∣ waveSum bs ⇔ ∀ j, M ∣ waveSum (rotateBlocks j bs)`。
2. **一般 $g$-重分圆几何和分裂与 $\{2, 3\}$-光滑 $g$ 无条件互素定理**（`geomSum_mul_sub`, `geomSum_gcd_dvd_g`, `smooth23_cyclotomic_coprime`）：
   证明 `(a - b) * geomSum a b g = a^g - b^g`，且对 $a = 2^{k_0}, b = 3^{S_0}$，任何公因子 `d` 必整除 `g`；
   故对一切 $g = 2^c \cdot 3^d$（如 $g = 2, 3, 4, 6, 8, 9, 12, \dots$），`2^k0 - 3^S0` 与 `geomSum (2^k0) (3^S0) g` **无条件互素**！
3. **半壁 II 无限族非穷举排除定理（纯反证法，覆盖任意块数 `m ≥ 1`）**：
   - `nontrivial_cycle_has_supercritical_block`：任意非平凡正循环必含超临界扩张块 `3 * 2^(r+e) + 2^r ≤ 4 * 3^r`（故 `r ≥ 2` 且 `e < r`）；
   - `no_nontrivial_cycle_all_r_eq_1`：对任意 `m ≥ 1` 与任意 `e_i ≥ 1`，不存在全 `r_i = 1` 的非平凡正循环；
   - `no_nontrivial_cycle_all_e_ge_r`：对任意 `m ≥ 1`，不存在全 `e_i ≥ r_i` 的非平凡正循环；
   - `cycle_all_div_pow3_has_large_r`：结合 Round 7 完整 3-adic LTE，若循环全块满足 `3^v ∣ u_i`（`v ≥ 1`），必含 `r_i > 2 * 3^(v-1)`（特别地，全偶 `e_i` 循环必含 `r_i ≥ 3`！）。
4. **半壁 I/II 桥梁：周期阴影精确指数排斥定理**（`positive_shadow_neg_pattern_repulsion`, `positive_shadow_pos_pattern_dichotomy`）：
   对任意高斜率（$3n-1$ 侧，`2^k1 < 3^S1`）块模式 `bs` 与任意正整数 `x₀ ≥ 1`，若 `x₀` 连续跟踪 `bs^q`，
   必有 `2^(q*k1) ∣ ((3^S1 - 2^k1) * x₀ + W(bs))` 且 `2^(q*k1) ≤ (3^S1 - 2^k1) * x₀ + W(bs)`；
   对任意收缩侧（$3n+1$ 侧，`3^S1 < 2^k1`）模式，要么 `x₀` 已是精确循环点，要么 `2^(q*k1) ≤ |(2^k1 - 3^S1)*x₀ - W(bs)|`！
-/

/-! ## 第一节：波浪和直接旋转恒等式与任意因子 M ∣ D 的旋转不变性 -/

private theorem pow3_odd_r8 (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem pow2_not_dvd3_r8 (k : Nat) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem dvd_of_dvd_two_mul_r8 {d x : Nat} (hodd : d % 2 = 1) (h : d ∣ 2 * x) : d ∣ x := by
  rcases h with ⟨q, hq⟩
  have hq_even : q % 2 = 0 := by
    have hmod : (d * q) % 2 = ((d % 2) * (q % 2)) % 2 := Nat.mul_mod d q 2
    have h0 : (d * q) % 2 = 0 := by rw [← hq]; omega
    rw [hodd] at hmod; omega
  refine ⟨q / 2, ?_⟩
  have hq_eq : q = 2 * (q / 2) := by omega
  rw [hq_eq] at hq
  have h2 : d * (2 * (q / 2)) = 2 * (d * (q / 2)) := by ac_rfl
  rw [h2] at hq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq

private theorem dvd_of_dvd_pow2_mul_r8 {d : Nat} (hodd : d % 2 = 1) :
    ∀ (a x : Nat), d ∣ 2 ^ a * x → d ∣ x := by
  intro a
  induction a with
  | zero => intro x h; simpa using h
  | succ a ih =>
    intro x h
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc] at h
    exact ih x (dvd_of_dvd_two_mul_r8 hodd h)

private theorem dvd_of_dvd_three_mul_r8 {d x : Nat} (h3 : d % 3 ≠ 0) (h : d ∣ 3 * x) : d ∣ x := by
  rcases h with ⟨q, hq⟩
  have hq_div3 : q % 3 = 0 := by
    have hmod : (d * q) % 3 = ((d % 3) * (q % 3)) % 3 := Nat.mul_mod d q 3
    have h0 : (d * q) % 3 = 0 := by rw [← hq]; omega
    have hc : d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hc with h1 | h2
    · rw [h1] at hmod; omega
    · rw [h2] at hmod; omega
  refine ⟨q / 3, ?_⟩
  have hq_eq : q = 3 * (q / 3) := by omega
  rw [hq_eq] at hq
  have h3m : d * (3 * (q / 3)) = 3 * (d * (q / 3)) := by ac_rfl
  rw [h3m] at hq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hq

private theorem dvd_of_dvd_pow3_mul_r8 {d : Nat} (h3 : d % 3 ≠ 0) :
    ∀ (b x : Nat), d ∣ 3 ^ b * x → d ∣ x := by
  intro b
  induction b with
  | zero => intro x h; simpa using h
  | succ b ih =>
    intro x h
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ b) 3, Nat.mul_assoc] at h
    exact ih x (dvd_of_dvd_three_mul_r8 h3 h)

private theorem dvd_mul_left_r8 {d a b : Nat} (h : d ∣ b) : d ∣ a * b := by
  rcases h with ⟨t, ht⟩
  exact ⟨a * t, by rw [ht]; ac_rfl⟩

private theorem dvd_of_dvd_add_right_r8 {d a b : Nat} (hsum : d ∣ a + b) (hb : d ∣ b) : d ∣ a := by
  rcases hsum with ⟨x, hx⟩
  rcases hb with ⟨y, hy⟩
  refine ⟨x - y, ?_⟩
  rw [Nat.mul_sub_left_distrib]; omega

private theorem odd_and_n3_of_dvd_denom {M k S : Nat}
    (hk : 1 ≤ k) (hS : 1 ≤ S) (hlt : 3 ^ S < 2 ^ k)
    (hMD : M ∣ (2 ^ k - 3 ^ S)) : M % 2 = 1 ∧ M % 3 ≠ 0 := by
  have h2k_even : 2 ^ k % 2 = 0 := by
    have : k = (k - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have h3S_odd := pow3_odd_r8 S
  have hD_odd : (2 ^ k - 3 ^ S) % 2 = 1 := by omega
  have h3S_div3 : 3 ^ S % 3 = 0 := by
    have : S = (S - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have h2k_n3 := pow2_not_dvd3_r8 k
  have hD_n3 : (2 ^ k - 3 ^ S) % 3 ≠ 0 := by omega
  rcases hMD with ⟨q, hq⟩
  constructor
  · have hmod : (M * q) % 2 = ((M % 2) * (q % 2)) % 2 := Nat.mul_mod M q 2
    rw [← hq, hD_odd] at hmod
    by_cases h0 : M % 2 = 0
    · rw [h0] at hmod; simp at hmod
    · omega
  · intro hM3
    have hmod : (M * q) % 3 = ((M % 3) * (q % 3)) % 3 := Nat.mul_mod M q 3
    rw [← hq, hM3] at hmod
    simp at hmod
    exact hD_n3 hmod

/-- **1a. 波浪和直接旋转恒等式**（对一切 `m ≥ 1` 统一成立，由 1-上循环律直接导出！）：
    `2^(b0.r + b0.e) * W(rotateOne (b0 :: rest)) + 3^S * (3^b0.r - 2^b0.r) = 3^b0.r * W(b0 :: rest) + 2^k * (3^b0.r - 2^b0.r)`。 -/
theorem waveSum_rotateOne_identity (b0 : Block) (rest : List Block) :
    2 ^ (b0.r + b0.e) * waveSum (rotateOne (b0 :: rest)) +
      3 ^ sumR (b0 :: rest) * (3 ^ b0.r - 2 ^ b0.r) =
    3 ^ b0.r * waveSum (b0 :: rest) +
      2 ^ sumRE (b0 :: rest) * (3 ^ b0.r - 2 ^ b0.r) := by
  simp only [rotateOne, waveSum_append]
  have hws1 : waveSum [b0] = 3 ^ b0.r - 2 ^ b0.r := by
    simp [waveSum, sumR]
  have hsr1 : sumR [b0] = b0.r := by simp [sumR]
  rw [hws1, hsr1, Nat.mul_add]
  change 2 ^ (b0.r + b0.e) * (3 ^ b0.r * waveSum rest) +
      2 ^ (b0.r + b0.e) * (2 ^ sumRE rest * (3 ^ b0.r - 2 ^ b0.r)) +
      3 ^ (b0.r + sumR rest) * (3 ^ b0.r - 2 ^ b0.r) =
    3 ^ b0.r * (3 ^ sumR rest * (3 ^ b0.r - 2 ^ b0.r) + 2 ^ (b0.r + b0.e) * waveSum rest) +
      2 ^ ((b0.r + b0.e) + sumRE rest) * (3 ^ b0.r - 2 ^ b0.r)
  rw [Nat.mul_add, Nat.pow_add 3 b0.r (sumR rest), Nat.pow_add 2 (b0.r + b0.e) (sumRE rest)]
  have h1 : 2 ^ (b0.r + b0.e) * (3 ^ b0.r * waveSum rest) =
      3 ^ b0.r * (2 ^ (b0.r + b0.e) * waveSum rest) := by ac_rfl
  have h2 : 2 ^ (b0.r + b0.e) * (2 ^ sumRE rest * (3 ^ b0.r - 2 ^ b0.r)) =
      2 ^ (b0.r + b0.e) * 2 ^ sumRE rest * (3 ^ b0.r - 2 ^ b0.r) := by ac_rfl
  have h3 : 3 ^ b0.r * 3 ^ sumR rest * (3 ^ b0.r - 2 ^ b0.r) =
      3 ^ b0.r * (3 ^ sumR rest * (3 ^ b0.r - 2 ^ b0.r)) := by ac_rfl
  rw [h1, h2, h3]
  ac_rfl

private theorem sumR_le_sumRE_r8 (bs : List Block) : sumR bs ≤ sumRE bs := by
  induction bs with
  | nil => simp [sumR, sumRE]
  | cons b rest ih => simp only [sumR, sumRE]; omega

/-- **1b. 任意因子 `M ∣ (2^k - 3^S)` 下的一步旋转不变性**（涵盖素因子、素数幂、分圆因子！）。 -/
theorem dvd_waveSum_rotateOne_iff {M : Nat} (b0 : Block) (rest : List Block)
    (hS : 1 ≤ sumR (b0 :: rest))
    (hlt : 3 ^ sumR (b0 :: rest) < 2 ^ sumRE (b0 :: rest))
    (hMD : M ∣ (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest))) :
    M ∣ waveSum (b0 :: rest) ↔ M ∣ waveSum (rotateOne (b0 :: rest)) := by
  have hk : 1 ≤ sumRE (b0 :: rest) := Nat.le_trans hS (sumR_le_sumRE_r8 _)
  have hcop := odd_and_n3_of_dvd_denom hk hS hlt hMD
  have hrot := waveSum_rotateOne_identity b0 rest
  let D := 2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)
  have hrel :
      2 ^ (b0.r + b0.e) * waveSum (rotateOne (b0 :: rest)) =
      3 ^ b0.r * waveSum (b0 :: rest) + D * (3 ^ b0.r - 2 ^ b0.r) := by
    dsimp only [D]
    rw [Nat.mul_sub_right_distrib]
    have hle : 3 ^ sumR (b0 :: rest) * (3 ^ b0.r - 2 ^ b0.r) ≤
        2 ^ sumRE (b0 :: rest) * (3 ^ b0.r - 2 ^ b0.r) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    omega
  constructor
  · intro hW0
    have hsum : M ∣ 3 ^ b0.r * waveSum (b0 :: rest) + D * (3 ^ b0.r - 2 ^ b0.r) :=
      Nat.dvd_add (dvd_mul_left_r8 hW0) (Nat.dvd_trans hMD (Nat.dvd_mul_right D _))
    rw [← hrel] at hsum
    exact dvd_of_dvd_pow2_mul_r8 hcop.1 (b0.r + b0.e) _ hsum
  · intro hW1
    have hmul : M ∣ 2 ^ (b0.r + b0.e) * waveSum (rotateOne (b0 :: rest)) :=
      dvd_mul_left_r8 hW1
    rw [hrel] at hmul
    have hterm : M ∣ 3 ^ b0.r * waveSum (b0 :: rest) :=
      dvd_of_dvd_add_right_r8 hmul (Nat.dvd_trans hMD (Nat.dvd_mul_right D _))
    exact dvd_of_dvd_pow3_mul_r8 hcop.2 b0.r _ hterm

/-- **1c. 任意因子 `M ∣ (2^k - 3^S)` 下的任意 j-步旋转不变性定理**。 -/
theorem dvd_waveSum_rotateBlocks_iff (j : Nat) :
    ∀ {M : Nat} (b0 : Block) (rest : List Block),
      1 ≤ sumR (b0 :: rest) →
      3 ^ sumR (b0 :: rest) < 2 ^ sumRE (b0 :: rest) →
      M ∣ (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)) →
      (M ∣ waveSum (b0 :: rest) ↔ M ∣ waveSum (rotateBlocks j (b0 :: rest))) := by
  induction j with
  | zero => intro M b0 rest _ _ _; exact Iff.rfl
  | succ j ih =>
    intro M b0 rest hS hlt hMD
    have hstep := dvd_waveSum_rotateOne_iff b0 rest hS hlt hMD
    cases hrot : rotateOne (b0 :: rest) with
    | nil =>
      cases rest <;> simp [rotateOne] at hrot
    | cons c0 crest =>
      have hSR : sumR (c0 :: crest) = sumR (b0 :: rest) := by
        rw [← hrot]; exact sumR_rotateOne _
      have hSRE : sumRE (c0 :: crest) = sumRE (b0 :: rest) := by
        rw [← hrot]; exact sumRE_rotateOne _
      have hih := ih c0 crest (by rw [hSR]; exact hS) (by rw [hSR, hSRE]; exact hlt)
        (by rw [hSR, hSRE]; exact hMD)
      change M ∣ waveSum (b0 :: rest) ↔ M ∣ waveSum (rotateBlocks j (rotateOne (b0 :: rest)))
      rw [hrot]
      rw [hrot] at hstep
      exact Iff.trans hstep hih

/-! ## 第二节：一般 g-重分圆几何和分裂与 {2,3}-光滑 g 无条件互素定理 -/

/-- 齐次几何分圆和：`geomSum a b g = ∑_{j=0}^{g-1} a^j * b^(g-1-j)`。 -/
def geomSum (a b : Nat) : Nat → Nat
  | 0 => 0
  | g + 1 => a ^ g + b * geomSum a b g

/-- **2a. 一般 g-次幂差精确分解**：对一切 `b ≤ a` 与 `g : Nat`，`(a - b) * geomSum a b g = a^g - b^g`。 -/
theorem geomSum_mul_sub (a b : Nat) (hle : b ≤ a) :
    ∀ g : Nat, (a - b) * geomSum a b g = a ^ g - b ^ g := by
  intro g
  induction g with
  | zero => simp [geomSum]
  | succ g ih =>
    simp only [geomSum, Nat.mul_add]
    have h2 : (a - b) * (b * geomSum a b g) = b * ((a - b) * geomSum a b g) := by ac_rfl
    rw [h2, ih, Nat.mul_sub_right_distrib, Nat.mul_sub_left_distrib]
    have hpow_le : b ^ g ≤ a ^ g := Nat.pow_le_pow_left hle g
    have hA : a * a ^ g = a ^ (g + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hB : b * b ^ g = b ^ (g + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hC : b * a ^ g ≤ a * a ^ g := Nat.mul_le_mul_right _ hle
    have hD : b * b ^ g ≤ b * a ^ g := Nat.mul_le_mul_left _ hpow_le
    rw [hA] at hC ⊢
    rw [hB] at hD ⊢
    omega

/-- 辅助同余：若 `d ∣ (a - b)`（`b ≤ a`），则 `d` 整除 `geomSum a b g` 与 `g * b^(g - 1)` 之差（以 `g * b^g` 形式免下溢）。 -/
private theorem geomSum_mul_b_mod {d a b : Nat} (hle : b ≤ a) (hd : d ∣ (a - b)) :
    ∀ g : Nat, d ∣ geomSum a b g → d ∣ g * b ^ g := by
  -- 证明强版：b * geomSum a b g = g * b^g + (a - b) * Q（纯 Nat 等式！）
  suffices hrep : ∀ g : Nat, ∃ Q : Nat, b * geomSum a b g = g * b ^ g + (a - b) * Q by
    intro g hdg
    obtain ⟨Q, hQ⟩ := hrep g
    have hL : d ∣ b * geomSum a b g := dvd_mul_left_r8 hdg
    rw [hQ] at hL
    exact dvd_of_dvd_add_right_r8 hL (Nat.dvd_trans hd (Nat.dvd_mul_right _ Q))
  -- 先证 ∀ g, ∃ P, a^g = b^g + (a - b) * P
  have hpow_rep : ∀ g : Nat, ∃ P : Nat, a ^ g = b ^ g + (a - b) * P := by
    intro g
    refine ⟨geomSum a b g, ?_⟩
    have hm := geomSum_mul_sub a b hle g
    have hpl : b ^ g ≤ a ^ g := Nat.pow_le_pow_left hle g
    omega
  intro g
  induction g with
  | zero => exact ⟨0, by simp [geomSum]⟩
  | succ g ih =>
    obtain ⟨Q, hQ⟩ := ih
    obtain ⟨P, hP⟩ := hpow_rep g
    -- b * (a^g + b * geomSum a b g) = b * a^g + b * (b * geomSum a b g)
    -- = b * (b^g + (a-b)*P) + b * (g * b^g + (a-b)*Q)
    -- = (g + 1) * b^(g+1) + (a - b) * (b * P + b * Q)
    refine ⟨b * P + b * Q, ?_⟩
    simp only [geomSum]
    rw [Nat.mul_add, hP, hQ, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h1 : b * b ^ g = b ^ (g + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : b * (g * b ^ g) = g * b ^ (g + 1) := by
      rw [Nat.pow_succ]; ac_rfl
    have h3 : (g + 1) * b ^ (g + 1) = b ^ (g + 1) + g * b ^ (g + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h4 : b * ((a - b) * P) = (a - b) * (b * P) := by ac_rfl
    have h5 : b * ((a - b) * Q) = (a - b) * (b * Q) := by ac_rfl
    rw [h1, h2, h3, h4, h5]
    omega

/-- **2b. 一般 g-重分圆公因子整除定理**：
    对任意 `k₀, S₀ ≥ 1`（`3^S₀ < 2^k₀`）与任意 `g : Nat`，
    `2^k₀ - 3^S₀` 与 `geomSum (2^k₀) (3^S₀) g` 的**任何公因子 `d` 必整除 `g`**！ -/
theorem geomSum_gcd_dvd_g {k₀ S₀ g d : Nat}
    (hk₀ : 1 ≤ k₀) (hS₀ : 1 ≤ S₀) (hlt : 3 ^ S₀ < 2 ^ k₀)
    (hd1 : d ∣ (2 ^ k₀ - 3 ^ S₀))
    (hd2 : d ∣ geomSum (2 ^ k₀) (3 ^ S₀) g) :
    d ∣ g := by
  have hcop := odd_and_n3_of_dvd_denom hk₀ hS₀ hlt hd1
  have hgb := geomSum_mul_b_mod (Nat.le_of_lt hlt) hd1 g hd2
  have hpow : g * (3 ^ S₀) ^ g = 3 ^ (S₀ * g) * g := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  rw [hpow] at hgb
  exact dvd_of_dvd_pow3_mul_r8 hcop.2 (S₀ * g) g hgb

/-- **2c. {2, 3}-光滑分圆无条件互素定理（涵盖 g = 2, 3, 4, 6, 8, 9, 12, ... 全部无限族！）**：
    对任意 `c, e : Nat`，令 `g = 2^c * 3^e`，则 `2^k₀ - 3^S₀` 与 `geomSum (2^k₀) (3^S₀) g`
    **无条件互素**（任何公因子必为 `1`）！ -/
theorem smooth23_cyclotomic_coprime {k₀ S₀ c e d : Nat}
    (hk₀ : 1 ≤ k₀) (hS₀ : 1 ≤ S₀) (hlt : 3 ^ S₀ < 2 ^ k₀)
    (hd1 : d ∣ (2 ^ k₀ - 3 ^ S₀))
    (hd2 : d ∣ geomSum (2 ^ k₀) (3 ^ S₀) (2 ^ c * 3 ^ e)) :
    d = 1 := by
  have hcop := odd_and_n3_of_dvd_denom hk₀ hS₀ hlt hd1
  have hdg : d ∣ 2 ^ c * 3 ^ e := geomSum_gcd_dvd_g hk₀ hS₀ hlt hd1 hd2
  have hd3 : d ∣ 3 ^ e := dvd_of_dvd_pow2_mul_r8 hcop.1 c (3 ^ e) hdg
  have hd1' : d ∣ 1 := by
    have : d ∣ 3 ^ e * 1 := by simpa using hd3
    exact dvd_of_dvd_pow3_mul_r8 hcop.2 e 1 this
  rcases hd1' with ⟨q, hq⟩
  cases d with
  | zero => simp at hq
  | succ d' =>
    cases d' with
    | zero => rfl
    | succ d'' =>
      cases q with
      | zero => simp at hq
      | succ q' =>
        have hle : d'' + 2 ≤ (d'' + 2) * (q' + 1) := Nat.le_mul_of_pos_right _ (by omega)
        change 1 = (d'' + 2) * (q' + 1) at hq
        omega

/-! ## 第三节：半壁 II 无限族非穷举排除定理（纯反证法，覆盖任意 m ≥ 1） -/

/-- 块起点的 Collatz 奇数值：`blockX b = 2^b.r * b.u - 1`。 -/
def blockX (b : Block) : Nat := 2 ^ b.r * b.u - 1

/-- 单块精确跃迁方程的 `blockX` 形式：
    `2^(b.r + b.e) * x_next = 3^b.r * x_cur + (3^b.r - 2^b.r)`。 -/
private theorem single_block_x_eq {b : Block} {r' u' : Nat}
    (hu : 1 ≤ b.u) (hu' : 1 ≤ u') (he : 1 ≤ b.e)
    (htr : 2 ^ (b.e + r') * u' + 1 = 3 ^ b.r * b.u + 2 ^ b.e) :
    2 ^ (b.r + b.e) * (2 ^ r' * u' - 1) =
      3 ^ b.r * (2 ^ b.r * b.u - 1) + (3 ^ b.r - 2 ^ b.r) := by
  have hid := sawtooth_prefix_identity b [] r' u' hu hu' ⟨he, htr⟩
  simpa [sumRE, sumR, waveSum] using hid

/-- 归纳引理：在任意合法块链 `b0 :: bs` 中，若起点 `blockX b0` 满足极小性条件或链闭合，
    则必存在一条链上单步跃迁满足 `x_cur ≤ x_next`（反证法：若每步严格下降则 `x_end < x_0`，与闭合矛盾！）。 -/
private theorem validChain_strict_decr_lt :
    ∀ (bs : List Block) (b0 : Block) (r_end u_end : Nat),
      ValidChain (b0 :: bs) r_end u_end →
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ (c : Block) (rn un : Nat), c ∈ b0 :: bs → 1 ≤ un →
        2 ^ (c.e + rn) * un + 1 = 3 ^ c.r * c.u + 2 ^ c.e →
        2 ^ rn * un - 1 < blockX c) →
      2 ^ r_end * u_end - 1 < blockX b0 := by
  intro bs
  induction bs with
  | nil =>
    intro b0 r_end u_end hval _ _ hu_end hstep
    exact hstep b0 r_end u_end (List.mem_cons_self _ _) hu_end hval.2
  | cons b1 rest ih =>
    intro b0 r_end u_end hval hall hr_end hu_end hstep
    have hb1_u : 1 ≤ b1.u := (hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))).2.2
    have hlt1 : blockX b1 < blockX b0 :=
      hstep b0 b1.r b1.u (List.mem_cons_self _ _) hb1_u hval.2.1
    have hall_tail : ∀ b ∈ b1 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u :=
      fun b hb => hall b (List.mem_cons_of_mem _ hb)
    have hstep_tail : ∀ (c : Block) (rn un : Nat), c ∈ b1 :: rest → 1 ≤ un →
        2 ^ (c.e + rn) * un + 1 = 3 ^ c.r * c.u + 2 ^ c.e →
        2 ^ rn * un - 1 < blockX c :=
      fun c rn un hc => hstep c rn un (List.mem_cons_of_mem _ hc)
    have hlt_tail := ih b1 r_end u_end hval.2.2 hall_tail hr_end hu_end hstep_tail
    exact Nat.lt_trans hlt_tail hlt1

/-- 辅助不等式：若 `e ≥ r` 且 `r ≥ 1`，则 `4 * 3^r < 3 * 2^(r + e) + 2^r`。 -/
private theorem contractive_of_e_ge_r {r e : Nat} (hr : 1 ≤ r) (hge : r ≤ e) :
    4 * 3 ^ r < 3 * 2 ^ (r + e) + 2 ^ r := by
  have h2re : 4 ^ r ≤ 2 ^ (r + e) := by
    have h4eq : 4 ^ r = 2 ^ (r + r) := by
      clear hr hge
      induction r with
      | zero => rfl
      | succ n ih =>
        have : n + 1 + (n + 1) = (n + n) + 2 := by omega
        rw [this, Nat.pow_add 2 (n + n) 2, ← ih, Nat.pow_succ 4 n]
    rw [h4eq]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  -- 只需证 4 * 3^r ≤ 3 * 4^r（对一切 r ≥ 1 成立！）且 0 < 2^r
  have h43 : ∀ n : Nat, 1 ≤ n → 4 * 3 ^ n ≤ 3 * 4 ^ n := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _
      cases n with
      | zero => decide
      | succ n' =>
        have hprev := ih (by omega)
        rw [Nat.pow_succ 3 (n' + 1), Nat.pow_succ 4 (n' + 1)]
        omega
  have hmain := h43 r hr
  have h2r_pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  omega

/-- **3a. 超临界扩张块必然存在定理（纯反证法，覆盖任意块数 m ≥ 1！）**：
    在任意非平凡闭合 `m`-块正循环（每块起点 `blockX b ≥ 3`）中，
    必存在至少一个块 `b ∈ b0 :: bs` 满足超临界扩张不等式：
      `3 * 2^(b.r + b.e) + 2^(b.r) ≤ 4 * 3^(b.r)`，
    且由此立得 `2 ≤ b.r` 与 `b.e < b.r`！ -/
theorem nontrivial_cycle_has_supercritical_block (b0 : Block) (bs : List Block)
    (hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hge3 : ∀ b ∈ b0 :: bs, 3 ≤ blockX b)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    ∃ b ∈ b0 :: bs,
      3 * 2 ^ (b.r + b.e) + 2 ^ b.r ≤ 4 * 3 ^ b.r ∧ 2 ≤ b.r ∧ b.e < b.r := by
  apply Classical.byContradiction
  intro hno
  -- 若无此块，则每个块满足 4 * 3^r < 3 * 2^(r+e) + 2^r，从而对 x ≥ 3 严格收缩 x_next < x！
  have hdecr : ∀ (c : Block) (rn un : Nat), c ∈ b0 :: bs → 1 ≤ un →
      2 ^ (c.e + rn) * un + 1 = 3 ^ c.r * c.u + 2 ^ c.e →
      2 ^ rn * un - 1 < blockX c := by
    intro c rn un hc hun htr
    have hcre := hall c hc
    have hxc3 := hge3 c hc
    have hnot_sc : ¬ (3 * 2 ^ (c.r + c.e) + 2 ^ c.r ≤ 4 * 3 ^ c.r) := by
      intro hsc
      -- 由 hsc 推出 c.e < c.r 与 2 ≤ c.r，与 hno 矛盾
      have he_lt_r : c.e < c.r := by
        apply Classical.byContradiction
        intro hnot_lt
        have hbad := contractive_of_e_ge_r hcre.1 (by omega : c.r ≤ c.e)
        omega
      have hr_ge2 : 2 ≤ c.r := by omega
      exact hno ⟨c, hc, hsc, hr_ge2, he_lt_r⟩
    have hgt : 4 * 3 ^ c.r < 3 * 2 ^ (c.r + c.e) + 2 ^ c.r := by omega
    have hx_eq := single_block_x_eq hcre.2.2 hun hcre.2.1 htr
    have h2le3 : 2 ^ c.r ≤ 3 ^ c.r := Nat.pow_le_pow_left (by decide) c.r
    -- 由 4*3^r < 3*2^(r+e) + 2^r 得 3^r - 2^r < 3 * (2^(r+e) - 3^r) ≤ blockX c * (2^(r+e) - 3^r)
    have hgap : 3 ^ c.r < 2 ^ (c.r + c.e) := by omega
    have hmul3 : 3 * (2 ^ (c.r + c.e) - 3 ^ c.r) ≤ blockX c * (2 ^ (c.r + c.e) - 3 ^ c.r) :=
      Nat.mul_le_mul_right _ hxc3
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at hmul3
    have hle1 : 3 * 3 ^ c.r ≤ 3 * 2 ^ (c.r + c.e) := Nat.mul_le_mul_left 3 (Nat.le_of_lt hgap)
    have hle2 : blockX c * 3 ^ c.r ≤ blockX c * 2 ^ (c.r + c.e) := Nat.mul_le_mul_left _ (Nat.le_of_lt hgap)
    have hcomm1 : 3 ^ c.r * blockX c = blockX c * 3 ^ c.r := Nat.mul_comm _ _
    have hcomm2 : 2 ^ (c.r + c.e) * blockX c = blockX c * 2 ^ (c.r + c.e) := Nat.mul_comm _ _
    change 2 ^ (c.r + c.e) * (2 ^ rn * un - 1) = 3 ^ c.r * blockX c + (3 ^ c.r - 2 ^ c.r) at hx_eq
    have hlt_mul : 2 ^ (c.r + c.e) * (2 ^ rn * un - 1) < 2 ^ (c.r + c.e) * blockX c := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hb0 := hall b0 (List.mem_cons_self _ _)
  have hcontra := validChain_strict_decr_lt bs b0 b0.r b0.u hcyc hall hb0.1 hb0.2.2 hdecr
  change blockX b0 < blockX b0 at hcontra
  omega

/-- **3b. 无限族排除定理 I（全 r_i = 1 排除，任意块数 m ≥ 1、任意 e_i ≥ 1）**。 -/
theorem no_nontrivial_cycle_all_r_eq_1 (b0 : Block) (bs : List Block)
    (hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hge3 : ∀ b ∈ b0 :: bs, 3 ≤ blockX b)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hr1 : ∀ b ∈ b0 :: bs, b.r = 1) : False := by
  obtain ⟨b, hb, _, hr2, _⟩ := nontrivial_cycle_has_supercritical_block b0 bs hall hge3 hcyc
  have := hr1 b hb
  omega

/-- **3c. 无限族排除定理 II（全 e_i ≥ r_i 排除，任意块数 m ≥ 1）**。 -/
theorem no_nontrivial_cycle_all_e_ge_r (b0 : Block) (bs : List Block)
    (hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hge3 : ∀ b ∈ b0 :: bs, 3 ≤ blockX b)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hge : ∀ b ∈ b0 :: bs, b.r ≤ b.e) : False := by
  obtain ⟨b, hb, _, _, hlt⟩ := nontrivial_cycle_has_supercritical_block b0 bs hall hge3 hcyc
  have := hge b hb
  omega

/-- **3d. 3-adic LTE × 超临界扩张联合定理（任意块数 m ≥ 1）**：
    若非平凡正循环中所有块满足 `3^v ∣ b.u`（`v ≥ 1`），则必存在至少一块满足 `2 * 3^(v - 1) < b.r`！
    （特别地，当 `v = 1` 即全部偶数游程 `e_i` 为偶数时，必含 `r_i ≥ 3`！） -/
theorem cycle_all_div_pow3_has_large_r (b0 : Block) (bs : List Block) (v : Nat)
    (hv : 1 ≤ v)
    (hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hdiv3 : ∀ b ∈ b0 :: bs, 3 ^ v ∣ b.u)
    (hge3 : ∀ b ∈ b0 :: bs, 3 ≤ blockX b)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    ∃ b ∈ b0 :: bs, 2 * 3 ^ (v - 1) < b.r := by
  have hall3 : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 3 ^ v ∣ b.u :=
    fun b hb => ⟨(hall b hb).1, (hall b hb).2.1, hdiv3 b hb⟩
  have hlock := m_block_cycle_min_v3_lock b0 bs v hv hall3 hcyc
  obtain ⟨b, hb, _, _, he_lt_r⟩ := nontrivial_cycle_has_supercritical_block b0 bs hall hge3 hcyc
  have hdvd_e : 2 * 3 ^ (v - 1) ∣ b.e := hlock b hb
  have he_pos : 0 < b.e := by have := (hall b hb).2.1; omega
  have hle_e : 2 * 3 ^ (v - 1) ≤ b.e := Nat.le_of_dvd he_pos hdvd_e
  exact ⟨b, hb, by omega⟩

/-! ## 第四节：周期阴影精确指数排斥定理（打通半壁 II 上循环与半壁 I 轨道复杂度） -/

private theorem pow2_dvd_of_pow2_dvd_mul_pow3_r8 (k s d : Nat)
    (hdvd : 2 ^ k ∣ 3 ^ s * d) : 2 ^ k ∣ d := by
  induction k generalizing d with
  | zero => exact Nat.one_dvd d
  | succ k ih =>
    rcases hdvd with ⟨q, hq⟩
    have h3odd := pow3_odd_r8 s
    have hd_even : d % 2 = 0 := by
      have hmul_even : (3 ^ s * d) % 2 = 0 := by
        rw [hq, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]; omega
      have hmod : (3 ^ s * d) % 2 = ((3 ^ s % 2) * (d % 2)) % 2 := Nat.mul_mod _ _ 2
      rw [h3odd] at hmod; omega
    have hd_eq : d = 2 * (d / 2) := by omega
    have hq' : 3 ^ s * (d / 2) = 2 ^ k * q := by
      rw [hd_eq, Nat.mul_left_comm, Nat.pow_succ] at hq
      have hcomm : 2 ^ k * 2 * q = 2 * (2 ^ k * q) := by ac_rfl
      rw [hcomm] at hq
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq
    rcases ih (d / 2) ⟨q, hq'⟩ with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hd_eq, ht, Nat.pow_succ]; ac_rfl

/-- **4a. 负侧/高斜率周期阴影精确指数排斥定理**（涵盖 `-1, -5, -17` 及全部 $3^S > 2^k$ 有理/整数模式！）：
    对任意块模式 `bs`（满足 `2^(sumRE bs) < 3^(sumR bs)` 与 `1 ≤ waveSum bs`），
    若正整数 `x₀ ≥ 1` 连续 `q` 轮满足 `bs^q` 的轨道方程
      `2^(q * k₁) * y = 3^(q * S₁) * x₀ + waveSum (repeatBlocks q bs)`，
    则必精确成立：
      1) `2^(q * k₁) ∣ ((3^S₁ - 2^k₁) * x₀ + waveSum bs)`；
      2) `2^(q * k₁) ≤ (3^S₁ - 2^k₁) * x₀ + waveSum bs`（连续跟踪次数严格受限于 `O(log x₀)`！）。 -/
theorem positive_shadow_neg_pattern_repulsion (bs : List Block) (q x₀ y : Nat)
    (hx₀ : 1 ≤ x₀)
    (hlt : 2 ^ sumRE bs < 3 ^ sumR bs)
    (horb : 2 ^ (q * sumRE bs) * y = 3 ^ (q * sumR bs) * x₀ + waveSum (repeatBlocks q bs)) :
    2 ^ (q * sumRE bs) ∣ ((3 ^ sumR bs - 2 ^ sumRE bs) * x₀ + waveSum bs) ∧
    2 ^ (q * sumRE bs) ≤ (3 ^ sumR bs - 2 ^ sumRE bs) * x₀ + waveSum bs := by
  let D₁ := 3 ^ sumR bs - 2 ^ sumRE bs
  have hD₁_pos : 1 ≤ D₁ := by dsimp only [D₁]; omega
  have hrep := waveSum_repeatBlocks_mul_neg q bs (Nat.le_of_lt hlt)
  -- 两边乘以 D₁：
  -- D₁ * (2^(q*k1) * y) = 3^(q*S1) * (D₁ * x₀) + W(bs) * (3^(q*S1) - 2^(q*k1))
  -- 移项得：2^(q*k1) * (D₁ * y + W(bs)) = 3^(q*S1) * (D₁ * x₀ + W(bs))！
  have hmul : 2 ^ (q * sumRE bs) * (D₁ * y + waveSum bs) =
      3 ^ (q * sumR bs) * (D₁ * x₀ + waveSum bs) := by
    have h1 := congrArg (· * D₁) horb
    dsimp only at h1
    rw [Nat.add_mul] at h1
    have hrep' : waveSum (repeatBlocks q bs) * D₁ =
        waveSum bs * (3 ^ (q * sumR bs) - 2 ^ (q * sumRE bs)) := hrep
    rw [hrep'] at h1
    have hpow_le : 2 ^ (q * sumRE bs) ≤ 3 ^ (q * sumR bs) := by
      have : (2 ^ sumRE bs) ^ q ≤ (3 ^ sumR bs) ^ q := Nat.pow_le_pow_left (Nat.le_of_lt hlt) q
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (sumRE bs) q, Nat.mul_comm (sumR bs) q] at this
      exact this
    rw [Nat.mul_sub_left_distrib (waveSum bs)] at h1
    have hle_w : waveSum bs * 2 ^ (q * sumRE bs) ≤ waveSum bs * 3 ^ (q * sumR bs) :=
      Nat.mul_le_mul_left _ hpow_le
    rw [Nat.mul_add, Nat.mul_add]
    have hA : 2 ^ (q * sumRE bs) * y * D₁ = 2 ^ (q * sumRE bs) * (D₁ * y) := by ac_rfl
    have hB : 2 ^ (q * sumRE bs) * waveSum bs = waveSum bs * 2 ^ (q * sumRE bs) := by ac_rfl
    have hC : 3 ^ (q * sumR bs) * x₀ * D₁ = 3 ^ (q * sumR bs) * (D₁ * x₀) := by ac_rfl
    have hD : 3 ^ (q * sumR bs) * waveSum bs = waveSum bs * 3 ^ (q * sumR bs) := by ac_rfl
    rw [hA, hC] at h1
    rw [hB, hD]
    omega
  have hdvd3 : 2 ^ (q * sumRE bs) ∣ 3 ^ (q * sumR bs) * (D₁ * x₀ + waveSum bs) :=
    ⟨D₁ * y + waveSum bs, hmul.symm⟩
  have hdvd : 2 ^ (q * sumRE bs) ∣ (D₁ * x₀ + waveSum bs) :=
    pow2_dvd_of_pow2_dvd_mul_pow3_r8 (q * sumRE bs) (q * sumR bs) _ hdvd3
  have hpos : 0 < D₁ * x₀ + waveSum bs := by
    have : 1 ≤ D₁ * x₀ := Nat.mul_pos hD₁_pos hx₀
    omega
  exact ⟨hdvd, Nat.le_of_dvd hpos hdvd⟩

/-- **4b. 正侧/收缩周期阴影精确二分排斥定理**（`3^S₁ < 2^k₁`）：
    若正整数 `x₀` 连续 `q` 轮跟踪收缩块模式 `bs`，则二者必居其一：
      1) `(2^k₁ - 3^S₁) * x₀ = W(bs)`（`x₀` 已是该模式的精确 $3n+1$ 循环点！）；
      2) 否则 `2^(q * k₁) ≤ |(2^k₁ - 3^S₁) * x₀ - W(bs)|`（指数级定量排斥！）。 -/
theorem positive_shadow_pos_pattern_dichotomy (bs : List Block) (q x₀ y : Nat)
    (hlt : 3 ^ sumR bs < 2 ^ sumRE bs)
    (horb : 2 ^ (q * sumRE bs) * y = 3 ^ (q * sumR bs) * x₀ + waveSum (repeatBlocks q bs)) :
    let D₁ := 2 ^ sumRE bs - 3 ^ sumR bs
    (D₁ * x₀ = waveSum bs) ∨
    (waveSum bs < D₁ * x₀ ∧ 2 ^ (q * sumRE bs) ≤ D₁ * x₀ - waveSum bs) ∨
    (D₁ * x₀ < waveSum bs ∧ 2 ^ (q * sumRE bs) ≤ waveSum bs - D₁ * x₀) := by
  intro D₁
  have hrep := waveSum_repeatBlocks_mul_pos q bs (Nat.le_of_lt hlt)
  have h1 := congrArg (· * D₁) horb
  dsimp only at h1
  rw [Nat.add_mul] at h1
  have hrep' : waveSum (repeatBlocks q bs) * D₁ =
      waveSum bs * (2 ^ (q * sumRE bs) - 3 ^ (q * sumR bs)) := hrep
  rw [hrep', Nat.mul_sub_left_distrib (waveSum bs)] at h1
  have hpow_le : 3 ^ (q * sumR bs) ≤ 2 ^ (q * sumRE bs) := by
    have : (3 ^ sumR bs) ^ q ≤ (2 ^ sumRE bs) ^ q := Nat.pow_le_pow_left (Nat.le_of_lt hlt) q
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (sumR bs) q, Nat.mul_comm (sumRE bs) q] at this
    exact this
  have hle_w : waveSum bs * 3 ^ (q * sumR bs) ≤ waveSum bs * 2 ^ (q * sumRE bs) :=
    Nat.mul_le_mul_left _ hpow_le
  -- 整理核心恒等式：2^(q*k1) * (D1 * y) + 3^(q*S1) * W(bs) = 3^(q*S1) * (D1 * x₀) + 2^(q*k1) * W(bs)
  have hcore :
      2 ^ (q * sumRE bs) * (D₁ * y) + 3 ^ (q * sumR bs) * waveSum bs =
      3 ^ (q * sumR bs) * (D₁ * x₀) + 2 ^ (q * sumRE bs) * waveSum bs := by
    have hA : 2 ^ (q * sumRE bs) * y * D₁ = 2 ^ (q * sumRE bs) * (D₁ * y) := by ac_rfl
    have hB : 3 ^ (q * sumR bs) * x₀ * D₁ = 3 ^ (q * sumR bs) * (D₁ * x₀) := by ac_rfl
    have hC : waveSum bs * 2 ^ (q * sumRE bs) = 2 ^ (q * sumRE bs) * waveSum bs := by ac_rfl
    have hD : waveSum bs * 3 ^ (q * sumR bs) = 3 ^ (q * sumR bs) * waveSum bs := by ac_rfl
    rw [hA, hB, hC, hD] at h1
    omega
  by_cases heq : D₁ * x₀ = waveSum bs
  · exact Or.inl heq
  · by_cases hgt : waveSum bs < D₁ * x₀
    · right; left
      refine ⟨hgt, ?_⟩
      -- 2^(q*k1) * (D1 * y - W(bs)) = 3^(q*S1) * (D1 * x0 - W(bs))
      have hmul_sub : 2 ^ (q * sumRE bs) * (D₁ * y - waveSum bs) =
          3 ^ (q * sumR bs) * (D₁ * x₀ - waveSum bs) := by
        have h3lt : 3 ^ (q * sumR bs) * waveSum bs < 3 ^ (q * sumR bs) * (D₁ * x₀) :=
          Nat.mul_lt_mul_of_pos_left hgt (Nat.pow_pos (by decide))
        have h2gt : waveSum bs < D₁ * y := by
          have : 2 ^ (q * sumRE bs) * waveSum bs < 2 ^ (q * sumRE bs) * (D₁ * y) := by omega
          exact Nat.lt_of_mul_lt_mul_left this
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        omega
      have hdvd := pow2_dvd_of_pow2_dvd_mul_pow3_r8 (q * sumRE bs) (q * sumR bs) _
        ⟨D₁ * y - waveSum bs, hmul_sub.symm⟩
      exact Nat.le_of_dvd (by omega) hdvd
    · right; right
      have hlt' : D₁ * x₀ < waveSum bs := by omega
      refine ⟨hlt', ?_⟩
      -- 2^(q*k1) * (W(bs) - D1 * y) = 3^(q*S1) * (W(bs) - D1 * x0)
      have hmul_sub : 2 ^ (q * sumRE bs) * (waveSum bs - D₁ * y) =
          3 ^ (q * sumR bs) * (waveSum bs - D₁ * x₀) := by
        have h3lt : 3 ^ (q * sumR bs) * (D₁ * x₀) < 3 ^ (q * sumR bs) * waveSum bs :=
          Nat.mul_lt_mul_of_pos_left hlt' (Nat.pow_pos (by decide))
        have h2gt : D₁ * y < waveSum bs := by
          have : 2 ^ (q * sumRE bs) * (D₁ * y) < 2 ^ (q * sumRE bs) * waveSum bs := by omega
          exact Nat.lt_of_mul_lt_mul_left this
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        omega
      have hdvd := pow2_dvd_of_pow2_dvd_mul_pow3_r8 (q * sumRE bs) (q * sumR bs) _
        ⟨waveSum bs - D₁ * y, hmul_sub.symm⟩
      exact Nat.le_of_dvd (by omega) hdvd

end CollatzResearch
