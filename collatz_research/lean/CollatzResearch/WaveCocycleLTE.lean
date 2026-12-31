import CollatzResearch.Core
import CollatzResearch.BlockCircuit
import CollatzResearch.BlockCircuitAdvanced
import CollatzResearch.BlockCircuitGeneral
import CollatzResearch.BlockCircuitExact

namespace CollatzResearch

/-!
# 路线 II-1 深化：波浪和 1-上循环律、对半互素分圆分裂与任意阶 3-adic LTE 定理

本模块全部在纯 Lean 4 内核中（零 Mathlib、零 `sorry`）形式化以下代数与 $p$-adic 武器：
1. **波浪和 1-上循环律**（`waveSum_append`）：
   `waveSum (bs₁ ++ bs₂) = 3^(sumR bs₂) * waveSum bs₁ + 2^(sumRE bs₁) * waveSum bs₂`。
2. **$g$-重周期块表因子分解定理**（`waveSum_repeatBlocks_mul_pos` / `waveSum_repeatBlocks_mul_neg`）：
   `waveSum (repeatBlocks g bs) * |2^k₁ - 3^S₁| = waveSum bs * |2^(g*k₁) - 3^(g*S₁)|`；
   推论 `trivial_repeat_waveSum_eq_denom`：平凡循环 `(1,1)` 重复 $g$ 次精确满足 `W = 2^(2g) - 3^g`。
3. **偶 $(k, S)$ 对半互素分圆分裂定理**（`half_factors_coprime`, `half_split_waveSum_div_iff`）：
   对 $2^{2k'} - 3^{2S'} = (2^{k'} - 3^{S'})(2^{k'} + 3^{S'})$，证明两因子互素（公共约数必为 $1$），
   且对平衡两半分解 `bs₁ ++ bs₂`（`sumR = S'`, `sumRE = k'`），有：
     - `D_- ∣ W(bs₁ ++ bs₂) ⇔ D_- ∣ (W(bs₁) + W(bs₂))`
     - `D_+ ∣ W(bs₁ ++ bs₂) ⇔ D_+ ∣ |W(bs₁) - W(bs₂)|`
4. **完整任意阶 $p=3$ 升幂引理（Full 3-adic LTE）**（`lte_3_pow2_even_iff`）：
   对一切 `v : Nat` 与 `a ≥ 1`，精确成立：
     `3^(v + 1) ∣ (2^(2 * a) - 1)  ⇔  3^v ∣ a`（即 `v₃(2^(2a) - 1) = 1 + v₃(a)`）！
5. **全局 $m$-块电路 3-adic 最小估值锁死定理**（`block_transition_pow3_lock`, `m_block_cycle_min_v3_lock`）：
   若闭合 $m$-块电路上所有块满足 `3^v ∣ u_i`（`v ≥ 1`），则**每一个**偶数游程长 `e_i` 必被 `2 * 3^(v - 1)` 整除！
-/

/-! ## 第一节：波浪和 1-上循环律与 g-重周期因子分解 -/

private theorem sumR_append_wc (xs ys : List Block) :
    sumR (xs ++ ys) = sumR xs + sumR ys := by
  induction xs with
  | nil => simp [sumR]
  | cons b rest ih =>
    change b.r + sumR (rest ++ ys) = (b.r + sumR rest) + sumR ys
    rw [ih, Nat.add_assoc]

private theorem sumRE_append_wc (xs ys : List Block) :
    sumRE (xs ++ ys) = sumRE xs + sumRE ys := by
  induction xs with
  | nil => simp [sumRE]
  | cons b rest ih =>
    change (b.r + b.e) + sumRE (rest ++ ys) = ((b.r + b.e) + sumRE rest) + sumRE ys
    rw [ih]; omega

/-- **1. 波浪和 1-上循环恒等式**：
    对任意两段块表 `bs₁, bs₂`，精确成立：
      W(bs₁ ++ bs₂) = 3^(sumR bs₂) * W(bs₁) + 2^(sumRE bs₁) * W(bs₂)。 -/
theorem waveSum_append (bs₁ bs₂ : List Block) :
    waveSum (bs₁ ++ bs₂) =
      3 ^ sumR bs₂ * waveSum bs₁ + 2 ^ sumRE bs₁ * waveSum bs₂ := by
  induction bs₁ with
  | nil =>
    simp [waveSum, sumRE]
  | cons b rest ih =>
    change 3 ^ sumR (rest ++ bs₂) * (3 ^ b.r - 2 ^ b.r) +
        2 ^ (b.r + b.e) * waveSum (rest ++ bs₂) =
      3 ^ sumR bs₂ * (3 ^ sumR rest * (3 ^ b.r - 2 ^ b.r) + 2 ^ (b.r + b.e) * waveSum rest) +
        2 ^ ((b.r + b.e) + sumRE rest) * waveSum bs₂
    rw [sumR_append_wc, ih, Nat.pow_add 3 (sumR rest) (sumR bs₂),
        Nat.pow_add 2 (b.r + b.e) (sumRE rest), Nat.mul_add, Nat.mul_add]
    have h1 : 3 ^ sumR rest * 3 ^ sumR bs₂ * (3 ^ b.r - 2 ^ b.r) =
        3 ^ sumR bs₂ * (3 ^ sumR rest * (3 ^ b.r - 2 ^ b.r)) := by ac_rfl
    have h2 : 2 ^ (b.r + b.e) * (3 ^ sumR bs₂ * waveSum rest) =
        3 ^ sumR bs₂ * (2 ^ (b.r + b.e) * waveSum rest) := by ac_rfl
    have h3 : 2 ^ (b.r + b.e) * (2 ^ sumRE rest * waveSum bs₂) =
        2 ^ (b.r + b.e) * 2 ^ sumRE rest * waveSum bs₂ := by ac_rfl
    rw [h1, h2, h3, Nat.add_assoc]

/-- 将块表重复拼接 g 次。 -/
def repeatBlocks : Nat → List Block → List Block
  | 0, _ => []
  | g + 1, bs => bs ++ repeatBlocks g bs

theorem sumR_repeatBlocks (g : Nat) (bs : List Block) :
    sumR (repeatBlocks g bs) = g * sumR bs := by
  induction g with
  | zero => simp [repeatBlocks, sumR]
  | succ g ih =>
    simp only [repeatBlocks, sumR_append_wc, ih, Nat.succ_mul]
    omega

theorem sumRE_repeatBlocks (g : Nat) (bs : List Block) :
    sumRE (repeatBlocks g bs) = g * sumRE bs := by
  induction g with
  | zero => simp [repeatBlocks, sumRE]
  | succ g ih =>
    simp only [repeatBlocks, sumRE_append_wc, ih, Nat.succ_mul]
    omega

/-- **2a. g-重周期块表因子分解（3n+1 方向：`3^S ≤ 2^k`）**：
    `W(bs^g) * (2^k - 3^S) = W(bs) * (2^(g*k) - 3^(g*S))`。 -/
theorem waveSum_repeatBlocks_mul_pos (g : Nat) (bs : List Block)
    (hle : 3 ^ sumR bs ≤ 2 ^ sumRE bs) :
    waveSum (repeatBlocks g bs) * (2 ^ sumRE bs - 3 ^ sumR bs) =
      waveSum bs * (2 ^ (g * sumRE bs) - 3 ^ (g * sumR bs)) := by
  induction g with
  | zero =>
    simp [repeatBlocks, waveSum]
  | succ g ih =>
    simp only [repeatBlocks, waveSum_append, sumR_repeatBlocks, sumRE_repeatBlocks]
    rw [Nat.add_mul]
    have h2 : 2 ^ sumRE bs * waveSum (repeatBlocks g bs) * (2 ^ sumRE bs - 3 ^ sumR bs) =
        2 ^ sumRE bs * (waveSum (repeatBlocks g bs) * (2 ^ sumRE bs - 3 ^ sumR bs)) := by ac_rfl
    rw [h2, ih]
    have hpow_le : 3 ^ (g * sumR bs) ≤ 2 ^ (g * sumRE bs) := by
      have : (3 ^ sumR bs) ^ g ≤ (2 ^ sumRE bs) ^ g := Nat.pow_le_pow_left hle g
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (sumR bs) g, Nat.mul_comm (sumRE bs) g] at this
      exact this
    have h1 : 3 ^ (g * sumR bs) * waveSum bs * (2 ^ sumRE bs - 3 ^ sumR bs) =
        waveSum bs * (3 ^ (g * sumR bs) * (2 ^ sumRE bs - 3 ^ sumR bs)) := by ac_rfl
    have h3 : 2 ^ sumRE bs * (waveSum bs * (2 ^ (g * sumRE bs) - 3 ^ (g * sumR bs))) =
        waveSum bs * (2 ^ sumRE bs * (2 ^ (g * sumRE bs) - 3 ^ (g * sumR bs))) := by ac_rfl
    rw [h1, h3, ← Nat.mul_add]
    congr 1
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    have hA : 3 ^ (g * sumR bs) * 3 ^ sumR bs = 3 ^ ((g + 1) * sumR bs) := by
      rw [← Nat.pow_add, Nat.succ_mul]
    have hB : 2 ^ sumRE bs * 2 ^ (g * sumRE bs) = 2 ^ ((g + 1) * sumRE bs) := by
      rw [← Nat.pow_add, Nat.succ_mul, Nat.add_comm]
    have hC : 3 ^ (g * sumR bs) * 2 ^ sumRE bs = 2 ^ sumRE bs * 3 ^ (g * sumR bs) := by ac_rfl
    have hle1 : 3 ^ ((g + 1) * sumR bs) ≤ 3 ^ (g * sumR bs) * 2 ^ sumRE bs := by
      rw [← hA]; exact Nat.mul_le_mul_left _ hle
    have hle2 : 2 ^ sumRE bs * 3 ^ (g * sumR bs) ≤ 2 ^ ((g + 1) * sumRE bs) := by
      rw [← hB]; exact Nat.mul_le_mul_left _ hpow_le
    rw [hA, hB]
    omega

/-- **2b. g-重周期块表因子分解（3n-1 方向：`2^k ≤ 3^S`）**：
    `W(bs^g) * (3^S - 2^k) = W(bs) * (3^(g*S) - 2^(g*k))`。 -/
theorem waveSum_repeatBlocks_mul_neg (g : Nat) (bs : List Block)
    (hle : 2 ^ sumRE bs ≤ 3 ^ sumR bs) :
    waveSum (repeatBlocks g bs) * (3 ^ sumR bs - 2 ^ sumRE bs) =
      waveSum bs * (3 ^ (g * sumR bs) - 2 ^ (g * sumRE bs)) := by
  induction g with
  | zero =>
    simp [repeatBlocks, waveSum]
  | succ g ih =>
    simp only [repeatBlocks, waveSum_append, sumR_repeatBlocks, sumRE_repeatBlocks]
    rw [Nat.add_mul]
    have h2 : 2 ^ sumRE bs * waveSum (repeatBlocks g bs) * (3 ^ sumR bs - 2 ^ sumRE bs) =
        2 ^ sumRE bs * (waveSum (repeatBlocks g bs) * (3 ^ sumR bs - 2 ^ sumRE bs)) := by ac_rfl
    rw [h2, ih]
    have hpow_le : 2 ^ (g * sumRE bs) ≤ 3 ^ (g * sumR bs) := by
      have : (2 ^ sumRE bs) ^ g ≤ (3 ^ sumR bs) ^ g := Nat.pow_le_pow_left hle g
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (sumRE bs) g, Nat.mul_comm (sumR bs) g] at this
      exact this
    have h1 : 3 ^ (g * sumR bs) * waveSum bs * (3 ^ sumR bs - 2 ^ sumRE bs) =
        waveSum bs * (3 ^ (g * sumR bs) * (3 ^ sumR bs - 2 ^ sumRE bs)) := by ac_rfl
    have h3 : 2 ^ sumRE bs * (waveSum bs * (3 ^ (g * sumR bs) - 2 ^ (g * sumRE bs))) =
        waveSum bs * (2 ^ sumRE bs * (3 ^ (g * sumR bs) - 2 ^ (g * sumRE bs))) := by ac_rfl
    rw [h1, h3, ← Nat.mul_add]
    congr 1
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    have hA : 3 ^ (g * sumR bs) * 3 ^ sumR bs = 3 ^ ((g + 1) * sumR bs) := by
      rw [← Nat.pow_add, Nat.succ_mul]
    have hB : 2 ^ sumRE bs * 2 ^ (g * sumRE bs) = 2 ^ ((g + 1) * sumRE bs) := by
      rw [← Nat.pow_add, Nat.succ_mul, Nat.add_comm]
    have hC : 3 ^ (g * sumR bs) * 2 ^ sumRE bs = 2 ^ sumRE bs * 3 ^ (g * sumR bs) := by ac_rfl
    have hle1 : 3 ^ (g * sumR bs) * 2 ^ sumRE bs ≤ 3 ^ ((g + 1) * sumR bs) := by
      rw [← hA]; exact Nat.mul_le_mul_left _ hle
    have hle2 : 2 ^ ((g + 1) * sumRE bs) ≤ 2 ^ sumRE bs * 3 ^ (g * sumR bs) := by
      rw [← hB]; exact Nat.mul_le_mul_left _ hpow_le
    rw [hA, hB]
    omega

/-- 推论：平凡块 `(r=1, e=1)` 重复 g 次精确满足 `W = 2^(2g) - 3^g`（即 `x₀ = 1`）。 -/
theorem trivial_repeat_waveSum_eq_denom (g : Nat) :
    waveSum (repeatBlocks g [⟨1, 1, 1⟩]) = 2 ^ (g * 2) - 3 ^ g := by
  have h := waveSum_repeatBlocks_mul_pos g [⟨1, 1, 1⟩] (by decide)
  simpa [sumR, sumRE, waveSum] using h

/-! ## 第二节：偶 (k, S) 对半互素分圆分裂定理 -/

private theorem pow3_odd_wc (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem pow2_not_dvd3_wc (k : Nat) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem dvd_of_dvd_two_mul_wc {d x : Nat} (hodd : d % 2 = 1) (h : d ∣ 2 * x) : d ∣ x := by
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

private theorem dvd_of_dvd_pow2_mul_wc {d : Nat} (hodd : d % 2 = 1) :
    ∀ (a x : Nat), d ∣ 2 ^ a * x → d ∣ x := by
  intro a
  induction a with
  | zero => intro x h; simpa using h
  | succ a ih =>
    intro x h
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc] at h
    exact ih x (dvd_of_dvd_two_mul_wc hodd h)

private theorem dvd_of_dvd_three_mul_wc {d x : Nat} (h3 : d % 3 ≠ 0) (h : d ∣ 3 * x) : d ∣ x := by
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

private theorem dvd_of_dvd_pow3_mul_wc {d : Nat} (h3 : d % 3 ≠ 0) :
    ∀ (b x : Nat), d ∣ 3 ^ b * x → d ∣ x := by
  intro b
  induction b with
  | zero => intro x h; simpa using h
  | succ b ih =>
    intro x h
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ b) 3, Nat.mul_assoc] at h
    exact ih x (dvd_of_dvd_three_mul_wc h3 h)

private theorem dvd_pow2_eq_one_of_odd {d k : Nat} (hodd : d % 2 = 1) (hdvd : d ∣ 2 ^ k) : d = 1 := by
  have h1 : d ∣ 2 ^ k * 1 := by simpa using hdvd
  have h2 : d ∣ 1 := dvd_of_dvd_pow2_mul_wc hodd k 1 h1
  rcases h2 with ⟨q, hq⟩
  cases d with
  | zero => simp at hq
  | succ d' =>
    cases d' with
    | zero => rfl
    | succ d'' =>
      cases q with
      | zero => simp at hq
      | succ q' =>
        have : 2 ≤ (d'' + 2) * (q' + 1) := by
          have hle := Nat.le_mul_of_pos_right (d'' + 2) (by omega : 0 < q' + 1)
          omega
        change 1 = (d'' + 2) * (q' + 1) at hq
        omega

/-- **3a. 偶次分母精确分裂与互素性**：
    对任意 `k', S'`（`1 ≤ k'`, `3^S' < 2^k'`），有：
      1) `(2^k' - 3^S') * (2^k' + 3^S') = 2^(2*k') - 3^(2*S')`；
      2) `2^k' - 3^S'` 与 `2^k' + 3^S'` 互素（任意公因数必为 `1`）。 -/
theorem half_factors_split_and_coprime {k' S' : Nat}
    (hk' : 1 ≤ k') (hlt : 3 ^ S' < 2 ^ k') :
    (2 ^ k' - 3 ^ S') * (2 ^ k' + 3 ^ S') = 2 ^ (2 * k') - 3 ^ (2 * S') ∧
    ∀ d : Nat, d ∣ (2 ^ k' - 3 ^ S') → d ∣ (2 ^ k' + 3 ^ S') → d = 1 := by
  constructor
  · rw [Nat.mul_add, Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
    have h2 : 2 ^ k' * 2 ^ k' = 2 ^ (2 * k') := by
      rw [← Nat.pow_add, Nat.two_mul]
    have h3 : 3 ^ S' * 3 ^ S' = 3 ^ (2 * S') := by
      rw [← Nat.pow_add, Nat.two_mul]
    have hmid : 3 ^ S' * 2 ^ k' = 2 ^ k' * 3 ^ S' := by ac_rfl
    have hle1 : 3 ^ S' * 2 ^ k' ≤ 2 ^ k' * 2 ^ k' := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    have hle2 : 3 ^ S' * 3 ^ S' ≤ 2 ^ k' * 3 ^ S' := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    rw [h2] at hle1 ⊢
    rw [h3] at hle2 ⊢
    omega
  · intro d hd_sub hd_add
    have h2k_even : 2 ^ k' % 2 = 0 := by
      have : k' = (k' - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have h3S_odd := pow3_odd_wc S'
    have hsub_odd : (2 ^ k' - 3 ^ S') % 2 = 1 := by omega
    have hd_odd : d % 2 = 1 := by
      rcases hd_sub with ⟨q, hq⟩
      have hmod : (d * q) % 2 = ((d % 2) * (q % 2)) % 2 := Nat.mul_mod d q 2
      rw [← hq, hsub_odd] at hmod
      by_cases hd0 : d % 2 = 0
      · rw [hd0] at hmod; simp at hmod
      · omega
    have hsum : d ∣ (2 ^ k' - 3 ^ S') + (2 ^ k' + 3 ^ S') := Nat.dvd_add hd_sub hd_add
    have hsum_eq : (2 ^ k' - 3 ^ S') + (2 ^ k' + 3 ^ S') = 2 * 2 ^ k' := by omega
    rw [hsum_eq] at hsum
    have hd_pow2 : d ∣ 2 ^ k' := dvd_of_dvd_two_mul_wc hd_odd hsum
    exact dvd_pow2_eq_one_of_odd hd_odd hd_pow2

/-- **3b. 平衡两半分解的对半整除判定准则**：
    若 `bs₁, bs₂` 具有相同的总奇数步 `S' ≥ 1` 与总步长 `k'`（`3^S' < 2^k'`），
    记 `D_- = 2^k' - 3^S'`、`D_+ = 2^k' + 3^S'`，则：
      1) `D_- ∣ W(bs₁ ++ bs₂) ⇔ D_- ∣ (W(bs₁) + W(bs₂))`；
      2) 若 `W(bs₁) ≤ W(bs₂)`，则 `D_+ ∣ W(bs₁ ++ bs₂) ⇔ D_+ ∣ (W(bs₂) - W(bs₁))`；
      3) 若 `W(bs₂) ≤ W(bs₁)`，则 `D_+ ∣ W(bs₁ ++ bs₂) ⇔ D_+ ∣ (W(bs₁) - W(bs₂))`。 -/
theorem half_split_waveSum_div_iff (bs₁ bs₂ : List Block) (k' S' : Nat)
    (hS' : 1 ≤ S') (hlt : 3 ^ S' < 2 ^ k')
    (hR1 : sumR bs₁ = S') (hR2 : sumR bs₂ = S')
    (hRE1 : sumRE bs₁ = k') :
    let Dm := 2 ^ k' - 3 ^ S'
    let Dp := 2 ^ k' + 3 ^ S'
    (Dm ∣ waveSum (bs₁ ++ bs₂) ↔ Dm ∣ (waveSum bs₁ + waveSum bs₂)) ∧
    (waveSum bs₁ ≤ waveSum bs₂ →
      (Dp ∣ waveSum (bs₁ ++ bs₂) ↔ Dp ∣ (waveSum bs₂ - waveSum bs₁))) ∧
    (waveSum bs₂ ≤ waveSum bs₁ →
      (Dp ∣ waveSum (bs₁ ++ bs₂) ↔ Dp ∣ (waveSum bs₁ - waveSum bs₂))) := by
  intro Dm Dp
  have hcoc := waveSum_append bs₁ bs₂
  rw [hR2, hRE1] at hcoc
  have h3S_mod3 : 3 ^ S' % 3 = 0 := by
    have : S' = (S' - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have h2k_n3 : 2 ^ k' % 3 ≠ 0 := pow2_not_dvd3_wc k'
  have hDm_n3 : Dm % 3 ≠ 0 := by dsimp only [Dm]; omega
  have hDp_n3 : Dp % 3 ≠ 0 := by dsimp only [Dp]; omega
  have hdvd_mul_left : ∀ {d a b : Nat}, d ∣ b → d ∣ a * b := fun {d a b} ⟨t, ht⟩ =>
    ⟨a * t, by rw [ht]; ac_rfl⟩
  have hdvd_add_cancel_right : ∀ {d a b : Nat}, d ∣ a + b → d ∣ b → d ∣ a := by
    intro d a b ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x - y, ?_⟩
    rw [Nat.mul_sub_left_distrib]; omega
  refine ⟨?_, ?_, ?_⟩
  · -- D_- 部分：W = 3^S' * (W1 + W2) + Dm * W2
    have hsplit : waveSum (bs₁ ++ bs₂) = 3 ^ S' * (waveSum bs₁ + waveSum bs₂) + Dm * waveSum bs₂ := by
      rw [hcoc, Nat.mul_add]
      have h2k : 2 ^ k' * waveSum bs₂ = 3 ^ S' * waveSum bs₂ + Dm * waveSum bs₂ := by
        rw [← Nat.add_mul]; congr 1; dsimp only [Dm]; omega
      rw [h2k, Nat.add_assoc]
    rw [hsplit]
    constructor
    · intro h
      have h1 : Dm ∣ 3 ^ S' * (waveSum bs₁ + waveSum bs₂) :=
        hdvd_add_cancel_right h (Nat.dvd_mul_right Dm _)
      exact dvd_of_dvd_pow3_mul_wc hDm_n3 S' _ h1
    · intro h
      exact Nat.dvd_add (hdvd_mul_left h) (Nat.dvd_mul_right Dm _)
  · -- D_+ 部分 (W1 ≤ W2)：W + 3^S' * (W2 - W1) = Dp * W2
    intro hle
    have hrel : waveSum (bs₁ ++ bs₂) + 3 ^ S' * (waveSum bs₂ - waveSum bs₁) = Dp * waveSum bs₂ := by
      rw [hcoc, Nat.mul_sub_left_distrib]
      have hmul_le : 3 ^ S' * waveSum bs₁ ≤ 3 ^ S' * waveSum bs₂ := Nat.mul_le_mul_left _ hle
      have hDp_eq : Dp * waveSum bs₂ = 2 ^ k' * waveSum bs₂ + 3 ^ S' * waveSum bs₂ := by
        dsimp only [Dp]; rw [Nat.add_mul]
      omega
    constructor
    · intro hW
      have hsum : Dp ∣ waveSum (bs₁ ++ bs₂) + 3 ^ S' * (waveSum bs₂ - waveSum bs₁) := by
        rw [hrel]; exact Nat.dvd_mul_right Dp _
      have hsub : Dp ∣ 3 ^ S' * (waveSum bs₂ - waveSum bs₁) := by
        rw [Nat.add_comm] at hsum
        exact hdvd_add_cancel_right hsum hW
      exact dvd_of_dvd_pow3_mul_wc hDp_n3 S' _ hsub
    · intro hdiff
      have hsum : Dp ∣ waveSum (bs₁ ++ bs₂) + 3 ^ S' * (waveSum bs₂ - waveSum bs₁) := by
        rw [hrel]; exact Nat.dvd_mul_right Dp _
      exact hdvd_add_cancel_right hsum (hdvd_mul_left hdiff)
  · -- D_+ 部分 (W2 ≤ W1)：W = Dp * W2 + 3^S' * (W1 - W2)
    intro hle
    have hrel : waveSum (bs₁ ++ bs₂) = Dp * waveSum bs₂ + 3 ^ S' * (waveSum bs₁ - waveSum bs₂) := by
      rw [hcoc, Nat.mul_sub_left_distrib]
      have hmul_le : 3 ^ S' * waveSum bs₂ ≤ 3 ^ S' * waveSum bs₁ := Nat.mul_le_mul_left _ hle
      have hDp_eq : Dp * waveSum bs₂ = 2 ^ k' * waveSum bs₂ + 3 ^ S' * waveSum bs₂ := by
        dsimp only [Dp]; rw [Nat.add_mul]
      omega
    rw [hrel]
    constructor
    · intro hW
      rw [Nat.add_comm] at hW
      have hsub : Dp ∣ 3 ^ S' * (waveSum bs₁ - waveSum bs₂) :=
        hdvd_add_cancel_right hW (Nat.dvd_mul_right Dp _)
      exact dvd_of_dvd_pow3_mul_wc hDp_n3 S' _ hsub
    · intro hdiff
      exact Nat.dvd_add (Nat.dvd_mul_right Dp _) (hdvd_mul_left hdiff)

/-! ## 第三节：完整任意阶 3-adic 升幂引理（Full LTE for p = 3）与全局块电路估值锁死 -/

private theorem pow2_two_mul_wc (a : Nat) : 2 ^ (2 * a) = 4 ^ a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have : 2 * (a + 1) = 2 * a + 2 := by omega
    rw [this, Nat.pow_add, ih, Nat.pow_succ]; rfl

private theorem four_pow_mod3 (a : Nat) : 4 ^ a % 3 = 1 := by
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ]; omega

/-- 关键升幂核：对任意 `b : Nat`，`(4^(2b) + 4^b + 1) % 9 = 3`（精确 3-adic 赋值为 1！）。 -/
theorem four_pow_cyc3_mod9 (b : Nat) : (4 ^ (2 * b) + 4 ^ b + 1) % 9 = 3 := by
  have h1 : 4 ^ b % 3 = 1 := four_pow_mod3 b
  let t := (4 ^ b - 1) / 3
  have h4pos : 1 ≤ 4 ^ b := Nat.pow_pos (by decide)
  have h4b : 4 ^ b = 3 * t + 1 := by dsimp only [t]; omega
  have h42b : 4 ^ (2 * b) = (3 * t + 1) * (3 * t + 1) := by
    rw [Nat.two_mul, Nat.pow_add, h4b]
  have hexp : 4 ^ (2 * b) + 4 ^ b + 1 = 9 * (t * t + t) + 3 := by
    rw [h42b, h4b]
    have hmul : (3 * t + 1) * (3 * t + 1) = 9 * (t * t) + 6 * t + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have h9 : 3 * t * (3 * t) = 9 * (t * t) := by ac_rfl
      omega
    rw [hmul, Nat.mul_add]
    omega
  rw [hexp]
  omega

/-- 精确立方差分解：`4^(3*b) - 1 = (4^b - 1) * (4^(2*b) + 4^b + 1)`。 -/
theorem four_pow_three_mul_sub_one (b : Nat) :
    4 ^ (3 * b) - 1 = (4 ^ b - 1) * (4 ^ (2 * b) + 4 ^ b + 1) := by
  have hpos : 1 ≤ 4 ^ b := Nat.pow_pos (by decide)
  have h3b : 4 ^ (3 * b) = 4 ^ b * 4 ^ (2 * b) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h2b : 4 ^ (2 * b) = 4 ^ b * 4 ^ b := by
    rw [Nat.two_mul, Nat.pow_add]
  rw [Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  rw [← h3b, ← h2b]
  omega

private theorem pow3_dvd_of_dvd_mul_coprime3 {q : Nat} (hq : q % 3 ≠ 0) :
    ∀ (v y : Nat), 3 ^ v ∣ y * q → 3 ^ v ∣ y := by
  intro v
  induction v with
  | zero => intro y _; exact Nat.one_dvd y
  | succ v ih =>
    intro y h
    -- 先证 3 ∣ y
    have hy3 : y % 3 = 0 := by
      rcases h with ⟨k, hk⟩
      have h0 : (y * q) % 3 = 0 := by
        rw [hk, Nat.pow_succ]
        have : 3 ^ v * 3 * k = 3 * (3 ^ v * k) := by ac_rfl
        rw [this]; omega
      have hmod : (y * q) % 3 = ((y % 3) * (q % 3)) % 3 := Nat.mul_mod y q 3
      have hqc : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hqc with h1 | h2
      · rw [h1] at hmod; omega
      · rw [h2] at hmod; omega
    have hy_eq : y = 3 * (y / 3) := by omega
    have hnext : 3 ^ v ∣ (y / 3) * q := by
      rcases h with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hy_eq, Nat.pow_succ] at hk
      have hL : 3 * (y / 3) * q = 3 * ((y / 3) * q) := by ac_rfl
      have hR : 3 ^ v * 3 * k = 3 * (3 ^ v * k) := by ac_rfl
      rw [hL, hR] at hk
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hk
    rcases ih (y / 3) hnext with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hy_eq, ht, Nat.pow_succ]; ac_rfl

/-- **4. 完整任意阶 3-adic 升幂定理（Full LTE for p = 3）**：
    对任意阶数 `v : Nat` 与任意 `a ≥ 1`，精确成立：
      3^(v + 1) ∣ (2^(2 * a) - 1)  ⇔  3^v ∣ a。 -/
theorem lte_3_pow2_even_iff :
    ∀ (v a : Nat), 1 ≤ a → (3 ^ (v + 1) ∣ (2 ^ (2 * a) - 1) ↔ 3 ^ v ∣ a) := by
  intro v
  induction v with
  | zero =>
    intro a _
    rw [pow2_two_mul_wc, Nat.pow_one, Nat.pow_zero]
    have h4mod := four_pow_mod3 a
    have h4pos : 1 ≤ 4 ^ a := Nat.pow_pos (by decide)
    constructor
    · intro _; exact Nat.one_dvd a
    · intro _
      refine ⟨(4 ^ a - 1) / 3, ?_⟩
      omega
  | succ v ih =>
    intro a ha
    constructor
    · intro hdvd
      -- 首先由 9 ∣ 3^(v+2) ∣ (2^(2a)-1) 及 pow2_even_sub_one_mod9_iff 得 3 ∣ a
      have h9dvd : (2 ^ (2 * a) - 1) % 9 = 0 := by
        rcases hdvd with ⟨k, hk⟩
        have hexp : 3 ^ (v + 2) = 9 * 3 ^ v := by
          rw [Nat.pow_succ, Nat.pow_succ]; omega
        rw [hk, hexp, Nat.mul_assoc]
        omega
      have ha3 : a % 3 = 0 := (pow2_even_sub_one_mod9_iff a).mp h9dvd
      let b := a / 3
      have hab : a = 3 * b := by dsimp only [b]; omega
      have hb_pos : 1 ≤ b := by dsimp only [b]; omega
      rw [hab, pow2_two_mul_wc, four_pow_three_mul_sub_one] at hdvd
      -- 写 4^(2b) + 4^b + 1 = 3 * q，其中 q % 3 = 1
      have hcyc := four_pow_cyc3_mod9 b
      let q := (4 ^ (2 * b) + 4 ^ b + 1) / 3
      have hcyc_eq : 4 ^ (2 * b) + 4 ^ b + 1 = 3 * q := by dsimp only [q]; omega
      have hq_n3 : q % 3 ≠ 0 := by dsimp only [q]; omega
      rw [hcyc_eq] at hdvd
      -- 约去一个因子 3
      have hdvd_next : 3 ^ (v + 1) ∣ (4 ^ b - 1) * q := by
        rcases hdvd with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [Nat.pow_succ] at hk
        have hL : (4 ^ b - 1) * (3 * q) = 3 * ((4 ^ b - 1) * q) := by ac_rfl
        have hR : 3 ^ (v + 1) * 3 * k = 3 * (3 ^ (v + 1) * k) := by ac_rfl
        rw [hL, hR] at hk
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hk
      have hdvd_b : 3 ^ (v + 1) ∣ (4 ^ b - 1) :=
        pow3_dvd_of_dvd_mul_coprime3 hq_n3 (v + 1) (4 ^ b - 1) hdvd_next
      rw [← pow2_two_mul_wc] at hdvd_b
      have hbv : 3 ^ v ∣ b := (ih b hb_pos).mp hdvd_b
      rcases hbv with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [hab, ht, Nat.pow_succ]; ac_rfl
    · intro ha_dvd
      have ha3 : a % 3 = 0 := by
        rcases ha_dvd with ⟨t, ht⟩
        rw [ht, Nat.pow_succ]
        have : 3 ^ v * 3 * t = 3 * (3 ^ v * t) := by ac_rfl
        rw [this]; omega
      let b := a / 3
      have hab : a = 3 * b := by dsimp only [b]; omega
      have hb_pos : 1 ≤ b := by dsimp only [b]; omega
      have hbv : 3 ^ v ∣ b := by
        rcases ha_dvd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        rw [hab, Nat.pow_succ] at ht
        have hR : 3 ^ v * 3 * t = 3 * (3 ^ v * t) := by ac_rfl
        rw [hR] at ht
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) ht
      have hdb := (ih b hb_pos).mpr hbv
      rw [pow2_two_mul_wc] at hdb
      have hcyc := four_pow_cyc3_mod9 b
      have h3cyc : 3 ∣ (4 ^ (2 * b) + 4 ^ b + 1) := ⟨(4 ^ (2 * b) + 4 ^ b + 1) / 3, by omega⟩
      rw [hab, pow2_two_mul_wc, four_pow_three_mul_sub_one]
      rcases hdb with ⟨x, hx⟩
      rcases h3cyc with ⟨y, hy⟩
      refine ⟨x * y, ?_⟩
      rw [hx, hy, Nat.pow_succ 3 (v + 1)]; ac_rfl

/-- **5a. 单块跃迁 3-adic 任意深度锁死定理**：
    在块跃迁 `2^(e + r') * u' + 1 = 3^r * u + 2^e`（`r ≥ 1, e ≥ 1`）中，
    若 `v ≥ 1` 且 `3^v ∣ u`、`3^v ∣ u'`，则必有 `2 * 3^(v - 1) ∣ e`（从而 `2 * 3^(v - 1) ≤ e`）！ -/
theorem block_transition_pow3_lock {r e r' u u' v : Nat}
    (hr : 1 ≤ r) (he : 1 ≤ e) (hv : 1 ≤ v)
    (hu : 3 ^ v ∣ u) (hu' : 3 ^ v ∣ u')
    (htr : 2 ^ (e + r') * u' + 1 = 3 ^ r * u + 2 ^ e) :
    2 * 3 ^ (v - 1) ∣ e := by
  have hdvd_sub : 3 ^ v ∣ (2 ^ e - 1) := block_transition_gcd_dvd hu hu' htr
  have he_even : e % 2 = 0 := by
    have hu'_div3 : u' % 3 = 0 := by
      rcases hu' with ⟨t, ht⟩
      have hv_split : v = (v - 1) + 1 := by omega
      rw [ht, hv_split, Nat.pow_succ]
      have : 3 ^ (v - 1) * 3 * t = 3 * (3 ^ (v - 1) * t) := by ac_rfl
      rw [this]; omega
    exact (block_transition_mod3_iff hr htr).mp hu'_div3
  let a := e / 2
  have hea : e = 2 * a := by dsimp only [a]; omega
  have ha_pos : 1 ≤ a := by dsimp only [a]; omega
  have hv_eq : v = (v - 1) + 1 := by omega
  rw [hea, hv_eq] at hdvd_sub
  have ha_dvd : 3 ^ (v - 1) ∣ a := (lte_3_pow2_even_iff (v - 1) a ha_pos).mp hdvd_sub
  rcases ha_dvd with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  rw [hea, ht]; ac_rfl

private theorem chain_min_v3_lock_aux :
    ∀ (bs : List Block) (r_end u_end v : Nat),
      1 ≤ v →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 3 ^ v ∣ b.u) →
      3 ^ v ∣ u_end →
      ValidChain bs r_end u_end →
      ∀ b ∈ bs, 2 * 3 ^ (v - 1) ∣ b.e := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ b hb; simp at hb
  | cons b₁ rest ih =>
    intro r_end u_end v hv hall hu_end hval b hb
    rcases List.mem_cons.mp hb with h_eq | hmem
    · rw [h_eq]
      have hb1 := hall b₁ (List.mem_cons_self _ _)
      cases rest with
      | nil =>
        exact block_transition_pow3_lock hb1.1 hb1.2.1 hv hb1.2.2 hu_end hval.2
      | cons b₂ rs =>
        have hb2 := hall b₂ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
        exact block_transition_pow3_lock hb1.1 hb1.2.1 hv hb1.2.2 hb2.2.2 hval.2.1
    · cases rest with
      | nil => simp at hmem
      | cons b₂ rs =>
        have hall_tail : ∀ x ∈ b₂ :: rs, 1 ≤ x.r ∧ 1 ≤ x.e ∧ 3 ^ v ∣ x.u :=
          fun x hx => hall x (List.mem_cons_of_mem _ hx)
        exact ih r_end u_end v hv hall_tail hu_end hval.2.2 b hmem

/-- **5b. 全局 m-块循环 3-adic 最小估值锁死定理**：
    在任意闭合 `m`-块循环 `ValidChain (b0 :: bs) b0.r b0.u` 中，
    若所有块满足 `3^v ∣ b.u`（`v ≥ 1`），则循环中的**每一个偶数游程长**均满足 `2 * 3^(v - 1) ∣ b.e`！ -/
theorem m_block_cycle_min_v3_lock (b0 : Block) (bs : List Block) (v : Nat)
    (hv : 1 ≤ v)
    (hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 3 ^ v ∣ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    ∀ b ∈ b0 :: bs, 2 * 3 ^ (v - 1) ∣ b.e :=
  chain_min_v3_lock_aux (b0 :: bs) b0.r b0.u v hv hall (hall b0 (List.mem_cons_self _ _)).2.2 hcyc

end CollatzResearch
