import CollatzResearch.MultiEpochInEKAndDualBaseGapUncertainty
import CollatzResearch.HercherConeCyclotomicLatticeAndPrefixRigidity
import CollatzResearch.Half1CarryBudgetAndConstantRPullback
import CollatzResearch.WaveCocycleLTE
import CollatzResearch.FiniteFieldLoopAndCarry
import CollatzResearch.TrueUnimodalAndMultiModalFiniteness

/-!
# Round 31 (Part II)：循环前缀 1-上循环刚性、分母陪集素因子障碍与 `TPlusD` 因子格对偶投影

本模块在 Round 30–31 的 Hercher 正整锥与多纪元 `InEK` 架构之上，沿**非枚举、零乞题**路线建立三组结构性主定理：

1. **分母乘法子群-陪集素因子障碍主定理与三大 Hercher 里程碑模 24 锁死（100% 无条件、双杀 `3n - 1`！）**：
   - `exists_prime_outside_mult_subgroup`：对任意乘法封闭子群谓词 `P` 与合数/素数 `2 ≤ D`，只要 `¬ P D`，
     必存在素因子 `p ∣ D` 满足 `¬ P p`；
   - `denom_coset_prime_obstructions`：对一切非平凡 `3n + 1` 循环分母 `D = 2^k - 3^S`（`3^S < 2^k`, `1 ≤ S`, `¬(k = 2 ∧ S = 1)`）：
     - **普遍障碍（无条件！）**：必存在素因子 **`p ∣ D` 使 `p % 8 = 5 ∨ p % 8 = 7`**（即 Legendre 符号 `(-2/p) = -1`）；
     - **奇 `S` 障碍**：`S % 2 = 1 → ∃ p ∣ D, p % 8 = 3 ∨ p % 8 = 5`（`(2/p) = -1`）；
     - **偶 `S` 障碍**：`S % 2 = 0 → ∃ p ∣ D, p % 4 = 3`（`(-1/p) = -1`）；
     - **奇 `k` 障碍**：`k % 2 = 1 → ∃ p ∣ D, p % 3 = 2`（`(-3/p) = -1`）；
   - `tminus_denom_in_subgroup_1_3_mod8`：**5 关试金石结构反证**——在 `3n - 1` 上，一切 `k ≥ 3` 的分母
     `3^S - 2^k` 恒落入乘法子群 `{1, 3} mod 8` 内部，其反例循环 `n = 5`（`D₋ = 1`）与 `n = 17`
     （`D₋ = 3^7 - 2^11 = 139 ≡ 3 mod 8, ≡ 1 mod 3`）同步逃脱 `{5, 7} mod 8` 与 `{2} mod 3` 障碍！
   - `hercher_cone_mod24_and_coset_primes_94_17M_987M`：在三大 Hercher 里程碑（`94`, `17M` `< 2^40`, `987M` `< 2^61`）上，
     直接用锥坐标 `(a, b)` 的奇偶性完全锁死 `D % 24 ∈ {5, 7, 13, 23}` 及全部陪集素因子障碍！

2. **多块循环前后缀精确 1-上循环方程、极小值严格唯一性、扩张块强制与 16 位密度锁死**：
   - `block_cycle_prefix_suffix_exact_equations`：任意块循环 `pref ++ suff` 的精确前/后缀动力学方程与 `waveSum_append` 1-上循环恒等式；
   - `block_cycle_prefix_strict_rise_and_suffix_deficit`：凡前缀净扩张 `2^k₁ < 3^S₁` 且后缀净收缩 `3^S₂ < 2^k₂`，强制：
     - **严格极小值唯一**：`blockX b0 < blockX b1`（杜绝平局！）；
     - **精确上升量与收缩赤字**：`2^k₁*(x₁ - x₀) = (3^S₁ - 2^k₁)*x₀ + W₁`、
       `(2^k₂ - 3^S₂)*x₀ = 3^S₂*(x₁ - x₀) + W₂`；
     - **严格后缀波浪和天花板**：`W₂ < (2^k₂ - 3^S₂)*x₀` 与 `3^S₂ * x₁ < 2^k₂ * x₀`；
     - **扩张块非空强制**：`1 ≤ expansiveBlockCount pref ∧ 1 ≤ expSumR pref`；
     - **16 位奇数步密度**：`397573379 * sumRE pref < 630138897 * sumR pref`；
   - `block_cycle_prefix_987M_strict_rise_and_cocycle`（100% 无条件，`< 987,777,136` 步）与
     `block_cycle_prefix_poly_strict_rise_and_cocycle_of_log23`（显式 Rhin 1987，零 `hsim`，直至 `x_min^(1/15)` 步）！

3. **Hercher 正整锥 × `TPlusD` 因子格对偶投影主定理（100% 无条件、零 Rhin！）**：
   - `collatz_cycle_factor_TPlusD_dual_projection`：对任意 `3n + 1` 循环与奇分解 `2^k - 3^S = A * B`，
     同时诱导出相容非本原循环 `iterTPlusD A k (A * x₀) = A * x₀`、`iterTPlusD B k (B * x₀) = B * x₀`，
     且在循环的**每一步旋转** `j` 上同步成立 `A ∣ correctionTerm k (iterT j x₀)` 与 `B ∣ correctionTerm k (iterT j x₀)`；
   - 实例化到 `{2, 3}`-光滑公因子分裂（`hercher_cone_smooth23_TPlusD_dual_projection`）、
     素数分圆分裂（`hercher_cone_prime_cyclotomic_TPlusD_dual_projection`）以及
     即使 `gcd(k, S) = 1` 时也必然存在的陪集素因子分裂（`hercher_cone_coset_prime_TPlusD_projection`）！
-/

namespace CollatzResearch

/-! ## 第一节：乘法子群-陪集素因子障碍与 Hercher 里程碑模 24 锁死（100% 无条件） -/

/-- **1a. 通用乘法子群-陪集素因子逃逸定理（100% 无条件！）**：
    对任意乘法封闭谓词 `P : Nat → Prop`（`∀ a b, P a → P b → P (a * b)`）与 `2 ≤ D`，
    只要 `¬ P D`，则必存在素因子 `p ∣ D` 满足 `¬ P p`！ -/
theorem exists_prime_outside_mult_subgroup {P : Nat → Prop}
    (hmul : ∀ a b : Nat, P a → P b → P (a * b)) :
    ∀ D : Nat, 2 ≤ D → ¬ P D → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ ¬ P p := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hD2 hnotP
    by_cases hpr : ∀ d : Nat, d ∣ D → d = 1 ∨ d = D
    · exact ⟨D, ⟨hD2, hpr⟩, Nat.dvd_refl D, hnotP⟩
    · have hex : ∃ a : Nat, a ∣ D ∧ a ≠ 1 ∧ a ≠ D := by
        apply Classical.byContradiction
        intro hno
        apply hpr
        intro d hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases hD : d = D
          · exact Or.inr hD
          · exact False.elim (hno ⟨d, hd, h1, hD⟩)
      rcases hex with ⟨a, ⟨b, hb⟩, ha1, haD⟩
      have ha2 : 2 ≤ a := by
        cases a with
        | zero => simp at hb; omega
        | succ a' =>
          cases a' with
          | zero => exact absurd rfl ha1
          | succ _ => omega
      have hb2 : 2 ≤ b := by
        cases b with
        | zero => simp at hb; omega
        | succ b' =>
          cases b' with
          | zero => rw [Nat.mul_one] at hb; exact absurd hb.symm haD
          | succ _ => omega
      have ha_lt : a < D := by
        have hle : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb2
        omega
      have hb_lt : b < D := by
        have hle : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha2
        omega
      rcases Classical.em (P a) with hPa | hnPa
      · have hnPb : ¬ P b := fun hPb => hnotP (hb ▸ hmul a b hPa hPb)
        rcases ih b hb_lt hb2 hnPb with ⟨p, hp, hpb, hnp⟩
        exact ⟨p, hp, Nat.dvd_trans hpb ⟨a, by rw [hb, Nat.mul_comm]⟩, hnp⟩
      · rcases ih a ha_lt ha2 hnPa with ⟨p, hp, hpa, hnp⟩
        exact ⟨p, hp, Nat.dvd_trans hpa ⟨b, hb⟩, hnp⟩

private theorem pow2_mod3_parity :
    ∀ k : Nat, 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    by_cases hk : k % 2 = 0
    · rw [if_pos hk] at ih
      have h1 : ¬ ((k + 1) % 2 = 0) := by omega
      rw [if_neg h1, ih]
    · rw [if_neg hk] at ih
      have h0 : (k + 1) % 2 = 0 := by omega
      rw [if_pos h0, ih]

private theorem pow3_mod3_zero_of_pos {S : Nat} (hS : 1 ≤ S) : 3 ^ S % 3 = 0 := by
  have hs : S = (S - 1) + 1 := by omega
  rw [hs, Nat.pow_succ, Nat.mul_mod_left]

private theorem odd_dvd_odd {p D : Nat} (hD : D % 2 = 1) (hdvd : p ∣ D) : p % 2 = 1 := by
  rcases hdvd with ⟨q, hq⟩
  have hm := Nat.mul_mod p q 2
  rw [← hq, hD] at hm
  by_cases hp0 : p % 2 = 0
  · rw [hp0] at hm; simp at hm
  · omega

private theorem not_dvd3_of_dvd_not_dvd3 {p D : Nat} (hD : D % 3 ≠ 0) (hdvd : p ∣ D) : p % 3 ≠ 0 := by
  rcases hdvd with ⟨q, hq⟩
  intro hp0
  have hm := Nat.mul_mod p q 3
  rw [← hq, hp0] at hm
  simp at hm
  exact hD hm

/-- **1b. 旗舰定理：非平凡 `3n + 1` 分母全套陪集素因子障碍主定理（100% 无条件！）**：
    对一切满足 `1 ≤ S`、`3 ^ S < 2 ^ k`、`¬ (k = 2 ∧ S = 1)` 的分母 `D := 2 ^ k - 3 ^ S`：
    1. `5 ≤ D`、`D % 2 = 1`、`D % 3 = if k % 2 = 0 then 1 else 2`、`D % 8 = if S % 2 = 0 then 7 else 5`；
    2. **普遍障碍**：必有素因子 **`p ∣ D` 使 `p % 8 = 5 ∨ p % 8 = 7`**（`(-2/p) = -1`）；
    3. **奇 `S` 障碍**：`S % 2 = 1 → ∃ p ∣ D, p % 8 = 3 ∨ p % 8 = 5`（`(2/p) = -1`）；
    4. **偶 `S` 障碍**：`S % 2 = 0 → ∃ p ∣ D, p % 4 = 3`（`(-1/p) = -1`）；
    5. **奇 `k` 障碍**：`k % 2 = 1 → ∃ p ∣ D, p % 3 = 2`（`(-3/p) = -1`）！ -/
theorem denom_coset_prime_obstructions {k S : Nat}
    (hS : 1 ≤ S) (hslope : 3 ^ S < 2 ^ k) (hne21 : ¬ (k = 2 ∧ S = 1)) :
    let D := 2 ^ k - 3 ^ S
    5 ≤ D ∧ D % 2 = 1 ∧
    D % 3 = (if k % 2 = 0 then 1 else 2) ∧
    D % 8 = (if S % 2 = 0 then 7 else 5) ∧
    (∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ (p % 8 = 5 ∨ p % 8 = 7)) ∧
    (S % 2 = 1 → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ (p % 8 = 3 ∨ p % 8 = 5)) ∧
    (S % 2 = 0 → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ p % 4 = 3) ∧
    (k % 2 = 1 → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ p % 3 = 2) := by
  intro D
  have hDm := denom_mod8_and_ge_five hS hslope hne21
  have hD5 : 5 ≤ D := hDm.2.1
  have hD8 : D % 8 = (if S % 2 = 0 then 7 else 5) := hDm.2.2
  have hD_odd : D % 2 = 1 := by
    by_cases hSe : S % 2 = 0
    · rw [if_pos hSe] at hD8; omega
    · rw [if_neg hSe] at hD8; omega
  have hD3 : D % 3 = (if k % 2 = 0 then 1 else 2) := by
    have h2m3 := pow2_mod3_parity k
    have h3m3 := pow3_mod3_zero_of_pos hS
    have hsub : D + 3 ^ S = 2 ^ k := Nat.sub_add_cancel (Nat.le_of_lt hslope)
    by_cases hke : k % 2 = 0
    · rw [if_pos hke] at h2m3 ⊢; omega
    · rw [if_neg hke] at h2m3 ⊢; omega
  have hsub13 : ∀ a b : Nat, (a % 8 = 1 ∨ a % 8 = 3) → (b % 8 = 1 ∨ b % 8 = 3) →
      ((a * b) % 8 = 1 ∨ (a * b) % 8 = 3) := by
    intro a b ha hb
    rw [Nat.mul_mod]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  have hsub17 : ∀ a b : Nat, (a % 8 = 1 ∨ a % 8 = 7) → (b % 8 = 1 ∨ b % 8 = 7) →
      ((a * b) % 8 = 1 ∨ (a * b) % 8 = 7) := by
    intro a b ha hb
    rw [Nat.mul_mod]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  have hsub4 : ∀ a b : Nat, a % 4 = 1 → b % 4 = 1 → (a * b) % 4 = 1 := by
    intro a b ha hb; rw [Nat.mul_mod, ha, hb]
  have hsub3 : ∀ a b : Nat, a % 3 = 1 → b % 3 = 1 → (a * b) % 3 = 1 := by
    intro a b ha hb; rw [Nat.mul_mod, ha, hb]
  have hp57 : ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ (p % 8 = 5 ∨ p % 8 = 7) := by
    have hnot : ¬ (D % 8 = 1 ∨ D % 8 = 3) := by
      by_cases hSe : S % 2 = 0
      · rw [if_pos hSe] at hD8; omega
      · rw [if_neg hSe] at hD8; omega
    rcases exists_prime_outside_mult_subgroup hsub13 D (by omega) hnot with ⟨p, hp, hpd, hnp⟩
    have hp_odd := odd_dvd_odd hD_odd hpd
    refine ⟨p, hp, hpd, ?_⟩
    omega
  refine ⟨hD5, hD_odd, hD3, hD8, hp57, ?_, ?_, ?_⟩
  · intro hS_odd
    have hne0 : ¬ (S % 2 = 0) := by omega
    rw [if_neg hne0] at hD8
    have hnot : ¬ (D % 8 = 1 ∨ D % 8 = 7) := by omega
    rcases exists_prime_outside_mult_subgroup hsub17 D (by omega) hnot with ⟨p, hp, hpd, hnp⟩
    have hp_odd := odd_dvd_odd hD_odd hpd
    exact ⟨p, hp, hpd, by omega⟩
  · intro hS_even
    rw [if_pos hS_even] at hD8
    have hnot : ¬ (D % 4 = 1) := by omega
    rcases exists_prime_outside_mult_subgroup hsub4 D (by omega) hnot with ⟨p, hp, hpd, hnp⟩
    have hp_odd := odd_dvd_odd hD_odd hpd
    exact ⟨p, hp, hpd, by omega⟩
  · intro hk_odd
    have hne0 : ¬ (k % 2 = 0) := by omega
    rw [if_neg hne0] at hD3
    have hnot : ¬ (D % 3 = 1) := by omega
    rcases exists_prime_outside_mult_subgroup hsub3 D (by omega) hnot with ⟨p, hp, hpd, hnp⟩
    have hp_nd3 := not_dvd3_of_dvd_not_dvd3 (by omega) hpd
    exact ⟨p, hp, hpd, by omega⟩

/-- **1c. 5 关试金石：`3n - 1` 结构性逃逸定理（精确区分 `3n + 1` 与 `3n - 1`！）**：
    1. 对一切 `3 ≤ k` 与 `2 ^ k < 3 ^ S`，`3n - 1` 分母 `3 ^ S - 2 ^ k` 恒落入乘法子群 `{1, 3} mod 8` 内部，
       因而永远不触发 `{5, 7} mod 8` 陪集素因子障碍；
    2. `3n - 1` 的反例循环 `n = 17`（`k = 11, S = 7`）的分母 `3^7 - 2^11 = 139` 恰好同时满足
       `139 % 8 = 3`（落入 `{1, 3} mod 8`）与 `139 % 3 = 1`（即使 `k = 11` 为奇数亦逃逸 `p % 3 = 2`）！ -/
theorem tminus_denom_in_subgroup_1_3_mod8 {k S : Nat}
    (hk3 : 3 ≤ k) (hlt : 2 ^ k < 3 ^ S) :
    ((3 ^ S - 2 ^ k) % 8 = 1 ∨ (3 ^ S - 2 ^ k) % 8 = 3) ∧
    (3 ^ 7 - 2 ^ 11 = 139 ∧ (3 ^ 7 - 2 ^ 11) % 8 = 3 ∧ (3 ^ 7 - 2 ^ 11) % 3 = 1) := by
  have h2m8 : 2 ^ k % 8 = 0 := by
    have hs : k = (k - 3) + 3 := by omega
    rw [hs, Nat.pow_add 2 (k - 3) 3]
    have h8 : 2 ^ 3 = 8 := rfl
    rw [h8, Nat.mul_mod_left]
  have h3m8 := (pow3_mod8_and_add_one_not_dvd_8 S).1
  have hsub : (3 ^ S - 2 ^ k) + 2 ^ k = 3 ^ S := Nat.sub_add_cancel (Nat.le_of_lt hlt)
  constructor
  · by_cases hSe : S % 2 = 0
    · rw [if_pos hSe] at h3m8; left; omega
    · rw [if_neg hSe] at h3m8; right; omega
  · decide

private theorem denom_mod24_of_parities {k S : Nat}
    (hS : 1 ≤ S) (hslope : 3 ^ S < 2 ^ k) (hk3 : 3 ≤ k) :
    let D := 2 ^ k - 3 ^ S
    D % 24 =
      (if S % 2 = 0 then (if k % 2 = 0 then 7 else 23)
       else (if k % 2 = 0 then 13 else 5)) ∧
    (∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ (p % 8 = 5 ∨ p % 8 = 7)) ∧
    (S % 2 = 1 → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ (p % 8 = 3 ∨ p % 8 = 5)) ∧
    (S % 2 = 0 → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ p % 4 = 3) ∧
    (k % 2 = 1 → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ p % 3 = 2) := by
  intro D
  have hne21 : ¬ (k = 2 ∧ S = 1) := fun h => by have := h.1; omega
  rcases denom_coset_prime_obstructions hS hslope hne21 with
    ⟨_, _, hD3, hD8, hp57, hp35, hp43, hp32⟩
  have hD24 :
      D % 24 =
        (if S % 2 = 0 then (if k % 2 = 0 then 7 else 23)
         else (if k % 2 = 0 then 13 else 5)) := by
    by_cases hSe : S % 2 = 0 <;> by_cases hke : k % 2 = 0
    · rw [if_pos hSe] at hD8; rw [if_pos hke] at hD3; rw [if_pos hSe, if_pos hke]; omega
    · rw [if_pos hSe] at hD8; rw [if_neg hke] at hD3; rw [if_pos hSe, if_neg hke]; omega
    · rw [if_neg hSe] at hD8; rw [if_pos hke] at hD3; rw [if_neg hSe, if_pos hke]; omega
    · rw [if_neg hSe] at hD8; rw [if_neg hke] at hD3; rw [if_neg hSe, if_neg hke]; omega
  exact ⟨hD24, hp57, hp35, hp43, hp32⟩

private theorem ge_three_of_lin_comb {a b p q : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hpq : 3 ≤ p + q) :
    3 ≤ a * p + b * q := by
  have h1 : p ≤ a * p := by simpa using Nat.mul_le_mul_right p ha
  have h2 : q ≤ b * q := by simpa using Nat.mul_le_mul_right q hb
  omega

/-- **1d. 旗舰定理：三大 Hercher 里程碑（`94`, `17M` `< 2^40`, `987M` `< 2^61`）
    正整锥坐标奇偶性 → 分母模 24 完全锁死与全套陪集素因子障碍（100% 无条件、零 Rhin！）**：
    在 `987M` 里程碑（`1,252,079,937,961,456,250 ≤ xmin`）上，`S % 2 = a % 2`、`k % 2 = (a + b) % 2`，
    因而 `D % 24 ∈ {5, 7, 13, 23}` 完全由锥坐标 `(a % 2, b % 2)` 唯一确定，且同步触发全套陪集素因子障碍！ -/
theorem hercher_cone_mod24_and_coset_primes_94_17M_987M {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hmin : ∀ j < k, xmin ≤ iterT j n) :
    let D := 2 ^ k - 3 ^ oddCount k n
    (1203 ≤ xmin →
      ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 65 + b * 84 ∧ oddCount k n = a * 41 + b * 53 ∧
        D % 24 = (if (a + b) % 2 = 0 then (if a % 2 = 0 then 7 else 23)
                  else (if a % 2 = 0 then 13 else 5)) ∧
        (∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ (p % 8 = 5 ∨ p % 8 = 7)) ∧
        ((a + b) % 2 = 1 → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ (p % 8 = 3 ∨ p % 8 = 5)) ∧
        ((a + b) % 2 = 0 → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ p % 4 = 3) ∧
        (a % 2 = 1 → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ p % 3 = 2)) ∧
    (984572891246 ≤ xmin →
      ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 301994 + b * 16785921 ∧ oddCount k n = a * 190537 + b * 10590737 ∧
        D % 24 = (if (a + b) % 2 = 0 then (if b % 2 = 0 then 7 else 23)
                  else (if b % 2 = 0 then 13 else 5)) ∧
        (∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ (p % 8 = 5 ∨ p % 8 = 7)) ∧
        ((a + b) % 2 = 1 → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ (p % 8 = 3 ∨ p % 8 = 5)) ∧
        ((a + b) % 2 = 0 → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ p % 4 = 3) ∧
        (b % 2 = 1 → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ p % 3 = 2)) ∧
    (1252079937961456250 ≤ xmin →
      ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 630138897 + b * 357638239 ∧ oddCount k n = a * 397573379 + b * 225644606 ∧
        D % 24 = (if a % 2 = 0 then (if (a + b) % 2 = 0 then 7 else 23)
                  else (if (a + b) % 2 = 0 then 13 else 5)) ∧
        (∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ (p % 8 = 5 ∨ p % 8 = 7)) ∧
        (a % 2 = 1 → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ (p % 8 = 3 ∨ p % 8 = 5)) ∧
        (a % 2 = 0 → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ p % 4 = 3) ∧
        ((a + b) % 2 = 1 → ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ p % 3 = 2)) := by
  intro D
  have hslope := cycle_growth_bound hcyc hS
  have hpar := hercher_cone_parity_mod8_obstruction_94_17M_987M hcyc hS hmin
  refine ⟨?_, ?_, ?_⟩
  · intro h1203
    rcases hpar.1 h1203 with ⟨a, b, ha, hb, hk_eq, hS_eq, hkp, hSp, _, _⟩
    have hk3 : 3 ≤ k := by rw [hk_eq]; exact ge_three_of_lin_comb ha hb (by decide)
    rcases denom_mod24_of_parities hS hslope hk3 with ⟨h24, hp57, hp35, hp43, hp32⟩
    rw [hkp, hSp] at h24; rw [hSp] at hp35 hp43; rw [hkp] at hp32
    exact ⟨a, b, ha, hb, hk_eq, hS_eq, h24, hp57, hp35, hp43, hp32⟩
  · intro h17M
    rcases hpar.2.1 h17M with ⟨a, b, ha, hb, hk_eq, hS_eq, hkp, hSp, _, _⟩
    have hk3 : 3 ≤ k := by rw [hk_eq]; exact ge_three_of_lin_comb ha hb (by decide)
    rcases denom_mod24_of_parities hS hslope hk3 with ⟨h24, hp57, hp35, hp43, hp32⟩
    rw [hkp, hSp] at h24; rw [hSp] at hp35 hp43; rw [hkp] at hp32
    exact ⟨a, b, ha, hb, hk_eq, hS_eq, h24, hp57, hp35, hp43, hp32⟩
  · intro h987M
    rcases hpar.2.2 h987M with ⟨a, b, ha, hb, hk_eq, hS_eq, hkp, hSp, _, _⟩
    have hk3 : 3 ≤ k := by rw [hk_eq]; exact ge_three_of_lin_comb ha hb (by decide)
    rcases denom_mod24_of_parities hS hslope hk3 with ⟨h24, hp57, hp35, hp43, hp32⟩
    rw [hkp, hSp] at h24; rw [hSp] at hp35 hp43; rw [hkp] at hp32
    exact ⟨a, b, ha, hb, hk_eq, hS_eq, h24, hp57, hp35, hp43, hp32⟩

/-! ## 第二节：多块循环前后缀精确 1-上循环方程、严格上升与 16 位密度锁死 -/

private theorem pow2_lt_pow3_of_pos_r31 {r : Nat} (hr : 1 ≤ r) : 2 ^ r < 3 ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => decide
    | succ r' =>
      have hrec := ih (by omega)
      rw [Nat.pow_succ 2, Nat.pow_succ 3]
      omega

private theorem waveSum_pos_of_cons {b : Block} {rest : List Block} (hr : 1 ≤ b.r) :
    1 ≤ waveSum (b :: rest) := by
  change 1 ≤ 3 ^ sumR rest * (3 ^ b.r - 2 ^ b.r) + 2 ^ (b.r + b.e) * waveSum rest
  have h3pos : 1 ≤ 3 ^ sumR rest := Nat.pow_pos (by decide)
  have hdiff : 1 ≤ 3 ^ b.r - 2 ^ b.r := by
    have := pow2_lt_pow3_of_pos_r31 hr
    omega
  have hmul : 1 * 1 ≤ 3 ^ sumR rest * (3 ^ b.r - 2 ^ b.r) := Nat.mul_le_mul h3pos hdiff
  omega

/-- **2a. 多块闭合循环前后缀精确 1-上循环方程组（100% 无条件！）**：
    对任意闭合块循环 `pref ++ suff`（`pref = b0 :: ptail`, `suff = b1 :: stail`），
    前后缀轨道方程、`waveSum_append` 1-上循环恒等式与全周期方程同时精确成立，且 `1 ≤ waveSum pref, 1 ≤ waveSum suff`！ -/
theorem block_cycle_prefix_suffix_exact_equations
    (b0 b1 : Block) (ptail stail : List Block)
    (hpos : ∀ b ∈ (b0 :: ptail) ++ (b1 :: stail), 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain ((b0 :: ptail) ++ (b1 :: stail)) b0.r b0.u) :
    let pref := b0 :: ptail
    let suff := b1 :: stail
    let full := pref ++ suff
    sumRE full = sumRE pref + sumRE suff ∧
    sumR full = sumR pref + sumR suff ∧
    2 ^ sumRE pref * blockX b1 = 3 ^ sumR pref * blockX b0 + waveSum pref ∧
    2 ^ sumRE suff * blockX b0 = 3 ^ sumR suff * blockX b1 + waveSum suff ∧
    waveSum full = 3 ^ sumR suff * waveSum pref + 2 ^ sumRE pref * waveSum suff ∧
    3 ^ sumR full < 2 ^ sumRE full ∧
    (2 ^ sumRE full - 3 ^ sumR full) * blockX b0 = waveSum full ∧
    1 ≤ waveSum pref ∧ 1 ≤ waveSum suff := by
  intro pref suff full
  rcases validChain_append_split ptail b0 b1 stail b0.r b0.u hcyc with
    ⟨hpref_vc, hsuff_vc, hRE_add, hR_add⟩
  have hpos_pref : ∀ b ∈ pref, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u :=
    fun b hb => hpos b (List.mem_append_left _ hb)
  have hpos_suff : ∀ b ∈ suff, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u :=
    fun b hb => hpos b (List.mem_append_right _ hb)
  have hb0 := hpos_pref b0 (List.mem_cons_self _ _)
  have hb1 := hpos_suff b1 (List.mem_cons_self _ _)
  have hpref_tr := validChain_trajectory_eq_waveSum b0 ptail b1.r b1.u hpref_vc hpos_pref hb1.1 hb1.2.2
  have hsuff_tr := validChain_trajectory_eq_waveSum b1 stail b0.r b0.u hsuff_vc hpos_suff hb0.1 hb0.2.2
  have hfull_tr := validChain_trajectory_eq_waveSum b0 (ptail ++ suff) b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have heq_pref : 2 ^ sumRE pref * blockX b1 = 3 ^ sumR pref * blockX b0 + waveSum pref := by
    have ht := trajectory_identity (sumRE pref) (blockX b0)
    dsimp only [blockX] at ht ⊢
    rw [hpref_tr.1, hpref_tr.2.1, hpref_tr.2.2] at ht
    exact ht
  have heq_suff : 2 ^ sumRE suff * blockX b0 = 3 ^ sumR suff * blockX b1 + waveSum suff := by
    have ht := trajectory_identity (sumRE suff) (blockX b1)
    dsimp only [blockX] at ht ⊢
    rw [hsuff_tr.1, hsuff_tr.2.1, hsuff_tr.2.2] at ht
    exact ht
  have heq_full_raw : 2 ^ sumRE full * blockX b0 = 3 ^ sumR full * blockX b0 + waveSum full := by
    have ht := trajectory_identity (sumRE (b0 :: (ptail ++ suff))) (2 ^ b0.r * b0.u - 1)
    rw [hfull_tr.1, hfull_tr.2.1, hfull_tr.2.2] at ht
    exact ht
  have hfull_S1 : 1 ≤ oddCount (sumRE full) (blockX b0) := by
    change 1 ≤ oddCount (sumRE (b0 :: (ptail ++ suff))) (2 ^ b0.r * b0.u - 1)
    rw [hfull_tr.2.1]
    change 1 ≤ b0.r + sumR (ptail ++ suff)
    omega
  have hfull_slope : 3 ^ sumR full < 2 ^ sumRE full := by
    have h := cycle_growth_bound hfull_tr.1 hfull_S1
    change 3 ^ oddCount (sumRE (b0 :: (ptail ++ suff))) (2 ^ b0.r * b0.u - 1) <
      2 ^ sumRE (b0 :: (ptail ++ suff)) at h
    rw [hfull_tr.2.1] at h
    exact h
  have hfull_eq : (2 ^ sumRE full - 3 ^ sumR full) * blockX b0 = waveSum full := by
    rw [Nat.mul_sub_right_distrib]
    have hle : 3 ^ sumR full * blockX b0 ≤ 2 ^ sumRE full * blockX b0 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hfull_slope)
    omega
  have hcoc : waveSum full = 3 ^ sumR suff * waveSum pref + 2 ^ sumRE pref * waveSum suff :=
    waveSum_append pref suff
  exact ⟨hRE_add, hR_add, heq_pref, heq_suff, hcoc, hfull_slope, hfull_eq,
    waveSum_pos_of_cons hb0.1, waveSum_pos_of_cons hb1.1⟩

/-- **2b. 净扩张块链必含至少一个扩张块（100% 无条件！）**：
    凡块链 `bs` 参数 `1 ≤ b.r` 且满足净扩张 `2 ^ sumRE bs < 3 ^ sumR bs`，
    必满足 **`1 ≤ expansiveBlockCount bs ∧ 1 ≤ expSumR bs`**！ -/
theorem exists_expansive_block_of_net_expansion :
    ∀ bs : List Block,
      (∀ b ∈ bs, 1 ≤ b.r) →
      2 ^ sumRE bs < 3 ^ sumR bs →
      1 ≤ expansiveBlockCount bs ∧ 1 ≤ expSumR bs := by
  intro bs
  induction bs with
  | nil =>
    intro _ hlt
    simp only [sumRE, sumR, Nat.pow_zero] at hlt
    omega
  | cons b rest ih =>
    intro hall hlt
    have hb_r : 1 ≤ b.r := hall b (List.mem_cons_self _ _)
    by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
    · simp only [expansiveBlockCount, expSumR, hexp, ↓reduceIte]
      omega
    · have hcon : 3 ^ b.r ≤ 2 ^ (b.r + b.e) := by omega
      have hrest_exp : 2 ^ sumRE rest < 3 ^ sumR rest := by
        rcases Nat.lt_or_ge (2 ^ sumRE rest) (3 ^ sumR rest) with hok | hbad
        · exact hok
        · exfalso
          have h1 : 3 ^ sumR (b :: rest) ≤ 2 ^ sumRE (b :: rest) := by
            change 3 ^ (b.r + sumR rest) ≤ 2 ^ ((b.r + b.e) + sumRE rest)
            rw [Nat.pow_add 3, Nat.pow_add 2]
            exact Nat.mul_le_mul hcon hbad
          omega
      have hrec := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hrest_exp
      simp only [expansiveBlockCount, expSumR, hexp, ↓reduceIte]
      omega

private theorem pow_strict_mono_r31b {a b m : Nat} (hm : 1 ≤ m) (hab : a < b) : a ^ m < b ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hab
    | succ m' =>
      have hrec := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_le hrec (Nat.le_of_lt hab) (by omega)

private theorem upper_slope_of_pow2_lt_pow3_r31b {pL qL pU qU k S : Nat}
    (hb : FareyBracket pL qL pU qU) (hk : 1 ≤ k) (h2lt3 : 2 ^ k < 3 ^ S) :
    qU * k < pU * S := by
  have hS1 : 1 ≤ S := by
    rcases Nat.eq_zero_or_pos S with rfl | hp
    · simp only [Nat.pow_zero] at h2lt3
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      omega
    · exact hp
  have h1 : (2 ^ k) ^ qU < (3 ^ S) ^ qU := pow_strict_mono_r31b hb.hqU h2lt3
  have h2 : (3 ^ qU) ^ S < (2 ^ pU) ^ S := pow_strict_mono_r31b hS1 hb.hU
  rw [← Nat.pow_mul 2 k qU, ← Nat.pow_mul 3 S qU] at h1
  rw [← Nat.pow_mul 3 qU S, ← Nat.pow_mul 2 pU S, Nat.mul_comm qU S] at h2
  have hlt := Nat.lt_trans h1 h2
  rcases Nat.lt_or_ge (qU * k) (pU * S) with hok | hbad
  · exact hok
  · exfalso
    have hbad' : pU * S ≤ k * qU := by rw [Nat.mul_comm k qU]; exact hbad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hbad'
    omega

/-- 辅助：任意 `1 ≤ k` 且 `2 ^ k < 3 ^ S` 必满足 16 位精确奇数步密度 `397573379 * k < 630138897 * S`。 -/
theorem pow2_lt_pow3_16digit_density {k S : Nat} (hk : 1 ≤ k) (h2lt3 : 2 ^ k < 3 ^ S) :
    397573379 * k < 630138897 * S :=
  upper_slope_of_pow2_lt_pow3_r31b farey_milestone_623217985.bracket hk h2lt3

/-- **2c. 旗舰定理：扩张前缀 × 收缩后缀精确 1-上循环上升量、赤字与波浪和天花板主定理（100% 无条件！）**：
    对任意闭合块循环 `pref ++ suff`（`pref = b0 :: ptail`, `suff = b1 :: stail`），
    只要前缀净扩张 `2 ^ sumRE pref < 3 ^ sumR pref` 且后缀净收缩 `3 ^ sumR suff < 2 ^ sumRE suff`，则必然同时成立：
    1. **极小值严格唯一**：`blockX b0 < blockX b1`（杜绝中段平局！）；
    2. **前缀精确上升方程**：`2 ^ sumRE pref * (blockX b1 - blockX b0) = (3 ^ sumR pref - 2 ^ sumRE pref) * blockX b0 + waveSum pref`；
    3. **后缀精确赤字方程**：`(2 ^ sumRE suff - 3 ^ sumR suff) * blockX b0 = 3 ^ sumR suff * (blockX b1 - blockX b0) + waveSum suff`；
    4. **后缀严格波浪和天花板与收缩乘积界**：`waveSum suff < (2 ^ sumRE suff - 3 ^ sumR suff) * blockX b0` 且
       `3 ^ sumR suff * blockX b1 < 2 ^ sumRE suff * blockX b0`；
    5. **扩张块非空与 16 位密度**：`1 ≤ expansiveBlockCount pref ∧ 1 ≤ expSumR pref` 且
       `397573379 * sumRE pref < 630138897 * sumR pref`！ -/
theorem block_cycle_prefix_strict_rise_and_suffix_deficit
    (b0 b1 : Block) (ptail stail : List Block)
    (hpos : ∀ b ∈ (b0 :: ptail) ++ (b1 :: stail), 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain ((b0 :: ptail) ++ (b1 :: stail)) b0.r b0.u)
    (hpref_exp : 2 ^ sumRE (b0 :: ptail) < 3 ^ sumR (b0 :: ptail)) :
    let pref := b0 :: ptail
    let suff := b1 :: stail
    blockX b0 < blockX b1 ∧
    3 ^ sumR suff < 2 ^ sumRE suff ∧
    2 ^ sumRE pref * (blockX b1 - blockX b0) =
      (3 ^ sumR pref - 2 ^ sumRE pref) * blockX b0 + waveSum pref ∧
    (2 ^ sumRE suff - 3 ^ sumR suff) * blockX b0 =
      3 ^ sumR suff * (blockX b1 - blockX b0) + waveSum suff ∧
    waveSum suff < (2 ^ sumRE suff - 3 ^ sumR suff) * blockX b0 ∧
    3 ^ sumR suff * blockX b1 < 2 ^ sumRE suff * blockX b0 ∧
    1 ≤ expansiveBlockCount pref ∧ 1 ≤ expSumR pref ∧
    397573379 * sumRE pref < 630138897 * sumR pref := by
  intro pref suff
  rcases block_cycle_prefix_suffix_exact_equations b0 b1 ptail stail hpos hcyc with
    ⟨_, _, heq_pref, heq_suff, _, _, _, hW1_pos, hW2_pos⟩
  change 2 ^ sumRE pref * blockX b1 = 3 ^ sumR pref * blockX b0 + waveSum pref at heq_pref
  change 2 ^ sumRE suff * blockX b0 = 3 ^ sumR suff * blockX b1 + waveSum suff at heq_suff
  change 1 ≤ waveSum pref at hW1_pos
  change 1 ≤ waveSum suff at hW2_pos
  have hlt_x : blockX b0 < blockX b1 := by
    have hmul_le : 2 ^ sumRE pref * blockX b0 ≤ 3 ^ sumR pref * blockX b0 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hpref_exp)
    have hmul_lt : 2 ^ sumRE pref * blockX b0 < 2 ^ sumRE pref * blockX b1 := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hsuff_con : 3 ^ sumR suff < 2 ^ sumRE suff := by
    have h1 : 3 ^ sumR suff * blockX b0 ≤ 3 ^ sumR suff * blockX b1 :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hlt_x)
    have hlt : 3 ^ sumR suff * blockX b0 < 2 ^ sumRE suff * blockX b0 := by omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hrise : 2 ^ sumRE pref * (blockX b1 - blockX b0) =
      (3 ^ sumR pref - 2 ^ sumRE pref) * blockX b0 + waveSum pref := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
    have h1 : 2 ^ sumRE pref * blockX b0 ≤ 3 ^ sumR pref * blockX b0 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hpref_exp)
    omega
  have hdef : (2 ^ sumRE suff - 3 ^ sumR suff) * blockX b0 =
      3 ^ sumR suff * (blockX b1 - blockX b0) + waveSum suff := by
    rw [Nat.mul_sub_right_distrib, Nat.mul_sub_left_distrib]
    have h1 : 3 ^ sumR suff * blockX b0 ≤ 3 ^ sumR suff * blockX b1 :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hlt_x)
    omega
  have hW2_lt : waveSum suff < (2 ^ sumRE suff - 3 ^ sumR suff) * blockX b0 := by
    have h3pos : 1 ≤ 3 ^ sumR suff := Nat.pow_pos (by decide)
    have hdiff_pos : 1 ≤ blockX b1 - blockX b0 := by omega
    have hprod_pos : 1 * 1 ≤ 3 ^ sumR suff * (blockX b1 - blockX b0) :=
      Nat.mul_le_mul h3pos hdiff_pos
    omega
  have hsuff_mul_lt : 3 ^ sumR suff * blockX b1 < 2 ^ sumRE suff * blockX b0 := by omega
  have hpos_pref_r : ∀ b ∈ pref, 1 ≤ b.r := fun b hb => (hpos b (List.mem_append_left _ hb)).1
  have hexp := exists_expansive_block_of_net_expansion pref hpos_pref_r hpref_exp
  have hb0 := hpos b0 (List.mem_append_left _ (List.mem_cons_self _ _))
  have hRE1 : 1 ≤ sumRE pref := by simp only [pref, sumRE]; omega
  have hdens := pow2_lt_pow3_16digit_density hRE1 hpref_exp
  exact ⟨hlt_x, hsuff_con, hrise, hdef, hW2_lt, hsuff_mul_lt, hexp.1, hexp.2, hdens⟩

/-- **2d. 旗舰定理：近十亿步内多块循环精确上升、赤字与 16 位密度锁死（100% 无条件、零 Rhin！）**：
    对任意旋转至极小块 `blockX b0` 的闭合块循环 `pref ++ suff`，
    只要 `1,252,079,937,961,456,250 ≤ blockX b0`（`< 2^61`）且 `sumRE pref < 987,777,136`，
    即无条件强制 `blockX b0 < blockX b1` 及全部 1-上循环上升/赤字/天花板/扩张块/16 位密度约束！ -/
theorem block_cycle_prefix_987M_strict_rise_and_cocycle
    (b0 b1 : Block) (ptail stail : List Block)
    (hpos : ∀ b ∈ (b0 :: ptail) ++ (b1 :: stail), 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain ((b0 :: ptail) ++ (b1 :: stail)) b0.r b0.u)
    (hmin : ∀ b ∈ (b0 :: ptail) ++ (b1 :: stail), blockX b0 ≤ blockX b)
    (hxm : 1252079937961456250 ≤ blockX b0)
    (hpref_lt : sumRE (b0 :: ptail) < 987777136) :
    let pref := b0 :: ptail
    let suff := b1 :: stail
    blockX b0 < blockX b1 ∧
    3 ^ sumR suff < 2 ^ sumRE suff ∧
    2 ^ sumRE pref * (blockX b1 - blockX b0) =
      (3 ^ sumR pref - 2 ^ sumRE pref) * blockX b0 + waveSum pref ∧
    (2 ^ sumRE suff - 3 ^ sumR suff) * blockX b0 =
      3 ^ sumR suff * (blockX b1 - blockX b0) + waveSum suff ∧
    waveSum suff < (2 ^ sumRE suff - 3 ^ sumR suff) * blockX b0 ∧
    3 ^ sumR suff * blockX b1 < 2 ^ sumRE suff * blockX b0 ∧
    1 ≤ expansiveBlockCount pref ∧ 1 ≤ expSumR pref ∧
    397573379 * sumRE pref < 630138897 * sumR pref := by
  have hrig := block_cycle_prefix_expander_and_suffix_contractor_987M
    b0 b1 ptail stail hpos hcyc hmin hxm hpref_lt
  exact block_cycle_prefix_strict_rise_and_suffix_deficit b0 b1 ptail stail hpos hcyc hrig.1

/-- **2e. 旗舰定理：显式 Rhin 1987 下多项式长前缀（直至 `x_min^(1/15)` 步）精确上升与 1-上循环锁死**：
    无需 `987M` 固定门槛！对**一切**旋转至极小块 `blockX b0`（`2 ≤ blockX b0`）的闭合块循环，
    只要 `C₁ * (sumRE pref) ^ (A + 1) ≤ 2 * blockX b0`（Rhin 1987 `A = 14, C₁ = 458`），
    前缀终点必严格高于极小值 `blockX b0 < blockX b1` 并锁定全部 1-上循环赤字与 16 位密度！ -/
theorem block_cycle_prefix_poly_strict_rise_and_cocycle_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (hA : 1 ≤ A)
    (b0 b1 : Block) (ptail stail : List Block)
    (hpos : ∀ b ∈ (b0 :: ptail) ++ (b1 :: stail), 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain ((b0 :: ptail) ++ (b1 :: stail)) b0.r b0.u)
    (hmin : ∀ b ∈ (b0 :: ptail) ++ (b1 :: stail), blockX b0 ≤ blockX b)
    (hxm2 : 2 ≤ blockX b0)
    (hpref_poly : C₁ * (sumRE (b0 :: ptail)) ^ (A + 1) ≤ 2 * blockX b0) :
    let pref := b0 :: ptail
    let suff := b1 :: stail
    blockX b0 < blockX b1 ∧
    3 ^ sumR suff < 2 ^ sumRE suff ∧
    2 ^ sumRE pref * (blockX b1 - blockX b0) =
      (3 ^ sumR pref - 2 ^ sumRE pref) * blockX b0 + waveSum pref ∧
    (2 ^ sumRE suff - 3 ^ sumR suff) * blockX b0 =
      3 ^ sumR suff * (blockX b1 - blockX b0) + waveSum suff ∧
    waveSum suff < (2 ^ sumRE suff - 3 ^ sumR suff) * blockX b0 ∧
    3 ^ sumR suff * blockX b1 < 2 ^ sumRE suff * blockX b0 ∧
    1 ≤ expansiveBlockCount pref ∧ 1 ≤ expSumR pref ∧
    397573379 * sumRE pref < 630138897 * sumR pref := by
  have hrig := block_cycle_prefix_expander_poly_of_log23 hlog hA
    b0 b1 ptail stail hpos hcyc hmin hxm2 hpref_poly
  exact block_cycle_prefix_strict_rise_and_suffix_deficit b0 b1 ptail stail hpos hcyc hrig.1

/-! ## 第三节：Hercher 正整锥 × `TPlusD` 因子格对偶投影主定理（100% 无条件、零 Rhin！） -/

private theorem cycle_shift_iterT_and_oddCount {k x₀ : Nat} (hcyc : iterT k x₀ = x₀) (j : Nat) :
    iterT k (iterT j x₀) = iterT j x₀ ∧ oddCount k (iterT j x₀) = oddCount k x₀ := by
  have hjk : iterT (j + k) x₀ = iterT (k + j) x₀ := by rw [Nat.add_comm]
  have h1 : iterT k (iterT j x₀) = iterT j x₀ := by
    calc iterT k (iterT j x₀) = iterT (j + k) x₀ := (iterT_add j k x₀).symm
      _ = iterT (k + j) x₀ := hjk
      _ = iterT j (iterT k x₀) := iterT_add k j x₀
      _ = iterT j x₀ := by rw [hcyc]
  have h2 : oddCount k (iterT j x₀) = oddCount k x₀ := by
    have ha := oddCount_add j k x₀
    have hb := oddCount_add k j x₀
    rw [Nat.add_comm j k] at ha
    rw [hcyc] at hb
    omega
  exact ⟨h1, h2⟩

private theorem gcd_mul_self_right {A x : Nat} (hA : 1 ≤ A) : Nat.gcd (A * x) A = A := by
  have h1 : A ∣ Nat.gcd (A * x) A := Nat.dvd_gcd ⟨x, rfl⟩ (Nat.dvd_refl A)
  have h2 : Nat.gcd (A * x) A ∣ A := Nat.gcd_dvd_right _ _
  have hgpos : 0 < Nat.gcd (A * x) A := Nat.gcd_pos_of_pos_right _ (by omega)
  exact Nat.le_antisymm (Nat.le_of_dvd (by omega) h2) (Nat.le_of_dvd hgpos h1)

/-- **3a. 通用 Collatz 循环 × 奇因子分解 `TPlusD` 对偶投影主定理（100% 无条件！）**：
    对任意 `3n + 1` 循环 `iterT k x₀ = x₀`（`1 ≤ oddCount k x₀`）与任意奇分解 `2^k - 3^S = A * B`，
    令 `q_A := A * x₀`、`q_B := B * x₀`，则同步诱导出相容对偶 `TPlusD` 循环：
    1. `iterTPlusD A k q_A = q_A`、`iterTPlusD B k q_B = q_B` 且交叉相容 `B * q_A = A * q_B`；
    2. 在轨道的**每一步** `j` 上：`iterTPlusD A j q_A = A * iterT j x₀`、`iterTPlusD B j q_B = B * iterT j x₀`、
       `Nat.gcd (iterTPlusD A j q_A) A = A`、`Nat.gcd (iterTPlusD B j q_B) B = B`（当 `A, B ≥ 2` 均严格非本原！）；
    3. 在循环的**每一步旋转** `j` 上：`correctionTerm k (iterT j x₀) = (A * B) * iterT j x₀`，
       故 `A ∣ correctionTerm k (iterT j x₀)` 且 `B ∣ correctionTerm k (iterT j x₀)`！ -/
theorem collatz_cycle_factor_TPlusD_dual_projection {k x₀ A B : Nat}
    (hcyc : iterT k x₀ = x₀) (hS : 1 ≤ oddCount k x₀)
    (hA_odd : A % 2 = 1) (hB_odd : B % 2 = 1)
    (hfac : A * B = 2 ^ k - 3 ^ oddCount k x₀) :
    let q_A := A * x₀
    let q_B := B * x₀
    iterTPlusD A k q_A = q_A ∧
    iterTPlusD B k q_B = q_B ∧
    B * q_A = A * q_B ∧
    (∀ j : Nat,
      iterTPlusD A j q_A = A * iterT j x₀ ∧
      iterTPlusD B j q_B = B * iterT j x₀ ∧
      Nat.gcd (iterTPlusD A j q_A) A = A ∧
      Nat.gcd (iterTPlusD B j q_B) B = B ∧
      correctionTerm k (iterT j x₀) = (A * B) * iterT j x₀ ∧
      A ∣ correctionTerm k (iterT j x₀) ∧
      B ∣ correctionTerm k (iterT j x₀)) := by
  intro q_A q_B
  have hslope := cycle_growth_bound hcyc hS
  have hA1 : 1 ≤ A := by omega
  have hB1 : 1 ≤ B := by omega
  have hstepA : ∀ j : Nat, iterTPlusD A j q_A = A * iterT j x₀ := by
    intro j
    have hsc := (TPlusD_scale_intertwine hA_odd (by decide : 1 % 2 = 1) j x₀).1
    rw [Nat.mul_one, iterTPlusD_one_eq_iterT] at hsc
    exact hsc
  have hstepB : ∀ j : Nat, iterTPlusD B j q_B = B * iterT j x₀ := by
    intro j
    have hsc := (TPlusD_scale_intertwine hB_odd (by decide : 1 % 2 = 1) j x₀).1
    rw [Nat.mul_one, iterTPlusD_one_eq_iterT] at hsc
    exact hsc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstepA k, hcyc]
  · rw [hstepB k, hcyc]
  · dsimp only [q_A, q_B]; ac_rfl
  · intro j
    have hsh := cycle_shift_iterT_and_oddCount hcyc j
    have htr := trajectory_identity k (iterT j x₀)
    rw [hsh.1, hsh.2] at htr
    have hCeq : correctionTerm k (iterT j x₀) = (A * B) * iterT j x₀ := by
      rw [hfac, Nat.mul_sub_right_distrib]
      have hle : 3 ^ oddCount k x₀ * iterT j x₀ ≤ 2 ^ k * iterT j x₀ :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt hslope)
      omega
    refine ⟨hstepA j, hstepB j, ?_, ?_, hCeq, ?_, ?_⟩
    · rw [hstepA j]; exact gcd_mul_self_right hA1
    · rw [hstepB j]; exact gcd_mul_self_right hB1
    · exact ⟨B * iterT j x₀, by rw [hCeq]; ac_rfl⟩
    · exact ⟨A * iterT j x₀, by rw [hCeq]; ac_rfl⟩

private theorem odd_factors_of_mul_eq_odd {A B D : Nat} (hD : D % 2 = 1) (hfac : A * B = D) :
    A % 2 = 1 ∧ B % 2 = 1 := by
  have hm := Nat.mul_mod A B 2
  rw [hfac, hD] at hm
  by_cases hA0 : A % 2 = 0
  · rw [hA0] at hm; simp at hm
  · by_cases hB0 : B % 2 = 0
    · rw [hB0] at hm; simp at hm
    · omega

private theorem denom_odd_of_pos_k {k S : Nat} (hk : 1 ≤ k) (hslope : 3 ^ S < 2 ^ k) :
    (2 ^ k - 3 ^ S) % 2 = 1 := by
  have h2ev : 2 ^ k % 2 = 0 := by
    have hs : k = (k - 1) + 1 := by omega
    rw [hs, Nat.pow_succ, Nat.mul_mod_left]
  have h3odd_all : ∀ m : Nat, 3 ^ m % 2 = 1 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have h3odd : 3 ^ S % 2 = 1 := h3odd_all S
  have hsub : (2 ^ k - 3 ^ S) + 3 ^ S = 2 ^ k := Nat.sub_add_cancel (Nat.le_of_lt hslope)
  omega

/-- **3b. Hercher 正整锥 × `{2, 3}`-光滑公因子无条件互素 `TPlusD` 对偶投影定理（100% 无条件！）**：
    对一切满足 `g = 2^u * 3^v ∣ gcd(k, oddCount k n)` 的非平凡循环，
    子锥分母 `D₀ = 2^k₀ - 3^S₀`（`pL + pU ≤ k₀`, `R ≤ S₀`）与分圆商 `Φ = geomSum (2^k₀) (3^S₀) g` 恒互素且全奇，
    并同步诱导出全轨道非本原对偶 `TPlusD D₀` 与 `TPlusD Φ` 循环及逐步 `correctionTerm` 整除！ -/
theorem hercher_cone_smooth23_TPlusD_dual_projection {pL qL pU qU R c k n xmin u v : Nat}
    (hm : FareyMilestone pL qL pU qU R c) (hc1 : 1 ≤ c)
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hxm : 2 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n)
    (hthr : qU * (c + 1) ≤ 3 * xmin)
    (hgk : 2 ^ u * 3 ^ v ∣ k) (hgS : 2 ^ u * 3 ^ v ∣ oddCount k n) :
    ∃ k₀ S₀ : Nat,
      k = (2 ^ u * 3 ^ v) * k₀ ∧ oddCount k n = (2 ^ u * 3 ^ v) * S₀ ∧
      pL + pU ≤ k₀ ∧ R ≤ S₀ ∧ 3 ^ S₀ < 2 ^ k₀ ∧
      let D₀ := 2 ^ k₀ - 3 ^ S₀
      let Φ := geomSum (2 ^ k₀) (3 ^ S₀) (2 ^ u * 3 ^ v)
      D₀ * Φ = 2 ^ k - 3 ^ oddCount k n ∧
      (∀ d, d ∣ D₀ → d ∣ Φ → d = 1) ∧
      iterTPlusD D₀ k (D₀ * n) = D₀ * n ∧
      iterTPlusD Φ k (Φ * n) = Φ * n ∧
      (∀ j : Nat,
        D₀ ∣ iterTPlusD D₀ j (D₀ * n) ∧
        Φ ∣ iterTPlusD Φ j (Φ * n) ∧
        D₀ ∣ correctionTerm k (iterT j n) ∧
        Φ ∣ correctionTerm k (iterT j n)) := by
  rcases hercher_cone_smooth23_gcd_coprime_split hm hc1 hcyc hS hxm hmin hthr hgk hgS with
    ⟨k₀, S₀, hk_eq, hS_eq, hk₀_ge, hR_le, hslope₀, hfac, hcop⟩
  have hslope := cycle_growth_bound hcyc hS
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · simp only [Nat.pow_zero] at hslope
      have : 3 ^ 1 ≤ 3 ^ oddCount 0 n := Nat.pow_le_pow_right (by decide : 0 < 3) hS
      omega
    · exact hp
  have hD_odd := denom_odd_of_pos_k hk1 hslope
  have hAB_odd := odd_factors_of_mul_eq_odd hD_odd hfac
  have hproj := collatz_cycle_factor_TPlusD_dual_projection hcyc hS hAB_odd.1 hAB_odd.2 hfac
  refine ⟨k₀, S₀, hk_eq, hS_eq, hk₀_ge, hR_le, hslope₀, hfac, hcop, hproj.1, hproj.2.1, fun j => ?_⟩
  have hj := hproj.2.2.2 j
  exact ⟨⟨iterT j n, hj.1⟩, ⟨iterT j n, hj.2.1⟩, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2⟩

/-- **3c. Hercher 正整锥 × 素数分圆 LTE 互素 `TPlusD` 对偶投影定理（100% 无条件！）**：
    对一切素数 `q ∣ gcd(k, oddCount k n)`，无论 `¬ (q ∣ D₀)` 还是 `q ∣ D₀`（触发精确 LTE 移位 `(D₀ * q, Φ / q)`），
    均自动产生互素奇因子对 `(A, B)` 满足 `A * B = 2^k - 3^S`、`5 ≤ A` 及全轨道对偶 `TPlusD` 投影！ -/
theorem hercher_cone_prime_cyclotomic_TPlusD_dual_projection {pL qL pU qU R c k n xmin q : Nat}
    (hm : FareyMilestone pL qL pU qU R c) (hc1 : 1 ≤ c) (hq : IsPrimeNat q)
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hxm : 2 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n)
    (hthr : qU * (c + 1) ≤ 3 * xmin)
    (hqk : q ∣ k) (hqS : q ∣ oddCount k n) :
    ∃ k₀ S₀ A B : Nat,
      k = q * k₀ ∧ oddCount k n = q * S₀ ∧
      pL + pU ≤ k₀ ∧ R ≤ S₀ ∧ 3 ^ S₀ < 2 ^ k₀ ∧
      5 ≤ A ∧ A % 2 = 1 ∧ B % 2 = 1 ∧
      A * B = 2 ^ k - 3 ^ oddCount k n ∧
      (∀ d, d ∣ A → d ∣ B → d = 1) ∧
      iterTPlusD A k (A * n) = A * n ∧
      iterTPlusD B k (B * n) = B * n ∧
      (∀ j : Nat,
        A ∣ iterTPlusD A j (A * n) ∧
        B ∣ iterTPlusD B j (B * n) ∧
        A ∣ correctionTerm k (iterT j n) ∧
        B ∣ correctionTerm k (iterT j n)) := by
  rcases hercher_cone_prime_gcd_cyclotomic_split hm hc1 hq hcyc hS hxm hmin hthr hqk hqS with
    ⟨k₀, S₀, hk_eq, hS_eq, hk₀_ge, hR_le, hslope₀, hfac0, hD5, hncase, hqcase⟩
  have hslope := cycle_growth_bound hcyc hS
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · simp only [Nat.pow_zero] at hslope
      have : 3 ^ 1 ≤ 3 ^ oddCount 0 n := Nat.pow_le_pow_right (by decide : 0 < 3) hS
      omega
    · exact hp
  have hD_odd := denom_odd_of_pos_k hk1 hslope
  by_cases hqD : q ∣ (2 ^ k₀ - 3 ^ S₀)
  · rcases hqcase hqD with ⟨hq5, _, hnq_quot, hcop_quot, hfac_q⟩
    have hAB_odd := odd_factors_of_mul_eq_odd hD_odd hfac_q
    have hA5 : 5 ≤ (2 ^ k₀ - 3 ^ S₀) * q := by
      have : 5 * 5 ≤ (2 ^ k₀ - 3 ^ S₀) * q := Nat.mul_le_mul hD5 hq5
      omega
    have hcop_AB : ∀ d, d ∣ (2 ^ k₀ - 3 ^ S₀) * q →
        d ∣ geomSum (2 ^ k₀) (3 ^ S₀) q / q → d = 1 := by
      intro d hdA hdB
      by_cases hd1 : d = 1
      · exact hd1
      · exfalso
        have hd_ge2 : 2 ≤ d := by
          rcases Nat.eq_zero_or_pos d with rfl | hp
          · rcases hdA with ⟨m, hm⟩; simp at hm; omega
          · omega
        -- 取 d 的任一素因子 p，利用 q 素性导出矛盾
        have hnot1 : ¬ (d = 1) := hd1
        rcases exists_prime_outside_mult_subgroup (P := fun x => x = 1)
            (fun a b ha hb => by rw [ha, hb]) d hd_ge2 hnot1 with ⟨p, hp, hpd, _⟩
        have hpA : p ∣ (2 ^ k₀ - 3 ^ S₀) * q := Nat.dvd_trans hpd hdA
        have hpB : p ∣ geomSum (2 ^ k₀) (3 ^ S₀) q / q := Nat.dvd_trans hpd hdB
        have hp_cases : p ∣ (2 ^ k₀ - 3 ^ S₀) ∨ p ∣ q := by
          by_cases hpcop : ∀ t, t ∣ p → t ∣ (2 ^ k₀ - 3 ^ S₀) → t = 1
          · right; exact euclid_coprime_dvd hpcop hpA
          · left
            apply Classical.byContradiction
            intro hnpD
            apply hpcop
            intro t htp htD
            rcases hp.2 t htp with rfl | rfl
            · rfl
            · exact absurd htD hnpD
        rcases hp_cases with hpD | hpq
        · have hp1 := hcop_quot p hpD hpB
          have := hp.1
          omega
        · rcases hq.2 p hpq with hp1 | rfl
          · have := hp.1; omega
          · exact hnq_quot hpB
    have hproj := collatz_cycle_factor_TPlusD_dual_projection hcyc hS hAB_odd.1 hAB_odd.2 hfac_q
    refine ⟨k₀, S₀, (2 ^ k₀ - 3 ^ S₀) * q, geomSum (2 ^ k₀) (3 ^ S₀) q / q,
      hk_eq, hS_eq, hk₀_ge, hR_le, hslope₀, hA5, hAB_odd.1, hAB_odd.2, hfac_q, hcop_AB,
      hproj.1, hproj.2.1, fun j => ?_⟩
    have hj := hproj.2.2.2 j
    exact ⟨⟨iterT j n, hj.1⟩, ⟨iterT j n, hj.2.1⟩, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2⟩
  · have hcop0 := hncase hqD
    have hAB_odd := odd_factors_of_mul_eq_odd hD_odd hfac0
    have hproj := collatz_cycle_factor_TPlusD_dual_projection hcyc hS hAB_odd.1 hAB_odd.2 hfac0
    refine ⟨k₀, S₀, 2 ^ k₀ - 3 ^ S₀, geomSum (2 ^ k₀) (3 ^ S₀) q,
      hk_eq, hS_eq, hk₀_ge, hR_le, hslope₀, hD5, hAB_odd.1, hAB_odd.2, hfac0, hcop0,
      hproj.1, hproj.2.1, fun j => ?_⟩
    have hj := hproj.2.2.2 j
    exact ⟨⟨iterT j n, hj.1⟩, ⟨iterT j n, hj.2.1⟩, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2⟩

private theorem ge5_of_mod8_5_or_7 {p : Nat} (h : p % 8 = 5 ∨ p % 8 = 7) : 5 ≤ p := by
  omega

/-- **3d. 旗舰定理：无公因子亦必然生效的普遍陪集素因子 `TPlusD` 投影定理（100% 无条件、零 `gcd` 门槛！）**：
    即使 `gcd(k, oddCount k n) = 1`（不存在任何分圆/对径分裂），对**一切**非平凡闭合循环
    （`2 ≤ xmin` 或 `¬ (k = 2 ∧ oddCount k n = 1)`），分母 `D = 2^k - 3^S` 必存在满足
    **`p % 8 = 5 ∨ p % 8 = 7`** 的奇素因子 `p ≥ 5`（记补因子 `M := D / p`），同步强制：
    1. 非本原 `TPlusD p`-循环 `iterTPlusD p k (p * n) = p * n`（每步 `Nat.gcd (iterTPlusD p j (p * n)) p = p ≥ 5`）；
    2. 全轨道每一步旋转的校正项均被 `p` 整除：`∀ j, p ∣ correctionTerm k (iterT j n)`！ -/
theorem hercher_cone_coset_prime_TPlusD_projection {k n : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hne21 : ¬ (k = 2 ∧ oddCount k n = 1)) :
    ∃ p M : Nat,
      IsPrimeNat p ∧ 5 ≤ p ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧
      M % 2 = 1 ∧ p * M = 2 ^ k - 3 ^ oddCount k n ∧
      iterTPlusD p k (p * n) = p * n ∧
      iterTPlusD M k (M * n) = M * n ∧
      (∀ j : Nat,
        Nat.gcd (iterTPlusD p j (p * n)) p = p ∧
        p ∣ correctionTerm k (iterT j n) ∧
        M ∣ correctionTerm k (iterT j n)) := by
  have hslope := cycle_growth_bound hcyc hS
  rcases denom_coset_prime_obstructions hS hslope hne21 with
    ⟨_, hD_odd, _, _, ⟨p, hp, ⟨M, hfac⟩, hp57⟩, _, _, _⟩
  have hfac' : p * M = 2 ^ k - 3 ^ oddCount k n := hfac.symm
  have hodd := odd_factors_of_mul_eq_odd hD_odd hfac'
  have hp5 : 5 ≤ p := ge5_of_mod8_5_or_7 hp57
  have hproj := collatz_cycle_factor_TPlusD_dual_projection hcyc hS hodd.1 hodd.2 hfac'
  refine ⟨p, M, hp, hp5, hp57, hodd.2, hfac', hproj.1, hproj.2.1, fun j => ?_⟩
  have hj := hproj.2.2.2 j
  exact ⟨hj.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2⟩

end CollatzResearch
