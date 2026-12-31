import CollatzResearch.StewartSparsityRepulsionAndOrbitMinimumInEK
import CollatzResearch.AntipodalAndCyclotomicObstruction
import CollatzResearch.Half1CarryBudgetAndConstantRPullback

/-!
# Round 30（半壁 II）：Hercher 幺模正整锥 GCD 不变性、分圆/对径/模 8 因子格分裂、
# 零 `hsim` Rhin `A+1` 幂律与多块循环前膨胀/后收缩刚性

本模块（Module 43）在 100% 纯 Lean 4 内核（仅 `Init`，零 Mathlib、零 `sorryAx`、零穷举法证明）中
将 Module 41 的 Hercher–Eliahou 正整锥耦合进全库的分圆、对径、`TPlusD` 与多块链理论：

1. **幺模正整锥精确反演、GCD 精确不变性与公因子子锥遗传（100% 无条件、零 Rhin！）**：
   - `farey_unimodular_cone_inverse`：由 `pU * qL = qU * pL + 1`（`det = +1`）导出纯 `Nat` 精确反演
     `k * qL = S * pL + a ∧ S * pU = k * qU + b`；
   - **`farey_unimodular_cone_gcd_eq`**：精确锁定 **`Nat.gcd k S = Nat.gcd a b`**；
   - `farey_cone_common_divisor_subcone`：任意公因子 `g ∣ a ∧ g ∣ b` 将 `(k/g, S/g)` 严格留在同一
     Hercher 正整锥内（`k₀ ≥ pL + pU ≥ 987,777,136`, `S₀ ≥ R ≥ 623,217,985`, `3^S₀ < 2^k₀`）！

2. **Hercher 正整锥 × 对径 Borsuk–Ulam / 素数分圆 LTE / `{2,3}`-光滑互素分裂 / 模 8 素因子锁（100% 无条件！）**：
   - `hercher_cone_even_gcd_antipodal_split`：当正整锥坐标 `2 ∣ a ∧ 2 ∣ b` 时，自动在 `k₀ ≥ pL + pU`
     尺度触发 Module 18 离散 Borsuk–Ulam 对径分裂（互素因子 `2^k₀ - 3^S₀` 与 `2^k₀ + 3^S₀` 同步整除
     `C₁ + C₂` 与 `natAbsDiff C₁ C₂`，本原时强制非零下界 `2^k₀ + 3^S₀ ≤ natAbsDiff C₁ C₂`）；
   - `hercher_cone_prime_gcd_cyclotomic_split` & `hercher_cone_smooth23_gcd_coprime_split`：
     任意素数 `q ∣ gcd(k, S)` 或 `{2, 3}`-光滑 `g ∣ gcd(k, S)` 均在正整锥子尺度 `(k₀, S₀)` 导出精确
     `D₀ * Φ = 2^k - 3^S` 与互素/去 `q` 互素因子格分裂；
   - `hercher_cone_parity_mod8_obstruction_94_17M_987M`：给出三大里程碑（`94`, `17M` Eliahou 1993 `< 2^40`,
     `987M` `< 2^61`）上正整锥坐标 `(a, b)` 奇偶性对 `(2^k - 3^S) % 8 ∈ {5, 7}` 及 `p % 8 ≠ 1` 素因子的精确控制
     （尤其在 `987M` 里程碑上，`S % 2 = a % 2` 完全由单坐标 `a` 唯一决定！）。

3. **零 `hsim` Rhin 1987 `A + 1 = 15` 幂律主定理与 25.8 倍锐化 `65/41` 正整锥常数**：
   - `nontrivial_cycle_oddCount_power_law_zero_hsim_of_log23`：彻底移除 Module 34 的简单循环限制 `hsim`，
     对一切非平凡闭合循环证出 `2 * xmin < C₁ * (2 * S) ^ (A + 1)`；
   - `nontrivial_cycle_oddCount_power_law_sharp_cone_of_log23`：结合 `41 * k < 65 * S`（`1203 ≤ xmin`），
     锐化为 **`2 * 41 ^ A * xmin < C₁ * 65 ^ A * S ^ (A + 1)`**（在 `A = 14` 下常数收紧 **25.8 倍**！）；
   - `paradoxical_segment_power_law_of_log23`：将同一 `A + 1 = 15` 幂律推广至一切多块反常上升段。

4. **多块循环谷-峰前缀必然扩张 & 后缀必然收缩刚性定理（零 Rhin `< 987,777,136` & Rhin 至 `x_min^(1/15)`！）**：
   - `validChain_iterT_and_oddCount` & `validChain_append_split`；
   - `cycle_prefix_expander_or_hercher_cone`、`block_cycle_prefix_expander_and_suffix_contractor_987M`
     与 `block_cycle_prefix_expander_poly_of_log23`：
     从极小块 `blockX b0` 出发的任意非空前缀 `pref`，只要 `sumRE pref < 987,777,136`（`x_min ≥ 1.253×10^18 < 2^61`，
     零 Rhin！）或 `C₁ * (sumRE pref)^(A+1) ≤ 2 * blockX b0`（显式 Rhin 1987），则该前缀必严格净扩张
     `2 ^ sumRE pref < 3 ^ sumR pref`，且其互补后缀 `suff` 必严格净收缩 `3 ^ sumR suff < 2 ^ sumRE suff`！
-/

namespace CollatzResearch

/-! ## 第一节：幺模正整锥精确反演、GCD 精确不变性与公因子子锥遗传（100% 无条件） -/

/-- **1a. 幺模 Farey 正整锥纯 `Nat` 精确反演公式**：
    由 `FareyBracket pL qL pU qU`（`pU * qL = qU * pL + 1`），对一切
    `k = a * pU + b * pL`、`S = a * qU + b * qL`，精确成立：
      `k * qL = S * pL + a ∧ S * pU = k * qU + b`！ -/
theorem farey_unimodular_cone_inverse {pL qL pU qU a b k S : Nat}
    (hb : FareyBracket pL qL pU qU)
    (hk : k = a * pU + b * pL) (hS : S = a * qU + b * qL) :
    k * qL = S * pL + a ∧ S * pU = k * qU + b := by
  have hdet := hb.hdet
  constructor
  · rw [hk, hS, Nat.add_mul, Nat.add_mul]
    have h1 : a * pU * qL = a * (qU * pL + 1) := by
      rw [Nat.mul_assoc, hdet, Nat.mul_comm pL qU]
    have h2 : a * (qU * pL + 1) = a * qU * pL + a := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    have h3 : b * pL * qL = b * qL * pL := by ac_rfl
    omega
  · rw [hk, hS, Nat.add_mul, Nat.add_mul]
    have h1 : b * qL * pU = b * (qU * pL + 1) := by
      have ha : b * qL * pU = b * (pU * qL) := by ac_rfl
      rw [ha, hdet, Nat.mul_comm pL qU]
    have h2 : b * (qU * pL + 1) = b * pL * qU + b := by
      rw [Nat.mul_add, Nat.mul_one]
      have ha : b * (qU * pL) = b * pL * qU := by ac_rfl
      rw [ha]
    have h3 : a * qU * pU = a * pU * qU := by ac_rfl
    omega

/-- 辅助：`d ∣ x + y` 且 `d ∣ x` 则 `d ∣ y`。 -/
private theorem dvd_of_dvd_add_left_r30 {d x y : Nat}
    (hsum : d ∣ x + y) (hx : d ∣ x) : d ∣ y := by
  rcases hsum with ⟨u, hu⟩
  rcases hx with ⟨v, hv⟩
  refine ⟨u - v, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

/-- **1b. 幺模 Farey 正整锥精确 GCD 不变性定理（100% 无条件！）**：
    对任意 `FareyBracket pL qL pU qU` 下的正整锥分解 `k = a * pU + b * pL, S = a * qU + b * qL`，
    精确成立 **`Nat.gcd k S = Nat.gcd a b`**！ -/
theorem farey_unimodular_cone_gcd_eq {pL qL pU qU a b k S : Nat}
    (hb : FareyBracket pL qL pU qU)
    (hk : k = a * pU + b * pL) (hS : S = a * qU + b * qL) :
    Nat.gcd k S = Nat.gcd a b := by
  have hinv := farey_unimodular_cone_inverse hb hk hS
  have h1 : Nat.gcd a b ∣ Nat.gcd k S := by
    apply Nat.dvd_gcd
    · rw [hk]
      exact Nat.dvd_add
        (Nat.dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_mul_right a pU))
        (Nat.dvd_trans (Nat.gcd_dvd_right a b) (Nat.dvd_mul_right b pL))
    · rw [hS]
      exact Nat.dvd_add
        (Nat.dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_mul_right a qU))
        (Nat.dvd_trans (Nat.gcd_dvd_right a b) (Nat.dvd_mul_right b qL))
  have h2 : Nat.gcd k S ∣ Nat.gcd a b := by
    apply Nat.dvd_gcd
    · have hk_qL : Nat.gcd k S ∣ k * qL :=
        Nat.dvd_trans (Nat.gcd_dvd_left k S) (Nat.dvd_mul_right k qL)
      have hS_pL : Nat.gcd k S ∣ S * pL :=
        Nat.dvd_trans (Nat.gcd_dvd_right k S) (Nat.dvd_mul_right S pL)
      rw [hinv.1] at hk_qL
      exact dvd_of_dvd_add_left_r30 hk_qL hS_pL
    · have hS_pU : Nat.gcd k S ∣ S * pU :=
        Nat.dvd_trans (Nat.gcd_dvd_right k S) (Nat.dvd_mul_right S pU)
      have hk_qU : Nat.gcd k S ∣ k * qU :=
        Nat.dvd_trans (Nat.gcd_dvd_left k S) (Nat.dvd_mul_right k qU)
      rw [hinv.2] at hS_pU
      exact dvd_of_dvd_add_left_r30 hS_pU hk_qU
  exact Nat.dvd_antisymm h2 h1

private theorem pow_strict_mono_r30 {a b m : Nat} (hm : 1 ≤ m) (hab : a < b) : a ^ m < b ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hab
    | succ m' =>
      have hrec := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_le hrec (Nat.le_of_lt hab) (by omega)

/-- **1c. 正整锥公因子子锥遗传定理（100% 无条件！）**：
    若 `(k, S)` 处于 Hercher 正整锥且 `g ≥ 1` 整除 `a` 与 `b`（等价于 `g ∣ gcd(k, S)`），
    且 `3^S < 2^k`，则约简后的 `(k₀, S₀) = (k/g, S/g)` **仍然精确落入同一 Hercher 正整锥**：
    `k = g * k₀, S = g * S₀, pL + pU ≤ k₀, qL + qU ≤ S₀` 且 `3 ^ S₀ < 2 ^ k₀`！ -/
theorem farey_cone_common_divisor_subcone {pL qL pU qU a b k S g : Nat}
    (hb : FareyBracket pL qL pU qU) (ha : 1 ≤ a) (hb1 : 1 ≤ b)
    (hk : k = a * pU + b * pL) (hS : S = a * qU + b * qL)
    (hslope : 3 ^ S < 2 ^ k)
    (hga : g ∣ a) (hgb : g ∣ b) :
    ∃ k₀ S₀ a₀ b₀ : Nat,
      1 ≤ a₀ ∧ 1 ≤ b₀ ∧
      k = g * k₀ ∧ S = g * S₀ ∧
      k₀ = a₀ * pU + b₀ * pL ∧ S₀ = a₀ * qU + b₀ * qL ∧
      pL + pU ≤ k₀ ∧ qL + qU ≤ S₀ ∧ 3 ^ S₀ < 2 ^ k₀ := by
  rcases hga with ⟨a₀, ha₀_eq⟩
  rcases hgb with ⟨b₀, hb₀_eq⟩
  have ha₀_pos : 1 ≤ a₀ := by
    rcases Nat.eq_zero_or_pos a₀ with rfl | hp
    · simp at ha₀_eq; omega
    · exact hp
  have hb₀_pos : 1 ≤ b₀ := by
    rcases Nat.eq_zero_or_pos b₀ with rfl | hp
    · simp at hb₀_eq; omega
    · exact hp
  let k₀ := a₀ * pU + b₀ * pL
  let S₀ := a₀ * qU + b₀ * qL
  have hk_fac : k = g * k₀ := by
    dsimp only [k₀]
    rw [hk, ha₀_eq, hb₀_eq, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
  have hS_fac : S = g * S₀ := by
    dsimp only [S₀]
    rw [hS, ha₀_eq, hb₀_eq, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
  have hk₀_ge : pL + pU ≤ k₀ := by
    have h1 : 1 * pU ≤ a₀ * pU := Nat.mul_le_mul_right pU ha₀_pos
    have h2 : 1 * pL ≤ b₀ * pL := Nat.mul_le_mul_right pL hb₀_pos
    dsimp only [k₀]; omega
  have hS₀_ge : qL + qU ≤ S₀ := by
    have h1 : 1 * qU ≤ a₀ * qU := Nat.mul_le_mul_right qU ha₀_pos
    have h2 : 1 * qL ≤ b₀ * qL := Nat.mul_le_mul_right qL hb₀_pos
    dsimp only [S₀]; omega
  have hslope₀ : 3 ^ S₀ < 2 ^ k₀ := by
    rcases Nat.lt_or_ge (3 ^ S₀) (2 ^ k₀) with hok | hbad
    · exact hok
    · exfalso
      have hpow := Nat.pow_le_pow_left hbad g
      rw [← Nat.pow_mul 2 k₀ g, ← Nat.pow_mul 3 S₀ g,
          Nat.mul_comm k₀ g, Nat.mul_comm S₀ g, ← hk_fac, ← hS_fac] at hpow
      omega
  have _ := hb.hqL
  exact ⟨k₀, S₀, a₀, b₀, ha₀_pos, hb₀_pos, hk_fac, hS_fac, rfl, rfl, hk₀_ge, hS₀_ge, hslope₀⟩

/-! ## 第二节：Hercher 正整锥 × 对径 / 素数分圆 / `{2,3}`-光滑互素分裂与模 8 素因子锁 -/

/-- 辅助：任意 `2 ≤ D` 且奇数且 `D % 8 ≠ 1` 必存在 `p % 8 ≠ 1` 的素因子 `p ∣ D`。 -/
private theorem exists_prime_not_1mod8_r30 :
    ∀ D : Nat, 2 ≤ D → D % 2 = 1 → D % 8 ≠ 1 →
      ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ p % 8 ≠ 1 := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro h2 hodd hmod8
    by_cases hpr : ∀ d, d ∣ D → d = 1 ∨ d = D
    · exact ⟨D, ⟨h2, hpr⟩, Nat.dvd_refl D, hmod8⟩
    · have hex : ∃ d, d ∣ D ∧ d ≠ 1 ∧ d ≠ D := by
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
        have hm : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb2
        omega
      have hb_lt : b < D := by
        have hm : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha2
        omega
      have hab_odd : a % 2 = 1 ∧ b % 2 = 1 := by
        have hm := Nat.mul_mod a b 2
        rw [← hb, hodd] at hm
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
        · rw [ha0, hb0] at hm; simp at hm
        · rw [ha0, hb1] at hm; simp at hm
        · rw [ha1, hb0] at hm; simp at hm
        · exact ⟨ha1, hb1⟩
      by_cases ha8 : a % 8 ≠ 1
      · rcases ih a ha_lt ha2 hab_odd.1 ha8 with ⟨p, hp, hpa, hp8⟩
        exact ⟨p, hp, Nat.dvd_trans hpa ⟨b, hb⟩, hp8⟩
      · have hb8 : b % 8 ≠ 1 := by
          intro hb1
          have ha1' : a % 8 = 1 := by omega
          have hm := Nat.mul_mod a b 8
          rw [← hb, ha1', hb1] at hm
          exact hmod8 hm
        rcases ih b hb_lt hb2 hab_odd.2 hb8 with ⟨p, hp, hpb, hp8⟩
        exact ⟨p, hp, Nat.dvd_trans hpb ⟨a, by rw [hb, Nat.mul_comm]⟩, hp8⟩

private theorem gcd_two_pow_sub_add_pow3 {k₀ S₀ : Nat}
    (hk₀ : 1 ≤ k₀) (hlt : 3 ^ S₀ < 2 ^ k₀) :
    Nat.gcd (2 ^ k₀ - 3 ^ S₀) (2 ^ k₀ + 3 ^ S₀) = 1 := by
  have hg_odd : (2 ^ k₀ - 3 ^ S₀) % 2 = 1 := by
    have h2e : 2 ^ k₀ % 2 = 0 := by
      have hs : k₀ = (k₀ - 1) + 1 := by omega
      rw [hs, Nat.pow_succ]; omega
    have h3o : ∀ m, 3 ^ m % 2 = 1 := by
      intro m; induction m with
      | zero => decide
      | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    have := h3o S₀
    omega
  have hg_dvd_sum : Nat.gcd (2 ^ k₀ - 3 ^ S₀) (2 ^ k₀ + 3 ^ S₀) ∣ 2 * 2 ^ k₀ := by
    have hadd : (2 ^ k₀ - 3 ^ S₀) + (2 ^ k₀ + 3 ^ S₀) = 2 * 2 ^ k₀ := by omega
    rw [← hadd]
    exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hg_odd' : Nat.gcd (2 ^ k₀ - 3 ^ S₀) (2 ^ k₀ + 3 ^ S₀) % 2 = 1 := by
    rcases Nat.gcd_dvd_left (2 ^ k₀ - 3 ^ S₀) (2 ^ k₀ + 3 ^ S₀) with ⟨c, hc⟩
    have hm := Nat.mul_mod (Nat.gcd (2 ^ k₀ - 3 ^ S₀) (2 ^ k₀ + 3 ^ S₀)) c 2
    rw [← hc, hg_odd] at hm
    rcases Nat.mod_two_eq_zero_or_one (Nat.gcd (2 ^ k₀ - 3 ^ S₀) (2 ^ k₀ + 3 ^ S₀)) with h0 | h1
    · rw [h0] at hm; simp at hm
    · exact h1
  have hdvd_pow2 : ∀ (m g : Nat), g % 2 = 1 → g ∣ 2 ^ m → g = 1 := by
    intro m
    induction m with
    | zero =>
      intro g _ hd
      rcases hd with ⟨c, hc⟩
      simp at hc
      cases g with
      | zero => simp at hc
      | succ g' =>
        cases g' with
        | zero => rfl
        | succ g'' =>
          cases c with
          | zero => simp at hc
          | succ c' =>
            have hge2 : 2 * 1 ≤ (g'' + 1 + 1) * (c' + 1) :=
              Nat.mul_le_mul (by omega) (by omega)
            omega
    | succ m ih =>
      intro g hgo hd
      have hcop : ∀ d, d ∣ g → d ∣ 2 → d = 1 := by
        intro d hdg hd2
        rcases hdg with ⟨e, he⟩
        rcases hd2 with ⟨c, hc⟩
        have hm := Nat.mul_mod d e 2
        rw [← he, hgo] at hm
        rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
        · rw [hd0] at hm; simp at hm
        · cases d with
          | zero => simp at hd1
          | succ d' =>
            cases d' with
            | zero => rfl
            | succ d'' =>
              cases c with
              | zero => simp at hc
              | succ c' =>
                have : d'' + 1 + 1 = 2 := by
                  have hle : (d'' + 1 + 1) * 1 ≤ (d'' + 1 + 1) * (c' + 1) :=
                    Nat.mul_le_mul_left _ (by omega)
                  omega
                omega
      have hd' : g ∣ 2 ^ m := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2] at hd
        exact euclid_coprime_dvd hcop hd
      exact ih g hgo hd'
  have hpow : 2 * 2 ^ k₀ = 2 ^ (k₀ + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at hg_dvd_sum
  exact hdvd_pow2 (k₀ + 1) _ hg_odd' hg_dvd_sum

/-- **2a. Hercher 正整锥 × 离散 Borsuk–Ulam 对径分裂耦合定理（100% 无条件、零 Rhin！）**：
    对任意里程碑 `FareyMilestone pL qL pU qU R c`（`1 ≤ c`）与非平凡闭合循环，
    只要 `qU * (c + 1) ≤ 3 * xmin`：
    1. 精确满足正整锥分解与 **`Nat.gcd k S = Nat.gcd a b`**；
    2. 若锥坐标同为偶数（`2 ∣ a ∧ 2 ∣ b`），则半周期 `(k₀, S₀)` 仍落入同一 Hercher 正整锥
       （`pL + pU ≤ k₀`, `R ≤ S₀`, `3^S₀ < 2^k₀`, `5 ≤ 2^k₀ - 3^S₀`, `gcd(2^k₀ - 3^S₀, 2^k₀ + 3^S₀) = 1`），
       并在对径点 `j ≤ k₀` 上自动触发精确整除 `(2^k₀ - 3^S₀) ∣ (C₁ + C₂)` 与
       `(2^k₀ + 3^S₀) ∣ natAbsDiff C₁ C₂`（且半周期本原 `iterT k₀ n ≠ n` 时强制非零下界 `2^k₀ + 3^S₀ ≤ natAbsDiff C₁ C₂`）！ -/
theorem hercher_cone_even_gcd_antipodal_split {pL qL pU qU R c k n xmin : Nat}
    (hm : FareyMilestone pL qL pU qU R c) (hc1 : 1 ≤ c)
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hxm : 2 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n)
    (hthr : qU * (c + 1) ≤ 3 * xmin) :
    ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧
      k = a * pU + b * pL ∧ oddCount k n = a * qU + b * qL ∧
      Nat.gcd k (oddCount k n) = Nat.gcd a b ∧
      (2 ∣ a ∧ 2 ∣ b →
        ∃ k₀ S₀ : Nat,
          k = 2 * k₀ ∧ oddCount k n = 2 * S₀ ∧
          pL + pU ≤ k₀ ∧ R ≤ S₀ ∧ 3 ^ S₀ < 2 ^ k₀ ∧
          5 ≤ 2 ^ k₀ - 3 ^ S₀ ∧
          Nat.gcd (2 ^ k₀ - 3 ^ S₀) (2 ^ k₀ + 3 ^ S₀) = 1 ∧
          (∃ j, j ≤ k₀ ∧
            let x := iterT j n
            let y := iterT k₀ x
            (2 ^ k₀ - 3 ^ S₀) ∣ (correctionTerm k₀ x + correctionTerm k₀ y) ∧
            (2 ^ k₀ + 3 ^ S₀) ∣ natAbsDiff (correctionTerm k₀ x) (correctionTerm k₀ y)) ∧
          (iterT k₀ n ≠ n →
            ∃ j, j ≤ k₀ ∧
              let x := iterT j n
              let y := iterT k₀ x
              2 ^ k₀ + 3 ^ S₀ ≤ natAbsDiff (correctionTerm k₀ x) (correctionTerm k₀ y))) := by
  have hcone := nontrivial_cycle_hercher_positive_cone hm hc1 hcyc hS hxm hmin hthr
  rcases hcone.2.2.1 with ⟨a, b, ha, hb1, hk_eq, hS_eq⟩
  have hgcd := farey_unimodular_cone_gcd_eq hm.bracket hk_eq hS_eq
  refine ⟨a, b, ha, hb1, hk_eq, hS_eq, hgcd, ?_⟩
  rintro ⟨h2a, h2b⟩
  have hslope := cycle_growth_bound hcyc hS
  rcases farey_cone_common_divisor_subcone hm.bracket ha hb1 hk_eq hS_eq hslope h2a h2b with
    ⟨k₀, S₀, _, _, _, _, hk2, hS2, _, _, hk₀_ge, hS₀_ge, hslope₀⟩
  have hR_le : R ≤ S₀ := by rw [← hm.hR]; exact hS₀_ge
  have hqL1 := hm.bracket.hqL
  have hqU1 := hm.bracket.hqU
  have hS₀_ge2 : 2 ≤ S₀ := by omega
  have hS₀_ge1 : 1 ≤ S₀ := by omega
  have hk₀_ge1 : 1 ≤ k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with rfl | hp
    · simp only [Nat.pow_zero] at hslope₀
      have : 3 ^ 1 ≤ 3 ^ S₀ := Nat.pow_le_pow_right (by decide : 0 < 3) hS₀_ge1
      omega
    · exact hp
  have hne21 : ¬ (k₀ = 2 ∧ S₀ = 1) := by omega
  have hd5 := (denom_mod8_and_ge_five hS₀_ge1 hslope₀ hne21).2.1
  have hcop := gcd_two_pow_sub_add_pow3 hk₀_ge1 hslope₀
  have hcyc2 : iterT (2 * k₀) n = n := by rwa [← hk2]
  have hS2' : oddCount (2 * k₀) n = 2 * S₀ := by rwa [← hk2]
  refine ⟨k₀, S₀, hk2, hS2, hk₀_ge, hR_le, hslope₀, hd5, hcop, ?_, ?_⟩
  · obtain ⟨j, hjk, hSx, _⟩ := even_cycle_exists_antipodal_split k₀ S₀ n hcyc2 hS2'
    have heqs := even_cycle_antipodal_equations k₀ S₀ n j hS₀_ge1 hcyc2 hS2' hSx
    dsimp only at heqs
    refine ⟨j, hjk, ⟨_, heqs.2.1.symm⟩, ⟨_, heqs.2.2.symm⟩⟩
  · intro hprim
    obtain ⟨j, hjk, _, _, _, hge_diff, _⟩ :=
      primitive_even_cycle_antipodal_obstruction k₀ S₀ n hS₀_ge1 hcyc2 hS2' hprim
    exact ⟨j, hjk, hge_diff⟩

/-- **2b. Hercher 正整锥 × 普遍素数分圆 LTE 互素分裂耦合定理（100% 无条件、零 Rhin！）**：
    对一切素数 `q` 满足 `q ∣ k ∧ q ∣ oddCount k n`（等价于 `q ∣ gcd(a, b)`），
    在正整锥子尺度 `(k₀, S₀)`（`pL + pU ≤ k₀`, `R ≤ S₀`）上自动触发 Module 18 普遍素数分圆分裂：
    `D₀ * Φ = 2^k - 3^S`、`5 ≤ D₀`，且按 `q ∣ D₀` 与否精确互素分裂！ -/
theorem hercher_cone_prime_gcd_cyclotomic_split {pL qL pU qU R c k n xmin q : Nat}
    (hm : FareyMilestone pL qL pU qU R c) (hc1 : 1 ≤ c) (hq : IsPrimeNat q)
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hxm : 2 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n)
    (hthr : qU * (c + 1) ≤ 3 * xmin)
    (hqk : q ∣ k) (hqS : q ∣ oddCount k n) :
    ∃ k₀ S₀ : Nat,
      k = q * k₀ ∧ oddCount k n = q * S₀ ∧
      pL + pU ≤ k₀ ∧ R ≤ S₀ ∧ 3 ^ S₀ < 2 ^ k₀ ∧
      let D₀ := 2 ^ k₀ - 3 ^ S₀
      let Φ := geomSum (2 ^ k₀) (3 ^ S₀) q
      D₀ * Φ = 2 ^ k - 3 ^ oddCount k n ∧
      5 ≤ D₀ ∧
      (¬ (q ∣ D₀) → ∀ d, d ∣ D₀ → d ∣ Φ → d = 1) ∧
      (q ∣ D₀ →
        5 ≤ q ∧ q ∣ Φ ∧ ¬ (q ∣ (Φ / q)) ∧
        (∀ d, d ∣ D₀ → d ∣ (Φ / q) → d = 1) ∧
        (D₀ * q) * (Φ / q) = 2 ^ k - 3 ^ oddCount k n) := by
  have hcone := nontrivial_cycle_hercher_positive_cone hm hc1 hcyc hS hxm hmin hthr
  rcases hcone.2.2.1 with ⟨a, b, ha, hb1, hk_eq, hS_eq⟩
  have hgcd := farey_unimodular_cone_gcd_eq hm.bracket hk_eq hS_eq
  have hqg : q ∣ Nat.gcd a b := by
    rw [← hgcd]; exact Nat.dvd_gcd hqk hqS
  have hqa : q ∣ a := Nat.dvd_trans hqg (Nat.gcd_dvd_left a b)
  have hqb : q ∣ b := Nat.dvd_trans hqg (Nat.gcd_dvd_right a b)
  have hslope := cycle_growth_bound hcyc hS
  rcases farey_cone_common_divisor_subcone hm.bracket ha hb1 hk_eq hS_eq hslope hqa hqb with
    ⟨k₀, S₀, _, _, _, _, hkq, hSq, _, _, hk₀_ge, hS₀_ge, hslope₀⟩
  have hR_le : R ≤ S₀ := by rw [← hm.hR]; exact hS₀_ge
  have hqL1 := hm.bracket.hqL
  have hqU1 := hm.bracket.hqU
  have hS₀_ge2 : 2 ≤ S₀ := by omega
  have hS₀_ge1 : 1 ≤ S₀ := by omega
  have hk₀_ge1 : 1 ≤ k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with rfl | hp
    · simp only [Nat.pow_zero] at hslope₀
      have : 3 ^ 1 ≤ 3 ^ S₀ := Nat.pow_le_pow_right (by decide : 0 < 3) hS₀_ge1
      omega
    · exact hp
  have hd5 := (denom_mod8_and_ge_five hS₀_ge1 hslope₀ (by omega)).2.1
  have hmul_sub : (2 ^ k₀ - 3 ^ S₀) * geomSum (2 ^ k₀) (3 ^ S₀) q = 2 ^ k - 3 ^ oddCount k n := by
    have hgs := geomSum_mul_sub (2 ^ k₀) (3 ^ S₀) (Nat.le_of_lt hslope₀) q
    rw [← Nat.pow_mul 2 k₀ q, ← Nat.pow_mul 3 S₀ q,
        Nat.mul_comm k₀ q, Nat.mul_comm S₀ q, ← hkq, ← hSq] at hgs
    exact hgs
  have hsplit := prime_cyclotomic_coprime_split hq hk₀_ge1 hS₀_ge1 hslope₀
  dsimp only at hsplit
  refine ⟨k₀, S₀, hkq, hSq, hk₀_ge, hR_le, hslope₀, hmul_sub, hd5, hsplit.1, ?_⟩
  intro hqD
  rcases hsplit.2 hqD with ⟨hq5, hqPhi, hnq, hcop, hfac⟩
  rw [← hkq, ← hSq] at hfac
  exact ⟨hq5, hqPhi, hnq, hcop, hfac⟩

/-- **2c. Hercher 正整锥 × `{2, 3}`-光滑公因子无条件互素分裂定理（100% 无条件、零例外素数！）**：
    对一切 `{2, 3}`-光滑公因子 `g = 2^u * 3^v` 满足 `g ∣ k ∧ g ∣ oddCount k n`，
    正整锥子尺度分母 `D₀ = 2^k₀ - 3^S₀` 与分圆商 `Φ = geomSum (2^k₀) (3^S₀) g` **无条件互素**！ -/
theorem hercher_cone_smooth23_gcd_coprime_split {pL qL pU qU R c k n xmin u v : Nat}
    (hm : FareyMilestone pL qL pU qU R c) (hc1 : 1 ≤ c)
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hxm : 2 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n)
    (hthr : qU * (c + 1) ≤ 3 * xmin)
    (hgk : 2 ^ u * 3 ^ v ∣ k) (hgS : 2 ^ u * 3 ^ v ∣ oddCount k n) :
    ∃ k₀ S₀ : Nat,
      k = (2 ^ u * 3 ^ v) * k₀ ∧ oddCount k n = (2 ^ u * 3 ^ v) * S₀ ∧
      pL + pU ≤ k₀ ∧ R ≤ S₀ ∧ 3 ^ S₀ < 2 ^ k₀ ∧
      (2 ^ k₀ - 3 ^ S₀) * geomSum (2 ^ k₀) (3 ^ S₀) (2 ^ u * 3 ^ v) =
        2 ^ k - 3 ^ oddCount k n ∧
      (∀ d, d ∣ (2 ^ k₀ - 3 ^ S₀) → d ∣ geomSum (2 ^ k₀) (3 ^ S₀) (2 ^ u * 3 ^ v) → d = 1) := by
  have hcone := nontrivial_cycle_hercher_positive_cone hm hc1 hcyc hS hxm hmin hthr
  rcases hcone.2.2.1 with ⟨a, b, ha, hb1, hk_eq, hS_eq⟩
  have hgcd := farey_unimodular_cone_gcd_eq hm.bracket hk_eq hS_eq
  have hgg : 2 ^ u * 3 ^ v ∣ Nat.gcd a b := by
    rw [← hgcd]; exact Nat.dvd_gcd hgk hgS
  have hga : 2 ^ u * 3 ^ v ∣ a := Nat.dvd_trans hgg (Nat.gcd_dvd_left a b)
  have hgb : 2 ^ u * 3 ^ v ∣ b := Nat.dvd_trans hgg (Nat.gcd_dvd_right a b)
  have hslope := cycle_growth_bound hcyc hS
  rcases farey_cone_common_divisor_subcone hm.bracket ha hb1 hk_eq hS_eq hslope hga hgb with
    ⟨k₀, S₀, _, _, _, _, hkg, hSg, _, _, hk₀_ge, hS₀_ge, hslope₀⟩
  have hR_le : R ≤ S₀ := by rw [← hm.hR]; exact hS₀_ge
  have hqL1 := hm.bracket.hqL
  have hS₀_ge1 : 1 ≤ S₀ := by omega
  have hk₀_ge1 : 1 ≤ k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with rfl | hp
    · simp only [Nat.pow_zero] at hslope₀
      have : 3 ^ 1 ≤ 3 ^ S₀ := Nat.pow_le_pow_right (by decide : 0 < 3) hS₀_ge1
      omega
    · exact hp
  have hmul_sub :
      (2 ^ k₀ - 3 ^ S₀) * geomSum (2 ^ k₀) (3 ^ S₀) (2 ^ u * 3 ^ v) =
        2 ^ k - 3 ^ oddCount k n := by
    have hgs := geomSum_mul_sub (2 ^ k₀) (3 ^ S₀) (Nat.le_of_lt hslope₀) (2 ^ u * 3 ^ v)
    rw [← Nat.pow_mul 2 k₀ (2 ^ u * 3 ^ v), ← Nat.pow_mul 3 S₀ (2 ^ u * 3 ^ v),
        Nat.mul_comm k₀ (2 ^ u * 3 ^ v), Nat.mul_comm S₀ (2 ^ u * 3 ^ v), ← hkg, ← hSg] at hgs
    exact hgs
  exact ⟨k₀, S₀, hkg, hSg, hk₀_ge, hR_le, hslope₀, hmul_sub,
    fun d hd1 hd2 => smooth23_cyclotomic_coprime hk₀_ge1 hS₀_ge1 hslope₀ hd1 hd2⟩

private theorem cone_denom_mod8_and_prime {k S : Nat}
    (hS : 1 ≤ S) (hslope : 3 ^ S < 2 ^ k) (hk3 : 3 ≤ k) :
    (2 ^ k - 3 ^ S) % 8 = (if S % 2 = 0 then 7 else 5) ∧
    ∃ p : Nat, IsPrimeNat p ∧ p ∣ (2 ^ k - 3 ^ S) ∧ p % 8 ≠ 1 := by
  have hkne : ¬ (k = 2 ∧ S = 1) := fun h => by have := h.1; omega
  have hD := denom_mod8_and_ge_five hS hslope hkne
  have hD_odd : (2 ^ k - 3 ^ S) % 2 = 1 := by
    have h8 := hD.2.2
    by_cases hpar : S % 2 = 0
    · rw [if_pos hpar] at h8; omega
    · rw [if_neg hpar] at h8; omega
  have hD_ne1 : (2 ^ k - 3 ^ S) % 8 ≠ 1 := by
    have h8 := hD.2.2
    by_cases hpar : S % 2 = 0
    · rw [if_pos hpar] at h8; omega
    · rw [if_neg hpar] at h8; omega
  exact ⟨hD.2.2, exists_prime_not_1mod8_r30 (2 ^ k - 3 ^ S) (by have := hD.2.1; omega) hD_odd hD_ne1⟩

private theorem lin_comb_mod2_odd_even {a b p q : Nat} (hp : p % 2 = 1) (hq : q % 2 = 0) :
    (a * p + b * q) % 2 = a % 2 := by
  rw [Nat.add_mod, Nat.mul_mod a p, Nat.mul_mod b q, hp, hq]
  omega

private theorem lin_comb_mod2_even_odd {a b p q : Nat} (hp : p % 2 = 0) (hq : q % 2 = 1) :
    (a * p + b * q) % 2 = b % 2 := by
  rw [Nat.add_mod, Nat.mul_mod a p, Nat.mul_mod b q, hp, hq]
  omega

private theorem lin_comb_mod2_odd_odd {a b p q : Nat} (hp : p % 2 = 1) (hq : q % 2 = 1) :
    (a * p + b * q) % 2 = (a + b) % 2 := by
  rw [Nat.add_mod, Nat.mul_mod a p, Nat.mul_mod b q, hp, hq]
  omega

/-- **2d. 旗舰定理：三大 Hercher 里程碑（`94`, `17M` Eliahou 1993 `< 2^40`, `987M` `< 2^61`）
    正整锥坐标奇偶性 → 分母模 8 锁死与 `p % 8 ≠ 1` 素因子障碍（100% 无条件、零 Rhin！）**：
    对一切非平凡闭合循环（`D = 2^k - 3^S`）：
    1. `1,203 ≤ xmin`（`94` 里程碑）：`k % 2 = a % 2`、`S % 2 = (a + b) % 2`，
       `D % 8 = if (a + b) % 2 = 0 then 7 else 5`，且 `∃ p, IsPrimeNat p ∧ p ∣ D ∧ p % 8 ≠ 1`；
    2. `984,572,891,246 ≤ xmin`（`17M` Eliahou 1993 `< 2^40`）：`k % 2 = b % 2`、`S % 2 = (a + b) % 2`，
       `D % 8 = if (a + b) % 2 = 0 then 7 else 5`，且 `∃ p, IsPrimeNat p ∧ p ∣ D ∧ p % 8 ≠ 1`；
    3. **`1,252,079,937,961,456,250 ≤ xmin`（`987M` 近十亿步 `< 2^61`）**：
       **`S % 2 = a % 2`**（完全由单锥坐标 `a` 决定！）、`k % 2 = (a + b) % 2`、
       **`D % 8 = if a % 2 = 0 then 7 else 5`**，且 `∃ p, IsPrimeNat p ∧ p ∣ D ∧ p % 8 ≠ 1`！ -/
theorem hercher_cone_parity_mod8_obstruction_94_17M_987M {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hmin : ∀ j < k, xmin ≤ iterT j n) :
    let D := 2 ^ k - 3 ^ oddCount k n
    (1203 ≤ xmin →
      ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 65 + b * 84 ∧ oddCount k n = a * 41 + b * 53 ∧
        k % 2 = a % 2 ∧ oddCount k n % 2 = (a + b) % 2 ∧
        D % 8 = (if (a + b) % 2 = 0 then 7 else 5) ∧
        ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ p % 8 ≠ 1) ∧
    (984572891246 ≤ xmin →
      ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 301994 + b * 16785921 ∧ oddCount k n = a * 190537 + b * 10590737 ∧
        k % 2 = b % 2 ∧ oddCount k n % 2 = (a + b) % 2 ∧
        D % 8 = (if (a + b) % 2 = 0 then 7 else 5) ∧
        ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ p % 8 ≠ 1) ∧
    (1252079937961456250 ≤ xmin →
      ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 630138897 + b * 357638239 ∧ oddCount k n = a * 397573379 + b * 225644606 ∧
        k % 2 = (a + b) % 2 ∧ oddCount k n % 2 = a % 2 ∧
        D % 8 = (if a % 2 = 0 then 7 else 5) ∧
        ∃ p : Nat, IsPrimeNat p ∧ p ∣ D ∧ p % 8 ≠ 1) := by
  intro D
  have hslope := cycle_growth_bound hcyc hS
  refine ⟨?_, ?_, ?_⟩
  · intro h1203
    have hc := cycle_hercher_cone_94 hcyc hS h1203 hmin
    rcases hc.2.2.1 with ⟨a, b, ha, hb, hk_eq, hS_eq⟩
    have hD := cone_denom_mod8_and_prime hS hslope (Nat.le_trans (by decide : 3 ≤ 149) hc.2.2.2.2)
    have hkp : k % 2 = a % 2 := by rw [hk_eq]; exact lin_comb_mod2_odd_even (by decide) (by decide)
    have hSp : oddCount k n % 2 = (a + b) % 2 := by rw [hS_eq]; exact lin_comb_mod2_odd_odd (by decide) (by decide)
    have hD_mod : D % 8 = (if (a + b) % 2 = 0 then 7 else 5) := by rw [← hSp]; exact hD.1
    exact ⟨a, b, ha, hb, hk_eq, hS_eq, hkp, hSp, hD_mod, hD.2⟩
  · intro h17M
    have hc := eliahou_1993_exact_positive_cone_2pow40 hcyc hS h17M hmin
    rcases hc.2.2.1 with ⟨a, b, ha, hb, hk_eq, hS_eq⟩
    have hD := cone_denom_mod8_and_prime hS hslope (Nat.le_trans (by decide : 3 ≤ 17087915) hc.2.2.2.2)
    have hkp : k % 2 = b % 2 := by rw [hk_eq]; exact lin_comb_mod2_even_odd (by decide) (by decide)
    have hSp : oddCount k n % 2 = (a + b) % 2 := by rw [hS_eq]; exact lin_comb_mod2_odd_odd (by decide) (by decide)
    have hD_mod : D % 8 = (if (a + b) % 2 = 0 then 7 else 5) := by rw [← hSp]; exact hD.1
    exact ⟨a, b, ha, hb, hk_eq, hS_eq, hkp, hSp, hD_mod, hD.2⟩
  · intro h987M
    have hc := cycle_hercher_cone_987M hcyc hS h987M hmin
    rcases hc.2.2.1 with ⟨a, b, ha, hb, hk_eq, hS_eq⟩
    have hD := cone_denom_mod8_and_prime hS hslope (Nat.le_trans (by decide : 3 ≤ 987777136) hc.2.2.2.2)
    have hkp : k % 2 = (a + b) % 2 := by rw [hk_eq]; exact lin_comb_mod2_odd_odd (by decide) (by decide)
    have hSp : oddCount k n % 2 = a % 2 := by rw [hS_eq]; exact lin_comb_mod2_odd_even (by decide) (by decide)
    have hD_mod : D % 8 = (if a % 2 = 0 then 7 else 5) := by rw [← hSp]; exact hD.1
    exact ⟨a, b, ha, hb, hk_eq, hS_eq, hkp, hSp, hD_mod, hD.2⟩

/-! ## 第三节：零 `hsim` Rhin 1987 `A + 1 = 15` 幂律主定理与 25.8 倍锐化 `65/41` 常数 -/

/-- **3a. 零 `hsim` 非平凡循环奇数步 `A + 1 = 15` 幂律主定理（显式 Rhin 1987！）**：
    彻底消除 Module 34 `simple_cycle_oddCount_power_law_of_log23` 的简单循环限制 `hsim`，
    对**一切**非平凡闭合循环（`2 ≤ xmin`）直接证出：
      **`2 * xmin < C₁ * (2 * oddCount k n) ^ (A + 1)`**！ -/
theorem nontrivial_cycle_oddCount_power_law_zero_hsim_of_log23 {A C₁ k n xmin : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (hA : 1 ≤ A)
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hxm : 2 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    2 * xmin < C₁ * (2 * oddCount k n) ^ (A + 1) := by
  have hk_pos : 1 ≤ k := by
    cases k with
    | zero => simp [oddCount] at hS
    | succ _ => omega
  have hn1 : 1 ≤ n := by
    have := hmin 0 hk_pos
    simpa [iterT] using (by omega : 1 ≤ iterT 0 n)
  have hslope := cycle_growth_bound hcyc hS
  have hstrict : 2 ^ k * xmin ^ oddCount k n < (3 * xmin + 1) ^ oddCount k n :=
    trajectory_min_growth_strict_of_paradoxical_or_nontrivial_cycle
      (by omega) hn1 hmin (Or.inr ⟨by rw [hcyc]; exact Nat.le_refl n, hxm, hS⟩)
  have hpow := (strict_growth_rhin_power_law hlog hA hS hslope hxm hstrict).1
  have hk_le : k ≤ 2 * oddCount k n := cycle_k_le_two_mul_oddCount hn1 hcyc
  have hC1 : 1 ≤ C₁ := hlog.1
  rcases hpow with hmain | hbigS
  · have h1 : k ^ A ≤ (2 * oddCount k n) ^ A := Nat.pow_le_pow_left hk_le A
    have h2 : C₁ * k ^ A * oddCount k n ≤ C₁ * (2 * oddCount k n) ^ A * (2 * oddCount k n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C₁ h1) (by omega)
    have h3 : C₁ * (2 * oddCount k n) ^ A * (2 * oddCount k n) =
        C₁ * (2 * oddCount k n) ^ (A + 1) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [h3] at h2
    exact Nat.lt_of_lt_of_le hmain h2
  · have h2S_ge4 : 4 ≤ 2 * oddCount k n := by omega
    have hpow2 : (2 * oddCount k n) * (2 * oddCount k n) ≤ (2 * oddCount k n) ^ (A + 1) := by
      have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2 * oddCount k n) (by omega : 2 ≤ A + 1)
      simpa [Nat.pow_two] using hp
    have h4 : 4 * (2 * oddCount k n) ≤ (2 * oddCount k n) * (2 * oddCount k n) :=
      Nat.mul_le_mul_right _ h2S_ge4
    have hC := Nat.le_mul_of_pos_left ((2 * oddCount k n) ^ (A + 1)) hC1
    omega

/-- **3b. 旗舰锐化：零 `hsim` 正整锥 `65/41` 斜率 25.8 倍常数锐化 `A + 1 = 15` 幂律**：
    对一切 `1,203 ≤ xmin` 的非平凡闭合循环（零 `hsim`！），用 Hercher 正整锥上斜率 `41 * k < 65 * S`
    替代粗糙的 `k ≤ 2 * S`，在显式 Rhin 1987（`A = 14`）下将常数收紧 **`(82/65)^14 ≈ 25.8` 倍**：
      **`2 * 41 ^ A * xmin < C₁ * 65 ^ A * (oddCount k n) ^ (A + 1)`**！ -/
theorem nontrivial_cycle_oddCount_power_law_sharp_cone_of_log23 {A C₁ k n xmin : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (hA : 1 ≤ A)
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (h1203 : 1203 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    2 * 41 ^ A * xmin < C₁ * 65 ^ A * (oddCount k n) ^ (A + 1) := by
  have hk_pos : 1 ≤ k := by
    cases k with
    | zero => simp [oddCount] at hS
    | succ _ => omega
  have hn1 : 1 ≤ n := by
    have := hmin 0 hk_pos
    simpa [iterT] using (by omega : 1 ≤ iterT 0 n)
  have hslope := cycle_growth_bound hcyc hS
  have hstrict : 2 ^ k * xmin ^ oddCount k n < (3 * xmin + 1) ^ oddCount k n :=
    trajectory_min_growth_strict_of_paradoxical_or_nontrivial_cycle
      (by omega) hn1 hmin (Or.inr ⟨by rw [hcyc]; exact Nat.le_refl n, by omega, hS⟩)
  have hpow := (strict_growth_rhin_power_law hlog hA hS hslope (by omega) hstrict).1
  have hcone := cycle_hercher_cone_94 hcyc hS h1203 hmin
  have h41k : k * 41 < oddCount k n * 65 := hcone.2.1
  have hC1 : 1 ≤ C₁ := hlog.1
  rcases hpow with hmain | hbigS
  · have hmul : 41 ^ A * (2 * xmin) < 41 ^ A * (C₁ * k ^ A * oddCount k n) :=
      Nat.mul_lt_mul_of_pos_left hmain (Nat.pow_pos (by decide))
    have h41_pow : (k * 41) ^ A ≤ (oddCount k n * 65) ^ A :=
      Nat.pow_le_pow_left (Nat.le_of_lt h41k) A
    rw [Nat.mul_pow k 41 A, Nat.mul_pow (oddCount k n) 65 A] at h41_pow
    have hL : 41 ^ A * (2 * xmin) = 2 * 41 ^ A * xmin := by ac_rfl
    have hR1 : 41 ^ A * (C₁ * k ^ A * oddCount k n) = C₁ * (k ^ A * 41 ^ A) * oddCount k n := by ac_rfl
    have hR2 : C₁ * (k ^ A * 41 ^ A) * oddCount k n ≤
        C₁ * ((oddCount k n) ^ A * 65 ^ A) * oddCount k n :=
      Nat.mul_le_mul_right (oddCount k n) (Nat.mul_le_mul_left C₁ h41_pow)
    have hR3 : C₁ * ((oddCount k n) ^ A * 65 ^ A) * oddCount k n =
        C₁ * 65 ^ A * (oddCount k n) ^ (A + 1) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hL, hR1] at hmul
    rw [hR3] at hR2
    exact Nat.lt_of_lt_of_le hmul hR2
  · have h41_le_65 : 41 ^ A ≤ 65 ^ A := Nat.pow_le_pow_left (by decide : 41 ≤ 65) A
    have hS2 : 2 ≤ oddCount k n := by omega
    have hpow2 : 2 * oddCount k n < (oddCount k n) ^ (A + 1) := by
      have hp := Nat.pow_le_pow_right (by omega : 1 ≤ oddCount k n) (by omega : 2 ≤ A + 1)
      have hsq : (oddCount k n) ^ 2 = oddCount k n * oddCount k n := Nat.pow_two _
      rw [hsq] at hp
      have h3 : 3 * oddCount k n ≤ oddCount k n * oddCount k n :=
        Nat.mul_le_mul_right _ (by omega : 3 ≤ oddCount k n)
      omega
    have h1 : 2 * 41 ^ A * xmin ≤ 41 ^ A * (2 * oddCount k n) := by
      have hm := Nat.mul_le_mul_left (41 ^ A) (by omega : 2 * xmin ≤ 2 * oddCount k n)
      have hL : 41 ^ A * (2 * xmin) = 2 * 41 ^ A * xmin := by ac_rfl
      rwa [hL] at hm
    have h2 : 41 ^ A * (2 * oddCount k n) < 41 ^ A * (oddCount k n) ^ (A + 1) :=
      Nat.mul_lt_mul_of_pos_left hpow2 (Nat.pow_pos (by decide))
    have h3 : 41 ^ A * (oddCount k n) ^ (A + 1) ≤ 65 ^ A * (oddCount k n) ^ (A + 1) :=
      Nat.mul_le_mul_right _ h41_le_65
    have h4 : 65 ^ A * (oddCount k n) ^ (A + 1) ≤ C₁ * (65 ^ A * (oddCount k n) ^ (A + 1)) :=
      Nat.le_mul_of_pos_left _ hC1
    have h5 : C₁ * (65 ^ A * (oddCount k n) ^ (A + 1)) =
        C₁ * 65 ^ A * (oddCount k n) ^ (A + 1) := by ac_rfl
    omega

/-- **3c. P4 多块反常上升段 Rhin `A + 1 = 15` 幂律主定理**：
    对一切反常上升段 `IsParadoxicalSegment k n`（`2 ≤ xmin`, `∀ j < k, xmin ≤ iterT j n`），
    在显式 Rhin 1987 下直接成立 **`2 * xmin < C₁ * k ^ (A + 1)`**！ -/
theorem paradoxical_segment_power_law_of_log23 {A C₁ k n xmin : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (hA : 1 ≤ A)
    (hpar : IsParadoxicalSegment k n) (hxm : 2 ≤ xmin)
    (hmin : ∀ j < k, xmin ≤ iterT j n) :
    2 * xmin < C₁ * k ^ (A + 1) := by
  have hk_pos : 1 ≤ k := by
    cases k with
    | zero => simp [IsParadoxicalSegment, oddCount] at hpar
    | succ _ => omega
  have hn1 : 1 ≤ n := by
    have := hmin 0 hk_pos
    simpa [iterT] using (by omega : 1 ≤ iterT 0 n)
  have hstrict : 2 ^ k * xmin ^ oddCount k n < (3 * xmin + 1) ^ oddCount k n :=
    trajectory_min_growth_strict_of_paradoxical_or_nontrivial_cycle
      (by omega) hn1 hmin (Or.inl hpar.2.2)
  have hSk : oddCount k n ≤ k := by
    have haux : ∀ m : Nat, oddCount m n ≤ m := by
      intro m
      induction m with
      | zero => simp [oddCount]
      | succ m ih => simp only [oddCount, parity]; omega
    exact haux k
  exact (strict_growth_rhin_power_law hlog hA hpar.1 hpar.2.1 hxm hstrict).2 hSk

/-! ## 第四节：多块循环谷-峰前缀必然扩张 & 后缀必然收缩刚性定理 -/

private theorem odd_run_oddCount_exact :
    ∀ (r n u : Nat), 1 ≤ u → n + 1 = 2 ^ r * u → oddCount r n = r := by
  intro r
  induction r with
  | zero => intro _ _ _ _; simp [oddCount]
  | succ r ih =>
    intro n u hu h
    have hpow : 2 ^ (r + 1) * u = 2 * (2 ^ r * u) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc]
    rw [hpow] at h
    have h2pos : 1 ≤ 2 ^ r * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    have hodd_n : n % 2 = 1 := by omega
    have hstep := T_add_one_of_two_mul h
    have hnext : T n + 1 = 2 ^ r * (3 * u) := by
      rw [hstep, Nat.mul_comm 3 (2 ^ r * u), Nat.mul_assoc, Nat.mul_comm u 3]
    have hrec := ih (T n) (3 * u) (by omega) hnext
    have hsplit : oddCount (1 + r) n = oddCount 1 n + oddCount r (iterT 1 n) :=
      oddCount_add 1 r n
    have h1r : r + 1 = 1 + r := by omega
    have ho1 : oddCount 1 n = 1 := by simp [oddCount, parity, iterT, hodd_n]
    have hi1 : iterT 1 n = T n := rfl
    rw [h1r, hsplit, ho1, hi1, hrec]

private theorem even_run_oddCount_exact :
    ∀ (e x y : Nat), x = 2 ^ e * y → oddCount e x = 0 := by
  intro e
  induction e with
  | zero => intro _ _ _; simp [oddCount]
  | succ e ih =>
    intro x y h
    have hpow : 2 ^ (e + 1) * y = 2 * (2 ^ e * y) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    rw [hpow] at h
    have hev : x % 2 = 0 := by omega
    have hT : T x = 2 ^ e * y := by rw [h, T_even]
    have hrec := ih (T x) y hT
    have hsplit : oddCount (1 + e) x = oddCount 1 x + oddCount e (iterT 1 x) :=
      oddCount_add 1 e x
    have h1e : e + 1 = 1 + e := by omega
    have ho1 : oddCount 1 x = 0 := by simp [oddCount, parity, iterT, hev]
    have hi1 : iterT 1 x = T x := rfl
    rw [h1e, hsplit, ho1, hi1, hrec]

private theorem single_block_iterT_and_oddCount {r e r' u u' : Nat}
    (hu : 1 ≤ u) (hu' : 1 ≤ u')
    (htr : 2 ^ (e + r') * u' + 1 = 3 ^ r * u + 2 ^ e) :
    iterT (r + e) (2 ^ r * u - 1) = 2 ^ r' * u' - 1 ∧
    oddCount (r + e) (2 ^ r * u - 1) = r := by
  have hpos1 : 1 ≤ 2 ^ r * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have hpos2 : 1 ≤ 2 ^ r' * u' := Nat.mul_pos (Nat.pow_pos (by decide)) hu'
  have hx1 : (2 ^ r * u - 1) + 1 = 2 ^ r * u := by omega
  have hodd_end := odd_run_exact r hu hx1
  have hodd_cnt := odd_run_oddCount_exact r (2 ^ r * u - 1) u hu hx1
  have heven_eq : iterT r (2 ^ r * u - 1) = 2 ^ e * (2 ^ r' * u' - 1) := by
    have h1 : 2 ^ (e + r') * u' = 2 ^ e * (2 ^ r' * u') := by
      rw [Nat.pow_add, Nat.mul_assoc]
    have h2 : 2 ^ e * (2 ^ r' * u' - 1) + 2 ^ e = 2 ^ e * (2 ^ r' * u') := by
      rw [← Nat.mul_add_one]; congr 1; omega
    omega
  have hev_end := even_run_exact e heven_eq
  have hev_cnt := even_run_oddCount_exact e (iterT r (2 ^ r * u - 1)) (2 ^ r' * u' - 1) heven_eq
  constructor
  · rw [iterT_add, hev_end]
  · rw [oddCount_add, hodd_cnt, hev_cnt, Nat.add_zero]

/-- **4a. 合法块链精确步数与奇数步一致性主引理**：
    对一切合法块链 `ValidChain (b0 :: bs) r_end u_end`（参数全正），精确成立：
      `iterT (sumRE (b0 :: bs)) (blockX b0) = 2 ^ r_end * u_end - 1`
    且 **`oddCount (sumRE (b0 :: bs)) (blockX b0) = sumR (b0 :: bs)`**！ -/
theorem validChain_iterT_and_oddCount :
    ∀ (bs : List Block) (b0 : Block) (r_end u_end : Nat),
      ValidChain (b0 :: bs) r_end u_end →
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      1 ≤ r_end → 1 ≤ u_end →
      iterT (sumRE (b0 :: bs)) (blockX b0) = 2 ^ r_end * u_end - 1 ∧
      oddCount (sumRE (b0 :: bs)) (blockX b0) = sumR (b0 :: bs) := by
  intro bs
  induction bs with
  | nil =>
    intro b0 r_end u_end hvc hall _ hu_end
    rcases hvc with ⟨_, htr⟩
    have hb0 := hall b0 (List.mem_cons_self _ _)
    simp only [sumRE, sumR, Nat.add_zero]
    exact single_block_iterT_and_oddCount hb0.2.2 hu_end htr
  | cons b1 tail ih =>
    intro b0 r_end u_end hvc hall hr_end hu_end
    rcases hvc with ⟨_, htr, hrest⟩
    have hb0 := hall b0 (List.mem_cons_self _ _)
    have hb1 := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
    have hstep := single_block_iterT_and_oddCount hb0.2.2 hb1.2.2 htr
    have hrec := ih b1 r_end u_end hrest
      (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hr_end hu_end
    have hRE : sumRE (b0 :: b1 :: tail) = (b0.r + b0.e) + sumRE (b1 :: tail) := rfl
    have hR : sumR (b0 :: b1 :: tail) = b0.r + sumR (b1 :: tail) := rfl
    rw [hRE, hR]
    refine ⟨?_, ?_⟩
    · dsimp only [blockX] at hrec ⊢
      rw [iterT_add, hstep.1]; exact hrec.1
    · dsimp only [blockX] at hrec ⊢
      rw [oddCount_add, hstep.2, hstep.1, hrec.2]

/-- **4b. 合法块链前后缀精确拆解引理**：
    若 `ValidChain (pref ++ b1 :: stail) r_end u_end` 且 `pref = b0 :: ptail`，
    则前缀 `pref` 恰连至 `(b1.r, b1.u)`，且 `sumRE`、`sumR` 精确可加！ -/
theorem validChain_append_split :
    ∀ (ptail : List Block) (b0 b1 : Block) (stail : List Block) (r_end u_end : Nat),
      ValidChain ((b0 :: ptail) ++ (b1 :: stail)) r_end u_end →
      ValidChain (b0 :: ptail) b1.r b1.u ∧
      ValidChain (b1 :: stail) r_end u_end ∧
      sumRE ((b0 :: ptail) ++ (b1 :: stail)) = sumRE (b0 :: ptail) + sumRE (b1 :: stail) ∧
      sumR ((b0 :: ptail) ++ (b1 :: stail)) = sumR (b0 :: ptail) + sumR (b1 :: stail) := by
  intro ptail
  induction ptail with
  | nil =>
    intro b0 b1 stail r_end u_end hvc
    simp only [List.cons_append, List.nil_append] at hvc ⊢
    rcases hvc with ⟨hr0, htr, hrest⟩
    refine ⟨⟨hr0, htr⟩, hrest, ?_, ?_⟩
    · simp [sumRE]
    · simp [sumR]
  | cons p1 prest ih =>
    intro b0 b1 stail r_end u_end hvc
    simp only [List.cons_append] at hvc ⊢
    rcases hvc with ⟨hr0, htr, hrest⟩
    rcases ih p1 b1 stail r_end u_end hrest with ⟨hpref, hsuff, hRE, hR⟩
    refine ⟨⟨hr0, htr, hpref⟩, hsuff, ?_, ?_⟩
    · change b0.r + b0.e + sumRE ((p1 :: prest) ++ (b1 :: stail)) =
        (b0.r + b0.e + sumRE (p1 :: prest)) + sumRE (b1 :: stail)
      rw [hRE]; omega
    · change b0.r + sumR ((p1 :: prest) ++ (b1 :: stail)) =
        (b0.r + sumR (p1 :: prest)) + sumR (b1 :: stail)
      rw [hR]; omega

/-- **4c. 步级循环前缀必扩张 / 落入 Hercher 正整锥二分定理（100% 无条件、零 Rhin！）**：
    对旋转至极小值 `iterT 0 n = xmin` 的任意非平凡闭合循环与里程碑 `FareyMilestone pL qL pU qU R c`：
    1. 一切步数 `1 ≤ j < pL + pU` 的前缀必**严格净扩张**：`2 ^ j < 3 ^ oddCount j n`；
    2. 一旦在某步 `j ≥ 1` 发生净收缩 `3 ^ oddCount j n < 2 ^ j`，`(j, oddCount j n)` 必已落入完整 Hercher 正整锥！ -/
theorem cycle_prefix_expander_or_hercher_cone {pL qL pU qU R c k n xmin j : Nat}
    (hm : FareyMilestone pL qL pU qU R c) (hc1 : 1 ≤ c)
    (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hstart : n = xmin) (hxm : 2 ≤ xmin)
    (hmin : ∀ t < k, xmin ≤ iterT t n)
    (hthr : qU * (c + 1) ≤ 3 * xmin) (hj : 1 ≤ j) :
    (j < pL + pU → 2 ^ j < 3 ^ oddCount j n) ∧
    (3 ^ oddCount j n < 2 ^ j →
      (∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ j = a * pU + b * pL ∧ oddCount j n = a * qU + b * qL) ∧
      R ≤ oddCount j n ∧ pL + pU ≤ j) := by
  subst hstart
  have horb : IsOrbitMinimum n := nontrivial_cycle_min_is_orbit_minimum hk hcyc hxm hmin
  have hres := orbit_minimum_inEK_of_farey_milestone hm hc1 horb hthr
  refine ⟨fun hjlt => hres.1 j hj (by omega), fun hslope => hres.2 j hj hslope⟩

/-- **4d. 旗舰定理：近十亿步内多块闭合循环前缀必扩张 / 后缀必收缩刚性定理（100% 无条件、零 Rhin！）**：
    对任意旋转至极小块起点 `blockX b0` 的闭合块循环 `b0 :: bs = pref ++ suff`
    （`pref = b0 :: ptail`, `suff = b1 :: stail`），只要 `1,252,079,937,961,456,250 ≤ blockX b0`（`< 2^61`）
    且前缀总步数 `sumRE pref < 987,777,136`：
    1. 前缀 `pref` 必**严格净扩张**：**`2 ^ sumRE pref < 3 ^ sumR pref`**；
    2. 互补后缀 `suff` 必**严格净收缩**：**`3 ^ sumR suff < 2 ^ sumRE suff`**，且必须超额偿还全部前缀扩张：
       **`3 ^ sumR suff * 2 ^ sumRE pref < 2 ^ sumRE suff * 3 ^ sumR pref`**！ -/
theorem block_cycle_prefix_expander_and_suffix_contractor_987M
    (b0 b1 : Block) (ptail stail : List Block)
    (hpos : ∀ b ∈ (b0 :: ptail) ++ (b1 :: stail), 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain ((b0 :: ptail) ++ (b1 :: stail)) b0.r b0.u)
    (hmin : ∀ b ∈ (b0 :: ptail) ++ (b1 :: stail), blockX b0 ≤ blockX b)
    (hxm : 1252079937961456250 ≤ blockX b0)
    (hpref_lt : sumRE (b0 :: ptail) < 987777136) :
    2 ^ sumRE (b0 :: ptail) < 3 ^ sumR (b0 :: ptail) ∧
    3 ^ sumR (b1 :: stail) < 2 ^ sumRE (b1 :: stail) ∧
    3 ^ sumR (b1 :: stail) * 2 ^ sumRE (b0 :: ptail) <
      2 ^ sumRE (b1 :: stail) * 3 ^ sumR (b0 :: ptail) := by
  let full := (b0 :: ptail) ++ (b1 :: stail)
  have hcons : full = b0 :: (ptail ++ (b1 :: stail)) := rfl
  have hall_min : ∀ t : Nat, blockX b0 ≤ iterT t (blockX b0) :=
    cycle_blockX_min_all_iterT b0 (ptail ++ (b1 :: stail)) hpos hcyc hmin
  have horb : IsOrbitMinimum (blockX b0) := ⟨by omega, hall_min⟩
  have hIn := (orbit_minimum_inEK_17M_and_987M horb).2 hxm
  rcases validChain_append_split ptail b0 b1 stail b0.r b0.u hcyc with ⟨hpref_vc, _, hRE_add, hR_add⟩
  have hpos_pref : ∀ b ∈ b0 :: ptail, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u :=
    fun b hb => hpos b (List.mem_append_left _ hb)
  have hb1 := hpos b1 (List.mem_append_right _ (List.mem_cons_self _ _))
  have hpref_io := validChain_iterT_and_oddCount ptail b0 b1.r b1.u hpref_vc hpos_pref hb1.1 hb1.2.2
  have hb0 := hpos b0 (List.mem_append_left _ (List.mem_cons_self _ _))
  have hpref_k1 : 1 ≤ sumRE (b0 :: ptail) := by simp only [sumRE]; omega
  have hpref_exp : 2 ^ sumRE (b0 :: ptail) < 3 ^ sumR (b0 :: ptail) := by
    have h := hIn (sumRE (b0 :: ptail)) hpref_k1 (by omega)
    rwa [hpref_io.2] at h
  have hfull_io := validChain_iterT_and_oddCount (ptail ++ (b1 :: stail)) b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hfull_S1 : 1 ≤ oddCount (sumRE (b0 :: (ptail ++ b1 :: stail))) (blockX b0) := by
    rw [hfull_io.2]
    change 1 ≤ sumR ((b0 :: ptail) ++ (b1 :: stail))
    rw [hR_add]; simp only [sumR]; omega
  have hfull_slope : 3 ^ sumR ((b0 :: ptail) ++ (b1 :: stail)) <
      2 ^ sumRE ((b0 :: ptail) ++ (b1 :: stail)) := by
    have h := cycle_growth_bound hfull_io.1 hfull_S1
    rw [hfull_io.2] at h
    exact h
  have hcomb : 3 ^ sumR (b0 :: ptail) * 3 ^ sumR (b1 :: stail) <
      2 ^ sumRE (b0 :: ptail) * 2 ^ sumRE (b1 :: stail) := by
    rw [← Nat.pow_add 3, ← Nat.pow_add 2, ← hR_add, ← hRE_add]
    exact hfull_slope
  have hsuff_con : 3 ^ sumR (b1 :: stail) < 2 ^ sumRE (b1 :: stail) := by
    rcases Nat.lt_or_ge (3 ^ sumR (b1 :: stail)) (2 ^ sumRE (b1 :: stail)) with hok | hbad
    · exact hok
    · exfalso
      have h1 : 2 ^ sumRE (b0 :: ptail) * 2 ^ sumRE (b1 :: stail) <
          3 ^ sumR (b0 :: ptail) * 3 ^ sumR (b1 :: stail) :=
        Nat.mul_lt_mul_of_lt_of_le hpref_exp hbad (Nat.pow_pos (by decide))
      omega
  have hcross : 3 ^ sumR (b1 :: stail) * 2 ^ sumRE (b0 :: ptail) <
      2 ^ sumRE (b1 :: stail) * 3 ^ sumR (b0 :: ptail) :=
    Nat.mul_lt_mul_of_lt_of_lt hsuff_con hpref_exp
  exact ⟨hpref_exp, hsuff_con, hcross⟩

/-- **4e. 旗舰定理：显式 Rhin 1987 下多块循环多项式长前缀必扩张 / 后缀必收缩刚性定理**：
    无需 `987M` 固定尺度！对**一切**旋转至极小块 `blockX b0`（`2 ≤ blockX b0`）的闭合块循环，
    只要前缀步数满足 `C₁ * (sumRE pref) ^ (A + 1) ≤ 2 * blockX b0`（即 `sumRE pref ≤ (2*x_min/C₁)^(1/15)`），
    该前缀必严格净扩张 `2 ^ sumRE pref < 3 ^ sumR pref`，且其互补后缀必严格净收缩 `3 ^ sumR suff < 2 ^ sumRE suff`！ -/
theorem block_cycle_prefix_expander_poly_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (hA : 1 ≤ A)
    (b0 b1 : Block) (ptail stail : List Block)
    (hpos : ∀ b ∈ (b0 :: ptail) ++ (b1 :: stail), 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain ((b0 :: ptail) ++ (b1 :: stail)) b0.r b0.u)
    (hmin : ∀ b ∈ (b0 :: ptail) ++ (b1 :: stail), blockX b0 ≤ blockX b)
    (hxm2 : 2 ≤ blockX b0)
    (hpref_poly : C₁ * (sumRE (b0 :: ptail)) ^ (A + 1) ≤ 2 * blockX b0) :
    2 ^ sumRE (b0 :: ptail) < 3 ^ sumR (b0 :: ptail) ∧
    3 ^ sumR (b1 :: stail) < 2 ^ sumRE (b1 :: stail) := by
  let full := (b0 :: ptail) ++ (b1 :: stail)
  have hall_min : ∀ t : Nat, blockX b0 ≤ iterT t (blockX b0) :=
    cycle_blockX_min_all_iterT b0 (ptail ++ (b1 :: stail)) hpos hcyc hmin
  have horb : IsOrbitMinimum (blockX b0) := ⟨hxm2, hall_min⟩
  have hIn := orbit_minimum_poly_inEK_of_log23 hlog hA horb hpref_poly
  rcases validChain_append_split ptail b0 b1 stail b0.r b0.u hcyc with ⟨hpref_vc, _, hRE_add, hR_add⟩
  have hpos_pref : ∀ b ∈ b0 :: ptail, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u :=
    fun b hb => hpos b (List.mem_append_left _ hb)
  have hb1 := hpos b1 (List.mem_append_right _ (List.mem_cons_self _ _))
  have hb0 := hpos b0 (List.mem_append_left _ (List.mem_cons_self _ _))
  have hpref_io := validChain_iterT_and_oddCount ptail b0 b1.r b1.u hpref_vc hpos_pref hb1.1 hb1.2.2
  have hpref_k1 : 1 ≤ sumRE (b0 :: ptail) := by simp only [sumRE]; omega
  have hpref_exp : 2 ^ sumRE (b0 :: ptail) < 3 ^ sumR (b0 :: ptail) := by
    have h := hIn (sumRE (b0 :: ptail)) hpref_k1 (Nat.le_refl _)
    rwa [hpref_io.2] at h
  have hfull_io := validChain_iterT_and_oddCount (ptail ++ (b1 :: stail)) b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hfull_S1 : 1 ≤ oddCount (sumRE (b0 :: (ptail ++ b1 :: stail))) (blockX b0) := by
    rw [hfull_io.2]
    change 1 ≤ sumR ((b0 :: ptail) ++ (b1 :: stail))
    rw [hR_add]; simp only [sumR]; omega
  have hfull_slope : 3 ^ sumR ((b0 :: ptail) ++ (b1 :: stail)) <
      2 ^ sumRE ((b0 :: ptail) ++ (b1 :: stail)) := by
    have h := cycle_growth_bound hfull_io.1 hfull_S1
    rw [hfull_io.2] at h
    exact h
  have hcomb : 3 ^ sumR (b0 :: ptail) * 3 ^ sumR (b1 :: stail) <
      2 ^ sumRE (b0 :: ptail) * 2 ^ sumRE (b1 :: stail) := by
    rw [← Nat.pow_add 3, ← Nat.pow_add 2, ← hR_add, ← hRE_add]
    exact hfull_slope
  have hsuff_con : 3 ^ sumR (b1 :: stail) < 2 ^ sumRE (b1 :: stail) := by
    rcases Nat.lt_or_ge (3 ^ sumR (b1 :: stail)) (2 ^ sumRE (b1 :: stail)) with hok | hbad
    · exact hok
    · exfalso
      have h1 : 2 ^ sumRE (b0 :: ptail) * 2 ^ sumRE (b1 :: stail) <
          3 ^ sumR (b0 :: ptail) * 3 ^ sumR (b1 :: stail) :=
        Nat.mul_lt_mul_of_lt_of_le hpref_exp hbad (Nat.pow_pos (by decide))
      omega
  exact ⟨hpref_exp, hsuff_con⟩

end CollatzResearch
