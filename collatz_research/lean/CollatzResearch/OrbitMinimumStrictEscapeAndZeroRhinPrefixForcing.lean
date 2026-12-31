import CollatzResearch.MultiEpochInEKAndDualBaseGapUncertainty
import CollatzResearch.CyclePrefixCocycleAndCosetPrimeObstructions
import CollatzResearch.EliahouTightFareyAndBillionStepExclusion
import CollatzResearch.TrueUnimodalAndMultiModalFiniteness
import CollatzResearch.SharpHotPowerLawAndPeakRefinement

/-!
# Round 32 (Part I)：`InEK` 严格逃逸与后因果锥双侧夹逼、多纪元大统一、零 Rhin `971 ≤ S_exp + L₂` 强迫与零 `b.r` 假设全循环二分坍缩

本模块在 Round 30–31 基础上，严格遵循**非枚举、零乞题、零 `PolyMinEKGrowth`、零 `hsim`**原则，
建成四组核心主定理：

1. **`InEK` 严格逃逸、后因果锥双侧夹逼与 2-adic 唯一重构（100% 无条件！）**：
   - `inEK_strict_escape_and_rise_identity`：对任意 `InEK K n` 与 `1 ≤ k ≤ K`，无条件成立：
     `n < iterT k n`、`2^k * (iterT k n - n) = (3^{S_k} - 2^k) * n + C_k`，
     且跨过因果锥（`len2 n ≤ k`）后自动锁入双侧夹逼 **`n < iterT k n < 3^{S_k}`** 与 `len3 (iterT k n) ≤ S_k`；
   - `unique_mod_pow2_of_same_oddCount_and_correctionTerm`：任意两个 `< 2^k` 的整数若共享相同 `(S_k, C_k)`
     整除条件 `2^k ∣ (3^S * n + C)` 则必相等；
   - `orbit_minimum_strict_escape_987M`（零 Rhin！）：一切 `IsOrbitMinimum n₀`（发散尾或非平凡循环，
     `1,252,079,937,961,456,250 ≤ n₀ < 2^61`）在全部前 **`987,777,135`** 步内**严格不回归**：`n₀ < iterT k n₀`！

2. **显式 Rhin 1987（零 `PolyMinEKGrowth`！）多项式长严格逃逸与线性多纪元大统一主定理**：
   - `orbit_minimum_strict_escape_poly_of_log23`：一切 `1 ≤ k ≤ ⌊(2*n₀/C₁)^(1/15)⌋` 均严格逃逸 `n₀ < iterT k n₀`；
   - `orbit_minimum_multi_epoch_grand_master_of_log23`：在显式双侧 Rhin 1987 (`A = 14, C₁ = 458`) 下，
     把 `m = len2 n₀ / (A + 2)` 个完整因果锥纪元整体锁入 `InEK K_m n₀`，同步锁定：
     - `Ω(log₂ n₀)` 非溢出 2D 三进制进位超额 `orbitOvf3Sum K_m n₀ + (m + 3) ≤ orbitTau3Sum K_m n₀`；
     - `K_m - 1` 处纯 `k` 零终点位长模 27 (`2038/485`) 与跨进制 (`206384/485`) 主下界；
     - 每个纪元节点 `x_j = epochNode j n₀` 同步满足 `n₀ < x_j`、`31 ≤ x_j`、后锥 `x_j < 3^{S_j}` 及 Stewart 第二位零隙不确定性！

3. **100% 无条件（零 Rhin、零 `b.r` 限制、零 `hsim`！）通用 Farey 收缩块线界、`971 ≤ expSumR + L₂` 强迫与真单峰 `2^485` 零 Rhin 抬升**：
   - `cycle_farey_bounded_r_contractive_linear`：对任意 `FareyMilestone pL qL pU qU R c`，只要全循环 `b.r < R`
     且 `10 * c ≤ blockX b0`、`(a + 1) * (10 * c + 1) ≤ a * (10 * (c + 1))`，无条件（零 Rhin！）强制
     **`5 * contractiveBlockCount < 3 * a * expSumR`**；
   - `cycle_987M_zero_rhin_expSumR_add_len2_ge_971`（旗舰定理！）：将 `farey_milestone_971`（`R = 971, c = 978, a = 1087`）
     与 `cycle_hercher_cone_987M`（`623,217,985 ≤ sumR`）直接对撞，**零 Rhin、零 `b.r` 假设、零 `hsim`** 证出：
     - **`971 ≤ expSumR (b0 :: bs) + len2 (blockX b0)`**；
     - **`5 ^ P_exp * (2913 + 2 * len2 (blockX b0)) ≤ 8 ^ P_exp * (5 * len2 (blockX b0))`**；
     - **零 Rhin 真单峰强抬升**：若 `expansiveBlockCount (b0 :: bs) = 1`（零 `c`-冷、零 `b.r` 限制！），
       无条件强制 **`486 ≤ len2 (blockX b0)`**（即 **`2 ^ 485 ≤ blockX b0`**）！

4. **显式 Rhin 1987 零 `b.r` 假设全循环普遍二分坍缩主定理**：
   - `nontrivial_cycle_universal_dichotomy_623M_or_sharp29_of_log23`：彻底移除 Module 38 对 `b.r ≤ 623,217,984` 的前提假设！
     对**一切**高位非平凡闭合循环（`L₀ ≤ len2 (blockX b0)`），必然落入二者之一：
     - **分支 1**：**`623,217,985 ≤ expSumR (b0 :: bs) + len2 (blockX b0)`**；
     - **分支 2**：全循环自动坍缩至锐利线性指数 **`blockX b0 ≤ C_pow * (expSumR (b0 :: bs)) ^ (2 * A + 1)`**（指数 `29` 而非 `239`！）
       且 **`25 * len2 (blockX b0) ≤ (17 * (2 * A + 1) + 25) * expansiveBlockCount (b0 :: bs)`**（`P_exp ≥ L₂ / 20.72`）！
-/

namespace CollatzResearch

/-! ## 第一节：100% 无条件 `InEK` 严格逃逸、后因果锥双侧夹逼与 2-adic 唯一重构 -/

private theorem correctionTerm_pos_of_oddCount_pos :
    ∀ k n : Nat, 1 ≤ oddCount k n → 1 ≤ correctionTerm k n := by
  intro k
  induction k with
  | zero =>
    intro n hS
    simp [oddCount] at hS
  | succ k ih =>
    intro n hS
    simp only [oddCount, correctionTerm] at hS ⊢
    by_cases hp : parity k n = 0
    · simp only [hp, Nat.add_zero] at hS
      simp only [hp, ↓reduceIte]
      exact ih n hS
    · have hp1 : parity k n = 1 := by
        unfold parity at hp ⊢
        omega
      simp only [hp1]
      have hne : ¬ ((1 : Nat) = 0) := by decide
      simp only [hne, ↓reduceIte]
      have h2pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      omega

/-- **1a. `InEK` 严格逃逸、精确上升方程与后因果锥双侧夹逼定理（100% 无条件！）**：
    对一切 `n, K, k : Nat`，只要 `InEK K n` 且 `1 ≤ k ≤ K`，无条件成立：
    1. `1 ≤ oddCount k n ∧ 1 ≤ correctionTerm k n`；
    2. **严格逃逸**：**`n < iterT k n`**（杜绝任何平局或回落！）；
    3. **精确上升方程**：**`2 ^ k * (iterT k n - n) = (3 ^ oddCount k n - 2 ^ k) * n + correctionTerm k n`**；
    4. **后因果锥双侧夹逼**：若 `len2 n ≤ k`，同步满足 **`iterT k n < 3 ^ oddCount k n`** 与 **`len3 (iterT k n) ≤ oddCount k n`**！ -/
theorem inEK_strict_escape_and_rise_identity {K k n : Nat}
    (hIn : InEK K n) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    1 ≤ oddCount k n ∧
    1 ≤ correctionTerm k n ∧
    n < iterT k n ∧
    2 ^ k * (iterT k n - n) = (3 ^ oddCount k n - 2 ^ k) * n + correctionTerm k n ∧
    (len2 n ≤ k → iterT k n < 3 ^ oddCount k n ∧ len3 (iterT k n) ≤ oddCount k n) := by
  have h2lt3 : 2 ^ k < 3 ^ oddCount k n := hIn k hk1 hkK
  have hS1 : 1 ≤ oddCount k n := by
    rcases Nat.eq_zero_or_pos (oddCount k n) with h0 | hp
    · rw [h0, Nat.pow_zero] at h2lt3
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk1
      omega
    · exact hp
  have hC1 : 1 ≤ correctionTerm k n := correctionTerm_pos_of_oddCount_pos k n hS1
  have htr := trajectory_identity k n
  have hmul_le : 2 ^ k * n ≤ 3 ^ oddCount k n * n :=
    Nat.mul_le_mul_right n (Nat.le_of_lt h2lt3)
  have hlt : n < iterT k n := by
    have hmul_lt : 2 ^ k * n < 2 ^ k * iterT k n := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hrise : 2 ^ k * (iterT k n - n) =
      (3 ^ oddCount k n - 2 ^ k) * n + correctionTerm k n := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
    omega
  refine ⟨hS1, hC1, hlt, hrise, fun hcone => ?_⟩
  have hc := trajectory_causal_cone_lt_pow3 hcone
  exact ⟨hc.1, hc.2⟩

private theorem pow_coprime_3_2 :
    ∀ (S k d : Nat), d ∣ 3 ^ S → d ∣ 2 ^ k → d = 1 := by
  intro S k d hd3 hd2
  by_cases hd1 : d = 1
  · exact hd1
  · exfalso
    have hd_ge2 : 2 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hp
      · rcases hd2 with ⟨q, hq⟩
        have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
        simp at hq; omega
      · omega
    rcases exists_prime_outside_mult_subgroup (P := fun x => x = 1)
        (fun a b ha hb => by rw [ha, hb]) d hd_ge2 hd1 with ⟨p, hp, hpd, _⟩
    have hp3 : p ∣ 3 ^ S := Nat.dvd_trans hpd hd3
    have hp2 : p ∣ 2 ^ k := Nat.dvd_trans hpd hd2
    have h3odd : ∀ m : Nat, 3 ^ m % 2 = 1 := by
      intro m
      induction m with
      | zero => decide
      | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    have hp_odd : p % 2 = 1 := by
      rcases hp3 with ⟨q, hq⟩
      have hm := Nat.mul_mod p q 2
      rw [← hq, h3odd S] at hm
      by_cases hp0 : p % 2 = 0
      · rw [hp0] at hm; simp at hm
      · omega
    have hpow2_odd_dvd : ∀ m : Nat, p ∣ 2 ^ m → p = 1 := by
      intro m
      induction m with
      | zero => intro h; exact Nat.dvd_one.mp h
      | succ m ihm =>
        intro h
        rw [Nat.pow_succ] at h
        have hcop2 : ∀ t, t ∣ p → t ∣ 2 → t = 1 := by
          intro t htp ht2
          have ht_le : t ≤ 2 := Nat.le_of_dvd (by decide) ht2
          have ht_pos : 1 ≤ t := by
            rcases Nat.eq_zero_or_pos t with rfl | hp'
            · rcases ht2 with ⟨u, hu⟩; simp at hu
            · exact hp'
          rcases Nat.eq_zero_or_pos (t - 1) with h0 | h1
          · omega
          · have ht2eq : t = 2 := by omega
            subst ht2eq
            rcases htp with ⟨u, hu⟩
            omega
        have h' : p ∣ 2 ^ m := by
          rw [Nat.mul_comm] at h
          exact euclid_coprime_dvd hcop2 h
        exact ihm h'
    have hp1 := hpow2_odd_dvd k hp2
    have := hp.1
    omega

/-- **1b. 2-adic 精确唯一重构定理（100% 无条件！）**：
    对任意步数 `k`、奇数步数 `S` 与校正项 `C`，若两个整数 `n₁, n₂ < 2 ^ k`
    同时满足 `2 ^ k ∣ (3 ^ S * n₁ + C)` 与 `2 ^ k ∣ (3 ^ S * n₂ + C)`，则必 **`n₁ = n₂`**！ -/
theorem unique_mod_pow2_of_same_oddCount_and_correctionTerm {k S C n₁ n₂ : Nat}
    (h1 : 2 ^ k ∣ 3 ^ S * n₁ + C) (h2 : 2 ^ k ∣ 3 ^ S * n₂ + C)
    (h1_lt : n₁ < 2 ^ k) (h2_lt : n₂ < 2 ^ k) :
    n₁ = n₂ := by
  have hcop : ∀ d, d ∣ 2 ^ k → d ∣ 3 ^ S → d = 1 :=
    fun d hd2 hd3 => pow_coprime_3_2 S k d hd3 hd2
  suffices hle : ∀ a b : Nat, a ≤ b → a < 2 ^ k → b < 2 ^ k →
      2 ^ k ∣ 3 ^ S * a + C → 2 ^ k ∣ 3 ^ S * b + C → a = b by
    rcases Nat.le_total n₁ n₂ with h | h
    · exact hle n₁ n₂ h h1_lt h2_lt h1 h2
    · exact (hle n₂ n₁ h h2_lt h1_lt h2 h1).symm
  intro a b hab ha_lt hb_lt ha_dvd hb_dvd
  rcases ha_dvd with ⟨qa, hqa⟩
  rcases hb_dvd with ⟨qb, hqb⟩
  have hmul_le : 3 ^ S * a ≤ 3 ^ S * b := Nat.mul_le_mul_left _ hab
  have hdiff_eq : 3 ^ S * (b - a) = 2 ^ k * (qb - qa) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    omega
  have hdvd_prod : 2 ^ k ∣ 3 ^ S * (b - a) := ⟨qb - qa, hdiff_eq⟩
  have hdvd_diff : 2 ^ k ∣ (b - a) := euclid_coprime_dvd hcop hdvd_prod
  rcases Nat.eq_zero_or_pos (b - a) with h0 | hpos
  · omega
  · have hge := Nat.le_of_dvd hpos hdvd_diff
    omega

/-- **1c. 旗舰定理：近十亿步内统一轨道极小值严格不回归定理（100% 无条件、零 Rhin！）**：
    对一切 `IsOrbitMinimum n₀`（发散尾极小值或非平凡循环极小值）只要 `1,252,079,937,961,456,250 ≤ n₀`（`< 2^61`），
    在全部前 **`987,777,135`** 步中每一步 `1 ≤ k ≤ 987,777,135` 均**严格不回归**：
      **`n₀ < iterT k n₀`**，`2^k * (iterT k n₀ - n₀) = (3^{S_k} - 2^k) * n₀ + C_k`，
    且跨过因果锥（`len2 n₀ ≤ k`）后同时满足 `iterT k n₀ < 3 ^ oddCount k n₀`！ -/
theorem orbit_minimum_strict_escape_987M {n₀ : Nat}
    (horb : IsOrbitMinimum n₀) (hge : 1252079937961456250 ≤ n₀) :
    ∀ k : Nat, 1 ≤ k → k ≤ 987777135 →
      n₀ < iterT k n₀ ∧
      2 ^ k * (iterT k n₀ - n₀) = (3 ^ oddCount k n₀ - 2 ^ k) * n₀ + correctionTerm k n₀ ∧
      (len2 n₀ ≤ k → iterT k n₀ < 3 ^ oddCount k n₀ ∧ len3 (iterT k n₀) ≤ oddCount k n₀) := by
  have hIn := (orbit_minimum_inEK_17M_and_987M horb).2 hge
  intro k hk1 hk987
  have hesc := inEK_strict_escape_and_rise_identity hIn hk1 hk987
  exact ⟨hesc.2.2.1, hesc.2.2.2.1, hesc.2.2.2.2⟩

/-! ## 第二节：显式 Rhin 1987（零 `PolyMinEKGrowth`！）多项式长严格逃逸与多纪元大统一 -/

/-- **2a. 多项式长严格不回归定理（显式单侧 Rhin 1987、零 `PolyMinEKGrowth`！）**：
    对一切 `IsOrbitMinimum n₀` 与任意 `K` 满足 `C₁ * K ^ (A + 1) ≤ 2 * n₀`（Rhin 1987 `A = 14, C₁ = 458`），
    全部 `1 ≤ k ≤ K` 均严格逃逸 `n₀ < iterT k n₀` 并满足后因果锥双侧夹逼！ -/
theorem orbit_minimum_strict_escape_poly_of_log23 {A C₁ K n₀ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (hA : 1 ≤ A)
    (horb : IsOrbitMinimum n₀) (hK : C₁ * K ^ (A + 1) ≤ 2 * n₀) :
    ∀ k : Nat, 1 ≤ k → k ≤ K →
      n₀ < iterT k n₀ ∧
      2 ^ k * (iterT k n₀ - n₀) = (3 ^ oddCount k n₀ - 2 ^ k) * n₀ + correctionTerm k n₀ ∧
      (len2 n₀ ≤ k → iterT k n₀ < 3 ^ oddCount k n₀ ∧ len3 (iterT k n₀) ≤ oddCount k n₀) := by
  have hIn := orbit_minimum_poly_inEK_of_log23 hlog hA horb hK
  intro k hk1 hkK
  have hesc := inEK_strict_escape_and_rise_identity hIn hk1 hkK
  exact ⟨hesc.2.2.1, hesc.2.2.2.1, hesc.2.2.2.2⟩

/-- **2b. 旗舰大统一定理：线性多纪元 `InEK` × 2D 进位超额 × 纯 `k` 跨进制主下界 × Stewart 第二位零隙排斥（显式双侧 Rhin 1987）**：
    对一切充分大的 `IsOrbitMinimum n₀`（发散尾或非平凡循环），令 `m := len2 n₀ / (A + 2)`、`K_m := epochTotalTime m n₀`、`y₀ := T n₀`，
    同步成立：
    1. `2 ≤ m`、`1 ≤ K_m` 且全部 `m` 个因果锥纪元整体落入 **`InEK K_m n₀`**；
    2. 首次跌破选票线前即累积 `Ω(log₂ n₀)` 非溢出 2D 三进制进位超额 `orbitOvf3Sum K_m n₀ + (m + 3) ≤ orbitTau3Sum K_m n₀`；
    3. 在 `k' := K_m - 1` 上自动成立纯 `k` 零终点位长模 27 (`2038/485`) 与跨进制 (`206384/485`) 主下界；
    4. 对每个中间纪元节点 `x_j = epochNode j n₀`（`1 ≤ j ≤ m`），同步成立严格逃逸 **`n₀ < x_j`**、`31 ≤ x_j`、
       后锥 `2 ≤ j → x_j < 3 ^ oddCount (epochTotalTime j n₀) n₀`，以及 Stewart 双进制第二位零隙不确定性原理！ -/
theorem orbit_minimum_multi_epoch_grand_master_of_log23 {A C₁ : Nat}
    (hlog : TwoSidedLog23IrrationalityMeasure A C₁) (hA : 1 ≤ A) :
    ∃ L₀ : Nat, ∀ n₀ : Nat, IsOrbitMinimum n₀ → L₀ ≤ len2 n₀ →
      let m := len2 n₀ / (A + 2)
      let K_m := epochTotalTime m n₀
      let y₀ := T n₀
      let k' := K_m - 1
      2 ≤ m ∧ 1 ≤ K_m ∧ InEK K_m n₀ ∧
      orbitOvf3Sum K_m n₀ + (m + 3) ≤ orbitTau3Sum K_m n₀ ∧
      485 * (digitSum3 y₀ + 2 * len3 y₀ + 2 * phi27Odd (iterT k' y₀)) + 2038 * k' ≤
        485 * (digitSum3 (iterT k' y₀) + 2 * len3 (iterT k' y₀) + 2 * phi27Odd y₀ + orbitS3Sum k' y₀) + 2314 ∧
      485 * (168 * phi27Odd (iterT k' y₀) + 53 * hammingWeight (iterT k' y₀) + 84 * digitSum3 y₀ + 168 * len3 y₀) +
          206384 * k' + 25705 * orbitExtra2Mod16Sum k' y₀ ≤
        485 * (168 * phi27Odd y₀ + 53 * hammingWeight y₀ + 84 * digitSum3 (iterT k' y₀) + 106 * len2 y₀ + 166) +
          25705 * orbitS2Sum k' y₀ + 40740 * orbitS3Sum k' y₀ + 184942 ∧
      ∀ j : Nat, 1 ≤ j → j ≤ m →
        let x := epochNode j n₀
        let tail2 := x - 2 ^ (len2 x - 1)
        let tail3 := x % 3 ^ (len3 x - 1)
        n₀ < x ∧ 31 ≤ x ∧
        (2 ≤ j → x < 3 ^ oddCount (epochTotalTime j n₀) n₀) ∧
        ((1 ≤ tail2 ∧ 2 ^ (len2 x - 1 - len2 tail2) < 2 * C₁ * (len2 x - 1) ^ A) ∨
         (1 ≤ tail3 ∧ 3 ^ (len3 x - 1 - len3 tail3) < 3 * C₁ * (len2 x - 1) ^ A)) := by
  rcases orbit_minimum_linear_epochs_inside_inEK_of_log23 hlog.1 hA with ⟨L₀, hL₀⟩
  refine ⟨L₀, fun n₀ horb hL => ?_⟩
  intro m K_m y₀ k'
  rcases hL₀ n₀ horb hL with ⟨hm2, hIn, hdef, hj_all⟩
  have hmono : ∀ a b, a ≤ b → epochTotalTime a n₀ ≤ epochTotalTime b n₀ := by
    intro a b hab
    have hd : ∀ d, epochTotalTime a n₀ ≤ epochTotalTime (a + d) n₀ := by
      intro d
      induction d with
      | zero => simp
      | succ d ihd =>
        have hs : a + (d + 1) = (a + d) + 1 := by omega
        rw [hs]; simp only [epochTotalTime]; omega
    have hb : b = a + (b - a) := by omega
    rw [hb]; exact hd (b - a)
  have h31 := (orbit_minimum_hammingWeight_ge_five horb).2
  have hL2_ge5 : 5 ≤ len2 n₀ := by
    rcases Nat.lt_or_ge (len2 n₀) 5 with hlt | hok
    · exfalso
      have hp : 2 ^ len2 n₀ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hhi := (pow2_len2_bounds (by omega : 1 ≤ n₀)).2.2
      omega
    · exact hok
  have hK1_ge : len2 n₀ - 1 ≤ K_m := by
    have h1 := hmono 1 m (by omega)
    simp only [epochTotalTime, epochNode, epochStep, Nat.zero_add] at h1
    exact h1
  have hKm1 : 1 ≤ K_m := by omega
  have hIn' : InEK (k' + 1) n₀ := by
    have heq : k' + 1 = K_m := by dsimp only [k']; omega
    rwa [heq]
  have hpure := orbit_minimum_inEK_pure_k_mod27_and_cross_base_bounds horb hIn'
  refine ⟨hm2, hKm1, hIn, hdef, hpure.1, hpure.2, fun j hj1 hjm => ?_⟩
  intro x tail2 tail3
  have hj := hj_all j hj1 hjm
  have hKj_ge : len2 n₀ - 1 ≤ epochTotalTime j n₀ := by
    have h1 := hmono 1 j hj1
    simp only [epochTotalTime, epochNode, epochStep, Nat.zero_add] at h1
    exact h1
  have hKj_le : epochTotalTime j n₀ ≤ K_m := hmono j m hjm
  have hlt_x : n₀ < x := by
    dsimp only [x]
    rw [epochNode_eq_iterT]
    exact (inEK_strict_escape_and_rise_identity hIn (by omega) hKj_le).2.2.1
  have hst := stewart_dual_base_second_digit_gap_uncertainty hlog (by omega : 8 ≤ x)
  exact ⟨hlt_x, hj.2.1, hj.2.2.2, hst⟩

/-! ## 第三节：100% 无条件（零 Rhin、零 `b.r` 假设！）Farey 收缩线界与 `971 ≤ expSumR + L₂` 强迫 -/

private theorem pow2_lt_pow3_r32 {r : Nat} (hr : 1 ≤ r) : 2 ^ r < 3 ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => decide
    | succ r' =>
      have hr' := ih (by omega)
      rw [Nat.pow_succ 2, Nat.pow_succ 3]
      omega

private theorem contractive_farey_mul_shrink {pL qL pU qU R c a x x' : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (ha_step : (a + 1) * (10 * c + 1) ≤ a * (10 * (c + 1)))
    (b : Block) (hr1 : 1 ≤ b.r) (hrR : b.r < R) (hcon : 3 ^ b.r < 2 ^ (b.r + b.e))
    (hx_ge : 10 * c ≤ x)
    (htr : 2 ^ (b.r + b.e) * x' = 3 ^ b.r * x + (3 ^ b.r - 2 ^ b.r)) :
    (a + 1) * x' < a * x := by
  have hrat := hm.best (b.r + b.e) b.r hr1 hrR hcon
  have hmul1 : (c + 1) * 3 ^ qU * 3 ^ b.r ≤ c * 2 ^ pU * 3 ^ b.r :=
    Nat.mul_le_mul_right (3 ^ b.r) hm.hmargin
  have hmul2 : c * (2 ^ pU * 3 ^ b.r) ≤ c * (2 ^ (b.r + b.e) * 3 ^ qU) :=
    Nat.mul_le_mul_left c hrat
  have hL : (c + 1) * 3 ^ qU * 3 ^ b.r = 3 ^ qU * ((c + 1) * 3 ^ b.r) := by ac_rfl
  have hM : c * 2 ^ pU * 3 ^ b.r = c * (2 ^ pU * 3 ^ b.r) := by ac_rfl
  have hR : c * (2 ^ (b.r + b.e) * 3 ^ qU) = 3 ^ qU * (c * 2 ^ (b.r + b.e)) := by ac_rfl
  rw [hL, hM] at hmul1
  rw [hR] at hmul2
  have hmargin_b : (c + 1) * 3 ^ b.r ≤ c * 2 ^ (b.r + b.e) :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans hmul1 hmul2) (Nat.pow_pos (by decide))
  have h2pos : 1 ≤ 2 ^ b.r := Nat.pow_pos (by decide)
  have h3gt : 2 ^ b.r < 3 ^ b.r := pow2_lt_pow3_r32 hr1
  have htr_lt : 2 ^ (b.r + b.e) * x' < 3 ^ b.r * (x + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hc_pos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | hp
    · exfalso
      have h0 := hm.hmargin
      have h3p : 1 ≤ 3 ^ qU := Nat.pow_pos (by decide)
      simp at h0; omega
    · exact hp
  have hmul_c : (c + 1) * 3 ^ b.r * x' < c * 3 ^ b.r * (x + 1) := by
    have h1 : (c + 1) * 3 ^ b.r * x' ≤ c * 2 ^ (b.r + b.e) * x' :=
      Nat.mul_le_mul_right x' hmargin_b
    have h2 : c * (2 ^ (b.r + b.e) * x') < c * (3 ^ b.r * (x + 1)) :=
      Nat.mul_lt_mul_of_pos_left htr_lt hc_pos
    have ha1 : c * 2 ^ (b.r + b.e) * x' = c * (2 ^ (b.r + b.e) * x') := by ac_rfl
    have ha2 : c * (3 ^ b.r * (x + 1)) = c * 3 ^ b.r * (x + 1) := by ac_rfl
    rw [ha1] at h1; rw [ha2] at h2
    exact Nat.lt_of_le_of_lt h1 h2
  have hcx : (c + 1) * x' < c * (x + 1) := by
    have ha1 : (c + 1) * 3 ^ b.r * x' = 3 ^ b.r * ((c + 1) * x') := by ac_rfl
    have ha2 : c * 3 ^ b.r * (x + 1) = 3 ^ b.r * (c * (x + 1)) := by ac_rfl
    rw [ha1, ha2] at hmul_c
    exact Nat.lt_of_mul_lt_mul_left hmul_c
  have h10 : 10 * (c + 1) * x' < (10 * c + 1) * x := by
    have h1 : 10 * ((c + 1) * x') < 10 * (c * (x + 1)) :=
      Nat.mul_lt_mul_of_pos_left hcx (by decide)
    have h2 : 10 * (c * (x + 1)) ≤ (10 * c + 1) * x := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.add_mul, Nat.one_mul]
      have ha : 10 * (c * x) = 10 * c * x := by ac_rfl
      omega
    have ha : 10 * (c + 1) * x' = 10 * ((c + 1) * x') := by ac_rfl
    rw [ha]
    exact Nat.lt_of_lt_of_le h1 h2
  have ha_pos : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | hp
    · simp at ha_step
    · exact hp
  have hfin : a * (10 * (c + 1) * x') < a * ((10 * c + 1) * x) :=
    Nat.mul_lt_mul_of_pos_left h10 ha_pos
  have hL2 : (10 * c + 1) * ((a + 1) * x') ≤ a * (10 * (c + 1) * x') := by
    have h1 := Nat.mul_le_mul_right x' ha_step
    have ha1 : (a + 1) * (10 * c + 1) * x' = (10 * c + 1) * ((a + 1) * x') := by ac_rfl
    have ha2 : a * (10 * (c + 1)) * x' = a * (10 * (c + 1) * x') := by ac_rfl
    rwa [ha1, ha2] at h1
  have hR2 : a * ((10 * c + 1) * x) = (10 * c + 1) * (a * x) := by ac_rfl
  rw [hR2] at hfin
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hL2 hfin)

private theorem validChain_farey_contractive_product {pL qL pU qU R c a : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (ha_pos : 1 ≤ a)
    (ha_step : (a + 1) * (10 * c + 1) ≤ a * (10 * (c + 1))) :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ b.r < R ∧ 10 * c ≤ blockX b) →
      ∀ b0 rest, bs = b0 :: rest →
        (a + 1) ^ contractiveBlockCount bs * 2 ^ expSumR bs * (2 ^ r_end * u_end - 1) <
          a ^ contractiveBlockCount bs * 3 ^ expSumR bs * blockX b0 := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hall b0 rest' heq
    cases heq
    have hb := hall b (List.mem_cons_self _ _)
    have hx_pos : 1 ≤ blockX b := by
      dsimp only [blockX]
      have h2p : 2 ≤ 2 ^ b.r := by
        have : 2 ^ 1 ≤ 2 ^ b.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb.1
        simpa using this
      have : 2 * 1 ≤ 2 ^ b.r * b.u := Nat.mul_le_mul h2p hb.2.2.1
      omega
    cases rest with
    | nil =>
      rcases hvc with ⟨_, htr⟩
      have hxtr : 2 ^ (b.r + b.e) * (2 ^ r_end * u_end - 1) =
          3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) :=
        block_x_transition_eq hb.2.2.1 hu_end htr
      by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
      · have hnot : ¬ (3 ^ b.r < 2 ^ (b.r + b.e)) := by omega
        simp only [contractiveBlockCount, expSumR, hexp, hnot, ↓reduceIte, Nat.add_zero,
          Nat.pow_zero, Nat.one_mul]
        exact expansive_block_x_mul_bound hb.2.1 hx_pos hxtr
      · have hne := pow2_ne_pow3_of_pos (e := b.e) hb.1
        have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by omega
        simp only [contractiveBlockCount, expSumR, hexp, hcon, ↓reduceIte, Nat.add_zero,
          Nat.pow_one, Nat.pow_zero, Nat.mul_one]
        exact contractive_farey_mul_shrink hm ha_step b hb.1 hb.2.2.2.1 hcon hb.2.2.2.2 hxtr
    | cons b1 tail =>
      rcases hvc with ⟨_, htr, hrest⟩
      have hb1 := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hxtr : 2 ^ (b.r + b.e) * blockX b1 = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) :=
        block_x_transition_eq hb.2.2.1 hb1.2.2.1 htr
      have hall_tail : ∀ x ∈ b1 :: tail, 1 ≤ x.r ∧ 1 ≤ x.e ∧ 1 ≤ x.u ∧ x.r < R ∧ 10 * c ≤ blockX x :=
        fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hrec := ih r_end u_end hrest hr_end hu_end hall_tail b1 tail rfl
      have hc_cons : contractiveBlockCount (b :: b1 :: tail) =
          (if 3 ^ b.r < 2 ^ (b.r + b.e) then 1 else 0) + contractiveBlockCount (b1 :: tail) := rfl
      have he_cons : expSumR (b :: b1 :: tail) =
          (if 2 ^ (b.r + b.e) < 3 ^ b.r then b.r else 0) + expSumR (b1 :: tail) := rfl
      rw [hc_cons, he_cons]
      by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
      · have hnot : ¬ (3 ^ b.r < 2 ^ (b.r + b.e)) := by omega
        simp only [hexp, hnot, ↓reduceIte, Nat.zero_add]
        have hstep := expansive_block_x_mul_bound hb.2.1 hx_pos hxtr
        rw [Nat.pow_add 2 b.r, Nat.pow_add 3 b.r]
        have h1 := Nat.mul_lt_mul_of_pos_left hrec (Nat.pow_pos (a := 2) (n := b.r) (by decide))
        have h2 := Nat.mul_lt_mul_of_pos_left hstep
          (Nat.mul_pos (Nat.pow_pos (a := a) (n := contractiveBlockCount (b1 :: tail)) (by omega))
            (Nat.pow_pos (a := 3) (n := expSumR (b1 :: tail)) (by decide)))
        have ha1 : 2 ^ b.r * ((a + 1) ^ contractiveBlockCount (b1 :: tail) *
              2 ^ expSumR (b1 :: tail) * (2 ^ r_end * u_end - 1)) =
            (a + 1) ^ contractiveBlockCount (b1 :: tail) * (2 ^ b.r * 2 ^ expSumR (b1 :: tail)) *
              (2 ^ r_end * u_end - 1) := by ac_rfl
        have ha2 : 2 ^ b.r * (a ^ contractiveBlockCount (b1 :: tail) *
              3 ^ expSumR (b1 :: tail) * blockX b1) =
            (a ^ contractiveBlockCount (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              (2 ^ b.r * blockX b1) := by ac_rfl
        have ha3 : (a ^ contractiveBlockCount (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              (3 ^ b.r * blockX b) =
            a ^ contractiveBlockCount (b1 :: tail) * (3 ^ b.r * 3 ^ expSumR (b1 :: tail)) *
              blockX b := by ac_rfl
        rw [ha1, ha2] at h1
        rw [ha3] at h2
        exact Nat.lt_trans h1 h2
      · have hne := pow2_ne_pow3_of_pos (e := b.e) hb.1
        have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by omega
        simp only [hexp, hcon, ↓reduceIte, Nat.zero_add]
        have hstep := contractive_farey_mul_shrink hm ha_step b hb.1 hb.2.2.2.1 hcon hb.2.2.2.2 hxtr
        rw [Nat.add_comm 1 _, Nat.pow_succ (a + 1), Nat.pow_succ a]
        have h1 := Nat.mul_lt_mul_of_pos_left hrec (by omega : 0 < a + 1)
        have h2 := Nat.mul_lt_mul_of_pos_left hstep
          (Nat.mul_pos (Nat.pow_pos (a := a) (n := contractiveBlockCount (b1 :: tail)) (by omega))
            (Nat.pow_pos (a := 3) (n := expSumR (b1 :: tail)) (by decide)))
        have ha1 : (a + 1) * ((a + 1) ^ contractiveBlockCount (b1 :: tail) *
              2 ^ expSumR (b1 :: tail) * (2 ^ r_end * u_end - 1)) =
            (a + 1) ^ contractiveBlockCount (b1 :: tail) * (a + 1) *
              2 ^ expSumR (b1 :: tail) * (2 ^ r_end * u_end - 1) := by ac_rfl
        have ha2 : (a + 1) * (a ^ contractiveBlockCount (b1 :: tail) *
              3 ^ expSumR (b1 :: tail) * blockX b1) =
            (a ^ contractiveBlockCount (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              ((a + 1) * blockX b1) := by ac_rfl
        have ha3 : (a ^ contractiveBlockCount (b1 :: tail) * 3 ^ expSumR (b1 :: tail)) *
              (a * blockX b) =
            a ^ contractiveBlockCount (b1 :: tail) * a *
              3 ^ expSumR (b1 :: tail) * blockX b := by ac_rfl
        rw [ha1, ha2] at h1
        rw [ha3] at h2
        exact Nat.lt_trans h1 h2

private theorem sumR_le_len_mul_max_r32 (M : Nat) :
    ∀ bs : List Block, (∀ b ∈ bs, b.r ≤ M) → sumR bs ≤ bs.length * M := by
  intro bs
  induction bs with
  | nil => intro _; simp [sumR]
  | cons b rest ih =>
    intro hall
    have hb := hall b (List.mem_cons_self _ _)
    have hrec := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [sumR, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **3a. 通用无条件零 Rhin Farey 收缩块线性压制主定理**：
    对任意 `FareyMilestone pL qL pU qU R c` 及紧常数 `a ≥ 1`（满足 `(a + 1)*(10*c + 1) ≤ a*(10*(c + 1))`），
    凡旋转至极小块起点 `blockX b0 ≥ 10 * c` 且满足 `∀ b ∈ b0 :: bs, b.r < R` 的闭合块循环，
    **零 Rhin、零 Baker** 即无条件满足：
      **`5 * contractiveBlockCount (b0 :: bs) < 3 * a * expSumR (b0 :: bs)`**！ -/
theorem cycle_farey_bounded_r_contractive_linear {pL qL pU qU R c a : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (ha_pos : 1 ≤ a)
    (ha_step : (a + 1) * (10 * c + 1) ≤ a * (10 * (c + 1)))
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hbr : ∀ b ∈ b0 :: bs, b.r < R)
    (hge : 10 * c ≤ blockX b0) :
    5 * contractiveBlockCount (b0 :: bs) < 3 * a * expSumR (b0 :: bs) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ b.r < R ∧ 10 * c ≤ blockX b :=
    fun b hb => ⟨(hpos b hb).1, (hpos b hb).2.1, (hpos b hb).2.2, hbr b hb, Nat.le_trans hge (hmin b hb)⟩
  have hprod := validChain_farey_contractive_product hm ha_pos ha_step (b0 :: bs) b0.r b0.u
    hcyc hb0.1 hb0.2.2 hall b0 bs rfl
  have hx_eq : 2 ^ b0.r * b0.u - 1 = blockX b0 := rfl
  rw [hx_eq] at hprod
  have hlt : (a + 1) ^ contractiveBlockCount (b0 :: bs) * 2 ^ expSumR (b0 :: bs) <
      a ^ contractiveBlockCount (b0 :: bs) * 3 ^ expSumR (b0 :: bs) :=
    Nat.lt_of_mul_lt_mul_right hprod
  let C := contractiveBlockCount (b0 :: bs)
  let S := expSumR (b0 :: bs)
  rcases Nat.lt_or_ge (5 * C) (3 * a * S) with hok | hbad
  · exact hok
  · exfalso
    have hpow5 : ((a + 1) ^ C * 2 ^ S) ^ 5 < (a ^ C * 3 ^ S) ^ 5 := by
      have hpos_strict : ∀ m u v : Nat, 1 ≤ m → u < v → u ^ m < v ^ m := by
        intro m
        induction m with
        | zero => intro _ _ hm; omega
        | succ m ih =>
          intro u v _ huv
          cases m with
          | zero => simpa using huv
          | succ m' =>
            have hrec := ih u v (by omega) huv
            rw [Nat.pow_succ, Nat.pow_succ]
            exact Nat.mul_lt_mul_of_lt_of_le hrec (Nat.le_of_lt huv) (by omega)
      exact hpos_strict 5 _ _ (by decide) hlt
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul (a + 1) C 5, ← Nat.pow_mul a C 5,
        ← Nat.pow_mul 2 S 5, ← Nat.pow_mul 3 S 5] at hpow5
    have hC5_ge : a * (3 * S) ≤ C * 5 := by
      have h1 : a * (3 * S) = 3 * a * S := by ac_rfl
      have h2 : C * 5 = 5 * C := by ac_rfl
      omega
    have hbern := pow_succ_ge_two_mul_pow ha_pos
    have hbern_S : 2 ^ (3 * S) * a ^ (a * (3 * S)) ≤ (a + 1) ^ (a * (3 * S)) := by
      have hp := Nat.pow_le_pow_left hbern (3 * S)
      rw [Nat.mul_pow 2 (a ^ a) (3 * S), ← Nat.pow_mul a a (3 * S), ← Nat.pow_mul (a + 1) a (3 * S)] at hp
      exact hp
    -- 把余量 d = C * 5 - a * (3 * S) 用 a^d ≤ (a+1)^d 吸收
    let d := C * 5 - a * (3 * S)
    have hsplit : C * 5 = a * (3 * S) + d := by dsimp only [d]; omega
    have h_a_le : a ^ d ≤ (a + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    have hbig : 2 ^ (3 * S) * a ^ (C * 5) ≤ (a + 1) ^ (C * 5) := by
      rw [hsplit, Nat.pow_add a, Nat.pow_add (a + 1)]
      have hm := Nat.mul_le_mul hbern_S h_a_le
      have ha_r : 2 ^ (3 * S) * a ^ (a * (3 * S)) * a ^ d =
          2 ^ (3 * S) * (a ^ (a * (3 * S)) * a ^ d) := by ac_rfl
      rwa [ha_r] at hm
    have h35_le_28 : 3 ^ (S * 5) ≤ 2 ^ (3 * S) * 2 ^ (S * 5) := by
      have h1 : (3 ^ 5) ^ S ≤ (2 ^ 8) ^ S := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) S
      rw [← Nat.pow_mul 3 5 S, ← Nat.pow_mul 2 8 S, Nat.mul_comm 5 S] at h1
      rw [← Nat.pow_add 2]
      have heq8 : 8 * S = 3 * S + S * 5 := by omega
      rwa [heq8] at h1
    have hcomb1 : a ^ (C * 5) * 3 ^ (S * 5) ≤ a ^ (C * 5) * (2 ^ (3 * S) * 2 ^ (S * 5)) :=
      Nat.mul_le_mul_left _ h35_le_28
    have hcomb2 : a ^ (C * 5) * (2 ^ (3 * S) * 2 ^ (S * 5)) ≤ (a + 1) ^ (C * 5) * 2 ^ (S * 5) := by
      have hm := Nat.mul_le_mul_right (2 ^ (S * 5)) hbig
      have ha_r : 2 ^ (3 * S) * a ^ (C * 5) * 2 ^ (S * 5) =
          a ^ (C * 5) * (2 ^ (3 * S) * 2 ^ (S * 5)) := by ac_rfl
      rwa [ha_r] at hm
    have hcontra := Nat.le_trans hcomb1 hcomb2
    omega

private theorem pow2_le_of_le_len2_sub_one {k x : Nat} (hx : 1 ≤ x) (hk : k ≤ len2 x - 1) :
    2 ^ k ≤ x :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk) (pow2_len2_bounds hx).2.1

/-- **3b. 旗舰定理：100% 无条件零 Rhin `971 ≤ expSumR + L₂` 强迫与真单峰 `2^485` 零 Rhin 抬升！**：
    对**一切**旋转至极小块起点 `blockX b0` 的非平凡闭合循环（**零 Rhin、零 `b.r` 限制、零 `c`-冷限制、零 `hsim`！**），
    只要 `1,252,079,937,961,456,250 ≤ blockX b0`（`< 2^61`）：
    1. **`971 ≤ expSumR (b0 :: bs) + len2 (blockX b0)`**；
    2. **`5 ^ expansiveBlockCount (b0 :: bs) * (2913 + 2 * len2 (blockX b0)) ≤ 8 ^ expansiveBlockCount (b0 :: bs) * (5 * len2 (blockX b0))`**；
    3. 若为任意零冷度真单峰循环（`expansiveBlockCount (b0 :: bs) = 1`），无条件强制 **`486 ≤ len2 (blockX b0)`**（即 **`2 ^ 485 ≤ blockX b0`**）！ -/
theorem cycle_987M_zero_rhin_expSumR_add_len2_ge_971
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hxm : 1252079937961456250 ≤ blockX b0) :
    971 ≤ expSumR (b0 :: bs) + len2 (blockX b0) ∧
    5 ^ expansiveBlockCount (b0 :: bs) * (2913 + 2 * len2 (blockX b0)) ≤
      8 ^ expansiveBlockCount (b0 :: bs) * (5 * len2 (blockX b0)) ∧
    (expansiveBlockCount (b0 :: bs) = 1 → 486 ≤ len2 (blockX b0) ∧ 2 ^ 242 * 2 ^ 243 ≤ blockX b0) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := by omega
  have hL61 : 61 ≤ len2 (blockX b0) := by
    rcases Nat.lt_or_ge (len2 (blockX b0)) 61 with hlt | hok
    · exfalso
      have hp : 2 ^ len2 (blockX b0) ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h60 : 2 ^ 60 = 1152921504606846976 := by decide
      have hhi := (pow2_len2_bounds hx0_pos).2.2
      omega
    · exact hok
  have h971 : 971 ≤ expSumR (b0 :: bs) + len2 (blockX b0) := by
    rcases Nat.lt_or_ge (expSumR (b0 :: bs) + len2 (blockX b0)) 971 with hlt971 | hok
    · exfalso
      have hrmax := cycle_every_block_r_le_expSumR_add_len2 b0 bs hpos hcyc
      have hbr : ∀ b ∈ b0 :: bs, b.r < 971 := fun b hb => Nat.lt_of_le_of_lt (hrmax b hb) hlt971
      have hcon := cycle_farey_bounded_r_contractive_linear (a := 1087)
        farey_milestone_971 (by decide) (by decide) b0 bs hpos hcyc hmin hbr (by omega)
      have hlen_split := contractiveBlockCount_add_expansiveBlockCount (b0 :: bs) (fun b hb => (hpos b hb).1)
      have hp_le := expansiveBlockCount_le_expSumR (b0 :: bs) (fun b hb => (hpos b hb).1)
      have hSexp_le : expSumR (b0 :: bs) ≤ 909 := by omega
      have hC_le : contractiveBlockCount (b0 :: bs) ≤ 592849 := by omega
      have hlen_le : (b0 :: bs).length ≤ 593758 := by omega
      have hsumR_le : sumR (b0 :: bs) ≤ 593758 * 970 := by
        have h1 := sumR_le_len_mul_max_r32 970 (b0 :: bs) (fun b hb => by have := hbr b hb; omega)
        have h2 := Nat.mul_le_mul_right 970 hlen_le
        exact Nat.le_trans h1 h2
      -- 联立 cycle_hercher_cone_987M 得 623,217,985 ≤ sumR，直接矛盾！
      have hio := validChain_iterT_and_oddCount bs b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
      have hS1 : 1 ≤ oddCount (sumRE (b0 :: bs)) (blockX b0) := by
        rw [hio.2]; simp only [sumR]; omega
      have hall_min : ∀ j < sumRE (b0 :: bs), blockX b0 ≤ iterT j (blockX b0) :=
        fun j _ => cycle_blockX_min_all_iterT b0 bs hpos hcyc hmin j
      have hcone := cycle_hercher_cone_987M hio.1 hS1 hxm hall_min
      have h623 : 623217985 ≤ sumR (b0 :: bs) := by rw [← hio.2]; exact hcone.2.2.2.1
      omega
    · exact hok
  have h85 := cycle_expSumR_sharp_pow85_bound b0 bs hpos hcyc
  have hpeak : 5 ^ expansiveBlockCount (b0 :: bs) * (2913 + 2 * len2 (blockX b0)) ≤
      8 ^ expansiveBlockCount (b0 :: bs) * (5 * len2 (blockX b0)) := by
    have hmul : 5 ^ expansiveBlockCount (b0 :: bs) * (2913 + 2 * len2 (blockX b0)) ≤
        5 ^ expansiveBlockCount (b0 :: bs) * (3 * expSumR (b0 :: bs) + 5 * len2 (blockX b0)) :=
      Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_trans hmul h85
  refine ⟨h971, hpeak, fun hP1 => ?_⟩
  rw [hP1, Nat.pow_one, Nat.pow_one] at hpeak
  have hL486 : 486 ≤ len2 (blockX b0) := by omega
  have h485_le : 242 + 243 ≤ len2 (blockX b0) - 1 := by omega
  have hpow := pow2_le_of_le_len2_sub_one hx0_pos h485_le
  rw [Nat.pow_add 2 242 243] at hpow
  exact ⟨hL486, hpow⟩

/-! ## 第四节：显式 Rhin 1987 零 `b.r` 假设全循环普遍二分坍缩主定理 -/

/-- **4a. 旗舰定理：零 `b.r` 假设、零 `c`-冷假设、零 `hsim` 的全循环普遍二分坍缩主定理（显式 Rhin 1987）**：
    彻底移除 Module 38 `bounded_r623217984_cycle_collapse_of_log23` 的全部 `b.r` 前提！
    在显式 Rhin 1987 (`Log23IrrationalityMeasure A C₁`, `A = 14, C₁ = 458`) 下，存在显式常数 `L₀, C_pow`，
    使**一切**高位非平凡闭合循环 `b0 :: bs`（`L₀ ≤ len2 (blockX b0)`）必然落入下列二者之一：
    - **分支 1（超大尺度）**：**`623,217,985 ≤ expSumR (b0 :: bs) + len2 (blockX b0)`**；
    - **分支 2（自动锐化坍缩）**：全循环自动满足 `∀ b ∈ b0 :: bs, b.r ≤ 623,217,984`，
      从而 **`expSumR` 指数由 `239` 坍缩 8.2 倍至 `2 * A + 1 = 29`**：
        **`blockX b0 ≤ C_pow * (expSumR (b0 :: bs)) ^ (2 * A + 1)`**
      且扩张峰值下界锐化 7.9 倍至 **`L / 20.72`**：
        **`25 * len2 (blockX b0) ≤ (17 * (2 * A + 1) + 25) * expansiveBlockCount (b0 :: bs)`**！ -/
theorem nontrivial_cycle_universal_dichotomy_623M_or_sharp29_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ L₀ C_pow : Nat, 1 ≤ C_pow ∧
      ∀ (b0 : Block) (bs : List Block),
        (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
        ValidChain (b0 :: bs) b0.r b0.u →
        (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
        L₀ ≤ len2 (blockX b0) →
        623217985 ≤ expSumR (b0 :: bs) + len2 (blockX b0) ∨
        (blockX b0 ≤ C_pow * (expSumR (b0 :: bs)) ^ (2 * A + 1) ∧
          25 * len2 (blockX b0) ≤ (17 * (2 * A + 1) + 25) * expansiveBlockCount (b0 :: bs)) := by
  rcases bounded_r623217984_cycle_collapse_of_log23 hlog with ⟨L₀, C_pow, hC1, hcol⟩
  refine ⟨L₀, C_pow, hC1, fun b0 bs hpos hcyc hmin hL => ?_⟩
  rcases Nat.lt_or_ge (expSumR (b0 :: bs) + len2 (blockX b0)) 623217985 with hlt | hge
  · right
    have hrmax := cycle_every_block_r_le_expSumR_add_len2 b0 bs hpos hcyc
    have hbr : ∀ b ∈ b0 :: bs, b.r ≤ 623217984 := fun b hb => by
      have := hrmax b hb; omega
    exact hcol b0 bs hpos hcyc hmin hbr hL
  · left; exact hge

end CollatzResearch
