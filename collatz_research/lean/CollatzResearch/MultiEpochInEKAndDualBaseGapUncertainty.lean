import CollatzResearch.StewartSparsityRepulsionAndOrbitMinimumInEK

/-!
# Round 31（半壁 I & 全猜想大统一）：多纪元因果锥几何天花板、`InEK` 内线性纪元计数、
# 16 位纯 `k` 无位长跨进制主下界与 Catalan / Stewart 双进制第二位零隙排斥

本模块（Module 44）在 100% 纯 Lean 4 内核（仅 `Init`，零 Mathlib、零 `sorryAx`、零穷举法证明）中
沿半壁 I × P1 × P3 深度耦合推进四组核心结果：

1. **多纪元迭代因果锥几何时间天花板（100% 无条件！）**：
   - `iterT_add_one_le_pow32`（`2^k * (iterT k x + 1) ≤ 3^k * (x + 1)`）、
     `iterT_le_pow2_mul`（`iterT k x ≤ 2^k * x`）与 `len2_iterT_le_add`（`len2 (iterT k x) ≤ k + len2 x`）；
   - `epochStep_succ_le_two_mul` & **`epochTotalTime_le_pow2_sub_one_mul`**：
     对一切 `m : Nat` 与 `1 ≤ n₀`，精确证出
     `epochStep (epochNode m n₀) ≤ 2 ^ m * (len2 n₀ - 1)` 与
     **`epochTotalTime m n₀ ≤ (2 ^ m - 1) * (len2 n₀ - 1)`**！

2. **显式 Rhin 1987（零 `PolyMinEKGrowth`！）下 `InEK` 内强制容纳线性多个完整因果锥纪元**：
   - **`orbit_minimum_linear_epochs_inside_inEK_of_log23`**：
     在单侧 Rhin 1987 (`Log23IrrationalityMeasure A C₁`, `1 ≤ A`, 可取 `A = 14, C₁ = 458`) 下，
     显式存在阈值 `L₀`，使一切满足 `L₀ ≤ len2 n₀` 的 `IsOrbitMinimum n₀`（发散尾或非平凡循环），
     取 **`m := len2 n₀ / (A + 2)`**（`A = 14 ⇒ m = ⌊L₂(n₀) / 16⌋`），全部 `m` 个连续不重叠因果锥纪元
     **完整落入 `InEK (epochTotalTime m n₀) n₀`**，从而在首次跌破选票线 `3^S < 2^k` 之前即已强制累积
     **`Ω(log₂ n₀)` 级非溢出 2D 三进制进位超额**
     `orbitOvf3Sum (epochTotalTime m n₀) n₀ + (m + 3) ≤ orbitTau3Sum (epochTotalTime m n₀) n₀`！

3. **零门槛 16 位 `InEK` 奇数步密度与纯 `k` 零终点位长模 27 / 跨进制主下界（100% 无条件！）**：
   - **`inEK_universal_16digit_odd_density`**：对一切 `InEK K n` 与 `1 ≤ k ≤ K`（零 `xmin` 门槛！），
     同时锁定 `41 * k < 65 * S_k`、`306 * k < 485 * S_k`、`15601 * k < 24727 * S_k` 与
     **`397573379 * k < 630138897 * S_k`**（16 位有效数字！）；
   - **`orbit_minimum_inEK_pure_k_mod27_and_cross_base_bounds`**：彻底消去 `S_k` 与终点位长 `L₂(T^k), L₃(T^k)`，
     对一切满足 `InEK (k + 1) n₀` 的轨道极小值证出纯 `k` 模 27 三进制下界（`2038/485 ≈ 4.202 * k`）
     与纯 `k` 零终点位长跨进制 `(s₂, s₃)` 主下界（`206384 * k + 25705 * extra2Mod16 ≤ 25705 * S2 + 40740 * S3 + const`）！

4. **无条件 Catalan 双进制数字和下界与显式 Rhin Stewart 第二位零隙不确定性原理**：
   - `digitSum3_mod2_eq`（`digitSum3 n % 2 = n % 2`）、**`digitSum3_pow2_ge_four`**（`∀ a ≥ 3, 4 ≤ digitSum3 (2^a)`）
     与 **`hammingWeight_pow3_ge_three`**（`∀ b ≥ 3, 3 ≤ hammingWeight (3^b)`，100% 无条件纯 Catalan 分解！）；
   - **`stewart_dual_base_second_digit_gap_uncertainty`**：在双侧 Rhin 1987（`A = 14, C₁ = 458`）下，
     对一切 `8 ≤ x`，记顶尾 `tail2 := x - 2^(len2 x - 1)`、`tail3 := x % 3^(len3 x - 1)`，
     则二/三进制顶零隙绝不可能同时巨大：
     `(1 ≤ tail2 ∧ 2 ^ (len2 x - 1 - len2 tail2) < 2 * C₁ * (len2 x - 1) ^ A) ∨`
     `(1 ≤ tail3 ∧ 3 ^ (len3 x - 1 - len3 tail3) < 3 * C₁ * (len2 x - 1) ^ A)`！
-/

namespace CollatzResearch

/-! ## 第一节：多纪元迭代因果锥几何时间天花板（100% 无条件） -/

/-- **1a. 单步与 `k` 步普遍 `(3/2)^k` 增长天花板**：
    对一切 `k, x : Nat`，精确成立 `2 ^ k * (iterT k x + 1) ≤ 3 ^ k * (x + 1)`！ -/
theorem iterT_add_one_le_pow32 (k x : Nat) :
    2 ^ k * (iterT k x + 1) ≤ 3 ^ k * (x + 1) := by
  induction k with
  | zero => simp [iterT]
  | succ k ih =>
    rw [iterT_succ_right, Nat.pow_succ 2 k, Nat.pow_succ 3 k]
    have hstep : ∀ y : Nat, 2 * (T y + 1) ≤ 3 * (y + 1) := by
      intro y
      unfold T
      by_cases hev : y % 2 = 0
      · simp only [hev, ↓reduceIte]; omega
      · simp only [hev, ↓reduceIte]; omega
    have h1 := Nat.mul_le_mul_left (2 ^ k) (hstep (iterT k x))
    have h2 := Nat.mul_le_mul_right 3 ih
    have hL : 2 ^ k * 2 * (T (iterT k x) + 1) = 2 ^ k * (2 * (T (iterT k x) + 1)) := by ac_rfl
    have hM : 2 ^ k * (3 * (iterT k x + 1)) = 2 ^ k * (iterT k x + 1) * 3 := by ac_rfl
    have hR : 3 ^ k * (x + 1) * 3 = 3 ^ k * 3 * (x + 1) := by ac_rfl
    rw [hL]; rw [hM] at h1; rw [hR] at h2
    exact Nat.le_trans h1 h2

/-- **1b. `k` 步普遍 `2^k` 倍增长天花板**：对一切 `1 ≤ x`，`iterT k x ≤ 2 ^ k * x`！ -/
theorem iterT_le_pow2_mul (k : Nat) {x : Nat} (hx : 1 ≤ x) :
    iterT k x ≤ 2 ^ k * x := by
  induction k with
  | zero => simp [iterT]
  | succ k ih =>
    rw [iterT_succ_right, Nat.pow_succ 2 k]
    have hpos : 1 ≤ iterT k x := iterT_pos k hx
    have hstep : T (iterT k x) ≤ 2 * iterT k x := by
      unfold T
      by_cases hev : iterT k x % 2 = 0
      · simp only [hev, ↓reduceIte]; omega
      · simp only [hev, ↓reduceIte]; omega
    have hm := Nat.mul_le_mul_left 2 ih
    have hR : 2 * (2 ^ k * x) = 2 ^ k * 2 * x := by ac_rfl
    rw [hR] at hm
    exact Nat.le_trans hstep hm

/-- **1c. 普遍二进制位长线性增长天花板**：对一切 `1 ≤ x`，`len2 (iterT k x) ≤ k + len2 x`！ -/
theorem len2_iterT_le_add (k : Nat) {x : Nat} (hx : 1 ≤ x) :
    len2 (iterT k x) ≤ k + len2 x := by
  have hx_lt : x < 2 ^ len2 x := (pow2_len2_bounds hx).2.2
  have hiter_le : iterT k x ≤ 2 ^ k * x := iterT_le_pow2_mul k hx
  have hlt : iterT k x < 2 ^ (k + len2 x) := by
    rw [Nat.pow_add 2 k (len2 x)]
    have hmul : 2 ^ k * x < 2 ^ k * 2 ^ len2 x :=
      Nat.mul_lt_mul_of_pos_left hx_lt (Nat.pow_pos (by decide))
    exact Nat.lt_of_le_of_lt hiter_le hmul
  have hy_pos : 1 ≤ iterT k x := iterT_pos k hx
  have h2lo := (pow2_len2_bounds hy_pos).2.1
  rcases Nat.lt_or_ge (k + len2 x) (len2 (iterT k x)) with hbad | hok
  · exfalso
    have hle : k + len2 x ≤ len2 (iterT k x) - 1 := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    omega
  · exact hok

/-- **1d. 单纪元步长倍增天花板**：
    对一切 `1 ≤ n₀` 与 `m : Nat`，`epochStep (epochNode (m + 1) n₀) ≤ 2 * epochStep (epochNode m n₀)`！ -/
theorem epochStep_succ_le_two_mul (m : Nat) {n₀ : Nat} (hn₀ : 1 ≤ n₀) :
    epochStep (epochNode (m + 1) n₀) ≤ 2 * epochStep (epochNode m n₀) := by
  have hxm_pos : 1 ≤ epochNode m n₀ := by
    rw [epochNode_eq_iterT]
    exact iterT_pos _ hn₀
  have hlen := len2_iterT_le_add (epochStep (epochNode m n₀)) hxm_pos
  have hL1 : 1 ≤ len2 (epochNode m n₀) := (pow2_len2_bounds hxm_pos).1
  change len2 (iterT (epochStep (epochNode m n₀)) (epochNode m n₀)) - 1 ≤
    2 * (len2 (epochNode m n₀) - 1)
  unfold epochStep at hlen ⊢
  omega

/-- **1e. 迭代因果锥多纪元累计总步数几何天花板主定理（100% 无条件！）**：
    对一切 `m : Nat` 与 `1 ≤ n₀`：
    1. `epochStep (epochNode m n₀) ≤ 2 ^ m * (len2 n₀ - 1)`；
    2. **`epochTotalTime m n₀ ≤ (2 ^ m - 1) * (len2 n₀ - 1)`**！ -/
theorem epochTotalTime_le_pow2_sub_one_mul (m : Nat) {n₀ : Nat} (hn₀ : 1 ≤ n₀) :
    epochStep (epochNode m n₀) ≤ 2 ^ m * (len2 n₀ - 1) ∧
    epochTotalTime m n₀ ≤ (2 ^ m - 1) * (len2 n₀ - 1) := by
  induction m with
  | zero =>
    simp [epochNode, epochStep, epochTotalTime]
  | succ m ih =>
    have hstep_succ := epochStep_succ_le_two_mul m hn₀
    have hstep_le : epochStep (epochNode (m + 1) n₀) ≤ 2 ^ (m + 1) * (len2 n₀ - 1) := by
      have hm := Nat.mul_le_mul_left 2 ih.1
      have hR : 2 * (2 ^ m * (len2 n₀ - 1)) = 2 ^ (m + 1) * (len2 n₀ - 1) := by
        rw [Nat.pow_succ 2 m]; ac_rfl
      rw [hR] at hm
      exact Nat.le_trans hstep_succ hm
    have htot_le : epochTotalTime (m + 1) n₀ ≤ (2 ^ (m + 1) - 1) * (len2 n₀ - 1) := by
      simp only [epochTotalTime]
      have h2m_pos : 1 ≤ 2 ^ m := Nat.pow_pos (by decide)
      have hadd : (2 ^ m - 1) * (len2 n₀ - 1) + 2 ^ m * (len2 n₀ - 1) =
          (2 ^ (m + 1) - 1) * (len2 n₀ - 1) := by
        rw [← Nat.add_mul, Nat.pow_succ 2 m]
        congr 1
        omega
      have hsum := Nat.add_le_add ih.2 ih.1
      omega
    exact ⟨hstep_le, htot_le⟩

/-! ## 第二节：显式 Rhin 1987（零 `PolyMinEKGrowth`！）下 `InEK` 内线性多个因果锥纪元 -/

/-- **2a. 旗舰主定理：`InEK` 内线性多个完整因果锥纪元与 `Ω(log₂ n₀)` 非溢出进位超额（显式 Rhin 1987）**：
    在单侧 Rhin 1987 (`Log23IrrationalityMeasure A C₁`, `1 ≤ A`, 可取 `A = 14, C₁ = 458`) 下，
    显式存在阈值 `L₀`，使一切满足 `L₀ ≤ len2 n₀` 的 `IsOrbitMinimum n₀`（发散尾或非平凡循环），
    令 **`m := len2 n₀ / (A + 2)`**（`A = 14 ⇒ m = ⌊L₂(n₀) / 16⌋`），均同步满足：
    1. `2 ≤ m` 且全部 `m` 个连续因果锥纪元完整落入 **`InEK (epochTotalTime m n₀) n₀`**；
    2. 首次跌破选票线前即已累积 **`Ω(log₂ n₀)` 非溢出 2D 三进制进位超额**：
       **`orbitOvf3Sum (epochTotalTime m n₀) n₀ + (m + 3) ≤ orbitTau3Sum (epochTotalTime m n₀) n₀`**；
    3. 每个中间纪元节点 `x_j = epochNode j n₀`（`1 ≤ j ≤ m`）均满足：
       `2 ^ epochTotalTime j n₀ < 3 ^ oddCount (epochTotalTime j n₀) n₀`、`31 ≤ x_j`、`2 ≤ hammingWeight x_j`，
       且对一切 `2 ≤ j ≤ m` 额外落入严格三进制因果锥 **`x_j < 3 ^ oddCount (epochTotalTime j n₀) n₀`**！ -/
theorem orbit_minimum_linear_epochs_inside_inEK_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (hA : 1 ≤ A) :
    ∃ L₀ : Nat, ∀ n₀ : Nat, IsOrbitMinimum n₀ → L₀ ≤ len2 n₀ →
      let m := len2 n₀ / (A + 2)
      2 ≤ m ∧
      InEK (epochTotalTime m n₀) n₀ ∧
      orbitOvf3Sum (epochTotalTime m n₀) n₀ + (m + 3) ≤
        orbitTau3Sum (epochTotalTime m n₀) n₀ ∧
      ∀ j : Nat, 1 ≤ j → j ≤ m →
        2 ^ epochTotalTime j n₀ < 3 ^ oddCount (epochTotalTime j n₀) n₀ ∧
        31 ≤ epochNode j n₀ ∧
        2 ≤ hammingWeight (epochNode j n₀) ∧
        (2 ≤ j → epochNode j n₀ < 3 ^ oddCount (epochTotalTime j n₀) n₀) := by
  rcases exists_pow2_gt_mul_pow ((A + 1) * (A + 2)) (C₁ ^ (A + 2)) with ⟨L₁, hL₁⟩
  let L₀ := max L₁ (2 * (A + 2))
  refine ⟨L₀, fun n₀ horb hL_ge => ?_⟩
  intro m
  have hn1 : 1 ≤ n₀ := by have h2 := horb.1; omega
  have hL_ge_L1 : L₁ ≤ len2 n₀ := Nat.le_trans (Nat.le_max_left _ _) hL_ge
  have hL_ge_2A : 2 * (A + 2) ≤ len2 n₀ := Nat.le_trans (Nat.le_max_right _ _) hL_ge
  have hm2 : 2 ≤ m := by
    dsimp only [m]
    have hdm := Nat.div_add_mod (len2 n₀) (A + 2)
    have hmod := Nat.mod_lt (len2 n₀) (by omega : 0 < A + 2)
    rcases Nat.lt_or_ge (len2 n₀ / (A + 2)) 2 with hlt | hok
    · exfalso
      have hle1 : len2 n₀ / (A + 2) ≤ 1 := by omega
      have hm_le : (A + 2) * (len2 n₀ / (A + 2)) ≤ A + 2 := by
        have := Nat.mul_le_mul_left (A + 2) hle1; simpa using this
      omega
    · exact hok
  have hm_mul : m * (A + 2) ≤ len2 n₀ := by
    dsimp only [m]
    have h := Nat.div_add_mod (len2 n₀) (A + 2)
    rw [Nat.mul_comm (A + 2) (len2 n₀ / (A + 2))] at h
    omega
  have hK_poly : C₁ * (epochTotalTime m n₀) ^ (A + 1) ≤ 2 * n₀ := by
    have hKm_le : epochTotalTime m n₀ ≤ 2 ^ m * len2 n₀ := by
      have hceil := (epochTotalTime_le_pow2_sub_one_mul m hn1).2
      have h1 : (2 ^ m - 1) * (len2 n₀ - 1) ≤ 2 ^ m * len2 n₀ :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      exact Nat.le_trans hceil h1
    have hpow_le : C₁ * (epochTotalTime m n₀) ^ (A + 1) ≤
        C₁ * 2 ^ (m * (A + 1)) * (len2 n₀) ^ (A + 1) := by
      have hp := Nat.pow_le_pow_left hKm_le (A + 1)
      rw [Nat.mul_pow (2 ^ m) (len2 n₀) (A + 1), ← Nat.pow_mul 2 m (A + 1)] at hp
      have hm := Nat.mul_le_mul_left C₁ hp
      have ha : C₁ * (2 ^ (m * (A + 1)) * (len2 n₀) ^ (A + 1)) =
          C₁ * 2 ^ (m * (A + 1)) * (len2 n₀) ^ (A + 1) := by ac_rfl
      rwa [ha] at hm
    have h2lo : 2 ^ (len2 n₀ - 1) ≤ n₀ := (pow2_len2_bounds hn1).2.1
    have h2L_le : 2 ^ len2 n₀ ≤ 2 * n₀ := by
      have hL1p : 1 ≤ len2 n₀ := (pow2_len2_bounds hn1).1
      have hs : len2 n₀ = (len2 n₀ - 1) + 1 := by omega
      conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm _ 2]
      omega
    have hgt := hL₁ (len2 n₀) hL_ge_L1
    have hpow_lt : (C₁ * 2 ^ (m * (A + 1)) * (len2 n₀) ^ (A + 1)) ^ (A + 2) <
        (2 ^ len2 n₀) ^ (A + 2) := by
      rw [Nat.mul_pow (C₁ * 2 ^ (m * (A + 1))) ((len2 n₀) ^ (A + 1)) (A + 2),
          Nat.mul_pow C₁ (2 ^ (m * (A + 1))) (A + 2),
          ← Nat.pow_mul 2 (m * (A + 1)) (A + 2),
          ← Nat.pow_mul (len2 n₀) (A + 1) (A + 2),
          ← Nat.pow_mul 2 (len2 n₀) (A + 2)]
      have hexp_le : m * (A + 1) * (A + 2) ≤ (A + 1) * len2 n₀ := by
        have h1 : m * (A + 1) * (A + 2) = (A + 1) * (m * (A + 2)) := by ac_rfl
        rw [h1]
        exact Nat.mul_le_mul_left (A + 1) hm_mul
      have h2m_le : 2 ^ (m * (A + 1) * (A + 2)) ≤ 2 ^ ((A + 1) * len2 n₀) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hexp_le
      have hL_split : len2 n₀ * (A + 2) = len2 n₀ + (A + 1) * len2 n₀ := by
        rw [Nat.mul_comm (len2 n₀) (A + 2)]
        have : A + 2 = 1 + (A + 1) := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      have h2L_gt : C₁ ^ (A + 2) * (len2 n₀) ^ ((A + 1) * (A + 2)) < 2 ^ len2 n₀ := by
        have hle : 2 ^ (len2 n₀ - 1) ≤ 2 ^ len2 n₀ :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have hcomb : C₁ ^ (A + 2) * 2 ^ (m * (A + 1) * (A + 2)) * (len2 n₀) ^ ((A + 1) * (A + 2)) <
          2 ^ len2 n₀ * 2 ^ ((A + 1) * len2 n₀) := by
        have ha : C₁ ^ (A + 2) * 2 ^ (m * (A + 1) * (A + 2)) * (len2 n₀) ^ ((A + 1) * (A + 2)) =
            (C₁ ^ (A + 2) * (len2 n₀) ^ ((A + 1) * (A + 2))) * 2 ^ (m * (A + 1) * (A + 2)) := by ac_rfl
        rw [ha]
        exact Nat.lt_of_le_of_lt
          (Nat.mul_le_mul_left _ h2m_le)
          (Nat.mul_lt_mul_of_pos_right h2L_gt (Nat.pow_pos (by decide)))
      rw [hL_split, Nat.pow_add 2]
      exact hcomb
    have hlin_le : C₁ * 2 ^ (m * (A + 1)) * (len2 n₀) ^ (A + 1) ≤ 2 ^ len2 n₀ := by
      rcases Nat.lt_or_ge (2 ^ len2 n₀) (C₁ * 2 ^ (m * (A + 1)) * (len2 n₀) ^ (A + 1)) with hbad | hok
      · exfalso
        have hp := Nat.pow_le_pow_left (Nat.le_of_lt hbad) (A + 2)
        omega
      · exact hok
    exact Nat.le_trans hpow_le (Nat.le_trans hlin_le h2L_le)
  have hIn : InEK (epochTotalTime m n₀) n₀ :=
    orbit_minimum_poly_inEK_of_log23 hlog hA horb hK_poly
  have hdef := (orbit_minimum_iterated_epochs_all_defect_master horb m).2.2.2 (by omega)
  refine ⟨hm2, hIn, hdef, fun j hj1 hjm => ?_⟩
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
  have hKj_le : epochTotalTime j n₀ ≤ epochTotalTime m n₀ := hmono j m hjm
  have h31_n0 := (orbit_minimum_hammingWeight_ge_five horb).2
  have hK1_ge : len2 n₀ - 1 ≤ epochTotalTime j n₀ := by
    have h1 := hmono 1 j hj1
    simp only [epochTotalTime, epochNode, epochStep, Nat.zero_add] at h1
    exact h1
  have hL2_ge5 : 5 ≤ len2 n₀ := by
    rcases Nat.lt_or_ge (len2 n₀) 5 with hlt | hok
    · exfalso
      have hp : 2 ^ len2 n₀ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hhi := (pow2_len2_bounds hn1).2.2
      omega
    · exact hok
  have hKj_pos : 1 ≤ epochTotalTime j n₀ := by omega
  have h2lt3 : 2 ^ epochTotalTime j n₀ < 3 ^ oddCount (epochTotalTime j n₀) n₀ :=
    hIn (epochTotalTime j n₀) hKj_pos hKj_le
  have hx_ge31 : 31 ≤ epochNode j n₀ := by
    rw [epochNode_eq_iterT]
    exact Nat.le_trans h31_n0 (horb.2 _)
  have hhw2 : 2 ≤ hammingWeight (epochNode j n₀) := by
    rw [epochNode_eq_iterT]
    exact no_pow2_on_orbit_minimum horb _
  refine ⟨h2lt3, hx_ge31, hhw2, fun hj2 => ?_⟩
  have hK2_le : epochTotalTime 2 n₀ ≤ epochTotalTime j n₀ := hmono 2 j hj2
  have hx1_ge31 : 31 ≤ epochNode 1 n₀ := by
    rw [epochNode_eq_iterT]
    exact Nat.le_trans h31_n0 (horb.2 _)
  have hL2_x1 : 5 ≤ len2 (epochNode 1 n₀) := by
    rcases Nat.lt_or_ge (len2 (epochNode 1 n₀)) 5 with hlt | hok
    · exfalso
      have hp : 2 ^ len2 (epochNode 1 n₀) ≤ 2 ^ 4 :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hhi := (pow2_len2_bounds (by omega : 1 ≤ epochNode 1 n₀)).2.2
      omega
    · exact hok
  have hK2_ge_L2 : len2 n₀ ≤ epochTotalTime j n₀ := by
    have h2eq : epochTotalTime 2 n₀ = (len2 n₀ - 1) + (len2 (epochNode 1 n₀) - 1) := by
      simp [epochTotalTime, epochNode, epochStep]
    omega
  rw [epochNode_eq_iterT]
  exact (trajectory_causal_cone_lt_pow3 hK2_ge_L2).1

/-! ## 第三节：零门槛 16 位 `InEK` 奇数步密度与纯 `k` 无终点位长跨进制主下界（100% 无条件） -/

private theorem pow_strict_mono_r31 {a b m : Nat} (hm : 1 ≤ m) (hab : a < b) : a ^ m < b ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hab
    | succ m' =>
      have hrec := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_le hrec (Nat.le_of_lt hab) (by omega)

private theorem upper_slope_of_pow2_lt_pow3 {pU qU k S : Nat}
    (hb : FareyBracket pL qL pU qU) (hk : 1 ≤ k) (h2lt3 : 2 ^ k < 3 ^ S) :
    k * qU < S * pU := by
  have hS1 : 1 ≤ S := by
    rcases Nat.eq_zero_or_pos S with rfl | hp
    · simp only [Nat.pow_zero] at h2lt3
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      omega
    · exact hp
  have h1 : (2 ^ k) ^ qU < (3 ^ S) ^ qU := pow_strict_mono_r31 hb.hqU h2lt3
  have h2 : (3 ^ qU) ^ S < (2 ^ pU) ^ S := pow_strict_mono_r31 hS1 hb.hU
  rw [← Nat.pow_mul 2 k qU, ← Nat.pow_mul 3 S qU] at h1
  rw [← Nat.pow_mul 3 qU S, ← Nat.pow_mul 2 pU S, Nat.mul_comm qU S] at h2
  have hlt := Nat.lt_trans h1 h2
  rcases Nat.lt_or_ge (k * qU) (S * pU) with hok | hbad
  · exact hok
  · exfalso
    have hbad' : pU * S ≤ k * qU := by rw [Nat.mul_comm pU S]; exact hbad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hbad'
    omega

/-- **3a. 一切 `InEK K n` 轨道的零门槛 16 位 `log₃ 2` 严格奇数步密度定理（100% 无条件！）**：
    对**一切**满足 `InEK K n` 的正整数 `n` 与每一步 `1 ≤ k ≤ K`（零 `xmin` 门槛、零 Rhin！）：
    `41 * k < 65 * S_k`、`306 * k < 485 * S_k`、`15601 * k < 24727 * S_k` 且
    **`397573379 * k < 630138897 * S_k`**（16 位有效数字！）！ -/
theorem inEK_universal_16digit_odd_density {K k n : Nat}
    (hIn : InEK K n) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    41 * k < 65 * oddCount k n ∧
    306 * k < 485 * oddCount k n ∧
    15601 * k < 24727 * oddCount k n ∧
    397573379 * k < 630138897 * oddCount k n := by
  have h2lt3 : 2 ^ k < 3 ^ oddCount k n := hIn k hk1 hkK
  have h1 := upper_slope_of_pow2_lt_pow3 farey_milestone_94.bracket hk1 h2lt3
  have h2 := upper_slope_of_pow2_lt_pow3 farey_milestone_971.bracket hk1 h2lt3
  have h3 := upper_slope_of_pow2_lt_pow3 farey_milestone_47468.bracket hk1 h2lt3
  have h4 := upper_slope_of_pow2_lt_pow3 farey_milestone_623217985.bracket hk1 h2lt3
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **3b. 旗舰定理：统一轨道极小值 `InEK` 窗口上的纯 `k` 零终点位长模 27 与跨进制主下界（100% 无条件！）**：
    对一切 `IsOrbitMinimum n₀` 与任意满足 `InEK (k + 1) n₀` 的步数 `k`（记 `y₀ := T n₀`，自动满足 `y₀ % 3 ≠ 0`），
    彻底消去 `oddCount` 与终点位长 `L₂(T^k y₀), L₃(T^k y₀)`：
    1. **纯 `k` 模 27 三进制下界（`2038/485 ≈ 4.202 * k`）**：
       `485 * (digitSum3 y₀ + 2 * len3 y₀ + 2 * phi27Odd (iterT k y₀)) + 2038 * k ≤`
       `  485 * (digitSum3 (iterT k y₀) + 2 * len3 (iterT k y₀) + 2 * phi27Odd y₀ + orbitS3Sum k y₀) + 2314`；
    2. **纯 `k` 零终点位长跨进制 `(s₂, s₃)` 主下界（`206384/485 ≈ 425.534 * k`）**：
       `485 * (168 * phi27Odd (iterT k y₀) + 53 * hammingWeight (iterT k y₀) + 84 * digitSum3 y₀ + 168 * len3 y₀)`
       `  + 206384 * k + 25705 * orbitExtra2Mod16Sum k y₀ ≤`
       `  485 * (168 * phi27Odd y₀ + 53 * hammingWeight y₀ + 84 * digitSum3 (iterT k y₀) + 106 * len2 y₀ + 166)`
       `  + 25705 * orbitS2Sum k y₀ + 40740 * orbitS3Sum k y₀ + 184942`！ -/
theorem orbit_minimum_inEK_pure_k_mod27_and_cross_base_bounds {n₀ k : Nat}
    (horb : IsOrbitMinimum n₀) (hIn : InEK (k + 1) n₀) :
    let y₀ := T n₀
    485 * (digitSum3 y₀ + 2 * len3 y₀ + 2 * phi27Odd (iterT k y₀)) + 2038 * k ≤
      485 * (digitSum3 (iterT k y₀) + 2 * len3 (iterT k y₀) + 2 * phi27Odd y₀ + orbitS3Sum k y₀) + 2314 ∧
    485 * (168 * phi27Odd (iterT k y₀) + 53 * hammingWeight (iterT k y₀) + 84 * digitSum3 y₀ + 168 * len3 y₀) +
        206384 * k + 25705 * orbitExtra2Mod16Sum k y₀ ≤
      485 * (168 * phi27Odd y₀ + 53 * hammingWeight y₀ + 84 * digitSum3 (iterT k y₀) + 106 * len2 y₀ + 166) +
        25705 * orbitS2Sum k y₀ + 40740 * orbitS3Sum k y₀ + 184942 := by
  intro y₀
  have h31 := (orbit_minimum_hammingWeight_ge_five horb).2
  have hodd0 : n₀ % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one n₀ with h0 | h1
    · exfalso
      have hT : iterT 1 n₀ = n₀ / 2 := by simp [iterT, T, h0]
      have hge := horb.2 1
      omega
    · exact h1
  have hy0_nd3 : y₀ % 3 ≠ 0 := by
    dsimp only [y₀]
    unfold T
    have hne0 : ¬ (n₀ % 2 = 0) := by omega
    simp only [hne0, ↓reduceIte]
    omega
  have hy0_ge31 : 31 ≤ y₀ := by
    have h1 : y₀ = iterT 1 n₀ := rfl
    rw [h1]
    exact Nat.le_trans h31 (horb.2 1)
  have hge_all : ∀ j : Nat, 31 ≤ iterT j y₀ := by
    intro j
    have heq : iterT j y₀ = iterT (1 + j) n₀ := by
      rw [iterT_add]; rfl
    rw [heq]
    exact Nat.le_trans h31 (horb.2 (1 + j))
  have hS_split : oddCount (k + 1) n₀ = 1 + oddCount k y₀ := by
    have h1k : k + 1 = 1 + k := by omega
    rw [h1k, oddCount_add]
    have ho1 : oddCount 1 n₀ = 1 := by simp [oddCount, parity, iterT, hodd0]
    rw [ho1]; rfl
  have hslope := (inEK_universal_16digit_odd_density hIn (by omega : 1 ≤ k + 1) (Nat.le_refl _)).2.1
  rw [hS_split] at hslope
  have h306 : 306 * k ≤ 485 * oddCount k y₀ + 178 := by omega
  have hmod27 := orbit_mod27_13S_4k_budget (k := k) (n := y₀) hy0_nd3
    (fun j _ => Nat.le_trans (by decide : 27 ≤ 31) (hge_all (j + 1)))
  have hcross := orbit_cross_base_mod27_odd_dominant_master (k := k) (n := y₀)
    (by omega) hy0_nd3
    (fun j _ => Nat.le_trans (by decide : 17 ≤ 31) (hge_all j))
    (fun j _ => Nat.le_trans (by decide : 27 ≤ 31) (hge_all (j + 1)))
  constructor
  · omega
  · omega

/-! ## 第四节：无条件 Catalan 双进制数字和下界与显式 Rhin Stewart 第二位零隙排斥 -/

private theorem digitSum3_step_r31 {n : Nat} (hn : 0 < n) :
    digitSum3 n = digitSum3 (n / 3) + n % 3 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [digitSum3, Nat.add_comm]

/-- **4a. 三进制数字和奇偶守恒（100% 无条件！）**：对一切 `n : Nat`，`digitSum3 n % 2 = n % 2`！ -/
theorem digitSum3_mod2_eq : ∀ n : Nat, digitSum3 n % 2 = n % 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [digitSum3]
    · have hdiv_lt : n / 3 < n := Nat.div_lt_self hpos (by decide)
      have hrec := ih (n / 3) hdiv_lt
      have hsp : n = 3 * (n / 3) + n % 3 := by omega
      have hds : digitSum3 n = digitSum3 (n / 3) + n % 3 := digitSum3_step_r31 hpos
      omega

private theorem digitSum3_eq_zero_iff : ∀ n : Nat, digitSum3 n = 0 → n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h0
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rfl
    · have hds : digitSum3 n = digitSum3 (n / 3) + n % 3 := digitSum3_step_r31 hpos
      have hq0 : digitSum3 (n / 3) = 0 := by omega
      have hr0 : n % 3 = 0 := by omega
      have hq_eq0 := ih (n / 3) (Nat.div_lt_self hpos (by decide)) hq0
      omega

private theorem exists_pow3_of_digitSum3_eq_one :
    ∀ n : Nat, digitSum3 n = 1 → ∃ b : Nat, n = 3 ^ b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [digitSum3] at h1; omega
    · have hds : digitSum3 n = digitSum3 (n / 3) + n % 3 := digitSum3_step_r31 hpos
      have hr_lt : n % 3 < 3 := Nat.mod_lt n (by decide)
      rcases Nat.eq_zero_or_pos (n % 3) with hr0 | hr_pos
      · have hq1 : digitSum3 (n / 3) = 1 := by omega
        rcases ih (n / 3) (Nat.div_lt_self hpos (by decide)) hq1 with ⟨b, hb⟩
        refine ⟨b + 1, ?_⟩
        rw [Nat.pow_succ, ← hb]
        omega
      · have hr1 : n % 3 = 1 := by omega
        have hq0 : digitSum3 (n / 3) = 0 := by omega
        have hq_eq0 := digitSum3_eq_zero_iff (n / 3) hq0
        refine ⟨0, ?_⟩
        rw [Nat.pow_zero]; omega

private theorem pow3_mod8_cases : ∀ b : Nat, 3 ^ b % 8 = 1 ∨ 3 ^ b % 8 = 3 := by
  intro b
  induction b with
  | zero => left; decide
  | succ b ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h1 | h3
    · right; rw [h1]
    · left; rw [h3]

private theorem pow2_mod3_ne_zero : ∀ a : Nat, 2 ^ a % 3 ≠ 0 := by
  intro a
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    omega

/-- **4b. 无条件 Catalan 2 的幂三进制数字和下界**：对一切 `3 ≤ a`，**`4 ≤ digitSum3 (2 ^ a)`**！ -/
theorem digitSum3_pow2_ge_four {a : Nat} (ha : 3 ≤ a) :
    4 ≤ digitSum3 (2 ^ a) := by
  have h2ge8 : 8 ≤ 2 ^ a := by
    have : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    simpa using this
  have h2_mod8 : 2 ^ a % 8 = 0 := by
    have hs : a = (a - 3) + 3 := by omega
    rw [hs, Nat.pow_add 2 (a - 3) 3]
    have h8 : 2 ^ 3 = 8 := rfl
    rw [h8, Nat.mul_mod_left]
  have h2_ev : 2 ^ a % 2 = 0 := by omega
  have hds_ev : digitSum3 (2 ^ a) % 2 = 0 := by rw [digitSum3_mod2_eq, h2_ev]
  have hds_pos : 1 ≤ digitSum3 (2 ^ a) := by
    rcases Nat.eq_zero_or_pos (digitSum3 (2 ^ a)) with h0 | hp
    · exfalso; have := digitSum3_eq_zero_iff (2 ^ a) h0; omega
    · exact hp
  rcases Nat.lt_or_ge (digitSum3 (2 ^ a)) 4 with hlt4 | hok
  · exfalso
    have hds2 : digitSum3 (2 ^ a) = 2 := by omega
    have hds_eq : digitSum3 (2 ^ a) = digitSum3 (2 ^ a / 3) + 2 ^ a % 3 :=
      digitSum3_step_r31 (by omega)
    have hnd3 : 2 ^ a % 3 ≠ 0 := pow2_mod3_ne_zero a
    have hr_lt : 2 ^ a % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases Nat.lt_or_ge (2 ^ a % 3) 2 with hr1_lt | hr2_ge
    · have hr1 : 2 ^ a % 3 = 1 := by omega
      have hq1 : digitSum3 (2 ^ a / 3) = 1 := by omega
      rcases exists_pow3_of_digitSum3_eq_one (2 ^ a / 3) hq1 with ⟨b, hb⟩
      have heq : 2 ^ a = 3 ^ (b + 1) + 1 := by
        rw [Nat.pow_succ, ← hb]; omega
      have h3m8 := pow3_mod8_cases (b + 1)
      omega
    · have hr2 : 2 ^ a % 3 = 2 := by omega
      have hq0 : digitSum3 (2 ^ a / 3) = 0 := by omega
      have hq_eq0 := digitSum3_eq_zero_iff (2 ^ a / 3) hq0
      omega
  · exact hok

private theorem pow2_dvd_mod4_eq2_eq_two :
    ∀ (a d : Nat), d ∣ 2 ^ a → d % 4 = 2 → d = 2 := by
  intro a
  induction a with
  | zero =>
    intro d hd h4
    rcases hd with ⟨c, hc⟩
    simp only [Nat.pow_zero] at hc
    cases d with
    | zero => omega
    | succ d' =>
      cases d' with
      | zero => omega
      | succ d'' =>
        cases c with
        | zero => simp at hc
        | succ c' =>
          have hge : 2 * 1 ≤ (d'' + 1 + 1) * (c' + 1) := Nat.mul_le_mul (by omega) (by omega)
          omega
  | succ a ih =>
    intro d hd h4
    have h2d : d = 2 * (d / 2) := by omega
    have hq_odd : (d / 2) % 2 = 1 := by omega
    rcases hd with ⟨c, hc⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, h2d, Nat.mul_assoc] at hc
    have hcancel : (d / 2) * c = 2 ^ a := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hc.symm
    have hq_dvd : (d / 2) ∣ 2 ^ a := ⟨c, hcancel.symm⟩
    have hodd_dvd_pow2 : ∀ (m g : Nat), g % 2 = 1 → g ∣ 2 ^ m → g = 1 := by
      intro m
      induction m with
      | zero =>
        intro g _ hg
        rcases hg with ⟨u, hu⟩
        simp only [Nat.pow_zero] at hu
        cases g with
        | zero => simp at hu
        | succ g' =>
          cases g' with
          | zero => rfl
          | succ g'' =>
            cases u with
            | zero => simp at hu
            | succ u' =>
              have hge : 2 * 1 ≤ (g'' + 1 + 1) * (u' + 1) := Nat.mul_le_mul (by omega) (by omega)
              omega
      | succ m ihm =>
        intro g hgo hg
        have hcop : ∀ u, u ∣ g → u ∣ 2 → u = 1 := by
          intro u hug hu2
          rcases hug with ⟨v, hv⟩
          rcases hu2 with ⟨w, hw⟩
          have hm := Nat.mul_mod u v 2
          rw [← hv, hgo] at hm
          rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
          · rw [hu0] at hm; simp at hm
          · cases u with
            | zero => simp at hu1
            | succ u' =>
              cases u' with
              | zero => rfl
              | succ u'' =>
                cases w with
                | zero => simp at hw
                | succ w' =>
                  have hge : (u'' + 1 + 1) * 1 ≤ (u'' + 1 + 1) * (w' + 1) :=
                    Nat.mul_le_mul_left _ (by omega)
                  omega
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2] at hg
        exact ihm g hgo (euclid_coprime_dvd hcop hg)
    have hq1 := hodd_dvd_pow2 a (d / 2) hq_odd hq_dvd
    omega

private theorem pow3_mod4_cases : ∀ b : Nat, 3 ^ b % 4 = if b % 2 = 0 then 1 else 3 := by
  intro b
  induction b with
  | zero => decide
  | succ b ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases hpar : b % 2 = 0
    · have hpar' : ¬ ((b + 1) % 2 = 0) := by omega
      rw [if_pos hpar, if_neg hpar']
    · have hpar' : (b + 1) % 2 = 0 := by omega
      rw [if_neg hpar, if_pos hpar']

private theorem exists_pow2_of_hammingWeight_eq_one_r31 :
    ∀ n : Nat, hammingWeight n = 1 → ∃ t : Nat, n = 2 ^ t := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hw
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [hammingWeight_zero] at hw; omega
    · rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · have hsp : n = 2 * (n / 2) := by omega
        have hwq : hammingWeight (n / 2) = 1 := by
          conv at hw => lhs; rw [hsp, hammingWeight_two_mul]
          exact hw
        rcases ih (n / 2) (Nat.div_lt_self hn_pos (by decide)) hwq with ⟨t, ht⟩
        refine ⟨t + 1, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, ← ht]; exact hsp
      · have hsp : n = 2 * (n / 2) + 1 := by omega
        have hwq : hammingWeight (n / 2) = 0 := by
          conv at hw => lhs; rw [hsp, hammingWeight_two_mul_add_one]
          omega
        have hq0 : n / 2 = 0 := by
          have haux : ∀ x : Nat, hammingWeight x = 0 → x = 0 := by
            intro x
            induction x using Nat.strongRecOn with
            | ind x ihx =>
              intro hx0
              rcases Nat.eq_zero_or_pos x with rfl | hxp
              · rfl
              · rcases Nat.mod_two_eq_zero_or_one x with hxe | hxo
                · have hsx : x = 2 * (x / 2) := by omega
                  have hxq : hammingWeight (x / 2) = 0 := by
                    conv at hx0 => lhs; rw [hsx, hammingWeight_two_mul]
                    exact hx0
                  have := ihx (x / 2) (Nat.div_lt_self hxp (by decide)) hxq
                  omega
                · have hsx : x = 2 * (x / 2) + 1 := by omega
                  conv at hx0 => lhs; rw [hsx, hammingWeight_two_mul_add_one]
                  omega
          exact haux (n / 2) hwq
        refine ⟨0, ?_⟩
        rw [Nat.pow_zero]; omega

/-- **4c. 无条件 Catalan 3 的幂二进制汉明权下界**：
    对一切 `3 ≤ b`，**`3 ≤ hammingWeight (3 ^ b)`**（纯初等 Catalan 分解，零 Rhin、零穷举！）！ -/
theorem hammingWeight_pow3_ge_three {b : Nat} (hb : 3 ≤ b) :
    3 ≤ hammingWeight (3 ^ b) := by
  have h3ge27 : 27 ≤ 3 ^ b := by
    have : 3 ^ 3 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide : 0 < 3) hb
    simpa using this
  have h3_odd : 3 ^ b % 2 = 1 := by
    have h4 := pow3_mod4_cases b
    by_cases hpar : b % 2 = 0
    · rw [if_pos hpar] at h4; omega
    · rw [if_neg hpar] at h4; omega
  have hsp : 3 ^ b = 2 * (3 ^ b / 2) + 1 := by omega
  have hhw_sp : hammingWeight (3 ^ b) = hammingWeight (3 ^ b / 2) + 1 := by
    conv => lhs; rw [hsp, hammingWeight_two_mul_add_one]
  have hq_pos : 1 ≤ 3 ^ b / 2 := by omega
  have hhw_q1 : 1 ≤ hammingWeight (3 ^ b / 2) := by
    rcases Nat.eq_zero_or_pos (hammingWeight (3 ^ b / 2)) with h0 | hp
    · exfalso
      have haux : ∀ x : Nat, hammingWeight x = 0 → x = 0 := by
        intro x
        induction x using Nat.strongRecOn with
        | ind x ihx =>
          intro hx0
          rcases Nat.eq_zero_or_pos x with rfl | hxp
          · rfl
          · rcases Nat.mod_two_eq_zero_or_one x with hxe | hxo
            · have hsx : x = 2 * (x / 2) := by omega
              have hxq : hammingWeight (x / 2) = 0 := by
                conv at hx0 => lhs; rw [hsx, hammingWeight_two_mul]
                exact hx0
              have := ihx (x / 2) (Nat.div_lt_self hxp (by decide)) hxq
              omega
            · have hsx : x = 2 * (x / 2) + 1 := by omega
              conv at hx0 => lhs; rw [hsx, hammingWeight_two_mul_add_one]
              omega
      have := haux (3 ^ b / 2) h0
      omega
    · exact hp
  rcases Nat.lt_or_ge (hammingWeight (3 ^ b / 2)) 2 with hlt2 | hok
  · exfalso
    have hq1 : hammingWeight (3 ^ b / 2) = 1 := by omega
    rcases exists_pow2_of_hammingWeight_eq_one_r31 (3 ^ b / 2) hq1 with ⟨t, ht⟩
    let a := t + 1
    have hcat : 3 ^ b - 1 = 2 ^ a := by
      dsimp only [a]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, ← ht]
      omega
    by_cases hpar : b % 2 = 0
    · -- b = 2 * m, m ≥ 2 ⇒ (3^m - 1) * (3^m + 1) = 2^a，两因子恰差 2 必有一者 % 4 = 2 ⇒ 等于 2，矛盾！
      let m := b / 2
      have hm2 : 2 ≤ m := by dsimp only [m]; omega
      have hb2m : b = 2 * m := by dsimp only [m]; omega
      have h3m_ge9 : 9 ≤ 3 ^ m := by
        have : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide : 0 < 3) hm2
        simpa using this
      have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ a := by
        have hsq : 3 ^ b = 3 ^ m * 3 ^ m := by
          rw [hb2m, Nat.two_mul, Nat.pow_add 3 m m]
        have hdiff : (3 ^ m - 1) * (3 ^ m + 1) = 3 ^ m * 3 ^ m - 1 := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_sub_right_distrib, Nat.one_mul]
          have hge1 : 3 ^ m ≤ 3 ^ m * 3 ^ m := Nat.le_mul_of_pos_right _ (by omega)
          omega
        rw [hdiff, ← hsq, hcat]
      have hm4 := pow3_mod4_cases m
      by_cases hmpar : m % 2 = 0
      · rw [if_pos hmpar] at hm4
        have hd : (3 ^ m + 1) ∣ 2 ^ a := ⟨3 ^ m - 1, by rw [Nat.mul_comm, hfac]⟩
        have heq2 := pow2_dvd_mod4_eq2_eq_two a (3 ^ m + 1) hd (by omega)
        omega
      · rw [if_neg hmpar] at hm4
        have hd : (3 ^ m - 1) ∣ 2 ^ a := ⟨3 ^ m + 1, hfac.symm⟩
        have heq2 := pow2_dvd_mod4_eq2_eq_two a (3 ^ m - 1) hd (by omega)
        omega
    · -- b 奇 ⇒ (3^b - 1) % 4 = 2 ⇒ 2^a = 2 ⇒ 3^b = 3，与 27 ≤ 3^b 矛盾！
      have hb4 := pow3_mod4_cases b
      rw [if_neg hpar] at hb4
      have heq2 := pow2_dvd_mod4_eq2_eq_two a (3 ^ b - 1) ⟨1, by rw [Nat.mul_one, hcat]⟩ (by omega)
      omega
  · omega

/-- **4d. 旗舰定理：显式双侧 Rhin 1987 下的 Stewart (1980) 双进制第二位零隙不确定性原理**：
    对**一切**整数 `8 ≤ x`，记 `tail2 := x - 2 ^ (len2 x - 1)`、`tail3 := x % 3 ^ (len3 x - 1)`，
    在双侧 Rhin 1987 (`TwoSidedLog23IrrationalityMeasure A C₁`, 可取 `A = 14, C₁ = 458`) 下，
    `x` 的顶部二进制零隙 `g₂ = (len2 x - 1) - len2 tail2` 与顶部三进制零隙 `g₃ = (len3 x - 1) - len3 tail3`
    绝不可能同时巨大：
      `(1 ≤ tail2 ∧ 2 ^ (len2 x - 1 - len2 tail2) < 2 * C₁ * (len2 x - 1) ^ A) ∨`
      `(1 ≤ tail3 ∧ 3 ^ (len3 x - 1 - len3 tail3) < 3 * C₁ * (len2 x - 1) ^ A)`！ -/
theorem stewart_dual_base_second_digit_gap_uncertainty {A C₁ x : Nat}
    (hlog : TwoSidedLog23IrrationalityMeasure A C₁) (hx8 : 8 ≤ x) :
    let tail2 := x - 2 ^ (len2 x - 1)
    let tail3 := x % 3 ^ (len3 x - 1)
    (1 ≤ tail2 ∧ 2 ^ (len2 x - 1 - len2 tail2) < 2 * C₁ * (len2 x - 1) ^ A) ∨
    (1 ≤ tail3 ∧ 3 ^ (len3 x - 1 - len3 tail3) < 3 * C₁ * (len2 x - 1) ^ A) := by
  intro tail2 tail3
  have hb2 := pow2_len2_bounds (by omega : 1 ≤ x)
  have hb3 := pow3_len3_bounds (by omega : 1 ≤ x)
  have hunc := stewart_two_sided_top_gap_uncertainty hlog hx8
  rcases hunc with h2case | h3case
  · left
    have ht2_pos : 1 ≤ tail2 := by
      rcases Nat.eq_zero_or_pos tail2 with h0 | hp
      · exfalso; dsimp only [tail2] at h0; rw [h0, Nat.mul_zero] at h2case; omega
      · exact hp
    have ht2_lt : tail2 < 2 ^ len2 tail2 := (pow2_len2_bounds ht2_pos).2.2
    have hL_le : len2 tail2 ≤ len2 x - 1 := by
      have h2x_lt : x < 2 * 2 ^ (len2 x - 1) := by
        have h1 := hb2.1
        have hs : len2 x = (len2 x - 1) + 1 := by omega
        have hhi := hb2.2.2
        rw [hs, Nat.pow_succ, Nat.mul_comm _ 2] at hhi
        exact hhi
      have ht2_bound : tail2 < 2 ^ (len2 x - 1) := by dsimp only [tail2]; omega
      have hlo := (pow2_len2_bounds ht2_pos).2.1
      rcases Nat.lt_or_ge (len2 x - 1) (len2 tail2) with hbad | hok
      · exfalso
        have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : len2 x - 1 ≤ len2 tail2 - 1)
        omega
      · exact hok
    have hpow_mul : 2 ^ (len2 x - 1 - len2 tail2) * 2 ^ len2 tail2 = 2 ^ (len2 x - 1) := by
      rw [← Nat.pow_add 2, Nat.sub_add_cancel hL_le]
    have hlt_mul : 2 ^ (len2 x - 1 - len2 tail2) * 2 ^ len2 tail2 <
        (2 * C₁ * (len2 x - 1) ^ A) * 2 ^ len2 tail2 := by
      rw [hpow_mul]
      have h1 : 2 ^ (len2 x - 1) < (2 * C₁ * (len2 x - 1) ^ A) * tail2 :=
        Nat.lt_of_le_of_lt hb2.2.1 h2case
      have h2 : (2 * C₁ * (len2 x - 1) ^ A) * tail2 ≤
          (2 * C₁ * (len2 x - 1) ^ A) * 2 ^ len2 tail2 :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt ht2_lt)
      exact Nat.lt_of_lt_of_le h1 h2
    exact ⟨ht2_pos, Nat.lt_of_mul_lt_mul_right hlt_mul⟩
  · right
    have ht3_pos : 1 ≤ tail3 := by
      rcases Nat.eq_zero_or_pos tail3 with h0 | hp
      · exfalso; dsimp only [tail3] at h0; rw [h0, Nat.mul_zero] at h3case; omega
      · exact hp
    have ht3_lt : tail3 < 3 ^ len3 tail3 := (pow3_len3_bounds ht3_pos).2.2
    have hL_le : len3 tail3 ≤ len3 x - 1 := by
      have ht3_bound : tail3 < 3 ^ (len3 x - 1) :=
        Nat.mod_lt x (Nat.pow_pos (by decide))
      have hlo := (pow3_len3_bounds ht3_pos).2.1
      rcases Nat.lt_or_ge (len3 x - 1) (len3 tail3) with hbad | hok
      · exfalso
        have hp := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : len3 x - 1 ≤ len3 tail3 - 1)
        omega
      · exact hok
    have hpow_mul : 3 ^ (len3 x - 1 - len3 tail3) * 3 ^ len3 tail3 = 3 ^ (len3 x - 1) := by
      rw [← Nat.pow_add 3, Nat.sub_add_cancel hL_le]
    have hlt_mul : 3 ^ (len3 x - 1 - len3 tail3) * 3 ^ len3 tail3 <
        (3 * C₁ * (len2 x - 1) ^ A) * 3 ^ len3 tail3 := by
      rw [hpow_mul]
      have h1 : 3 ^ (len3 x - 1) < (3 * C₁ * (len2 x - 1) ^ A) * tail3 :=
        Nat.lt_of_le_of_lt hb3.2.1 h3case
      have h2 : (3 * C₁ * (len2 x - 1) ^ A) * tail3 ≤
          (3 * C₁ * (len2 x - 1) ^ A) * 3 ^ len3 tail3 :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt ht3_lt)
      exact Nat.lt_of_lt_of_le h1 h2
    exact ⟨ht3_pos, Nat.lt_of_mul_lt_mul_right hlt_mul⟩

end CollatzResearch
