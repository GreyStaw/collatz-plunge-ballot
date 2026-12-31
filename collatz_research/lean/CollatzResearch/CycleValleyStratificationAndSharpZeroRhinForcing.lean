import CollatzResearch.CycleMinBoundaryRigidityAndDualBaseCRT
import CollatzResearch.OrbitMinimumStrictEscapeAndZeroRhinPrefixForcing
import CollatzResearch.WaveCocycleLTE
import CollatzResearch.FareyTowerAndZeroRhinCycleExclusion

/-!
# Round 33 (Part I)：循环局部极值（谷/峰）分层、全深度 3-adic LTE 等价锁与零 Rhin 锐化 `1246 / 2^817` 强迫

本模块在 Round 32 基础上，严格遵循**非枚举、零乞题、零 `PolyMinEKGrowth`、零 `hsim`**原则，
建立三组纯代数结构主定理：

1. **块跃迁全深度 3-adic LTE 双向等价锁与同时双进制谷底 CRT 刚性（100% 无条件！）**：
   - `block_transition_pow3_iff_lte`：彻底移除 Module 11 `block_transition_pow3_lock` 对入点 `3^v ∣ u` 的依赖，
     对一切合法块跃迁 `2^(e + r') * u' + 1 = 3^r * u + 2^e`（`1 ≤ r, 1 ≤ e`）及全部深度 `1 ≤ w ≤ r`，
     建立**精确双向等价**：**`3 ^ w ∣ u' ↔ 2 * 3 ^ (w - 1) ∣ e`**！
   - `block_transition_dual_base_valley_lock`：把上述 3-adic LTE 等价锁与 2-adic `2^{r'} ∣ (x' + 1)` 合并，
     推出 `(2 ^ b_out.r * 3 ^ w) ∣ (blockX b_out + 1) ↔ 2 * 3 ^ (w - 1) ∣ b_in.e` 及双进制谷底 CRT 唯一性
     `(2 ^ b_out.r * 3 ^ b_in.r) ∣ natAbsDiff (blockX b_out) y`；
   - `expansive_block_slope_and_mod4`：一切扩张块无条件满足 `2 ≤ b.r ∧ 5 * b.e < 3 * b.r ∧ blockX b % 4 = 3`。

2. **循环局部极值（谷/峰）精确分层与离散 Morse 守恒（100% 无条件！）**：
   - `cyclic_valley_eq_peak_count`：对任意非空块循环 `b0 :: bs`，精确守恒
     **`cyclicValleyCount b0 bs = cyclicPeakCount b0 bs`**，且同时受控于
     `cyclicValleyCount b0 bs ≤ expansiveBlockCount (b0 :: bs)` 与 `cyclicValleyCount b0 bs ≤ contractiveBlockCount (b0 :: bs)`；
   - `nontrivial_cycle_valley_stratification`：对旋转至全局极小值且 `b0` 严格扩张的任意闭合循环，
     锁死 `1 ≤ cyclicValleyCount = cyclicPeakCount`，并对循环中的**每一个谷底跃迁 `(b_in, b_out)`**
     （包括全局极小值谷底 `(b_last, b0)`）同步施加扩张斜率 `5 * b_out.e < 3 * b_out.r`、
     `blockX b_out % 4 = 3`、全深度 `w ≤ b_in.r` 3-adic LTE 双向锁与 `(2 ^ b_out.r * 3 ^ b_in.r)` CRT 刚性！

3. **四阶二项纯 `Nat` 锐化 `(1+1/a)^a ≥ 27/10`、`17*C < 7*a*S` 紧线界、半渐近分数 `FareyMilestone 1636` 与零 Rhin `1246 / 2^817` 旗舰强迫**：
   - `pow_succ_ge_27_div_10_mul_pow`：纯 `Nat` 零除法四阶二项归纳证出 `150 ≤ a → 27 * a ^ a ≤ 10 * (a + 1) ^ a`；
   - `cycle_farey_bounded_r_contractive_sharp_17_7`：将 Round 32 零 Rhin 收缩块线界由 `3/5 = 0.600` 锐化至
     **`17 * contractiveBlockCount < 7 * a * expSumR`**（`7/17 = 0.4118`，距解析极限 `ln(3/2) = 0.4055` 仅差 `1.5%`！）；
   - `farey_milestone_1636`：零 `native_decide` 认证半渐近分数里程碑 `FareyMilestone 1054 665 1539 971 1636 1022`；
   - `cycle_987M_zero_rhin_sharp_1246_and_multipeak_master`（旗舰定理，零 Rhin、零 `b.r` 限制、零 `c`-冷、同 `< 2^61` 门槛！）：
     - 全循环通用下界由 `971` 抬升 `+28.3%` 至 **`1246 ≤ expSumR (b0 :: bs) + len2 (blockX b0)`**；
     - 零冷真单峰循环（`P_exp = 1`）由 `486 (2^485)` 暴涨 **`2^{332} ≈ 10^{100}` 倍**至 **`818 ≤ len2 (blockX b0)`（`2^817 ≤ blockX b0`）**；
     - 零冷 2-峰循环（`P_exp = 2`）无条件强制 **`398 ≤ len2 (blockX b0)`（`2^397 ≤ blockX b0`）**；
     - 零冷 3-峰循环（`P_exp = 3`）无条件强制 **`216 ≤ len2 (blockX b0)`（`2^215 ≤ blockX b0`）**！
-/

namespace CollatzResearch

/-! ## 第一节：块跃迁全深度 3-adic LTE 双向等价锁与同时双进制谷底 CRT 刚性 -/

private theorem pow3_coprime_pow2_r33 :
    ∀ (w k d : Nat), d ∣ 3 ^ w → d ∣ 2 ^ k → d = 1 := by
  intro w k d hd3 hd2
  by_cases hd1 : d = 1
  · exact hd1
  · exfalso
    have h3odd : ∀ m : Nat, 3 ^ m % 2 = 1 := by
      intro m
      induction m with
      | zero => decide
      | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    have hd_odd : d % 2 = 1 := by
      rcases hd3 with ⟨q, hq⟩
      have hm := Nat.mul_mod d q 2
      rw [← hq, h3odd w] at hm
      by_cases h0 : d % 2 = 0
      · rw [h0] at hm; simp at hm
      · omega
    have hpow2 : ∀ m x : Nat, d ∣ 2 ^ m * x → d ∣ x := by
      intro m
      induction m with
      | zero => intro x hx; simpa using hx
      | succ m ih =>
        intro x hx
        have hstep : d ∣ 2 * (2 ^ m * x) := by
          rw [Nat.pow_succ] at hx
          have : 2 ^ m * 2 * x = 2 * (2 ^ m * x) := by ac_rfl
          rwa [← this]
        rcases hstep with ⟨q, hq⟩
        have hq_ev : q % 2 = 0 := by
          have hm := Nat.mul_mod d q 2
          have h0 : (d * q) % 2 = 0 := by rw [← hq]; omega
          rw [hd_odd] at hm; omega
        have hq_eq : q = 2 * (q / 2) := by omega
        rw [hq_eq] at hq
        have h2q : d * (2 * (q / 2)) = 2 * (d * (q / 2)) := by ac_rfl
        rw [h2q] at hq
        exact ih x ⟨q / 2, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq⟩
    have hd_one : d ∣ 1 := hpow2 k 1 (by simpa using hd2)
    have := Nat.dvd_one.mp hd_one
    exact hd1 this

private theorem pow3_dvd_pow3_of_le_r33 {w r : Nat} (hwr : w ≤ r) : 3 ^ w ∣ 3 ^ r := by
  refine ⟨3 ^ (r - w), ?_⟩
  rw [← Nat.pow_add 3 w (r - w)]
  congr 1; omega

private theorem pow2_mod3_r33 :
    ∀ e : Nat, 2 ^ e % 3 = if e % 2 = 0 then 1 else 2 := by
  intro e
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    by_cases he : e % 2 = 0
    · rw [if_pos he] at ih
      have h1 : ¬ ((e + 1) % 2 = 0) := by omega
      rw [if_neg h1, ih]
    · rw [if_neg he] at ih
      have h0 : (e + 1) % 2 = 0 := by omega
      rw [if_pos h0, ih]

private theorem pow3_dvd_iff_pow2_sub_one_r33 {w e : Nat} (hw : 1 ≤ w) (he : 1 ≤ e) :
    3 ^ w ∣ (2 ^ e - 1) ↔ 2 * 3 ^ (w - 1) ∣ e := by
  have hw_eq : (w - 1) + 1 = w := by omega
  constructor
  · intro hdvd
    have h3dvd : 3 ∣ (2 ^ e - 1) := by
      have h1 : 3 ^ 1 ∣ 3 ^ w := pow3_dvd_pow3_of_le_r33 hw
      rw [Nat.pow_one] at h1
      exact Nat.dvd_trans h1 hdvd
    have he_even : e % 2 = 0 := by
      have h2m := pow2_mod3_r33 e
      have h2pos : 1 ≤ 2 ^ e := Nat.pow_pos (by decide)
      rcases h3dvd with ⟨q, hq⟩
      by_cases he0 : e % 2 = 0
      · exact he0
      · rw [if_neg he0] at h2m
        omega
    let a := e / 2
    have hea : e = 2 * a := by dsimp only [a]; omega
    have ha_pos : 1 ≤ a := by dsimp only [a]; omega
    rw [hea, ← hw_eq] at hdvd
    have ha_dvd : 3 ^ (w - 1) ∣ a := (lte_3_pow2_even_iff (w - 1) a ha_pos).mp hdvd
    rcases ha_dvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hea, ht]; ac_rfl
  · intro he_dvd
    rcases he_dvd with ⟨t, ht⟩
    have ha_pos : 1 ≤ 3 ^ (w - 1) * t := by
      rcases Nat.eq_zero_or_pos (3 ^ (w - 1) * t) with h0 | hp
      · rw [Nat.mul_assoc, h0] at ht; omega
      · exact hp
    have hea : e = 2 * (3 ^ (w - 1) * t) := by rw [ht]; ac_rfl
    have hback := (lte_3_pow2_even_iff (w - 1) (3 ^ (w - 1) * t) ha_pos).mpr ⟨t, rfl⟩
    rw [hw_eq, ← hea] at hback
    exact hback

/-- **1a. 块跃迁全深度 3-adic LTE 双向等价主定理（100% 无条件、零入点估值前提！）**：
    对一切合法块跃迁 `2 ^ (e + r') * u' + 1 = 3 ^ r * u + 2 ^ e`（`1 ≤ r`, `1 ≤ e`）
    以及全部深度 `1 ≤ w ≤ r`，无条件精确双向等价：
      **`3 ^ w ∣ u' ↔ 2 * 3 ^ (w - 1) ∣ e`**！ -/
theorem block_transition_pow3_iff_lte {r e r' u u' w : Nat}
    (he : 1 ≤ e) (hw : 1 ≤ w) (hwr : w ≤ r)
    (htr : 2 ^ (e + r') * u' + 1 = 3 ^ r * u + 2 ^ e) :
    3 ^ w ∣ u' ↔ 2 * 3 ^ (w - 1) ∣ e := by
  have h2e_pos : 1 ≤ 2 ^ e := Nat.pow_pos (by decide)
  have heq : 2 ^ (e + r') * u' = 3 ^ r * u + (2 ^ e - 1) := by omega
  have h3ru : 3 ^ w ∣ 3 ^ r * u :=
    Nat.dvd_trans (pow3_dvd_pow3_of_le_r33 hwr) ⟨u, rfl⟩
  have hiff1 : 3 ^ w ∣ u' ↔ 3 ^ w ∣ (2 ^ e - 1) := by
    constructor
    · intro hu'
      have hlhs : 3 ^ w ∣ 2 ^ (e + r') * u' := by
        rcases hu' with ⟨t, ht⟩
        exact ⟨2 ^ (e + r') * t, by rw [ht]; ac_rfl⟩
      rcases hlhs with ⟨x, hx⟩
      rcases h3ru with ⟨y, hy⟩
      refine ⟨x - y, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    · intro hsub
      have hlhs : 3 ^ w ∣ 2 ^ (e + r') * u' := by
        rw [heq]
        exact Nat.dvd_add h3ru hsub
      exact euclid_coprime_dvd (pow3_coprime_pow2_r33 w (e + r')) hlhs
  exact Iff.trans hiff1 (pow3_dvd_iff_pow2_sub_one_r33 hw he)

private theorem coprime_mul_dvd_r33 {A B N : Nat}
    (hcop : ∀ d, d ∣ A → d ∣ B → d = 1) (hA : A ∣ N) (hB : B ∣ N) :
    (A * B) ∣ N := by
  rcases hA with ⟨q, rfl⟩
  have hBq : B ∣ q := euclid_coprime_dvd (fun d hdB hdA => hcop d hdA hdB) hB
  rcases hBq with ⟨t, rfl⟩
  exact ⟨t, by ac_rfl⟩

/-- **1b. 同时双进制块跃迁/谷底锁与 `(2^{r_out}, 3^{r_in})` CRT 唯一性（100% 无条件！）**：
    对任意合法相邻块跃迁 `b_in → b_out`（`1 ≤ b_in.r, 1 ≤ b_in.e, 1 ≤ b_out.r, 1 ≤ b_out.u`）：
    1. `2 ^ b_in.e * blockX b_out + 1 = 3 ^ b_in.r * b_in.u`；
    2. `2 ^ b_out.r ∣ (blockX b_out + 1)` 且 `3 ^ b_in.r ∣ (2 ^ b_in.e * blockX b_out + 1)`；
    3. 全深度双进制 LTE 双向等价：对一切 `1 ≤ w ≤ b_in.r`，
       **`(2 ^ b_out.r * 3 ^ w) ∣ (blockX b_out + 1) ↔ 2 * 3 ^ (w - 1) ∣ b_in.e`**；
    4. **双进制谷底 CRT 刚性**：任何 `y` 若满足 `2 ^ b_out.r ∣ (y + 1)` 与 `3 ^ b_in.r ∣ (2 ^ b_in.e * y + 1)`，
       则必满足 **`(2 ^ b_out.r * 3 ^ b_in.r) ∣ natAbsDiff (blockX b_out) y`**！ -/
theorem block_transition_dual_base_valley_lock {b_in b_out : Block}
    (hin_e : 1 ≤ b_in.e) (hout_u : 1 ≤ b_out.u)
    (htr : 2 ^ (b_in.e + b_out.r) * b_out.u + 1 = 3 ^ b_in.r * b_in.u + 2 ^ b_in.e) :
    2 ^ b_in.e * blockX b_out + 1 = 3 ^ b_in.r * b_in.u ∧
    2 ^ b_out.r ∣ (blockX b_out + 1) ∧
    3 ^ b_in.r ∣ (2 ^ b_in.e * blockX b_out + 1) ∧
    (∀ w : Nat, 1 ≤ w → w ≤ b_in.r →
      ((2 ^ b_out.r * 3 ^ w) ∣ (blockX b_out + 1) ↔ 2 * 3 ^ (w - 1) ∣ b_in.e)) ∧
    (∀ y : Nat,
      2 ^ b_out.r ∣ (y + 1) →
      3 ^ b_in.r ∣ (2 ^ b_in.e * y + 1) →
      (2 ^ b_out.r * 3 ^ b_in.r) ∣ natAbsDiff (blockX b_out) y) := by
  have hpos_xu : 1 ≤ 2 ^ b_out.r * b_out.u := Nat.mul_pos (Nat.pow_pos (by decide)) hout_u
  have hx_add1 : blockX b_out + 1 = 2 ^ b_out.r * b_out.u := by
    dsimp only [blockX]; omega
  have hx_eq : 2 ^ b_in.e * blockX b_out + 1 = 3 ^ b_in.r * b_in.u := by
    dsimp only [blockX]
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hpow : 2 ^ (b_in.e + b_out.r) * b_out.u = 2 ^ b_in.e * (2 ^ b_out.r * b_out.u) := by
      rw [Nat.pow_add 2 b_in.e b_out.r]; ac_rfl
    rw [hpow] at htr
    have hle : 2 ^ b_in.e ≤ 2 ^ b_in.e * (2 ^ b_out.r * b_out.u) :=
      Nat.le_mul_of_pos_right _ hpos_xu
    omega
  have h2dvd : 2 ^ b_out.r ∣ (blockX b_out + 1) := ⟨b_out.u, hx_add1⟩
  have h3dvd : 3 ^ b_in.r ∣ (2 ^ b_in.e * blockX b_out + 1) := ⟨b_in.u, hx_eq⟩
  refine ⟨hx_eq, h2dvd, h3dvd, fun w hw hwr => ?_, fun y hy2 hy3 => ?_⟩
  · have hiff_u : (2 ^ b_out.r * 3 ^ w) ∣ (blockX b_out + 1) ↔ 3 ^ w ∣ b_out.u := by
      rw [hx_add1]
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have h2pos : 0 < 2 ^ b_out.r := Nat.pow_pos (by decide)
        have hR : 2 ^ b_out.r * 3 ^ w * t = 2 ^ b_out.r * (3 ^ w * t) := by ac_rfl
        rw [hR] at ht
        exact Nat.eq_of_mul_eq_mul_left h2pos ht
      · rintro ⟨t, ht⟩
        exact ⟨t, by rw [ht]; ac_rfl⟩
    exact Iff.trans hiff_u (block_transition_pow3_iff_lte hin_e hw hwr htr)
  · have hord : ∀ a b : Nat, a ≤ b →
        2 ^ b_out.r ∣ (a + 1) → 2 ^ b_out.r ∣ (b + 1) →
        3 ^ b_in.r ∣ (2 ^ b_in.e * a + 1) → 3 ^ b_in.r ∣ (2 ^ b_in.e * b + 1) →
        2 ^ b_out.r ∣ (b - a) ∧ 3 ^ b_in.r ∣ (b - a) := by
      intro a b hab ha2 hb2 ha3 hb3
      constructor
      · rcases ha2 with ⟨qa, hqa⟩
        rcases hb2 with ⟨qb, hqb⟩
        refine ⟨qb - qa, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      · rcases ha3 with ⟨qa, hqa⟩
        rcases hb3 with ⟨qb, hqb⟩
        have hmul_le : 2 ^ b_in.e * a ≤ 2 ^ b_in.e * b := Nat.mul_le_mul_left _ hab
        have heq : 2 ^ b_in.e * (b - a) = 3 ^ b_in.r * (qb - qa) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; omega
        exact euclid_coprime_dvd (pow3_coprime_pow2_r33 b_in.r b_in.e) ⟨qb - qa, heq⟩
    have hboth : 2 ^ b_out.r ∣ natAbsDiff (blockX b_out) y ∧
        3 ^ b_in.r ∣ natAbsDiff (blockX b_out) y := by
      unfold natAbsDiff
      by_cases hle : blockX b_out ≤ y
      · simp only [hle, ↓reduceIte]
        exact hord (blockX b_out) y hle h2dvd hy2 h3dvd hy3
      · simp only [hle, ↓reduceIte]
        exact hord y (blockX b_out) (by omega) hy2 h2dvd hy3 h3dvd
    exact coprime_mul_dvd_r33
      (fun d hd2 hd3 => pow3_coprime_pow2_r33 b_in.r b_out.r d hd3 hd2)
      hboth.1 hboth.2

private theorem lt_of_pow2_lt_pow2_r33 {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  rcases Nat.lt_or_ge a b with hok | hge
  · exact hok
  · exfalso
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    omega

/-- **1c. 扩张块普遍斜率与模 4 锁死定理（100% 无条件！）**：
    对一切严格扩张块 `2 ^ (b.r + b.e) < 3 ^ b.r`（`1 ≤ b.r, 1 ≤ b.e, 1 ≤ b.u`），无条件成立：
      **`2 ≤ b.r ∧ 5 * b.e < 3 * b.r ∧ blockX b % 4 = 3`**！ -/
theorem expansive_block_slope_and_mod4 {b : Block}
    (hr : 1 ≤ b.r) (he : 1 ≤ b.e) (hu : 1 ≤ b.u)
    (hexp : 2 ^ (b.r + b.e) < 3 ^ b.r) :
    2 ≤ b.r ∧ 5 * b.e < 3 * b.r ∧ blockX b % 4 = 3 := by
  have hr2 : 2 ≤ b.r := by
    rcases Nat.lt_or_ge b.r 2 with h1 | hok
    · exfalso
      have hr1 : b.r = 1 := by omega
      rw [hr1] at hexp
      have h4 : 2 ^ 2 ≤ 2 ^ (1 + b.e) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h22 : 2 ^ 2 = 4 := by decide
      have h31 : 3 ^ 1 = 3 := by decide
      omega
    · exact hok
  have hslope : 5 * b.e < 3 * b.r := by
    have hpow5 : (2 ^ (b.r + b.e)) ^ 5 < (3 ^ b.r) ^ 5 := by
      have hlt_pow : ∀ m x y : Nat, 1 ≤ m → x < y → x ^ m < y ^ m := by
        intro m
        induction m with
        | zero => intro _ _ hm; omega
        | succ m ih =>
          intro x y _ hxy
          cases m with
          | zero => simpa using hxy
          | succ m' =>
            have hrec := ih x y (by omega) hxy
            rw [Nat.pow_succ, Nat.pow_succ]
            exact Nat.mul_lt_mul_of_lt_of_le hrec (Nat.le_of_lt hxy) (by omega)
      exact hlt_pow 5 _ _ (by decide) hexp
    rw [← Nat.pow_mul 2 (b.r + b.e) 5, ← Nat.pow_mul 3 b.r 5] at hpow5
    have h35 : 3 ^ (b.r * 5) ≤ 2 ^ (8 * b.r) := by
      have h1 : (3 ^ 5) ^ b.r ≤ (2 ^ 8) ^ b.r := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) b.r
      rw [← Nat.pow_mul 3 5 b.r, ← Nat.pow_mul 2 8 b.r, Nat.mul_comm 5 b.r] at h1
      exact h1
    have hlt2 : 2 ^ ((b.r + b.e) * 5) < 2 ^ (8 * b.r) := Nat.lt_of_lt_of_le hpow5 h35
    have hexp_lt : (b.r + b.e) * 5 < 8 * b.r := lt_of_pow2_lt_pow2_r33 hlt2
    omega
  have hmod4 : blockX b % 4 = 3 := by
    dsimp only [blockX]
    have hsplit : b.r = (b.r - 2) + 2 := by omega
    have h4dvd : 4 ∣ 2 ^ b.r * b.u := by
      refine ⟨2 ^ (b.r - 2) * b.u, ?_⟩
      conv => lhs; rw [hsplit, Nat.pow_add 2 (b.r - 2) 2]
      have h22 : 2 ^ 2 = 4 := by decide
      rw [h22]; ac_rfl
    have hge4 : 4 ≤ 2 ^ b.r * b.u := by
      have h2r : 4 ≤ 2 ^ b.r := by
        have : 2 ^ 2 ≤ 2 ^ b.r := Nat.pow_le_pow_right (by decide : 0 < 2) hr2
        simpa using this
      have : 4 * 1 ≤ 2 ^ b.r * b.u := Nat.mul_le_mul h2r hu
      omega
    rcases h4dvd with ⟨q, hq⟩
    rw [hq]; omega
  exact ⟨hr2, hslope, hmod4⟩

/-! ## 第二节：循环局部极值（谷/峰）精确分层与离散 Morse 守恒 -/

/-- 块扩张布尔判别函数。 -/
def isExpansiveBlock (b : Block) : Bool :=
  decide (2 ^ (b.r + b.e) < 3 ^ b.r)

/-- 布尔链上相邻状态跃迁 `(a → b)` 计数。 -/
def countBoolTrans (a b : Bool) : Bool → List Bool → Nat
  | _, [] => 0
  | prev, curr :: rest =>
    (if prev == a && curr == b then 1 else 0) + countBoolTrans a b curr rest

/-- 非空布尔链末元素。 -/
def lastBool : Bool → List Bool → Bool
  | x0, [] => x0
  | _, x1 :: rest => lastBool x1 rest

/-- 非空块循环的局部谷底（收缩 → 扩张跃迁，含首尾回环）计数。 -/
def cyclicValleyCount (b0 : Block) (bs : List Block) : Nat :=
  let x0 := isExpansiveBlock b0
  let xs := bs.map isExpansiveBlock
  let xl := lastBool x0 xs
  countBoolTrans false true x0 xs + (if !xl && x0 then 1 else 0)

/-- 非空块循环的局部峰值（扩张 → 收缩跃迁，含首尾回环）计数。 -/
def cyclicPeakCount (b0 : Block) (bs : List Block) : Nat :=
  let x0 := isExpansiveBlock b0
  let xs := bs.map isExpansiveBlock
  let xl := lastBool x0 xs
  countBoolTrans true false x0 xs + (if xl && !x0 then 1 else 0)

private theorem countBoolTrans_telescoping :
    ∀ (xs : List Bool) (x0 : Bool),
      countBoolTrans false true x0 xs + (if x0 then 1 else 0) =
      countBoolTrans true false x0 xs + (if lastBool x0 xs then 1 else 0) := by
  intro xs
  induction xs with
  | nil =>
    intro x0
    simp [countBoolTrans, lastBool]
  | cons curr rest ih =>
    intro x0
    have hrec := ih curr
    simp only [countBoolTrans, lastBool]
    cases x0 <;> cases curr <;> simp at hrec ⊢ <;> omega

private theorem countBoolTrans_ft_le_trueCount :
    ∀ (bs : List Block) (prev : Bool),
      countBoolTrans false true prev (bs.map isExpansiveBlock) ≤ expansiveBlockCount bs := by
  intro bs
  induction bs with
  | nil => intro _; simp [countBoolTrans, expansiveBlockCount]
  | cons b rest ih =>
    intro prev
    simp only [List.map_cons, countBoolTrans, expansiveBlockCount]
    have hrec := ih (isExpansiveBlock b)
    by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
    · have hb : isExpansiveBlock b = true := by simp [isExpansiveBlock, hexp]
      rw [hb] at hrec
      simp only [hexp, hb, ↓reduceIte]
      cases prev <;> simp <;> omega
    · have hb : isExpansiveBlock b = false := by simp [isExpansiveBlock, hexp]
      rw [hb] at hrec
      simp only [hexp, hb, ↓reduceIte]
      cases prev <;> simp <;> omega

private theorem countBoolTrans_tf_le_falseCount :
    ∀ (bs : List Block) (prev : Bool),
      (∀ b ∈ bs, 1 ≤ b.r) →
      countBoolTrans true false prev (bs.map isExpansiveBlock) ≤ contractiveBlockCount bs := by
  intro bs
  induction bs with
  | nil => intro _ _; simp [countBoolTrans, contractiveBlockCount]
  | cons b rest ih =>
    intro prev hpos
    simp only [List.map_cons, countBoolTrans, contractiveBlockCount]
    have hb1 := hpos b (List.mem_cons_self _ _)
    have hrec := ih (isExpansiveBlock b) (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
    by_cases hcon : 3 ^ b.r < 2 ^ (b.r + b.e)
    · have hnot : ¬ (2 ^ (b.r + b.e) < 3 ^ b.r) := by omega
      have hb : isExpansiveBlock b = false := by simp [isExpansiveBlock, hnot]
      rw [hb] at hrec
      simp only [hcon, hb, ↓reduceIte]
      cases prev <;> simp <;> omega
    · have hne := pow2_ne_pow3_of_pos (e := b.e) hb1
      have hexp : 2 ^ (b.r + b.e) < 3 ^ b.r := by omega
      have hb : isExpansiveBlock b = true := by simp [isExpansiveBlock, hexp]
      rw [hb] at hrec
      simp only [hcon, hb, ↓reduceIte]
      cases prev <;> simp <;> omega

/-- **2a. 离散 Morse 循环谷峰守恒主定理（100% 无条件，对一切非空块循环！）**：
    对任意非空块列 `b0 :: bs`（`∀ b, 1 ≤ b.r`），无条件成立：
    1. **精确谷峰相等**：**`cyclicValleyCount b0 bs = cyclicPeakCount b0 bs`**；
    2. **上界夹紧**：`cyclicValleyCount b0 bs ≤ expansiveBlockCount (b0 :: bs)` 且
       `cyclicValleyCount b0 bs ≤ contractiveBlockCount (b0 :: bs)`！ -/
theorem cyclic_valley_eq_peak_count (b0 : Block) (bs : List Block)
    (hr : ∀ b ∈ b0 :: bs, 1 ≤ b.r) :
    cyclicValleyCount b0 bs = cyclicPeakCount b0 bs ∧
    cyclicValleyCount b0 bs ≤ expansiveBlockCount (b0 :: bs) ∧
    cyclicValleyCount b0 bs ≤ contractiveBlockCount (b0 :: bs) := by
  have heq : cyclicValleyCount b0 bs = cyclicPeakCount b0 bs := by
    unfold cyclicValleyCount cyclicPeakCount
    dsimp only
    have htel := countBoolTrans_telescoping (bs.map isExpansiveBlock) (isExpansiveBlock b0)
    cases h0 : isExpansiveBlock b0
    · rw [h0] at htel
      cases hl : lastBool false (bs.map isExpansiveBlock)
      · rw [hl] at htel; simp at htel ⊢; omega
      · rw [hl] at htel; simp at htel ⊢; omega
    · rw [h0] at htel
      cases hl : lastBool true (bs.map isExpansiveBlock)
      · rw [hl] at htel; simp at htel ⊢; omega
      · rw [hl] at htel; simp at htel ⊢; omega
  have hle_E : cyclicValleyCount b0 bs ≤ expansiveBlockCount (b0 :: bs) := by
    unfold cyclicValleyCount
    dsimp only
    simp only [expansiveBlockCount]
    have htail := countBoolTrans_ft_le_trueCount bs (isExpansiveBlock b0)
    by_cases hexp : 2 ^ (b0.r + b0.e) < 3 ^ b0.r
    · have hb : isExpansiveBlock b0 = true := by simp [isExpansiveBlock, hexp]
      rw [hb] at htail ⊢
      simp only [hexp, ↓reduceIte]
      cases lastBool true (bs.map isExpansiveBlock) <;> simp <;> omega
    · have hb : isExpansiveBlock b0 = false := by simp [isExpansiveBlock, hexp]
      rw [hb] at htail ⊢
      simp only [hexp, ↓reduceIte, Bool.and_false, Bool.false_eq_true, Nat.add_zero]
      omega
  have hle_C : cyclicValleyCount b0 bs ≤ contractiveBlockCount (b0 :: bs) := by
    rw [heq]
    unfold cyclicPeakCount
    dsimp only
    simp only [contractiveBlockCount]
    have hb0r := hr b0 (List.mem_cons_self _ _)
    have htail := countBoolTrans_tf_le_falseCount bs (isExpansiveBlock b0)
      (fun x hx => hr x (List.mem_cons_of_mem _ hx))
    by_cases hcon : 3 ^ b0.r < 2 ^ (b0.r + b0.e)
    · have hnot : ¬ (2 ^ (b0.r + b0.e) < 3 ^ b0.r) := by omega
      have hb : isExpansiveBlock b0 = false := by simp [isExpansiveBlock, hnot]
      rw [hb] at htail ⊢
      simp only [hcon, ↓reduceIte]
      cases lastBool false (bs.map isExpansiveBlock) <;> simp <;> omega
    · have hne := pow2_ne_pow3_of_pos (e := b0.e) hb0r
      have hexp : 2 ^ (b0.r + b0.e) < 3 ^ b0.r := by omega
      have hb : isExpansiveBlock b0 = true := by simp [isExpansiveBlock, hexp]
      rw [hb] at htail ⊢
      simp only [hcon, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true, Nat.add_zero]
      omega
  exact ⟨heq, hle_E, hle_C⟩

private theorem lastBool_map_append_singleton :
    ∀ (bs : List Block) (b0 b_last : Block) (init : List Block),
      b0 :: bs = init ++ [b_last] →
      lastBool (isExpansiveBlock b0) (bs.map isExpansiveBlock) = isExpansiveBlock b_last := by
  intro bs
  induction bs with
  | nil =>
    intro b0 b_last init h
    cases init with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      rw [h.1]; rfl
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at h
      have hlen := congrArg List.length h.2
      simp at hlen
  | cons y rest ih =>
    intro b0 b_last init h
    cases init with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      cases h.2
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at h
      simp only [List.map_cons, lastBool]
      exact ih y b_last zs h.2

private theorem validChain_adjacent_transition :
    ∀ (bs : List Block) (r_end u_end : Nat) (b_in b_out : Block) (l1 l2 : List Block),
      ValidChain bs r_end u_end →
      bs = l1 ++ b_in :: b_out :: l2 →
      2 ^ (b_in.e + b_out.r) * b_out.u + 1 = 3 ^ b_in.r * b_in.u + 2 ^ b_in.e := by
  intro bs
  induction bs with
  | nil =>
    intro _ _ _ _ l1 _ _ heq
    cases l1 <;> simp at heq
  | cons x rest ih =>
    intro r_end u_end b_in b_out l1 l2 hvc heq
    cases l1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact hvc.2.1
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, hrest⟩
      cases rest with
      | nil =>
        cases zs <;> simp at hrest
      | cons y tail =>
        exact ih r_end u_end b_in b_out zs l2 hvc.2.2 hrest

/-- **2b. 旗舰定理：非平凡循环谷底分层与全谷底同时双进制 LTE/CRT 锁（100% 无条件！）**：
    对任意旋转至全局极小值 `blockX b0`（`2 ≤ blockX b0`）且离场块 `b0` 严格扩张的闭合循环
    （`987M` 零 Rhin 与显式 Rhin 均自动满足此条件！）：
    1. `1 ≤ cyclicValleyCount b0 bs ∧ cyclicValleyCount b0 bs = cyclicPeakCount b0 bs` 且
       `cyclicValleyCount b0 bs ≤ expansiveBlockCount (b0 :: bs) ∧ cyclicValleyCount b0 bs ≤ contractiveBlockCount (b0 :: bs)`；
    2. **全局极小值谷底 `(b_last, b0)`** 满足收缩入场、扩张离场（`2 ≤ b0.r`, `5 * b0.e < 3 * b0.r`, `blockX b0 % 4 = 3`）、
       全深度 3-adic LTE 双向等价 `(2 ^ b0.r * 3 ^ w) ∣ (blockX b0 + 1) ↔ 2 * 3 ^ (w - 1) ∣ b_last.e`（`∀ 1 ≤ w ≤ b_last.r`）
       以及双进制 CRT 刚性 `(2 ^ b0.r * 3 ^ b_last.r) ∣ natAbsDiff (blockX b0) y`；
    3. **一切内部谷底相邻对 `(b_in, b_out)`**（`b0 :: bs = l1 ++ b_in :: b_out :: l2`, `b_in` 收缩, `b_out` 扩张）
       同步满足全部相同双进制斜率、模 4、全深度 3-adic LTE 双向等价与 `(2 ^ b_out.r * 3 ^ b_in.r)` CRT 刚性！ -/
theorem nontrivial_cycle_valley_stratification
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hb0_exp : 2 ^ (b0.r + b0.e) < 3 ^ b0.r) :
    1 ≤ cyclicValleyCount b0 bs ∧
    cyclicValleyCount b0 bs = cyclicPeakCount b0 bs ∧
    cyclicValleyCount b0 bs ≤ expansiveBlockCount (b0 :: bs) ∧
    cyclicValleyCount b0 bs ≤ contractiveBlockCount (b0 :: bs) ∧
    (∃ (init : List Block) (b_last : Block),
      b0 :: bs = init ++ [b_last] ∧
      3 ^ b_last.r < 2 ^ (b_last.r + b_last.e) ∧
      2 ≤ b0.r ∧ 5 * b0.e < 3 * b0.r ∧ blockX b0 % 4 = 3 ∧
      2 ^ b_last.e * blockX b0 + 1 = 3 ^ b_last.r * b_last.u ∧
      (∀ w : Nat, 1 ≤ w → w ≤ b_last.r →
        ((2 ^ b0.r * 3 ^ w) ∣ (blockX b0 + 1) ↔ 2 * 3 ^ (w - 1) ∣ b_last.e)) ∧
      (∀ y : Nat,
        2 ^ b0.r ∣ (y + 1) →
        3 ^ b_last.r ∣ (2 ^ b_last.e * y + 1) →
        (2 ^ b0.r * 3 ^ b_last.r) ∣ natAbsDiff (blockX b0) y)) ∧
    (∀ (l1 l2 : List Block) (b_in b_out : Block),
      b0 :: bs = l1 ++ b_in :: b_out :: l2 →
      3 ^ b_in.r < 2 ^ (b_in.r + b_in.e) →
      2 ^ (b_out.r + b_out.e) < 3 ^ b_out.r →
      2 ≤ b_out.r ∧ 5 * b_out.e < 3 * b_out.r ∧ blockX b_out % 4 = 3 ∧
      2 ^ b_in.e * blockX b_out + 1 = 3 ^ b_in.r * b_in.u ∧
      (∀ w : Nat, 1 ≤ w → w ≤ b_in.r →
        ((2 ^ b_out.r * 3 ^ w) ∣ (blockX b_out + 1) ↔ 2 * 3 ^ (w - 1) ∣ b_in.e)) ∧
      (∀ y : Nat,
        2 ^ b_out.r ∣ (y + 1) →
        3 ^ b_in.r ∣ (2 ^ b_in.e * y + 1) →
        (2 ^ b_out.r * 3 ^ b_in.r) ∣ natAbsDiff (blockX b_out) y)) := by
  have hcons := cyclic_valley_eq_peak_count b0 bs (fun b hb => (hpos b hb).1)
  have hent := nontrivial_cycle_entering_min_block_strictly_contractive b0 bs hpos hcyc hmin
  rcases validChain_last_transition bs b0 b0.r b0.u hcyc with ⟨init, b_last, heq_last, hmem_last, htr_last⟩
  rcases hent.2.2 with ⟨init', b_last', heq_last', hcon_last', _, _⟩
  -- 唯一性：两个 init ++ [b_last] 分解给出同一个 b_last
  have hbl_eq : b_last = b_last' := by
    have hjoin : init ++ [b_last] = init' ++ [b_last'] := heq_last.symm.trans heq_last'
    have hrev := congrArg List.reverse hjoin
    simp [List.reverse_append] at hrev
    exact hrev.1
  subst hbl_eq
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hbl := hpos b_last hmem_last
  have hval_ge1 : 1 ≤ cyclicValleyCount b0 bs := by
    unfold cyclicValleyCount
    dsimp only
    have hlast_b := lastBool_map_append_singleton bs b0 b_last init heq_last
    rw [hlast_b]
    have hx0_t : isExpansiveBlock b0 = true := by simp [isExpansiveBlock, hb0_exp]
    have hxl_f : isExpansiveBlock b_last = false := by
      have hnot : ¬ (2 ^ (b_last.r + b_last.e) < 3 ^ b_last.r) := by omega
      simp [isExpansiveBlock, hnot]
    rw [hx0_t, hxl_f]
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
    omega
  have hexp0 := expansive_block_slope_and_mod4 hb0.1 hb0.2.1 hb0.2.2 hb0_exp
  have hlock0 := block_transition_dual_base_valley_lock hbl.2.1 hb0.2.2 htr_last
  refine ⟨hval_ge1, hcons.1, hcons.2.1, hcons.2.2,
    ⟨init, b_last, heq_last, hcon_last', hexp0.1, hexp0.2.1, hexp0.2.2,
      hlock0.1, hlock0.2.2.2.1, hlock0.2.2.2.2⟩, ?_⟩
  intro l1 l2 b_in b_out heq_mid _ hout_exp
  have hin_mem : b_in ∈ b0 :: bs := by
    rw [heq_mid]
    exact List.mem_append_right _ (List.mem_cons_self _ _)
  have hout_mem : b_out ∈ b0 :: bs := by
    rw [heq_mid]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
  have hin_p := hpos b_in hin_mem
  have hout_p := hpos b_out hout_mem
  have htr_mid := validChain_adjacent_transition (b0 :: bs) b0.r b0.u b_in b_out l1 l2 hcyc heq_mid
  have hexp_o := expansive_block_slope_and_mod4 hout_p.1 hout_p.2.1 hout_p.2.2 hout_exp
  have hlock_m := block_transition_dual_base_valley_lock hin_p.2.1 hout_p.2.2 htr_mid
  exact ⟨hexp_o.1, hexp_o.2.1, hexp_o.2.2, hlock_m.1, hlock_m.2.2.2.1, hlock_m.2.2.2.2⟩

/-! ## 第三节：纯 `Nat` 四阶二项锐化 `(1+1/a)^a ≥ 27/10`、`17*C < 7*a*S`、半渐近分数 `FareyMilestone 1636` 与零 Rhin `1246 / 2^817` 旗舰强迫 -/

private theorem deg4_step_lin_r33 (a x0 x1 x2 x3 x4 : Nat) :
    x0 * a + (x0 + x1 * a) + (x1 + x2 * a) + (x2 + x3 * a) + (x3 + x4 * a) ≤
    (x0 + x1 + x2 + x3 + x4) * (a + 1) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  omega

private theorem deg4_c2_r33 (k : Nat) :
    24 * k + 12 * k * (k - 1) = 12 * (k + 1) * k := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h24 : 24 * (m + 1) = 12 * (m + 1) * 2 := by
      have : (24 : Nat) = 12 * 2 := by decide
      rw [this]; ac_rfl
    have hR : 12 * (m + 1 + 1) * (m + 1) = 12 * (m + 1) * (2 + m) := by
      have : m + 1 + 1 = 2 + m := by omega
      rw [this]; ac_rfl
    rw [h24, hR, ← Nat.mul_add]

private theorem deg4_c3_r33 (k : Nat) :
    12 * k * (k - 1) + 4 * k * (k - 1) * (k - 2) = 4 * (k + 1) * k * (k - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ n =>
      have hs1 : n + 1 + 1 - 1 = n + 1 := by omega
      have hs2 : n + 1 + 1 - 2 = n := by omega
      rw [hs1, hs2]
      have h12 : (12 : Nat) = 4 * 3 := by decide
      have h1 : 12 * (n + 2) * (n + 1) = 4 * (n + 2) * (n + 1) * 3 := by rw [h12]; ac_rfl
      have h2 : 4 * (n + 3) * (n + 2) * (n + 1) = 4 * (n + 2) * (n + 1) * (n + 3) := by ac_rfl
      rw [h1, h2, ← Nat.mul_add]
      congr 1; omega

private theorem deg4_c4_r33 (k : Nat) :
    4 * k * (k - 1) * (k - 2) + k * (k - 1) * (k - 2) * (k - 3) =
    (k + 1) * k * (k - 1) * (k - 2) := by
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp
      | succ p =>
        have hs1 : p + 1 + 1 + 1 - 1 = p + 2 := by omega
        have hs2 : p + 1 + 1 + 1 - 2 = p + 1 := by omega
        have hs3 : p + 1 + 1 + 1 - 3 = p := by omega
        rw [hs1, hs2, hs3]
        have h1 : 4 * (p + 3) * (p + 2) * (p + 1) = (p + 3) * (p + 2) * (p + 1) * 4 := by ac_rfl
        have h2 : (p + 4) * (p + 3) * (p + 2) * (p + 1) = (p + 3) * (p + 2) * (p + 1) * (p + 4) := by ac_rfl
        rw [h1, h2, ← Nat.mul_add]
        congr 1; omega

private theorem pow_add_one_deg4_lower (a : Nat) :
    ∀ k : Nat,
      24 * a ^ (k + 4) +
      24 * k * a ^ (k + 3) +
      12 * k * (k - 1) * a ^ (k + 2) +
      4 * k * (k - 1) * (k - 2) * a ^ (k + 1) +
      k * (k - 1) * (k - 2) * (k - 3) * a ^ k
      ≤ 24 * a ^ 4 * (a + 1) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (24 * a ^ (k + 4) +
        24 * k * a ^ (k + 3) +
        12 * k * (k - 1) * a ^ (k + 2) +
        4 * k * (k - 1) * (k - 2) * a ^ (k + 1) +
        k * (k - 1) * (k - 2) * (k - 3) * a ^ k) * (a + 1)
        ≤ 24 * a ^ 4 * (a + 1) ^ (k + 1) := by
      have h1 := Nat.mul_le_mul_right (a + 1) ih
      rw [Nat.pow_succ (a + 1) k]
      have hR : 24 * a ^ 4 * (a + 1) ^ k * (a + 1) = 24 * a ^ 4 * ((a + 1) ^ k * (a + 1)) :=
        Nat.mul_assoc _ _ _
      rwa [hR] at h1
    have hc1 : 24 + 24 * k = 24 * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have hc2 := deg4_c2_r33 k
    have hc3 := deg4_c3_r33 k
    have hc4 := deg4_c4_r33 k
    have hp5 : a ^ (k + 1 + 4) = a ^ (k + 4) * a := by
      rw [Nat.add_right_comm k 1 4, Nat.pow_succ]
    have hp4 : a ^ (k + 1 + 3) = a ^ (k + 3) * a := by
      rw [Nat.add_right_comm k 1 3, Nat.pow_succ]
    have hp3 : a ^ (k + 1 + 2) = a ^ (k + 2) * a := by
      rw [Nat.add_right_comm k 1 2, Nat.pow_succ]
    have hp2 : a ^ (k + 1 + 1) = a ^ (k + 1) * a := Nat.pow_succ a (k + 1)
    have hp1 : a ^ (k + 1) = a ^ k * a := Nat.pow_succ a k
    have he4 : a ^ (k + 4) = a ^ (k + 3) * a := Nat.pow_succ a (k + 3)
    have he3 : a ^ (k + 3) = a ^ (k + 2) * a := Nat.pow_succ a (k + 2)
    have he2 : a ^ (k + 2) = a ^ (k + 1) * a := Nat.pow_succ a (k + 1)
    have u0 : 24 * a ^ (k + 1 + 4) = (24 * a ^ (k + 4)) * a := by
      rw [hp5, ← Nat.mul_assoc]
    have u1 : 24 * (k + 1) * a ^ (k + 1 + 3) =
        24 * a ^ (k + 4) + (24 * k * a ^ (k + 3)) * a := by
      rw [← hc1, Nat.add_mul, hp4, ← he4, Nat.mul_assoc (24 * k), ← he4]
    have u2 : 12 * (k + 1) * k * a ^ (k + 1 + 2) =
        24 * k * a ^ (k + 3) + (12 * k * (k - 1) * a ^ (k + 2)) * a := by
      rw [← hc2, Nat.add_mul, hp3, ← he3, Nat.mul_assoc (12 * k * (k - 1)), ← he3]
    have u3 : 4 * (k + 1) * k * (k - 1) * a ^ (k + 1 + 1) =
        12 * k * (k - 1) * a ^ (k + 2) + (4 * k * (k - 1) * (k - 2) * a ^ (k + 1)) * a := by
      rw [← hc3, Nat.add_mul, hp2, ← he2, Nat.mul_assoc (4 * k * (k - 1) * (k - 2)), ← he2]
    have u4 : (k + 1) * k * (k - 1) * (k - 2) * a ^ (k + 1) =
        4 * k * (k - 1) * (k - 2) * a ^ (k + 1) + (k * (k - 1) * (k - 2) * (k - 3) * a ^ k) * a := by
      rw [← hc4, Nat.add_mul]
      congr 1
      rw [hp1, ← Nat.mul_assoc]
    have hstep := deg4_step_lin_r33 a
      (24 * a ^ (k + 4)) (24 * k * a ^ (k + 3)) (12 * k * (k - 1) * a ^ (k + 2))
      (4 * k * (k - 1) * (k - 2) * a ^ (k + 1)) (k * (k - 1) * (k - 2) * (k - 3) * a ^ k)
    rw [← u0, ← u1, ← u2, ← u3, ← u4] at hstep
    have hs1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    have hs2 : k + 1 - 2 = k - 1 := by omega
    have hs3 : k + 1 - 3 = k - 2 := by omega
    rw [hs1, hs2, hs3]
    exact Nat.le_trans hstep hmul

private theorem poly_deg4_id_r33 (b : Nat) :
    let a := b + 3
    (24 * a ^ 4 + 24 * a * a ^ 3 + 12 * a * (b + 2) * a ^ 2 +
      4 * a * (b + 2) * (b + 1) * a + a * (b + 2) * (b + 1) * b) +
      30 * a ^ 3 + 6 * a = 65 * a ^ 4 + 19 * a ^ 2 := by
  intro a
  have h4 : a ^ 4 = a * a * a * a := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have h3 : a ^ 3 = a * a * a := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have h2 : a ^ 2 = a * a := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [h4, h3, h2]
  dsimp only [a]
  let b4 := b * (b * (b * b))
  let b3 := b * (b * b)
  let b2 := b * b
  have e1 : (b + 3) * (b + 3) = b2 + 6 * b + 9 := by
    dsimp only [b2]; simp only [Nat.mul_add, Nat.add_mul]; omega
  have e2 : (b + 3) * (b + 2) = b2 + 5 * b + 6 := by
    dsimp only [b2]; simp only [Nat.mul_add, Nat.add_mul]; omega
  have e3 : (b + 1) * b = b2 + b := by
    dsimp only [b2]; simp only [Nat.mul_add, Nat.add_mul]; omega
  have e4 : (b + 1) * (b + 3) = b2 + 4 * b + 3 := by
    dsimp only [b2]; simp only [Nat.mul_add, Nat.add_mul]; omega
  have m_b2_b : b2 * b = b3 := by dsimp only [b2, b3]; ac_rfl
  have m_b_b2 : b * b2 = b3 := rfl
  have m_b2_b2 : b2 * b2 = b4 := by dsimp only [b2, b4]; ac_rfl
  have m_b3_b : b3 * b = b4 := by dsimp only [b3, b4]; ac_rfl
  have c1 : (b + 3) * (b + 3) * (b + 3) = b3 + 9 * b2 + 27 * b + 27 := by
    rw [e1]; simp only [Nat.add_mul, Nat.mul_add, m_b2_b]
    have : 6 * b * b = 6 * b2 := by dsimp only [b2]; ac_rfl
    omega
  have c2 : (b + 3) * (b + 3) * (b + 3) * (b + 3) =
      b4 + 12 * b3 + 54 * b2 + 108 * b + 81 := by
    rw [c1]; simp only [Nat.add_mul, Nat.mul_add, m_b3_b]
    have h1 : 9 * b2 * b = 9 * b3 := by rw [Nat.mul_assoc, m_b2_b]
    have h2 : 27 * b * b = 27 * b2 := by dsimp only [b2]; ac_rfl
    omega
  have c2' : (b + 3) * ((b + 3) * (b + 3) * (b + 3)) =
      b4 + 12 * b3 + 54 * b2 + 108 * b + 81 := by
    rw [← c2]; ac_rfl
  have c3 : (b + 3) * (b + 2) * ((b + 3) * (b + 3)) =
      b4 + 11 * b3 + 45 * b2 + 81 * b + 54 := by
    rw [e2, e1]; simp only [Nat.add_mul, Nat.mul_add, m_b2_b2]
    have h1 : b2 * (6 * b) = 6 * b3 := by dsimp only [b2, b3]; ac_rfl
    have h2 : 5 * b * b2 = 5 * b3 := by rw [Nat.mul_assoc, m_b_b2]
    have h3 : 5 * b * (6 * b) = 30 * b2 := by dsimp only [b2]; ac_rfl
    omega
  have c4 : (b + 3) * (b + 2) * (b + 1) * (b + 3) =
      b4 + 9 * b3 + 29 * b2 + 39 * b + 18 := by
    have hassoc : (b + 3) * (b + 2) * (b + 1) * (b + 3) =
        ((b + 3) * (b + 2)) * ((b + 1) * (b + 3)) := by ac_rfl
    rw [hassoc, e2, e4]; simp only [Nat.add_mul, Nat.mul_add, m_b2_b2]
    have h1 : b2 * (4 * b) = 4 * b3 := by dsimp only [b2, b3]; ac_rfl
    have h2 : 5 * b * b2 = 5 * b3 := by rw [Nat.mul_assoc, m_b_b2]
    have h3 : 5 * b * (4 * b) = 20 * b2 := by dsimp only [b2]; ac_rfl
    omega
  have c5 : (b + 3) * (b + 2) * (b + 1) * b = b4 + 6 * b3 + 11 * b2 + 6 * b := by
    have hassoc : (b + 3) * (b + 2) * (b + 1) * b =
        ((b + 3) * (b + 2)) * ((b + 1) * b) := by ac_rfl
    rw [hassoc, e2, e3]; simp only [Nat.add_mul, Nat.mul_add, m_b2_b2, m_b2_b]
    have h1 : 5 * b * b2 = 5 * b3 := by rw [Nat.mul_assoc, m_b_b2]
    have h2 : 5 * b * b = 5 * b2 := by dsimp only [b2]; ac_rfl
    omega
  have a2 : 24 * (b + 3) * ((b + 3) * (b + 3) * (b + 3)) =
      24 * ((b + 3) * ((b + 3) * (b + 3) * (b + 3))) := Nat.mul_assoc _ _ _
  have a3 : 12 * (b + 3) * (b + 2) * ((b + 3) * (b + 3)) =
      12 * ((b + 3) * (b + 2) * ((b + 3) * (b + 3))) := by
    rw [Nat.mul_assoc 12, Nat.mul_assoc 12]
  have a4 : 4 * (b + 3) * (b + 2) * (b + 1) * (b + 3) =
      4 * ((b + 3) * (b + 2) * (b + 1) * (b + 3)) := by
    rw [Nat.mul_assoc 4, Nat.mul_assoc 4, Nat.mul_assoc 4]
  rw [a2, a3, a4, c2, c2', c3, c4, c5, c1, e1]
  omega

/-- **3a. 纯 `Nat` 零除法四阶二项紧下界（100% 无条件！）**：
    对一切 `150 ≤ a`，纯算术成立 **`27 * a ^ a ≤ 10 * (a + 1) ^ a`**（即 `(1 + 1/a)^a ≥ 2.7`）！ -/
theorem pow_succ_ge_27_div_10_mul_pow {a : Nat} (ha : 150 ≤ a) :
    27 * a ^ a ≤ 10 * (a + 1) ^ a := by
  have hdeg := pow_add_one_deg4_lower a a
  have hpa4 : a ^ (a + 4) = a ^ 4 * a ^ a := by rw [Nat.pow_add]; ac_rfl
  have hpa3 : a ^ (a + 3) = a ^ 3 * a ^ a := by rw [Nat.pow_add]; ac_rfl
  have hpa2 : a ^ (a + 2) = a ^ 2 * a ^ a := by rw [Nat.pow_add]; ac_rfl
  have hpa1 : a ^ (a + 1) = a * a ^ a := by rw [Nat.pow_succ]; ac_rfl
  rw [hpa4, hpa3, hpa2, hpa1] at hdeg
  let P := 24 * a ^ 4 + 24 * a * a ^ 3 + 12 * a * (a - 1) * a ^ 2 +
      4 * a * (a - 1) * (a - 2) * a + a * (a - 1) * (a - 2) * (a - 3)
  have hP_le : P * a ^ a ≤ 24 * a ^ 4 * (a + 1) ^ a := by
    dsimp only [P]
    have hfac : (24 * a ^ 4 + 24 * a * a ^ 3 + 12 * a * (a - 1) * a ^ 2 +
        4 * a * (a - 1) * (a - 2) * a + a * (a - 1) * (a - 2) * (a - 3)) * a ^ a =
        24 * (a ^ 4 * a ^ a) + 24 * a * (a ^ 3 * a ^ a) +
        12 * a * (a - 1) * (a ^ 2 * a ^ a) +
        4 * a * (a - 1) * (a - 2) * (a * a ^ a) +
        a * (a - 1) * (a - 2) * (a - 3) * a ^ a := by
      simp only [Nat.add_mul, Nat.mul_assoc]
    rw [hfac]
    exact hdeg
  have hP_id : P + 30 * a ^ 3 + 6 * a = 65 * a ^ 4 + 19 * a ^ 2 := by
    let b := a - 3
    have hab : a = b + 3 := by dsimp only [b]; omega
    have ha1 : a - 1 = b + 2 := by omega
    have ha2 : a - 2 = b + 1 := by omega
    have ha3 : a - 3 = b := rfl
    dsimp only [P]
    rw [ha1, ha2, ha3, hab]
    exact poly_deg4_id_r33 b
  have h648 : 648 * a ^ 4 ≤ 10 * P := by
    have h300 : 300 * a ^ 3 ≤ 2 * a ^ 4 := by
      have ha4 : a ^ 4 = a ^ 3 * a := Nat.pow_succ a 3
      rw [ha4]
      have h1 : 300 * a ^ 3 = a ^ 3 * 300 := by ac_rfl
      have h2 : 2 * (a ^ 3 * a) = a ^ 3 * (2 * a) := by ac_rfl
      have hle : 300 ≤ 2 * a := by omega
      have hm := Nat.mul_le_mul_left (a ^ 3) hle
      omega
    have h60 : 60 * a ≤ 190 * a ^ 2 := by
      have ha2 : a ^ 2 = a * a := by simp [Nat.pow_succ]
      rw [ha2]
      have h1 : 1 ≤ a := by omega
      have hm : a * 1 ≤ a * a := Nat.mul_le_mul_left a h1
      omega
    omega
  have hmul_pow : 27 * (24 * a ^ 4) * a ^ a ≤ 10 * (24 * a ^ 4 * (a + 1) ^ a) := by
    have h1 : 648 * a ^ 4 * a ^ a ≤ 10 * P * a ^ a := Nat.mul_le_mul_right (a ^ a) h648
    have h2 : 10 * (P * a ^ a) ≤ 10 * (24 * a ^ 4 * (a + 1) ^ a) := Nat.mul_le_mul_left 10 hP_le
    have h648c : (27 : Nat) * 24 = 648 := by decide
    have hL : 27 * (24 * a ^ 4) * a ^ a = 648 * a ^ 4 * a ^ a := by rw [← h648c]; ac_rfl
    have hM : 10 * P * a ^ a = 10 * (P * a ^ a) := by ac_rfl
    rw [hL]
    rw [hM] at h1
    exact Nat.le_trans h1 h2
  have hfac_pos : 0 < 24 * a ^ 4 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hL2 : 27 * (24 * a ^ 4) * a ^ a = (24 * a ^ 4) * (27 * a ^ a) := by ac_rfl
  have hR2 : 10 * (24 * a ^ 4 * (a + 1) ^ a) = (24 * a ^ 4) * (10 * (a + 1) ^ a) := by ac_rfl
  rw [hL2, hR2] at hmul_pow
  exact Nat.le_of_mul_le_mul_left hmul_pow hfac_pos

private theorem contractive_farey_mul_shrink_M {pL qL pU qU R c M a : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (hM : 1 ≤ M)
    (ha_step : (a + 1) * (M * c + 1) ≤ a * (M * (c + 1)))
    (b : Block) (hr1 : 1 ≤ b.r) (hrR : b.r < R)
    (hcon : 3 ^ b.r < 2 ^ (b.r + b.e))
    (hge : M * c ≤ blockX b) {x_next : Nat}
    (hxtr : 2 ^ (b.r + b.e) * x_next = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r)) :
    (a + 1) * x_next < a * blockX b := by
  have hbest := hm.best (b.r + b.e) b.r hr1 hrR hcon
  have hmargin : (c + 1) * 3 ^ b.r ≤ c * 2 ^ (b.r + b.e) := by
    have h1 := Nat.mul_le_mul_right (3 ^ b.r) hm.hmargin
    have h2 := Nat.mul_le_mul_left c hbest
    have h3 : (c + 1) * 3 ^ qU * 3 ^ b.r ≤ c * 2 ^ pU * 3 ^ b.r := h1
    have h4 : c * (2 ^ pU * 3 ^ b.r) ≤ c * (3 ^ qU * 2 ^ (b.r + b.e)) := by
      rw [Nat.mul_comm (3 ^ qU) (2 ^ (b.r + b.e))]; exact h2
    have hL : (c + 1) * 3 ^ qU * 3 ^ b.r = 3 ^ qU * ((c + 1) * 3 ^ b.r) := by ac_rfl
    have hM1 : c * 2 ^ pU * 3 ^ b.r = c * (2 ^ pU * 3 ^ b.r) := by ac_rfl
    have hR : c * (3 ^ qU * 2 ^ (b.r + b.e)) = 3 ^ qU * (c * 2 ^ (b.r + b.e)) := by ac_rfl
    rw [hL, hM1] at h3
    rw [hR] at h4
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h3 h4) (Nat.pow_pos (by decide))
  have h2lt3r : 2 ^ b.r < 3 ^ b.r := by
    have h1 : 2 ^ 1 < 3 ^ 1 := by decide
    have hpow : ∀ m : Nat, 1 ≤ m → 2 ^ m < 3 ^ m := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro _
        cases m with
        | zero => exact h1
        | succ m' =>
          have hrec := ih (by omega)
          rw [Nat.pow_succ 2, Nat.pow_succ 3]
          have h2p : 1 ≤ 2 ^ (m' + 1) := Nat.pow_pos (by decide)
          omega
    exact hpow b.r hr1
  have hup : 2 ^ (b.r + b.e) * x_next < 3 ^ b.r * (blockX b + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have h2pos : 1 ≤ 2 ^ b.r := Nat.pow_pos (by decide)
    omega
  have hstep1 : M * c * 2 ^ (b.r + b.e) * (a + 1) * x_next <
      M * c * (a + 1) * (3 ^ b.r * (blockX b + 1)) := by
    have hpos_f : 0 < M * c * (a + 1) := by
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | hp
        · exfalso
          have hmg := hm.hmargin
          rw [h0] at hmg
          have h3p : 1 ≤ 3 ^ qU := Nat.pow_pos (by decide)
          simp at hmg; omega
        · exact hp
      have ha1 : 1 ≤ a + 1 := by omega
      exact Nat.mul_pos (Nat.mul_pos hM hc1) ha1
    have hlt := Nat.mul_lt_mul_of_pos_left hup hpos_f
    have hL : M * c * (a + 1) * (2 ^ (b.r + b.e) * x_next) =
        M * c * 2 ^ (b.r + b.e) * (a + 1) * x_next := by ac_rfl
    rwa [hL] at hlt
  have hstep2 : M * c * (a + 1) * (3 ^ b.r * (blockX b + 1)) ≤
      a * M * (c + 1) * 3 ^ b.r * blockX b := by
    have hlin : (a + 1) * M * c * (blockX b + 1) ≤ a * M * (c + 1) * blockX b := by
      have h1 : (a + 1) * (M * c * blockX b + M * c) ≤ (a + 1) * (M * c * blockX b + blockX b) :=
        Nat.mul_le_mul_left (a + 1) (by omega)
      have hL : (a + 1) * M * c * (blockX b + 1) = (a + 1) * (M * c * blockX b + M * c) := by
        simp only [Nat.mul_add, Nat.mul_one]
        have t1 : (a + 1) * M * c * blockX b = (a + 1) * (M * c * blockX b) := by ac_rfl
        have t2 : (a + 1) * M * c = (a + 1) * (M * c) := by ac_rfl
        rw [t1, t2]
      have hM2 : (a + 1) * (M * c * blockX b + blockX b) = ((a + 1) * (M * c + 1)) * blockX b := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        rw [Nat.mul_assoc a (M * c) (blockX b)]
      have hR : a * M * (c + 1) * blockX b = (a * (M * (c + 1))) * blockX b := by ac_rfl
      rw [hL, hR]
      exact Nat.le_trans h1 (by rw [hM2]; exact Nat.mul_le_mul_right (blockX b) ha_step)
    have hm3 := Nat.mul_le_mul_right (3 ^ b.r) hlin
    have hL : M * c * (a + 1) * (3 ^ b.r * (blockX b + 1)) =
        (a + 1) * M * c * (blockX b + 1) * 3 ^ b.r := by ac_rfl
    have hR : a * M * (c + 1) * 3 ^ b.r * blockX b =
        a * M * (c + 1) * blockX b * 3 ^ b.r := by ac_rfl
    rw [hL, hR]; exact hm3
  have hstep3 : a * M * (c + 1) * 3 ^ b.r * blockX b ≤
      M * c * 2 ^ (b.r + b.e) * (a * blockX b) := by
    have hm4 := Nat.mul_le_mul_left (a * M * blockX b) hmargin
    have hL : a * M * (c + 1) * 3 ^ b.r * blockX b =
        a * M * blockX b * ((c + 1) * 3 ^ b.r) := by ac_rfl
    have hR : M * c * 2 ^ (b.r + b.e) * (a * blockX b) =
        a * M * blockX b * (c * 2 ^ (b.r + b.e)) := by ac_rfl
    rw [hL, hR]; exact hm4
  have hcomb := Nat.lt_of_lt_of_le hstep1 (Nat.le_trans hstep2 hstep3)
  have hL : M * c * 2 ^ (b.r + b.e) * (a + 1) * x_next =
      (M * c * 2 ^ (b.r + b.e)) * ((a + 1) * x_next) := by ac_rfl
  rw [hL] at hcomb
  exact Nat.lt_of_mul_lt_mul_left hcomb

private theorem expansive_block_x_mul_bound_r33 {b : Block} {x_next : Nat}
    (he1 : 1 ≤ b.e) (hx : 1 ≤ blockX b)
    (hxtr : 2 ^ (b.r + b.e) * x_next = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r)) :
    2 ^ b.r * x_next < 3 ^ b.r * blockX b := by
  have h2e : 2 ≤ 2 ^ b.e := by
    have : 2 ^ 1 ≤ 2 ^ b.e := Nat.pow_le_pow_right (by decide : 0 < 2) he1
    simpa using this
  have h2re : 2 * (2 ^ b.r * x_next) ≤ 2 ^ (b.r + b.e) * x_next := by
    rw [Nat.pow_add 2 b.r b.e]
    have h1 := Nat.mul_le_mul_left (2 ^ b.r) h2e
    have h2 := Nat.mul_le_mul_right x_next h1
    have hL : 2 ^ b.r * 2 * x_next = 2 * (2 ^ b.r * x_next) := by ac_rfl
    rwa [hL] at h2
  have h2lt3 : 2 ^ b.r ≤ 3 ^ b.r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) b.r
  have h2pos : 1 ≤ 2 ^ b.r := Nat.pow_pos (by decide)
  have h3x : 3 ^ b.r ≤ 3 ^ b.r * blockX b := Nat.le_mul_of_pos_right _ hx
  omega

private theorem block_x_transition_eq_r33 {b : Block} {r' u' : Nat}
    (hu : 1 ≤ b.u) (hu' : 1 ≤ u')
    (htr : 2 ^ (b.e + r') * u' + 1 = 3 ^ b.r * b.u + 2 ^ b.e) :
    2 ^ (b.r + b.e) * (2 ^ r' * u' - 1) = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) := by
  have hpos1 : 1 ≤ 2 ^ r' * u' := Nat.mul_pos (Nat.pow_pos (by decide)) hu'
  have hpos2 : 1 ≤ 2 ^ b.r * b.u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have h2le3 : 2 ^ b.r ≤ 3 ^ b.r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) b.r
  dsimp only [blockX]
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hmul := congrArg (fun z => 2 ^ b.r * z) htr
  simp only [Nat.mul_add, Nat.mul_one] at hmul
  have hL : 2 ^ b.r * (2 ^ (b.e + r') * u') = 2 ^ (b.r + b.e) * (2 ^ r' * u') := by
    rw [Nat.pow_add 2 b.e r', Nat.pow_add 2 b.r b.e]; ac_rfl
  have hR1 : 2 ^ b.r * (3 ^ b.r * b.u) = 3 ^ b.r * (2 ^ b.r * b.u) := by ac_rfl
  have hR2 : 2 ^ b.r * 2 ^ b.e = 2 ^ (b.r + b.e) := (Nat.pow_add 2 b.r b.e).symm
  rw [hL, hR1, hR2] at hmul
  have hle1 : 2 ^ (b.r + b.e) ≤ 2 ^ (b.r + b.e) * (2 ^ r' * u') := Nat.le_mul_of_pos_right _ hpos1
  have hle2 : 3 ^ b.r ≤ 3 ^ b.r * (2 ^ b.r * b.u) := Nat.le_mul_of_pos_right _ hpos2
  omega

private theorem validChain_farey_contractive_product_M {pL qL pU qU R c M a : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (hM : 1 ≤ M) (ha_pos : 1 ≤ a)
    (ha_step : (a + 1) * (M * c + 1) ≤ a * (M * (c + 1))) :
    ∀ (chain : List Block) (r_end u_end : Nat),
      ValidChain chain r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ chain, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ b.r < R ∧ M * c ≤ blockX b) →
      ∀ (b0 : Block) (bs : List Block), chain = b0 :: bs →
        (a + 1) ^ contractiveBlockCount chain * 2 ^ expSumR chain * (2 ^ r_end * u_end - 1) <
        a ^ contractiveBlockCount chain * 3 ^ expSumR chain * blockX b0 := by
  intro chain
  induction chain with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hall b0 bs heq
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
        block_x_transition_eq_r33 hb.2.2.1 hu_end htr
      by_cases hexp : 2 ^ (b.r + b.e) < 3 ^ b.r
      · have hnot : ¬ (3 ^ b.r < 2 ^ (b.r + b.e)) := by omega
        simp only [contractiveBlockCount, expSumR, hexp, hnot, ↓reduceIte, Nat.add_zero,
          Nat.pow_zero, Nat.one_mul]
        exact expansive_block_x_mul_bound_r33 hb.2.1 hx_pos hxtr
      · have hne := pow2_ne_pow3_of_pos (e := b.e) hb.1
        have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by omega
        simp only [contractiveBlockCount, expSumR, hexp, hcon, ↓reduceIte, Nat.add_zero,
          Nat.pow_one, Nat.pow_zero, Nat.mul_one]
        exact contractive_farey_mul_shrink_M hm hM ha_step b hb.1 hb.2.2.2.1 hcon hb.2.2.2.2 hxtr
    | cons b1 tail =>
      rcases hvc with ⟨_, htr, hrest⟩
      have hb1 := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hxtr : 2 ^ (b.r + b.e) * blockX b1 = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) :=
        block_x_transition_eq_r33 hb.2.2.1 hb1.2.2.1 htr
      have hall_tail : ∀ x ∈ b1 :: tail, 1 ≤ x.r ∧ 1 ≤ x.e ∧ 1 ≤ x.u ∧ x.r < R ∧ M * c ≤ blockX x :=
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
        have hstep := expansive_block_x_mul_bound_r33 hb.2.1 hx_pos hxtr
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
        have hstep := contractive_farey_mul_shrink_M hm hM ha_step b hb.1 hb.2.2.2.1 hcon hb.2.2.2.2 hxtr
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

/-- **3b. 锐化零 Rhin Farey 收缩块线界主定理（`7/17 = 0.4118`，距解析极限 `ln(3/2)` 仅差 `1.5%`！）**：
    对任意 `FareyMilestone pL qL pU qU R c`、任意尺度 `1 ≤ M` 与 `150 ≤ a`
    （满足 `(a + 1) * (M * c + 1) ≤ a * (M * (c + 1))`），凡旋转至极小块起点 `M * c ≤ blockX b0`
    且满足 `∀ b ∈ b0 :: bs, b.r < R` 的闭合块循环，**零 Rhin、零 Baker** 无条件满足：
      **`17 * contractiveBlockCount (b0 :: bs) < 7 * a * expSumR (b0 :: bs)`**！ -/
theorem cycle_farey_bounded_r_contractive_sharp_17_7 {pL qL pU qU R c M a : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (hM : 1 ≤ M) (ha150 : 150 ≤ a)
    (ha_step : (a + 1) * (M * c + 1) ≤ a * (M * (c + 1)))
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hbr : ∀ b ∈ b0 :: bs, b.r < R)
    (hge : M * c ≤ blockX b0) :
    17 * contractiveBlockCount (b0 :: bs) < 7 * a * expSumR (b0 :: bs) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ b.r < R ∧ M * c ≤ blockX b :=
    fun b hb => ⟨(hpos b hb).1, (hpos b hb).2.1, (hpos b hb).2.2, hbr b hb, Nat.le_trans hge (hmin b hb)⟩
  have hprod := validChain_farey_contractive_product_M hm hM (by omega) ha_step (b0 :: bs) b0.r b0.u
    hcyc hb0.1 hb0.2.2 hall b0 bs rfl
  have hx_eq : 2 ^ b0.r * b0.u - 1 = blockX b0 := rfl
  rw [hx_eq] at hprod
  have hlt : (a + 1) ^ contractiveBlockCount (b0 :: bs) * 2 ^ expSumR (b0 :: bs) <
      a ^ contractiveBlockCount (b0 :: bs) * 3 ^ expSumR (b0 :: bs) :=
    Nat.lt_of_mul_lt_mul_right hprod
  let C := contractiveBlockCount (b0 :: bs)
  let S := expSumR (b0 :: bs)
  rcases Nat.lt_or_ge (17 * C) (7 * a * S) with hok | hbad
  · exact hok
  · exfalso
    have hpow17 : ((a + 1) ^ C * 2 ^ S) ^ 17 < (a ^ C * 3 ^ S) ^ 17 := by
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
      exact hpos_strict 17 _ _ (by decide) hlt
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul (a + 1) C 17, ← Nat.pow_mul a C 17,
        ← Nat.pow_mul 2 S 17, ← Nat.pow_mul 3 S 17] at hpow17
    have hpow17_mul10 : 10 ^ (7 * S) * ((a + 1) ^ (C * 17) * 2 ^ (S * 17)) <
        10 ^ (7 * S) * (a ^ (C * 17) * 3 ^ (S * 17)) :=
      Nat.mul_lt_mul_of_pos_left hpow17 (Nat.pow_pos (by decide))
    have hC17_ge : a * (7 * S) ≤ C * 17 := by
      have h1 : a * (7 * S) = 7 * a * S := by ac_rfl
      have h2 : C * 17 = 17 * C := by ac_rfl
      omega
    have h27 := pow_succ_ge_27_div_10_mul_pow ha150
    have h27_S : 27 ^ (7 * S) * a ^ (a * (7 * S)) ≤ 10 ^ (7 * S) * (a + 1) ^ (a * (7 * S)) := by
      have hp := Nat.pow_le_pow_left h27 (7 * S)
      rw [Nat.mul_pow 27 (a ^ a) (7 * S), Nat.mul_pow 10 ((a + 1) ^ a) (7 * S),
          ← Nat.pow_mul a a (7 * S), ← Nat.pow_mul (a + 1) a (7 * S)] at hp
      exact hp
    let d := C * 17 - a * (7 * S)
    have hsplit : C * 17 = a * (7 * S) + d := by dsimp only [d]; omega
    have h_a_le : a ^ d ≤ (a + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    have hbig : 27 ^ (7 * S) * a ^ (C * 17) ≤ 10 ^ (7 * S) * (a + 1) ^ (C * 17) := by
      rw [hsplit, Nat.pow_add a, Nat.pow_add (a + 1)]
      have hm := Nat.mul_le_mul h27_S h_a_le
      have hL : 27 ^ (7 * S) * a ^ (a * (7 * S)) * a ^ d =
          27 ^ (7 * S) * (a ^ (a * (7 * S)) * a ^ d) := by ac_rfl
      have hR : 10 ^ (7 * S) * (a + 1) ^ (a * (7 * S)) * (a + 1) ^ d =
          10 ^ (7 * S) * ((a + 1) ^ (a * (7 * S)) * (a + 1) ^ d) := by ac_rfl
      rwa [hL, hR] at hm
    have hbase : 10 ^ 7 * 3 ^ 17 ≤ 27 ^ 7 * 2 ^ 17 := by decide
    have hbase_S : 10 ^ (7 * S) * 3 ^ (S * 17) ≤ 27 ^ (7 * S) * 2 ^ (S * 17) := by
      have hp := Nat.pow_le_pow_left hbase S
      rw [Nat.mul_pow (10 ^ 7) (3 ^ 17) S, Nat.mul_pow (27 ^ 7) (2 ^ 17) S,
          ← Nat.pow_mul 10 7 S, ← Nat.pow_mul 3 17 S,
          ← Nat.pow_mul 27 7 S, ← Nat.pow_mul 2 17 S,
          Nat.mul_comm 17 S] at hp
      exact hp
    have hcomb1 : 10 ^ (7 * S) * (a ^ (C * 17) * 3 ^ (S * 17)) ≤
        a ^ (C * 17) * (27 ^ (7 * S) * 2 ^ (S * 17)) := by
      have hm := Nat.mul_le_mul_left (a ^ (C * 17)) hbase_S
      have hL : a ^ (C * 17) * (10 ^ (7 * S) * 3 ^ (S * 17)) =
          10 ^ (7 * S) * (a ^ (C * 17) * 3 ^ (S * 17)) := by ac_rfl
      rwa [hL] at hm
    have hcomb2 : a ^ (C * 17) * (27 ^ (7 * S) * 2 ^ (S * 17)) ≤
        10 ^ (7 * S) * ((a + 1) ^ (C * 17) * 2 ^ (S * 17)) := by
      have hm := Nat.mul_le_mul_right (2 ^ (S * 17)) hbig
      have hL : 27 ^ (7 * S) * a ^ (C * 17) * 2 ^ (S * 17) =
          a ^ (C * 17) * (27 ^ (7 * S) * 2 ^ (S * 17)) := by ac_rfl
      have hR : 10 ^ (7 * S) * (a + 1) ^ (C * 17) * 2 ^ (S * 17) =
          10 ^ (7 * S) * ((a + 1) ^ (C * 17) * 2 ^ (S * 17)) := by ac_rfl
      rwa [hL, hR] at hm
    have hcontra := Nat.le_trans hcomb1 hcomb2
    omega

/-! ### 半渐近分数里程碑 `FareyMilestone 1054 665 1539 971 1636 1022`（零 `native_decide`！） -/

private abbrev D9_r33 : Nat := 1000000000

private theorem p23_mul_r33 {p1 q1 p2 q2 p3 q3 D lo1 hi1 lo2 hi2 lo3 hi3 : Nat}
    (hD : 0 < D) (hp : p1 + p2 = p3) (hq : q1 + q2 = q3)
    (h1 : Pow23Bracket p1 q1 D lo1 hi1) (h2 : Pow23Bracket p2 q2 D lo2 hi2)
    (hlo : D * lo3 ≤ lo1 * lo2) (hhi : hi1 * hi2 ≤ D * hi3) :
    Pow23Bracket p3 q3 D lo3 hi3 := by
  subst hp; subst hq
  constructor
  · have hm := Nat.mul_le_mul h1.hlo h2.hlo
    have hlo' := Nat.mul_le_mul_right (3 ^ (q1 + q2)) hlo
    have hL : D * lo3 * 3 ^ (q1 + q2) = D * (lo3 * 3 ^ (q1 + q2)) := by ac_rfl
    have hM : lo1 * lo2 * 3 ^ (q1 + q2) = (lo1 * 3 ^ q1) * (lo2 * 3 ^ q2) := by
      rw [Nat.pow_add 3 q1 q2]; ac_rfl
    have hR : (D * 2 ^ p1) * (D * 2 ^ p2) = D * (D * 2 ^ (p1 + p2)) := by
      rw [Nat.pow_add 2 p1 p2]; ac_rfl
    rw [hL, hM] at hlo'
    rw [hR] at hm
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hlo' hm) hD
  · have hm := Nat.mul_le_mul h1.hhi h2.hhi
    have hhi' := Nat.mul_le_mul_right (3 ^ (q1 + q2)) hhi
    have hL : (D * 2 ^ p1) * (D * 2 ^ p2) = D * (D * 2 ^ (p1 + p2)) := by
      rw [Nat.pow_add 2 p1 p2]; ac_rfl
    have hM : (hi1 * 3 ^ q1) * (hi2 * 3 ^ q2) = hi1 * hi2 * 3 ^ (q1 + q2) := by
      rw [Nat.pow_add 3 q1 q2]; ac_rfl
    have hR : D * hi3 * 3 ^ (q1 + q2) = D * (hi3 * 3 ^ (q1 + q2)) := by ac_rfl
    rw [hL, hM] at hm
    rw [hR] at hhi'
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hm hhi') hD

private theorem b9_19_12 : Pow23Bracket 19 12 D9_r33 986540368 986540369 := ⟨by decide, by decide⟩
private theorem b9_8_5 : Pow23Bracket 8 5 D9_r33 1053497942 1053497943 := ⟨by decide, by decide⟩
private theorem b9_38_24 : Pow23Bracket 38 24 D9_r33 973261897 973261900 :=
  p23_mul_r33 (by decide) rfl rfl b9_19_12 b9_19_12 (by decide) (by decide)
private theorem b9_57_36 : Pow23Bracket 57 36 D9_r33 960162150 960162154 :=
  p23_mul_r33 (by decide) rfl rfl b9_38_24 b9_19_12 (by decide) (by decide)
private theorem b9_65_41 : Pow23Bracket 65 41 D9_r33 1011528849 1011528855 :=
  p23_mul_r33 (by decide) rfl rfl b9_57_36 b9_8_5 (by decide) (by decide)
private theorem b9_84_53 : Pow23Bracket 84 53 D9_r33 997914042 997914050 :=
  p23_mul_r33 (by decide) rfl rfl b9_65_41 b9_19_12 (by decide) (by decide)
private theorem b9_168_106 : Pow23Bracket 168 106 D9_r33 995832435 995832452 :=
  p23_mul_r33 (by decide) rfl rfl b9_84_53 b9_84_53 (by decide) (by decide)
private theorem b9_336_212 : Pow23Bracket 336 212 D9_r33 991682238 991682273 :=
  p23_mul_r33 (by decide) rfl rfl b9_168_106 b9_168_106 (by decide) (by decide)
private theorem b9_420_265 : Pow23Bracket 420 265 D9_r33 989613630 989613674 :=
  p23_mul_r33 (by decide) rfl rfl b9_336_212 b9_84_53 (by decide) (by decide)
private theorem b9_485_306 : Pow23Bracket 485 306 D9_r33 1001022736 1001022787 :=
  p23_mul_r33 (by decide) rfl rfl b9_420_265 b9_65_41 (by decide) (by decide)
private theorem b9_970_612 : Pow23Bracket 970 612 D9_r33 1002046517 1002046621 :=
  p23_mul_r33 (by decide) rfl rfl b9_485_306 b9_485_306 (by decide) (by decide)
private theorem b9_1054_665 : Pow23Bracket 1054 665 D9_r33 999956290 999956402 :=
  p23_mul_r33 (by decide) rfl rfl b9_970_612 b9_84_53 (by decide) (by decide)
private theorem b9_1539_971 : Pow23Bracket 1539 971 D9_r33 1000978981 1000979145 :=
  p23_mul_r33 (by decide) rfl rfl b9_485_306 b9_1054_665 (by decide) (by decide)

private theorem pow23Bracket_gt_one_r33 {p q D lo hi : Nat}
    (hb : Pow23Bracket p q D lo hi) (hlo : D < lo) :
    3 ^ q < 2 ^ p := by
  have h1 : D * 3 ^ q < lo * 3 ^ q :=
    Nat.mul_lt_mul_of_pos_right hlo (Nat.pow_pos (by decide))
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h1 hb.hlo)

private theorem pow23Bracket_lt_two_r33 {p q D lo hi : Nat}
    (hb : Pow23Bracket p q D lo hi) (hhi : hi < 2 * D) :
    2 ^ p < 2 * 3 ^ q := by
  have h1 : hi * 3 ^ q < (2 * D) * 3 ^ q :=
    Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide))
  have h2 : (2 * D) * 3 ^ q = D * (2 * 3 ^ q) := by ac_rfl
  rw [h2] at h1
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hb.hhi h1)

private theorem pow23Bracket_cold_margin_r33 {p q D lo hi c : Nat}
    (hD : 0 < D) (hb : Pow23Bracket p q D lo hi) (hm : (c + 1) * D ≤ c * lo) :
    (c + 1) * 3 ^ q ≤ c * 2 ^ p := by
  have h1 : D * ((c + 1) * 3 ^ q) ≤ c * (lo * 3 ^ q) := by
    have hL : D * ((c + 1) * 3 ^ q) = (c + 1) * D * 3 ^ q := by ac_rfl
    have hR : c * (lo * 3 ^ q) = c * lo * 3 ^ q := by ac_rfl
    rw [hL, hR]
    exact Nat.mul_le_mul_right (3 ^ q) hm
  have h2 : c * (lo * 3 ^ q) ≤ D * (c * 2 ^ p) := by
    have hR : D * (c * 2 ^ p) = c * (D * 2 ^ p) := by ac_rfl
    rw [hR]
    exact Nat.mul_le_mul_left c hb.hlo
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) hD

private theorem farey_milestone_advance_U_r33 {pL qL pU qU R c tU pU' qU' R' c' D loU hiU : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (hD : 0 < D)
    (hpU : pU + tU * pL = pU') (hqU : qU + tU * qL = qU')
    (hR' : qL + qU' = R')
    (hbU : Pow23Bracket pU' qU' D loU hiU)
    (hUgt : D < loU) (hcm : (c' + 1) * D ≤ c' * loU) (hlt2 : hiU < 2 * D) :
    FareyMilestone pL qL pU' qU' R' c' := by
  have hbest0 : IsBestUpperUpTo pU qU (qL + qU) := by rw [hm.hR]; exact hm.best
  have hU : 3 ^ qU' < 2 ^ pU' := pow23Bracket_gt_one_r33 hbU hUgt
  subst hpU; subst hqU; subst hR'
  have sU := farey_tower_repeat_U tU hm.bracket hbest0 hU
  exact ⟨sU.1, sU.2, rfl,
    pow23Bracket_cold_margin_r33 hD hbU hcm,
    pow23Bracket_lt_two_r33 hbU hlt2⟩

/-- **3c. 半渐近分数精确 Farey 里程碑（`R = 1636, c = 1022`，零 `native_decide`！）**：
    由 `farey_milestone_971` 单步 `U`-跃迁至 `U₁ = (1539, 971)`，保持紧余量 `c = 1022`，
    无枚举覆盖全部 `1 ≤ r ≤ 1635`！ -/
theorem farey_milestone_1636 : FareyMilestone 1054 665 1539 971 1636 1022 :=
  farey_milestone_advance_U_r33 (tU := 1) farey_milestone_971 (by decide)
    rfl rfl rfl b9_1539_971 (by decide) (by decide) (by decide)

private theorem sumR_le_len_mul_max_r33 (M : Nat) :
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

private theorem pow2_le_of_le_len2_sub_one_r33 {k x : Nat} (hx : 1 ≤ x) (hk : k ≤ len2 x - 1) :
    2 ^ k ≤ x :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk) (pow2_len2_bounds hx).2.1

private theorem pow2_mul2_le_of_len2_r33 {a b x : Nat} (hx : 1 ≤ x) (h : a + b ≤ len2 x - 1) :
    2 ^ a * 2 ^ b ≤ x := by
  rw [← Nat.pow_add 2 a b]
  exact pow2_le_of_le_len2_sub_one_r33 hx h

private theorem pow2_mul4_le_of_len2_r33 {a b c d x : Nat}
    (hx : 1 ≤ x) (h : a + b + c + d ≤ len2 x - 1) :
    2 ^ a * 2 ^ b * 2 ^ c * 2 ^ d ≤ x := by
  rw [← Nat.pow_add 2 a b, ← Nat.pow_add 2 (a + b) c, ← Nat.pow_add 2 (a + b + c) d]
  exact pow2_le_of_le_len2_sub_one_r33 hx h

/-- **3d. 旗舰定理：100% 无条件零 Rhin `1246 ≤ expSumR + L₂` 与多峰真单峰 `2^817` / `2^397` / `2^215` 强迫主定理！**：
    在**完全相同的 `< 2^61` 门槛** `1,252,079,937,961,456,250 ≤ blockX b0` 下，
    **零 Rhin、零 `b.r` 限制、零 `c`-冷、零 `hsim`**，将 `farey_milestone_1636`（`c = 1022, a = 1023`）
    与 `17*C < 7*a*S` 联立对撞 `cycle_hercher_cone_987M`（`623,217,985 ≤ sumR`），无条件同时强制：
    1. **全循环通用下界（`+28.3%` 跃升！）**：**`1246 ≤ expSumR (b0 :: bs) + len2 (blockX b0)`**；
    2. **多峰通用指数界**：`5 ^ P_exp * (3738 + 2 * L₂) ≤ 8 ^ P_exp * (5 * L₂)`；
    3. **零冷真单峰循环（`P_exp = 1`）**：**`818 ≤ len2 (blockX b0)`**（即 **`2 ^ 817 ≤ blockX b0`**，较 Round 32 暴涨 `2^332 ≈ 10^100` 倍！）；
    4. **零冷 2-峰循环（`P_exp = 2`）**：**`398 ≤ len2 (blockX b0)`**（即 **`2 ^ 397 ≤ blockX b0`**）；
    5. **零冷 3-峰循环（`P_exp = 3`）**：**`216 ≤ len2 (blockX b0)`**（即 **`2 ^ 215 ≤ blockX b0`**）！ -/
theorem cycle_987M_zero_rhin_sharp_1246_and_multipeak_master
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hxm : 1252079937961456250 ≤ blockX b0) :
    1246 ≤ expSumR (b0 :: bs) + len2 (blockX b0) ∧
    5 ^ expansiveBlockCount (b0 :: bs) * (3738 + 2 * len2 (blockX b0)) ≤
      8 ^ expansiveBlockCount (b0 :: bs) * (5 * len2 (blockX b0)) ∧
    (expansiveBlockCount (b0 :: bs) = 1 →
      818 ≤ len2 (blockX b0) ∧ 2 ^ 204 * 2 ^ 204 * 2 ^ 204 * 2 ^ 205 ≤ blockX b0) ∧
    (expansiveBlockCount (b0 :: bs) = 2 →
      398 ≤ len2 (blockX b0) ∧ 2 ^ 198 * 2 ^ 199 ≤ blockX b0) ∧
    (expansiveBlockCount (b0 :: bs) = 3 →
      216 ≤ len2 (blockX b0) ∧ 2 ^ 215 ≤ blockX b0) := by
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
  -- 预备 623,217,985 ≤ sumR (b0 :: bs)
  have hio := validChain_iterT_and_oddCount bs b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hS1 : 1 ≤ oddCount (sumRE (b0 :: bs)) (blockX b0) := by
    rw [hio.2]; simp only [sumR]; omega
  have hall_min : ∀ j < sumRE (b0 :: bs), blockX b0 ≤ iterT j (blockX b0) :=
    fun j _ => cycle_blockX_min_all_iterT b0 bs hpos hcyc hmin j
  have hcone := cycle_hercher_cone_987M hio.1 hS1 hxm hall_min
  have h623 : 623217985 ≤ sumR (b0 :: bs) := by rw [← hio.2]; exact hcone.2.2.2.1
  have hrmax := cycle_every_block_r_le_expSumR_add_len2 b0 bs hpos hcyc
  have hlen_split := contractiveBlockCount_add_expansiveBlockCount (b0 :: bs) (fun b hb => (hpos b hb).1)
  have hp_le := expansiveBlockCount_le_expSumR (b0 :: bs) (fun b hb => (hpos b hb).1)
  have h85 := cycle_expSumR_sharp_pow85_bound b0 bs hpos hcyc
  -- 1. 通用 1246 ≤ expSumR + L₂
  have h1246 : 1246 ≤ expSumR (b0 :: bs) + len2 (blockX b0) := by
    rcases Nat.lt_or_ge (expSumR (b0 :: bs) + len2 (blockX b0)) 1246 with hlt | hok
    · exfalso
      have hbr : ∀ b ∈ b0 :: bs, b.r < 1636 := fun b hb => by have := hrmax b hb; omega
      have hcon := cycle_farey_bounded_r_contractive_sharp_17_7 (M := 1000000) (a := 1023)
        farey_milestone_1636 (by decide) (by decide) (by decide) b0 bs hpos hcyc hmin hbr (by omega)
      have hSexp_le : expSumR (b0 :: bs) ≤ 1184 := by omega
      have hC_le : contractiveBlockCount (b0 :: bs) ≤ 498742 := by omega
      have hlen_le : (b0 :: bs).length ≤ 499926 := by omega
      have hsumR_le : sumR (b0 :: bs) ≤ 499926 * 1245 := by
        have h1 := sumR_le_len_mul_max_r33 1245 (b0 :: bs) (fun b hb => by have := hrmax b hb; omega)
        exact Nat.le_trans h1 (Nat.mul_le_mul_right 1245 hlen_le)
      omega
    · exact hok
  -- 2. 多峰通用指数界
  have hpeak : 5 ^ expansiveBlockCount (b0 :: bs) * (3738 + 2 * len2 (blockX b0)) ≤
      8 ^ expansiveBlockCount (b0 :: bs) * (5 * len2 (blockX b0)) := by
    have hmul : 5 ^ expansiveBlockCount (b0 :: bs) * (3738 + 2 * len2 (blockX b0)) ≤
        5 ^ expansiveBlockCount (b0 :: bs) * (3 * expSumR (b0 :: bs) + 5 * len2 (blockX b0)) :=
      Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_trans hmul h85
  -- 3. 直接 P_exp = 1 强制 818 ≤ L₂ (2^817 ≤ blockX b0)
  have hP1 : expansiveBlockCount (b0 :: bs) = 1 →
      818 ≤ len2 (blockX b0) ∧ 2 ^ 204 * 2 ^ 204 * 2 ^ 204 * 2 ^ 205 ≤ blockX b0 := by
    intro hE1
    have hL818 : 818 ≤ len2 (blockX b0) := by
      rcases Nat.lt_or_ge (len2 (blockX b0)) 818 with hlt | hok
      · exfalso
        have h85' := h85
        rw [hE1, Nat.pow_one, Nat.pow_one] at h85'
        have hSexp_le : expSumR (b0 :: bs) ≤ 817 := by omega
        have hbr : ∀ b ∈ b0 :: bs, b.r < 1636 := fun b hb => by have := hrmax b hb; omega
        have hcon := cycle_farey_bounded_r_contractive_sharp_17_7 (M := 1000000) (a := 1023)
          farey_milestone_1636 (by decide) (by decide) (by decide) b0 bs hpos hcyc hmin hbr (by omega)
        have hC_le : contractiveBlockCount (b0 :: bs) ≤ 344149 := by omega
        have hlen_le : (b0 :: bs).length ≤ 344150 := by omega
        have hsumR_le : sumR (b0 :: bs) ≤ 344150 * 1634 := by
          have h1 := sumR_le_len_mul_max_r33 1634 (b0 :: bs) (fun b hb => by have := hrmax b hb; omega)
          exact Nat.le_trans h1 (Nat.mul_le_mul_right 1634 hlen_le)
        omega
      · exact hok
    have hpow := pow2_mul4_le_of_len2_r33 hx0_pos (a := 204) (b := 204) (c := 204) (d := 205) (by omega)
    exact ⟨hL818, hpow⟩
  -- 4. 直接 P_exp = 2 强制 398 ≤ L₂ (2^397 ≤ blockX b0)
  have hP2 : expansiveBlockCount (b0 :: bs) = 2 →
      398 ≤ len2 (blockX b0) ∧ 2 ^ 198 * 2 ^ 199 ≤ blockX b0 := by
    intro hE2
    have hL398 : 398 ≤ len2 (blockX b0) := by
      rcases Nat.lt_or_ge (len2 (blockX b0)) 398 with hlt | hok
      · exfalso
        have h85' := h85
        rw [hE2] at h85'
        have h52 : 5 ^ 2 = 25 := by decide
        have h82 : 8 ^ 2 = 64 := by decide
        rw [h52, h82] at h85'
        have hSexp_le : expSumR (b0 :: bs) ≤ 1032 := by omega
        have hbr : ∀ b ∈ b0 :: bs, b.r < 1636 := fun b hb => by have := hrmax b hb; omega
        have hcon := cycle_farey_bounded_r_contractive_sharp_17_7 (M := 1000000) (a := 1023)
          farey_milestone_1636 (by decide) (by decide) (by decide) b0 bs hpos hcyc hmin hbr (by omega)
        have hC_le : contractiveBlockCount (b0 :: bs) ≤ 434714 := by omega
        have hlen_le : (b0 :: bs).length ≤ 434716 := by omega
        have hsumR_le : sumR (b0 :: bs) ≤ 434716 * 1429 := by
          have h1 := sumR_le_len_mul_max_r33 1429 (b0 :: bs) (fun b hb => by have := hrmax b hb; omega)
          exact Nat.le_trans h1 (Nat.mul_le_mul_right 1429 hlen_le)
        omega
      · exact hok
    have hpow := pow2_mul2_le_of_len2_r33 hx0_pos (a := 198) (b := 199) (by omega)
    exact ⟨hL398, hpow⟩
  -- 5. 直接 P_exp = 3 强制 216 ≤ L₂ (2^215 ≤ blockX b0)
  have hP3 : expansiveBlockCount (b0 :: bs) = 3 →
      216 ≤ len2 (blockX b0) ∧ 2 ^ 215 ≤ blockX b0 := by
    intro hE3
    have hL216 : 216 ≤ len2 (blockX b0) := by
      rcases Nat.lt_or_ge (len2 (blockX b0)) 216 with hlt | hok
      · exfalso
        have h85' := h85
        rw [hE3] at h85'
        have h53 : 5 ^ 3 = 125 := by decide
        have h83 : 8 ^ 3 = 512 := by decide
        rw [h53, h83] at h85'
        have hSexp_le : expSumR (b0 :: bs) ≤ 1109 := by omega
        have hbr : ∀ b ∈ b0 :: bs, b.r < 1636 := fun b hb => by have := hrmax b hb; omega
        have hcon := cycle_farey_bounded_r_contractive_sharp_17_7 (M := 1000000) (a := 1023)
          farey_milestone_1636 (by decide) (by decide) (by decide) b0 bs hpos hcyc hmin hbr (by omega)
        have hC_le : contractiveBlockCount (b0 :: bs) ≤ 467149 := by omega
        have hlen_le : (b0 :: bs).length ≤ 467152 := by omega
        have hsumR_le : sumR (b0 :: bs) ≤ 467152 * 1324 := by
          have h1 := sumR_le_len_mul_max_r33 1324 (b0 :: bs) (fun b hb => by have := hrmax b hb; omega)
          exact Nat.le_trans h1 (Nat.mul_le_mul_right 1324 hlen_le)
        omega
      · exact hok
    have hpow := pow2_le_of_le_len2_sub_one_r33 hx0_pos (k := 215) (by omega)
    exact ⟨hL216, hpow⟩
  exact ⟨h1246, hpeak, hP1, hP2, hP3⟩

end CollatzResearch
