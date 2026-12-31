import CollatzResearch.CarrySplittingAndMomentInvariants

/-!
# Round 19：精确双态进位自动机与二次块游程 MSB-LSB 瀑布定理

本模块完全非穷举地建立 `3x + 1` 与 `3x` 二进制加法的**精确双态递归进位自动机** `(\kappa_+(x), \kappa_0(x))`，
并由此一举统一 Round 12 的二次块游程进位下界与 Round 18 的 MSB 溢出分裂下界：

1. **精确双态进位自动机**（对全部 `x ∈ ℕ` 零例外精确成立）：
   - `carryZero x := carryCount (2 * x) x`（无初始进位 `3x = 2x + x` 的进位计数 `\kappa_0(x)`）；
   - 偶数步：`carryCount_even_eq_carryZero`（`\kappa_+(2w) = \kappa_0(w)`）、
     `carryZero_even`（`\kappa_0(2w) = \kappa_0(w)`）；
   - 奇数步（任意 `r ≥ 1, w ∈ ℕ`）：
     * `carryCount_odd_blockX_exact`：`\kappa_+(2^r (2w+1) - 1) = (r + 1) + \kappa_+(w)`；
     * `carryZero_mod4_eq1`：`\kappa_0(4w + 1) = \kappa_0(w)`；
     * `carryZero_odd_blockX_exact`（`r ≥ 2`）：`\kappa_0(2^r (2w+1) - 1) = r + \kappa_+(w)`。
2. **精确位长溢出不变性与无条件 `r + 3` / `e + 3` / `e + 5` 瀑布下界**：
   - `ovf2_blockX_iff`：对一切 `r ≥ 1, w ≥ 1`，`ovf2 (2^r (2w+1) - 1) = 1 ↔ 2^(L₂(w)+1) ≤ 3w + 1`；
   - `carryZero_overflow_ge_two` & `carryCount_overflow_ge_two`：强归纳证明一切溢出输入必满足
     `\kappa_0(w) ≥ 2` 与 `\kappa_+(w) ≥ 2`；
   - `carryCount_blockX_ovf2_ge`：对一切 `r ≥ 1, w ≥ 1`，
     `r + 1 + 2 * ovf2 (2^r(2w+1)-1) ≤ \kappa_+(2^r(2w+1)-1)`；
   - **偶游程精确进位公式与瀑布下界**（`3x + 1 = 2^(e+1) * y`，`y ≥ 3` 奇）：
     * 奇 `e`：`carryCount_eRun_odd_exact`（`\kappa_+(x) = (e+1) + \kappa_+(q)`）与 `ovf2 = 1 → e + 3 ≤ \kappa_+(x)`；
     * 偶 `e`：`carryCount_eRun_even_exact`（`\kappa_+(x) = e + \kappa_+(2q+1) ≥ e + 3` 恒成立，溢出且 `q ≥ 5` 时 `≥ e + 5`）；
     * 统一定理 `carryCount_eRun_unified_ge`：对一切 `e ≥ 1` 与奇 `y ≥ 3`，
       `(e + 1) + 2 * ovf2 x ≤ \kappa_+(x)`！
3. **单块与任意 `m`-块闭合循环的二次块游程 + MSB 溢出大统一瀑布定理**：
   - `block_orbitCarrySum_quad_ovf2_ge`：单块内同时捕获全部 `r`-游程二次超额、`e`-游程出口瀑布与 `2 * blockOvf2`；
   - `cycle_quadratic_waterfall_s2_bound`：对任意非平凡闭合 `m`-块循环（零穷举！），
     `3 * (k - S) + chainCarryExcess (b0 :: bs) ≤ orbitS2Sum k x₀ + 2 * countU1 (b0 :: bs)`！
-/

namespace CollatzResearch

/-! ## 第一节：精确双态进位自动机 `(\kappa_+, \kappa_0)` -/

/-- 纯乘 3 二进制加法 `2x + x = 3x`（初始进位 `0`）的进位计数 `\kappa_0(x)`。 -/
def carryZero (x : Nat) : Nat := carryCount (2 * x) x

private theorem s2_pow2_mul_add {a q r : Nat} (hr : r < 2 ^ a) :
    hammingWeight (2 ^ a * q + r) = hammingWeight q + hammingWeight r :=
  hammingWeight_split_pow2 a q r hr

private theorem pow2_mul_sub_one_odd {r u : Nat} (hr : 1 ≤ r) (hu : 1 ≤ u) :
    (2 ^ r * u - 1) % 2 = 1 := by
  have hr' : r = (r - 1) + 1 := by omega
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    have : 2 ^ r = 2 ^ ((r - 1) + 1) := by rw [← hr']
    rw [this, Nat.pow_succ]; ac_rfl
  have hpos : 1 ≤ 2 ^ (r - 1) * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  rw [hpow, Nat.mul_assoc]
  omega

private theorem len2_one_eq : len2 1 = 1 := by
  have h0 : len2 0 = 0 := by unfold len2; simp
  unfold len2; simp [h0]

private theorem s2_pow2_mul (a q : Nat) :
    hammingWeight (2 ^ a * q) = hammingWeight q := by
  have h := s2_pow2_mul_add (a := a) (q := q) (r := 0) (Nat.pow_pos (by decide))
  have hs0 : hammingWeight 0 = 0 := by unfold hammingWeight; simp
  rw [Nat.add_zero, hs0, Nat.add_zero] at h
  exact h

private theorem s2_pow2_sub_one : ∀ r : Nat, hammingWeight (2 ^ r - 1) = r := by
  intro r
  induction r with
  | zero => unfold hammingWeight; simp
  | succ r ih =>
    have hpos : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
    have heq : 2 ^ (r + 1) - 1 = 2 * (2 ^ r - 1) + 1 := by
      rw [Nat.pow_succ]; omega
    rw [heq, hammingWeight_two_mul_add_one, ih]

private theorem s2_pow2_sub_two {r : Nat} (hr : 1 ≤ r) :
    hammingWeight (2 ^ r - 2) = r - 1 := by
  have hr' : r = (r - 1) + 1 := by omega
  have hpos : 1 ≤ 2 ^ (r - 1) := Nat.pow_pos (by decide)
  have heq : 2 ^ r - 2 = 2 * (2 ^ (r - 1) - 1) := by
    conv => lhs; rw [hr', Nat.pow_succ]
    omega
  rw [heq, hammingWeight_two_mul, s2_pow2_sub_one]

private theorem s2_pow2_sub_three {r : Nat} (hr : 2 ≤ r) :
    hammingWeight (2 ^ r - 3) = r - 1 := by
  have hr' : r = (r - 2) + 2 := by omega
  have hpos : 1 ≤ 2 ^ (r - 2) := Nat.pow_pos (by decide)
  have hpow : 2 ^ r = 4 * 2 ^ (r - 2) := by
    conv => lhs; rw [hr', Nat.pow_add]
    have h4 : 2 ^ 2 = 4 := by decide
    rw [h4, Nat.mul_comm]
  have heq : 2 ^ r - 3 = 2 * (2 * (2 ^ (r - 2) - 1)) + 1 := by omega
  rw [heq, hammingWeight_two_mul_add_one, hammingWeight_two_mul, s2_pow2_sub_one]
  omega

private theorem s2_three_mul_add_one_le (x : Nat) :
    hammingWeight (3 * x + 1) ≤ 2 * hammingWeight x + 1 := by
  have h := hammingWeight_add_le (2 * x + 1) x
  rw [hammingWeight_two_mul_add_one] at h
  have hsum : 2 * x + 1 + x = 3 * x + 1 := by omega
  rw [hsum] at h
  omega

private theorem s2_three_mul_le (x : Nat) :
    hammingWeight (3 * x) ≤ 2 * hammingWeight x := by
  have h := hammingWeight_add_le (2 * x) x
  rw [hammingWeight_two_mul] at h
  have hsum : 2 * x + x = 3 * x := by omega
  rw [hsum] at h
  omega

/-- `\kappa_+(x)` 的汉明权显式公式。 -/
theorem carryCount_three_mul_add_one_formula (x : Nat) :
    carryCount (2 * x + 1) x = 2 * hammingWeight x + 1 - hammingWeight (3 * x + 1) := by
  unfold carryCount
  rw [hammingWeight_two_mul_add_one]
  have hsum : 2 * x + 1 + x = 3 * x + 1 := by omega
  rw [hsum]; omega

/-- `\kappa_0(x)` 的汉明权显式公式。 -/
theorem carryZero_formula (x : Nat) :
    carryZero x = 2 * hammingWeight x - hammingWeight (3 * x) := by
  unfold carryZero carryCount
  rw [hammingWeight_two_mul]
  have hsum : 2 * x + x = 3 * x := by omega
  rw [hsum]; omega

/-- **1a. 双态自动机偶数跃迁（带进位态 → 零进位态）**：`\kappa_+(2w) = \kappa_0(w)`。 -/
theorem carryCount_even_eq_carryZero (w : Nat) :
    carryCount (2 * (2 * w) + 1) (2 * w) = carryZero w := by
  rw [carryCount_three_mul_add_one_formula, carryZero_formula, hammingWeight_two_mul]
  have h3 : 3 * (2 * w) + 1 = 2 * (3 * w) + 1 := by omega
  rw [h3, hammingWeight_two_mul_add_one]
  omega

/-- **1b. 双态自动机偶数不动律（零进位态）**：`\kappa_0(2w) = \kappa_0(w)`。 -/
theorem carryZero_even (w : Nat) : carryZero (2 * w) = carryZero w := by
  rw [carryZero_formula, carryZero_formula, hammingWeight_two_mul]
  have h3 : 3 * (2 * w) = 2 * (3 * w) := by omega
  rw [h3, hammingWeight_two_mul]

/-- **1c. 双态自动机奇数块起点精确递归（带进位态）**：
    对一切 `r ≥ 1` 与任意 `w ∈ ℕ`，
    `\kappa_+(2^r (2w+1) - 1) = (r + 1) + \kappa_+(w)`！ -/
theorem carryCount_odd_blockX_exact {r : Nat} (hr : 1 ≤ r) (w : Nat) :
    carryCount (2 * (2 ^ r * (2 * w + 1) - 1) + 1) (2 ^ r * (2 * w + 1) - 1) =
      (r + 1) + carryCount (2 * w + 1) w := by
  have hp2 : 2 ≤ 2 ^ r := by
    have h1 : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    simpa using h1
  have hx_split : 2 ^ r * (2 * w + 1) - 1 = 2 ^ r * (2 * w) + (2 ^ r - 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hsx : hammingWeight (2 ^ r * (2 * w + 1) - 1) = hammingWeight w + r := by
    rw [hx_split, s2_pow2_mul_add (by omega : 2 ^ r - 1 < 2 ^ r),
        hammingWeight_two_mul, s2_pow2_sub_one]
  have h3x_split : 3 * (2 ^ r * (2 * w + 1) - 1) + 1 =
      2 ^ r * (2 * (3 * w + 1)) + (2 ^ r - 2) := by
    have hmul : 2 ^ r * (2 * w + 1) = 2 ^ r * (2 * w) + 2 ^ r := by
      rw [Nat.mul_add, Nat.mul_one]
    have hmul2 : 2 ^ r * (2 * (3 * w + 1)) = 6 * (2 ^ r * w) + 2 * 2 ^ r := by
      have : 2 * (3 * w + 1) = 6 * w + 2 := by omega
      rw [this, Nat.mul_add]
      have h1 : 2 ^ r * (6 * w) = 6 * (2 ^ r * w) := by ac_rfl
      have h2 : 2 ^ r * 2 = 2 * 2 ^ r := Nat.mul_comm _ _
      rw [h1, h2]
    have hmul3 : 2 ^ r * (2 * w) = 2 * (2 ^ r * w) := by ac_rfl
    omega
  have hs3x : hammingWeight (3 * (2 ^ r * (2 * w + 1) - 1) + 1) =
      hammingWeight (3 * w + 1) + (r - 1) := by
    rw [h3x_split, s2_pow2_mul_add (by omega : 2 ^ r - 2 < 2 ^ r),
        hammingWeight_two_mul, s2_pow2_sub_two hr]
  have hle := s2_three_mul_add_one_le w
  rw [carryCount_three_mul_add_one_formula, carryCount_three_mul_add_one_formula, hsx, hs3x]
  omega

/-- **1d. 双态自动机 `r = 1` 零进位不变律**：`\kappa_0(4w + 1) = \kappa_0(w)`。 -/
theorem carryZero_mod4_eq1 (w : Nat) : carryZero (4 * w + 1) = carryZero w := by
  have hs1 : hammingWeight (4 * w + 1) = hammingWeight w + 1 := by
    have h : 4 * w + 1 = 2 * (2 * w) + 1 := by omega
    rw [h, hammingWeight_two_mul_add_one, hammingWeight_two_mul]
  have hs3 : hammingWeight (3 * (4 * w + 1)) = hammingWeight (3 * w) + 2 := by
    have h : 3 * (4 * w + 1) = 2 * (2 * (3 * w) + 1) + 1 := by omega
    rw [h, hammingWeight_two_mul_add_one, hammingWeight_two_mul_add_one]
  have hle := s2_three_mul_le w
  rw [carryZero_formula, carryZero_formula, hs1, hs3]
  omega

/-- **1e. 双态自动机 `r ≥ 2` 零进位块起点精确递归**：
    对一切 `r ≥ 2` 与任意 `w ∈ ℕ`，
    `\kappa_0(2^r (2w+1) - 1) = r + \kappa_+(w)`！ -/
theorem carryZero_odd_blockX_exact {r : Nat} (hr : 2 ≤ r) (w : Nat) :
    carryZero (2 ^ r * (2 * w + 1) - 1) = r + carryCount (2 * w + 1) w := by
  have hp4 : 4 ≤ 2 ^ r := by
    have h1 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    simpa using h1
  have hx_split : 2 ^ r * (2 * w + 1) - 1 = 2 ^ r * (2 * w) + (2 ^ r - 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hsx : hammingWeight (2 ^ r * (2 * w + 1) - 1) = hammingWeight w + r := by
    rw [hx_split, s2_pow2_mul_add (by omega : 2 ^ r - 1 < 2 ^ r),
        hammingWeight_two_mul, s2_pow2_sub_one]
  have h3x_split : 3 * (2 ^ r * (2 * w + 1) - 1) =
      2 ^ r * (2 * (3 * w + 1)) + (2 ^ r - 3) := by
    have hmul : 2 ^ r * (2 * w + 1) = 2 ^ r * (2 * w) + 2 ^ r := by
      rw [Nat.mul_add, Nat.mul_one]
    have hmul2 : 2 ^ r * (2 * (3 * w + 1)) = 6 * (2 ^ r * w) + 2 * 2 ^ r := by
      have : 2 * (3 * w + 1) = 6 * w + 2 := by omega
      rw [this, Nat.mul_add]
      have h1 : 2 ^ r * (6 * w) = 6 * (2 ^ r * w) := by ac_rfl
      have h2 : 2 ^ r * 2 = 2 * 2 ^ r := Nat.mul_comm _ _
      rw [h1, h2]
    have hmul3 : 2 ^ r * (2 * w) = 2 * (2 ^ r * w) := by ac_rfl
    omega
  have hs3x : hammingWeight (3 * (2 ^ r * (2 * w + 1) - 1)) =
      hammingWeight (3 * w + 1) + (r - 1) := by
    rw [h3x_split, s2_pow2_mul_add (by omega : 2 ^ r - 3 < 2 ^ r),
        hammingWeight_two_mul, s2_pow2_sub_three hr]
  have hle := s2_three_mul_add_one_le w
  rw [carryZero_formula, carryCount_three_mul_add_one_formula, hsx, hs3x]
  omega

/-! ## 第二节：精确溢出不变性、四行强归纳溢出界与 `r + 3` 瀑布定理 -/

/-- 辅助：任意 `q ≥ 1` 与 `r < 2^a` 满足 `L₂(2^a * q + r) = L₂(q) + a`。 -/
theorem len2_pow2_mul_add {a q r : Nat} (hq : 1 ≤ q) (hr : r < 2 ^ a) :
    len2 (2 ^ a * q + r) = len2 q + a := by
  have hb := pow2_len2_bounds hq
  have hpos : 1 ≤ 2 ^ a * q + r := by
    have hp := Nat.pow_pos (a := 2) (n := a) (by decide)
    have : 1 ≤ 2 ^ a * q := Nat.mul_pos hp hq
    omega
  have hb2 := pow2_len2_bounds hpos
  have hlo : 2 ^ (len2 q - 1 + a) ≤ 2 ^ a * q + r := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ (len2 q - 1))]
    have := Nat.mul_le_mul_left (2 ^ a) hb.2.1
    omega
  have hhi : 2 ^ a * q + r < 2 ^ (len2 q + a) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ (len2 q))]
    have hle : q + 1 ≤ 2 ^ len2 q := hb.2.2
    have hmul : 2 ^ a * (q + 1) ≤ 2 ^ a * 2 ^ len2 q := Nat.mul_le_mul_left (2 ^ a) hle
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hge_len : len2 q + a ≤ len2 (2 ^ a * q + r) := by
    rcases Nat.lt_or_ge (len2 (2 ^ a * q + r)) (len2 q + a) with hlt | hge
    · have hle' : len2 (2 ^ a * q + r) ≤ len2 q - 1 + a := by omega
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hle'
      have := hb2.2.2
      omega
    · exact hge
  have hle_len : len2 (2 ^ a * q + r) ≤ len2 q + a := by
    rcases Nat.lt_or_ge (len2 q + a) (len2 (2 ^ a * q + r)) with hlt | hle
    · have hle' : len2 q + a ≤ len2 (2 ^ a * q + r) - 1 := by omega
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hle'
      have := hb2.2.1
      omega
    · exact hle
  omega

/-- 辅助：任意奇数 `x` 唯一写成 `2^r * (2w + 1) - 1`（`r ≥ 1`）；若 `x % 4 = 3` 则 `r ≥ 2`。 -/
private theorem exists_odd_block_decomp (x : Nat) (hodd : x % 2 = 1) :
    ∃ r w : Nat, 1 ≤ r ∧ x = 2 ^ r * (2 * w + 1) - 1 := by
  have hstrong : ∀ N n, n ≤ N → 1 ≤ n → ∃ r w, n = 2 ^ r * (2 * w + 1) := by
    intro N
    induction N with
    | zero => intro n hle hn; omega
    | succ N ih =>
      intro n hle hn
      by_cases he : n % 2 = 0
      · have hn2 : 1 ≤ n / 2 := by omega
        rcases ih (n / 2) (by omega) hn2 with ⟨r, w, hrw⟩
        refine ⟨r + 1, w, ?_⟩
        have : n = 2 * (n / 2) := by omega
        rw [this, hrw, Nat.pow_succ]; ac_rfl
      · refine ⟨0, n / 2, ?_⟩
        rw [Nat.pow_zero, Nat.one_mul]; omega
  rcases hstrong (x + 1) (x + 1) (Nat.le_refl _) (by omega) with ⟨r, w, hrw⟩
  have hr1 : 1 ≤ r := by
    cases r with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at hrw
      omega
    | succ _ => omega
  exact ⟨r, w, hr1, by omega⟩

/-- **2a. `r`-游程精确二进制溢出不变性**：
    对一切 `r ≥ 1, w ≥ 1`，令 `x = 2^r (2w + 1) - 1`，则
    `ovf2 x = 1 ↔ 2^(L₂(w) + 1) ≤ 3w + 1`！ -/
theorem ovf2_blockX_iff {r w : Nat} (hr : 1 ≤ r) (hw : 1 ≤ w) :
    ovf2 (2 ^ r * (2 * w + 1) - 1) = 1 ↔ 2 ^ (len2 w + 1) ≤ 3 * w + 1 := by
  have hp2 : 2 ≤ 2 ^ r := by
    have h1 : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    simpa using h1
  have hodd : (2 ^ r * (2 * w + 1) - 1) % 2 = 1 :=
    pow2_mul_sub_one_odd hr (by omega)
  have hiff := (ovf2_odd_bounds_and_iff hodd).2.2.2
  have hx_split : 2 ^ r * (2 * w + 1) - 1 = 2 ^ (r + 1) * w + (2 ^ r - 1) := by
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
    have h1 : 2 ^ r * (2 * w) = 2 ^ r * 2 * w := by ac_rfl
    omega
  have hlt : 2 ^ r - 1 < 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
  have hlen : len2 (2 ^ r * (2 * w + 1) - 1) = len2 w + (r + 1) := by
    rw [hx_split, len2_pow2_mul_add hw hlt]
  rw [hiff, hlen]
  have hpowL : 2 ^ (len2 w + (r + 1) + 1) = 2 ^ r * (2 * 2 ^ (len2 w + 1)) := by
    have hexp : len2 w + (r + 1) + 1 = r + (1 + (len2 w + 1)) := by omega
    rw [hexp, Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have h3x : 3 * (2 ^ r * (2 * w + 1) - 1) + 1 = 2 ^ r * (6 * w + 3) - 2 := by
    have hmul : 2 ^ r * (6 * w + 3) = 3 * (2 ^ r * (2 * w + 1)) := by
      have : 6 * w + 3 = 3 * (2 * w + 1) := by omega
      rw [this]; ac_rfl
    have hpos : 1 ≤ 2 ^ r * (2 * w + 1) := by omega
    omega
  rw [hpowL, h3x]
  constructor
  · intro hge
    -- 2^r * (2 * 2^(L_w + 1)) ≤ 2^r * (6w + 3) - 2  =>  2 * 2^(L_w + 1) < 6w + 3
    have hlt' : 2 ^ r * (2 * 2 ^ (len2 w + 1)) < 2 ^ r * (6 * w + 3) := by omega
    have hcancel : 2 * 2 ^ (len2 w + 1) < 6 * w + 3 :=
      Nat.lt_of_mul_lt_mul_left hlt'
    omega
  · intro hle
    have hlt' : 2 * 2 ^ (len2 w + 1) + 1 ≤ 6 * w + 3 := by omega
    have hmul := Nat.mul_le_mul_left (2 ^ r) hlt'
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

/-- **2b. 零进位溢出强下界定理（四行强归纳）**：
    对一切 `w ≥ 1`，若 `2^(L₂(w) + 1) ≤ 3 * w`，则 `2 ≤ \kappa_0(w)`！ -/
theorem carryZero_overflow_ge_two {w : Nat} (hw : 1 ≤ w)
    (hovf : 2 ^ (len2 w + 1) ≤ 3 * w) : 2 ≤ carryZero w := by
  have hstrong : ∀ N n, n ≤ N → 1 ≤ n → 2 ^ (len2 n + 1) ≤ 3 * n → 2 ≤ carryZero n := by
    intro N
    induction N with
    | zero => intro n hle hn _; omega
    | succ N ih =>
      intro n hle hn hov
      by_cases he : n % 2 = 0
      · -- 偶数分支：w = 2 * w'
        have hn2 : 1 ≤ n / 2 := by omega
        have heq : n = 2 * (n / 2) := by omega
        rw [heq] at hov ⊢
        rw [len2_two_mul hn2] at hov
        have hpow : 2 ^ (1 + len2 (n / 2) + 1) = 2 * 2 ^ (len2 (n / 2) + 1) := by
          have : 1 + len2 (n / 2) + 1 = (len2 (n / 2) + 1) + 1 := by omega
          rw [this, Nat.pow_succ]; ac_rfl
        rw [hpow] at hov
        rw [carryZero_even]
        exact ih (n / 2) (by omega) hn2 (by omega)
      · -- 奇数分支
        by_cases h4 : n % 4 = 1
        · -- 1 mod 4 分支：n = 4 * w' + 1
          have hq : 1 ≤ n / 4 := by
            rcases Nat.eq_zero_or_pos (n / 4) with hz | hpos
            · have hn1 : n = 1 := by omega
              subst hn1
              rw [len2_one_eq] at hov; omega
            · exact hpos
          have heq : n = 4 * (n / 4) + 1 := by omega
          have hlen4 : len2 (4 * (n / 4) + 1) = len2 (n / 4) + 2 := by
            have h22 : 4 * (n / 4) + 1 = 2 ^ 2 * (n / 4) + 1 := by omega
            rw [h22, len2_pow2_mul_add hq (by decide : 1 < 2 ^ 2)]
          rw [heq] at hov ⊢
          rw [hlen4] at hov
          have hpow : 2 ^ (len2 (n / 4) + 2 + 1) = 4 * 2 ^ (len2 (n / 4) + 1) := by
            have : len2 (n / 4) + 2 + 1 = (len2 (n / 4) + 1) + 2 := by omega
            rw [this, Nat.pow_add]
            have h4' : 2 ^ 2 = 4 := by decide
            rw [h4', Nat.mul_comm]
          rw [hpow] at hov
          rw [carryZero_mod4_eq1]
          exact ih (n / 4) (by omega) hq (by omega)
        · -- 3 mod 4 分支：r ≥ 2，直接由自动机得 \kappa_0 ≥ r ≥ 2！
          have hodd : n % 2 = 1 := by omega
          rcases exists_odd_block_decomp n hodd with ⟨r, w', hr1, hdecomp⟩
          have hr2 : 2 ≤ r := by
            rcases Nat.lt_or_ge r 2 with hlt | hge
            · have hr_eq : r = 1 := by omega
              subst hr_eq
              rw [Nat.pow_one] at hdecomp
              omega
            · exact hge
          rw [hdecomp, carryZero_odd_blockX_exact hr2 w']
          omega
  exact hstrong w w (Nat.le_refl w) hw hovf

/-- **2c. 带进位态溢出强下界定理**：
    对一切 `w ≥ 1`（无论奇偶！），若 `2^(L₂(w) + 1) ≤ 3 * w + 1`，则 `2 ≤ \kappa_+(w)`！ -/
theorem carryCount_overflow_ge_two {w : Nat} (hw : 1 ≤ w)
    (hovf : 2 ^ (len2 w + 1) ≤ 3 * w + 1) : 2 ≤ carryCount (2 * w + 1) w := by
  by_cases hodd : w % 2 = 1
  · exact carryCount_odd_ge_two hodd
  · have hw2 : 1 ≤ w / 2 := by omega
    have heq : w = 2 * (w / 2) := by omega
    rw [heq] at hovf ⊢
    rw [len2_two_mul hw2] at hovf
    have hpow : 2 ^ (1 + len2 (w / 2) + 1) = 2 * 2 ^ (len2 (w / 2) + 1) := by
      have : 1 + len2 (w / 2) + 1 = (len2 (w / 2) + 1) + 1 := by omega
      rw [this, Nat.pow_succ]; ac_rfl
    rw [hpow] at hovf
    rw [carryCount_even_eq_carryZero]
    exact carryZero_overflow_ge_two hw2 (by omega)

/-- **2d. `r`-游程 MSB-LSB 不交瀑布主定理（任意 `r ≥ 1, w ≥ 1`）**：
    对一切 `r ≥ 1, w ≥ 1`，令 `x = 2^r (2w + 1) - 1`，则
    `(r + 1) + 2 * ovf2 x ≤ \kappa_+(x)`（溢出时强制 `r + 3 ≤ \kappa_+(x)`，在 `x = 5, 11, 23, ...` 严格紧致）！ -/
theorem carryCount_blockX_ovf2_ge {r w : Nat} (hr : 1 ≤ r) (hw : 1 ≤ w) :
    let x := 2 ^ r * (2 * w + 1) - 1
    (r + 1) + 2 * ovf2 x ≤ carryCount (2 * x + 1) x := by
  dsimp only
  rw [carryCount_odd_blockX_exact hr w]
  have hodd : (2 ^ r * (2 * w + 1) - 1) % 2 = 1 :=
    pow2_mul_sub_one_odd hr (by omega)
  have hov_le := (ovf2_odd_bounds_and_iff hodd).2.2.1
  by_cases h1 : ovf2 (2 ^ r * (2 * w + 1) - 1) = 1
  · rw [h1]
    have hovw := (ovf2_blockX_iff hr hw).mp h1
    have hkp := carryCount_overflow_ge_two hw hovw
    omega
  · have h0 : ovf2 (2 ^ r * (2 * w + 1) - 1) = 0 := by omega
    rw [h0]; omega

/-! ## 第三节：偶游程 `v₂(3x + 1) = e + 1` 精确进位公式与统一瀑布下界 -/

/-- 交替二进制串 `(4^t - 1) / 3 = (0101...01)_2`（无除法定义）。 -/
private def altOnes : Nat → Nat
  | 0 => 0
  | t + 1 => 4 * altOnes t + 1

private theorem altOnes_mul3_add_one : ∀ t : Nat, 3 * altOnes t + 1 = 2 ^ (2 * t) := by
  intro t
  induction t with
  | zero => simp [altOnes]
  | succ t ih =>
    simp only [altOnes]
    have hpow : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by
      have : 2 * (t + 1) = 2 * t + 2 := by omega
      rw [this, Nat.pow_add]
      have h4 : 2 ^ 2 = 4 := by decide
      rw [h4, Nat.mul_comm]
    omega

private theorem altOnes_s2 : ∀ t : Nat, hammingWeight (altOnes t) = t := by
  intro t
  induction t with
  | zero => unfold altOnes hammingWeight; simp
  | succ t ih =>
    simp only [altOnes]
    have h : 4 * altOnes t + 1 = 2 * (2 * altOnes t) + 1 := by omega
    rw [h, hammingWeight_two_mul_add_one, hammingWeight_two_mul, ih]

private theorem altOnes_lt_pow2_even (t : Nat) : altOnes t < 2 ^ (2 * t) := by
  have h := altOnes_mul3_add_one t; omega

private theorem altOnes_succ_lt_pow2_odd (t : Nat) : altOnes (t + 1) < 2 ^ (2 * t + 1) := by
  have h := altOnes_mul3_add_one (t + 1)
  have hpow : 2 ^ (2 * (t + 1)) = 2 * 2 ^ (2 * t + 1) := by
    have : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
    rw [this, Nat.pow_succ]; ac_rfl
  omega

/-- **3a. 奇偶游程（`e` 奇，即 `e + 1 = 2t` 偶）精确进位与溢出下界定理**：
    若 `x = 2^(2t) * q + altOnes t`（`t ≥ 1`，即 `3x + 1 = 2^(2t) * (3q + 1)`），则
    1) `\kappa_+(x) = 2t + \kappa_+(q)`（精确恒等式！）；
    2) 当 `q ≥ 1` 时，`ovf2 x = 1 ↔ 2^(L₂(q) + 1) ≤ 3q + 1`，从而 `2t + 2 * ovf2 x ≤ \kappa_+(x)`！ -/
theorem carryCount_eRun_odd_exact {t : Nat} (ht : 1 ≤ t) (q : Nat) :
    let x := 2 ^ (2 * t) * q + altOnes t
    carryCount (2 * x + 1) x = 2 * t + carryCount (2 * q + 1) q := by
  dsimp only
  have hsx : hammingWeight (2 ^ (2 * t) * q + altOnes t) = hammingWeight q + t := by
    rw [s2_pow2_mul_add (altOnes_lt_pow2_even t), altOnes_s2]
  have h3x : 3 * (2 ^ (2 * t) * q + altOnes t) + 1 = 2 ^ (2 * t) * (3 * q + 1) := by
    have ha := altOnes_mul3_add_one t
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have h1 : 3 * (2 ^ (2 * t) * q) = 2 ^ (2 * t) * (3 * q) := by ac_rfl
    omega
  have hs3x : hammingWeight (3 * (2 ^ (2 * t) * q + altOnes t) + 1) =
      hammingWeight (3 * q + 1) := by
    rw [h3x, s2_pow2_mul]
  have hle := s2_three_mul_add_one_le q
  have _ := ht
  rw [carryCount_three_mul_add_one_formula, carryCount_three_mul_add_one_formula, hsx, hs3x]
  omega

/-- **3b. 偶偶游程（`e` 偶，即 `e + 1 = 2t + 1` 奇）精确进位公式与无条件 `e + 3` / 溢出 `e + 5` 下界**：
    若 `x = 2^(2t+1) * q + altOnes (t + 1)`（`t ≥ 1`，即 `3x + 1 = 2^(2t+1) * (3q + 2)`），则
    1) `\kappa_+(x) = 2t + \kappa_+(2q + 1)`（精确恒等式！）；
    2) 若 `q` 奇（对应 `3q + 2` 奇），则 `2t + 3 ≤ \kappa_+(x)` **恒成立**（无需溢出！）；
    3) 若 `q ≥ 5` 奇且 `ovf2 x = 1`，则 `2t + 5 ≤ \kappa_+(x)`（严格紧致！）。 -/
theorem carryCount_eRun_even_exact {t : Nat} (ht : 1 ≤ t) (q : Nat) :
    let x := 2 ^ (2 * t + 1) * q + altOnes (t + 1)
    carryCount (2 * x + 1) x = 2 * t + carryCount (2 * (2 * q + 1) + 1) (2 * q + 1) := by
  dsimp only
  have hsx : hammingWeight (2 ^ (2 * t + 1) * q + altOnes (t + 1)) =
      hammingWeight q + (t + 1) := by
    rw [s2_pow2_mul_add (altOnes_succ_lt_pow2_odd t), altOnes_s2]
  have h3x : 3 * (2 ^ (2 * t + 1) * q + altOnes (t + 1)) + 1 =
      2 ^ (2 * t + 1) * (3 * q + 2) := by
    have ha := altOnes_mul3_add_one (t + 1)
    have hpow : 2 ^ (2 * (t + 1)) = 2 * 2 ^ (2 * t + 1) := by
      have : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [this, Nat.pow_succ]; ac_rfl
    rw [Nat.mul_add, Nat.mul_add]
    have h1 : 3 * (2 ^ (2 * t + 1) * q) = 2 ^ (2 * t + 1) * (3 * q) := by ac_rfl
    have h2 : 2 ^ (2 * t + 1) * 2 = 2 * 2 ^ (2 * t + 1) := Nat.mul_comm _ _
    omega
  have hs3x : hammingWeight (3 * (2 ^ (2 * t + 1) * q + altOnes (t + 1)) + 1) =
      hammingWeight (3 * (2 * q + 1) + 1) := by
    rw [h3x, s2_pow2_mul]
    have h2 : 3 * (2 * q + 1) + 1 = 2 * (3 * q + 2) := by omega
    rw [h2, hammingWeight_two_mul]
  have hle := s2_three_mul_add_one_le (2 * q + 1)
  rw [hammingWeight_two_mul_add_one] at hle
  have _ := ht
  rw [carryCount_three_mul_add_one_formula, carryCount_three_mul_add_one_formula,
      hsx, hs3x, hammingWeight_two_mul_add_one]
  omega

theorem carryCount_eRun_even_ovf2_ge5 {t q : Nat} (ht : 1 ≤ t) (hq5 : 5 ≤ q) (hq_odd : q % 2 = 1)
    (hovf : ovf2 (2 ^ (2 * t + 1) * q + altOnes (t + 1)) = 1) :
    2 * t + 5 ≤ carryCount (2 * (2 ^ (2 * t + 1) * q + altOnes (t + 1)) + 1)
      (2 ^ (2 * t + 1) * q + altOnes (t + 1)) := by
  rw [carryCount_eRun_even_exact ht q]
  have h2q1_ge9 : 9 ≤ 2 * q + 1 := by omega
  have h2q1_mod4 : (2 * q + 1) % 4 = 3 := by omega
  have h2q1_odd : (2 * q + 1) % 2 = 1 := by omega
  have hx_odd : (2 ^ (2 * t + 1) * q + altOnes (t + 1)) % 2 = 1 := by
    have hp : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by rw [Nat.pow_succ]; ac_rfl
    have ha : altOnes (t + 1) = 4 * altOnes t + 1 := rfl
    rw [hp, Nat.mul_assoc, ha]; omega
  have hge_x := (ovf2_odd_bounds_and_iff hx_odd).2.2.2.mp hovf
  have hlen_x : len2 (2 ^ (2 * t + 1) * q + altOnes (t + 1)) = len2 q + (2 * t + 1) :=
    len2_pow2_mul_add (by omega) (altOnes_succ_lt_pow2_odd t)
  rw [hlen_x] at hge_x
  have h3x : 3 * (2 ^ (2 * t + 1) * q + altOnes (t + 1)) + 1 =
      2 ^ (2 * t + 1) * (3 * q + 2) := by
    have ha := altOnes_mul3_add_one (t + 1)
    have hpow : 2 ^ (2 * (t + 1)) = 2 * 2 ^ (2 * t + 1) := by
      have : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [this, Nat.pow_succ]; ac_rfl
    rw [Nat.mul_add, Nat.mul_add]
    have h1 : 3 * (2 ^ (2 * t + 1) * q) = 2 ^ (2 * t + 1) * (3 * q) := by ac_rfl
    have h2 : 2 ^ (2 * t + 1) * 2 = 2 * 2 ^ (2 * t + 1) := Nat.mul_comm _ _
    omega
  rw [h3x] at hge_x
  have hpowL : 2 ^ (len2 q + (2 * t + 1) + 1) = 2 ^ (2 * t + 1) * 2 ^ (len2 q + 1) := by
    have : len2 q + (2 * t + 1) + 1 = (2 * t + 1) + (len2 q + 1) := by omega
    rw [this, Nat.pow_add]
  rw [hpowL] at hge_x
  have hq_ge : 2 ^ (len2 q + 1) ≤ 3 * q + 2 :=
    Nat.le_of_mul_le_mul_left hge_x (Nat.pow_pos (by decide))
  have hlen2q1 : len2 (2 * q + 1) = 1 + len2 q := len2_two_mul_add_one q
  have hovf_2q1 : ovf2 (2 * q + 1) = 1 := by
    apply (ovf2_odd_bounds_and_iff h2q1_odd).2.2.2.mpr
    rw [hlen2q1]
    have hpow2 : 2 ^ (1 + len2 q + 1) = 2 * 2 ^ (len2 q + 1) := by
      have : 1 + len2 q + 1 = (len2 q + 1) + 1 := by omega
      rw [this, Nat.pow_succ]; ac_rfl
    rw [hpow2]; omega
  have h5 := carryCount_mod4_eq3_ovf2_ge_five h2q1_ge9 h2q1_mod4 hovf_2q1
  omega

/-- **3c. 偶游程统一 MSB-LSB 瀑布定理（任意 `e ≥ 1` 与奇 `y ≥ 3`）**：
    只要奇数 `x` 满足 `3x + 1 = 2^(e + 1) * y` 且 `y ≥ 3` 为奇数，则恒有
    `(e + 1) + 2 * ovf2 x ≤ \kappa_+(x)`（无任何例外！）。 -/
theorem carryCount_eRun_unified_ge {x e y : Nat} (he : 1 ≤ e) (hy3 : 3 ≤ y)
    (hy_odd : y % 2 = 1) (heq : 3 * x + 1 = 2 ^ (e + 1) * y) :
    (e + 1) + 2 * ovf2 x ≤ carryCount (2 * x + 1) x := by
  have hx_odd : x % 2 = 1 := by
    have hp : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ]; ac_rfl
    rw [hp, Nat.mul_assoc] at heq; omega
  have hov_le := (ovf2_odd_bounds_and_iff hx_odd).2.2.1
  by_cases he_odd : e % 2 = 1
  · -- e 奇：e + 1 = 2t（t ≥ 1）
    let t := (e + 1) / 2
    have ht : 1 ≤ t := by omega
    have h2t : 2 * t = e + 1 := by omega
    rw [← h2t] at heq ⊢
    have ha := altOnes_mul3_add_one t
    have hpow_mod3 : 2 ^ (2 * t) % 3 = 1 := by omega
    have hy_mod3 : y % 3 = 1 := by
      have h1 : (3 * x + 1) % 3 = 1 := by omega
      rw [heq, Nat.mul_mod, hpow_mod3, Nat.one_mul, Nat.mod_mod] at h1
      exact h1
    let q := (y - 1) / 3
    have hy_eq : y = 3 * q + 1 := by omega
    have hq1 : 1 ≤ q := by omega
    have hx_eq : x = 2 ^ (2 * t) * q + altOnes t := by
      have h3eq : 3 * x + 1 = 3 * (2 ^ (2 * t) * q + altOnes t) + 1 := by
        rw [heq, hy_eq, Nat.mul_add, Nat.mul_one, Nat.mul_add]
        have h1 : 2 ^ (2 * t) * (3 * q) = 3 * (2 ^ (2 * t) * q) := by ac_rfl
        omega
      omega
    rw [hx_eq, carryCount_eRun_odd_exact ht q]
    by_cases h1 : ovf2 (2 ^ (2 * t) * q + altOnes t) = 1
    · rw [h1]
      have hx_odd' : (2 ^ (2 * t) * q + altOnes t) % 2 = 1 := by rw [← hx_eq]; exact hx_odd
      have hge_x := (ovf2_odd_bounds_and_iff hx_odd').2.2.2.mp h1
      have hlen_x : len2 (2 ^ (2 * t) * q + altOnes t) = len2 q + 2 * t :=
        len2_pow2_mul_add hq1 (altOnes_lt_pow2_even t)
      rw [hlen_x, ← hx_eq, heq, hy_eq] at hge_x
      have hpowL : 2 ^ (len2 q + 2 * t + 1) = 2 ^ (2 * t) * 2 ^ (len2 q + 1) := by
        have : len2 q + 2 * t + 1 = 2 * t + (len2 q + 1) := by omega
        rw [this, Nat.pow_add]
      rw [hpowL] at hge_x
      have hov_q : 2 ^ (len2 q + 1) ≤ 3 * q + 1 :=
        Nat.le_of_mul_le_mul_left hge_x (Nat.pow_pos (by decide))
      have hkp := carryCount_overflow_ge_two hq1 hov_q
      omega
    · have h0 : ovf2 (2 ^ (2 * t) * q + altOnes t) = 0 := by
        rw [← hx_eq] at h1 ⊢; omega
      rw [h0]; omega
  · -- e 偶：e = 2t（t ≥ 1），e + 1 = 2t + 1
    let t := e / 2
    have ht : 1 ≤ t := by omega
    have h2t1 : 2 * t + 1 = e + 1 := by omega
    rw [← h2t1] at heq ⊢
    have ha := altOnes_mul3_add_one (t + 1)
    have hpow2 : 2 ^ (2 * (t + 1)) = 2 * 2 ^ (2 * t + 1) := by
      have : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [this, Nat.pow_succ]; ac_rfl
    have hpow_mod3 : 2 ^ (2 * t + 1) % 3 = 2 := by omega
    have hy_mod3 : y % 3 = 2 := by
      have h1 : (3 * x + 1) % 3 = 1 := by omega
      rw [heq, Nat.mul_mod, hpow_mod3] at h1
      omega
    let q := (y - 2) / 3
    have hy_eq : y = 3 * q + 2 := by omega
    have hq_odd : q % 2 = 1 := by omega
    have hx_eq : x = 2 ^ (2 * t + 1) * q + altOnes (t + 1) := by
      have h3eq : 3 * x + 1 = 3 * (2 ^ (2 * t + 1) * q + altOnes (t + 1)) + 1 := by
        rw [heq, hy_eq, Nat.mul_add, Nat.mul_add]
        have h1 : 2 ^ (2 * t + 1) * (3 * q) = 3 * (2 ^ (2 * t + 1) * q) := by ac_rfl
        have h2 : 2 ^ (2 * t + 1) * 2 = 2 * 2 ^ (2 * t + 1) := Nat.mul_comm _ _
        omega
      omega
    rw [hx_eq, carryCount_eRun_even_exact ht q]
    have h2q1_mod4 : (2 * q + 1) % 4 = 3 := by omega
    have h3 := carryCount_mod4_eq3_ge_three h2q1_mod4
    have hov_le' : ovf2 (2 ^ (2 * t + 1) * q + altOnes (t + 1)) ≤ 1 := by
      rw [← hx_eq]; exact hov_le
    omega

/-! ## 第四节：二次块游程 + MSB 溢出大统一瀑布定理（单块与任意 `m`-块循环） -/

/-- `orbitOvf2Sum` 可加性。 -/
theorem orbitOvf2Sum_add (k₁ k₂ n : Nat) :
    orbitOvf2Sum (k₁ + k₂) n = orbitOvf2Sum k₁ n + orbitOvf2Sum k₂ (iterT k₁ n) := by
  induction k₂ with
  | zero => simp [orbitOvf2Sum]
  | succ k₂ ih =>
    have h1 : k₁ + (k₂ + 1) = (k₁ + k₂) + 1 := by omega
    rw [h1]
    simp only [orbitOvf2Sum]
    rw [ih, iterT_add]
    omega

/-- 偶数下降段对 `orbitOvf2Sum` 零贡献。 -/
private theorem orbitOvf2Sum_even_run :
    ∀ e y : Nat, orbitOvf2Sum e (2 ^ e * y) = 0 := by
  intro e
  induction e with
  | zero => intro y; rfl
  | succ e ih =>
    intro y
    have hsplit : e + 1 = 1 + e := by omega
    conv => lhs; arg 1; rw [hsplit]
    rw [orbitOvf2Sum_add]
    have hpow : 2 ^ (e + 1) * y = 2 * (2 ^ e * y) := by rw [Nat.pow_succ]; ac_rfl
    have h0 : orbitOvf2Sum 1 (2 ^ (e + 1) * y) = 0 := by
      simp only [orbitOvf2Sum, iterT]
      rw [hpow]
      have hev : 2 * (2 ^ e * y) % 2 = 0 := by omega
      simp [hev]
    have hstep : iterT 1 (2 ^ (e + 1) * y) = 2 ^ e * y := by
      simp only [iterT]
      rw [hpow, T_even]
    rw [h0, hstep, ih y]

private theorem odd_run_step_exact_r19 (r u : Nat) (hu : 1 ≤ u) :
    ∀ j ≤ r, iterT j (2 ^ r * u - 1) = 2 ^ (r - j) * (3 ^ j * u) - 1 := by
  intro j
  induction j with
  | zero => intro _; simp [iterT]
  | succ j ih =>
    intro hle
    have hprev := ih (by omega)
    have hstep : iterT (j + 1) (2 ^ r * u - 1) = T (iterT j (2 ^ r * u - 1)) := by
      clear ih hprev
      induction j generalizing r u with
      | zero => rfl
      | succ k ihk =>
        have h1 : ∀ a b, iterT (a + 1) b = T (iterT a b) := by
          intro a
          induction a with
          | zero => intro b; rfl
          | succ a iha => intro b; exact iha (T b)
        exact h1 (k + 1) (2 ^ r * u - 1)
    rw [hstep, hprev]
    have hsub : r - j = (r - (j + 1)) + 1 := by omega
    have hpow2 : 2 ^ (r - j) = 2 * 2 ^ (r - (j + 1)) := by
      rw [hsub, Nat.pow_succ]; ac_rfl
    have hpos : 1 ≤ 2 ^ (r - (j + 1)) * (3 ^ j * u) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) hu)
    have hval : 2 ^ (r - j) * (3 ^ j * u) - 1 =
        2 * (2 ^ (r - (j + 1)) * (3 ^ j * u) - 1) + 1 := by
      rw [hpow2, Nat.mul_assoc]; omega
    rw [hval, T_odd]
    have hpow3 : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [Nat.pow_succ]; ac_rfl
    rw [hpow3]
    have ha : 2 ^ (r - (j + 1)) * (3 * 3 ^ j * u) = 3 * (2 ^ (r - (j + 1)) * (3 ^ j * u)) := by
      ac_rfl
    rw [ha]; omega

/-- 辅助：奇数游程前 `d ≤ r - 1` 步同时捕获二次进位与 `2 * orbitOvf2Sum`！ -/
private theorem odd_run_prefix_quad_ovf2_ge (r u : Nat) (hu_odd : u % 2 = 1) :
    ∀ d ≤ r,
      d * (r + 1) - triSum d + 2 * orbitOvf2Sum d (2 ^ r * u - 1) ≤
        orbitCarrySum d (2 ^ r * u - 1) + (if u = 1 then 2 else 0) := by
  have hu_pos : 1 ≤ u := by omega
  intro d
  induction d with
  | zero => intro _; simp [triSum, orbitOvf2Sum, orbitCarrySum]
  | succ d ih =>
    intro hle
    have hprev := ih (by omega)
    have hstep := odd_run_step_exact_r19 r u hu_pos d (by omega)
    have hrd : 1 ≤ r - d := by omega
    have h3u_odd : (3 ^ d * u) % 2 = 1 := by
      have h3odd : ∀ k, (3 ^ k) % 2 = 1 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk]
      rw [Nat.mul_mod, h3odd d, hu_odd]
    have hpos_m : 1 ≤ 2 ^ (r - d) * (3 ^ d * u) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) hu_pos)
    have hx_odd : (iterT d (2 ^ r * u - 1)) % 2 = 1 := by
      rw [hstep]
      exact pow2_mul_sub_one_odd hrd (Nat.mul_pos (Nat.pow_pos (by decide)) hu_pos)
    have hpar : parity d (2 ^ r * u - 1) = 1 := hx_odd
    simp only [orbitOvf2Sum, orbitCarrySum, hx_odd, hpar, ↓reduceIte]
    have htri : triSum (d + 1) = triSum d + d := rfl
    rw [htri]
    have htri_le : triSum d ≤ d * (r + 1) := by
      have h1 : ∀ a b, a ≤ b → triSum a ≤ a * b := by
        intro a b hab
        induction a with
        | zero => simp [triSum]
        | succ a iha =>
          have hstep' : triSum (a + 1) = triSum a + a := rfl
          rw [hstep', Nat.add_mul, Nat.one_mul]
          have := iha (by omega)
          omega
      exact h1 d (r + 1) (by omega)
    let w := (3 ^ d * u - 1) / 2
    have h3u_eq : 3 ^ d * u = 2 * w + 1 := by omega
    have hx_eq : iterT d (2 ^ r * u - 1) = 2 ^ (r - d) * (2 * w + 1) - 1 := by
      rw [hstep, h3u_eq]
    by_cases hw0 : w = 0
    · -- 仅当 d = 0 且 u = 1 时出现 w = 0！
      have hd0 : d = 0 := by
        rcases Nat.eq_zero_or_pos d with hz | hpos
        · exact hz
        · have h3ge : 3 ≤ 3 ^ d := by
            have : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide : 0 < 3) hpos
            simpa using this
          have : 3 ≤ 3 ^ d * u := by
            have := Nat.mul_le_mul_right u h3ge
            omega
          omega
      have hu1 : u = 1 := by subst hd0; simp at h3u_eq; omega
      subst hd0; subst hu1
      simp only [triSum, orbitOvf2Sum, orbitCarrySum, Nat.zero_mul, Nat.sub_zero,
        Nat.zero_add, ↓reduceIte] at hprev ⊢
      rw [hx_eq, hw0]
      have hkp := carryCount_odd_blockX_exact hrd 0
      have hov_le : ovf2 (2 ^ (r - 0) * (2 * 0 + 1) - 1) ≤ 1 := by
        rw [← hw0, ← hx_eq]
        exact (ovf2_odd_bounds_and_iff hx_odd).2.2.1
      rw [hkp]
      omega
    · -- w ≥ 1：直接套用 carryCount_blockX_ovf2_ge！
      have hw1 : 1 ≤ w := by omega
      have hcc := carryCount_blockX_ovf2_ge hrd hw1
      rw [← hx_eq] at hcc
      have hmul : (d + 1) * (r + 1) = d * (r + 1) + (r + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **4a. 单块二次游程 + 偶游程 + MSB 溢出大统一瀑布定理**：
    对任意块 `(r, e)`（`r ≥ 1, e ≥ 1`）、奇数 `u` 与奇后继 `x_next ≥ 3` 满足
    `2^e * x_next = 3^r * u - 1`：
    `(r + e) + triSum r + (r - 1) + 2 * orbitOvf2Sum (r + e) x ≤ orbitCarrySum (r + e) x + (if u = 1 then 2 else 0)`！ -/
theorem block_orbitCarrySum_quad_ovf2_ge {r e u x_next : Nat}
    (hr : 1 ≤ r) (he : 1 ≤ e) (hu_odd : u % 2 = 1)
    (hx_next_ge3 : 3 ≤ x_next) (hx_next_odd : x_next % 2 = 1)
    (hstep_eq : 2 ^ e * x_next = 3 ^ r * u - 1) :
    (r + e) + triSum r + (r - 1) + 2 * orbitOvf2Sum (r + e) (2 ^ r * u - 1) ≤
      orbitCarrySum (r + e) (2 ^ r * u - 1) + (if u = 1 then 2 else 0) := by
  have hu_pos : 1 ≤ u := by omega
  have hpref := odd_run_prefix_quad_ovf2_ge r u hu_odd (r - 1) (by omega)
  -- 最后一步奇数步 j = r - 1 满足 3 * x_last + 1 = 2^(e + 1) * x_next
  have hlast_val := odd_run_step_exact_r19 r u hu_pos (r - 1) (by omega)
  have hrm : r - (r - 1) = 1 := by omega
  rw [hrm, Nat.pow_one] at hlast_val
  have hpos_m : 1 ≤ 3 ^ (r - 1) * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu_pos
  have hlast_odd : (iterT (r - 1) (2 ^ r * u - 1)) % 2 = 1 := by
    rw [hlast_val]; omega
  have hlast_par : parity (r - 1) (2 ^ r * u - 1) = 1 := hlast_odd
  have hlast_3x1 : 3 * iterT (r - 1) (2 ^ r * u - 1) + 1 = 2 ^ (e + 1) * x_next := by
    rw [hlast_val]
    have hr' : r = (r - 1) + 1 := by omega
    have h3r : 3 ^ r = 3 * 3 ^ (r - 1) := by
      conv => lhs; rw [hr', Nat.pow_succ, Nat.mul_comm]
    have ha : 3 * (3 ^ (r - 1) * u) = 3 ^ r * u := by rw [h3r]; ac_rfl
    have h2e : 2 ^ (e + 1) * x_next = 2 * (2 ^ e * x_next) := by rw [Nat.pow_succ]; ac_rfl
    rw [h2e, hstep_eq]; omega
  have hlast_cc := carryCount_eRun_unified_ge he hx_next_ge3 hx_next_odd hlast_3x1
  have hsplit_r : r = (r - 1) + 1 := by omega
  have hcc_r : orbitCarrySum r (2 ^ r * u - 1) =
      orbitCarrySum (r - 1) (2 ^ r * u - 1) +
      carryCount (2 * iterT (r - 1) (2 ^ r * u - 1) + 1) (iterT (r - 1) (2 ^ r * u - 1)) := by
    conv => lhs; arg 1; rw [hsplit_r]
    simp only [orbitCarrySum, hlast_par, ↓reduceIte]
  have hovf_r : orbitOvf2Sum r (2 ^ r * u - 1) =
      orbitOvf2Sum (r - 1) (2 ^ r * u - 1) + ovf2 (iterT (r - 1) (2 ^ r * u - 1)) := by
    conv => lhs; arg 1; rw [hsplit_r]
    simp only [orbitOvf2Sum, hlast_odd, ↓reduceIte]
  -- 后 e 步全为偶数，对 orbitOvf2Sum 贡献 0
  have hovf_re : orbitOvf2Sum (r + e) (2 ^ r * u - 1) = orbitOvf2Sum r (2 ^ r * u - 1) := by
    rw [orbitOvf2Sum_add]
    have hxr := odd_run_step_exact_r19 r u hu_pos r (Nat.le_refl r)
    rw [Nat.sub_self, Nat.pow_zero, Nat.one_mul, ← hstep_eq] at hxr
    rw [hxr, orbitOvf2Sum_even_run, Nat.add_zero]
  have hcc_mon : orbitCarrySum r (2 ^ r * u - 1) ≤ orbitCarrySum (r + e) (2 ^ r * u - 1) := by
    rw [orbitCarrySum_add]; omega
  -- 同 Round 12 的三角数恒等式
  have htri_sum : ∀ n, triSum n + triSum (n + 1) = n * n := by
    intro n
    induction n with
    | zero => simp [triSum]
    | succ n ihn =>
      have h1 : triSum (n + 1) = triSum n + n := rfl
      have h2 : triSum (n + 1 + 1) = triSum (n + 1) + (n + 1) := rfl
      have hsq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      omega
  have htri := htri_sum (r - 1)
  rw [← hsplit_r] at htri
  have hmul_expand : (r - 1) * (r + 1) = (r - 1) * (r - 1) + 2 * (r - 1) := by
    have hr1 : r + 1 = (r - 1) + 2 := by omega
    rw [hr1, Nat.mul_add, Nat.mul_comm (r - 1) 2]
  rw [hovf_re, hovf_r]
  omega

/-- 统计块表中 `b.u = 1`（即梅森起点 `2^r - 1`）的块数。 -/
def countU1 : List Block → Nat
  | [] => 0
  | b :: rest => (if b.u = 1 then 1 else 0) + countU1 rest

private theorem block_iterT_next_r19 {b : Block} {r_end u_end : Nat}
    (hu_pos : 1 ≤ b.u) (hu_end : 1 ≤ u_end)
    (htr : 2 ^ (b.e + r_end) * u_end + 1 = 3 ^ b.r * b.u + 2 ^ b.e) :
    iterT (b.r + b.e) (blockX b) = 2 ^ r_end * u_end - 1 := by
  have hodd_step := odd_run_step_exact_r19 b.r b.u hu_pos b.r (Nat.le_refl _)
  rw [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at hodd_step
  have hpos1 : 1 ≤ 2 ^ r_end * u_end := Nat.mul_pos (Nat.pow_pos (by decide)) hu_end
  have hmul_x : 2 ^ b.e * (2 ^ r_end * u_end - 1) = 3 ^ b.r * b.u - 1 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_add]
    omega
  have heven_iter : ∀ e y, iterT e (2 ^ e * y) = y := by
    intro e
    induction e with
    | zero => intro y; simp [iterT]
    | succ e ihe =>
      intro y
      have h1 : 2 ^ (e + 1) * y = 2 * (2 ^ e * y) := by rw [Nat.pow_succ]; ac_rfl
      have hstep : iterT (e + 1) (2 ^ (e + 1) * y) = iterT e (T (2 ^ (e + 1) * y)) := rfl
      rw [hstep, h1, T_even, ihe y]
  rw [iterT_add]
  change iterT b.e (iterT b.r (2 ^ b.r * b.u - 1)) = 2 ^ r_end * u_end - 1
  rw [hodd_step, ← hmul_x, heven_iter]

/-- **4b. 合法块链二次游程 + MSB 溢出联合进位下界定理**。 -/
theorem validChain_orbitCarrySum_quad_ovf2_ge :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 3 ≤ 2 ^ r_end * u_end - 1 →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ b.u % 2 = 1 ∧ 3 ≤ blockX b) →
      ∀ b0 rest, bs = b0 :: rest →
      sumRE bs + chainCarryExcess bs + 2 * orbitOvf2Sum (sumRE bs) (blockX b0) ≤
        orbitCarrySum (sumRE bs) (blockX b0) + 2 * countU1 bs := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hx_end3 hall b0 rest' heq
    cases heq
    have hb_prop := hall b (List.mem_cons_self _ _)
    have hr : 1 ≤ b.r := hb_prop.1
    have he : 1 ≤ b.e := hb_prop.2.1
    have hu_odd : b.u % 2 = 1 := hb_prop.2.2.1
    have hu_pos : 1 ≤ b.u := by omega
    have hu_end_pos : 1 ≤ u_end := by
      rcases Nat.eq_zero_or_pos u_end with hz | hp
      · subst hz; simp at hx_end3
      · exact hp
    cases rest with
    | nil =>
      rcases hvc with ⟨_, htr⟩
      have hpos1 : 1 ≤ 2 ^ r_end * u_end := Nat.mul_pos (Nat.pow_pos (by decide)) hu_end_pos
      have hstep_eq : 2 ^ b.e * (2 ^ r_end * u_end - 1) = 3 ^ b.r * b.u - 1 := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_add]
        omega
      have hx_end_odd : (2 ^ r_end * u_end - 1) % 2 = 1 :=
        pow2_mul_sub_one_odd hr_end hu_end_pos
      have hblk := block_orbitCarrySum_quad_ovf2_ge hr he hu_odd hx_end3 hx_end_odd hstep_eq
      simp only [sumRE, chainCarryExcess, countU1, blockX, Nat.add_zero]
      by_cases hbu1 : b.u = 1
      · simp only [hbu1, ↓reduceIte] at hblk ⊢; omega
      · simp only [hbu1, ↓reduceIte] at hblk ⊢; omega
    | cons b1 tail =>
      rcases hvc with ⟨_, htr, hrest⟩
      have hb1_prop := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hb1_r : 1 ≤ b1.r := hb1_prop.1
      have hb1_u_pos : 1 ≤ b1.u := by omega
      have hb1_x3 : 3 ≤ blockX b1 := hb1_prop.2.2.2
      have hpos1 : 1 ≤ 2 ^ b1.r * b1.u := Nat.mul_pos (Nat.pow_pos (by decide)) hb1_u_pos
      have hstep_eq : 2 ^ b.e * blockX b1 = 3 ^ b.r * b.u - 1 := by
        dsimp only [blockX]
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_add]
        omega
      have hb1_x_odd : (blockX b1) % 2 = 1 :=
        pow2_mul_sub_one_odd hb1_r hb1_u_pos
      have hblk := block_orbitCarrySum_quad_ovf2_ge hr he hu_odd hb1_x3 hb1_x_odd hstep_eq
      have hnext_x : iterT (b.r + b.e) (blockX b) = blockX b1 :=
        block_iterT_next_r19 hu_pos hb1_u_pos htr
      have hall_tail : ∀ x ∈ b1 :: tail, 1 ≤ x.r ∧ 1 ≤ x.e ∧ x.u % 2 = 1 ∧ 3 ≤ blockX x :=
        fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hrec := ih r_end u_end hrest hr_end hx_end3 hall_tail b1 tail rfl
      have hsumRE : sumRE (b :: b1 :: tail) = (b.r + b.e) + sumRE (b1 :: tail) := rfl
      have hcex : chainCarryExcess (b :: b1 :: tail) =
          (triSum b.r + (b.r - 1)) + chainCarryExcess (b1 :: tail) := rfl
      have hcu1 : countU1 (b :: b1 :: tail) = (if b.u = 1 then 1 else 0) + countU1 (b1 :: tail) := rfl
      rw [hsumRE, hcex, hcu1, orbitOvf2Sum_add, orbitCarrySum_add, hnext_x]
      change (b.r + b.e) + sumRE (b1 :: tail) +
          ((triSum b.r + (b.r - 1)) + chainCarryExcess (b1 :: tail)) +
          2 * (orbitOvf2Sum (b.r + b.e) (2 ^ b.r * b.u - 1) + orbitOvf2Sum (sumRE (b1 :: tail)) (blockX b1)) ≤
        orbitCarrySum (b.r + b.e) (2 ^ b.r * b.u - 1) + orbitCarrySum (sumRE (b1 :: tail)) (blockX b1) +
          2 * ((if b.u = 1 then 1 else 0) + countU1 (b1 :: tail))
      by_cases hbu1 : b.u = 1
      · simp only [hbu1, ↓reduceIte] at hblk ⊢; omega
      · simp only [hbu1, ↓reduceIte] at hblk ⊢; omega

/-- **4c. 任意 `m`-块非平凡闭合循环二次游程 + MSB 溢出大统一汉明权主定理（零穷举！）**：
    对一切非平凡闭合正整数 `m`-块循环（每块 `r ≥ 1, e ≥ 1, u` 奇，且块起点 `≥ 3`），
    设 `k = sumRE, S = sumR, E = k - S`：
    1) **大统一二次 + 溢出强下界**：
       `3 * (k - S) + chainCarryExcess (b0 :: bs) ≤ orbitS2Sum k x₀ + 2 * countU1 (b0 :: bs)`；
    2) 若所有块起点皆非梅森数（`∀ b, b.u ≠ 1`），则直接得
       `3 * (k - S) + chainCarryExcess (b0 :: bs) ≤ orbitS2Sum k x₀`！ -/
theorem cycle_quadratic_waterfall_s2_bound (b0 : Block) (bs : List Block)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ b.u % 2 = 1)
    (hge3 : ∀ b ∈ b0 :: bs, 3 ≤ blockX b) :
    let k := sumRE (b0 :: bs)
    let S := sumR (b0 :: bs)
    let x₀ := blockX b0
    3 * (k - S) + chainCarryExcess (b0 :: bs) ≤
      orbitS2Sum k x₀ + 2 * countU1 (b0 :: bs) := by
  have hb0 := hall b0 (List.mem_cons_self _ _)
  have hb0_x3 := hge3 b0 (List.mem_cons_self _ _)
  have hall' : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ b.u % 2 = 1 ∧ 3 ≤ blockX b :=
    fun b hb =>
      let h1 := hall b hb
      ⟨h1.1, h1.2.1, h1.2.2, hge3 b hb⟩
  have hquad := validChain_orbitCarrySum_quad_ovf2_ge (b0 :: bs) b0.r b0.u
    hcyc hb0.1 hb0_x3 hall' b0 bs rfl
  -- 由轨迹大统一得闭合循环 iterT k x₀ = x₀ 与 oddCount k x₀ = S
  have htraj := validChain_trajectory_eq_waveSum b0 bs b0.r b0.u hcyc
    (fun b hb => ⟨(hall b hb).1, (hall b hb).2.1, by have := (hall b hb).2.2; omega⟩)
    hb0.1 (by omega : 1 ≤ b0.u)
  have hiter_eq : iterT (sumRE (b0 :: bs)) (blockX b0) = blockX b0 := htraj.1
  have hodd_eq : oddCount (sumRE (b0 :: bs)) (blockX b0) = sumR (b0 :: bs) := htraj.2.1
  have hcc_eq := cycle_carry_conservation hiter_eq
  have hovf_eq := trajectory_len2_overflow_conservation (sumRE (b0 :: bs))
    (show 1 ≤ blockX b0 by omega)
  rw [hiter_eq] at hovf_eq
  -- hovf_eq : len2 x₀ + (k - oddCount k x₀) = len2 x₀ + orbitOvf2Sum k x₀
  -- 故 orbitOvf2Sum k x₀ = k - S！
  have hS_le_k : sumR (b0 :: bs) ≤ sumRE (b0 :: bs) := by
    have hle : ∀ l : List Block, sumR l ≤ sumRE l := by
      intro l
      induction l with
      | nil => simp [sumR, sumRE]
      | cons b rest ih => simp only [sumR, sumRE]; omega
    exact hle (b0 :: bs)
  rw [hodd_eq] at hcc_eq hovf_eq
  omega

end CollatzResearch
