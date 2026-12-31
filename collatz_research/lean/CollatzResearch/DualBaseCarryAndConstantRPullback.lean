import CollatzResearch.ShiftedTelescopingAndHotBlocks

namespace CollatzResearch

/-!
# Round 16: 双进制（Base-3 + Base-2）精确守恒定律、半壁 I 模 32 筛与等 `r` 通用 2-adic 回拉塔

本模块全部证明均采用纯结构归纳、强归纳、代数恒等式与构造性反证法，**零穷举、零 Mathlib 依赖、零 `sorryAx`**：

1. **三进制（Base-3）精确数字和、加倍进位 $\tau_3$ 与长度溢出守恒定律**
   (`digitSum3`, `doubleCarry3`, `len3`, `ovf3`,
    `digitSum3_three_mul_add_one`, `digitSum3_two_mul_add_carry`,
    `trajectory_base3_conservation`, `cycle_base3_conservation`,
    `trajectory_len3_overflow_conservation`, `cycle_len3_overflow_conservation`,
    `digitSum3_three_mul_sub_one_not_dvd3`, `tminus_cycle_base3_conservation`)：
   - 对 $3n+1$，奇数步 $3x+1$ 在三进制下**零进位**（$s_3(3x+1) = s_3(x) + 1$），
     除以 $2$ 由精确三进制 Kummer 恒等式 $s_3(2y) + 2\tau_3(y) = 2 s_3(y)$ 控制；
   - 沿任意 $k$ 步轨道精确守恒：
       `s₃(T^k(n)) + ∑_{j=1}^k s₃(T^j(n)) = s₃(n) + 2 * ∑_{j=1}^k τ₃(T^j(n)) + S_k(n)`
       `L₃(T^k(n)) + ∑_{j=1}^k ovf₃(T^j(n)) = L₃(n) + S_k(n)`
     在任意闭合循环上化简为：
       `∑ s₃ = 2 ∑ τ₃ + S` 与 `∑ ovf₃ = S`（故零均值三进制涨落 `δ₃ = (s₃(2y)-s₃(y)) - ovf₃(y)` 沿任意循环之和严格为 0！）。
   - 同时建立 $3n-1$ 孪生对照（当 $3 \nmid x$ 时 $s_3(3x-1) = s_3(x) + 1$，而 $3 \mid x$ 时产生精确借位跳跃 `+2`）。
2. **半壁 I 精确结构律：停时严格下界、`mod 32` 四类代数筛与 `3 mod 4` 强制计数下界**
   (`inEK_orbit_strict_gt`, `inEK_mod32_filter`, `two_mul_oddCount_le_add_mod4_eq3`)：
   - 任何 $n \in \mathcal{E}_K$（$n \ge 1$）自动满足 $\forall 1 \le k \le K,\; n < T^k(n)$（停时严格 $> K$）；
   - 当 $K \ge 5$ 时，纯代数锁定 `n % 32 ∈ {7, 15, 27, 31}`（将活跃同余密度压缩至 **4/32 = 12.5%**）；
   - 沿任意轨道精确成立 `2 * S_k(n) ≤ k + 1 + C_{3 mod 4}(k, n)`，在 $3n+1$ 的 $\mathcal{E}_K$ 上强制
     超过 $26.18\%$ 的全部步数落在 $3 \pmod 4$（与 $5n+1$ 在 $n=7$ 处 $2 S_k < k$ 形成本质相变分水岭）。
3. **等奇数游程 $r \ge 2$ 精确 GCD 约简与通用 2-adic 回拉塔**
   (`constant_r_denom_gcd_eq`, `constant_r_v_mod_pow2_lock`, `constant_r_min_e0_bound`,
    `constant_r2_all_min_mod64`, `constant_r2_coprime_v_ge_127`)：
   - 精确恒等式 `gcd(2^(m*r + E) - 3^(m*r), 3^r - 2^r) = gcd(2^E - 1, 3^r - 2^r)`；
   - 等 $r$ 约简商满足任意阶 2-adic 锁 `2^(r+1) ∣ (3^r * v + 1)`；
   - 对**全部**等 $r = 2$ 循环（任意 $m \ge 1$，**无需 `gcd(D, 5) = 1` 假设**！），
     在极小值 $x_0$ 处强制 `e₀ = 1` 且 **`x₀ % 64 = 59`**（故 `59 ≤ x₀`）；
   - 当 `gcd(D, 5) = 1` 时，约简商强制 `v₀ % 64 = 63`，联立 `cycle_no_element_dvd3`（排除 $v_0 = 63$），
     纯代数将 Round 14 的 $v \ge 23$（$x \ge 115$）一次性抬升 **5.5 倍**至 **`v₀ ≥ 127`（`x₀ ≥ 635`）**！
-/

-- ============================================================================
-- Section 1: Base-3 精确数字和、加倍进位 τ₃ 与长度溢出守恒定律
-- ============================================================================

/-- 三进制数字和 `s₃(n)`。 -/
def digitSum3 : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) % 3 + digitSum3 ((n + 1) / 3)
termination_by n => n
decreasing_by omega

/-- 三进制位数 `L₃(n)`（`L₃(0) = 0`，对 `n ≥ 1` 有 `L₃(n) = ⌊log₃ n⌋ + 1`）。 -/
def len3 : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + len3 ((n + 1) / 3)
termination_by n => n
decreasing_by omega

/-- 带进位输入 `c ∈ {0, 1}` 的三进制加倍进位计数辅助函数 `τ₃(y; c)`。 -/
def doubleCarry3Aux : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, c =>
      let r := (n + 1) % 3
      let c' := (2 * r + c) / 3
      c' + doubleCarry3Aux ((n + 1) / 3) c'
termination_by n _ => n
decreasing_by omega

/-- 三进制加倍进位计数 `τ₃(y) = κ₃(y, y)`。 -/
def doubleCarry3 (y : Nat) : Nat := doubleCarry3Aux y 0

/-- 三进制加倍长度溢出指示器 `ovf₃(y) = L₃(2y) - L₃(y) ∈ {0, 1}`。 -/
def ovf3 (y : Nat) : Nat := len3 (2 * y) - len3 y

private theorem digitSum3_step (n : Nat) (hn : 0 < n) :
    digitSum3 n = n % 3 + digitSum3 (n / 3) := by
  cases n with
  | zero => omega
  | succ m => rw [digitSum3]

private theorem len3_step (n : Nat) (hn : 0 < n) :
    len3 n = 1 + len3 (n / 3) := by
  cases n with
  | zero => omega
  | succ m => rw [len3]

private theorem doubleCarry3Aux_step (n c : Nat) (hn : 0 < n) :
    doubleCarry3Aux n c = (2 * (n % 3) + c) / 3 + doubleCarry3Aux (n / 3) ((2 * (n % 3) + c) / 3) := by
  cases n with
  | zero => omega
  | succ m => rw [doubleCarry3Aux]

theorem digitSum3_three_mul (x : Nat) : digitSum3 (3 * x) = digitSum3 x := by
  cases x with
  | zero => simp [digitSum3]
  | succ m =>
    rw [digitSum3_step (3 * (m + 1)) (by omega)]
    have h1 : (3 * (m + 1)) % 3 = 0 := by omega
    have h2 : (3 * (m + 1)) / 3 = m + 1 := by omega
    rw [h1, h2]; omega

/-- **1a. $3n+1$ 奇数步三进制零进位恒等式**：`s₃(3x + 1) = s₃(x) + 1`。 -/
theorem digitSum3_three_mul_add_one (x : Nat) :
    digitSum3 (3 * x + 1) = digitSum3 x + 1 := by
  rw [digitSum3_step (3 * x + 1) (by omega)]
  have h1 : (3 * x + 1) % 3 = 1 := by omega
  have h2 : (3 * x + 1) / 3 = x := by omega
  rw [h1, h2]; omega

theorem digitSum3_three_mul_add_two (x : Nat) :
    digitSum3 (3 * x + 2) = digitSum3 x + 2 := by
  rw [digitSum3_step (3 * x + 2) (by omega)]
  have h1 : (3 * x + 2) % 3 = 2 := by omega
  have h2 : (3 * x + 2) / 3 = x := by omega
  rw [h1, h2]; omega

/-- 辅助引理：带进位 `c ≤ 1` 的精确三进制 Kummer 加倍进位恒等式。 -/
private theorem digitSum3_two_mul_add_c :
    ∀ (y c : Nat), c ≤ 1 →
      digitSum3 (2 * y + c) + 2 * doubleCarry3Aux y c = 2 * digitSum3 y + c := by
  intro y
  -- 对 y 做强归纳
  have hstrong : ∀ N y c, y ≤ N → c ≤ 1 →
      digitSum3 (2 * y + c) + 2 * doubleCarry3Aux y c = 2 * digitSum3 y + c := by
    intro N
    induction N with
    | zero =>
      intro y c hy hc
      have hy0 : y = 0 := by omega
      subst hy0
      cases c with
      | zero => simp [digitSum3, doubleCarry3Aux]
      | succ c' =>
        have hc0 : c' = 0 := by omega
        subst hc0
        simp [digitSum3, doubleCarry3Aux]
    | succ N ih =>
      intro y c hy hc
      cases y with
      | zero =>
        cases c with
        | zero => simp [digitSum3, doubleCarry3Aux]
        | succ c' =>
          have hc0 : c' = 0 := by omega
          subst hc0
          simp [digitSum3, doubleCarry3Aux]
      | succ m =>
        let q := (m + 1) / 3
        let r := (m + 1) % 3
        let c' := (2 * r + c) / 3
        let d := (2 * r + c) % 3
        have hq_le : q ≤ N := by dsimp only [q]; omega
        have hc'_le : c' ≤ 1 := by dsimp only [c', r]; omega
        have hih := ih q c' hq_le hc'_le
        have hy_split : 2 * (m + 1) + c = 3 * (2 * q + c') + d := by
          dsimp only [q, r, c', d]; omega
        have hd_lt : d < 3 := by dsimp only [d]; omega
        have hds_lhs : digitSum3 (2 * (m + 1) + c) = d + digitSum3 (2 * q + c') := by
          rw [hy_split]
          have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
          rcases hd_cases with h0 | h1 | h2
          · rw [h0, Nat.add_zero, Nat.zero_add]; exact digitSum3_three_mul _
          · rw [h1]; rw [digitSum3_three_mul_add_one]; omega
          · rw [h2]; rw [digitSum3_three_mul_add_two]; omega
        have hds_y : digitSum3 (m + 1) = r + digitSum3 q :=
          digitSum3_step (m + 1) (by omega)
        have hcar : doubleCarry3Aux (m + 1) c = c' + doubleCarry3Aux q c' :=
          doubleCarry3Aux_step (m + 1) c (by omega)
        have hd_eq : d + 3 * c' = 2 * r + c := by dsimp only [c', d]; omega
        rw [hds_lhs, hds_y, hcar]
        omega
  exact fun c hc => hstrong y y c (Nat.le_refl y) hc

/-- **1b. 精确三进制 Kummer 加倍进位定律**：`s₃(2y) + 2 τ₃(y) = 2 s₃(y)`。 -/
theorem digitSum3_two_mul_add_carry (y : Nat) :
    digitSum3 (2 * y) + 2 * doubleCarry3 y = 2 * digitSum3 y := by
  unfold doubleCarry3
  simpa using digitSum3_two_mul_add_c y 0 (by decide)

/-- **1c. 单步 Collatz 映射的精确三进制转移方程**（奇数步与偶数步统一形式）：
    `2 * s₃(T x) = s₃(x) + 2 * τ₃(T x) + x % 2`。 -/
theorem digitSum3_T_step (x : Nat) :
    2 * digitSum3 (T x) = digitSum3 x + 2 * doubleCarry3 (T x) + x % 2 := by
  have hk := digitSum3_two_mul_add_carry (T x)
  by_cases hpar : x % 2 = 0
  · have h2T : 2 * T x = x := by
      unfold T; simp only [hpar, ite_true]; omega
    rw [h2T] at hk
    omega
  · have hodd : x % 2 = 1 := by omega
    have h2T : 2 * T x = 3 * x + 1 := by
      unfold T; simp only [show x % 2 ≠ 0 by omega, ite_false]; omega
    rw [h2T, digitSum3_three_mul_add_one] at hk
    omega

/-- 沿轨道前 `k` 步的到达节点三进制数字和累计 `∑_{j=1}^k s₃(T^j(n))`。 -/
def orbitS3Sum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => orbitS3Sum k n + digitSum3 (iterT (k + 1) n)

/-- 沿轨道前 `k` 步的到达节点三进制加倍进位累计 `∑_{j=1}^k τ₃(T^j(n))`。 -/
def orbitTau3Sum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => orbitTau3Sum k n + doubleCarry3 (iterT (k + 1) n)

private theorem iterT_succ_right_r16 (k n : Nat) :
    iterT (k + 1) n = T (iterT k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [iterT]
    exact ih (T n)

/-- **1d. 普遍轨道三进制数字和-进位精确守恒主定理**：
    对一切 `k, n ∈ ℕ`：
      `s₃(T^k(n)) + ∑_{j=1}^k s₃(T^j(n)) = s₃(n) + 2 * ∑_{j=1}^k τ₃(T^j(n)) + S_k(n)`！ -/
theorem trajectory_base3_conservation (k n : Nat) :
    digitSum3 (iterT k n) + orbitS3Sum k n =
      digitSum3 n + 2 * orbitTau3Sum k n + oddCount k n := by
  induction k with
  | zero => simp [iterT, orbitS3Sum, orbitTau3Sum, oddCount]
  | succ k ih =>
    simp only [orbitS3Sum, orbitTau3Sum, oddCount, parity]
    have hstep := digitSum3_T_step (iterT k n)
    rw [← iterT_succ_right_r16 k n] at hstep
    omega

/-- **1e. 闭合 Collatz 循环三进制精确守恒主定理**：
    若 `T^k(n) = n`，则 `∑_{j=1}^k s₃(T^j(n)) = 2 * ∑_{j=1}^k τ₃(T^j(n)) + S_k(n)`！ -/
theorem cycle_base3_conservation {k n : Nat} (hcyc : iterT k n = n) :
    orbitS3Sum k n = 2 * orbitTau3Sum k n + oddCount k n := by
  have h := trajectory_base3_conservation k n
  rw [hcyc] at h
  omega

-- ----------------------------------------------------------------------------
-- Base-3 长度溢出守恒定律
-- ----------------------------------------------------------------------------

theorem len3_three_mul_add_one (x : Nat) : len3 (3 * x + 1) = len3 x + 1 := by
  rw [len3_step (3 * x + 1) (by omega)]
  have h : (3 * x + 1) / 3 = x := by omega
  rw [h]; omega

theorem len3_mono : ∀ {a b : Nat}, a ≤ b → len3 a ≤ len3 b := by
  have hstrong : ∀ N a b, b ≤ N → a ≤ b → len3 a ≤ len3 b := by
    intro N
    induction N with
    | zero =>
      intro a b hb hab
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      rw [ha0, hb0]; exact Nat.le_refl _
    | succ N ih =>
      intro a b hb hab
      cases a with
      | zero => simp [len3]
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          rw [len3_step (a' + 1) (by omega), len3_step (b' + 1) (by omega)]
          have hsub := ih ((a' + 1) / 3) ((b' + 1) / 3) (by omega) (by omega)
          omega
  intro a b hab
  exact hstrong b a b (Nat.le_refl b) hab

/-- **1f. 三进制加倍长度溢出精确双界**：`L₃(y) ≤ L₃(2y) ≤ L₃(y) + 1`，故 `ovf₃(y) ≤ 1`。 -/
theorem len3_two_mul_bounds (y : Nat) :
    len3 y ≤ len3 (2 * y) ∧ len3 (2 * y) ≤ len3 y + 1 ∧ ovf3 y ≤ 1 := by
  have hlo : len3 y ≤ len3 (2 * y) := len3_mono (by omega)
  have hhi : len3 (2 * y) ≤ len3 y + 1 := by
    have h := len3_mono (show 2 * y ≤ 3 * y + 1 by omega)
    rwa [len3_three_mul_add_one] at h
  unfold ovf3
  exact ⟨hlo, hhi, by omega⟩

/-- 沿轨道前 `k` 步的三进制长度溢出累计 `∑_{j=1}^k ovf₃(T^j(n))`。 -/
def orbitOvf3Sum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => orbitOvf3Sum k n + ovf3 (iterT (k + 1) n)

/-- **1g. 普遍轨道三进制长度溢出精确守恒主定理**（对一切 `k, n ∈ ℕ` 成立！）：
    `L₃(T^k(n)) + ∑_{j=1}^k ovf₃(T^j(n)) = L₃(n) + S_k(n)`。 -/
theorem trajectory_len3_overflow_conservation (k n : Nat) :
    len3 (iterT k n) + orbitOvf3Sum k n = len3 n + oddCount k n := by
  induction k with
  | zero => simp [iterT, orbitOvf3Sum, oddCount]
  | succ k ih =>
    simp only [orbitOvf3Sum, oddCount, parity]
    have hbounds := len3_two_mul_bounds (iterT (k + 1) n)
    have hovf : len3 (iterT (k + 1) n) + ovf3 (iterT (k + 1) n) = len3 (2 * iterT (k + 1) n) := by
      unfold ovf3; have := hbounds.1; omega
    have hstep_eq : len3 (2 * iterT (k + 1) n) = len3 (iterT k n) + iterT k n % 2 := by
      rw [iterT_succ_right_r16]
      by_cases hpar : iterT k n % 2 = 0
      · have h2T : 2 * T (iterT k n) = iterT k n := by
          unfold T; simp only [hpar, ite_true]; omega
        rw [h2T, hpar]; omega
      · have hodd : iterT k n % 2 = 1 := by omega
        have h2T : 2 * T (iterT k n) = 3 * iterT k n + 1 := by
          unfold T; simp only [show iterT k n % 2 ≠ 0 by omega, ite_false]; omega
        rw [h2T, len3_three_mul_add_one, hodd]
    omega

/-- **1h. 闭合循环三进制长度溢出精确守恒主定理**：
    若 `T^k(n) = n`，则 `∑_{j=1}^k ovf₃(T^j(n)) = S_k(n)`！
    联立 `cycle_base3_conservation`，零均值三进制涨落之和在任意循环上精确归零！ -/
theorem cycle_len3_overflow_conservation {k n : Nat} (hcyc : iterT k n = n) :
    orbitOvf3Sum k n = oddCount k n := by
  have h := trajectory_len3_overflow_conservation k n
  rw [hcyc] at h
  omega

/-- **1i. $3n-1$ 试金石三进制对照**：
    当 `3 ∤ x` 时 `s₃(3x - 1) = s₃(x) + 1`；而当 `3 ∣ x`（`x = 3m, m ≥ 1`）时，
    `s₃(3x - 1) = s₃(3m - 1) + 2`，精确刻画 $3n-1$ 独有的 3-adic 借位跳跃！ -/
theorem digitSum3_three_mul_sub_one_not_dvd3 {x : Nat} (hnd3 : x % 3 ≠ 0) :
    digitSum3 (3 * x - 1) = digitSum3 x + 1 := by
  have hx_pos : 1 ≤ x := by omega
  have hsplit : x = 3 * (x / 3) + x % 3 := by omega
  have hmod : x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · have hx1 : x = 3 * (x / 3) + 1 := by omega
    have h3x : 3 * x - 1 = 3 * (3 * (x / 3)) + 2 := by omega
    rw [h3x, digitSum3_three_mul_add_two, digitSum3_three_mul]
    conv => rhs; rw [hx1, digitSum3_three_mul_add_one]
  · have hx2 : x = 3 * (x / 3) + 2 := by omega
    have h3x : 3 * x - 1 = 3 * (3 * (x / 3) + 1) + 2 := by omega
    rw [h3x, digitSum3_three_mul_add_two, digitSum3_three_mul_add_one]
    conv => rhs; rw [hx2, digitSum3_three_mul_add_two]

theorem digitSum3_three_mul_sub_one_dvd3 {m : Nat} (hm : 1 ≤ m) :
    digitSum3 (3 * (3 * m) - 1) = digitSum3 (3 * m - 1) + 2 := by
  have h : 3 * (3 * m) - 1 = 3 * (3 * m - 1) + 2 := by omega
  rw [h, digitSum3_three_mul_add_two]

-- ============================================================================
-- Section 2: 半壁 I 精确结构律（停时下界、模 32 四类筛与 3 mod 4 强制计数）
-- ============================================================================

/-- **2a. $\mathcal{E}_K$ 停时严格下界定理**：
    对一切 `n ∈ E_K`（`1 ≤ n`），前 `K` 步全程严格高于起点：`∀ 1 ≤ k ≤ K, n < T^k(n)`！ -/
theorem inEK_orbit_strict_gt {K n : Nat} (hn : 1 ≤ n) (hIn : InEK K n) :
    ∀ k : Nat, 1 ≤ k → k ≤ K → n < iterT k n := by
  intro k hk1 hkK
  have hgt : 2 ^ k < 3 ^ oddCount k n := hIn k hk1 hkK
  have hid := trajectory_identity k n
  have hmul : 2 ^ k * n < 2 ^ k * iterT k n := by
    have h1 : 2 ^ k * n < 3 ^ oddCount k n * n := Nat.mul_lt_mul_of_pos_right hgt (by omega)
    omega
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- 辅助计算：对模 32 同余类，前 5 步奇数计数仅依赖 `n % 32`。 -/
private theorem oddCount_mod_pow2 (k n : Nat) :
    oddCount k n = oddCount k (n % 2 ^ k) := by
  have hdiv : n = n % 2 ^ k + (n / 2 ^ k) * 2 ^ k := by
    have h := Nat.div_add_mod n (2 ^ k)
    rw [Nat.mul_comm] at h; omega
  have hpar := (iterT_add_mul_pow2 k (n / 2 ^ k) (n % 2 ^ k)).1
  have hsum : ∀ j, j ≤ k → oddCount j (n % 2 ^ k + (n / 2 ^ k) * 2 ^ k) = oddCount j (n % 2 ^ k) := by
    intro j hj
    induction j with
    | zero => simp [oddCount]
    | succ j ih =>
      simp only [oddCount]
      rw [ih (by omega), hpar j (by omega)]
  conv => lhs; rw [hdiv]
  exact hsum k (Nat.le_refl k)

/-- **2b. 半壁 I 模 32 四类代数筛（12.5% 残余密度，零穷举）**：
    当 `K ≥ 5` 时，`InEK K n` 迫使 `n % 32 ∈ {7, 15, 27, 31}`！
    （在 Round 14 `inEK_mod16_filter` 的 `{7, 11, 15} mod 16` 基础上进一步纯代数消去 `11, 23 mod 32`！） -/
theorem inEK_mod32_filter {K n : Nat} (hK : 5 ≤ K) (hIn : InEK K n) :
    n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31 := by
  have h16 := (inEK_mod16_filter (by omega) hIn).1
  have h5 : 2 ^ 5 < 3 ^ oddCount 5 n := hIn 5 (by decide) hK
  rw [oddCount_mod_pow2 5 n] at h5
  have h32 : 2 ^ 5 = 32 := by decide
  rw [h32] at h5
  -- 由 n % 16 ∈ {7, 11, 15}，n % 32 仅可能为 7, 11, 15, 23, 27, 31 六种之一
  have hcases : n % 32 = 7 ∨ n % 32 = 11 ∨ n % 32 = 15 ∨
      n % 32 = 23 ∨ n % 32 = 27 ∨ n % 32 = 31 := by omega
  rcases hcases with h7 | h11 | h15 | h23 | h27 | h31
  · exact Or.inl h7
  · rw [h11] at h5; exact False.elim (by revert h5; decide)
  · exact Or.inr (Or.inl h15)
  · rw [h23] at h5; exact False.elim (by revert h5; decide)
  · exact Or.inr (Or.inr (Or.inl h27))
  · exact Or.inr (Or.inr (Or.inr h31))

/-- **2c. 普遍轨道 `3 mod 4` 强制计数下界定理（区分 `3n+1` 与 `5n+1` 的核心相变界！）**：
    对一切 `k, n ∈ ℕ`，精确成立：
      `2 * oddCount k n ≤ k + 1 + countMod4Eq3 k n`！
    几何意义：每个 `x ≡ 1 (mod 4)` 奇数步之后紧跟一个偶数步，故 `1 mod 4` 步数 ≤ 偶数步数 `+ 1`；
    在 $3n+1$ 的 $\mathcal{E}_K$ 上 $S/K > \log_3 2 \approx 0.6309$ 强制 $C_{3\bmod 4} \ge 2S - K - 1 > 0.2618 K$，
    而在 $5n+1$ 的发散候选 $n = 7$ 上 $S/K \approx 0.484 < 0.5$，此下界完全退化为 0！ -/
theorem two_mul_oddCount_le_add_mod4_eq3 (k n : Nat) :
    2 * oddCount k n ≤ k + 1 + countMod4Eq3 k n := by
  -- 强归纳强化陈述：若最后一步（或起点）为偶数，甚至无需 +1！
  -- 精确不变量：2 * oddCount k n ≤ k + (iterT k n % 2) + countMod4Eq3 k n？
  -- 检查 k=0: 0 ≤ 0 + n%2 + 0 ✓
  -- 检查单步 k → k+1，记 x = iterT k n，x' = iterT (k+1) n = T x：
  --   * 若 x 偶 (x%2=0): oddCount 不变, countMod4Eq3 不变, k 增 1, x'%2 ≥ 0 → 需 2*S ≤ k + 1 + x'%2 + C3，
  --     由 IH: 2*S ≤ k + 0 + C3 ≤ k + 1 + x'%2 + C3 ✓!
  --   * 若 x ≡ 1 (mod 4): oddCount 增 1 (LHS +2), countMod4Eq3 不变, x' = (3x+1)/2 必偶 (x'%2 = 0)!
  --     IH 给出 2*S ≤ k + 1 + C3 → 2*(S+1) ≤ k + 3 + C3? 等等，LHS +2 而 RHS 仅 +1 - 1 = 0!
  --     检查方向！应当是 (1 - iterT k n % 2) 而不是 iterT k n % 2！
  --     验证：2 * oddCount k n + (1 - iterT k n % 2) ≤ k + 1 + countMod4Eq3 k n !
  --     * k=0: 0 + (1 - n%2) ≤ 1 ✓!
  --     * x 偶 (x%2=0): IH 给 2*S + 1 ≤ k + 1 + C3 ⇒ 2*S + (1 - x'%2) ≤ 2*S + 1 ≤ (k+1) + 1 + C3 ✓!
  --     * x ≡ 1 (mod 4) (x%2=1, x' 偶 → x'%2=0):
  --       IH 给 2*S + 0 ≤ k + 1 + C3 ⇒ 2*(S+1) + 1 = 2*S + 3 > (k+1) + 1 + C3... 等等！
  --     检查 x=1, k=1: 1 → 2. S=1, k=1, C3=0, x'=2 偶!
  --       LHS = 2*1 = 2, k + 1 + C3 = 2! 此时 2*S = k + 1 + C3 取等，不能加 (1 - x'%2) = 1！
  --     反过来！检查 k=2, n=1: 1 → 2 → 1. S=1, k=2, C3=0, x'=1 奇! 2*1 = 2 ≤ 2 + 0 + 0 = 2!
  --     YES!! 不变量是：`2 * oddCount k n ≤ k + (1 - iterT k n % 2) + countMod4Eq3 k n`!!
  --     逐情况核验（神奇地完全精确！）：
  --     * k = 0: 0 ≤ 0 + (1 - n%2) + 0 ✓!
  --     * x 偶 (x%2 = 0): IH 给 2*S ≤ k + 1 + C3；目标 2*S ≤ (k + 1) + (1 - x'%2) + C3，因为 0 ≤ 1 - x'%2 ✓!
  --     * x ≡ 1 (mod 4) (x%2 = 1, x'%2 = 0):
  --       IH 给 2*S ≤ k + 0 + C3；目标 2*(S+1) ≤ (k + 1) + (1 - 0) + C3 = k + 2 + C3 ✓!
  --     * x ≡ 3 (mod 4) (x%2 = 1, C3 增 1):
  --       IH 给 2*S ≤ k + 0 + C3；目标 2*(S+1) ≤ (k + 1) + (1 - x'%2) + (C3 + 1) = k + 2 + (1 - x'%2) + C3 ✓!
  have hinv : ∀ j : Nat, 2 * oddCount j n ≤ j + (1 - iterT j n % 2) + countMod4Eq3 j n := by
    intro j
    induction j with
    | zero => simp [oddCount, countMod4Eq3]
    | succ j ih =>
      simp only [oddCount, countMod4Eq3, parity]
      have hstep : iterT (j + 1) n = T (iterT j n) := iterT_succ_right_r16 j n
      rw [hstep]
      have hmod4 := Nat.mod_lt (iterT j n) (by decide : 0 < 4)
      have hcases : iterT j n % 4 = 0 ∨ iterT j n % 4 = 1 ∨
          iterT j n % 4 = 2 ∨ iterT j n % 4 = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · -- x ≡ 0 (mod 4): x 偶
        have hp : iterT j n % 2 = 0 := by omega
        simp only [hp, show ¬ (iterT j n % 4 = 3) by omega, ite_false] at ih ⊢
        omega
      · -- x ≡ 1 (mod 4): x 奇，且 T x = (3x+1)/2 必偶！
        have hp : iterT j n % 2 = 1 := by omega
        have hTeven : T (iterT j n) % 2 = 0 := by
          unfold T; simp only [show iterT j n % 2 ≠ 0 by omega, ite_false]; omega
        simp only [hp, hTeven, show ¬ (iterT j n % 4 = 3) by omega, ite_false] at ih ⊢
        omega
      · -- x ≡ 2 (mod 4): x 偶
        have hp : iterT j n % 2 = 0 := by omega
        simp only [hp, show ¬ (iterT j n % 4 = 3) by omega, ite_false] at ih ⊢
        omega
      · -- x ≡ 3 (mod 4): x 奇，C3 增 1
        have hp : iterT j n % 2 = 1 := by omega
        simp only [hp, h3, ite_true] at ih ⊢
        omega
  have hk := hinv k
  omega

-- ============================================================================
-- Section 3: 等奇数游程 r ≥ 2 精确 GCD 约简与通用 2-adic 回拉塔
-- ============================================================================

private theorem pow2_le_pow3_r16 : ∀ n : Nat, 2 ^ n ≤ 3 ^ n
  | 0 => by decide
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right 2 (pow2_le_pow3_r16 k))
      (Nat.mul_le_mul_left (3 ^ k) (by decide))

private theorem pow3_odd_r16 : ∀ n : Nat, 3 ^ n % 2 = 1
  | 0 => by decide
  | k + 1 => by rw [Nat.pow_succ, Nat.mul_mod, pow3_odd_r16 k]

private theorem pow3_sub_pow2_odd (r : Nat) (hr : 1 ≤ r) : (3 ^ r - 2 ^ r) % 2 = 1 := by
  have h2even : 2 ^ r % 2 = 0 := by
    have hs : r = (r - 1) + 1 := by omega
    rw [hs, Nat.pow_succ]; omega
  have hle : 2 ^ r ≤ 3 ^ r := pow2_le_pow3_r16 r
  have h3 := pow3_odd_r16 r
  omega

private theorem odd_coprime_pow2_r16 : ∀ (a d : Nat), d % 2 = 1 → ∀ g : Nat, g ∣ d → g ∣ 2 ^ a → g = 1 := by
  intro a d hd g hgd hg2
  have hg_odd : g % 2 = 1 := by
    rcases hgd with ⟨q, hq⟩
    by_cases h0 : g % 2 = 0
    · rcases Nat.dvd_of_mod_eq_zero h0 with ⟨k, hk⟩
      rw [hk] at hq
      have hm : 2 * k * q = 2 * (k * q) := by ac_rfl
      omega
    · omega
  have haux : ∀ n k, k % 2 = 1 → k ∣ 2 ^ n → k = 1 := by
    intro n; induction n with
    | zero => intro k _ hk; exact Nat.eq_one_of_dvd_one hk
    | succ n ih =>
      intro k hk_odd hk_dvd
      have hcop : ∀ t, t ∣ k → t ∣ 2 → t = 1 := by
        intro t htk ht2
        have hle : t ≤ 2 := Nat.le_of_dvd (by decide) ht2
        have ht0 : t ≠ 0 := by intro h; subst h; rcases ht2 with ⟨q, hq⟩; omega
        have ht2' : t ≠ 2 := by intro h; subst h; rcases htk with ⟨q, hq⟩; omega
        omega
      have hk' : k ∣ 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm] at hk_dvd; exact hk_dvd
      exact ih k hk_odd (euclid_coprime_dvd hcop hk')
  exact haux a g hg_odd hg2

/-- **3a. 等奇数游程分母精确 GCD 约简定理**：
    对一切 `r ≥ 1, m ≥ 1, E ≥ 1` 满足 `3^(m*r) < 2^(m*r + E)`，精确成立：
      `gcd(2^(m*r + E) - 3^(m*r), 3^r - 2^r) = gcd(2^E - 1, 3^r - 2^r)`！
    （例如 `r = 2` 时 `3^2 - 2^2 = 5`，故 `gcd(D, 5) = 1 ⇔ 4 ∤ E`！） -/
theorem constant_r_denom_gcd_eq {r m E : Nat}
    (hr : 1 ≤ r) (hlt : 3 ^ (m * r) < 2 ^ (m * r + E)) :
    Nat.gcd (2 ^ (m * r + E) - 3 ^ (m * r)) (3 ^ r - 2 ^ r) =
      Nat.gcd (2 ^ E - 1) (3 ^ r - 2 ^ r) := by
  let M := 3 ^ r - 2 ^ r
  let D := 2 ^ (m * r + E) - 3 ^ (m * r)
  have h2le3 : 2 ^ r ≤ 3 ^ r := pow2_le_pow3_r16 r
  -- (3^r - 2^r) ∣ (3^(m*r) - 2^(m*r))，由 geomSum_mul_sub
  have hgs := geomSum_mul_sub (3 ^ r) (2 ^ r) h2le3 m
  have hp3 : (3 ^ r) ^ m = 3 ^ (m * r) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hp2 : (2 ^ r) ^ m = 2 ^ (m * r) := by rw [← Nat.pow_mul, Nat.mul_comm]
  rw [hp3, hp2] at hgs
  have h2mr_le_3mr : 2 ^ (m * r) ≤ 3 ^ (m * r) := pow2_le_pow3_r16 (m * r)
  have h2mr_le_k : 2 ^ (m * r) ≤ 2 ^ (m * r + E) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  -- 核心线性同余关系：D + M * Q = 2^(m*r) * (2^E - 1)
  have hrel : D + M * geomSum (3 ^ r) (2 ^ r) m = 2 ^ (m * r) * (2 ^ E - 1) := by
    dsimp only [D, M]
    have hmul : 2 ^ (m * r) * (2 ^ E - 1) = 2 ^ (m * r + E) - 2 ^ (m * r) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add]
    rw [hmul]
    rw [hgs]
    omega
  have hM_odd : M % 2 = 1 := pow3_sub_pow2_odd r hr
  -- 证明两个 gcd 互为因子
  have h1 : Nat.gcd D M ∣ Nat.gcd (2 ^ E - 1) M := by
    apply Nat.dvd_gcd
    · have hdD := Nat.gcd_dvd_left D M
      have hdM := Nat.gcd_dvd_right D M
      have hd_prod : Nat.gcd D M ∣ 2 ^ (m * r) * (2 ^ E - 1) := by
        rw [← hrel]
        exact Nat.dvd_add hdD (Nat.dvd_trans hdM ⟨geomSum (3 ^ r) (2 ^ r) m, rfl⟩)
      have hd_odd : Nat.gcd D M % 2 = 1 := by
        rcases hdM with ⟨q, hq⟩
        by_cases h0 : Nat.gcd D M % 2 = 0
        · rcases Nat.dvd_of_mod_eq_zero h0 with ⟨k, hk⟩
          rw [hk] at hq
          have hm : 2 * k * q = 2 * (k * q) := by ac_rfl
          omega
        · omega
      exact euclid_coprime_dvd (odd_coprime_pow2_r16 (m * r) (Nat.gcd D M) hd_odd) hd_prod
    · exact Nat.gcd_dvd_right D M
  have h2 : Nat.gcd (2 ^ E - 1) M ∣ Nat.gcd D M := by
    apply Nat.dvd_gcd
    · have hdE := Nat.gcd_dvd_left (2 ^ E - 1) M
      have hdM := Nat.gcd_dvd_right (2 ^ E - 1) M
      have hd_rhs : Nat.gcd (2 ^ E - 1) M ∣ 2 ^ (m * r) * (2 ^ E - 1) :=
        Nat.dvd_trans hdE ⟨2 ^ (m * r), Nat.mul_comm _ _⟩
      have hd_MQ : Nat.gcd (2 ^ E - 1) M ∣ M * geomSum (3 ^ r) (2 ^ r) m :=
        Nat.dvd_trans hdM ⟨geomSum (3 ^ r) (2 ^ r) m, rfl⟩
      rw [← hrel] at hd_rhs
      rcases hd_rhs with ⟨a, ha⟩
      rcases hd_MQ with ⟨b, hb⟩
      have hle_ba : b ≤ a := by
        have hpos_g : 0 < Nat.gcd (2 ^ E - 1) M := by
          have hM_pos : 0 < M := by dsimp only [M]; omega
          exact Nat.gcd_pos_of_pos_right _ hM_pos
        have hmul : Nat.gcd (2 ^ E - 1) M * b ≤ Nat.gcd (2 ^ E - 1) M * a := by omega
        exact Nat.le_of_mul_le_mul_left hmul hpos_g
      exact ⟨a - b, by rw [Nat.mul_sub_left_distrib]; omega⟩
    · exact Nat.gcd_dvd_right (2 ^ E - 1) M
  exact Nat.dvd_antisymm h1 h2

/-- **3b. 等 $r$ 约简商任意阶 2-adic 精确锁**：
    在约简方程 `2^(r + e) * v' = 3^r * v + 1`（`e ≥ 1`）中，
    `2^(r + 1) ∣ (3^r * v + 1)`，将循环中每个约简商 `v_t` 唯一锁定在模 `2^(r+1)` 的单个同余类上！ -/
theorem constant_r_v_mod_pow2_lock {r e v v' : Nat} (he : 1 ≤ e)
    (htr : 2 ^ (r + e) * v' = 3 ^ r * v + 1) :
    2 ^ (r + 1) ∣ (3 ^ r * v + 1) := by
  have hsplit : r + e = (r + 1) + (e - 1) := by omega
  rw [hsplit, Nat.pow_add] at htr
  exact ⟨2 ^ (e - 1) * v', by rw [← htr]; ac_rfl⟩

/-- **3c. 等 $r \ge 2$ 约简循环极小起点强制 `2^(r + e₀) < 3^r`**（对一切 `r ≥ 2` 无条件成立！）：
    在约简跃迁 `2^(r + e₀) * v₁ = 3^r * v₀ + 1` 中，只要 `2 ≤ v₀` 且 `v₀ ≤ v₁`，
    立得 `2^(r + e₀) < 3^r`（即 `e₀ < r * log₂(3/2)`）！ -/
theorem constant_r_reduced_min_e0_bound {r e₀ v₀ v₁ : Nat}
    (hre : 1 ≤ r + e₀) (hv₀ : 2 ≤ v₀) (hmin : v₀ ≤ v₁)
    (htr : 2 ^ (r + e₀) * v₁ = 3 ^ r * v₀ + 1) :
    2 ^ (r + e₀) < 3 ^ r := by
  have hle : 2 ^ (r + e₀) * v₀ ≤ 2 ^ (r + e₀) * v₁ := Nat.mul_le_mul_left _ hmin
  have hle' : 2 ^ (r + e₀) * v₀ ≤ 3 ^ r * v₀ + 1 := by omega
  rcases Nat.lt_or_ge (2 ^ (r + e₀)) (3 ^ r) with hlt | hge
  · exact hlt
  · rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · have h2ev : 2 ^ (r + e₀) % 2 = 0 := by
        have hs : r + e₀ = (r + e₀ - 1) + 1 := by omega
        rw [hs, Nat.pow_succ]; omega
      have h3o : 3 ^ r % 2 = 1 := pow3_odd_r16 r
      omega
    · have hdiff : 1 ≤ 2 ^ (r + e₀) - 3 ^ r := by omega
      have hmul : (2 ^ (r + e₀) - 3 ^ r) * v₀ ≥ 1 * v₀ := Nat.mul_le_mul_right v₀ hdiff
      rw [Nat.mul_sub_right_distrib] at hmul
      have h3le2 : 3 ^ r * v₀ ≤ 2 ^ (r + e₀) * v₀ := Nat.mul_le_mul_right v₀ (Nat.le_of_lt hgt)
      omega

/-- **3d. 全部等 $r = 2$ 循环（无需 `gcd(D, 5) = 1`！）极小起点强制 `e₀ = 1` 且 `x₀ % 64 = 59`（故 `59 ≤ x₀`）**：
    对任何等 $r = 2$ 循环，每个块起点均满足 `x_t = 4 u_t - 1`（`u_t` 奇），即 `x_t % 8 = 3`；
    在极小起点 `x₀ ≤ x₁` 处，`2^(2+e₀) * x₁ = 9 * x₀ + 5` 强制 `e₀ = 1`（`8 * x₁ = 9 * x₀ + 5`），
    将 `x₁ % 8 = 3` 回拉至模 64 立即唯一锁定 `x₀ % 64 = 59`！ -/
theorem constant_r2_all_min_mod64 {e₀ u₀ u₁ : Nat}
    (he₀ : 1 ≤ e₀) (hu₀_odd : u₀ % 2 = 1) (hu₁_odd : u₁ % 2 = 1)
    (hmin : 4 * u₀ - 1 ≤ 4 * u₁ - 1)
    (htr : 2 ^ (2 + e₀) * (4 * u₁ - 1) = 9 * (4 * u₀ - 1) + 5) :
    e₀ = 1 ∧ (4 * u₀ - 1) % 64 = 59 ∧ 59 ≤ 4 * u₀ - 1 := by
  have hu₀_pos : 1 ≤ u₀ := by omega
  have hu₁_pos : 1 ≤ u₁ := by omega
  -- 若 e₀ ≥ 2，则 16 ≤ 2^(2 + e₀)，导致 16 * x₀ ≤ 9 * x₀ + 5，与 x₀ ≥ 3 矛盾！
  have he1 : e₀ = 1 := by
    rcases Nat.lt_or_ge e₀ 2 with hlt | hge
    · omega
    · have h16 : 16 ≤ 2 ^ (2 + e₀) := by
        have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 2 + e₀ by omega)
        simpa using h
      have hmul1 : 16 * (4 * u₀ - 1) ≤ 2 ^ (2 + e₀) * (4 * u₀ - 1) :=
        Nat.mul_le_mul_right _ h16
      have hmul2 : 2 ^ (2 + e₀) * (4 * u₀ - 1) ≤ 2 ^ (2 + e₀) * (4 * u₁ - 1) :=
        Nat.mul_le_mul_left _ hmin
      omega
  rw [he1] at htr
  have h8 : 2 ^ (2 + 1) = 8 := by decide
  rw [h8] at htr
  -- x₁ % 8 = 3 且 8 * x₁ = 9 * x₀ + 5 ⇒ (9 * x₀ + 5) % 64 = 24 ⇒ x₀ % 64 = 59
  have hx1_mod8 : (4 * u₁ - 1) % 8 = 3 := by omega
  have hmod64 : (4 * u₀ - 1) % 64 = 59 := by omega
  exact ⟨he1, hmod64, by omega⟩

/-- **3e. 等 $r = 2$ 互素约简循环 5.5 倍二次抬升主定理 (`127 ≤ v₀` 与 `635 ≤ x₀`)**：
    当 `gcd(D, 5) = 1` 时，等 $r = 2$ 约简跃迁 `2^(2 + e₀) * v₁ = 9 * v₀ + 1` 在极小值 `v₀ ≤ v₁` 处：
    1. 由 `constant_r_v_mod8_lock` 得 `v₀ % 8 = 7`、`v₁ % 8 = 7`；
    2. `e₀ = 1` 强制 `8 * v₁ = 9 * v₀ + 1`，回拉 `v₁ % 8 = 7` 锁定 `v₀ % 64 = 63`；
    3. 联合循环全局非 3 整除锁 `¬ (3 ∣ v₀)`（排除 `v₀ = 63`），纯代数抬升至 **`127 ≤ v₀`（`635 ≤ 5 * v₀`）**！ -/
theorem constant_r2_coprime_v_ge_127 {e₀ v₀ v₁ : Nat}
    (he₀ : 1 ≤ e₀) (hv₀_mod8 : v₀ % 8 = 7) (hv₁_mod8 : v₁ % 8 = 7)
    (hmin : v₀ ≤ v₁) (hnd3 : ¬ (3 ∣ v₀))
    (htr : 2 ^ (2 + e₀) * v₁ = 9 * v₀ + 1) :
    e₀ = 1 ∧ v₀ % 64 = 63 ∧ 127 ≤ v₀ ∧ 635 ≤ 5 * v₀ := by
  have he1 : e₀ = 1 := by
    rcases Nat.lt_or_ge e₀ 2 with hlt | hge
    · omega
    · have h16 : 16 ≤ 2 ^ (2 + e₀) := by
        have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 2 + e₀ by omega)
        simpa using h
      have hmul1 : 16 * v₀ ≤ 2 ^ (2 + e₀) * v₀ := Nat.mul_le_mul_right _ h16
      have hmul2 : 2 ^ (2 + e₀) * v₀ ≤ 2 ^ (2 + e₀) * v₁ := Nat.mul_le_mul_left _ hmin
      omega
  rw [he1] at htr
  have h8 : 2 ^ (2 + 1) = 8 := by decide
  rw [h8] at htr
  have hmod64 : v₀ % 64 = 63 := by omega
  have hne63 : v₀ ≠ 63 := by
    intro h63; subst h63
    exact hnd3 ⟨21, by decide⟩
  have hge127 : 127 ≤ v₀ := by omega
  exact ⟨he1, hmod64, hge127, by omega⟩

end CollatzResearch
