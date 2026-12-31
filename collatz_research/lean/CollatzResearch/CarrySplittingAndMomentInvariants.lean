import CollatzResearch.DualBaseCarryAndConstantRPullback

namespace CollatzResearch

/-!
# Rounds 17–18: MSB-LSB 不交进位分裂定理、双进制（Base-2 + Base-3）溢出守恒与循环矩不变量

本模块全部证明均采用纯结构归纳、强归纳、代数恒等式与构造性反证法，**零穷举、零 Mathlib 依赖、零 `sorryAx`**：

1. **二进制位长溢出守恒与双进制 `(L₂, L₃)` 联合守恒**
   (`len2`, `ovf2`, `trajectory_len2_overflow_conservation`,
    `cycle_len2_overflow_conservation`, `cycle_dual_overflow_sum_eq_k`,
    `inEK_orbitOvf2Sum_ge_even`)：
   - 沿任意 $k$ 步轨道（`1 ≤ n`）：`L₂(T^k(n)) + (k - S_k(n)) = L₂(n) + ∑_{odd} ovf₂(T^j(n))`；
   - 在任意闭合循环上：`∑_{odd} ovf₂ = k - S` 且 **`∑ ovf₃ + ∑_{odd} ovf₂ = k`**；
   - 在半壁 I 集合 $\mathcal{E}_K$ 上：`∀ 1 ≤ k ≤ K, k - S_k(n) ≤ ∑_{odd} ovf₂`。
2. **MSB-LSB 不交进位分裂主定理与循环汉明权 `2.585 S` 强下界**
   (`hammingWeight_split_pow2`, `carry_overflow_ge_one`, `carry_double_overflow_ge_two`,
    `carryCount_ovf2_ge_four`, `carryCount_mod4_eq3_ovf2_ge_five`,
    `cycle_all_ge9_sum_s2_strong_bound`, `nontrivial_cycle_no_seven`)：
   - 在任意位截断 `2^a` 处，二进制加法的总进位精确分解为低位进位与高位带进位之和；
   - 当奇数 `x ≥ 5` 发生 MSB 位长溢出（`ovf₂(x) = 1`）时，低位 `{1, 2}` 与高位 `{L, L+1}`
     完全不交，强制 **`4 ≤ κ₊(x)`**；当 `x ≥ 9, x ≡ 3 (mod 4)` 且 `ovf₂(x) = 1` 时，
     低位 `{1, 2, 3}` 与高位 `{L, L+1}` 完全不交，强制 **`5 ≤ κ₊(x)`**（在 `x = 11` 取等！）；
   - 联立二进制位长溢出守恒，将 Round 14 的闭合循环汉明权下界 `S + C_{3 mod 4} ≥ 1.415 S`
     一次性强跃升至 **`∑ s₂ ≥ S + 2E + C_{3 mod 4} ≥ k + S = 2S + E ≈ 2.585 S`**！
3. **1 阶 & 2 阶循环矩精确守恒（`3n+1` vs `3n-1` 正负符号反转）与 `TPlusD` 循环 GCD 不变量**
   (`cycle_moment1_conservation`, `tminus_cycle_moment1_conservation`,
    `cycle_moment2_conservation`, `TPlusD_cycle_gcd_invariant`)：
   - $3n+1$ 循环：`Σ_even = Σ_odd + S` 且 `3 * Σ_even² = 5 * Σ_odd² + 6 * Σ_odd + S`；
   - $3n-1$ 循环：`Σ_even + S = Σ_odd`（精确符号反转！）；
   - 广义 $3n + D$（奇数 $D$）循环上 `gcd(T_{+D}^j(q), D)` 沿全循环严格为常数。
4. **`c = x₀` 精确热冷波浪和平衡恒等式** (`waveHot_eq_waveCold_at_x0`)：
   在任意闭合 $m$-块循环上精确成立 `waveHot (blockX b0) (b0 :: bs) = waveCold (blockX b0) (b0 :: bs)`。
-/

-- ============================================================================
-- Section 1: 二进制位长溢出守恒与双进制 (L₂, L₃) 联合守恒
-- ============================================================================

/-- 二进制位长 `L₂(n)`（`L₂(0) = 0`，对 `n ≥ 1` 有 `L₂(n) = ⌊log₂ n⌋ + 1`）。 -/
def len2 : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + len2 ((n + 1) / 2)
termination_by n => n
decreasing_by omega

private theorem len2_step (n : Nat) (hn : 0 < n) : len2 n = 1 + len2 (n / 2) := by
  cases n with
  | zero => omega
  | succ m => rw [len2]

theorem len2_two_mul {n : Nat} (hn : 1 ≤ n) : len2 (2 * n) = 1 + len2 n := by
  rw [len2_step (2 * n) (by omega)]
  have h : (2 * n) / 2 = n := by omega
  rw [h]

theorem len2_two_mul_add_one (n : Nat) : len2 (2 * n + 1) = 1 + len2 n := by
  rw [len2_step (2 * n + 1) (by omega)]
  have h : (2 * n + 1) / 2 = n := by omega
  rw [h]

theorem len2_mono : ∀ {a b : Nat}, a ≤ b → len2 a ≤ len2 b := by
  have hstrong : ∀ N a b, b ≤ N → a ≤ b → len2 a ≤ len2 b := by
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
      | zero => simp [len2]
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          rw [len2_step (a' + 1) (by omega), len2_step (b' + 1) (by omega)]
          have hsub := ih ((a' + 1) / 2) ((b' + 1) / 2) (by omega) (by omega)
          omega
  intro a b hab
  exact hstrong b a b (Nat.le_refl b) hab

/-- **1a. 二进制位长精确 2-幂夹逼界**：对一切 `n ≥ 1`，`1 ≤ L₂(n)` 且 `2^(L₂(n) - 1) ≤ n < 2^(L₂(n))`。 -/
theorem pow2_len2_bounds : ∀ {n : Nat}, 1 ≤ n →
    1 ≤ len2 n ∧ 2 ^ (len2 n - 1) ≤ n ∧ n < 2 ^ (len2 n) := by
  have hstrong : ∀ N n, n ≤ N → 1 ≤ n →
      1 ≤ len2 n ∧ 2 ^ (len2 n - 1) ≤ n ∧ n < 2 ^ (len2 n) := by
    intro N
    induction N with
    | zero => intro n hn h1; omega
    | succ N ih =>
      intro n hn h1
      by_cases hlt2 : n < 2
      · have hn1 : n = 1 := by omega
        subst hn1
        simp [len2]
      · have hq1 : 1 ≤ n / 2 := by omega
        have hih := ih (n / 2) (by omega) hq1
        rw [len2_step n (by omega)]
        have hsub : 1 + len2 (n / 2) - 1 = len2 (n / 2) := by omega
        have hpow_hi : 2 ^ (1 + len2 (n / 2)) = 2 * 2 ^ len2 (n / 2) := by
          rw [Nat.add_comm, Nat.pow_succ]; ac_rfl
        have hpow_lo : 2 ^ len2 (n / 2) = 2 * 2 ^ (len2 (n / 2) - 1) := by
          have hs : len2 (n / 2) = (len2 (n / 2) - 1) + 1 := by omega
          conv => lhs; rw [hs, Nat.pow_succ]
          ac_rfl
        rw [hsub, hpow_hi]
        refine ⟨by omega, ?_, ?_⟩
        · rw [hpow_lo]; omega
        · omega
  intro n hn
  exact hstrong n n (Nat.le_refl n) hn

/-- 奇数步二进制位长溢出指示器 `ovf₂(x) = L₂(T x) - L₂(x)`（对奇数 `x` 取值于 `{0, 1}`）。 -/
def ovf2 (x : Nat) : Nat := len2 (T x) - len2 x

/-- **1b. 奇数步二进制溢出双界与精确等价刻画**：
    对任意奇数 `x`，`L₂(x) ≤ L₂(T x) ≤ L₂(x) + 1`、`ovf₂(x) ≤ 1`，且
    `ovf₂(x) = 1 ↔ 2^(L₂(x) + 1) ≤ 3 * x + 1`。 -/
theorem ovf2_odd_bounds_and_iff {x : Nat} (hodd : x % 2 = 1) :
    len2 x ≤ len2 (T x) ∧ len2 (T x) ≤ len2 x + 1 ∧ ovf2 x ≤ 1 ∧
      (ovf2 x = 1 ↔ 2 ^ (len2 x + 1) ≤ 3 * x + 1) := by
  have hx1 : 1 ≤ x := by omega
  have h2T : 2 * T x = 3 * x + 1 := by
    unfold T; simp only [show x % 2 ≠ 0 by omega, ite_false]; omega
  have hT_ge : x ≤ T x := by omega
  have hT_lt : T x ≤ 2 * x := by omega
  have hlo : len2 x ≤ len2 (T x) := len2_mono hT_ge
  have hhi : len2 (T x) ≤ len2 x + 1 := by
    have h := len2_mono hT_lt
    rw [len2_two_mul hx1] at h
    omega
  have hbT := pow2_len2_bounds (show 1 ≤ T x by omega)
  have hbx := pow2_len2_bounds hx1
  refine ⟨hlo, hhi, by unfold ovf2; omega, ?_⟩
  constructor
  · intro hovf
    have hL : len2 (T x) = len2 x + 1 := by unfold ovf2 at hovf; omega
    have hge := hbT.2.1
    rw [hL, show len2 x + 1 - 1 = len2 x by omega] at hge
    have hpow : 2 ^ (len2 x + 1) = 2 * 2 ^ len2 x := by rw [Nat.pow_succ]; ac_rfl
    omega
  · intro hge
    have hpow : 2 ^ (len2 x + 1) = 2 * 2 ^ len2 x := by rw [Nat.pow_succ]; ac_rfl
    have hTge : 2 ^ len2 x ≤ T x := by omega
    have hlt_T : 2 ^ len2 x < 2 ^ len2 (T x) := Nat.lt_of_le_of_lt hTge hbT.2.2
    have hL_gt : len2 x < len2 (T x) := by
      rcases Nat.lt_or_ge (len2 x) (len2 (T x)) with h | hge'
      · exact h
      · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hge'
        omega
    unfold ovf2; omega

/-- 沿轨道前 `k` 步奇数节点的二进制位长溢出累计 `∑_{j < k, T^j(n) 奇} ovf₂(T^j(n))`。 -/
def orbitOvf2Sum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
      orbitOvf2Sum k n + (if iterT k n % 2 = 1 then ovf2 (iterT k n) else 0)

private theorem iterT_succ_right_r17 (k n : Nat) : iterT (k + 1) n = T (iterT k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [iterT]; exact ih (T n)

private theorem iterT_pos_r17 (k : Nat) : ∀ {n : Nat}, 1 ≤ n → 1 ≤ iterT k n := by
  induction k with
  | zero => intro n hn; exact hn
  | succ k ih =>
    intro n hn
    rw [iterT_succ_right_r17]
    have hx := ih hn
    unfold T
    by_cases h0 : iterT k n % 2 = 0
    · simp only [h0, ite_true]; omega
    · simp only [h0, ite_false]; omega

private theorem oddCount_le_steps (k n : Nat) : oddCount k n ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    simp only [oddCount, parity]
    have : iterT k n % 2 ≤ 1 := by omega
    omega

/-- **1c. 普遍轨道二进制位长溢出精确守恒主定理**：
    对一切 `k` 与 `n ≥ 1`：
      `L₂(T^k(n)) + (k - S_k(n)) = L₂(n) + ∑_{odd} ovf₂(T^j(n))`！ -/
theorem trajectory_len2_overflow_conservation (k : Nat) {n : Nat} (hn : 1 ≤ n) :
    len2 (iterT k n) + (k - oddCount k n) = len2 n + orbitOvf2Sum k n := by
  induction k with
  | zero => simp [iterT, oddCount, orbitOvf2Sum]
  | succ k ih =>
    have hpos_k : 1 ≤ iterT k n := iterT_pos_r17 k hn
    have hle_k : oddCount k n ≤ k := oddCount_le_steps k n
    simp only [orbitOvf2Sum, oddCount, parity]
    rw [iterT_succ_right_r17]
    by_cases hpar : iterT k n % 2 = 0
    · simp only [hpar, show ¬ (0 = 1) by decide, ite_false]
      have h2T : 2 * T (iterT k n) = iterT k n := by
        unfold T; simp only [hpar, ite_true]; omega
      have hTpos : 1 ≤ T (iterT k n) := by omega
      have hlen : len2 (iterT k n) = 1 + len2 (T (iterT k n)) := by
        conv => lhs; rw [← h2T]
        exact len2_two_mul hTpos
      omega
    · have hodd : iterT k n % 2 = 1 := by omega
      simp only [hodd, ite_true]
      have hb := ovf2_odd_bounds_and_iff hodd
      have hovf : len2 (T (iterT k n)) = len2 (iterT k n) + ovf2 (iterT k n) := by
        unfold ovf2; have := hb.1; omega
      omega

/-- **1d. 闭合循环二进制位长溢出守恒与双进制 `(L₂, L₃)` 联合溢出守恒主定理**：
    若 `T^k(n) = n`（`1 ≤ n`），则：
    1. `∑_{odd} ovf₂(T^j(n)) = k - S_k(n)`；
    2. **`∑_{j=1}^k ovf₃(T^j(n)) + ∑_{odd} ovf₂(T^j(n)) = k`**！ -/
theorem cycle_dual_overflow_sum_eq_k {k n : Nat} (hn : 1 ≤ n) (hcyc : iterT k n = n) :
    orbitOvf2Sum k n = k - oddCount k n ∧
      orbitOvf3Sum k n + orbitOvf2Sum k n = k := by
  have h2 := trajectory_len2_overflow_conservation k hn
  rw [hcyc] at h2
  have h3 := cycle_len3_overflow_conservation hcyc
  have hle := oddCount_le_steps k n
  exact ⟨by omega, by omega⟩

/-- **1e. 半壁 I 二进制溢出下界**：对 `n ∈ E_K`（`1 ≤ n`），每步前缀均满足 `k - S_k(n) ≤ ∑_{odd} ovf₂`。 -/
theorem inEK_orbitOvf2Sum_ge_even {K n : Nat} (hn : 1 ≤ n) (hIn : InEK K n) :
    ∀ k : Nat, 1 ≤ k → k ≤ K → k - oddCount k n ≤ orbitOvf2Sum k n := by
  intro k hk1 hkK
  have hgt := inEK_orbit_strict_gt hn hIn k hk1 hkK
  have hlm : len2 n ≤ len2 (iterT k n) := len2_mono (Nat.le_of_lt hgt)
  have hcons := trajectory_len2_overflow_conservation k hn
  omega

-- ============================================================================
-- Section 2: MSB-LSB 不交进位分裂主定理与循环汉明权 `2.585 S` 强下界
-- ============================================================================

/-- **2a. 汉明权按任意 2-幂精确分裂定理**：
    若 `r < 2^a`，则 `s₂(2^a * q + r) = s₂(q) + s₂(r)`。 -/
theorem hammingWeight_split_pow2 : ∀ (a q r : Nat), r < 2 ^ a →
    hammingWeight (2 ^ a * q + r) = hammingWeight q + hammingWeight r := by
  intro a
  induction a with
  | zero =>
    intro q r hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp [hammingWeight]
  | succ a ih =>
    intro q r hr
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ]; ac_rfl
    have hqr : r / 2 < 2 ^ a := by rw [hpow] at hr; omega
    have hsplit_num : 2 ^ (a + 1) * q + r = 2 * (2 ^ a * q + r / 2) + r % 2 := by
      rw [hpow, Nat.mul_assoc, Nat.mul_add]; omega
    have hr_split : r = 2 * (r / 2) + r % 2 := by omega
    by_cases hpar : r % 2 = 0
    · rw [hsplit_num, hpar, Nat.add_zero]
      have h1 : hammingWeight (2 * (2 ^ a * q + r / 2)) = hammingWeight (2 ^ a * q + r / 2) :=
        hammingWeight_two_mul _
      have h2 : hammingWeight r = hammingWeight (r / 2) := by
        conv => lhs; rw [hr_split, hpar, Nat.add_zero]
        exact hammingWeight_two_mul _
      rw [h1, h2, ih q (r / 2) hqr]
    · have h1r : r % 2 = 1 := by omega
      rw [hsplit_num, h1r]
      have h1 : hammingWeight (2 * (2 ^ a * q + r / 2) + 1) =
          hammingWeight (2 ^ a * q + r / 2) + 1 :=
        hammingWeight_two_mul_add_one _
      have h2 : hammingWeight r = hammingWeight (r / 2) + 1 := by
        conv => lhs; rw [hr_split, h1r]
        exact hammingWeight_two_mul_add_one _
      rw [h1, h2, ih q (r / 2) hqr]; omega

private theorem hw_eq_self_le_one : ∀ x : Nat, x ≤ 1 → hammingWeight x = x
  | 0, _ => by rw [hammingWeight]
  | 1, _ => by simp [hammingWeight]
  | _ + 2, h => by omega

private theorem hw_val_2 : hammingWeight 2 = 1 := by
  have h := hammingWeight_two_mul 1
  rw [hw_eq_self_le_one 1 (by decide)] at h; exact h

private theorem hw_val_3 : hammingWeight 3 = 2 := by
  have h := hammingWeight_two_mul_add_one 1
  rw [hw_eq_self_le_one 1 (by decide)] at h; exact h

private theorem hw_val_4 : hammingWeight 4 = 1 := by
  have h := hammingWeight_two_mul 2
  rw [hw_val_2] at h; exact h

private theorem hw_val_6 : hammingWeight 6 = 2 := by
  have h := hammingWeight_two_mul 3
  rw [hw_val_3] at h; exact h

private theorem hw_val_7 : hammingWeight 7 = 3 := by
  have h := hammingWeight_two_mul_add_one 3
  rw [hw_val_3] at h; exact h

private theorem hw_val_10 : hammingWeight 10 = 2 := by
  have h := hammingWeight_two_mul 5
  have h5 : hammingWeight 5 = 2 := by
    have := hammingWeight_two_mul_add_one 2; rw [hw_val_2] at this; exact this
  rw [h5] at h; exact h

private theorem hw_val_14 : hammingWeight 14 = 3 := by
  have h := hammingWeight_two_mul 7
  rw [hw_val_7] at h; exact h

private theorem len2_val_5 : len2 5 = 3 := by
  rw [len2_step 5 (by decide), len2_step 2 (by decide), len2_step 1 (by decide)]
  simp [len2]

private theorem len2_val_9 : len2 9 = 4 := by
  rw [len2_step 9 (by decide), len2_step 4 (by decide), len2_step 2 (by decide), len2_step 1 (by decide)]
  simp [len2]

/-- 辅助引理：带进位 `c ≤ 1` 的汉明权次可加性：`s₂(a + b + c) ≤ s₂(a) + s₂(b) + c`。 -/
private theorem hammingWeight_add3_le (a b c : Nat) (hc : c ≤ 1) :
    hammingWeight (a + b + c) ≤ hammingWeight a + hammingWeight b + c := by
  have h1 := hammingWeight_add_le (a + b) c
  have h2 := hammingWeight_add_le a b
  have hsc : hammingWeight c = c := hw_eq_self_le_one c hc
  omega

/-- **2b. MSB 溢出单进位下界**：
    若 `1 ≤ k`, `a < 2^k`, `b < 2^k`, `c ≤ 1` 且 `2^k ≤ a + b + c`，
    则 `s₂(a + b + c) + 1 ≤ s₂(a) + s₂(b) + c`（溢出 2^k 必产生至少 1 次进位！）。 -/
theorem carry_overflow_ge_one : ∀ (k a b c : Nat),
    1 ≤ k → a < 2 ^ k → b < 2 ^ k → c ≤ 1 → 2 ^ k ≤ a + b + c →
    hammingWeight (a + b + c) + 1 ≤ hammingWeight a + hammingWeight b + c := by
  intro k
  induction k with
  | zero => intro a b c hk; omega
  | succ k ih =>
    intro a b c _ ha hb hc hge
    cases k with
    | zero =>
      -- k = 0 即 2^1 = 2：a, b, c ∈ {0, 1} 且 a + b + c ≥ 2
      rw [Nat.zero_add, Nat.pow_one] at ha hb hge
      have hcases : (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ (c = 0 ∨ c = 1) := by omega
      rcases hcases with ⟨ha0 | ha1, hb0 | hb1, hc0 | hc1⟩
      · omega
      · omega
      · omega
      · subst ha0 hb1 hc1; rw [show 0 + 1 + 1 = 2 by decide, hw_val_2, hw_eq_self_le_one 0 (by decide), hw_eq_self_le_one 1 (by decide)]; decide
      · omega
      · subst ha1 hb0 hc1; rw [show 1 + 0 + 1 = 2 by decide, hw_val_2, hw_eq_self_le_one 0 (by decide), hw_eq_self_le_one 1 (by decide)]; decide
      · subst ha1 hb1 hc0; rw [show 1 + 1 + 0 = 2 by decide, hw_val_2, hw_eq_self_le_one 1 (by decide)]; decide
      · subst ha1 hb1 hc1; rw [show 1 + 1 + 1 = 3 by decide, hw_val_3, hw_eq_self_le_one 1 (by decide)]; decide
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      let c' := (a % 2 + b % 2 + c) / 2
      let d := (a % 2 + b % 2 + c) % 2
      have hc'_le : c' ≤ 1 := by dsimp only [c']; omega
      have hpow : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by rw [Nat.pow_succ]; ac_rfl
      have hqa : a / 2 < 2 ^ (k' + 1) := by rw [hpow] at ha; omega
      have hqb : b / 2 < 2 ^ (k' + 1) := by rw [hpow] at hb; omega
      have hqge : 2 ^ (k' + 1) ≤ a / 2 + b / 2 + c' := by
        dsimp only [c']; rw [hpow] at hge; omega
      have hih := ih (a / 2) (b / 2) c' hk1 hqa hqb hc'_le hqge
      have hsum_split : a + b + c = 2 * (a / 2 + b / 2 + c') + d := by
        dsimp only [c', d]; omega
      have hhw_sum : hammingWeight (a + b + c) = hammingWeight (a / 2 + b / 2 + c') + d := by
        rw [hsum_split]
        have hd : d = 0 ∨ d = 1 := by dsimp only [d]; omega
        rcases hd with h0 | h1
        · rw [h0, Nat.add_zero, Nat.add_zero]; exact hammingWeight_two_mul _
        · rw [h1]; exact hammingWeight_two_mul_add_one _
      have hhw_a : hammingWeight a = hammingWeight (a / 2) + a % 2 := by
        conv => lhs; rw [show a = 2 * (a / 2) + a % 2 by omega]
        by_cases h0 : a % 2 = 0
        · rw [h0, Nat.add_zero, Nat.add_zero]; exact hammingWeight_two_mul _
        · have h1 : a % 2 = 1 := by omega
          rw [h1]; exact hammingWeight_two_mul_add_one _
      have hhw_b : hammingWeight b = hammingWeight (b / 2) + b % 2 := by
        conv => lhs; rw [show b = 2 * (b / 2) + b % 2 by omega]
        by_cases h0 : b % 2 = 0
        · rw [h0, Nat.add_zero, Nat.add_zero]; exact hammingWeight_two_mul _
        · have h1 : b % 2 = 1 := by omega
          rw [h1]; exact hammingWeight_two_mul_add_one _
      have hbit : d + 2 * c' = a % 2 + b % 2 + c := by dsimp only [c', d]; omega
      rw [hhw_sum, hhw_a, hhw_b]
      omega

/-- **2c. MSB 溢出双进位下界**：
    若 `1 ≤ k`, `u < 2^(k+1)`, `v < 2^k`, `c ≤ 1` 且 `2^(k+1) ≤ u + v + c`，
    则 `s₂(u + v + c) + 2 ≤ s₂(u) + s₂(v) + c`（跨过第 `k` 位与第 `k+1` 位强制至少 2 次进位！）。 -/
theorem carry_double_overflow_ge_two {k u v c : Nat}
    (hk : 1 ≤ k) (hu : u < 2 ^ (k + 1)) (hv : v < 2 ^ k) (hc : c ≤ 1)
    (hge : 2 ^ (k + 1) ≤ u + v + c) :
    hammingWeight (u + v + c) + 2 ≤ hammingWeight u + hammingWeight v + c := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ac_rfl
  have hu_ge : 2 ^ k ≤ u := by omega
  let u' := u - 2 ^ k
  have hu'_lt : u' < 2 ^ k := by dsimp only [u']; omega
  have hu_eq : u = 2 ^ k * 1 + u' := by dsimp only [u']; omega
  have hhw_u : hammingWeight u = 1 + hammingWeight u' := by
    rw [hu_eq, hammingWeight_split_pow2 k 1 u' hu'_lt, hw_eq_self_le_one 1 (by decide)]
  have hmid_ge : 2 ^ k ≤ u' + v + c := by dsimp only [u']; omega
  have hmid_lt : u' + v + c < 2 * 2 ^ k := by
    have h2k_ge2 : 2 ≤ 2 ^ k := by
      have hs : k = (k - 1) + 1 := by omega
      rw [hs, Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := k - 1) (by decide); omega
    omega
  let w := u' + v + c - 2 ^ k
  have hw_lt : w < 2 ^ k := by dsimp only [w]; omega
  have hmid_eq : u' + v + c = 2 ^ k * 1 + w := by dsimp only [w]; omega
  have hsum_eq : u + v + c = 2 ^ (k + 1) * 1 + w := by dsimp only [u', w]; rw [hpow]; omega
  have hhw_mid : hammingWeight (u' + v + c) = 1 + hammingWeight w := by
    rw [hmid_eq, hammingWeight_split_pow2 k 1 w hw_lt, hw_eq_self_le_one 1 (by decide)]
  have hhw_sum : hammingWeight (u + v + c) = 1 + hammingWeight w := by
    rw [hsum_eq, hammingWeight_split_pow2 (k + 1) 1 w (by rw [hpow]; omega), hw_eq_self_le_one 1 (by decide)]
  have h1 := carry_overflow_ge_one k u' v c hk hu'_lt hv hc hmid_ge
  omega

/-- 辅助引理：任意截断点 `2^a` 处的精确进位分裂等式（无减法下溢）。 -/
private theorem carryCount_split_pow2_eq (a A B : Nat) :
    let qA := A / 2 ^ a
    let rA := A % 2 ^ a
    let qB := B / 2 ^ a
    let rB := B % 2 ^ a
    let c := (rA + rB) / 2 ^ a
    carryCount A B + hammingWeight (qA + qB + c) =
      hammingWeight qA + hammingWeight qB + c + carryCount rA rB := by
  intro qA rA qB rB c
  have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
  have hrA_lt : rA < 2 ^ a := Nat.mod_lt A hpos
  have hrB_lt : rB < 2 ^ a := Nat.mod_lt B hpos
  have hc_le : c ≤ 1 := by
    dsimp only [c]
    have hlt2 : rA + rB < 2 ^ a * 2 := by omega
    have hdiv_lt : (rA + rB) / 2 ^ a < 2 := Nat.div_lt_of_lt_mul hlt2
    omega
  let rS := (rA + rB) % 2 ^ a
  have hrS_lt : rS < 2 ^ a := Nat.mod_lt _ hpos
  have hA_eq : A = 2 ^ a * qA + rA := by
    dsimp only [qA, rA]; have := Nat.div_add_mod A (2 ^ a); omega
  have hB_eq : B = 2 ^ a * qB + rB := by
    dsimp only [qB, rB]; have := Nat.div_add_mod B (2 ^ a); omega
  have hrAB_eq : rA + rB = 2 ^ a * c + rS := by
    dsimp only [c, rS]; have := Nat.div_add_mod (rA + rB) (2 ^ a); omega
  have hAB_eq : A + B = 2 ^ a * (qA + qB + c) + rS := by
    calc A + B = (2 ^ a * qA + rA) + (2 ^ a * qB + rB) := by rw [hA_eq, hB_eq]
      _ = (2 ^ a * qA + 2 ^ a * qB) + (rA + rB) := by omega
      _ = 2 ^ a * (qA + qB) + (2 ^ a * c + rS) := by rw [← Nat.mul_add, hrAB_eq]
      _ = (2 ^ a * (qA + qB) + 2 ^ a * c) + rS := by omega
      _ = 2 ^ a * (qA + qB + c) + rS := by rw [← Nat.mul_add]
  have hhwA : hammingWeight A = hammingWeight qA + hammingWeight rA := by
    conv => lhs; rw [hA_eq]
    exact hammingWeight_split_pow2 a qA rA hrA_lt
  have hhwB : hammingWeight B = hammingWeight qB + hammingWeight rB := by
    conv => lhs; rw [hB_eq]
    exact hammingWeight_split_pow2 a qB rB hrB_lt
  have hhwAB : hammingWeight (A + B) = hammingWeight (qA + qB + c) + hammingWeight rS := by
    conv => lhs; rw [hAB_eq]
    exact hammingWeight_split_pow2 a (qA + qB + c) rS hrS_lt
  have hhw_rAB : hammingWeight (rA + rB) = c + hammingWeight rS := by
    conv => lhs; rw [hrAB_eq]
    rw [hammingWeight_split_pow2 a c rS hrS_lt, hw_eq_self_le_one c hc_le]
  have hcar_AB := hammingWeight_add_eq_carry A B
  have hcar_r := hammingWeight_add_eq_carry rA rB
  omega

/-- **2d. MSB-LSB 不交进位定理 I（任意奇数 `x ≥ 5` 溢出强制 `4 ≤ κ₊(x)`）**：
    对一切奇数 `x ≥ 5`，若 `ovf₂(x) = 1`，则 `4 ≤ carryCount (2 * x + 1) x`！
    （在 `x = 5` 与 `x = 97` 处精确取等！） -/
theorem carryCount_ovf2_ge_four {x : Nat} (hx5 : 5 ≤ x) (hodd : x % 2 = 1)
    (hovf : ovf2 x = 1) :
    4 ≤ carryCount (2 * x + 1) x := by
  have hbx := pow2_len2_bounds (by omega : 1 ≤ x)
  have hovf_ge : 2 ^ (len2 x + 1) ≤ 3 * x + 1 := (ovf2_odd_bounds_and_iff hodd).2.2.2.mp hovf
  -- x ≥ 5 ⇒ len2 x ≥ 3，设 k = len2 x - 2 ≥ 1
  have hL3 : 3 ≤ len2 x := by
    have h := len2_mono hx5
    rw [len2_val_5] at h
    omega
  let k := len2 x - 2
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  -- 在 a = 2 (2^2 = 4) 处分裂 (2*x + 1, x)
  have hsp := carryCount_split_pow2_eq 2 (2 * x + 1) x
  dsimp only at hsp
  have h4 : 2 ^ 2 = 4 := by decide
  rw [h4] at hsp
  -- 验证低位进位恰好为 2 且进位 c = 1（对 x % 4 = 1 与 x % 4 = 3 两种情况均成立！）
  have hmod4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
  have hlow : carryCount ((2 * x + 1) % 4) (x % 4) = 2 ∧
      ((2 * x + 1) % 4 + x % 4) / 4 = 1 := by
    rcases hmod4 with h1 | h3
    · have ha : (2 * x + 1) % 4 = 3 := by omega
      rw [ha, h1]
      refine ⟨?_, by decide⟩
      unfold carryCount; rw [hw_val_3, hw_eq_self_le_one 1 (by decide), hw_val_4]
    · have ha : (2 * x + 1) % 4 = 3 := by omega
      rw [ha, h3]
      refine ⟨?_, by decide⟩
      unfold carryCount; rw [hw_val_3, hw_val_6]
  rw [hlow.1, hlow.2] at hsp
  -- 高位满足 carry_double_overflow_ge_two（k = len2 x - 2 ≥ 1）
  have hp_x : 2 ^ len2 x = 4 * 2 ^ k := by
    have hs : len2 x = 2 + k := by dsimp only [k]; omega
    rw [hs, Nat.pow_add]
  have hp_x1 : 2 ^ (len2 x + 1) = 4 * 2 ^ (k + 1) := by
    have hs : len2 x + 1 = 2 + (k + 1) := by dsimp only [k]; omega
    rw [hs, Nat.pow_add]
  have hqB_lt : x / 4 < 2 ^ k := by have := hbx.2.2; rw [hp_x] at this; omega
  have hqA_lt : (2 * x + 1) / 4 < 2 ^ (k + 1) := by
    have := hbx.2.2; rw [hp_x] at this
    have hpowk : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ac_rfl
    omega
  have hqsum_ge : 2 ^ (k + 1) ≤ (2 * x + 1) / 4 + x / 4 + 1 := by
    have hsum4 : 4 * ((2 * x + 1) / 4 + x / 4 + 1) + ((2 * x + 1) % 4 + x % 4) % 4 = 3 * x + 1 := by
      have h1 : (2 * x + 1) % 4 + x % 4 = 4 * 1 + ((2 * x + 1) % 4 + x % 4) % 4 := by
        have := hlow.2; omega
      omega
    rw [hp_x1] at hovf_ge
    omega
  have hhi := carry_double_overflow_ge_two hk1 hqA_lt hqB_lt (by decide) hqsum_ge
  omega

/-- **2e. MSB-LSB 不交进位定理 II（`x ≥ 9, x ≡ 3 (mod 4)` 溢出强制 `5 ≤ κ₊(x)`）**：
    对一切 `x ≥ 9` 满足 `x % 4 = 3` 且 `ovf₂(x) = 1`，强制 **`5 ≤ carryCount (2 * x + 1) x`**！
    （在 `x = 11` 处精确取等：`11 = 1011₂`, `33 + 1 = 34`, `κ₊(11) = 5`！） -/
theorem carryCount_mod4_eq3_ovf2_ge_five {x : Nat} (hx9 : 9 ≤ x) (h4 : x % 4 = 3)
    (hovf : ovf2 x = 1) :
    5 ≤ carryCount (2 * x + 1) x := by
  have hodd : x % 2 = 1 := by omega
  have hbx := pow2_len2_bounds (by omega : 1 ≤ x)
  have hovf_ge : 2 ^ (len2 x + 1) ≤ 3 * x + 1 := (ovf2_odd_bounds_and_iff hodd).2.2.2.mp hovf
  -- x ≥ 9 ⇒ len2 x ≥ 4，设 k = len2 x - 3 ≥ 1
  have hL4 : 4 ≤ len2 x := by
    have h := len2_mono hx9
    rw [len2_val_9] at h
    omega
  let k := len2 x - 3
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  -- 在 a = 3 (2^3 = 8) 处分裂 (2*x + 1, x)
  have hsp := carryCount_split_pow2_eq 3 (2 * x + 1) x
  dsimp only at hsp
  have h8 : 2 ^ 3 = 8 := by decide
  rw [h8] at hsp
  -- x % 8 ∈ {3, 7} 两种情况下，低位进位均精确等于 3 且跨位进位 c = 1！
  have hmod8 : x % 8 = 3 ∨ x % 8 = 7 := by omega
  have hlow : carryCount ((2 * x + 1) % 8) (x % 8) = 3 ∧
      ((2 * x + 1) % 8 + x % 8) / 8 = 1 := by
    rcases hmod8 with h3 | h7
    · have ha : (2 * x + 1) % 8 = 7 := by omega
      rw [ha, h3]
      refine ⟨?_, by decide⟩
      unfold carryCount; rw [hw_val_7, hw_val_3, hw_val_10]
    · have ha : (2 * x + 1) % 8 = 7 := by omega
      rw [ha, h7]
      refine ⟨?_, by decide⟩
      unfold carryCount; rw [hw_val_7, hw_val_14]
  rw [hlow.1, hlow.2] at hsp
  have hp_x : 2 ^ len2 x = 8 * 2 ^ k := by
    have hs : len2 x = 3 + k := by dsimp only [k]; omega
    rw [hs, Nat.pow_add]
  have hp_x1 : 2 ^ (len2 x + 1) = 8 * 2 ^ (k + 1) := by
    have hs : len2 x + 1 = 3 + (k + 1) := by dsimp only [k]; omega
    rw [hs, Nat.pow_add]
  have hqB_lt : x / 8 < 2 ^ k := by have := hbx.2.2; rw [hp_x] at this; omega
  have hqA_lt : (2 * x + 1) / 8 < 2 ^ (k + 1) := by
    have := hbx.2.2; rw [hp_x] at this
    have hpowk : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ac_rfl
    omega
  have hqsum_ge : 2 ^ (k + 1) ≤ (2 * x + 1) / 8 + x / 8 + 1 := by
    have hsum8 : 8 * ((2 * x + 1) / 8 + x / 8 + 1) + ((2 * x + 1) % 8 + x % 8) % 8 = 3 * x + 1 := by
      have h1 : (2 * x + 1) % 8 + x % 8 = 8 * 1 + ((2 * x + 1) % 8 + x % 8) % 8 := by
        have := hlow.2; omega
      omega
    rw [hp_x1] at hovf_ge
    omega
  have hhi := carry_double_overflow_ge_two hk1 hqA_lt hqB_lt (by decide) hqsum_ge
  omega

/-- **2f. 统一紧进位公式（一切奇数 `x ≥ 9`）**：
    `2 + (if x % 4 = 3 then 1 else 0) + 2 * ovf₂(x) ≤ carryCount (2 * x + 1) x`！ -/
theorem carryCount_ge_tight_ge9 {x : Nat} (hx9 : 9 ≤ x) (hodd : x % 2 = 1) :
    2 + (if x % 4 = 3 then 1 else 0) + 2 * ovf2 x ≤ carryCount (2 * x + 1) x := by
  have hb := ovf2_odd_bounds_and_iff hodd
  have hovf_cases : ovf2 x = 0 ∨ ovf2 x = 1 := by have := hb.2.2.1; omega
  rcases hovf_cases with h0 | h1
  · rw [h0]
    by_cases h4 : x % 4 = 3
    · simp only [h4, ite_true]
      have := (carryCount_mod4_eq3_ge_three h4).1
      omega
    · simp only [h4, ite_false]
      have := carryCount_odd_ge_two hodd
      omega
  · rw [h1]
    by_cases h4 : x % 4 = 3
    · simp only [h4, ite_true]
      exact carryCount_mod4_eq3_ovf2_ge_five hx9 h4 h1
    · simp only [h4, ite_false]
      exact carryCount_ovf2_ge_four (by omega) hodd h1

/-- **2g. 闭合循环汉明权强下界主定理（从 Round 14 的 `1.415 S` 跃升至 `2.585 S`！）**：
    若闭合 Collatz 循环 `T^k(n) = n` 的所有奇数节点均满足 `9 ≤ x`（任何非平凡循环皆满足！），则：
    1. `2 * k + countMod4Eq3 k n ≤ orbitCarrySum k n`；
    2. `2 * k - oddCount k n + countMod4Eq3 k n ≤ orbitS2Sum k n`；
    3. 当 `n` 为奇数（或任意起点加 1）时，**`k + oddCount k n ≤ orbitS2Sum k n + 1`**！ -/
theorem cycle_all_ge9_sum_s2_strong_bound {k n : Nat} (hn : 1 ≤ n)
    (hcyc : iterT k n = n)
    (hge9 : ∀ j : Nat, j < k → iterT j n % 2 = 1 → 9 ≤ iterT j n) :
    2 * k + countMod4Eq3 k n ≤ orbitCarrySum k n ∧
      2 * k - oddCount k n + countMod4Eq3 k n ≤ orbitS2Sum k n ∧
      k + oddCount k n ≤ orbitS2Sum k n + 1 := by
  -- 对前缀 j ≤ k 归纳证 2 * oddCount j n + countMod4Eq3 j n + 2 * orbitOvf2Sum j n ≤ orbitCarrySum j n
  have hpref : ∀ j : Nat, j ≤ k →
      2 * oddCount j n + countMod4Eq3 j n + 2 * orbitOvf2Sum j n ≤ orbitCarrySum j n := by
    intro j
    induction j with
    | zero => intro _; simp [oddCount, countMod4Eq3, orbitOvf2Sum, orbitCarrySum]
    | succ j ih =>
      intro hj
      have hih := ih (by omega)
      simp only [oddCount, countMod4Eq3, orbitOvf2Sum, orbitCarrySum, parity]
      by_cases hpar : iterT j n % 2 = 1
      · simp only [hpar, ite_true]
        have hx9 := hge9 j (by omega) hpar
        have hstep := carryCount_ge_tight_ge9 hx9 hpar
        omega
      · have h0 : iterT j n % 2 = 0 := by omega
        have hn3 : ¬ (iterT j n % 4 = 3) := by omega
        simp only [h0, show ¬ (0 = 1) by decide, hn3, ite_false]
        omega
  have hk_car := hpref k (Nat.le_refl k)
  have hovf := (cycle_dual_overflow_sum_eq_k hn hcyc).1
  have hle_S := oddCount_le_steps k n
  have hcar_ge : 2 * k + countMod4Eq3 k n ≤ orbitCarrySum k n := by omega
  have hcons := cycle_carry_conservation hcyc
  have hs2_ge : 2 * k - oddCount k n + countMod4Eq3 k n ≤ orbitS2Sum k n := by omega
  have hc3 := two_mul_oddCount_le_add_mod4_eq3 k n
  exact ⟨hcar_ge, hs2_ge, by omega⟩

/-- **2h. 任意不含 `1` 的 Collatz 循环绝不可能经过 `7`**（1 行纯轨道反证，非穷举！）：
    因为 `T^11(7) = 1`，故若循环经过 `7` 则必经过 `1`（即坍缩为平凡循环）！ -/
theorem nontrivial_cycle_no_seven {n : Nat}
    (hno1 : ∀ j : Nat, iterT j n ≠ 1) :
    ∀ j : Nat, iterT j n ≠ 7 := by
  intro j h7
  have h11 : iterT 11 7 = 1 := by decide
  have hreach : iterT (j + 11) n = 1 := by
    have hadd' := iterT_add j 11 n
    rw [h7, h11] at hadd'
    exact hadd'
  exact hno1 (j + 11) hreach

-- ============================================================================
-- Section 3: 1 阶 & 2 阶循环矩精确守恒（3n+1 vs 3n-1 符号反转）与 TPlusD GCD 不变量
-- ============================================================================

/-- 沿轨道前 `k` 步所有偶数节点之和。 -/
def orbitEvenSum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => orbitEvenSum k n + (if iterT k n % 2 = 0 then iterT k n else 0)

/-- 沿轨道前 `k` 步所有奇数节点之和。 -/
def orbitOddSum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => orbitOddSum k n + (if iterT k n % 2 = 1 then iterT k n else 0)

/-- 沿轨道前 `k` 步所有偶数节点平方和。 -/
def orbitEvenSqSum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => orbitEvenSqSum k n + (if iterT k n % 2 = 0 then iterT k n * iterT k n else 0)

/-- 沿轨道前 `k` 步所有奇数节点平方和。 -/
def orbitOddSqSum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => orbitOddSqSum k n + (if iterT k n % 2 = 1 then iterT k n * iterT k n else 0)

/-- **3a. 普遍轨道与闭合循环 1 阶矩守恒定律（`3n+1`）**：
    - 轨道：`2 * T^k(n) + Σ_even = 2 * n + Σ_odd + S_k(n)`；
    - 循环（`T^k(n) = n`）：**`Σ_even = Σ_odd + S_k(n)`**（偶数节点和严格大于奇数节点和！）。 -/
theorem trajectory_moment1_conservation (k n : Nat) :
    2 * iterT k n + orbitEvenSum k n = 2 * n + orbitOddSum k n + oddCount k n := by
  induction k with
  | zero => simp [iterT, orbitEvenSum, orbitOddSum, oddCount]
  | succ k ih =>
    simp only [orbitEvenSum, orbitOddSum, oddCount, parity]
    rw [iterT_succ_right_r17]
    by_cases hpar : iterT k n % 2 = 0
    · simp only [hpar, ite_true, show ¬ (0 = 1) by decide, ite_false]
      have h2T : 2 * T (iterT k n) = iterT k n := by
        unfold T; simp only [hpar, ite_true]; omega
      omega
    · have hodd : iterT k n % 2 = 1 := by omega
      simp only [hodd, show ¬ (1 = 0) by decide, ite_false, ite_true]
      have h2T : 2 * T (iterT k n) = 3 * iterT k n + 1 := by
        unfold T; simp only [show iterT k n % 2 ≠ 0 by omega, ite_false]; omega
      omega

theorem cycle_moment1_conservation {k n : Nat} (hcyc : iterT k n = n) :
    orbitEvenSum k n = orbitOddSum k n + oddCount k n := by
  have h := trajectory_moment1_conservation k n
  rw [hcyc] at h
  omega

/-- $3n-1$ 轨道偶数/奇数节点之和。 -/
def orbitEvenSumMinus : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => orbitEvenSumMinus k n + (if iterTMinus k n % 2 = 0 then iterTMinus k n else 0)

def orbitOddSumMinus : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => orbitOddSumMinus k n + (if iterTMinus k n % 2 = 1 then iterTMinus k n else 0)

/-- **3b. $3n-1$ 试金石 1 阶矩符号反转定理**：
    在任意正整数 $3n-1$ 闭合循环上（`∀ j, 1 ≤ T_-^j(n)`），精确成立：
      **`Σ_even^{(-)} + S_k^{(-)} = Σ_odd^{(-)}`**（与 $3n+1$ 的 `+ S` 符号精确反转！）。 -/
theorem tminus_cycle_moment1_conservation {k n : Nat} (hcyc : iterTMinus k n = n)
    (hpos : ∀ j : Nat, j < k → 1 ≤ iterTMinus j n) :
    orbitEvenSumMinus k n + oddCountMinus k n = orbitOddSumMinus k n := by
  have hpref : ∀ j : Nat, j ≤ k →
      2 * iterTMinus j n + orbitEvenSumMinus j n + oddCountMinus j n =
        2 * n + orbitOddSumMinus j n := by
    intro j
    induction j with
    | zero => intro _; simp [iterTMinus, orbitEvenSumMinus, orbitOddSumMinus, oddCountMinus]
    | succ j ih =>
      intro hj
      have hih := ih (by omega)
      simp only [orbitEvenSumMinus, orbitOddSumMinus, oddCountMinus, parityMinus]
      rw [iterTMinus_succ_right]
      by_cases hpar : iterTMinus j n % 2 = 0
      · simp only [hpar, ite_true, show ¬ (0 = 1) by decide, ite_false]
        have h2T : 2 * TMinus (iterTMinus j n) = iterTMinus j n := by
          unfold TMinus; simp only [hpar, ite_true]; omega
        omega
      · have hodd : iterTMinus j n % 2 = 1 := by omega
        have hj1 := hpos j (by omega)
        simp only [hodd, show ¬ (1 = 0) by decide, ite_false, ite_true]
        have h2T : 2 * TMinus (iterTMinus j n) + 1 = 3 * iterTMinus j n := by
          unfold TMinus; simp only [show iterTMinus j n % 2 ≠ 0 by omega, ite_false]; omega
        omega
  have hk := hpref k (Nat.le_refl k)
  rw [hcyc] at hk
  omega

/-- **3c. 普遍轨道与闭合循环 2 阶矩精确守恒定律（`3n+1`）**：
    在任意闭合 $3n+1$ 循环上精确成立：
      **`3 * Σ_even² = 5 * Σ_odd² + 6 * Σ_odd + S_k(n)`**！ -/
theorem cycle_moment2_conservation {k n : Nat} (hcyc : iterT k n = n) :
    3 * orbitEvenSqSum k n =
      5 * orbitOddSqSum k n + 6 * orbitOddSum k n + oddCount k n := by
  have hpref : ∀ j : Nat,
      4 * (iterT j n * iterT j n) + 3 * orbitEvenSqSum j n =
        4 * (n * n) + 5 * orbitOddSqSum j n + 6 * orbitOddSum j n + oddCount j n := by
    intro j
    induction j with
    | zero => simp [iterT, orbitEvenSqSum, orbitOddSqSum, orbitOddSum, oddCount]
    | succ j ih =>
      simp only [orbitEvenSqSum, orbitOddSqSum, orbitOddSum, oddCount, parity]
      rw [iterT_succ_right_r17]
      let x := iterT j n
      by_cases hpar : x % 2 = 0
      · simp only [hpar, ite_true, show ¬ (0 = 1) by decide, ite_false]
        have h2T : 2 * T x = x := by
          unfold T; simp only [hpar, ite_true]; omega
        have hsq : 4 * (T x * T x) = x * x := by
          have : 4 * (T x * T x) = (2 * T x) * (2 * T x) := by ac_rfl
          rw [this, h2T]
        dsimp only [x] at hsq
        omega
      · have hodd : x % 2 = 1 := by omega
        simp only [hodd, show ¬ (1 = 0) by decide, ite_false, ite_true]
        have h2T : 2 * T x = 3 * x + 1 := by
          unfold T; simp only [show x % 2 ≠ 0 by omega, ite_false]; omega
        have hsq : 4 * (T x * T x) = 9 * (x * x) + 6 * x + 1 := by
          have h1 : 4 * (T x * T x) = (2 * T x) * (2 * T x) := by ac_rfl
          rw [h1, h2T]
          have hexp : (3 * x + 1) * (3 * x + 1) = 9 * (x * x) + 6 * x + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have h9 : 3 * x * (3 * x) = 9 * (x * x) := by ac_rfl
            have h3 : 3 * x * 1 = 3 * x := Nat.mul_one _
            have h3' : 1 * (3 * x) = 3 * x := Nat.one_mul _
            omega
          exact hexp
        dsimp only [x] at hsq
        omega
  have hk := hpref k
  rw [hcyc] at hk
  omega

/-- **3d. 广义 `3n + D` 循环 GCD 严格不变量定理**：
    对任意奇数 `D` 与任意 `TPlusD D` 循环（`iterTPlusD D k q = q`），
    `gcd(iterTPlusD D j q, D)` 沿整个循环恒为常数 `gcd(q, D)`！
    （解释 `TPlusD` 因子格分解：任何非本原循环均可整体约去常量因子 `g = gcd(q, D)` 降维至 `3n + D/g`。） -/
theorem TPlusD_cycle_gcd_invariant {D k q : Nat} (hD_odd : D % 2 = 1) (hk : 1 ≤ k)
    (hcyc : iterTPlusD D k q = q) :
    ∀ j : Nat, Nat.gcd (iterTPlusD D j q) D = Nat.gcd q D := by
  have hstep_dvd : ∀ (x d : Nat), d ∣ D → d ∣ x → d ∣ TPlusD D x := by
    intro x d hdD hdx
    have hd_odd : d % 2 = 1 := by
      rcases hdD with ⟨a, ha⟩
      by_cases h0 : d % 2 = 0
      · rcases Nat.dvd_of_mod_eq_zero h0 with ⟨b, hb⟩
        rw [hb] at ha
        have : 2 * b * a = 2 * (b * a) := by ac_rfl
        omega
      · omega
    have hcop_d2 : ∀ g : Nat, g ∣ d → g ∣ 2 → g = 1 := by
      intro g hgd hg2
      have hle : g ≤ 2 := Nat.le_of_dvd (by decide) hg2
      have hg0 : g ≠ 0 := by intro h; subst h; rcases hg2 with ⟨a, ha⟩; omega
      have hg2' : g ≠ 2 := by intro h; subst h; rcases hgd with ⟨a, ha⟩; omega
      omega
    have h2T_dvd : d ∣ 2 * TPlusD D x := by
      by_cases hpar : x % 2 = 0
      · have h2T : 2 * TPlusD D x = x := by
          unfold TPlusD; simp only [hpar, ite_true]; omega
        rw [h2T]; exact hdx
      · have h2T : 2 * TPlusD D x = 3 * x + D := by
          unfold TPlusD; simp only [hpar, ite_false]; omega
        rw [h2T]
        exact Nat.dvd_add (Nat.dvd_trans hdx ⟨3, Nat.mul_comm _ _⟩) hdD
    exact euclid_coprime_dvd hcop_d2 h2T_dvd
  have hmono : ∀ (m x : Nat), Nat.gcd x D ∣ Nat.gcd (iterTPlusD D m x) D := by
    intro m
    induction m with
    | zero => intro x; exact Nat.dvd_refl _
    | succ m ih =>
      intro x
      rw [iterTPlusD_succ_right]
      have h1 := ih x
      have hdD : Nat.gcd x D ∣ D := Nat.gcd_dvd_right x D
      have hdx : Nat.gcd x D ∣ iterTPlusD D m x :=
        Nat.dvd_trans h1 (Nat.gcd_dvd_left _ _)
      exact Nat.dvd_gcd (hstep_dvd _ _ hdD hdx) hdD
  have hadd : ∀ (a b x : Nat), iterTPlusD D (a + b) x = iterTPlusD D b (iterTPlusD D a x) := by
    intro a b
    induction b with
    | zero => intro x; simp [iterTPlusD]
    | succ b ih =>
      intro x
      rw [← Nat.add_assoc, iterTPlusD_succ_right, iterTPlusD_succ_right, ih x]
  have hmul_cyc : ∀ m : Nat, iterTPlusD D (m * k) q = q := by
    intro m
    induction m with
    | zero => simp [iterTPlusD]
    | succ m ih =>
      rw [Nat.add_mul, Nat.one_mul, hadd, ih, hcyc]
  intro j
  let m := j / k + 1
  have hle_mk : j ≤ m * k := by
    dsimp only [m]
    rw [Nat.add_mul, Nat.one_mul]
    have hdm := Nat.div_add_mod j k
    have hlt := Nat.mod_lt j (by omega : 0 < k)
    rw [Nat.mul_comm] at hdm
    omega
  let rem := m * k - j
  have hback : iterTPlusD D rem (iterTPlusD D j q) = q := by
    rw [← hadd, show j + rem = m * k by dsimp only [rem]; omega, hmul_cyc m]
  have hdvd_back : Nat.gcd (iterTPlusD D j q) D ∣ Nat.gcd q D := by
    have h := hmono rem (iterTPlusD D j q)
    rwa [hback] at h
  exact Nat.dvd_antisymm hdvd_back (hmono j q)

-- ============================================================================
-- Section 4: `c = x₀` 精确热冷波浪和平衡恒等式
-- ============================================================================

/-- **4a. 闭合循环在 `c = x₀` 处的精确热冷波浪和平衡主恒等式**：
    对任意闭合 $m$-块循环 `b0 :: bs`，精确成立：
      `waveHot (blockX b0) (b0 :: bs) = waveCold (blockX b0) (b0 :: bs)`！ -/
theorem waveHot_eq_waveCold_at_x0 (b0 : Block) (bs : List Block)
    (hu0 : 1 ≤ b0.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    waveHot (blockX b0) (b0 :: bs) = waveCold (blockX b0) (b0 :: bs) := by
  have heq : 2 ^ sumRE (b0 :: bs) * blockX b0 =
      3 ^ sumR (b0 :: bs) * blockX b0 + waveSum (b0 :: bs) := by
    unfold blockX; exact m_block_wave_sum_cycle_eq b0 bs hu0 hcyc
  have htele := waveSum_c_shifted_telescoping (blockX b0) (b0 :: bs)
  have hc1 : blockX b0 * 3 ^ sumR (b0 :: bs) = 3 ^ sumR (b0 :: bs) * blockX b0 := Nat.mul_comm _ _
  have hc2 : blockX b0 * 2 ^ sumRE (b0 :: bs) = 2 ^ sumRE (b0 :: bs) * blockX b0 := Nat.mul_comm _ _
  omega

end CollatzResearch
