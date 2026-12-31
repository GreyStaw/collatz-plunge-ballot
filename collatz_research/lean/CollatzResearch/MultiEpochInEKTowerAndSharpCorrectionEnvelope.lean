import CollatzResearch.OrbitMinimumStrictEscapeAndZeroRhinPrefixForcing
import CollatzResearch.MultiEpochInEKAndDualBaseGapUncertainty
import CollatzResearch.AntipodalAndCyclotomicObstruction

/-!
# Round 33 (Part II)：通用双侧校正和精确夹逼、`2^{S_k}` 后偶步配额指数收窄、`(8/5)^m` 纪元天花板与 `+46%` 线性多纪元 2-adic 截断塔

本模块在 Round 31–32 基础上，严格遵循**非枚举、零乞题、零 `PolyMinEKGrowth`**原则，
对 Half I（发散轨道）与大统一 `IsOrbitMinimum` 建立三组核心结构主定理：

1. **通用双侧校正和精确夹逼与 `(3/2)^k` / 后偶步配额指数收窄包络（100% 无条件！）**：
   - `correctionTerm_exact_sandwich`：对**一切** `k, n : Nat` 无条件成立精确双侧紧界：
     **`3 ^ oddCount k n - 2 ^ oddCount k n ≤ correctionTerm k n ≤ 2 ^ (k - oddCount k n) * (3 ^ oddCount k n - 2 ^ oddCount k n)`**
     （两头均被极端游程精确取等！），且当 `n % 2 = 1 ∧ 1 ≤ k` 时必有 `correctionTerm k n % 2 = 1`；
   - `iterT_sharp_pow32_envelope`：对一切 `1 ≤ n, k : Nat` 成立双向轨道包络
     `3 ^ S_k * (n + 1) ≤ 2 ^ k * iterT k n + 2 ^ S_k`、
     `2 ^ k * (iterT k n + 1) ≤ 3 ^ S_k * (n + 2 ^ (k - S_k))`、
     `2 ^ k * (iterT k n + 1) ≤ 3 ^ k * (n + 1)` 与 **40% 锐化的位长天花板 `5 * len2 (iterT k n) ≤ 5 * len2 n + 3 * k + 4`**；
   - `iterT_post_even_quota_exponential_drop`：一旦轨道累积了至少 `len2 n` 次偶数步（`len2 n ≤ k - oddCount k n`），
     轨道上界立刻较 Module 44 的 `x_k < 3^{S_k}` **指数收窄 `2^{S_k - 1}` 倍**：
     **`2 ^ oddCount k n * (iterT k n + 1) ≤ 2 * 3 ^ oddCount k n`** 且 **`5 * len2 (iterT k n) ≤ 3 * oddCount k n + 9`**（零 `len2 n` 依赖！）；
   - `cycle_sharp_global_upper_bound`：任意闭合循环 `iterT k n = n`（`1 ≤ S`）同步满足精确双侧全局围栏
     `3 ^ S - 2 ^ S ≤ (2 ^ k - 3 ^ S) * n ≤ 2 ^ (k - S) * (3 ^ S - 2 ^ S)`。

2. **精确 `(8/5)^m` 迭代因果锥纪元天花板（100% 无条件）与显式 Rhin `+46%` 线性多纪元抬升**：
   - `epochStep_sharp_pow85_ceiling`：将 Module 44 的 `2^m` 纪元时间天花板精确收紧至逼近理论极限 `log₂ 3 ≈ 1.585` 的 `8/5 = 1.600`：
     `5 ^ m * (epochStep (epochNode m n₀) + 2) ≤ 8 ^ m * (epochStep n₀ + 2)` 且
     **`3 * 5 ^ m * epochTotalTime m n₀ ≤ 5 * (8 ^ m - 5 ^ m) * (epochStep n₀ + 2)`**（零加性漂移！）；
   - `orbit_minimum_sharp_19_13_linear_epochs_inEK_of_log23`（显式单侧 Rhin 1987、零 `PolyMinEKGrowth`）：
     借助 `8 ^ 19 ≤ 2 ^ 13 * 5 ^ 19`，把 `InEK` 内保证容纳的完整因果锥纪元数由 `L₂ / (A + 2)`（`L₂ / 16`）
     直接抬升 **`+46.15%`** 至 **`m := 19 * len2 n₀ / (13 * (A + 2))`**（`A = 14 ⇒ ⌊19 * L₂ / 208⌋ ≈ L₂ / 10.95`）！

3. **多纪元 `InEK` 2-adic 截断唯一重构塔与跨纪元精确 1-上循环递推（100% 无条件 + 显式双侧 Rhin 大统一）**：
   - `epoch_cocycle_recursion_and_truncation_tower`（100% 无条件）：
     沿任意落入 `InEK (epochTotalTime m n₀) n₀` 的 `m` 个纪元，精确建立跨纪元 `(S, C)` 1-上循环递推、
     `j ≥ 2` 处 **`n₀ < 2 ^ epochTotalTime j n₀`**（即 `n₀` 本身作为 `< 2^{K_j}` 整数被 `(S_{K_j}, C_{K_j})` **全局唯一确定**！）
     以及每一纪元节点上的精确双侧 `(3/2)` 包络与奇校验和锁；
   - `orbit_minimum_sharp_19_13_tower_grand_master_of_log23`（显式双侧 Rhin 1987 旗舰大统一）：
     将 **`+46%` 抬升的 `m = 19 * L₂ / (13 * (A + 2))` 个 `InEK` 纪元**、**2-adic 截断唯一原像塔**、
     **跨纪元 1-上循环递推**、**双侧校正和/后偶步配额指数收窄**、**`m + 3` 非溢出 2D 三进制进位超额**、
     **纯 `k` 模 27 与跨进制主下界**以及 **Stewart 第二位零隙不确定性**融为同一无损大统一定理！
-/

namespace CollatzResearch

/-! ## 第一节：通用双侧校正和精确夹逼与 `(3/2)^k` / 后偶步配额指数收窄包络 -/

private theorem oddCount_le_k_r33 : ∀ k n : Nat, oddCount k n ≤ k := by
  intro k
  induction k with
  | zero => intro _; simp [oddCount]
  | succ k ih =>
    intro n
    simp only [oddCount]
    have hrec := ih n
    have hp : parity k n ≤ 1 := by unfold parity; omega
    omega

private theorem pow2_le_pow3_r33 : ∀ s : Nat, 2 ^ s ≤ 3 ^ s :=
  fun s => Nat.pow_le_pow_left (by decide : 2 ≤ 3) s

/-- **1a. 通用双侧校正和精确夹逼与奇起点奇偶性定理（100% 无条件，对一切 `k, n`！）**：
    对任意 `k, n : Nat` 无条件成立：
    1. **精确下界**：`3 ^ oddCount k n - 2 ^ oddCount k n ≤ correctionTerm k n`；
    2. **精确上界**：`correctionTerm k n ≤ 2 ^ (k - oddCount k n) * (3 ^ oddCount k n - 2 ^ oddCount k n)`；
    3. **奇起点校验和奇性**：`n % 2 = 1 → 1 ≤ k → correctionTerm k n % 2 = 1`！ -/
theorem correctionTerm_exact_sandwich (k n : Nat) :
    3 ^ oddCount k n - 2 ^ oddCount k n ≤ correctionTerm k n ∧
    correctionTerm k n ≤ 2 ^ (k - oddCount k n) * (3 ^ oddCount k n - 2 ^ oddCount k n) ∧
    (n % 2 = 1 → 1 ≤ k → correctionTerm k n % 2 = 1) := by
  induction k with
  | zero =>
    simp [oddCount, correctionTerm]
  | succ k ih =>
    rcases ih with ⟨hlo, hhi, hodd_ih⟩
    have hSk : oddCount k n ≤ k := oddCount_le_k_r33 k n
    have h2le3 : 2 ^ oddCount k n ≤ 3 ^ oddCount k n := pow2_le_pow3_r33 (oddCount k n)
    simp only [oddCount, correctionTerm]
    by_cases hp0 : parity k n = 0
    · simp only [hp0, Nat.add_zero, ↓reduceIte]
      have hsub : k + 1 - oddCount k n = (k - oddCount k n) + 1 := by omega
      have hhi' : correctionTerm k n ≤
          2 ^ (k + 1 - oddCount k n) * (3 ^ oddCount k n - 2 ^ oddCount k n) := by
        rw [hsub, Nat.pow_succ]
        have h2pos : 2 ^ (k - oddCount k n) ≤ 2 ^ (k - oddCount k n) * 2 := by omega
        exact Nat.le_trans hhi (Nat.mul_le_mul_right _ h2pos)
      refine ⟨hlo, hhi', fun hn1 _ => ?_⟩
      cases k with
      | zero =>
        unfold parity at hp0
        simp [iterT] at hp0
        omega
      | succ k' =>
        exact hodd_ih hn1 (by omega)
    · have hp1 : parity k n = 1 := by unfold parity at hp0 ⊢; omega
      simp only [hp1, Nat.one_ne_zero, ↓reduceIte]
      have hsub : k + 1 - (oddCount k n + 1) = k - oddCount k n := by omega
      have h2Sk : 2 ^ oddCount k n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hSk
      have hlo' : 3 ^ (oddCount k n + 1) - 2 ^ (oddCount k n + 1) ≤
          3 * correctionTerm k n + 2 ^ k := by
        have h3mul : 3 * (3 ^ oddCount k n - 2 ^ oddCount k n) ≤ 3 * correctionTerm k n :=
          Nat.mul_le_mul_left 3 hlo
        rw [Nat.mul_sub_left_distrib] at h3mul
        have h3s : 3 * 3 ^ oddCount k n = 3 ^ (oddCount k n + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have h2s : 2 ^ (oddCount k n + 1) = 2 * 2 ^ oddCount k n := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have h32 : 3 * 2 ^ oddCount k n ≤ 3 * 3 ^ oddCount k n := Nat.mul_le_mul_left 3 h2le3
        omega
      have hhi' : 3 * correctionTerm k n + 2 ^ k ≤
          2 ^ (k + 1 - (oddCount k n + 1)) * (3 ^ (oddCount k n + 1) - 2 ^ (oddCount k n + 1)) := by
        rw [hsub]
        have h3mul : 3 * correctionTerm k n ≤
            3 * (2 ^ (k - oddCount k n) * (3 ^ oddCount k n - 2 ^ oddCount k n)) :=
          Nat.mul_le_mul_left 3 hhi
        have h2k_split : 2 ^ k = 2 ^ (k - oddCount k n) * 2 ^ oddCount k n := by
          rw [← Nat.pow_add 2]; congr 1; omega
        have hfact : 3 * (2 ^ (k - oddCount k n) * (3 ^ oddCount k n - 2 ^ oddCount k n)) + 2 ^ k =
            2 ^ (k - oddCount k n) * (3 ^ (oddCount k n + 1) - 2 ^ (oddCount k n + 1)) := by
          rw [h2k_split]
          have h1 : 3 * (2 ^ (k - oddCount k n) * (3 ^ oddCount k n - 2 ^ oddCount k n)) =
              2 ^ (k - oddCount k n) * (3 * (3 ^ oddCount k n - 2 ^ oddCount k n)) := by ac_rfl
          rw [h1, ← Nat.mul_add]
          congr 1
          rw [Nat.mul_sub_left_distrib]
          have h3s : 3 * 3 ^ oddCount k n = 3 ^ (oddCount k n + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          have h2s : 2 ^ (oddCount k n + 1) = 2 * 2 ^ oddCount k n := by
            rw [Nat.pow_succ, Nat.mul_comm]
          have h32 : 3 * 2 ^ oddCount k n ≤ 3 * 3 ^ oddCount k n := Nat.mul_le_mul_left 3 h2le3
          omega
        omega
      refine ⟨hlo', hhi', fun hn1 _ => ?_⟩
      cases k with
      | zero =>
        simp [correctionTerm]
      | succ k' =>
        have hc_odd := hodd_ih hn1 (by omega)
        have h2ev : 2 ^ (k' + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
        omega

private theorem pow5_len2_bound_r33 {x y k : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : 2 ^ k * (y + 1) ≤ 3 ^ k * (x + 1)) :
    5 * len2 y ≤ 5 * len2 x + 3 * k + 4 := by
  have hy_lo : 2 ^ (len2 y - 1) ≤ y := (pow2_len2_bounds hy).2.1
  have hx_hi : x + 1 ≤ 2 ^ len2 x := (pow2_len2_bounds hx).2.2
  have h1 : 2 ^ k * 2 ^ (len2 y - 1) < 2 ^ k * (y + 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
  have h2 : 3 ^ k * (x + 1) ≤ 3 ^ k * 2 ^ len2 x := Nat.mul_le_mul_left _ hx_hi
  have hlt : 2 ^ (k + (len2 y - 1)) < 3 ^ k * 2 ^ len2 x := by
    rw [Nat.pow_add 2]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h) h2
  have hpow5 : ∀ m u v : Nat, 1 ≤ m → u < v → u ^ m < v ^ m := by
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
  have hp5 := hpow5 5 _ _ (by decide) hlt
  rw [← Nat.pow_mul 2, Nat.mul_pow, ← Nat.pow_mul 3, ← Nat.pow_mul 2] at hp5
  have h35 : 3 ^ (k * 5) ≤ 2 ^ (8 * k) := by
    have hb : (3 ^ 5) ^ k ≤ (2 ^ 8) ^ k := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) k
    rw [← Nat.pow_mul 3 5 k, ← Nat.pow_mul 2 8 k, Nat.mul_comm 5 k] at hb
    exact hb
  have hlt2 : 2 ^ ((k + (len2 y - 1)) * 5) < 2 ^ (8 * k + len2 x * 5) := by
    rw [Nat.pow_add 2]
    exact Nat.lt_of_lt_of_le hp5 (Nat.mul_le_mul_right _ h35)
  have hexp_lt : (k + (len2 y - 1)) * 5 < 8 * k + len2 x * 5 := by
    rcases Nat.lt_or_ge ((k + (len2 y - 1)) * 5) (8 * k + len2 x * 5) with hok | hge
    · exact hok
    · exfalso
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
      omega
  have hy_len1 : 1 ≤ len2 y := (pow2_len2_bounds hy).1
  omega

/-- **1b. 通用精确 `(3/2)^k` 双向轨道包络与 `40%` 锐化位长天花板（100% 无条件！）**：
    对一切 `k : Nat` 与 `1 ≤ n`，无条件成立：
    1. **精确下界**：`3 ^ oddCount k n * (n + 1) ≤ 2 ^ k * iterT k n + 2 ^ oddCount k n`；
    2. **精确偶步分离上界**：`2 ^ k * (iterT k n + 1) ≤ 3 ^ oddCount k n * (n + 2 ^ (k - oddCount k n))`；
    3. **精确 `(3/2)^k` 全局天花板**：`2 ^ k * (iterT k n + 1) ≤ 3 ^ k * (n + 1)`；
    4. **锐化位长天花板**：**`5 * len2 (iterT k n) ≤ 5 * len2 n + 3 * k + 4`**（较 Module 44 的 `len2 n + k` 紧缩 `40%`！）！ -/
theorem iterT_sharp_pow32_envelope (k : Nat) {n : Nat} (hn : 1 ≤ n) :
    3 ^ oddCount k n * (n + 1) ≤ 2 ^ k * iterT k n + 2 ^ oddCount k n ∧
    2 ^ k * (iterT k n + 1) ≤ 3 ^ oddCount k n * (n + 2 ^ (k - oddCount k n)) ∧
    2 ^ k * (iterT k n + 1) ≤ 3 ^ k * (n + 1) ∧
    5 * len2 (iterT k n) ≤ 5 * len2 n + 3 * k + 4 := by
  have htr := trajectory_identity k n
  have hsand := correctionTerm_exact_sandwich k n
  have hSk := oddCount_le_k_r33 k n
  have h2le3 := pow2_le_pow3_r33 (oddCount k n)
  have hlo : 3 ^ oddCount k n * (n + 1) ≤ 2 ^ k * iterT k n + 2 ^ oddCount k n := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hhi_sep : 2 ^ k * (iterT k n + 1) ≤ 3 ^ oddCount k n * (n + 2 ^ (k - oddCount k n)) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
    have h2k_split : 2 ^ (k - oddCount k n) * 2 ^ oddCount k n = 2 ^ k := by
      rw [← Nat.pow_add 2]; congr 1; omega
    have hsub : 2 ^ (k - oddCount k n) * (3 ^ oddCount k n - 2 ^ oddCount k n) + 2 ^ k =
        3 ^ oddCount k n * 2 ^ (k - oddCount k n) := by
      rw [Nat.mul_sub_left_distrib, h2k_split]
      have hle : 2 ^ k ≤ 2 ^ (k - oddCount k n) * 3 ^ oddCount k n := by
        rw [← h2k_split]
        exact Nat.mul_le_mul_left _ h2le3
      have hcomm : 2 ^ (k - oddCount k n) * 3 ^ oddCount k n =
          3 ^ oddCount k n * 2 ^ (k - oddCount k n) := Nat.mul_comm _ _
      omega
    omega
  have hhi_32 : 2 ^ k * (iterT k n + 1) ≤ 3 ^ k * (n + 1) := by
    have h3_split : 3 ^ k = 3 ^ oddCount k n * 3 ^ (k - oddCount k n) := by
      rw [← Nat.pow_add 3]; congr 1; omega
    have h2le3_e : 2 ^ (k - oddCount k n) ≤ 3 ^ (k - oddCount k n) :=
      pow2_le_pow3_r33 (k - oddCount k n)
    have h3e_pos : 1 ≤ 3 ^ (k - oddCount k n) := Nat.pow_pos (by decide)
    have h1 : n + 2 ^ (k - oddCount k n) ≤ 3 ^ (k - oddCount k n) * (n + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have hn_le : n ≤ 3 ^ (k - oddCount k n) * n := Nat.le_mul_of_pos_left n h3e_pos
      omega
    have h2 := Nat.mul_le_mul_left (3 ^ oddCount k n) h1
    rw [← Nat.mul_assoc, ← h3_split] at h2
    exact Nat.le_trans hhi_sep h2
  have hlen := pow5_len2_bound_r33 hn (iterT_pos k hn) hhi_32
  exact ⟨hlo, hhi_sep, hhi_32, hlen⟩

/-- **1c. 后偶步配额指数收窄定理（100% 无条件，较 Module 44 紧缩 `2^{S_k - 1}` 倍！）**：
    对一切 `1 ≤ n` 与 `k : Nat`，只要轨道已累积至少 `len2 n` 次偶数步（`len2 n ≤ k - oddCount k n`），
    无条件立即成立：
    1. **指数收窄上界**：**`2 ^ oddCount k n * (iterT k n + 1) ≤ 2 * 3 ^ oddCount k n`**；
    2. **零起点位长天花板**：**`5 * len2 (iterT k n) ≤ 3 * oddCount k n + 9`**！ -/
theorem iterT_post_even_quota_exponential_drop {k n : Nat} (hn : 1 ≤ n)
    (heven : len2 n ≤ k - oddCount k n) :
    2 ^ oddCount k n * (iterT k n + 1) ≤ 2 * 3 ^ oddCount k n ∧
    5 * len2 (iterT k n) ≤ 3 * oddCount k n + 9 := by
  have hsep := (iterT_sharp_pow32_envelope k hn).2.1
  have hSk := oddCount_le_k_r33 k n
  have hn_lt : n < 2 ^ (k - oddCount k n) :=
    Nat.lt_of_lt_of_le (pow2_len2_bounds hn).2.2 (Nat.pow_le_pow_right (by decide : 0 < 2) heven)
  have h2k_split : 2 ^ k = 2 ^ (k - oddCount k n) * 2 ^ oddCount k n := by
    rw [← Nat.pow_add 2]; congr 1; omega
  have h1 : 2 ^ (k - oddCount k n) * (2 ^ oddCount k n * (iterT k n + 1)) ≤
      2 ^ (k - oddCount k n) * (2 * 3 ^ oddCount k n) := by
    have hL : 2 ^ (k - oddCount k n) * (2 ^ oddCount k n * (iterT k n + 1)) =
        2 ^ k * (iterT k n + 1) := by rw [← Nat.mul_assoc, ← h2k_split]
    have hR : 2 ^ (k - oddCount k n) * (2 * 3 ^ oddCount k n) =
        3 ^ oddCount k n * (2 * 2 ^ (k - oddCount k n)) := by ac_rfl
    rw [hL, hR]
    exact Nat.le_trans hsep (Nat.mul_le_mul_left _ (by omega))
  have hdrop : 2 ^ oddCount k n * (iterT k n + 1) ≤ 2 * 3 ^ oddCount k n :=
    Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))
  have hlen : 5 * len2 (iterT k n) ≤ 3 * oddCount k n + 9 := by
    have hy_pos : 1 ≤ iterT k n := iterT_pos k hn
    have hy_lo : 2 ^ (len2 (iterT k n) - 1) ≤ iterT k n := (pow2_len2_bounds hy_pos).2.1
    have hlt : 2 ^ (oddCount k n + (len2 (iterT k n) - 1)) < 2 * 3 ^ oddCount k n := by
      rw [Nat.pow_add 2]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))) hdrop
    have hpow5 : ∀ m u v : Nat, 1 ≤ m → u < v → u ^ m < v ^ m := by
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
    have hp5 := hpow5 5 _ _ (by decide) hlt
    rw [← Nat.pow_mul 2, Nat.mul_pow, ← Nat.pow_mul 3] at hp5
    have h35 : 3 ^ (oddCount k n * 5) ≤ 2 ^ (8 * oddCount k n) := by
      have hb : (3 ^ 5) ^ oddCount k n ≤ (2 ^ 8) ^ oddCount k n :=
        Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) (oddCount k n)
      rw [← Nat.pow_mul 3 5, ← Nat.pow_mul 2 8, Nat.mul_comm 5] at hb
      exact hb
    have hlt2 : 2 ^ ((oddCount k n + (len2 (iterT k n) - 1)) * 5) < 2 ^ (5 + 8 * oddCount k n) := by
      rw [Nat.pow_add 2]
      exact Nat.lt_of_lt_of_le hp5 (Nat.mul_le_mul_left (2 ^ 5) h35)
    have hexp_lt : (oddCount k n + (len2 (iterT k n) - 1)) * 5 < 5 + 8 * oddCount k n := by
      rcases Nat.lt_or_ge ((oddCount k n + (len2 (iterT k n) - 1)) * 5) (5 + 8 * oddCount k n) with hok | hge
      · exact hok
      · exfalso
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
        omega
    have hy_len1 : 1 ≤ len2 (iterT k n) := (pow2_len2_bounds hy_pos).1
    omega
  exact ⟨hdrop, hlen⟩

/-- **1d. 闭合循环精确双侧全局围栏定理（100% 无条件！）**：
    对一切闭合循环 `iterT k n = n`（`1 ≤ oddCount k n`），无条件成立：
      **`3 ^ S - 2 ^ S ≤ (2 ^ k - 3 ^ S) * n ≤ 2 ^ (k - S) * (3 ^ S - 2 ^ S)`**！ -/
theorem cycle_sharp_global_upper_bound {k n : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n) :
    3 ^ oddCount k n < 2 ^ k ∧
    3 ^ oddCount k n - 2 ^ oddCount k n ≤ (2 ^ k - 3 ^ oddCount k n) * n ∧
    (2 ^ k - 3 ^ oddCount k n) * n ≤
      2 ^ (k - oddCount k n) * (3 ^ oddCount k n - 2 ^ oddCount k n) := by
  have htr := trajectory_identity k n
  rw [hcyc] at htr
  have hsand := correctionTerm_exact_sandwich k n
  have h3gt2 : 2 ^ oddCount k n < 3 ^ oddCount k n := by
    have hpow : ∀ m : Nat, 1 ≤ m → 2 ^ m < 3 ^ m := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro _
        cases m with
        | zero => decide
        | succ m' =>
          have hr := ih (by omega)
          rw [Nat.pow_succ 2, Nat.pow_succ 3]
          omega
    exact hpow (oddCount k n) hS
  have hC_pos : 1 ≤ correctionTerm k n := by omega
  have h3lt2k : 3 ^ oddCount k n < 2 ^ k := by
    rcases Nat.lt_or_ge (3 ^ oddCount k n) (2 ^ k) with hok | hbad
    · exact hok
    · exfalso
      have hmul := Nat.mul_le_mul_right n hbad
      omega
  have heq : (2 ^ k - 3 ^ oddCount k n) * n = correctionTerm k n := by
    rw [Nat.mul_sub_right_distrib]; omega
  rw [heq]
  exact ⟨h3lt2k, hsand.1, hsand.2.1⟩

/-! ## 第二节：精确 `(8/5)^m` 迭代因果锥纪元天花板与显式 Rhin `+46%` 多纪元抬升 -/

/-- **2a. 精确 `(8/5)^m` 迭代因果锥纪元几何天花板主定理（100% 无条件、零加性漂移！）**：
    对一切 `m : Nat` 与 `1 ≤ n₀`，将 Module 44 的 `2^m` 纪元天花板精确压低至 `8/5 = 1.6`：
    1. `5 * (epochStep (epochNode (m + 1) n₀) + 2) ≤ 8 * (epochStep (epochNode m n₀) + 2)`；
    2. `5 ^ m * (epochStep (epochNode m n₀) + 2) ≤ 8 ^ m * (epochStep n₀ + 2)`；
    3. **`3 * 5 ^ m * epochTotalTime m n₀ ≤ 5 * (8 ^ m - 5 ^ m) * (epochStep n₀ + 2)`**！ -/
theorem epochStep_sharp_pow85_ceiling (m : Nat) {n₀ : Nat} (hn₀ : 1 ≤ n₀) :
    5 * (epochStep (epochNode (m + 1) n₀) + 2) ≤ 8 * (epochStep (epochNode m n₀) + 2) ∧
    5 ^ m * (epochStep (epochNode m n₀) + 2) ≤ 8 ^ m * (epochStep n₀ + 2) ∧
    3 * 5 ^ m * epochTotalTime m n₀ ≤ 5 * (8 ^ m - 5 ^ m) * (epochStep n₀ + 2) := by
  have hstep_one : ∀ j : Nat,
      5 * (epochStep (epochNode (j + 1) n₀) + 2) ≤ 8 * (epochStep (epochNode j n₀) + 2) := by
    intro j
    have hxj : 1 ≤ epochNode j n₀ := by rw [epochNode_eq_iterT]; exact iterT_pos _ hn₀
    have hlen_j : 1 ≤ len2 (epochNode j n₀) := (pow2_len2_bounds hxj).1
    have hnext_pos : 1 ≤ epochNode (j + 1) n₀ := by rw [epochNode_eq_iterT]; exact iterT_pos _ hn₀
    have hlen_next : 1 ≤ len2 (epochNode (j + 1) n₀) := (pow2_len2_bounds hnext_pos).1
    have h5 := (iterT_sharp_pow32_envelope (epochStep (epochNode j n₀)) hxj).2.2.2
    change 5 * len2 (epochNode (j + 1) n₀) ≤
        5 * len2 (epochNode j n₀) + 3 * epochStep (epochNode j n₀) + 4 at h5
    unfold epochStep at h5 ⊢
    omega
  have hind : ∀ t : Nat,
      5 ^ t * (epochStep (epochNode t n₀) + 2) ≤ 8 ^ t * (epochStep n₀ + 2) ∧
      3 * 5 ^ t * epochTotalTime t n₀ ≤ 5 * (8 ^ t - 5 ^ t) * (epochStep n₀ + 2) := by
    intro t
    induction t with
    | zero =>
      simp [epochNode, epochTotalTime]
    | succ t ih =>
      have hs := hstep_one t
      have hpow_step : 5 ^ (t + 1) * (epochStep (epochNode (t + 1) n₀) + 2) ≤
          8 ^ (t + 1) * (epochStep n₀ + 2) := by
        have h1 := Nat.mul_le_mul_left (5 ^ t) hs
        have h2 := Nat.mul_le_mul_left 8 ih.1
        have hL : 5 ^ t * (5 * (epochStep (epochNode (t + 1) n₀) + 2)) =
            5 ^ (t + 1) * (epochStep (epochNode (t + 1) n₀) + 2) := by
          rw [Nat.pow_succ]; ac_rfl
        have hM : 5 ^ t * (8 * (epochStep (epochNode t n₀) + 2)) =
            8 * (5 ^ t * (epochStep (epochNode t n₀) + 2)) := by ac_rfl
        have hR : 8 * (8 ^ t * (epochStep n₀ + 2)) =
            8 ^ (t + 1) * (epochStep n₀ + 2) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [hL, hM] at h1
        rw [hR] at h2
        exact Nat.le_trans h1 h2
      have hpow_tot : 3 * 5 ^ (t + 1) * epochTotalTime (t + 1) n₀ ≤
          5 * (8 ^ (t + 1) - 5 ^ (t + 1)) * (epochStep n₀ + 2) := by
        simp only [epochTotalTime]
        have h58 : 5 ^ t ≤ 8 ^ t := Nat.pow_le_pow_left (by decide : 5 ≤ 8) t
        have h1 : 3 * 5 ^ (t + 1) * epochTotalTime t n₀ ≤
            25 * (8 ^ t - 5 ^ t) * (epochStep n₀ + 2) := by
          have hm := Nat.mul_le_mul_left 5 ih.2
          have hL : 5 * (3 * 5 ^ t * epochTotalTime t n₀) =
              3 * 5 ^ (t + 1) * epochTotalTime t n₀ := by
            rw [Nat.pow_succ]; ac_rfl
          have h25 : (25 : Nat) = 5 * 5 := by decide
          have hR : 5 * (5 * (8 ^ t - 5 ^ t) * (epochStep n₀ + 2)) =
              25 * (8 ^ t - 5 ^ t) * (epochStep n₀ + 2) := by rw [h25]; ac_rfl
          rwa [hL, hR] at hm
        have h2 : 3 * 5 ^ (t + 1) * epochStep (epochNode t n₀) ≤
            15 * 8 ^ t * (epochStep n₀ + 2) := by
          have hle_u : epochStep (epochNode t n₀) ≤ epochStep (epochNode t n₀) + 2 := by omega
          have hm1 : 3 * 5 ^ (t + 1) * epochStep (epochNode t n₀) ≤
              15 * (5 ^ t * (epochStep (epochNode t n₀) + 2)) := by
            have ha : 3 * 5 ^ (t + 1) * epochStep (epochNode t n₀) =
                15 * (5 ^ t * epochStep (epochNode t n₀)) := by
              rw [Nat.pow_succ]
              have h15 : (15 : Nat) = 3 * 5 := by decide
              rw [h15]; ac_rfl
            rw [ha]
            exact Nat.mul_le_mul_left 15 (Nat.mul_le_mul_left (5 ^ t) hle_u)
          have hm2 := Nat.mul_le_mul_left 15 ih.1
          have hR : 15 * (8 ^ t * (epochStep n₀ + 2)) = 15 * 8 ^ t * (epochStep n₀ + 2) := by ac_rfl
          rw [hR] at hm2
          exact Nat.le_trans hm1 hm2
        have hsum_coeff : 25 * (8 ^ t - 5 ^ t) + 15 * 8 ^ t = 5 * (8 ^ (t + 1) - 5 ^ (t + 1)) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.pow_succ 8 t, Nat.pow_succ 5 t]
          have h25le : 25 * 5 ^ t ≤ 25 * 8 ^ t := Nat.mul_le_mul_left 25 h58
          have h5le : 5 * (5 ^ t * 5) ≤ 5 * (8 ^ t * 8) := by
            have : 5 ^ t * 5 ≤ 8 ^ t * 8 := Nat.mul_le_mul h58 (by decide)
            exact Nat.mul_le_mul_left 5 this
          omega
        rw [Nat.mul_add]
        have hcomb := Nat.add_le_add h1 h2
        rw [← Nat.add_mul, hsum_coeff] at hcomb
        exact hcomb
      exact ⟨hpow_step, hpow_tot⟩
  exact ⟨hstep_one m, (hind m).1, (hind m).2⟩

private theorem epochTotalTime_pow19_bound_r33 (m : Nat) {n₀ : Nat} (hn₀ : 1 ≤ n₀) :
    (epochTotalTime m n₀) ^ 19 ≤ 4 ^ 19 * 2 ^ (13 * m) * (len2 n₀) ^ 19 := by
  have hL1 : 1 ≤ len2 n₀ := (pow2_len2_bounds hn₀).1
  have hceil := (epochStep_sharp_pow85_ceiling m hn₀).2.2
  have h5_le : 5 ^ m * epochTotalTime m n₀ ≤ 4 * 8 ^ m * len2 n₀ := by
    have hsub : 8 ^ m - 5 ^ m ≤ 8 ^ m := Nat.sub_le _ _
    have hstep_le : epochStep n₀ + 2 ≤ 2 * len2 n₀ := by unfold epochStep; omega
    have h1 : 5 * (8 ^ m - 5 ^ m) * (epochStep n₀ + 2) ≤ 5 * 8 ^ m * (2 * len2 n₀) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 5 hsub) hstep_le
    have h2 : 5 * 8 ^ m * (2 * len2 n₀) ≤ 3 * (4 * 8 ^ m * len2 n₀) := by
      have h10 : (10 : Nat) = 5 * 2 := by decide
      have h12 : (12 : Nat) = 3 * 4 := by decide
      have hL : 5 * 8 ^ m * (2 * len2 n₀) = 10 * (8 ^ m * len2 n₀) := by rw [h10]; ac_rfl
      have hR : 3 * (4 * 8 ^ m * len2 n₀) = 12 * (8 ^ m * len2 n₀) := by rw [h12]; ac_rfl
      rw [hL, hR]
      exact Nat.mul_le_mul_right _ (by decide)
    have h3 : 3 * (5 ^ m * epochTotalTime m n₀) ≤ 3 * (4 * 8 ^ m * len2 n₀) := by
      have ha : 3 * (5 ^ m * epochTotalTime m n₀) = 3 * 5 ^ m * epochTotalTime m n₀ := by ac_rfl
      rw [ha]
      exact Nat.le_trans hceil (Nat.le_trans h1 h2)
    exact Nat.le_of_mul_le_mul_left h3 (by decide)
  have hp19 := Nat.pow_le_pow_left h5_le 19
  rw [Nat.mul_pow (5 ^ m), ← Nat.pow_mul 5 m 19,
      Nat.mul_pow (4 * 8 ^ m), Nat.mul_pow 4 (8 ^ m), ← Nat.pow_mul 8 m 19] at hp19
  have h819 : 8 ^ 19 ≤ 2 ^ 13 * 5 ^ 19 := by decide
  have h8m : 8 ^ (m * 19) ≤ 2 ^ (13 * m) * 5 ^ (m * 19) := by
    have hp := Nat.pow_le_pow_left h819 m
    rw [← Nat.pow_mul 8 19 m, Nat.mul_pow (2 ^ 13) (5 ^ 19) m,
        ← Nat.pow_mul 2 13 m, ← Nat.pow_mul 5 19 m,
        Nat.mul_comm 19 m] at hp
    exact hp
  have hmul : 5 ^ (m * 19) * (epochTotalTime m n₀) ^ 19 ≤
      5 ^ (m * 19) * (4 ^ 19 * 2 ^ (13 * m) * (len2 n₀) ^ 19) := by
    have h1 : 4 ^ 19 * 8 ^ (m * 19) * (len2 n₀) ^ 19 ≤
        4 ^ 19 * (2 ^ (13 * m) * 5 ^ (m * 19)) * (len2 n₀) ^ 19 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h8m)
    have hR : 4 ^ 19 * (2 ^ (13 * m) * 5 ^ (m * 19)) * (len2 n₀) ^ 19 =
        5 ^ (m * 19) * (4 ^ 19 * 2 ^ (13 * m) * (len2 n₀) ^ 19) := by ac_rfl
    rw [hR] at h1
    exact Nat.le_trans hp19 h1
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))

private theorem epochTotalTime_mono_r33 {n₀ : Nat} :
    ∀ a b : Nat, a ≤ b → epochTotalTime a n₀ ≤ epochTotalTime b n₀ := by
  intro a b hab
  have hd : ∀ d : Nat, epochTotalTime a n₀ ≤ epochTotalTime (a + d) n₀ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hs : a + (d + 1) = (a + d) + 1 := by omega
      rw [hs]; simp only [epochTotalTime]; omega
  have hb : b = a + (b - a) := by omega
  rw [hb]; exact hd (b - a)

/-- **2b. 旗舰定理：显式 Rhin 1987 下 `InEK` 内 `+46%` 抬升线性多纪元主定理（零 `PolyMinEKGrowth`！）**：
    在单侧 Rhin 1987 (`Log23IrrationalityMeasure A C₁`, `1 ≤ A`, 可取 `A = 14, C₁ = 458`) 下，
    显式存在阈值 `L₀`，使一切满足 `L₀ ≤ len2 n₀` 的 `IsOrbitMinimum n₀`（发散尾或非平凡循环），
    令 **`m := 19 * len2 n₀ / (13 * (A + 2))`**（`A = 14 ⇒ ⌊19 * L₂ / 208⌋ ≈ L₂ / 10.95`，较 Round 31 抬升 **`+46.15%`**！），
    同步满足：
    1. `2 ≤ m` 且全部 `m` 个完整因果锥纪元整体落入 **`InEK (epochTotalTime m n₀) n₀`**；
    2. 首次跌破选票线前即已累积 **`orbitOvf3Sum (epochTotalTime m n₀) n₀ + (m + 3) ≤ orbitTau3Sum (epochTotalTime m n₀) n₀`**！ -/
theorem orbit_minimum_sharp_19_13_linear_epochs_inEK_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (hA : 1 ≤ A) :
    ∃ L₀ : Nat, ∀ n₀ : Nat, IsOrbitMinimum n₀ → L₀ ≤ len2 n₀ →
      let m := 19 * len2 n₀ / (13 * (A + 2))
      2 ≤ m ∧
      InEK (epochTotalTime m n₀) n₀ ∧
      orbitOvf3Sum (epochTotalTime m n₀) n₀ + (m + 3) ≤
        orbitTau3Sum (epochTotalTime m n₀) n₀ := by
  let D_exp := 19 * (A + 1) * (A + 2)
  let C_big := (C₁ * 4 ^ (A + 1)) ^ (19 * (A + 2))
  rcases exists_pow2_gt_mul_pow D_exp C_big with ⟨L₁, hL₁⟩
  let L₀ := max L₁ (2 * (A + 2))
  refine ⟨L₀, fun n₀ horb hL_ge => ?_⟩
  intro m
  have hn1 : 1 ≤ n₀ := by have h2 := horb.1; omega
  have hL_ge_L1 : L₁ ≤ len2 n₀ := Nat.le_trans (Nat.le_max_left _ _) hL_ge
  have hL_ge_2A : 2 * (A + 2) ≤ len2 n₀ := Nat.le_trans (Nat.le_max_right _ _) hL_ge
  have hm2 : 2 ≤ m := by
    dsimp only [m]
    have hdm := Nat.div_add_mod (19 * len2 n₀) (13 * (A + 2))
    have hmod := Nat.mod_lt (19 * len2 n₀) (by omega : 0 < 13 * (A + 2))
    rcases Nat.lt_or_ge (19 * len2 n₀ / (13 * (A + 2))) 2 with hlt | hok
    · exfalso
      have hle1 : 19 * len2 n₀ / (13 * (A + 2)) ≤ 1 := by omega
      have hmul := Nat.mul_le_mul_left (13 * (A + 2)) hle1
      simp only [Nat.mul_one] at hmul
      omega
    · exact hok
  have hm_mul : 13 * m * (A + 2) ≤ 19 * len2 n₀ := by
    dsimp only [m]
    have hdm := Nat.div_add_mod (19 * len2 n₀) (13 * (A + 2))
    have ha : 13 * (19 * len2 n₀ / (13 * (A + 2))) * (A + 2) =
        13 * (A + 2) * (19 * len2 n₀ / (13 * (A + 2))) := by ac_rfl
    omega
  have hK_poly : C₁ * (epochTotalTime m n₀) ^ (A + 1) ≤ 2 * n₀ := by
    have h2lo : 2 ^ (len2 n₀ - 1) ≤ n₀ := (pow2_len2_bounds hn1).2.1
    have h2L_le : 2 ^ len2 n₀ ≤ 2 * n₀ := by
      have hL1p : 1 ≤ len2 n₀ := (pow2_len2_bounds hn1).1
      have hs : len2 n₀ = (len2 n₀ - 1) + 1 := by omega
      conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm _ 2]
      omega
    have hK19 := epochTotalTime_pow19_bound_r33 m hn1
    have hpow_lt : (C₁ * (epochTotalTime m n₀) ^ (A + 1)) ^ (19 * (A + 2)) <
        (2 ^ len2 n₀) ^ (19 * (A + 2)) := by
      rw [Nat.mul_pow C₁ ((epochTotalTime m n₀) ^ (A + 1)) (19 * (A + 2)),
          ← Nat.pow_mul (epochTotalTime m n₀) (A + 1) (19 * (A + 2)),
          ← Nat.pow_mul 2 (len2 n₀) (19 * (A + 2))]
      have hexp_K : (A + 1) * (19 * (A + 2)) = 19 * ((A + 1) * (A + 2)) := by ac_rfl
      rw [hexp_K, Nat.pow_mul (epochTotalTime m n₀) 19 ((A + 1) * (A + 2))]
      have hK_step := Nat.pow_le_pow_left hK19 ((A + 1) * (A + 2))
      rw [Nat.mul_pow (4 ^ 19 * 2 ^ (13 * m)), Nat.mul_pow (4 ^ 19) (2 ^ (13 * m)),
          ← Nat.pow_mul 4 19, ← Nat.pow_mul 2 (13 * m), ← Nat.pow_mul (len2 n₀) 19] at hK_step
      have h1 : C₁ ^ (19 * (A + 2)) * ((epochTotalTime m n₀) ^ 19) ^ ((A + 1) * (A + 2)) ≤
          C_big * (len2 n₀) ^ D_exp * 2 ^ (13 * m * ((A + 1) * (A + 2))) := by
        have hm := Nat.mul_le_mul_left (C₁ ^ (19 * (A + 2))) hK_step
        have hCeq : C_big = C₁ ^ (19 * (A + 2)) * 4 ^ (19 * ((A + 1) * (A + 2))) := by
          dsimp only [C_big]
          rw [Nat.mul_pow C₁ (4 ^ (A + 1)) (19 * (A + 2)),
              ← Nat.pow_mul 4 (A + 1) (19 * (A + 2)), hexp_K]
        have hDeq : D_exp = 19 * ((A + 1) * (A + 2)) := by dsimp only [D_exp]; ac_rfl
        have hre : ∀ u v w z : Nat, u * (v * w * z) = u * v * z * w :=
          fun _ _ _ _ => by ac_rfl
        have hR : C₁ ^ (19 * (A + 2)) *
            (4 ^ (19 * ((A + 1) * (A + 2))) * 2 ^ (13 * m * ((A + 1) * (A + 2))) *
              (len2 n₀) ^ (19 * ((A + 1) * (A + 2)))) =
            C_big * (len2 n₀) ^ D_exp * 2 ^ (13 * m * ((A + 1) * (A + 2))) := by
          rw [hCeq, hDeq]
          exact hre _ _ _ _
        rwa [hR] at hm
      have hgt_L := hL₁ (len2 n₀) hL_ge_L1
      have h2_19L : C_big * (len2 n₀) ^ D_exp < 2 ^ (19 * len2 n₀) := by
        have hle : 2 ^ (len2 n₀ - 1) ≤ 2 ^ (19 * len2 n₀) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have hexp_2 : 13 * m * ((A + 1) * (A + 2)) ≤ 19 * (A + 1) * len2 n₀ := by
        have hL : 13 * m * ((A + 1) * (A + 2)) = (A + 1) * (13 * m * (A + 2)) := by ac_rfl
        have hR : 19 * (A + 1) * len2 n₀ = (A + 1) * (19 * len2 n₀) := by ac_rfl
        rw [hL, hR]
        exact Nat.mul_le_mul_left (A + 1) hm_mul
      have h2m_le : 2 ^ (13 * m * ((A + 1) * (A + 2))) ≤ 2 ^ (19 * (A + 1) * len2 n₀) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hexp_2
      have h2_split : len2 n₀ * (19 * (A + 2)) = 19 * len2 n₀ + 19 * (A + 1) * len2 n₀ := by
        have hA2 : A + 2 = 1 + (A + 1) := by omega
        have h19 : 19 * (A + 2) = 19 + 19 * (A + 1) := by omega
        rw [h19, Nat.mul_add]
        have t1 : len2 n₀ * 19 = 19 * len2 n₀ := Nat.mul_comm _ _
        have t2 : len2 n₀ * (19 * (A + 1)) = 19 * (A + 1) * len2 n₀ := Nat.mul_comm _ _
        rw [t1, t2]
      have hcomb : C_big * (len2 n₀) ^ D_exp * 2 ^ (13 * m * ((A + 1) * (A + 2))) <
          2 ^ (19 * len2 n₀) * 2 ^ (19 * (A + 1) * len2 n₀) :=
        Nat.lt_of_le_of_lt
          (Nat.mul_le_mul_left _ h2m_le)
          (Nat.mul_lt_mul_of_pos_right h2_19L (Nat.pow_pos (by decide)))
      rw [h2_split, Nat.pow_add 2]
      exact Nat.lt_of_le_of_lt h1 hcomb
    have hlin_le : C₁ * (epochTotalTime m n₀) ^ (A + 1) ≤ 2 ^ len2 n₀ := by
      rcases Nat.lt_or_ge (2 ^ len2 n₀) (C₁ * (epochTotalTime m n₀) ^ (A + 1)) with hbad | hok
      · exfalso
        have hp := Nat.pow_le_pow_left (Nat.le_of_lt hbad) (19 * (A + 2))
        omega
      · exact hok
    exact Nat.le_trans hlin_le h2L_le
  have hIn : InEK (epochTotalTime m n₀) n₀ :=
    orbit_minimum_poly_inEK_of_log23 hlog hA horb hK_poly
  have hdef := (orbit_minimum_iterated_epochs_all_defect_master horb m).2.2.2 (by omega)
  exact ⟨hm2, hIn, hdef⟩

/-! ## 第三节：多纪元 `InEK` 2-adic 截断唯一重构塔与跨纪元精确 1-上循环大统一 -/

/-- **3a. 多纪元 `InEK` 2-adic 截断唯一重构塔与跨纪元精确 1-上循环递推（100% 无条件！）**：
    对一切 `IsOrbitMinimum n₀` 及满足 `InEK (epochTotalTime m n₀) n₀` 的纪元数 `m`：
    1. **跨纪元精确 1-上循环递推（`∀ j < m`）**：
       `S_{K_{j+1}} = S_{K_j} + oddCount (epochStep x_j) x_j` 且
       `C_{K_{j+1}} = 3 ^ oddCount (epochStep x_j) x_j * C_{K_j} + 2 ^ K_j * correctionTerm (epochStep x_j) x_j`；
    2. **全塔前缀 `InEK`、严格逃逸与奇校正和（`∀ 1 ≤ j ≤ m`）**：
       `InEK K_j n₀`、`n₀ < x_j`、`correctionTerm K_j n₀ % 2 = 1`、
       `3 ^ S_{K_j} * (n₀ + 1) ≤ 2 ^ K_j * x_j + 2 ^ S_{K_j}` 且
       `2 ^ K_j * (x_j + 1) ≤ 3 ^ S_{K_j} * (n₀ + 2 ^ (K_j - S_{K_j}))`；
    3. **全局 2-adic 精确唯一原像塔（`∀ 2 ≤ j ≤ m`）**：
       `len2 n₀ ≤ K_j`、**`n₀ < 2 ^ K_j`**（`n₀ % 2 ^ K_j = n₀`！），
       任何 `y < 2 ^ K_j` 若满足 `2 ^ K_j ∣ (3 ^ S_{K_j} * y + C_{K_j})` 则必 **`y = n₀`**，
       且若已满足后偶步配额 `len2 n₀ ≤ K_j - S_{K_j}` 则同步强制
       **`2 ^ S_{K_j} * (x_j + 1) ≤ 2 * 3 ^ S_{K_j}`** 与 **`5 * len2 x_j ≤ 3 * S_{K_j} + 9`**！ -/
theorem epoch_cocycle_recursion_and_truncation_tower {m n₀ : Nat}
    (horb : IsOrbitMinimum n₀) (hIn : InEK (epochTotalTime m n₀) n₀) :
    (∀ j : Nat, j < m →
      let Kj := epochTotalTime j n₀
      let xj := epochNode j n₀
      let Lj := epochStep xj
      oddCount (epochTotalTime (j + 1) n₀) n₀ = oddCount Kj n₀ + oddCount Lj xj ∧
      correctionTerm (epochTotalTime (j + 1) n₀) n₀ =
        3 ^ oddCount Lj xj * correctionTerm Kj n₀ + 2 ^ Kj * correctionTerm Lj xj) ∧
    (∀ j : Nat, 1 ≤ j → j ≤ m →
      let Kj := epochTotalTime j n₀
      let Sj := oddCount Kj n₀
      let Cj := correctionTerm Kj n₀
      let xj := epochNode j n₀
      InEK Kj n₀ ∧
      n₀ < xj ∧
      Cj % 2 = 1 ∧
      3 ^ Sj * (n₀ + 1) ≤ 2 ^ Kj * xj + 2 ^ Sj ∧
      2 ^ Kj * (xj + 1) ≤ 3 ^ Sj * (n₀ + 2 ^ (Kj - Sj)) ∧
      (2 ≤ j →
        len2 n₀ ≤ Kj ∧
        n₀ < 2 ^ Kj ∧
        xj < 3 ^ Sj ∧
        (∀ y : Nat, y < 2 ^ Kj → 2 ^ Kj ∣ 3 ^ Sj * y + Cj → y = n₀) ∧
        (len2 n₀ ≤ Kj - Sj → 2 ^ Sj * (xj + 1) ≤ 2 * 3 ^ Sj ∧ 5 * len2 xj ≤ 3 * Sj + 9))) := by
  have hn1 : 1 ≤ n₀ := by have := horb.1; omega
  have hn_odd : n₀ % 2 = 1 := by
    by_cases hev : n₀ % 2 = 0
    · exfalso
      have hstep1 := horb.2 1
      have hT1 : iterT 1 n₀ = n₀ / 2 := by
        simp only [iterT, T]
        rw [if_pos hev]
      have h2 := horb.1
      omega
    · omega
  have h31 := (orbit_minimum_hammingWeight_ge_five horb).2
  have hL2_ge5 : 5 ≤ len2 n₀ := by
    rcases Nat.lt_or_ge (len2 n₀) 5 with hlt | hok
    · exfalso
      have hp : 2 ^ len2 n₀ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hhi := (pow2_len2_bounds hn1).2.2
      omega
    · exact hok
  constructor
  · intro j _
    intro Kj xj Lj
    have hK_succ : epochTotalTime (j + 1) n₀ = Kj + Lj := rfl
    rw [hK_succ, oddCount_add, correctionTerm_add, ← epochNode_eq_iterT j n₀]
    exact ⟨rfl, rfl⟩
  · intro j hj1 hjm
    intro Kj Sj Cj xj
    have hKj_le : Kj ≤ epochTotalTime m n₀ := epochTotalTime_mono_r33 j m hjm
    have hK1_le : len2 n₀ - 1 ≤ Kj := by
      have h1 := epochTotalTime_mono_r33 (n₀ := n₀) 1 j hj1
      simp only [epochTotalTime, epochNode, epochStep, Nat.zero_add] at h1
      exact h1
    have hKj_pos : 1 ≤ Kj := by omega
    have hIn_j : InEK Kj n₀ := fun k hk1 hkK => hIn k hk1 (Nat.le_trans hkK hKj_le)
    have hlt_x : n₀ < xj := by
      dsimp only [xj]
      rw [epochNode_eq_iterT]
      exact (inEK_strict_escape_and_rise_identity hIn hKj_pos hKj_le).2.2.1
    have hC_odd : Cj % 2 = 1 := (correctionTerm_exact_sandwich Kj n₀).2.2 hn_odd hKj_pos
    have henv := iterT_sharp_pow32_envelope Kj hn1
    have hlo_j : 3 ^ Sj * (n₀ + 1) ≤ 2 ^ Kj * xj + 2 ^ Sj := by
      dsimp only [xj]; rw [epochNode_eq_iterT]; exact henv.1
    have hhi_j : 2 ^ Kj * (xj + 1) ≤ 3 ^ Sj * (n₀ + 2 ^ (Kj - Sj)) := by
      dsimp only [xj]; rw [epochNode_eq_iterT]; exact henv.2.1
    refine ⟨hIn_j, hlt_x, hC_odd, hlo_j, hhi_j, fun hj2 => ?_⟩
    have hx1_ge31 : 31 ≤ epochNode 1 n₀ := by
      rw [epochNode_eq_iterT]; exact Nat.le_trans h31 (horb.2 _)
    have hL2_x1 : 5 ≤ len2 (epochNode 1 n₀) := by
      rcases Nat.lt_or_ge (len2 (epochNode 1 n₀)) 5 with hlt | hok
      · exfalso
        have hp : 2 ^ len2 (epochNode 1 n₀) ≤ 2 ^ 4 :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hhi := (pow2_len2_bounds (by omega : 1 ≤ epochNode 1 n₀)).2.2
        omega
      · exact hok
    have hK2_le : epochTotalTime 2 n₀ ≤ Kj := epochTotalTime_mono_r33 2 j hj2
    have hL_le_Kj : len2 n₀ ≤ Kj := by
      have h2eq : epochTotalTime 2 n₀ = (len2 n₀ - 1) + (len2 (epochNode 1 n₀) - 1) := by
        simp [epochTotalTime, epochNode, epochStep]
      omega
    have hn0_lt : n₀ < 2 ^ Kj :=
      Nat.lt_of_lt_of_le (pow2_len2_bounds hn1).2.2
        (Nat.pow_le_pow_right (by decide : 0 < 2) hL_le_Kj)
    have hx_lt3 : xj < 3 ^ Sj := by
      dsimp only [xj]; rw [epochNode_eq_iterT]
      exact (trajectory_causal_cone_lt_pow3 hL_le_Kj).1
    have huniq : ∀ y : Nat, y < 2 ^ Kj → 2 ^ Kj ∣ 3 ^ Sj * y + Cj → y = n₀ := by
      intro y hy_lt hy_dvd
      have hn0_dvd : 2 ^ Kj ∣ 3 ^ Sj * n₀ + Cj := ⟨iterT Kj n₀, (trajectory_identity Kj n₀).symm⟩
      exact unique_mod_pow2_of_same_oddCount_and_correctionTerm hy_dvd hn0_dvd hy_lt hn0_lt
    have hdrop : len2 n₀ ≤ Kj - Sj → 2 ^ Sj * (xj + 1) ≤ 2 * 3 ^ Sj ∧ 5 * len2 xj ≤ 3 * Sj + 9 := by
      intro hev
      dsimp only [xj]
      rw [epochNode_eq_iterT]
      exact iterT_post_even_quota_exponential_drop hn1 hev
    exact ⟨hL_le_Kj, hn0_lt, hx_lt3, huniq, hdrop⟩

/-- **3b. 旗舰大统一定理（`+46%` 纪元抬升版）：`19/13` 线性多纪元 `InEK` × 2-adic 截断唯一原像塔 × 跨纪元 1-上循环 × 后偶步配额指数收窄 × 跨进制主下界 × Stewart 零隙排斥（显式双侧 Rhin 1987）**：
    对一切充分大的 `IsOrbitMinimum n₀`（发散尾或非平凡循环），令 **`m := 19 * len2 n₀ / (13 * (A + 2))`**
    （较 Round 31–32 抬升 **`+46.15%`**！）、`K_m := epochTotalTime m n₀`、`y₀ := T n₀`、`k' := K_m - 1`，
    同步锁定：
    1. `2 ≤ m`、`1 ≤ K_m`、`InEK K_m n₀` 与 **`orbitOvf3Sum K_m n₀ + (m + 3) ≤ orbitTau3Sum K_m n₀`**；
    2. `k' = K_m - 1` 处纯 `k` 零终点位长模 27 (`2038/485`) 与跨进制 (`206384/485`) 主下界；
    3. 跨纪元精确 1-上循环递推（`∀ j < m`）；
    4. 对每个纪元 `1 ≤ j ≤ m`，同步成立前缀 `InEK K_j n₀`、严格逃逸 `n₀ < x_j`、奇校正和、双侧 `(3/2)` 包络、
       `2 ≤ j` 全局 2-adic 唯一原像重构（`y < 2 ^ K_j → 2 ^ K_j ∣ (3 ^ S_j * y + C_j) → y = n₀`）与后偶步配额指数收窄，
       以及 Stewart 双进制第二位零隙不确定性！ -/
theorem orbit_minimum_sharp_19_13_tower_grand_master_of_log23 {A C₁ : Nat}
    (hlog : TwoSidedLog23IrrationalityMeasure A C₁) (hA : 1 ≤ A) :
    ∃ L₀ : Nat, ∀ n₀ : Nat, IsOrbitMinimum n₀ → L₀ ≤ len2 n₀ →
      let m := 19 * len2 n₀ / (13 * (A + 2))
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
      (∀ j : Nat, j < m →
        let Kj := epochTotalTime j n₀
        let xj := epochNode j n₀
        let Lj := epochStep xj
        oddCount (epochTotalTime (j + 1) n₀) n₀ = oddCount Kj n₀ + oddCount Lj xj ∧
        correctionTerm (epochTotalTime (j + 1) n₀) n₀ =
          3 ^ oddCount Lj xj * correctionTerm Kj n₀ + 2 ^ Kj * correctionTerm Lj xj) ∧
      (∀ j : Nat, 1 ≤ j → j ≤ m →
        let Kj := epochTotalTime j n₀
        let Sj := oddCount Kj n₀
        let Cj := correctionTerm Kj n₀
        let x := epochNode j n₀
        let tail2 := x - 2 ^ (len2 x - 1)
        let tail3 := x % 3 ^ (len3 x - 1)
        InEK Kj n₀ ∧ n₀ < x ∧ 31 ≤ x ∧ Cj % 2 = 1 ∧
        (2 ≤ j →
          n₀ < 2 ^ Kj ∧ x < 3 ^ Sj ∧
          (∀ y : Nat, y < 2 ^ Kj → 2 ^ Kj ∣ 3 ^ Sj * y + Cj → y = n₀) ∧
          (len2 n₀ ≤ Kj - Sj → 2 ^ Sj * (x + 1) ≤ 2 * 3 ^ Sj ∧ 5 * len2 x ≤ 3 * Sj + 9)) ∧
        ((1 ≤ tail2 ∧ 2 ^ (len2 x - 1 - len2 tail2) < 2 * C₁ * (len2 x - 1) ^ A) ∨
         (1 ≤ tail3 ∧ 3 ^ (len3 x - 1 - len3 tail3) < 3 * C₁ * (len2 x - 1) ^ A))) := by
  rcases orbit_minimum_sharp_19_13_linear_epochs_inEK_of_log23 hlog.1 hA with ⟨L₀, hL₀⟩
  refine ⟨L₀, fun n₀ horb hL => ?_⟩
  intro m K_m y₀ k'
  rcases hL₀ n₀ horb hL with ⟨hm2, hIn, hdef⟩
  have h31 := (orbit_minimum_hammingWeight_ge_five horb).2
  have hn1 : 1 ≤ n₀ := by have := horb.1; omega
  have hL2_ge5 : 5 ≤ len2 n₀ := by
    rcases Nat.lt_or_ge (len2 n₀) 5 with hlt | hok
    · exfalso
      have hp : 2 ^ len2 n₀ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hhi := (pow2_len2_bounds hn1).2.2
      omega
    · exact hok
  have hKm1 : 1 ≤ K_m := by
    have h1 := epochTotalTime_mono_r33 (n₀ := n₀) 1 m (by omega)
    simp only [epochTotalTime, epochNode, epochStep, Nat.zero_add] at h1
    omega
  have hIn' : InEK (k' + 1) n₀ := by
    have heq : k' + 1 = K_m := by dsimp only [k']; omega
    rwa [heq]
  have hpure := orbit_minimum_inEK_pure_k_mod27_and_cross_base_bounds horb hIn'
  have htower := epoch_cocycle_recursion_and_truncation_tower horb hIn
  refine ⟨hm2, hKm1, hIn, hdef, hpure.1, hpure.2, htower.1, fun j hj1 hjm => ?_⟩
  intro Kj Sj Cj x tail2 tail3
  have htj := htower.2 j hj1 hjm
  have hx31 : 31 ≤ x := by
    dsimp only [x]; rw [epochNode_eq_iterT]; exact Nat.le_trans h31 (horb.2 _)
  have hst := stewart_dual_base_second_digit_gap_uncertainty hlog (by omega : 8 ≤ x)
  exact ⟨htj.1, htj.2.1, hx31, htj.2.2.1,
    fun hj2 =>
      let h2 := htj.2.2.2.2.2 hj2
      ⟨h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩,
    hst⟩

end CollatzResearch
