import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.MinimalObstruction
import CollatzResearch.BlockCircuitExact
import CollatzResearch.WaveCocycleLTE
import CollatzResearch.WaveCyclotomicRepulsion
import CollatzResearch.DualValuationAndAdelicObstruction

/-!
# Round 11: 半壁 II 普遍对径分裂（离散 Borsuk–Ulam）、全素数分圆 LTE 与 Catalan 2-adic 分母障碍

本模块严格遵守**零穷举法证明铁律**（全部采用结构归纳、代数恒等式、互素消去与反证法，零 Mathlib 依赖，零 `sorryAx`），
攻克 `LONG_TERM_TASKS.md` 队列 A2 与 A5 的四组核心结构定理：

1. **比特级轨迹 1-上循环律**（`iterT_add`, `oddCount_add`, `correctionTerm_add`, `oddCount_cycle_shift`）：
   - `C_{k₁ + k₂}(n) = 3^{S_{k₂}(T^{k₁}(n))} · C_{k₁}(n) + 2^{k₁} · C_{k₂}(T^{k₁}(n))`。
2. **离散介值定理（1D Borsuk–Ulam）与普遍偶 `(k, S)` 循环对径分裂主定理**（`discrete_ivt_step1`, `even_cycle_exists_antipodal_split`, `even_cycle_antipodal_equations`, `primitive_even_cycle_antipodal_obstruction`, `antipodal_split_iff_cycle_div`）：
   - **彻底移除 Round 7 对块边界对齐的假设**！对**任意**满足 `T^{2k₀}(n) = n`、`S_{2k₀}(n) = 2S₀` 的闭合循环，
     必存在旋转步 `j ≤ k₀` 使 `x = T^j(n), y = T^{k₀}(x)` 精确平分奇数步 `S_{k₀}(x) = S_{k₀}(y) = S₀`，满足：
     `(2^{k₀} - 3^{S₀})(x + y) = C₁ + C₂` 且 `(2^{k₀} + 3^{S₀})|y - x| = |C₁ - C₂|`；
   - 对任意**本原**循环（`T^{k₀}(n) ≠ n`），直接推出 `(2^{k₀} + 3^{S₀}) ∣ |C₁ - C₂|`、`|C₁ - C₂| ≥ 2^{k₀} + 3^{S₀}`
     （直接击杀 $\mathbb{Z}_{(2)}$ 有理循环如 $5/7$ 中 $7 \nmid 1$）以及精确对径下界 `(2^{k₀} - 3^{S₀}) · min x y ≥ 3^{S₀} + C_{min}`。
3. **任意奇素数 `q ≥ 3` 分圆升幂定理（LTE）与普遍素数分圆互素分裂**（`odd_geomSum_mod_sq`, `odd_cyclotomic_lte_v1`, `prime_cyclotomic_coprime_split`）：
   - 把 Round 8 的 `{2, 3}`-光滑互素定理全面推广至**一切素数 `q`**；
   - 证明对一切奇数 `q ≥ 3` 与 `q ∣ (a - b)`，有 `b² · geomSum a b q ≡ q · b^{q+1} (mod q²)`，从而精确锁死 `v_q(Φ_q) = 1`，
     并推出去 `q` 商 `Φ_q*(2^{k₀}, 3^{S₀})` 与底因子 `2^{k₀} - 3^{S₀}` 无条件互素。
4. **Catalan `2`-adic 分母障碍与素因子模 8 锁死定理**（`pow3_add_one_not_dvd_8`, `pow2_sub_pow3_eq_one_iff`, `nontrivial_cycle_denom_mod8_and_ge_five`, `nontrivial_cycle_denom_has_prime_not_1mod8`）：
   - 严格证明对一切非平凡正循环（任意块数 `m ≥ 1`），`D = 2^k - 3^S ≥ 5`、`D % 8 ∈ {5, 7}`，
     且 `D` 必含至少一个满足 `p % 8 ≠ 1` 的奇素因子（同时严格放行 $3n-1$ 侧 $3^2 - 2^3 = 1$）。
-/

namespace CollatzResearch

/-! ## 第一节：比特级轨迹 1-上循环律与周期窗口步长界 -/

/-- 绝对差（纯 Nat 版本）。 -/
def natAbsDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- 迭代合成律：`T^{k₁ + k₂}(n) = T^{k₂}(T^{k₁}(n))`。 -/
theorem iterT_add (k₁ k₂ n : Nat) :
    iterT (k₁ + k₂) n = iterT k₂ (iterT k₁ n) := by
  induction k₂ with
  | zero => simp [iterT]
  | succ k₂ ih =>
    have h1 : k₁ + (k₂ + 1) = (k₁ + k₂) + 1 := by omega
    rw [h1, iterT_succ_right, iterT_succ_right, ih]

/-- 奇数步计数可加律：`S_{k₁ + k₂}(n) = S_{k₁}(n) + S_{k₂}(T^{k₁}(n))`。 -/
theorem oddCount_add (k₁ k₂ n : Nat) :
    oddCount (k₁ + k₂) n = oddCount k₁ n + oddCount k₂ (iterT k₁ n) := by
  induction k₂ with
  | zero => simp [oddCount]
  | succ k₂ ih =>
    have h1 : k₁ + (k₂ + 1) = (k₁ + k₂) + 1 := by omega
    rw [h1]
    simp only [oddCount]
    rw [ih]
    have hp : parity (k₁ + k₂) n = parity k₂ (iterT k₁ n) := by
      unfold parity
      rw [iterT_add]
    rw [hp]
    omega

/-- **1a. 比特级校正和 1-上循环律**：
    `C_{k₁ + k₂}(n) = 3^{S_{k₂}(T^{k₁}(n))} · C_{k₁}(n) + 2^{k₁} · C_{k₂}(T^{k₁}(n))`。 -/
theorem correctionTerm_add (k₁ k₂ n : Nat) :
    correctionTerm (k₁ + k₂) n =
      3 ^ oddCount k₂ (iterT k₁ n) * correctionTerm k₁ n +
      2 ^ k₁ * correctionTerm k₂ (iterT k₁ n) := by
  induction k₂ with
  | zero =>
    simp [oddCount, correctionTerm]
  | succ k₂ ih =>
    have h1 : k₁ + (k₂ + 1) = (k₁ + k₂) + 1 := by omega
    rw [h1]
    simp only [correctionTerm, oddCount]
    have hp : parity (k₁ + k₂) n = parity k₂ (iterT k₁ n) := by
      unfold parity
      rw [iterT_add]
    rw [hp]
    by_cases h0 : parity k₂ (iterT k₁ n) = 0
    · simp [h0, ih]
    · have h1p : parity k₂ (iterT k₁ n) = 1 := by
        unfold parity at h0 ⊢
        omega
      rw [h1p]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      rw [ih, Nat.pow_succ, Nat.pow_add, Nat.mul_add, Nat.mul_add]
      have ha : 3 * (3 ^ oddCount k₂ (iterT k₁ n) * correctionTerm k₁ n) =
          3 ^ oddCount k₂ (iterT k₁ n) * 3 * correctionTerm k₁ n := by ac_rfl
      have hb : 3 * (2 ^ k₁ * correctionTerm k₂ (iterT k₁ n)) =
          2 ^ k₁ * (3 * correctionTerm k₂ (iterT k₁ n)) := by ac_rfl
      rw [ha, hb]
      omega

/-- 周期轨道平移保持周期性：`T^k(n) = n → T^k(T^j(n)) = T^j(n)`。 -/
private theorem iterT_cycle_shift {k n : Nat} (hcyc : iterT k n = n) (j : Nat) :
    iterT k (iterT j n) = iterT j n := by
  rw [← iterT_add, Nat.add_comm j k, iterT_add, hcyc]

/-- 周期轨道沿一步平移保持总奇数步数：`T^k(x) = x → S_k(T(x)) = S_k(x)`。 -/
private theorem oddCount_cycle_step {k x : Nat} (hcyc : iterT k x = x) :
    oddCount k (T x) = oddCount k x := by
  have hL := oddCount_add 1 k x
  have hR := oddCount_add k 1 x
  have h1k : 1 + k = k + 1 := by omega
  rw [h1k] at hL
  have hT : iterT 1 x = T x := by simp [iterT]
  rw [hT] at hL
  rw [hcyc] at hR
  have h1eq : oddCount 1 x = parity 0 x := by simp [oddCount]
  rw [h1eq] at hL hR
  omega

/-- **1b. 周期轨道任意旋转保持总奇数步数**：`T^k(n) = n → S_k(T^j(n)) = S_k(n)`。 -/
theorem oddCount_cycle_shift {k n : Nat} (hcyc : iterT k n = n) (j : Nat) :
    oddCount k (iterT j n) = oddCount k n := by
  induction j with
  | zero => simp [iterT]
  | succ j ih =>
    rw [iterT_succ_right]
    have hcj : iterT k (iterT j n) = iterT j n := iterT_cycle_shift hcyc j
    rw [oddCount_cycle_step hcj, ih]

/-- 滑窗奇数步数单步变化至多为 `1`（Lipschitz-1 性质）。 -/
theorem oddCount_window_step (m x : Nat) :
    oddCount m x ≤ oddCount m (T x) + 1 ∧ oddCount m (T x) ≤ oddCount m x + 1 := by
  have hL := oddCount_add 1 m x
  have hR := oddCount_add m 1 x
  have h1m : 1 + m = m + 1 := by omega
  rw [h1m] at hL
  have hT : iterT 1 x = T x := by simp [iterT]
  rw [hT] at hL
  have hp0 : oddCount 1 x ≤ 1 := by
    simp [oddCount, parity]; omega
  have hpm : oddCount 1 (iterT m x) ≤ 1 := by
    simp [oddCount, parity]; omega
  omega

/-! ## 第二节：离散介值定理（1D Borsuk–Ulam）与普遍偶 `(k, S)` 对径分裂主定理 -/

/-- **2a. 纯 `Nat` 离散介值定理（1-Lipschitz 网格函数）**：
    若 `f : Nat → Nat` 每步跳幅至多为 `1`，且 `target` 夹在 `f a` 与 `f (a + d)` 之间，
    则必存在 `j ∈ [a, a + d]` 使 `f j = target`。 -/
theorem discrete_ivt_step1 (f : Nat → Nat) (target : Nat)
    (hstep : ∀ j, f j ≤ f (j + 1) + 1 ∧ f (j + 1) ≤ f j + 1) :
    ∀ d a : Nat,
      ((f a ≤ target ∧ target ≤ f (a + d)) ∨ (f (a + d) ≤ target ∧ target ≤ f a)) →
      ∃ j, a ≤ j ∧ j ≤ a + d ∧ f j = target := by
  intro d
  induction d with
  | zero =>
    intro a hbet
    rw [Nat.add_zero] at hbet
    refine ⟨a, Nat.le_refl a, by omega, ?_⟩
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  | succ d ih =>
    intro a hbet
    have hsd := hstep (a + d)
    have hadd : a + (d + 1) = (a + d) + 1 := by omega
    rw [hadd] at hbet
    rcases hbet with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · by_cases hmid : target ≤ f (a + d)
      · obtain ⟨j, hj1, hj2, hfj⟩ := ih a (Or.inl ⟨hlo, hmid⟩)
        exact ⟨j, hj1, by omega, hfj⟩
      · exact ⟨a + (d + 1), by omega, Nat.le_refl _, by rw [hadd]; omega⟩
    · by_cases hmid : f (a + d) ≤ target
      · obtain ⟨j, hj1, hj2, hfj⟩ := ih a (Or.inr ⟨hmid, hhi⟩)
        exact ⟨j, hj1, by omega, hfj⟩
      · exact ⟨a + (d + 1), by omega, Nat.le_refl _, by rw [hadd]; omega⟩

/-- **2b. 普遍偶 `(k, S)` 循环精确对径平分存在性（无任何块边界对齐假设！）**：
    对任意满足 `T^{2k₀}(n) = n` 且 `S_{2k₀}(n) = 2S₀` 的循环，
    必存在旋转步 `j ≤ k₀` 使 `x = T^j(n)` 与其对径点 `y = T^{k₀}(x)` 精确满足 `S_{k₀}(x) = S_{k₀}(y) = S₀`。 -/
theorem even_cycle_exists_antipodal_split (k₀ S₀ n : Nat)
    (hcyc : iterT (2 * k₀) n = n)
    (hS : oddCount (2 * k₀) n = 2 * S₀) :
    ∃ j, j ≤ k₀ ∧
      oddCount k₀ (iterT j n) = S₀ ∧
      oddCount k₀ (iterT k₀ (iterT j n)) = S₀ := by
  let f : Nat → Nat := fun j => oddCount k₀ (iterT j n)
  have hstep : ∀ j, f j ≤ f (j + 1) + 1 ∧ f (j + 1) ≤ f j + 1 := by
    intro j
    dsimp only [f]
    rw [iterT_succ_right]
    exact oddCount_window_step k₀ (iterT j n)
  have hsum0 : f 0 + f k₀ = 2 * S₀ := by
    dsimp only [f]
    have h2 : 2 * k₀ = k₀ + k₀ := by omega
    rw [h2] at hS
    have hadd := oddCount_add k₀ k₀ n
    simp only [iterT]
    omega
  have hbet : (f 0 ≤ S₀ ∧ S₀ ≤ f (0 + k₀)) ∨ (f (0 + k₀) ≤ S₀ ∧ S₀ ≤ f 0) := by
    simp only [Nat.zero_add]
    omega
  obtain ⟨j, _, hjk, hfj⟩ := discrete_ivt_step1 f S₀ hstep k₀ 0 hbet
  have hjk' : j ≤ k₀ := by omega
  have hSj : oddCount (2 * k₀) (iterT j n) = 2 * S₀ := by
    rw [oddCount_cycle_shift hcyc j, hS]
  have h2 : 2 * k₀ = k₀ + k₀ := by omega
  rw [h2, oddCount_add k₀ k₀ (iterT j n)] at hSj
  refine ⟨j, hjk', hfj, ?_⟩
  dsimp only [f] at hfj
  omega

/-- 辅助：`a^2 < b^2 → a < b`（纯 Nat）。 -/
private theorem lt_of_sq_lt_sq {a b : Nat} (h : a * a < b * b) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hle : b ≤ a := by omega
    have hmul : b * b ≤ a * a := Nat.mul_le_mul hle hle
    omega

/-- **2c. 偶 `(k, S)` 循环对径精确双方程**：
    对任意 `T^{2k₀}(n) = n`、`S_{2k₀}(n) = 2S₀`（`1 ≤ n, 1 ≤ S₀`）及对径平分点 `x = T^j(n), y = T^{k₀}(x)`，
    令 `C₁ = C_{k₀}(x), C₂ = C_{k₀}(y)`，则：
    1) `3^{S₀} < 2^{k₀}`；
    2) `(2^{k₀} - 3^{S₀}) · (x + y) = C₁ + C₂`；
    3) `(2^{k₀} + 3^{S₀}) · natAbsDiff x y = natAbsDiff C₁ C₂`。 -/
theorem even_cycle_antipodal_equations (k₀ S₀ n j : Nat)
    (hS₀ : 1 ≤ S₀)
    (hcyc : iterT (2 * k₀) n = n)
    (hS : oddCount (2 * k₀) n = 2 * S₀)
    (hsplit : oddCount k₀ (iterT j n) = S₀) :
    let x := iterT j n
    let y := iterT k₀ x
    let C₁ := correctionTerm k₀ x
    let C₂ := correctionTerm k₀ y
    3 ^ S₀ < 2 ^ k₀ ∧
    (2 ^ k₀ - 3 ^ S₀) * (x + y) = C₁ + C₂ ∧
    (2 ^ k₀ + 3 ^ S₀) * natAbsDiff x y = natAbsDiff C₁ C₂ := by
  have hgrow := cycle_growth_bound hcyc (by omega)
  rw [hS] at hgrow
  have h2k : 2 ^ (2 * k₀) = 2 ^ k₀ * 2 ^ k₀ := by
    rw [Nat.two_mul, Nat.pow_add]
  have h3S : 3 ^ (2 * S₀) = 3 ^ S₀ * 3 ^ S₀ := by
    rw [Nat.two_mul, Nat.pow_add]
  rw [h2k, h3S] at hgrow
  have hlt : 3 ^ S₀ < 2 ^ k₀ := lt_of_sq_lt_sq hgrow
  dsimp only
  let x := iterT j n
  let y := iterT k₀ x
  let C₁ := correctionTerm k₀ x
  let C₂ := correctionTerm k₀ y
  have hcycx : iterT (2 * k₀) x = x := iterT_cycle_shift hcyc j
  have hyx : iterT k₀ y = x := by
    dsimp only [y]
    rw [← iterT_add, ← Nat.two_mul]
    exact hcycx
  have hS_x : oddCount (2 * k₀) x = 2 * S₀ := by
    rw [oddCount_cycle_shift hcyc j, hS]
  have hS_y : oddCount k₀ y = S₀ := by
    have h2 : 2 * k₀ = k₀ + k₀ := by omega
    rw [h2, oddCount_add] at hS_x
    dsimp only [x, y] at hS_x ⊢
    omega
  have heq1 : 2 ^ k₀ * y = 3 ^ S₀ * x + C₁ := by
    have h := trajectory_identity k₀ x
    rw [hsplit] at h
    exact h
  have heq2 : 2 ^ k₀ * x = 3 ^ S₀ * y + C₂ := by
    have h := trajectory_identity k₀ y
    rw [hyx, hS_y] at h
    exact h
  refine ⟨hlt, ?_, ?_⟩
  · -- (2^k₀ - 3^S₀) * (x + y) = C₁ + C₂
    rw [Nat.mul_sub_right_distrib]
    have hle : 3 ^ S₀ * (x + y) ≤ 2 ^ k₀ * (x + y) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    rw [Nat.mul_add, Nat.mul_add] at hle ⊢
    dsimp only [x, y, C₁, C₂] at heq1 heq2 hle ⊢
    omega
  · -- (2^k₀ + 3^S₀) * natAbsDiff x y = natAbsDiff C₁ C₂
    have hbal : (2 ^ k₀ + 3 ^ S₀) * y + C₂ = (2 ^ k₀ + 3 ^ S₀) * x + C₁ := by
      rw [Nat.add_mul, Nat.add_mul, heq1, heq2]
      omega
    unfold natAbsDiff
    by_cases hxy : x ≤ y
    · have hle_mul : (2 ^ k₀ + 3 ^ S₀) * x ≤ (2 ^ k₀ + 3 ^ S₀) * y :=
        Nat.mul_le_mul_left _ hxy
      have hC : C₂ ≤ C₁ := by omega
      simp only [hxy, ↓reduceIte]
      by_cases hC12 : C₁ ≤ C₂
      · have hCeq : C₁ = C₂ := by omega
        have hmul0 : (2 ^ k₀ + 3 ^ S₀) * (y - x) = 0 := by
          rw [Nat.mul_sub_left_distrib]; omega
        dsimp only [x, y, C₁, C₂] at hC12 hmul0 hCeq ⊢
        simp [hC12, hmul0, hCeq]
      · simp only [hC12, ↓reduceIte]
        rw [Nat.mul_sub_left_distrib]
        dsimp only [x, y, C₁, C₂] at hbal hle_mul hC ⊢
        omega
    · have hyx_le : y ≤ x := by omega
      have hle_mul : (2 ^ k₀ + 3 ^ S₀) * y ≤ (2 ^ k₀ + 3 ^ S₀) * x :=
        Nat.mul_le_mul_left _ hyx_le
      have hC : C₁ ≤ C₂ := by omega
      simp only [hxy, ↓reduceIte, hC]
      rw [Nat.mul_sub_left_distrib]
      dsimp only [x, y, C₁, C₂] at hbal hle_mul hC ⊢
      omega

/-- **2d. 本原偶 `(k, S)` 循环全局对径障碍定理（涵盖一切非块对齐循环，零穷举！）**：
    对**任意**满足 `T^{2k₀}(n) = n`、`S_{2k₀}(n) = 2S₀`（`1 ≤ n, 1 ≤ S₀`）且**半周期本原**（`T^{k₀}(n) ≠ n`）的循环，
    必存在对径点 `x = T^j(n), y = T^{k₀}(x)`（`x ≠ y`）满足：
    1) `(2^{k₀} - 3^{S₀}) ∣ (C₁ + C₂)` 且 `(2^{k₀} + 3^{S₀}) ∣ natAbsDiff C₁ C₂`；
    2) **非零下界**（直接击杀 $\mathbb{Z}_{(2)}$ 循环 $5/7$）：`2^{k₀} + 3^{S₀} ≤ natAbsDiff C₁ C₂`；
    3) **精确对径尺寸下界**：`3^{S₀} + (if x ≤ y then C₂ else C₁) ≤ (2^{k₀} - 3^{S₀}) * min x y`
       （因而 `2 · 3^{S₀} ≤ (2^{k₀} - 3^{S₀}) · min x y + 2^{S₀}`）。 -/
theorem primitive_even_cycle_antipodal_obstruction (k₀ S₀ n : Nat)
    (hS₀ : 1 ≤ S₀)
    (hcyc : iterT (2 * k₀) n = n)
    (hS : oddCount (2 * k₀) n = 2 * S₀)
    (hprim : iterT k₀ n ≠ n) :
    ∃ j, j ≤ k₀ ∧
      let x := iterT j n
      let y := iterT k₀ x
      let C₁ := correctionTerm k₀ x
      let C₂ := correctionTerm k₀ y
      x ≠ y ∧
      (2 ^ k₀ - 3 ^ S₀) ∣ (C₁ + C₂) ∧
      (2 ^ k₀ + 3 ^ S₀) ∣ natAbsDiff C₁ C₂ ∧
      2 ^ k₀ + 3 ^ S₀ ≤ natAbsDiff C₁ C₂ ∧
      3 ^ S₀ + (if x ≤ y then C₂ else C₁) ≤ (2 ^ k₀ - 3 ^ S₀) * min x y := by
  obtain ⟨j, hjk, hSx, hSy⟩ := even_cycle_exists_antipodal_split k₀ S₀ n hcyc hS
  have heqs := even_cycle_antipodal_equations k₀ S₀ n j hS₀ hcyc hS hSx
  dsimp only at heqs
  rcases heqs with ⟨hlt, hsum_eq, hdiff_eq⟩
  refine ⟨j, hjk, ?_⟩
  dsimp only
  let x := iterT j n
  let y := iterT k₀ x
  let C₁ := correctionTerm k₀ x
  let C₂ := correctionTerm k₀ y
  have hne : x ≠ y := by
    intro hxy
    -- 若 T^{k₀}(T^j(n)) = T^j(n)，再作用 T^{2k₀ - j} 即得 T^{k₀}(n) = n，矛盾！
    have hstep : iterT (2 * k₀ - j) y = iterT (2 * k₀ - j) x := congrArg (iterT (2 * k₀ - j)) hxy.symm
    have hL : iterT (2 * k₀ - j) y = iterT k₀ n := by
      dsimp only [y, x]
      rw [← iterT_add, ← iterT_add]
      have harith : j + (k₀ + (2 * k₀ - j)) = 2 * k₀ + k₀ := by omega
      rw [harith, iterT_add, hcyc]
    have hR : iterT (2 * k₀ - j) x = n := by
      dsimp only [x]
      rw [← iterT_add]
      have harith : j + (2 * k₀ - j) = 2 * k₀ := by omega
      rw [harith, hcyc]
    rw [hL, hR] at hstep
    exact hprim hstep
  have hd_pos : 1 ≤ natAbsDiff x y := by
    unfold natAbsDiff
    by_cases hxy : x ≤ y <;> simp [hxy] <;> omega
  have hCdiff_ge : 2 ^ k₀ + 3 ^ S₀ ≤ natAbsDiff C₁ C₂ := by
    rw [← hdiff_eq]
    exact Nat.le_mul_of_pos_right _ hd_pos
  have hcycx : iterT (2 * k₀) x = x := iterT_cycle_shift hcyc j
  have hyx : iterT k₀ y = x := by
    dsimp only [y]
    rw [← iterT_add, ← Nat.two_mul]
    exact hcycx
  have heq1 : 2 ^ k₀ * y = 3 ^ S₀ * x + C₁ := by
    have h := trajectory_identity k₀ x
    rw [hSx] at h; exact h
  have heq2 : 2 ^ k₀ * x = 3 ^ S₀ * y + C₂ := by
    have h := trajectory_identity k₀ y
    rw [hyx, hSy] at h; exact h
  have hmin_bd : 3 ^ S₀ + (if x ≤ y then C₂ else C₁) ≤ (2 ^ k₀ - 3 ^ S₀) * min x y := by
    by_cases hxy : x ≤ y
    · have hmin : min x y = x := Nat.min_eq_left hxy
      rw [if_pos hxy, hmin, Nat.mul_sub_right_distrib]
      have hy_ge : x + 1 ≤ y := by omega
      have hmul : 3 ^ S₀ * (x + 1) ≤ 3 ^ S₀ * y := Nat.mul_le_mul_left _ hy_ge
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · have hyx_le : y ≤ x := by omega
      have hmin : min x y = y := Nat.min_eq_right hyx_le
      rw [if_neg hxy, hmin, Nat.mul_sub_right_distrib]
      have hx_ge : y + 1 ≤ x := by omega
      have hmul : 3 ^ S₀ * (y + 1) ≤ 3 ^ S₀ * x := Nat.mul_le_mul_left _ hx_ge
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  exact ⟨hne, ⟨x + y, hsum_eq.symm⟩, ⟨natAbsDiff x y, hdiff_eq.symm⟩, hCdiff_ge, hmin_bd⟩

/-- 辅助：`3^S` 与 `2^k - 3^S`、`2^k + 3^S` 均互素。 -/
private theorem coprime_pow3_denom_pm {k₀ S₀ : Nat}
    (hlt : 3 ^ S₀ < 2 ^ k₀) :
    (∀ d, d ∣ (2 ^ k₀ - 3 ^ S₀) → d ∣ 3 ^ S₀ → d = 1) ∧
    (∀ d, d ∣ (2 ^ k₀ + 3 ^ S₀) → d ∣ 3 ^ S₀ → d = 1) := by
  have hcop23 : ∀ d, d ∣ 2 ^ k₀ → d ∣ 3 ^ S₀ → d = 1 := by
    intro d hd2 hd3
    have hd_odd : d % 2 = 1 := by
      have h3odd : 3 ^ S₀ % 2 = 1 := by
        clear hd2 hd3 hlt
        induction S₀ with
        | zero => simp
        | succ m ih =>
          rw [Nat.pow_succ, Nat.mul_mod, ih]
      rcases hd3 with ⟨q, hq⟩
      have hm := Nat.mul_mod d q 2
      rw [← hq, h3odd] at hm
      by_cases h0 : d % 2 = 0
      · rw [h0] at hm; simp at hm
      · omega
    -- 奇数整除 2^k₀ 必为 1
    suffices ∀ m, d ∣ 2 ^ m → d = 1 from this k₀ hd2
    intro m
    induction m with
    | zero =>
      intro hd1
      rcases hd1 with ⟨q, hq⟩
      cases d with
      | zero => simp at hq
      | succ d' =>
        cases d' with
        | zero => rfl
        | succ d'' =>
          cases q with
          | zero => simp at hq
          | succ q' =>
            have hle := Nat.le_mul_of_pos_right (d'' + 2) (by omega : 0 < q' + 1)
            change 1 = (d'' + 2) * (q' + 1) at hq
            omega
    | succ m ih =>
      intro hdm
      rw [Nat.pow_succ, Nat.mul_comm] at hdm
      have hcop2 : ∀ t, t ∣ d → t ∣ 2 → t = 1 := by
        intro t htd ht2
        have ht_odd : t % 2 = 1 := by
          rcases htd with ⟨q, hq⟩
          have hm := Nat.mul_mod t q 2
          rw [← hq, hd_odd] at hm
          by_cases h0 : t % 2 = 0
          · rw [h0] at hm; simp at hm
          · omega
        rcases ht2 with ⟨q, hq⟩
        have ht_le : t ≤ 2 := by
          cases q with
          | zero => simp at hq
          | succ q' =>
            have hle := Nat.le_mul_of_pos_right t (by omega : 0 < q' + 1)
            change 2 = t * (q' + 1) at hq
            omega
        omega
      exact ih (euclid_coprime_dvd hcop2 hdm)
  constructor
  · intro d hdsub hd3
    have hd2 : d ∣ 2 ^ k₀ := by
      have h := Nat.dvd_add hdsub hd3
      have heq : (2 ^ k₀ - 3 ^ S₀) + 3 ^ S₀ = 2 ^ k₀ := by omega
      rwa [heq] at h
    exact hcop23 d hd2 hd3
  · intro d hdadd hd3
    rcases hdadd with ⟨q1, hq1⟩
    rcases hd3 with ⟨q2, hq2⟩
    have hq2_le : q2 ≤ q1 := by
      by_cases hd0 : d = 0
      · subst hd0
        have hpos3 : 0 < 3 ^ S₀ := Nat.pow_pos (by omega)
        simp at hq2
        omega
      · have hle : d * q2 ≤ d * q1 := by omega
        exact Nat.le_of_mul_le_mul_left hle (by omega)
    have hd2 : d ∣ 2 ^ k₀ := ⟨q1 - q2, by rw [Nat.mul_sub_left_distrib]; omega⟩
    exact hcop23 d hd2 ⟨q2, hq2⟩

/-- **2e. 对径分裂充要判据（无块边界对齐限制的完整比特级等价定理）**：
    对任意 `k₀, S₀ ≥ 1`（`3^{S₀} < 2^{k₀}`）与任意 `C₁, C₂ : Nat`，
    `(2^{2k₀} - 3^{2S₀}) ∣ (3^{S₀} · C₁ + 2^{k₀} · C₂)` 当且仅当
    `(2^{k₀} - 3^{S₀}) ∣ (C₁ + C₂)` 且 `(2^{k₀} + 3^{S₀}) ∣ natAbsDiff C₁ C₂`。 -/
theorem antipodal_split_iff_cycle_div {k₀ S₀ : Nat} (hk₀ : 1 ≤ k₀)
    (hlt : 3 ^ S₀ < 2 ^ k₀) (C₁ C₂ : Nat) :
    (2 ^ (2 * k₀) - 3 ^ (2 * S₀)) ∣ (3 ^ S₀ * C₁ + 2 ^ k₀ * C₂) ↔
      (2 ^ k₀ - 3 ^ S₀) ∣ (C₁ + C₂) ∧
      (2 ^ k₀ + 3 ^ S₀) ∣ natAbsDiff C₁ C₂ := by
  have hsplit := half_factors_split_and_coprime hk₀ hlt
  have hcop3 := coprime_pow3_denom_pm hlt
  let Dm := 2 ^ k₀ - 3 ^ S₀
  let Dp := 2 ^ k₀ + 3 ^ S₀
  have hprod : Dm * Dp = 2 ^ (2 * k₀) - 3 ^ (2 * S₀) := hsplit.1
  have hW_Dm : 3 ^ S₀ * C₁ + 2 ^ k₀ * C₂ = 3 ^ S₀ * (C₁ + C₂) + Dm * C₂ := by
    have h2 : 2 ^ k₀ = 3 ^ S₀ + Dm := by omega
    rw [h2, Nat.add_mul, Nat.mul_add]
    omega
  have hW_Dp_ge : C₂ ≤ C₁ →
      3 ^ S₀ * C₁ + 2 ^ k₀ * C₂ = 3 ^ S₀ * (C₁ - C₂) + Dp * C₂ := by
    intro hle
    have h2 : 2 ^ k₀ + 3 ^ S₀ = Dp := rfl
    rw [Nat.mul_sub_left_distrib]
    have hle' : 3 ^ S₀ * C₂ ≤ 3 ^ S₀ * C₁ := Nat.mul_le_mul_left _ hle
    have hdp : Dp * C₂ = 2 ^ k₀ * C₂ + 3 ^ S₀ * C₂ := by
      dsimp only [Dp]; rw [Nat.add_mul]
    omega
  have hW_Dp_le : C₁ ≤ C₂ →
      (3 ^ S₀ * C₁ + 2 ^ k₀ * C₂) + 3 ^ S₀ * (C₂ - C₁) = Dp * C₂ := by
    intro hle
    rw [Nat.mul_sub_left_distrib]
    have hle' : 3 ^ S₀ * C₁ ≤ 3 ^ S₀ * C₂ := Nat.mul_le_mul_left _ hle
    have hdp : Dp * C₂ = 2 ^ k₀ * C₂ + 3 ^ S₀ * C₂ := by
      dsimp only [Dp]; rw [Nat.add_mul]
    omega
  have hdvd_sub : ∀ {M A B : Nat}, M ∣ (A + B) → M ∣ B → M ∣ A := by
    intro M A B hAB hB
    rcases hAB with ⟨q1, hq1⟩
    rcases hB with ⟨q2, hq2⟩
    by_cases hM0 : M = 0
    · subst hM0; simp at hq1 hq2; exact ⟨0, by omega⟩
    · have hle : q2 ≤ q1 := by
        have : M * q2 ≤ M * q1 := by omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      exact ⟨q1 - q2, by rw [Nat.mul_sub_left_distrib]; omega⟩
  constructor
  · intro hD
    rw [← hprod] at hD
    have hDmW : Dm ∣ (3 ^ S₀ * C₁ + 2 ^ k₀ * C₂) :=
      Nat.dvd_trans (Nat.dvd_mul_right Dm Dp) hD
    have hDpW : Dp ∣ (3 ^ S₀ * C₁ + 2 ^ k₀ * C₂) :=
      Nat.dvd_trans (Nat.dvd_mul_left Dp Dm) hD
    constructor
    · rw [hW_Dm] at hDmW
      have h3C : Dm ∣ 3 ^ S₀ * (C₁ + C₂) := hdvd_sub hDmW (Nat.dvd_mul_right Dm C₂)
      exact euclid_coprime_dvd hcop3.1 h3C
    · unfold natAbsDiff
      by_cases h12 : C₁ ≤ C₂
      · simp only [h12, ↓reduceIte]
        have hsum := hW_Dp_le h12
        have hDpR : Dp ∣ (3 ^ S₀ * C₁ + 2 ^ k₀ * C₂) + 3 ^ S₀ * (C₂ - C₁) := by
          rw [hsum]; exact Nat.dvd_mul_right Dp C₂
        have h3C : Dp ∣ 3 ^ S₀ * (C₂ - C₁) := by
          rw [Nat.add_comm] at hDpR
          exact hdvd_sub hDpR hDpW
        exact euclid_coprime_dvd hcop3.2 h3C
      · simp only [h12, ↓reduceIte]
        have h21 : C₂ ≤ C₁ := by omega
        rw [hW_Dp_ge h21] at hDpW
        have h3C : Dp ∣ 3 ^ S₀ * (C₁ - C₂) := hdvd_sub hDpW (Nat.dvd_mul_right Dp C₂)
        exact euclid_coprime_dvd hcop3.2 h3C
  · rintro ⟨hDmC, hDpC⟩
    have hDmW : Dm ∣ (3 ^ S₀ * C₁ + 2 ^ k₀ * C₂) := by
      rw [hW_Dm]
      exact Nat.dvd_add (Nat.dvd_trans hDmC (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right Dm C₂)
    have hDpW : Dp ∣ (3 ^ S₀ * C₁ + 2 ^ k₀ * C₂) := by
      unfold natAbsDiff at hDpC
      by_cases h12 : C₁ ≤ C₂
      · simp only [h12, ↓reduceIte] at hDpC
        have hsum := hW_Dp_le h12
        have hDpR : Dp ∣ (3 ^ S₀ * C₁ + 2 ^ k₀ * C₂) + 3 ^ S₀ * (C₂ - C₁) := by
          rw [hsum]; exact Nat.dvd_mul_right Dp C₂
        exact hdvd_sub hDpR (Nat.dvd_trans hDpC (Nat.dvd_mul_left _ _))
      · simp only [h12, ↓reduceIte] at hDpC
        have h21 : C₂ ≤ C₁ := by omega
        rw [hW_Dp_ge h21]
        exact Nat.dvd_add (Nat.dvd_trans hDpC (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right Dp C₂)
    -- Dm 与 Dp 互素且分别整除 W ⇒ (Dm * Dp) ∣ W
    rcases hDmW with ⟨q, hq⟩
    rw [hq] at hDpW
    have hcop_sym : ∀ d, d ∣ Dp → d ∣ Dm → d = 1 := fun d h1 h2 => hsplit.2 d h2 h1
    have hDpq : Dp ∣ q := euclid_coprime_dvd hcop_sym hDpW
    rcases hDpq with ⟨t, ht⟩
    rw [← hprod]
    exact ⟨t, by rw [hq, ht]; ac_rfl⟩

/-! ## 第三节：任意奇素数 `q ≥ 3` 分圆升幂定理（LTE）与普遍素数分圆互素分裂 -/

/-- 纯 Nat 素数定义（无 Mathlib 依赖）。 -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- 三角数 `triSum n = 0 + 1 + ... + (n - 1)`（免除除法下溢）。 -/
def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => triSum n + n

/-- 对一切奇数 `2m + 1`，`triSum (2m + 1) = m * (2m + 1)` 精确被 `2m + 1` 整除！ -/
theorem triSum_odd (m : Nat) : triSum (2 * m + 1) = m * (2 * m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1]
    change triSum (2 * m + 1) + (2 * m + 1) + (2 * m + 2) = (m + 1) * (2 * m + 1 + 2)
    rw [ih, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- 二项式模 `q²` 线性化引理（纯 Nat 无减法）：
    `b * (b + q*c)^n = b^(n+1) + n * q * c * b^n + q^2 * R`。 -/
private theorem binomial_mod_sq_nat (b q c : Nat) :
    ∀ n : Nat, ∃ R : Nat,
      b * (b + q * c) ^ n = b ^ (n + 1) + n * q * c * b ^ n + q ^ 2 * R := by
  intro n
  induction n with
  | zero =>
    exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨n * c * c * b ^ n + (b + q * c) * R, ?_⟩
    have hstep : b * (b + q * c) ^ (n + 1) = (b + q * c) * (b * (b + q * c) ^ n) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hstep, hR]
    have hmul_expand :
        (b + q * c) * (b ^ (n + 1) + n * q * c * b ^ n + q ^ 2 * R) =
        b * b ^ (n + 1) + b * (n * q * c * b ^ n) + b * (q ^ 2 * R) +
        (q * c * b ^ (n + 1) + q * c * (n * q * c * b ^ n) + q * c * (q ^ 2 * R)) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    rw [hmul_expand]
    have h1 : b * b ^ (n + 1) = b ^ (n + 2) := by
      rw [Nat.pow_succ b (n + 1), Nat.mul_comm]
    have h2 : b * (n * q * c * b ^ n) + q * c * b ^ (n + 1) =
        (n + 1) * q * c * b ^ (n + 1) := by
      have ha : b * (n * q * c * b ^ n) = n * q * c * b ^ (n + 1) := by
        rw [Nat.pow_succ b n]; ac_rfl
      rw [ha, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have h3 : q * c * (n * q * c * b ^ n) = q ^ 2 * (n * c * c * b ^ n) := by
      rw [Nat.pow_succ q 1, Nat.pow_one]; ac_rfl
    have h4 : b * (q ^ 2 * R) + q * c * (q ^ 2 * R) = q ^ 2 * ((b + q * c) * R) := by
      rw [Nat.add_mul, Nat.mul_add]; ac_rfl
    rw [Nat.mul_add, ← h1, ← h2, ← h3, ← h4]
    omega

/-- 几何和模 `q²` 精确展开（纯 Nat 无减法）：
    `b² * geomSum (b + q*c) b n = n * b^(n+1) + triSum n * q * c * b^n + q^2 * Q`。 -/
private theorem geomSum_mod_sq_nat (b q c : Nat) :
    ∀ n : Nat, ∃ Q : Nat,
      b ^ 2 * geomSum (b + q * c) b n =
        n * b ^ (n + 1) + triSum n * q * c * b ^ n + q ^ 2 * Q := by
  intro n
  induction n with
  | zero =>
    exact ⟨0, by simp [geomSum, triSum]⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    obtain ⟨R, hR⟩ := binomial_mod_sq_nat b q c n
    refine ⟨b * R + b * Q, ?_⟩
    simp only [geomSum, triSum]
    rw [Nat.mul_add]
    have h1 : b ^ 2 * (b + q * c) ^ n = b * (b * (b + q * c) ^ n) := by
      rw [Nat.pow_succ b 1, Nat.pow_one]; ac_rfl
    have h2 : b ^ 2 * (b * geomSum (b + q * c) b n) = b * (b ^ 2 * geomSum (b + q * c) b n) := by
      ac_rfl
    rw [h1, h2, hR, hQ]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have ha : b * b ^ (n + 1) + b * (n * b ^ (n + 1)) = (n + 1) * b ^ (n + 1 + 1) := by
      have hx : b * b ^ (n + 1) = b ^ (n + 1 + 1) := by
        rw [Nat.pow_succ b (n + 1), Nat.mul_comm]
      have hy : b * (n * b ^ (n + 1)) = n * b ^ (n + 1 + 1) := by
        rw [Nat.pow_succ b (n + 1)]; ac_rfl
      rw [hx, hy, Nat.add_mul, Nat.one_mul]; omega
    have hb : b * (n * q * c * b ^ n) + b * (triSum n * q * c * b ^ n) =
        (triSum n + n) * q * c * b ^ (n + 1) := by
      have hx : b * (n * q * c * b ^ n) = n * q * c * b ^ (n + 1) := by
        rw [Nat.pow_succ b n]; ac_rfl
      have hy : b * (triSum n * q * c * b ^ n) = triSum n * q * c * b ^ (n + 1) := by
        rw [Nat.pow_succ b n]; ac_rfl
      rw [hx, hy, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
    have hc : b * (q ^ 2 * R) + b * (q ^ 2 * Q) = q ^ 2 * (b * R + b * Q) := by
      rw [Nat.mul_add]; ac_rfl
    omega

/-- **3a. 奇数分圆和模 `q²` 精确同余定理（覆盖一切奇数 `q ≥ 3`！）**：
    若 `q = 2m + 1`、`b ≤ a` 且 `q ∣ (a - b)`，则存在 `K : Nat` 使
    `b² · geomSum a b q = q · b^{q+1} + q² · K`。 -/
theorem odd_geomSum_mod_sq {a b m : Nat} (hle : b ≤ a)
    (hdvd : (2 * m + 1) ∣ (a - b)) :
    ∃ K : Nat, b ^ 2 * geomSum a b (2 * m + 1) =
      (2 * m + 1) * b ^ (2 * m + 2) + (2 * m + 1) ^ 2 * K := by
  rcases hdvd with ⟨c, hc⟩
  have ha : a = b + (2 * m + 1) * c := by omega
  rw [ha]
  obtain ⟨Q, hQ⟩ := geomSum_mod_sq_nat b (2 * m + 1) c (2 * m + 1)
  rw [triSum_odd m] at hQ
  refine ⟨m * c * b ^ (2 * m + 1) + Q, ?_⟩
  have hmid : m * (2 * m + 1) * (2 * m + 1) * c * b ^ (2 * m + 1) =
      (2 * m + 1) ^ 2 * (m * c * b ^ (2 * m + 1)) := by
    rw [Nat.pow_succ (2 * m + 1) 1, Nat.pow_one]; ac_rfl
  have hexp : 2 * m + 1 + 1 = 2 * m + 2 := by omega
  rw [hQ, hmid, hexp, Nat.mul_add]
  omega

/-- 辅助：若 `∀ d, d ∣ x → d ∣ y → d = 1`，则 `x` 与 `y^n` 互素。 -/
private theorem coprime_pow_right {x y : Nat}
    (hcop : ∀ d, d ∣ x → d ∣ y → d = 1) :
    ∀ n d, d ∣ x → d ∣ y ^ n → d = 1 := by
  intro n
  induction n with
  | zero =>
    intro d _ hd1
    rcases hd1 with ⟨q, hq⟩
    cases d with
    | zero => simp at hq
    | succ d' =>
      cases d' with
      | zero => rfl
      | succ d'' =>
        cases q with
        | zero => simp at hq
        | succ q' =>
          have hle := Nat.le_mul_of_pos_right (d'' + 2) (by omega : 0 < q' + 1)
          change 1 = (d'' + 2) * (q' + 1) at hq
          omega
  | succ n ih =>
    intro d hdx hdp
    rw [Nat.pow_succ] at hdp
    have hcop_dy : ∀ t, t ∣ d → t ∣ y → t = 1 := fun t htd hty =>
      hcop t (Nat.dvd_trans htd hdx) hty
    have hdn : d ∣ y ^ n := by
      rw [Nat.mul_comm] at hdp
      exact euclid_coprime_dvd hcop_dy hdp
    exact ih d hdx hdn

/-- **3b. 任意奇数 `q ≥ 3` 分圆精确 1 阶升幂定理（LTE `v_q(Φ_q) = 1`）**：
    若 `q = 2m + 1 ≥ 3`、`b ≤ a`、`q ∣ (a - b)` 且 `gcd(q, b) = 1`，则：
    `q ∣ geomSum a b q` 且 `¬ (q^2 ∣ geomSum a b q)`！ -/
theorem odd_cyclotomic_lte_v1 {a b m : Nat} (hm : 1 ≤ m) (hle : b ≤ a)
    (hdvd : (2 * m + 1) ∣ (a - b))
    (hcop_qb : ∀ d, d ∣ (2 * m + 1) → d ∣ b → d = 1) :
    (2 * m + 1) ∣ geomSum a b (2 * m + 1) ∧
    ¬ ((2 * m + 1) ^ 2 ∣ geomSum a b (2 * m + 1)) := by
  let q := 2 * m + 1
  obtain ⟨K, hK⟩ := odd_geomSum_mod_sq hle hdvd
  have hcop_qb2 : ∀ d, d ∣ q → d ∣ b ^ 2 → d = 1 := coprime_pow_right hcop_qb 2
  constructor
  · have hq_rhs : q ∣ b ^ 2 * geomSum a b q := by
      rw [hK]
      have hq2 : q ∣ q ^ 2 := by rw [Nat.pow_succ q 1, Nat.pow_one]; exact Nat.dvd_mul_right q q
      exact Nat.dvd_add (Nat.dvd_mul_right q _) (Nat.dvd_trans hq2 (Nat.dvd_mul_right _ K))
    exact euclid_coprime_dvd hcop_qb2 hq_rhs
  · intro hq2
    have hq2_lhs : q ^ 2 ∣ b ^ 2 * geomSum a b q := Nat.dvd_trans hq2 (Nat.dvd_mul_left _ _)
    rw [hK] at hq2_lhs
    -- 得 q^2 ∣ q * b^(2m+2)
    rcases hq2_lhs with ⟨t, ht⟩
    have hle_Kt : K ≤ t := by
      have hq2_pos : 0 < q ^ 2 := Nat.pow_pos (by omega : 0 < q)
      have : q ^ 2 * K ≤ q ^ 2 * t := by dsimp only [q] at ht ⊢; omega
      exact Nat.le_of_mul_le_mul_left this hq2_pos
    have hq2_b : q ^ 2 ∣ q * b ^ (2 * m + 2) :=
      ⟨t - K, by rw [Nat.mul_sub_left_distrib]; dsimp only [q] at ht ⊢; omega⟩
    rcases hq2_b with ⟨s, hs⟩
    have hqb : q ∣ b ^ (2 * m + 2) := by
      refine ⟨s, ?_⟩
      have hs' : q * b ^ (2 * m + 2) = q * (q * s) := by
        rw [Nat.pow_succ q 1, Nat.pow_one] at hs
        rw [hs]; ac_rfl
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hs'
    have hq1 : q = 1 := coprime_pow_right hcop_qb (2 * m + 2) q (Nat.dvd_refl q) hqb
    omega

/-- **3c. 普遍素数分圆互素分裂主定理（将 Round 8 的 `{2, 3}`-光滑推广至一切素数 `q`！）**：
    对任意素数 `q` 与任意 `k₀, S₀ ≥ 1`（`3^{S₀} < 2^{k₀}`），记 `D₀ = 2^{k₀} - 3^{S₀}`、`Φ = geomSum (2^{k₀}) (3^{S₀}) q`：
    - 若 `¬ (q ∣ D₀)`，则 `D₀` 与 `Φ` **无条件互素**；
    - 若 `q ∣ D₀`，则 `q` 必为 `≥ 5` 的奇素数，`q ∣ Φ`，`¬ (q ∣ Φ / q)`，
      且去 `q` 本原分圆因子 `Φ / q` 与 `D₀` **无条件互素**（同时 `(D₀ * q) * (Φ / q) = 2^{q k₀} - 3^{q S₀}`）！ -/
theorem prime_cyclotomic_coprime_split {q k₀ S₀ : Nat}
    (hq : IsPrimeNat q) (hk₀ : 1 ≤ k₀) (hS₀ : 1 ≤ S₀) (hlt : 3 ^ S₀ < 2 ^ k₀) :
    let D₀ := 2 ^ k₀ - 3 ^ S₀
    let Φ := geomSum (2 ^ k₀) (3 ^ S₀) q
    (¬ (q ∣ D₀) → ∀ d, d ∣ D₀ → d ∣ Φ → d = 1) ∧
    (q ∣ D₀ →
      5 ≤ q ∧
      q ∣ Φ ∧
      ¬ (q ∣ (Φ / q)) ∧
      (∀ d, d ∣ D₀ → d ∣ (Φ / q) → d = 1) ∧
      (D₀ * q) * (Φ / q) = 2 ^ (q * k₀) - 3 ^ (q * S₀)) := by
  dsimp only
  let D₀ := 2 ^ k₀ - 3 ^ S₀
  let Φ := geomSum (2 ^ k₀) (3 ^ S₀) q
  constructor
  · intro hndvd d hd1 hd2
    have hdq : d ∣ q := geomSum_gcd_dvd_g hk₀ hS₀ hlt hd1 hd2
    rcases hq.2 d hdq with rfl | rfl
    · rfl
    · exact absurd hd1 hndvd
  · intro hqD
    -- q 整除 D₀ ⇒ q 既不是 2 也不是 3，且 q ≥ 2 为素数 ⇒ q ≥ 5 且 q 为奇数
    have hD_odd : D₀ % 2 = 1 := by
      have h2e : 2 ^ k₀ % 2 = 0 := by
        have hk' : k₀ = (k₀ - 1) + 1 := by omega
        rw [hk', Nat.pow_succ]; omega
      have h3o : 3 ^ S₀ % 2 = 1 := by
        clear hlt hqD hS₀ D₀ Φ
        induction S₀ with
        | zero => simp
        | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
      omega
    have hD_n3 : D₀ % 3 ≠ 0 := by
      have h3z : 3 ^ S₀ % 3 = 0 := by
        have hS' : S₀ = (S₀ - 1) + 1 := by omega
        rw [hS', Nat.pow_succ]; omega
      have h2n3 : 2 ^ k₀ % 3 ≠ 0 := by
        clear hlt hqD hD_odd hk₀ h3z D₀ Φ
        induction k₀ with
        | zero => simp
        | succ m ih =>
          rw [Nat.pow_succ, Nat.mul_mod]
          omega
      omega
    have hq_odd : q % 2 = 1 := by
      rcases hqD with ⟨c, hc⟩
      have hm := Nat.mul_mod q c 2
      rw [← hc, hD_odd] at hm
      by_cases h0 : q % 2 = 0
      · rw [h0] at hm; simp at hm
      · omega
    have hq_n3 : q % 3 ≠ 0 := by
      intro h3
      rcases hqD with ⟨c, hc⟩
      have hm := Nat.mul_mod q c 3
      rw [← hc, h3] at hm
      simp at hm
      exact hD_n3 hm
    have hq_ge5 : 5 ≤ q := by
      have := hq.1
      omega
    let m := q / 2
    have hq_eq : q = 2 * m + 1 := by omega
    have hcop_q3 : ∀ d, d ∣ q → d ∣ 3 ^ S₀ → d = 1 := by
      intro d hdq hd3
      rcases hq.2 d hdq with hd1 | hdeq
      · exact hd1
      · -- d = q 且 q ∣ 3^S₀ 与 q 素数、q % 3 ≠ 0 矛盾
        exfalso
        rw [hdeq] at hd3
        suffices ∀ t, q ∣ 3 ^ t → False from this S₀ hd3
        intro t
        induction t with
        | zero =>
          intro hq1
          rcases hq1 with ⟨c, hc⟩
          cases c with
          | zero => simp at hc
          | succ c' =>
            have hle := Nat.le_mul_of_pos_right q (by omega : 0 < c' + 1)
            change 1 = q * (c' + 1) at hc
            omega
        | succ t ih =>
          intro hqt
          rw [Nat.pow_succ, Nat.mul_comm] at hqt
          have hcop_q3_1 : ∀ u, u ∣ q → u ∣ 3 → u = 1 := by
            intro u huq hu3
            rcases hq.2 u huq with hu1 | hueq
            · exact hu1
            · rw [hueq] at hu3
              rcases hu3 with ⟨c, hc⟩
              have hq_le : q ≤ 3 := by
                cases c with
                | zero => simp at hc
                | succ c' =>
                  have hle := Nat.le_mul_of_pos_right q (by omega : 0 < c' + 1)
                  change 3 = q * (c' + 1) at hc
                  omega
              omega
          exact ih (euclid_coprime_dvd hcop_q3_1 hqt)
    have hlte : q ∣ Φ ∧ ¬ (q ^ 2 ∣ Φ) := by
      have hdvd' : (2 * m + 1) ∣ (2 ^ k₀ - 3 ^ S₀) := by rwa [← hq_eq]
      have hcop' : ∀ d, d ∣ (2 * m + 1) → d ∣ 3 ^ S₀ → d = 1 := by
        intro d h1 h2; rw [← hq_eq] at h1; exact hcop_q3 d h1 h2
      have h := odd_cyclotomic_lte_v1 (by omega : 1 ≤ m) (Nat.le_of_lt hlt) hdvd' hcop'
      rwa [← hq_eq] at h
    have hq_ndvd_quot : ¬ (q ∣ (Φ / q)) := by
      intro hdiv
      rcases hdiv with ⟨t, ht⟩
      rcases hlte.1 with ⟨u, hu⟩
      have hqu : Φ / q = u := by
        rw [hu, Nat.mul_div_right u (by omega : 0 < q)]
      rw [hqu] at ht
      apply hlte.2
      exact ⟨t, by rw [hu, ht, Nat.pow_succ q 1, Nat.pow_one]; ac_rfl⟩
    have hcop_quot : ∀ d, d ∣ D₀ → d ∣ (Φ / q) → d = 1 := by
      intro d hd1 hd2
      have hdPhi : d ∣ Φ := by
        rcases hlte.1 with ⟨u, hu⟩
        have hqu : Φ / q = u := by rw [hu, Nat.mul_div_right u (by omega : 0 < q)]
        rw [hqu] at hd2
        rw [hu]
        exact Nat.dvd_trans hd2 (Nat.dvd_mul_left u q)
      have hdq : d ∣ q := geomSum_gcd_dvd_g hk₀ hS₀ hlt hd1 hdPhi
      rcases hq.2 d hdq with rfl | rfl
      · rfl
      · exact absurd hd2 hq_ndvd_quot
    have hprod_eq : (D₀ * q) * (Φ / q) = 2 ^ (q * k₀) - 3 ^ (q * S₀) := by
      rcases hlte.1 with ⟨u, hu⟩
      have hqu : Φ / q = u := by rw [hu, Nat.mul_div_right u (by omega : 0 < q)]
      rw [hqu]
      have hmul := geomSum_mul_sub (2 ^ k₀) (3 ^ S₀) (Nat.le_of_lt hlt) q
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k₀ q, Nat.mul_comm S₀ q] at hmul
      calc (D₀ * q) * u = D₀ * (q * u) := by ac_rfl
        _ = D₀ * Φ := by rw [← hu]
        _ = 2 ^ (q * k₀) - 3 ^ (q * S₀) := hmul
    exact ⟨hq_ge5, hlte.1, hq_ndvd_quot, hcop_quot, hprod_eq⟩

/-! ## 第四节：Catalan `2`-adic 分母障碍与非平凡循环素因子模 8 锁死定理 -/

/-- **4a. `3^S` 模 8 周期律与 `3^S + 1` 的 2-adic 估值上限 `≤ 2`**：
    对一切 `S : Nat`，`3^S % 8 = if S % 2 = 0 then 1 else 3`，故永不被 `8` 整除！ -/
theorem pow3_mod8_and_add_one_not_dvd_8 (S : Nat) :
    3 ^ S % 8 = (if S % 2 = 0 then 1 else 3) ∧ ¬ (8 ∣ (3 ^ S + 1)) := by
  have hmod : 3 ^ S % 8 = (if S % 2 = 0 then 1 else 3) := by
    induction S with
    | zero => rfl
    | succ m ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      by_cases hm : m % 2 = 0
      · have h1 : (m + 1) % 2 ≠ 0 := by omega
        rw [if_pos hm] at ih
        rw [if_neg h1, ih]
      · have h1 : (m + 1) % 2 = 0 := by omega
        rw [if_neg hm] at ih
        rw [if_pos h1, ih]
  refine ⟨hmod, ?_⟩
  intro h8
  rcases h8 with ⟨q, hq⟩
  by_cases hS : S % 2 = 0
  · rw [if_pos hS] at hmod; omega
  · rw [if_neg hS] at hmod; omega

/-- **4b. Catalan `(2, 3)` 精确唯一性**：对 `S ≥ 1`，`2^k = 3^S + 1 ↔ k = 2 ∧ S = 1`。
    （注：与之对比，$3n-1$ 侧的 `3^S - 2^k = 1` 在 `S = 2, k = 3` 成立，因为 `8 ∣ (3^2 - 1)`！） -/
theorem pow2_eq_pow3_add_one_iff (k S : Nat) (hS : 1 ≤ S) :
    2 ^ k = 3 ^ S + 1 ↔ k = 2 ∧ S = 1 := by
  constructor
  · intro heq
    have hk_le2 : k ≤ 2 := by
      by_cases hge : 3 ≤ k
      · exfalso
        have h8 : 8 ∣ 2 ^ k := by
          have hk' : k = (k - 3) + 3 := by omega
          rw [hk', Nat.pow_add]
          exact Nat.dvd_mul_left 8 _
        rw [heq] at h8
        exact (pow3_mod8_and_add_one_not_dvd_8 S).2 h8
      · omega
    have h3ge : 3 ≤ 3 ^ S := by
      have hS' : S = (S - 1) + 1 := by omega
      rw [hS', Nat.pow_succ]
      have hpos : 0 < 3 ^ (S - 1) := Nat.pow_pos (by omega)
      omega
    have hk2 : k = 2 := by
      match k with
      | 0 => simp at heq; omega
      | 1 => simp at heq; omega
      | 2 => rfl
      | k' + 3 => omega
    subst hk2
    have h3eq : 3 ^ S = 3 := by omega
    have hS1 : S = 1 := by
      by_cases h2 : 2 ≤ S
      · have hle : 3 ^ 2 ≤ 3 ^ S := Nat.pow_le_pow_right (by omega) h2
        omega
      · omega
    exact ⟨rfl, hS1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **4c. 非平凡循环分母下界与模 8 锁死定理（覆盖任意块数 `m ≥ 1`！）**：
    对一切满足 `3^S < 2^k`、`1 ≤ S` 且 `(k, S) ≠ (2, 1)` 的指数对（特别地，对任意非平凡 `m`-块循环），
    必有 `3 ≤ k`、`5 ≤ 2^k - 3^S`，且 `(2^k - 3^S) % 8 = if S % 2 = 0 then 7 else 5`！ -/
theorem denom_mod8_and_ge_five {k S : Nat} (hS : 1 ≤ S) (hlt : 3 ^ S < 2 ^ k)
    (hne : ¬ (k = 2 ∧ S = 1)) :
    3 ≤ k ∧
    5 ≤ 2 ^ k - 3 ^ S ∧
    (2 ^ k - 3 ^ S) % 8 = (if S % 2 = 0 then 7 else 5) := by
  have h3ge : 3 ≤ 3 ^ S := by
    have hS' : S = (S - 1) + 1 := by omega
    rw [hS', Nat.pow_succ]
    have hpos : 0 < 3 ^ (S - 1) := Nat.pow_pos (by omega)
    omega
  have hk3 : 3 ≤ k := by
    match k with
    | 0 => simp at hlt; omega
    | 1 => simp at hlt; omega
    | 2 =>
      exfalso
      have h3lt4 : 3 ^ S < 4 := hlt
      have hS1 : S = 1 := by
        by_cases h2 : 2 ≤ S
        · have hle : 3 ^ 2 ≤ 3 ^ S := Nat.pow_le_pow_right (by omega) h2
          omega
        · omega
      exact hne ⟨rfl, hS1⟩
    | k' + 3 => omega
  have h2_mod8 : 2 ^ k % 8 = 0 := by
    have hk' : k = (k - 3) + 3 := by omega
    rw [hk', Nat.pow_add]
    omega
  have h3_mod8 := (pow3_mod8_and_add_one_not_dvd_8 S).1
  have hD_mod8 : (2 ^ k - 3 ^ S) % 8 = (if S % 2 = 0 then 7 else 5) := by
    by_cases hSe : S % 2 = 0
    · rw [if_pos hSe] at h3_mod8 ⊢
      omega
    · rw [if_neg hSe] at h3_mod8 ⊢
      omega
  have hge5 : 5 ≤ 2 ^ k - 3 ^ S := by
    by_cases hSe : S % 2 = 0
    · rw [if_pos hSe] at hD_mod8; omega
    · rw [if_neg hSe] at hD_mod8; omega
  exact ⟨hk3, hge5, hD_mod8⟩

/-- 辅助：任何 `≥ 2` 且 `% 8 ≠ 1` 的奇数必含至少一个满足 `p % 8 ≠ 1` 的素因子。 -/
private theorem exists_prime_not_1mod8_aux :
    ∀ N D : Nat, D ≤ N → 2 ≤ D → D % 2 = 1 → D % 8 ≠ 1 →
      ∃ p, IsPrimeNat p ∧ p ∣ D ∧ p % 8 ≠ 1 := by
  intro N
  induction N with
  | zero => intro D hle h2; omega
  | succ N ih =>
    intro D hle h2 hodd hmod
    by_cases hpr : ∀ d, d ∣ D → d = 1 ∨ d = D
    · exact ⟨D, ⟨h2, hpr⟩, Nat.dvd_refl D, hmod⟩
    · -- 存在真因子 2 ≤ d < D
      have hex : ∃ d, d ∣ D ∧ d ≠ 1 ∧ d ≠ D := by
        apply Classical.byContradiction
        intro hno
        apply hpr
        intro d hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases hD : d = D
          · exact Or.inr hD
          · exact False.elim (hno ⟨d, hd, h1, hD⟩)
      obtain ⟨a, haD, ha1, haD_ne⟩ := hex
      rcases haD with ⟨b, hb⟩
      have ha_ge2 : 2 ≤ a := by
        cases a with
        | zero => simp at hb; omega
        | succ a' =>
          cases a' with
          | zero => exact absurd rfl ha1
          | succ _ => omega
      have hb_ge2 : 2 ≤ b := by
        cases b with
        | zero => simp at hb; omega
        | succ b' =>
          cases b' with
          | zero => rw [Nat.mul_one] at hb; exact absurd hb.symm haD_ne
          | succ _ => omega
      have ha_lt : a < D := by
        have hmul : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb_ge2
        omega
      have hb_lt : b < D := by
        have hmul : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha_ge2
        omega
      have hab_odd : a % 2 = 1 ∧ b % 2 = 1 := by
        have hm := Nat.mul_mod a b 2
        rw [← hb, hodd] at hm
        by_cases ha0 : a % 2 = 0
        · rw [ha0] at hm; simp at hm
        · by_cases hb0 : b % 2 = 0
          · rw [hb0] at hm; simp at hm
          · omega
      by_cases ha8 : a % 8 ≠ 1
      · obtain ⟨p, hp, hpa, hp8⟩ := ih a (by omega) ha_ge2 hab_odd.1 ha8
        exact ⟨p, hp, Nat.dvd_trans hpa ⟨b, hb⟩, hp8⟩
      · have hb8 : b % 8 ≠ 1 := by
          intro hb1
          have ha1' : a % 8 = 1 := by omega
          have hm := Nat.mul_mod a b 8
          rw [← hb, ha1', hb1] at hm
          exact hmod hm
        obtain ⟨p, hp, hpb, hp8⟩ := ih b (by omega) hb_ge2 hab_odd.2 hb8
        exact ⟨p, hp, Nat.dvd_trans hpb ⟨a, by rw [hb, Nat.mul_comm]⟩, hp8⟩

/-- **4d. 非平凡 `m`-块循环分母素因子模 8 锁死主定理**：
    对一切满足 `3^S < 2^k`、`2^k - 3^S < waveSum bs`（即非平凡循环）且块参数全正的块表 `bs`，
    分母 `D = 2^k - 3^S` 必满足 `5 ≤ D`、`D % 8 ∈ {5, 7}`，且必存在至少一个素因子 `p ∣ D` 满足 `p % 8 ≠ 1`！ -/
theorem nontrivial_cycle_denom_has_prime_not_1mod8 (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e)
    (hlt : 3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs))
    (hgt : 2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs) < waveSum (b0 :: bs)) :
    let D := 2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)
    5 ≤ D ∧
    (D % 8 = 5 ∨ D % 8 = 7) ∧
    ∃ p, IsPrimeNat p ∧ p ∣ D ∧ p % 8 ≠ 1 := by
  dsimp only
  let k := sumRE (b0 :: bs)
  let S := sumR (b0 :: bs)
  let D := 2 ^ k - 3 ^ S
  have hb0 := hpos b0 (List.Mem.head bs)
  have hS_pos : 1 ≤ S := by
    dsimp only [S, sumR]; omega
  have hne : ¬ (k = 2 ∧ S = 1) := by
    rintro ⟨hk2, hS1⟩
    -- sumR (b0 :: bs) = 1 且 sumRE (b0 :: bs) = 2 迫使 bs = [] 且 b0.r = 1, b0.e = 1
    cases bs with
    | nil =>
      dsimp only [S, k, sumR, sumRE] at hS1 hk2
      have hr1 : b0.r = 1 := by omega
      have he1 : b0.e = 1 := by omega
      have hW1 : waveSum [b0] = 1 := by
        simp [waveSum, sumR, hr1]
      have hD1 : 2 ^ sumRE [b0] - 3 ^ sumR [b0] = 1 := by
        simp [sumRE, sumR, hr1, he1]
      omega
    | cons b1 rest =>
      have hb1 := hpos b1 (List.Mem.tail b0 (List.Mem.head rest))
      dsimp only [S, sumR] at hS1
      omega
  obtain ⟨_, hge5, hmod8⟩ := denom_mod8_and_ge_five hS_pos hlt hne
  have hmod_or : D % 8 = 5 ∨ D % 8 = 7 := by
    by_cases hSe : S % 2 = 0
    · rw [if_pos hSe] at hmod8; exact Or.inr hmod8
    · rw [if_neg hSe] at hmod8; exact Or.inl hmod8
  have hD_odd : D % 2 = 1 := by rcases hmod_or with h | h <;> omega
  have hD_ne1 : D % 8 ≠ 1 := by rcases hmod_or with h | h <;> omega
  exact ⟨hge5, hmod_or, exists_prime_not_1mod8_aux D D (Nat.le_refl D) (by omega) hD_odd hD_ne1⟩

end CollatzResearch
