import CollatzResearch.Core
import CollatzResearch.BlockCircuit
import CollatzResearch.BlockCircuitAdvanced
import CollatzResearch.BlockCircuitGeneral
import CollatzResearch.BlockCircuitExact
import CollatzResearch.Half1Reduction
import CollatzResearch.WaveCocycleLTE
import CollatzResearch.WaveCyclotomicRepulsion

namespace CollatzResearch

/-!
# Round 9：半壁 I/II 大统一恒等式、选票校正项精确上界、完整 3-adic 估值三分律、模 M 闭合回路与二进制进位界

本模块全部在纯 Lean 4 内核中（零 Mathlib、零 `sorry`、**零穷举法**）形式化以下五大结构性成果：
1. **半壁 I / II 大统一恒等式**（`validChain_trajectory_eq_waveSum`）：
   沿任意合法 `m`-块链 `ValidChain (b0 :: bs) r_end u_end`（起点 `x₀ = 2^b0.r * b0.u - 1`，步数 `K = sumRE (b0 :: bs)`），
   精确成立 `iterT K x₀ = 2^r_end * u_end - 1`、`oddCount K x₀ = sumR (b0 :: bs)` 与 **`correctionTerm K x₀ = waveSum (b0 :: bs)`**！
2. **选票校正项指数锐化上界与轨道上限**（`inEK_correctionTerm_upper_bound`, `inEK_orbit_upper_bound`）：
   对一切 `K ≥ 1` 与任意 `n ∈ E_K`，纯结构归纳证出：
     `2 * correctionTerm K n < oddCount K n * 3^(oddCount K n)`
   从而 `2^(K + 1) * iterT K n < (2 * n + K) * 3^(oddCount K n)`（较通用界指数级锐化！）。
3. **完整 3-adic 估值三分律与精确进位取消判据**（`ExactV3`, `lte_3_exactV3`, `block_transition_v3_trichotomy`）：
   在块跃迁 `2^(e + r') * u' + 1 = 3^r * u + 2^e`（`e = 2*a`, `ExactV3 vu u`, `ExactV3 va a`）中，
   严格给出 `va + 1 < r + vu`、`r + vu < va + 1`、`va + 1 = r + vu` 三支的精确 `v₃(u')` 定律（含共振支的模 3 首数字取消充要条件！）。
4. **任意因子 `M ∣ (2^k - 3^S)` 模环闭合回路代数**（`modWaveSum`, `modWaveSum_eq_waveSum_mod`, `mod_M_waveSum_zero_iff_rotate_all`）：
   形式化任意模数 `M ∣ D`（含一切素因子 `p ∣ D`）上的波浪和闭合回路及其旋转不变性。
5. **二进制汉明权次可加性（Kummer 进位非负性）与 `n ≡ 3 (mod 4)` 进位损耗界**（`hammingWeight_add_le`, `hammingWeight_T_mod4_eq3`）：
   对任意 `a, b`，`s₂(a + b) ≤ s₂(a) + s₂(b)`；对任意 `n ≡ 3 (mod 4)`，`s₂(T(n)) + 1 ≤ 2 * s₂(n)`。
-/

/-! ## 第一节：半壁 I 与半壁 II 大统一恒等式（`correctionTerm = waveSum`） -/

private theorem iterT_add_r9 (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

private theorem oddCount_add (a b n : Nat) :
    oddCount (a + b) n = oddCount a n + oddCount b (iterT a n) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    have hadd : a + (b + 1) = (a + b) + 1 := by omega
    rw [hadd]
    change oddCount (a + b) n + parity (a + b) n =
      oddCount a n + (oddCount b (iterT a n) + parity b (iterT a n))
    rw [ih]
    unfold parity
    rw [iterT_add_r9]
    omega

private theorem oddCount_odd_run (r : Nat) :
    ∀ {x u : Nat}, 1 ≤ u → x + 1 = 2 ^ r * u → oddCount r x = r := by
  induction r with
  | zero => intro _ _ _ _; rfl
  | succ r ih =>
    intro x u hu hx
    have hpow : 2 ^ (r + 1) * u = 2 * (2 ^ r * u) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc]
    have hx_odd : x % 2 = 1 := by
      rw [hpow] at hx; omega
    have hstep : T x + 1 = 2 ^ r * (3 * u) := by
      rw [hpow] at hx
      have ht := T_add_one_of_two_mul hx
      rw [ht]; ac_rfl
    have hoc1 : oddCount 1 x = 1 := by simp [oddCount, parity, iterT, hx_odd]
    have hsplit : r + 1 = 1 + r := by omega
    rw [hsplit, oddCount_add, hoc1]
    have hiter1 : iterT 1 x = T x := rfl
    rw [hiter1, ih (by omega : 1 ≤ 3 * u) hstep]

private theorem oddCount_even_run (e : Nat) :
    ∀ {y z : Nat}, y = 2 ^ e * z → oddCount e y = 0 := by
  induction e with
  | zero => intro _ _ _; rfl
  | succ e ih =>
    intro y z hy
    have hpow : 2 ^ (e + 1) * z = 2 * (2 ^ e * z) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    rw [hpow] at hy
    have hy_even : y % 2 = 0 := by omega
    have hoc1 : oddCount 1 y = 0 := by simp [oddCount, parity, iterT, hy_even]
    have hsplit : e + 1 = 1 + e := by omega
    rw [hsplit, oddCount_add, hoc1]
    have hiter1 : iterT 1 y = 2 ^ e * z := by
      change T y = 2 ^ e * z
      rw [hy, T_even]
    rw [hiter1, ih rfl]

private theorem validChain_iterT_and_oddCount :
    ∀ (bs : List Block) (b0 : Block) (r_end u_end : Nat),
      ValidChain (b0 :: bs) r_end u_end →
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      1 ≤ r_end → 1 ≤ u_end →
      iterT (sumRE (b0 :: bs)) (2 ^ b0.r * b0.u - 1) = 2 ^ r_end * u_end - 1 ∧
      oddCount (sumRE (b0 :: bs)) (2 ^ b0.r * b0.u - 1) = sumR (b0 :: bs) := by
  intro bs
  induction bs with
  | nil =>
    intro b0 r_end u_end hval hall hr_end hu_end
    have hb0 := hall b0 (List.mem_cons_self _ _)
    have h2r0 : 1 ≤ 2 ^ b0.r := Nat.pow_pos (by decide)
    have h2re : 1 ≤ 2 ^ r_end := Nat.pow_pos (by decide)
    have hx0_ge : 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_pos h2r0 (by omega)
    have hxe_ge : 1 ≤ 2 ^ r_end * u_end := Nat.mul_pos h2re (by omega)
    have hx0_add : (2 ^ b0.r * b0.u - 1) + 1 = 2 ^ b0.r * b0.u := by omega
    have hodd_run := odd_run_exact b0.r hb0.2.2 hx0_add
    have heven_arg : iterT b0.r (2 ^ b0.r * b0.u - 1) = 2 ^ b0.e * (2 ^ r_end * u_end - 1) := by
      have hmul : 2 ^ b0.e * ((2 ^ r_end * u_end - 1) + 1) = 2 ^ (b0.e + r_end) * u_end := by
        rw [show 2 ^ r_end * u_end - 1 + 1 = 2 ^ r_end * u_end by omega, ← Nat.mul_assoc, ← Nat.pow_add]
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have htr := hval.2
      omega
    have heven_run := even_run_exact b0.e heven_arg
    have hoc_odd := oddCount_odd_run b0.r hb0.2.2 hx0_add
    have hoc_even := oddCount_even_run b0.e heven_arg
    simp only [sumRE, sumR, Nat.add_zero]
    rw [iterT_add_r9, oddCount_add, hoc_odd, hoc_even, heven_run, Nat.add_zero]
    exact ⟨rfl, rfl⟩
  | cons b1 rest ih =>
    intro b0 r_end u_end hval hall hr_end hu_end
    have hb0 := hall b0 (List.mem_cons_self _ _)
    have hb1 := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
    have hx0_ge : 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have hx1_ge : 1 ≤ 2 ^ b1.r * b1.u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have hx0_add : (2 ^ b0.r * b0.u - 1) + 1 = 2 ^ b0.r * b0.u := by omega
    have hodd_run := odd_run_exact b0.r hb0.2.2 hx0_add
    have heven_arg : iterT b0.r (2 ^ b0.r * b0.u - 1) = 2 ^ b0.e * (2 ^ b1.r * b1.u - 1) := by
      have hmul : 2 ^ b0.e * ((2 ^ b1.r * b1.u - 1) + 1) = 2 ^ (b0.e + b1.r) * b1.u := by
        rw [show 2 ^ b1.r * b1.u - 1 + 1 = 2 ^ b1.r * b1.u by omega, ← Nat.mul_assoc, ← Nat.pow_add]
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have htr := hval.2.1
      omega
    have hstep_iter : iterT (b0.r + b0.e) (2 ^ b0.r * b0.u - 1) = 2 ^ b1.r * b1.u - 1 := by
      rw [iterT_add_r9, even_run_exact b0.e heven_arg]
    have hstep_oc : oddCount (b0.r + b0.e) (2 ^ b0.r * b0.u - 1) = b0.r := by
      rw [oddCount_add, oddCount_odd_run b0.r hb0.2.2 hx0_add, oddCount_even_run b0.e heven_arg, Nat.add_zero]
    have hall_tail : ∀ b ∈ b1 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u :=
      fun b hb => hall b (List.mem_cons_of_mem _ hb)
    have htail := ih b1 r_end u_end hval.2.2 hall_tail hr_end hu_end
    change iterT ((b0.r + b0.e) + sumRE (b1 :: rest)) (2 ^ b0.r * b0.u - 1) = 2 ^ r_end * u_end - 1 ∧
      oddCount ((b0.r + b0.e) + sumRE (b1 :: rest)) (2 ^ b0.r * b0.u - 1) = b0.r + sumR (b1 :: rest)
    rw [iterT_add_r9, oddCount_add, hstep_iter, hstep_oc, htail.1, htail.2]
    exact ⟨rfl, rfl⟩

/-- **1. 半壁 I / II 大统一主定理**：
    沿任意合法 `m`-块链 `ValidChain (b0 :: bs) r_end u_end`，
    `Core.lean` 的轨道校正项 `correctionTerm` 与 `BlockCircuitGeneral.lean` 的规范波浪和 `waveSum` **逐点恒等**！ -/
theorem validChain_trajectory_eq_waveSum (b0 : Block) (bs : List Block) (r_end u_end : Nat)
    (hval : ValidChain (b0 :: bs) r_end u_end)
    (hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hr_end : 1 ≤ r_end) (hu_end : 1 ≤ u_end) :
    let x₀ := 2 ^ b0.r * b0.u - 1
    let K := sumRE (b0 :: bs)
    iterT K x₀ = 2 ^ r_end * u_end - 1 ∧
    oddCount K x₀ = sumR (b0 :: bs) ∧
    correctionTerm K x₀ = waveSum (b0 :: bs) := by
  intro x₀ K
  have hio := validChain_iterT_and_oddCount bs b0 r_end u_end hval hall hr_end hu_end
  have htr := trajectory_identity K x₀
  have hsaw := sawtooth_prefix_identity b0 bs r_end u_end (hall b0 (List.mem_cons_self _ _)).2.2 hu_end hval
  rw [hio.1, hio.2] at htr
  refine ⟨hio.1, hio.2, ?_⟩
  change 2 ^ K * (2 ^ r_end * u_end - 1) = 3 ^ sumR (b0 :: bs) * x₀ + correctionTerm K x₀ at htr
  change 2 ^ K * (2 ^ r_end * u_end - 1) = 3 ^ sumR (b0 :: bs) * x₀ + waveSum (b0 :: bs) at hsaw
  omega

/-! ## 第二节：半壁 I 选票校正项指数锐化上界（纯结构归纳） -/

/-- **2a. 选票校正项精确上界**：
    对任意 `K ≥ 1` 与 `n ∈ E_K`，精确成立：
      `2 * correctionTerm K n < oddCount K n * 3 ^ oddCount K n`。 -/
theorem inEK_correctionTerm_upper_bound (K n : Nat) (hK : 1 ≤ K) (hIn : InEK K n) :
    2 * correctionTerm K n < oddCount K n * 3 ^ oddCount K n := by
  induction K with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- K = 1: 2^1 < 3^(oddCount 1 n) ⇒ oddCount 1 n = 1, parity 0 n = 1, correctionTerm 1 n = 1
      have h1 := hIn 1 (by decide) (by decide)
      have hoc : oddCount 1 n = n % 2 := by simp [oddCount, parity, iterT]
      have hn_odd : n % 2 = 1 := by
        rw [hoc] at h1
        by_cases h0 : n % 2 = 0
        · rw [h0] at h1; simp at h1
        · omega
      have hct : correctionTerm 1 n = 1 := by
        simp [correctionTerm, parity, iterT, hn_odd]
      rw [hoc, hn_odd, hct]
      decide
    | succ k' =>
      have hIn_prev : InEK (k' + 1) n := fun j hj1 hjk => hIn j hj1 (by omega)
      have hprev := ih (by omega) hIn_prev
      have hstep_bound := hIn (k' + 2) (by omega) (by omega)
      by_cases hpar : parity (k' + 1) n = 0
      · -- 偶数步：oddCount 与 correctionTerm 均不变
        have hoc_eq : oddCount (k' + 2) n = oddCount (k' + 1) n := by
          change oddCount (k' + 1) n + parity (k' + 1) n = oddCount (k' + 1) n
          rw [hpar, Nat.add_zero]
        have hct_eq : correctionTerm (k' + 2) n = correctionTerm (k' + 1) n := by
          change (if parity (k' + 1) n = 0 then correctionTerm (k' + 1) n
                  else 3 * correctionTerm (k' + 1) n + 2 ^ (k' + 1)) = correctionTerm (k' + 1) n
          simp [hpar]
        rw [hoc_eq, hct_eq]
        exact hprev
      · -- 奇数步：S_{k+1} = S_k + 1，C_{k+1} = 3 * C_k + 2^k
        have hpar1 : parity (k' + 1) n = 1 := by
          unfold parity at hpar ⊢; omega
        have hoc_eq : oddCount (k' + 2) n = oddCount (k' + 1) n + 1 := by
          change oddCount (k' + 1) n + parity (k' + 1) n = oddCount (k' + 1) n + 1
          rw [hpar1]
        have hct_eq : correctionTerm (k' + 2) n = 3 * correctionTerm (k' + 1) n + 2 ^ (k' + 1) := by
          change (if parity (k' + 1) n = 0 then correctionTerm (k' + 1) n
                  else 3 * correctionTerm (k' + 1) n + 2 ^ (k' + 1)) =
                 3 * correctionTerm (k' + 1) n + 2 ^ (k' + 1)
          simp [hpar1]
        rw [hoc_eq] at hstep_bound ⊢
        rw [hct_eq]
        -- 2 * (3 * C_k + 2^(k'+1)) = 3 * (2 * C_k) + 2^(k'+2)
        have h3mul : 3 * (2 * correctionTerm (k' + 1) n) <
            oddCount (k' + 1) n * 3 ^ (oddCount (k' + 1) n + 1) := by
          have hm := Nat.mul_lt_mul_of_pos_left hprev (by decide : 0 < 3)
          have hR : 3 * (oddCount (k' + 1) n * 3 ^ oddCount (k' + 1) n) =
              oddCount (k' + 1) n * 3 ^ (oddCount (k' + 1) n + 1) := by
            rw [Nat.pow_succ]; ac_rfl
          rw [hR] at hm
          exact hm
        have h2pow : 2 * 2 ^ (k' + 1) = 2 ^ (k' + 2) := by
          rw [Nat.pow_succ 2 (k' + 1), Nat.mul_comm]
        rw [Nat.mul_add, h2pow, Nat.add_mul, Nat.one_mul]
        have hcomm : 2 * (3 * correctionTerm (k' + 1) n) = 3 * (2 * correctionTerm (k' + 1) n) := by
          ac_rfl
        rw [hcomm]
        omega

/-- **2b. 选票轨道精确上界推论**：
    对任意 `K ≥ 1` 与 `n ∈ E_K`，精确成立：
      `2^(K + 1) * iterT K n < (2 * n + oddCount K n) * 3 ^ oddCount K n`。 -/
theorem inEK_orbit_upper_bound (K n : Nat) (hK : 1 ≤ K) (hIn : InEK K n) :
    2 ^ (K + 1) * iterT K n < (2 * n + oddCount K n) * 3 ^ oddCount K n := by
  have htr := trajectory_identity K n
  have hck := inEK_correctionTerm_upper_bound K n hK hIn
  have h2tr : 2 ^ (K + 1) * iterT K n = 2 * n * 3 ^ oddCount K n + 2 * correctionTerm K n := by
    have hmul := congrArg (2 * ·) htr
    dsimp only at hmul
    rw [Nat.mul_add] at hmul
    have hL : 2 * (2 ^ K * iterT K n) = 2 ^ (K + 1) * iterT K n := by
      rw [Nat.pow_succ]; ac_rfl
    have hR : 2 * (3 ^ oddCount K n * n) = 2 * n * 3 ^ oddCount K n := by ac_rfl
    rw [hL, hR] at hmul
    exact hmul
  rw [h2tr, Nat.add_mul]
  omega

/-! ## 第三节：完整 3-adic 估值三分律与共振支模 3 取消充要定理 -/

/-- 精确 3-adic 估值谓词：`ExactV3 v n` 表示 `v₃(n) = v`（即 `3^v ∣ n ∧ ¬ (3^(v+1) ∣ n)`）。 -/
def ExactV3 (v n : Nat) : Prop :=
  3 ^ v ∣ n ∧ ¬ (3 ^ (v + 1) ∣ n)

/-- **3a. 精确 3-adic 估值版 LTE 定理**：对任意 `v : Nat` 与 `a ≥ 1`，`v₃(a) = v ⇔ v₃(2^(2a) - 1) = v + 1`。 -/
theorem lte_3_exactV3 (v a : Nat) (ha : 1 ≤ a) :
    ExactV3 v a ↔ ExactV3 (v + 1) (2 ^ (2 * a) - 1) := by
  unfold ExactV3
  constructor
  · rintro ⟨hd1, hd2⟩
    refine ⟨(lte_3_pow2_even_iff v a ha).mpr hd1, ?_⟩
    intro hbad
    exact hd2 ((lte_3_pow2_even_iff (v + 1) a ha).mp hbad)
  · rintro ⟨hd1, hd2⟩
    refine ⟨(lte_3_pow2_even_iff v a ha).mp hd1, ?_⟩
    intro hbad
    exact hd2 ((lte_3_pow2_even_iff (v + 1) a ha).mpr hbad)

private theorem pow3_dvd_of_pow2_mul_r9 (k : Nat) :
    ∀ (m x : Nat), 3 ^ k ∣ 2 ^ m * x → 3 ^ k ∣ x := by
  induction k with
  | zero => intro _ x _; exact Nat.one_dvd x
  | succ k ih =>
    intro m x h
    have h2n3 : 2 ^ m % 3 ≠ 0 := by
      clear h ih k x
      induction m with
      | zero => decide
      | succ m ihm => rw [Nat.pow_succ]; omega
    have hx3 : x % 3 = 0 := by
      rcases h with ⟨q, hq⟩
      have h0 : (2 ^ m * x) % 3 = 0 := by
        rw [hq, Nat.pow_succ]
        have : 3 ^ k * 3 * q = 3 * (3 ^ k * q) := by ac_rfl
        rw [this]; omega
      have hmod : (2 ^ m * x) % 3 = ((2 ^ m % 3) * (x % 3)) % 3 := Nat.mul_mod _ _ 3
      have hc : 2 ^ m % 3 = 1 ∨ 2 ^ m % 3 = 2 := by omega
      rcases hc with h1 | h2
      · rw [h1] at hmod; omega
      · rw [h2] at hmod; omega
    have hx_eq : x = 3 * (x / 3) := by omega
    have hnext : 3 ^ k ∣ 2 ^ m * (x / 3) := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [hx_eq, Nat.pow_succ] at hq
      have hL : 2 ^ m * (3 * (x / 3)) = 3 * (2 ^ m * (x / 3)) := by ac_rfl
      have hR : 3 ^ k * 3 * q = 3 * (3 ^ k * q) := by ac_rfl
      rw [hL, hR] at hq
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hq
    rcases ih m (x / 3) hnext with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hx_eq, ht, Nat.pow_succ]; ac_rfl

private theorem pow3_dvd_mul_pow2_iff (k m x : Nat) :
    3 ^ k ∣ 2 ^ m * x ↔ 3 ^ k ∣ x := by
  constructor
  · exact pow3_dvd_of_pow2_mul_r9 k m x
  · rintro ⟨t, ht⟩; exact ⟨2 ^ m * t, by rw [ht]; ac_rfl⟩

private theorem pow3_dvd_sum_of_lt {v1 v2 A B : Nat}
    (hlt : v1 < v2) (hA : ExactV3 v1 A) (hB : 3 ^ v2 ∣ B) :
    ExactV3 v1 (A + B) := by
  have hB_v1 : 3 ^ v1 ∣ B := by
    rcases hB with ⟨t, ht⟩
    have hexp : v2 = v1 + (v2 - v1) := by omega
    rw [hexp, Nat.pow_add, Nat.mul_assoc] at ht
    exact ⟨3 ^ (v2 - v1) * t, ht⟩
  have hB_v1s : 3 ^ (v1 + 1) ∣ B := by
    rcases hB with ⟨t, ht⟩
    have hexp : v2 = (v1 + 1) + (v2 - v1 - 1) := by omega
    rw [hexp, Nat.pow_add, Nat.mul_assoc] at ht
    exact ⟨3 ^ (v2 - v1 - 1) * t, ht⟩
  refine ⟨Nat.dvd_add hA.1 hB_v1, ?_⟩
  intro hsum
  rcases hsum with ⟨x, hx⟩
  rcases hB_v1s with ⟨y, hy⟩
  apply hA.2
  refine ⟨x - y, ?_⟩
  rw [Nat.mul_sub_left_distrib]; omega

private theorem exactV3_pow3_mul (r vu u : Nat) (h : ExactV3 vu u) :
    ExactV3 (r + vu) (3 ^ r * u) := by
  constructor
  · rcases h.1 with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [ht, Nat.pow_add, Nat.mul_assoc]
  · intro hbad
    apply h.2
    rcases hbad with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hexp : r + vu + 1 = r + (vu + 1) := by omega
    rw [hexp, Nat.pow_add, Nat.mul_assoc] at ht
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) ht

/-- **3b. 完整 3-adic 估值跃迁三分律**（涵盖块跃迁中 `e = 2*a` 的全部三种情形！）：
    在块跃迁 `2^(2*a + r') * u' + 1 = 3^r * u + 2^(2*a)`（`a ≥ 1`, `ExactV3 vu u`, `ExactV3 va a`）中：
    1) **LTE 主导支**（`va + 1 < r + vu`）：`ExactV3 (va + 1) u'`；
    2) **`3^r * u` 主导支**（`r + vu < va + 1`）：`ExactV3 (r + vu) u'`；
    3) **共振取消支**（`va + 1 = r + vu`）：`3^(va + 1) ∣ u'`，且
       `3^(va + 2) ∣ u'  ⇔  ((u / 3^vu) + ((2^(2*a) - 1) / 3^(va + 1))) % 3 = 0`！ -/
theorem block_transition_v3_trichotomy {r a r' u u' vu va : Nat}
    (ha : 1 ≤ a) (hu : ExactV3 vu u) (hva : ExactV3 va a)
    (htr : 2 ^ (2 * a + r') * u' + 1 = 3 ^ r * u + 2 ^ (2 * a)) :
    (va + 1 < r + vu → ExactV3 (va + 1) u') ∧
    (r + vu < va + 1 → ExactV3 (r + vu) u') ∧
    (va + 1 = r + vu →
      3 ^ (va + 1) ∣ u' ∧
      (3 ^ (va + 2) ∣ u' ↔ ((u / 3 ^ vu) + ((2 ^ (2 * a) - 1) / 3 ^ (va + 1))) % 3 = 0)) := by
  have h2a_pos : 1 ≤ 2 ^ (2 * a) := Nat.pow_pos (by decide)
  have heq : 2 ^ (2 * a + r') * u' = 3 ^ r * u + (2 ^ (2 * a) - 1) := by omega
  have hU : ExactV3 (r + vu) (3 ^ r * u) := exactV3_pow3_mul r vu u hu
  have hE : ExactV3 (va + 1) (2 ^ (2 * a) - 1) := (lte_3_exactV3 va a ha).mp hva
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hsum : ExactV3 (va + 1) ((2 ^ (2 * a) - 1) + 3 ^ r * u) :=
      pow3_dvd_sum_of_lt hlt hE hU.1
    rw [Nat.add_comm (2 ^ (2 * a) - 1) (3 ^ r * u), ← heq] at hsum
    exact ⟨(pow3_dvd_mul_pow2_iff _ _ _).mp hsum.1,
           fun h => hsum.2 ((pow3_dvd_mul_pow2_iff _ _ _).mpr h)⟩
  · intro hlt
    have hsum : ExactV3 (r + vu) (3 ^ r * u + (2 ^ (2 * a) - 1)) :=
      pow3_dvd_sum_of_lt hlt hU hE.1
    rw [← heq] at hsum
    exact ⟨(pow3_dvd_mul_pow2_iff _ _ _).mp hsum.1,
           fun h => hsum.2 ((pow3_dvd_mul_pow2_iff _ _ _).mpr h)⟩
  · intro hres
    have hU_eq : 3 ^ (va + 1) ∣ 3 ^ r * u := by rw [hres]; exact hU.1
    have hd1 : 3 ^ (va + 1) ∣ u' := by
      have hsum : 3 ^ (va + 1) ∣ 3 ^ r * u + (2 ^ (2 * a) - 1) := Nat.dvd_add hU_eq hE.1
      rw [← heq] at hsum
      exact (pow3_dvd_mul_pow2_iff _ _ _).mp hsum
    refine ⟨hd1, ?_⟩
    -- 精确分解 3^r * u + (2^(2a) - 1) = 3^(va+1) * (u/3^vu + (2^(2a)-1)/3^(va+1))
    have hfac_u : 3 ^ r * u = 3 ^ (va + 1) * (u / 3 ^ vu) := by
      have hdiv := Nat.mul_div_cancel' hu.1
      rw [hres, Nat.pow_add, Nat.mul_assoc, hdiv]
    have hfac_e : 2 ^ (2 * a) - 1 = 3 ^ (va + 1) * ((2 ^ (2 * a) - 1) / 3 ^ (va + 1)) :=
      (Nat.mul_div_cancel' hE.1).symm
    have htot : 2 ^ (2 * a + r') * u' =
        3 ^ (va + 1) * ((u / 3 ^ vu) + ((2 ^ (2 * a) - 1) / 3 ^ (va + 1))) :=
      calc 2 ^ (2 * a + r') * u'
          = 3 ^ r * u + (2 ^ (2 * a) - 1) := heq
        _ = 3 ^ (va + 1) * (u / 3 ^ vu) + 3 ^ (va + 1) * ((2 ^ (2 * a) - 1) / 3 ^ (va + 1)) := by
            rw [hfac_u, ← hfac_e]
        _ = 3 ^ (va + 1) * ((u / 3 ^ vu) + ((2 ^ (2 * a) - 1) / 3 ^ (va + 1))) :=
            (Nat.mul_add _ _ _).symm
    rw [← pow3_dvd_mul_pow2_iff (va + 2) (2 * a + r') u', htot]
    have h3pos : 0 < 3 ^ (va + 1) := Nat.pow_pos (by decide)
    constructor
    · rintro ⟨q, hq⟩
      have hexp : 3 ^ (va + 2) * q = 3 ^ (va + 1) * (3 * q) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [hexp] at hq
      have hcan := Nat.eq_of_mul_eq_mul_left h3pos hq
      omega
    · intro hmod
      refine ⟨((u / 3 ^ vu) + ((2 ^ (2 * a) - 1) / 3 ^ (va + 1))) / 3, ?_⟩
      have hexp : 3 ^ (va + 2) * (((u / 3 ^ vu) + ((2 ^ (2 * a) - 1) / 3 ^ (va + 1))) / 3) =
          3 ^ (va + 1) * (3 * (((u / 3 ^ vu) + ((2 ^ (2 * a) - 1) / 3 ^ (va + 1))) / 3)) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [hexp]
      congr 1
      omega

/-! ## 第四节：模 M 闭合回路代数（适用于一切 M ∣ (2^k - 3^S)，含任意素因子 p ∣ D） -/

/-- 模 `M` 环上的规范波浪和（每步内部化简到 `ℤ/Mℤ`）。 -/
def modWaveSum (M : Nat) : List Block → Nat
  | [] => 0
  | b :: bs =>
      ((3 ^ sumR bs % M) * ((3 ^ b.r - 2 ^ b.r) % M) +
       (2 ^ (b.r + b.e) % M) * modWaveSum M bs) % M

/-- **4a. 模 `M` 回路精确等价定理**：对一切 `M ≥ 1` 与任意块表 `bs`，`modWaveSum M bs = waveSum bs % M`。 -/
theorem modWaveSum_eq_waveSum_mod (M : Nat) (_hM : 1 ≤ M) :
    ∀ bs : List Block, modWaveSum M bs = waveSum bs % M := by
  intro bs
  induction bs with
  | nil => simp [modWaveSum, waveSum]
  | cons b rest ih =>
    simp only [modWaveSum, waveSum, ih]
    rw [Nat.add_mod, Nat.mul_mod (3 ^ sumR rest % M), Nat.mul_mod (2 ^ (b.r + b.e) % M)]
    simp only [Nat.mod_mod]
    rw [← Nat.mul_mod (3 ^ sumR rest), ← Nat.mul_mod (2 ^ (b.r + b.e)), ← Nat.add_mod]

/-- **4b. 模 `M` 闭合回路全旋转不变定理**：
    对任意因子 `M ∣ (2^k - 3^S)`（`M ≥ 1`，含任意素因子 `p ∣ D` 与分圆因子 `Φ_d ∣ D`），
      `modWaveSum M bs = 0  ⇔  ∀ j, modWaveSum M (rotateBlocks j bs) = 0`。 -/
theorem mod_M_waveSum_zero_iff_rotate_all {M : Nat} (hM : 1 ≤ M) (b0 : Block) (rest : List Block)
    (hS : 1 ≤ sumR (b0 :: rest))
    (hlt : 3 ^ sumR (b0 :: rest) < 2 ^ sumRE (b0 :: rest))
    (hMD : M ∣ (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest))) :
    modWaveSum M (b0 :: rest) = 0 ↔
      ∀ j : Nat, modWaveSum M (rotateBlocks j (b0 :: rest)) = 0 := by
  constructor
  · intro h0 j
    rw [modWaveSum_eq_waveSum_mod M hM] at h0 ⊢
    have hdvd : M ∣ waveSum (b0 :: rest) := Nat.dvd_of_mod_eq_zero h0
    have hrot := (dvd_waveSum_rotateBlocks_iff j b0 rest hS hlt hMD).mp hdvd
    exact Nat.mod_eq_zero_of_dvd hrot
  · intro hall
    exact hall 0

/-! ## 第五节：二进制汉明权、Kummer 进位非负性与 `n ≡ 3 (mod 4)` 进位损耗界 -/

/-- 自然数的二进制汉明权 `s₂(n)`（`1`-比特总数）。 -/
def hammingWeight : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) % 2 + hammingWeight ((n + 1) / 2)

theorem hammingWeight_zero : hammingWeight 0 = 0 := by rw [hammingWeight]

theorem hammingWeight_two_mul (n : Nat) : hammingWeight (2 * n) = hammingWeight n := by
  cases n with
  | zero => rfl
  | succ n' =>
    have hpos : 2 * (n' + 1) = (2 * n' + 1) + 1 := by omega
    conv => lhs; rw [hpos, hammingWeight]
    have hm : (2 * n' + 1 + 1) % 2 = 0 := by omega
    have hd : (2 * n' + 1 + 1) / 2 = n' + 1 := by omega
    rw [hm, hd, Nat.zero_add]

theorem hammingWeight_two_mul_add_one (n : Nat) :
    hammingWeight (2 * n + 1) = hammingWeight n + 1 := by
  conv => lhs; rw [hammingWeight]
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  rw [hm, hd, Nat.add_comm]

/-- 辅助：加 1 最多使汉明权增加 1（进位只能减少汉明权！）。 -/
theorem hammingWeight_succ_le (n : Nat) : hammingWeight (n + 1) ≤ hammingWeight n + 1 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0
      have h1 : hammingWeight 1 = 1 := by
        simpa [hammingWeight_zero] using hammingWeight_two_mul_add_one 0
      rw [hammingWeight_zero]
      change hammingWeight 1 ≤ 0 + 1
      omega
    · by_cases hpar : n % 2 = 0
      · have hq : n = 2 * (n / 2) := by omega
        rw [hq, hammingWeight_two_mul_add_one, hammingWeight_two_mul]
        exact Nat.le_refl _
      · have hq : n = 2 * (n / 2) + 1 := by omega
        have hlt : n / 2 < n := by omega
        have hnext : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hnext, hammingWeight_two_mul]
        have hrec := ih (n / 2) hlt
        have hn_hw : hammingWeight n = hammingWeight (n / 2) + 1 := by
          conv => lhs; rw [hq]
          exact hammingWeight_two_mul_add_one (n / 2)
        omega

/-- **5a. 二进制汉明权次可加性（Kummer 进位非负定理）**：
    对一切 `a, b : Nat`，`s₂(a + b) ≤ s₂(a) + s₂(b)`（即二进制加法总进位数 `κ(a,b) = s₂(a)+s₂(b)-s₂(a+b) ≥ 0`）。 -/
theorem hammingWeight_add_le :
    ∀ a b : Nat, hammingWeight (a + b) ≤ hammingWeight a + hammingWeight b := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro b
    by_cases ha0 : a = 0
    · subst ha0; simp [hammingWeight_zero]
    · by_cases hb0 : b = 0
      · subst hb0; simp [hammingWeight_zero]
      · have halt : a / 2 < a := by omega
        have ha_split : a = 2 * (a / 2) + a % 2 := by omega
        have hb_split : b = 2 * (b / 2) + b % 2 := by omega
        have ha_hw : hammingWeight a = hammingWeight (a / 2) + a % 2 := by
          by_cases hp : a % 2 = 0
          · conv => lhs; rw [show a = 2 * (a / 2) by omega]
            rw [hammingWeight_two_mul, hp, Nat.add_zero]
          · conv => lhs; rw [show a = 2 * (a / 2) + 1 by omega]
            rw [hammingWeight_two_mul_add_one]; omega
        have hb_hw : hammingWeight b = hammingWeight (b / 2) + b % 2 := by
          by_cases hp : b % 2 = 0
          · conv => lhs; rw [show b = 2 * (b / 2) by omega]
            rw [hammingWeight_two_mul, hp, Nat.add_zero]
          · conv => lhs; rw [show b = 2 * (b / 2) + 1 by omega]
            rw [hammingWeight_two_mul_add_one]; omega
        have hrec := ih (a / 2) halt (b / 2)
        by_cases hpa : a % 2 = 0 <;> by_cases hpb : b % 2 = 0
        · -- 偶 + 偶
          have hsum : a + b = 2 * (a / 2 + b / 2) := by omega
          rw [hsum, hammingWeight_two_mul]; omega
        · -- 偶 + 奇
          have hsum : a + b = 2 * (a / 2 + b / 2) + 1 := by omega
          rw [hsum, hammingWeight_two_mul_add_one]; omega
        · -- 奇 + 偶
          have hsum : a + b = 2 * (a / 2 + b / 2) + 1 := by omega
          rw [hsum, hammingWeight_two_mul_add_one]; omega
        · -- 奇 + 奇：发生最低位进位！s₂(a+b) = s₂(a/2 + b/2 + 1) ≤ s₂(a/2 + b/2) + 1 ≤ s₂(a/2) + s₂(b/2) + 1 < s₂(a) + s₂(b)！
          have hsum : a + b = 2 * (a / 2 + b / 2 + 1) := by omega
          rw [hsum, hammingWeight_two_mul]
          have hsucc := hammingWeight_succ_le (a / 2 + b / 2)
          omega

/-- **5b. `n ≡ 3 (mod 4)` 强制进位损耗界**：
    对一切 `n ≡ 3 (mod 4)`（包含全部极小反例与全部 `E_K` 元素，`K ≥ 2`），
    单步 Collatz 迭代严格触发进位损耗：`s₂(T(n)) + 1 ≤ 2 * s₂(n)`！ -/
theorem hammingWeight_T_mod4_eq3 {n : Nat} (h4 : n % 4 = 3) :
    hammingWeight (T n) + 1 ≤ 2 * hammingWeight n := by
  let q := n / 4
  have hnq : n = 2 * (2 * q + 1) + 1 := by dsimp only [q]; omega
  have hwn : hammingWeight n = hammingWeight q + 2 := by
    rw [hnq, hammingWeight_two_mul_add_one, hammingWeight_two_mul_add_one]
  have hTn : T n = 2 * (3 * q + 2) + 1 := by
    have hodd : n % 2 = 1 := by omega
    unfold T; simp [hodd]; dsimp only [q]; omega
  have hwTn : hammingWeight (T n) = hammingWeight (3 * q + 2) + 1 := by
    rw [hTn, hammingWeight_two_mul_add_one]
  have hsplit : 3 * q + 2 = (2 * q + 1) + (q + 1) := by omega
  have hle1 : hammingWeight (3 * q + 2) ≤ hammingWeight (2 * q + 1) + hammingWeight (q + 1) := by
    rw [hsplit]; exact hammingWeight_add_le _ _
  have hle2 : hammingWeight (2 * q + 1) = hammingWeight q + 1 := hammingWeight_two_mul_add_one q
  have hle3 : hammingWeight (q + 1) ≤ hammingWeight q + 1 := hammingWeight_succ_le q
  omega

end CollatzResearch
