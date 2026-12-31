import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.BlockCircuit
import CollatzResearch.BlockCircuitAdvanced
import CollatzResearch.BlockCircuitGeneral
import CollatzResearch.HalfDecomposition

namespace CollatzResearch

/-!
# 路线 II-1 终极精确化：半壁 II 标量整除充要定理、锯齿选票边界、3n-1 对偶波浪和与 3-adic LTE

本模块全部在纯 Lean 4 内核中（零 Mathlib、零 `sorry`）形式化以下核心定理：
1. **任意 $j$-步循环旋转整除等价**（`m_block_divisibility_rotate_iff`）：
   对任意非空块表 `bs` 与任意旋转步数 `j`，`(2^k - 3^S) ∣ chainDelta bs ↔ (2^k - 3^S) ∣ chainDelta (rotateBlocks j bs)`。
2. **波浪和与 Cramer 分子整除等价**（`waveSum_dvd_iff_chainDelta_dvd`）：
   `(2^k - 3^S) ∣ waveSum bs ↔ (2^k - 3^S) ∣ chainDelta bs`。
3. **逆向精确重构定理**（`waveSum_dvd_reconstructs_cycle`）：
   仅从单条标量整除条件 `3^S < 2^k ∧ (2^k - 3^S) ∣ waveSum bs`（∀ b ∈ bs, r ≥ 1 ∧ e ≥ 1），
   自动导出全部旋转商 `u_j` 为正奇数，并直接重构出真实的正整数 Collatz 循环 `iterT (sumRE bs) x₀ = x₀`！
4. **半壁 II 标量整除充要主定理**（`half2_iff_no_nontrivial_waveSum_dvd`）：
   `NoNonTrivialPositiveCycles ↔ ¬ ∃ bs, (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e) ∧ 3^S < 2^k ∧ (2^k - 3^S) ∣ waveSum bs ∧ (2^k - 3^S) < waveSum bs`。
5. **3n-1 对偶波浪和定理**（`tminus_m_block_wave_sum_cycle_eq`）：
   严格证明 `3n-1` 正循环满足完全相同的 `waveSum` 方程，仅符号翻转：`(3^S - 2^k) * x₀ = waveSum bs`（`2^k < 3^S`）。
6. **锯齿单调性与前/后缀选票主定理**（`sawtooth_prefix_identity`, `cycle_max_prefix_ballot`, `cycle_min_suffix_ballot`）：
   从极大块起点出发，每个真前缀严格满足 `3^Q < 2^B`；从极小块起点出发，每个真后缀严格满足 `3^(S-Q) < 2^(k-B)`。
7. **3-adic LTE 模 9 升幂定理**（`pow2_even_sub_one_mod9_iff`, `block_transition_exact_v3_eq1`）：
   `9 ∣ (2^(2a) - 1) ↔ 3 ∣ a`，以及当 `r ≥ 2`、`e` 为偶数且 `3 ∤ e` 时精确锁死 `v_3(u') = 1`。
-/

/-! ## 第一节：任意 j-步循环旋转与波浪和整除等价 -/

/-- 将非空块表左旋一步。 -/
def rotateOne : List Block → List Block
  | [] => []
  | b :: bs => bs ++ [b]

/-- 将块表左旋 j 步。 -/
def rotateBlocks : Nat → List Block → List Block
  | 0, bs => bs
  | j + 1, bs => rotateBlocks j (rotateOne bs)

private theorem sumR_append (xs ys : List Block) :
    sumR (xs ++ ys) = sumR xs + sumR ys := by
  induction xs with
  | nil => simp [sumR]
  | cons b rest ih =>
    change b.r + sumR (rest ++ ys) = (b.r + sumR rest) + sumR ys
    rw [ih, Nat.add_assoc]

private theorem sumRE_append (xs ys : List Block) :
    sumRE (xs ++ ys) = sumRE xs + sumRE ys := by
  induction xs with
  | nil => simp [sumRE]
  | cons b rest ih =>
    change (b.r + b.e) + sumRE (rest ++ ys) = ((b.r + b.e) + sumRE rest) + sumRE ys
    rw [ih]; omega

theorem sumR_rotateOne (bs : List Block) : sumR (rotateOne bs) = sumR bs := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    simp only [rotateOne, sumR_append, sumR, Nat.add_zero]
    omega

theorem sumRE_rotateOne (bs : List Block) : sumRE (rotateOne bs) = sumRE bs := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    simp only [rotateOne, sumRE_append, sumRE, Nat.add_zero]
    omega

theorem sumR_rotateBlocks (j : Nat) : ∀ bs : List Block, sumR (rotateBlocks j bs) = sumR bs := by
  induction j with
  | zero => intro bs; rfl
  | succ j ih =>
    intro bs
    simp only [rotateBlocks, ih, sumR_rotateOne]

theorem sumRE_rotateBlocks (j : Nat) : ∀ bs : List Block, sumRE (rotateBlocks j bs) = sumRE bs := by
  induction j with
  | zero => intro bs; rfl
  | succ j ih =>
    intro bs
    simp only [rotateBlocks, ih, sumRE_rotateOne]

private theorem rotateOne_length (bs : List Block) : (rotateOne bs).length = bs.length := by
  cases bs with
  | nil => rfl
  | cons b rest => simp [rotateOne]

private theorem rotateBlocks_length (j : Nat) :
    ∀ bs : List Block, (rotateBlocks j bs).length = bs.length := by
  induction j with
  | zero => intro bs; rfl
  | succ j ih =>
    intro bs
    simp only [rotateBlocks, ih, rotateOne_length]

private theorem mem_rotateOne_iff {x : Block} {bs : List Block} :
    x ∈ rotateOne bs ↔ x ∈ bs := by
  cases bs with
  | nil => simp [rotateOne]
  | cons b rest =>
    simp only [rotateOne, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.comm

private theorem mem_rotateBlocks_iff (j : Nat) :
    ∀ {x : Block} {bs : List Block}, x ∈ rotateBlocks j bs ↔ x ∈ bs := by
  induction j with
  | zero => intro x bs; rfl
  | succ j ih =>
    intro x bs
    simp only [rotateBlocks, ih, mem_rotateOne_iff]

private theorem rotateBlocks_succ_right (j : Nat) :
    ∀ bs : List Block, rotateBlocks (j + 1) bs = rotateOne (rotateBlocks j bs) := by
  induction j with
  | zero => intro bs; rfl
  | succ j ih =>
    intro bs
    exact ih (rotateOne bs)

private theorem rotateBlocks_append (xs ys : List Block) :
    rotateBlocks xs.length (xs ++ ys) = ys ++ xs := by
  induction xs generalizing ys with
  | nil => simp [rotateBlocks]
  | cons b rest ih =>
    change rotateBlocks (rest.length + 1) (b :: (rest ++ ys)) = ys ++ (b :: rest)
    simp only [rotateBlocks, rotateOne]
    have h1 : (rest ++ ys) ++ [b] = rest ++ (ys ++ [b]) := List.append_assoc rest ys [b]
    rw [h1, ih (ys ++ [b])]
    simp [List.append_assoc]

/-- 将列表左旋其自身长度次后精确回到原列表。 -/
theorem rotateBlocks_self_length (bs : List Block) :
    rotateBlocks bs.length bs = bs := by
  have h := rotateBlocks_append bs []
  simpa using h

/-- 一步旋转整除等价（涵盖 m = 1 与 m ≥ 2）。 -/
theorem m_block_divisibility_rotateOne_iff (b0 : Block) (rest : List Block)
    (hS_pos : 1 ≤ sumR (b0 :: rest))
    (hlt : 3 ^ sumR (b0 :: rest) < 2 ^ sumRE (b0 :: rest)) :
    let D := 2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)
    D ∣ chainDelta (b0 :: rest) ↔ D ∣ chainDelta (rotateOne (b0 :: rest)) := by
  cases rest with
  | nil =>
    intro D
    simp [rotateOne]
  | cons b1 rs =>
    exact m_block_divisibility_shift_iff b0 b1 rs hS_pos hlt

/-- **1. 任意 j-步循环旋转整除等价定理**：
    对任意非空块表 `b0 :: rest`（`S ≥ 1`, `3^S < 2^k`）与任意 `j : Nat`，
      (2^k - 3^S) ∣ chainDelta (b0 :: rest)  ⇔  (2^k - 3^S) ∣ chainDelta (rotateBlocks j (b0 :: rest))。 -/
theorem m_block_divisibility_rotate_iff (j : Nat) :
    ∀ (b0 : Block) (rest : List Block),
      1 ≤ sumR (b0 :: rest) →
      3 ^ sumR (b0 :: rest) < 2 ^ sumRE (b0 :: rest) →
      let D := 2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)
      D ∣ chainDelta (b0 :: rest) ↔ D ∣ chainDelta (rotateBlocks j (b0 :: rest)) := by
  induction j with
  | zero =>
    intro b0 rest _ _
    exact Iff.rfl
  | succ j ih =>
    intro b0 rest hS_pos hlt
    intro D
    have hstep := m_block_divisibility_rotateOne_iff b0 rest hS_pos hlt
    dsimp only at hstep
    cases hrot : rotateOne (b0 :: rest) with
    | nil =>
      have hlen := rotateOne_length (b0 :: rest)
      rw [hrot] at hlen
      simp at hlen
    | cons c0 crest =>
      have hSR : sumR (c0 :: crest) = sumR (b0 :: rest) := by
        rw [← hrot]; exact sumR_rotateOne _
      have hSRE : sumRE (c0 :: crest) = sumRE (b0 :: rest) := by
        rw [← hrot]; exact sumRE_rotateOne _
      have hih := ih c0 crest (by rw [hSR]; exact hS_pos) (by rw [hSR, hSRE]; exact hlt)
      dsimp only at hih
      rw [hSR, hSRE] at hih
      change D ∣ chainDelta (b0 :: rest) ↔ D ∣ chainDelta (rotateBlocks j (rotateOne (b0 :: rest)))
      rw [hrot]
      rw [hrot] at hstep
      exact Iff.trans hstep hih

private theorem pow3_odd_ex (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem dvd_of_dvd_two_mul_ex {D x : Nat} (hodd : D % 2 = 1) (hdvd : D ∣ 2 * x) : D ∣ x := by
  rcases hdvd with ⟨q, hq⟩
  have hq_even : q % 2 = 0 := by
    have hmod : (D * q) % 2 = ((D % 2) * (q % 2)) % 2 := Nat.mul_mod D q 2
    have h0 : (D * q) % 2 = 0 := by rw [← hq]; omega
    rw [hodd] at hmod; omega
  refine ⟨q / 2, ?_⟩
  have hq_eq : q = 2 * (q / 2) := by omega
  rw [hq_eq] at hq
  have h2 : D * (2 * (q / 2)) = 2 * (D * (q / 2)) := by ac_rfl
  rw [h2] at hq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq

private theorem dvd_of_dvd_pow2_mul_ex {D : Nat} (hodd : D % 2 = 1) :
    ∀ (a x : Nat), D ∣ 2 ^ a * x → D ∣ x := by
  intro a
  induction a with
  | zero => intro x h; simpa using h
  | succ a ih =>
    intro x h
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc] at h
    exact ih x (dvd_of_dvd_two_mul_ex hodd h)

private theorem dvd_mul_left_ex {d a b : Nat} (h : d ∣ b) : d ∣ a * b := by
  rcases h with ⟨t, ht⟩
  exact ⟨a * t, by rw [ht]; ac_rfl⟩

private theorem dvd_of_dvd_add_left_ex {d a b : Nat} (hsum : d ∣ a + b) (ha : d ∣ a) : d ∣ b := by
  rcases hsum with ⟨x, hx⟩
  rcases ha with ⟨y, hy⟩
  refine ⟨x - y, ?_⟩
  rw [Nat.mul_sub_left_distrib]; omega

private theorem sumR_le_sumRE (bs : List Block) : sumR bs ≤ sumRE bs := by
  induction bs with
  | nil => simp [sumR, sumRE]
  | cons b rest ih => simp only [sumR, sumRE]; omega

private theorem denom_odd (b0 : Block) (rest : List Block)
    (hS_pos : 1 ≤ sumR (b0 :: rest))
    (hlt : 3 ^ sumR (b0 :: rest) < 2 ^ sumRE (b0 :: rest)) :
    (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)) % 2 = 1 := by
  have hk_pos : 1 ≤ sumRE (b0 :: rest) := Nat.le_trans hS_pos (sumR_le_sumRE _)
  have h2k_even : 2 ^ sumRE (b0 :: rest) % 2 = 0 := by
    have : sumRE (b0 :: rest) = (sumRE (b0 :: rest) - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have h3S_odd := pow3_odd_ex (sumR (b0 :: rest))
  omega

/-- **2. 波浪和与 Cramer 分子整除等价定理**：
    对任意非空块表（`S ≥ 1`, `3^S < 2^k`），记 `D = 2^k - 3^S`，则：
      D ∣ waveSum (b0 :: rest)  ⇔  D ∣ chainDelta (b0 :: rest)。 -/
theorem waveSum_dvd_iff_chainDelta_dvd (b0 : Block) (rest : List Block)
    (hS_pos : 1 ≤ sumR (b0 :: rest))
    (hlt : 3 ^ sumR (b0 :: rest) < 2 ^ sumRE (b0 :: rest)) :
    let D := 2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)
    D ∣ waveSum (b0 :: rest) ↔ D ∣ chainDelta (b0 :: rest) := by
  intro D
  have hw := m_block_wave_sum_identity rest b0
  have hrel : 2 ^ b0.r * chainDelta (b0 :: rest) = D + waveSum (b0 :: rest) := by
    dsimp only [D]; omega
  have hD_odd : D % 2 = 1 := denom_odd b0 rest hS_pos hlt
  constructor
  · intro hW
    have hsum : D ∣ D + waveSum (b0 :: rest) := Nat.dvd_add (Nat.dvd_refl D) hW
    rw [← hrel] at hsum
    exact dvd_of_dvd_pow2_mul_ex hD_odd b0.r _ hsum
  · intro hC
    have hmul : D ∣ 2 ^ b0.r * chainDelta (b0 :: rest) := dvd_mul_left_ex hC
    rw [hrel] at hmul
    exact dvd_of_dvd_add_left_ex hmul (Nat.dvd_refl D)

/-! ## 第二节：标量整除自动重构真实 Collatz 循环（逆向主定理） -/

/-- 当每块均满足 r ≥ 1, e ≥ 1 时，chainDelta 恒为正奇数。 -/
theorem chainDelta_pos_and_odd :
    ∀ (rest : List Block) (b0 : Block),
      (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) →
      1 ≤ chainDelta (b0 :: rest) ∧ chainDelta (b0 :: rest) % 2 = 1 := by
  intro rest
  induction rest with
  | nil =>
    intro b0 hall
    have he0 : 1 ≤ b0.e := (hall b0 (List.mem_cons_self _ _)).2
    have h2e_ge2 : 2 ≤ 2 ^ b0.e := by
      have : 2 ^ 1 ≤ 2 ^ b0.e := Nat.pow_le_pow_right (by decide) he0
      simpa using this
    have h2e_even : 2 ^ b0.e % 2 = 0 := by
      have : b0.e = (b0.e - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    simp only [chainDelta]
    omega
  | cons b1 rs ih =>
    intro b0 hall
    have he0 : 1 ≤ b0.e := (hall b0 (List.mem_cons_self _ _)).2
    have hr1 : 1 ≤ b1.r := (hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))).1
    have h2e_ge2 : 2 ≤ 2 ^ b0.e := by
      have : 2 ^ 1 ≤ 2 ^ b0.e := Nat.pow_le_pow_right (by decide) he0
      simpa using this
    have h2e_even : 2 ^ b0.e % 2 = 0 := by
      have : b0.e = (b0.e - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have h3odd : 3 ^ sumR (b1 :: rs) % 2 = 1 := pow3_odd_ex _
    have h3pos : 1 ≤ 3 ^ sumR (b1 :: rs) := Nat.pow_pos (by decide)
    have hfirst_pos : 1 ≤ 3 ^ sumR (b1 :: rs) * (2 ^ b0.e - 1) :=
      Nat.mul_pos h3pos (by omega)
    have hfirst_odd : (3 ^ sumR (b1 :: rs) * (2 ^ b0.e - 1)) % 2 = 1 := by
      rw [Nat.mul_mod, h3odd]; omega
    have h2shift_even : 2 ^ (b0.e + b1.r) % 2 = 0 := by
      have : b0.e + b1.r = (b0.e + b1.r - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hsec_even : (2 ^ (b0.e + b1.r) * chainDelta (b1 :: rs)) % 2 = 0 := by
      rw [Nat.mul_mod, h2shift_even]; omega
    change 1 ≤ 3 ^ sumR (b1 :: rs) * (2 ^ b0.e - 1) + 2 ^ (b0.e + b1.r) * chainDelta (b1 :: rs) ∧
      (3 ^ sumR (b1 :: rs) * (2 ^ b0.e - 1) + 2 ^ (b0.e + b1.r) * chainDelta (b1 :: rs)) % 2 = 1
    omega

private theorem iterT_add_ex (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

/-- 辅助函数：取旋转后块表的首块 r，以及前 n 步旋转累积的 (r + e) 和。 -/
private def headR : List Block → Nat
  | [] => 0
  | b :: _ => b.r

private def headRE : List Block → Nat
  | [] => 0
  | b :: _ => b.r + b.e

private def rotSumRE : Nat → List Block → Nat
  | 0, _ => 0
  | n + 1, bs => rotSumRE n bs + headRE (rotateBlocks n bs)

private theorem rotSumRE_shift (n : Nat) :
    ∀ bs : List Block, rotSumRE (n + 1) bs = headRE bs + rotSumRE n (rotateOne bs) := by
  induction n with
  | zero =>
    intro bs
    simp [rotSumRE, rotateBlocks]
  | succ n ih =>
    intro bs
    change rotSumRE (n + 1) bs + headRE (rotateBlocks (n + 1) bs) =
      headRE bs + (rotSumRE n (rotateOne bs) + headRE (rotateBlocks n (rotateOne bs)))
    rw [ih bs]
    have hrot : rotateBlocks (n + 1) bs = rotateBlocks n (rotateOne bs) := rfl
    rw [hrot, Nat.add_assoc]

private theorem rotSumRE_eq_sumRE_aux (xs : List Block) :
    ∀ ys : List Block, rotSumRE xs.length (xs ++ ys) = sumRE xs := by
  induction xs with
  | nil => intro ys; simp [rotSumRE, sumRE]
  | cons b rest ih =>
    intro ys
    change rotSumRE (rest.length + 1) (b :: (rest ++ ys)) = (b.r + b.e) + sumRE rest
    rw [rotSumRE_shift]
    simp only [headRE, rotateOne]
    have h1 : (rest ++ ys) ++ [b] = rest ++ (ys ++ [b]) := List.append_assoc rest ys [b]
    rw [h1, ih (ys ++ [b])]

private theorem rotSumRE_self_length (bs : List Block) :
    rotSumRE bs.length bs = sumRE bs := by
  have h := rotSumRE_eq_sumRE_aux bs []
  simpa using h

/-- 单步重构轨道引理：给定旋转态 `rot = c0 :: crest` 且 `D ∣ Δ(rot)`、`D ∣ Δ(rotateOne rot)`，
    令 `x_cur = 2^(c0.r) * (Δ(rot)/D) - 1`，`x_next = 2^(headR (rotateOne rot)) * (Δ(rotateOne rot)/D) - 1`，
    则经过 `c0.r + c0.e` 步 Collatz 迭代精确到达 `x_next`！ -/
private theorem reconstruct_one_block_step (c0 : Block) (crest : List Block)
    (hall : ∀ b ∈ c0 :: crest, 1 ≤ b.r ∧ 1 ≤ b.e)
    (hlt : 3 ^ sumR (c0 :: crest) < 2 ^ sumRE (c0 :: crest))
    (hD0 : (2 ^ sumRE (c0 :: crest) - 3 ^ sumR (c0 :: crest)) ∣ chainDelta (c0 :: crest))
    (hD1 : (2 ^ sumRE (c0 :: crest) - 3 ^ sumR (c0 :: crest)) ∣ chainDelta (rotateOne (c0 :: crest))) :
    let D := 2 ^ sumRE (c0 :: crest) - 3 ^ sumR (c0 :: crest)
    let x0 := 2 ^ c0.r * (chainDelta (c0 :: crest) / D) - 1
    let x1 := 2 ^ headR (rotateOne (c0 :: crest)) * (chainDelta (rotateOne (c0 :: crest)) / D) - 1
    iterT (c0.r + c0.e) x0 = x1 := by
  intro D x0 x1
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hpos0 := (chainDelta_pos_and_odd crest c0 hall).1
  have hc0_re := hall c0 (List.mem_cons_self _ _)
  have hmul0 : D * (chainDelta (c0 :: crest) / D) = chainDelta (c0 :: crest) :=
    Nat.mul_div_cancel' hD0
  have hmul1 : D * (chainDelta (rotateOne (c0 :: crest)) / D) = chainDelta (rotateOne (c0 :: crest)) :=
    Nat.mul_div_cancel' hD1
  have hu0_pos : 1 ≤ chainDelta (c0 :: crest) / D := by
    by_cases h0 : chainDelta (c0 :: crest) / D = 0
    · rw [h0, Nat.mul_zero] at hmul0; omega
    · exact Nat.pos_of_ne_zero h0
  have h2r0_ge2 : 2 ≤ 2 ^ c0.r := by
    have : 2 ^ 1 ≤ 2 ^ c0.r := Nat.pow_le_pow_right (by decide) hc0_re.1
    simpa using this
  have hx0_add : x0 + 1 = 2 ^ c0.r * (chainDelta (c0 :: crest) / D) := by
    dsimp only [x0]
    have : 2 ≤ 2 ^ c0.r * (chainDelta (c0 :: crest) / D) :=
      Nat.le_trans h2r0_ge2 (Nat.le_mul_of_pos_right _ hu0_pos)
    omega
  -- 建立精确块跃迁等式：2^(c0.e + r1) * u1 + 1 = 3^(c0.r) * u0 + 2^(c0.e)
  have htrans :
      2 ^ (c0.e + headR (rotateOne (c0 :: crest))) * (chainDelta (rotateOne (c0 :: crest)) / D) + 1 =
      3 ^ c0.r * (chainDelta (c0 :: crest) / D) + 2 ^ c0.e := by
    cases crest with
    | nil =>
      -- m = 1: rotateOne [c0] = [c0], headR = c0.r, chainDelta [c0] = 2^c0.e - 1
      simp only [rotateOne, List.nil_append, headR]
      have hcd : chainDelta [c0] = 2 ^ c0.e - 1 := rfl
      have hD_eq : D = 2 ^ (c0.r + c0.e) - 3 ^ c0.r := by
        dsimp only [D]; simp [sumRE, sumR]
      have h2e_pos : 1 ≤ 2 ^ c0.e := Nat.pow_pos (by decide)
      have hmul0' : (2 ^ (c0.r + c0.e) - 3 ^ c0.r) * (chainDelta [c0] / D) = 2 ^ c0.e - 1 := by
        rw [← hD_eq, hmul0, hcd]
      rw [Nat.mul_sub_right_distrib] at hmul0'
      have hle_m : 3 ^ c0.r * (chainDelta [c0] / D) ≤ 2 ^ (c0.r + c0.e) * (chainDelta [c0] / D) := by
        have hlt' : 3 ^ c0.r < 2 ^ (c0.r + c0.e) := by simpa [sumR, sumRE] using hlt
        exact Nat.mul_le_mul_right _ (Nat.le_of_lt hlt')
      rw [Nat.add_comm c0.e c0.r]
      omega
    | cons c1 rs =>
      simp only [rotateOne, List.cons_append, headR]
      have hrot := m_block_rotation_identity c0 c1 rs
      have h2e_pos : 1 ≤ 2 ^ c0.e := Nat.pow_pos (by decide)
      have hrel :
          2 ^ (c0.e + c1.r) * chainDelta ((c1 :: rs) ++ [c0]) =
          3 ^ c0.r * chainDelta (c0 :: c1 :: rs) + D * (2 ^ c0.e - 1) := by
        dsimp only [D]
        rw [Nat.mul_sub_right_distrib]
        have hle : 3 ^ sumR (c0 :: c1 :: rs) * (2 ^ c0.e - 1) ≤
            2 ^ sumRE (c0 :: c1 :: rs) * (2 ^ c0.e - 1) :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
        omega
      have hmul1' : D * (chainDelta ((c1 :: rs) ++ [c0]) / D) = chainDelta ((c1 :: rs) ++ [c0]) :=
        hmul1
      rw [← hmul1', ← hmul0] at hrel
      have hL : 2 ^ (c0.e + c1.r) * (D * (chainDelta ((c1 :: rs) ++ [c0]) / D)) =
          D * (2 ^ (c0.e + c1.r) * (chainDelta ((c1 :: rs) ++ [c0]) / D)) := by ac_rfl
      have hR : 3 ^ c0.r * (D * (chainDelta (c0 :: c1 :: rs) / D)) + D * (2 ^ c0.e - 1) =
          D * (3 ^ c0.r * (chainDelta (c0 :: c1 :: rs) / D) + (2 ^ c0.e - 1)) := by
        rw [Nat.mul_add]; congr 1; ac_rfl
      rw [hL, hR] at hrel
      have hcancel := Nat.eq_of_mul_eq_mul_left hD_pos hrel
      simp only [List.cons_append] at hcancel
      omega
  -- 证明 u1 ≥ 1 与 x1 + 1 = 2^r1 * u1
  have hu1_pos : 1 ≤ chainDelta (rotateOne (c0 :: crest)) / D := by
    have hpos1 : 1 ≤ chainDelta (rotateOne (c0 :: crest)) := by
      cases hro : rotateOne (c0 :: crest) with
      | nil =>
        have hlen := rotateOne_length (c0 :: crest)
        rw [hro] at hlen; simp at hlen
      | cons d0 drest =>
        have hall' : ∀ b ∈ d0 :: drest, 1 ≤ b.r ∧ 1 ≤ b.e := by
          intro b hb
          rw [← hro, mem_rotateOne_iff] at hb
          exact hall b hb
        exact (chainDelta_pos_and_odd drest d0 hall').1
    by_cases h0 : chainDelta (rotateOne (c0 :: crest)) / D = 0
    · rw [h0, Nat.mul_zero] at hmul1; omega
    · exact Nat.pos_of_ne_zero h0
  have hr1_pos : 1 ≤ headR (rotateOne (c0 :: crest)) := by
    cases hro : rotateOne (c0 :: crest) with
    | nil =>
      have hlen := rotateOne_length (c0 :: crest)
      rw [hro] at hlen; simp at hlen
    | cons d0 drest =>
      have hd0 : d0 ∈ c0 :: crest := by
        rw [← mem_rotateOne_iff, hro]; exact List.mem_cons_self _ _
      exact (hall d0 hd0).1
  have hx1_add : x1 + 1 = 2 ^ headR (rotateOne (c0 :: crest)) * (chainDelta (rotateOne (c0 :: crest)) / D) := by
    dsimp only [x1]
    have h2r1 : 2 ≤ 2 ^ headR (rotateOne (c0 :: crest)) := by
      have : 2 ^ 1 ≤ 2 ^ headR (rotateOne (c0 :: crest)) := Nat.pow_le_pow_right (by decide) hr1_pos
      simpa using this
    have : 2 ≤ 2 ^ headR (rotateOne (c0 :: crest)) * (chainDelta (rotateOne (c0 :: crest)) / D) :=
      Nat.le_trans h2r1 (Nat.le_mul_of_pos_right _ hu1_pos)
    omega
  -- 用 odd_run_exact + even_run_exact 完成一步块迭代！
  have hodd := odd_run_exact c0.r hu0_pos hx0_add
  have heven_arg : iterT c0.r x0 = 2 ^ c0.e * x1 := by
    have hmul_x1 : 2 ^ c0.e * (x1 + 1) =
        2 ^ (c0.e + headR (rotateOne (c0 :: crest))) * (chainDelta (rotateOne (c0 :: crest)) / D) := by
      rw [hx1_add, ← Nat.mul_assoc, ← Nat.pow_add]
    rw [Nat.mul_add, Nat.mul_one] at hmul_x1
    omega
  have heven := even_run_exact c0.e heven_arg
  rw [iterT_add_ex, heven]

/-- **3. 标量整除精确重构 Collatz 循环定理**：
    对任意非空块表 `b0 :: rest`（∀ b, b.r ≥ 1 ∧ b.e ≥ 1），
    只要满足单条标量条件 `3^S < 2^k` 且 `(2^k - 3^S) ∣ waveSum (b0 :: rest)`，
    则令 `x₀ := waveSum (b0 :: rest) / (2^k - 3^S)`，必有：
      1) `1 ≤ x₀` 且 `x₀` 为奇数；
      2) `iterT (sumRE (b0 :: rest)) x₀ = x₀`（真实闭合正整数 Collatz 循环！）。 -/
theorem waveSum_dvd_reconstructs_cycle (b0 : Block) (rest : List Block)
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e)
    (hlt : 3 ^ sumR (b0 :: rest) < 2 ^ sumRE (b0 :: rest))
    (hdvd : (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)) ∣ waveSum (b0 :: rest)) :
    let D := 2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)
    let x₀ := waveSum (b0 :: rest) / D
    1 ≤ x₀ ∧ x₀ % 2 = 1 ∧ iterT (sumRE (b0 :: rest)) x₀ = x₀ := by
  intro D x₀
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hr0_pos : 1 ≤ b0.r := (hall b0 (List.mem_cons_self _ _)).1
  have hS_pos : 1 ≤ sumR (b0 :: rest) := by
    change 1 ≤ b0.r + sumR rest; omega
  have hD_cd0 : D ∣ chainDelta (b0 :: rest) :=
    (waveSum_dvd_iff_chainDelta_dvd b0 rest hS_pos hlt).mp hdvd
  -- 证明 x₀ = 2^(b0.r) * (chainDelta (b0 :: rest) / D) - 1
  have hu0_pos : 1 ≤ chainDelta (b0 :: rest) / D := by
    have hpos := (chainDelta_pos_and_odd rest b0 hall).1
    have hmul := Nat.mul_div_cancel' hD_cd0
    by_cases h0 : chainDelta (b0 :: rest) / D = 0
    · rw [h0, Nat.mul_zero] at hmul; omega
    · exact Nat.pos_of_ne_zero h0
  have h2r0_ge2 : 2 ≤ 2 ^ b0.r := by
    have : 2 ^ 1 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide) hr0_pos
    simpa using this
  have h2r0_even : 2 ^ b0.r % 2 = 0 := by
    have : b0.r = (b0.r - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have hx0_eq : x₀ = 2 ^ b0.r * (chainDelta (b0 :: rest) / D) - 1 := by
    have hw := m_block_wave_sum_identity rest b0
    have hmul_cd := Nat.mul_div_cancel' hD_cd0
    have hmul_w := Nat.mul_div_cancel' hdvd
    have h2u_ge1 : 1 ≤ 2 ^ b0.r * (chainDelta (b0 :: rest) / D) :=
      Nat.le_trans (by omega : 1 ≤ 2) (Nat.le_trans h2r0_ge2 (Nat.le_mul_of_pos_right _ hu0_pos))
    have hDx : D * (2 ^ b0.r * (chainDelta (b0 :: rest) / D) - 1) = waveSum (b0 :: rest) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hcomm : D * (2 ^ b0.r * (chainDelta (b0 :: rest) / D)) =
          2 ^ b0.r * (D * (chainDelta (b0 :: rest) / D)) := by ac_rfl
      rw [hcomm, hmul_cd]
      dsimp only [D]
      omega
    have hEq : D * x₀ = D * (2 ^ b0.r * (chainDelta (b0 :: rest) / D) - 1) := by
      dsimp only [x₀]
      rw [hmul_w, hDx]
    exact Nat.eq_of_mul_eq_mul_left hD_pos hEq
  have hx0_pos_odd : 1 ≤ x₀ ∧ x₀ % 2 = 1 := by
    rw [hx0_eq]
    have hge2 : 2 ≤ 2 ^ b0.r * (chainDelta (b0 :: rest) / D) :=
      Nat.le_trans h2r0_ge2 (Nat.le_mul_of_pos_right _ hu0_pos)
    have hev : (2 ^ b0.r * (chainDelta (b0 :: rest) / D)) % 2 = 0 := by
      rw [Nat.mul_mod, h2r0_even]; omega
    omega
  -- 归纳沿 j = 0 .. (b0 :: rest).length 追踪轨道
  have hwalk : ∀ n : Nat,
      iterT (rotSumRE n (b0 :: rest)) x₀ =
        2 ^ headR (rotateBlocks n (b0 :: rest)) *
          (chainDelta (rotateBlocks n (b0 :: rest)) / D) - 1 := by
    intro n
    induction n with
    | zero =>
      simp only [rotSumRE, iterT, rotateBlocks, headR]
      exact hx0_eq
    | succ n ih =>
      simp only [rotSumRE]
      rw [iterT_add_ex, ih]
      have hrot_succ : rotateBlocks (n + 1) (b0 :: rest) =
          rotateOne (rotateBlocks n (b0 :: rest)) := rotateBlocks_succ_right n (b0 :: rest)
      rw [hrot_succ]
      cases hcur : rotateBlocks n (b0 :: rest) with
      | nil =>
        have hlen := rotateBlocks_length n (b0 :: rest)
        rw [hcur] at hlen; simp at hlen
      | cons c0 crest =>
        have hSR : sumR (c0 :: crest) = sumR (b0 :: rest) := by
          rw [← hcur]; exact sumR_rotateBlocks n _
        have hSRE : sumRE (c0 :: crest) = sumRE (b0 :: rest) := by
          rw [← hcur]; exact sumRE_rotateBlocks n _
        have hall_c : ∀ b ∈ c0 :: crest, 1 ≤ b.r ∧ 1 ≤ b.e := by
          intro b hb
          rw [← hcur, mem_rotateBlocks_iff] at hb
          exact hall b hb
        have hD_n : D ∣ chainDelta (c0 :: crest) := by
          rw [← hcur]
          exact (m_block_divisibility_rotate_iff n b0 rest hS_pos hlt).mp hD_cd0
        have hD_n1 : D ∣ chainDelta (rotateOne (c0 :: crest)) := by
          rw [← hcur, ← hrot_succ]
          exact (m_block_divisibility_rotate_iff (n + 1) b0 rest hS_pos hlt).mp hD_cd0
        have hstep := reconstruct_one_block_step c0 crest hall_c
          (by rw [hSR, hSRE]; exact hlt)
          (by rw [hSR, hSRE]; exact hD_n)
          (by rw [hSR, hSRE]; exact hD_n1)
        dsimp only at hstep
        rw [hSR, hSRE] at hstep
        simpa only [headRE, headR] using hstep
  have hclose := hwalk (b0 :: rest).length
  rw [rotSumRE_self_length, rotateBlocks_self_length] at hclose
  simp only [headR] at hclose
  rw [← hx0_eq] at hclose
  exact ⟨hx0_pos_odd.1, hx0_pos_odd.2, hclose⟩

/-! ## 第三节：任意正整数循环到块电路的分解与半壁 II 充要主定理 -/

/-- 将正整数分解为 2^v * u（u 为正奇数），纯 Nat 强归纳构造。 -/
private theorem factor_pow2_odd :
    ∀ n : Nat, 1 ≤ n → ∃ r u : Nat, 1 ≤ u ∧ u % 2 = 1 ∧ n = 2 ^ r * u := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hpar : n % 2 = 0
    · have hhalf_pos : 1 ≤ n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      obtain ⟨r, u, hu_pos, hu_odd, heq⟩ := ih (n / 2) hhalf_lt hhalf_pos
      refine ⟨r + 1, u, hu_pos, hu_odd, ?_⟩
      rw [Nat.pow_succ]
      have : 2 ^ r * 2 * u = 2 * (2 ^ r * u) := by ac_rfl
      rw [this, ← heq]; omega
    · refine ⟨0, n, hn, by omega, ?_⟩
      simp

private theorem iterT_odd_run_all_odd (r : Nat) :
    ∀ {x u : Nat}, 1 ≤ u → x + 1 = 2 ^ r * u → ∀ j, j < r → iterT j x % 2 = 1 := by
  intro x u hu hx j hj
  have hexp : r = j + (r - j) := by omega
  have hx' : x + 1 = 2 ^ j * (2 ^ (r - j) * u) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, ← hexp]; exact hx
  have hu' : 1 ≤ 2 ^ (r - j) * u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hrun := odd_run_exact j hu' hx'
  have h2pos : 1 ≤ r - j := by omega
  have h2even : 2 ^ (r - j) % 2 = 0 := by
    have : r - j = (r - j - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have hrhs_even : (3 ^ j * (2 ^ (r - j) * u)) % 2 = 0 := by
    have : 3 ^ j * (2 ^ (r - j) * u) = 2 ^ (r - j) * (3 ^ j * u) := by ac_rfl
    rw [this, Nat.mul_mod, h2even]; omega
  omega

private theorem iterT_even_run_all_even (e : Nat) :
    ∀ {y z : Nat}, y = 2 ^ e * z → ∀ j, j < e → iterT j y % 2 = 0 := by
  intro y z hy j hj
  have hexp : e = j + (e - j) := by omega
  have hy' : y = 2 ^ j * (2 ^ (e - j) * z) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, ← hexp]; exact hy
  have hrun := even_run_exact j hy'
  have h2even : 2 ^ (e - j) % 2 = 0 := by
    have : e - j = (e - j - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  rw [hrun, Nat.mul_mod, h2even]; omega

private theorem pow2_mul_odd_unique :
    ∀ (r1 u1 r2 u2 : Nat), u1 % 2 = 1 → u2 % 2 = 1 →
      2 ^ r1 * u1 = 2 ^ r2 * u2 → r1 = r2 ∧ u1 = u2 := by
  intro r1
  induction r1 with
  | zero =>
    intro u1 r2 u2 hu1 hu2 heq
    cases r2 with
    | zero => simpa using heq
    | succ r2' =>
      have hev : (2 ^ (r2' + 1) * u2) % 2 = 0 := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ r2') 2, Nat.mul_assoc]; omega
      simp at heq; omega
  | succ r1 ih =>
    intro u1 r2 u2 hu1 hu2 heq
    cases r2 with
    | zero =>
      have hev : (2 ^ (r1 + 1) * u1) % 2 = 0 := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ r1) 2, Nat.mul_assoc]; omega
      simp at heq; omega
    | succ r2' =>
      rw [Nat.pow_succ, Nat.pow_succ] at heq
      have hL : 2 ^ r1 * 2 * u1 = 2 * (2 ^ r1 * u1) := by ac_rfl
      have hR : 2 ^ r2' * 2 * u2 = 2 * (2 ^ r2' * u2) := by ac_rfl
      rw [hL, hR] at heq
      have hcan := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) heq
      have hres := ih u1 r2' u2 hu1 hu2 hcan
      exact ⟨by omega, hres.2⟩

/-- 强归纳：任意从奇数 `x` 出发、长度为 `L ≥ 1`、末步前为偶数（`iterT (L-1) x % 2 = 0`）
    且终点为奇数（`iterT L x % 2 = 1`）的轨道段，必可无损分解为合法块链 `ValidChain`。 -/
theorem decompose_orbit_to_chain :
    ∀ (L : Nat), 1 ≤ L →
    ∀ (x r_end u_end : Nat),
      x % 2 = 1 →
      iterT (L - 1) x % 2 = 0 →
      iterT L x + 1 = 2 ^ r_end * u_end →
      1 ≤ r_end → 1 ≤ u_end → u_end % 2 = 1 →
      ∃ (b0 : Block) (rest : List Block),
        (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
        b0.u % 2 = 1 ∧
        x + 1 = 2 ^ b0.r * b0.u ∧
        sumRE (b0 :: rest) = L ∧
        ValidChain (b0 :: rest) r_end u_end := by
  intro L
  induction L using Nat.strongRecOn with
  | _ L ih =>
    intro hL x r_end u_end hx_odd hprev_even hend hr_end hu_end hu_end_odd
    obtain ⟨r, u, hu_pos, hu_odd, hxu⟩ := factor_pow2_odd (x + 1) (by omega)
    have hr_pos : 1 ≤ r := by
      cases r with
      | zero => simp at hxu; omega
      | succ _ => omega
    -- 若 L - 1 < r，则 iterT (L - 1) x 为奇数，与 hprev_even 矛盾；故 r ≤ L - 1
    have hr_lt_L : r < L := by
      apply Classical.byContradiction
      intro hnot
      have hlt : L - 1 < r := by omega
      have hodd := iterT_odd_run_all_odd r hu_pos hxu (L - 1) hlt
      omega
    -- 令 y = iterT r x：y 为正偶数！
    have hy_add := odd_run_exact r hu_pos hxu
    have h3u_odd : (3 ^ r * u) % 2 = 1 := by
      rw [Nat.mul_mod, pow3_odd_ex r, hu_odd]
    have h3u_ge3 : 3 ≤ 3 ^ r * u := by
      have h3r : 3 ≤ 3 ^ r := by
        have : 3 ^ 1 ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr_pos
        simpa using this
      exact Nat.le_trans h3r (Nat.le_mul_of_pos_right _ hu_pos)
    have hy_pos : 1 ≤ iterT r x := by omega
    have hy_even : iterT r x % 2 = 0 := by omega
    obtain ⟨e, z, hz_pos, hz_odd, hyz⟩ := factor_pow2_odd (iterT r x) hy_pos
    have he_pos : 1 ≤ e := by
      cases e with
      | zero => simp at hyz; omega
      | succ _ => omega
    -- 若 L - r < e，则 iterT L x = iterT (L - r) y 为偶数，与 hend (终点奇数) 矛盾！
    have hend_odd : iterT L x % 2 = 1 := by
      have h2r_even : 2 ^ r_end % 2 = 0 := by
        have : r_end = (r_end - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      have : (2 ^ r_end * u_end) % 2 = 0 := by rw [Nat.mul_mod, h2r_even]; omega
      omega
    have hre_le_L : r + e ≤ L := by
      apply Classical.byContradiction
      intro hnot
      have hlt : L - r < e := by omega
      have hev := iterT_even_run_all_even e hyz (L - r) hlt
      have hLsplit : L = r + (L - r) := by omega
      rw [← iterT_add_ex, ← hLsplit] at hev
      omega
    have hz_eq : iterT (r + e) x = z := by
      rw [iterT_add_ex]
      exact even_run_exact e hyz
    by_cases hdone : r + e = L
    · -- 单块收尾
      have hz_end : z + 1 = 2 ^ r_end * u_end := by
        rw [← hz_eq, hdone]; exact hend
      have htr := block_transition_eq hu_pos hxu hyz hz_end
      refine ⟨⟨r, e, u⟩, [], ?_, hu_odd, hxu, ?_, ⟨he_pos, htr⟩⟩
      · intro b hb
        simp at hb; rw [hb]; exact ⟨hr_pos, he_pos, hu_pos⟩
      · simp [sumRE, hdone]
    · -- 剩余步数 L' = L - (r + e) ≥ 1，强归纳分解
      let L' := L - (r + e)
      have hL'_pos : 1 ≤ L' := by dsimp only [L']; omega
      have hL'_lt : L' < L := by dsimp only [L']; omega
      have hprev' : iterT (L' - 1) z % 2 = 0 := by
        rw [← hz_eq, ← iterT_add_ex]
        have : r + e + (L' - 1) = L - 1 := by dsimp only [L']; omega
        rw [this]; exact hprev_even
      have hend' : iterT L' z + 1 = 2 ^ r_end * u_end := by
        rw [← hz_eq, ← iterT_add_ex]
        have : r + e + L' = L := by dsimp only [L']; omega
        rw [this]; exact hend
      obtain ⟨b1, rest, hall_tail, _, hz_b1, hsum_tail, hval_tail⟩ :=
        ih L' hL'_lt hL'_pos z r_end u_end hz_odd hprev' hend' hr_end hu_end hu_end_odd
      have htr := block_transition_eq hu_pos hxu hyz hz_b1
      refine ⟨⟨r, e, u⟩, b1 :: rest, ?_, hu_odd, hxu, ?_, ⟨he_pos, htr, hval_tail⟩⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hmem
        · exact ⟨hr_pos, he_pos, hu_pos⟩
        · exact hall_tail b hmem
      · change (r + e) + sumRE (b1 :: rest) = L
        rw [hsum_tail]; dsimp only [L']; omega

private theorem cycle_iter_mul {p x : Nat} (hcyc : iterT p x = x) :
    ∀ q : Nat, iterT (q * p) x = x := by
  intro q
  induction q with
  | zero => simp [iterT]
  | succ q ih => rw [Nat.succ_mul, iterT_add_ex, ih, hcyc]

private theorem orb_of_one_or_two :
    ∀ (m x : Nat), (x = 1 ∨ x = 2) → iterT m x = 1 ∨ iterT m x = 2 := by
  intro m
  induction m with
  | zero => intro x h; exact h
  | succ m ih =>
    intro x h
    rw [iterT_succ_right]
    rcases ih x h with h1 | h2
    · right; rw [h1, T_one]
    · left; rw [h2, T_two]

private theorem all_even_strictly_decr (k : Nat) :
    ∀ x : Nat, 1 ≤ x → 1 ≤ k → (∀ j, j < k → iterT j x % 2 = 0) → iterT k x < x := by
  induction k with
  | zero => intro _ _ hk _; omega
  | succ k ih =>
    intro x hx _ hall
    have hx_even : x % 2 = 0 := hall 0 (by omega)
    have hTx_lt : T x < x := by
      unfold T; simp [hx_even]; omega
    cases k with
    | zero => simpa [iterT] using hTx_lt
    | succ k' =>
      have hTx_pos : 1 ≤ T x := by unfold T; simp [hx_even]; omega
      have hall' : ∀ j, j < k' + 1 → iterT j (T x) % 2 = 0 := by
        intro j hj
        have := hall (j + 1) (by omega)
        simpa [iterT] using this
      have hrec := ih (T x) hTx_pos (by omega) hall'
      exact Nat.lt_trans hrec hTx_lt

private theorem all_odd_strictly_incr (k : Nat) :
    ∀ x : Nat, 1 ≤ x → 1 ≤ k → (∀ j, j < k → iterT j x % 2 = 1) → x < iterT k x := by
  induction k with
  | zero => intro _ _ hk _; omega
  | succ k ih =>
    intro x hx _ hall
    have hx_odd : x % 2 = 1 := hall 0 (by omega)
    have hTx_gt : x < T x := by
      unfold T; simp [hx_odd]; omega
    cases k with
    | zero => simpa [iterT] using hTx_gt
    | succ k' =>
      have hTx_pos : 1 ≤ T x := by omega
      have hall' : ∀ j, j < k' + 1 → iterT j (T x) % 2 = 1 := by
        intro j hj
        have := hall (j + 1) (by omega)
        simpa [iterT] using this
      have hrec := ih (T x) hTx_pos (by omega) hall'
      exact Nat.lt_trans hTx_gt hrec

/-- 辅助引理：在任意正整数纯循环上，必存在相邻的 (偶数, 奇数) 跃迁点。 -/
private theorem exists_even_to_odd_on_cycle {n p : Nat}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hcyc : iterT p n = n) :
    ∃ t : Nat, iterT t n % 2 = 0 ∧ iterT (t + 1) n % 2 = 1 := by
  -- 首先必存在偶数点与奇数点
  have hex_even : ∃ a : Nat, iterT a n % 2 = 0 := by
    apply Classical.byContradiction
    intro hno
    have hall_odd : ∀ j, j < p → iterT j n % 2 = 1 := by
      intro j _
      have : ¬ iterT j n % 2 = 0 := fun h => hno ⟨j, h⟩
      omega
    have hgt := all_odd_strictly_incr p n hn hp hall_odd
    omega
  have hex_odd : ∃ b : Nat, iterT b n % 2 = 1 := by
    apply Classical.byContradiction
    intro hno
    have hall_even : ∀ j, j < p → iterT j n % 2 = 0 := by
      intro j _
      have : ¬ iterT j n % 2 = 1 := fun h => hno ⟨j, h⟩
      omega
    have hlt := all_even_strictly_decr p n hn hp hall_even
    omega
  obtain ⟨a, ha⟩ := hex_even
  obtain ⟨b, hb⟩ := hex_odd
  -- 把 b 沿周期平移到 b' > a
  let b' := b + (a + 1) * p
  have hb'_gt : a < b' := by
    have : a + 1 ≤ (a + 1) * p := Nat.le_mul_of_pos_right _ hp
    dsimp only [b']; omega
  have hb'_odd : iterT b' n % 2 = 1 := by
    dsimp only [b']
    rw [Nat.add_comm b _, iterT_add_ex, cycle_iter_mul hcyc (a + 1)]
    exact hb
  -- 找最小 d 满足 iterT (a + d) n 为奇数
  have hExd : ∃ d : Nat, iterT (a + d) n % 2 = 1 := ⟨b' - a, by
    have : a + (b' - a) = b' := by omega
    rw [this]; exact hb'_odd⟩
  -- 内联最小自然数原理
  suffices hleast : ∀ P : Nat → Prop, (∃ d, P d) → ∃ d, P d ∧ ∀ m, m < d → ¬ P m by
    obtain ⟨d, hd_odd, hd_min⟩ := hleast (fun d => iterT (a + d) n % 2 = 1) hExd
    have hd_pos : 1 ≤ d := by
      cases d with
      | zero => simp at hd_odd; omega
      | succ _ => omega
    refine ⟨a + (d - 1), ?_, ?_⟩
    · have hnot := hd_min (d - 1) (by omega)
      omega
    · have : a + (d - 1) + 1 = a + d := by omega
      rw [this]; exact hd_odd
  intro P ⟨d0, hd0⟩
  induction d0 using Nat.strongRecOn with
  | _ d0 ih =>
    by_cases h : ∃ m, m < d0 ∧ P m
    · rcases h with ⟨m, hm_lt, hm⟩
      exact ih m hm_lt hm
    · refine ⟨d0, hd0, fun m hm hp => h ⟨m, hm, hp⟩⟩

/-- **公开桥定理 1（迭代映射闭合循环 → 合法块链 `ValidChain`）**：
    对任意正整数纯循环 `iterT k n = n`（`1 ≤ n`, `1 ≤ k`），存在循环上的块起点 `t < k` 与非空块链 `b0 :: rest`，
    满足 `iterT t n = 2 ^ b0.r * b0.u - 1`、`sumRE (b0 :: rest) = k` 与 `ValidChain (b0 :: rest) b0.r b0.u`
    （且若 `n ≠ 1 ∧ n ≠ 2`，则 `3 ≤ 2 ^ b0.r * b0.u - 1`）。 -/
theorem iterT_cycle_to_validChain {n k : Nat}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n) :
    ∃ (b0 : Block) (rest : List Block) (t : Nat),
      t < k ∧
      iterT t n = 2 ^ b0.r * b0.u - 1 ∧
      (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
      b0.u % 2 = 1 ∧
      sumRE (b0 :: rest) = k ∧
      ValidChain (b0 :: rest) b0.r b0.u ∧
      ((¬ (n = 1 ∨ n = 2)) → 3 ≤ 2 ^ b0.r * b0.u - 1) := by
  obtain ⟨t0, ht0_even, ht0_odd⟩ := exists_even_to_odd_on_cycle hn hk hcyc
  let t := (t0 + 1) % k
  have ht_lt : t < k := Nat.mod_lt (t0 + 1) (by omega)
  have ht_eq : iterT t n = iterT (t0 + 1) n := by
    have hdiv : t0 + 1 = (t0 + 1) / k * k + t := by
      have h := Nat.div_add_mod (t0 + 1) k
      rw [Nat.mul_comm k ((t0 + 1) / k)] at h
      omega
    conv => rhs; rw [hdiv]
    rw [iterT_add_ex, cycle_iter_mul hcyc ((t0 + 1) / k)]
  let x₀ := iterT (t0 + 1) n
  have hx0_cyc : iterT k x₀ = x₀ := by
    dsimp only [x₀]
    rw [← iterT_add_ex, Nat.add_comm (t0 + 1) k, iterT_add_ex, hcyc]
  have hx0_pos : 1 ≤ x₀ := iterT_pos (t0 + 1) hn
  have hprev_even : iterT (k - 1) x₀ % 2 = 0 := by
    dsimp only [x₀]
    rw [← iterT_add_ex]
    have hadd : t0 + 1 + (k - 1) = k + t0 := by omega
    rw [hadd, iterT_add_ex, hcyc]
    exact ht0_even
  obtain ⟨r0, u0, hu0_pos, hu0_odd, hx0_fac⟩ := factor_pow2_odd (x₀ + 1) (by omega)
  have hr0_pos : 1 ≤ r0 := by
    cases r0 with
    | zero => simp at hx0_fac; omega
    | succ _ => omega
  have hend_fac : iterT k x₀ + 1 = 2 ^ r0 * u0 := by rw [hx0_cyc]; exact hx0_fac
  obtain ⟨b0, rest, hall3, hb0_odd, hx0_b0, hsumRE, hval⟩ :=
    decompose_orbit_to_chain k hk x₀ r0 u0 ht0_odd hprev_even hend_fac hr0_pos hu0_pos hu0_odd
  have hbu_eq : b0.r = r0 ∧ b0.u = u0 :=
    pow2_mul_odd_unique b0.r b0.u r0 u0 hb0_odd hu0_odd (by omega)
  have hval_closed : ValidChain (b0 :: rest) b0.r b0.u := by
    rw [hbu_eq.1, hbu_eq.2]; exact hval
  have hx0_b0_eq : 2 ^ b0.r * b0.u - 1 = x₀ := by omega
  refine ⟨b0, rest, t, ht_lt, by rw [ht_eq, hx0_b0_eq], hall3, hb0_odd, hsumRE, hval_closed, ?_⟩
  intro hnot12
  have hx0_not12 : ¬ (x₀ = 1 ∨ x₀ = 2) := by
    intro h12
    have hback : iterT ((t0 + 1) * k - (t0 + 1)) x₀ = n := by
      dsimp only [x₀]
      rw [← iterT_add_ex]
      have hle : t0 + 1 ≤ (t0 + 1) * k := Nat.le_mul_of_pos_right _ hk
      rw [Nat.add_sub_cancel' hle]
      exact cycle_iter_mul hcyc (t0 + 1)
    have hn12 := orb_of_one_or_two ((t0 + 1) * k - (t0 + 1)) x₀ h12
    rw [hback] at hn12
    exact hnot12 hn12
  omega

/-- **公开桥定理 2（轨道极小循环点 → 以 `n` 为首块的合法块链 `ValidChain`）**：
    若 `n ≥ 2` 为周期 `k ≥ 1` 循环 `iterT k n = n` 的极小元素（`∀ j < k, n ≤ iterT j n`），
    则 `n` 自动为奇数块起点，且存在非空块链 `b0 :: rest` 直接以 `n = 2 ^ b0.r * b0.u - 1` 为首块。 -/
theorem iterT_min_cycle_to_validChain {n k : Nat}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n) :
    ∃ (b0 : Block) (rest : List Block),
      n = 2 ^ b0.r * b0.u - 1 ∧
      (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) ∧
      b0.u % 2 = 1 ∧
      sumRE (b0 :: rest) = k ∧
      ValidChain (b0 :: rest) b0.r b0.u ∧
      3 ≤ 2 ^ b0.r * b0.u - 1 := by
  have hn_odd : n % 2 = 1 := by
    by_cases hev : n % 2 = 0
    · exfalso
      have hT : iterT 1 n = n / 2 := by
        simp only [iterT, T]
        rw [if_pos hev]
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero => rw [hT] at hcyc; omega
        | succ k'' =>
          have hle := hmin 1 (by omega)
          omega
    · omega
  have hprev_even : iterT (k - 1) n % 2 = 0 := by
    by_cases hev : iterT (k - 1) n % 2 = 0
    · exact hev
    · exfalso
      have hT : T (iterT (k - 1) n) = n := by
        rw [← iterT_succ_right]
        have hs : k - 1 + 1 = k := by omega
        rw [hs]; exact hcyc
      have hstep : T (iterT (k - 1) n) = (3 * iterT (k - 1) n + 1) / 2 := by
        unfold T
        rw [if_neg hev]
      have hle : n ≤ iterT (k - 1) n := hmin (k - 1) (by omega)
      omega
  obtain ⟨r0, u0, hu0_pos, hu0_odd, hn_fac⟩ := factor_pow2_odd (n + 1) (by omega)
  have hr0_pos : 1 ≤ r0 := by
    cases r0 with
    | zero => simp at hn_fac; omega
    | succ _ => omega
  have hend_fac : iterT k n + 1 = 2 ^ r0 * u0 := by rw [hcyc]; exact hn_fac
  obtain ⟨b0, rest, hall3, hb0_odd, hn_b0, hsumRE, hval⟩ :=
    decompose_orbit_to_chain k hk n r0 u0 hn_odd hprev_even hend_fac hr0_pos hu0_pos hu0_odd
  have hbu_eq : b0.r = r0 ∧ b0.u = u0 :=
    pow2_mul_odd_unique b0.r b0.u r0 u0 hb0_odd hu0_odd (by omega)
  have hval_closed : ValidChain (b0 :: rest) b0.r b0.u := by
    rw [hbu_eq.1, hbu_eq.2]; exact hval
  have hn_b0_eq : 2 ^ b0.r * b0.u - 1 = n := by omega
  exact ⟨b0, rest, hn_b0_eq.symm, hall3, hb0_odd, hsumRE, hval_closed, by omega⟩

/-- **4. 半壁 II 标量整除充要主定理（Route II-1 核心里程碑）**：
    正整数上不存在非平凡 Collatz 循环（`NoNonTrivialPositiveCycles`），
    **当且仅当** 不存在任何非空正整数块指数表 `(r_i, e_i) ∈ ℤ_{≥1}²` 满足：
      3^S < 2^k  ∧  (2^k - 3^S) ∣ W(r, e)  ∧  (2^k - 3^S) < W(r, e)。 -/
theorem half2_iff_no_nontrivial_waveSum_dvd :
    NoNonTrivialPositiveCycles ↔
      ¬ ∃ (b0 : Block) (rest : List Block),
          (∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) ∧
          3 ^ sumR (b0 :: rest) < 2 ^ sumRE (b0 :: rest) ∧
          (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)) ∣ waveSum (b0 :: rest) ∧
          (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)) < waveSum (b0 :: rest) := by
  constructor
  · intro hHalf2
    rintro ⟨b0, rest, hall, hlt, hdvd, hgt⟩
    have hrec := waveSum_dvd_reconstructs_cycle b0 rest hall hlt hdvd
    rcases hrec with ⟨hx_pos, hx_odd, hx_cyc⟩
    let D := 2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)
    let x₀ := waveSum (b0 :: rest) / D
    have hD_pos : 0 < D := by dsimp only [D]; omega
    have hmul : D * x₀ = waveSum (b0 :: rest) := Nat.mul_div_cancel' hdvd
    have hx_ge2 : 2 ≤ x₀ := by
      by_cases h1 : x₀ ≤ 1
      · have hle : D * x₀ ≤ D * 1 := Nat.mul_le_mul_left D h1
        rw [hmul, Nat.mul_one] at hle
        dsimp only [D] at hle; omega
      · omega
    have hk_pos : 1 ≤ sumRE (b0 :: rest) := by
      have := hall b0 (List.mem_cons_self _ _)
      change 1 ≤ (b0.r + b0.e) + sumRE rest; omega
    have h12 := hHalf2 x₀ (sumRE (b0 :: rest)) hx_pos hk_pos hx_cyc
    rcases h12 with h1 | h2
    · omega
    · dsimp only [x₀] at h2; rw [h2] at hx_odd; simp at hx_odd
  · intro hNo n p hn hp hcyc
    apply Classical.byContradiction
    intro hnot12
    obtain ⟨t, ht_even, ht1_odd⟩ := exists_even_to_odd_on_cycle hn hp hcyc
    let x₀ := iterT (t + 1) n
    have hx0_cyc : iterT p x₀ = x₀ := by
      dsimp only [x₀]
      rw [← iterT_add_ex, Nat.add_comm (t + 1) p, iterT_add_ex, hcyc]
    have hx0_pos : 1 ≤ x₀ := iterT_pos (t + 1) hn
    -- 证明 x₀ ≠ 1 且 x₀ ≠ 2（否则 n = iterT ((t+1)*p - (t+1)) x₀ ∈ {1, 2}）
    have hx0_not12 : ¬ (x₀ = 1 ∨ x₀ = 2) := by
      intro h12
      have hback : iterT ((t + 1) * p - (t + 1)) x₀ = n := by
        dsimp only [x₀]
        rw [← iterT_add_ex]
        have hle : t + 1 ≤ (t + 1) * p := Nat.le_mul_of_pos_right _ hp
        rw [Nat.add_sub_cancel' hle]
        exact cycle_iter_mul hcyc (t + 1)
      have hn12 := orb_of_one_or_two ((t + 1) * p - (t + 1)) x₀ h12
      rw [hback] at hn12
      exact hnot12 hn12
    have hx0_ge3 : 3 ≤ x₀ := by omega
    -- 证明 iterT (p - 1) x₀ 为偶数
    have hprev_even : iterT (p - 1) x₀ % 2 = 0 := by
      dsimp only [x₀]
      rw [← iterT_add_ex]
      have hadd : t + 1 + (p - 1) = p + t := by omega
      rw [hadd, iterT_add_ex, hcyc]
      exact ht_even
    -- 将 x₀ + 1 分解为 2^r0 * u0
    obtain ⟨r0, u0, hu0_pos, hu0_odd, hx0_fac⟩ := factor_pow2_odd (x₀ + 1) (by omega)
    have hr0_pos : 1 ≤ r0 := by
      cases r0 with
      | zero => simp at hx0_fac; omega
      | succ _ => omega
    have hend_fac : iterT p x₀ + 1 = 2 ^ r0 * u0 := by rw [hx0_cyc]; exact hx0_fac
    obtain ⟨b0, rest, hall3, hb0_odd, hx0_b0, _, hval⟩ :=
      decompose_orbit_to_chain p hp x₀ r0 u0 ht1_odd hprev_even hend_fac hr0_pos hu0_pos hu0_odd
    have hbu_eq : b0.r = r0 ∧ b0.u = u0 :=
      pow2_mul_odd_unique b0.r b0.u r0 u0 hb0_odd hu0_odd (by omega)
    have hval_closed : ValidChain (b0 :: rest) b0.r b0.u := by
      rw [hbu_eq.1, hbu_eq.2]; exact hval
    have hlt := (m_block_cramer_master b0 rest hval_closed).2
    have hb0_u_pos : 1 ≤ b0.u := (hall3 b0 (List.mem_cons_self _ _)).2.2
    have hweq := m_block_wave_sum_cycle_eq b0 rest hb0_u_pos hval_closed
    have hx0_b0_eq : 2 ^ b0.r * b0.u - 1 = x₀ := by omega
    rw [hx0_b0_eq] at hweq
    have hD_pos : 0 < 2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest) := by omega
    have hmul_D : (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)) * x₀ = waveSum (b0 :: rest) := by
      rw [Nat.mul_sub_right_distrib]
      have hle : 3 ^ sumR (b0 :: rest) * x₀ ≤ 2 ^ sumRE (b0 :: rest) * x₀ :=
        Nat.mul_le_mul_right x₀ (Nat.le_of_lt hlt)
      omega
    have hdvd : (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)) ∣ waveSum (b0 :: rest) :=
      ⟨x₀, hmul_D.symm⟩
    have hgt : 2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest) < waveSum (b0 :: rest) := by
      have hle2 : (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)) * 2 ≤
          (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)) * x₀ :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    exact hNo ⟨b0, rest, fun b hb => ⟨(hall3 b hb).1, (hall3 b hb).2.1⟩, hlt, hdvd, hgt⟩

/-! ## 第四节：3n-1 对偶波浪和定理（揭示 +1 vs -1 精准符号翻转） -/

/-- 3n-1 系统的合法块链定义：2^(e_i + r_{next}) * u_{next} + 2^(e_i) = 3^(r_i) * u_i + 1。 -/
def ValidChainMinus : List Block → Nat → Nat → Prop
  | [], _, _ => True
  | [b], r_end, u_end =>
      1 ≤ b.e ∧ 2 ^ (b.e + r_end) * u_end + 2 ^ b.e = 3 ^ b.r * b.u + 1
  | b₁ :: b₂ :: bs, r_end, u_end =>
      1 ≤ b₁.e ∧
      2 ^ (b₁.e + b₂.r) * b₂.u + 2 ^ b₁.e = 3 ^ b₁.r * b₁.u + 1 ∧
      ValidChainMinus (b₂ :: bs) r_end u_end

private theorem chain_cramer_minus_aux :
    ∀ (bs : List Block) (b0 : Block) (r_end u_end : Nat),
      ValidChainMinus (b0 :: bs) r_end u_end →
      2 ^ (sumRE (b0 :: bs) + r_end - b0.r) * u_end + chainDelta (b0 :: bs) =
        3 ^ sumR (b0 :: bs) * b0.u := by
  intro bs
  induction bs with
  | nil =>
    intro b0 r_end u_end hvalid
    rcases hvalid with ⟨he0, heq0⟩
    have h2e : 1 ≤ 2 ^ b0.e := Nat.pow_pos (by decide)
    have hexp : sumRE [b0] + r_end - b0.r = b0.e + r_end := by simp [sumRE]; omega
    simp only [sumR, chainDelta, Nat.add_zero]
    rw [hexp]; omega
  | cons b1 rest ih =>
    intro b0 r_end u_end hvalid
    rcases hvalid with ⟨he0, heq0, hrest⟩
    have h2e : 1 ≤ 2 ^ b0.e := Nat.pow_pos (by decide)
    have hf0 : 2 ^ (b0.e + b1.r) * b1.u + (2 ^ b0.e - 1) = 3 ^ b0.r * b0.u := by omega
    have htail := ih b1 r_end u_end hrest
    have hexp :
        sumRE (b0 :: b1 :: rest) + r_end - b0.r =
        (b0.e + b1.r) + (sumRE (b1 :: rest) + r_end - b1.r) := by
      simp only [sumRE]; omega
    rw [hexp, Nat.pow_add, Nat.mul_assoc]
    have hsc :
        2 ^ (b0.e + b1.r) * (2 ^ (sumRE (b1 :: rest) + r_end - b1.r) * u_end) +
          2 ^ (b0.e + b1.r) * chainDelta (b1 :: rest) =
        2 ^ (b0.e + b1.r) * (3 ^ sumR (b1 :: rest) * b1.u) := by
      rw [← Nat.mul_add, htail]
    have h1 : 2 ^ (b0.e + b1.r) * (3 ^ sumR (b1 :: rest) * b1.u) =
        3 ^ sumR (b1 :: rest) * (2 ^ (b0.e + b1.r) * b1.u) := by ac_rfl
    rw [h1] at hsc
    have h2 : 3 ^ sumR (b1 :: rest) * (2 ^ (b0.e + b1.r) * b1.u) +
        3 ^ sumR (b1 :: rest) * (2 ^ b0.e - 1) =
        3 ^ sumR (b0 :: b1 :: rest) * b0.u := by
      rw [← Nat.mul_add, hf0]
      have hsr : sumR (b0 :: b1 :: rest) = b0.r + sumR (b1 :: rest) := rfl
      rw [hsr, Nat.pow_add]; ac_rfl
    change 2 ^ (b0.e + b1.r) * (2 ^ (sumRE (b1 :: rest) + r_end - b1.r) * u_end) +
      (3 ^ sumR (b1 :: rest) * (2 ^ b0.e - 1) + 2 ^ (b0.e + b1.r) * chainDelta (b1 :: rest)) =
      3 ^ sumR (b0 :: b1 :: rest) * b0.u
    omega

/-- **5a. 3n-1 一般 m-块 Cramer 主定理**：
    任意 3n-1 闭合 m-块正循环精确满足 `(3^S - 2^k) * u₀ = Δ₀` 且 `2^k < 3^S`。 -/
theorem tminus_m_block_cramer_master (b0 : Block) (bs : List Block)
    (hcyc : ValidChainMinus (b0 :: bs) b0.r b0.u) :
    2 ^ sumRE (b0 :: bs) * b0.u + chainDelta (b0 :: bs) = 3 ^ sumR (b0 :: bs) * b0.u ∧
    2 ^ sumRE (b0 :: bs) < 3 ^ sumR (b0 :: bs) := by
  have haux := chain_cramer_minus_aux bs b0 b0.r b0.u hcyc
  have hexp : sumRE (b0 :: bs) + b0.r - b0.r = sumRE (b0 :: bs) := by omega
  rw [hexp] at haux
  have he0 : 1 ≤ b0.e := by
    cases bs with
    | nil => exact hcyc.1
    | cons _ _ => exact hcyc.1
  have h2e_ge2 : 2 ≤ 2 ^ b0.e := by
    have : 2 ^ 1 ≤ 2 ^ b0.e := Nat.pow_le_pow_right (by decide) he0
    simpa using this
  have hDelta_pos : 0 < chainDelta (b0 :: bs) := by
    cases bs with
    | nil => simp only [chainDelta]; omega
    | cons b1 rest =>
      simp only [chainDelta]
      have h3p : 0 < 3 ^ sumR (b1 :: rest) := Nat.pow_pos (by decide)
      have hmul : 0 < 3 ^ sumR (b1 :: rest) * (2 ^ b0.e - 1) := Nat.mul_pos h3p (by omega)
      omega
  have hlt : 2 ^ sumRE (b0 :: bs) * b0.u < 3 ^ sumR (b0 :: bs) * b0.u := by omega
  exact ⟨haux, Nat.lt_of_mul_lt_mul_right hlt⟩

/-- **5b. 3n-1 对偶波浪和主定理**：
    对 3n-1 闭合 m-块正循环（起点 `x₀ = 2^(b0.r) * b0.u + 1`），精确满足完全相同的 `waveSum`：
      (3^S - 2^k) * x₀ = waveSum (b0 :: bs)（无减法下溢形式）！ -/
theorem tminus_m_block_wave_sum_cycle_eq (b0 : Block) (bs : List Block)
    (hcyc : ValidChainMinus (b0 :: bs) b0.r b0.u) :
    2 ^ sumRE (b0 :: bs) * (2 ^ b0.r * b0.u + 1) + waveSum (b0 :: bs) =
      3 ^ sumR (b0 :: bs) * (2 ^ b0.r * b0.u + 1) := by
  have hc := (tminus_m_block_cramer_master b0 bs hcyc).1
  have hw := m_block_wave_sum_identity bs b0
  have hmul : 2 ^ b0.r * (2 ^ sumRE (b0 :: bs) * b0.u + chainDelta (b0 :: bs)) =
      2 ^ b0.r * (3 ^ sumR (b0 :: bs) * b0.u) := congrArg (2 ^ b0.r * ·) hc
  rw [Nat.mul_add] at hmul
  have hL : 2 ^ b0.r * (2 ^ sumRE (b0 :: bs) * b0.u) =
      2 ^ sumRE (b0 :: bs) * (2 ^ b0.r * b0.u) := by ac_rfl
  have hR : 2 ^ b0.r * (3 ^ sumR (b0 :: bs) * b0.u) =
      3 ^ sumR (b0 :: bs) * (2 ^ b0.r * b0.u) := by ac_rfl
  rw [hL, hR] at hmul
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
  omega

/-! ## 第五节：锯齿单调性与前/后缀选票主定理 -/

private theorem waveSum_pos (b0 : Block) (bs : List Block)
    (hr0 : 1 ≤ b0.r) : 0 < waveSum (b0 :: bs) := by
  change 0 < 3 ^ sumR bs * (3 ^ b0.r - 2 ^ b0.r) + 2 ^ (b0.r + b0.e) * waveSum bs
  have hlt_all : ∀ r : Nat, 1 ≤ r → 2 ^ r < 3 ^ r := by
    intro r
    induction r with
    | zero => intro h; omega
    | succ r ih =>
      intro _
      cases r with
      | zero => decide
      | succ r' =>
        have hprev := ih (by omega)
        rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hlt : 2 ^ b0.r < 3 ^ b0.r := hlt_all b0.r hr0
  have h3p : 0 < 3 ^ sumR bs := Nat.pow_pos (by decide)
  have hmul : 0 < 3 ^ sumR bs * (3 ^ b0.r - 2 ^ b0.r) := Nat.mul_pos h3p (by omega)
  omega

/-- **6a. 锯齿前缀精确恒等式**：
    对任意从 `x₀ = 2^(b0.r)*b0.u - 1` 跃迁到 `x_end = 2^(r_end)*u_end - 1` 的合法块链 `pref = b0 :: bs`，
    精确成立：
      2^(sumRE pref) * x_end = 3^(sumR pref) * x₀ + waveSum pref。 -/
theorem sawtooth_prefix_identity (b0 : Block) (bs : List Block) (r_end u_end : Nat)
    (hu0 : 1 ≤ b0.u) (hu_end : 1 ≤ u_end)
    (hval : ValidChain (b0 :: bs) r_end u_end) :
    2 ^ sumRE (b0 :: bs) * (2 ^ r_end * u_end - 1) =
      3 ^ sumR (b0 :: bs) * (2 ^ b0.r * b0.u - 1) + waveSum (b0 :: bs) := by
  -- 复用 chain_cramer_aux 的一般形式：乘以 2^(b0.r)
  have hc : 2 ^ (sumRE (b0 :: bs) + r_end - b0.r) * u_end =
      3 ^ sumR (b0 :: bs) * b0.u + chainDelta (b0 :: bs) := by
    -- 用 m_block_wave_sum_identity + 归纳直接重证一遍或从 BlockCircuitGeneral 推导；
    -- 注意 chain_cramer_aux 在 BlockCircuitGeneral 中为 private，故这里直接给出紧凑的 12 行归纳！
    clear hu0 hu_end
    induction bs generalizing b0 with
    | nil =>
      rcases hval with ⟨he0, heq0⟩
      have h2e : 1 ≤ 2 ^ b0.e := Nat.pow_pos (by decide)
      have hexp : sumRE [b0] + r_end - b0.r = b0.e + r_end := by simp [sumRE]; omega
      simp only [sumR, chainDelta, Nat.add_zero]
      rw [hexp]; omega
    | cons b1 rest ih =>
      rcases hval with ⟨he0, heq0, hrest⟩
      have h2e : 1 ≤ 2 ^ b0.e := Nat.pow_pos (by decide)
      have hf0 : 2 ^ (b0.e + b1.r) * b1.u = 3 ^ b0.r * b0.u + (2 ^ b0.e - 1) := by omega
      have htail := ih b1 hrest
      have hexp :
          sumRE (b0 :: b1 :: rest) + r_end - b0.r =
          (b0.e + b1.r) + (sumRE (b1 :: rest) + r_end - b1.r) := by
        simp only [sumRE]; omega
      rw [hexp, Nat.pow_add, Nat.mul_assoc, htail, Nat.mul_add]
      have h1 : 2 ^ (b0.e + b1.r) * (3 ^ sumR (b1 :: rest) * b1.u) =
          3 ^ sumR (b1 :: rest) * (2 ^ (b0.e + b1.r) * b1.u) := by ac_rfl
      rw [h1, hf0, Nat.mul_add]
      have h2 : 3 ^ sumR (b1 :: rest) * (3 ^ b0.r * b0.u) =
          3 ^ sumR (b0 :: b1 :: rest) * b0.u := by
        have hsr : sumR (b0 :: b1 :: rest) = b0.r + sumR (b1 :: rest) := rfl
        rw [hsr, Nat.pow_add]; ac_rfl
      rw [h2, Nat.add_assoc]; rfl
  have hw := m_block_wave_sum_identity bs b0
  have hmul := congrArg (2 ^ b0.r * ·) hc
  dsimp only at hmul
  rw [Nat.mul_add] at hmul
  have hexp_L : b0.r + (sumRE (b0 :: bs) + r_end - b0.r) = sumRE (b0 :: bs) + r_end := by
    have : b0.r ≤ sumRE (b0 :: bs) := by
      change b0.r ≤ (b0.r + b0.e) + sumRE bs; omega
    omega
  have hL : 2 ^ b0.r * (2 ^ (sumRE (b0 :: bs) + r_end - b0.r) * u_end) =
      2 ^ sumRE (b0 :: bs) * (2 ^ r_end * u_end) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, hexp_L, Nat.pow_add, Nat.mul_assoc]
  have hR : 2 ^ b0.r * (3 ^ sumR (b0 :: bs) * b0.u) =
      3 ^ sumR (b0 :: bs) * (2 ^ b0.r * b0.u) := by ac_rfl
  rw [hL, hR] at hmul
  have hx0_ge : 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hxe_ge : 1 ≤ 2 ^ r_end * u_end := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hs1 : 2 ^ sumRE (b0 :: bs) * (2 ^ r_end * u_end - 1) + 2 ^ sumRE (b0 :: bs) =
      2 ^ sumRE (b0 :: bs) * (2 ^ r_end * u_end) := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hs2 : 3 ^ sumR (b0 :: bs) * (2 ^ b0.r * b0.u - 1) + 3 ^ sumR (b0 :: bs) =
      3 ^ sumR (b0 :: bs) * (2 ^ b0.r * b0.u) := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

/-- **6b. 极大起点前缀选票定理**：
    若从块 `b0` 出发的合法链到达块起点 `x_end ≤ x₀`（例如 `x₀ = x_max`），
    则该前缀严格位于 log₂3 上方：`3^(sumR pref) < 2^(sumRE pref)`！ -/
theorem cycle_max_prefix_ballot (b0 : Block) (bs : List Block) (r_end u_end : Nat)
    (hr0 : 1 ≤ b0.r) (hu0 : 1 ≤ b0.u) (hu_end : 1 ≤ u_end)
    (hval : ValidChain (b0 :: bs) r_end u_end)
    (hmax : 2 ^ r_end * u_end - 1 ≤ 2 ^ b0.r * b0.u - 1) :
    3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs) := by
  have hid := sawtooth_prefix_identity b0 bs r_end u_end hu0 hu_end hval
  have hw_pos := waveSum_pos b0 bs hr0
  have hle : 2 ^ sumRE (b0 :: bs) * (2 ^ r_end * u_end - 1) ≤
      2 ^ sumRE (b0 :: bs) * (2 ^ b0.r * b0.u - 1) :=
    Nat.mul_le_mul_left _ hmax
  have hlt : 3 ^ sumR (b0 :: bs) * (2 ^ b0.r * b0.u - 1) <
      2 ^ sumRE (b0 :: bs) * (2 ^ b0.r * b0.u - 1) := by omega
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **6c. 极小起点后缀选票定理**：
    若合法后缀链从 `x_mid ≥ x_end`（例如 `x_end = x_min`）回到 `x_end`，
    则该后缀严格位于 log₂3 上方：`3^(sumR suff) < 2^(sumRE suff)`！ -/
theorem cycle_min_suffix_ballot (b_mid : Block) (suff : List Block) (r_min u_min : Nat)
    (hrm : 1 ≤ b_mid.r) (hum : 1 ≤ b_mid.u) (humin : 1 ≤ u_min)
    (hval : ValidChain (b_mid :: suff) r_min u_min)
    (hmin : 2 ^ r_min * u_min - 1 ≤ 2 ^ b_mid.r * b_mid.u - 1) :
    3 ^ sumR (b_mid :: suff) < 2 ^ sumRE (b_mid :: suff) := by
  have hid := sawtooth_prefix_identity b_mid suff r_min u_min hum humin hval
  have hw_pos := waveSum_pos b_mid suff hrm
  have hle : 3 ^ sumR (b_mid :: suff) * (2 ^ r_min * u_min - 1) ≤
      3 ^ sumR (b_mid :: suff) * (2 ^ b_mid.r * b_mid.u - 1) :=
    Nat.mul_le_mul_left _ hmin
  have hlt : 3 ^ sumR (b_mid :: suff) * (2 ^ r_min * u_min - 1) <
      2 ^ sumRE (b_mid :: suff) * (2 ^ r_min * u_min - 1) := by omega
  exact Nat.lt_of_mul_lt_mul_right hlt

/-! ## 第六节：3-adic LTE 模 9 升幂定理与精确赋值锁死 -/

private theorem four_pow_mod9 (a : Nat) :
    (a % 3 = 0 → 4 ^ a % 9 = 1) ∧
    (a % 3 = 1 → 4 ^ a % 9 = 4) ∧
    (a % 3 = 2 → 4 ^ a % 9 = 7) := by
  induction a with
  | zero =>
    refine ⟨fun _ => by decide, fun h => by omega, fun h => by omega⟩
  | succ a ih =>
    rw [Nat.pow_succ]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h2 := ih.2.2 (by omega)
      omega
    · intro h
      have h0 := ih.1 (by omega)
      omega
    · intro h
      have h1 := ih.2.1 (by omega)
      omega

private theorem pow2_two_mul (a : Nat) : 2 ^ (2 * a) = 4 ^ a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have : 2 * (a + 1) = 2 * a + 2 := by omega
    rw [this, Nat.pow_add, ih, Nat.pow_succ]; rfl

/-- **7a. 3-adic LTE 模 9 精确准则**：
    对任意 `a : Nat`，`9 ∣ (2^(2*a) - 1) ↔ 3 ∣ a`（等价于 `v_3(2^(2a) - 1) ≥ 2 ↔ v_3(a) ≥ 1`）。 -/
theorem pow2_even_sub_one_mod9_iff (a : Nat) :
    (2 ^ (2 * a) - 1) % 9 = 0 ↔ a % 3 = 0 := by
  rw [pow2_two_mul]
  have h4pos : 1 ≤ 4 ^ a := Nat.pow_pos (by decide)
  have hmod := four_pow_mod9 a
  constructor
  · intro h9
    by_cases h0 : a % 3 = 0
    · exact h0
    · by_cases h1 : a % 3 = 1
      · have := hmod.2.1 h1; omega
      · have := hmod.2.2 (by omega); omega
  · intro ha0
    have := hmod.1 ha0
    omega

/-- **7b. 块跃迁 3-adic 精确赋值锁死定理（v_3(u') = 1）**：
    在块跃迁 `2^(e + r') * u' + 1 = 3^r * u + 2^e` 中，
    若 `r ≥ 2`、`e` 为偶数且 `e % 3 ≠ 0`，则必精确有 `u' % 3 = 0 ∧ u' % 9 ≠ 0`（即 `v_3(u') = 1`）！ -/
theorem block_transition_exact_v3_eq1 {r e r' u u' : Nat}
    (hr : 2 ≤ r) (he_even : e % 2 = 0) (he_n3 : e % 3 ≠ 0)
    (htr : 2 ^ (e + r') * u' + 1 = 3 ^ r * u + 2 ^ e) :
    u' % 3 = 0 ∧ u' % 9 ≠ 0 := by
  have hu'_div3 : u' % 3 = 0 :=
    (block_transition_mod3_iff (by omega : 1 ≤ r) htr).mpr he_even
  refine ⟨hu'_div3, ?_⟩
  intro hu'_div9
  -- 若 9 ∣ u' 且 r ≥ 2（故 9 ∣ 3^r），则从 htr 得 9 ∣ (2^e - 1)，与 e % 3 ≠ 0 矛盾！
  have h9_3r : (3 ^ r * u) % 9 = 0 := by
    have hsplit : r = 2 + (r - 2) := by omega
    rw [hsplit, Nat.pow_add, Nat.mul_assoc]
    change (9 * (3 ^ (r - 2) * u)) % 9 = 0
    omega
  have h9_lhs : (2 ^ (e + r') * u') % 9 = 0 := by
    rw [Nat.mul_mod, hu'_div9]; simp
  have h2e_pos : 1 ≤ 2 ^ e := Nat.pow_pos (by decide)
  have h9_sub : (2 ^ e - 1) % 9 = 0 := by omega
  have he_eq : e = 2 * (e / 2) := by omega
  rw [he_eq] at h9_sub
  have hdiv3 := (pow2_even_sub_one_mod9_iff (e / 2)).mp h9_sub
  omega

end CollatzResearch
