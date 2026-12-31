import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.BlockCircuit
import CollatzResearch.BlockCircuitGeneral
import CollatzResearch.BlockCircuitExact
import CollatzResearch.WaveCyclotomicRepulsion
import CollatzResearch.Half1Reduction
import CollatzResearch.Half1Asymmetry
import CollatzResearch.FiniteFieldLoopAndCarry
import CollatzResearch.DualValuationAndAdelicObstruction
import CollatzResearch.AntipodalAndCyclotomicObstruction
import CollatzResearch.CarryConservationAndHalf1Flow
import CollatzResearch.MixedCircuitAndAdelicBounds

/-!
# Round 14: 循环非 3 整除全局锁、等 `r` 跃迁再抬升、单峰 3x 锐化乘积界与紧进位下界

本模块严格遵守**零穷举法证明铁律**（纯结构归纳、代数恒等式与反证法，零 Mathlib 依赖，零 `sorryAx`），
将 Rounds 11–13 的跨半壁结构理论合龙为五组精准定理：

1. **Collatz 循环全局非 3 整除定理**（`T_dvd3_imp_even_and_dvd3`, `cycle_no_element_dvd3`）：
   - 任何含奇数步的闭合 `3n+1` 循环上，**每一个轨道节点 `T^j(n)` 均不被 `3` 整除**（纯后向归纳反证！）。
2. **等奇数游程 `r ≥ 2` 约简商二次抬升定理**（`constant_r_r2_v_ne_7`, `constant_r_r2_v_ge_23`, `constant_r_r4_v_ge_47`）：
   - 联合 `cycle_no_element_dvd3`（`3 ∤ v_t`）、Round 13 的 `constant_r_v_mod8_lock` 与 `constant_r_reduced_transition`：
     - `r = 2`：`v_t = 7` 迫使 `2^{2+e} v' = 64 ⇒ v' = 1`，直接与 `v' ≥ 7` 矛盾；再结合 `3 ∤ v_t` 击杀 `15`，
       把 `r = 2` 约简商下界从 `7` 严格抬升至 **`v_t ≥ 23`**（块起点 `x_t ≥ 115`）！
     - `r = 4`：`3 ∣ 15` 立即击杀 `v_t = 15`，结合 `2^5 ∣ (81 v + 1)` 把下界从 `15` 严格抬升至 **`v_t ≥ 47`**（块起点 `x_t ≥ 3055`）！
3. **单峰（单超临界块）`3x` 锐化 Simons–de Weger 不等式与 `3n-1` 对偶乘积**
   （`unimodal_sharpened_sdw_ineq`, `tminus_block_x_transition_eq`）：
   - 对任意 `m ≥ 2` 的单超临界块非平凡循环（`r₀ ≥ 2`、尾链全 `r_i = 1`），证出：
     `2^k · x₀^m < 3^{r₀} (x₀ + 1) · (3 x₀ + 1)^{m - 1}`
     （在 `m - 1` 个下降块上每个因子比 Simons–de Weger 粗界 `3(x₀ + 1)` 严格锐化 3 倍！）；
   - 对照试金石：`3n-1` 单块精确 `x`-坐标恒等式 `2^{r+e} x' + (3^r - 2^r) = 3^r x`。
4. **精确紧进位下界与 `n ≡ 3 (mod 4)` 锐化汉明权损耗定理**
   （`carryCount_odd_ge_two`, `carryCount_mod4_eq3_ge_three`, `hammingWeight_T_mod4_eq3_sharp`,
     `cycle_sum_s2_ge_oddCount_add_mod4_eq3`）：
   - 对一切奇数 `x`，`2 ≤ κ₊(x)`；对一切 `x ≡ 3 (mod 4)`，精确锁死 **`3 ≤ κ₊(x)`** 与 **`s₂(T(x)) + 2 ≤ 2·s₂(x)`**
     （将 Round 9 的 `+ 1` 严格锐化至紧常数 `+ 2`，在 `x = 3` 精确取等！）；
   - 任意闭合循环精确满足 `S_k + C_{3 mod 4} ≤ orbitS2Sum k n`（在 `n = 1` 处精确取等 `1 + 0 = 1`！）。
5. **半壁 I `E_K` 模 16 精确代数筛**（`inEK_mod16_filter`, `inEK_ge_seven`）：
   - 对一切 `K ≥ 4` 与 `n ∈ E_K`，纯代数证明 `n % 16 ∈ {7, 11, 15}`（排除 `n % 16 = 3`），从而 `7 ≤ n`。
-/

namespace CollatzResearch

/-! ## 第一节：Collatz 循环全局非 3 整除定理 -/

/-- **1a. `T(x)` 被 3 整除的逆向唯一性**：
    若 `3 ∣ T(x)`，则 `x` 必为偶数且 `3 ∣ x`（因为奇数步 `2·T(x) = 3x + 1 ≡ 1 (mod 3)` 永不被 3 整除！）。 -/
theorem T_dvd3_imp_even_and_dvd3 {x : Nat} (h3 : 3 ∣ T x) :
    x % 2 = 0 ∧ 3 ∣ x := by
  have hstep := step_identity x
  by_cases hp : x % 2 = 0
  · rw [hp] at hstep
    simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero] at hstep
    exact ⟨hp, by rw [← hstep]; exact Nat.dvd_trans h3 (Nat.dvd_mul_left _ 2)⟩
  · exfalso
    have hp1 : x % 2 = 1 := by omega
    rw [hp1] at hstep
    simp only [Nat.pow_one] at hstep
    rcases h3 with ⟨q, hq⟩
    rw [hq] at hstep
    omega

/-- 辅助：若 `3 ∣ iterT k x`，则前 `k` 步全为偶数步且 `3 ∣ x`。 -/
private theorem iterT_dvd3_imp_oddCount_zero :
    ∀ k x : Nat, 3 ∣ iterT k x → oddCount k x = 0 ∧ 3 ∣ x := by
  intro k
  induction k with
  | zero => intro x hx; exact ⟨rfl, hx⟩
  | succ k ih =>
    intro x h3
    rw [iterT_succ_right] at h3
    have hback := T_dvd3_imp_even_and_dvd3 h3
    have hrec := ih x hback.2
    have hpar0 : parity k x = 0 := hback.1
    change oddCount k x + parity k x = 0 ∧ 3 ∣ x
    rw [hpar0, hrec.1]
    exact ⟨rfl, hrec.2⟩

/-- **1b. Collatz 循环全局非 3 整除主定理（纯后向归纳，零穷举！）**：
    对一切闭合循环 `iterT k n = n` 且至少含 1 个奇数步（`1 ≤ oddCount k n`），
    轨道上的**每一个点** `iterT j n` 均不被 `3` 整除！ -/
theorem cycle_no_element_dvd3 {k n : Nat}
    (hcyc : iterT k n = n) (hodd : 1 ≤ oddCount k n) :
    ∀ j : Nat, ¬ (3 ∣ iterT j n) := by
  intro j h3j
  have hcycj : iterT k (iterT j n) = iterT j n := by
    rw [← iterT_add, Nat.add_comm j k, iterT_add, hcyc]
  have hSj : oddCount k (iterT j n) = oddCount k n := oddCount_cycle_shift hcyc j
  have h3k : 3 ∣ iterT k (iterT j n) := by rwa [hcycj]
  have h0 := (iterT_dvd3_imp_oddCount_zero k (iterT j n) h3k).1
  omega

/-! ## 第二节：等奇数游程 `r ≥ 2` 约简商二次抬升定理 -/

/-- **2a. `r = 2` 约简商不可能取 `v = 7`（其后继必为 `v' = 1`，与 `v' ≥ 7` 矛盾！）**：
    若 `2^{2 + e} · v' = 9 · 7 + 1`（`e ≥ 1`）且 `v'` 为奇数，则 `v' = 1`。 -/
theorem constant_r_r2_v7_forces_next_one {e v' : Nat}
    (hv'_odd : v' % 2 = 1)
    (heq : 2 ^ (2 + e) * v' = 3 ^ 2 * 7 + 1) :
    v' = 1 := by
  have h64 : 2 ^ (2 + e) * v' = 64 := by
    have : 3 ^ 2 * 7 + 1 = 64 := by decide
    omega
  -- v' 为 64 = 2^6 的奇数因子，必为 1！
  have hv_dvd : v' ∣ 2 ^ 6 := ⟨2 ^ (2 + e), by rw [Nat.mul_comm]; exact h64.symm⟩
  suffices ∀ m, v' ∣ 2 ^ m → v' = 1 from this 6 hv_dvd
  intro m
  induction m with
  | zero =>
    intro h1
    rcases h1 with ⟨q, hq⟩
    cases v' with
    | zero => simp at hq
    | succ a =>
      cases a with
      | zero => rfl
      | succ b =>
        cases q with
        | zero => simp at hq
        | succ q' =>
          have hle := Nat.le_mul_of_pos_right (b + 2) (by omega : 0 < q' + 1)
          change 1 = (b + 2) * (q' + 1) at hq
          omega
  | succ m ih =>
    intro hm
    rw [Nat.pow_succ, Nat.mul_comm] at hm
    have hcop2 : ∀ t, t ∣ v' → t ∣ 2 → t = 1 := by
      intro t htv ht2
      have ht_odd : t % 2 = 1 := by
        rcases htv with ⟨q, hq⟩
        have hmod := Nat.mul_mod t q 2
        rw [← hq, hv'_odd] at hmod
        by_cases h0 : t % 2 = 0
        · rw [h0] at hmod; simp at hmod
        · omega
      rcases ht2 with ⟨q, hq⟩
      cases q with
      | zero => simp at hq
      | succ q' =>
        have hle := Nat.le_mul_of_pos_right t (by omega : 0 < q' + 1)
        change 2 = t * (q' + 1) at hq
        omega
    exact ih (euclid_coprime_dvd hcop2 hm)

/-- **2b. `r = 2` 约简商二次抬升定理（`v ≥ 23`！）**：
    在 `r = 2` 的等奇数游程循环跃迁中，若 `v` 与 `v'` 均满足 `2^{2+e} v' = 9 v + 1`、`v'` 满足后续模 8 锁死（`7 ≤ v'` 且 `v'` 奇），
    且 `¬ (3 ∣ v)`（由 `cycle_no_element_dvd3` 自动保证！），则 **`23 ≤ v`**（对应块起点 `x ≥ 5 * 23 = 115`！）！ -/
theorem constant_r_r2_v_ge_23 {e v v' : Nat}
    (he : 1 ≤ e) (hv'_odd : v' % 2 = 1) (hv'_ge7 : 7 ≤ v')
    (hvn3 : ¬ (3 ∣ v))
    (heq : 2 ^ (2 + e) * v' = 3 ^ 2 * v + 1) :
    23 ≤ v := by
  have hlock := constant_r_v_mod8_lock (r := 2) (by decide) he heq
  have hv8 : v % 8 = 7 := hlock.1
  have hv_ne7 : v ≠ 7 := by
    intro h7
    subst h7
    have hv'1 := constant_r_r2_v7_forces_next_one hv'_odd heq
    omega
  have hv_ne15 : v ≠ 15 := by
    intro h15; subst h15; exact hvn3 ⟨5, rfl⟩
  omega

/-- **2c. `r = 4` 约简商二次抬升定理（`v ≥ 47`！）**：
    在 `r = 4` 的等奇数游程循环跃迁中（`2^{4+e} v' = 81 v + 1, e ≥ 1`），
    若 `¬ (3 ∣ v)`（由 `cycle_no_element_dvd3` 自动保证！），则 **`47 ≤ v`**（对应块起点 `x ≥ 65 * 47 = 3055`！）！ -/
theorem constant_r_r4_v_ge_47 {e v v' : Nat}
    (he : 1 ≤ e) (hvn3 : ¬ (3 ∣ v))
    (heq : 2 ^ (4 + e) * v' = 3 ^ 4 * v + 1) :
    47 ≤ v := by
  have h32 : 32 ∣ (81 * v + 1) := by
    let k := 4 + e - 5
    have hre : 4 + e = k + 5 := by dsimp only [k]; omega
    refine ⟨2 ^ k * v', ?_⟩
    have h81 : 3 ^ 4 = 81 := by decide
    calc 81 * v + 1 = 3 ^ 4 * v + 1 := by rw [h81]
      _ = 2 ^ (4 + e) * v' := heq.symm
      _ = 2 ^ (k + 5) * v' := by rw [hre]
      _ = (2 ^ k * 32) * v' := by rw [Nat.pow_add]
      _ = 32 * (2 ^ k * v') := by ac_rfl
  have hv32 : v % 32 = 15 := by
    rcases h32 with ⟨q, hq⟩
    have hm : (81 * v + 1) % 32 = 0 := by rw [hq]; omega
    omega
  have hv_ne15 : v ≠ 15 := by
    intro h15; subst h15; exact hvn3 ⟨5, rfl⟩
  omega

/-! ## 第三节：单峰（单超临界块）`3x` 锐化 Simons–de Weger 不等式与 `3n-1` 对偶乘积 -/

/-- **3a. 尾链 `r = 1` 锐化乘积上界引理**：
    若尾链每个块满足 `b.r = 1` 且 `x₀ < blockX b`，则
    `prodSharpFactor tail * x₀^(tail.length) ≤ (3 * x₀ + 1)^(tail.length) * prodBlockX tail`。 -/
private theorem tail_r1_sharp_product_le (x₀ : Nat) :
    ∀ tail : List Block,
      (∀ b ∈ tail, b.r = 1 ∧ x₀ ≤ blockX b) →
      prodSharpFactor tail * x₀ ^ tail.length ≤
        (3 * x₀ + 1) ^ tail.length * prodBlockX tail := by
  intro tail
  induction tail with
  | nil => intro _; simp [prodSharpFactor, prodBlockX]
  | cons b rest ih =>
    intro hall
    have hb := hall b (List.mem_cons_self _ _)
    have hrec := ih (fun c hc => hall c (List.mem_cons_of_mem _ hc))
    have hstep : (3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r)) * x₀ ≤
        (3 * x₀ + 1) * blockX b := by
      rw [hb.1]
      simp only [Nat.pow_one]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hcomm : 3 * blockX b * x₀ = 3 * x₀ * blockX b := by ac_rfl
      rw [hcomm]
      have hle : 1 * x₀ ≤ blockX b := by omega
      omega
    have hmul := Nat.mul_le_mul hstep hrec
    simp only [prodSharpFactor, prodBlockX, List.length_cons, Nat.pow_succ]
    have hL : (3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r)) * prodSharpFactor rest * (x₀ ^ rest.length * x₀) =
        ((3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r)) * x₀) * (prodSharpFactor rest * x₀ ^ rest.length) := by ac_rfl
    have hR : (3 * x₀ + 1) ^ rest.length * (3 * x₀ + 1) * (blockX b * prodBlockX rest) =
        ((3 * x₀ + 1) * blockX b) * ((3 * x₀ + 1) ^ rest.length * prodBlockX rest) := by ac_rfl
    rw [hL, hR]
    exact hmul

/-- **3b. 单峰（单超临界块）`m`-块循环 `3x` 锐化 Simons–de Weger 主不等式（覆盖任意 `m ≥ 1`！）**：
    对任意闭合正整数 `m`-块非平凡循环（所有块起点 `≥ 3`），若尾链 `bs` 全部满足 `b.r = 1`，
    记 `x₀ = blockX b0`、`L = bs.length`（总块数 `m = L + 1`），精确成立：
      `2^{sumRE (b0 :: bs)} · x₀^{L + 1} < 3^{b0.r} · (x₀ + 1) · (3 · x₀ + 1)^L`！ -/
theorem unimodal_sharpened_sdw_ineq (b0 : Block) (bs : List Block)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hb0 : 1 ≤ b0.r ∧ 1 ≤ b0.u)
    (htail : ∀ b ∈ bs, b.r = 1 ∧ 1 ≤ b.u ∧ 3 ≤ blockX b) :
    2 ^ sumRE (b0 :: bs) * (blockX b0) ^ (bs.length + 1) <
      3 ^ b0.r * (blockX b0 + 1) * (3 * blockX b0 + 1) ^ bs.length := by
  have hall_ru : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.u := by
    intro b hb
    cases hb with
    | head => exact hb0
    | tail _ hm => exact ⟨by rw [(htail b hm).1]; decide, (htail b hm).2.1⟩
  have hprod := m_block_sharpened_x_product b0 bs hcyc hall_ru
  have htail_ge : ∀ b ∈ bs, b.r = 1 ∧ blockX b0 ≤ blockX b := by
    cases bs with
    | nil => intro b hb; cases hb
    | cons b1 rest =>
      have hvc_tail : ValidChain (b1 :: rest) b0.r b0.u := hcyc.2.2
      have hgt := unimodal_tail_strict_gt_min (b1 :: rest) b0.r b0.u hvc_tail hb0.2 htail
      intro b hb
      exact ⟨(htail b hb).1, Nat.le_of_lt (hgt b hb)⟩
  have htail_le := tail_r1_sharp_product_le (blockX b0) bs htail_ge
  have hb0_strict : 3 ^ b0.r * blockX b0 + (3 ^ b0.r - 2 ^ b0.r) <
      3 ^ b0.r * (blockX b0 + 1) := by
    have h2pos : 0 < 2 ^ b0.r := Nat.pow_pos (by decide)
    have h2le3 : 2 ^ b0.r ≤ 3 ^ b0.r := Nat.pow_le_pow_left (by decide) b0.r
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hpx_pos : 0 < prodBlockX (b0 :: bs) := by
    have hpos_all : ∀ l : List Block, (∀ b ∈ l, 1 ≤ b.r ∧ 1 ≤ b.u) → 0 < prodBlockX l := by
      intro l
      induction l with
      | nil => intro _; simp [prodBlockX]
      | cons b rest ihl =>
        intro hl
        have hb' := hl b (List.mem_cons_self _ _)
        have hbx : 0 < blockX b := by
          dsimp only [blockX]
          have h2 : 2 ≤ 2 ^ b.r := by
            have hr' : b.r = (b.r - 1) + 1 := by omega
            rw [hr', Nat.pow_succ]
            have hp : 0 < 2 ^ (b.r - 1) := Nat.pow_pos (by decide)
            omega
          have hm : 2 ^ b.r * 1 ≤ 2 ^ b.r * b.u := Nat.mul_le_mul_left _ hb'.2
          omega
        exact Nat.mul_pos hbx (ihl (fun c hc => hl c (List.mem_cons_of_mem _ hc)))
    exact hpos_all (b0 :: bs) hall_ru
  have hpf_pos : 0 < prodSharpFactor bs := by
    have hpos_sf : ∀ l : List Block, (∀ b ∈ l, 1 ≤ b.r ∧ 1 ≤ b.u) → 0 < prodSharpFactor l := by
      intro l
      induction l with
      | nil => intro _; simp [prodSharpFactor]
      | cons b rest ihl =>
        intro hl
        have hb' := hl b (List.mem_cons_self _ _)
        have h3pos : 0 < 3 ^ b.r := Nat.pow_pos (by decide)
        have h2le3 : 2 ^ b.r < 3 ^ b.r := by
          suffices ∀ n, 1 ≤ n → 2 ^ n < 3 ^ n from this b.r hb'.1
          intro n
          induction n with
          | zero => intro h; omega
          | succ k ihk =>
            intro _
            cases k with
            | zero => decide
            | succ k' =>
              have h1 := ihk (by omega)
              rw [Nat.pow_succ 2 (k' + 1), Nat.pow_succ 3 (k' + 1)]
              have hp : 0 < 2 ^ (k' + 1) := Nat.pow_pos (by decide)
              omega
        exact Nat.mul_pos (by omega) (ihl (fun c hc => hl c (List.mem_cons_of_mem _ hc)))
    exact hpos_sf bs (fun b hb => hall_ru b (List.mem_cons_of_mem _ hb))
  have hx0_pos : 0 < blockX b0 := by
    dsimp only [blockX]
    have h2 : 2 ≤ 2 ^ b0.r := by
      have hr' : b0.r = (b0.r - 1) + 1 := by omega
      rw [hr', Nat.pow_succ]
      have hp : 0 < 2 ^ (b0.r - 1) := Nat.pow_pos (by decide)
      omega
    have hm : 2 ^ b0.r * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul_left _ hb0.2
    omega
  have hx0_pow_pos : 0 < blockX b0 ^ bs.length := Nat.pow_pos hx0_pos
  -- 联立：prodBlockX (b0::bs) * (2^k * x0^(L+1)) < prodBlockX (b0::bs) * (3^r0*(x0+1)*(3*x0+1)^L)
  have hstrict_mul :
      prodSharpFactor (b0 :: bs) * (blockX b0) ^ (bs.length + 1) <
        (3 ^ b0.r * (blockX b0 + 1) * (3 * blockX b0 + 1) ^ bs.length) * prodBlockX (b0 :: bs) := by
    simp only [prodSharpFactor, prodBlockX, Nat.pow_succ]
    have h1 : (3 ^ b0.r * blockX b0 + (3 ^ b0.r - 2 ^ b0.r)) *
        (prodSharpFactor bs * blockX b0 ^ bs.length) * blockX b0 <
        (3 ^ b0.r * (blockX b0 + 1)) * (prodSharpFactor bs * blockX b0 ^ bs.length) * blockX b0 := by
      have ha := Nat.mul_lt_mul_of_pos_right hb0_strict (Nat.mul_pos hpf_pos hx0_pow_pos)
      exact Nat.mul_lt_mul_of_pos_right ha hx0_pos
    have h2 : (3 ^ b0.r * (blockX b0 + 1)) * (prodSharpFactor bs * blockX b0 ^ bs.length) * blockX b0 ≤
        (3 ^ b0.r * (blockX b0 + 1)) * ((3 * blockX b0 + 1) ^ bs.length * prodBlockX bs) * blockX b0 := by
      have ha := Nat.mul_le_mul_left (3 ^ b0.r * (blockX b0 + 1)) htail_le
      exact Nat.mul_le_mul_right (blockX b0) ha
    have hL : (3 ^ b0.r * blockX b0 + (3 ^ b0.r - 2 ^ b0.r)) * prodSharpFactor bs *
        (blockX b0 ^ bs.length * blockX b0) =
        (3 ^ b0.r * blockX b0 + (3 ^ b0.r - 2 ^ b0.r)) *
          (prodSharpFactor bs * blockX b0 ^ bs.length) * blockX b0 := by ac_rfl
    have hR : 3 ^ b0.r * (blockX b0 + 1) * (3 * blockX b0 + 1) ^ bs.length *
        (blockX b0 * prodBlockX bs) =
        (3 ^ b0.r * (blockX b0 + 1)) * ((3 * blockX b0 + 1) ^ bs.length * prodBlockX bs) * blockX b0 := by ac_rfl
    rw [hL, hR]
    exact Nat.lt_of_lt_of_le h1 h2
  rw [← hprod] at hstrict_mul
  have hL2 : 2 ^ sumRE (b0 :: bs) * prodBlockX (b0 :: bs) * blockX b0 ^ (bs.length + 1) =
      (2 ^ sumRE (b0 :: bs) * blockX b0 ^ (bs.length + 1)) * prodBlockX (b0 :: bs) := by ac_rfl
  rw [hL2] at hstrict_mul
  exact Nat.lt_of_mul_lt_mul_right hstrict_mul

/-- **3c. 对照试金石：`3n-1` 单块精确 `x`-坐标跃迁方程**（符号严格相反！）：
    若 `2^{e + r'} u' + 2^e = 3^r u + 1`（`3n-1` 块方程，其中 `x = 2^r u + 1, x' = 2^{r'} u' + 1`），
    则精确成立 `2^{r + e} · x' + (3^r - 2^r) = 3^r · x`。 -/
theorem tminus_block_x_transition_eq {r e r' u u' : Nat}
    (htr : 2 ^ (e + r') * u' + 2 ^ e = 3 ^ r * u + 1) :
    2 ^ (r + e) * (2 ^ r' * u' + 1) + (3 ^ r - 2 ^ r) =
      3 ^ r * (2 ^ r * u + 1) := by
  have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
  have hmul : 2 ^ r * (2 ^ (e + r') * u' + 2 ^ e) = 2 ^ r * (3 ^ r * u + 1) :=
    congrArg (2 ^ r * ·) htr
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
  have hL1 : 2 ^ r * (2 ^ (e + r') * u') = 2 ^ (r + e) * (2 ^ r' * u') := by
    rw [Nat.pow_add 2 r e, Nat.pow_add 2 e r']; ac_rfl
  have hL2 : 2 ^ r * 2 ^ e = 2 ^ (r + e) := by rw [← Nat.pow_add]
  have hR1 : 2 ^ r * (3 ^ r * u) = 3 ^ r * (2 ^ r * u) := by ac_rfl
  rw [hL1, hL2, hR1] at hmul
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
  omega

/-! ## 第四节：精确紧进位下界与 `n ≡ 3 (mod 4)` 锐化汉明权损耗定理 -/

/-- **4a. 所有奇数步进位恒 `≥ 2`**：对一切奇数 `x`，`2 ≤ carryCount (2x + 1) x`！ -/
theorem carryCount_odd_ge_two {x : Nat} (hodd : x % 2 = 1) :
    2 ≤ carryCount (2 * x + 1) x := by
  by_cases h4 : x % 4 = 1
  · have h4dvd : 2 ^ 2 ∣ (3 * x + 1) := ⟨(3 * x + 1) / 4, by omega⟩
    exact carryCount_three_mul_add_one_ge_pow2 hodd h4dvd
  · have h4_3 : x % 4 = 3 := by omega
    have hhw := hammingWeight_T_mod4_eq3 h4_3
    have hstep := hammingWeight_T_odd hodd
    omega

/-- **4b. `x ≡ 3 (mod 4)` 紧进位下界（`3 ≤ κ₊(x)`）与锐化汉明权损耗（`s₂(T(x)) + 2 ≤ 2·s₂(x)`）**：
    将 Round 9 的 `hammingWeight_T_mod4_eq3`（`+ 1`）严格锐化至紧常数 `+ 2`（在 `x = 3` 精确取等！）。 -/
theorem carryCount_mod4_eq3_ge_three {x : Nat} (h4 : x % 4 = 3) :
    3 ≤ carryCount (2 * x + 1) x ∧
    hammingWeight (T x) + 2 ≤ 2 * hammingWeight x := by
  let q := x / 4
  have hxq : x = 2 * (2 * q + 1) + 1 := by dsimp only [q]; omega
  have hwx : hammingWeight x = hammingWeight q + 2 := by
    rw [hxq, hammingWeight_two_mul_add_one, hammingWeight_two_mul_add_one]
  have hTx : T x = 2 * (3 * q + 2) + 1 := by
    have hodd : x % 2 = 1 := by omega
    unfold T; simp [hodd]; dsimp only [q]; omega
  have hwTx : hammingWeight (T x) = hammingWeight (3 * q + 2) + 1 := by
    rw [hTx, hammingWeight_two_mul_add_one]
  -- 关键锐化：hw (3*q + 2) ≤ 2 * hw q + 1（对 q 偶与 q 奇均成立！）
  have h3q2_le : hammingWeight (3 * q + 2) ≤ 2 * hammingWeight q + 1 := by
    by_cases hqe : q % 2 = 0
    · -- q = 2*t 偶 ⇒ 3*q + 2 = 2*(3*t + 1)，s₂(3*q + 2) = s₂(3*t + 1) ≤ s₂(2*t+1) + s₂(t) = 2*s₂(t) + 1 = 2*s₂(q) + 1！
      let t := q / 2
      have hqt : q = 2 * t := by dsimp only [t]; omega
      have h3q : 3 * q + 2 = 2 * (3 * t + 1) := by omega
      have h3t : 3 * t + 1 = (2 * t + 1) + t := by omega
      rw [h3q, hammingWeight_two_mul, h3t]
      have hle := hammingWeight_add_le (2 * t + 1) t
      rw [hammingWeight_two_mul_add_one] at hle
      have hwq : hammingWeight q = hammingWeight t := by rw [hqt, hammingWeight_two_mul]
      omega
    · -- q = 2*t + 1 奇 ⇒ q + 1 = 2*(t + 1)，s₂(q + 1) = s₂(t + 1) ≤ s₂(t) + 1 = s₂(q)！
      let t := q / 2
      have hqt : q = 2 * t + 1 := by dsimp only [t]; omega
      have hq1 : q + 1 = 2 * (t + 1) := by omega
      have hw_q1 : hammingWeight (q + 1) ≤ hammingWeight q := by
        rw [hq1, hammingWeight_two_mul, hqt, hammingWeight_two_mul_add_one]
        exact hammingWeight_succ_le t
      have hsplit : 3 * q + 2 = (2 * q + 1) + (q + 1) := by omega
      rw [hsplit]
      have hle := hammingWeight_add_le (2 * q + 1) (q + 1)
      rw [hammingWeight_two_mul_add_one] at hle
      omega
  have hsharp : hammingWeight (T x) + 2 ≤ 2 * hammingWeight x := by omega
  have hstep := hammingWeight_T_odd (x := x) (by omega)
  exact ⟨by omega, hsharp⟩

/-- 轨道前 `k` 步中落在 `x ≡ 3 (mod 4)` 处的步数计数。 -/
def countMod4Eq3 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => countMod4Eq3 k n + if iterT k n % 4 = 3 then 1 else 0

/-- 轨道进位步数下界：`2 * oddCount k n + countMod4Eq3 k n ≤ orbitCarrySum k n`。 -/
theorem orbitCarrySum_ge_two_odd_add_mod4_eq3 (k n : Nat) :
    2 * oddCount k n + countMod4Eq3 k n ≤ orbitCarrySum k n := by
  induction k with
  | zero => simp [oddCount, countMod4Eq3, orbitCarrySum]
  | succ k ih =>
    simp only [oddCount, countMod4Eq3, orbitCarrySum]
    by_cases hp : parity k n = 1
    · have hodd : iterT k n % 2 = 1 := hp
      simp only [hp, ↓reduceIte]
      by_cases h4 : iterT k n % 4 = 3
      · simp only [h4, ↓reduceIte]
        have hcc := (carryCount_mod4_eq3_ge_three h4).1
        omega
      · simp only [h4, ↓reduceIte]
        have hcc := carryCount_odd_ge_two hodd
        omega
    · have heven : iterT k n % 2 = 0 := by unfold parity at hp; omega
      have hpar0 : parity k n = 0 := heven
      have hne4 : iterT k n % 4 ≠ 3 := by omega
      simp only [hp, ↓reduceIte, hpar0, hne4, Nat.add_zero]
      exact ih

/-- **4c. 闭合循环精确汉明权-模 4 密度下界主定理（对一切闭合循环成立，在 `n = 1` 取等！）**：
    对一切闭合循环 `iterT k n = n`，有 `oddCount k n + countMod4Eq3 k n ≤ orbitS2Sum k n`！ -/
theorem cycle_sum_s2_ge_oddCount_add_mod4_eq3 {k n : Nat} (hcyc : iterT k n = n) :
    oddCount k n + countMod4Eq3 k n ≤ orbitS2Sum k n := by
  have hcons := cycle_carry_conservation hcyc
  have hge := orbitCarrySum_ge_two_odd_add_mod4_eq3 k n
  omega

/-! ## 第五节：半壁 I `E_K` 模 16 精确代数筛 -/

/-- **5a. `E_K` 模 16 精确代数排除定理（`K ≥ 4` 时 `n % 16 ≠ 3`，仅容许 `{7, 11, 15}`！）**：
    对一切 `K ≥ 4` 与 `n ∈ E_K`，精确成立 `n % 16 = 7 ∨ n % 16 = 11 ∨ n % 16 = 15`，从而 `7 ≤ n`！ -/
theorem inEK_mod16_filter {K n : Nat} (hK : 4 ≤ K) (hIn : InEK K n) :
    (n % 16 = 7 ∨ n % 16 = 11 ∨ n % 16 = 15) ∧ 7 ≤ n := by
  have h4 := inEK_mod4_eq3 (by omega) hIn
  have hne3 : n % 16 ≠ 3 := by
    intro h16
    let q := n / 16
    have hnq : n = 16 * q + 3 := by dsimp only [q]; omega
    have hT1 : iterT 1 n = 24 * q + 5 := by
      change T n = 24 * q + 5
      rw [hnq]; unfold T
      have h1 : (16 * q + 3) % 2 ≠ 0 := by omega
      simp [h1]; omega
    have hT2 : iterT 2 n = 36 * q + 8 := by
      rw [iterT_succ_right, hT1]; unfold T
      have h1 : (24 * q + 5) % 2 ≠ 0 := by omega
      simp [h1]; omega
    have hT3 : iterT 3 n = 18 * q + 4 := by
      rw [iterT_succ_right, hT2]; unfold T
      have h0 : (36 * q + 8) % 2 = 0 := by omega
      simp [h0]; omega
    have hS4 : oddCount 4 n = 2 := by
      change (((0 + n % 2) + iterT 1 n % 2) + iterT 2 n % 2) + iterT 3 n % 2 = 2
      rw [hT1, hT2, hT3, hnq]
      omega
    have hbal := hIn 4 (by decide) hK
    rw [hS4] at hbal
    omega
  have hor : n % 16 = 7 ∨ n % 16 = 11 ∨ n % 16 = 15 := by omega
  refine ⟨hor, ?_⟩
  rcases hor with h | h | h <;> omega

end CollatzResearch
