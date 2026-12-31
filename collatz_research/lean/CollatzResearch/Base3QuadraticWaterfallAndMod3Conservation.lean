import CollatzResearch.SharpHotPowerLawAndPeakRefinement

/-!
# Round 25（无条件三进制二次瀑布与精确模 3 转移守恒）：`r`-游程三进制二次瀑布、`y₂ = x_r/4` 偶数步 `⌈r/2⌉` 进位红利与 `9*S - 2*k + 6*E_{≡1}` 主预算

本模块完全在纯 Lean 4 内核（仅依赖 `Init`，零 Mathlib、零 `sorry`、零穷举、**零 Rhin、零 `PolyMinEKGrowth`**）中
建立二进制二次瀑布（Module 25）的三进制精确对偶以及全新的模 3 状态转移守恒定律（两者均在 $3n-1$ 与 $5n+1$ 试金石上彻底失效！）：

1. **三进制尾 `2` 进位瀑布定理与 `r`-游程二次瀑布**：
   - `doubleCarry3_pow3_mul_sub_one_ge2` & `doubleCarry3_pow3_sub_one_ge`：
     对一切 `j ≥ 1, m ≥ 2`，`j + ovf3 (m * 3^j - 1) ≤ doubleCarry3 (m * 3^j - 1)`；
     对 `m = 1`（`y = 3^j - 1`），`(j - 1) + ovf3 (3^j - 1) ≤ doubleCarry3 (3^j - 1)`；
   - `odd_run_base3_tau3_quadratic_waterfall`：任意 `r`-游程 `x₀ = 2^r * u - 1` 上，
     `2 * orbitOvf3Sum r x₀ + r * (r + 1) ≤ 2 * orbitTau3Sum r x₀ + (if u = 1 then 2 else 0)`；
   - `cycle_base3_quadratic_waterfall_s3_bound`：对一切闭合 `m`-块循环（无任何假设！），
     **`3 * sumR (b0 :: bs) + chainQuadR (b0 :: bs) ≤ orbitS3Sum (sumRE (b0 :: bs)) (blockX b0) + 2 * countU1 (b0 :: bs)`**
     （其中 `chainQuadR = ∑ b.r * (b.r + 1)`；在平凡循环 `1 → 2 → 1` 上 `5 = 5` 精确取等，在 $3n-1$ 的 `r = 4` 游程 `17→25→37→55→82` 上彻底失效！）；
   - `even_step2_base3_carry_bonus`：偶数第二步 `y₂ = (3^r * u - 1) / 4`（`5 ≤ u`）的 `2, 0, 2, 0, ...` 三进制交替进位红利：
     `(r + 1) / 2 + ovf3 y₂ ≤ doubleCarry3 y₂`！
2. **精确模 3 状态转移守恒定律（对一切 `3 ∤ n` 轨道无条件成立，在 $3n-1$ 与 $5n+1$ 上同时失效！）**：
   - `iterT_not_dvd3_of_not_dvd3` & `iterT_not_dvd3_after_odd_start`：
     非 `3` 倍数轨道永不落入 `3` 的倍数；任意奇数起点轨道从第 1 步起永不落入 `3` 的倍数！
   - `trajectory_mod3_transition_conservation`：对一切 `n % 3 ≠ 0` 与 `k : Nat`，精确等式：
     1. `indMod3Eq1 (iterT k n) + countOddMod3Eq1 k n + 2 * countEvenMod3Eq1 k n = indMod3Eq1 n + (k - oddCount k n)`；
     2. `indMod3Eq1 (iterT k n) + 2 * oddCount k n + 2 * countEvenMod3Eq1 k n = indMod3Eq1 n + k + countOddMod3Eq2 k n`；
   - `cycle_mod3_transition_conservation`：对一切闭合循环（`1 ≤ oddCount k n`，自动 `3 ∤ n`），精确等式：
     `countOddMod3Eq1 k n + 2 * countEvenMod3Eq1 k n = k - oddCount k n` 且
     `2 * oddCount k n + 2 * countEvenMod3Eq1 k n = k + countOddMod3Eq2 k n`！
3. **`9*S - 2*k + 6*E_{≡1}` 三进制终极残数预算与零乞题半壁 I 尾极小值强化主定理**：
   - `orbit_all_ge7_not_dvd3_base3_9S_budget` & `nontrivial_cycle_base3_9S_sub_2k_bound`：
     对一切全程 `≥ 7` 的非平凡闭合循环精确成立 **`9 * oddCount k n + 6 * countEvenMod3Eq1 k n ≤ 2 * k + orbitS3Sum k n`**；
   - `tail_minimum_after_step1_9S_budget`：对一切发散尾极小值 `n₀ ≥ 2`（自动 `27 ≤ n₀` 奇，故 `T n₀ % 3 = 2` 且全轨道 `≥ 28`！），
     从 `n₁ = T n₀` 起对一切 `k : Nat` 无条件成立零偏移的 `9 * S - 2 * k + 6 * E_{≡1}` 预算与模 3 守恒等式！
-/

namespace CollatzResearch

/-! ## 第一节：三进制尾 `2` 进位瀑布、块 `r`-游程二次瀑布与偶数步 `y₂` 进位红利 -/

private theorem len3_step_r25 (n : Nat) (hn : 0 < n) :
    len3 n = 1 + len3 (n / 3) := by
  cases n with
  | zero => omega
  | succ m => rw [len3]

private theorem doubleCarry3Aux_step_r25 (n c : Nat) (hn : 0 < n) :
    doubleCarry3Aux n c =
      (2 * (n % 3) + c) / 3 + doubleCarry3Aux (n / 3) ((2 * (n % 3) + c) / 3) := by
  cases n with
  | zero => omega
  | succ m => rw [doubleCarry3Aux]

private theorem doubleCarry3Aux_pow3_mul_sub_one_ge2 :
    ∀ (j m c : Nat), 2 ≤ m → c ≤ 1 →
      j + len3 (2 * (m * 3 ^ j - 1) + c) ≤
        len3 (m * 3 ^ j - 1) + doubleCarry3Aux (m * 3 ^ j - 1) c := by
  intro j
  induction j with
  | zero =>
    intro m c hm hc
    simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_add]
    exact len3_two_mul_add_c_le_doubleCarry3Aux (by omega) hc
  | succ j ih =>
    intro m c hm hc
    have hpow_pos : 1 ≤ 3 ^ j := Nat.pow_pos (by decide)
    have hprev_pos : 1 ≤ m * 3 ^ j := Nat.mul_pos (by omega) hpow_pos
    have hy_eq : m * 3 ^ (j + 1) - 1 = 3 * (m * 3 ^ j - 1) + 2 := by
      rw [Nat.pow_succ]
      have h1 : m * (3 ^ j * 3) = 3 * (m * 3 ^ j) := by ac_rfl
      rw [h1]; omega
    have hy_pos : 0 < m * 3 ^ (j + 1) - 1 := by omega
    have hy_mod3 : (m * 3 ^ (j + 1) - 1) % 3 = 2 := by omega
    have hy_div3 : (m * 3 ^ (j + 1) - 1) / 3 = m * 3 ^ j - 1 := by omega
    have hc' : (2 * ((m * 3 ^ (j + 1) - 1) % 3) + c) / 3 = 1 := by omega
    have h2y_div3 : (2 * (m * 3 ^ (j + 1) - 1) + c) / 3 = 2 * (m * 3 ^ j - 1) + 1 := by omega
    have hlen_lhs : len3 (2 * (m * 3 ^ (j + 1) - 1) + c) = 1 + len3 (2 * (m * 3 ^ j - 1) + 1) := by
      rw [len3_step_r25 _ (by omega), h2y_div3]
    have hlen_y : len3 (m * 3 ^ (j + 1) - 1) = 1 + len3 (m * 3 ^ j - 1) := by
      rw [len3_step_r25 _ hy_pos, hy_div3]
    have hcar_y : doubleCarry3Aux (m * 3 ^ (j + 1) - 1) c =
        1 + doubleCarry3Aux (m * 3 ^ j - 1) 1 := by
      rw [doubleCarry3Aux_step_r25 _ c hy_pos, hc', hy_div3]
    have hrec := ih m 1 hm (by decide)
    rw [hlen_lhs, hlen_y, hcar_y]
    omega

private theorem doubleCarry3Aux_pow3_sub_one_ge :
    ∀ (j c : Nat), 1 ≤ j → c ≤ 1 →
      (j - 1) + len3 (2 * (3 ^ j - 1) + c) ≤
        len3 (3 ^ j - 1) + doubleCarry3Aux (3 ^ j - 1) c := by
  intro j
  induction j with
  | zero => intro _ h _; omega
  | succ j ih =>
    intro c _ hc
    cases j with
    | zero =>
      have hc_cases : c = 0 ∨ c = 1 := by omega
      rcases hc_cases with rfl | rfl <;> simp [len3, doubleCarry3Aux]
    | succ j' =>
      have hpow_pos : 1 ≤ 3 ^ (j' + 1) := Nat.pow_pos (by decide)
      have hy_eq : 3 ^ (j' + 2) - 1 = 3 * (3 ^ (j' + 1) - 1) + 2 := by
        rw [Nat.pow_succ]; omega
      have hy_pos : 0 < 3 ^ (j' + 2) - 1 := by omega
      have hy_mod3 : (3 ^ (j' + 2) - 1) % 3 = 2 := by omega
      have hy_div3 : (3 ^ (j' + 2) - 1) / 3 = 3 ^ (j' + 1) - 1 := by omega
      have hc' : (2 * ((3 ^ (j' + 2) - 1) % 3) + c) / 3 = 1 := by omega
      have h2y_div3 : (2 * (3 ^ (j' + 2) - 1) + c) / 3 = 2 * (3 ^ (j' + 1) - 1) + 1 := by omega
      have hlen_lhs : len3 (2 * (3 ^ (j' + 2) - 1) + c) = 1 + len3 (2 * (3 ^ (j' + 1) - 1) + 1) := by
        rw [len3_step_r25 _ (by omega), h2y_div3]
      have hlen_y : len3 (3 ^ (j' + 2) - 1) = 1 + len3 (3 ^ (j' + 1) - 1) := by
        rw [len3_step_r25 _ hy_pos, hy_div3]
      have hcar_y : doubleCarry3Aux (3 ^ (j' + 2) - 1) c =
          1 + doubleCarry3Aux (3 ^ (j' + 1) - 1) 1 := by
        rw [doubleCarry3Aux_step_r25 _ c hy_pos, hc', hy_div3]
      have hrec := ih 1 (by omega) (by decide)
      rw [hlen_lhs, hlen_y, hcar_y]
      omega

/-- **1a. 三进制尾 `2` 进位瀑布主引理（`m ≥ 2`）**：
    对一切 `j : Nat` 与 `2 ≤ m`，`j + ovf3 (m * 3^j - 1) ≤ doubleCarry3 (m * 3^j - 1)`！ -/
theorem doubleCarry3_pow3_mul_sub_one_ge2 {j m : Nat} (hm : 2 ≤ m) :
    j + ovf3 (m * 3 ^ j - 1) ≤ doubleCarry3 (m * 3 ^ j - 1) := by
  have h := doubleCarry3Aux_pow3_mul_sub_one_ge2 j m 0 hm (by decide)
  have hle := (len3_two_mul_bounds (m * 3 ^ j - 1)).1
  rw [Nat.add_zero] at h
  unfold ovf3 doubleCarry3
  omega

/-- **1b. 三进制全 `2` 边界引理（`m = 1`）**：
    对一切 `1 ≤ j`，`(j - 1) + ovf3 (3^j - 1) ≤ doubleCarry3 (3^j - 1)`！ -/
theorem doubleCarry3_pow3_sub_one_ge {j : Nat} (hj : 1 ≤ j) :
    (j - 1) + ovf3 (3 ^ j - 1) ≤ doubleCarry3 (3 ^ j - 1) := by
  have h := doubleCarry3Aux_pow3_sub_one_ge j 0 hj (by decide)
  have hle := (len3_two_mul_bounds (3 ^ j - 1)).1
  rw [Nat.add_zero] at h
  unfold ovf3 doubleCarry3
  omega

private theorem odd_run_step_exact_r25 (r u : Nat) (hu : 1 ≤ u) :
    ∀ j, j ≤ r → iterT j (2 ^ r * u - 1) = 2 ^ (r - j) * 3 ^ j * u - 1 := by
  intro j hj
  have hpos : 1 ≤ 2 ^ r * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have hsplit : 2 ^ r * u = 2 ^ j * (2 ^ (r - j) * u) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hj]
  have hstart : (2 ^ r * u - 1) + 1 = 2 ^ j * (2 ^ (r - j) * u) := by omega
  have hrun := odd_run_exact j (Nat.mul_pos (Nat.pow_pos (by decide)) hu) hstart
  have hcomm : 3 ^ j * (2 ^ (r - j) * u) = 2 ^ (r - j) * 3 ^ j * u := by ac_rfl
  omega

/-- **1c. 单个 `r`-游程的三进制二次瀑布定理（零假设！）**：
    沿起点 `x₀ = 2^r * u - 1` 的 `r` 个连续奇数步，精确成立：
      `2 * orbitOvf3Sum r x₀ + r * (r + 1) ≤ 2 * orbitTau3Sum r x₀ + (if u = 1 then 2 else 0)`！ -/
theorem odd_run_base3_tau3_quadratic_waterfall {r u : Nat} (hr : 1 ≤ r) (hu : 1 ≤ u) :
    2 * orbitOvf3Sum r (2 ^ r * u - 1) + r * (r + 1) ≤
      2 * orbitTau3Sum r (2 ^ r * u - 1) + (if u = 1 then 2 else 0) := by
  let x₀ := 2 ^ r * u - 1
  -- 先证对所有 j < r，前 j 步（每步都有 2^(r - i) * u ≥ 2）满足 2*ovf + j*(j+1) ≤ 2*tau
  have hpref : ∀ j, j < r →
      2 * orbitOvf3Sum j x₀ + j * (j + 1) ≤ 2 * orbitTau3Sum j x₀ := by
    intro j
    induction j with
    | zero => intro _; simp [orbitOvf3Sum, orbitTau3Sum]
    | succ j ih =>
      intro hjlt
      have hrec := ih (by omega)
      simp only [orbitOvf3Sum, orbitTau3Sum]
      have hstep_val : iterT (j + 1) x₀ = (2 ^ (r - (j + 1)) * u) * 3 ^ (j + 1) - 1 := by
        have h := odd_run_step_exact_r25 r u hu (j + 1) (by omega)
        have hc : 2 ^ (r - (j + 1)) * 3 ^ (j + 1) * u = (2 ^ (r - (j + 1)) * u) * 3 ^ (j + 1) := by ac_rfl
        dsimp only [x₀]; rw [h, hc]
      have hm2 : 2 ≤ 2 ^ (r - (j + 1)) * u := by
        have h2p : 2 ≤ 2 ^ (r - (j + 1)) := by
          have : 2 ^ 1 ≤ 2 ^ (r - (j + 1)) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          simpa using this
        have hm := Nat.mul_le_mul h2p hu
        omega
      have hwf := doubleCarry3_pow3_mul_sub_one_ge2 (j := j + 1) hm2
      rw [← hstep_val] at hwf
      have hquad : (j + 1) * (j + 2) = j * (j + 1) + 2 * (j + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
        have h2j : j * 2 = 2 * j := Nat.mul_comm j 2
        omega
      rw [hquad]; omega
  -- 补上最后一步 j = r
  have hrm1 := hpref (r - 1) (by omega)
  have hr_eq : r = (r - 1) + 1 := by omega
  have hstep_r : iterT r x₀ = u * 3 ^ r - 1 := by
    have h := odd_run_step_exact_r25 r u hu r (Nat.le_refl r)
    rw [Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.mul_comm (3 ^ r) u] at h
    exact h
  have hquad_r : r * (r + 1) = (r - 1) * ((r - 1) + 1) + 2 * r := by
    have h1 : (r - 1) + 1 = r := by omega
    rw [h1]
    have hl : r * (r + 1) = ((r - 1) + 1) * (r + 1) := by rw [h1]
    rw [hl, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hovf_r : orbitOvf3Sum r x₀ = orbitOvf3Sum (r - 1) x₀ + ovf3 (iterT r x₀) := by
    conv => lhs; rw [hr_eq, orbitOvf3Sum]
    rw [← hr_eq]
  have htau_r : orbitTau3Sum r x₀ = orbitTau3Sum (r - 1) x₀ + doubleCarry3 (iterT r x₀) := by
    conv => lhs; rw [hr_eq, orbitTau3Sum]
    rw [← hr_eq]
  change 2 * orbitOvf3Sum r x₀ + r * (r + 1) ≤
    2 * orbitTau3Sum r x₀ + (if u = 1 then 2 else 0)
  rw [hovf_r, htau_r, hquad_r]
  by_cases hu1 : u = 1
  · simp only [hu1, ↓reduceIte]
    have hwf := doubleCarry3_pow3_sub_one_ge hr
    have hsr : iterT r x₀ = 3 ^ r - 1 := by rw [hstep_r, hu1, Nat.one_mul]
    rw [← hsr] at hwf
    omega
  · simp only [hu1, ↓reduceIte, Nat.add_zero]
    have hwf := doubleCarry3_pow3_mul_sub_one_ge2 (j := r) (by omega : 2 ≤ u)
    rw [← hstep_r] at hwf
    omega

private theorem orbitOvf3Sum_add (a b n : Nat) :
    orbitOvf3Sum (a + b) n = orbitOvf3Sum a n + orbitOvf3Sum b (iterT a n) := by
  induction b with
  | zero => simp [orbitOvf3Sum]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1, orbitOvf3Sum, orbitOvf3Sum, ih, Nat.add_assoc]
    have hit : iterT (a + b + 1) n = iterT (b + 1) (iterT a n) := by
      have : a + b + 1 = a + (b + 1) := by omega
      rw [this, iterT_add]
    rw [hit]

private theorem orbitTau3Sum_add (a b n : Nat) :
    orbitTau3Sum (a + b) n = orbitTau3Sum a n + orbitTau3Sum b (iterT a n) := by
  induction b with
  | zero => simp [orbitTau3Sum]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1, orbitTau3Sum, orbitTau3Sum, ih, Nat.add_assoc]
    have hit : iterT (a + b + 1) n = iterT (b + 1) (iterT a n) := by
      have : a + b + 1 = a + (b + 1) := by omega
      rw [this, iterT_add]
    rw [hit]

private theorem orbitOvf3Sum_le_orbitTau3Sum_r25 (k n : Nat) :
    orbitOvf3Sum k n ≤ orbitTau3Sum k n := by
  induction k with
  | zero => simp [orbitOvf3Sum, orbitTau3Sum]
  | succ k ih =>
    simp only [orbitOvf3Sum, orbitTau3Sum]
    have h := ovf3_le_doubleCarry3 (iterT (k + 1) n)
    omega

/-- 块链的三进制二次游程和 `∑ b.r * (b.r + 1)`。 -/
def chainQuadR : List Block → Nat
  | [] => 0
  | b :: rest => b.r * (b.r + 1) + chainQuadR rest

private theorem block_iterT_next_r25 {b : Block} {r_end u_end : Nat}
    (hu_pos : 1 ≤ b.u) (hu_end : 1 ≤ u_end)
    (htr : 2 ^ (b.e + r_end) * u_end + 1 = 3 ^ b.r * b.u + 2 ^ b.e) :
    iterT (b.r + b.e) (blockX b) = 2 ^ r_end * u_end - 1 := by
  have hodd_step := odd_run_step_exact_r25 b.r b.u hu_pos b.r (Nat.le_refl _)
  rw [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at hodd_step
  have hpos1 : 1 ≤ 2 ^ r_end * u_end := Nat.mul_pos (Nat.pow_pos (by decide)) hu_end
  have hmul_x : 2 ^ b.e * (2 ^ r_end * u_end - 1) = 3 ^ b.r * b.u - 1 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_add]
    omega
  rw [iterT_add]
  change iterT b.e (iterT b.r (2 ^ b.r * b.u - 1)) = 2 ^ r_end * u_end - 1
  rw [hodd_step, ← hmul_x]
  exact even_run_exact b.e rfl

private theorem validChain_base3_quad_waterfall :
    ∀ (bs : List Block) (r_end u_end : Nat),
      ValidChain bs r_end u_end →
      1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ∀ b0 rest, bs = b0 :: rest →
      2 * orbitOvf3Sum (sumRE bs) (blockX b0) + chainQuadR bs ≤
        2 * orbitTau3Sum (sumRE bs) (blockX b0) + 2 * countU1 bs := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons b rest ih =>
    intro r_end u_end hvc hr_end hu_end hpos b0 rest' heq
    cases heq
    have hb := hpos b (List.mem_cons_self _ _)
    have hblk_wf : 2 * orbitOvf3Sum (b.r + b.e) (blockX b) + b.r * (b.r + 1) ≤
        2 * orbitTau3Sum (b.r + b.e) (blockX b) + (if b.u = 1 then 2 else 0) := by
      rw [orbitOvf3Sum_add, orbitTau3Sum_add]
      have hr_wf := odd_run_base3_tau3_quadratic_waterfall hb.1 hb.2.2
      have he_le := orbitOvf3Sum_le_orbitTau3Sum_r25 b.e (iterT b.r (blockX b))
      dsimp only [blockX] at hr_wf he_le ⊢
      omega
    cases rest with
    | nil =>
      simp only [sumRE, chainQuadR, countU1, Nat.add_zero]
      by_cases hu1 : b.u = 1 <;> simp only [hu1, ↓reduceIte] at hblk_wf ⊢ <;> omega
    | cons b1 tail =>
      rcases hvc with ⟨_, htr, hrest⟩
      have hb1 := hpos b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hnext : iterT (b.r + b.e) (blockX b) = blockX b1 :=
        block_iterT_next_r25 hb.2.2 hb1.2.2 htr
      have hrec := ih r_end u_end hrest hr_end hu_end
        (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) b1 tail rfl
      have hRE : sumRE (b :: b1 :: tail) = (b.r + b.e) + sumRE (b1 :: tail) := rfl
      have hQ : chainQuadR (b :: b1 :: tail) = b.r * (b.r + 1) + chainQuadR (b1 :: tail) := rfl
      have hU : countU1 (b :: b1 :: tail) = (if b.u = 1 then 1 else 0) + countU1 (b1 :: tail) := rfl
      rw [hRE, hQ, hU, orbitOvf3Sum_add, orbitTau3Sum_add, hnext]
      by_cases hu1 : b.u = 1 <;> simp only [hu1, ↓reduceIte] at hblk_wf ⊢ <;> omega

/-- **1d. 闭合 `m`-块循环三进制二次瀑布主定理（无条件、零 Rhin、平凡循环 `1→2→1` 精确取等！）**：
    对一切闭合 `m`-块循环 `b0 :: bs`，无条件成立：
      `3 * sumR (b0 :: bs) + chainQuadR (b0 :: bs) ≤ orbitS3Sum (sumRE (b0 :: bs)) (blockX b0) + 2 * countU1 (b0 :: bs)`！ -/
theorem cycle_base3_quadratic_waterfall_s3_bound (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u) :
    3 * sumR (b0 :: bs) + chainQuadR (b0 :: bs) ≤
      orbitS3Sum (sumRE (b0 :: bs)) (blockX b0) + 2 * countU1 (b0 :: bs) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have htraj := validChain_trajectory_eq_waveSum b0 bs b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hiter : iterT (sumRE (b0 :: bs)) (blockX b0) = blockX b0 := htraj.1
  have hS : oddCount (sumRE (b0 :: bs)) (blockX b0) = sumR (b0 :: bs) := htraj.2.1
  have hcons := cycle_base3_conservation hiter
  have hovf := cycle_len3_overflow_conservation hiter
  have hwf := validChain_base3_quad_waterfall (b0 :: bs) b0.r b0.u hcyc hb0.1 hb0.2.2 hpos b0 bs rfl
  omega

/-- **1e. 偶数第二步 `y₂ = (3^r * u - 1) / 4` 三进制交替进位红利定理**：
    若 `5 ≤ u` 且 `4 * y + 1 = 3 ^ r * u`，则 `(r + 1) / 2 + ovf3 y ≤ doubleCarry3 y`！ -/
theorem even_step2_base3_carry_bonus :
    ∀ (r u y : Nat), 5 ≤ u → 4 * y + 1 = 3 ^ r * u →
      (r + 1) / 2 + ovf3 y ≤ doubleCarry3 y := by
  have hstrong : ∀ N r u y, r ≤ N → 5 ≤ u → 4 * y + 1 = 3 ^ r * u →
      (r + 1) / 2 + ovf3 y ≤ doubleCarry3 y := by
    intro N
    induction N with
    | zero =>
      intro r u y hr _ _
      have hr0 : r = 0 := by omega
      subst hr0
      have := ovf3_le_doubleCarry3 y
      omega
    | succ N ih =>
      intro r u y hr hu heq
      cases r with
      | zero =>
        have := ovf3_le_doubleCarry3 y
        omega
      | succ r' =>
        cases r' with
        | zero =>
          -- r = 1: 4 * y + 1 = 3 * u ≥ 15 ⇒ y ≥ 4 ≥ 3 且 y % 3 = 2
          change 4 * y + 1 = 3 ^ 1 * u at heq
          rw [Nat.pow_one] at heq
          have h := doubleCarry3_ge_one_add_ovf3_of_mod3_eq2 (by omega : 3 ≤ y) (by omega : y % 3 = 2)
          omega
        | succ r'' =>
          -- r = r'' + 2: 4 * y + 1 = 9 * (3 ^ r'' * u)，故 y % 9 = 2 且 4 * (y / 9) + 1 = 3 ^ r'' * u！
          have hpow9 : 3 ^ (r'' + 2) = 9 * 3 ^ r'' := by
            rw [Nat.pow_succ, Nat.pow_succ]
            have h33 : 3 * 3 = 9 := rfl
            calc 3 ^ r'' * 3 * 3 = (3 * 3) * 3 ^ r'' := by ac_rfl
            _ = 9 * 3 ^ r'' := by rw [h33]
          rw [hpow9, Nat.mul_assoc] at heq
          have h3pos : 1 ≤ 3 ^ r'' := Nat.pow_pos (by decide)
          have hMge5 : 5 ≤ 3 ^ r'' * u := by
            have := Nat.mul_le_mul h3pos hu; omega
          have hy_ge9 : 9 ≤ y := by omega
          have hy_mod9 : y % 9 = 2 := by omega
          have hq_eq : 4 * (y / 9) + 1 = 3 ^ r'' * u := by omega
          have hrec := ih r'' u (y / 9) (by omega) hu hq_eq
          have hy_div3 : (y / 3) / 3 = y / 9 := by omega
          have hdiv1 : (2 * y) / 3 = 2 * (y / 3) + 1 := by omega
          have hdiv2 : (2 * (y / 3) + 1) / 3 = 2 * (y / 9) := by omega
          have hlen_2y : len3 (2 * y) = 2 + len3 (2 * (y / 9)) := by
            rw [len3_step_r25 (2 * y) (by omega), hdiv1, len3_step_r25 (2 * (y / 3) + 1) (by omega), hdiv2]
            omega
          have hlen_y : len3 y = 2 + len3 (y / 9) := by
            rw [len3_step_r25 y (by omega), len3_step_r25 (y / 3) (by omega), hy_div3]
            omega
          have hcar : doubleCarry3 y = 1 + doubleCarry3 (y / 9) := by
            unfold doubleCarry3
            rw [doubleCarry3Aux_step_r25 y 0 (by omega)]
            have hc1 : (2 * (y % 3) + 0) / 3 = 1 := by omega
            rw [hc1, doubleCarry3Aux_step_r25 (y / 3) 1 (by omega)]
            have hc2 : (2 * ((y / 3) % 3) + 1) / 3 = 0 := by omega
            rw [hc2, hy_div3]; omega
          unfold ovf3 at hrec ⊢
          rw [hlen_2y, hlen_y, hcar]
          omega
  intro r u y hu heq
  exact hstrong r r u y (Nat.le_refl r) hu heq

/-! ## 第二节：精确模 3 状态转移守恒定律与 `9*S - 2*k + 6*E_{≡1}` 终极三进制残数预算 -/

/-- 状态指示器：`I(x) = 1` 当且仅当 `x ≡ 1 (mod 3)`。 -/
def indMod3Eq1 (x : Nat) : Nat := if x % 3 = 1 then 1 else 0

/-- 沿轨道前 `k` 步的奇数且 `≡ 1 (mod 3)` 步数计数 `S_{≡1 mod 3}`。 -/
def countOddMod3Eq1 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
      countOddMod3Eq1 k n + if iterT k n % 2 = 1 ∧ iterT k n % 3 = 1 then 1 else 0

/-- 沿轨道前 `k` 步的奇数且 `≡ 2 (mod 3)` 步数计数 `S_{≡2 mod 3}`。 -/
def countOddMod3Eq2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
      countOddMod3Eq2 k n + if iterT k n % 2 = 1 ∧ iterT k n % 3 = 2 then 1 else 0

private theorem iterT_succ_right_r25 (k n : Nat) : iterT (k + 1) n = T (iterT k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [iterT]; exact ih (T n)

/-- **2a. 非 `3` 倍数不变性**：若 `n % 3 ≠ 0`，则整条轨道永不落入 `3` 的倍数；
    若 `n` 为奇数，则从第 1 步起（`k ≥ 1`）永不落入 `3` 的倍数！ -/
theorem iterT_not_dvd3_of_not_dvd3 {n : Nat} (hnd3 : n % 3 ≠ 0) :
    ∀ k : Nat, iterT k n % 3 ≠ 0 := by
  intro k
  induction k with
  | zero => exact hnd3
  | succ k ih =>
    rw [iterT_succ_right_r25]
    generalize iterT k n = x at ih ⊢
    unfold T
    by_cases hp : x % 2 = 0
    · simp only [hp, ite_true]; omega
    · simp only [hp, ite_false]; omega

theorem iterT_not_dvd3_after_odd_start {n : Nat} (hodd : n % 2 = 1) :
    T n % 3 = 2 ∧ ∀ k : Nat, 1 ≤ k → iterT k n % 3 ≠ 0 := by
  have hTn : T n % 3 = 2 := by
    unfold T
    simp only [show n % 2 ≠ 0 by omega, ite_false]
    omega
  refine ⟨hTn, ?_⟩
  intro k hk
  cases k with
  | zero => omega
  | succ k' =>
    change iterT k' (T n) % 3 ≠ 0
    exact iterT_not_dvd3_of_not_dvd3 (by omega : T n % 3 ≠ 0) k'

private theorem oddCount_split_mod3 {n : Nat} (hnd3 : n % 3 ≠ 0) (k : Nat) :
    oddCount k n = countOddMod3Eq1 k n + countOddMod3Eq2 k n ∧
      countOddMod3Eq2 k n = countOddMod3Ne1 k n := by
  induction k with
  | zero => simp [oddCount, countOddMod3Eq1, countOddMod3Eq2, countOddMod3Ne1]
  | succ k ih =>
    have hxnd3 := iterT_not_dvd3_of_not_dvd3 hnd3 k
    simp only [oddCount, parity, countOddMod3Eq1, countOddMod3Eq2, countOddMod3Ne1]
    generalize iterT k n = x at hxnd3 ⊢
    by_cases hodd : x % 2 = 1
    · by_cases h1 : x % 3 = 1
      · have hnot2 : ¬ (x % 2 = 1 ∧ x % 3 = 2) := by omega
        have hnotne1 : ¬ (x % 2 = 1 ∧ x % 3 ≠ 1) := by omega
        rw [if_pos ⟨hodd, h1⟩, if_neg hnot2, if_neg hnotne1]
        omega
      · have h2 : x % 3 = 2 := by omega
        have hnot1 : ¬ (x % 2 = 1 ∧ x % 3 = 1) := by omega
        rw [if_neg hnot1, if_pos ⟨hodd, h2⟩, if_pos ⟨hodd, h1⟩]
        omega
    · have hnot1 : ¬ (x % 2 = 1 ∧ x % 3 = 1) := by omega
      have hnot2 : ¬ (x % 2 = 1 ∧ x % 3 = 2) := by omega
      have hnotne1 : ¬ (x % 2 = 1 ∧ x % 3 ≠ 1) := by omega
      rw [if_neg hnot1, if_neg hnot2, if_neg hnotne1]
      omega

/-- **2b. 普遍轨道精确模 3 状态转移守恒主定理（零假设，在 `3n-1` 与 `5n+1` 上同时失效！）**：
    对一切 `n % 3 ≠ 0` 与 `k : Nat`，精确成立两条守恒等式：
    1. `indMod3Eq1 (iterT k n) + countOddMod3Eq1 k n + 2 * countEvenMod3Eq1 k n = indMod3Eq1 n + (k - oddCount k n)`；
    2. `indMod3Eq1 (iterT k n) + 2 * oddCount k n + 2 * countEvenMod3Eq1 k n = indMod3Eq1 n + k + countOddMod3Eq2 k n`！ -/
theorem trajectory_mod3_transition_conservation {n : Nat} (hnd3 : n % 3 ≠ 0) (k : Nat) :
    indMod3Eq1 (iterT k n) + countOddMod3Eq1 k n + 2 * countEvenMod3Eq1 k n =
        indMod3Eq1 n + (k - oddCount k n) ∧
      indMod3Eq1 (iterT k n) + 2 * oddCount k n + 2 * countEvenMod3Eq1 k n =
        indMod3Eq1 n + k + countOddMod3Eq2 k n := by
  have hodd_le : ∀ m, oddCount m n ≤ m := by
    intro m
    induction m with
    | zero => simp [oddCount]
    | succ m ihm => simp only [oddCount, parity]; omega
  have hmain : indMod3Eq1 (iterT k n) + countOddMod3Eq1 k n + 2 * countEvenMod3Eq1 k n =
      indMod3Eq1 n + (k - oddCount k n) := by
    induction k with
    | zero => simp [iterT, countOddMod3Eq1, countEvenMod3Eq1, oddCount]
    | succ k ih =>
      have hxnd3 := iterT_not_dvd3_of_not_dvd3 hnd3 k
      have hle := hodd_le k
      rw [iterT_succ_right_r25]
      simp only [countOddMod3Eq1, countEvenMod3Eq1, oddCount, parity]
      generalize iterT k n = x at hxnd3 ih ⊢
      by_cases hodd : x % 2 = 1
      · have hTx : T x % 3 = 2 := by
          unfold T; simp only [show x % 2 ≠ 0 by omega, ite_false]; omega
        have hITx : indMod3Eq1 (T x) = 0 := by unfold indMod3Eq1; simp [show T x % 3 ≠ 1 by omega]
        have hnot_even : ¬ (x % 2 = 0 ∧ x % 3 = 1) := by omega
        by_cases h1 : x % 3 = 1
        · have hIx : indMod3Eq1 x = 1 := by unfold indMod3Eq1; simp [h1]
          rw [hITx, if_pos ⟨hodd, h1⟩, if_neg hnot_even]
          rw [hIx] at ih
          omega
        · have hIx : indMod3Eq1 x = 0 := by unfold indMod3Eq1; simp [h1]
          have hnot_odd1 : ¬ (x % 2 = 1 ∧ x % 3 = 1) := by omega
          rw [hITx, if_neg hnot_odd1, if_neg hnot_even]
          rw [hIx] at ih
          omega
      · have heven : x % 2 = 0 := by omega
        have h2T : 2 * T x = x := by
          unfold T; simp only [heven, ite_true]; omega
        have hnot_odd1 : ¬ (x % 2 = 1 ∧ x % 3 = 1) := by omega
        by_cases h1 : x % 3 = 1
        · have hIx : indMod3Eq1 x = 1 := by unfold indMod3Eq1; simp [h1]
          have hTx : T x % 3 = 2 := by omega
          have hITx : indMod3Eq1 (T x) = 0 := by unfold indMod3Eq1; simp [show T x % 3 ≠ 1 by omega]
          rw [hITx, if_neg hnot_odd1, if_pos ⟨heven, h1⟩]
          rw [hIx] at ih
          omega
        · have hIx : indMod3Eq1 x = 0 := by unfold indMod3Eq1; simp [h1]
          have hTx : T x % 3 = 1 := by omega
          have hITx : indMod3Eq1 (T x) = 1 := by unfold indMod3Eq1; simp [hTx]
          have hnot_even1 : ¬ (x % 2 = 0 ∧ x % 3 = 1) := by omega
          rw [hITx, if_neg hnot_odd1, if_neg hnot_even1]
          rw [hIx] at ih
          omega
  have hsp := (oddCount_split_mod3 hnd3 k).1
  have hle := hodd_le k
  exact ⟨hmain, by omega⟩

/-- **2c. 闭合循环精确模 3 转移守恒主定理**：
    对一切闭合循环（`iterT k n = n`, `1 ≤ oddCount k n`），精确成立：
      `countOddMod3Eq1 k n + 2 * countEvenMod3Eq1 k n = k - oddCount k n` ∧
      `2 * oddCount k n + 2 * countEvenMod3Eq1 k n = k + countOddMod3Eq2 k n`！ -/
theorem cycle_mod3_transition_conservation {k n : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n) :
    countOddMod3Eq1 k n + 2 * countEvenMod3Eq1 k n = k - oddCount k n ∧
      2 * oddCount k n + 2 * countEvenMod3Eq1 k n = k + countOddMod3Eq2 k n := by
  have hnd3 : n % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ n := ⟨n / 3, by omega⟩
    have hno := cycle_no_element_dvd3 hcyc hS 0
    simp only [iterT] at hno
    exact hno hdvd
  have htr := trajectory_mod3_transition_conservation hnd3 k
  rw [hcyc] at htr
  exact ⟨by omega, by omega⟩

/-- **2d. 全程 `≥ 7` 且 `3 ∤ n` 轨道段 `9*S - 2*k + 6*E_{≡1}` 终极三进制残数预算主定理**： -/
theorem orbit_all_ge7_not_dvd3_base3_9S_budget {k n : Nat}
    (hnd3 : n % 3 ≠ 0) (hge7 : ∀ j < k, 7 ≤ iterT j n) :
    digitSum3 n + 2 * len3 n + 2 * indMod3Eq1 (iterT k n) + 9 * oddCount k n +
        6 * countEvenMod3Eq1 k n ≤
      digitSum3 (iterT k n) + 2 * len3 (iterT k n) + 2 * indMod3Eq1 n + 2 * k + orbitS3Sum k n := by
  have htight := orbit_all_ge7_base3_tight_budget hge7
  have hmod3 := (trajectory_mod3_transition_conservation hnd3 k).2
  have heq := (oddCount_split_mod3 hnd3 k).2
  omega

/-- **2e. 非平凡闭合循环 `9*S + 6*E_{≡1} ≤ 2*k + orbitS3Sum` 终极三进制下界**： -/
theorem nontrivial_cycle_base3_9S_sub_2k_bound {k n : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n) (hge7 : ∀ j < k, 7 ≤ iterT j n) :
    9 * oddCount k n + 6 * countEvenMod3Eq1 k n ≤ 2 * k + orbitS3Sum k n := by
  have hnd3 : n % 3 ≠ 0 := by
    intro h0
    have hno := cycle_no_element_dvd3 hcyc hS 0
    simp only [iterT] at hno
    exact hno ⟨n / 3, by omega⟩
  have h := orbit_all_ge7_not_dvd3_base3_9S_budget hnd3 hge7
  rw [hcyc] at h
  omega

/-- **2f. 零乞题半壁 I 发散尾极小值从 `T n₀` 起的 `9*S - 2*k + 6*E_{≡1}` 零偏移三进制预算与模 3 守恒主定理**：
    对一切发散尾极小值 `n₀ ≥ 2`（自动 `27 ≤ n₀` 奇，故 `T n₀ % 3 = 2`、`indMod3Eq1 (T n₀) = 0` 且此后全程 `≥ 28`！），
    对一切步数 `k : Nat` 无条件成立：
    1. 精确模 3 转移守恒：`indMod3Eq1 (iterT k (T n₀)) + 2 * oddCount k (T n₀) + 2 * countEvenMod3Eq1 k (T n₀) = k + countOddMod3Eq2 k (T n₀)`；
    2. 零偏移 `9*S - 2*k + 6*E_{≡1}` 预算：
       `digitSum3 (T n₀) + 2 * len3 (T n₀) + 2 * indMod3Eq1 (iterT k (T n₀)) + 9 * oddCount k (T n₀) + 6 * countEvenMod3Eq1 k (T n₀) ≤ digitSum3 (iterT k (T n₀)) + 2 * len3 (iterT k (T n₀)) + 2 * k + orbitS3Sum k (T n₀)`！ -/
theorem tail_minimum_after_step1_9S_budget {n₀ : Nat} (hn2 : 2 ≤ n₀) (htm : IsTailMinimum n₀) (k : Nat) :
    (indMod3Eq1 (iterT k (T n₀)) + 2 * oddCount k (T n₀) + 2 * countEvenMod3Eq1 k (T n₀) =
        k + countOddMod3Eq2 k (T n₀)) ∧
      (digitSum3 (T n₀) + 2 * len3 (T n₀) + 2 * indMod3Eq1 (iterT k (T n₀)) +
          9 * oddCount k (T n₀) + 6 * countEvenMod3Eq1 k (T n₀) ≤
        digitSum3 (iterT k (T n₀)) + 2 * len3 (iterT k (T n₀)) + 2 * k + orbitS3Sum k (T n₀)) := by
  have hmod32 := tail_minimum_ge2_mod32_and_ge27 hn2 htm
  have hge27 : 27 ≤ n₀ := hmod32.2.2.2
  have hodd : n₀ % 2 = 1 := by rcases hmod32.1 with h | h | h | h <;> omega
  have hTn3 : T n₀ % 3 = 2 := (iterT_not_dvd3_after_odd_start hodd).1
  have hI0 : indMod3Eq1 (T n₀) = 0 := by unfold indMod3Eq1; simp [show T n₀ % 3 ≠ 1 by omega]
  have hge7 : ∀ j < k, 7 ≤ iterT j (T n₀) := by
    intro j _
    have hlt : n₀ < iterT (j + 1) n₀ := htm.2 (j + 1) (by omega)
    change 7 ≤ iterT (j + 1) n₀
    omega
  have hcons := (trajectory_mod3_transition_conservation (by omega : T n₀ % 3 ≠ 0) k).2
  have hbud := orbit_all_ge7_not_dvd3_base3_9S_budget (by omega : T n₀ % 3 ≠ 0) hge7
  rw [hI0] at hcons hbud
  exact ⟨by omega, by omega⟩

end CollatzResearch
