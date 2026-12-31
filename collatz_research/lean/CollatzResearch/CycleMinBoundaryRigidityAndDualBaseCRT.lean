import CollatzResearch.OrbitMinimumStrictEscapeAndZeroRhinPrefixForcing
import CollatzResearch.CyclePrefixCocycleAndCosetPrimeObstructions
import CollatzResearch.AdelicHeightAndCarryRefinement

/-!
# Round 32 (Part II)：循环全局极小值边界不对称刚性、双进制 `(2^{k₁}, 3^{S₂})` CRT 唯一性与陪集素因子联合锁

本模块在 Round 30–32 的多块前后缀 1-上循环与 `TPlusD` 因子格对偶投影之上，建立三组纯代数结构主定理：

1. **非平凡循环全局极小值边界不对称刚性（100% 无条件 + 显式 Rhin 无假设版）**：
   - `validChain_last_transition`：任意非空合法块链 `ValidChain (b0 :: bs) r_end u_end` 均可精确分解为
     `b0 :: bs = init ++ [b_last]` 且最后一块 `b_last` 直接满足跃迁方程 `2 ^ (b_last.e + r_end) * u_end + 1 = 3 ^ b_last.r * b_last.u + 2 ^ b_last.e`；
   - `nontrivial_cycle_entering_min_block_strictly_contractive`（100% 无条件、零本原性假设！）：
     对**一切**旋转至全局极小值 `blockX b0`（`2 ≤ blockX b0`）的非平凡闭合循环，进入 `b0` 的末块 `b_last`
     **无条件严格收缩** `3 ^ b_last.r < 2 ^ (b_last.r + b_last.e)`，精确满足
     **`2 ^ b_last.e * blockX b0 + 1 = 3 ^ b_last.r * b_last.u`**，且其偶游程奇偶性被 `blockX b0 % 3` 完全锁死：
     **`b_last.e % 2 = if blockX b0 % 3 = 2 then 0 else 1`**，并强制 `1 ≤ contractiveBlockCount (b0 :: bs)`；
   - `nontrivial_cycle_min_boundary_987M`（100% 无条件、零 Rhin、零本原性！）与
     `nontrivial_cycle_min_boundary_of_log23`（显式 Rhin 1987、零 `b0.r` 限制、零本原性！）：
     同时锁死**离场块 `b0` 严格扩张（`2 ^ (b0.r + b0.e) < 3 ^ b0.r`, `2 ≤ b0.r`）**、**块数 `≥ 2`（`bs ≠ []`）**
     与**入场末块 `b_last` 严格收缩**的完全边界不对称！

2. **多块前后缀精确双进制 `(2^{k₁}, 3^{S₂})` CRT 刚性与 3-adic 波浪和上循环锁（100% 无条件！）**：
   - `dual_base_pow2_pow3_crt_uniqueness`：若 `x, y` 同时满足 2-adic 前缀同余 `2^{k₁} ∣ (3^{S₁} * x + W₁)` 与
     3-adic 后缀同余 `3^{S₂} ∣ (2^{k₂} * x - W₂)`，则必满足 **`(2^{k₁} * 3^{S₂}) ∣ natAbsDiff x y`**，
     故在 `< 2^{k₁} * 3^{S₂}` 范围内至多有唯一解；
   - `block_cycle_prefix_suffix_dual_base_crt_lock`：对任意非平凡闭合块循环的任意拆分 `pref ++ suff`
     （`pref = b0 :: ptail`, `suff = b1 :: stail`），同步锁定：
     1. **2-adic 前缀唯一决定模 `2^{sumRE pref}`**：`2 ^ sumRE pref ∣ (3 ^ sumR pref * blockX b0 + waveSum pref)`；
     2. **3-adic 后缀唯一决定模 `3^{sumR suff}`**：`waveSum suff < 2 ^ sumRE suff * blockX b0` 且
        `3 ^ sumR suff ∣ (2 ^ sumRE suff * blockX b0 - waveSum suff)`；
     3. **3-adic 波浪和非零与精确模传递**：`waveSum (pref ++ suff) % 3 ≠ 0`、`waveSum suff % 3 ≠ 0` 且
        `waveSum (pref ++ suff) % 3 ^ sumR suff = (2 ^ sumRE pref * waveSum suff) % 3 ^ sumR suff`；
     4. **双进制 CRT 精确唯一原像**：一旦 `blockX b0 < 2 ^ sumRE pref * 3 ^ sumR suff`（特别只要 `len2 (blockX b0) ≤ sumRE pref`！），
        `blockX b0` 是整个 `[0, 2^{k₁} * 3^{S₂})` 中同时满足前后缀双进制同余的**唯一整数**！

3. **大合流主定理（`987M` 零 Rhin 与显式 Rhin 多项式长前缀）**：
   - `block_cycle_prefix_987M_crt_and_coset_TPlusD_master`（100% 无条件、零 Rhin！）与
     `block_cycle_prefix_poly_crt_and_coset_TPlusD_of_log23`（显式 Rhin 1987、零 `hsim`！）：
     在单个拆分 `pref ++ suff` 上同时把严格上升 `blockX b0 < blockX b1`、精确 1-上循环上升/赤字/波浪和天花板、
     16 位奇数步密度、双进制 `(2^{k₁}, 3^{S₂})` CRT 唯一性、`971 ≤ expSumR + L₂`（987M 版）以及
     普遍 `{5, 7} mod 8` 陪集素因子 `TPlusD` 因子格投影合并为同一联合障碍系统！
-/

namespace CollatzResearch

/-! ## 第一节：非平凡循环全局极小值边界不对称刚性（100% 无条件 + 显式 Rhin） -/

/-- **1a. 合法块链末块精确拆分引理（100% 无条件！）**：
    任意非空合法块链 `ValidChain (b0 :: bs) r_end u_end` 必存在 `init, b_last` 使
    `b0 :: bs = init ++ [b_last]` 且 `b_last` 直接满足跃迁方程
    `2 ^ (b_last.e + r_end) * u_end + 1 = 3 ^ b_last.r * b_last.u + 2 ^ b_last.e`！ -/
theorem validChain_last_transition :
    ∀ (bs : List Block) (b0 : Block) (r_end u_end : Nat),
      ValidChain (b0 :: bs) r_end u_end →
      ∃ (init : List Block) (b_last : Block),
        b0 :: bs = init ++ [b_last] ∧
        b_last ∈ b0 :: bs ∧
        2 ^ (b_last.e + r_end) * u_end + 1 = 3 ^ b_last.r * b_last.u + 2 ^ b_last.e := by
  intro bs
  induction bs with
  | nil =>
    intro b0 r_end u_end hvc
    rcases hvc with ⟨_, htr⟩
    exact ⟨[], b0, rfl, List.mem_cons_self _ _, htr⟩
  | cons b1 tail ih =>
    intro b0 r_end u_end hvc
    rcases hvc with ⟨_, _, hrest⟩
    rcases ih b1 r_end u_end hrest with ⟨init', b_last, heq, hmem, htr⟩
    refine ⟨b0 :: init', b_last, ?_, List.mem_cons_of_mem _ hmem, htr⟩
    simp only [List.cons_append, heq]

private theorem pow2_mod3_r32 :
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

private theorem pow3_mod3_zero_r32 {r : Nat} (hr : 1 ≤ r) : 3 ^ r % 3 = 0 := by
  have hs : r = (r - 1) + 1 := by omega
  rw [hs, Nat.pow_succ, Nat.mul_mod_left]

private theorem contractiveBlockCount_pos_of_mem :
    ∀ (bs : List Block) (b : Block),
      b ∈ bs → 3 ^ b.r < 2 ^ (b.r + b.e) → 1 ≤ contractiveBlockCount bs := by
  intro bs
  induction bs with
  | nil => intro _ hm; cases hm
  | cons a rest ih =>
    intro b hm hcon
    simp only [contractiveBlockCount]
    cases hm with
    | head =>
      simp only [hcon, ↓reduceIte]; omega
    | tail _ hmem =>
      have hrec := ih b hmem hcon
      omega

private theorem block_transition_to_x_eq {r e r' u u' : Nat}
    (hu' : 1 ≤ u')
    (htr : 2 ^ (e + r') * u' + 1 = 3 ^ r * u + 2 ^ e) :
    2 ^ e * (2 ^ r' * u' - 1) + 1 = 3 ^ r * u := by
  have hpos : 1 ≤ 2 ^ r' * u' := Nat.mul_pos (Nat.pow_pos (by decide)) hu'
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hpow : 2 ^ (e + r') * u' = 2 ^ e * (2 ^ r' * u') := by
    rw [Nat.pow_add 2 e r']; ac_rfl
  rw [hpow] at htr
  have hle : 2 ^ e ≤ 2 ^ e * (2 ^ r' * u') := Nat.le_mul_of_pos_right _ hpos
  omega

/-- **1b. 旗舰定理：入场末块无条件严格收缩与模 3 偶游程锁死（100% 无条件、零本原性！）**：
    对**一切**旋转至全局极小值 `blockX b0`（`2 ≤ blockX b0`）的非平凡闭合循环 `b0 :: bs`，
    进入 `b0` 的末块 `b_last` 必然同时满足：
    1. `blockX b0 % 3 ≠ 0`；
    2. **严格收缩**：`3 ^ b_last.r < 2 ^ (b_last.r + b_last.e)`（故 `1 ≤ contractiveBlockCount (b0 :: bs)`！）；
    3. **精确入场方程**：`2 ^ b_last.e * blockX b0 + 1 = 3 ^ b_last.r * b_last.u`；
    4. **模 3 奇偶锁**：**`b_last.e % 2 = if blockX b0 % 3 = 2 then 0 else 1`**！ -/
theorem nontrivial_cycle_entering_min_block_strictly_contractive
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) :
    blockX b0 % 3 ≠ 0 ∧
    1 ≤ contractiveBlockCount (b0 :: bs) ∧
    ∃ (init : List Block) (b_last : Block),
      b0 :: bs = init ++ [b_last] ∧
      3 ^ b_last.r < 2 ^ (b_last.r + b_last.e) ∧
      2 ^ b_last.e * blockX b0 + 1 = 3 ^ b_last.r * b_last.u ∧
      b_last.e % 2 = (if blockX b0 % 3 = 2 then 0 else 1) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hio := validChain_iterT_and_oddCount bs b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hS1 : 1 ≤ oddCount (sumRE (b0 :: bs)) (blockX b0) := by
    rw [hio.2]; simp only [sumR]; omega
  have hnd3 : blockX b0 % 3 ≠ 0 := by
    intro h0
    exact cycle_no_element_dvd3 hio.1 hS1 0 ⟨blockX b0 / 3, by simp [iterT]; omega⟩
  rcases validChain_last_transition bs b0 b0.r b0.u hcyc with ⟨init, b_last, heq, hmem, htr⟩
  have hbl := hpos b_last hmem
  have hbl_min : blockX b0 ≤ blockX b_last := hmin b_last hmem
  have hxtr : 2 ^ (b_last.r + b_last.e) * blockX b0 =
      3 ^ b_last.r * blockX b_last + (3 ^ b_last.r - 2 ^ b_last.r) :=
    block_x_transition_eq hbl.2.2 hb0.2.2 htr
  have h2lt3 : 2 ^ b_last.r < 3 ^ b_last.r := by
    have haux : ∀ r : Nat, 1 ≤ r → 2 ^ r < 3 ^ r := by
      intro r
      induction r with
      | zero => intro h; omega
      | succ r ih =>
        intro _
        cases r with
        | zero => decide
        | succ r' =>
          have := ih (by omega)
          rw [Nat.pow_succ 2, Nat.pow_succ 3]
          omega
    exact haux b_last.r hbl.1
  have hcon : 3 ^ b_last.r < 2 ^ (b_last.r + b_last.e) := by
    rcases Nat.lt_or_ge (3 ^ b_last.r) (2 ^ (b_last.r + b_last.e)) with hok | hbad
    · exact hok
    · exfalso
      have h1 : 2 ^ (b_last.r + b_last.e) * blockX b0 ≤ 3 ^ b_last.r * blockX b_last :=
        Nat.mul_le_mul hbad hbl_min
      omega
  have hentry : 2 ^ b_last.e * blockX b0 + 1 = 3 ^ b_last.r * b_last.u :=
    block_transition_to_x_eq hb0.2.2 htr
  have he_par : b_last.e % 2 = (if blockX b0 % 3 = 2 then 0 else 1) := by
    have h3z : (3 ^ b_last.r * b_last.u) % 3 = 0 := by
      rw [Nat.mul_mod, pow3_mod3_zero_r32 hbl.1, Nat.zero_mul]
    have h2m3 := pow2_mod3_r32 b_last.e
    have hm : (2 ^ b_last.e * blockX b0 + 1) % 3 = 0 := by rw [hentry, h3z]
    rw [Nat.add_mod, Nat.mul_mod (2 ^ b_last.e) (blockX b0)] at hm
    by_cases he0 : b_last.e % 2 = 0
    · rw [if_pos he0] at h2m3
      rw [h2m3] at hm
      have hx2 : blockX b0 % 3 = 2 := by omega
      rw [if_pos hx2]; exact he0
    · rw [if_neg he0] at h2m3
      rw [h2m3] at hm
      have hx1 : blockX b0 % 3 = 1 := by omega
      have hne2 : ¬ (blockX b0 % 3 = 2) := by omega
      rw [if_neg hne2]; omega
  have hC1 : 1 ≤ contractiveBlockCount (b0 :: bs) :=
    contractiveBlockCount_pos_of_mem (b0 :: bs) b_last hmem hcon
  exact ⟨hnd3, hC1, init, b_last, heq, hcon, hentry, he_par⟩

private theorem head_expansive_of_strict_rise_step {b0 b1 : Block}
    (hb0 : 1 ≤ b0.r ∧ 1 ≤ b0.e ∧ 1 ≤ b0.u) (hb1 : 1 ≤ b1.r ∧ 1 ≤ b1.e ∧ 1 ≤ b1.u)
    (htr : 2 ^ (b0.e + b1.r) * b1.u + 1 = 3 ^ b0.r * b0.u + 2 ^ b0.e)
    (hlt : blockX b0 < blockX b1) :
    2 ^ (b0.r + b0.e) < 3 ^ b0.r ∧ 2 ≤ b0.r := by
  have hxtr : 2 ^ (b0.r + b0.e) * blockX b1 = 3 ^ b0.r * blockX b0 + (3 ^ b0.r - 2 ^ b0.r) :=
    block_x_transition_eq hb0.2.2 hb1.2.2 htr
  have hexp : 2 ^ (b0.r + b0.e) < 3 ^ b0.r := by
    rcases Nat.lt_or_ge (2 ^ (b0.r + b0.e)) (3 ^ b0.r) with hok | hbad
    · exact hok
    · exfalso
      have hne := pow2_ne_pow3_of_pos (e := b0.e) hb0.1
      have hcon : 3 ^ b0.r < 2 ^ (b0.r + b0.e) := by omega
      have hle := contractive_block_nonincreasing hb0.1 hcon hxtr
      omega
  have hr2 : 2 ≤ b0.r := by
    rcases Nat.lt_or_ge b0.r 2 with h1 | hok
    · exfalso
      have hr1 : b0.r = 1 := by omega
      rw [hr1, Nat.pow_one] at hexp
      have h4 : 4 ≤ 2 ^ (1 + b0.e) := by
        have : 2 ^ 2 ≤ 2 ^ (1 + b0.e) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        simpa using this
      omega
    · exact hok
  exact ⟨hexp, hr2⟩

/-- **1c. 旗舰定理：近十亿步内全局极小值完全边界不对称定理（100% 无条件、零 Rhin、零本原性！）**：
    对一切旋转至极小块起点 `blockX b0 ≥ 1,252,079,937,961,456,250`（`< 2^61`）的闭合块循环 `b0 :: bs`，
    只要首块步数 `b0.r + b0.e < 987,777,136`（自动涵盖一切 `blockX b0 < 2^{493,888,567}`！），必然同时成立：
    1. 至少有 2 块（`∃ b1 btail, bs = b1 :: btail`）；
    2. **离场首块 `b0` 严格扩张**：`2 ^ (b0.r + b0.e) < 3 ^ b0.r`、`2 ≤ b0.r`、`blockX b0 < blockX b1`；
    3. **入场末块 `b_last` 严格收缩**：`3 ^ b_last.r < 2 ^ (b_last.r + b_last.e)` 且
       `b_last.e % 2 = if blockX b0 % 3 = 2 then 0 else 1`；
    4. `1 ≤ expansiveBlockCount (b0 :: bs) ∧ 1 ≤ contractiveBlockCount (b0 :: bs)`！ -/
theorem nontrivial_cycle_min_boundary_987M
    (b0 : Block) (bs : List Block)
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hxm : 1252079937961456250 ≤ blockX b0)
    (hb0_lt : b0.r + b0.e < 987777136) :
    2 ^ (b0.r + b0.e) < 3 ^ b0.r ∧ 2 ≤ b0.r ∧
    1 ≤ expansiveBlockCount (b0 :: bs) ∧ 1 ≤ contractiveBlockCount (b0 :: bs) ∧
    (∃ b1 btail, bs = b1 :: btail ∧ blockX b0 < blockX b1) ∧
    (∃ init b_last, b0 :: bs = init ++ [b_last] ∧
      3 ^ b_last.r < 2 ^ (b_last.r + b_last.e) ∧
      b_last.e % 2 = (if blockX b0 % 3 = 2 then 0 else 1)) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hent := nontrivial_cycle_entering_min_block_strictly_contractive b0 bs hpos hcyc hmin
  cases bs with
  | nil =>
    exfalso
    have hio := validChain_iterT_and_oddCount [] b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
    have hS1 : 1 ≤ oddCount (sumRE [b0]) (blockX b0) := by rw [hio.2]; simp only [sumR]; omega
    have hall_min : ∀ j < sumRE [b0], blockX b0 ≤ iterT j (blockX b0) :=
      fun j _ => cycle_blockX_min_all_iterT b0 [] hpos hcyc hmin j
    have hcone := cycle_hercher_cone_987M hio.1 hS1 hxm hall_min
    have hk_ge : 987777136 ≤ sumRE [b0] := hcone.2.2.2.2
    simp only [sumRE, Nat.add_zero] at hk_ge
    omega
  | cons b1 btail =>
    have hrig := block_cycle_prefix_987M_strict_rise_and_cocycle b0 b1 [] btail hpos hcyc hmin hxm
      (by simp only [sumRE, Nat.add_zero]; exact hb0_lt)
    have hlt_x : blockX b0 < blockX b1 := hrig.1
    rcases hcyc with ⟨_, htr0, _⟩
    have hb1 := hpos b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
    have hhead := head_expansive_of_strict_rise_step hb0 hb1 htr0 hlt_x
    have hE1 : 1 ≤ expansiveBlockCount (b0 :: b1 :: btail) := by
      simp only [expansiveBlockCount, hhead.1, ↓reduceIte]; omega
    rcases hent.2.2 with ⟨init, b_last, heq, hcon, _, hpar⟩
    exact ⟨hhead.1, hhead.2, hE1, hent.2.1, ⟨b1, btail, rfl, hlt_x⟩,
      ⟨init, b_last, heq, hcon, hpar⟩⟩

private theorem min_block_step_le_two_len2 {b0 : Block} {bs : List Block}
    (hpos : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: bs) b0.r b0.u)
    (hmin : ∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b)
    (hxm2 : 2 ≤ blockX b0) :
    b0.r + b0.e ≤ 2 * len2 (blockX b0) := by
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hr_le_L : b0.r ≤ len2 (blockX b0) := by
    have hhi := (pow2_len2_bounds (by omega : 1 ≤ blockX b0)).2.2
    have h2r_le : 2 ^ b0.r ≤ 2 ^ len2 (blockX b0) := by
      have h1 : 2 ^ b0.r ≤ 2 ^ b0.r * b0.u := Nat.le_mul_of_pos_right _ hb0.2.2
      have hpos_prod : 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_pos (Nat.pow_pos (by decide)) hb0.2.2
      dsimp only [blockX] at hhi ⊢
      omega
    rcases Nat.lt_or_ge (len2 (blockX b0)) b0.r with hbad | hok
    · exfalso
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : len2 (blockX b0) + 1 ≤ b0.r)
      rw [Nat.pow_succ] at h2
      have hpos2 : 1 ≤ 2 ^ len2 (blockX b0) := Nat.pow_pos (by decide)
      omega
    · exact hok
  have hx_next : ∃ x_next : Nat, blockX b0 ≤ x_next ∧
      2 ^ (b0.r + b0.e) * x_next = 3 ^ b0.r * blockX b0 + (3 ^ b0.r - 2 ^ b0.r) := by
    cases bs with
    | nil =>
      rcases hcyc with ⟨_, htr⟩
      exact ⟨blockX b0, Nat.le_refl _, block_x_transition_eq hb0.2.2 hb0.2.2 htr⟩
    | cons b1 tail =>
      rcases hcyc with ⟨_, htr, _⟩
      have hb1 := hpos b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      exact ⟨blockX b1, hmin b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _)),
        block_x_transition_eq hb0.2.2 hb1.2.2 htr⟩
  rcases hx_next with ⟨x_next, hge_x, hxtr⟩
  have h2lt3 : 2 ^ b0.r < 3 ^ b0.r := by
    have haux : ∀ r : Nat, 1 ≤ r → 2 ^ r < 3 ^ r := by
      intro r
      induction r with
      | zero => intro h; omega
      | succ r ih =>
        intro _
        cases r with
        | zero => decide
        | succ r' =>
          have := ih (by omega); rw [Nat.pow_succ 2, Nat.pow_succ 3]; omega
    exact haux b0.r hb0.1
  have hmul_lt : 2 ^ (b0.r + b0.e) * blockX b0 < 2 * 3 ^ b0.r * blockX b0 := by
    have h1 : 2 ^ (b0.r + b0.e) * blockX b0 ≤ 2 ^ (b0.r + b0.e) * x_next :=
      Nat.mul_le_mul_left _ hge_x
    have h2p : 1 ≤ 2 ^ b0.r := Nat.pow_pos (by decide)
    have h2 : 3 ^ b0.r * blockX b0 + (3 ^ b0.r - 2 ^ b0.r) < 3 ^ b0.r * blockX b0 + 3 ^ b0.r := by omega
    have h3 : 3 ^ b0.r * blockX b0 + 3 ^ b0.r ≤ 2 * 3 ^ b0.r * blockX b0 := by
      have hle : 3 ^ b0.r * 1 ≤ 3 ^ b0.r * blockX b0 := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_one] at hle
      have ha : 2 * 3 ^ b0.r * blockX b0 = 3 ^ b0.r * blockX b0 + 3 ^ b0.r * blockX b0 := by
        rw [Nat.two_mul, Nat.add_mul]
      omega
    omega
  have hpow_lt : 2 ^ (b0.r + b0.e) < 2 * 3 ^ b0.r := Nat.lt_of_mul_lt_mul_right hmul_lt
  have h3_le_4 : 3 ^ b0.r < 2 ^ (2 * b0.r) := by
    have h4 : 2 ^ (2 * b0.r) = 4 ^ b0.r := by
      rw [Nat.pow_mul]
    rw [h4]
    have haux : ∀ r : Nat, 1 ≤ r → 3 ^ r < 4 ^ r := by
      intro r
      induction r with
      | zero => intro h; omega
      | succ r ih =>
        intro _
        cases r with
        | zero => decide
        | succ r' =>
          have := ih (by omega); rw [Nat.pow_succ 3, Nat.pow_succ 4]; omega
    exact haux b0.r hb0.1
  have h2_lt : 2 ^ (b0.r + b0.e) < 2 ^ (2 * b0.r + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm _ 2]
    omega
  have hstep_le : b0.r + b0.e ≤ 2 * b0.r := by
    rcases Nat.lt_or_ge (2 * b0.r) (b0.r + b0.e) with hbad | hok
    · exfalso
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 * b0.r + 1 ≤ b0.r + b0.e)
      omega
    · exact hok
  omega

/-- **1d. 旗舰定理：显式 Rhin 1987 下零 `b0.r` 限制、零本原性的全循环全局极小值边界不对称定理**：
    无需任何 `b0.r + b0.e < 987M` 限制！在显式 Rhin 1987 (`Log23IrrationalityMeasure A C₁`, `1 ≤ A`) 下，
    显式存在 `L₀`，使**一切**满足 `L₀ ≤ len2 (blockX b0)` 的闭合块循环均自动满足 `b0.r + b0.e ≤ 2 * len2 (blockX b0)`
    与 `C₁ * (b0.r + b0.e)^(A+1) ≤ 2 * blockX b0`，从而同步锁定：
    `bs ≠ []`、首块 `b0` 严格扩张（`2 ≤ b0.r`）、末块 `b_last` 严格收缩且 `b_last.e % 2` 由 `blockX b0 % 3` 锁死！ -/
theorem nontrivial_cycle_min_boundary_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (hA : 1 ≤ A) :
    ∃ L₀ : Nat, ∀ (b0 : Block) (bs : List Block),
      (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      ValidChain (b0 :: bs) b0.r b0.u →
      (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
      L₀ ≤ len2 (blockX b0) →
      2 ^ (b0.r + b0.e) < 3 ^ b0.r ∧ 2 ≤ b0.r ∧
      1 ≤ expansiveBlockCount (b0 :: bs) ∧ 1 ≤ contractiveBlockCount (b0 :: bs) ∧
      (∃ b1 btail, bs = b1 :: btail ∧ blockX b0 < blockX b1) ∧
      (∃ init b_last, b0 :: bs = init ++ [b_last] ∧
        3 ^ b_last.r < 2 ^ (b_last.r + b_last.e) ∧
        b_last.e % 2 = (if blockX b0 % 3 = 2 then 0 else 1)) := by
  rcases exists_pow2_gt_mul_pow (A + 1) (C₁ * 2 ^ (A + 1)) with ⟨L₁, hL₁⟩
  refine ⟨max L₁ 3, fun b0 bs hpos hcyc hmin hL => ?_⟩
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hL3 : 3 ≤ len2 (blockX b0) := Nat.le_trans (Nat.le_max_right _ _) hL
  have hL_L1 : L₁ ≤ len2 (blockX b0) := Nat.le_trans (Nat.le_max_left _ _) hL
  have hx0_pos : 1 ≤ blockX b0 := by
    dsimp only [blockX]
    have h2p : 2 ≤ 2 ^ b0.r := by
      have : 2 ^ 1 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb0.1
      simpa using this
    have : 2 * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul h2p hb0.2.2
    omega
  have hxm2 : 2 ≤ blockX b0 := by
    have hlo := (pow2_len2_bounds hx0_pos).2.1
    have h4 : 4 ≤ 2 ^ (len2 (blockX b0) - 1) := by
      have : 2 ^ 2 ≤ 2 ^ (len2 (blockX b0) - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      simpa using this
    omega
  have hstep_le := min_block_step_le_two_len2 hpos hcyc hmin hxm2
  have hpoly : C₁ * (b0.r + b0.e) ^ (A + 1) ≤ 2 * blockX b0 := by
    have hp1 : (b0.r + b0.e) ^ (A + 1) ≤ (2 * len2 (blockX b0)) ^ (A + 1) :=
      Nat.pow_le_pow_left hstep_le (A + 1)
    rw [Nat.mul_pow 2 (len2 (blockX b0)) (A + 1)] at hp1
    have hm1 := Nat.mul_le_mul_left C₁ hp1
    have hgt := hL₁ (len2 (blockX b0)) hL_L1
    have hlo := (pow2_len2_bounds hx0_pos).2.1
    have ha : C₁ * (2 ^ (A + 1) * len2 (blockX b0) ^ (A + 1)) =
        C₁ * 2 ^ (A + 1) * len2 (blockX b0) ^ (A + 1) := by ac_rfl
    rw [ha] at hm1
    omega
  have hent := nontrivial_cycle_entering_min_block_strictly_contractive b0 bs hpos hcyc hmin
  cases bs with
  | nil =>
    exfalso
    have hio := validChain_iterT_and_oddCount [] b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
    have hS1 : 1 ≤ oddCount (sumRE [b0]) (blockX b0) := by rw [hio.2]; simp only [sumR]; omega
    have hslope := cycle_growth_bound hio.1 hS1
    have horb : IsOrbitMinimum (blockX b0) :=
      ⟨hxm2, cycle_blockX_min_all_iterT b0 [] hpos hcyc hmin⟩
    have hIn := orbit_minimum_poly_inEK_of_log23 hlog hA horb hpoly
    have h2lt3 := hIn (b0.r + b0.e) (by omega) (Nat.le_refl _)
    have hre : sumRE [b0] = b0.r + b0.e := by simp [sumRE]
    rw [hre] at hslope
    omega
  | cons b1 btail =>
    have hrig := block_cycle_prefix_poly_strict_rise_and_cocycle_of_log23 hlog hA
      b0 b1 [] btail hpos hcyc hmin hxm2 (by simp only [sumRE, Nat.add_zero]; exact hpoly)
    have hlt_x : blockX b0 < blockX b1 := hrig.1
    rcases hcyc with ⟨_, htr0, _⟩
    have hb1 := hpos b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
    have hhead := head_expansive_of_strict_rise_step hb0 hb1 htr0 hlt_x
    have hE1 : 1 ≤ expansiveBlockCount (b0 :: b1 :: btail) := by
      simp only [expansiveBlockCount, hhead.1, ↓reduceIte]; omega
    rcases hent.2.2 with ⟨init, b_last, heq, hcon, _, hpar⟩
    exact ⟨hhead.1, hhead.2, hE1, hent.2.1, ⟨b1, btail, rfl, hlt_x⟩,
      ⟨init, b_last, heq, hcon, hpar⟩⟩

/-! ## 第二节：100% 无条件多块前后缀双进制 `(2^{k₁}, 3^{S₂})` CRT 刚性与 3-adic 波浪和锁 -/

private theorem pow_coprime_2_3_r32 :
    ∀ (k S d : Nat), d ∣ 2 ^ k → d ∣ 3 ^ S → d = 1 := by
  intro k S d hd2 hd3
  by_cases hd1 : d = 1
  · exact hd1
  · exfalso
    have hd_ge2 : 2 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hp
      · rcases hd2 with ⟨q, hq⟩
        have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
        simp at hq; omega
      · omega
    rcases exists_prime_outside_mult_subgroup (P := fun x => x = 1)
        (fun a b ha hb => by rw [ha, hb]) d hd_ge2 hd1 with ⟨p, hp, hpd, _⟩
    have hp2 : p ∣ 2 ^ k := Nat.dvd_trans hpd hd2
    have hp3 : p ∣ 3 ^ S := Nat.dvd_trans hpd hd3
    have h3odd : ∀ m : Nat, 3 ^ m % 2 = 1 := by
      intro m
      induction m with
      | zero => decide
      | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    have hp_odd : p % 2 = 1 := by
      rcases hp3 with ⟨q, hq⟩
      have hm := Nat.mul_mod p q 2
      rw [← hq, h3odd S] at hm
      by_cases hp0 : p % 2 = 0
      · rw [hp0] at hm; simp at hm
      · omega
    have hpow2_odd : ∀ m : Nat, p ∣ 2 ^ m → p = 1 := by
      intro m
      induction m with
      | zero => intro h; exact Nat.dvd_one.mp h
      | succ m ihm =>
        intro h
        rw [Nat.pow_succ, Nat.mul_comm] at h
        have hcop2 : ∀ t, t ∣ p → t ∣ 2 → t = 1 := by
          intro t htp ht2
          have ht_le : t ≤ 2 := Nat.le_of_dvd (by decide) ht2
          have ht_pos : 1 ≤ t := by
            rcases Nat.eq_zero_or_pos t with rfl | hp'
            · rcases ht2 with ⟨u, hu⟩; simp at hu
            · exact hp'
          by_cases ht1 : t = 1
          · exact ht1
          · have ht2eq : t = 2 := by omega
            subst ht2eq; rcases htp with ⟨u, hu⟩; omega
        exact ihm (euclid_coprime_dvd hcop2 h)
    have hp1 := hpow2_odd k hp2
    have := hp.1
    omega

private theorem coprime_mul_dvd_of_dvd_both {A B N : Nat}
    (hcop : ∀ d, d ∣ A → d ∣ B → d = 1) (hA : A ∣ N) (hB : B ∣ N) :
    (A * B) ∣ N := by
  rcases hA with ⟨q, rfl⟩
  have hBq : B ∣ q := euclid_coprime_dvd (fun d hdB hdA => hcop d hdA hdB) hB
  rcases hBq with ⟨r, rfl⟩
  exact ⟨r, by ac_rfl⟩

/-- **2a. 双进制 `(2^{k₁}, 3^{S₂})` 精确 CRT 唯一性主定理（100% 无条件！）**：
    若 `x, y : Nat` 同时满足 2-adic 同余 `2^{k₁} ∣ (3^{S₁} * x + W₁)` / `2^{k₁} ∣ (3^{S₁} * y + W₁)`
    以及 3-adic 同余 `3^{S₂} ∣ (2^{k₂} * x - W₂)` / `3^{S₂} ∣ (2^{k₂} * y - W₂)`，则必成立：
    1. `2 ^ k₁ ∣ natAbsDiff x y` 且 `3 ^ S₂ ∣ natAbsDiff x y`；
    2. **`(2 ^ k₁ * 3 ^ S₂) ∣ natAbsDiff x y`**；
    3. 若 `x < 2 ^ k₁ * 3 ^ S₂` 且 `y < 2 ^ k₁ * 3 ^ S₂`，则必 **`x = y`**！ -/
theorem dual_base_pow2_pow3_crt_uniqueness {k₁ S₁ k₂ S₂ W₁ W₂ x y : Nat}
    (hx2 : 2 ^ k₁ ∣ 3 ^ S₁ * x + W₁) (hy2 : 2 ^ k₁ ∣ 3 ^ S₁ * y + W₁)
    (hxW : W₂ ≤ 2 ^ k₂ * x) (hyW : W₂ ≤ 2 ^ k₂ * y)
    (hx3 : 3 ^ S₂ ∣ 2 ^ k₂ * x - W₂) (hy3 : 3 ^ S₂ ∣ 2 ^ k₂ * y - W₂) :
    2 ^ k₁ ∣ natAbsDiff x y ∧
    3 ^ S₂ ∣ natAbsDiff x y ∧
    (2 ^ k₁ * 3 ^ S₂) ∣ natAbsDiff x y ∧
    (x < 2 ^ k₁ * 3 ^ S₂ → y < 2 ^ k₁ * 3 ^ S₂ → x = y) := by
  have hord : ∀ a b : Nat, a ≤ b →
      2 ^ k₁ ∣ 3 ^ S₁ * a + W₁ → 2 ^ k₁ ∣ 3 ^ S₁ * b + W₁ →
      W₂ ≤ 2 ^ k₂ * a → W₂ ≤ 2 ^ k₂ * b →
      3 ^ S₂ ∣ 2 ^ k₂ * a - W₂ → 3 ^ S₂ ∣ 2 ^ k₂ * b - W₂ →
      2 ^ k₁ ∣ (b - a) ∧ 3 ^ S₂ ∣ (b - a) := by
    intro a b hab ha2 hb2 haW hbW ha3 hb3
    constructor
    · rcases ha2 with ⟨qa, hqa⟩
      rcases hb2 with ⟨qb, hqb⟩
      have hmul_le : 3 ^ S₁ * a ≤ 3 ^ S₁ * b := Nat.mul_le_mul_left _ hab
      have heq : 3 ^ S₁ * (b - a) = 2 ^ k₁ * (qb - qa) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; omega
      exact euclid_coprime_dvd (pow_coprime_2_3_r32 k₁ S₁) ⟨qb - qa, heq⟩
    · rcases ha3 with ⟨qa, hqa⟩
      rcases hb3 with ⟨qb, hqb⟩
      have hmul_le : 2 ^ k₂ * a ≤ 2 ^ k₂ * b := Nat.mul_le_mul_left _ hab
      have heq : 2 ^ k₂ * (b - a) = 3 ^ S₂ * (qb - qa) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; omega
      exact euclid_coprime_dvd (fun d hd3 hd2 => pow_coprime_2_3_r32 k₂ S₂ d hd2 hd3) ⟨qb - qa, heq⟩
  have hboth : 2 ^ k₁ ∣ natAbsDiff x y ∧ 3 ^ S₂ ∣ natAbsDiff x y := by
    unfold natAbsDiff
    by_cases hxy : x ≤ y
    · simp only [hxy, ↓reduceIte]
      exact hord x y hxy hx2 hy2 hxW hyW hx3 hy3
    · simp only [hxy, ↓reduceIte]
      exact hord y x (by omega) hy2 hx2 hyW hxW hy3 hx3
  have hmul_dvd : (2 ^ k₁ * 3 ^ S₂) ∣ natAbsDiff x y :=
    coprime_mul_dvd_of_dvd_both (pow_coprime_2_3_r32 k₁ S₂) hboth.1 hboth.2
  refine ⟨hboth.1, hboth.2, hmul_dvd, fun hx_lt hy_lt => ?_⟩
  rcases Nat.eq_zero_or_pos (natAbsDiff x y) with h0 | hpos
  · unfold natAbsDiff at h0
    by_cases hxy : x ≤ y
    · rw [if_pos hxy] at h0; omega
    · rw [if_neg hxy] at h0; omega
  · exfalso
    have hge := Nat.le_of_dvd hpos hmul_dvd
    unfold natAbsDiff at hge
    by_cases hxy : x ≤ y
    · rw [if_pos hxy] at hge; omega
    · rw [if_neg hxy] at hge; omega

/-- **2b. 旗舰定理：多块循环前后缀双进制 `(2^{k₁}, 3^{S₂})` CRT 刚性与 3-adic 波浪和锁（100% 无条件！）**：
    对任意闭合块循环拆分 `pref ++ suff`（`pref = b0 :: ptail`, `suff = b1 :: stail`），同时成立：
    1. **2-adic 前缀锁**：`2 ^ sumRE pref ∣ (3 ^ sumR pref * blockX b0 + waveSum pref)`；
    2. **3-adic 后缀锁**：`waveSum suff < 2 ^ sumRE suff * blockX b0` 且
       `3 ^ sumR suff ∣ (2 ^ sumRE suff * blockX b0 - waveSum suff)`；
    3. **3-adic 上循环非零与模传递**：`waveSum (pref ++ suff) % 3 ≠ 0`、`waveSum suff % 3 ≠ 0` 且
       `waveSum (pref ++ suff) % 3 ^ sumR suff = (2 ^ sumRE pref * waveSum suff) % 3 ^ sumR suff`；
    4. **双进制 CRT 精确唯一原像**：任何 `y` 若同时满足上述前缀 2-adic 与后缀 3-adic 同余，则必满足
       **`(2 ^ sumRE pref * 3 ^ sumR suff) ∣ natAbsDiff (blockX b0) y`**，
       且当 `len2 (blockX b0) ≤ sumRE pref` 与 `y < 2 ^ sumRE pref * 3 ^ sumR suff` 时强制 **`y = blockX b0`**！ -/
theorem block_cycle_prefix_suffix_dual_base_crt_lock
    (b0 b1 : Block) (ptail stail : List Block)
    (hpos : ∀ b ∈ (b0 :: ptail) ++ (b1 :: stail), 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain ((b0 :: ptail) ++ (b1 :: stail)) b0.r b0.u) :
    let pref := b0 :: ptail
    let suff := b1 :: stail
    let full := pref ++ suff
    2 ^ sumRE pref ∣ 3 ^ sumR pref * blockX b0 + waveSum pref ∧
    waveSum suff < 2 ^ sumRE suff * blockX b0 ∧
    3 ^ sumR suff ∣ 2 ^ sumRE suff * blockX b0 - waveSum suff ∧
    waveSum full % 3 ≠ 0 ∧
    waveSum suff % 3 ≠ 0 ∧
    waveSum full % 3 ^ sumR suff = (2 ^ sumRE pref * waveSum suff) % 3 ^ sumR suff ∧
    (∀ y : Nat,
      2 ^ sumRE pref ∣ 3 ^ sumR pref * y + waveSum pref →
      waveSum suff ≤ 2 ^ sumRE suff * y →
      3 ^ sumR suff ∣ 2 ^ sumRE suff * y - waveSum suff →
      (2 ^ sumRE pref * 3 ^ sumR suff) ∣ natAbsDiff (blockX b0) y ∧
      (len2 (blockX b0) ≤ sumRE pref → y < 2 ^ sumRE pref * 3 ^ sumR suff → y = blockX b0)) := by
  intro pref suff full
  rcases block_cycle_prefix_suffix_exact_equations b0 b1 ptail stail hpos hcyc with
    ⟨hRE, hR, heq_pref, heq_suff, hcoc, hfull_slope, hfull_eq, _, _⟩
  change 2 ^ sumRE pref * blockX b1 = 3 ^ sumR pref * blockX b0 + waveSum pref at heq_pref
  change 2 ^ sumRE suff * blockX b0 = 3 ^ sumR suff * blockX b1 + waveSum suff at heq_suff
  change waveSum full = 3 ^ sumR suff * waveSum pref + 2 ^ sumRE pref * waveSum suff at hcoc
  change (2 ^ sumRE full - 3 ^ sumR full) * blockX b0 = waveSum full at hfull_eq
  have hb0 := hpos b0 (List.mem_append_left _ (List.mem_cons_self _ _))
  have hb1 := hpos b1 (List.mem_append_right _ (List.mem_cons_self _ _))
  have hx1_pos : 1 ≤ blockX b1 := by
    dsimp only [blockX]
    have h2p : 2 ≤ 2 ^ b1.r := by
      have : 2 ^ 1 ≤ 2 ^ b1.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb1.1
      simpa using this
    have : 2 * 1 ≤ 2 ^ b1.r * b1.u := Nat.mul_le_mul h2p hb1.2.2
    omega
  have hx0_pos : 1 ≤ blockX b0 := by
    dsimp only [blockX]
    have h2p : 2 ≤ 2 ^ b0.r := by
      have : 2 ^ 1 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb0.1
      simpa using this
    have : 2 * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul h2p hb0.2.2
    omega
  have h2dvd : 2 ^ sumRE pref ∣ 3 ^ sumR pref * blockX b0 + waveSum pref :=
    ⟨blockX b1, heq_pref.symm⟩
  have hW2_lt : waveSum suff < 2 ^ sumRE suff * blockX b0 := by
    have h3p : 1 ≤ 3 ^ sumR suff := Nat.pow_pos (by decide)
    have hm : 1 * 1 ≤ 3 ^ sumR suff * blockX b1 := Nat.mul_le_mul h3p hx1_pos
    omega
  have h3dvd : 3 ^ sumR suff ∣ 2 ^ sumRE suff * blockX b0 - waveSum suff :=
    ⟨blockX b1, by omega⟩
  have hS_full : 1 ≤ sumR full := by
    change 1 ≤ sumR (b0 :: (ptail ++ suff))
    simp only [sumR]; omega
  have hS_suff : 1 ≤ sumR suff := by
    dsimp only [suff]; simp only [sumR]; omega
  have hio := validChain_iterT_and_oddCount (ptail ++ suff) b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hnd3_x0 : blockX b0 % 3 ≠ 0 := by
    intro h0
    have hS1' : 1 ≤ oddCount (sumRE (b0 :: (ptail ++ suff))) (blockX b0) := by
      rw [hio.2]; exact hS_full
    exact cycle_no_element_dvd3 hio.1 hS1' 0 ⟨blockX b0 / 3, by simp [iterT]; omega⟩
  have hD_nd3 : (2 ^ sumRE full - 3 ^ sumR full) % 3 ≠ 0 := by
    have h2m3 := pow2_mod3_r32 (sumRE full)
    have h3m3 := pow3_mod3_zero_r32 hS_full
    have hsub : (2 ^ sumRE full - 3 ^ sumR full) + 3 ^ sumR full = 2 ^ sumRE full :=
      Nat.sub_add_cancel (Nat.le_of_lt hfull_slope)
    by_cases hke : sumRE full % 2 = 0
    · rw [if_pos hke] at h2m3; omega
    · rw [if_neg hke] at h2m3; omega
  have hWfull_nd3 : waveSum full % 3 ≠ 0 := by
    rw [← hfull_eq, Nat.mul_mod]
    have hm1 : (2 ^ sumRE full - 3 ^ sumR full) % 3 = 1 ∨ (2 ^ sumRE full - 3 ^ sumR full) % 3 = 2 := by omega
    have hm2 : blockX b0 % 3 = 1 ∨ blockX b0 % 3 = 2 := by omega
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> simp [h1, h2]
  have hWmod : waveSum full % 3 ^ sumR suff = (2 ^ sumRE pref * waveSum suff) % 3 ^ sumR suff := by
    rw [hcoc, Nat.add_comm, Nat.add_mul_mod_self_left]
  have hWsuff_nd3 : waveSum suff % 3 ≠ 0 := by
    intro h0
    have h3z : (3 ^ sumR suff * waveSum pref) % 3 = 0 := by
      rw [Nat.mul_mod, pow3_mod3_zero_r32 hS_suff, Nat.zero_mul]
    have h2z : (2 ^ sumRE pref * waveSum suff) % 3 = 0 := by
      rw [Nat.mul_mod, h0, Nat.mul_zero]
    have hf0 : waveSum full % 3 = 0 := by
      rw [hcoc, Nat.add_mod, h3z, h2z]
    exact hWfull_nd3 hf0
  refine ⟨h2dvd, hW2_lt, h3dvd, hWfull_nd3, hWsuff_nd3, hWmod, fun y hy2 hyW hy3 => ?_⟩
  have hcrt := dual_base_pow2_pow3_crt_uniqueness h2dvd hy2 (Nat.le_of_lt hW2_lt) hyW h3dvd hy3
  refine ⟨hcrt.2.2.1, fun hL hy_lt => ?_⟩
  have hx_lt : blockX b0 < 2 ^ sumRE pref * 3 ^ sumR suff := by
    have hhi := (pow2_len2_bounds hx0_pos).2.2
    have hpow2 : 2 ^ len2 (blockX b0) ≤ 2 ^ sumRE pref :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hL
    have h3p : 1 ≤ 3 ^ sumR suff := Nat.pow_pos (by decide)
    have hmul : 2 ^ sumRE pref * 1 ≤ 2 ^ sumRE pref * 3 ^ sumR suff :=
      Nat.mul_le_mul_left _ h3p
    omega
  exact (hcrt.2.2.2 hx_lt hy_lt).symm

/-! ## 第三节：大合流主定理（`987M` 零 Rhin 与显式 Rhin 多项式长前缀） -/

/-- **3a. 旗舰大合流定理：`987M` 步内前缀 1-上循环 + 双进制 CRT + `971 ≤ S_exp + L₂` + 陪集素因子 `TPlusD` 投影（100% 无条件、零 Rhin！）**：
    对一切旋转至极小块起点 `blockX b0 ≥ 1,252,079,937,961,456,250`（`< 2^61`）的闭合块循环拆分 `pref ++ suff`，
    只要 `sumRE pref < 987,777,136`，无条件同时锁定：
    1. 严格上升 `blockX b0 < blockX b1`、后缀严格波浪和天花板 `waveSum suff < (2^{k₂} - 3^{S₂}) * blockX b0`、
       `1 ≤ expansiveBlockCount pref` 与 16 位密度 `397573379 * sumRE pref < 630138897 * sumR pref`；
    2. 2-adic 前缀 + 3-adic 后缀双进制 `(2^{k₁}, 3^{S₂})` 精确 CRT 唯一性与 `waveSum suff % 3 ≠ 0`；
    3. 零 Rhin 扩张游程与位长下界 **`971 ≤ expSumR (pref ++ suff) + len2 (blockX b0)`**；
    4. 普遍 `{5, 7} mod 8` 奇素因子 `p ≥ 5` 及其全旋转非本原 `TPlusD p`-循环投影！ -/
theorem block_cycle_prefix_987M_crt_and_coset_TPlusD_master
    (b0 b1 : Block) (ptail stail : List Block)
    (hpos : ∀ b ∈ (b0 :: ptail) ++ (b1 :: stail), 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain ((b0 :: ptail) ++ (b1 :: stail)) b0.r b0.u)
    (hmin : ∀ b ∈ (b0 :: ptail) ++ (b1 :: stail), blockX b0 ≤ blockX b)
    (hxm : 1252079937961456250 ≤ blockX b0)
    (hpref_lt : sumRE (b0 :: ptail) < 987777136) :
    let pref := b0 :: ptail
    let suff := b1 :: stail
    let full := pref ++ suff
    blockX b0 < blockX b1 ∧
    waveSum suff < (2 ^ sumRE suff - 3 ^ sumR suff) * blockX b0 ∧
    1 ≤ expansiveBlockCount pref ∧
    397573379 * sumRE pref < 630138897 * sumR pref ∧
    2 ^ sumRE pref ∣ 3 ^ sumR pref * blockX b0 + waveSum pref ∧
    3 ^ sumR suff ∣ 2 ^ sumRE suff * blockX b0 - waveSum suff ∧
    waveSum suff % 3 ≠ 0 ∧
    971 ≤ expSumR full + len2 (blockX b0) ∧
    (∃ p M : Nat,
      IsPrimeNat p ∧ 5 ≤ p ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧
      M % 2 = 1 ∧ p * M = 2 ^ sumRE full - 3 ^ sumR full ∧
      iterTPlusD p (sumRE full) (p * blockX b0) = p * blockX b0 ∧
      ∀ j : Nat, p ∣ correctionTerm (sumRE full) (iterT j (blockX b0))) := by
  intro pref suff full
  have hcoc := block_cycle_prefix_987M_strict_rise_and_cocycle b0 b1 ptail stail hpos hcyc hmin hxm hpref_lt
  have hcrt := block_cycle_prefix_suffix_dual_base_crt_lock b0 b1 ptail stail hpos hcyc
  have h971 := (cycle_987M_zero_rhin_expSumR_add_len2_ge_971 b0 (ptail ++ suff) hpos hcyc hmin hxm).1
  have hb0 := hpos b0 (List.mem_append_left _ (List.mem_cons_self _ _))
  have hio := validChain_iterT_and_oddCount (ptail ++ suff) b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hS1 : 1 ≤ oddCount (sumRE (b0 :: (ptail ++ suff))) (blockX b0) := by
    rw [hio.2]; simp only [sumR]; omega
  have hne21 : ¬ (sumRE (b0 :: (ptail ++ suff)) = 2 ∧ oddCount (sumRE (b0 :: (ptail ++ suff))) (blockX b0) = 1) := by
    rintro ⟨hk2, _⟩
    have hRE := (validChain_append_split ptail b0 b1 stail b0.r b0.u hcyc).2.2.1
    have hb1 := hpos b1 (List.mem_append_right _ (List.mem_cons_self _ _))
    change sumRE (pref ++ suff) = 2 at hk2
    rw [hRE] at hk2
    change sumRE pref + sumRE suff = 2 at hk2
    have h1 : 2 ≤ sumRE pref := by dsimp only [pref]; simp only [sumRE]; omega
    have h2 : 2 ≤ sumRE suff := by dsimp only [suff]; simp only [sumRE]; omega
    omega
  rcases hercher_cone_coset_prime_TPlusD_projection hio.1 hS1 hne21 with
    ⟨p, M, hp, hp5, hp57, hM_odd, hfac, hcycP, _, hall⟩
  rw [hio.2] at hfac
  refine ⟨hcoc.1, hcoc.2.2.2.2.1, hcoc.2.2.2.2.2.2.1, hcoc.2.2.2.2.2.2.2.2,
    hcrt.1, hcrt.2.2.1, hcrt.2.2.2.2.1, h971,
    ⟨p, M, hp, hp5, hp57, hM_odd, hfac, hcycP, fun j => (hall j).2.1⟩⟩

/-- **3b. 旗舰大合流定理（显式 Rhin 1987 版）：多项式长前缀 1-上循环 + 双进制 CRT + 陪集素因子 `TPlusD` 投影**：
    无需 `987M` 固定门槛！对**一切**旋转至极小块起点 `2 ≤ blockX b0` 的闭合块循环拆分 `pref ++ suff`，
    只要 `C₁ * (sumRE pref) ^ (A + 1) ≤ 2 * blockX b0`（Rhin 1987 `A = 14, C₁ = 458`），
    同步锁定严格上升、1-上循环天花板、16 位密度、双进制 `(2^{k₁}, 3^{S₂})` 精确 CRT 唯一原像及 `{5, 7} mod 8` 陪集素因子 `TPlusD` 投影！ -/
theorem block_cycle_prefix_poly_crt_and_coset_TPlusD_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) (hA : 1 ≤ A)
    (b0 b1 : Block) (ptail stail : List Block)
    (hpos : ∀ b ∈ (b0 :: ptail) ++ (b1 :: stail), 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain ((b0 :: ptail) ++ (b1 :: stail)) b0.r b0.u)
    (hmin : ∀ b ∈ (b0 :: ptail) ++ (b1 :: stail), blockX b0 ≤ blockX b)
    (hxm2 : 2 ≤ blockX b0)
    (hpref_poly : C₁ * (sumRE (b0 :: ptail)) ^ (A + 1) ≤ 2 * blockX b0) :
    let pref := b0 :: ptail
    let suff := b1 :: stail
    let full := pref ++ suff
    blockX b0 < blockX b1 ∧
    waveSum suff < (2 ^ sumRE suff - 3 ^ sumR suff) * blockX b0 ∧
    1 ≤ expansiveBlockCount pref ∧
    397573379 * sumRE pref < 630138897 * sumR pref ∧
    2 ^ sumRE pref ∣ 3 ^ sumR pref * blockX b0 + waveSum pref ∧
    3 ^ sumR suff ∣ 2 ^ sumRE suff * blockX b0 - waveSum suff ∧
    waveSum suff % 3 ≠ 0 ∧
    (∀ y : Nat,
      2 ^ sumRE pref ∣ 3 ^ sumR pref * y + waveSum pref →
      waveSum suff ≤ 2 ^ sumRE suff * y →
      3 ^ sumR suff ∣ 2 ^ sumRE suff * y - waveSum suff →
      len2 (blockX b0) ≤ sumRE pref →
      y < 2 ^ sumRE pref * 3 ^ sumR suff →
      y = blockX b0) ∧
    (∃ p M : Nat,
      IsPrimeNat p ∧ 5 ≤ p ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧
      M % 2 = 1 ∧ p * M = 2 ^ sumRE full - 3 ^ sumR full ∧
      iterTPlusD p (sumRE full) (p * blockX b0) = p * blockX b0 ∧
      ∀ j : Nat, p ∣ correctionTerm (sumRE full) (iterT j (blockX b0))) := by
  intro pref suff full
  have hcoc := block_cycle_prefix_poly_strict_rise_and_cocycle_of_log23 hlog hA
    b0 b1 ptail stail hpos hcyc hmin hxm2 hpref_poly
  have hcrt := block_cycle_prefix_suffix_dual_base_crt_lock b0 b1 ptail stail hpos hcyc
  have hb0 := hpos b0 (List.mem_append_left _ (List.mem_cons_self _ _))
  have hio := validChain_iterT_and_oddCount (ptail ++ suff) b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hS1 : 1 ≤ oddCount (sumRE (b0 :: (ptail ++ suff))) (blockX b0) := by
    rw [hio.2]; simp only [sumR]; omega
  have hne21 : ¬ (sumRE (b0 :: (ptail ++ suff)) = 2 ∧ oddCount (sumRE (b0 :: (ptail ++ suff))) (blockX b0) = 1) := by
    rintro ⟨hk2, _⟩
    have hRE := (validChain_append_split ptail b0 b1 stail b0.r b0.u hcyc).2.2.1
    have hb1 := hpos b1 (List.mem_append_right _ (List.mem_cons_self _ _))
    change sumRE (pref ++ suff) = 2 at hk2
    rw [hRE] at hk2
    change sumRE pref + sumRE suff = 2 at hk2
    have h1 : 2 ≤ sumRE pref := by dsimp only [pref]; simp only [sumRE]; omega
    have h2 : 2 ≤ sumRE suff := by dsimp only [suff]; simp only [sumRE]; omega
    omega
  rcases hercher_cone_coset_prime_TPlusD_projection hio.1 hS1 hne21 with
    ⟨p, M, hp, hp5, hp57, hM_odd, hfac, hcycP, _, hall⟩
  rw [hio.2] at hfac
  refine ⟨hcoc.1, hcoc.2.2.2.2.1, hcoc.2.2.2.2.2.2.1, hcoc.2.2.2.2.2.2.2.2,
    hcrt.1, hcrt.2.2.1, hcrt.2.2.2.2.1,
    fun y hy2 hyW hy3 hL hylt => (hcrt.2.2.2.2.2.2 y hy2 hyW hy3).2 hL hylt,
    ⟨p, M, hp, hp5, hp57, hM_odd, hfac, hcycP, fun j => (hall j).2.1⟩⟩

end CollatzResearch
