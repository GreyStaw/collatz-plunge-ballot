import CollatzResearch.EliahouTightFareyAndBillionStepExclusion
import CollatzResearch.Mod27PotentialsAndMod16CrossBaseMaster

/-!
# Round 29（半壁 I + 半壁 II 大统一 — 模块 41）：多块反常上升段（P4）、Hercher–Eliahou 幺模正整锥分解（P2）、发散尾极小值近十亿步 `InEK` 强迫与零 `k` 纯 `S` 循环下界

本模块完全在纯 Lean 4 内核（仅依赖 `Init`，零 Mathlib、零 `sorry`、零 `native_decide`、零穷举）中，
**100% 无条件（零 Rhin/Baker、零 `PolyMinEKGrowth`、零简单循环互异假设 `hsim`！）**实现四大路线大统一：

1. **第一节（P4）：多块反常上升段（Paradoxical Sequences）纯结构理论**
   （`IsParadoxicalSegment`, `paradoxical_segment_iff_correctionTerm`, `paradoxical_block_chain_iff_waveSum`,
     `no_all_contractive_paradoxical_chain`, `no_all_cold_paradoxical_chain`, `paradoxical_chain_sdw_product`,
     `trajectory_min_growth_strict_of_paradoxical_or_nontrivial_cycle`）：
   - 精确等价：对满足 `3^S < 2^k` 的轨道段（或合法块链），反常上升 `n < T^k n` 当且仅当 `(2^k - 3^S) * n < C_k(n)`（即 `< waveSum bs`）；
   - 泛化收缩阻断：全斜率收缩块链或全 `c`-冷块链（`c ≤ x₀`）绝不反常上升——任何多块反常上升段必含至少一个扩张块（及至少一个 `c`-热块）；
   - 反常上升块链无条件服从精确 Simons–de Weger 乘积不等式 `2^k * xmin^m < 3^S * (xmin + 1)^m`；
   - **大统一严格增长核**：对**一切反常上升段**与**一切非平凡闭合循环**（`2 ≤ xmin`，经 5 行 `mod xmin` 不可整除证明，**完全无需 `hsim` 互异假设！**），统一成立：
     `2 ^ k * xmin ^ S < (3 * xmin + 1) ^ S`！

2. **第二节（P2）：Hercher–Eliahou 幺模正整锥线性分解主定理（零 Rhin、零 `hsim`、门槛全面锐化！）**
   （`hercher_positive_cone_of_strict_growth`, `nontrivial_cycle_hercher_positive_cone`,
     `paradoxical_segment_hercher_positive_cone`,
     `cycle_hercher_cone_94`, `cycle_hercher_cone_971`, `cycle_hercher_cone_47468`,
     `eliahou_1993_exact_positive_cone_2pow40`, `cycle_hercher_cone_102M`, `cycle_hercher_cone_987M`）：
   - 仅凭单条纯 `Nat` 门槛 **`qU * (c + 1) ≤ 3 * xmin`**（结合 Module 38 的 `reverse_bernoulli_nat`），
     对**一切非平凡闭合循环**与**一切反常上升段**无条件强制双向斜率夹逼 `S * pL < k * qL ∧ k * qU < S * pU`
     与**精确正整锥线性分解**：
       `∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ k = a * pU + b * pL ∧ S = a * qU + b * qL ∧ R ≤ S ∧ pL + pU ≤ k`！
   - 实例化六大无条件里程碑（全部严于 Module 38 且无需 `hsim`！）：
     - `xmin ≥ 1,203` ⇒ `k = 65a + 84b ≥ 149, S = 41a + 53b ≥ 94`；
     - `xmin ≥ 99,858` ⇒ `k = 485a + 1054b ≥ 1,539, S = 306a + 665b ≥ 971`；
     - `xmin ≥ 308,707,388` (`< 2^29`) ⇒ `k = 24727a + 50508b ≥ 75,235, S = 15601a + 31867b ≥ 47,468`；
     - **Eliahou 1993 原典精确定理**：`xmin ≥ 984,572,891,246`（特别是 **`2^40 ≤ xmin`**！）⇒
       **`k = 301994a + 16785921b ≥ 17,087,915, S = 190537a + 10590737b ≥ 10,781,274`**；
     - `xmin ≥ 294,401,826,925,108` (`< 2^49`) ⇒ `k ≥ 102,225,496, S ≥ 64,497,107`；
     - **`xmin ≥ 1,252,079,937,961,456,250` (`< 2^61`)** ⇒
       **`k = 630138897a + 357638239b ≥ 987,777,136, S = 397573379a + 225644606b ≥ 623,217,985`**！

3. **第三节（半壁 I 大统一）：发散尾极小值近十亿步 `InEK` 强制锁定（零 Rhin、零 `PolyMinEKGrowth`！）**
   （`tail_minimum_inEK_of_farey_milestone`, `tail_minimum_inEK_17M_and_987M`）：
   - 任何发散尾极小值 `IsTailMinimum n₀` 满足 `qU * (c + 1) ≤ 3 * n₀` 时，自动落入严格选票集 **`InEK (pL + pU - 1) n₀`**，
     且任意后续反常步必落入 Hercher 正整锥！
   - 特别地：`n₀ ≥ 2^40 ⇒ InEK 17087914 n₀`；`n₀ ≥ 1,252,079,937,961,456,250 (< 2^61) ⇒ InEK 987777135 n₀`！

4. **第四节：双向 Farey 斜率夹逼导出无条件零 `k` 纯 `S` 二/三进制循环强下界**
   （`cycle_universal_farey_lower_slope`, `cycle_two_mul_oddCount_le_add_mod4_eq3`, `nontrivial_cycle_zero_k_s2_and_s3_bounds`）：
   - 零 `xmin` 门槛（对一切正循环！）：`357638239 * S < 225644606 * k`（16 位精度 $\log_2 3$ 下界！）与 `115 * S + 53 * C_{3 mod 4} < 53 * orbitS2Sum`；
   - `1,203 ≤ xmin`：彻底消去 `k`，得 **`273 * S < 41 * orbitS3Sum`**（`> 6.6585 S`）、**`17 * S < 41 * C_{3 mod 4}`**（`> 0.4146 S`）与 **`5616 * S < 2173 * orbitS2Sum`**（`> 2.5844 S`）；
   - `99,858 ≤ xmin`：**`2038 * S < 306 * orbitS3Sum`**（`> 6.66013 S`，零 `k` 项！）。
-/

namespace CollatzResearch

/-! ## 第一节（P4）：多块反常上升段（Paradoxical Sequences）纯结构理论 -/

/-- 反常上升段谓词（P4 纯初等定义）：净斜率严格收缩（`3^S < 2^k`）却仍严格上升（`n < T^k n`）。 -/
def IsParadoxicalSegment (k n : Nat) : Prop :=
  1 ≤ oddCount k n ∧ 3 ^ oddCount k n < 2 ^ k ∧ n < iterT k n

/-- **1a. 轨道反常上升段精确校正项等价**：
    在 `3^S < 2^k` 下，`n < T^k n ↔ (2^k - 3^S) * n < C_k(n)`！ -/
theorem paradoxical_segment_iff_correctionTerm {k n : Nat}
    (hslope : 3 ^ oddCount k n < 2 ^ k) :
    n < iterT k n ↔ (2 ^ k - 3 ^ oddCount k n) * n < correctionTerm k n := by
  have hid := trajectory_identity k n
  have hsub : (2 ^ k - 3 ^ oddCount k n) * n + 3 ^ oddCount k n * n = 2 ^ k * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hslope)]
  constructor
  · intro hlt
    have hmul : 2 ^ k * n < 2 ^ k * iterT k n :=
      Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
    omega
  · intro hlt
    have hmul : 2 ^ k * n < 2 ^ k * iterT k n := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- **1b. 多块反常上升链精确波浪和等价**：
    对任意合法块链 `ValidChain (b0 :: bs) r_end u_end`（满足 `3^S < 2^k`），
    反常上升 `blockX b0 < 2^r_end * u_end - 1` 当且仅当 `(2^k - 3^S) * blockX b0 < waveSum (b0 :: bs)`！ -/
theorem paradoxical_block_chain_iff_waveSum (b0 : Block) (bs : List Block) (r_end u_end : Nat)
    (hval : ValidChain (b0 :: bs) r_end u_end)
    (hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hr_end : 1 ≤ r_end) (hu_end : 1 ≤ u_end)
    (hslope : 3 ^ sumR (b0 :: bs) < 2 ^ sumRE (b0 :: bs)) :
    blockX b0 < 2 ^ r_end * u_end - 1 ↔
      (2 ^ sumRE (b0 :: bs) - 3 ^ sumR (b0 :: bs)) * blockX b0 < waveSum (b0 :: bs) := by
  have hu := validChain_trajectory_eq_waveSum b0 bs r_end u_end hval hall hr_end hu_end
  dsimp only at hu
  have hslope' : 3 ^ oddCount (sumRE (b0 :: bs)) (blockX b0) < 2 ^ sumRE (b0 :: bs) := by
    dsimp only [blockX]
    rw [hu.2.1]; exact hslope
  have hiff := paradoxical_segment_iff_correctionTerm hslope'
  dsimp only [blockX] at hiff ⊢
  rw [hu.1, hu.2.1, hu.2.2] at hiff
  exact hiff

/-- **1c. 全斜率收缩链永不反常上升（单块 `contractive_block_nonincreasing` 的多块推广！）**：
    若合法块链的每一块均满足 `3^b.r < 2^(b.r + b.e)`，则终点必满足 `2^r_end * u_end - 1 ≤ blockX b0`！ -/
theorem no_all_contractive_paradoxical_chain :
    ∀ (bs : List Block) (b0 : Block) (rest : List Block) (r_end u_end : Nat),
      bs = b0 :: rest →
      ValidChain bs r_end u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ 3 ^ b.r < 2 ^ (b.r + b.e)) →
      1 ≤ r_end → 1 ≤ u_end →
      2 ^ r_end * u_end - 1 ≤ blockX b0 := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ h; cases h
  | cons b tail ih =>
    intro b0 rest r_end u_end heq hval hall hr_end hu_end
    cases heq
    have hb := hall b (List.mem_cons_self _ _)
    cases tail with
    | nil =>
      rcases hval with ⟨_, htr⟩
      have hxtr := block_x_transition_eq hb.2.2.1 hu_end htr
      exact contractive_block_nonincreasing hb.1 hb.2.2.2 hxtr
    | cons b1 tail' =>
      rcases hval with ⟨_, htr, hrest⟩
      have hb1 := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hxtr := block_x_transition_eq hb.2.2.1 hb1.2.2.1 htr
      have hstep : blockX b1 ≤ blockX b := contractive_block_nonincreasing hb.1 hb.2.2.2 hxtr
      have hrec := ih b1 tail' r_end u_end rfl hrest
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hr_end hu_end
      exact Nat.le_trans hrec hstep

/-- **1d. 全 `c`-冷链永不反常上升**：
    若 `1 ≤ c`、块链每块皆 `c`-冷且所有节点满足 `c ≤ blockX b`（或仅起点 `c ≤ blockX b0` 由归纳维持下界？注：收缩可能跌破 `c`，但只要全链保持 `c`-冷即自动斜率收缩！），
    故仅需全链 `c`-冷即可直接导出 `2^r_end * u_end - 1 ≤ blockX b0`（无需任何节点 `c ≤ x` 假设！）。 -/
theorem no_all_cold_paradoxical_chain (c : Nat)
    (b0 : Block) (bs : List Block) (r_end u_end : Nat)
    (hval : ValidChain (b0 :: bs) r_end u_end)
    (hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧
      (c + 1) * 3 ^ b.r ≤ 2 ^ b.r + c * 2 ^ (b.r + b.e))
    (hr_end : 1 ≤ r_end) (hu_end : 1 ≤ u_end) :
    2 ^ r_end * u_end - 1 ≤ blockX b0 := by
  refine no_all_contractive_paradoxical_chain (b0 :: bs) b0 bs r_end u_end rfl hval ?_ hr_end hu_end
  intro b hb
  have h := hall b hb
  have h2lt3 : 2 ^ b.r < 3 ^ b.r := by
    have hsp : b.r = (b.r - 1) + 1 := by omega
    have hle : 2 ^ (b.r - 1) ≤ 3 ^ (b.r - 1) := Nat.pow_le_pow_left (by decide : 2 ≤ 3) _
    have hp : 1 ≤ 3 ^ (b.r - 1) := Nat.pow_pos (by decide)
    rw [hsp, Nat.pow_succ, Nat.pow_succ]; omega
  have hcon : 3 ^ b.r < 2 ^ (b.r + b.e) := by
    have hcm := h.2.2.2
    rw [Nat.add_mul, Nat.one_mul] at hcm
    exact Nat.lt_of_mul_lt_mul_left (a := c) (by omega)
  exact ⟨h.1, h.2.1, h.2.2.1, hcon⟩

/-- 辅助：合法块链的全局 Simons–de Weger 乘积上界（开链版！）。 -/
private theorem validChain_sdw_open_product :
    ∀ (bs : List Block) (b0 : Block) (rest : List Block) (r_end u_end xmin : Nat),
      bs = b0 :: rest →
      ValidChain bs r_end u_end →
      1 ≤ xmin → 1 ≤ r_end → 1 ≤ u_end →
      (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ xmin ≤ blockX b) →
      2 ^ sumRE bs * (2 ^ r_end * u_end - 1) * xmin ^ bs.length <
        3 ^ sumR bs * blockX b0 * (xmin + 1) ^ bs.length := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ h; cases h
  | cons b tail ih =>
    intro b0 rest r_end u_end xmin heq hval hxm1 hr_end hu_end hall
    cases heq
    have hb := hall b (List.mem_cons_self _ _)
    have h2r_pos : 1 ≤ 2 ^ b.r := Nat.pow_pos (by decide)
    have h3r_pos : 1 ≤ 3 ^ b.r := Nat.pow_pos (by decide)
    have hxb_pos : 1 ≤ blockX b := by omega
    have hlin_step : ∀ x' : Nat,
        2 ^ (b.r + b.e) * x' = 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) →
        2 ^ (b.r + b.e) * x' * xmin < 3 ^ b.r * blockX b * (xmin + 1) := by
      intro x' hxtr
      have h2le3 : 2 ^ b.r ≤ 3 ^ b.r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) b.r
      have hstrict : 3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r) < 3 ^ b.r * (blockX b + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h1 : (3 ^ b.r * blockX b + (3 ^ b.r - 2 ^ b.r)) * xmin <
          3 ^ b.r * (blockX b + 1) * xmin :=
        Nat.mul_lt_mul_of_pos_right hstrict (by omega)
      have h2 : (blockX b + 1) * xmin ≤ blockX b * (xmin + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have := hb.2.2.2; omega
      have h3 : 3 ^ b.r * (blockX b + 1) * xmin ≤ 3 ^ b.r * blockX b * (xmin + 1) := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
        exact Nat.mul_le_mul_left (3 ^ b.r) h2
      rw [hxtr]
      exact Nat.lt_of_lt_of_le h1 h3
    cases tail with
    | nil =>
      rcases hval with ⟨_, htr⟩
      have hxtr := block_x_transition_eq hb.2.2.1 hu_end htr
      simp only [sumRE, sumR, List.length_singleton, Nat.add_zero, Nat.pow_one]
      exact hlin_step _ hxtr
    | cons b1 tail' =>
      rcases hval with ⟨_, htr, hrest⟩
      have hb1 := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      have hxtr := block_x_transition_eq hb.2.2.1 hb1.2.2.1 htr
      have hstep := hlin_step (blockX b1) hxtr
      have hrec := ih b1 tail' r_end u_end xmin rfl hrest hxm1 hr_end hu_end
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have hxb1_pos : 0 < blockX b1 := by omega
      have h1 := Nat.mul_lt_mul_of_pos_left hrec
        (Nat.mul_pos (Nat.pow_pos (a := 2) (n := b.r + b.e) (by decide)) (by omega : 0 < xmin))
      have h2 := Nat.mul_lt_mul_of_pos_right hstep
        (Nat.mul_pos (Nat.pow_pos (a := 3) (n := sumR (b1 :: tail')) (by decide))
          (Nat.pow_pos (a := xmin + 1) (n := (b1 :: tail').length) (by omega)))
      have hL : (2 ^ (b.r + b.e) * xmin) *
            (2 ^ sumRE (b1 :: tail') * (2 ^ r_end * u_end - 1) * xmin ^ (b1 :: tail').length) =
          2 ^ sumRE (b :: b1 :: tail') * (2 ^ r_end * u_end - 1) * xmin ^ (b :: b1 :: tail').length := by
        rw [show sumRE (b :: b1 :: tail') = (b.r + b.e) + sumRE (b1 :: tail') from rfl,
            show (b :: b1 :: tail').length = (b1 :: tail').length + 1 from rfl,
            Nat.pow_add 2 (b.r + b.e) (sumRE (b1 :: tail')), Nat.pow_succ xmin]
        ac_rfl
      have hM : (2 ^ (b.r + b.e) * xmin) *
            (3 ^ sumR (b1 :: tail') * blockX b1 * (xmin + 1) ^ (b1 :: tail').length) =
          (2 ^ (b.r + b.e) * blockX b1 * xmin) *
            (3 ^ sumR (b1 :: tail') * (xmin + 1) ^ (b1 :: tail').length) := by ac_rfl
      have hR : (3 ^ b.r * blockX b * (xmin + 1)) *
            (3 ^ sumR (b1 :: tail') * (xmin + 1) ^ (b1 :: tail').length) =
          3 ^ sumR (b :: b1 :: tail') * blockX b * (xmin + 1) ^ (b :: b1 :: tail').length := by
        rw [show sumR (b :: b1 :: tail') = b.r + sumR (b1 :: tail') from rfl,
            show (b :: b1 :: tail').length = (b1 :: tail').length + 1 from rfl,
            Nat.pow_add 3, Nat.pow_succ (xmin + 1)]
        ac_rfl
      rw [hL, hM] at h1
      rw [hR] at h2
      exact Nat.lt_trans h1 h2

/-- **1e. 多块反常上升链精确 Simons–de Weger 乘积定理（不要求闭合循环！）**：
    任何反常上升链（`blockX b0 ≤ 2^r_end * u_end - 1`）自动满足：
      `2 ^ sumRE (b0 :: bs) * xmin ^ (b0 :: bs).length < 3 ^ sumR (b0 :: bs) * (xmin + 1) ^ (b0 :: bs).length`！ -/
theorem paradoxical_chain_sdw_product (b0 : Block) (bs : List Block) (r_end u_end xmin : Nat)
    (hval : ValidChain (b0 :: bs) r_end u_end)
    (hxm1 : 1 ≤ xmin) (hr_end : 1 ≤ r_end) (hu_end : 1 ≤ u_end)
    (hall : ∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u ∧ xmin ≤ blockX b)
    (hrise : blockX b0 ≤ 2 ^ r_end * u_end - 1) :
    2 ^ sumRE (b0 :: bs) * xmin ^ (b0 :: bs).length <
      3 ^ sumR (b0 :: bs) * (xmin + 1) ^ (b0 :: bs).length := by
  have hopen := validChain_sdw_open_product (b0 :: bs) b0 bs r_end u_end xmin rfl
    hval hxm1 hr_end hu_end hall
  have hxb0_pos : 0 < blockX b0 := by
    have := (hall b0 (List.mem_cons_self _ _)).2.2.2; omega
  have hle : 2 ^ sumRE (b0 :: bs) * blockX b0 * xmin ^ (b0 :: bs).length ≤
      2 ^ sumRE (b0 :: bs) * (2 ^ r_end * u_end - 1) * xmin ^ (b0 :: bs).length := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrise)
  have hlt := Nat.lt_of_le_of_lt hle hopen
  have hL : 2 ^ sumRE (b0 :: bs) * blockX b0 * xmin ^ (b0 :: bs).length =
      blockX b0 * (2 ^ sumRE (b0 :: bs) * xmin ^ (b0 :: bs).length) := by ac_rfl
  have hR : 3 ^ sumR (b0 :: bs) * blockX b0 * (xmin + 1) ^ (b0 :: bs).length =
      blockX b0 * (3 ^ sumR (b0 :: bs) * (xmin + 1) ^ (b0 :: bs).length) := by ac_rfl
  rw [hL, hR] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- 辅助：普遍轨道极小值乘法上界（无需 `n = xmin`！）：
    若 `∀ j < k, xmin ≤ iterT j n`，则 `2^k * xmin^S * T^k(n) ≤ (3*xmin + 1)^S * n`。 -/
private theorem orbit_min_prod_le {k n xmin : Nat} (hmin : ∀ j < k, xmin ≤ iterT j n) :
    2 ^ k * xmin ^ oddCount k n * iterT k n ≤ (3 * xmin + 1) ^ oddCount k n * n := by
  induction k with
  | zero => simp [iterT, oddCount]
  | succ k ih =>
    have hrec := ih (fun j hj => hmin j (by omega))
    rw [iterT_succ_right]
    have hstep := step_identity (iterT k n)
    simp only [oddCount]
    by_cases hp : parity k n = 0
    · have hmod : iterT k n % 2 = 0 := hp
      simp only [hp, Nat.add_zero]
      simp only [hmod, Nat.pow_zero, Nat.one_mul, Nat.add_zero] at hstep
      have hL : 2 ^ (k + 1) * xmin ^ oddCount k n * T (iterT k n) =
          2 ^ k * xmin ^ oddCount k n * (2 * T (iterT k n)) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [hL, hstep]
      exact hrec
    · have hp1 : parity k n = 1 := by unfold parity at hp ⊢; omega
      have hmod : iterT k n % 2 = 1 := hp1
      simp only [hp1]
      simp only [hmod, Nat.pow_one] at hstep
      have hxk : xmin ≤ iterT k n := hmin k (by omega)
      have hlin : xmin * (3 * iterT k n + 1) ≤ (3 * xmin + 1) * iterT k n := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        have hcomm : xmin * (3 * iterT k n) = 3 * xmin * iterT k n := by ac_rfl
        rw [hcomm]; omega
      have hL : 2 ^ (k + 1) * xmin ^ (oddCount k n + 1) * T (iterT k n) =
          (2 ^ k * xmin ^ oddCount k n) * (xmin * (2 * T (iterT k n))) := by
        rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
      rw [hL, hstep]
      have h1 : (2 ^ k * xmin ^ oddCount k n) * (xmin * (3 * iterT k n + 1)) ≤
          (2 ^ k * xmin ^ oddCount k n) * ((3 * xmin + 1) * iterT k n) :=
        Nat.mul_le_mul_left _ hlin
      have h2 : (2 ^ k * xmin ^ oddCount k n) * ((3 * xmin + 1) * iterT k n) =
          (3 * xmin + 1) * (2 ^ k * xmin ^ oddCount k n * iterT k n) := by ac_rfl
      have h3 : (3 * xmin + 1) * (2 ^ k * xmin ^ oddCount k n * iterT k n) ≤
          (3 * xmin + 1) * ((3 * xmin + 1) ^ oddCount k n * n) :=
        Nat.mul_le_mul_left _ hrec
      have h4 : (3 * xmin + 1) * ((3 * xmin + 1) ^ oddCount k n * n) =
          (3 * xmin + 1) ^ (oddCount k n + 1) * n := by
        rw [Nat.pow_succ]; ac_rfl
      exact Nat.le_trans h1 (by rw [h2]; exact Nat.le_trans h3 (by rw [h4]; exact Nat.le_refl _))

/-- 辅助：若 `2 ≤ m` 且 `a % m = 1`，则对一切 `S`，`a ^ S % m = 1`。 -/
private theorem pow_mod_eq_one_of_mod_eq_one {a m : Nat} (hm2 : 2 ≤ m) (h1 : a % m = 1) :
    ∀ S : Nat, a ^ S % m = 1 := by
  intro S
  induction S with
  | zero =>
    simp only [Nat.pow_zero]
    exact Nat.mod_eq_of_lt (by omega)
  | succ S ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, h1, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)

private theorem le_of_mul_le_mul_right_r29 {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c] at h
  exact Nat.le_of_mul_le_mul_left h hc

/-- **1f. 大统一严格增长核（同时覆盖全部反常上升段与全部非平凡闭合循环，零 `hsim`！）**：
    若 `1 ≤ xmin`、`1 ≤ n`、`∀ j < k, xmin ≤ iterT j n`，且满足以下任一条件：
    - `n < iterT k n`（任意反常上升段 / 发散尾极小值），或
    - `n ≤ iterT k n ∧ 2 ≤ xmin ∧ 1 ≤ oddCount k n`（任意非平凡闭合循环！），
    则严格成立：**`2 ^ k * xmin ^ oddCount k n < (3 * xmin + 1) ^ oddCount k n`**！ -/
theorem trajectory_min_growth_strict_of_paradoxical_or_nontrivial_cycle {k n xmin : Nat}
    (hxm1 : 1 ≤ xmin) (hn1 : 1 ≤ n)
    (hmin : ∀ j < k, xmin ≤ iterT j n)
    (hcase : n < iterT k n ∨ (n ≤ iterT k n ∧ 2 ≤ xmin ∧ 1 ≤ oddCount k n)) :
    2 ^ k * xmin ^ oddCount k n < (3 * xmin + 1) ^ oddCount k n := by
  have hle := orbit_min_prod_le hmin
  rcases hcase with hstrict | ⟨hnle, hxm2, hS1⟩
  · have hmul : 2 ^ k * xmin ^ oddCount k n * n < 2 ^ k * xmin ^ oddCount k n * iterT k n :=
      Nat.mul_lt_mul_of_pos_left hstrict
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hxm1))
    have hlt := Nat.lt_of_lt_of_le hmul hle
    exact Nat.lt_of_mul_lt_mul_right hlt
  · have hmul : 2 ^ k * xmin ^ oddCount k n * n ≤ 2 ^ k * xmin ^ oddCount k n * iterT k n :=
      Nat.mul_le_mul_left _ hnle
    have hle2 : 2 ^ k * xmin ^ oddCount k n ≤ (3 * xmin + 1) ^ oddCount k n :=
      le_of_mul_le_mul_right_r29 (Nat.le_trans hmul hle) (by omega)
    rcases Nat.lt_or_eq_of_le hle2 with hlt | heq
    · exact hlt
    · exfalso
      -- 左端被 xmin 整除（因 S ≥ 1），右端模 xmin 余 1（因 xmin ≥ 2）！
      have hlhs_mod : (2 ^ k * xmin ^ oddCount k n) % xmin = 0 := by
        have hs : oddCount k n = (oddCount k n - 1) + 1 := by omega
        rw [hs, Nat.pow_succ]
        have ha : 2 ^ k * (xmin ^ (oddCount k n - 1) * xmin) =
            (2 ^ k * xmin ^ (oddCount k n - 1)) * xmin := by ac_rfl
        rw [ha, Nat.mul_mod_left]
      have hbase_mod : (3 * xmin + 1) % xmin = 1 := by
        have h1 : (3 * xmin + 1) % xmin = (xmin * 3 + 1) % xmin := by
          rw [Nat.mul_comm]
        rw [h1, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      have hrhs_mod : (3 * xmin + 1) ^ oddCount k n % xmin = 1 :=
        pow_mod_eq_one_of_mod_eq_one hxm2 hbase_mod (oddCount k n)
      rw [heq] at hlhs_mod
      omega

/-! ## 第二节（P2）：Hercher–Eliahou 幺模正整锥线性分解主定理（零 Rhin、零 `hsim`！） -/

/-- 辅助：严格正幂单调 `1 ≤ m → a < b → a ^ m < b ^ m`。 -/
private theorem pow_strict_mono_r29 {a b m : Nat} (hm : 1 ≤ m) (hab : a < b) : a ^ m < b ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hab
    | succ m' =>
      have hrec := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_le hrec (Nat.le_of_lt hab) (by omega)

/-- **2a. Hercher–Eliahou 幺模正整锥分解核心引擎（纯 `Nat`，零 Rhin、零实数、零 `hsim`！）**：
    对任意已认证 Farey 里程碑 `FareyMilestone pL qL pU qU R c`（`1 ≤ c`），
    只要正整数 `(k, S, xmin)` 满足：
    - `1 ≤ S`、`3 ^ S < 2 ^ k`；
    - `2 ^ k * xmin ^ S < (3 * xmin + 1) ^ S`；
    - 极小值门槛 **`qU * (c + 1) ≤ 3 * xmin`**；
    则无条件成立：
    1. 双向 Farey 斜率严夹：`S * pL < k * qL ∧ k * qU < S * pU`；
    2. 精确正整锥分解：`∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ k = a * pU + b * pL ∧ S = a * qU + b * qL`；
    3. 强制步数与奇数步下界：`R ≤ S ∧ pL + pU ≤ k`！ -/
theorem hercher_positive_cone_of_strict_growth {pL qL pU qU R c k S xmin : Nat}
    (hm : FareyMilestone pL qL pU qU R c) (hc1 : 1 ≤ c)
    (hS1 : 1 ≤ S) (hslope : 3 ^ S < 2 ^ k)
    (hgrow : 2 ^ k * xmin ^ S < (3 * xmin + 1) ^ S)
    (hthr : qU * (c + 1) ≤ 3 * xmin) :
    S * pL < k * qL ∧
    k * qU < S * pU ∧
    (∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ k = a * pU + b * pL ∧ S = a * qU + b * qL) ∧
    R ≤ S ∧
    pL + pU ≤ k := by
  have hqL1 : 1 ≤ qL := hm.bracket.hqL
  have hqU1 : 1 ≤ qU := hm.bracket.hqU
  -- Step 1: 下界斜率 S * pL < k * qL（仅由 2^pL < 3^qL 与 3^S < 2^k）
  have hlow : S * pL < k * qL := by
    have h1 : (2 ^ pL) ^ S < (3 ^ qL) ^ S := pow_strict_mono_r29 hS1 hm.bracket.hL
    have h2 : (3 ^ S) ^ qL < (2 ^ k) ^ qL := pow_strict_mono_r29 hqL1 hslope
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h2
    have h3eq : 3 ^ (qL * S) = 3 ^ (S * qL) := by rw [Nat.mul_comm]
    rw [h3eq] at h1
    have hpow2_lt : 2 ^ (pL * S) < 2 ^ (k * qL) := Nat.lt_trans h1 h2
    rcases Nat.lt_or_ge (S * pL) (k * qL) with hok | hge
    · exact hok
    · exfalso
      have hge' : k * qL ≤ pL * S := by rw [Nat.mul_comm pL S]; exact hge
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hge'
      omega
  -- Step 2: 上界斜率 k * qU < S * pU（由 reverse_bernoulli_nat + hm.hmargin + hthr）
  have hqU_lt : qU * 1 < 3 * xmin := by
    have h2 : qU * 2 ≤ qU * (c + 1) := Nat.mul_le_mul_left qU (by omega)
    omega
  have hrb := reverse_bernoulli_nat qU (3 * xmin) 1 hqU_lt
  rw [Nat.mul_one] at hrb
  have hxm_pos : 0 < 3 * xmin := by omega
  have hratio : c * (3 * xmin + 1) ^ qU ≤ (c + 1) * (3 * xmin) ^ qU := by
    have hmul_c1 := Nat.mul_le_mul_left (c + 1) hrb
    have hcoeff : c * (3 * xmin) ≤ (c + 1) * (3 * xmin - qU) := by
      have hsub : (c + 1) * (3 * xmin - qU) + (c + 1) * qU = (c + 1) * (3 * xmin) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hadd : (c + 1) * (3 * xmin) = c * (3 * xmin) + 3 * xmin := by
        rw [Nat.add_mul, Nat.one_mul]
      have hcomm : (c + 1) * qU = qU * (c + 1) := Nat.mul_comm _ _
      omega
    have hL : (3 * xmin + 1) ^ qU * (c * (3 * xmin)) ≤
        (3 * xmin + 1) ^ qU * ((c + 1) * (3 * xmin - qU)) :=
      Nat.mul_le_mul_left _ hcoeff
    have hR1 : (c + 1) * ((3 * xmin + 1) ^ qU * (3 * xmin - qU)) =
        (3 * xmin + 1) ^ qU * ((c + 1) * (3 * xmin - qU)) := by ac_rfl
    have hR2 : (c + 1) * (3 * xmin) ^ (qU + 1) =
        ((c + 1) * (3 * xmin) ^ qU) * (3 * xmin) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hR1, hR2] at hmul_c1
    have hcomb := Nat.le_trans hL hmul_c1
    have hL2 : (3 * xmin + 1) ^ qU * (c * (3 * xmin)) =
        (c * (3 * xmin + 1) ^ qU) * (3 * xmin) := by ac_rfl
    rw [hL2] at hcomb
    exact le_of_mul_le_mul_right_r29 hcomb hxm_pos
  have hsingle : 3 ^ qU * (3 * xmin + 1) ^ qU ≤ 2 ^ pU * (3 * xmin) ^ qU := by
    have h1 := Nat.mul_le_mul_left (3 ^ qU) hratio
    have h2 := Nat.mul_le_mul_right ((3 * xmin) ^ qU) hm.hmargin
    have hA : 3 ^ qU * (c * (3 * xmin + 1) ^ qU) = c * (3 ^ qU * (3 * xmin + 1) ^ qU) := by ac_rfl
    have hB : 3 ^ qU * ((c + 1) * (3 * xmin) ^ qU) = (c + 1) * 3 ^ qU * (3 * xmin) ^ qU := by ac_rfl
    have hC : c * 2 ^ pU * (3 * xmin) ^ qU = c * (2 ^ pU * (3 * xmin) ^ qU) := by ac_rfl
    rw [hA, hB] at h1
    rw [hC] at h2
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) (by omega)
  have hpowS := Nat.pow_le_pow_left hsingle S
  rw [Nat.mul_pow (3 ^ qU), Nat.mul_pow (2 ^ pU),
      ← Nat.pow_mul 3 qU S, ← Nat.pow_mul (3 * xmin + 1) qU S,
      ← Nat.pow_mul 2 pU S, ← Nat.pow_mul (3 * xmin) qU S] at hpowS
  have hgrow3 : 2 ^ k * (3 * xmin) ^ S < 3 ^ S * (3 * xmin + 1) ^ S := by
    have h := Nat.mul_lt_mul_of_pos_left hgrow (Nat.pow_pos (a := 3) (n := S) (by decide))
    have hL : 3 ^ S * (2 ^ k * xmin ^ S) = 2 ^ k * (3 * xmin) ^ S := by
      rw [Nat.mul_pow 3 xmin S]; ac_rfl
    rw [hL] at h
    exact h
  have hgrowQ := pow_strict_mono_r29 hqU1 hgrow3
  rw [Nat.mul_pow (2 ^ k), Nat.mul_pow (3 ^ S),
      ← Nat.pow_mul 2 k qU, ← Nat.pow_mul (3 * xmin) S qU,
      ← Nat.pow_mul 3 S qU, ← Nat.pow_mul (3 * xmin + 1) S qU] at hgrowQ
  have hcomm1 : 3 ^ (S * qU) = 3 ^ (qU * S) := by rw [Nat.mul_comm S qU]
  have hcomm2 : (3 * xmin + 1) ^ (S * qU) = (3 * xmin + 1) ^ (qU * S) := by rw [Nat.mul_comm S qU]
  have hcomm3 : (3 * xmin) ^ (S * qU) = (3 * xmin) ^ (qU * S) := by rw [Nat.mul_comm S qU]
  rw [hcomm1, hcomm2, hcomm3] at hgrowQ
  have hlt_all := Nat.lt_of_lt_of_le hgrowQ hpowS
  have h2lt : 2 ^ (k * qU) < 2 ^ (pU * S) := Nat.lt_of_mul_lt_mul_right hlt_all
  have hhi : k * qU < S * pU := by
    rcases Nat.lt_or_ge (k * qU) (S * pU) with hok | hge
    · exact hok
    · exfalso
      have hge' : pU * S ≤ k * qU := by rw [Nat.mul_comm]; exact hge
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hge'
      omega
  -- Step 3: 幺模正整锥线性分解 a = k*qL - S*pL ≥ 1, b = S*pU - k*qU ≥ 1
  let a := k * qL - S * pL
  let b := S * pU - k * qU
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
  have hb1 : 1 ≤ b := by dsimp only [b]; omega
  have hdet := hm.bracket.hdet
  have hk_eq : k = a * pU + b * pL := by
    have h1 : a * pU + S * pL * pU = k * qL * pU := by
      dsimp only [a]
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlow)]
    have h2 : b * pL + k * qU * pL = S * pU * pL := by
      dsimp only [b]
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hhi)]
    have hdet_k : k * (pU * qL) = k * (pL * qU) + k := by
      rw [hdet, Nat.mul_add, Nat.mul_one]
    have hA : k * qL * pU = k * (pU * qL) := by ac_rfl
    have hB : k * qU * pL = k * (pL * qU) := by ac_rfl
    have hC : S * pL * pU = S * pU * pL := by ac_rfl
    omega
  have hS_eq : S = a * qU + b * qL := by
    have h1 : a * qU + S * pL * qU = k * qL * qU := by
      dsimp only [a]
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlow)]
    have h2 : b * qL + k * qU * qL = S * pU * qL := by
      dsimp only [b]
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hhi)]
    have hdet_S : S * (pU * qL) = S * (pL * qU) + S := by
      rw [hdet, Nat.mul_add, Nat.mul_one]
    have hA : S * pU * qL = S * (pU * qL) := by ac_rfl
    have hB : S * pL * qU = S * (pL * qU) := by ac_rfl
    have hC : k * qL * qU = k * qU * qL := by ac_rfl
    omega
  have hR_le : R ≤ S := by
    have h1 : 1 * qU ≤ a * qU := Nat.mul_le_mul_right qU ha1
    have h2 : 1 * qL ≤ b * qL := Nat.mul_le_mul_right qL hb1
    have hR := hm.hR
    omega
  have hk_le : pL + pU ≤ k := by
    have h1 : 1 * pU ≤ a * pU := Nat.mul_le_mul_right pU ha1
    have h2 : 1 * pL ≤ b * pL := Nat.mul_le_mul_right pL hb1
    omega
  exact ⟨hlow, hhi, ⟨a, b, ha1, hb1, hk_eq, hS_eq⟩, hR_le, hk_le⟩

/-- **2b. 任意非平凡闭合循环 Hercher–Eliahou 正整锥分解主定理（零 Rhin、零 `hsim`！）**：
    只要 `2 ≤ xmin` 与 `qU * (c + 1) ≤ 3 * xmin`，一切非平凡闭合循环必精确落入正整锥 `(a ≥ 1, b ≥ 1)`！ -/
theorem nontrivial_cycle_hercher_positive_cone {pL qL pU qU R c k n xmin : Nat}
    (hm : FareyMilestone pL qL pU qU R c) (hc1 : 1 ≤ c)
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hxm2 : 2 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n)
    (hthr : qU * (c + 1) ≤ 3 * xmin) :
    oddCount k n * pL < k * qL ∧
    k * qU < oddCount k n * pU ∧
    (∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ k = a * pU + b * pL ∧ oddCount k n = a * qU + b * qL) ∧
    R ≤ oddCount k n ∧
    pL + pU ≤ k := by
  have hk1 : 1 ≤ k := by
    cases k with
    | zero => simp [oddCount] at hS
    | succ _ => omega
  have hn_ge : xmin ≤ n := by simpa [iterT] using hmin 0 hk1
  have hslope : 3 ^ oddCount k n < 2 ^ k := cycle_growth_bound hcyc hS
  have hgrow := trajectory_min_growth_strict_of_paradoxical_or_nontrivial_cycle
    (by omega) (by omega) hmin (Or.inr ⟨by rw [hcyc]; exact Nat.le_refl n, hxm2, hS⟩)
  exact hercher_positive_cone_of_strict_growth hm hc1 hS hslope hgrow hthr

/-- **2c. 任意反常上升段 Hercher–Eliahou 正整锥分解主定理（零 Rhin、不要求循环！）**： -/
theorem paradoxical_segment_hercher_positive_cone {pL qL pU qU R c k n xmin : Nat}
    (hm : FareyMilestone pL qL pU qU R c) (hc1 : 1 ≤ c)
    (hpar : IsParadoxicalSegment k n)
    (hxm1 : 1 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n)
    (hthr : qU * (c + 1) ≤ 3 * xmin) :
    oddCount k n * pL < k * qL ∧
    k * qU < oddCount k n * pU ∧
    (∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ k = a * pU + b * pL ∧ oddCount k n = a * qU + b * qL) ∧
    R ≤ oddCount k n ∧
    pL + pU ≤ k := by
  have hk1 : 1 ≤ k := by
    cases k with
    | zero => have := hpar.1; simp [oddCount] at this
    | succ _ => omega
  have hn_ge : xmin ≤ n := by simpa [iterT] using hmin 0 hk1
  have hgrow := trajectory_min_growth_strict_of_paradoxical_or_nontrivial_cycle
    hxm1 (by omega) hmin (Or.inl hpar.2.2)
  exact hercher_positive_cone_of_strict_growth hm hc1 hpar.1 hpar.2.1 hgrow hthr

/-- **2d. 里程碑 1 正整锥（`xmin ≥ 1,203 < 2^11` ⇒ `k = 65a + 84b ≥ 149, S = 41a + 53b ≥ 94`，零 `hsim`！）**： -/
theorem cycle_hercher_cone_94 {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hxm : 1203 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    oddCount k n * 84 < k * 53 ∧
    k * 41 < oddCount k n * 65 ∧
    (∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ k = a * 65 + b * 84 ∧ oddCount k n = a * 41 + b * 53) ∧
    94 ≤ oddCount k n ∧ 149 ≤ k :=
  nontrivial_cycle_hercher_positive_cone farey_milestone_94 (by decide)
    hcyc hS (by omega) hmin (by omega)

/-- **2e. 里程碑 2 正整锥（`xmin ≥ 99,858 < 2^17` ⇒ `k = 485a + 1054b ≥ 1,539, S = 306a + 665b ≥ 971`，零 `hsim`！）**： -/
theorem cycle_hercher_cone_971 {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hxm : 99858 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    oddCount k n * 1054 < k * 665 ∧
    k * 306 < oddCount k n * 485 ∧
    (∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ k = a * 485 + b * 1054 ∧ oddCount k n = a * 306 + b * 665) ∧
    971 ≤ oddCount k n ∧ 1539 ≤ k :=
  nontrivial_cycle_hercher_positive_cone farey_milestone_971 (by decide)
    hcyc hS (by omega) hmin (by omega)

/-- **2f. 里程碑 3 正整锥（`xmin ≥ 308,707,388 < 2^29` ⇒ `k ≥ 75,235, S ≥ 47,468`，零 `hsim`！）**： -/
theorem cycle_hercher_cone_47468 {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hxm : 308707388 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    oddCount k n * 50508 < k * 31867 ∧
    k * 15601 < oddCount k n * 24727 ∧
    (∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ k = a * 24727 + b * 50508 ∧ oddCount k n = a * 15601 + b * 31867) ∧
    47468 ≤ oddCount k n ∧ 75235 ≤ k :=
  nontrivial_cycle_hercher_positive_cone farey_milestone_47468 (by decide)
    hcyc hS (by omega) hmin (by omega)

/-- **2g. 旗舰定理：Eliahou (1993) Theorem 2.1 原典精确 `2^40` 正整锥定理（零 Rhin、零 `hsim`、零实数！）**：
    对**一切**极小值 `≥ 984,572,891,246`（特别是一切 `2^40 ≤ xmin`！）的非平凡 Collatz 循环：
      `∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ k = 301994*a + 16785921*b ∧ S = 190537*a + 10590737*b`
      且 `10,781,274 ≤ S ∧ 17,087,915 ≤ k`！ -/
theorem eliahou_1993_exact_positive_cone_2pow40 {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hxm : 984572891246 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    oddCount k n * 16785921 < k * 10590737 ∧
    k * 190537 < oddCount k n * 301994 ∧
    (∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧
      k = a * 301994 + b * 16785921 ∧ oddCount k n = a * 190537 + b * 10590737) ∧
    10781274 ≤ oddCount k n ∧ 17087915 ≤ k :=
  nontrivial_cycle_hercher_positive_cone farey_milestone_10781274 (by decide)
    hcyc hS (by omega) hmin (by omega)

/-- **2h. 亿步正整锥旗舰定理（`xmin ≥ 294,401,826,925,108 < 2^49`，零 Rhin、零 `hsim`！）**： -/
theorem cycle_hercher_cone_102M {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hxm : 294401826925108 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    oddCount k n * 85137581 < k * 53715833 ∧
    k * 10781274 < oddCount k n * 17087915 ∧
    (∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧
      k = a * 17087915 + b * 85137581 ∧ oddCount k n = a * 10781274 + b * 53715833) ∧
    64497107 ≤ oddCount k n ∧ 102225496 ≤ k :=
  nontrivial_cycle_hercher_positive_cone farey_milestone_64497107 (by decide)
    hcyc hS (by omega) hmin (by omega)

/-- **2i. 近十亿步正整锥旗舰定理（`xmin ≥ 1,252,079,937,961,456,250 < 2^61`，零 Rhin、零 `hsim`！）**：
    对一切极小值 `≥ 1,252,079,937,961,456,250` 的非平凡循环，强制精确正整锥分解与
    **`623,217,985 ≤ S ∧ 987,777,136 ≤ k`**！ -/
theorem cycle_hercher_cone_987M {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hxm : 1252079937961456250 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    oddCount k n * 357638239 < k * 225644606 ∧
    k * 397573379 < oddCount k n * 630138897 ∧
    (∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧
      k = a * 630138897 + b * 357638239 ∧ oddCount k n = a * 397573379 + b * 225644606) ∧
    623217985 ≤ oddCount k n ∧ 987777136 ≤ k :=
  nontrivial_cycle_hercher_positive_cone farey_milestone_623217985 (by decide)
    hcyc hS (by omega) hmin (by omega)

/-! ## 第三节（半壁 I 大统一）：发散尾极小值近十亿步 `InEK` 强制锁定（零 Rhin！） -/

private theorem oddCount_pos_of_tail_minimum {n₀ k : Nat}
    (hmin : IsTailMinimum n₀) (hk : 1 ≤ k) : 1 ≤ oddCount k n₀ := by
  have hodd0 : n₀ % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one n₀ with h0 | h1
    · exfalso
      have hT : iterT 1 n₀ = n₀ / 2 := by
        simp [iterT, T, h0]
      have hlt := hmin.2 1 (by decide)
      rw [hT] at hlt
      omega
    · exact h1
  have hmono : ∀ a b, a ≤ b → oddCount a n₀ ≤ oddCount b n₀ := by
    intro a b hab
    have hd : ∀ d, oddCount a n₀ ≤ oddCount (a + d) n₀ := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hs : a + (d + 1) = (a + d) + 1 := by omega
        rw [hs]; simp only [oddCount]; omega
    have hb : b = a + (b - a) := by omega
    rw [hb]; exact hd (b - a)
  have h1 : oddCount 1 n₀ = 1 := by
    simp [oddCount, parity, iterT, hodd0]
  have hle := hmono 1 k hk
  omega

private theorem pow2_ne_pow3_r29 {k S : Nat} (hS : 1 ≤ S) : 2 ^ k ≠ 3 ^ S := by
  have hodd_all : ∀ m : Nat, 3 ^ m % 2 = 1 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  intro heq
  have hodd := hodd_all S
  cases k with
  | zero =>
    simp only [Nat.pow_zero] at heq
    have h3ge : 3 ^ 1 ≤ 3 ^ S := Nat.pow_le_pow_right (by decide : 0 < 3) hS
    omega
  | succ k' =>
    have heven : (2 ^ (k' + 1)) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_mod_left]
    rw [heq] at heven
    omega

/-- **3a. 发散尾极小值 Farey 里程碑强制 `InEK` 主定理（100% 无条件、零 Rhin、零 `PolyMinEKGrowth`！）**：
    对一切发散尾极小值 `IsTailMinimum n₀` 与 Farey 里程碑 `FareyMilestone pL qL pU qU R c`（`1 ≤ c`），
    只要 `qU * (c + 1) ≤ 3 * n₀`，则：
    1. 必全程落入严格选票集 **`InEK (pL + pU - 1) n₀`**（前 `pL + pU - 1` 步绝不允许 `3^S < 2^k`！）；
    2. 一旦在任意 `k ≥ 1` 处发生 `3 ^ oddCount k n₀ < 2 ^ k`，`(k, oddCount k n₀)` 必精确落入 Hercher 正整锥！ -/
theorem tail_minimum_inEK_of_farey_milestone {pL qL pU qU R c n₀ : Nat}
    (hm : FareyMilestone pL qL pU qU R c) (hc1 : 1 ≤ c)
    (hmin : IsTailMinimum n₀) (hthr : qU * (c + 1) ≤ 3 * n₀) :
    InEK (pL + pU - 1) n₀ ∧
    ∀ k : Nat, 1 ≤ k → 3 ^ oddCount k n₀ < 2 ^ k →
      (∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ k = a * pU + b * pL ∧ oddCount k n₀ = a * qU + b * qL) ∧
      R ≤ oddCount k n₀ ∧ pL + pU ≤ k := by
  have hall_min : ∀ k j, j < k → n₀ ≤ iterT j n₀ := by
    intro k j _
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp [iterT]
    · exact Nat.le_of_lt (hmin.2 j hpos)
  have hcone_step : ∀ k : Nat, 1 ≤ k → 3 ^ oddCount k n₀ < 2 ^ k →
      (∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ k = a * pU + b * pL ∧ oddCount k n₀ = a * qU + b * qL) ∧
      R ≤ oddCount k n₀ ∧ pL + pU ≤ k := by
    intro k hk hslope
    have hS := oddCount_pos_of_tail_minimum hmin hk
    have hpar : IsParadoxicalSegment k n₀ := ⟨hS, hslope, hmin.2 k hk⟩
    have hres := paradoxical_segment_hercher_positive_cone hm hc1 hpar hmin.1 (hall_min k) hthr
    exact ⟨hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩
  refine ⟨?_, hcone_step⟩
  intro k hk1 hk_le
  have hS := oddCount_pos_of_tail_minimum hmin hk1
  have hne := pow2_ne_pow3_r29 (k := k) hS
  rcases Nat.lt_or_ge (2 ^ k) (3 ^ oddCount k n₀) with hok | hge
  · exact hok
  · exfalso
    have hslope : 3 ^ oddCount k n₀ < 2 ^ k := by omega
    have hk_ge := (hcone_step k hk1 hslope).2.2
    omega

/-- **3b. 旗舰定理：发散尾极小值强制落入 `InEK 17,087,914` 与 `InEK 987,777,135`（零 Rhin！）**：
    - `984,572,891,246 ≤ n₀`（`< 2^40`）⇒ **`InEK 17087914 n₀`**；
    - `1,252,079,937,961,456,250 ≤ n₀`（`< 2^61`）⇒ **`InEK 987777135 n₀`**！ -/
theorem tail_minimum_inEK_17M_and_987M {n₀ : Nat} (hmin : IsTailMinimum n₀) :
    (984572891246 ≤ n₀ → InEK 17087914 n₀) ∧
    (1252079937961456250 ≤ n₀ → InEK 987777135 n₀) := by
  constructor
  · intro h
    exact (tail_minimum_inEK_of_farey_milestone farey_milestone_10781274 (by decide) hmin (by omega)).1
  · intro h
    exact (tail_minimum_inEK_of_farey_milestone farey_milestone_623217985 (by decide) hmin (by omega)).1

/-! ## 第四节：双向 Farey 斜率夹逼导出无条件零 `k` 纯 `S` 二/三进制循环强下界 -/

/-- 辅助：由 `2 ^ pL < 3 ^ qL` 与闭合循环 `3 ^ S < 2 ^ k` 无条件推出 `S * pL < k * qL`（零 `xmin` 门槛！）。 -/
private theorem cycle_lower_slope_of_milestone {pL qL pU qU R c k n : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n) :
    oddCount k n * pL < k * qL := by
  have hslope : 3 ^ oddCount k n < 2 ^ k := cycle_growth_bound hcyc hS
  have h1 : (2 ^ pL) ^ oddCount k n < (3 ^ qL) ^ oddCount k n :=
    pow_strict_mono_r29 hS hm.bracket.hL
  have h2 : (3 ^ oddCount k n) ^ qL < (2 ^ k) ^ qL :=
    pow_strict_mono_r29 hm.bracket.hqL hslope
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h2
  have h3eq : 3 ^ (qL * oddCount k n) = 3 ^ (oddCount k n * qL) := by rw [Nat.mul_comm qL]
  rw [h3eq] at h1
  have hlt := Nat.lt_trans h1 h2
  rcases Nat.lt_or_ge (oddCount k n * pL) (k * qL) with hok | hge
  · exact hok
  · exfalso
    have hge' : k * qL ≤ pL * oddCount k n := by rw [Nat.mul_comm pL]; exact hge
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hge'
    omega

/-- **4a. 一切正 Collatz 循环的无条件超精密 `log₂ 3` 下斜率（零 `xmin` 门槛、零 Rhin！）**：
    对**一切**闭合正循环（含 `n = 1`！）：
    `84 * S < 53 * k`、`50508 * S < 31867 * k` 且 **`357638239 * S < 225644606 * k`**（16 位有效数字！）！ -/
theorem cycle_universal_farey_lower_slope {k n : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n) :
    84 * oddCount k n < 53 * k ∧
    50508 * oddCount k n < 31867 * k ∧
    357638239 * oddCount k n < 225644606 * k := by
  have h1 := cycle_lower_slope_of_milestone farey_milestone_94 hcyc hS
  have h2 := cycle_lower_slope_of_milestone farey_milestone_47468 hcyc hS
  have h3 := cycle_lower_slope_of_milestone farey_milestone_623217985 hcyc hS
  refine ⟨by omega, by omega, by omega⟩

/-- **4b. 闭合循环精确无 `+1` 模 4 计数下界**：
    对一切闭合循环 `iterT k n = n`，`2 * oddCount k n ≤ k + countMod4Eq3 k n`！ -/
theorem cycle_two_mul_oddCount_le_add_mod4_eq3 {k n : Nat} (hcyc : iterT k n = n) :
    2 * oddCount k n ≤ k + countMod4Eq3 k n := by
  have hinv : ∀ m : Nat,
      iterT m n % 2 + 2 * oddCount m n ≤ n % 2 + m + countMod4Eq3 m n := by
    intro m
    induction m with
    | zero => simp [iterT, oddCount, countMod4Eq3]
    | succ m ih =>
      rw [iterT_succ_right]
      simp only [oddCount, parity, countMod4Eq3]
      by_cases hpar : iterT m n % 2 = 0
      · have hnot3 : ¬ (iterT m n % 4 = 3) := by omega
        simp only [hpar, hnot3, ↓reduceIte]
        have hlt2 : T (iterT m n) % 2 ≤ 1 := by omega
        omega
      · have hodd : iterT m n % 2 = 1 := by omega
        by_cases h4 : iterT m n % 4 = 3
        · simp only [hodd, h4, ↓reduceIte]
          have hlt2 : T (iterT m n) % 2 ≤ 1 := by omega
          omega
        · have h41 : iterT m n % 4 = 1 := by omega
          have hTeven : T (iterT m n) % 2 = 0 := by
            unfold T
            simp only [hpar, ite_false]
            omega
          simp only [hodd, h4, hTeven, ↓reduceIte]
          omega
  have h := hinv k
  rw [hcyc] at h
  omega

/-- **4c. 零 `k` 纯 `S` 二/三进制循环强下界主定理（100% 无条件、零 Rhin、零 `hsim`！）**：
    对一切非平凡闭合循环（`iterT k n = n, 1 ≤ S, ∀ j < k, xmin ≤ iterT j n`）：
    1. 只要 `27 ≤ xmin`（一切非平凡循环！）：
       **`115 * S + 53 * countMod4Eq3 k n < 53 * orbitS2Sum k n`**（`orbitS2Sum > 2.1698*S + C_{3 mod 4}`）；
    2. 只要 `1,203 ≤ xmin`：彻底消去 `k`，同时锁定：
       - **`273 * S < 41 * orbitS3Sum k n`**（`orbitS3Sum > 6.6585 * S`！）；
       - **`17 * S < 41 * countMod4Eq3 k n`**（`C_{3 mod 4} > 0.4146 * S`！）；
       - **`5616 * S < 2173 * orbitS2Sum k n`**（`orbitS2Sum > 2.5844 * S`！）；
    3. 只要 `99,858 ≤ xmin`：**`2038 * S < 306 * orbitS3Sum k n`**（`orbitS3Sum > 6.66013 * S`！）！ -/
theorem nontrivial_cycle_zero_k_s2_and_s3_bounds {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hge27 : 27 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    115 * oddCount k n + 53 * countMod4Eq3 k n < 53 * orbitS2Sum k n ∧
    (1203 ≤ xmin →
      273 * oddCount k n < 41 * orbitS3Sum k n ∧
      17 * oddCount k n < 41 * countMod4Eq3 k n ∧
      5616 * oddCount k n < 2173 * orbitS2Sum k n) ∧
    (99858 ≤ xmin → 2038 * oddCount k n < 306 * orbitS3Sum k n) := by
  have hk1 : 1 ≤ k := by
    cases k with
    | zero => simp [oddCount] at hS
    | succ _ => omega
  have hn_ge27 : 27 ≤ n := Nat.le_trans hge27 (by simpa [iterT] using hmin 0 hk1)
  have hlow := (cycle_universal_farey_lower_slope hcyc hS).1
  have hs2 := (cycle_all_ge9_sum_s2_strong_bound (by omega) hcyc
    (fun j hj _ => Nat.le_trans (by omega) (hmin j hj))).2.1
  have hs3 := (nontrivial_cycle_mod27_base3_triple_bound hcyc hS
    (fun j hj => Nat.le_trans hge27 (hmin j hj))).1
  have hmod4 := cycle_two_mul_oddCount_le_add_mod4_eq3 hcyc
  -- 注意 2*k ≥ oddCount k n（因 S ≤ k）
  have hSleK : oddCount k n ≤ k := by omega
  have hs2_115 : 115 * oddCount k n + 53 * countMod4Eq3 k n < 53 * orbitS2Sum k n := by
    omega
  refine ⟨hs2_115, ?_, ?_⟩
  · intro h1203
    have hcone := cycle_hercher_cone_94 hcyc hS h1203 hmin
    have hhi : k * 41 < oddCount k n * 65 := hcone.2.1
    refine ⟨by omega, by omega, by omega⟩
  · intro h99858
    have hcone := cycle_hercher_cone_971 hcyc hS h99858 hmin
    have hhi : k * 306 < oddCount k n * 485 := hcone.2.1
    omega

end CollatzResearch
