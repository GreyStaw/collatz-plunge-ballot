import CollatzResearch.EliahouDistinctProductAndBoundedRCollapse

/-!
# Round 27（半壁 II — 模块 36）：无枚举 Stern-Brocot / Farey 归纳塔、零 Rhin Eliahou-Hercher 渐近下界与 `b.r ≤ 47,467` 块坍缩（较 Round 26 拓宽 1,695 倍！）

本模块完全在纯 Lean 4 内核（仅依赖 `Init`，零 Mathlib、零 `sorry`、零 `native_decide`、零穷举、零 `PolyMinEKGrowth`）中，
建立 `log₂ 3` 的**纯代数幺模 Farey 归纳塔**与**30 位有理区间幂认证引擎**，一次性斩获半壁 II 两项重大无条件/锐化突破：

1. **纯 `Nat` 幺模 Farey 归纳塔与连分数部分商批量跃迁（零 Rhin、零穷举！）**：
   - `FareyBracket pL qL pU qU`：`1 ≤ qL ∧ 1 ≤ qU ∧ 2^pL < 3^qL ∧ 3^qU < 2^pU ∧ pU * qL = pL * qU + 1`；
   - `farey_upper_or_ge_sum`：任意 `1 ≤ S, 3^S < 2^k` 必满足 `(qL + qU ≤ S ∧ pL + pU ≤ k) ∨ S * pU ≤ k * qU`；
   - `farey_tower_step_L` / `farey_tower_step_U` / `farey_tower_repeat_L` / `farey_tower_repeat_U`：
     仅需端点不等式即可一次归纳认证连分数部分商 `a_n` 的全部 `t` 步，完全无需对 `r = 1, 2, ..., R - 1` 逐案枚举！
2. **纯 30 位有理区间认证器（零 `native_decide`、零大幂次内核展开！）**：
   - 仅以 20 位种子 `2^19 = 524288, 3^12 = 531441, 2^8 = 256, 3^5 = 243` 与精度分母 `D = 10^9`，
     通过 9 次连分数部分商跃迁 `[1; 1, 1, 2, 2, 3, 1, 5, 2, 23, 2]` 毫秒级认证三大 Farey 里程碑：
     - `farey_milestone_94`：`(84, 53) / (65, 41)`，`R = 94, c = 87`；
     - `farey_milestone_971`：`(1054, 665) / (485, 306)`，`R = 971, c = 978`；
     - `farey_milestone_47468`：`(50508, 31867) / (24727, 15601)`，`R = 47468, c = 59362`！
3. **无条件零 Rhin Eliahou-Hercher 渐近分数排除定理（零 Baker、零 Rhin、零穷举！）**：
   - `simple_cycle_zero_rhin_farey_lower_bound`：联合 Module 34 的 `simple_cycle_eliahou_pow9_bound`，
     任意简单非平凡闭合循环只要 `2 * c * (qL + qU) ≤ 3 * (2 * xmin - 5)`，立得 `qL + qU ≤ oddCount k n ∧ pL + pU ≤ k`：
     - `2729 ≤ xmin`（`< 2^12`）⇒ **`94 ≤ S ∧ 149 ≤ k`**（`simple_cycle_zero_rhin_S_ge_94`）；
     - `316550 ≤ xmin`（`< 2^19`）⇒ **`971 ≤ S ∧ 1539 ≤ k`**（`simple_cycle_zero_rhin_S_ge_971`）；
     - `940000000 ≤ xmin`（`< 2^30`，远低于 Barina `2^68`！）⇒ **`47468 ≤ S ∧ 75235 ≤ k`**（`simple_cycle_zero_rhin_S_ge_47468`）！
4. **一般 Farey 有限游程坍缩（`b.r ≤ 28` → `b.r ≤ 970` → `b.r ≤ 47,467`，拓宽 1,695 倍！）**：
   - `farey_bounded_r_cycle_collapse_of_log23`：在显式 Rhin 1987 条件 `Log23IrrationalityMeasure A C₁`（可取 `A = 14, C₁ = 458`）下，
     对一切满足 `∀ b ∈ b0 :: bs, b.r < R` 的高位长非平凡闭合循环（零冷度假设！），
     `expSumR` 指数坍缩 8.2 倍（`239 → 2*A + 1 = 29`），且扩张峰值下界锐化 7.9 倍至 **`P_exp ≥ L / 20.72`**（常数与 `R, c` 无关！）；
   - 实例化为 `bounded_r970_cycle_collapse_of_log23`（`b.r ≤ 970`）与 `bounded_r47467_cycle_collapse_of_log23`（`b.r ≤ 47,467`）！
-/

namespace CollatzResearch

/-! ## 第一节：纯 `Nat` 幺模 Farey 归纳塔与连分数部分商批量跃迁（零 Rhin、零穷举！） -/

/-- `log₂ 3` 的幺模 Farey 夹逼对：`2^pL < 3^qL`，`3^qU < 2^pU`，且 `pU * qL = pL * qU + 1`。 -/
structure FareyBracket (pL qL pU qU : Nat) : Prop where
  hqL : 1 ≤ qL
  hqU : 1 ≤ qU
  hL  : 2 ^ pL < 3 ^ qL
  hU  : 3 ^ qU < 2 ^ pU
  hdet : pU * qL = pL * qU + 1

/-- 上渐近最优性质：对一切 `1 ≤ r < R` 且 `3^r < 2^k`，均满足 `2^pU / 3^qU ≤ 2^k / 3^r`。 -/
def IsBestUpperUpTo (pU qU R : Nat) : Prop :=
  ∀ k r : Nat, 1 ≤ r → r < R → 3 ^ r < 2 ^ k → 2 ^ pU * 3 ^ r ≤ 2 ^ k * 3 ^ qU

private theorem pow_lt_pow_left_pos {a b : Nat} (hlt : a < b) :
    ∀ {n : Nat}, 1 ≤ n → a ^ n < b ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => simpa using hlt
    | succ k =>
      have hm := ih (by omega)
      rw [Nat.pow_succ a (k + 1), Nat.pow_succ b (k + 1)]
      have hpos : 0 < b ^ (k + 1) := Nat.pow_pos (by omega)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt hm))
        (Nat.mul_lt_mul_of_pos_left hlt hpos)

private theorem le_of_pow_le_pow {a b n : Nat} (hn : 1 ≤ n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hlt | hok
  · exfalso
    exact Nat.not_le_of_gt (pow_lt_pow_left_pos hlt hn) h
  · exact hok

private theorem lt_of_pow2_lt_pow2 {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · exfalso
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    omega

/-- **1a. 幺模 Farey 二分引理**：
    对任意幺模夹逼对 `(pL, qL), (pU, qU)` 与任意满足 `1 ≤ S, 3^S < 2^k` 的 `(k, S)`，
    要么 `(qL + qU ≤ S ∧ pL + pU ≤ k)`，要么 `S * pU ≤ k * qU`。 -/
theorem farey_upper_or_ge_sum {pL qL pU qU k S : Nat}
    (hfb : FareyBracket pL qL pU qU) (hS : 1 ≤ S) (h3lt2 : 3 ^ S < 2 ^ k) :
    (qL + qU ≤ S ∧ pL + pU ≤ k) ∨ S * pU ≤ k * qU := by
  have hpLS_lt : pL * S < k * qL := by
    have h1 : (2 ^ pL) ^ S < (3 ^ qL) ^ S := pow_lt_pow_left_pos hfb.hL hS
    have h2 : (3 ^ S) ^ qL < (2 ^ k) ^ qL := pow_lt_pow_left_pos h3lt2 hfb.hqL
    rw [← Nat.pow_mul 2 pL S, ← Nat.pow_mul 3 qL S] at h1
    rw [← Nat.pow_mul 3 S qL, ← Nat.pow_mul 2 k qL, Nat.mul_comm S qL] at h2
    exact lt_of_pow2_lt_pow2 (Nat.lt_trans h1 h2)
  rcases Nat.lt_or_ge (k * qU) (S * pU) with hlt | hge
  · left
    have hA : 1 ≤ k * qL - S * pL := by
      have : S * pL = pL * S := Nat.mul_comm S pL
      omega
    have hB : 1 ≤ S * pU - k * qU := by omega
    have hS_ge : qL + qU ≤ S := by
      have hid1 : S * (pU * qL) = S * (pL * qU + 1) := by rw [hfb.hdet]
      have h1 : qL * (S * pU) = S * (pU * qL) := by ac_rfl
      have h2 : qU * (S * pL) = S * (pL * qU) := by ac_rfl
      have h3 : qL * (k * qU) = qU * (k * qL) := by ac_rfl
      have hmulB : qL ≤ qL * (S * pU - k * qU) := Nat.le_mul_of_pos_right qL hB
      have hmulA : qU ≤ qU * (k * qL - S * pL) := Nat.le_mul_of_pos_right qU hA
      have hdB : qL * (S * pU - k * qU) + qL * (k * qU) = qL * (S * pU) := by
        rw [← Nat.mul_add]; congr 1; omega
      have hdA : qU * (k * qL - S * pL) + qU * (S * pL) = qU * (k * qL) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [Nat.mul_add, Nat.mul_one] at hid1
      omega
    have hk_ge : pL + pU ≤ k := by
      have hid1 : k * (pU * qL) = k * (pL * qU + 1) := by rw [hfb.hdet]
      have h1 : pU * (k * qL) = k * (pU * qL) := by ac_rfl
      have h2 : pL * (k * qU) = k * (pL * qU) := by ac_rfl
      have h3 : pL * (S * pU) = pU * (S * pL) := by ac_rfl
      have hmulB : pL ≤ pL * (S * pU - k * qU) := Nat.le_mul_of_pos_right pL hB
      have hmulA : pU ≤ pU * (k * qL - S * pL) := Nat.le_mul_of_pos_right pU hA
      have hdB : pL * (S * pU - k * qU) + pL * (k * qU) = pL * (S * pU) := by
        rw [← Nat.mul_add]; congr 1; omega
      have hdA : pU * (k * qL - S * pL) + pU * (S * pL) = pU * (k * qL) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [Nat.mul_add, Nat.mul_one] at hid1
      omega
    exact ⟨hS_ge, hk_ge⟩
  · right; exact hge

/-- 辅助引理：若 `3^qU < 2^pU`、`qU ≤ r` 且 `r * pU ≤ k * qU`，则 `2^pU * 3^r ≤ 2^k * 3^qU`。 -/
private theorem ratio_ge_of_slope_ge {pU qU k r : Nat}
    (hqU : 1 ≤ qU) (hU : 3 ^ qU < 2 ^ pU) (hr_ge : qU ≤ r) (hslope : r * pU ≤ k * qU) :
    2 ^ pU * 3 ^ r ≤ 2 ^ k * 3 ^ qU := by
  apply le_of_pow_le_pow hqU
  rw [Nat.mul_pow (2 ^ pU) (3 ^ r) qU, Nat.mul_pow (2 ^ k) (3 ^ qU) qU,
    ← Nat.pow_mul 2 pU qU, ← Nat.pow_mul 3 r qU, ← Nat.pow_mul 2 k qU, ← Nat.pow_mul 3 qU qU]
  let d := r - qU
  have hr_eq : r = qU + d := by dsimp only [d]; omega
  have h3d : 3 ^ (d * qU) ≤ 2 ^ (d * pU) := by
    rw [Nat.mul_comm d qU, Nat.mul_comm d pU, Nat.pow_mul 3 qU d, Nat.pow_mul 2 pU d]
    exact Nat.pow_le_pow_left (Nat.le_of_lt hU) d
  have h2comb : 2 ^ (pU * qU) * 3 ^ (d * qU) ≤ 2 ^ (k * qU) := by
    have h1 := Nat.mul_le_mul_left (2 ^ (pU * qU)) h3d
    have h2 : 2 ^ (pU * qU) * 2 ^ (d * pU) = 2 ^ (r * pU) := by
      rw [← Nat.pow_add 2 (pU * qU) (d * pU), hr_eq, Nat.add_mul, Nat.mul_comm pU qU]
    have h3 : 2 ^ (r * pU) ≤ 2 ^ (k * qU) := Nat.pow_le_pow_right (by decide : 0 < 2) hslope
    exact Nat.le_trans h1 (by rw [h2]; exact h3)
  have h3split : 3 ^ (r * qU) = 3 ^ (d * qU) * 3 ^ (qU * qU) := by
    rw [← Nat.pow_add 3 (d * qU) (qU * qU), hr_eq, Nat.add_mul, Nat.add_comm (qU * qU) (d * qU)]
  rw [h3split, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right (3 ^ (qU * qU)) h2comb

/-- **1b. Stern-Brocot 基座**：`L = (1, 1), U = (2, 1)`，覆盖 `1 ≤ r < 2`。 -/
theorem farey_tower_base : FareyBracket 1 1 2 1 ∧ IsBestUpperUpTo 2 1 2 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  intro k r hr1 hr2 h3lt2
  have hr_eq : r = 1 := by omega
  rw [hr_eq] at h3lt2 ⊢
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp at h3lt2
    · exact hge
  have h2le : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  exact Nat.mul_le_mul_right (3 ^ 1) h2le

/-- **1c. Stern-Brocot 左（下渐近）单步归纳引理**： -/
theorem farey_tower_step_L {pL qL pU qU : Nat}
    (hfb : FareyBracket pL qL pU qU)
    (hbest : IsBestUpperUpTo pU qU (qL + qU))
    (hmedL : 2 ^ (pL + pU) < 3 ^ (qL + qU)) :
    FareyBracket (pL + pU) (qL + qU) pU qU ∧ IsBestUpperUpTo pU qU (qL + qU + qU) := by
  have hfb' : FareyBracket (pL + pU) (qL + qU) pU qU := by
    refine ⟨by have := hfb.hqL; omega, hfb.hqU, hmedL, hfb.hU, ?_⟩
    rw [Nat.mul_add, Nat.add_mul, hfb.hdet, Nat.mul_comm pU qU]
    omega
  refine ⟨hfb', ?_⟩
  intro k r hr1 hrlt h3lt2
  rcases Nat.lt_or_ge r (qL + qU) with hlt | hge
  · exact hbest k r hr1 hlt h3lt2
  · have hdich := farey_upper_or_ge_sum hfb' hr1 h3lt2
    rcases hdich with ⟨hS_ge, _⟩ | hslope
    · omega
    · exact ratio_ge_of_slope_ge hfb.hqU hfb.hU (by omega) hslope

/-- **1d. Stern-Brocot 右（上渐近）单步归纳引理**： -/
theorem farey_tower_step_U {pL qL pU qU : Nat}
    (hfb : FareyBracket pL qL pU qU)
    (hbest : IsBestUpperUpTo pU qU (qL + qU))
    (hmedU : 3 ^ (qL + qU) < 2 ^ (pL + pU)) :
    FareyBracket pL qL (pL + pU) (qL + qU) ∧ IsBestUpperUpTo (pL + pU) (qL + qU) (qL + (qL + qU)) := by
  have hfb' : FareyBracket pL qL (pL + pU) (qL + qU) := by
    refine ⟨hfb.hqL, by have := hfb.hqU; omega, hfb.hL, hmedU, ?_⟩
    rw [Nat.add_mul, Nat.mul_add, hfb.hdet]
    omega
  refine ⟨hfb', ?_⟩
  intro k r hr1 hrlt h3lt2
  rcases Nat.lt_or_ge r (qL + qU) with hlt | hge
  · have hprev := hbest k r hr1 hlt h3lt2
    have hmul := Nat.mul_le_mul (Nat.le_of_lt hfb.hL) hprev
    have hL : 2 ^ pL * (2 ^ pU * 3 ^ r) = 2 ^ (pL + pU) * 3 ^ r := by
      rw [Nat.pow_add 2 pL pU]; ac_rfl
    have hR : 3 ^ qL * (2 ^ k * 3 ^ qU) = 2 ^ k * 3 ^ (qL + qU) := by
      rw [Nat.pow_add 3 qL qU]; ac_rfl
    rw [hL, hR] at hmul
    exact hmul
  · have hdich := farey_upper_or_ge_sum hfb' hr1 h3lt2
    rcases hdich with ⟨hS_ge, _⟩ | hslope
    · omega
    · exact ratio_ge_of_slope_ge hfb'.hqU hfb'.hU hge hslope

/-- **1e. 连分数部分商批量左跃迁引理（一次认证 `t` 步 L-跃迁，仅需检查最终端点！）**： -/
theorem farey_tower_repeat_L {pL qL pU qU : Nat} :
    ∀ t : Nat,
      FareyBracket pL qL pU qU →
      IsBestUpperUpTo pU qU (qL + qU) →
      2 ^ (pL + t * pU) < 3 ^ (qL + t * qU) →
      FareyBracket (pL + t * pU) (qL + t * qU) pU qU ∧
        IsBestUpperUpTo pU qU (qL + t * qU + qU) := by
  intro t
  induction t with
  | zero =>
    intro hfb hbest _
    simpa using And.intro hfb hbest
  | succ m ih =>
    intro hfb hbest hend
    have hprev_end : 2 ^ (pL + m * pU) < 3 ^ (qL + m * qU) := by
      have h1 : 2 ^ (pL + m * pU) * 3 ^ qU < 2 ^ (pL + m * pU) * 2 ^ pU :=
        Nat.mul_lt_mul_of_pos_left hfb.hU (Nat.pow_pos (by decide))
      have h2 : 2 ^ (pL + m * pU) * 2 ^ pU = 2 ^ (pL + (m + 1) * pU) := by
        rw [← Nat.pow_add 2 (pL + m * pU) pU]
        congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
      have h3 : 3 ^ (qL + (m + 1) * qU) = 3 ^ (qL + m * qU) * 3 ^ qU := by
        rw [← Nat.pow_add 3 (qL + m * qU) qU]
        congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
      have hlt : 2 ^ (pL + m * pU) * 3 ^ qU < 3 ^ (qL + m * qU) * 3 ^ qU :=
        Nat.lt_trans h1 (by rw [h2, ← h3]; exact hend)
      exact Nat.lt_of_mul_lt_mul_right hlt
    rcases ih hfb hbest hprev_end with ⟨hfbm, hbestm⟩
    have hstep := farey_tower_step_L hfbm hbestm (by
      have hp : pL + m * pU + pU = pL + (m + 1) * pU := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hq : qL + m * qU + qU = qL + (m + 1) * qU := by rw [Nat.add_mul, Nat.one_mul]; omega
      rwa [hp, hq])
    have hp : pL + m * pU + pU = pL + (m + 1) * pU := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hq : qL + m * qU + qU = qL + (m + 1) * qU := by rw [Nat.add_mul, Nat.one_mul]; omega
    rwa [hp, hq] at hstep

private theorem farey_tower_repeat_L_eq {pL qL pU qU t pL' qL' R' : Nat}
    (hfb : FareyBracket pL qL pU qU)
    (hbest : IsBestUpperUpTo pU qU (qL + qU))
    (hp : pL + t * pU = pL') (hq : qL + t * qU = qL') (hR : qL' + qU = R')
    (hend : 2 ^ pL' < 3 ^ qL') :
    FareyBracket pL' qL' pU qU ∧ IsBestUpperUpTo pU qU R' := by
  subst hp; subst hq; subst hR
  exact farey_tower_repeat_L t hfb hbest hend

/-- **1f. 连分数部分商批量右跃迁引理（一次认证 `t` 步 U-跃迁，仅需检查最终端点！）**： -/
theorem farey_tower_repeat_U {pL qL pU qU : Nat} :
    ∀ t : Nat,
      FareyBracket pL qL pU qU →
      IsBestUpperUpTo pU qU (qL + qU) →
      3 ^ (qU + t * qL) < 2 ^ (pU + t * pL) →
      FareyBracket pL qL (pU + t * pL) (qU + t * qL) ∧
        IsBestUpperUpTo (pU + t * pL) (qU + t * qL) (qL + (qU + t * qL)) := by
  intro t
  induction t with
  | zero =>
    intro hfb hbest _
    simpa using And.intro hfb hbest
  | succ m ih =>
    intro hfb hbest hend
    have hprev_end : 3 ^ (qU + m * qL) < 2 ^ (pU + m * pL) := by
      have h1 : 3 ^ (qU + m * qL) * 2 ^ pL < 3 ^ (qU + m * qL) * 3 ^ qL :=
        Nat.mul_lt_mul_of_pos_left hfb.hL (Nat.pow_pos (by decide))
      have h2 : 3 ^ (qU + m * qL) * 3 ^ qL = 3 ^ (qU + (m + 1) * qL) := by
        rw [← Nat.pow_add 3 (qU + m * qL) qL]
        congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
      have h3 : 2 ^ (pU + (m + 1) * pL) = 2 ^ (pU + m * pL) * 2 ^ pL := by
        rw [← Nat.pow_add 2 (pU + m * pL) pL]
        congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
      have hlt : 3 ^ (qU + m * qL) * 2 ^ pL < 2 ^ (pU + m * pL) * 2 ^ pL :=
        Nat.lt_trans h1 (by rw [h2, ← h3]; exact hend)
      exact Nat.lt_of_mul_lt_mul_right hlt
    rcases ih hfb hbest hprev_end with ⟨hfbm, hbestm⟩
    have hstep := farey_tower_step_U hfbm hbestm (by
      have hp : pL + (pU + m * pL) = pU + (m + 1) * pL := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hq : qL + (qU + m * qL) = qU + (m + 1) * qL := by rw [Nat.add_mul, Nat.one_mul]; omega
      rwa [hp, hq])
    have hp : pL + (pU + m * pL) = pU + (m + 1) * pL := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hq : qL + (qU + m * qL) = qU + (m + 1) * qL := by rw [Nat.add_mul, Nat.one_mul]; omega
    rwa [hp, hq] at hstep

private theorem farey_tower_repeat_U_eq {pL qL pU qU t pU' qU' R' : Nat}
    (hfb : FareyBracket pL qL pU qU)
    (hbest : IsBestUpperUpTo pU qU (qL + qU))
    (hp : pU + t * pL = pU') (hq : qU + t * qL = qU') (hR : qL + qU' = R')
    (hend : 3 ^ qU' < 2 ^ pU') :
    FareyBracket pL qL pU' qU' ∧ IsBestUpperUpTo pU' qU' R' := by
  subst hp; subst hq; subst hR
  exact farey_tower_repeat_U t hfb hbest hend

/-- **1g. 由 `S ≥ qL + qU` 同步推出 `k ≥ pL + pU`（纯代数证明！）**： -/
theorem farey_oddCount_ge_implies_k_ge {pL qL pU qU k S : Nat}
    (hfb : FareyBracket pL qL pU qU) (hU2 : 2 ^ pU < 2 * 3 ^ qU)
    (hS_ge : qL + qU ≤ S) (h3lt2 : 3 ^ S < 2 ^ k) :
    pL + pU ≤ k := by
  have hp_pos : 1 ≤ pL + pU := by
    have hpU_pos : 1 ≤ pU := by
      rcases Nat.eq_zero_or_pos pU with h0 | hpos
      · exfalso
        have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) hfb.hqU
        have hU := hfb.hU
        rw [h0] at hU
        simp at h3 hU
        omega
      · exact hpos
    omega
  have h2lt3 : 2 ^ (pL + pU - 1) < 3 ^ (qL + qU) := by
    have hmul : 2 ^ pL * 2 ^ pU < 3 ^ qL * (2 * 3 ^ qU) :=
      Nat.mul_lt_mul_of_lt_of_lt hfb.hL hU2
    have hL : 2 ^ pL * 2 ^ pU = 2 * 2 ^ (pL + pU - 1) := by
      rw [← Nat.pow_add 2 pL pU]
      have hsp : pL + pU = (pL + pU - 1) + 1 := by omega
      conv => lhs; rw [hsp, Nat.pow_succ]
      ac_rfl
    have hR : 3 ^ qL * (2 * 3 ^ qU) = 2 * 3 ^ (qL + qU) := by
      rw [Nat.pow_add 3 qL qU]; ac_rfl
    rw [hL, hR] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h3le : 3 ^ (qL + qU) ≤ 3 ^ S := Nat.pow_le_pow_right (by decide : 0 < 3) hS_ge
  have hlt := lt_of_pow2_lt_pow2 (Nat.lt_trans (Nat.lt_of_lt_of_le h2lt3 h3le) h3lt2)
  omega

/-! ## 第二节：30 位有理区间幂认证引擎与三大 `log₂ 3` Farey 里程碑（零 `native_decide`！） -/

/-- `2^p / 3^q ∈ [lo / D, hi / D]` 的无除法纯 `Nat` 精确夹逼结构（避免内核展开大幂次）。 -/
structure Pow23Bracket (p q D lo hi : Nat) : Prop where
  hlo : lo * 3 ^ q ≤ D * 2 ^ p
  hhi : D * 2 ^ p ≤ hi * 3 ^ q

private theorem pow23Bracket_mul {p1 q1 p2 q2 p3 q3 D lo1 hi1 lo2 hi2 lo3 hi3 : Nat}
    (hD : 0 < D) (hp : p1 + p2 = p3) (hq : q1 + q2 = q3)
    (h1 : Pow23Bracket p1 q1 D lo1 hi1) (h2 : Pow23Bracket p2 q2 D lo2 hi2)
    (hlo : D * lo3 ≤ lo1 * lo2) (hhi : hi1 * hi2 ≤ D * hi3) :
    Pow23Bracket p3 q3 D lo3 hi3 := by
  subst hp; subst hq
  constructor
  · have hm := Nat.mul_le_mul h1.hlo h2.hlo
    have hlo' := Nat.mul_le_mul_right (3 ^ (q1 + q2)) hlo
    have hL : D * lo3 * 3 ^ (q1 + q2) = D * (lo3 * 3 ^ (q1 + q2)) := by ac_rfl
    have hM : lo1 * lo2 * 3 ^ (q1 + q2) = (lo1 * 3 ^ q1) * (lo2 * 3 ^ q2) := by
      rw [Nat.pow_add 3 q1 q2]; ac_rfl
    have hR : (D * 2 ^ p1) * (D * 2 ^ p2) = D * (D * 2 ^ (p1 + p2)) := by
      rw [Nat.pow_add 2 p1 p2]; ac_rfl
    rw [hL, hM] at hlo'
    rw [hR] at hm
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hlo' hm) hD
  · have hm := Nat.mul_le_mul h1.hhi h2.hhi
    have hhi' := Nat.mul_le_mul_right (3 ^ (q1 + q2)) hhi
    have hL : (D * 2 ^ p1) * (D * 2 ^ p2) = D * (D * 2 ^ (p1 + p2)) := by
      rw [Nat.pow_add 2 p1 p2]; ac_rfl
    have hM : (hi1 * 3 ^ q1) * (hi2 * 3 ^ q2) = hi1 * hi2 * 3 ^ (q1 + q2) := by
      rw [Nat.pow_add 3 q1 q2]; ac_rfl
    have hR : D * hi3 * 3 ^ (q1 + q2) = D * (hi3 * 3 ^ (q1 + q2)) := by ac_rfl
    rw [hL, hM] at hm
    rw [hR] at hhi'
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hm hhi') hD

private theorem pow23Bracket_lt_one {p q D lo hi : Nat}
    (hb : Pow23Bracket p q D lo hi) (hhi : hi < D) :
    2 ^ p < 3 ^ q := by
  have h1 : hi * 3 ^ q < D * 3 ^ q :=
    Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide))
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hb.hhi h1)

private theorem pow23Bracket_gt_one {p q D lo hi : Nat}
    (hb : Pow23Bracket p q D lo hi) (hlo : D < lo) :
    3 ^ q < 2 ^ p := by
  have h1 : D * 3 ^ q < lo * 3 ^ q :=
    Nat.mul_lt_mul_of_pos_right hlo (Nat.pow_pos (by decide))
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h1 hb.hlo)

private theorem pow23Bracket_lt_two {p q D lo hi : Nat}
    (hb : Pow23Bracket p q D lo hi) (hhi : hi < 2 * D) :
    2 ^ p < 2 * 3 ^ q := by
  have h1 : hi * 3 ^ q < (2 * D) * 3 ^ q :=
    Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide))
  have h2 : (2 * D) * 3 ^ q = D * (2 * 3 ^ q) := by ac_rfl
  rw [h2] at h1
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hb.hhi h1)

private theorem pow23Bracket_cold_margin {p q D lo hi c : Nat}
    (hD : 0 < D) (hb : Pow23Bracket p q D lo hi) (hm : (c + 1) * D ≤ c * lo) :
    (c + 1) * 3 ^ q ≤ c * 2 ^ p := by
  have h1 : D * ((c + 1) * 3 ^ q) ≤ c * (lo * 3 ^ q) := by
    have hL : D * ((c + 1) * 3 ^ q) = (c + 1) * D * 3 ^ q := by ac_rfl
    have hR : c * (lo * 3 ^ q) = c * lo * 3 ^ q := by ac_rfl
    rw [hL, hR]
    exact Nat.mul_le_mul_right (3 ^ q) hm
  have h2 : c * (lo * 3 ^ q) ≤ D * (c * 2 ^ p) := by
    have hR : D * (c * 2 ^ p) = c * (D * 2 ^ p) := by ac_rfl
    rw [hR]
    exact Nat.mul_le_mul_left c hb.hlo
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) hD

private abbrev D9 : Nat := 1000000000

private theorem bracket_19_12 : Pow23Bracket 19 12 D9 986540368 986540369 :=
  ⟨by decide, by decide⟩

private theorem bracket_8_5 : Pow23Bracket 8 5 D9 1053497942 1053497943 :=
  ⟨by decide, by decide⟩

private theorem bracket_38_24 : Pow23Bracket 38 24 D9 973261897 973261900 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_19_12 bracket_19_12 (by decide) (by decide)

private theorem bracket_57_36 : Pow23Bracket 57 36 D9 960162150 960162154 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_38_24 bracket_19_12 (by decide) (by decide)

private theorem bracket_65_41 : Pow23Bracket 65 41 D9 1011528849 1011528855 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_57_36 bracket_8_5 (by decide) (by decide)

private theorem bracket_84_53 : Pow23Bracket 84 53 D9 997914042 997914050 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_65_41 bracket_19_12 (by decide) (by decide)

private theorem bracket_168_106 : Pow23Bracket 168 106 D9 995832435 995832452 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_84_53 bracket_84_53 (by decide) (by decide)

private theorem bracket_336_212 : Pow23Bracket 336 212 D9 991682238 991682273 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_168_106 bracket_168_106 (by decide) (by decide)

private theorem bracket_420_265 : Pow23Bracket 420 265 D9 989613630 989613674 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_336_212 bracket_84_53 (by decide) (by decide)

private theorem bracket_485_306 : Pow23Bracket 485 306 D9 1001022736 1001022787 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_420_265 bracket_65_41 (by decide) (by decide)

private theorem bracket_970_612 : Pow23Bracket 970 612 D9 1002046517 1002046621 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_485_306 bracket_485_306 (by decide) (by decide)

private theorem bracket_1054_665 : Pow23Bracket 1054 665 D9 999956290 999956402 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_970_612 bracket_84_53 (by decide) (by decide)

private theorem bracket_2108_1330 : Pow23Bracket 2108 1330 D9 999912581 999912806 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_1054_665 bracket_1054_665 (by decide) (by decide)

private theorem bracket_4216_2660 : Pow23Bracket 4216 2660 D9 999825169 999825620 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_2108_1330 bracket_2108_1330 (by decide) (by decide)

private theorem bracket_8432_5320 : Pow23Bracket 8432 5320 D9 999650368 999651271 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_4216_2660 bracket_4216_2660 (by decide) (by decide)

private theorem bracket_16864_10640 : Pow23Bracket 16864 10640 D9 999300858 999302664 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_8432_5320 bracket_8432_5320 (by decide) (by decide)

private theorem bracket_21080_13300 : Pow23Bracket 21080 13300 D9 999126149 999128406 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_16864_10640 bracket_4216_2660 (by decide) (by decide)

private theorem bracket_23188_14630 : Pow23Bracket 23188 14630 D9 999038806 999041288 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_21080_13300 bracket_2108_1330 (by decide) (by decide)

private theorem bracket_24242_15295 : Pow23Bracket 24242 15295 D9 998995138 998997732 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_23188_14630 bracket_1054_665 (by decide) (by decide)

private theorem bracket_24727_15601 : Pow23Bracket 24727 15601 D9 1000016846 1000019494 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_24242_15295 bracket_485_306 (by decide) (by decide)

private theorem bracket_49454_31202 : Pow23Bracket 49454 31202 D9 1000033692 1000038989 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_24727_15601 bracket_24727_15601 (by decide) (by decide)

private theorem bracket_50508_31867 : Pow23Bracket 50508 31867 D9 999989980 999995390 :=
  pow23Bracket_mul (by decide) rfl rfl bracket_49454_31202 bracket_1054_665 (by decide) (by decide)

/-- `log₂ 3` 完整 Farey 里程碑结构（封装所有大指数不等式，避免类型统一时触发内核大幂次求值）。 -/
structure FareyMilestone (pL qL pU qU R c : Nat) : Prop where
  bracket : FareyBracket pL qL pU qU
  best    : IsBestUpperUpTo pU qU R
  hR      : qL + qU = R
  hmargin : (c + 1) * 3 ^ qU ≤ c * 2 ^ pU
  hltTwo  : 2 ^ pU < 2 * 3 ^ qU

private theorem farey_milestone_advance {pL qL pU qU R c tU tL pU' qU' pL' qL' R' c' D loU hiU loL hiL : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (hD : 0 < D)
    (hpU : pU + tU * pL = pU') (hqU : qU + tU * qL = qU')
    (hpL : pL + tL * pU' = pL') (hqL : qL + tL * qU' = qL')
    (hR' : qL' + qU' = R')
    (hbU : Pow23Bracket pU' qU' D loU hiU)
    (hbL : Pow23Bracket pL' qL' D loL hiL)
    (hUgt : D < loU) (hLlt : hiL < D)
    (hcm : (c' + 1) * D ≤ c' * loU) (hlt2 : hiU < 2 * D) :
    FareyMilestone pL' qL' pU' qU' R' c' := by
  have hbest0 : IsBestUpperUpTo pU qU (qL + qU) := by rw [hm.hR]; exact hm.best
  have hU : 3 ^ qU' < 2 ^ pU' := pow23Bracket_gt_one hbU hUgt
  have sU := farey_tower_repeat_U_eq (t := tU) hm.bracket hbest0 hpU hqU rfl hU
  have hL : 2 ^ pL' < 3 ^ qL' := pow23Bracket_lt_one hbL hLlt
  have sL := farey_tower_repeat_L_eq (t := tL) sU.1 sU.2 hpL hqL hR' hL
  exact ⟨sL.1, sL.2, hR',
    pow23Bracket_cold_margin hD hbU hcm,
    pow23Bracket_lt_two hbU hlt2⟩

/-- **2a. Farey 里程碑 1（`R = 94, c = 87`）**：
    `(84, 53)` 与 `(65, 41)` 构成 `log₂ 3` 幺模 Farey 夹逼对，覆盖全部 `1 ≤ r ≤ 93`！ -/
theorem farey_milestone_94 : FareyMilestone 84 53 65 41 94 87 := by
  have s1 := farey_tower_repeat_L_eq (t := 1) farey_tower_base.1 farey_tower_base.2 rfl rfl rfl (by decide)
  have s2 := farey_tower_repeat_U_eq (t := 2) s1.1 s1.2 rfl rfl rfl (by decide)
  have s3 := farey_tower_repeat_L_eq (t := 2) s2.1 s2.2 rfl rfl rfl (by decide)
  have m19 : FareyMilestone 19 12 8 5 17 19 :=
    ⟨s3.1, s3.2, rfl, by decide, by decide⟩
  exact farey_milestone_advance (tU := 3) (tL := 1) m19 (by decide)
    rfl rfl rfl rfl rfl bracket_65_41 bracket_84_53
    (by decide) (by decide) (by decide) (by decide)

/-- **2b. Farey 里程碑 2（`R = 971, c = 978`）**：
    `(1054, 665)` 与 `(485, 306)` 构成 `log₂ 3` 幺模 Farey 夹逼对，覆盖全部 `1 ≤ r ≤ 970`！ -/
theorem farey_milestone_971 : FareyMilestone 1054 665 485 306 971 978 :=
  farey_milestone_advance (tU := 5) (tL := 2) farey_milestone_94 (by decide)
    rfl rfl rfl rfl rfl bracket_485_306 bracket_1054_665
    (by decide) (by decide) (by decide) (by decide)

/-- **2c. Farey 里程碑 3（`R = 47,468, c = 59,362`）**：
    `(50508, 31867)` 与 `(24727, 15601)` 构成 `log₂ 3` 幺模 Farey 夹逼对，
    一次性覆盖全部 `1 ≤ r ≤ 47,467`（零 `native_decide`、零穷举！）！ -/
theorem farey_milestone_47468 : FareyMilestone 50508 31867 24727 15601 47468 59362 :=
  farey_milestone_advance (tU := 23) (tL := 2) farey_milestone_971 (by decide)
    rfl rfl rfl rfl rfl bracket_24727_15601 bracket_50508_31867
    (by decide) (by decide) (by decide) (by decide)

/-! ## 第三节：无条件零 Rhin Eliahou-Hercher 渐近分数排除定理（零 Baker、零 Rhin、零穷举！） -/

private theorem orbitOddList_length_eq (k n : Nat) :
    (orbitOddList k n).length = oddCount k n := by
  induction k with
  | zero => simp [orbitOddList, oddCount]
  | succ m ih =>
    simp only [orbitOddList, oddCount, parity]
    by_cases hodd : iterT m n % 2 = 1
    · simp only [hodd, ↓reduceIte, List.length_cons]
      omega
    · simp only [hodd, ↓reduceIte]
      have h0 : iterT m n % 2 = 0 := by omega
      rw [h0, Nat.add_zero]
      exact ih

private theorem orbitOddList_pos_all (k n : Nat) (hn : 1 ≤ n) :
    ∀ x ∈ orbitOddList k n, 1 ≤ x := by
  induction k with
  | zero => intro x hx; simp [orbitOddList] at hx
  | succ m ih =>
    intro x hx
    simp only [orbitOddList] at hx
    by_cases hodd : iterT m n % 2 = 1
    · simp only [hodd, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact iterT_pos m hn
      · exact ih x hmem
    · simp only [hodd, ↓reduceIte] at hx
      exact ih x hx

private theorem prodList_pos_of_all_ge1 :
    ∀ l : List Nat, (∀ x ∈ l, 1 ≤ x) → 0 < prodList l := by
  intro l
  induction l with
  | nil => intro _; simp [prodList]
  | cons x xs ih =>
    intro hall
    simp only [prodList]
    exact Nat.mul_pos (hall x (List.mem_cons_self _ _))
      (ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)))

private theorem list_prod3_lt_threeMulAddOne :
    ∀ l : List Nat, 1 ≤ l.length → (∀ x ∈ l, 1 ≤ x) →
      3 ^ l.length * prodList l < prodThreeMulAddOne l := by
  intro l
  induction l with
  | nil => intro h _; simp at h
  | cons x xs ih =>
    intro _ hall
    have hx1 : 1 ≤ x := hall x (List.mem_cons_self _ _)
    simp only [List.length_cons, prodList, prodThreeMulAddOne, Nat.pow_succ]
    cases xs with
    | nil =>
      simp only [List.length_nil, Nat.pow_zero, Nat.one_mul, prodList, prodThreeMulAddOne, Nat.mul_one]
      omega
    | cons y ys =>
      have hrec := ih (by simp) (fun z hz => hall z (List.mem_cons_of_mem _ hz))
      have h1 : 3 * x < 3 * x + 1 := by omega
      have hpos : 0 < 3 ^ (y :: ys).length * prodList (y :: ys) :=
        Nat.mul_pos (Nat.pow_pos (by decide))
          (prodList_pos_of_all_ge1 (y :: ys) (fun z hz => hall z (List.mem_cons_of_mem _ hz)))
      have hre : 3 ^ (y :: ys).length * 3 * (x * prodList (y :: ys)) =
          (3 * x) * (3 ^ (y :: ys).length * prodList (y :: ys)) := by ac_rfl
      rw [hre]
      exact Nat.lt_trans
        (Nat.mul_lt_mul_of_pos_right h1 hpos)
        (Nat.mul_lt_mul_of_pos_left hrec (by omega))

private theorem cycle_pow3_lt_pow2 {k n : Nat}
    (hn : 1 ≤ n) (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n) :
    3 ^ oddCount k n < 2 ^ k := by
  have hprod := cycle_odd_product_identity hn hcyc
  have hlt := list_prod3_lt_threeMulAddOne (orbitOddList k n)
    (by rw [orbitOddList_length_eq]; exact hS)
    (orbitOddList_pos_all k n hn)
  rw [orbitOddList_length_eq, ← hprod] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **3a. 通用无条件零 Rhin Eliahou-Farey 排除主定理**：
    对任意简单非平凡闭合循环与任意 `log₂ 3` Farey 里程碑 `FareyMilestone pL qL pU qU R c`，
    只要极小值满足 `2 * c * R ≤ 3 * (2 * xmin - 5)`，
    **无需任何 Baker/Rhin 无理度假设**，直接强制 **`R ≤ oddCount k n ∧ pL + pU ≤ k`**！ -/
theorem simple_cycle_zero_rhin_farey_lower_bound {pL qL pU qU R c k n xmin : Nat}
    (hm : FareyMilestone pL qL pU qU R c)
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hxm : 3 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n)
    (hthresh : 2 * c * R ≤ 3 * (2 * xmin - 5)) :
    R ≤ oddCount k n ∧ pL + pU ≤ k := by
  have hk_pos : 1 ≤ k := by
    cases k with
    | zero => simp [oddCount] at hS
    | succ _ => omega
  have hn_ge : 3 ≤ n := by
    have := hmin 0 hk_pos
    simpa [iterT] using (by omega : 3 ≤ iterT 0 n)
  have hlin := (simple_cycle_eliahou_pow9_bound hcyc hS hsim hxm hmin).2
  have h3lt2 : 3 ^ oddCount k n < 2 ^ k := cycle_pow3_lt_pow2 (by omega) hcyc hS
  have hS_ge : R ≤ oddCount k n := by
    rcases Nat.lt_or_ge (oddCount k n) R with hS_lt | hS_ok
    · exfalso
      have hrat := hm.best k (oddCount k n) hS hS_lt h3lt2
      have hmul1 : (c + 1) * 3 ^ qU * 3 ^ oddCount k n ≤ c * 2 ^ pU * 3 ^ oddCount k n :=
        Nat.mul_le_mul_right (3 ^ oddCount k n) hm.hmargin
      have hmul2 : c * (2 ^ pU * 3 ^ oddCount k n) ≤ c * (2 ^ k * 3 ^ qU) :=
        Nat.mul_le_mul_left c hrat
      have hL1 : (c + 1) * 3 ^ qU * 3 ^ oddCount k n = 3 ^ qU * ((c + 1) * 3 ^ oddCount k n) := by ac_rfl
      have hM1 : c * 2 ^ pU * 3 ^ oddCount k n = c * (2 ^ pU * 3 ^ oddCount k n) := by ac_rfl
      have hR1 : c * (2 ^ k * 3 ^ qU) = 3 ^ qU * (c * 2 ^ k) := by ac_rfl
      rw [hL1, hM1] at hmul1
      rw [hR1] at hmul2
      have hcs : (c + 1) * 3 ^ oddCount k n ≤ c * 2 ^ k :=
        Nat.le_of_mul_le_mul_left (Nat.le_trans hmul1 hmul2) (Nat.pow_pos (by decide))
      have hdiff : 3 ^ oddCount k n ≤ c * (2 ^ k - 3 ^ oddCount k n) := by
        rw [Nat.add_mul, Nat.one_mul] at hcs
        rw [Nat.mul_sub_left_distrib]
        omega
      have h1 : 3 ^ oddCount k n * (3 * (2 * xmin - 5)) ≤
          c * (3 * (2 ^ k - 3 ^ oddCount k n) * (2 * xmin - 5)) := by
        have hm1 := Nat.mul_le_mul_right (3 * (2 * xmin - 5)) hdiff
        have hR : c * (2 ^ k - 3 ^ oddCount k n) * (3 * (2 * xmin - 5)) =
            c * (3 * (2 ^ k - 3 ^ oddCount k n) * (2 * xmin - 5)) := by ac_rfl
        rwa [hR] at hm1
      have h2 : c * (3 * (2 ^ k - 3 ^ oddCount k n) * (2 * xmin - 5)) <
          c * (3 ^ oddCount k n * (2 * oddCount k n)) := by
        have hc_pos : 0 < c := by
          rcases Nat.eq_zero_or_pos c with rfl | hp
          · have hmarg := hm.hmargin
            simp at hmarg
            have := Nat.pow_pos (a := 3) (n := qU) (by decide)
            omega
          · exact hp
        exact Nat.mul_lt_mul_of_pos_left hlin hc_pos
      have h3 := Nat.lt_of_le_of_lt h1 h2
      have hR2 : c * (3 ^ oddCount k n * (2 * oddCount k n)) =
          3 ^ oddCount k n * (2 * c * oddCount k n) := by ac_rfl
      rw [hR2] at h3
      have h4 : 3 * (2 * xmin - 5) < 2 * c * oddCount k n := Nat.lt_of_mul_lt_mul_left h3
      have h5 : 2 * c * oddCount k n ≤ 2 * c * R :=
        Nat.mul_le_mul_left (2 * c) (Nat.le_of_lt hS_lt)
      omega
    · exact hS_ok
  exact ⟨hS_ge, farey_oddCount_ge_implies_k_ge hm.bracket hm.hltTwo (by rw [hm.hR]; exact hS_ge) h3lt2⟩

/-- **3b. 零 Rhin 里程碑 1**：任意极小值 `≥ 2,729`（`< 2^12`）的简单非平凡循环必含 **`S ≥ 94, k ≥ 149`**！ -/
theorem simple_cycle_zero_rhin_S_ge_94 {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hxm : 2729 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    94 ≤ oddCount k n ∧ 149 ≤ k :=
  simple_cycle_zero_rhin_farey_lower_bound farey_milestone_94
    hcyc hS hsim (by omega) hmin (by omega)

/-- **3c. 零 Rhin 里程碑 2**：任意极小值 `≥ 316,550`（`< 2^19`）的简单非平凡循环必含 **`S ≥ 971, k ≥ 1,539`**！ -/
theorem simple_cycle_zero_rhin_S_ge_971 {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hxm : 316550 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    971 ≤ oddCount k n ∧ 1539 ≤ k :=
  simple_cycle_zero_rhin_farey_lower_bound farey_milestone_971
    hcyc hS hsim (by omega) hmin (by omega)

/-- **3d. 零 Rhin 里程碑 3（旗舰定理）**：
    任意极小值 `≥ 940,000,000`（`< 2^30`，比 Barina `2^68` 门槛低 11 个数量级！）的简单非平凡循环，
    **无需任何 Rhin/Baker 无理度假设、零穷举**，必含 **`47,468 ≤ oddCount k n ∧ 75,235 ≤ k`**！ -/
theorem simple_cycle_zero_rhin_S_ge_47468 {k n xmin : Nat}
    (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hxm : 940000000 ≤ xmin) (hmin : ∀ j < k, xmin ≤ iterT j n) :
    47468 ≤ oddCount k n ∧ 75235 ≤ k :=
  simple_cycle_zero_rhin_farey_lower_bound farey_milestone_47468
    hcyc hS hsim (by omega) hmin (by omega)

/-! ## 第四节：一般 Farey 有限游程坍缩（`b.r ≤ 28` → `b.r ≤ 970` → `b.r ≤ 47,467`，拓宽 1,695 倍！） -/

/-- **4a. 一般 Farey 收缩-冷引理（零逐案枚举！）**：
    若 `IsBestUpperUpTo pU qU R` 且 `(c + 1) * 3^qU ≤ c * 2^pU`，
    则一切满足 `1 ≤ b.r < R` 的斜率收缩块（`3^b.r < 2^(b.r + b.e)`）均自动为 `c`-冷块！ -/
theorem farey_contractive_is_cold {pU qU R c : Nat}
    (hbest : IsBestUpperUpTo pU qU R)
    (hmarg : (c + 1) * 3 ^ qU ≤ c * 2 ^ pU)
    (b : Block) (hr1 : 1 ≤ b.r) (hrR : b.r < R) (hcon : 3 ^ b.r < 2 ^ (b.r + b.e)) :
    IsColdBlock c b := by
  have hrat := hbest (b.r + b.e) b.r hr1 hrR hcon
  have hmul1 : (c + 1) * 3 ^ qU * 3 ^ b.r ≤ c * 2 ^ pU * 3 ^ b.r :=
    Nat.mul_le_mul_right (3 ^ b.r) hmarg
  have hmul2 : c * (2 ^ pU * 3 ^ b.r) ≤ c * (2 ^ (b.r + b.e) * 3 ^ qU) :=
    Nat.mul_le_mul_left c hrat
  have hL : (c + 1) * 3 ^ qU * 3 ^ b.r = 3 ^ qU * ((c + 1) * 3 ^ b.r) := by ac_rfl
  have hM : c * 2 ^ pU * 3 ^ b.r = c * (2 ^ pU * 3 ^ b.r) := by ac_rfl
  have hR : c * (2 ^ (b.r + b.e) * 3 ^ qU) = 3 ^ qU * (c * 2 ^ (b.r + b.e)) := by ac_rfl
  rw [hL, hM] at hmul1
  rw [hR] at hmul2
  have hle : (c + 1) * 3 ^ b.r ≤ c * 2 ^ (b.r + b.e) :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans hmul1 hmul2) (Nat.pow_pos (by decide))
  unfold IsColdBlock
  exact Nat.le_trans hle (Nat.le_add_left _ _)

private theorem pow8_25_le_pow5_25_mul_pow2_17_r27 : 8 ^ 25 ≤ 5 ^ 25 * 2 ^ 17 := by
  have hstep : 2048 * 32 ≤ 3125 * 21 := by decide
  have hpow5 := Nat.pow_le_pow_left hstep 5
  rw [Nat.mul_pow 2048 32 5, Nat.mul_pow 3125 21 5] at hpow5
  have hratio : 8 * 21 ^ 5 ≤ 32 ^ 5 := by decide
  have h8 : 8 * 2048 ^ 5 * 21 ^ 5 ≤ 3125 ^ 5 * 21 ^ 5 := by
    have ha : 8 * 2048 ^ 5 * 21 ^ 5 = 2048 ^ 5 * (8 * 21 ^ 5) := by ac_rfl
    rw [ha]
    exact Nat.le_trans (Nat.mul_le_mul_left (2048 ^ 5) hratio) hpow5
  have h258_le : 2 ^ 58 ≤ 5 ^ 25 := by
    have h2eq : 2 ^ 58 = 8 * 2048 ^ 5 := by
      have h2048 : (2048 : Nat) = 2 ^ 11 := by decide
      have h8eq : (8 : Nat) = 2 ^ 3 := by decide
      rw [h2048, h8eq, ← Nat.pow_mul 2 11 5, ← Nat.pow_add 2 3 (11 * 5)]
    have h5eq : 5 ^ 25 = 3125 ^ 5 := by
      have h3125 : (3125 : Nat) = 5 ^ 5 := by decide
      rw [h3125, ← Nat.pow_mul 5 5 5]
    rw [h2eq, h5eq]
    rw [Nat.mul_comm (8 * 2048 ^ 5), Nat.mul_comm (3125 ^ 5)] at h8
    exact Nat.le_of_mul_le_mul_left h8 (by decide)
  have h825 : 8 ^ 25 = 2 ^ 58 * 2 ^ 17 := by
    have h8eq : (8 : Nat) = 2 ^ 3 := by decide
    rw [h8eq, ← Nat.pow_mul 2 3 25, ← Nat.pow_add 2 58 17]
  rw [h825]
  exact Nat.mul_le_mul_right (2 ^ 17) h258_le

private theorem linear_peak_bound_of_pow85_r27 (E C : Nat) :
    ∃ L₁ : Nat, ∀ L R P : Nat,
      1 ≤ L → L₁ ≤ L →
      2 ^ (L - 1) ≤ C * R ^ E →
      5 ^ P * (3 * R) ≤ 8 ^ P * (5 * L) →
      25 * L ≤ (17 * E + 25) * P := by
  let K := 17 * E + 25
  let C1 := (2 * C * 5 ^ E) ^ 25
  rcases exists_pow2_gt_mul_pow (25 * E * K) (C1 ^ K) with ⟨L₁, hL₁⟩
  refine ⟨L₁, ?_⟩
  intro L R P hL1 hL_ge h2L h85
  rcases Nat.lt_or_ge (K * P) (25 * L) with hlt | hge
  · exfalso
    have h2L_full : 2 ^ L ≤ 2 * C * R ^ E := by
      have hsp : 2 ^ L = 2 * 2 ^ (L - 1) := by
        have h : L = (L - 1) + 1 := by omega
        conv => lhs; rw [h, Nat.pow_succ]
        ac_rfl
      rw [hsp, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 h2L
    have hstep2 : 5 ^ (E * P) * 2 ^ L ≤ 2 * C * 5 ^ E * L ^ E * 8 ^ (E * P) := by
      have h3E_pos : 1 ≤ 3 ^ E := Nat.pow_pos (by decide)
      have hmul := Nat.mul_le_mul_left ((5 ^ P * 3) ^ E) h2L_full
      have hL_le : 5 ^ (E * P) * 2 ^ L ≤ (5 ^ P * 3) ^ E * 2 ^ L := by
        rw [Nat.mul_pow (5 ^ P) 3 E, ← Nat.pow_mul 5 P E, Nat.mul_comm P E]
        have h1 : 5 ^ (E * P) * 1 ≤ 5 ^ (E * P) * 3 ^ E := Nat.mul_le_mul_left _ h3E_pos
        rw [Nat.mul_one] at h1
        exact Nat.mul_le_mul_right (2 ^ L) h1
      have hR_le : (5 ^ P * 3) ^ E * (2 * C * R ^ E) ≤ 2 * C * 5 ^ E * L ^ E * 8 ^ (E * P) := by
        have hpow := Nat.pow_le_pow_left h85 E
        rw [Nat.mul_pow (8 ^ P) (5 * L) E, Nat.mul_pow 5 L E, ← Nat.pow_mul 8 P E, Nat.mul_comm P E] at hpow
        have hL_eq : (5 ^ P * 3) ^ E * (2 * C * R ^ E) = 2 * C * (5 ^ P * (3 * R)) ^ E := by
          rw [Nat.mul_pow (5 ^ P) 3 E, Nat.mul_pow (5 ^ P) (3 * R) E, Nat.mul_pow 3 R E]
          ac_rfl
        have hR_eq : 2 * C * (8 ^ (E * P) * (5 ^ E * L ^ E)) = 2 * C * 5 ^ E * L ^ E * 8 ^ (E * P) := by
          ac_rfl
        rw [hL_eq, ← hR_eq]
        exact Nat.mul_le_mul_left (2 * C) hpow
      exact Nat.le_trans hL_le (Nat.le_trans hmul hR_le)
    have hstep3 : 2 ^ (25 * L) ≤ C1 * L ^ (25 * E) * 2 ^ (17 * E * P) := by
      have hp25 := Nat.pow_le_pow_left hstep2 25
      rw [Nat.mul_pow (5 ^ (E * P)) (2 ^ L) 25, ← Nat.pow_mul 5 (E * P) 25, ← Nat.pow_mul 2 L 25,
        Nat.mul_pow (2 * C * 5 ^ E * L ^ E) (8 ^ (E * P)) 25,
        Nat.mul_pow (2 * C * 5 ^ E) (L ^ E) 25, ← Nat.pow_mul L E 25, ← Nat.pow_mul 8 (E * P) 25] at hp25
      have h825 : 8 ^ (E * P * 25) ≤ 5 ^ (E * P * 25) * 2 ^ (17 * E * P) := by
        have h1 : 8 ^ (E * P * 25) = (8 ^ 25) ^ (E * P) := by
          rw [← Nat.pow_mul 8 25 (E * P), Nat.mul_comm 25 (E * P)]
        have h2 : (5 ^ 25 * 2 ^ 17) ^ (E * P) = 5 ^ (E * P * 25) * 2 ^ (17 * E * P) := by
          rw [Nat.mul_pow (5 ^ 25) (2 ^ 17) (E * P), ← Nat.pow_mul 5 25 (E * P),
            ← Nat.pow_mul 2 17 (E * P), Nat.mul_comm 25 (E * P), Nat.mul_assoc 17 E P]
        rw [h1, ← h2]
        exact Nat.pow_le_pow_left pow8_25_le_pow5_25_mul_pow2_17_r27 (E * P)
      have hcomb := Nat.le_trans hp25 (Nat.mul_le_mul_left _ h825)
      have hR_re : C1 * L ^ (E * 25) * (5 ^ (E * P * 25) * 2 ^ (17 * E * P)) =
          5 ^ (E * P * 25) * (C1 * L ^ (25 * E) * 2 ^ (17 * E * P)) := by
        rw [Nat.mul_comm E 25]; ac_rfl
      have hL_re : 5 ^ (E * P * 25) * 2 ^ (L * 25) = 5 ^ (E * P * 25) * 2 ^ (25 * L) := by
        rw [Nat.mul_comm L 25]
      rw [hL_re] at hcomb
      have hcomb2 : 5 ^ (E * P * 25) * 2 ^ (25 * L) ≤
          5 ^ (E * P * 25) * (C1 * L ^ (25 * E) * 2 ^ (17 * E * P)) := by
        simpa only [C1, hR_re] using hcomb
      exact Nat.le_of_mul_le_mul_left hcomb2 (Nat.pow_pos (by decide))
    have hstep4 := Nat.pow_le_pow_left hstep3 K
    rw [← Nat.pow_mul 2 (25 * L) K, Nat.mul_pow (C1 * L ^ (25 * E)) (2 ^ (17 * E * P)) K,
      Nat.mul_pow C1 (L ^ (25 * E)) K, ← Nat.pow_mul L (25 * E) K,
      ← Nat.pow_mul 2 (17 * E * P) K] at hstep4
    have hexp_le : 17 * E * P * K ≤ 17 * E * (25 * L) := by
      have h1 : 17 * E * P * K = 17 * E * (K * P) := by ac_rfl
      rw [h1]
      exact Nat.mul_le_mul_left (17 * E) (Nat.le_of_lt hlt)
    have h2_le : 2 ^ (17 * E * P * K) ≤ 2 ^ (17 * E * (25 * L)) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hexp_le
    have hL_split : 25 * L * K = 625 * L + 17 * E * (25 * L) := by
      dsimp only [K]
      rw [Nat.mul_add, Nat.mul_comm (25 * L) (17 * E)]
      have h625 : 25 * L * 25 = 625 * L := by
        calc 25 * L * 25 = (25 * 25) * L := by ac_rfl
        _ = 625 * L := by rfl
      rw [h625]; omega
    rw [hL_split, Nat.pow_add 2 (625 * L) (17 * E * (25 * L))] at hstep4
    have hcomb := Nat.le_trans hstep4 (Nat.mul_le_mul_left _ h2_le)
    rw [Nat.mul_comm (2 ^ (625 * L)), Nat.mul_comm (C1 ^ K * L ^ (25 * E * K))] at hcomb
    have hcancel : 2 ^ (625 * L) ≤ C1 ^ K * L ^ (25 * E * K) :=
      Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))
    have h2L_le : 2 ^ (L - 1) ≤ 2 ^ (625 * L) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hgt := hL₁ L hL_ge
    omega
  · exact hge

/-- **4b. 通用 Farey 有限游程循环 8.2 倍指数坍缩与 7.9 倍峰值锐化主定理**：
    对任意 `log₂ 3` Farey 里程碑 `FareyMilestone pL qL pU qU R c`（`1 ≤ c`），
    在显式 Rhin 1987 条件 `Log23IrrationalityMeasure A C₁`（可取 `A = 14, C₁ = 458`）下，
    对一切满足 **`∀ b ∈ b0 :: bs, b.r < R`** 的高位长闭合循环（零冷度假设！）：
    1. **8.2 倍指数坍缩（`239 → 2*A + 1 = 29`）**：`blockX b0 ≤ C_pow * (expSumR (b0 :: bs)) ^ (2 * A + 1)`；
    2. **7.9 倍峰值锐化（`L / 163.52 → L / 20.72`，与 `R, c` 无关！）**：
       `25 * len2 (blockX b0) ≤ (17 * (2 * A + 1) + 25) * expansiveBlockCount (b0 :: bs)`！ -/
theorem farey_bounded_r_cycle_collapse_of_log23 {A C₁ pL qL pU qU R c : Nat}
    (hlog : Log23IrrationalityMeasure A C₁)
    (hc : 1 ≤ c)
    (hmil : FareyMilestone pL qL pU qU R c) :
    ∃ L₀ C_pow : Nat, 1 ≤ C_pow ∧
      ∀ (b0 : Block) (bs : List Block),
        (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
        ValidChain (b0 :: bs) b0.r b0.u →
        (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
        (∀ b ∈ b0 :: bs, b.r < R) →
        L₀ ≤ len2 (blockX b0) →
        blockX b0 ≤ C_pow * (expSumR (b0 :: bs)) ^ (2 * A + 1) ∧
          25 * len2 (blockX b0) ≤ (17 * (2 * A + 1) + 25) * expansiveBlockCount (b0 :: bs) := by
  rcases cycle_xmin_linear_exp_bound_in_hotCSumR_of_log23 hlog c hc with ⟨C_c, hC1, hmaster⟩
  let E := 2 * A + 1
  let C_pow := C_c * 2 ^ E
  rcases exists_pow2_gt_mul_pow E C_pow with ⟨L_pow, hL_pow⟩
  rcases linear_peak_bound_of_pow85_r27 E C_pow with ⟨L_pk, hL_pk⟩
  let L₀ := max (max L_pow L_pk) (c + 2)
  refine ⟨L₀, C_pow, Nat.mul_pos hC1 (Nat.pow_pos (by decide)), ?_⟩
  intro b0 bs hpos hcyc hmin hrR hL_ge
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hx0_pos : 1 ≤ blockX b0 := by
    dsimp only [blockX]
    have h2p : 2 ≤ 2 ^ b0.r := by
      have : 2 ^ 1 ≤ 2 ^ b0.r := Nat.pow_le_pow_right (by decide : 0 < 2) hb0.1
      simpa using this
    have hm : 2 * 1 ≤ 2 ^ b0.r * b0.u := Nat.mul_le_mul h2p hb0.2.2
    omega
  let L := len2 (blockX b0)
  have hL_bds := pow2_len2_bounds hx0_pos
  have hL_pow_ge : L_pow ≤ L := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hL_ge
  have hL_pk_ge : L_pk ≤ L := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hL_ge
  have hL_c_ge : c + 2 ≤ L := Nat.le_trans (Nat.le_max_right _ _) hL_ge
  have hge_c1 : c + 1 ≤ blockX b0 := by
    have hlt_pow : ∀ n : Nat, n < 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Nat.pow_succ]; omega
    have h1 : L - 1 < 2 ^ (L - 1) := hlt_pow (L - 1)
    have h2 : 2 ^ (L - 1) ≤ blockX b0 := hL_bds.2.1
    omega
  have heq := hot_eq_exp_of_all_contractive_cold c (b0 :: bs)
    (fun b hb => ⟨(hpos b hb).1, (hpos b hb).2.1,
      fun hcon => farey_contractive_is_cold hmil.best hmil.hmargin b (hpos b hb).1 (hrR b hb) hcon⟩)
  have hm := hmaster b0 bs hpos hcyc hmin hge_c1
  rw [heq.2] at hm
  have hL_le_S : L ≤ expSumR (b0 :: bs) := by
    rcases Nat.lt_or_ge (expSumR (b0 :: bs)) L with hlt | hge
    · exfalso
      have hsum : expSumR (b0 :: bs) + L ≤ 2 * L := by omega
      have hpow := Nat.pow_le_pow_left hsum E
      rw [Nat.mul_pow 2 L E] at hpow
      have hmul := Nat.mul_le_mul_left C_c hpow
      have ha : C_c * (2 ^ E * L ^ E) = C_pow * L ^ E := by dsimp only [C_pow]; ac_rfl
      rw [ha] at hmul
      have hgt := hL_pow L hL_pow_ge
      have hchain : 2 ^ (L - 1) ≤ C_pow * L ^ E := Nat.le_trans hL_bds.2.1 (Nat.le_trans hm hmul)
      omega
    · exact hge
  have hpow_bound : blockX b0 ≤ C_pow * (expSumR (b0 :: bs)) ^ E := by
    have hsum_le : expSumR (b0 :: bs) + L ≤ 2 * expSumR (b0 :: bs) := by omega
    have hpow := Nat.pow_le_pow_left hsum_le E
    rw [Nat.mul_pow 2 (expSumR (b0 :: bs)) E] at hpow
    have hmul := Nat.mul_le_mul_left C_c hpow
    have ha : C_c * (2 ^ E * (expSumR (b0 :: bs)) ^ E) =
        C_pow * (expSumR (b0 :: bs)) ^ E := by dsimp only [C_pow]; ac_rfl
    rw [ha] at hmul
    exact Nat.le_trans hm hmul
  have h85_full := cycle_expSumR_sharp_pow85_bound b0 bs hpos hcyc
  have h85 : 5 ^ expansiveBlockCount (b0 :: bs) * (3 * expSumR (b0 :: bs)) ≤
      8 ^ expansiveBlockCount (b0 :: bs) * (5 * L) := by
    have hle : 3 * expSumR (b0 :: bs) ≤ 3 * expSumR (b0 :: bs) + 5 * L := Nat.le_add_right _ _
    exact Nat.le_trans (Nat.mul_le_mul_left _ hle) h85_full
  have hpeak := hL_pk L (expSumR (b0 :: bs)) (expansiveBlockCount (b0 :: bs))
    hL_bds.1 hL_pk_ge (Nat.le_trans hL_bds.2.1 hpow_bound) h85
  exact ⟨hpow_bound, hpeak⟩

/-- **4c. 旗舰定理（`b.r ≤ 970` 坍缩 — 较 Round 26 `b.r ≤ 28` 拓宽 34.6 倍！）**： -/
theorem bounded_r970_cycle_collapse_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ L₀ C_pow : Nat, 1 ≤ C_pow ∧
      ∀ (b0 : Block) (bs : List Block),
        (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
        ValidChain (b0 :: bs) b0.r b0.u →
        (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
        (∀ b ∈ b0 :: bs, b.r ≤ 970) →
        L₀ ≤ len2 (blockX b0) →
        blockX b0 ≤ C_pow * (expSumR (b0 :: bs)) ^ (2 * A + 1) ∧
          25 * len2 (blockX b0) ≤ (17 * (2 * A + 1) + 25) * expansiveBlockCount (b0 :: bs) := by
  rcases farey_bounded_r_cycle_collapse_of_log23 hlog (by decide) farey_milestone_971 with
    ⟨L₀, C_pow, hC1, hbound⟩
  exact ⟨L₀, C_pow, hC1, fun b0 bs hpos hcyc hmin hr hL =>
    hbound b0 bs hpos hcyc hmin (fun b hb => by have := hr b hb; omega) hL⟩

/-- **4d. 旗舰定理（`b.r ≤ 47,467` 坍缩 — 较 Round 26 `b.r ≤ 28` 拓宽 1,695 倍！）**：
    对一切单块连续 `1`-位游程 `b.r ≤ 47,467` 的高位长非平凡闭合循环（零冷度限制！），
    在 Rhin 1987 `Log23IrrationalityMeasure A C₁`（可取 `A = 14, C₁ = 458`）下同时成立：
    - `S_exp ≥ c * x_min^(1/29)`（指数坍缩 **8.2 倍**：`239 → 29`）；
    - `P_exp ≥ L / 20.72`（峰值下界锐化 **7.9 倍**：`L / 163.52 → L / 20.72`）！ -/
theorem bounded_r47467_cycle_collapse_of_log23 {A C₁ : Nat}
    (hlog : Log23IrrationalityMeasure A C₁) :
    ∃ L₀ C_pow : Nat, 1 ≤ C_pow ∧
      ∀ (b0 : Block) (bs : List Block),
        (∀ b ∈ b0 :: bs, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
        ValidChain (b0 :: bs) b0.r b0.u →
        (∀ b ∈ b0 :: bs, blockX b0 ≤ blockX b) →
        (∀ b ∈ b0 :: bs, b.r ≤ 47467) →
        L₀ ≤ len2 (blockX b0) →
        blockX b0 ≤ C_pow * (expSumR (b0 :: bs)) ^ (2 * A + 1) ∧
          25 * len2 (blockX b0) ≤ (17 * (2 * A + 1) + 25) * expansiveBlockCount (b0 :: bs) := by
  rcases farey_bounded_r_cycle_collapse_of_log23 hlog (by decide) farey_milestone_47468 with
    ⟨L₀, C_pow, hC1, hbound⟩
  exact ⟨L₀, C_pow, hC1, fun b0 bs hpos hcyc hmin hr hL =>
    hbound b0 bs hpos hcyc hmin (fun b hb => by have := hr b hb; omega) hL⟩

end CollatzResearch
