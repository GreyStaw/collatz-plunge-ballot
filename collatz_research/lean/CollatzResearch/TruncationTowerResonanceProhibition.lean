import CollatzResearch.TruncationTowerReverseCap

/-!
# Round 2 — Half I Draft 2 (Route C2 — Global Resonance Prohibition):
`truncation_tower_dual_base_resonance_prohibition`

Pure `Init` Lean 4 formalization (zero Mathlib, zero `sorryAx`, zero `native_decide`):
1. `epochNodeProd`: cross-epoch product `∏_{i=j}^{j+r-1} epochNode (i + 1) n₀`.
2. `truncation_tower_dual_base_resonance_prohibition`:
   - **Part 2a**: Unconditional shifted-pairing product squeeze & cross-epoch resonance drift lock.
   - **Part 2b**: `InEK × Reverse-Cap` resonance prohibition (`L_j ≤ E_j + b`), sub-`(8/5)`
     contraction (`630138897 * K_{j+1} < 862704415 * K_j + 630138897 * b`), and multi-epoch
     resonance stagnation (`L_{j+r} < L_j + b + r`).
   - **Part 2c**: Global quadratic resonance tower (`K_m ≤ m * L₀ + m * b + m * (m - 1) / 2`)
     and exponential `InEK` persistence under Rhin 1987 (`orbit_minimum_poly_inEK_of_log23`).
-/

namespace CollatzResearch

/-- Cross-epoch product `∏_{i=j}^{j+r-1} epochNode (i + 1) n₀`. -/
def epochNodeProd (j r n₀ : Nat) : Nat :=
  match r with
  | 0 => 1
  | r + 1 => epochNodeProd j r n₀ * epochNode (j + r + 1) n₀

private theorem epochTotalTime_mono_r2 {n₀ : Nat} (a b : Nat) (hab : a ≤ b) :
    epochTotalTime a n₀ ≤ epochTotalTime b n₀ := by
  have h : ∃ d, b = a + d := ⟨b - a, (Nat.add_sub_of_le hab).symm⟩
  rcases h with ⟨d, rfl⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hs : a + (d + 1) = (a + d) + 1 := by omega
    rw [hs]
    simp only [epochTotalTime]
    omega

private theorem oddCount_mono_time_r2 {n₀ : Nat} (a b : Nat) (hab : a ≤ b) :
    oddCount a n₀ ≤ oddCount b n₀ := by
  have h : ∃ d, b = a + d := ⟨b - a, (Nat.add_sub_of_le hab).symm⟩
  rcases h with ⟨d, rfl⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hs : a + (d + 1) = (a + d) + 1 := by omega
    rw [hs]
    simp only [oddCount]
    omega

private theorem epochNodeProd_bounds {n₀ : Nat} (hn₀ : 1 ≤ n₀) (j : Nat) :
    ∀ r : Nat, 1 ≤ r →
      let Kj1 := epochTotalTime (j + 1) n₀
      let Sj := oddCount (epochTotalTime j n₀) n₀
      let Kjr1 := epochTotalTime (j + r + 1) n₀
      let Sjr := oddCount (epochTotalTime (j + r) n₀) n₀
      (3 ^ (Sjr - Sj) ≤ epochNodeProd j r n₀ ∧
        epochNodeProd j r n₀ < 2 ^ r * 2 ^ (Kjr1 - Kj1)) ∧
      (2 ^ (Kjr1 - Kj1) ≤ epochNodeProd j r n₀ ∧
        epochNodeProd j r n₀ < 2 ^ r * 3 ^ (Sjr - Sj)) := by
  intro r
  induction r with
  | zero => intro hr; omega
  | succ r ih =>
    intro _
    cases r with
    | zero =>
      simp only [epochNodeProd, Nat.one_mul, Nat.add_zero, Nat.pow_one]
      have hband := epoch_local_2x_band_and_ovf3_exact hn₀ j
      have hxj1_pos : 1 ≤ epochNode (j + 1) n₀ := by
        rw [epochNode_eq_iterT]; exact iterT_pos _ hn₀
      have hb2 := pow2_len2_bounds hxj1_pos
      have hS_sub : oddCount (epochTotalTime (j + 1) n₀) n₀ -
          oddCount (epochTotalTime j n₀) n₀ =
          oddCount (epochStep (epochNode j n₀)) (epochNode j n₀) := by
        simp only [epochTotalTime]
        rw [oddCount_add, ← epochNode_eq_iterT j n₀]
        omega
      have hK_sub : epochTotalTime (j + 1 + 1) n₀ - epochTotalTime (j + 1) n₀ =
          epochStep (epochNode (j + 1) n₀) := by
        simp only [epochTotalTime]
        omega
      have h2_hi : epochNode (j + 1) n₀ < 2 * 2 ^ epochStep (epochNode (j + 1) n₀) := by
        have hlen := hb2.1
        have hs : len2 (epochNode (j + 1) n₀) = epochStep (epochNode (j + 1) n₀) + 1 := by
          unfold epochStep; omega
        have hhi := hb2.2.2
        rw [hs, Nat.pow_succ, Nat.mul_comm _ 2] at hhi
        exact hhi
      rw [hS_sub, hK_sub]
      exact ⟨⟨hband.1, h2_hi⟩, ⟨hb2.2.1, hband.2.1⟩⟩
    | succ r' =>
      have ih' := ih (by omega)
      dsimp only at ih' ⊢
      let t := r' + 1
      have hs_t : epochNodeProd j (t + 1) n₀ = epochNodeProd j t n₀ * epochNode (j + t + 1) n₀ := rfl
      have hband := epoch_local_2x_band_and_ovf3_exact hn₀ (j + t)
      have hx_pos : 1 ≤ epochNode (j + t + 1) n₀ := by
        rw [epochNode_eq_iterT]; exact iterT_pos _ hn₀
      have hb2 := pow2_len2_bounds hx_pos
      have h2_hi : epochNode (j + t + 1) n₀ < 2 * 2 ^ epochStep (epochNode (j + t + 1) n₀) := by
        have hlen := hb2.1
        have hs : len2 (epochNode (j + t + 1) n₀) = epochStep (epochNode (j + t + 1) n₀) + 1 := by
          unfold epochStep; omega
        have hhi := hb2.2.2
        rw [hs, Nat.pow_succ, Nat.mul_comm _ 2] at hhi
        exact hhi
      have hS_le : oddCount (epochTotalTime j n₀) n₀ ≤ oddCount (epochTotalTime (j + t) n₀) n₀ :=
        oddCount_mono_time_r2 _ _ (epochTotalTime_mono_r2 j (j + t) (by omega))
      have hS_step : oddCount (epochTotalTime (j + (t + 1)) n₀) n₀ =
          oddCount (epochTotalTime (j + t) n₀) n₀ +
          oddCount (epochStep (epochNode (j + t) n₀)) (epochNode (j + t) n₀) := by
        have hs : j + (t + 1) = (j + t) + 1 := by omega
        have hK : epochTotalTime (j + (t + 1)) n₀ =
            epochTotalTime (j + t) n₀ + epochStep (epochNode (j + t) n₀) := by
          rw [hs]; rfl
        rw [hK, oddCount_add, ← epochNode_eq_iterT (j + t) n₀]
      have hS_diff : oddCount (epochTotalTime (j + (t + 1)) n₀) n₀ -
          oddCount (epochTotalTime j n₀) n₀ =
          (oddCount (epochTotalTime (j + t) n₀) n₀ - oddCount (epochTotalTime j n₀) n₀) +
          oddCount (epochStep (epochNode (j + t) n₀)) (epochNode (j + t) n₀) := by omega
      have hK_le : epochTotalTime (j + 1) n₀ ≤ epochTotalTime (j + t + 1) n₀ :=
        epochTotalTime_mono_r2 (j + 1) (j + t + 1) (by omega)
      have hK_step : epochTotalTime (j + (t + 1) + 1) n₀ =
          epochTotalTime (j + t + 1) n₀ + epochStep (epochNode (j + t + 1) n₀) := by
        have hs : j + (t + 1) + 1 = (j + t + 1) + 1 := by omega
        rw [hs]
        rfl
      have hK_diff : epochTotalTime (j + (t + 1) + 1) n₀ - epochTotalTime (j + 1) n₀ =
          (epochTotalTime (j + t + 1) n₀ - epochTotalTime (j + 1) n₀) +
          epochStep (epochNode (j + t + 1) n₀) := by omega
      have h2_eq : 2 ^ (t + 1) = 2 ^ t * 2 := by rw [Nat.pow_succ]
      rw [hs_t, hS_diff, hK_diff, h2_eq, Nat.pow_add 3,
          Nat.pow_add 2 (epochTotalTime (j + t + 1) n₀ - epochTotalTime (j + 1) n₀)]
      have h2t_pos : 0 < 2 ^ t * 2 ^ (epochTotalTime (j + t + 1) n₀ - epochTotalTime (j + 1) n₀) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      have h3t_pos : 0 < 2 ^ t * 3 ^ (oddCount (epochTotalTime (j + t) n₀) n₀ -
          oddCount (epochTotalTime j n₀) n₀) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      have hb_step : 2 ^ epochStep (epochNode (j + t + 1) n₀) ≤ epochNode (j + t + 1) n₀ := hb2.2.1
      have ih_K : 2 ^ (epochTotalTime (j + t + 1) n₀ - epochTotalTime (j + 1) n₀) ≤
          epochNodeProd j t n₀ := ih'.2.1
      refine ⟨⟨Nat.mul_le_mul ih'.1.1 hband.1, ?_⟩, ⟨Nat.mul_le_mul ih_K hb_step, ?_⟩⟩
      · have hmul : epochNodeProd j t n₀ * epochNode (j + t + 1) n₀ <
            (2 ^ t * 2 ^ (epochTotalTime (j + t + 1) n₀ - epochTotalTime (j + 1) n₀)) *
            (2 * 2 ^ epochStep (epochNode (j + t + 1) n₀)) :=
          Nat.lt_of_le_of_lt
            (Nat.mul_le_mul_right _ (Nat.le_of_lt ih'.1.2))
            (Nat.mul_lt_mul_of_pos_left h2_hi h2t_pos)
        have hR : (2 ^ t * 2 ^ (epochTotalTime (j + t + 1) n₀ - epochTotalTime (j + 1) n₀)) *
            (2 * 2 ^ epochStep (epochNode (j + t + 1) n₀)) =
            2 ^ t * 2 * (2 ^ (epochTotalTime (j + t + 1) n₀ - epochTotalTime (j + 1) n₀) *
              2 ^ epochStep (epochNode (j + t + 1) n₀)) := by ac_rfl
        rw [hR] at hmul
        exact hmul
      · have hmul : epochNodeProd j t n₀ * epochNode (j + t + 1) n₀ <
            (2 ^ t * 3 ^ (oddCount (epochTotalTime (j + t) n₀) n₀ - oddCount (epochTotalTime j n₀) n₀)) *
            (2 * 3 ^ oddCount (epochStep (epochNode (j + t) n₀)) (epochNode (j + t) n₀)) :=
          Nat.lt_of_le_of_lt
            (Nat.mul_le_mul_right _ (Nat.le_of_lt ih'.2.2))
            (Nat.mul_lt_mul_of_pos_left hband.2.1 h3t_pos)
        have hR : (2 ^ t * 3 ^ (oddCount (epochTotalTime (j + t) n₀) n₀ - oddCount (epochTotalTime j n₀) n₀)) *
            (2 * 3 ^ oddCount (epochStep (epochNode (j + t) n₀)) (epochNode (j + t) n₀)) =
            2 ^ t * 2 * (3 ^ (oddCount (epochTotalTime (j + t) n₀) n₀ - oddCount (epochTotalTime j n₀) n₀) *
              3 ^ oddCount (epochStep (epochNode (j + t) n₀)) (epochNode (j + t) n₀)) := by ac_rfl
        rw [hR] at hmul
        exact hmul

private theorem oddCount_le_k_d2 (k n : Nat) : oddCount k n ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    simp only [oddCount]
    have hp : parity k n ≤ 1 := by unfold parity; omega
    omega

private theorem tri_sum_step (m : Nat) :
    m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
  induction m with
  | zero => simp
  | succ m _ =>
    have hm_mul : (m + 1) * m = 2 * ((m + 1) * m / 2) := by
      have hmod : (m + 1) * m % 2 = 0 := by
        by_cases h : m % 2 = 0
        · have : m = 2 * (m / 2) := by omega
          rw [this, Nat.mul_left_comm]; omega
        · have : m + 1 = 2 * ((m + 1) / 2) := by omega
          rw [this, Nat.mul_assoc]; omega
      omega
    have h2 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
      rw [Nat.mul_add (m + 1 + 1) m 1, Nat.add_mul (m + 1) 1 m, Nat.one_mul, Nat.mul_one]
      omega
    simp only [Nat.add_sub_cancel]
    rw [h2, hm_mul, ← Nat.mul_add]
    omega

/-- **Round 2 — Half I Draft 2 (`Route C2`)**:
    Cross-multi-epoch dual-base resonance prohibition, sub-`(8/5)` contraction,
    and quadratic resonance tower under Rhin 1987. -/
theorem truncation_tower_dual_base_resonance_prohibition :
    (∀ n₀ j : Nat, 1 ≤ n₀ →
      let L₀ := epochStep n₀
      let Kj := epochTotalTime j n₀
      let Kj1 := epochTotalTime (j + 1) n₀
      let Sj := oddCount Kj n₀
      3 ^ Sj * 2 ^ L₀ < 2 ^ (Kj1 + 1) ∧
      (∀ r : Nat, 1 ≤ r →
        let Kjr := epochTotalTime (j + r) n₀
        let Kjr1 := epochTotalTime (j + r + 1) n₀
        let Sjr := oddCount Kjr n₀
        (3 ^ (Sjr - Sj) ≤ epochNodeProd j r n₀ ∧
          epochNodeProd j r n₀ < 2 ^ r * 2 ^ (Kjr1 - Kj1)) ∧
        (2 ^ (Kjr1 - Kj1) ≤ epochNodeProd j r n₀ ∧
          epochNodeProd j r n₀ < 2 ^ r * 3 ^ (Sjr - Sj)) ∧
        3 ^ Sj * 2 ^ Kjr1 < 2 ^ r * 3 ^ Sjr * 2 ^ Kj1 ∧
        3 ^ Sjr * 2 ^ Kj1 < 2 ^ r * 3 ^ Sj * 2 ^ Kjr1)) ∧
    (∀ j n₀ b : Nat, 2 ≤ j → IsOrbitMinimum n₀ → InEK (epochTotalTime j n₀) n₀ →
      let Kj := epochTotalTime j n₀
      let Kj1 := epochTotalTime (j + 1) n₀
      let Sj := oddCount Kj n₀
      let Ej := Kj - Sj
      let Lj := epochStep (epochNode j n₀)
      (len2 n₀ ≤ Ej → 3 ^ Sj ≤ 2 ^ (b + Kj) →
        Lj ≤ Ej + b ∧
        630138897 * Kj1 < 862704415 * Kj + 630138897 * b) ∧
      (∀ r : Nat, 1 ≤ r →
        let Kjr := epochTotalTime (j + r) n₀
        let Sjr := oddCount Kjr n₀
        let Ljr := epochStep (epochNode (j + r) n₀)
        (3 ^ Sjr ≤ 2 ^ (b + Kjr) → Ljr < Lj + b + r) ∧
        (Lj + b + r ≤ Ljr → 2 ^ (b + Kjr) < 3 ^ Sjr))) ∧
    (∀ A C₁ m b n₀ : Nat, Log23IrrationalityMeasure A C₁ → 1 ≤ A → IsOrbitMinimum n₀ →
      (∀ i : Nat, i < m → 3 ^ oddCount (epochTotalTime i n₀) n₀ ≤ 2 ^ (b + epochTotalTime i n₀)) →
      epochTotalTime m n₀ ≤ m * epochStep n₀ + m * b + m * (m - 1) / 2 ∧
      (C₁ * (m * epochStep n₀ + m * b + m * (m - 1) / 2) ^ (A + 1) ≤ 2 * n₀ →
        InEK (epochTotalTime m n₀) n₀)) := by
  have hpart1 : ∀ n₀ j : Nat, 1 ≤ n₀ →
      let L₀ := epochStep n₀
      let Kj := epochTotalTime j n₀
      let Kj1 := epochTotalTime (j + 1) n₀
      let Sj := oddCount Kj n₀
      3 ^ Sj * 2 ^ L₀ < 2 ^ (Kj1 + 1) ∧
      (∀ r : Nat, 1 ≤ r →
        let Kjr := epochTotalTime (j + r) n₀
        let Kjr1 := epochTotalTime (j + r + 1) n₀
        let Sjr := oddCount Kjr n₀
        (3 ^ (Sjr - Sj) ≤ epochNodeProd j r n₀ ∧
          epochNodeProd j r n₀ < 2 ^ r * 2 ^ (Kjr1 - Kj1)) ∧
        (2 ^ (Kjr1 - Kj1) ≤ epochNodeProd j r n₀ ∧
          epochNodeProd j r n₀ < 2 ^ r * 3 ^ (Sjr - Sj)) ∧
        3 ^ Sj * 2 ^ Kjr1 < 2 ^ r * 3 ^ Sjr * 2 ^ Kj1 ∧
        3 ^ Sjr * 2 ^ Kj1 < 2 ^ r * 3 ^ Sj * 2 ^ Kjr1) := by
    intro n₀ j hn₀
    intro L₀ Kj Kj1 Sj
    constructor
    · have hxj_pos : 1 ≤ epochNode j n₀ := by
        rw [epochNode_eq_iterT]; exact iterT_pos _ hn₀
      have h2L0_le : 2 ^ L₀ ≤ n₀ := (pow2_len2_bounds hn₀).2.1
      have hid := trajectory_identity Kj n₀
      rw [← epochNode_eq_iterT j n₀] at hid
      have hxj_lt : epochNode j n₀ < 2 ^ (epochStep (epochNode j n₀) + 1) := by
        have hb := pow2_len2_bounds hxj_pos
        have hs : len2 (epochNode j n₀) = epochStep (epochNode j n₀) + 1 := by
          unfold epochStep; have := hb.1; omega
        rw [← hs]
        exact hb.2.2
      have hKj1_eq : Kj1 = Kj + epochStep (epochNode j n₀) := rfl
      have hmul1 : 3 ^ Sj * 2 ^ L₀ ≤ 3 ^ Sj * n₀ :=
        Nat.mul_le_mul_left (3 ^ Sj) h2L0_le
      have hmul2 : 3 ^ Sj * n₀ ≤ 2 ^ Kj * epochNode j n₀ := by dsimp only [Sj]; omega
      have hmul3 : 2 ^ Kj * epochNode j n₀ < 2 ^ Kj * 2 ^ (epochStep (epochNode j n₀) + 1) :=
        Nat.mul_lt_mul_of_pos_left hxj_lt (Nat.pow_pos (by decide))
      have hpow_eq : 2 ^ Kj * 2 ^ (epochStep (epochNode j n₀) + 1) = 2 ^ (Kj1 + 1) := by
        rw [← Nat.pow_add 2, hKj1_eq, Nat.add_assoc]
      rw [hpow_eq] at hmul3
      exact Nat.lt_of_le_of_lt (Nat.le_trans hmul1 hmul2) hmul3
    · intro r hr
      intro Kjr Kjr1 Sjr
      have hprod := epochNodeProd_bounds hn₀ j r hr
      have hS_le : Sj ≤ Sjr :=
        oddCount_mono_time_r2 _ _ (epochTotalTime_mono_r2 j (j + r) (by omega))
      have hK_le : Kj1 ≤ Kjr1 :=
        epochTotalTime_mono_r2 (j + 1) (j + r + 1) (by omega)
      have hS_diff : Sj + (Sjr - Sj) = Sjr := Nat.add_sub_of_le hS_le
      have hK_diff : Kj1 + (Kjr1 - Kj1) = Kjr1 := Nat.add_sub_of_le hK_le
      have hgap1 : 3 ^ (Sjr - Sj) < 2 ^ r * 2 ^ (Kjr1 - Kj1) :=
        Nat.lt_of_le_of_lt hprod.1.1 hprod.1.2
      have hgap2 : 2 ^ (Kjr1 - Kj1) < 2 ^ r * 3 ^ (Sjr - Sj) :=
        Nat.lt_of_le_of_lt hprod.2.1 hprod.2.2
      have hpos : 0 < 3 ^ Sj * 2 ^ Kj1 :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      have hdrift1 : 3 ^ Sjr * 2 ^ Kj1 < 2 ^ r * 3 ^ Sj * 2 ^ Kjr1 := by
        have h1 := Nat.mul_lt_mul_of_pos_left hgap1 hpos
        have hL : 3 ^ Sj * 2 ^ Kj1 * 3 ^ (Sjr - Sj) = 3 ^ Sjr * 2 ^ Kj1 := by
          calc 3 ^ Sj * 2 ^ Kj1 * 3 ^ (Sjr - Sj)
              = (3 ^ Sj * 3 ^ (Sjr - Sj)) * 2 ^ Kj1 := by ac_rfl
            _ = 3 ^ Sjr * 2 ^ Kj1 := by rw [← Nat.pow_add 3, hS_diff]
        have hR : 3 ^ Sj * 2 ^ Kj1 * (2 ^ r * 2 ^ (Kjr1 - Kj1)) = 2 ^ r * 3 ^ Sj * 2 ^ Kjr1 := by
          calc 3 ^ Sj * 2 ^ Kj1 * (2 ^ r * 2 ^ (Kjr1 - Kj1))
              = 2 ^ r * 3 ^ Sj * (2 ^ Kj1 * 2 ^ (Kjr1 - Kj1)) := by ac_rfl
            _ = 2 ^ r * 3 ^ Sj * 2 ^ Kjr1 := by rw [← Nat.pow_add 2, hK_diff]
        rw [hL, hR] at h1
        exact h1
      have hdrift2 : 3 ^ Sj * 2 ^ Kjr1 < 2 ^ r * 3 ^ Sjr * 2 ^ Kj1 := by
        have h1 := Nat.mul_lt_mul_of_pos_left hgap2 hpos
        have hL : 3 ^ Sj * 2 ^ Kj1 * 2 ^ (Kjr1 - Kj1) = 3 ^ Sj * 2 ^ Kjr1 := by
          calc 3 ^ Sj * 2 ^ Kj1 * 2 ^ (Kjr1 - Kj1)
              = 3 ^ Sj * (2 ^ Kj1 * 2 ^ (Kjr1 - Kj1)) := by ac_rfl
            _ = 3 ^ Sj * 2 ^ Kjr1 := by rw [← Nat.pow_add 2, hK_diff]
        have hR : 3 ^ Sj * 2 ^ Kj1 * (2 ^ r * 3 ^ (Sjr - Sj)) = 2 ^ r * 3 ^ Sjr * 2 ^ Kj1 := by
          calc 3 ^ Sj * 2 ^ Kj1 * (2 ^ r * 3 ^ (Sjr - Sj))
              = 2 ^ r * (3 ^ Sj * 3 ^ (Sjr - Sj)) * 2 ^ Kj1 := by ac_rfl
            _ = 2 ^ r * 3 ^ Sjr * 2 ^ Kj1 := by rw [← Nat.pow_add 3, hS_diff]
        rw [hL, hR] at h1
        exact h1
      exact ⟨hprod.1, hprod.2, hdrift2, hdrift1⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro j n₀ b hj horb hIn
    intro Kj Kj1 Sj Ej Lj
    have hn1 : 1 ≤ n₀ := by have := horb.1; omega
    have h31 : 31 ≤ n₀ := (orbit_minimum_hammingWeight_ge_five horb).2
    have hrev := truncation_tower_scale_invariant_odd_step_reverse_cap hj horb hIn
    have hEj_cap : 630138897 * Ej < 232565518 * Kj := hrev.2.1
    have hSj_le_Kj : Sj ≤ Kj := oddCount_le_k_d2 Kj n₀
    have hKj_eq : Kj = Sj + Ej := by dsimp only [Ej]; omega
    constructor
    · intro hEven hres
      have hdrop := (iterT_post_even_quota_exponential_drop (k := Kj) hn1 hEven).1
      rw [← epochNode_eq_iterT j n₀] at hdrop
      have hxj_pos : 1 ≤ epochNode j n₀ := by rw [epochNode_eq_iterT]; exact iterT_pos _ hn1
      have h2L_le : 2 ^ Lj ≤ epochNode j n₀ := (pow2_len2_bounds hxj_pos).2.1
      have hpow_lt : 2 ^ (Lj + Sj) < 2 ^ (b + Sj + Ej + 1) := by
        have h1 : 2 ^ (Lj + Sj) < 2 ^ Sj * (epochNode j n₀ + 1) := by
          rw [Nat.pow_add 2, Nat.mul_comm (2 ^ Lj) (2 ^ Sj)]
          exact Nat.mul_lt_mul_of_pos_left (by omega : 2 ^ Lj < epochNode j n₀ + 1)
            (Nat.pow_pos (by decide))
        have h2 : 2 * 3 ^ Sj ≤ 2 ^ (b + Sj + Ej + 1) := by
          have hpow1 : 2 ^ (b + Sj + Ej + 1) = 2 * 2 ^ (b + Kj) := by
            rw [hKj_eq, Nat.pow_succ, Nat.mul_comm _ 2, Nat.add_assoc b Sj Ej]
          rw [hpow1]
          exact Nat.mul_le_mul_left 2 hres
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 hdrop) h2
      have hLj_le : Lj ≤ Ej + b := by
        rcases Nat.lt_or_ge (Ej + b) Lj with hbad | hok
        · exfalso
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b + Sj + Ej + 1 ≤ Lj + Sj)
          omega
        · exact hok
      have hKj1_eq : Kj1 = Kj + Lj := rfl
      have hK_bound : 630138897 * Kj1 ≤ 630138897 * Kj + 630138897 * Ej + 630138897 * b := by
        rw [hKj1_eq]
        omega
      refine ⟨hLj_le, ?_⟩
      omega
    · intro r hr
      intro Kjr Sjr Ljr
      have hKj_pos : 1 ≤ Kj := by
        have hL5 : 5 ≤ len2 n₀ := by
          rcases Nat.lt_or_ge (len2 n₀) 5 with hlt | hok
          · exfalso
            have hb := (pow2_len2_bounds hn1).2.2
            have h2le : 2 ^ len2 n₀ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            have h16 : 2 ^ 4 = 16 := by decide
            omega
          · exact hok
        have hL_le : epochStep n₀ ≤ Kj := by
          have hj1 : j = (j - 1) + 1 := by omega
          have : ∀ t : Nat, epochStep n₀ ≤ epochTotalTime (t + 1) n₀ := by
            intro t; induction t with
            | zero => simp only [Nat.zero_add, epochTotalTime, epochNode]; exact Nat.le_refl _
            | succ t iht =>
              simp only [epochTotalTime]
              exact Nat.le_trans iht (Nat.le_add_right _ _)
          dsimp only [Kj]; rw [hj1]; exact this (j - 1)
        clear hIn hrev
        have h1 : 1 ≤ epochStep n₀ := by unfold epochStep; omega
        exact Nat.le_trans h1 hL_le
      have hIn_j : 2 ^ Kj < 3 ^ Sj := hIn Kj hKj_pos (Nat.le_refl Kj)
      have hdrift := (hpart1 n₀ j hn1).2 r hr
      dsimp only at hdrift
      have h2_lt : 2 ^ (Kj + Kjr + Ljr) < 2 ^ r * 3 ^ Sjr * 2 ^ (Kj + Lj) := by
        have hK1 : Kj1 = Kj + Lj := rfl
        have hKr1 : epochTotalTime (j + r + 1) n₀ = Kjr + Ljr := rfl
        have h1 : 2 ^ (Kj + Kjr + Ljr) < 3 ^ Sj * 2 ^ (Kjr + Ljr) := by
          rw [Nat.add_assoc Kj Kjr Ljr, Nat.pow_add 2]
          exact Nat.mul_lt_mul_of_pos_right hIn_j (Nat.pow_pos (by decide))
        have h2 : 3 ^ Sj * 2 ^ (Kjr + Ljr) < 2 ^ r * 3 ^ Sjr * 2 ^ (Kj + Lj) := by
          rw [← hK1, ← hKr1]
          exact hdrift.2.2.1
        exact Nat.lt_trans h1 h2
      have hres_imp : 3 ^ Sjr ≤ 2 ^ (b + Kjr) → Ljr < Lj + b + r := by
        intro hres
        have hm := Nat.mul_le_mul_right (2 ^ (Kj + Lj)) (Nat.mul_le_mul_left (2 ^ r) hres)
        have hR : 2 ^ r * 2 ^ (b + Kjr) * 2 ^ (Kj + Lj) = 2 ^ (Kj + Kjr + Lj + b + r) := by
          rw [← Nat.pow_add 2, ← Nat.pow_add 2]
          congr 1; omega
        rw [hR] at hm
        have hlt := Nat.lt_of_lt_of_le h2_lt hm
        rcases Nat.lt_or_ge Ljr (Lj + b + r) with hok | hbad
        · exact hok
        · exfalso
          have := Nat.pow_le_pow_right (by decide : 0 < 2)
            (by omega : Kj + Kjr + Lj + b + r ≤ Kj + Kjr + Ljr)
          omega
      refine ⟨hres_imp, fun hL_ge => ?_⟩
      rcases Nat.lt_or_ge (2 ^ (b + Kjr)) (3 ^ Sjr) with hok | hbad
      · exact hok
      · exfalso
        have hlt := hres_imp hbad
        omega
  · intro A C₁ m b n₀ hlog hA horb hres_all
    have hn1 : 1 ≤ n₀ := by have := horb.1; omega
    have hK_bound : ∀ i : Nat, i ≤ m →
        (∀ t : Nat, t < i → 3 ^ oddCount (epochTotalTime t n₀) n₀ ≤ 2 ^ (b + epochTotalTime t n₀)) →
        epochTotalTime i n₀ ≤ i * epochStep n₀ + i * b + i * (i - 1) / 2 := by
      intro i
      induction i with
      | zero => intro _ _; simp [epochTotalTime]
      | succ i ih =>
        intro him hres_i
        have ih' := ih (by omega) (fun t ht => hres_i t (by omega))
        have hstep_le : epochStep (epochNode i n₀) ≤ epochStep n₀ + b + i := by
          cases i with
          | zero => simp [epochNode]
          | succ i' =>
            let r := i' + 1
            have hdrift := (hpart1 n₀ 0 hn1).2 r (by omega)
            dsimp only at hdrift
            have hK1 : epochTotalTime 1 n₀ = epochStep n₀ := by simp [epochTotalTime, epochNode]
            have hKr1 : epochTotalTime (0 + r + 1) n₀ =
                epochTotalTime r n₀ + epochStep (epochNode r n₀) := by
              have hs : 0 + r + 1 = r + 1 := by omega
              rw [hs]; rfl
            have h0r : 0 + r = r := Nat.zero_add r
            have hS0 : oddCount (epochTotalTime 0 n₀) n₀ = 0 := by simp [epochTotalTime, oddCount]
            have hres_r := hres_i r (by omega)
            have hlt_pow : 2 ^ (epochTotalTime r n₀ + epochStep (epochNode r n₀)) <
                2 ^ (epochTotalTime r n₀ + epochStep n₀ + b + r) := by
              have h1 := hdrift.2.2.1
              rw [hKr1, h0r, hS0, Nat.pow_zero, Nat.one_mul, hK1] at h1
              have hm := Nat.mul_le_mul_right (2 ^ epochStep n₀) (Nat.mul_le_mul_left (2 ^ r) hres_r)
              have hR : 2 ^ r * 2 ^ (b + epochTotalTime r n₀) * 2 ^ epochStep n₀ =
                  2 ^ (epochTotalTime r n₀ + epochStep n₀ + b + r) := by
                rw [← Nat.pow_add 2, ← Nat.pow_add 2]
                congr 1; omega
              rw [hR] at hm
              exact Nat.lt_of_lt_of_le h1 hm
            rcases Nat.lt_or_ge (epochStep (epochNode r n₀)) (epochStep n₀ + b + r) with hok | hbad
            · dsimp only [r] at hok; omega
            · exfalso
              have := Nat.pow_le_pow_right (by decide : 0 < 2)
                (by omega : epochTotalTime r n₀ + epochStep n₀ + b + r ≤
                  epochTotalTime r n₀ + epochStep (epochNode r n₀))
              omega
        have htri := tri_sum_step i
        simp only [epochTotalTime, Nat.add_sub_cancel]
        have hm1 : (i + 1) * epochStep n₀ = i * epochStep n₀ + epochStep n₀ := by
          rw [Nat.add_mul, Nat.one_mul]
        have hm2 : (i + 1) * b = i * b + b := by rw [Nat.add_mul, Nat.one_mul]
        omega
    have hKm := hK_bound m (Nat.le_refl m) hres_all
    refine ⟨hKm, fun hC => ?_⟩
    have hK_poly : C₁ * (epochTotalTime m n₀) ^ (A + 1) ≤ 2 * n₀ := by
      have hp : (epochTotalTime m n₀) ^ (A + 1) ≤
          (m * epochStep n₀ + m * b + m * (m - 1) / 2) ^ (A + 1) := by
        clear hC
        induction (A + 1) with
        | zero => simp
        | succ d ihd =>
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.mul_le_mul ihd hKm
      exact Nat.le_trans (Nat.mul_le_mul_left C₁ hp) hC
    exact orbit_minimum_poly_inEK_of_log23 hlog hA horb hK_poly

end CollatzResearch
