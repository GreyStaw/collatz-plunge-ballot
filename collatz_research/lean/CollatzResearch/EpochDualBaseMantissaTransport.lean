import CollatzResearch.MultiEpochInEKTowerAndSharpCorrectionEnvelope

/-!
# Draft 2 (Route C2 — Local): `epoch_dual_base_mantissa_transport_and_stewart_alternation`

Formalization in Pure `Init` Lean 4 (zero Mathlib, zero `sorryAx`, zero `native_decide`):
1. **Unconditional Exact `2x`-Band, Ternary Length, and Overflow Telescoping (Zero Rhin)**:
   For `1 ≤ n₀` (in particular `2 ≤ n₀`), `j : Nat`, and `m : Nat`:
   - `3 ^ s_j ≤ x_{j+1} < 2 * 3 ^ s_j`
   - `len3 x_{j+1} = s_j + 1`
   - `x_{j+1} / 3 ^ s_j = 1`
   - `orbitOvf3Sum L_j x_j + 1 = len3 x_j`
   - `∑_{j=1}^m len3 x_j = S_m + m`
2. **Unconditional Scale-Invariant Dual-Base Mantissa Transport & Reverse-Cap**:
   - `tail3 x_{j+1} = x_{j+1} - 3 ^ s_j`
   - `2 ^ L_j * tail3 x_{j+1} = 3 ^ s_j * tail2 x_j + c_j`
   - `3 ^ s_j * tail2 x_j + (3 ^ s_j - 2 ^ s_j) ≤ 2 ^ L_j * tail3 x_{j+1} ≤ 3 ^ s_j * tail2 x_j + 2 ^ (L_j - s_j) * (3 ^ s_j - 2 ^ s_j)`
3. **Cross-Epoch Stewart Top-Gap Alternation under `TwoSidedLog23IrrationalityMeasure A C₁`**:
   Explicit threshold `L₀` such that for any `IsOrbitMinimum n₀` with `L₀ ≤ len2 n₀` and any epoch
   `j < len2 n₀ / (2 * (A + 2))`:
   - `6 * C₁ * (len2 x_{j+1} - 1) ^ A < 2 ^ s_j`;
   - If `6 * C₁ * (len2 x_{j+1} - 1) ^ A * tail2 x_j < 2 ^ L_j`, then
     `3 * C₁ * (len2 x_{j+1} - 1) ^ A * tail3 x_{j+1} < x_{j+1}` and hence by
     `stewart_two_sided_top_gap_uncertainty`:
     `x_{j+1} < 2 * C₁ * (len2 x_{j+1} - 1) ^ A * tail2 x_{j+1}`.
-/

namespace CollatzResearch

/-- Binary top tail `x - 2 ^ (len2 x - 1)`. -/
def tail2 (x : Nat) : Nat := x - 2 ^ (len2 x - 1)

/-- Ternary top tail `x % 3 ^ (len3 x - 1)`. -/
def tail3 (x : Nat) : Nat := x % 3 ^ (len3 x - 1)

/-- Cumulative ternary bit-lengths `∑_{j=1}^m len3 (epochNode j n₀)`. -/
def epochLen3Sum : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, n₀ => epochLen3Sum m n₀ + len3 (epochNode (m + 1) n₀)

private theorem div_eq_one_of_bounds_r35 {a b : Nat} (h1 : b ≤ a) (h2 : a < 2 * b) : a / b = 1 := by
  have hpos : 0 < b := by omega
  have hge1 : 1 ≤ a / b := by
    rcases Nat.eq_zero_or_pos (a / b) with h0 | hp
    · exfalso
      have hs := Nat.div_add_mod a b
      have hm := Nat.mod_lt a hpos
      rw [h0, Nat.mul_zero, Nat.zero_add] at hs
      omega
    · exact hp
  rcases Nat.lt_or_ge (a / b) 2 with hlt | hge2
  · omega
  · exfalso
    have hmul : b * 2 ≤ b * (a / b) := Nat.mul_le_mul_left b hge2
    have hsplit := Nat.div_add_mod a b
    omega

/-! ## Part 1: Unconditional Exact `2x`-Band, Ternary Length, and Overflow Telescoping -/

private theorem len3_one_eq_one : len3 1 = 1 := by
  have hb := pow3_len3_bounds (by decide : 1 ≤ 1)
  have h1 : 1 ≤ len3 1 := hb.1
  rcases Nat.lt_or_ge (len3 1) 2 with hlt | hge
  · omega
  · exfalso
    have h3 : 3 ^ 1 ≤ 3 ^ (len3 1 - 1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    have hlo := hb.2.1
    omega

/-- **Part 1a (Local Epoch `2x`-Band, Ternary Length, and Exact Overflow Law)**:
    For every `1 ≤ n₀` (in particular `2 ≤ n₀`) and `j : Nat`:
    `3 ^ s_j ≤ x_{j+1} < 2 * 3 ^ s_j`, `len3 x_{j+1} = s_j + 1`, `x_{j+1} / 3 ^ s_j = 1`,
    and `orbitOvf3Sum L_j x_j + 1 = len3 x_j`. -/
theorem epoch_local_2x_band_and_ovf3_exact {n₀ : Nat} (hn₀ : 1 ≤ n₀) (j : Nat) :
    let xj := epochNode j n₀
    let Lj := epochStep xj
    let xnext := epochNode (j + 1) n₀
    let sj := oddCount Lj xj
    3 ^ sj ≤ xnext ∧
    xnext < 2 * 3 ^ sj ∧
    len3 xnext = sj + 1 ∧
    xnext / 3 ^ sj = 1 ∧
    orbitOvf3Sum Lj xj + 1 = len3 xj := by
  intro xj Lj xnext sj
  have hxj_pos : 1 ≤ xj := by
    dsimp only [xj]
    rw [epochNode_eq_iterT]
    exact iterT_pos _ hn₀
  have hb2 := pow2_len2_bounds hxj_pos
  have h2L_lt : xj < 2 * 2 ^ Lj := by
    have hs : len2 xj = Lj + 1 := by dsimp only [Lj, epochStep]; omega
    have hhi := hb2.2.2
    rw [hs, Nat.pow_succ, Nat.mul_comm _ 2] at hhi
    exact hhi
  have hq2 : xj / 2 ^ Lj = 1 := div_eq_one_of_bounds_r35 hb2.2.1 h2L_lt
  have hq3 : xnext / 3 ^ sj = 1 := by
    have hdiag := diagonal_base3_quotient_zero Lj xj
    dsimp only [xnext, sj, epochNode] at hdiag ⊢
    rw [hdiag, hq2]
  have h3s_pos : 0 < 3 ^ sj := Nat.pow_pos (by decide)
  have hsplit := Nat.div_add_mod xnext (3 ^ sj)
  have hmod_lt := Nat.mod_lt xnext h3s_pos
  rw [hq3, Nat.mul_one] at hsplit
  have hband_lo : 3 ^ sj ≤ xnext := by omega
  have hband_hi : xnext < 2 * 3 ^ sj := by omega
  have hlen3_next : len3 xnext = sj + 1 := by
    have h1 : xnext = 1 * 3 ^ sj + xnext % 3 ^ sj := by omega
    rw [h1, len3_mul_pow3_add_eq sj 1 (xnext % 3 ^ sj) (by decide) hmod_lt]
    rw [len3_one_eq_one]
    omega
  have hpre := trajectory_pre_cone_len3_and_ovf3_exact (k := Lj) (n := xj) hxj_pos
    (by dsimp only [Lj, epochStep]; omega)
  have hovf : orbitOvf3Sum Lj xj + 1 = len3 xj := by
    have h2 := hpre.2
    rw [hq2, len3_one_eq_one] at h2
    exact h2
  exact ⟨hband_lo, hband_hi, hlen3_next, hq3, hovf⟩

/-- **Part 1b (Exact Ternary Length Telescoping)**:
    For every `1 ≤ n₀` and `m : Nat`, `∑_{j=1}^m len3 (epochNode j n₀) = S_m + m`. -/
theorem epoch_len3_sum_exact {n₀ : Nat} (hn₀ : 1 ≤ n₀) (m : Nat) :
    epochLen3Sum m n₀ = oddCount (epochTotalTime m n₀) n₀ + m := by
  induction m with
  | zero => simp [epochLen3Sum, epochTotalTime, oddCount]
  | succ m ih =>
    simp only [epochLen3Sum, epochTotalTime]
    rw [oddCount_add, ← epochNode_eq_iterT m n₀]
    have hlen := (epoch_local_2x_band_and_ovf3_exact hn₀ m).2.2.1
    rw [ih, hlen]
    omega

/-! ## Part 2: Unconditional Dual-Base Mantissa Transport & Reverse-Cap -/

/-- **Part 2 (Unconditional Dual-Base Mantissa Transport Law)**:
    For every `1 ≤ n₀` (in particular `2 ≤ n₀`) and `j : Nat`:
    - `tail3 x_{j+1} = x_{j+1} - 3 ^ s_j`
    - `2 ^ L_j * tail3 x_{j+1} = 3 ^ s_j * tail2 x_j + c_j`
    - `3 ^ s_j * tail2 x_j + (3 ^ s_j - 2 ^ s_j) ≤ 2 ^ L_j * tail3 x_{j+1}`
    - `2 ^ L_j * tail3 x_{j+1} ≤ 3 ^ s_j * tail2 x_j + 2 ^ (L_j - s_j) * (3 ^ s_j - 2 ^ s_j)` -/
theorem epoch_dual_base_mantissa_transport {n₀ : Nat} (hn₀ : 1 ≤ n₀) (j : Nat) :
    let xj := epochNode j n₀
    let Lj := epochStep xj
    let xnext := epochNode (j + 1) n₀
    let sj := oddCount Lj xj
    let cj := correctionTerm Lj xj
    tail3 xnext = xnext - 3 ^ sj ∧
    2 ^ Lj * tail3 xnext = 3 ^ sj * tail2 xj + cj ∧
    3 ^ sj * tail2 xj + (3 ^ sj - 2 ^ sj) ≤ 2 ^ Lj * tail3 xnext ∧
    2 ^ Lj * tail3 xnext ≤ 3 ^ sj * tail2 xj + 2 ^ (Lj - sj) * (3 ^ sj - 2 ^ sj) := by
  intro xj Lj xnext sj cj
  have hband := epoch_local_2x_band_and_ovf3_exact hn₀ j
  change 3 ^ sj ≤ xnext ∧ xnext < 2 * 3 ^ sj ∧ len3 xnext = sj + 1 ∧
    xnext / 3 ^ sj = 1 ∧ orbitOvf3Sum Lj xj + 1 = len3 xj at hband
  rcases hband with ⟨hlo, hhi, hlen3, _, _⟩
  have hxj_pos : 1 ≤ xj := by
    dsimp only [xj]; rw [epochNode_eq_iterT]; exact iterT_pos _ hn₀
  have h2L_le : 2 ^ Lj ≤ xj := (pow2_len2_bounds hxj_pos).2.1
  have htail3_eq : tail3 xnext = xnext - 3 ^ sj := by
    unfold tail3
    rw [hlen3]
    have hsub : sj + 1 - 1 = sj := by omega
    rw [hsub]
    have h1 : xnext = 3 ^ sj + (xnext - 3 ^ sj) := (Nat.add_sub_of_le hlo).symm
    have hlt : xnext - 3 ^ sj < 3 ^ sj :=
      Nat.sub_lt_left_of_lt_add hlo (Nat.lt_of_lt_of_eq hhi (Nat.two_mul (3 ^ sj)))
    conv => lhs; rw [h1]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  have htail2_mod : xj % 2 ^ Lj = tail2 xj := by
    unfold tail2
    have hlen_ge1 : 1 ≤ len2 xj := (pow2_len2_bounds hxj_pos).1
    have h2L_lt : xj < 2 * 2 ^ Lj := by
      have hs : len2 xj = Lj + 1 := by dsimp only [Lj, epochStep]; omega
      have hhi2 := (pow2_len2_bounds hxj_pos).2.2
      rw [hs, Nat.pow_succ, Nat.mul_comm _ 2] at hhi2
      exact hhi2
    have h1 : xj = 2 ^ Lj + (xj - 2 ^ Lj) := (Nat.add_sub_of_le h2L_le).symm
    have hlt : xj - 2 ^ Lj < 2 ^ Lj :=
      Nat.sub_lt_left_of_lt_add h2L_le (Nat.lt_of_lt_of_eq h2L_lt (Nat.two_mul (2 ^ Lj)))
    conv => lhs; rw [h1]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
    rfl
  have htail3_mod : xnext % 3 ^ sj = tail3 xnext := by
    unfold tail3
    rw [hlen3]
    have hsub : sj + 1 - 1 = sj := by omega
    rw [hsub]
  have htrans : 2 ^ Lj * tail3 xnext = 3 ^ sj * tail2 xj + cj := by
    have hdual := correctionTerm_diagonal_duality Lj xj
    change cj + (xj % 2 ^ Lj) * 3 ^ sj = 2 ^ Lj * (xnext % 3 ^ sj) at hdual
    rw [htail2_mod, htail3_mod] at hdual
    rw [Nat.mul_comm (tail2 xj) (3 ^ sj)] at hdual
    omega
  have hsand := correctionTerm_exact_sandwich Lj xj
  change 3 ^ sj - 2 ^ sj ≤ cj ∧ cj ≤ 2 ^ (Lj - sj) * (3 ^ sj - 2 ^ sj) ∧ _ at hsand
  exact ⟨htail3_eq, htrans, by omega, by omega⟩

/-! ## Part 3: Cross-Epoch Stewart Top-Gap Alternation under Rhin 1987 -/

/-- **Part 3 (Cross-Epoch Stewart Top-Gap Alternation)**:
    Under `TwoSidedLog23IrrationalityMeasure A C₁` (`1 ≤ A`), there exists an explicit `L₀`
    such that for every `IsOrbitMinimum n₀` with `L₀ ≤ len2 n₀` and every epoch
    `j < len2 n₀ / (2 * (A + 2))`:
    1. `6 * C₁ * (len2 x_{j+1} - 1) ^ A < 2 ^ s_j`;
    2. Whenever `6 * C₁ * (len2 x_{j+1} - 1) ^ A * tail2 x_j < 2 ^ L_j`,
       `3 * C₁ * (len2 x_{j+1} - 1) ^ A * tail3 x_{j+1} < x_{j+1}` and hence
       `x_{j+1} < 2 * C₁ * (len2 x_{j+1} - 1) ^ A * tail2 x_{j+1}`. -/
theorem epoch_stewart_top_gap_alternation {A C₁ : Nat}
    (hlog : TwoSidedLog23IrrationalityMeasure A C₁) (_hA : 1 ≤ A) :
    ∃ L₀ : Nat, ∀ n₀ : Nat, IsOrbitMinimum n₀ → L₀ ≤ len2 n₀ →
      ∀ j : Nat, j < len2 n₀ / (2 * (A + 2)) →
        let xj := epochNode j n₀
        let Lj := epochStep xj
        let xnext := epochNode (j + 1) n₀
        let sj := oddCount Lj xj
        6 * C₁ * (len2 xnext - 1) ^ A < 2 ^ sj ∧
        (6 * C₁ * (len2 xnext - 1) ^ A * tail2 xj < 2 ^ Lj →
          3 * C₁ * (len2 xnext - 1) ^ A * tail3 xnext < xnext ∧
          xnext < 2 * C₁ * (len2 xnext - 1) ^ A * tail2 xnext) := by
  let Kconst := (6 * C₁ * 2 ^ A) ^ 8
  rcases exists_pow2_gt_mul_pow (8 * A) Kconst with ⟨L₁, hL₁⟩
  let L₀ := max L₁ 20
  refine ⟨L₀, fun n₀ horb hL_ge j hj => ?_⟩
  intro xj Lj xnext sj
  have hn1 : 1 ≤ n₀ := by have := horb.1; omega
  have hL_ge_L1 : L₁ ≤ len2 n₀ := Nat.le_trans (Nat.le_max_left _ _) hL_ge
  have hL_ge_20 : 20 ≤ len2 n₀ := Nat.le_trans (Nat.le_max_right _ _) hL_ge
  have h31 : 31 ≤ n₀ := (orbit_minimum_hammingWeight_ge_five horb).2
  have hxnext_ge_n0 : n₀ ≤ xnext := by
    dsimp only [xnext]; rw [epochNode_eq_iterT]; exact horb.2 _
  have hxnext_ge_8 : 8 ≤ xnext := by omega
  have hband := epoch_local_2x_band_and_ovf3_exact hn1 j
  have hband_hi : xnext < 2 * 3 ^ sj := hband.2.1
  have hsj_pow : 2 ^ (len2 n₀ - 2) < 3 ^ sj := by
    have hlo := (pow2_len2_bounds hn1).2.1
    have h2split : 2 ^ (len2 n₀ - 1) = 2 * 2 ^ (len2 n₀ - 2) := by
      have hs : len2 n₀ - 1 = (len2 n₀ - 2) + 1 := by omega
      conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm _ 2]
    rw [h2split] at hlo
    have hlt := Nat.lt_of_le_of_lt hlo (Nat.lt_of_le_of_lt hxnext_ge_n0 hband_hi)
    omega
  have hsj_lin : 5 * (len2 n₀ - 2) < 8 * sj := by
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
    have hp5 := hpow5 5 _ _ (by decide) hsj_pow
    rw [← Nat.pow_mul 2, ← Nat.pow_mul 3] at hp5
    have h35 : 3 ^ (sj * 5) ≤ 2 ^ (8 * sj) := by
      have hb : (3 ^ 5) ^ sj ≤ (2 ^ 8) ^ sj := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) sj
      rw [← Nat.pow_mul 3 5 sj, ← Nat.pow_mul 2 8 sj, Nat.mul_comm 5 sj] at hb
      exact hb
    have hlt2 : 2 ^ ((len2 n₀ - 2) * 5) < 2 ^ (8 * sj) := Nat.lt_of_lt_of_le hp5 h35
    rcases Nat.lt_or_ge ((len2 n₀ - 2) * 5) (8 * sj) with hok | hbad
    · omega
    · exfalso
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
      omega
  have hj_mul : 2 * (A + 2) * (j + 1) ≤ len2 n₀ := by
    have hdiv := Nat.div_add_mod (len2 n₀) (2 * (A + 2))
    have hle : j + 1 ≤ len2 n₀ / (2 * (A + 2)) := hj
    have hmul := Nat.mul_le_mul_left (2 * (A + 2)) hle
    omega
  have h8Aj : 8 * A * (j + 1) ≤ 4 * len2 n₀ - 16 := by
    have h1 : 2 * A * (j + 1) + 4 * (j + 1) ≤ len2 n₀ := by
      have hex : 2 * (A + 2) * (j + 1) = 2 * A * (j + 1) + 4 * (j + 1) := by
        rw [Nat.mul_add 2 A 2, Nat.add_mul]
      omega
    have h2 : 4 ≤ 4 * (j + 1) := Nat.le_mul_of_pos_right 4 (by omega)
    have h3 : 2 * A * (j + 1) ≤ len2 n₀ - 4 := by omega
    have h4 : 4 * (2 * A * (j + 1)) ≤ 4 * (len2 n₀ - 4) := Nat.mul_le_mul_left 4 h3
    have h5 : 4 * (2 * A * (j + 1)) = 8 * A * (j + 1) := by
      have h8 : 4 * (2 * A * (j + 1)) = (4 * 2) * A * (j + 1) := by ac_rfl
      rw [h8]
    omega
  have hgap_exp : 8 * A * (j + 1) + len2 n₀ + 7 ≤ 8 * sj := by omega
  have hstep_ceil : len2 xnext - 1 ≤ 2 ^ (j + 1) * (2 * len2 n₀) := by
    have h85 := (epochStep_sharp_pow85_ceiling (j + 1) hn1).2.1
    change 5 ^ (j + 1) * (epochStep xnext + 2) ≤ 8 ^ (j + 1) * (epochStep n₀ + 2) at h85
    have h8_le_10 : 8 ^ (j + 1) ≤ (2 * 5) ^ (j + 1) :=
      Nat.pow_le_pow_left (by decide : 8 ≤ 2 * 5) (j + 1)
    rw [Nat.mul_pow 2 5 (j + 1)] at h8_le_10
    have hstep_n0 : epochStep n₀ + 2 ≤ 2 * len2 n₀ := by
      unfold epochStep; omega
    have h1 : 5 ^ (j + 1) * (epochStep xnext + 2) ≤
        5 ^ (j + 1) * (2 ^ (j + 1) * (2 * len2 n₀)) := by
      have h2 := Nat.mul_le_mul h8_le_10 hstep_n0
      have hR : 2 ^ (j + 1) * 5 ^ (j + 1) * (2 * len2 n₀) =
          5 ^ (j + 1) * (2 ^ (j + 1) * (2 * len2 n₀)) := by ac_rfl
      rw [hR] at h2
      exact Nat.le_trans h85 h2
    have h2 : epochStep xnext + 2 ≤ 2 ^ (j + 1) * (2 * len2 n₀) :=
      Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))
    change epochStep xnext ≤ 2 ^ (j + 1) * (2 * len2 n₀)
    unfold epochStep at h2 ⊢
    omega
  have hsmall_coeff : 6 * C₁ * (len2 xnext - 1) ^ A < 2 ^ sj := by
    have hpowA : (len2 xnext - 1) ^ A ≤ 2 ^ (A * (j + 1)) * (2 * len2 n₀) ^ A := by
      have h1 := Nat.pow_le_pow_left hstep_ceil A
      rw [Nat.mul_pow (2 ^ (j + 1)) (2 * len2 n₀) A, ← Nat.pow_mul 2 (j + 1) A,
          Nat.mul_comm (j + 1) A] at h1
      exact h1
    have hmul6 : 6 * C₁ * (len2 xnext - 1) ^ A ≤
        (6 * C₁ * 2 ^ A) * (len2 n₀) ^ A * 2 ^ (A * (j + 1)) := by
      have h1 := Nat.mul_le_mul_left (6 * C₁) hpowA
      rw [Nat.mul_pow 2 (len2 n₀) A] at h1
      have hR : 6 * C₁ * (2 ^ (A * (j + 1)) * (2 ^ A * (len2 n₀) ^ A)) =
          (6 * C₁ * 2 ^ A) * (len2 n₀) ^ A * 2 ^ (A * (j + 1)) := by ac_rfl
      rwa [hR] at h1
    have hp8 := Nat.pow_le_pow_left hmul6 8
    rw [Nat.mul_pow ((6 * C₁ * 2 ^ A) * (len2 n₀) ^ A),
        Nat.mul_pow (6 * C₁ * 2 ^ A) ((len2 n₀) ^ A) 8,
        ← Nat.pow_mul (len2 n₀) A 8,
        ← Nat.pow_mul 2 (A * (j + 1)) 8] at hp8
    have hmul_comm : A * 8 = 8 * A := Nat.mul_comm A 8
    have hmul_comm2 : A * (j + 1) * 8 = 8 * A * (j + 1) := by ac_rfl
    rw [hmul_comm, hmul_comm2] at hp8
    have hL_lt := hL₁ (len2 n₀) hL_ge_L1
    have hpow_lt : Kconst * (len2 n₀) ^ (8 * A) < 2 ^ (len2 n₀ + 7) := by
      have hle2 : 2 ^ (len2 n₀ - 1) ≤ 2 ^ (len2 n₀ + 7) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      exact Nat.lt_of_lt_of_le hL_lt hle2
    have hlt8 : (6 * C₁ * (len2 xnext - 1) ^ A) ^ 8 < (2 ^ sj) ^ 8 := by
      have h1 : Kconst * (len2 n₀) ^ (8 * A) * 2 ^ (8 * A * (j + 1)) <
          2 ^ (len2 n₀ + 7) * 2 ^ (8 * A * (j + 1)) :=
        Nat.mul_lt_mul_of_pos_right hpow_lt (Nat.pow_pos (by decide))
      rw [← Nat.pow_add 2] at h1
      have h2 : 2 ^ (len2 n₀ + 7 + 8 * A * (j + 1)) ≤ 2 ^ (8 * sj) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      rw [← Nat.pow_mul 2 sj 8]
      have hmul_8sj : sj * 8 = 8 * sj := Nat.mul_comm sj 8
      rw [hmul_8sj]
      exact Nat.lt_of_le_of_lt hp8 (Nat.lt_of_lt_of_le h1 h2)
    rcases Nat.lt_or_ge (6 * C₁ * (len2 xnext - 1) ^ A) (2 ^ sj) with hok | hbad
    · exact hok
    · exfalso
      have h8 := Nat.pow_le_pow_left hbad 8
      omega
  refine ⟨hsmall_coeff, fun htail2 => ?_⟩
  have htr := epoch_dual_base_mantissa_transport hn1 j
  change tail3 xnext = xnext - 3 ^ sj ∧
    2 ^ Lj * tail3 xnext = 3 ^ sj * tail2 xj + correctionTerm Lj xj ∧
    3 ^ sj * tail2 xj + (3 ^ sj - 2 ^ sj) ≤ 2 ^ Lj * tail3 xnext ∧
    2 ^ Lj * tail3 xnext ≤ 3 ^ sj * tail2 xj + 2 ^ (Lj - sj) * (3 ^ sj - 2 ^ sj) at htr
  have hLj_pos : 1 ≤ Lj := by
    have h31_len : 5 ≤ len2 n₀ := by omega
    have hxj_ge : n₀ ≤ xj := by dsimp only [xj]; rw [epochNode_eq_iterT]; exact horb.2 _
    have hl := len2_mono hxj_ge
    dsimp only [Lj, epochStep]
    omega
  have hsj_le_Lj : sj ≤ Lj := by
    clear htr htail2 hsmall_coeff hstep_ceil hgap_exp h8Aj hj_mul hsj_lin hsj_pow hband
    dsimp only [sj]
    generalize xj = x; generalize Lj = k
    induction k with
    | zero => simp [oddCount]
    | succ k ih =>
      simp only [oddCount]
      have hp : parity k x ≤ 1 := by unfold parity; omega
      omega
  have h3s_pos : 0 < 3 ^ sj := Nat.pow_pos (by decide)
  have h2s_pos : 1 ≤ 2 ^ sj := Nat.pow_pos (by decide)
  have h2Ls_pos : 0 < 2 ^ (Lj - sj) := Nat.pow_pos (by decide)
  have h2L_pos : 0 < 2 ^ Lj := Nat.pow_pos (by decide)
  have hupper : 2 ^ Lj * tail3 xnext < 3 ^ sj * tail2 xj + 2 ^ (Lj - sj) * 3 ^ sj := by
    have hsub : 3 ^ sj - 2 ^ sj < 3 ^ sj := by omega
    have hmul : 2 ^ (Lj - sj) * (3 ^ sj - 2 ^ sj) < 2 ^ (Lj - sj) * 3 ^ sj :=
      Nat.mul_lt_mul_of_pos_left hsub h2Ls_pos
    omega
  let K := C₁ * (len2 xnext - 1) ^ A
  have h6K_s : 6 * K < 2 ^ sj := by dsimp only [K]; rw [← Nat.mul_assoc]; exact hsmall_coeff
  have h6K_L : 6 * K * tail2 xj < 2 ^ Lj := by dsimp only [K]; rw [← Nat.mul_assoc]; exact htail2
  have hmul_6K : 2 * (2 ^ Lj * (3 * K * tail3 xnext)) < 2 * (2 ^ Lj * 3 ^ sj) := by
    have hL_eq : 2 * (2 ^ Lj * (3 * K * tail3 xnext)) = 6 * K * (2 ^ Lj * tail3 xnext) := by
      have h6 : (6 : Nat) = 2 * 3 := by decide
      rw [h6]; ac_rfl
    have hstep1 : 6 * K * (2 ^ Lj * tail3 xnext) ≤
        6 * K * (3 ^ sj * tail2 xj + 2 ^ (Lj - sj) * 3 ^ sj) :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hupper)
    rw [Nat.mul_add] at hstep1
    have hterm1 : 6 * K * (3 ^ sj * tail2 xj) < 3 ^ sj * 2 ^ Lj := by
      have ha : 6 * K * (3 ^ sj * tail2 xj) = 3 ^ sj * (6 * K * tail2 xj) := by ac_rfl
      rw [ha]
      exact Nat.mul_lt_mul_of_pos_left h6K_L h3s_pos
    have hterm2 : 6 * K * (2 ^ (Lj - sj) * 3 ^ sj) < 3 ^ sj * 2 ^ Lj := by
      have ha : 6 * K * (2 ^ (Lj - sj) * 3 ^ sj) = (2 ^ (Lj - sj) * 3 ^ sj) * (6 * K) := by ac_rfl
      have hR : 3 ^ sj * 2 ^ Lj = (2 ^ (Lj - sj) * 3 ^ sj) * 2 ^ sj := by
        have h2pow : 2 ^ Lj = 2 ^ (Lj - sj) * 2 ^ sj := by
          rw [← Nat.pow_add 2]; congr 1; omega
        rw [h2pow]; ac_rfl
      rw [ha, hR]
      exact Nat.mul_lt_mul_of_pos_left h6K_s (Nat.mul_pos h2Ls_pos h3s_pos)
    have hsum : 6 * K * (3 ^ sj * tail2 xj) + 6 * K * (2 ^ (Lj - sj) * 3 ^ sj) <
        3 ^ sj * 2 ^ Lj + 3 ^ sj * 2 ^ Lj := Nat.add_lt_add hterm1 hterm2
    have hR2 : 3 ^ sj * 2 ^ Lj + 3 ^ sj * 2 ^ Lj = 2 * (2 ^ Lj * 3 ^ sj) := by
      rw [Nat.mul_comm (3 ^ sj) (2 ^ Lj)]; omega
    rw [hL_eq]
    omega
  have hcancel : 3 * K * tail3 xnext < 3 ^ sj := by
    have hL : 2 * (2 ^ Lj * (3 * K * tail3 xnext)) = (2 * 2 ^ Lj) * (3 * K * tail3 xnext) := by ac_rfl
    have hR : 2 * (2 ^ Lj * 3 ^ sj) = (2 * 2 ^ Lj) * 3 ^ sj := by ac_rfl
    rw [hL, hR] at hmul_6K
    exact Nat.lt_of_mul_lt_mul_left hmul_6K
  have hstewart_lt : 3 * C₁ * (len2 xnext - 1) ^ A * tail3 xnext < xnext := by
    have h1 : 3 * C₁ * (len2 xnext - 1) ^ A * tail3 xnext = 3 * K * tail3 xnext := by
      dsimp only [K]; ac_rfl
    rw [h1]
    exact Nat.lt_of_lt_of_le hcancel hband.1
  have hstewart := stewart_two_sided_top_gap_uncertainty hlog hxnext_ge_8
  rcases hstewart with hbin | hter
  · exact ⟨hstewart_lt, hbin⟩
  · exfalso
    change xnext < 3 * C₁ * (len2 xnext - 1) ^ A * tail3 xnext at hter
    omega

/-- **Draft 2 Master Theorem (`epoch_dual_base_mantissa_transport_and_stewart_alternation`)**:
    Packages Parts 1, 2, and 3 into a single theorem under `TwoSidedLog23IrrationalityMeasure A C₁`. -/
theorem epoch_dual_base_mantissa_transport_and_stewart_alternation {A C₁ : Nat}
    (hlog : TwoSidedLog23IrrationalityMeasure A C₁) (hA : 1 ≤ A) :
    (∀ n₀ : Nat, 2 ≤ n₀ →
      (∀ j : Nat,
        let xj := epochNode j n₀
        let Lj := epochStep xj
        let xnext := epochNode (j + 1) n₀
        let sj := oddCount Lj xj
        let cj := correctionTerm Lj xj
        3 ^ sj ≤ xnext ∧ xnext < 2 * 3 ^ sj ∧
        len3 xnext = sj + 1 ∧ xnext / 3 ^ sj = 1 ∧
        orbitOvf3Sum Lj xj + 1 = len3 xj ∧
        tail3 xnext = xnext - 3 ^ sj ∧
        2 ^ Lj * tail3 xnext = 3 ^ sj * tail2 xj + cj ∧
        3 ^ sj * tail2 xj + (3 ^ sj - 2 ^ sj) ≤ 2 ^ Lj * tail3 xnext ∧
        2 ^ Lj * tail3 xnext ≤ 3 ^ sj * tail2 xj + 2 ^ (Lj - sj) * (3 ^ sj - 2 ^ sj)) ∧
      (∀ m : Nat, 1 ≤ m → epochLen3Sum m n₀ = oddCount (epochTotalTime m n₀) n₀ + m)) ∧
    (∃ L₀ : Nat, ∀ n₀ : Nat, IsOrbitMinimum n₀ → L₀ ≤ len2 n₀ →
      ∀ j : Nat, j < len2 n₀ / (2 * (A + 2)) →
        let xj := epochNode j n₀
        let Lj := epochStep xj
        let xnext := epochNode (j + 1) n₀
        let sj := oddCount Lj xj
        6 * C₁ * (len2 xnext - 1) ^ A < 2 ^ sj ∧
        (6 * C₁ * (len2 xnext - 1) ^ A * tail2 xj < 2 ^ Lj →
          3 * C₁ * (len2 xnext - 1) ^ A * tail3 xnext < xnext ∧
          xnext < 2 * C₁ * (len2 xnext - 1) ^ A * tail2 xnext)) := by
  refine ⟨fun n₀ hn₀ => ⟨fun j => ?_, fun m _ => epoch_len3_sum_exact (by omega) m⟩,
    epoch_stewart_top_gap_alternation hlog hA⟩
  have hb := epoch_local_2x_band_and_ovf3_exact (by omega : 1 ≤ n₀) j
  have ht := epoch_dual_base_mantissa_transport (by omega : 1 ≤ n₀) j
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩

end CollatzResearch
