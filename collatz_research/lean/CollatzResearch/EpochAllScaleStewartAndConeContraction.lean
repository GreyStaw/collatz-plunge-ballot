import CollatzResearch.TruncationTowerReverseCap

/-!
# Round 2 — Half I Draft 3 (Route C2 — Local × Global Two-Sided Squeezing):
`epoch_all_scale_stewart_rebound_and_cone_defect_contraction`

Pure `Init` Lean 4 formalization (zero Mathlib, zero `sorryAx`, zero `native_decide`):
- **Part 3a**: All-epoch (`∀ j : Nat`) Stewart rebound `6 * K* < 2^{s_j}` and 2-step
  anti-resonance propagation (`tail2 x_j → tail3 x_1 → 2^{L_1} < 3^{s_j} → tail2 x_1 → tail3 x_2 → tail2 x_2`).
- **Part 3b**: Normalized cone-defect exponential ratio contraction across `InEK` epoch towers:
  `2^{S_{j+r} - S_j} * C_{j+r} < 4^r * 2^{K_{j+r} - K_j} * 3^{S_{j+r} - S_j} * C_j`
  and `5 * r * (len2 n₀ - 2) < 8 * (S_{j+r} - S_j)`.
- **Part 3c**: Exact global-cone × local-binary-tail identity
  `2^{K_j} * tail2 x_j + 2^{K_{j+1}} = 3^{S_j} * n₀ + C_j`.
-/

namespace CollatzResearch

private theorem pow_le_pow_left_d3 {a b : Nat} (hle : a ≤ b) : ∀ m : Nat, a ^ m ≤ b ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih hle

private theorem pow_lt_pow_left_d3 {a b : Nat} (hlt : a < b) :
    ∀ m : Nat, 1 ≤ m → a ^ m < b ^ m := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => simpa using hlt
    | succ m' =>
      have hm := ih (by omega)
      rw [Nat.pow_succ a (m' + 1), Nat.pow_succ b (m' + 1)]
      have hpos : 0 < b ^ (m' + 1) := Nat.pow_pos (by omega)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt hm))
        (Nat.mul_lt_mul_of_pos_left hlt hpos)

private theorem pow2_ne_pow3_d3 {k S : Nat} (hS : 1 ≤ S) : 2 ^ k ≠ 3 ^ S := by
  intro heq
  have h3_dvd : 3 ∣ 3 ^ S := by
    have : S = (S - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 3 _
  rw [← heq] at h3_dvd
  have h2n3 : ∀ m : Nat, 2 ^ m % 3 ≠ 0 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  have := h2n3 k
  omega

private theorem oddCount_le_k_d3 (k n : Nat) : oddCount k n ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    simp only [oddCount]
    have hp : parity k n ≤ 1 := by unfold parity; omega
    omega

private theorem two_S_step_lin_bound {n₀ : Nat} (horb : IsOrbitMinimum n₀) (i : Nat) :
    5 * (len2 n₀ - 2) < 8 * oddCount (epochStep (epochNode i n₀)) (epochNode i n₀) := by
  have hn1 : 1 ≤ n₀ := by have := horb.1; omega
  have h31 : 31 ≤ n₀ := (orbit_minimum_hammingWeight_ge_five horb).2
  have hband := epoch_local_2x_band_and_ovf3_exact hn1 i
  have hnext_ge : n₀ ≤ epochNode (i + 1) n₀ := by
    rw [epochNode_eq_iterT]; exact horb.2 _
  have hlo := (pow2_len2_bounds hn1).2.1
  have hL5 : 5 ≤ len2 n₀ := by
    rcases Nat.lt_or_ge (len2 n₀) 5 with hlt | hge
    · exfalso
      have hb := (pow2_len2_bounds hn1).2.2
      have h2le : 2 ^ len2 n₀ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h16 : 2 ^ 4 = 16 := by decide
      omega
    · exact hge
  have h2split : 2 ^ (len2 n₀ - 1) = 2 * 2 ^ (len2 n₀ - 2) := by
    have hs : len2 n₀ - 1 = (len2 n₀ - 2) + 1 := by omega
    conv => lhs; rw [hs, Nat.pow_succ, Nat.mul_comm _ 2]
  rw [h2split] at hlo
  have hpow2_lt : 2 ^ (len2 n₀ - 2) < 3 ^ oddCount (epochStep (epochNode i n₀)) (epochNode i n₀) := by
    have := hband.2.1
    omega
  have hp5 := pow_lt_pow_left_d3 hpow2_lt 5 (by decide)
  rw [← Nat.pow_mul 2, ← Nat.pow_mul 3] at hp5
  have h35 : 3 ^ (oddCount (epochStep (epochNode i n₀)) (epochNode i n₀) * 5) ≤
      2 ^ (8 * oddCount (epochStep (epochNode i n₀)) (epochNode i n₀)) := by
    have hb : (3 ^ 5) ^ oddCount (epochStep (epochNode i n₀)) (epochNode i n₀) ≤
        (2 ^ 8) ^ oddCount (epochStep (epochNode i n₀)) (epochNode i n₀) :=
      pow_le_pow_left_d3 (by decide : 3 ^ 5 ≤ 2 ^ 8) _
    rw [← Nat.pow_mul 3 5, ← Nat.pow_mul 2 8, Nat.mul_comm 5] at hb
    exact hb
  have h2lt : 2 ^ ((len2 n₀ - 2) * 5) <
      2 ^ (8 * oddCount (epochStep (epochNode i n₀)) (epochNode i n₀)) :=
    Nat.lt_of_lt_of_le hp5 h35
  rcases Nat.lt_or_ge ((len2 n₀ - 2) * 5)
      (8 * oddCount (epochStep (epochNode i n₀)) (epochNode i n₀)) with hok | hbad
  · omega
  · exfalso
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
    omega

private theorem one_step_cone_defect_contraction {n₀ i : Nat}
    (hi : 1 ≤ i) (horb : IsOrbitMinimum n₀) (hIn : InEK (epochTotalTime i n₀) n₀) :
    let Ki := epochTotalTime i n₀
    let Ki1 := epochTotalTime (i + 1) n₀
    let Ci := correctionTerm Ki n₀
    let Ci1 := correctionTerm Ki1 n₀
    let xi := epochNode i n₀
    let Li := epochStep xi
    let si := oddCount Li xi
    2 ^ si * Ci1 < 4 * 2 ^ Li * 3 ^ si * Ci := by
  intro Ki Ki1 Ci Ci1 xi Li si
  let Si := oddCount Ki n₀
  have hn1 : 1 ≤ n₀ := by have := horb.1; omega
  have h31 : 31 ≤ n₀ := (orbit_minimum_hammingWeight_ge_five horb).2
  have hL_ge5 : 5 ≤ len2 n₀ := by
    rcases Nat.lt_or_ge (len2 n₀) 5 with hlt | hge
    · exfalso
      have hb := (pow2_len2_bounds hn1).2.2
      have h2le : 2 ^ len2 n₀ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h16 : 2 ^ 4 = 16 := by decide
      omega
    · exact hge
  have hKi_pos : 1 ≤ Ki := by
    have h1 : epochStep n₀ ≤ Ki := by
      have hi1 : i = (i - 1) + 1 := by omega
      have hmono : ∀ t : Nat, epochStep n₀ ≤ epochTotalTime (t + 1) n₀ := by
        intro t
        induction t with
        | zero => simp [epochTotalTime, epochNode]
        | succ t iht =>
          simp only [epochTotalTime]
          exact Nat.le_trans iht (Nat.le_add_right _ _)
      dsimp only [Ki]; rw [hi1]; exact hmono (i - 1)
    unfold epochStep at h1
    omega
  have h2K_lt_3S : 2 ^ Ki < 3 ^ Si := hIn Ki hKi_pos (Nat.le_refl Ki)
  have hSi_pos : 1 ≤ Si := by
    rcases Nat.eq_zero_or_pos Si with h0 | hp
    · exfalso; rw [h0, Nat.pow_zero] at h2K_lt_3S
      have h2_ge2 : 2 ≤ 2 ^ Ki := by
        have : 2 ^ 1 ≤ 2 ^ Ki := Nat.pow_le_pow_right (by decide : 0 < 2) hKi_pos
        simpa using this
      omega
    · exact hp
  have hsand_K := correctionTerm_exact_sandwich Ki n₀
  have h3S_le_3C : 3 ^ Si ≤ 3 * Ci := by
    have h2K_ge2 : 2 ≤ 2 ^ Ki := by
      have : 2 ^ 1 ≤ 2 ^ Ki := Nat.pow_le_pow_right (by decide : 0 < 2) hKi_pos
      simpa using this
    have h3S_ge3 : 3 ≤ 3 ^ Si := by
      have : 3 ^ 1 ≤ 3 ^ Si := Nat.pow_le_pow_right (by decide : 0 < 3) hSi_pos
      simpa using this
    have h2S_lt_3S : 2 ^ Si < 3 ^ Si := by
      clear h2K_lt_3S hsand_K h3S_ge3 hKi_pos h2K_ge2 hIn
      have hgen : ∀ s : Nat, 1 ≤ s → 2 ^ s < 3 ^ s := by
        intro s
        induction s with
        | zero => intro h; omega
        | succ s ih =>
          intro _
          cases s with
          | zero => decide
          | succ s' =>
            have := ih (by omega)
            rw [Nat.pow_succ 2, Nat.pow_succ 3]; omega
      exact hgen Si hSi_pos
    -- Actually 3 * (3^S - 2^S) ≥ 3^S whenever 2 * 3^S ≥ 3 * 2^S, i.e. 3^S * 2 ≥ 2^S * 3, which holds for S ≥ 1!
    have h32 : 3 * 2 ^ Si ≤ 2 * 3 ^ Si := by
      have hs1 : Si = (Si - 1) + 1 := by omega
      rw [hs1, Nat.pow_succ 2, Nat.pow_succ 3]
      have hp := pow_le_pow_left_d3 (by decide : 2 ≤ 3) (Si - 1)
      have hL : 3 * (2 ^ (Si - 1) * 2) = 6 * 2 ^ (Si - 1) := by
        rw [Nat.mul_comm (2 ^ (Si - 1)) 2, ← Nat.mul_assoc]
      have hR : 2 * (3 ^ (Si - 1) * 3) = 6 * 3 ^ (Si - 1) := by
        rw [Nat.mul_comm (3 ^ (Si - 1)) 3, ← Nat.mul_assoc]
      rw [hL, hR]
      exact Nat.mul_le_mul_left 6 hp
    have hlo : 3 ^ Si - 2 ^ Si ≤ Ci := hsand_K.1
    have hmul3 : 3 * (3 ^ Si - 2 ^ Si) ≤ 3 * Ci := Nat.mul_le_mul_left 3 hlo
    rw [Nat.mul_sub_left_distrib 3] at hmul3
    have hle23 : 2 ^ Si ≤ 3 ^ Si := Nat.le_of_lt h2S_lt_3S
    omega
  have h2K_lt_3C : 2 ^ Ki < 3 * Ci := Nat.lt_of_lt_of_le h2K_lt_3S h3S_le_3C
  have h2_pos : 1 ≤ 2 ^ Ki := Nat.pow_pos (by decide)
  have hCi_pos : 1 ≤ Ci := by omega
  have hC_rec : Ci1 = 3 ^ si * Ci + 2 ^ Ki * correctionTerm Li xi := by
    have hK_eq : Ki1 = Ki + Li := rfl
    dsimp only [Ci1, si, xi, Ci]
    rw [hK_eq, correctionTerm_add Ki Li n₀, ← epochNode_eq_iterT i n₀]
  have hsand_L := correctionTerm_exact_sandwich Li xi
  have hsi_le_Li : si ≤ Li := oddCount_le_k_d3 Li xi
  have hc_lt : correctionTerm Li xi < 2 ^ (Li - si) * 3 ^ si := by
    have h2le : 1 ≤ 2 ^ si := Nat.pow_pos (by decide)
    have hsub_lt : 3 ^ si - 2 ^ si < 3 ^ si := by
      have : 1 ≤ 3 ^ si := Nat.pow_pos (by decide)
      omega
    exact Nat.lt_of_le_of_lt hsand_L.2.1
      (Nat.mul_lt_mul_of_pos_left hsub_lt (Nat.pow_pos (by decide)))
  have h2si_le_2Li : 2 ^ si ≤ 2 ^ Li :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hsi_le_Li
  have hsplit_2L : 2 ^ si * 2 ^ (Li - si) = 2 ^ Li := by
    rw [← Nat.pow_add 2]; congr 1; omega
  have hterm1 : 2 ^ si * (3 ^ si * Ci) ≤ 1 * 2 ^ Li * 3 ^ si * Ci := by
    have hL : 2 ^ si * (3 ^ si * Ci) = 2 ^ si * (3 ^ si * Ci) := rfl
    have hR : 1 * 2 ^ Li * 3 ^ si * Ci = 2 ^ Li * (3 ^ si * Ci) := by ac_rfl
    rw [hR]
    exact Nat.mul_le_mul_right (3 ^ si * Ci) h2si_le_2Li
  have hterm2 : 2 ^ si * (2 ^ Ki * correctionTerm Li xi) < 3 * 2 ^ Li * 3 ^ si * Ci := by
    have h1 : 2 ^ Ki * correctionTerm Li xi < (3 * Ci) * (2 ^ (Li - si) * 3 ^ si) :=
      Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_right _ (Nat.le_of_lt h2K_lt_3C))
        (Nat.mul_lt_mul_of_pos_left hc_lt (by omega : 0 < 3 * Ci))
    have h2 := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ si)
    have hR : 2 ^ si * ((3 * Ci) * (2 ^ (Li - si) * 3 ^ si)) =
        3 * 2 ^ Li * 3 ^ si * Ci := by
      calc 2 ^ si * ((3 * Ci) * (2 ^ (Li - si) * 3 ^ si))
          = 3 * (2 ^ si * 2 ^ (Li - si)) * 3 ^ si * Ci := by ac_rfl
        _ = 3 * 2 ^ Li * 3 ^ si * Ci := by rw [hsplit_2L]
    rw [hR] at h2
    exact h2
  rw [hC_rec, Nat.mul_add]
  have hR_sum : 1 * 2 ^ Li * 3 ^ si * Ci + 3 * 2 ^ Li * 3 ^ si * Ci =
      4 * 2 ^ Li * 3 ^ si * Ci := by
    have : 1 * (2 ^ Li * 3 ^ si * Ci) + 3 * (2 ^ Li * 3 ^ si * Ci) =
        4 * (2 ^ Li * 3 ^ si * Ci) := by rw [← Nat.add_mul]
    have h1 : 1 * 2 ^ Li * 3 ^ si * Ci = 1 * (2 ^ Li * 3 ^ si * Ci) := by ac_rfl
    have h3 : 3 * 2 ^ Li * 3 ^ si * Ci = 3 * (2 ^ Li * 3 ^ si * Ci) := by ac_rfl
    have h4 : 4 * 2 ^ Li * 3 ^ si * Ci = 4 * (2 ^ Li * 3 ^ si * Ci) := by ac_rfl
    rw [h1, h3, h4, this]
  rw [← hR_sum]
  exact Nat.add_lt_add_of_le_of_lt hterm1 hterm2

/-- **Round 2 — Half I Draft 3 (`Route C2`)**:
    All-epoch (`∀ j : Nat`) Stewart dual-base rebound, 2-step anti-resonance propagation,
    cross-epoch cone-defect exponential contraction, and global-cone × binary-tail identity. -/
theorem epoch_all_scale_stewart_rebound_and_cone_defect_contraction :
    (∀ A C₁ : Nat, TwoSidedLog23IrrationalityMeasure A C₁ → 1 ≤ A →
      ∃ L₀ : Nat, ∀ n₀ : Nat, IsOrbitMinimum n₀ → L₀ ≤ len2 n₀ →
        ∀ j : Nat,
          let xj := epochNode j n₀
          let x1 := epochNode (j + 1) n₀
          let x2 := epochNode (j + 2) n₀
          let Lj := epochStep xj
          let L1 := epochStep x1
          let L2 := epochStep x2
          let sj := oddCount Lj xj
          let s1 := oddCount L1 x1
          let Kstar := C₁ * (len2 x1 - 1) ^ A
          6 * Kstar < 2 ^ sj ∧
          (6 * Kstar * tail2 xj < 2 ^ Lj →
            3 * Kstar * tail3 x1 < 3 ^ sj ∧
            2 ^ L1 < 3 ^ sj ∧
            x1 < 2 * Kstar * tail2 x1 ∧
            3 ^ s1 < 2 * Kstar * tail3 x2 ∧
            (2 ^ L2 < 3 ^ s1 → 2 ^ L2 < 2 * Kstar * tail2 x2))) ∧
    (∀ j r n₀ : Nat, 1 ≤ j → IsOrbitMinimum n₀ → InEK (epochTotalTime (j + r) n₀) n₀ →
      let Kj := epochTotalTime j n₀
      let Kjr := epochTotalTime (j + r) n₀
      let Sj := oddCount Kj n₀
      let Sjr := oddCount Kjr n₀
      let Cj := correctionTerm Kj n₀
      let Cjr := correctionTerm Kjr n₀
      2 ^ (Sjr - Sj) * Cjr ≤ 4 ^ r * 2 ^ (Kjr - Kj) * 3 ^ (Sjr - Sj) * Cj ∧
      (1 ≤ r → 2 ^ (Sjr - Sj) * Cjr < 4 ^ r * 2 ^ (Kjr - Kj) * 3 ^ (Sjr - Sj) * Cj) ∧
      5 * r * (len2 n₀ - 2) ≤ 8 * (Sjr - Sj) ∧
      (1 ≤ r → 5 * r * (len2 n₀ - 2) < 8 * (Sjr - Sj))) ∧
    (∀ n₀ j : Nat, 1 ≤ n₀ →
      let Kj := epochTotalTime j n₀
      let Kj1 := epochTotalTime (j + 1) n₀
      let Sj := oddCount Kj n₀
      let Cj := correctionTerm Kj n₀
      let xj := epochNode j n₀
      2 ^ Kj * tail2 xj + 2 ^ Kj1 = 3 ^ Sj * n₀ + Cj) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A C₁ hlog hA
    rcases exists_pow2_gt_mul_pow (8 * A) ((6 * C₁) ^ 8 * 2 ^ 10) with ⟨L₁, hL₁⟩
    refine ⟨max L₁ 6, fun n₀ horb hL_ge j => ?_⟩
    intro xj x1 x2 Lj L1 L2 sj s1 Kstar
    have hn1 : 1 ≤ n₀ := by have := horb.1; omega
    have hL_ge_L1 : L₁ ≤ len2 n₀ := Nat.le_trans (Nat.le_max_left _ _) hL_ge
    have hL_ge_6 : 6 ≤ len2 n₀ := Nat.le_trans (Nat.le_max_right _ _) hL_ge
    have hxj_ge : n₀ ≤ xj := by dsimp only [xj]; rw [epochNode_eq_iterT]; exact horb.2 _
    have hx1_ge : n₀ ≤ x1 := by dsimp only [x1]; rw [epochNode_eq_iterT]; exact horb.2 _
    have hx2_ge : n₀ ≤ x2 := by dsimp only [x2]; rw [epochNode_eq_iterT]; exact horb.2 _
    have hxj_pos : 1 ≤ xj := by omega
    have hx1_pos : 1 ≤ x1 := by omega
    have hx2_pos : 1 ≤ x2 := by omega
    have hlen_x1_ge : len2 n₀ ≤ len2 x1 := len2_mono hx1_ge
    have hlen_x1_L1 : L₁ ≤ len2 x1 := Nat.le_trans hL_ge_L1 hlen_x1_ge
    have hlen_x1_6 : 6 ≤ len2 x1 := Nat.le_trans hL_ge_6 hlen_x1_ge
    have hrev := (truncation_tower_unconditional_reverse_cap horb.1 (by omega : 1 ≤ j + 1)).2.2.2.1
    simp only [Nat.add_sub_cancel] at hrev
    change 5 * len2 x1 ≤ 8 * sj + 9 at hrev
    have hsj_pow8 : 6 * Kstar < 2 ^ sj := by
      have hbound_8 : (6 * Kstar) ^ 8 * 2 ^ 10 < (2 ^ sj) ^ 8 * 2 ^ 10 := by
        have hK_le : 6 * Kstar ≤ 6 * C₁ * (len2 x1) ^ A := by
          dsimp only [Kstar]
          have hp : (len2 x1 - 1) ^ A ≤ (len2 x1) ^ A :=
            pow_le_pow_left_d3 (by omega : len2 x1 - 1 ≤ len2 x1) A
          rw [← Nat.mul_assoc 6 C₁]
          exact Nat.mul_le_mul_left (6 * C₁) hp
        have h8_le : (6 * Kstar) ^ 8 * 2 ^ 10 ≤ (6 * C₁) ^ 8 * 2 ^ 10 * (len2 x1) ^ (8 * A) := by
          have hp8 := pow_le_pow_left_d3 hK_le 8
          rw [Nat.mul_pow (6 * C₁) ((len2 x1) ^ A) 8, ← Nat.pow_mul (len2 x1) A 8,
              Nat.mul_comm A 8] at hp8
          have hmul := Nat.mul_le_mul_right (2 ^ 10) hp8
          have hR : (6 * C₁) ^ 8 * (len2 x1) ^ (8 * A) * 2 ^ 10 =
              (6 * C₁) ^ 8 * 2 ^ 10 * (len2 x1) ^ (8 * A) := by ac_rfl
          rw [hR] at hmul
          exact hmul
        have hlt_exp := hL₁ (len2 x1) hlen_x1_L1
        have h2le5 : 2 ^ (len2 x1 - 1) ≤ 2 ^ (5 * len2 x1) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hsplit5 : 2 ^ (5 * len2 x1) = 2 ^ (5 * len2 x1 - 10) * 2 ^ 10 := by
          rw [← Nat.pow_add 2]; congr 1; omega
        have h5_lt_8s : 2 ^ (5 * len2 x1 - 10) < 2 ^ (8 * sj) := by
          have hlt_exp5 : 5 * len2 x1 - 10 < 8 * sj := by omega
          have hd_eq : 8 * sj = (5 * len2 x1 - 10) + (8 * sj - (5 * len2 x1 - 10)) := by omega
          rw [hd_eq, Nat.pow_add 2]
          have h2_ge2 : 2 ≤ 2 ^ (8 * sj - (5 * len2 x1 - 10)) := by
            have : 2 ^ 1 ≤ 2 ^ (8 * sj - (5 * len2 x1 - 10)) :=
              Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            simpa using this
          have hpos2 : 0 < 2 ^ (5 * len2 x1 - 10) := Nat.pow_pos (by decide)
          have hm := Nat.mul_lt_mul_of_pos_left h2_ge2 hpos2
          omega
        have h8sj : 2 ^ (8 * sj) = (2 ^ sj) ^ 8 := by rw [← Nat.pow_mul, Nat.mul_comm sj 8]
        rw [h8sj] at h5_lt_8s
        have hlt_rhs : 2 ^ (5 * len2 x1) < (2 ^ sj) ^ 8 * 2 ^ 10 := by
          rw [hsplit5]
          exact Nat.mul_lt_mul_of_pos_right h5_lt_8s (Nat.pow_pos (by decide))
        exact Nat.lt_of_le_of_lt h8_le (Nat.lt_trans hlt_exp (Nat.lt_of_le_of_lt h2le5 hlt_rhs))
      have hpow8_lt : (6 * Kstar) ^ 8 < (2 ^ sj) ^ 8 :=
        Nat.lt_of_mul_lt_mul_right hbound_8
      rcases Nat.lt_or_ge (6 * Kstar) (2 ^ sj) with hok | hbad
      · exact hok
      · exfalso
        have := pow_le_pow_left_d3 hbad 8
        omega
    refine ⟨hsj_pow8, fun hres => ?_⟩
    have htr0 := epoch_dual_base_mantissa_transport hn1 j
    change tail3 x1 = x1 - 3 ^ sj ∧
      2 ^ Lj * tail3 x1 = 3 ^ sj * tail2 xj + correctionTerm Lj xj ∧
      3 ^ sj * tail2 xj + (3 ^ sj - 2 ^ sj) ≤ 2 ^ Lj * tail3 x1 ∧
      2 ^ Lj * tail3 x1 ≤ 3 ^ sj * tail2 xj + 2 ^ (Lj - sj) * (3 ^ sj - 2 ^ sj) at htr0
    have hband0 := epoch_local_2x_band_and_ovf3_exact hn1 j
    change 3 ^ sj ≤ x1 ∧ x1 < 2 * 3 ^ sj ∧ len3 x1 = sj + 1 ∧
      x1 / 3 ^ sj = 1 ∧ orbitOvf3Sum Lj xj + 1 = len3 xj at hband0
    have hsj_pos : 1 ≤ sj := by
      rcases Nat.eq_zero_or_pos sj with h0 | hp
      · exfalso
        have : 2 ^ sj = 1 := by rw [h0]
        have hK_pos : 1 ≤ Kstar := by
          dsimp only [Kstar]
          exact Nat.mul_pos hlog.1.1 (Nat.pow_pos (by omega))
        omega
      · exact hp
    have h3K_tail3 : 3 * Kstar * tail3 x1 < 3 ^ sj := by
      have hsj_le_Lj : sj ≤ Lj := oddCount_le_k_d3 Lj xj
      have hmul6 : 6 * Kstar * (2 ^ Lj * tail3 x1) ≤
          3 ^ sj * (6 * Kstar * tail2 xj) + 6 * Kstar * 2 ^ (Lj - sj) * (3 ^ sj - 2 ^ sj) := by
        have h1 := Nat.mul_le_mul_left (6 * Kstar) htr0.2.2.2
        rw [Nat.mul_add] at h1
        have hL1 : 6 * Kstar * (3 ^ sj * tail2 xj) = 3 ^ sj * (6 * Kstar * tail2 xj) := by ac_rfl
        have hL2 : 6 * Kstar * (2 ^ (Lj - sj) * (3 ^ sj - 2 ^ sj)) =
            6 * Kstar * 2 ^ (Lj - sj) * (3 ^ sj - 2 ^ sj) := by ac_rfl
        rw [hL1, hL2] at h1
        exact h1
      have ht1 : 3 ^ sj * (6 * Kstar * tail2 xj) < 3 ^ sj * 2 ^ Lj :=
        Nat.mul_lt_mul_of_pos_left hres (Nat.pow_pos (by decide))
      have ht2 : 6 * Kstar * 2 ^ (Lj - sj) * (3 ^ sj - 2 ^ sj) < 2 ^ Lj * 3 ^ sj := by
        have hsub_lt : 3 ^ sj - 2 ^ sj < 3 ^ sj := by
          have : 1 ≤ 3 ^ sj := Nat.pow_pos (by decide)
          omega
        have ha : 6 * Kstar * 2 ^ (Lj - sj) < 2 ^ sj * 2 ^ (Lj - sj) :=
          Nat.mul_lt_mul_of_pos_right hsj_pow8 (Nat.pow_pos (by decide))
        have hsplit : 2 ^ sj * 2 ^ (Lj - sj) = 2 ^ Lj := by
          rw [← Nat.pow_add 2]; congr 1; omega
        rw [hsplit] at ha
        exact Nat.lt_of_le_of_lt
          (Nat.mul_le_mul_right _ (Nat.le_of_lt ha))
          (Nat.mul_lt_mul_of_pos_left hsub_lt (Nat.pow_pos (by decide)))
      have hsum : 6 * Kstar * (2 ^ Lj * tail3 x1) < 2 * (2 ^ Lj * 3 ^ sj) := by
        have hR : 3 ^ sj * 2 ^ Lj + 2 ^ Lj * 3 ^ sj = 2 * (2 ^ Lj * 3 ^ sj) := by
          rw [Nat.mul_comm (3 ^ sj) (2 ^ Lj)]; omega
        rw [← hR]
        exact Nat.lt_of_le_of_lt hmul6 (Nat.add_lt_add ht1 ht2)
      have hL : 6 * Kstar * (2 ^ Lj * tail3 x1) = (2 * 2 ^ Lj) * (3 * Kstar * tail3 x1) := by
        rw [show (6 : Nat) = 2 * 3 from rfl]; ac_rfl
      have hR : 2 * (2 ^ Lj * 3 ^ sj) = (2 * 2 ^ Lj) * 3 ^ sj := by ac_rfl
      rw [hL, hR] at hsum
      exact Nat.lt_of_mul_lt_mul_left hsum
    have hL1_ge5 : 5 ≤ L1 := by
      dsimp only [L1, epochStep]; omega
    have h2L1_lt_3sj : 2 ^ L1 < 3 ^ sj := by
      have hne := pow2_ne_pow3_d3 (k := L1) hsj_pos
      rcases Nat.lt_or_ge (2 ^ L1) (3 ^ sj) with hok | hbad
      · exact hok
      · exfalso
        have h3lt2 : 3 ^ sj < 2 ^ L1 := by omega
        have h2L1_le : 2 ^ L1 ≤ x1 := (pow2_len2_bounds hx1_pos).2.1
        have hsub_le : 2 ^ L1 - 3 ^ sj ≤ tail3 x1 := by
          rw [htr0.1]
          omega
        have hrhin := hlog.1.2 L1 sj (by omega) hsj_pos h3lt2
        have hle_tail : 3 ^ sj ≤ Kstar * tail3 x1 := by
          have hm := Nat.mul_le_mul_left Kstar hsub_le
          dsimp only [Kstar, L1, epochStep] at hm hrhin ⊢
          exact Nat.le_trans hrhin hm
        rw [Nat.mul_assoc 3 Kstar (tail3 x1)] at h3K_tail3
        omega
    have hx1_lt_2K : x1 < 2 * Kstar * tail2 x1 := by
      have hrhin := hlog.2 L1 sj (by omega) hsj_pos h2L1_lt_3sj
      have h3_le_x1 : 3 ^ sj ≤ x1 := hband0.1
      have htail2_eq : tail2 x1 = x1 - 2 ^ L1 := rfl
      have hsub_le : 3 ^ sj - 2 ^ L1 ≤ tail2 x1 := by rw [htail2_eq]; omega
      have h2L1_le_K : 2 ^ L1 ≤ Kstar * tail2 x1 := by
        have hm := Nat.mul_le_mul_left Kstar hsub_le
        dsimp only [Kstar, L1, epochStep] at hm hrhin ⊢
        exact Nat.le_trans hrhin hm
      have hx1_lt_2 : x1 < 2 * 2 ^ L1 := by
        have hb := (pow2_len2_bounds hx1_pos).2.2
        have hs : len2 x1 = L1 + 1 := by dsimp only [L1, epochStep]; omega
        rw [hs, Nat.pow_succ, Nat.mul_comm _ 2] at hb
        exact hb
      have hmul := Nat.mul_le_mul_left 2 h2L1_le_K
      rw [← Nat.mul_assoc 2 Kstar (tail2 x1)] at hmul
      omega
    have htr1 := epoch_dual_base_mantissa_transport hn1 (j + 1)
    change tail3 x2 = x2 - 3 ^ s1 ∧
      2 ^ L1 * tail3 x2 = 3 ^ s1 * tail2 x1 + correctionTerm L1 x1 ∧
      3 ^ s1 * tail2 x1 + (3 ^ s1 - 2 ^ s1) ≤ 2 ^ L1 * tail3 x2 ∧
      2 ^ L1 * tail3 x2 ≤ 3 ^ s1 * tail2 x1 + 2 ^ (L1 - s1) * (3 ^ s1 - 2 ^ s1) at htr1
    have hband1 := epoch_local_2x_band_and_ovf3_exact hn1 (j + 1)
    change 3 ^ s1 ≤ x2 ∧ x2 < 2 * 3 ^ s1 ∧ len3 x2 = s1 + 1 ∧
      x2 / 3 ^ s1 = 1 ∧ orbitOvf3Sum L1 x1 + 1 = len3 x1 at hband1
    have hs1_pos : 1 ≤ s1 := by
      have h5 := two_S_step_lin_bound horb (j + 1)
      change 5 * (len2 n₀ - 2) < 8 * s1 at h5
      omega
    have h3s1_lt : 3 ^ s1 < 2 * Kstar * tail3 x2 := by
      have h2_lt_3_s1 : 2 ^ s1 < 3 ^ s1 := by
        clear h2L1_lt_3sj h3K_tail3 hres hx1_lt_2K htr0 hband0 htr1 hband1 hsj_pow8
        have hgen : ∀ s : Nat, 1 ≤ s → 2 ^ s < 3 ^ s := by
          intro s
          induction s with
          | zero => intro h; omega
          | succ s ih =>
            intro _
            cases s with
            | zero => decide
            | succ s' => have := ih (by omega); rw [Nat.pow_succ 2, Nat.pow_succ 3]; omega
        exact hgen s1 hs1_pos
      have hstrict : 3 ^ s1 * tail2 x1 < 2 ^ L1 * tail3 x2 := by
        have := htr1.2.2.1
        omega
      have hmul_lt := Nat.mul_lt_mul_of_pos_left hstrict (by
        have : 1 ≤ 2 * Kstar := Nat.mul_pos (by decide) (Nat.mul_pos hlog.1.1 (Nat.pow_pos (by omega)))
        exact this)
      have h2L1_le_x1 : 2 ^ L1 ≤ x1 := (pow2_len2_bounds hx1_pos).2.1
      have hlhs_ge : 3 ^ s1 * 2 ^ L1 < 2 * Kstar * (3 ^ s1 * tail2 x1) := by
        have h1 : 3 ^ s1 * x1 < 3 ^ s1 * (2 * Kstar * tail2 x1) :=
          Nat.mul_lt_mul_of_pos_left hx1_lt_2K (Nat.pow_pos (by decide))
        have h2 : 3 ^ s1 * 2 ^ L1 ≤ 3 ^ s1 * x1 := Nat.mul_le_mul_left _ h2L1_le_x1
        have hR : 3 ^ s1 * (2 * Kstar * tail2 x1) = 2 * Kstar * (3 ^ s1 * tail2 x1) := by ac_rfl
        rw [← hR]
        exact Nat.lt_of_le_of_lt h2 h1
      have hcomb : 2 ^ L1 * 3 ^ s1 < 2 ^ L1 * (2 * Kstar * tail3 x2) := by
        have hL : 2 ^ L1 * 3 ^ s1 = 3 ^ s1 * 2 ^ L1 := by ac_rfl
        have hR : 2 ^ L1 * (2 * Kstar * tail3 x2) = 2 * Kstar * (2 ^ L1 * tail3 x2) := by ac_rfl
        rw [hL, hR]
        exact Nat.lt_trans hlhs_ge hmul_lt
      exact Nat.lt_of_mul_lt_mul_left hcomb
    refine ⟨h3K_tail3, h2L1_lt_3sj, hx1_lt_2K, h3s1_lt, ?_⟩
    intro h2L2_lt
    have h2L2_lt_x2 : 2 ^ L2 ≤ x2 := (pow2_len2_bounds hx2_pos).2.1
    have htail_lt : tail3 x2 < tail2 x2 := by
      rw [htr1.1]
      have htail2_eq : tail2 x2 = x2 - 2 ^ L2 := rfl
      rw [htail2_eq]
      omega
    have hmul : 2 * Kstar * tail3 x2 ≤ 2 * Kstar * tail2 x2 :=
      Nat.mul_le_mul_left (2 * Kstar) (Nat.le_of_lt htail_lt)
    exact Nat.lt_of_lt_of_le (Nat.lt_trans h2L2_lt h3s1_lt) hmul
  · intro j r n₀ hj horb hIn
    have hrec : ∀ t : Nat,
        InEK (epochTotalTime (j + t) n₀) n₀ →
        let Kj := epochTotalTime j n₀
        let Kjt := epochTotalTime (j + t) n₀
        let Sj := oddCount Kj n₀
        let Sjt := oddCount Kjt n₀
        let Cj := correctionTerm Kj n₀
        let Cjt := correctionTerm Kjt n₀
        2 ^ (Sjt - Sj) * Cjt ≤ 4 ^ t * 2 ^ (Kjt - Kj) * 3 ^ (Sjt - Sj) * Cj ∧
        (1 ≤ t → 2 ^ (Sjt - Sj) * Cjt < 4 ^ t * 2 ^ (Kjt - Kj) * 3 ^ (Sjt - Sj) * Cj) ∧
        5 * t * (len2 n₀ - 2) ≤ 8 * (Sjt - Sj) ∧
        (1 ≤ t → 5 * t * (len2 n₀ - 2) < 8 * (Sjt - Sj)) := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [Nat.add_zero, Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero]
        exact ⟨Nat.le_refl _, (fun h => by omega), Nat.le_refl _, (fun h => by omega)⟩
      | succ t ih =>
        intro hIn_succ
        have hK_mono : ∀ a b : Nat, a ≤ b → epochTotalTime a n₀ ≤ epochTotalTime b n₀ := by
          intro a b hab
          have hex : ∃ d, b = a + d := ⟨b - a, (Nat.add_sub_of_le hab).symm⟩
          rcases hex with ⟨d, rfl⟩
          induction d with
          | zero => simp
          | succ d ihd =>
            have hs : a + (d + 1) = (a + d) + 1 := by omega
            rw [hs]; simp only [epochTotalTime]; omega
        have hIn_t : InEK (epochTotalTime (j + t) n₀) n₀ := by
          intro k hk1 hkK
          exact hIn_succ k hk1 (Nat.le_trans hkK (hK_mono (j + t) (j + (t + 1)) (by omega)))
        have ih' := ih hIn_t
        have hstep := one_step_cone_defect_contraction (i := j + t) (by omega) horb hIn_t
        have hS_step := two_S_step_lin_bound horb (j + t)
        have hS_mono : oddCount (epochTotalTime j n₀) n₀ ≤ oddCount (epochTotalTime (j + t) n₀) n₀ := by
          have hKm := hK_mono j (j + t) (by omega)
          have hex : ∃ d, epochTotalTime (j + t) n₀ = epochTotalTime j n₀ + d :=
            ⟨_, (Nat.add_sub_of_le hKm).symm⟩
          rcases hex with ⟨d, hd⟩
          rw [hd, oddCount_add]; omega
        have hS_add : oddCount (epochTotalTime (j + (t + 1)) n₀) n₀ =
            oddCount (epochTotalTime (j + t) n₀) n₀ +
            oddCount (epochStep (epochNode (j + t) n₀)) (epochNode (j + t) n₀) := by
          have hs : j + (t + 1) = (j + t) + 1 := by omega
          rw [hs]; simp only [epochTotalTime]
          rw [oddCount_add, ← epochNode_eq_iterT (j + t) n₀]
        have hS_diff : oddCount (epochTotalTime (j + (t + 1)) n₀) n₀ -
            oddCount (epochTotalTime j n₀) n₀ =
            (oddCount (epochTotalTime (j + t) n₀) n₀ - oddCount (epochTotalTime j n₀) n₀) +
            oddCount (epochStep (epochNode (j + t) n₀)) (epochNode (j + t) n₀) := by omega
        have hKm_jt : epochTotalTime j n₀ ≤ epochTotalTime (j + t) n₀ :=
          hK_mono j (j + t) (by omega)
        have hK_add : epochTotalTime (j + (t + 1)) n₀ =
            epochTotalTime (j + t) n₀ + epochStep (epochNode (j + t) n₀) := by
          have hs : j + (t + 1) = (j + t) + 1 := by omega
          rw [hs]; rfl
        have hK_diff : epochTotalTime (j + (t + 1)) n₀ - epochTotalTime j n₀ =
            (epochTotalTime (j + t) n₀ - epochTotalTime j n₀) +
            epochStep (epochNode (j + t) n₀) := by omega
        dsimp only at hstep ih' ⊢
        let Kj := epochTotalTime j n₀
        let Kjt := epochTotalTime (j + t) n₀
        let Kjt1 := epochTotalTime (j + t + 1) n₀
        let Sj := oddCount Kj n₀
        let Sjt := oddCount Kjt n₀
        let Sjt1 := oddCount Kjt1 n₀
        let Cj := correctionTerm Kj n₀
        let Cjt := correctionTerm Kjt n₀
        let Cjt1 := correctionTerm Kjt1 n₀
        let Lt := epochStep (epochNode (j + t) n₀)
        let st := oddCount Lt (epochNode (j + t) n₀)
        have hKjt1_eq : epochTotalTime (j + (t + 1)) n₀ = Kjt1 := by
          have hs : j + (t + 1) = j + t + 1 := by omega
          rw [hs]
        rw [hKjt1_eq]
        change 2 ^ (Sjt1 - Sj) * Cjt1 ≤ 4 ^ (t + 1) * 2 ^ (Kjt1 - Kj) * 3 ^ (Sjt1 - Sj) * Cj ∧
          (1 ≤ t + 1 → 2 ^ (Sjt1 - Sj) * Cjt1 < 4 ^ (t + 1) * 2 ^ (Kjt1 - Kj) * 3 ^ (Sjt1 - Sj) * Cj) ∧
          5 * (t + 1) * (len2 n₀ - 2) ≤ 8 * (Sjt1 - Sj) ∧
          (1 ≤ t + 1 → 5 * (t + 1) * (len2 n₀ - 2) < 8 * (Sjt1 - Sj))
        have hSjt1_diff : Sjt1 - Sj = (Sjt - Sj) + st := by
          dsimp only [Sjt1, Kjt1, Sjt, Kjt, Sj, Kj, st, Lt]
          exact hS_diff
        have hKjt1_diff : Kjt1 - Kj = (Kjt - Kj) + Lt := by
          dsimp only [Kjt1, Kjt, Kj, Lt]
          exact hK_diff
        have hstrict_C : 2 ^ (Sjt1 - Sj) * Cjt1 < 4 ^ (t + 1) * 2 ^ (Kjt1 - Kj) * 3 ^ (Sjt1 - Sj) * Cj := by
          rw [hSjt1_diff, hKjt1_diff, Nat.pow_add 2 (Sjt - Sj) st,
              Nat.pow_add 2 (Kjt - Kj) Lt, Nat.pow_add 3 (Sjt - Sj) st, Nat.pow_succ 4 t]
          have h1 : 2 ^ (Sjt - Sj) * (2 ^ st * Cjt1) <
              2 ^ (Sjt - Sj) * (4 * 2 ^ Lt * 3 ^ st * Cjt) :=
            Nat.mul_lt_mul_of_pos_left hstep (Nat.pow_pos (by decide))
          have h2 : 2 ^ (Sjt - Sj) * (4 * 2 ^ Lt * 3 ^ st * Cjt) ≤
              (4 * 2 ^ Lt * 3 ^ st) * (4 ^ t * 2 ^ (Kjt - Kj) * 3 ^ (Sjt - Sj) * Cj) := by
            have hL : 2 ^ (Sjt - Sj) * (4 * 2 ^ Lt * 3 ^ st * Cjt) =
                (4 * 2 ^ Lt * 3 ^ st) * (2 ^ (Sjt - Sj) * Cjt) := by ac_rfl
            rw [hL]
            exact Nat.mul_le_mul_left _ ih'.1
          have hL_eq : 2 ^ (Sjt - Sj) * 2 ^ st * Cjt1 = 2 ^ (Sjt - Sj) * (2 ^ st * Cjt1) := by ac_rfl
          have hR_eq : 4 ^ t * 4 * (2 ^ (Kjt - Kj) * 2 ^ Lt) * (3 ^ (Sjt - Sj) * 3 ^ st) * Cj =
              (4 * 2 ^ Lt * 3 ^ st) * (4 ^ t * 2 ^ (Kjt - Kj) * 3 ^ (Sjt - Sj) * Cj) := by ac_rfl
          rw [hL_eq, hR_eq]
          exact Nat.lt_of_lt_of_le h1 h2
        have hstrict_S : 5 * (t + 1) * (len2 n₀ - 2) < 8 * (Sjt1 - Sj) := by
          rw [hSjt1_diff, Nat.mul_add 5 t 1, Nat.mul_one, Nat.add_mul (5 * t) 5 (len2 n₀ - 2), Nat.mul_add 8]
          have hihS := ih'.2.2.1
          dsimp only [Kjt, Sjt, Kjt1, Sjt1, Kj, Sj, Lt, st] at hihS hS_step ⊢
          omega
        exact ⟨Nat.le_of_lt hstrict_C, fun _ => hstrict_C, Nat.le_of_lt hstrict_S, fun _ => hstrict_S⟩
    exact hrec r hIn
  · intro n₀ j hn₀
    intro Kj Kj1 Sj Cj xj
    have hxj_pos : 1 ≤ xj := by
      dsimp only [xj]; rw [epochNode_eq_iterT]; exact iterT_pos _ hn₀
    have h2L_le : 2 ^ epochStep xj ≤ xj := (pow2_len2_bounds hxj_pos).2.1
    have htail_eq : tail2 xj + 2 ^ epochStep xj = xj := by
      unfold tail2 epochStep
      exact Nat.sub_add_cancel h2L_le
    have hmul := congrArg (fun z => 2 ^ Kj * z) htail_eq
    dsimp only at hmul
    rw [Nat.mul_add, ← Nat.pow_add 2] at hmul
    have hK1_eq : Kj + epochStep xj = Kj1 := rfl
    have hid := trajectory_identity Kj n₀
    rw [← epochNode_eq_iterT j n₀] at hid
    rw [hK1_eq] at hmul
    exact hmul.trans hid

end CollatzResearch
