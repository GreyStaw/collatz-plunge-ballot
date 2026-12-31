import CollatzResearch.TruncationTowerResonanceProhibition
import CollatzResearch.EpochAllScaleStewartAndConeContraction

/-!
# Stage 3 — Module 61 (`Ω(n₀^{1/30})` Polynomial Epoch Dichotomy & Half-I Unclosability No-Go):
`orbit_minimum_poly_epoch_dichotomy`,
`half1WitnessCand`, `half1WitnessStep`, and
`half1_epoch_envelope_unclosability_nogo`

Pure `Init` Lean 4 formalization (zero Mathlib, zero `sorryAx`, zero custom `axiom`,
zero `native_decide`, zero large enumeration):
- **S3-C2a (`orbit_minimum_poly_epoch_dichotomy`)**:
  Combines Module 58 (`truncation_tower_dual_base_resonance_prohibition`),
  Module 42 (`orbit_minimum_iterated_epochs_all_defect_master`), and
  Module 59 (`epoch_all_scale_stewart_rebound_and_cone_defect_contraction`)
  to prove the global `Ω(n₀^{1/(2(A+1))})` (`n₀^{1/30}` at `A = 14`) dichotomy:
  either surplus explodes past `2^b` in `< m` epochs, OR `m` full causal-cone
  epochs fit simultaneously inside `InEK` with `m + 3` 2D non-overflow carry defects,
  all-scale Stewart rebound, and exponential cone-defect contraction.
- **S3-C2b (`half1_epoch_envelope_unclosability_nogo`)**:
  Constructs an explicit infinite sequence `(x_j, L_j, s_j, c_j, K_j, S_j, C_j)` via
  `half1WitnessStep` satisfying ALL epoch-level envelope, mantissa-transport,
  reverse-cap, `InEK`, cone-defect contraction, resonance-prohibition, and
  two-sided Stewart uncertainty inequalities of Modules 51, 52, 58, 59
  simultaneously for every `j : Nat`.
-/

namespace CollatzResearch

private theorem epochTotalTime_mono_m61 {n₀ : Nat} (a b : Nat) (hab : a ≤ b) :
    epochTotalTime a n₀ ≤ epochTotalTime b n₀ := by
  have hex : ∃ d, b = a + d := ⟨b - a, (Nat.add_sub_of_le hab).symm⟩
  rcases hex with ⟨d, rfl⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hs : a + (d + 1) = (a + d) + 1 := by omega
    rw [hs]
    simp only [epochTotalTime]
    omega

private theorem exists_last_true_m61 (P : Nat → Prop) :
    ∀ d a : Nat, P a → ¬ P (a + d + 1) →
      ∃ m : Nat, a ≤ m ∧ m ≤ a + d ∧ P m ∧ ¬ P (m + 1) := by
  intro d
  induction d with
  | zero =>
    intro a ha hnot
    exact ⟨a, Nat.le_refl a, Nat.le_refl a, ha, hnot⟩
  | succ d ih =>
    intro a ha hnot
    by_cases h1 : P (a + 1)
    · have hnot' : ¬ P ((a + 1) + d + 1) := by
        have : (a + 1) + d + 1 = a + (d + 1) + 1 := by omega
        rwa [this]
      obtain ⟨m, hm1, hm2, hPm, hPn⟩ := ih (a + 1) h1 hnot'
      exact ⟨m, by omega, by omega, hPm, hPn⟩
    · exact ⟨a, Nat.le_refl a, by omega, ha, h1⟩

private theorem quad_to_sq_m61 {L₀ b m : Nat} (hle : 2 * (L₀ + b) ≤ m) :
    m * L₀ + m * b + m * (m - 1) / 2 ≤ m ^ 2 := by
  have hdiv : 2 * (m * (m - 1) / 2) ≤ m * (m - 1) := by
    have h := Nat.div_add_mod (m * (m - 1)) 2
    omega
  have h1 : 2 * (m * L₀) + 2 * (m * b) ≤ m * m := by
    have hL1 : 2 * (m * L₀) + 2 * (m * b) = m * (2 * (L₀ + b)) := by
      rw [Nat.mul_add, Nat.mul_add]; ac_rfl
    rw [hL1]
    exact Nat.mul_le_mul_left m hle
  have h2 : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (by omega)
  have hR : 2 * (m ^ 2) = m * m + m * m := by
    rw [Nat.pow_two]; omega
  omega

/-- **S3-C2a (`Ω(n₀^{1/(2(A+1))})` Polynomial Epoch Dichotomy under Rhin 1987)**:
    1. (**Universal Parametric Form — valid for ALL `n₀, b, m : Nat`**):
       Under `TwoSidedLog23IrrationalityMeasure A C₁`, `1 ≤ A`, `IsOrbitMinimum n₀`, for any `b, m : Nat`
       satisfying `2 * (epochStep n₀ + b) ≤ m` and `C₁ * m ^ (2 * (A + 1)) ≤ 2 * n₀`:
       EITHER surplus explodes past `2^b` in `< m` epochs, OR `m` full causal-cone epochs
       simultaneously fit inside `InEK` with `m + 3` 2D non-overflow carry defects.
    2. (**Explicit `Ω(n₀^{1/(2(A+1))})` Witness Existence + All-Scale Stewart Coupling**):
       For every `b : Nat` there exists an explicit threshold `L_min : Nat` such that every
       `IsOrbitMinimum n₀` with `L_min ≤ len2 n₀` admits `m = ⌊(2 * n₀ / C₁)^{1/(2(A+1))}⌋`
       (`1 ≤ m`, `2 * (epochStep n₀ + b) ≤ m`, `C₁ * m ^ (2 * (A + 1)) ≤ 2 * n₀ < C₁ * (m + 1) ^ (2 * (A + 1))`)
       satisfying the dichotomy with all-scale Stewart rebound and cone-defect contraction. -/
theorem orbit_minimum_poly_epoch_dichotomy
    {A C₁ : Nat} (hlog : TwoSidedLog23IrrationalityMeasure A C₁) (hA : 1 ≤ A) :
    (∀ n₀ b m : Nat, IsOrbitMinimum n₀ →
      2 * (epochStep n₀ + b) ≤ m →
      C₁ * m ^ (2 * (A + 1)) ≤ 2 * n₀ →
      (∃ i : Nat, i < m ∧ 2 ^ (b + epochTotalTime i n₀) < 3 ^ oddCount (epochTotalTime i n₀) n₀) ∨
      ((∀ i : Nat, i < m → 3 ^ oddCount (epochTotalTime i n₀) n₀ ≤ 2 ^ (b + epochTotalTime i n₀)) ∧
        InEK (epochTotalTime m n₀) n₀ ∧
        m ≤ epochS2DefectSum m n₀ ∧
        (1 ≤ m → m + 3 ≤ epochS2DefectSum m n₀) ∧
        orbitOvf3Sum (epochTotalTime m n₀) n₀ + epochS2DefectSum m n₀ ≤
          orbitTau3Sum (epochTotalTime m n₀) n₀)) ∧
    (∀ b : Nat, ∃ L_min : Nat, ∀ n₀ : Nat, IsOrbitMinimum n₀ → L_min ≤ len2 n₀ →
      ∃ m : Nat, 1 ≤ m ∧ 2 * (epochStep n₀ + b) ≤ m ∧
        C₁ * m ^ (2 * (A + 1)) ≤ 2 * n₀ ∧
        2 * n₀ < C₁ * (m + 1) ^ (2 * (A + 1)) ∧
        ((∃ i : Nat, i < m ∧ 2 ^ (b + epochTotalTime i n₀) < 3 ^ oddCount (epochTotalTime i n₀) n₀) ∨
         ((∀ i : Nat, i < m → 3 ^ oddCount (epochTotalTime i n₀) n₀ ≤ 2 ^ (b + epochTotalTime i n₀)) ∧
           InEK (epochTotalTime m n₀) n₀ ∧
           m + 3 ≤ epochS2DefectSum m n₀ ∧
           orbitOvf3Sum (epochTotalTime m n₀) n₀ + (m + 3) ≤ orbitTau3Sum (epochTotalTime m n₀) n₀ ∧
           (∀ j : Nat, j < m →
             6 * C₁ * (len2 (epochNode (j + 1) n₀) - 1) ^ A <
               2 ^ oddCount (epochStep (epochNode j n₀)) (epochNode j n₀)) ∧
           (∀ j r : Nat, 1 ≤ j → j + r ≤ m →
             2 ^ (oddCount (epochTotalTime (j + r) n₀) n₀ - oddCount (epochTotalTime j n₀) n₀) *
               correctionTerm (epochTotalTime (j + r) n₀) n₀ ≤
             4 ^ r * 2 ^ (epochTotalTime (j + r) n₀ - epochTotalTime j n₀) *
               3 ^ (oddCount (epochTotalTime (j + r) n₀) n₀ - oddCount (epochTotalTime j n₀) n₀) *
               correctionTerm (epochTotalTime j n₀) n₀)))) := by
  have hpart1 : ∀ n₀ b m : Nat, IsOrbitMinimum n₀ →
      2 * (epochStep n₀ + b) ≤ m →
      C₁ * m ^ (2 * (A + 1)) ≤ 2 * n₀ →
      (∃ i : Nat, i < m ∧ 2 ^ (b + epochTotalTime i n₀) < 3 ^ oddCount (epochTotalTime i n₀) n₀) ∨
      ((∀ i : Nat, i < m → 3 ^ oddCount (epochTotalTime i n₀) n₀ ≤ 2 ^ (b + epochTotalTime i n₀)) ∧
        InEK (epochTotalTime m n₀) n₀ ∧
        m ≤ epochS2DefectSum m n₀ ∧
        (1 ≤ m → m + 3 ≤ epochS2DefectSum m n₀) ∧
        orbitOvf3Sum (epochTotalTime m n₀) n₀ + epochS2DefectSum m n₀ ≤
          orbitTau3Sum (epochTotalTime m n₀) n₀) := by
    intro n₀ b m horb hstep_m hCm
    by_cases hex : ∃ i : Nat, i < m ∧ 2 ^ (b + epochTotalTime i n₀) < 3 ^ oddCount (epochTotalTime i n₀) n₀
    · exact Or.inl hex
    · right
      have hres_all : ∀ i : Nat, i < m →
          3 ^ oddCount (epochTotalTime i n₀) n₀ ≤ 2 ^ (b + epochTotalTime i n₀) := by
        intro i him
        rcases Nat.lt_or_ge (2 ^ (b + epochTotalTime i n₀)) (3 ^ oddCount (epochTotalTime i n₀) n₀) with hlt | hle
        · exact absurd ⟨i, him, hlt⟩ hex
        · exact hle
      have hsq := quad_to_sq_m61 hstep_m
      have hpow : (m * epochStep n₀ + m * b + m * (m - 1) / 2) ^ (A + 1) ≤ m ^ (2 * (A + 1)) := by
        have hp := Nat.pow_le_pow_left hsq (A + 1)
        rwa [← Nat.pow_mul m 2 (A + 1)] at hp
      have hC_tower : C₁ * (m * epochStep n₀ + m * b + m * (m - 1) / 2) ^ (A + 1) ≤ 2 * n₀ :=
        Nat.le_trans (Nat.mul_le_mul_left C₁ hpow) hCm
      have hIn := (truncation_tower_dual_base_resonance_prohibition.2.2 A C₁ m b n₀ hlog.1 hA horb hres_all).2 hC_tower
      have hn1 : 1 ≤ n₀ := by have := horb.1; omega
      have hdef := orbit_minimum_iterated_epochs_all_defect_master horb m
      have hiter_def := iterated_causal_cone_carry_excess_master m hn1
      exact ⟨hres_all, hIn, hdef.1, hdef.2.1, hiter_def⟩
  refine ⟨hpart1, fun b => ?_⟩
  rcases epoch_all_scale_stewart_rebound_and_cone_defect_contraction.1 A C₁ hlog hA with ⟨L_stewart, hstew⟩
  rcases exists_pow2_gt_mul_pow (2 * (A + 1)) (C₁ * (2 * (b + 1)) ^ (2 * (A + 1))) with ⟨L₁, hL₁⟩
  refine ⟨max (max L₁ L_stewart) 1, fun n₀ horb hL_ge => ?_⟩
  have hn1 : 1 ≤ n₀ := by have := horb.1; omega
  have h31 : 31 ≤ n₀ := (orbit_minimum_hammingWeight_ge_five horb).2
  have hL_ge_L1 : L₁ ≤ len2 n₀ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hL_ge)
  have hL_ge_stew : L_stewart ≤ len2 n₀ := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hL_ge)
  have hL_ge_1 : 1 ≤ len2 n₀ := (pow2_len2_bounds hn1).1
  let a := 2 * (epochStep n₀ + b)
  have ha_ge8 : 8 ≤ a := by
    have hL5 : 5 ≤ len2 n₀ := by
      rcases Nat.lt_or_ge (len2 n₀) 5 with hlt | hok
      · exfalso
        have hp : 2 ^ len2 n₀ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hhi := (pow2_len2_bounds hn1).2.2
        omega
      · exact hok
    have hs4 : 4 ≤ epochStep n₀ := by unfold epochStep; omega
    dsimp only [a]; omega
  have ha_le_mul : a ≤ 2 * (b + 1) * len2 n₀ := by
    have hs_le : epochStep n₀ ≤ len2 n₀ := by unfold epochStep; omega
    have h1 : epochStep n₀ + b ≤ (b + 1) * len2 n₀ := by
      rw [Nat.add_mul, Nat.one_mul]
      have hb : b ≤ b * len2 n₀ := Nat.le_mul_of_pos_right b hL_ge_1
      omega
    dsimp only [a]
    have h2 := Nat.mul_le_mul_left 2 h1
    rwa [← Nat.mul_assoc 2 (b + 1) (len2 n₀)] at h2
  have ha_pow : C₁ * a ^ (2 * (A + 1)) ≤ 2 * n₀ := by
    have hp1 : a ^ (2 * (A + 1)) ≤ (2 * (b + 1) * len2 n₀) ^ (2 * (A + 1)) :=
      Nat.pow_le_pow_left ha_le_mul (2 * (A + 1))
    rw [Nat.mul_pow (2 * (b + 1)) (len2 n₀) (2 * (A + 1))] at hp1
    have h1 : C₁ * a ^ (2 * (A + 1)) ≤
        C₁ * (2 * (b + 1)) ^ (2 * (A + 1)) * (len2 n₀) ^ (2 * (A + 1)) := by
      rw [Nat.mul_assoc C₁]
      exact Nat.mul_le_mul_left C₁ hp1
    have hgt := hL₁ (len2 n₀) hL_ge_L1
    have h2lo : 2 ^ (len2 n₀ - 1) ≤ n₀ := (pow2_len2_bounds hn1).2.1
    omega
  have ha_le_2n : a ≤ 2 * n₀ := by
    have hC1 : 1 ≤ C₁ := hlog.1.1
    have hexp : 1 ≤ 2 * (A + 1) := by omega
    have ha_le_pow : a ≤ a ^ (2 * (A + 1)) := by
      have h1 : a ^ 1 ≤ a ^ (2 * (A + 1)) := Nat.pow_le_pow_right (by omega : 0 < a) hexp
      rwa [Nat.pow_one] at h1
    have hC_le : a ^ (2 * (A + 1)) ≤ C₁ * a ^ (2 * (A + 1)) := Nat.le_mul_of_pos_left _ hC1
    omega
  have hnot_top : ¬ (C₁ * (2 * n₀ + 1) ^ (2 * (A + 1)) ≤ 2 * n₀) := by
    have hC1 : 1 ≤ C₁ := hlog.1.1
    have hexp : 1 ≤ 2 * (A + 1) := by omega
    have h1 : 2 * n₀ + 1 ≤ (2 * n₀ + 1) ^ (2 * (A + 1)) := by
      have hp : (2 * n₀ + 1) ^ 1 ≤ (2 * n₀ + 1) ^ (2 * (A + 1)) :=
        Nat.pow_le_pow_right (by omega) hexp
      rwa [Nat.pow_one] at hp
    have h2 : (2 * n₀ + 1) ^ (2 * (A + 1)) ≤ C₁ * (2 * n₀ + 1) ^ (2 * (A + 1)) :=
      Nat.le_mul_of_pos_left _ hC1
    omega
  let d := 2 * n₀ - a
  have hda : a + d + 1 = 2 * n₀ + 1 := by omega
  have hnot_d : ¬ (C₁ * (a + d + 1) ^ (2 * (A + 1)) ≤ 2 * n₀) := by rwa [hda]
  obtain ⟨m, hma, _, hCm, hC_succ⟩ :=
    exists_last_true_m61 (fun k => C₁ * k ^ (2 * (A + 1)) ≤ 2 * n₀) d a ha_pow hnot_d
  have hm1 : 1 ≤ m := by omega
  have hCm_lt : 2 * n₀ < C₁ * (m + 1) ^ (2 * (A + 1)) := by omega
  refine ⟨m, hm1, hma, hCm, hCm_lt, ?_⟩
  rcases hpart1 n₀ b m horb hma hCm with hbr1 | ⟨hres_all, hIn_m, _, hdef1, hdef_sum⟩
  · exact Or.inl hbr1
  · right
    have hm_def : m + 3 ≤ epochS2DefectSum m n₀ := hdef1 hm1
    have hovf_sum : orbitOvf3Sum (epochTotalTime m n₀) n₀ + (m + 3) ≤ orbitTau3Sum (epochTotalTime m n₀) n₀ := by
      omega
    have hstew_all : ∀ j : Nat, j < m →
        6 * C₁ * (len2 (epochNode (j + 1) n₀) - 1) ^ A <
          2 ^ oddCount (epochStep (epochNode j n₀)) (epochNode j n₀) := by
      intro j _
      rw [Nat.mul_assoc 6 C₁]
      exact (hstew n₀ horb hL_ge_stew j).1
    have hcone_all : ∀ j r : Nat, 1 ≤ j → j + r ≤ m →
        2 ^ (oddCount (epochTotalTime (j + r) n₀) n₀ - oddCount (epochTotalTime j n₀) n₀) *
          correctionTerm (epochTotalTime (j + r) n₀) n₀ ≤
        4 ^ r * 2 ^ (epochTotalTime (j + r) n₀ - epochTotalTime j n₀) *
          3 ^ (oddCount (epochTotalTime (j + r) n₀) n₀ - oddCount (epochTotalTime j n₀) n₀) *
          correctionTerm (epochTotalTime j n₀) n₀ := by
      intro j r hj1 hjr
      have hK_le := epochTotalTime_mono_m61 (n₀ := n₀) (j + r) m hjr
      have hIn_jr : InEK (epochTotalTime (j + r) n₀) n₀ := inEK_mono hK_le hIn_m
      exact (epoch_all_scale_stewart_rebound_and_cone_defect_contraction.2.1 j r n₀ hj1 horb hIn_jr).1
    exact ⟨hres_all, hIn_m, hm_def, hovf_sum, hstew_all, hcone_all⟩

/-- Closed-form single-step witness candidate constructor for Half-I Epoch-Envelope Unclosability.
    Given `(x, L)` with `20 ≤ L`, `2^L ≤ x < 2^(L+1)`, and `10 * (x - 2^L) ≤ 9 * 2^L`,
    computes candidate `(s, t3, x', c, L')` ensuring `2 ≤ hammingWeight x'` and exact mantissa transport. -/
def half1WitnessCand (x L s : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let t2 := x - 2 ^ L
  let t3₀ := (t2 * 3 ^ s + (3 ^ s - 2 ^ s) + (2 ^ L - 1)) / 2 ^ L
  let x₀ := 3 ^ s + t3₀
  let bump := if hammingWeight x₀ = 1 then 1 else 0
  let t3 := t3₀ + bump
  let x' := 3 ^ s + t3
  let c := 2 ^ L * t3 - 3 ^ s * t2
  let L' := len2 x' - 1
  (s, t3, x', c, L')

/-- Single-step witness selector choosing between `s₀ = 3 * L / 4` and `s₀ + 2`
    to maintain `10 * (x' - 2^L') ≤ 9 * 2^L'`. -/
def half1WitnessStep (x L : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let s₀ := 3 * L / 4
  let cand := half1WitnessCand x L s₀
  let x' := cand.2.2.1
  let L' := cand.2.2.2.2
  if 10 * (x' - 2 ^ L') ≤ 9 * 2 ^ L' then cand else half1WitnessCand x L (s₀ + 2)

private theorem pow2_le_pow3_m61 (m : Nat) : 2 ^ m ≤ 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ 2, Nat.pow_succ 3]
    exact Nat.mul_le_mul ih (by decide)

private theorem pow2_lt_pow3_m61 {m : Nat} (hm : 1 ≤ m) : 2 ^ m < 3 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m' =>
      have h := ih (by omega)
      rw [Nat.pow_succ 2, Nat.pow_succ 3]
      omega

private theorem hammingWeight_pow2_add :
    ∀ (a r : Nat), r < 2 ^ a → hammingWeight (2 ^ a + r) = hammingWeight r + 1 := by
  intro a
  induction a with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    rw [show 2 ^ 0 + 0 = 2 * 0 + 1 from rfl, hammingWeight_two_mul_add_one]
  | succ a ih =>
    intro r hr
    have hr_div : r / 2 < 2 ^ a := by rw [Nat.pow_succ] at hr; omega
    have hih := ih (r / 2) hr_div
    have hpow : 2 ^ (a + 1) + r = 2 * (2 ^ a + r / 2) + r % 2 := by
      rw [Nat.pow_succ]; omega
    rcases Nat.mod_two_eq_zero_or_one r with hp0 | hp1
    · have hr2 : r = 2 * (r / 2) := by omega
      rw [hpow, hp0, Nat.add_zero, hammingWeight_two_mul, hih]
      conv => rhs; rw [hr2, hammingWeight_two_mul]
    · have hr2 : r = 2 * (r / 2) + 1 := by omega
      rw [hpow, hp1, hammingWeight_two_mul_add_one, hih]
      conv => rhs; rw [hr2, hammingWeight_two_mul_add_one]

private theorem hammingWeight_pos_of_pos {x : Nat} (hx : 1 ≤ x) : 1 ≤ hammingWeight x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with hp0 | hp1
    · have hx2 : x = 2 * (x / 2) := by omega
      have hq1 : 1 ≤ x / 2 := by omega
      have hlt : x / 2 < x := by omega
      rw [hx2, hammingWeight_two_mul]
      exact ih (x / 2) hlt hq1
    · have hx2 : x = 2 * (x / 2) + 1 := by omega
      rw [hx2, hammingWeight_two_mul_add_one]
      omega

private theorem hammingWeight_succ_of_eq_one {x : Nat} (hx3 : 3 ≤ x)
    (hw1 : hammingWeight x = 1) : hammingWeight (x + 1) = 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with hp0 | hp1
  · have h1 : x + 1 = 2 * (x / 2) + 1 := by omega
    have hx2 : x = 2 * (x / 2) := by omega
    rw [h1, hammingWeight_two_mul_add_one]
    have hhw : hammingWeight (x / 2) = 1 := by
      rw [hx2, hammingWeight_two_mul] at hw1
      exact hw1
    omega
  · exfalso
    have hx2 : x = 2 * (x / 2) + 1 := by omega
    rw [hx2, hammingWeight_two_mul_add_one] at hw1
    have hq0 : x / 2 = 0 := by
      rcases Nat.eq_zero_or_pos (x / 2) with h | h
      · exact h
      · have := hammingWeight_pos_of_pos h; omega
    omega

private theorem len2_sub_one_eq_of_bounds {x L : Nat}
    (hlo : 2 ^ L ≤ x) (hhi : x < 2 ^ (L + 1)) : len2 x - 1 = L := by
  have hx1 : 1 ≤ x := Nat.le_trans (Nat.pow_pos (by decide)) hlo
  have hb := pow2_len2_bounds hx1
  rcases Nat.lt_trichotomy (len2 x - 1) L with hlt | heq | hgt
  · exfalso
    have hp : 2 ^ len2 x ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  · exact heq
  · exfalso
    have hp : 2 ^ (L + 1) ≤ 2 ^ (len2 x - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega

private theorem len3_eq_succ_of_bounds {x s : Nat}
    (hlo : 3 ^ s ≤ x) (hhi : x < 2 * 3 ^ s) : len3 x = s + 1 := by
  have hx1 : 1 ≤ x := Nat.le_trans (Nat.pow_pos (by decide)) hlo
  have hb := pow3_len3_bounds hx1
  have h3s1 : x < 3 ^ (s + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]; omega
  rcases Nat.lt_trichotomy (len3 x - 1) s with hlt | heq | hgt
  · exfalso
    have hp : 3 ^ len3 x ≤ 3 ^ s := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    omega
  · omega
  · exfalso
    have hp : 3 ^ (s + 1) ≤ 3 ^ (len3 x - 1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    omega

private theorem pow2_add2_lt_pow3_witness {L s : Nat} (hL : 20 ≤ L) (hs : 3 * L ≤ 4 * s + 3) :
    2 ^ (L + 2) < 3 ^ s := by
  let q := L / 4
  let r := L % 4
  have hdiv : 4 * q + r = L := Nat.div_add_mod L 4
  have hr_lt : r < 4 := Nat.mod_lt L (by decide)
  have hq5 : 5 ≤ q := by omega
  let d := q - 5
  have hqd : 5 + d = q := by omega
  have h16_27 : 16 ^ d ≤ 27 ^ d := Nat.pow_le_pow_left (by decide : 16 ≤ 27) d
  have h2_16 : ∀ m : Nat, 2 ^ (4 * m) = 16 ^ m := fun m => by rw [Nat.pow_mul 2 4 m]
  have h3_27 : ∀ m : Nat, 3 ^ (3 * m) = 27 ^ m := fun m => by rw [Nat.pow_mul 3 3 m]
  have h3mono : ∀ a b : Nat, a ≤ b → 3 ^ a ≤ 3 ^ b :=
    fun a b hab => Nat.pow_le_pow_right (by decide : 0 < 3) hab
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with hr0 | hr1 | hr2 | hr3
  · have hs_ge : 3 * q ≤ s := by omega
    have hbase : 4 * 16 ^ 5 < 27 ^ 5 := by decide
    have hL_eq : L + 2 = 4 * q + 2 := by omega
    rw [hL_eq, Nat.pow_add 2, h2_16]
    have hm := Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hbase (Nat.pow_pos (by decide) : 0 < 16 ^ d))
      (Nat.mul_le_mul_left (27 ^ 5) h16_27)
    rw [Nat.mul_assoc 4, ← Nat.pow_add 16, ← Nat.pow_add 27, hqd, ← h3_27] at hm
    have hR : 16 ^ q * 2 ^ 2 = 4 * 16 ^ q := by rw [show (2 ^ 2 : Nat) = 4 from rfl]; ac_rfl
    rw [hR]
    exact Nat.lt_of_lt_of_le hm (h3mono (3 * q) s hs_ge)
  · have hs_ge : 3 * q ≤ s := by omega
    have hbase : 8 * 16 ^ 5 < 27 ^ 5 := by decide
    have hL_eq : L + 2 = 4 * q + 3 := by omega
    rw [hL_eq, Nat.pow_add 2, h2_16]
    have hm := Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hbase (Nat.pow_pos (by decide) : 0 < 16 ^ d))
      (Nat.mul_le_mul_left (27 ^ 5) h16_27)
    rw [Nat.mul_assoc 8, ← Nat.pow_add 16, ← Nat.pow_add 27, hqd, ← h3_27] at hm
    have hR : 16 ^ q * 2 ^ 3 = 8 * 16 ^ q := by rw [show (2 ^ 3 : Nat) = 8 from rfl]; ac_rfl
    rw [hR]
    exact Nat.lt_of_lt_of_le hm (h3mono (3 * q) s hs_ge)
  · have hs_ge : 3 * q + 1 ≤ s := by omega
    have hbase : 16 * 16 ^ 5 < 3 * 27 ^ 5 := by decide
    have hL_eq : L + 2 = 4 * q + 4 := by omega
    rw [hL_eq, Nat.pow_add 2, h2_16]
    have hm := Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hbase (Nat.pow_pos (by decide) : 0 < 16 ^ d))
      (Nat.mul_le_mul_left (3 * 27 ^ 5) h16_27)
    have hL1 : 16 * 16 ^ 5 * 16 ^ d = 16 * 16 ^ q := by
      rw [Nat.mul_assoc, ← Nat.pow_add 16, hqd]
    have hR1 : 3 * 27 ^ 5 * 27 ^ d = 3 ^ (3 * q + 1) := by
      rw [Nat.mul_assoc, ← Nat.pow_add 27, hqd, ← h3_27, Nat.pow_succ, Nat.mul_comm]
    rw [hL1, hR1] at hm
    have hR : 16 ^ q * 2 ^ 4 = 16 * 16 ^ q := by rw [show (2 ^ 4 : Nat) = 16 from rfl]; ac_rfl
    rw [hR]
    exact Nat.lt_of_lt_of_le hm (h3mono (3 * q + 1) s hs_ge)
  · have hs_ge : 3 * q + 2 ≤ s := by omega
    have hbase : 32 * 16 ^ 5 < 9 * 27 ^ 5 := by decide
    have hL_eq : L + 2 = 4 * q + 5 := by omega
    rw [hL_eq, Nat.pow_add 2, h2_16]
    have hm := Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hbase (Nat.pow_pos (by decide) : 0 < 16 ^ d))
      (Nat.mul_le_mul_left (9 * 27 ^ 5) h16_27)
    have hL1 : 32 * 16 ^ 5 * 16 ^ d = 32 * 16 ^ q := by
      rw [Nat.mul_assoc, ← Nat.pow_add 16, hqd]
    have hR1 : 9 * 27 ^ 5 * 27 ^ d = 3 ^ (3 * q + 2) := by
      rw [Nat.mul_assoc, ← Nat.pow_add 27, hqd, ← h3_27, Nat.pow_add 3, Nat.mul_comm]
    rw [hL1, hR1] at hm
    have hR : 16 ^ q * 2 ^ 5 = 32 * 16 ^ q := by rw [show (2 ^ 5 : Nat) = 32 from rfl]; ac_rfl
    exact Nat.lt_of_lt_of_le (by rw [hR]; exact hm) (h3mono (3 * q + 2) s hs_ge)

private theorem half1WitnessCand_invariants {x L s : Nat}
    (hL : 20 ≤ L) (hx_lo : 2 ^ L ≤ x) (hx_hi : x < 2 ^ (L + 1))
    (hfrac : 10 * (x - 2 ^ L) ≤ 9 * 2 ^ L)
    (hs_lo : 3 * L ≤ 4 * s + 3) (hs_hi : s + 3 ≤ L) :
    let res := half1WitnessCand x L s
    let t3 := res.2.1
    let x' := res.2.2.1
    let c := res.2.2.2.1
    let L' := res.2.2.2.2
    res.1 = s ∧
    15 ≤ s ∧
    3 ^ s ≤ x' ∧ x' < 2 * 3 ^ s ∧
    2 ^ L' ≤ x' ∧ x' < 2 ^ (L' + 1) ∧
    L + 2 ≤ L' ∧ 20 ≤ L' ∧ x < x' ∧
    len3 x' = s + 1 ∧ tail3 x' = t3 ∧
    2 ^ L * tail3 x' = 3 ^ s * tail2 x + c ∧
    3 ^ s - 2 ^ s ≤ c ∧ c ≤ 2 ^ (L - s) * (3 ^ s - 2 ^ s) ∧
    c < 3 ^ s + 2 * 2 ^ L ∧
    2 ≤ hammingWeight x' ∧
    2 ^ L * x' = 3 ^ s * x + c := by
  intro res t3 x' c L'
  have hs15 : 15 ≤ s := by omega
  have h2L2_lt_3s : 2 ^ (L + 2) < 3 ^ s := pow2_add2_lt_pow3_witness hL hs_lo
  have h2L_ge20 : 2 ^ 20 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) hL
  have h2_20 : 2 ^ 20 = 1048576 := by decide
  have h3s_ge15 : 3 ^ 15 ≤ 3 ^ s := Nat.pow_le_pow_right (by decide : 0 < 3) hs15
  have h3_15 : 3 ^ 15 = 14348907 := by decide
  have h2s_le_3s : 2 ^ s ≤ 3 ^ s := pow2_le_pow3_m61 s
  have h2L_pos : 0 < 2 ^ L := Nat.pow_pos (by decide)
  let t2 := x - 2 ^ L
  let N := t2 * 3 ^ s + (3 ^ s - 2 ^ s)
  let t3₀ := (N + (2 ^ L - 1)) / 2 ^ L
  let x₀ := 3 ^ s + t3₀
  let bump := if hammingWeight x₀ = 1 then 1 else 0
  have ht3₀_bounds : N ≤ 2 ^ L * t3₀ ∧ 2 ^ L * t3₀ ≤ N + (2 ^ L - 1) := by
    have hdiv := Nat.div_add_mod (N + (2 ^ L - 1)) (2 ^ L)
    have hmod := Nat.mod_lt (N + (2 ^ L - 1)) h2L_pos
    change 2 ^ L * t3₀ + (N + (2 ^ L - 1)) % 2 ^ L = N + (2 ^ L - 1) at hdiv
    omega
  have ht3_bounds : N ≤ 2 ^ L * t3 ∧ 2 ^ L * t3 ≤ N + (2 ^ L - 1) + 2 ^ L := by
    have hbump : bump ≤ 1 := by dsimp only [bump]; split <;> omega
    have ht3_eq : t3 = t3₀ + bump := rfl
    rw [ht3_eq, Nat.mul_add]
    have h1 : 2 ^ L * bump ≤ 2 ^ L := by
      rcases (by omega : bump = 0 ∨ bump = 1) with hb0 | hb1
      · rw [hb0, Nat.mul_zero]; omega
      · rw [hb1, Nat.mul_one]; exact Nat.le_refl _
    omega
  have h10_ineq : 10 * 3 ^ s + 20 * 2 ^ L < 2 ^ L * 3 ^ s := by
    have h1 : 2 * (10 * 3 ^ s) ≤ 2 ^ L * 3 ^ s := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right (3 ^ s) (by omega : 20 ≤ 2 ^ L)
    have h2 : 2 * (20 * 2 ^ L) < 2 ^ L * 3 ^ s := by
      rw [Nat.mul_comm (2 ^ L) (3 ^ s)]
      have hL_eq : 2 * (20 * 2 ^ L) = 40 * 2 ^ L := by omega
      rw [hL_eq]
      exact Nat.mul_lt_mul_of_pos_right (by omega : 40 < 3 ^ s) h2L_pos
    omega
  have ht3_lt : t3 < 3 ^ s := by
    have hN_le : 10 * N ≤ 9 * (2 ^ L * 3 ^ s) + 10 * 3 ^ s := by
      have hN_eq : 10 * N = 10 * (t2 * 3 ^ s) + 10 * (3 ^ s - 2 ^ s) := by
        dsimp only [N]; rw [Nat.mul_add]
      have h1 : 10 * (t2 * 3 ^ s) ≤ 9 * (2 ^ L * 3 ^ s) := by
        have hm := Nat.mul_le_mul_right (3 ^ s) hfrac
        have hL_eq : 10 * (t2 * 3 ^ s) = 10 * t2 * 3 ^ s := by ac_rfl
        have hR_eq : 9 * 2 ^ L * 3 ^ s = 9 * (2 ^ L * 3 ^ s) := by ac_rfl
        rw [hL_eq, ← hR_eq]; exact hm
      have hsub : 10 * (3 ^ s - 2 ^ s) ≤ 10 * 3 ^ s := Nat.mul_le_mul_left 10 (Nat.sub_le _ _)
      omega
    have hm1 := Nat.mul_le_mul_left 10 ht3_bounds.2
    have hm2 : 10 * (N + (2 ^ L - 1) + 2 ^ L) ≤ 10 * N + 20 * 2 ^ L := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    have h10_L : 10 * (2 ^ L * 3 ^ s) = 9 * (2 ^ L * 3 ^ s) + 2 ^ L * 3 ^ s := by omega
    have h10_2L_t3 : 10 * (2 ^ L * t3) < 10 * (2 ^ L * 3 ^ s) := by omega
    have h2L_t3 : 2 ^ L * t3 < 2 ^ L * 3 ^ s := by omega
    exact Nat.lt_of_mul_lt_mul_left h2L_t3
  have hx'_band : 3 ^ s ≤ x' ∧ x' < 2 * 3 ^ s := by
    change 3 ^ s ≤ 3 ^ s + t3 ∧ 3 ^ s + t3 < 2 * 3 ^ s
    omega
  have hL'_eq : L' = len2 x' - 1 := rfl
  have hx'_pos : 1 ≤ x' := by omega
  have hx'_pow2 : 2 ^ L' ≤ x' ∧ x' < 2 ^ (L' + 1) := by
    have hb := pow2_len2_bounds hx'_pos
    have h1 : len2 x' = L' + 1 := by rw [hL'_eq]; have := hb.1; omega
    rw [h1] at hb
    exact ⟨hb.2.1, hb.2.2⟩
  have hL2_le_L' : L + 2 ≤ L' := by
    have h2_lt_x' : 2 ^ (L + 2) < x' := Nat.lt_of_lt_of_le h2L2_lt_3s hx'_band.1
    rcases Nat.lt_or_ge L' (L + 2) with hbad | hok
    · exfalso
      have hp : 2 ^ (L' + 1) ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    · exact hok
  have hx_lt_x' : x < x' := by
    have h2L1_lt_2L2 : 2 ^ (L + 1) < 2 ^ (L + 2) := by
      rw [Nat.pow_succ 2 (L + 1)]; have : 0 < 2 ^ (L + 1) := Nat.pow_pos (by decide); omega
    omega
  have hlen3_x' : len3 x' = s + 1 := len3_eq_succ_of_bounds hx'_band.1 hx'_band.2
  have htail3_x' : tail3 x' = t3 := by
    unfold tail3
    rw [hlen3_x', Nat.add_sub_cancel]
    have hx'_eq : x' = 1 * 3 ^ s + t3 := by change 3 ^ s + t3 = 1 * 3 ^ s + t3; omega
    have hmod : (1 * 3 ^ s + t3) % 3 ^ s = t3 % 3 ^ s := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    rw [hx'_eq, hmod, Nat.mod_eq_of_lt ht3_lt]
  have htail2_x : tail2 x = t2 := by
    unfold tail2
    rw [len2_sub_one_eq_of_bounds hx_lo hx_hi]
  have hc_def : c = 2 ^ L * t3 - 3 ^ s * t2 := rfl
  have h3s_t2_le : 3 ^ s * t2 ≤ 2 ^ L * t3 := by
    have hN : t2 * 3 ^ s + (3 ^ s - 2 ^ s) ≤ 2 ^ L * t3 := ht3_bounds.1
    rw [Nat.mul_comm t2 (3 ^ s)] at hN
    omega
  have htrans : 2 ^ L * tail3 x' = 3 ^ s * tail2 x + c := by
    rw [htail3_x', htail2_x, hc_def]
    omega
  have hc_lo : 3 ^ s - 2 ^ s ≤ c := by
    have hN : t2 * 3 ^ s + (3 ^ s - 2 ^ s) ≤ 2 ^ L * t3 := ht3_bounds.1
    rw [Nat.mul_comm t2 (3 ^ s)] at hN
    omega
  have hc_upper_raw : c < (3 ^ s - 2 ^ s) + 2 * 2 ^ L := by
    have hN : 2 ^ L * t3 ≤ t2 * 3 ^ s + (3 ^ s - 2 ^ s) + (2 ^ L - 1) + 2 ^ L := ht3_bounds.2
    rw [Nat.mul_comm t2 (3 ^ s)] at hN
    omega
  have hc_hi : c ≤ 2 ^ (L - s) * (3 ^ s - 2 ^ s) := by
    have h8 : 8 ≤ 2 ^ (L - s) := by
      have h3 : (2 ^ 3 : Nat) ≤ 2 ^ (L - s) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      exact h3
    have h2L_lt : 2 * 2 ^ L < 3 ^ s - 2 ^ s := by
      have h2L4 : 4 * 2 ^ L = 2 ^ (L + 2) := by
        rw [Nat.pow_add 2 L 2, Nat.mul_comm (2 ^ L) (2 ^ 2)]
      have h2s_lt : 2 ^ s < 2 ^ L := by
        have : 2 ^ s ≤ 2 ^ (L - 3) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have h3 : 2 ^ (L - 3) < 2 ^ L := by
          have hL3 : L = (L - 3) + 3 := by omega
          conv => rhs; rw [hL3, Nat.pow_add 2]
          have : 0 < 2 ^ (L - 3) := Nat.pow_pos (by decide)
          omega
        omega
      omega
    have hm : 2 * (3 ^ s - 2 ^ s) ≤ 2 ^ (L - s) * (3 ^ s - 2 ^ s) :=
      Nat.mul_le_mul_right _ (by omega : 2 ≤ 2 ^ (L - s))
    omega
  have hc_lt_add : c < 3 ^ s + 2 * 2 ^ L := by
    have hsub : 3 ^ s - 2 ^ s ≤ 3 ^ s := Nat.sub_le _ _
    omega
  have hhw_x' : 2 ≤ hammingWeight x' := by
    have hx₀_ge3 : 3 ≤ x₀ := by
      have h3 : 3 ≤ 3 ^ s := Nat.le_trans (by decide : 3 ≤ 3 ^ 15) h3s_ge15
      exact Nat.le_trans h3 (Nat.le_add_right _ _)
    by_cases hw1 : hammingWeight x₀ = 1
    · have hbump1 : bump = 1 := by dsimp only [bump]; simp [hw1]
      have hx'_succ : x' = x₀ + 1 := by change 3 ^ s + (t3₀ + bump) = (3 ^ s + t3₀) + 1; omega
      rw [hx'_succ, hammingWeight_succ_of_eq_one hx₀_ge3 hw1]
      decide
    · have hbump0 : bump = 0 := by dsimp only [bump]; simp [hw1]
      have hx'_eq : x' = x₀ := by change 3 ^ s + (t3₀ + bump) = 3 ^ s + t3₀; omega
      have hpos : 1 ≤ hammingWeight x₀ := hammingWeight_pos_of_pos (by omega)
      rw [hx'_eq]
      omega
  have hmul_id : 2 ^ L * x' = 3 ^ s * x + c := by
    have hx'_split : x' = 3 ^ s + tail3 x' := by
      change 3 ^ s + t3 = 3 ^ s + tail3 x'; rw [htail3_x']
    have hx_split : x = 2 ^ L + tail2 x := by
      rw [htail2_x]; dsimp only [t2]; omega
    conv => lhs; rw [hx'_split, Nat.mul_add, htrans]
    conv => rhs; rw [hx_split, Nat.mul_add]
    ac_rfl
  exact ⟨rfl, hs15, hx'_band.1, hx'_band.2, hx'_pow2.1, hx'_pow2.2,
    hL2_le_L', by omega, hx_lt_x', hlen3_x', htail3_x', htrans,
    hc_lo, hc_hi, hc_lt_add, hhw_x', hmul_id⟩

private theorem half1WitnessStep_invariants {x L : Nat}
    (hL : 20 ≤ L) (hx_lo : 2 ^ L ≤ x) (hx_hi : x < 2 ^ (L + 1))
    (hfrac : 10 * (x - 2 ^ L) ≤ 9 * 2 ^ L) :
    let res := half1WitnessStep x L
    let s := res.1
    let x' := res.2.2.1
    let c := res.2.2.2.1
    let L' := res.2.2.2.2
    3 * L ≤ 4 * s + 3 ∧ s + 3 ≤ L ∧ 15 ≤ s ∧
    3 ^ s ≤ x' ∧ x' < 2 * 3 ^ s ∧
    2 ^ L' ≤ x' ∧ x' < 2 ^ (L' + 1) ∧
    10 * (x' - 2 ^ L') ≤ 9 * 2 ^ L' ∧
    L + 2 ≤ L' ∧ 20 ≤ L' ∧ x < x' ∧
    len3 x' = s + 1 ∧ tail3 x' = res.2.1 ∧
    2 ^ L * tail3 x' = 3 ^ s * tail2 x + c ∧
    3 ^ s - 2 ^ s ≤ c ∧ c ≤ 2 ^ (L - s) * (3 ^ s - 2 ^ s) ∧
    2 ≤ hammingWeight x' ∧
    L' = len2 x' - 1 := by
  let s₀ := 3 * L / 4
  have hs₀_lo : 3 * L ≤ 4 * s₀ + 3 := by dsimp only [s₀]; omega
  have hs₀_hi : s₀ + 3 ≤ L := by dsimp only [s₀]; omega
  have hs₂_lo : 3 * L ≤ 4 * (s₀ + 2) + 3 := by dsimp only [s₀]; omega
  have hs₂_hi : (s₀ + 2) + 3 ≤ L := by dsimp only [s₀]; omega
  let c₀ := half1WitnessCand x L s₀
  let x₁ := c₀.2.2.1
  let L₁ := c₀.2.2.2.2
  have inv₀ := half1WitnessCand_invariants hL hx_lo hx_hi hfrac hs₀_lo hs₀_hi
  by_cases hgood : 10 * (x₁ - 2 ^ L₁) ≤ 9 * 2 ^ L₁
  · have hstep_eq : half1WitnessStep x L = c₀ := by
      unfold half1WitnessStep
      change (if 10 * (x₁ - 2 ^ L₁) ≤ 9 * 2 ^ L₁ then c₀ else half1WitnessCand x L (s₀ + 2)) = c₀
      rw [if_pos hgood]
    rw [hstep_eq]
    exact ⟨by rw [inv₀.1]; exact hs₀_lo, by rw [inv₀.1]; exact hs₀_hi,
      inv₀.2.1, inv₀.2.2.1, inv₀.2.2.2.1, inv₀.2.2.2.2.1, inv₀.2.2.2.2.2.1,
      hgood, inv₀.2.2.2.2.2.2.1, inv₀.2.2.2.2.2.2.2.1, inv₀.2.2.2.2.2.2.2.2.1,
      inv₀.2.2.2.2.2.2.2.2.2.1, inv₀.2.2.2.2.2.2.2.2.2.2.1, inv₀.2.2.2.2.2.2.2.2.2.2.2.1,
      inv₀.2.2.2.2.2.2.2.2.2.2.2.2.1, inv₀.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      inv₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl⟩
  · let c₂ := half1WitnessCand x L (s₀ + 2)
    have hstep_eq : half1WitnessStep x L = c₂ := by
      unfold half1WitnessStep
      change (if 10 * (x₁ - 2 ^ L₁) ≤ 9 * 2 ^ L₁ then c₀ else c₂) = c₂
      rw [if_neg hgood]
    have inv₂ := half1WitnessCand_invariants hL hx_lo hx_hi hfrac hs₂_lo hs₂_hi
    let cc₁ := c₀.2.2.2.1
    let x₂ := c₂.2.2.1
    let cc₂ := c₂.2.2.2.1
    let L₂ := c₂.2.2.2.2
    have hid1 : 2 ^ L * x₁ = 3 ^ s₀ * x + cc₁ := by
      have h := inv₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      change 2 ^ L * x₁ = 3 ^ c₀.1 * x + cc₁ at h
      rwa [inv₀.1] at h
    have hid2 : 2 ^ L * x₂ = 3 ^ (s₀ + 2) * x + cc₂ := by
      have h := inv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      change 2 ^ L * x₂ = 3 ^ c₂.1 * x + cc₂ at h
      rwa [inv₂.1] at h
    have h3s2_eq : 3 ^ (s₀ + 2) = 9 * 3 ^ s₀ := by
      rw [Nat.pow_add 3 s₀ 2, Nat.mul_comm (3 ^ s₀) (3 ^ 2)]
    have hbal : 2 ^ L * x₂ + 9 * cc₁ = 9 * (2 ^ L * x₁) + cc₂ := by
      rw [hid2, hid1, h3s2_eq, Nat.mul_add]
      have h9 : 9 * (3 ^ s₀ * x) = 9 * 3 ^ s₀ * x := by ac_rfl
      rw [h9]; omega
    have h2L_ge20 : 2 ^ 20 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) hL
    have h2_20 : 2 ^ 20 = 1048576 := by decide
    have hL_lt_L1 : 2 ^ L < 2 ^ L₁ := by
      have hL2 : L + 2 ≤ L₁ := inv₀.2.2.2.2.2.2.1
      have hL1_eq : L₁ = L + (L₁ - L) := by omega
      rw [hL1_eq, Nat.pow_add 2]
      have h2pos : 0 < 2 ^ L := Nat.pow_pos (by decide)
      have h4 : 4 ≤ 2 ^ (L₁ - L) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ L₁ - L)
      have hm := Nat.mul_lt_mul_of_pos_left (by omega : 1 < 2 ^ (L₁ - L)) h2pos
      omega
    have hx1_lo : 19 * 2 ^ L₁ < 10 * x₁ := by
      have h1 : 2 ^ L₁ ≤ x₁ := inv₀.2.2.2.2.1
      omega
    have hx1_hi : x₁ < 2 * 2 ^ L₁ := by
      have h1 : x₁ < 2 ^ (L₁ + 1) := inv₀.2.2.2.2.2.1
      rw [Nat.pow_succ, Nat.mul_comm] at h1
      exact h1
    have hcc1_lt : cc₁ < x₁ + 2 * 2 ^ L := by
      have h1 : cc₁ < 3 ^ s₀ + 2 * 2 ^ L := by
        have h := inv₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        change cc₁ < 3 ^ c₀.1 + 2 * 2 ^ L at h
        rwa [inv₀.1] at h
      have h2 : 3 ^ s₀ ≤ x₁ := by
        have h := inv₀.2.2.1
        change 3 ^ c₀.1 ≤ x₁ at h
        rwa [inv₀.1] at h
      omega
    have hcc2_lt : cc₂ < 9 * x₁ + 2 * 2 ^ L := by
      have h1 : cc₂ < 3 ^ (s₀ + 2) + 2 * 2 ^ L := by
        have h := inv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        change cc₂ < 3 ^ c₂.1 + 2 * 2 ^ L at h
        rwa [inv₂.1] at h
      have h2 : 3 ^ s₀ ≤ x₁ := by
        have h := inv₀.2.2.1
        change 3 ^ c₀.1 ≤ x₁ at h
        rwa [inv₀.1] at h
      rw [h3s2_eq] at h1
      omega
    have h92L_pos : 0 < 9 * 2 ^ L := by
      have h := Nat.pow_pos (by decide : 0 < 2) (n := L)
      omega
    have hx2_lo : 16 * 2 ^ L₁ < x₂ := by
      have h1 : 171 * (2 ^ L * 2 ^ L₁) < 10 * (9 * (2 ^ L * x₁)) := by
        have hm := Nat.mul_lt_mul_of_pos_left hx1_lo h92L_pos
        have hL_eq : 9 * 2 ^ L * (19 * 2 ^ L₁) = 171 * (2 ^ L * 2 ^ L₁) := by
          have h171 : (171 : Nat) = 9 * 19 := by decide
          rw [h171]; ac_rfl
        have hR_eq : 9 * 2 ^ L * (10 * x₁) = 10 * (9 * (2 ^ L * x₁)) := by ac_rfl
        rwa [hL_eq, hR_eq] at hm
      have h2 : 10 * (9 * cc₁) < 2 ^ L * 2 ^ L₁ := by
        have h9 : 10 * (9 * cc₁) < 360 * 2 ^ L₁ := by omega
        have h360 : 360 * 2 ^ L₁ ≤ 2 ^ L * 2 ^ L₁ :=
          Nat.mul_le_mul_right (2 ^ L₁) (by omega : 360 ≤ 2 ^ L)
        omega
      have h3 : 160 * (2 ^ L * 2 ^ L₁) < 10 * (2 ^ L * x₂) := by omega
      have hL_eq : 160 * (2 ^ L * 2 ^ L₁) = (10 * 2 ^ L) * (16 * 2 ^ L₁) := by
        have h160 : (160 : Nat) = 10 * 16 := by decide
        rw [h160]; ac_rfl
      have hR_eq : 10 * (2 ^ L * x₂) = (10 * 2 ^ L) * x₂ := by ac_rfl
      rw [hL_eq, hR_eq] at h3
      exact Nat.lt_of_mul_lt_mul_left h3
    have hx2_hi : x₂ < 19 * 2 ^ L₁ := by
      have h1 : 9 * (2 ^ L * x₁) < 18 * (2 ^ L * 2 ^ L₁) := by
        have hm := Nat.mul_lt_mul_of_pos_left hx1_hi h92L_pos
        have hL_eq : 9 * 2 ^ L * x₁ = 9 * (2 ^ L * x₁) := by ac_rfl
        have hR_eq : 9 * 2 ^ L * (2 * 2 ^ L₁) = 18 * (2 ^ L * 2 ^ L₁) := by
          have h18 : (18 : Nat) = 9 * 2 := by decide
          rw [h18]; ac_rfl
        rwa [hL_eq, hR_eq] at hm
      have h2 : cc₂ < 2 ^ L * 2 ^ L₁ := by
        have h20 : cc₂ < 20 * 2 ^ L₁ := by omega
        have h20_le : 20 * 2 ^ L₁ ≤ 2 ^ L * 2 ^ L₁ :=
          Nat.mul_le_mul_right (2 ^ L₁) (by omega : 20 ≤ 2 ^ L)
        omega
      have h3 : 2 ^ L * x₂ < 19 * (2 ^ L * 2 ^ L₁) := by omega
      have hR_eq : 19 * (2 ^ L * 2 ^ L₁) = 2 ^ L * (19 * 2 ^ L₁) := by ac_rfl
      rw [hR_eq] at h3
      exact Nat.lt_of_mul_lt_mul_left h3
    have hL2_eq : L₂ = L₁ + 4 := by
      have hlo4 : 2 ^ (L₁ + 4) ≤ x₂ := by
        rw [Nat.pow_add 2 L₁ 4, Nat.mul_comm (2 ^ L₁) (2 ^ 4)]
        change 16 * 2 ^ L₁ ≤ x₂
        omega
      have hhi5 : x₂ < 2 ^ (L₁ + 5) := by
        rw [Nat.pow_add 2 L₁ 5, Nat.mul_comm (2 ^ L₁) (2 ^ 5)]
        change x₂ < 32 * 2 ^ L₁
        omega
      exact len2_sub_one_eq_of_bounds hlo4 hhi5
    have hgood2 : 10 * (x₂ - 2 ^ L₂) ≤ 9 * 2 ^ L₂ := by
      have h2L2 : 2 ^ L₂ = 16 * 2 ^ L₁ := by
        rw [hL2_eq, Nat.pow_add 2 L₁ 4, Nat.mul_comm (2 ^ L₁) (2 ^ 4)]
      rw [h2L2]
      omega
    rw [hstep_eq]
    exact ⟨by rw [inv₂.1]; exact hs₂_lo, by rw [inv₂.1]; exact hs₂_hi,
      inv₂.2.1, inv₂.2.2.1, inv₂.2.2.2.1, inv₂.2.2.2.2.1, inv₂.2.2.2.2.2.1,
      hgood2, inv₂.2.2.2.2.2.2.1, inv₂.2.2.2.2.2.2.2.1, inv₂.2.2.2.2.2.2.2.2.1,
      inv₂.2.2.2.2.2.2.2.2.2.1, inv₂.2.2.2.2.2.2.2.2.2.2.1, inv₂.2.2.2.2.2.2.2.2.2.2.2.1,
      inv₂.2.2.2.2.2.2.2.2.2.2.2.2.1, inv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      inv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl⟩

private def half1WitnessState (n₀ : Nat) : Nat → Nat × Nat
  | 0 => (n₀, len2 n₀ - 1)
  | j + 1 =>
    let st := half1WitnessState n₀ j
    let step := half1WitnessStep st.1 st.2
    (step.2.2.1, step.2.2.2.2)

private theorem pow5_lt_of_lt_m61 {a b : Nat} (h : a < b) : a ^ 5 < b ^ 5 := by
  have hpow : ∀ m u v : Nat, 1 ≤ m → u < v → u ^ m < v ^ m := by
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
  exact hpow 5 a b (by decide) h

/-- **S3-C2b (Half-I Epoch-Envelope Unclosability No-Go Theorem)**:
    Under `TwoSidedLog23IrrationalityMeasure A C₁` (`1 ≤ A`, e.g., Rhin 1987 `A = 14, C₁ = 458`),
    for EVERY lower bound `M : Nat`, there exists `n₀ ≥ M` (`31 ≤ n₀`, `5 ≤ hammingWeight n₀`)
    and an infinite strictly increasing sequence of abstract epoch tuples `(x_j, L_j, s_j, c_j, K_j, S_j, C_j)`
    that **simultaneously satisfies ALL epoch-level envelope, mantissa-transport, reverse-cap,
    `InEK`, cone-defect contraction, resonance-prohibition, and Stewart uncertainty laws
    of Modules 51, 52, 58, 59** for EVERY `j : Nat`. -/
theorem half1_epoch_envelope_unclosability_nogo
    {A C₁ : Nat} (hlog : TwoSidedLog23IrrationalityMeasure A C₁) (_hA : 1 ≤ A) (M : Nat) :
    ∃ n₀ : Nat, ∃ (x L s c K S C : Nat → Nat),
      M ≤ n₀ ∧ 31 ≤ n₀ ∧ 5 ≤ hammingWeight n₀ ∧
      x 0 = n₀ ∧ K 0 = 0 ∧ S 0 = 0 ∧ C 0 = 0 ∧
      (∀ j : Nat,
        K (j + 1) = K j + L j ∧ S (j + 1) = S j + s j ∧
        C (j + 1) = 3 ^ (s j) * C j + 2 ^ (K j) * c j ∧
        x j < x (j + 1) ∧ L j + 2 ≤ L (j + 1) ∧
        2 ^ L j ≤ x j ∧ x j < 2 ^ (L j + 1) ∧
        3 ^ s j ≤ x (j + 1) ∧ x (j + 1) < 2 * 3 ^ s j ∧
        len3 (x (j + 1)) = s j + 1 ∧ 2 ≤ hammingWeight (x j) ∧
        2 ^ L j * tail3 (x (j + 1)) = 3 ^ s j * tail2 (x j) + c j ∧
        3 ^ s j - 2 ^ s j ≤ c j ∧ c j ≤ 2 ^ (L j - s j) * (3 ^ s j - 2 ^ s j) ∧
        2 ^ K j * x j = 3 ^ S j * n₀ + C j ∧
        3 ^ S j - 2 ^ S j ≤ C j ∧ C j ≤ 2 ^ (K j - S j) * (3 ^ S j - 2 ^ S j) ∧
        5 * len2 (x (j + 1)) ≤ 8 * s j + 9 ∧
        5 * (len2 n₀ - 2) < 8 * s j ∧
        (1 ≤ j →
          2 ^ K j < 3 ^ S j ∧
          397573379 * K j < 630138897 * S j ∧
          630138897 * (K j - S j) < 232565518 * K j ∧
          C j % 2 = 1 ∧
          2 ^ s j * C (j + 1) < 4 * 2 ^ L j * 3 ^ s j * C j) ∧
        (2 ≤ j → len2 n₀ ≤ K j - S j →
          1987866895 * K j < 5041111176 * S (j - 1) + 2520555588) ∧
        (∀ b : Nat, len2 n₀ ≤ K j - S j → 3 ^ S j ≤ 2 ^ (b + K j) →
          L j ≤ (K j - S j) + b ∧
          630138897 * K (j + 1) < 862704415 * K j + 630138897 * b) ∧
        (x j < 2 * C₁ * (len2 (x j) - 1) ^ A * tail2 (x j) ∨
          x j < 3 * C₁ * (len2 (x j) - 1) ^ A * tail3 (x j)) ∧
        (x j < C₁ * (len2 (x j)) ^ A * (2 ^ len2 (x j) - x j) ∨
          x j < C₁ * (len2 (x j)) ^ A * (3 ^ len3 (x j) - x j))) := by
  let L₀ := max M 20
  let n₀ := 2 ^ L₀ + 2 ^ (L₀ - 2) + 15
  have hL₀ : 20 ≤ L₀ := Nat.le_max_right M 20
  have hM_le_L₀ : M ≤ L₀ := Nat.le_max_left M 20
  have hM_lt_pow : M < 2 ^ M := by
    clear hL₀ hM_le_L₀
    induction M with
    | zero => decide
    | succ M ih =>
      have hp : 1 ≤ 2 ^ M := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
  have h2L0_le_n₀ : 2 ^ L₀ ≤ n₀ :=
    Nat.le_trans (Nat.le_add_right (2 ^ L₀) (2 ^ (L₀ - 2))) (Nat.le_add_right _ 15)
  have hM_le_n₀ : M ≤ n₀ := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hM_le_L₀
    exact Nat.le_trans (Nat.le_of_lt hM_lt_pow) (Nat.le_trans hp h2L0_le_n₀)
  have hn₀_31 : 31 ≤ n₀ := by
    have hp : 2 ^ 20 ≤ 2 ^ L₀ := Nat.pow_le_pow_right (by decide : 0 < 2) hL₀
    have h20 : 2 ^ 20 = 1048576 := by decide
    have h31 : 31 ≤ 2 ^ L₀ := by omega
    exact Nat.le_trans h31 h2L0_le_n₀
  have hhw_n₀ : 5 ≤ hammingWeight n₀ := by
    have h15_lt : 15 < 2 ^ (L₀ - 2) := by
      have hp : 2 ^ 18 ≤ 2 ^ (L₀ - 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h18 : 2 ^ 18 = 262144 := by decide
      omega
    have hr_lt : 2 ^ (L₀ - 2) + 15 < 2 ^ L₀ := by
      have hL₀_eq : L₀ = (L₀ - 2) + 2 := by omega
      have hpow : 2 ^ L₀ = 4 * 2 ^ (L₀ - 2) := by
        conv => lhs; rw [hL₀_eq, Nat.pow_add 2, Nat.mul_comm (2 ^ (L₀ - 2)) (2 ^ 2)]
      omega
    have h1 : hammingWeight (2 ^ (L₀ - 2) + 15) = hammingWeight 15 + 1 :=
      hammingWeight_pow2_add (L₀ - 2) 15 h15_lt
    have h2 : hammingWeight (2 ^ L₀ + (2 ^ (L₀ - 2) + 15)) = hammingWeight (2 ^ (L₀ - 2) + 15) + 1 :=
      hammingWeight_pow2_add L₀ (2 ^ (L₀ - 2) + 15) hr_lt
    have h15 : hammingWeight 15 = 4 := by
      rw [show (15 : Nat) = 2 * 7 + 1 from rfl, hammingWeight_two_mul_add_one,
          show (7 : Nat) = 2 * 3 + 1 from rfl, hammingWeight_two_mul_add_one,
          show (3 : Nat) = 2 * 1 + 1 from rfl, hammingWeight_two_mul_add_one,
          show (1 : Nat) = 2 * 0 + 1 from rfl, hammingWeight_two_mul_add_one,
          hammingWeight_zero]
    have hn₀_eq : n₀ = 2 ^ L₀ + (2 ^ (L₀ - 2) + 15) := by dsimp only [n₀]; omega
    rw [hn₀_eq, h2, h1, h15]
    omega
  have hn₀_odd : n₀ % 2 = 1 := by
    have hL₀_eq : L₀ = (L₀ - 1) + 1 := by omega
    have hL2_eq : (L₀ - 2) = (L₀ - 3) + 1 := by omega
    have h1 : 2 ^ L₀ % 2 = 0 := by rw [hL₀_eq, Nat.pow_succ]; omega
    have h2 : 2 ^ (L₀ - 2) % 2 = 0 := by rw [hL2_eq, Nat.pow_succ]; omega
    dsimp only [n₀]; omega
  have hn₀_bounds : 2 ^ L₀ ≤ n₀ ∧ n₀ < 2 ^ (L₀ + 1) := by
    have h15_lt : 15 < 2 ^ (L₀ - 2) := by
      have hp : 2 ^ 18 ≤ 2 ^ (L₀ - 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h18 : 2 ^ 18 = 262144 := by decide
      omega
    have h2L_split : 2 ^ (L₀ + 1) = 2 * 2 ^ L₀ := by rw [Nat.pow_succ, Nat.mul_comm]
    have h4 : 4 * 2 ^ (L₀ - 2) = 2 ^ L₀ := by
      have hL₀_eq : L₀ = (L₀ - 2) + 2 := by omega
      conv => rhs; rw [hL₀_eq, Nat.pow_add 2, Nat.mul_comm (2 ^ (L₀ - 2)) (2 ^ 2)]
    dsimp only [n₀]
    omega
  have hlen2_n₀ : len2 n₀ - 1 = L₀ := len2_sub_one_eq_of_bounds hn₀_bounds.1 hn₀_bounds.2
  have hn₀_frac : 10 * (n₀ - 2 ^ L₀) ≤ 9 * 2 ^ L₀ := by
    have h4 : 4 * 2 ^ (L₀ - 2) = 2 ^ L₀ := by
      have hL₀_eq : L₀ = (L₀ - 2) + 2 := by omega
      conv => rhs; rw [hL₀_eq, Nat.pow_add 2, Nat.mul_comm (2 ^ (L₀ - 2)) (2 ^ 2)]
    have h20 : 2 ^ 18 ≤ 2 ^ (L₀ - 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have h18 : 2 ^ 18 = 262144 := by decide
    dsimp only [n₀]
    omega
  let x : Nat → Nat := fun j => (half1WitnessState n₀ j).1
  let L : Nat → Nat := fun j => (half1WitnessState n₀ j).2
  let s : Nat → Nat := fun j => (half1WitnessStep (x j) (L j)).1
  let c : Nat → Nat := fun j => (half1WitnessStep (x j) (L j)).2.2.2.1
  let K : Nat → Nat := Nat.rec 0 (fun j Kj => Kj + L j)
  let S : Nat → Nat := Nat.rec 0 (fun j Sj => Sj + s j)
  let C : Nat → Nat := Nat.rec 0 (fun j Cj => 3 ^ s j * Cj + 2 ^ K j * c j)
  have hstate : ∀ j : Nat,
      20 ≤ L j ∧ 2 ^ L j ≤ x j ∧ x j < 2 ^ (L j + 1) ∧
      10 * (x j - 2 ^ L j) ≤ 9 * 2 ^ L j ∧ 2 ≤ hammingWeight (x j) := by
    intro j
    induction j with
    | zero =>
      change 20 ≤ len2 n₀ - 1 ∧ 2 ^ (len2 n₀ - 1) ≤ n₀ ∧ n₀ < 2 ^ ((len2 n₀ - 1) + 1) ∧
        10 * (n₀ - 2 ^ (len2 n₀ - 1)) ≤ 9 * 2 ^ (len2 n₀ - 1) ∧ 2 ≤ hammingWeight n₀
      rw [hlen2_n₀]
      exact ⟨hL₀, hn₀_bounds.1, hn₀_bounds.2, hn₀_frac, by omega⟩
    | succ j ih =>
      have hstep := half1WitnessStep_invariants ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1
      exact ⟨hstep.2.2.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.1,
        hstep.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hstep_all : ∀ j : Nat,
      3 * L j ≤ 4 * s j + 3 ∧ s j + 3 ≤ L j ∧ 15 ≤ s j ∧
      3 ^ s j ≤ x (j + 1) ∧ x (j + 1) < 2 * 3 ^ s j ∧
      L j + 2 ≤ L (j + 1) ∧ x j < x (j + 1) ∧
      len3 (x (j + 1)) = s j + 1 ∧
      2 ^ L j * tail3 (x (j + 1)) = 3 ^ s j * tail2 (x j) + c j ∧
      3 ^ s j - 2 ^ s j ≤ c j ∧ c j ≤ 2 ^ (L j - s j) * (3 ^ s j - 2 ^ s j) := by
    intro j
    have hj := hstate j
    have hs := half1WitnessStep_invariants hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hS_le_K : ∀ j : Nat, S j ≤ K j := by
    intro j
    induction j with
    | zero => exact Nat.le_refl 0
    | succ j ih =>
      have hsj := (hstep_all j).2.1
      change S j + s j ≤ K j + L j
      omega
  have hL_ge_L0 : ∀ j : Nat, L₀ ≤ L j := by
    intro j
    induction j with
    | zero => change L₀ ≤ len2 n₀ - 1; omega
    | succ j ih => have := (hstep_all j).2.2.2.2.2.1; omega
  have hglobal : ∀ j : Nat,
      2 ^ K j * x j = 3 ^ S j * n₀ + C j ∧
      3 ^ S j - 2 ^ S j ≤ C j ∧
      C j ≤ 2 ^ (K j - S j) * (3 ^ S j - 2 ^ S j) := by
    intro j
    induction j with
    | zero =>
      have hK0 : K 0 = 0 := rfl
      have hS0 : S 0 = 0 := rfl
      have hC0 : C 0 = 0 := rfl
      have hx0 : x 0 = n₀ := rfl
      rw [hK0, hS0, hC0, hx0]
      exact ⟨by omega, by omega, by omega⟩
    | succ j ih =>
      have hst := hstate j
      have hsp := hstep_all j
      have hSK := hS_le_K j
      have hsL : s j ≤ L j := by omega
      have h2L_pos : 0 < 2 ^ L j := Nat.pow_pos (by decide)
      have hx_tail : x j = 2 ^ L j + tail2 (x j) := by
        unfold tail2
        rw [len2_sub_one_eq_of_bounds hst.2.1 hst.2.2.1]
        omega
      have hx1_tail : x (j + 1) = 3 ^ s j + tail3 (x (j + 1)) := by
        unfold tail3
        rw [hsp.2.2.2.2.2.2.2.1, Nat.add_sub_cancel]
        have hdiv := Nat.div_add_mod (x (j + 1)) (3 ^ s j)
        have hq : x (j + 1) / 3 ^ s j = 1 := by
          have h1 := hsp.2.2.2.1
          have h2 := hsp.2.2.2.2.1
          have hq1 : 1 ≤ x (j + 1) / 3 ^ s j := by
            rcases Nat.eq_zero_or_pos (x (j + 1) / 3 ^ s j) with h0 | hp
            · exfalso
              have hm := Nat.mod_lt (x (j + 1)) (Nat.pow_pos (by decide) : 0 < 3 ^ s j)
              rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv
              omega
            · exact hp
          rcases Nat.lt_or_ge (x (j + 1) / 3 ^ s j) 2 with hlt2 | hge2
          · omega
          · exfalso
            have hm := Nat.mul_le_mul_left (3 ^ s j) hge2
            omega
        rw [hq, Nat.mul_one] at hdiv
        omega
      have h2L_x1 : 2 ^ L j * x (j + 1) = 3 ^ s j * x j + c j := by
        conv => lhs; rw [hx1_tail, Nat.mul_add, hsp.2.2.2.2.2.2.2.2.1]
        conv => rhs; rw [hx_tail, Nat.mul_add]
        ac_rfl
      have hK_eq : K (j + 1) = K j + L j := rfl
      have hS_eq : S (j + 1) = S j + s j := rfl
      have hC_eq : C (j + 1) = 3 ^ s j * C j + 2 ^ K j * c j := rfl
      have hid_succ : 2 ^ K (j + 1) * x (j + 1) = 3 ^ S (j + 1) * n₀ + C (j + 1) := by
        rw [hK_eq, hS_eq, hC_eq, Nat.pow_add 2, Nat.mul_assoc, h2L_x1, Nat.mul_add,
            ← Nat.mul_assoc (2 ^ K j) (3 ^ s j) (x j), Nat.mul_comm (2 ^ K j) (3 ^ s j),
            Nat.mul_assoc (3 ^ s j) (2 ^ K j) (x j), ih.1, Nat.mul_add, Nat.pow_add 3]
        have h3_eq : 3 ^ s j * (3 ^ S j * n₀) = 3 ^ S j * 3 ^ s j * n₀ := by ac_rfl
        rw [h3_eq, Nat.add_assoc]
      have h2le3_S : 2 ^ S j ≤ 3 ^ S j := pow2_le_pow3_m61 (S j)
      have h2le3_s : 2 ^ s j ≤ 3 ^ s j := pow2_le_pow3_m61 (s j)
      have hC_lo : 3 ^ S (j + 1) - 2 ^ S (j + 1) ≤ C (j + 1) := by
        rw [hS_eq, hC_eq]
        have h1 : 3 ^ s j * (3 ^ S j - 2 ^ S j) ≤ 3 ^ s j * C j :=
          Nat.mul_le_mul_left _ ih.2.1
        have h2SK : 2 ^ S j ≤ 2 ^ K j := Nat.pow_le_pow_right (by decide : 0 < 2) hSK
        have h2 : 2 ^ S j * (3 ^ s j - 2 ^ s j) ≤ 2 ^ K j * c j :=
          Nat.mul_le_mul h2SK hsp.2.2.2.2.2.2.2.2.2.1
        rw [Nat.mul_sub_left_distrib] at h1 h2
        have h32S : 3 ^ s j * 2 ^ S j ≤ 3 ^ s j * 3 ^ S j := Nat.mul_le_mul_left _ h2le3_S
        have h23s : 2 ^ S j * 2 ^ s j ≤ 2 ^ S j * 3 ^ s j := Nat.mul_le_mul_left _ h2le3_s
        have hcomb := Nat.add_le_add h1 h2
        rw [Nat.pow_add 3, Nat.pow_add 2]
        have h3c : 3 ^ s j * 3 ^ S j = 3 ^ S j * 3 ^ s j := Nat.mul_comm _ _
        have h2c : 2 ^ S j * 3 ^ s j = 3 ^ s j * 2 ^ S j := Nat.mul_comm _ _
        have hm1 : 3 ^ s j * 2 ^ S j = 2 ^ S j * 3 ^ s j := Nat.mul_comm _ _
        omega
      have hC_hi : C (j + 1) ≤ 2 ^ (K (j + 1) - S (j + 1)) * (3 ^ S (j + 1) - 2 ^ S (j + 1)) := by
        rw [hK_eq, hS_eq, hC_eq]
        let E := K j - S j
        let e := L j - s j
        have hdiff_eq : (K j + L j) - (S j + s j) = E + e := by dsimp only [E, e]; omega
        rw [hdiff_eq]
        have h1 : 3 ^ s j * C j ≤ 2 ^ (E + e) * (3 ^ s j * (3 ^ S j - 2 ^ S j)) := by
          have hm := Nat.mul_le_mul_left (3 ^ s j) ih.2.2
          have hpow_e : 1 ≤ 2 ^ e := Nat.pow_pos (by decide)
          have hm2 := Nat.mul_le_mul_left (2 ^ E * (3 ^ S j - 2 ^ S j)) hpow_e
          have hL_eq : 3 ^ s j * (2 ^ E * (3 ^ S j - 2 ^ S j)) ≤
              2 ^ (E + e) * (3 ^ s j * (3 ^ S j - 2 ^ S j)) := by
            rw [Nat.pow_add 2]
            have hA1 : 3 ^ s j * (2 ^ E * (3 ^ S j - 2 ^ S j)) =
                2 ^ E * (3 ^ S j - 2 ^ S j) * 1 * 3 ^ s j := by ac_rfl
            have hA2 : 2 ^ E * 2 ^ e * (3 ^ s j * (3 ^ S j - 2 ^ S j)) =
                2 ^ E * (3 ^ S j - 2 ^ S j) * 2 ^ e * 3 ^ s j := by ac_rfl
            rw [hA1, hA2]
            exact Nat.mul_le_mul_right (3 ^ s j) hm2
          exact Nat.le_trans hm hL_eq
        have h2 : 2 ^ K j * c j ≤ 2 ^ (E + e) * (2 ^ S j * (3 ^ s j - 2 ^ s j)) := by
          have hm := Nat.mul_le_mul_left (2 ^ K j) hsp.2.2.2.2.2.2.2.2.2.2
          have hK_split : 2 ^ K j = 2 ^ E * 2 ^ S j := by
            rw [← Nat.pow_add 2]; congr 1; dsimp only [E]; omega
          have hR_eq : 2 ^ K j * (2 ^ e * (3 ^ s j - 2 ^ s j)) =
              2 ^ (E + e) * (2 ^ S j * (3 ^ s j - 2 ^ s j)) := by
            rw [hK_split, Nat.pow_add 2]; ac_rfl
          rwa [hR_eq] at hm
        have hsum := Nat.add_le_add h1 h2
        rw [← Nat.mul_add] at hsum
        have halg : 3 ^ s j * (3 ^ S j - 2 ^ S j) + 2 ^ S j * (3 ^ s j - 2 ^ s j) =
            3 ^ (S j + s j) - 2 ^ (S j + s j) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.pow_add 3, Nat.pow_add 2]
          have h32S : 3 ^ s j * 2 ^ S j ≤ 3 ^ s j * 3 ^ S j := Nat.mul_le_mul_left _ h2le3_S
          have h23s : 2 ^ S j * 2 ^ s j ≤ 2 ^ S j * 3 ^ s j := Nat.mul_le_mul_left _ h2le3_s
          have h3c : 3 ^ s j * 3 ^ S j = 3 ^ S j * 3 ^ s j := Nat.mul_comm _ _
          have hm1 : 3 ^ s j * 2 ^ S j = 2 ^ S j * 3 ^ s j := Nat.mul_comm _ _
          omega
        rwa [halg] at hsum
      exact ⟨hid_succ, hC_lo, hC_hi⟩
  have h10S_7K : ∀ j : Nat, 7 * K j ≤ 10 * S j := by
    intro j
    induction j with
    | zero => exact Nat.le_refl 0
    | succ j ih =>
      have hj := hstate j
      have hsp := hstep_all j
      have hstep7 : 7 * L j ≤ 10 * s j := by omega
      change 7 * (K j + L j) ≤ 10 * (S j + s j)
      omega
  have hK_ge_20 : ∀ j : Nat, 1 ≤ j → 20 ≤ K j := by
    intro j hj
    cases j with
    | zero => omega
    | succ j' =>
      have : ∀ t : Nat, L 0 ≤ K (t + 1) := by
        intro t
        induction t with
        | zero =>
          change L 0 ≤ 0 + L 0
          omega
        | succ t iht =>
          change L 0 ≤ K (t + 1) + L (t + 1)
          omega
      exact Nat.le_trans (hstate 0).1 (this j')
  have h2K_lt_3S : ∀ j : Nat, 1 ≤ j → 2 ^ K j < 3 ^ S j := by
    intro j hj
    have hK20 := hK_ge_20 j hj
    have h710 := h10S_7K j
    have hbase : 2 ^ 10 < 3 ^ 7 := by decide
    have hpow_gen : ∀ m : Nat, 1 ≤ m → (2 ^ 10) ^ m < (3 ^ 7) ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => rw [Nat.pow_one, Nat.pow_one]; exact hbase
        | succ k' =>
          have hrec := ih (by omega)
          rw [Nat.pow_succ (2 ^ 10), Nat.pow_succ (3 ^ 7)]
          exact Nat.mul_lt_mul_of_lt_of_le hrec (Nat.le_of_lt hbase) (Nat.pow_pos (by decide))
    have hpow := hpow_gen (K j) (by omega)
    rw [← Nat.pow_mul 2 10 (K j), ← Nat.pow_mul 3 7 (K j), Nat.mul_comm 10 (K j)] at hpow
    have h3_le : 3 ^ (7 * K j) ≤ 3 ^ (10 * S j) :=
      Nat.pow_le_pow_right (by decide : 0 < 3) h710
    have hlt10 : (2 ^ K j) ^ 10 < (3 ^ S j) ^ 10 := by
      rw [← Nat.pow_mul 2 (K j) 10, ← Nat.pow_mul 3 (S j) 10, Nat.mul_comm (S j) 10]
      exact Nat.lt_of_lt_of_le hpow h3_le
    rcases Nat.lt_or_ge (2 ^ K j) (3 ^ S j) with hok | hbad
    · exact hok
    · exfalso
      have := Nat.pow_le_pow_left hbad 10
      omega
  have hC_odd : ∀ j : Nat, 1 ≤ j → C j % 2 = 1 := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero =>
        change (3 ^ s 0 * 0 + 2 ^ 0 * c 0) % 2 = 1
        simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.one_mul]
        have hsp := hstep_all 0
        have hst := hstate 0
        have htrans : 2 ^ L 0 * tail3 (x 1) = 3 ^ s 0 * tail2 (x 0) + c 0 := hsp.2.2.2.2.2.2.2.2.1
        have h2L : 2 ^ L 0 % 2 = 0 := by
          have hL0 := hst.1
          have hs : L 0 = (L 0 - 1) + 1 := by omega
          rw [hs, Nat.pow_succ]; omega
        have ht2_eq : tail2 (x 0) = n₀ - 2 ^ L 0 := by
          unfold tail2
          have hL0_eq : len2 (x 0) - 1 = L 0 := len2_sub_one_eq_of_bounds hst.2.1 hst.2.2.1
          have hx0 : x 0 = n₀ := rfl
          rw [hL0_eq, hx0]
        have h2L_le : 2 ^ L 0 ≤ n₀ := hst.2.1
        have ht2_odd : tail2 (x 0) % 2 = 1 := by rw [ht2_eq]; omega
        have h3odd : 3 ^ s 0 % 2 = 1 := by
          clear htrans hsp hst
          induction (s 0) with
          | zero => decide
          | succ k ihk => rw [Nat.pow_succ]; omega
        have hmul_odd : (3 ^ s 0 * tail2 (x 0)) % 2 = 1 := by
          have hm := Nat.mul_mod (3 ^ s 0) (tail2 (x 0)) 2
          rw [h3odd, ht2_odd] at hm
          omega
        have hmul_ev : (2 ^ L 0 * tail3 (x 1)) % 2 = 0 := by
          have hm := Nat.mul_mod (2 ^ L 0) (tail3 (x 1)) 2
          rw [h2L] at hm
          omega
        have hsum_ev : (3 ^ s 0 * tail2 (x 0) + c 0) % 2 = 0 := by
          rw [← htrans]; exact hmul_ev
        omega
      | succ j' =>
        have hCj := ih (by omega)
        have hK := hK_ge_20 (j' + 1) (by omega)
        have h2K_ev : 2 ^ K (j' + 1) % 2 = 0 := by
          have hs : K (j' + 1) = (K (j' + 1) - 1) + 1 := by omega
          rw [hs, Nat.pow_succ]; omega
        have h3odd : 3 ^ s (j' + 1) % 2 = 1 := by
          induction (s (j' + 1)) with
          | zero => decide
          | succ k ihk => rw [Nat.pow_succ]; omega
        have hC_eq : C (j' + 1 + 1) = 3 ^ s (j' + 1) * C (j' + 1) + 2 ^ K (j' + 1) * c (j' + 1) := rfl
        have hm1 : (3 ^ s (j' + 1) * C (j' + 1)) % 2 = 1 := by
          have hm := Nat.mul_mod (3 ^ s (j' + 1)) (C (j' + 1)) 2
          rw [h3odd, hCj] at hm; omega
        have hm2 : (2 ^ K (j' + 1) * c (j' + 1)) % 2 = 0 := by
          have hm := Nat.mul_mod (2 ^ K (j' + 1)) (c (j' + 1)) 2
          rw [h2K_ev] at hm; omega
        omega
  refine ⟨n₀, x, L, s, c, K, S, C, hM_le_n₀, hn₀_31, hhw_n₀, rfl, rfl, rfl, rfl, fun j => ?_⟩
  have hst := hstate j
  have hsp := hstep_all j
  have hgl := hglobal j
  have hlen2_next : 5 * len2 (x (j + 1)) ≤ 8 * s j + 9 := by
    have hst1 := hstate (j + 1)
    have hx1_pos : 1 ≤ x (j + 1) := Nat.le_trans (Nat.pow_pos (by decide)) hst1.2.1
    have hlen1 : 1 ≤ len2 (x (j + 1)) := (pow2_len2_bounds hx1_pos).1
    have hlo2 : 2 ^ (len2 (x (j + 1)) - 1) ≤ x (j + 1) := (pow2_len2_bounds hx1_pos).2.1
    have hlt23 : 2 ^ (len2 (x (j + 1)) - 1) < 2 * 3 ^ s j := Nat.lt_of_le_of_lt hlo2 hsp.2.2.2.2.1
    have hp5 := pow5_lt_of_lt_m61 hlt23
    rw [← Nat.pow_mul 2 (len2 (x (j + 1)) - 1) 5, Nat.mul_pow 2 (3 ^ s j) 5, ← Nat.pow_mul 3 (s j) 5] at hp5
    have h35 : 3 ^ (s j * 5) ≤ 2 ^ (8 * s j) := by
      have hb : (3 ^ 5) ^ s j ≤ (2 ^ 8) ^ s j := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) (s j)
      rw [← Nat.pow_mul 3 5 (s j), ← Nat.pow_mul 2 8 (s j), Nat.mul_comm 5 (s j)] at hb
      exact hb
    have hlt2 : 2 ^ ((len2 (x (j + 1)) - 1) * 5) < 2 ^ (5 + 8 * s j) := by
      rw [Nat.pow_add 2]
      exact Nat.lt_of_lt_of_le hp5 (Nat.mul_le_mul_left (2 ^ 5) h35)
    have hexp : (len2 (x (j + 1)) - 1) * 5 < 5 + 8 * s j := by
      rcases Nat.lt_or_ge ((len2 (x (j + 1)) - 1) * 5) (5 + 8 * s j) with hok | hbad
      · exact hok
      · exfalso
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
        omega
    omega
  have h5_len2n₀ : 5 * (len2 n₀ - 2) < 8 * s j := by
    have hL_ge := hL_ge_L0 j
    have hs_lo := hsp.1
    omega
  have hj1_block : 1 ≤ j →
      2 ^ K j < 3 ^ S j ∧
      397573379 * K j < 630138897 * S j ∧
      630138897 * (K j - S j) < 232565518 * K j ∧
      C j % 2 = 1 ∧
      2 ^ s j * C (j + 1) < 4 * 2 ^ L j * 3 ^ s j * C j := by
    intro hj1
    have h2K3S := h2K_lt_3S j hj1
    have hK20 := hK_ge_20 j hj1
    have h710 := h10S_7K j
    have hdens : 397573379 * K j < 630138897 * S j := by
      have h10_lt : 10 * (397573379 * K j) < 10 * (630138897 * S j) := by omega
      omega
    have hSK := hS_le_K j
    have hE_cap : 630138897 * (K j - S j) < 232565518 * K j := by omega
    have hCodd := hC_odd j hj1
    have hcone : 2 ^ s j * C (j + 1) < 4 * 2 ^ L j * 3 ^ s j * C j := by
      have hSj_pos : 1 ≤ S j := by omega
      have h2S_lt_3S : 2 ^ S j < 3 ^ S j := pow2_lt_pow3_m61 hSj_pos
      have h32 : 3 * 2 ^ S j ≤ 2 * 3 ^ S j := by
        have hs1 : S j = (S j - 1) + 1 := by omega
        rw [hs1, Nat.pow_succ 2, Nat.pow_succ 3]
        have hp := pow2_le_pow3_m61 (S j - 1)
        have hL1 : 3 * (2 ^ (S j - 1) * 2) = 6 * 2 ^ (S j - 1) := by
          have h6 : (6 : Nat) = 3 * 2 := by decide
          rw [h6]; ac_rfl
        have hR1 : 2 * (3 ^ (S j - 1) * 3) = 6 * 3 ^ (S j - 1) := by
          have h6 : (6 : Nat) = 2 * 3 := by decide
          rw [h6]; ac_rfl
        rw [hL1, hR1]
        exact Nat.mul_le_mul_left 6 hp
      have h3S_le_3C : 3 ^ S j ≤ 3 * C j := by
        have hmul3 := Nat.mul_le_mul_left 3 hgl.2.1
        rw [Nat.mul_sub_left_distrib 3] at hmul3
        have hle23 : 2 ^ S j ≤ 3 ^ S j := Nat.le_of_lt h2S_lt_3S
        omega
      have h2K_lt_3C : 2 ^ K j < 3 * C j := Nat.lt_of_lt_of_le h2K3S h3S_le_3C
      have hsj_le_Lj : s j ≤ L j := by omega
      have h2sj_le_2Lj : 2 ^ s j ≤ 2 ^ L j := Nat.pow_le_pow_right (by decide : 0 < 2) hsj_le_Lj
      have hsplit_2L : 2 ^ s j * 2 ^ (L j - s j) = 2 ^ L j := by
        rw [← Nat.pow_add 2]; congr 1; omega
      have hc_lt : c j < 2 ^ (L j - s j) * 3 ^ s j := by
        have hsub_lt : 3 ^ s j - 2 ^ s j < 3 ^ s j := by
          have h3p : 1 ≤ 3 ^ s j := Nat.pow_pos (by decide)
          have h2p : 1 ≤ 2 ^ s j := Nat.pow_pos (by decide)
          omega
        exact Nat.lt_of_le_of_lt hsp.2.2.2.2.2.2.2.2.2.2
          (Nat.mul_lt_mul_of_pos_left hsub_lt (Nat.pow_pos (by decide)))
      have hterm1 : 2 ^ s j * (3 ^ s j * C j) ≤ 1 * 2 ^ L j * 3 ^ s j * C j := by
        have hR1 : 1 * 2 ^ L j * 3 ^ s j * C j = 2 ^ L j * (3 ^ s j * C j) := by ac_rfl
        rw [hR1]
        exact Nat.mul_le_mul_right (3 ^ s j * C j) h2sj_le_2Lj
      have hterm2 : 2 ^ s j * (2 ^ K j * c j) < 3 * 2 ^ L j * 3 ^ s j * C j := by
        have hCi_pos : 1 ≤ C j := by omega
        have h1 : 2 ^ K j * c j < (3 * C j) * (2 ^ (L j - s j) * 3 ^ s j) :=
          Nat.lt_of_le_of_lt
            (Nat.mul_le_mul_right _ (Nat.le_of_lt h2K_lt_3C))
            (Nat.mul_lt_mul_of_pos_left hc_lt (by omega : 0 < 3 * C j))
        have h2 := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ s j)
        have hR1 : 2 ^ s j * ((3 * C j) * (2 ^ (L j - s j) * 3 ^ s j)) =
            3 * 2 ^ L j * 3 ^ s j * C j := by
          calc 2 ^ s j * ((3 * C j) * (2 ^ (L j - s j) * 3 ^ s j))
              = 3 * (2 ^ s j * 2 ^ (L j - s j)) * 3 ^ s j * C j := by ac_rfl
            _ = 3 * 2 ^ L j * 3 ^ s j * C j := by rw [hsplit_2L]
        rwa [hR1] at h2
      have hC_rec : C (j + 1) = 3 ^ s j * C j + 2 ^ K j * c j := rfl
      rw [hC_rec, Nat.mul_add]
      have hR_sum : 1 * 2 ^ L j * 3 ^ s j * C j + 3 * 2 ^ L j * 3 ^ s j * C j =
          4 * 2 ^ L j * 3 ^ s j * C j := by
        have h1 : 1 * 2 ^ L j * 3 ^ s j * C j = 1 * (2 ^ L j * 3 ^ s j * C j) := by ac_rfl
        have h3 : 3 * 2 ^ L j * 3 ^ s j * C j = 3 * (2 ^ L j * 3 ^ s j * C j) := by ac_rfl
        have h4 : 4 * 2 ^ L j * 3 ^ s j * C j = 4 * (2 ^ L j * 3 ^ s j * C j) := by ac_rfl
        rw [h1, h3, h4, ← Nat.add_mul]
      rw [← hR_sum]
      exact Nat.add_lt_add_of_le_of_lt hterm1 hterm2
    exact ⟨h2K3S, hdens, hE_cap, hCodd, hcone⟩
  have hj2_block : 2 ≤ j → len2 n₀ ≤ K j - S j →
      1987866895 * K j < 5041111176 * S (j - 1) + 2520555588 := by
    intro hj2 hEv
    have hj_eq : j = (j - 1) + 1 := by omega
    have hsp_prev := hstep_all (j - 1)
    have hS_eq : S j = S (j - 1) + s (j - 1) := by
      conv => lhs; rw [hj_eq]; rfl
    have hSK := hS_le_K j
    have hx_ge : 3 ^ s (j - 1) ≤ x j := by
      have h := hsp_prev.2.2.2.1
      rwa [← hj_eq] at h
    have h2S_le3S : 2 ^ S j ≤ 3 ^ S j := pow2_le_pow3_m61 (S j)
    have hK_step : 2 ^ K j * (x j + 1) ≤ 3 ^ S j * (n₀ + 2 ^ (K j - S j)) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, hgl.1]
      have h2K_split : 2 ^ (K j - S j) * 2 ^ S j = 2 ^ K j := by
        rw [← Nat.pow_add 2]; congr 1; omega
      have hsub : 2 ^ (K j - S j) * (3 ^ S j - 2 ^ S j) + 2 ^ K j =
          3 ^ S j * 2 ^ (K j - S j) := by
        rw [Nat.mul_sub_left_distrib, h2K_split]
        have hle : 2 ^ K j ≤ 2 ^ (K j - S j) * 3 ^ S j := by
          rw [← h2K_split]; exact Nat.mul_le_mul_left _ h2S_le3S
        have hcomm : 2 ^ (K j - S j) * 3 ^ S j = 3 ^ S j * 2 ^ (K j - S j) := Nat.mul_comm _ _
        omega
      have h1 := hgl.2.2
      omega
    have hK_lt : 2 ^ K j < 3 ^ S (j - 1) * (n₀ + 2 ^ (K j - S j)) := by
      have h1 : 2 ^ K j * 3 ^ s (j - 1) < 2 ^ K j * (x j + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
      have h2 : 2 ^ K j * 3 ^ s (j - 1) < 3 ^ S j * (n₀ + 2 ^ (K j - S j)) :=
        Nat.lt_of_lt_of_le h1 hK_step
      have h3 : 3 ^ S j * (n₀ + 2 ^ (K j - S j)) =
          (3 ^ S (j - 1) * (n₀ + 2 ^ (K j - S j))) * 3 ^ s (j - 1) := by
        rw [hS_eq, Nat.pow_add 3]; ac_rfl
      rw [h3] at h2
      exact Nat.lt_of_mul_lt_mul_right h2
    have hS_lt : 2 ^ S j < 2 * 3 ^ S (j - 1) := by
      have hn_lt : n₀ < 2 ^ len2 n₀ := (pow2_len2_bounds (by omega : 1 ≤ n₀)).2.2
      have hn_le2 : n₀ < 2 ^ (K j - S j) :=
        Nat.lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hEv)
      have hsum_lt : n₀ + 2 ^ (K j - S j) < 2 * 2 ^ (K j - S j) := by omega
      have hR : 3 ^ S (j - 1) * (n₀ + 2 ^ (K j - S j)) < 3 ^ S (j - 1) * (2 * 2 ^ (K j - S j)) :=
        Nat.mul_lt_mul_of_pos_left hsum_lt (Nat.pow_pos (by decide))
      have hcomb := Nat.lt_trans hK_lt hR
      have hK_split : 2 ^ K j = 2 ^ (K j - S j) * 2 ^ S j := by
        rw [← Nat.pow_add 2]; congr 1; omega
      have hR_split : 3 ^ S (j - 1) * (2 * 2 ^ (K j - S j)) = 2 ^ (K j - S j) * (2 * 3 ^ S (j - 1)) := by
        ac_rfl
      rw [hK_split, hR_split] at hcomb
      exact Nat.lt_of_mul_lt_mul_left hcomb
    have h5S : 5 * S j ≤ 8 * S (j - 1) + 4 := by
      have hp5 := pow5_lt_of_lt_m61 hS_lt
      rw [← Nat.pow_mul 2 (S j) 5, Nat.mul_pow 2 (3 ^ S (j - 1)) 5, ← Nat.pow_mul 3 (S (j - 1)) 5] at hp5
      have h35 : 3 ^ (S (j - 1) * 5) ≤ 2 ^ (8 * S (j - 1)) := by
        have hb : (3 ^ 5) ^ S (j - 1) ≤ (2 ^ 8) ^ S (j - 1) :=
          Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) (S (j - 1))
        rw [← Nat.pow_mul 3 5 (S (j - 1)), ← Nat.pow_mul 2 8 (S (j - 1)), Nat.mul_comm 5 (S (j - 1))] at hb
        exact hb
      have hlt2 : 2 ^ (S j * 5) < 2 ^ (5 + 8 * S (j - 1)) := by
        rw [Nat.pow_add 2]
        exact Nat.lt_of_lt_of_le hp5 (Nat.mul_le_mul_left (2 ^ 5) h35)
      have hexp : S j * 5 < 5 + 8 * S (j - 1) := by
        rcases Nat.lt_or_ge (S j * 5) (5 + 8 * S (j - 1)) with hok | hbad
        · exact hok
        · exfalso
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
          omega
      omega
    have hdens := (hj1_block (by omega)).2.1
    have hmul5 : 5 * (397573379 * K j) < 5 * (630138897 * S j) :=
      Nat.mul_lt_mul_of_pos_left hdens (by decide)
    have hL1 : 5 * (397573379 * K j) = 1987866895 * K j := by ac_rfl
    have hR1 : 5 * (630138897 * S j) = 630138897 * (5 * S j) := by ac_rfl
    rw [hL1, hR1] at hmul5
    have hbound := Nat.mul_le_mul_left 630138897 h5S
    have hR2 : 630138897 * (8 * S (j - 1) + 4) = 5041111176 * S (j - 1) + 2520555588 := by
      rw [Nat.mul_add]
      have c1 : 630138897 * (8 * S (j - 1)) = 5041111176 * S (j - 1) := by ac_rfl
      have c2 : 630138897 * 4 = 2520555588 := by decide
      rw [c1, c2]
    omega
  have hres_block : ∀ b : Nat, len2 n₀ ≤ K j - S j → 3 ^ S j ≤ 2 ^ (b + K j) →
      L j ≤ (K j - S j) + b ∧ 630138897 * K (j + 1) < 862704415 * K j + 630138897 * b := by
    intro b hEv hres
    by_cases hj0 : j = 0
    · exfalso
      have hK0 : K j = 0 := by subst hj0; rfl
      have hS0 : S j = 0 := by subst hj0; rfl
      rw [hK0, hS0] at hEv
      omega
    · have hj1 : 1 ≤ j := by omega
      have hSK := hS_le_K j
      have h2S_le3S : 2 ^ S j ≤ 3 ^ S j := pow2_le_pow3_m61 (S j)
      have hK_step : 2 ^ K j * (x j + 1) ≤ 3 ^ S j * (n₀ + 2 ^ (K j - S j)) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, hgl.1]
        have h2K_split : 2 ^ (K j - S j) * 2 ^ S j = 2 ^ K j := by
          rw [← Nat.pow_add 2]; congr 1; omega
        have hsub : 2 ^ (K j - S j) * (3 ^ S j - 2 ^ S j) + 2 ^ K j =
            3 ^ S j * 2 ^ (K j - S j) := by
          rw [Nat.mul_sub_left_distrib, h2K_split]
          have hle : 2 ^ K j ≤ 2 ^ (K j - S j) * 3 ^ S j := by
            rw [← h2K_split]; exact Nat.mul_le_mul_left _ h2S_le3S
          have hcomm : 2 ^ (K j - S j) * 3 ^ S j = 3 ^ S j * 2 ^ (K j - S j) := Nat.mul_comm _ _
          omega
        have h1 : 2 ^ K j * x j + 2 ^ K j ≤ 3 ^ S j * n₀ + 2 ^ (K j - S j) * (3 ^ S j - 2 ^ S j) + 2 ^ K j :=
          Nat.add_le_add_right (by rw [hgl.1]; exact Nat.add_le_add_left hgl.2.2 _) (2 ^ K j)
        have hR_eq : 3 ^ S j * n₀ + 2 ^ (K j - S j) * (3 ^ S j - 2 ^ S j) + 2 ^ K j =
            3 ^ S j * n₀ + 3 ^ S j * 2 ^ (K j - S j) := by
          rw [Nat.add_assoc, hsub]
        rw [hgl.1] at h1
        exact Nat.le_trans h1 (Nat.le_of_eq hR_eq)
      have hdrop : 2 ^ S j * (x j + 1) < 2 * 3 ^ S j := by
        have hn_lt : n₀ < 2 ^ len2 n₀ := (pow2_len2_bounds (by omega : 1 ≤ n₀)).2.2
        have hn_le2 : n₀ < 2 ^ (K j - S j) :=
          Nat.lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hEv)
        have hsum_lt : n₀ + 2 ^ (K j - S j) < 2 * 2 ^ (K j - S j) := by omega
        have hR : 3 ^ S j * (n₀ + 2 ^ (K j - S j)) < 3 ^ S j * (2 * 2 ^ (K j - S j)) :=
          Nat.mul_lt_mul_of_pos_left hsum_lt (Nat.pow_pos (by decide))
        have hcomb := Nat.lt_of_le_of_lt hK_step hR
        have hK_split : 2 ^ K j = 2 ^ (K j - S j) * 2 ^ S j := by
          rw [← Nat.pow_add 2]; congr 1; omega
        have hR_split : 3 ^ S j * (2 * 2 ^ (K j - S j)) = 2 ^ (K j - S j) * (2 * 3 ^ S j) := by
          ac_rfl
        have hL_split : 2 ^ K j * (x j + 1) = 2 ^ (K j - S j) * (2 ^ S j * (x j + 1)) := by
          rw [hK_split, Nat.mul_assoc]
        rw [hL_split, hR_split] at hcomb
        exact Nat.lt_of_mul_lt_mul_left hcomb
      have hpow_lt : 2 ^ (L j + S j) < 2 ^ (b + S j + (K j - S j) + 1) := by
        have h1 : 2 ^ (L j + S j) < 2 ^ S j * (x j + 1) := by
          rw [Nat.pow_add 2, Nat.mul_comm (2 ^ L j) (2 ^ S j)]
          exact Nat.mul_lt_mul_of_pos_left (by omega : 2 ^ L j < x j + 1) (Nat.pow_pos (by decide))
        have h2 : 2 * 3 ^ S j ≤ 2 ^ (b + S j + (K j - S j) + 1) := by
          have hpow1 : 2 ^ (b + S j + (K j - S j) + 1) = 2 * 2 ^ (b + K j) := by
            have hK_eq : K j = S j + (K j - S j) := by omega
            conv => lhs; rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.add_assoc b (S j) (K j - S j), ← hK_eq]
          rw [hpow1]
          exact Nat.mul_le_mul_left 2 hres
        exact Nat.lt_of_lt_of_le (Nat.lt_trans h1 hdrop) h2
      have hL_le : L j ≤ (K j - S j) + b := by
        rcases Nat.lt_or_ge ((K j - S j) + b) (L j) with hbad | hok
        · exfalso
          have := Nat.pow_le_pow_right (by decide : 0 < 2)
            (by omega : b + S j + (K j - S j) + 1 ≤ L j + S j)
          omega
        · exact hok
      have hE_cap := (hj1_block hj1).2.2.1
      have hK1_eq : K (j + 1) = K j + L j := rfl
      refine ⟨hL_le, ?_⟩
      omega
  have h2L_ge20 : 2 ^ 20 ≤ 2 ^ L j := Nat.pow_le_pow_right (by decide : 0 < 2) hst.1
  have h2_20 : 2 ^ 20 = 1048576 := by decide
  have hxj_8 : 8 ≤ x j := by omega
  have hstew_gap := stewart_two_sided_top_gap_uncertainty hlog hxj_8
  have hstew_run := stewart_two_sided_top_run_uncertainty hlog (by omega : 4 ≤ x j)
  exact ⟨rfl, rfl, rfl, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.1, hst.2.1, hst.2.2.1,
    hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1, hst.2.2.2.2,
    hsp.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2,
    hgl.1, hgl.2.1, hgl.2.2, hlen2_next, h5_len2n₀,
    hj1_block, hj2_block, hres_block, hstew_gap, hstew_run⟩

end CollatzResearch
