import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.MeanInequalities
import Paper2Formalization.Constants

/-!
# Section 3.2: Robbins's Factorial Bounds and Lemma 3.1 (Uniform Local Binomial Cap)

Formalizes:
- Robbins's (1955) exact two-sided factorial bounds for all `m ≥ 1`:
  `√(2π m) (m / e)^m exp(1 / (12m + 1)) < m! < √(2π m) (m / e)^m exp(1 / (12m))`.
- Lemma 3.1 (`lem:cloc`): for all `n ≥ 1` and `0 ≤ j ≤ n`,
  `Nat.choose n j * α^j * (1 - α)^(n - j) ≤ C_loc / √n` with `C_loc = 0.828221`,
  combining Robbins + weighted AM-GM for `n ≥ 200` and a kernel-verified fixed-precision
  Pascal certificate for `1 ≤ n < 200` (zero `native_decide`).
-/

namespace Paper2Formalization

open Real Filter Finset Topology

/-! ### Robbins's (1955) Two-Sided Factorial Bounds -/

private theorem two_mul_succ_add_one_le_three_pow (k : ℕ) :
    2 * (k + 1) + 1 ≤ 3 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
    omega

/-- Step upper bound in Robbins's proof:
`log(stirlingSeq (m+1)) - log(stirlingSeq (m+2)) < 1/(12(m+1)) - 1/(12(m+2))`. -/
private theorem log_stirlingSeq_diff_lt_robbins_upper (m : ℕ) :
    Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) <
      1 / (12 * ((m : ℝ) + 1)) - 1 / (12 * ((m : ℝ) + 2)) := by
  set x : ℝ := (1 / (2 * ((m : ℝ) + 1) + 1)) ^ 2
  have hx_pos : 0 < x := by positivity
  have hx_lt1 : x < 1 := by
    dsimp only [x]
    rw [one_div, inv_pow]
    exact inv_lt_one_of_one_lt₀ (by nlinarith [@Nat.cast_nonneg ℝ _ m])
  have hf : HasSum (fun k : ℕ => (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * x ^ (k + 1))
      (Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2))) := by
    simpa [x] using Stirling.log_stirlingSeq_diff_hasSum m
  have hg : HasSum (fun k : ℕ => (1 / 3 : ℝ) * x ^ (k + 1)) ((1 / 3 : ℝ) * (x / (1 - x))) := by
    have hgeo := (hasSum_geometric_of_lt_one hx_pos.le hx_lt1).mul_left x
    have hgeo' : HasSum (fun k : ℕ => x ^ (k + 1)) (x / (1 - x)) := by
      simpa [pow_succ', mul_div_assoc, mul_one] using hgeo
    exact hgeo'.mul_left (1 / 3 : ℝ)
  have hle : ∀ k : ℕ,
      (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * x ^ (k + 1) ≤ (1 / 3 : ℝ) * x ^ (k + 1) := by
    intro k
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx_pos.le _)
    have hden : (3 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact one_div_le_one_div_of_le (by norm_num) hden
  have hlt1 : (1 : ℝ) / (2 * ((1 + 1 : ℕ) : ℝ) + 1) * x ^ (1 + 1) < (1 / 3 : ℝ) * x ^ (1 + 1) := by
    refine mul_lt_mul_of_pos_right ?_ (pow_pos hx_pos _)
    norm_num
  have hstrict : Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) <
      (1 / 3 : ℝ) * (x / (1 - x)) := by
    have hdiff := hg.sub hf
    have hpos_term : ∀ k, 0 ≤ (1 / 3 : ℝ) * x ^ (k + 1) -
        (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * x ^ (k + 1) :=
      fun k => sub_nonneg.mpr (hle k)
    have h1_pos : 0 < (1 / 3 : ℝ) * x ^ (1 + 1) -
        (1 : ℝ) / (2 * ((1 + 1 : ℕ) : ℝ) + 1) * x ^ (1 + 1) :=
      sub_pos.mpr hlt1
    have hsum_pos : 0 < (1 / 3 : ℝ) * (x / (1 - x)) -
        (Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2))) := by
      rw [← hdiff.tsum_eq]
      exact lt_of_lt_of_le h1_pos (le_tsum hdiff.summable 1 (fun k _ => hpos_term k))
    linarith
  have hEq : (1 / 3 : ℝ) * (x / (1 - x)) =
      1 / (12 * ((m : ℝ) + 1)) - 1 / (12 * ((m : ℝ) + 2)) := by
    set a : ℝ := 2 * ((m : ℝ) + 1) + 1
    have ha : a ≠ 0 := by positivity
    have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt1.ne'
    have ha2 : a ^ 2 - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ a := by dsimp only [a]; linarith [@Nat.cast_nonneg ℝ _ m]
      nlinarith
    have hx_simp : (1 / 3 : ℝ) * (x / (1 - x)) = 1 / (3 * (a ^ 2 - 1)) := by
      have hx_eq : x = 1 / a ^ 2 := by dsimp only [x, a]; rw [one_div_pow]
      rw [hx_eq] at h1mx ⊢
      have hgen : ∀ t : ℝ, t ≠ 0 → t ^ 2 - 1 ≠ 0 → 1 - 1 / t ^ 2 ≠ 0 →
          (1 / 3 : ℝ) * ((1 / t ^ 2) / (1 - 1 / t ^ 2)) = 1 / (3 * (t ^ 2 - 1)) := by
        intro t ht1 ht2 ht3
        have h3 : (3 * (t ^ 2 - 1) : ℝ) ≠ 0 := mul_ne_zero (by norm_num) ht2
        have h3b : (3 : ℝ) * (1 - 1 / t ^ 2) ≠ 0 := mul_ne_zero (by norm_num) ht3
        have hrew : (1 / 3 : ℝ) * ((1 / t ^ 2) / (1 - 1 / t ^ 2)) =
            (1 / t ^ 2) / (3 * (1 - 1 / t ^ 2)) := by
          rw [mul_div_left_comm, div_div, mul_one_div]
        rw [hrew, div_eq_div_iff h3b h3]
        field_simp [ht1]
      exact hgen a ha ha2 h1mx
    rw [hx_simp]
    have h2 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h3 : ((m : ℝ) + 2) ≠ 0 := by positivity
    have hfac : 3 * (a ^ 2 - 1) = 12 * ((m : ℝ) + 1) * ((m : ℝ) + 2) := by dsimp only [a]; ring
    rw [hfac]
    field_simp [h2, h3]; ring
  rwa [← hEq]

/-- Step lower bound in Robbins's proof:
`1/(12(m+1)+1) - 1/(12(m+2)+1) < log(stirlingSeq (m+1)) - log(stirlingSeq (m+2))`. -/
private theorem log_stirlingSeq_diff_gt_robbins_lower (m : ℕ) :
    1 / (12 * ((m : ℝ) + 1) + 1) - 1 / (12 * ((m : ℝ) + 2) + 1) <
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) := by
  set x : ℝ := (1 / (2 * ((m : ℝ) + 1) + 1)) ^ 2
  have hx_pos : 0 < x := by positivity
  have hx3_lt1 : x / 3 < 1 := by
    have : x < 1 := by
      dsimp only [x]
      rw [one_div, inv_pow]
      exact inv_lt_one_of_one_lt₀ (by nlinarith [@Nat.cast_nonneg ℝ _ m])
    linarith
  have hf : HasSum (fun k : ℕ => (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * x ^ (k + 1))
      (Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2))) := by
    simpa [x] using Stirling.log_stirlingSeq_diff_hasSum m
  have hg : HasSum (fun k : ℕ => (x / 3) ^ (k + 1)) ((x / 3) / (1 - x / 3)) := by
    have hgeo := (hasSum_geometric_of_lt_one (by positivity) hx3_lt1).mul_left (x / 3)
    simpa [pow_succ', mul_div_assoc, mul_one] using hgeo
  have hle : ∀ k : ℕ,
      (x / 3) ^ (k + 1) ≤ (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * x ^ (k + 1) := by
    intro k
    rw [div_pow, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx_pos.le _)
    rw [one_div]
    have hnat : (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ (3 : ℝ) ^ (k + 1) := by
      exact_mod_cast two_mul_succ_add_one_le_three_pow k
    exact inv_anti₀ (by positivity) hnat
  have hge : (x / 3) / (1 - x / 3) ≤
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) :=
    hasSum_le hle hg hf
  have hlt : 1 / (12 * ((m : ℝ) + 1) + 1) - 1 / (12 * ((m : ℝ) + 2) + 1) < (x / 3) / (1 - x / 3) := by
    set a : ℝ := 2 * ((m : ℝ) + 1) + 1
    have ha : a ≠ 0 := by positivity
    have h2 : (12 * ((m : ℝ) + 1) + 1) > 0 := by positivity
    have h3 : (12 * ((m : ℝ) + 2) + 1) > 0 := by positivity
    have h4 : 0 < 1 - x / 3 := sub_pos.mpr hx3_lt1
    have hden_pos : 0 < 3 * a ^ 2 - 1 := by
      have : (3 : ℝ) ≤ a := by dsimp only [a]; linarith [@Nat.cast_nonneg ℝ _ m]
      nlinarith
    have hsimp : (x / 3) / (1 - x / 3) = 1 / (3 * a ^ 2 - 1) := by
      have hx_eq : x = 1 / a ^ 2 := by dsimp only [x, a]; rw [one_div_pow]
      rw [hx_eq] at h4 ⊢
      have hgen : ∀ t : ℝ, t ≠ 0 → 3 * t ^ 2 - 1 ≠ 0 → 1 - 1 / t ^ 2 / 3 ≠ 0 →
          (1 / t ^ 2 / 3) / (1 - 1 / t ^ 2 / 3) = 1 / (3 * t ^ 2 - 1) := by
        intro t ht1 ht2 ht3
        rw [div_eq_div_iff ht3 ht2]
        field_simp [ht1]; ring
      exact hgen a ha hden_pos.ne' h4.ne'
    rw [hsimp]
    have hdiff_eq : 1 / (12 * ((m : ℝ) + 1) + 1) - 1 / (12 * ((m : ℝ) + 2) + 1) =
        12 / ((12 * ((m : ℝ) + 1) + 1) * (12 * ((m : ℝ) + 2) + 1)) := by
      field_simp [h2.ne', h3.ne']
      ring
    rw [hdiff_eq, div_lt_div_iff₀ (mul_pos h2 h3) hden_pos]
    dsimp only [a]
    nlinarith [@Nat.cast_nonneg ℝ _ m]
  exact lt_of_lt_of_le hlt hge

/-- Helper: telescoping limit for strict inequalities between sequences converging to `L` and `0`. -/
private theorem telescope_lt_of_step_lt {f g : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto f atTop (𝓝 L)) (hg : Tendsto g atTop (𝓝 0))
    (hstep : ∀ k, f k - f (k + 1) < g k - g (k + 1)) (n : ℕ) :
    f n - L < g n := by
  have h1 : f n - f (n + 1) < g n - g (n + 1) := hstep n
  have htail : f (n + 1) - L ≤ g (n + 1) := by
    have hN : ∀ N : ℕ, f (n + 1) - f (N + (n + 1)) ≤ g (n + 1) - g (N + (n + 1)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have hs := (hstep (N + (n + 1))).le
        have hidx : (N + 1) + (n + 1) = (N + (n + 1)) + 1 := by omega
        rw [hidx]
        linarith
    have hlimL : Tendsto (fun N => f (n + 1) - f (N + (n + 1))) atTop (𝓝 (f (n + 1) - L)) :=
      tendsto_const_nhds.sub (hf.comp (tendsto_add_atTop_nat (n + 1)))
    have hlimR : Tendsto (fun N => g (n + 1) - g (N + (n + 1))) atTop (𝓝 (g (n + 1) - 0)) :=
      tendsto_const_nhds.sub (hg.comp (tendsto_add_atTop_nat (n + 1)))
    have hle := le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hN)
    simpa using hle
  linarith

/-- Robbins's (1955) exact two-sided factorial bounds for all `m ≥ 1`. -/
theorem robbins_factorial_bounds (m : ℕ) (hm : 1 ≤ m) :
    Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m * Real.exp (1 / (12 * (m : ℝ) + 1)) <
      (m.factorial : ℝ) ∧
    (m.factorial : ℝ) <
      Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m * Real.exp (1 / (12 * (m : ℝ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let f0 : ℕ → ℝ := fun j => Real.log (Stirling.stirlingSeq (j + 1)) - Real.log (Real.sqrt Real.pi)
  have hf0_lim : Tendsto f0 atTop (𝓝 0) := by
    have hs : Tendsto (fun j => Stirling.stirlingSeq (j + 1)) atTop (𝓝 (Real.sqrt Real.pi)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
    have hlog := (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp hs
    have hsub : Tendsto f0 atTop (𝓝 (Real.log (Real.sqrt Real.pi) - Real.log (Real.sqrt Real.pi))) :=
      hlog.sub tendsto_const_nhds
    rwa [sub_self] at hsub
  let g_hi : ℕ → ℝ := fun j => 1 / (12 * ((j : ℝ) + 1))
  let g_lo : ℕ → ℝ := fun j => 1 / (12 * ((j : ℝ) + 1) + 1)
  have hg_hi_lim : Tendsto g_hi atTop (𝓝 0) := by
    have hinf : Tendsto (fun j : ℕ => (12 : ℝ) * ((j : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 12)
        (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop hinf
  have hg_lo_lim : Tendsto g_lo atTop (𝓝 0) := by
    have hinf : Tendsto (fun j : ℕ => (12 : ℝ) * ((j : ℝ) + 1) + 1) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop (1 : ℝ)
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 12)
          (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
    exact tendsto_const_nhds.div_atTop hinf
  have hlog_hi : f0 k < g_hi k := by
    simpa using telescope_lt_of_step_lt hf0_lim hg_hi_lim (fun j => by
      dsimp only [f0, g_hi]
      rw [show j + 1 + 1 = j + 2 by omega]
      push_cast
      rw [show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring]
      have h := log_stirlingSeq_diff_lt_robbins_upper j
      linarith only [h]) k
  have hlog_lo : g_lo k < f0 k := by
    simpa using telescope_lt_of_step_lt hg_lo_lim hf0_lim (fun j => by
      dsimp only [f0, g_lo]
      rw [show j + 1 + 1 = j + 2 by omega]
      push_cast
      rw [show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring]
      have h := log_stirlingSeq_diff_gt_robbins_lower j
      linarith only [h]) k
  have hst_pos : 0 < Stirling.stirlingSeq (k + 1) := Stirling.stirlingSeq'_pos k
  have hsqpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hratio_eq : Real.exp (f0 k) = Stirling.stirlingSeq (k + 1) / Real.sqrt Real.pi := by
    dsimp only [f0]
    rw [Real.exp_sub, Real.exp_log hst_pos, Real.exp_log hsqpi_pos]
  have hexp_lo : Real.exp (g_lo k) < Stirling.stirlingSeq (k + 1) / Real.sqrt Real.pi := by
    rw [← hratio_eq]; exact Real.exp_lt_exp.mpr hlog_lo
  have hexp_hi : Stirling.stirlingSeq (k + 1) / Real.sqrt Real.pi < Real.exp (g_hi k) := by
    rw [← hratio_eq]; exact Real.exp_lt_exp.mpr hlog_hi
  have hden_pos : 0 < Real.sqrt (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) *
      (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by positivity
  have hsqrt_mul : Real.sqrt (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) =
      Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) * Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hfact_eq : ((k + 1).factorial : ℝ) =
      (Real.sqrt (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) *
        (Stirling.stirlingSeq (k + 1) / Real.sqrt Real.pi) := by
    rw [hsqrt_mul, Stirling.stirlingSeq]
    have h2pos : Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hpow : ((((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) ≠ 0 := by positivity
    field_simp [h2pos, hpow, hsqpi_pos.ne']
    ring
  rw [hfact_eq]
  constructor
  · exact mul_lt_mul_of_pos_left (by simpa [g_lo] using hexp_lo) hden_pos
  · exact mul_lt_mul_of_pos_left (by simpa [g_hi] using hexp_hi) hden_pos

/-! ### Lemma 3.1: Uniform Local Binomial Cap (`C_loc = 0.828221`) -/

/-- Uniform local binomial cap constant `C_loc = 0.828221`. -/
noncomputable def C_loc : ℝ := 828221 / 10 ^ 6

/-- Exact `Bin(n, α)` probability mass at `j`. -/
noncomputable def binomPMF (n j : ℕ) : ℝ :=
  (Nat.choose n j : ℝ) * α ^ j * (1 - α) ^ (n - j)

/-- Unimodality: `binomPMF n j` is maximized at `j* = ⌊(n + 1) α⌋`. -/
theorem binomPMF_le_mode (n j : ℕ) (hj : j ≤ n) :
    binomPMF n j ≤ binomPMF n (Nat.floor (((n : ℝ) + 1) * α)) := by
  set jstar := Nat.floor (((n : ℝ) + 1) * α)
  have hstep_up : ∀ i, i < n → i + 1 ≤ jstar → binomPMF n i ≤ binomPMF n (i + 1) := by
    intro i hi hile
    unfold binomPMF
    have hi_le : ((i : ℝ) + 1) ≤ ((n : ℝ) + 1) * α := by
      have : ((i + 1 : ℕ) : ℝ) ≤ (jstar : ℝ) := by exact_mod_cast hile
      have hfl : (jstar : ℝ) ≤ ((n : ℝ) + 1) * α := Nat.floor_le (mul_nonneg (by positivity) α_pos.le)
      push_cast at this; linarith only [this, hfl]
    have hch : (Nat.choose n (i + 1) : ℝ) * ((i : ℝ) + 1) =
        (Nat.choose n i : ℝ) * ((n : ℝ) - (i : ℝ)) := by
      have hnat := Nat.choose_succ_right_eq n i
      have hcast : (Nat.choose n (i + 1) * (i + 1) : ℕ) = Nat.choose n i * (n - i) := by
        linarith
      have hR : ((Nat.choose n (i + 1) * (i + 1) : ℕ) : ℝ) =
          ((Nat.choose n i * (n - i) : ℕ) : ℝ) := congrArg Nat.cast hcast
      push_cast [Nat.cast_sub hi.le] at hR
      exact hR
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    have h1 : (Nat.choose n i : ℝ) * ((i : ℝ) + 1) * (1 - α) ≤
        (Nat.choose n i : ℝ) * ((n : ℝ) - (i : ℝ)) * α := by
      have : ((i : ℝ) + 1) * (1 - α) ≤ ((n : ℝ) - (i : ℝ)) * α := by linarith only [hi_le]
      have hm := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (Nat.choose n i))
      linarith only [hm]
    have hchα : (Nat.choose n (i + 1) : ℝ) * ((i : ℝ) + 1) * α =
        (Nat.choose n i : ℝ) * ((n : ℝ) - (i : ℝ)) * α := by rw [hch]
    have h2 : (Nat.choose n i : ℝ) * ((i : ℝ) + 1) * (1 - α) ≤
        (Nat.choose n (i + 1) : ℝ) * ((i : ℝ) + 1) * α := by
      linarith only [h1, hchα]
    have h3 : (Nat.choose n i : ℝ) * (1 - α) ≤ (Nat.choose n (i + 1) : ℝ) * α := by
      have hipos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      nlinarith
    have hpow_nn : 0 ≤ α ^ i * (1 - α) ^ (n - (i + 1)) :=
      mul_nonneg (pow_nonneg α_pos.le _) (pow_nonneg one_sub_α_pos.le _)
    have hmul := mul_le_mul_of_nonneg_right h3 hpow_nn
    linarith
  have hstep_dn : ∀ i, i < n → jstar ≤ i → binomPMF n (i + 1) ≤ binomPMF n i := by
    intro i hi hige
    unfold binomPMF
    have hi_gt : ((n : ℝ) + 1) * α < ((i : ℝ) + 1) := by
      have hlt : ((n : ℝ) + 1) * α < (jstar : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle : (jstar : ℝ) ≤ (i : ℝ) := by exact_mod_cast hige
      linarith
    have hch : (Nat.choose n (i + 1) : ℝ) * ((i : ℝ) + 1) =
        (Nat.choose n i : ℝ) * ((n : ℝ) - (i : ℝ)) := by
      have hnat := Nat.choose_succ_right_eq n i
      have hcast : (Nat.choose n (i + 1) * (i + 1) : ℕ) = Nat.choose n i * (n - i) := by
        linarith
      have hR : ((Nat.choose n (i + 1) * (i + 1) : ℕ) : ℝ) =
          ((Nat.choose n i * (n - i) : ℕ) : ℝ) := congrArg Nat.cast hcast
      push_cast [Nat.cast_sub hi.le] at hR
      exact hR
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    have h1 : (Nat.choose n (i + 1) : ℝ) * α ≤ (Nat.choose n i : ℝ) * (1 - α) := by
      have hle : ((n : ℝ) - (i : ℝ)) * α ≤ ((i : ℝ) + 1) * (1 - α) := by linarith
      have hipos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hmul : (Nat.choose n (i + 1) : ℝ) * ((i : ℝ) + 1) * α ≤
          (Nat.choose n i : ℝ) * ((i : ℝ) + 1) * (1 - α) := by
        calc
          (Nat.choose n (i + 1) : ℝ) * ((i : ℝ) + 1) * α
              = (Nat.choose n i : ℝ) * ((n : ℝ) - (i : ℝ)) * α := by rw [hch]
          _ = (Nat.choose n i : ℝ) * (((n : ℝ) - (i : ℝ)) * α) := by ring
          _ ≤ (Nat.choose n i : ℝ) * (((i : ℝ) + 1) * (1 - α)) :=
              mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
          _ = (Nat.choose n i : ℝ) * ((i : ℝ) + 1) * (1 - α) := by ring
      nlinarith
    have hpow_nn : 0 ≤ α ^ i * (1 - α) ^ (n - (i + 1)) :=
      mul_nonneg (pow_nonneg α_pos.le _) (pow_nonneg one_sub_α_pos.le _)
    have hmul := mul_le_mul_of_nonneg_right h1 hpow_nn
    linarith
  have hjstar_le : jstar ≤ n := by
    have hlt : ((n : ℝ) + 1) * α < (n : ℝ) + 1 := by nlinarith only [α_lt_one, @Nat.cast_nonneg ℝ _ n]
    exact Nat.le_of_lt_succ ((Nat.floor_lt (mul_nonneg (by positivity) α_pos.le)).mpr (by push_cast; exact hlt))
  by_cases hcmp : j ≤ jstar
  · have hwalk : ∀ d : ℕ, j + d ≤ jstar → binomPMF n j ≤ binomPMF n (j + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle
        exact le_trans (ih (by omega)) (hstep_up (j + d) (by omega) (by omega))
    simpa [Nat.add_sub_of_le hcmp] using hwalk (jstar - j) (by omega)
  · have hge : jstar ≤ j := by omega
    have hwalk : ∀ d : ℕ, jstar + d ≤ n → binomPMF n (jstar + d) ≤ binomPMF n jstar := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle
        exact le_trans (hstep_dn (jstar + d) (by omega) (by omega)) (ih (by omega))
    simpa [Nat.add_sub_of_le hge] using hwalk (j - jstar) (by omega)

/-- Analytic Lemma 3.1 for all `n ≥ 200` via Robbins's bounds and weighted AM-GM. -/
theorem local_binomial_cap_large (n j : ℕ) (hn : 200 ≤ n) (hj : j ≤ n) :
    binomPMF n j ≤ C_loc / Real.sqrt (n : ℝ) := by
  refine le_trans (binomPMF_le_mode n j hj) ?_
  set jstar := Nat.floor (((n : ℝ) + 1) * α)
  have hα := α_bounds
  have hnR : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hjstar_lo : (n : ℝ) * α - (1 - α) < (jstar : ℝ) := by
    have := Nat.lt_floor_add_one (((n : ℝ) + 1) * α)
    linarith only [this]
  have hjstar_hi : (jstar : ℝ) ≤ (n : ℝ) * α + α := by
    have := Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) α_pos.le)
    linarith only [this]
  have hjstar_pos : 1 ≤ jstar := by
    have : (1 : ℝ) < (jstar : ℝ) := by nlinarith
    exact_mod_cast this.le
  have hjstar_lt : jstar < n := by
    have : (jstar : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hnmj_pos : 1 ≤ n - jstar := by omega
  have hjR_pos : (0 : ℝ) < (jstar : ℝ) := by exact_mod_cast hjstar_pos
  have hnmjR_pos : (0 : ℝ) < ((n - jstar : ℕ) : ℝ) := by exact_mod_cast hnmj_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnmj_cast : ((n - jstar : ℕ) : ℝ) = (n : ℝ) - (jstar : ℝ) := Nat.cast_sub hjstar_lt.le
  -- Weighted AM-GM: `α^{j*} (1 - α)^{n - j*} ≤ (j*/n)^{j*} ((n - j*)/n)^{n - j*}`
  have hamgm : α ^ jstar * (1 - α) ^ (n - jstar) ≤
      ((jstar : ℝ) / (n : ℝ)) ^ jstar * (((n - jstar : ℕ) : ℝ) / (n : ℝ)) ^ (n - jstar) := by
    have hlog_ineq :
        (jstar : ℝ) * Real.log (α / ((jstar : ℝ) / (n : ℝ))) +
        ((n - jstar : ℕ) : ℝ) * Real.log ((1 - α) / (((n - jstar : ℕ) : ℝ) / (n : ℝ))) ≤ 0 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos α_pos (div_pos hjR_pos hnR_pos))
      have h2 := Real.log_le_sub_one_of_pos (div_pos one_sub_α_pos (div_pos hnmjR_pos hnR_pos))
      have hm1 := mul_le_mul_of_nonneg_left h1 hjR_pos.le
      have hm2 := mul_le_mul_of_nonneg_left h2 hnmjR_pos.le
      have hsum_rhs :
          (jstar : ℝ) * (α / ((jstar : ℝ) / (n : ℝ)) - 1) +
          ((n - jstar : ℕ) : ℝ) * ((1 - α) / (((n - jstar : ℕ) : ℝ) / (n : ℝ)) - 1) = 0 := by
        rw [hnmj_cast]
        have hnmj_ne : (n : ℝ) - (jstar : ℝ) ≠ 0 := by linarith
        field_simp [hjR_pos.ne', hnmj_ne, hnR_pos.ne']
        ring
      linarith
    have hposL : 0 < α ^ jstar * (1 - α) ^ (n - jstar) :=
      mul_pos (pow_pos α_pos _) (pow_pos one_sub_α_pos _)
    have hposR : 0 < ((jstar : ℝ) / (n : ℝ)) ^ jstar * (((n - jstar : ℕ) : ℝ) / (n : ℝ)) ^ (n - jstar) :=
      mul_pos (pow_pos (div_pos hjR_pos hnR_pos) _) (pow_pos (div_pos hnmjR_pos hnR_pos) _)
    rw [← Real.log_le_log_iff hposL hposR]
    rw [Real.log_mul (pow_pos α_pos _).ne' (pow_pos one_sub_α_pos _).ne',
        Real.log_mul (pow_pos (div_pos hjR_pos hnR_pos) _).ne' (pow_pos (div_pos hnmjR_pos hnR_pos) _).ne',
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    rw [Real.log_div α_pos.ne' (div_pos hjR_pos hnR_pos).ne',
        Real.log_div one_sub_α_pos.ne' (div_pos hnmjR_pos hnR_pos).ne'] at hlog_ineq
    linarith
  -- Apply Robbins's bounds to `n!`, `j*!`, `(n - j*)!`
  have hr_n := (robbins_factorial_bounds n (by omega)).2
  have hr_j := (robbins_factorial_bounds jstar hjstar_pos).1
  have hr_nj := (robbins_factorial_bounds (n - jstar) hnmj_pos).1
  have hexp_cancel :
      Real.exp (1 / (12 * (n : ℝ))) <
        Real.exp (1 / (12 * (jstar : ℝ) + 1)) * Real.exp (1 / (12 * ((n - jstar : ℕ) : ℝ) + 1)) := by
    rw [← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    have hlt1 : 12 * (jstar : ℝ) + 1 < 12 * (n : ℝ) := by
      have : jstar + 1 ≤ n := by omega
      have : (jstar : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have h1 : 1 / (12 * (n : ℝ)) < 1 / (12 * (jstar : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) hlt1
    have h2 : 0 < 1 / (12 * ((n - jstar : ℕ) : ℝ) + 1) := by positivity
    linarith
  have hchoose_eq : (Nat.choose n jstar : ℝ) =
      (n.factorial : ℝ) / ((jstar.factorial : ℝ) * ((n - jstar).factorial : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hjstar_lt.le
    have hR : ((Nat.choose n jstar * jstar.factorial * (n - jstar).factorial : ℕ) : ℝ) =
        (n.factorial : ℝ) := congrArg Nat.cast hnat
    push_cast at hR
    have hd1 : (jstar.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd2 : ((n - jstar).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hd1, hd2]
    linarith
  -- Combine Robbins + weighted AM-GM to cancel `(n/e)^n` and `j*^{j*} (n-j*)^{n-j*}`
  have hpmf_bound : binomPMF n jstar ≤
      1 / Real.sqrt (2 * Real.pi * ((jstar : ℝ) * ((n - jstar : ℕ) : ℝ) / (n : ℝ))) := by
    unfold binomPMF
    rw [mul_assoc]
    have h1 : (Nat.choose n jstar : ℝ) * (α ^ jstar * (1 - α) ^ (n - jstar)) ≤
        (Nat.choose n jstar : ℝ) *
          (((jstar : ℝ) / (n : ℝ)) ^ jstar * (((n - jstar : ℕ) : ℝ) / (n : ℝ)) ^ (n - jstar)) :=
      mul_le_mul_of_nonneg_left hamgm (Nat.cast_nonneg _)
    refine le_trans h1 ?_
    rw [hchoose_eq]
    have hd_pos : 0 < (jstar.factorial : ℝ) * ((n - jstar).factorial : ℝ) := by positivity
    have hfac_lt : (n.factorial : ℝ) / ((jstar.factorial : ℝ) * ((n - jstar).factorial : ℝ)) <
        (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ)))) /
        ((Real.sqrt (2 * Real.pi * (jstar : ℝ)) * ((jstar : ℝ) / Real.exp 1) ^ jstar *
            Real.exp (1 / (12 * (jstar : ℝ) + 1))) *
         (Real.sqrt (2 * Real.pi * ((n - jstar : ℕ) : ℝ)) * (((n - jstar : ℕ) : ℝ) / Real.exp 1) ^ (n - jstar) *
            Real.exp (1 / (12 * ((n - jstar : ℕ) : ℝ) + 1)))) := by
      have hden_lt := mul_lt_mul'' hr_j hr_nj (by positivity) (by positivity)
      exact div_lt_div₀ hr_n hden_lt.le (by positivity) (by positivity)
    have hpow_n : ((n : ℝ) / Real.exp 1) ^ n =
        ((n : ℝ) / Real.exp 1) ^ jstar * ((n : ℝ) / Real.exp 1) ^ (n - jstar) := by
      rw [← pow_add, Nat.add_sub_of_le hjstar_lt.le]
    have hpow_alg :
        (((n : ℝ) / Real.exp 1) ^ n /
          (((jstar : ℝ) / Real.exp 1) ^ jstar * (((n - jstar : ℕ) : ℝ) / Real.exp 1) ^ (n - jstar))) *
        (((jstar : ℝ) / (n : ℝ)) ^ jstar * (((n - jstar : ℕ) : ℝ) / (n : ℝ)) ^ (n - jstar)) = 1 := by
      rw [hpow_n, div_pow, div_pow, div_pow, div_pow, div_pow, div_pow]
      have hne1 : ((jstar : ℝ) ^ jstar) ≠ 0 := by positivity
      have hne2 : (((n - jstar : ℕ) : ℝ) ^ (n - jstar)) ≠ 0 := by positivity
      have hne3 : ((n : ℝ) ^ jstar) ≠ 0 := by positivity
      have hne4 : ((n : ℝ) ^ (n - jstar)) ≠ 0 := by positivity
      have hne5 : (Real.exp 1 ^ jstar) ≠ 0 := by positivity
      have hne6 : (Real.exp 1 ^ (n - jstar)) ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3, hne4, hne5, hne6]
    have hsqrt_alg :
        Real.sqrt (2 * Real.pi * (n : ℝ)) /
          (Real.sqrt (2 * Real.pi * (jstar : ℝ)) * Real.sqrt (2 * Real.pi * ((n - jstar : ℕ) : ℝ))) =
        1 / Real.sqrt (2 * Real.pi * ((jstar : ℝ) * ((n - jstar : ℕ) : ℝ) / (n : ℝ))) := by
      have hsq_pos1 : 0 < Real.sqrt (2 * Real.pi * (jstar : ℝ)) := by positivity
      have hsq_pos2 : 0 < Real.sqrt (2 * Real.pi * ((n - jstar : ℕ) : ℝ)) := by positivity
      have hsq_pos3 : 0 < Real.sqrt (2 * Real.pi * ((jstar : ℝ) * ((n - jstar : ℕ) : ℝ) / (n : ℝ))) := by positivity
      rw [div_eq_div_iff (mul_pos hsq_pos1 hsq_pos2).ne' hsq_pos3.ne', one_mul]
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hnR_pos.ne']
      ring
    have hexp_ratio :
        Real.exp (1 / (12 * (n : ℝ))) /
          (Real.exp (1 / (12 * (jstar : ℝ) + 1)) * Real.exp (1 / (12 * ((n - jstar : ℕ) : ℝ) + 1))) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hexp_cancel.le
    have hmul_pos : 0 < ((jstar : ℝ) / (n : ℝ)) ^ jstar * (((n - jstar : ℕ) : ℝ) / (n : ℝ)) ^ (n - jstar) := by
      positivity
    have hstep := (mul_lt_mul_of_pos_right hfac_lt hmul_pos).le
    have hrearr :
        ((Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ)))) /
          ((Real.sqrt (2 * Real.pi * (jstar : ℝ)) * ((jstar : ℝ) / Real.exp 1) ^ jstar *
              Real.exp (1 / (12 * (jstar : ℝ) + 1))) *
           (Real.sqrt (2 * Real.pi * ((n - jstar : ℕ) : ℝ)) * (((n - jstar : ℕ) : ℝ) / Real.exp 1) ^ (n - jstar) *
              Real.exp (1 / (12 * ((n - jstar : ℕ) : ℝ) + 1))))) *
        (((jstar : ℝ) / (n : ℝ)) ^ jstar * (((n - jstar : ℕ) : ℝ) / (n : ℝ)) ^ (n - jstar)) =
        (Real.sqrt (2 * Real.pi * (n : ℝ)) /
          (Real.sqrt (2 * Real.pi * (jstar : ℝ)) * Real.sqrt (2 * Real.pi * ((n - jstar : ℕ) : ℝ)))) *
        ((((n : ℝ) / Real.exp 1) ^ n /
          (((jstar : ℝ) / Real.exp 1) ^ jstar * (((n - jstar : ℕ) : ℝ) / Real.exp 1) ^ (n - jstar))) *
         (((jstar : ℝ) / (n : ℝ)) ^ jstar * (((n - jstar : ℕ) : ℝ) / (n : ℝ)) ^ (n - jstar))) *
        (Real.exp (1 / (12 * (n : ℝ))) /
          (Real.exp (1 / (12 * (jstar : ℝ) + 1)) * Real.exp (1 / (12 * ((n - jstar : ℕ) : ℝ) + 1)))) := by
      ring
    rw [hrearr, hpow_alg, mul_one, hsqrt_alg] at hstep
    exact le_trans hstep (mul_le_of_le_one_right (by positivity) hexp_ratio)
  -- Lower bound `j*(n - j*)/n^2` via concave quadratic on `[nα - (1-α), nα + α]`
  refine le_trans hpmf_bound ?_
  have hquad : (23202137 / 10 ^ 8 : ℝ) ≤
      (jstar : ℝ) * ((n - jstar : ℕ) : ℝ) / ((n : ℝ) ^ 2) := by
    rw [hnmj_cast, le_div_iff₀ (by positivity)]
    have hquad_ge : ((n : ℝ) * α + α) * ((n : ℝ) - ((n : ℝ) * α + α)) ≤
        (jstar : ℝ) * ((n : ℝ) - (jstar : ℝ)) := by
      have hfac : (jstar : ℝ) * ((n : ℝ) - (jstar : ℝ)) -
          ((n : ℝ) * α + α) * ((n : ℝ) - ((n : ℝ) * α + α)) =
          (((n : ℝ) * α + α) - (jstar : ℝ)) * ((jstar : ℝ) + ((n : ℝ) * α + α) - (n : ℝ)) := by ring
      have hf1 : 0 ≤ ((n : ℝ) * α + α) - (jstar : ℝ) := by linarith only [hjstar_hi]
      have hf2 : 0 ≤ (jstar : ℝ) + ((n : ℝ) * α + α) - (n : ℝ) := by
        nlinarith only [hjstar_lo, hα.1, hnR]
      linarith only [hfac, mul_nonneg hf1 hf2]
    have hright : (23202137 / 10 ^ 8 : ℝ) * (n : ℝ) ^ 2 ≤
        ((n : ℝ) * α + α) * ((n : ℝ) - ((n : ℝ) * α + α)) := by
      have hexp : ((n : ℝ) * α + α) * ((n : ℝ) - ((n : ℝ) * α + α)) =
          (n : ℝ) ^ 2 * (α * (1 - α)) - (n : ℝ) * (α * (2 * α - 1)) - α ^ 2 := by ring
      rw [hexp]
      have hpos1 : 0 ≤ α * (2 * α - 1) := by nlinarith only [hα.1]
      have h200_1 : (n : ℝ) * (α * (2 * α - 1)) ≤ (n : ℝ) ^ 2 * (α * (2 * α - 1) / 200) := by
        have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 / 200 := by nlinarith only [hnR]
        have hm := mul_le_mul_of_nonneg_right h1 hpos1
        linarith only [hm]
      have h200_2 : α ^ 2 ≤ (n : ℝ) ^ 2 * (α ^ 2 / 40000) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 / 40000 := by nlinarith only [hnR]
        have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg α)
        linarith only [hm]
      have hcoeff : (23202137 / 10 ^ 8 : ℝ) ≤
          α * (1 - α) - α * (2 * α - 1) / 200 - α ^ 2 / 40000 := by
        nlinarith only [hα.1, hα.2]
      nlinarith only [h200_1, h200_2, hcoeff, sq_nonneg (n : ℝ)]
    linarith only [hquad_ge, hright]
  -- Compare `1 / √(2π * j*(n-j*)/n)` with `C_loc / √n`
  have hpi := Real.pi_gt_d6
  have hnum_cmp : 1 / C_loc ^ 2 ≤ 2 * Real.pi * (23202137 / 10 ^ 8 : ℝ) := by
    unfold C_loc
    linarith only [hpi]
  have hden_cmp : (n : ℝ) / C_loc ^ 2 ≤
      2 * Real.pi * ((jstar : ℝ) * ((n - jstar : ℕ) : ℝ) / (n : ℝ)) := by
    have h1 : 2 * Real.pi * (23202137 / 10 ^ 8 : ℝ) * (n : ℝ) ≤
        2 * Real.pi * ((jstar : ℝ) * ((n - jstar : ℕ) : ℝ) / ((n : ℝ) ^ 2)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquad (by positivity)) hnR_pos.le
    have h2 : 2 * Real.pi * ((jstar : ℝ) * ((n - jstar : ℕ) : ℝ) / ((n : ℝ) ^ 2)) * (n : ℝ) =
        2 * Real.pi * ((jstar : ℝ) * ((n - jstar : ℕ) : ℝ) / (n : ℝ)) := by
      field_simp [hnR_pos.ne']; ring
    rw [h2] at h1
    have h3 : (n : ℝ) / C_loc ^ 2 = (1 / C_loc ^ 2) * (n : ℝ) := by ring
    rw [h3]
    exact le_trans (mul_le_mul_of_nonneg_right hnum_cmp hnR_pos.le) h1
  have hsqrt_cmp : Real.sqrt (n : ℝ) / C_loc ≤
      Real.sqrt (2 * Real.pi * ((jstar : ℝ) * ((n - jstar : ℕ) : ℝ) / (n : ℝ))) := by
    have hCloc_pos : (0 : ℝ) < C_loc := by unfold C_loc; norm_num
    calc
      Real.sqrt (n : ℝ) / C_loc = Real.sqrt ((n : ℝ) / C_loc ^ 2) := by
        rw [Real.sqrt_div hnR_pos.le, Real.sqrt_sq hCloc_pos.le]
      _ ≤ Real.sqrt (2 * Real.pi * ((jstar : ℝ) * ((n - jstar : ℕ) : ℝ) / (n : ℝ))) :=
        Real.sqrt_le_sqrt hden_cmp
  have hCloc_pos : (0 : ℝ) < C_loc := by unfold C_loc; norm_num
  calc
    1 / Real.sqrt (2 * Real.pi * ((jstar : ℝ) * ((n - jstar : ℕ) : ℝ) / (n : ℝ)))
        ≤ 1 / (Real.sqrt (n : ℝ) / C_loc) :=
          one_div_le_one_div_of_le (div_pos (Real.sqrt_pos.mpr hnR_pos) hCloc_pos) hsqrt_cmp
    _ = C_loc / Real.sqrt (n : ℝ) := by rw [one_div_div]

/-! ### Kernel-Verified O(n) Scalar Mode Certificate for `1 ≤ n < 200` (Zero `native_decide`) -/

private def binomQ : ℕ := 10 ^ 6
private def binomS : ℕ := 2 ^ 32
private def binomA : ℕ := 630930
private def binomB : ℕ := 369071

/-- Exact integer mode index `j*(n) = ⌊(n + 1) α⌋` for `0 ≤ n < 200`. -/
private def jMode (n : ℕ) : ℕ := ((n + 1) * 630929753) / 10 ^ 9

/-- One O(1) scalar upper-bound step along the mode path `n → n + 1`. -/
private def modeStep (n u : ℕ) : ℕ :=
  let j := jMode n
  if jMode (n + 1) = j + 1 then
    let den := (j + 1) * binomQ
    (u * (n + 1) * binomA + den - 1) / den
  else
    let den := (n + 1 - j) * binomQ
    (u * (n + 1) * binomB + den - 1) / den

private def modeVal : ℕ → ℕ
  | 0 => binomS
  | n + 1 => modeStep n (modeVal n)

private def checkModeRange (n rem u : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    let j := jMode n
    let j' := jMode (n + 1)
    let u' := modeStep n u
    decide (((n + 1) * 630929753) / 10 ^ 9 = ((n + 1) * 630929754) / 10 ^ 9) &&
    decide (((n + 2) * 630929753) / 10 ^ 9 = ((n + 2) * 630929754) / 10 ^ 9) &&
    decide (j' = j ∨ j' = j + 1) &&
    decide (j ≤ n) &&
    decide (u' * u' * (n + 1) * (10 ^ 12) ≤ 828221 * 828221 * binomS * binomS) &&
    checkModeRange (n + 1) rem' u'

private theorem checkModeRange_sound (n rem : ℕ)
    (hok : checkModeRange n rem (modeVal n) = true) :
    ∀ k, n < k → k ≤ n + rem →
      ((k + 1) * 630929753) / 10 ^ 9 = ((k + 1) * 630929754) / 10 ^ 9 ∧
      (jMode k = jMode (k - 1) ∨ jMode k = jMode (k - 1) + 1) ∧
      jMode (k - 1) ≤ k - 1 ∧
      (modeVal k) ^ 2 * k * (10 ^ 12) ≤ 828221 ^ 2 * binomS ^ 2 := by
  induction rem generalizing n with
  | zero => intro k h1 h2; omega
  | succ rem' ih =>
    simp only [checkModeRange, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨_, hmode⟩, hstep⟩, hjle⟩, hcap⟩, hrest⟩
    intro k hk1 hk2
    by_cases hkn : k = n + 1
    · subst hkn
      refine ⟨hmode, by simpa using hstep, by simpa using hjle, ?_⟩
      change modeVal (n + 1) * modeVal (n + 1) * (n + 1) * 10 ^ 12 ≤ _ at hcap
      simpa [sq, mul_assoc] using hcap
    · exact ih (n + 1) hrest k (by omega) (by omega)

/-- 199-step O(n) kernel verification of `1 ≤ n ≤ 199` (zero `native_decide`). -/
private theorem checkModeBase_all :
    ∀ k, 1 ≤ k → k < 200 →
      ((k + 1) * 630929753) / 10 ^ 9 = ((k + 1) * 630929754) / 10 ^ 9 ∧
      (jMode k = jMode (k - 1) ∨ jMode k = jMode (k - 1) + 1) ∧
      jMode (k - 1) ≤ k - 1 ∧
      (modeVal k) ^ 2 * k * (10 ^ 12) ≤ 828221 ^ 2 * binomS ^ 2 := by
  have h : checkModeRange 0 199 (modeVal 0) = true := by decide
  intro k hk1 hk2
  exact checkModeRange_sound 0 199 h k (by omega) (by omega)

private theorem jMode_eq_floor (n : ℕ)
    (heq : ((n + 1) * 630929753) / 10 ^ 9 = ((n + 1) * 630929754) / 10 ^ 9) :
    Nat.floor (((n : ℝ) + 1) * α) = jMode n := by
  have hα := α_bounds
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlo : ((jMode n : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * α := by
    have hnat : jMode n * 10 ^ 9 ≤ (n + 1) * 630929753 := Nat.div_mul_le_self _ _
    have hR : (jMode n : ℝ) * 10 ^ 9 ≤ ((n : ℝ) + 1) * 630929753 := by exact_mod_cast hnat
    have hm := mul_lt_mul_of_pos_left hα.1 hn1
    linarith only [hR, hm]
  have hhi : ((n : ℝ) + 1) * α < ((jMode n : ℕ) : ℝ) + 1 := by
    have hnat : (n + 1) * 630929754 < (jMode n + 1) * 10 ^ 9 := by
      unfold jMode; rw [heq]
      have := Nat.lt_div_mul_add (a := (n + 1) * 630929754) (by decide : 0 < 10 ^ 9)
      linarith
    have hR : ((n : ℝ) + 1) * 630929754 < ((jMode n : ℝ) + 1) * 10 ^ 9 := by exact_mod_cast hnat
    have hm := mul_lt_mul_of_pos_left hα.2 hn1
    linarith only [hR, hm]
  exact (Nat.floor_eq_iff (mul_nonneg hn1.le α_pos.le)).mpr ⟨hlo, hhi⟩

private theorem binomPMF_succ_same (n j : ℕ) (hj : j ≤ n) :
    binomPMF (n + 1) j = binomPMF n j * (((n : ℝ) + 1) / ((n + 1 - j : ℕ) : ℝ)) * (1 - α) := by
  unfold binomPMF
  have h1 := Nat.succ_mul_choose_eq n j
  have h2 := Nat.choose_succ_right_eq (n + 1) j
  have hch_nat : Nat.choose (n + 1) j * (n + 1 - j) = (n + 1) * Nat.choose n j :=
    h2.symm.trans h1.symm
  have hchR : (Nat.choose (n + 1) j : ℝ) * ((n + 1 - j : ℕ) : ℝ) =
      ((n : ℝ) + 1) * (Nat.choose n j : ℝ) := by exact_mod_cast hch_nat
  have hden : ((n + 1 - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n + 1 - j ≠ 0)
  have hch_div : (Nat.choose (n + 1) j : ℝ) =
      (Nat.choose n j : ℝ) * (((n : ℝ) + 1) / ((n + 1 - j : ℕ) : ℝ)) := by
    field_simp [hden]; linarith only [hchR]
  have hsub : n + 1 - j = (n - j) + 1 := by omega
  rw [hch_div, hsub, pow_succ]; ring

private theorem binomPMF_succ_succ (n j : ℕ) (hj : j ≤ n) :
    binomPMF (n + 1) (j + 1) = binomPMF n j * (((n : ℝ) + 1) / ((j : ℝ) + 1)) * α := by
  unfold binomPMF
  have h1 := Nat.succ_mul_choose_eq n j
  have hchR : ((n : ℝ) + 1) * (Nat.choose n j : ℝ) =
      (Nat.choose (n + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) := by exact_mod_cast h1
  have hden : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hch_div : (Nat.choose (n + 1) (j + 1) : ℝ) =
      (Nat.choose n j : ℝ) * (((n : ℝ) + 1) / ((j : ℝ) + 1)) := by
    field_simp [hden]; linarith only [hchR]
  have hsub : n + 1 - (j + 1) = n - j := by omega
  rw [hch_div, hsub, pow_succ]; ring

private theorem binomPMF_mode_le_modeVal (n : ℕ) (hn : n < 200) :
    binomPMF n (jMode n) ≤ (modeVal n : ℝ) / (binomS : ℝ) := by
  have hSpos : (0 : ℝ) < (binomS : ℝ) := by unfold binomS; positivity
  have hQpos : (0 : ℝ) < (binomQ : ℝ) := by unfold binomQ; positivity
  have hα_le : α ≤ (binomA : ℝ) / (binomQ : ℝ) := by
    unfold binomA binomQ; linarith only [α_bounds.2]
  have homa_le : 1 - α ≤ (binomB : ℝ) / (binomQ : ℝ) := by
    unfold binomB binomQ; linarith only [one_sub_α_bounds.2]
  have hceil : ∀ a d : ℕ, 0 < d → (a : ℝ) / (d : ℝ) ≤ (((a + d - 1) / d : ℕ) : ℝ) := by
    intro a d hd
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [div_le_iff₀ hdR]
    have hnat : a ≤ ((a + d - 1) / d) * d := by
      have hdiv := Nat.div_add_mod (a + d - 1) d
      have hmod := Nat.mod_lt (a + d - 1) hd
      rw [mul_comm] at hdiv; omega
    exact_mod_cast hnat
  induction n with
  | zero =>
    have hj0 : jMode 0 = 0 := by decide
    rw [hj0]; simp [binomPMF, modeVal, hSpos.ne']
  | succ n ih =>
    have hchk := checkModeBase_all (n + 1) (by omega) hn
    have hstep_cases : jMode (n + 1) = jMode n ∨ jMode (n + 1) = jMode n + 1 := by simpa using hchk.2.1
    have hjle : jMode n ≤ n := by simpa using hchk.2.2.1
    have hprev := ih (by omega)
    have hpmf_nn : 0 ≤ binomPMF n (jMode n) := by
      unfold binomPMF; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg α_pos.le _))
        (pow_nonneg one_sub_α_pos.le _)
    change binomPMF (n + 1) (jMode (n + 1)) ≤ (modeStep n (modeVal n) : ℝ) / (binomS : ℝ)
    unfold modeStep
    dsimp only
    by_cases hinc : jMode (n + 1) = jMode n + 1
    · rw [if_pos hinc, hinc, binomPMF_succ_succ n (jMode n) hjle]
      have hden_pos : 0 < (jMode n + 1) * binomQ := Nat.mul_pos (Nat.succ_pos _) (by decide)
      have hstep := hceil (modeVal n * (n + 1) * binomA) ((jMode n + 1) * binomQ) hden_pos
      push_cast at hstep
      have hfac_nn : 0 ≤ ((n : ℝ) + 1) / ((jMode n : ℝ) + 1) :=
        div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
          (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      have hm := mul_le_mul_of_nonneg_right hprev hfac_nn
      have hmul1 : binomPMF n (jMode n) * (((n : ℝ) + 1) / ((jMode n : ℝ) + 1)) * α ≤
          ((modeVal n : ℝ) / (binomS : ℝ)) * (((n : ℝ) + 1) / ((jMode n : ℝ) + 1)) *
            ((binomA : ℝ) / (binomQ : ℝ)) :=
        mul_le_mul hm hα_le α_pos.le (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hSpos.le) hfac_nn)
      refine le_trans hmul1 ?_
      have hdiv := div_le_div_of_nonneg_right hstep hSpos.le
      have heq : (modeVal n : ℝ) / (binomS : ℝ) * (((n : ℝ) + 1) / ((jMode n : ℝ) + 1)) * ((binomA : ℝ) / (binomQ : ℝ)) =
          ((modeVal n : ℝ) * ((n : ℝ) + 1) * (binomA : ℝ)) / (((jMode n : ℝ) + 1) * (binomQ : ℝ)) / (binomS : ℝ) := by
        rw [div_mul_div_comm, div_mul_div_comm, div_div]; congr 1; ring
      rw [heq]; exact hdiv
    · have hsame : jMode (n + 1) = jMode n := Or.resolve_right hstep_cases hinc
      rw [if_neg hinc, hsame, binomPMF_succ_same n (jMode n) hjle]
      have hden_pos : 0 < (n + 1 - jMode n) * binomQ := Nat.mul_pos (by omega) (by decide)
      have hstep := hceil (modeVal n * (n + 1) * binomB) ((n + 1 - jMode n) * binomQ) hden_pos
      push_cast at hstep
      have hfac_nn : 0 ≤ ((n : ℝ) + 1) / ((n + 1 - jMode n : ℕ) : ℝ) :=
        div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (Nat.cast_nonneg _)
      have hm := mul_le_mul_of_nonneg_right hprev hfac_nn
      have hmul1 : binomPMF n (jMode n) * (((n : ℝ) + 1) / ((n + 1 - jMode n : ℕ) : ℝ)) * (1 - α) ≤
          ((modeVal n : ℝ) / (binomS : ℝ)) * (((n : ℝ) + 1) / ((n + 1 - jMode n : ℕ) : ℝ)) *
            ((binomB : ℝ) / (binomQ : ℝ)) :=
        mul_le_mul hm homa_le one_sub_α_pos.le (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hSpos.le) hfac_nn)
      refine le_trans hmul1 ?_
      have hdiv := div_le_div_of_nonneg_right hstep hSpos.le
      have hcast_sub : ((n + 1 - jMode n : ℕ) : ℝ) = (n : ℝ) + 1 - (jMode n : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast_sub] at hdiv ⊢
      have heq : (modeVal n : ℝ) / (binomS : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 1 - (jMode n : ℝ))) * ((binomB : ℝ) / (binomQ : ℝ)) =
          ((modeVal n : ℝ) * ((n : ℝ) + 1) * (binomB : ℝ)) / (((n : ℝ) + 1 - (jMode n : ℝ)) * (binomQ : ℝ)) / (binomS : ℝ) := by
        rw [div_mul_div_comm, div_mul_div_comm, div_div]; congr 1; ring
      rw [heq]; exact hdiv

/-- Lemma 3.1 (`lem:cloc`): Uniform local binomial cap for ALL `n ≥ 1` and `0 ≤ j ≤ n`. -/
theorem local_binomial_cap (n j : ℕ) (hn : 1 ≤ n) (hj : j ≤ n) :
    binomPMF n j ≤ C_loc / Real.sqrt (n : ℝ) := by
  by_cases h200 : 200 ≤ n
  · exact local_binomial_cap_large n j h200 hj
  · have hlt : n < 200 := by omega
    have hchk := checkModeBase_all n hn hlt
    have hmode : binomPMF n j ≤ (modeVal n : ℝ) / (binomS : ℝ) := by
      have h1 := binomPMF_le_mode n j hj
      rw [jMode_eq_floor n hchk.1] at h1
      exact le_trans h1 (binomPMF_mode_le_modeVal n hlt)
    have hchkR : ((modeVal n : ℝ) ^ 2) * (n : ℝ) * (10 ^ 12 : ℝ) ≤
        (828221 : ℝ) ^ 2 * (binomS : ℝ) ^ 2 := by exact_mod_cast hchk.2.2.2
    have hSpos : (0 : ℝ) < (binomS : ℝ) := by unfold binomS; positivity
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsq_le : (((modeVal n : ℝ) / (binomS : ℝ)) ^ 2) ≤
        (C_loc / Real.sqrt (n : ℝ)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hnR_pos.le]
      unfold C_loc
      rw [div_le_div_iff₀ (by positivity) hnR_pos]
      have : ((828221 : ℝ) / 10 ^ 6) ^ 2 = (828221 : ℝ) ^ 2 / (10 ^ 12 : ℝ) := by norm_num
      rw [this, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 12)]
      nlinarith only [hchkR]
    have hle_rt : (modeVal n : ℝ) / (binomS : ℝ) ≤ C_loc / Real.sqrt (n : ℝ) := by
      have hCloc_pos : (0 : ℝ) < C_loc := by unfold C_loc; norm_num
      nlinarith only [hsq_le, sq_nonneg ((C_loc / Real.sqrt (n : ℝ)) - (modeVal n : ℝ) / (binomS : ℝ)),
        div_nonneg hCloc_pos.le (Real.sqrt_nonneg (n : ℝ)),
        div_nonneg (Nat.cast_nonneg (modeVal n)) hSpos.le]
    exact le_trans hmode hle_rt

end Paper2Formalization

