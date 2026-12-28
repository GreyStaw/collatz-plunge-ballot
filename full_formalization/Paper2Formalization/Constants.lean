import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Fundamental Constants, Certified Rational Brackets, and Profile Monotonicity

Formalizes all paper constants from Sections 1, 3, 4, 5, 6:
- `α = log_3 2`, `H2(p)`, `H2α = H2(α)`, `η = 1 - H2α`, `θ = α / (1 - α)`, `qθ = θ⁻¹`,
  `pL = α log_2 θ = log_3 θ`, `β_exact = 3/2 - pL / H2α`, `β_star = 0.9862`, `β_pure = 0.90`.
- Logarithmic profiles `φ(m)`, `ψ(u)`, `Ψ(Λ)`, and exact closed-form `Σ_rev`.
- Reusable exact Taylor-series bracketing lemmas for `Real.log` and `Real.exp`.
- Certified 9–10 digit rational brackets for every fundamental constant.
- Strict decrease of `ψ` on `(0, ∞)` and `φ` on `[0, ∞)`, strict increase of
  `F(Λ) = Λ^{H2α} Ψ(Λ)` on `(1, ∞)`, and exact exponential-tilt identities.
-/

namespace Paper2Formalization

open Real Finset

/-! ### Reusable certified Taylor-series bracketing engine for `Real.log` and `Real.exp` -/

/-- Exact Taylor bracket for `log((1+u)/(1-u))` via `Real.abs_log_sub_add_sum_range_le`. -/
theorem abs_log_div_sub_sum_le {u : ℝ} (hu : |u| < 1) (n : ℕ) :
    |Real.log ((1 + u) / (1 - u)) -
      ∑ i ∈ Finset.range n, (u ^ (i + 1) - (-u) ^ (i + 1)) / ((i : ℝ) + 1)| ≤
      2 * |u| ^ (n + 1) / (1 - |u|) := by
  have h1 : |u| < 1 := hu
  have h2 : |-u| < 1 := by rwa [abs_neg]
  have hp : 0 < 1 + u := by linarith [(abs_lt.mp hu).1]
  have hm : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have b1 := Real.abs_log_sub_add_sum_range_le h1 n
  have b2 := Real.abs_log_sub_add_sum_range_le h2 n
  rw [abs_neg, sub_neg_eq_add] at b2
  have hlog : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div hp.ne' hm.ne'
  have hdiff : Real.log ((1 + u) / (1 - u)) -
      ∑ i ∈ Finset.range n, (u ^ (i + 1) - (-u) ^ (i + 1)) / ((i : ℝ) + 1) =
      ((∑ i ∈ Finset.range n, (-u) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 + u)) -
      ((∑ i ∈ Finset.range n, u ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - u)) := by
    rw [hlog]
    have hsum_eq : ∑ i ∈ Finset.range n, (u ^ (i + 1) - (-u) ^ (i + 1)) / ((i : ℝ) + 1) =
        (∑ i ∈ Finset.range n, u ^ (i + 1) / ((i : ℝ) + 1)) -
        (∑ i ∈ Finset.range n, (-u) ^ (i + 1) / ((i : ℝ) + 1)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_eq]; ring
  rw [hdiff]
  calc
    |_ - _| ≤ |((∑ i ∈ Finset.range n, (-u) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 + u))| +
              |((∑ i ∈ Finset.range n, u ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - u))| :=
      abs_sub _ _
    _ ≤ |u| ^ (n + 1) / (1 - |u|) + |u| ^ (n + 1) / (1 - |u|) := add_le_add b2 b1
    _ = 2 * |u| ^ (n + 1) / (1 - |u|) := by ring

/-- Pure recursive rational helper: `∑_{k < m} 2 * u^{2k+1} / (2k+1)` in `ℚ`. -/
def oddLogSeriesQ (u : ℚ) : ℕ → ℚ
  | 0 => 0
  | m + 1 => oddLogSeriesQ u m + 2 * u ^ (2 * m + 1) / (2 * (m : ℚ) + 1)

theorem sum_even_odd_log_eq (u : ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), (u ^ (i + 1) - (-u) ^ (i + 1)) / ((i : ℝ) + 1) =
      ∑ k ∈ Finset.range m, 2 * u ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have heven : (-u) ^ (2 * m + 1 + 1) = u ^ (2 * m + 1 + 1) := by
      have : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
      exact this.neg_pow u
    have hodd : (-u) ^ (2 * m + 1) = -(u ^ (2 * m + 1)) := by
      have : Odd (2 * m + 1) := ⟨m, by omega⟩
      exact this.neg_pow u
    rw [heven, hodd]
    push_cast
    ring

theorem oddLogSeriesQ_cast (u : ℚ) (m : ℕ) :
    (oddLogSeriesQ u m : ℝ) =
      ∑ k ∈ Finset.range m, 2 * (u : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
  induction m with
  | zero => simp [oddLogSeriesQ]
  | succ m ih =>
    rw [oddLogSeriesQ, Finset.sum_range_succ, ← ih]
    push_cast; rfl

/-- Given `u : ℚ` with `0 ≤ u < 1` and `q = (1 + u) / (1 - u)`, bracket `Real.log (q : ℝ)`. -/
theorem log_rat_bracket_u (q u : ℚ) (hu0 : 0 ≤ u) (hu1 : u < 1) (hq : (1 + u) / (1 - u) = q)
    (m : ℕ) (lo hi : ℚ)
    (hlo : lo ≤ oddLogSeriesQ u m - 2 * u ^ (2 * m + 1) / (1 - u))
    (hhi : oddLogSeriesQ u m + 2 * u ^ (2 * m + 1) / (1 - u) ≤ hi) :
    (lo : ℝ) ≤ Real.log (q : ℝ) ∧ Real.log (q : ℝ) ≤ (hi : ℝ) := by
  have hu0R : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu0
  have hu1R : (u : ℝ) < 1 := by exact_mod_cast hu1
  have hu_abs : |(u : ℝ)| < 1 := by rwa [abs_of_nonneg hu0R]
  have hq_eq : ((1 : ℝ) + (u : ℝ)) / ((1 : ℝ) - (u : ℝ)) = (q : ℝ) := by exact_mod_cast hq
  have hmain := abs_log_div_sub_sum_le hu_abs (2 * m)
  rw [hq_eq, sum_even_odd_log_eq, ← oddLogSeriesQ_cast u m, abs_of_nonneg hu0R, abs_le] at hmain
  have hloR : (lo : ℝ) ≤ (oddLogSeriesQ u m : ℝ) -
      2 * (u : ℝ) ^ (2 * m + 1) / (1 - (u : ℝ)) := by
    have := Rat.cast_le (K := ℝ).mpr hlo
    push_cast at this; exact this
  have hhiR : (oddLogSeriesQ u m : ℝ) +
      2 * (u : ℝ) ^ (2 * m + 1) / (1 - (u : ℝ)) ≤ (hi : ℝ) := by
    have := Rat.cast_le (K := ℝ).mpr hhi
    push_cast at this; exact this
  exact ⟨by linarith [hmain.1], by linarith [hmain.2]⟩

/-- Pure recursive rational helper: `∑_{m < n} x^m / m!` in `ℚ`. -/
def expSeriesQ (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => expSeriesQ x n + x ^ n / (n.factorial : ℚ)

theorem expSeriesQ_cast (x : ℚ) (n : ℕ) :
    (expSeriesQ x n : ℝ) = ∑ m ∈ Finset.range n, (x : ℝ) ^ m / (m.factorial : ℝ) := by
  induction n with
  | zero => simp [expSeriesQ]
  | succ n ih =>
    rw [expSeriesQ, Finset.sum_range_succ, ← ih]
    push_cast; rfl

/-- Certified `Real.exp` bracket for rational `x` with `0 ≤ x ≤ 1`. -/
theorem exp_rat_bracket (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hn : 0 < n) (lo hi : ℚ)
    (hlo : lo ≤ expSeriesQ x n - x ^ n * ((n + 1 : ℚ) / ((n.factorial : ℚ) * (n : ℚ))))
    (hhi : expSeriesQ x n + x ^ n * ((n + 1 : ℚ) / ((n.factorial : ℚ) * (n : ℚ))) ≤ hi) :
    (lo : ℝ) ≤ Real.exp (x : ℝ) ∧ Real.exp (x : ℝ) ≤ (hi : ℝ) := by
  have hx0R : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
  have hx1R : (x : ℝ) ≤ 1 := by exact_mod_cast hx1
  have hxR : |(x : ℝ)| ≤ 1 := by rwa [abs_of_nonneg hx0R]
  have hmain := Real.exp_bound hxR hn
  rw [← expSeriesQ_cast x n, abs_of_nonneg hx0R, abs_le] at hmain
  have hloR : (lo : ℝ) ≤ (expSeriesQ x n : ℝ) -
      (x : ℝ) ^ n * (((n.succ : ℕ) : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) := by
    have := Rat.cast_le (K := ℝ).mpr hlo
    push_cast at this; simpa [Nat.cast_succ] using this
  have hhiR : (expSeriesQ x n : ℝ) +
      (x : ℝ) ^ n * (((n.succ : ℕ) : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) ≤ (hi : ℝ) := by
    have := Rat.cast_le (K := ℝ).mpr hhi
    push_cast at this; simpa [Nat.cast_succ] using this
  exact ⟨by linarith [hmain.1], by linarith [hmain.2]⟩

/-- Certified `Real.log` bracket for any real `x` bracketed by positive rationals `x_lo ≤ x ≤ x_hi`. -/
theorem log_real_bracket {x : ℝ} {x_lo x_hi : ℚ} (hpos : 0 < x_lo)
    (hx_lo : (x_lo : ℝ) ≤ x) (hx_hi : x ≤ (x_hi : ℝ))
    {lo hi : ℝ} (h1 : lo ≤ Real.log (x_lo : ℝ)) (h2 : Real.log (x_hi : ℝ) ≤ hi) :
    lo ≤ Real.log x ∧ Real.log x ≤ hi := by
  have hlo_pos : (0 : ℝ) < (x_lo : ℝ) := by exact_mod_cast hpos
  have hx_pos : 0 < x := lt_of_lt_of_le hlo_pos hx_lo
  exact ⟨le_trans h1 (Real.log_le_log hlo_pos hx_lo),
         le_trans (Real.log_le_log hx_pos hx_hi) h2⟩

/-- Certified `Real.exp` bracket for any real `x` bracketed by rationals `x_lo ≤ x ≤ x_hi`. -/
theorem exp_real_bracket {x : ℝ} {x_lo x_hi : ℚ}
    (hx_lo : (x_lo : ℝ) ≤ x) (hx_hi : x ≤ (x_hi : ℝ))
    {lo hi : ℝ} (h1 : lo ≤ Real.exp (x_lo : ℝ)) (h2 : Real.exp (x_hi : ℝ) ≤ hi) :
    lo ≤ Real.exp x ∧ Real.exp x ≤ hi :=
  ⟨le_trans h1 (Real.exp_le_exp.mpr hx_lo),
   le_trans (Real.exp_le_exp.mpr hx_hi) h2⟩

/-! ### Fundamental Paper Constants (Sections 1 & 3) -/

/-- `α := log_3 2 = log 2 / log 3`. -/
noncomputable def α : ℝ := Real.log 2 / Real.log 3

/-- Binary entropy `H_2(p) = -p log_2 p - (1 - p) log_2(1 - p)`. -/
noncomputable def H2 (p : ℝ) : ℝ :=
  -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)

/-- Entropy at `α`: `H_2(α) = 0.94995552718...`. -/
noncomputable def H2α : ℝ := H2 α

/-- Entropy drop `η := 1 - H_2(α) = 0.05004447281...`. -/
noncomputable def η : ℝ := 1 - H2α

/-- Exponential tilt parameter `θ := α / (1 - α) = 1.70951129135...`. -/
noncomputable def θ : ℝ := α / (1 - α)

/-- Inverse tilt parameter `q_θ := θ⁻¹ = (1 - α) / α`. -/
noncomputable def qθ : ℝ := θ⁻¹

/-- Ballot jump tilt exponent `p_L := α log_2 θ`. -/
noncomputable def pL : ℝ := α * Real.logb 2 θ

/-- Exact ballot negative-logarithm exponent `β_exact := 3/2 - p_L / H_2(α)`. -/
noncomputable def β_exact : ℝ := (3 : ℝ) / 2 - pL / H2α

/-- Certified negative-logarithm exponent `β_* := 9862 / 10000 = 0.9862`. -/
noncomputable def β_star : ℝ := (9862 : ℝ) / 10000

/-- Pure-power negative-logarithm exponent `β_pure := 9 / 10 = 0.90`. -/
noncomputable def β_pure : ℝ := (9 : ℝ) / 10

/-- Discrete shell profile `φ(m) := log_2(m + 4) / (m + 1)^{β_*}`. -/
noncomputable def φ (m : ℝ) : ℝ := Real.logb 2 (m + 4) / (m + 1) ^ β_star

/-- Continuous log profile `ψ(u) := log_2(u + 4) / u^{β_*}`. -/
noncomputable def ψ (u : ℝ) : ℝ := Real.logb 2 (u + 4) / u ^ β_star

/-- Cycle scale profile `Ψ(Λ) := ψ(log_2(Λ + 4))`. -/
noncomputable def Ψ (Λ : ℝ) : ℝ := ψ (Real.logb 2 (Λ + 4))

/-- Exact closed-form reversed-sum constant `Sigma_rev` from Proposition 3.3. -/
noncomputable def Sigma_rev : ℝ :=
  θ ^ (1 - α) / (Real.exp 1 * Real.log θ) +
  qθ / (1 - qθ) ^ 2 +
  (1 - α) * qθ / (1 - qθ)

/-! ### Certified High-Precision Rational Brackets -/

private theorem cast_two_mul_add_one (k : ℕ) :
    2 * (k : ℚ) + 1 = ((2 * k + 1 : ℕ) : ℚ) := by push_cast; rfl

private theorem term_bracket_nat (p q k d lo hi : ℕ) (hq : 0 < q) (hd : 0 < d)
    (h1 : lo * (d * q ^ k) ≤ 2 * p ^ k * 10 ^ 13)
    (h2 : 2 * p ^ k * 10 ^ 13 ≤ hi * (d * q ^ k)) :
    (lo : ℚ) / 10 ^ 13 ≤ 2 * ((p : ℚ) / (q : ℚ)) ^ k / (d : ℚ) ∧
    2 * ((p : ℚ) / (q : ℚ)) ^ k / (d : ℚ) ≤ (hi : ℚ) / 10 ^ 13 := by
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have hdpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hden : (0 : ℚ) < (d : ℚ) * (q : ℚ) ^ k := mul_pos hdpos (pow_pos hqpos k)
  have h10 : (0 : ℚ) < (10 ^ 13 : ℚ) := by positivity
  have hEq : 2 * ((p : ℚ) / (q : ℚ)) ^ k / (d : ℚ) =
      (2 * (p : ℚ) ^ k) / ((d : ℚ) * (q : ℚ) ^ k) := by
    rw [div_pow, ← mul_div_assoc, div_div, mul_comm ((q : ℚ) ^ k)]
  rw [hEq, div_le_div_iff₀ h10 hden, div_le_div_iff₀ hden h10]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem err_bracket_nat (p q k ehi : ℕ) (hk : 1 ≤ k) (hpq : p < q)
    (h : 2 * p ^ k * 10 ^ 13 ≤ ehi * ((q - p) * q ^ (k - 1))) :
    2 * ((p : ℚ) / (q : ℚ)) ^ k / (1 - (p : ℚ) / (q : ℚ)) ≤ (ehi : ℚ) / 10 ^ 13 := by
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  have hqp : (0 : ℚ) < ((q - p : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < q - p)
  have h1m : 1 - (p : ℚ) / (q : ℚ) = ((q - p : ℕ) : ℚ) / (q : ℚ) := by
    rw [Nat.cast_sub hpq.le, sub_div, div_self hqpos.ne']
  have hk_eq : k = (k - 1) + 1 := by omega
  have hEq : 2 * ((p : ℚ) / (q : ℚ)) ^ k / (1 - (p : ℚ) / (q : ℚ)) =
      (2 * (p : ℚ) ^ k) / (((q - p : ℕ) : ℚ) * (q : ℚ) ^ (k - 1)) := by
    rw [h1m, div_pow]
    have hpow : (q : ℚ) ^ k = (q : ℚ) ^ (k - 1) * (q : ℚ) := by
      conv_lhs => rw [hk_eq, pow_succ]
    rw [hpow]
    have hne1 : (q : ℚ) ^ (k - 1) ≠ 0 := (pow_pos hqpos _).ne'
    field_simp [hqpos.ne', hqp.ne', hne1]; ring
  rw [hEq, div_le_div_iff₀ (mul_pos hqp (pow_pos hqpos _)) (by positivity : (0 : ℚ) < 10 ^ 13)]
  exact_mod_cast h

private theorem oddLogSeriesQ_bracket_3 (u : ℚ) (lo hi l0 h0 l1 h1 l2 h2 ehi : ℕ)
    (b0 : (l0 : ℚ) / 10 ^ 13 ≤ 2 * u ^ 1 / (1 : ℕ) ∧ 2 * u ^ 1 / (1 : ℕ) ≤ (h0 : ℚ) / 10 ^ 13)
    (b1 : (l1 : ℚ) / 10 ^ 13 ≤ 2 * u ^ 3 / (3 : ℕ) ∧ 2 * u ^ 3 / (3 : ℕ) ≤ (h1 : ℚ) / 10 ^ 13)
    (b2 : (l2 : ℚ) / 10 ^ 13 ≤ 2 * u ^ 5 / (5 : ℕ) ∧ 2 * u ^ 5 / (5 : ℕ) ≤ (h2 : ℚ) / 10 ^ 13)
    (be : 2 * u ^ 7 / (1 - u) ≤ (ehi : ℚ) / 10 ^ 13)
    (hlo : lo + ehi ≤ l0 + l1 + l2) (hhi : h0 + h1 + h2 + ehi ≤ hi) :
    (lo : ℚ) / 10 ^ 13 ≤ oddLogSeriesQ u 3 - 2 * u ^ (2 * 3 + 1) / (1 - u) ∧
    oddLogSeriesQ u 3 + 2 * u ^ (2 * 3 + 1) / (1 - u) ≤ (hi : ℚ) / 10 ^ 13 := by
  have hstep : ∀ k, oddLogSeriesQ u (k + 1) =
      oddLogSeriesQ u k + 2 * u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℚ) := fun k => by
    change oddLogSeriesQ u k + 2 * u ^ (2 * k + 1) / (2 * (k : ℚ) + 1) = _
    rw [cast_two_mul_add_one]
  have heq : oddLogSeriesQ u 3 = 2 * u ^ 1 / (1 : ℕ) + 2 * u ^ 3 / (3 : ℕ) + 2 * u ^ 5 / (5 : ℕ) := by
    rw [hstep 2, hstep 1, hstep 0, show oddLogSeriesQ u 0 = 0 from rfl, zero_add]
  have hsum_lo : ((l0 + l1 + l2 : ℕ) : ℚ) / 10 ^ 13 ≤ oddLogSeriesQ u 3 := by
    push_cast; rw [heq, add_div, add_div]; exact add_le_add (add_le_add b0.1 b1.1) b2.1
  have hsum_hi : oddLogSeriesQ u 3 ≤ ((h0 + h1 + h2 : ℕ) : ℚ) / 10 ^ 13 := by
    push_cast; rw [heq, add_div, add_div]; exact add_le_add (add_le_add b0.2 b1.2) b2.2
  rw [show (2 * 3 + 1 : ℕ) = 7 from rfl]
  have hloQ : (lo : ℚ) / 10 ^ 13 ≤ ((l0 + l1 + l2 : ℕ) : ℚ) / 10 ^ 13 - (ehi : ℚ) / 10 ^ 13 := by
    rw [← sub_div, le_div_iff₀ (by positivity : (0 : ℚ) < 10 ^ 13), div_mul_cancel₀ _ (by positivity)]
    have : (lo : ℚ) + (ehi : ℚ) ≤ ((l0 + l1 + l2 : ℕ) : ℚ) := by exact_mod_cast hlo
    linarith only [this]
  have hhiQ : ((h0 + h1 + h2 : ℕ) : ℚ) / 10 ^ 13 + (ehi : ℚ) / 10 ^ 13 ≤ (hi : ℚ) / 10 ^ 13 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) (by positivity)
  exact ⟨le_trans hloQ (sub_le_sub hsum_lo be), le_trans (add_le_add hsum_hi be) hhiQ⟩

private theorem oddLogSeriesQ_bracket_5 (u : ℚ) (lo hi l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 ehi : ℕ)
    (b0 : (l0 : ℚ) / 10 ^ 13 ≤ 2 * u ^ 1 / (1 : ℕ) ∧ 2 * u ^ 1 / (1 : ℕ) ≤ (h0 : ℚ) / 10 ^ 13)
    (b1 : (l1 : ℚ) / 10 ^ 13 ≤ 2 * u ^ 3 / (3 : ℕ) ∧ 2 * u ^ 3 / (3 : ℕ) ≤ (h1 : ℚ) / 10 ^ 13)
    (b2 : (l2 : ℚ) / 10 ^ 13 ≤ 2 * u ^ 5 / (5 : ℕ) ∧ 2 * u ^ 5 / (5 : ℕ) ≤ (h2 : ℚ) / 10 ^ 13)
    (b3 : (l3 : ℚ) / 10 ^ 13 ≤ 2 * u ^ 7 / (7 : ℕ) ∧ 2 * u ^ 7 / (7 : ℕ) ≤ (h3 : ℚ) / 10 ^ 13)
    (b4 : (l4 : ℚ) / 10 ^ 13 ≤ 2 * u ^ 9 / (9 : ℕ) ∧ 2 * u ^ 9 / (9 : ℕ) ≤ (h4 : ℚ) / 10 ^ 13)
    (be : 2 * u ^ 11 / (1 - u) ≤ (ehi : ℚ) / 10 ^ 13)
    (hlo : lo + ehi ≤ l0 + l1 + l2 + l3 + l4) (hhi : h0 + h1 + h2 + h3 + h4 + ehi ≤ hi) :
    (lo : ℚ) / 10 ^ 13 ≤ oddLogSeriesQ u 5 - 2 * u ^ (2 * 5 + 1) / (1 - u) ∧
    oddLogSeriesQ u 5 + 2 * u ^ (2 * 5 + 1) / (1 - u) ≤ (hi : ℚ) / 10 ^ 13 := by
  have hstep : ∀ k, oddLogSeriesQ u (k + 1) =
      oddLogSeriesQ u k + 2 * u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℚ) := fun k => by
    change oddLogSeriesQ u k + 2 * u ^ (2 * k + 1) / (2 * (k : ℚ) + 1) = _
    rw [cast_two_mul_add_one]
  have heq : oddLogSeriesQ u 5 =
      2 * u ^ 1 / (1 : ℕ) + 2 * u ^ 3 / (3 : ℕ) + 2 * u ^ 5 / (5 : ℕ) +
      2 * u ^ 7 / (7 : ℕ) + 2 * u ^ 9 / (9 : ℕ) := by
    rw [hstep 4, hstep 3, hstep 2, hstep 1, hstep 0, show oddLogSeriesQ u 0 = 0 from rfl, zero_add]
  have hsum_lo : ((l0 + l1 + l2 + l3 + l4 : ℕ) : ℚ) / 10 ^ 13 ≤ oddLogSeriesQ u 5 := by
    push_cast; rw [heq, add_div, add_div, add_div, add_div]
    exact add_le_add (add_le_add (add_le_add (add_le_add b0.1 b1.1) b2.1) b3.1) b4.1
  have hsum_hi : oddLogSeriesQ u 5 ≤ ((h0 + h1 + h2 + h3 + h4 : ℕ) : ℚ) / 10 ^ 13 := by
    push_cast; rw [heq, add_div, add_div, add_div, add_div]
    exact add_le_add (add_le_add (add_le_add (add_le_add b0.2 b1.2) b2.2) b3.2) b4.2
  rw [show (2 * 5 + 1 : ℕ) = 11 from rfl]
  have hloQ : (lo : ℚ) / 10 ^ 13 ≤ ((l0 + l1 + l2 + l3 + l4 : ℕ) : ℚ) / 10 ^ 13 - (ehi : ℚ) / 10 ^ 13 := by
    rw [← sub_div, le_div_iff₀ (by positivity : (0 : ℚ) < 10 ^ 13), div_mul_cancel₀ _ (by positivity)]
    have : (lo : ℚ) + (ehi : ℚ) ≤ ((l0 + l1 + l2 + l3 + l4 : ℕ) : ℚ) := by exact_mod_cast hlo
    linarith only [this]
  have hhiQ : ((h0 + h1 + h2 + h3 + h4 : ℕ) : ℚ) / 10 ^ 13 + (ehi : ℚ) / 10 ^ 13 ≤ (hi : ℚ) / 10 ^ 13 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) (by positivity)
  exact ⟨le_trans hloQ (sub_le_sub hsum_lo be), le_trans (add_le_add hsum_hi be) hhiQ⟩

private theorem oddLogSeriesQ_bracket_6 (u : ℚ) (lo hi l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 ehi : ℕ)
    (b0 : (l0 : ℚ) / 10 ^ 13 ≤ 2 * u ^ 1 / (1 : ℕ) ∧ 2 * u ^ 1 / (1 : ℕ) ≤ (h0 : ℚ) / 10 ^ 13)
    (b1 : (l1 : ℚ) / 10 ^ 13 ≤ 2 * u ^ 3 / (3 : ℕ) ∧ 2 * u ^ 3 / (3 : ℕ) ≤ (h1 : ℚ) / 10 ^ 13)
    (b2 : (l2 : ℚ) / 10 ^ 13 ≤ 2 * u ^ 5 / (5 : ℕ) ∧ 2 * u ^ 5 / (5 : ℕ) ≤ (h2 : ℚ) / 10 ^ 13)
    (b3 : (l3 : ℚ) / 10 ^ 13 ≤ 2 * u ^ 7 / (7 : ℕ) ∧ 2 * u ^ 7 / (7 : ℕ) ≤ (h3 : ℚ) / 10 ^ 13)
    (b4 : (l4 : ℚ) / 10 ^ 13 ≤ 2 * u ^ 9 / (9 : ℕ) ∧ 2 * u ^ 9 / (9 : ℕ) ≤ (h4 : ℚ) / 10 ^ 13)
    (b5 : (l5 : ℚ) / 10 ^ 13 ≤ 2 * u ^ 11 / (11 : ℕ) ∧ 2 * u ^ 11 / (11 : ℕ) ≤ (h5 : ℚ) / 10 ^ 13)
    (be : 2 * u ^ 13 / (1 - u) ≤ (ehi : ℚ) / 10 ^ 13)
    (hlo : lo + ehi ≤ l0 + l1 + l2 + l3 + l4 + l5) (hhi : h0 + h1 + h2 + h3 + h4 + h5 + ehi ≤ hi) :
    (lo : ℚ) / 10 ^ 13 ≤ oddLogSeriesQ u 6 - 2 * u ^ (2 * 6 + 1) / (1 - u) ∧
    oddLogSeriesQ u 6 + 2 * u ^ (2 * 6 + 1) / (1 - u) ≤ (hi : ℚ) / 10 ^ 13 := by
  have hstep : ∀ k, oddLogSeriesQ u (k + 1) =
      oddLogSeriesQ u k + 2 * u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℚ) := fun k => by
    change oddLogSeriesQ u k + 2 * u ^ (2 * k + 1) / (2 * (k : ℚ) + 1) = _
    rw [cast_two_mul_add_one]
  have heq : oddLogSeriesQ u 6 =
      2 * u ^ 1 / (1 : ℕ) + 2 * u ^ 3 / (3 : ℕ) + 2 * u ^ 5 / (5 : ℕ) +
      2 * u ^ 7 / (7 : ℕ) + 2 * u ^ 9 / (9 : ℕ) + 2 * u ^ 11 / (11 : ℕ) := by
    rw [hstep 5, hstep 4, hstep 3, hstep 2, hstep 1, hstep 0, show oddLogSeriesQ u 0 = 0 from rfl, zero_add]
  have hsum_lo : ((l0 + l1 + l2 + l3 + l4 + l5 : ℕ) : ℚ) / 10 ^ 13 ≤ oddLogSeriesQ u 6 := by
    push_cast; rw [heq, add_div, add_div, add_div, add_div, add_div]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b0.1 b1.1) b2.1) b3.1) b4.1) b5.1
  have hsum_hi : oddLogSeriesQ u 6 ≤ ((h0 + h1 + h2 + h3 + h4 + h5 : ℕ) : ℚ) / 10 ^ 13 := by
    push_cast; rw [heq, add_div, add_div, add_div, add_div, add_div]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b0.2 b1.2) b2.2) b3.2) b4.2) b5.2
  rw [show (2 * 6 + 1 : ℕ) = 13 from rfl]
  have hloQ : (lo : ℚ) / 10 ^ 13 ≤ ((l0 + l1 + l2 + l3 + l4 + l5 : ℕ) : ℚ) / 10 ^ 13 - (ehi : ℚ) / 10 ^ 13 := by
    rw [← sub_div, le_div_iff₀ (by positivity : (0 : ℚ) < 10 ^ 13), div_mul_cancel₀ _ (by positivity)]
    have : (lo : ℚ) + (ehi : ℚ) ≤ ((l0 + l1 + l2 + l3 + l4 + l5 : ℕ) : ℚ) := by exact_mod_cast hlo
    linarith only [this]
  have hhiQ : ((h0 + h1 + h2 + h3 + h4 + h5 : ℕ) : ℚ) / 10 ^ 13 + (ehi : ℚ) / 10 ^ 13 ≤ (hi : ℚ) / 10 ^ 13 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) (by positivity)
  exact ⟨le_trans hloQ (sub_le_sub hsum_lo be), le_trans (add_le_add hsum_hi be) hhiQ⟩

private theorem log_four_div_three_bounds :
    (2876820724257 / 10 ^ 13 : ℝ) ≤ Real.log (4 / 3 : ℝ) ∧
    Real.log (4 / 3 : ℝ) ≤ (2876820724745 / 10 ^ 13 : ℝ) := by
  have hb := oddLogSeriesQ_bracket_6 ((1 : ℕ) / (7 : ℕ)) 2876820724257 2876820724745
    2857142857142 2857142857143 19436345966 19436345967 237996073 237996074
    3469330 3469331 55068 55069 919 920 241
    (term_bracket_nat 1 7 1 1 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 7 3 3 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 7 5 5 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 7 7 7 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 7 9 9 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 7 11 11 _ _ (by decide) (by decide) (by decide) (by decide))
    (err_bracket_nat 1 7 13 241 (by decide) (by decide) (by decide))
    (by decide) (by decide)
  have h := log_rat_bracket_u (4 / 3) ((1 : ℕ) / (7 : ℕ)) (by norm_num) (by norm_num) (by norm_num) 6
    ((2876820724257 : ℕ) / 10 ^ 13) ((2876820724745 : ℕ) / 10 ^ 13) hb.1 hb.2
  push_cast at h; exact h

private theorem log_nine_div_eight_bounds :
    (1177830356560 / 10 ^ 13 : ℝ) ≤ Real.log (9 / 8 : ℝ) ∧
    Real.log (9 / 8 : ℝ) ≤ (1177830356567 / 10 ^ 13 : ℝ) := by
  have hb := oddLogSeriesQ_bracket_5 ((1 : ℕ) / (17 : ℕ)) 1177830356560 1177830356567
    1176470588235 1176470588236 1356944161 1356944162 2817185 2817186
    6962 6963 18 19 1
    (term_bracket_nat 1 17 1 1 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 17 3 3 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 17 5 5 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 17 7 7 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 17 9 9 _ _ (by decide) (by decide) (by decide) (by decide))
    (err_bracket_nat 1 17 11 1 (by decide) (by decide) (by decide))
    (by decide) (by decide)
  have h := log_rat_bracket_u (9 / 8) ((1 : ℕ) / (17 : ℕ)) (by norm_num) (by norm_num) (by norm_num) 5
    ((1177830356560 : ℕ) / 10 ^ 13) ((1177830356567 : ℕ) / 10 ^ 13) hb.1 hb.2
  push_cast at h; exact h

private theorem log_two_bounds_13 : (6931471805074 / 10 ^ 13 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (6931471806057 / 10 ^ 13 : ℝ) := by
  have h43 := log_four_div_three_bounds
  have h98 := log_nine_div_eight_bounds
  have h2eq : Real.log (2 : ℝ) =
      2 * Real.log (4 / 3 : ℝ) + Real.log (9 / 8 : ℝ) := by
    have hpow : 2 * Real.log (4 / 3 : ℝ) = Real.log ((4 / 3 : ℝ) ^ (2 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    rw [hpow, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h2eq]
  exact ⟨by linarith only [h43.1, h98.1], by linarith only [h43.2, h98.2]⟩

theorem log_two_bounds : (69314718048 / 10 ^ 11 : ℝ) < Real.log 2 ∧
    Real.log 2 < (69314718063 / 10 ^ 11 : ℝ) :=
  ⟨by linarith only [log_two_bounds_13.1], by linarith only [log_two_bounds_13.2]⟩

/-- Fast 2-term `Real.log (1 - x)` bracket for tiny `|x| < 1/10`:
`|-x - x^2/2 - log(1 - x)| ≤ |x|^3 / (1 - |x|)`. -/
theorem log_one_sub_tiny {x : ℝ} (hx : |x| < 1) :
    -(x + x ^ 2 / 2) - |x| ^ 3 / (1 - |x|) ≤ Real.log (1 - x) ∧
    Real.log (1 - x) ≤ -(x + x ^ 2 / 2) + |x| ^ 3 / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  have hsimp : x ^ (0 + 1) / ((0 : ℝ) + 1) + x ^ (1 + 1) / ((1 : ℝ) + 1) = x + x ^ 2 / 2 := by ring
  rw [show (1 : ℕ) + 1 = 2 by rfl, Nat.cast_one, Nat.cast_zero] at h
  rw [hsimp] at h
  rw [abs_le] at h
  constructor <;> linarith

/-- Fast 4-term `Real.exp y` bracket for tiny `|y| ≤ 1`:
`|exp y - (1 + y + y^2/2 + y^3/6)| ≤ |y|^4 * (5 / 96)`. -/
theorem exp_tiny {y : ℝ} (hy : |y| ≤ 1) :
    (1 + y + y ^ 2 / 2 + y ^ 3 / 6) - |y| ^ 4 * (5 / 96) ≤ Real.exp y ∧
    Real.exp y ≤ (1 + y + y ^ 2 / 2 + y ^ 3 / 6) + |y| ^ 4 * (5 / 96) := by
  have h := Real.exp_bound hy (by decide : 0 < 4)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have hf0 : ((0 : ℕ).factorial : ℝ) = 1 := by exact_mod_cast (rfl : Nat.factorial 0 = 1)
  have hf1 : ((1 : ℕ).factorial : ℝ) = 1 := by exact_mod_cast (rfl : Nat.factorial 1 = 1)
  have hf2 : ((2 : ℕ).factorial : ℝ) = 2 := by exact_mod_cast (rfl : Nat.factorial 2 = 2)
  have hf3 : ((3 : ℕ).factorial : ℝ) = 6 := by exact_mod_cast (rfl : Nat.factorial 3 = 6)
  have hf4 : ((4 : ℕ).factorial : ℝ) = 24 := by exact_mod_cast (rfl : Nat.factorial 4 = 24)
  rw [hf0, hf1, hf2, hf3, hf4] at h
  have hsum : y ^ 0 / 1 + y ^ 1 / 1 + y ^ 2 / 2 + y ^ 3 / 6 = 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by ring
  have herr : ((Nat.succ 4 : ℕ) : ℝ) / (24 * ((4 : ℕ) : ℝ)) = 5 / 96 := by norm_num
  rw [hsum, herr] at h
  rw [abs_le] at h
  constructor <;> linarith

theorem log_three_div_two_bounds :
    (4054651080817 / 10 ^ 13 : ℝ) ≤ Real.log (3 / 2 : ℝ) ∧
    Real.log (3 / 2 : ℝ) ≤ (4054651081312 / 10 ^ 13 : ℝ) := by
  have h43 := log_four_div_three_bounds
  have h98 := log_nine_div_eight_bounds
  have h32eq : Real.log (3 / 2 : ℝ) = Real.log (4 / 3 : ℝ) + Real.log (9 / 8 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h32eq]
  exact ⟨by linarith only [h43.1, h98.1], by linarith only [h43.2, h98.2]⟩

private theorem log_three_bounds_13 :
    (10986122885891 / 10 ^ 13 : ℝ) ≤ Real.log 3 ∧
    Real.log 3 ≤ (10986122887369 / 10 ^ 13 : ℝ) := by
  have h2 := log_two_bounds_13
  have h32 := log_three_div_two_bounds
  have h3eq : Real.log (3 : ℝ) = Real.log 2 + Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h3eq]
  exact ⟨by linarith only [h2.1, h32.1], by linarith only [h2.2, h32.2]⟩

theorem log_three_bounds :
    (10986122885 / 10 ^ 10 : ℝ) < Real.log 3 ∧
    Real.log 3 < (10986122888 / 10 ^ 10 : ℝ) :=
  ⟨by linarith only [log_three_bounds_13.1], by linarith only [log_three_bounds_13.2]⟩

private theorem α_bounds_10 :
    (6309297534 / 10 ^ 10 : ℝ) < α ∧ α < (6309297537 / 10 ^ 10 : ℝ) := by
  unfold α
  have h2 := log_two_bounds_13
  have h3 := log_three_bounds_13
  have h3pos : 0 < Real.log 3 := by linarith only [h3.1]
  constructor
  · rw [lt_div_iff₀ h3pos]; linarith only [h2.1, h3.2]
  · rw [div_lt_iff₀ h3pos]; linarith only [h2.2, h3.1]

theorem α_bounds :
    (630929753 / 10 ^ 9 : ℝ) < α ∧ α < (630929754 / 10 ^ 9 : ℝ) :=
  ⟨by linarith only [α_bounds_10.1], by linarith only [α_bounds_10.2]⟩

theorem α_pos : 0 < α := lt_trans (by norm_num) α_bounds.1
theorem α_lt_one : α < 1 := lt_trans α_bounds.2 (by norm_num)
theorem one_sub_α_pos : 0 < 1 - α := sub_pos.mpr α_lt_one

theorem one_sub_α_bounds :
    (369070246 / 10 ^ 9 : ℝ) < 1 - α ∧ 1 - α < (369070247 / 10 ^ 9 : ℝ) := by
  have := α_bounds
  constructor <;> linarith

theorem θ_bounds :
    (170951128 / 10 ^ 8 : ℝ) < θ ∧ θ < (170951130 / 10 ^ 8 : ℝ) := by
  unfold θ
  have h1 := α_bounds
  have h2 := one_sub_α_bounds
  have hpos := one_sub_α_pos
  constructor
  · rw [lt_div_iff₀ hpos]; linarith [h1.1, h2.2]
  · rw [div_lt_iff₀ hpos]; linarith [h1.2, h2.1]

theorem θ_gt_one : 1 < θ := lt_trans (by norm_num) θ_bounds.1
theorem θ_pos : 0 < θ := lt_trans zero_lt_one θ_gt_one

theorem qθ_eq : qθ = (1 - α) / α := by
  unfold qθ θ
  rw [inv_div]

private theorem qθ_bounds_9 :
    (584962500 / 10 ^ 9 : ℝ) < qθ ∧ qθ < (584962502 / 10 ^ 9 : ℝ) := by
  rw [qθ_eq]
  have h1 := α_bounds_10
  have hpos := α_pos
  constructor
  · rw [lt_div_iff₀ hpos]; linarith only [h1.2]
  · rw [div_lt_iff₀ hpos]; linarith only [h1.1]

theorem qθ_bounds :
    (58496249 / 10 ^ 8 : ℝ) < qθ ∧ qθ < (58496251 / 10 ^ 8 : ℝ) :=
  ⟨by linarith only [qθ_bounds_9.1], by linarith only [qθ_bounds_9.2]⟩

theorem qθ_pos : 0 < qθ := lt_trans (by norm_num) qθ_bounds.1
theorem qθ_lt_one : qθ < 1 := lt_trans qθ_bounds.2 (by norm_num)

private theorem log_five_div_four_bounds :
    (2231435513129 / 10 ^ 13 : ℝ) ≤ Real.log (5 / 4 : ℝ) ∧
    Real.log (5 / 4 : ℝ) ≤ (2231435513153 / 10 ^ 13 : ℝ) := by
  have hb := oddLogSeriesQ_bracket_6 ((1 : ℕ) / (9 : ℕ)) 2231435513129 2231435513153
    2222222222222 2222222222223 9144947416 9144947417 67740351 67740352
    597357 597358 5735 5736 57 58 9
    (term_bracket_nat 1 9 1 1 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 9 3 3 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 9 5 5 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 9 7 7 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 9 9 9 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 9 11 11 _ _ (by decide) (by decide) (by decide) (by decide))
    (err_bracket_nat 1 9 13 9 (by decide) (by decide) (by decide))
    (by decide) (by decide)
  have h := log_rat_bracket_u (5 / 4) ((1 : ℕ) / (9 : ℕ)) (by norm_num) (by norm_num) (by norm_num) 6
    ((2231435513129 : ℕ) / 10 ^ 13) ((2231435513153 : ℕ) / 10 ^ 13) hb.1 hb.2
  push_cast at h; exact h

private theorem log_101_div_100_bounds :
    (99503308530 / 10 ^ 13 : ℝ) ≤ Real.log (101 / 100 : ℝ) ∧
    Real.log (101 / 100 : ℝ) ≤ (99503308535 / 10 ^ 13 : ℝ) := by
  have hb := oddLogSeriesQ_bracket_3 ((1 : ℕ) / (201 : ℕ)) 99503308530 99503308535
    99502487562 99502487563 820957 820958 12 13 1
    (term_bracket_nat 1 201 1 1 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 201 3 3 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 201 5 5 _ _ (by decide) (by decide) (by decide) (by decide))
    (err_bracket_nat 1 201 7 1 (by decide) (by decide) (by decide))
    (by decide) (by decide)
  have h := log_rat_bracket_u (101 / 100) ((1 : ℕ) / (201 : ℕ)) (by norm_num) (by norm_num) (by norm_num) 3
    ((99503308530 : ℕ) / 10 ^ 13) ((99503308535 : ℕ) / 10 ^ 13) hb.1 hb.2
  push_cast at h; exact h

/-- Certified 10-digit bracket for `Real.log α` via `2α = (5/4)*(101/100)*(1 - x)`. -/
private theorem log_α_bounds_10 :
    (-4605607490 / 10 ^ 10 : ℝ) < Real.log α ∧ Real.log α < (-4605607475 / 10 ^ 10 : ℝ) := by
  have ⟨h2lo, h2hi⟩ := log_two_bounds_13
  have ⟨hαlo, hαhi⟩ := α_bounds_10
  have ⟨h54lo, h54hi⟩ := log_five_div_four_bounds
  have ⟨h101lo, h101hi⟩ := log_101_div_100_bounds
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = (5 / 4 : ℝ) * (101 / 100 : ℝ) := ⟨_, rfl⟩
  have hc_eq : c = 505 / 400 := by rw [hc_def]; norm_num
  obtain ⟨x, hx_def⟩ : ∃ x : ℝ, x = 1 - (2 * α) / c := ⟨_, rfl⟩
  have hx_lo : (5073208 / 10 ^ 10 : ℝ) < x := by rw [hx_def, hc_eq]; linarith only [hαhi]
  have hx_hi : x < (5073215 / 10 ^ 10 : ℝ) := by rw [hx_def, hc_eq]; linarith only [hαlo]
  have hx_pos : 0 < x := by linarith only [hx_lo]
  have hx_abs : |x| < 1 := by rw [abs_lt]; exact ⟨by linarith only [hx_lo], by linarith only [hx_hi]⟩
  have hx_abs_eq : |x| = x := abs_of_pos hx_pos
  have htiny := log_one_sub_tiny hx_abs
  rw [hx_abs_eq] at htiny
  have hx2_lo : (5073208 / 10 ^ 10 : ℝ) ^ 2 < x ^ 2 := pow_lt_pow_left₀ hx_lo (by norm_num) (by decide)
  have hx2_hi : x ^ 2 < (5073215 / 10 ^ 10 : ℝ) ^ 2 := pow_lt_pow_left₀ hx_hi hx_pos.le (by decide)
  have hx3_hi : x ^ 3 < (5073215 / 10 ^ 10 : ℝ) ^ 3 := pow_lt_pow_left₀ hx_hi hx_pos.le (by decide)
  have herr : x ^ 3 / (1 - x) < (2 / 10 ^ 10 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hx_hi])]
    have hnum : (5073215 / 10 ^ 10 : ℝ) ^ 3 < (2 / 10 ^ 10 : ℝ) * (1 - 5073215 / 10 ^ 10) := by norm_num
    linarith only [hx3_hi, hx_hi, hnum]
  have htiny_lo : (-5074504 / 10 ^ 10 : ℝ) < Real.log (1 - x) := by
    linarith only [htiny.1, hx_hi, hx2_hi, herr]
  have htiny_hi : Real.log (1 - x) < (-5074492 / 10 ^ 10 : ℝ) := by
    linarith only [htiny.2, hx_lo, hx2_lo, herr]
  have h1mx : 1 - x = (2 * α) / c := by rw [hx_def]; ring
  have hc_ne : c ≠ 0 := by rw [hc_eq]; norm_num
  have hlog_div : Real.log ((2 * α) / c) = Real.log (2 * α) - Real.log c :=
    Real.log_div (by positivity) hc_ne
  have hlog_mul : Real.log (2 * α) = Real.log 2 + Real.log α :=
    Real.log_mul (by norm_num) α_pos.ne'
  have hlogc : Real.log c = Real.log (5 / 4 : ℝ) + Real.log (101 / 100 : ℝ) := by
    rw [hc_def]; exact Real.log_mul (by norm_num) (by norm_num)
  have hlog_eq : Real.log α =
      Real.log (5 / 4 : ℝ) + Real.log (101 / 100 : ℝ) + Real.log (1 - x) - Real.log 2 := by
    rw [h1mx, hlog_div, hlog_mul, hlogc]; ring
  rw [hlog_eq]
  exact ⟨by linarith only [h54lo, h101lo, htiny_lo, h2hi],
         by linarith only [h54hi, h101hi, htiny_hi, h2lo]⟩

theorem log_α_bounds :
    (-460560750 / 10 ^ 9 : ℝ) < Real.log α ∧ Real.log α < (-460560746 / 10 ^ 9 : ℝ) :=
  ⟨by linarith only [log_α_bounds_10.1], by linarith only [log_α_bounds_10.2]⟩

private theorem log_11_div_10_bounds :
    (953101798039 / 10 ^ 13 : ℝ) ≤ Real.log (11 / 10 : ℝ) ∧
    Real.log (11 / 10 : ℝ) ≤ (953101798046 / 10 ^ 13 : ℝ) := by
  have hb := oddLogSeriesQ_bracket_5 ((1 : ℕ) / (21 : ℕ)) 953101798039 953101798046
    952380952380 952380952381 719864665 719864666 979407 979408 1586 1587 2 3 1
    (term_bracket_nat 1 21 1 1 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 21 3 3 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 21 5 5 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 21 7 7 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 1 21 9 9 _ _ (by decide) (by decide) (by decide) (by decide))
    (err_bracket_nat 1 21 11 1 (by decide) (by decide) (by decide))
    (by decide) (by decide)
  have h := log_rat_bracket_u (11 / 10) ((1 : ℕ) / (21 : ℕ)) (by norm_num) (by norm_num) (by norm_num) 5
    ((953101798039 : ℕ) / 10 ^ 13) ((953101798046 : ℕ) / 10 ^ 13) hb.1 hb.2
  push_cast at h; exact h

private theorem log_1007_div_1000_bounds :
    (69756137362 / 10 ^ 13 : ℝ) ≤ Real.log (1007 / 1000 : ℝ) ∧
    Real.log (1007 / 1000 : ℝ) ≤ (69756137367 / 10 ^ 13 : ℝ) := by
  have hb := oddLogSeriesQ_bracket_3 ((7 : ℕ) / (2007 : ℕ)) 69756137362 69756137367
    69755854509 69755854510 282852 282853 2 3 1
    (term_bracket_nat 7 2007 1 1 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 7 2007 3 3 _ _ (by decide) (by decide) (by decide) (by decide))
    (term_bracket_nat 7 2007 5 5 _ _ (by decide) (by decide) (by decide) (by decide))
    (err_bracket_nat 7 2007 7 1 (by decide) (by decide) (by decide))
    (by decide) (by decide)
  have h := log_rat_bracket_u (1007 / 1000) ((7 : ℕ) / (2007 : ℕ)) (by norm_num) (by norm_num) (by norm_num) 3
    ((69756137362 : ℕ) / 10 ^ 13) ((69756137367 : ℕ) / 10 ^ 13) hb.1 hb.2
  push_cast at h; exact h

/-- Certified 10-digit bracket for `Real.log (1 - α)` via `3(1-α) = (11/10)*(1007/1000)*(1 - x)`. -/
private theorem log_one_sub_α_bounds_10 :
    (-9967682846 / 10 ^ 10 : ℝ) < Real.log (1 - α) ∧
    Real.log (1 - α) < (-9967682818 / 10 ^ 10 : ℝ) := by
  have ⟨h3lo, h3hi⟩ := log_three_bounds_13
  have ⟨hαlo, hαhi⟩ := α_bounds_10
  have ⟨h11lo, h11hi⟩ := log_11_div_10_bounds
  have ⟨h1007lo, h1007hi⟩ := log_1007_div_1000_bounds
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = (11 / 10 : ℝ) * (1007 / 1000 : ℝ) := ⟨_, rfl⟩
  have hc_eq : c = 11077 / 10000 := by rw [hc_def]; norm_num
  obtain ⟨x, hx_def⟩ : ∃ x : ℝ, x = 1 - (3 * (1 - α)) / c := ⟨_, rfl⟩
  have hx_lo : (4416900 / 10 ^ 10 : ℝ) < x := by rw [hx_def, hc_eq]; linarith only [hαlo]
  have hx_hi : x < (4416910 / 10 ^ 10 : ℝ) := by rw [hx_def, hc_eq]; linarith only [hαhi]
  have hx_pos : 0 < x := by linarith only [hx_lo]
  have hx_abs : |x| < 1 := by rw [abs_lt]; exact ⟨by linarith only [hx_lo], by linarith only [hx_hi]⟩
  have hx_abs_eq : |x| = x := abs_of_pos hx_pos
  have htiny := log_one_sub_tiny hx_abs
  rw [hx_abs_eq] at htiny
  have hx2_lo : (4416900 / 10 ^ 10 : ℝ) ^ 2 < x ^ 2 := pow_lt_pow_left₀ hx_lo (by norm_num) (by decide)
  have hx2_hi : x ^ 2 < (4416910 / 10 ^ 10 : ℝ) ^ 2 := pow_lt_pow_left₀ hx_hi hx_pos.le (by decide)
  have hx3_hi : x ^ 3 < (4416910 / 10 ^ 10 : ℝ) ^ 3 := pow_lt_pow_left₀ hx_hi hx_pos.le (by decide)
  have herr : x ^ 3 / (1 - x) < (1 / 10 ^ 10 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hx_hi])]
    have hnum : (4416910 / 10 ^ 10 : ℝ) ^ 3 < (1 / 10 ^ 10 : ℝ) * (1 - 4416910 / 10 ^ 10) := by norm_num
    linarith only [hx3_hi, hx_hi, hnum]
  have htiny_lo : (-4417890 / 10 ^ 10 : ℝ) < Real.log (1 - x) := by
    linarith only [htiny.1, hx_hi, hx2_hi, herr]
  have htiny_hi : Real.log (1 - x) < (-4417870 / 10 ^ 10 : ℝ) := by
    linarith only [htiny.2, hx_lo, hx2_lo, herr]
  have h1mx : 1 - x = (3 * (1 - α)) / c := by rw [hx_def]; ring
  have hc_ne : c ≠ 0 := by rw [hc_eq]; norm_num
  have hlog_div : Real.log ((3 * (1 - α)) / c) = Real.log (3 * (1 - α)) - Real.log c :=
    Real.log_div (mul_pos (by norm_num) one_sub_α_pos).ne' hc_ne
  have hlog_mul : Real.log (3 * (1 - α)) = Real.log 3 + Real.log (1 - α) :=
    Real.log_mul (by norm_num) one_sub_α_pos.ne'
  have hlogc : Real.log c = Real.log (11 / 10 : ℝ) + Real.log (1007 / 1000 : ℝ) := by
    rw [hc_def]; exact Real.log_mul (by norm_num) (by norm_num)
  have hlog_eq : Real.log (1 - α) =
      Real.log (11 / 10 : ℝ) + Real.log (1007 / 1000 : ℝ) + Real.log (1 - x) - Real.log 3 := by
    rw [h1mx, hlog_div, hlog_mul, hlogc]; ring
  rw [hlog_eq]
  exact ⟨by linarith only [h11lo, h1007lo, htiny_lo, h3hi],
         by linarith only [h11hi, h1007hi, htiny_hi, h3lo]⟩

theorem log_one_sub_α_bounds :
    (-996768287 / 10 ^ 9 : ℝ) < Real.log (1 - α) ∧
    Real.log (1 - α) < (-996768280 / 10 ^ 9 : ℝ) :=
  ⟨by linarith only [log_one_sub_α_bounds_10.1], by linarith only [log_one_sub_α_bounds_10.2]⟩

private theorem log_θ_bounds_9 :
    (536207532 / 10 ^ 9 : ℝ) < Real.log θ ∧ Real.log θ < (536207538 / 10 ^ 9 : ℝ) := by
  have hθeq : Real.log θ = Real.log α - Real.log (1 - α) := by
    unfold θ
    exact Real.log_div α_pos.ne' one_sub_α_pos.ne'
  rw [hθeq]
  have h1 := log_α_bounds_10
  have h2 := log_one_sub_α_bounds_10
  exact ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩

theorem log_θ_bounds :
    (53620753 / 10 ^ 8 : ℝ) < Real.log θ ∧ Real.log θ < (53620754 / 10 ^ 8 : ℝ) :=
  ⟨by linarith only [log_θ_bounds_9.1], by linarith only [log_θ_bounds_9.2]⟩

theorem H2α_bounds :
    (94995552 / 10 ^ 8 : ℝ) < H2α ∧ H2α < (94995553 / 10 ^ 8 : ℝ) := by
  unfold H2α H2 Real.logb
  have h2 := log_two_bounds_13
  have h2pos : 0 < Real.log 2 := by linarith only [h2.1]
  have hα := α_bounds_10
  have h1α_lo : (3690702463 / 10 ^ 10 : ℝ) < 1 - α := by linarith only [hα.2]
  have h1α_hi : 1 - α < (3690702466 / 10 ^ 10 : ℝ) := by linarith only [hα.1]
  have hlα := log_α_bounds_10
  have hl1α := log_one_sub_α_bounds_10
  have hm1_lo : (6309297534 / 10 ^ 10 : ℝ) * (4605607475 / 10 ^ 10 : ℝ) < α * (-Real.log α) :=
    mul_lt_mul'' hα.1 (by linarith only [hlα.2]) (by norm_num) (by norm_num)
  have hm1_hi : α * (-Real.log α) < (6309297537 / 10 ^ 10 : ℝ) * (4605607490 / 10 ^ 10 : ℝ) :=
    mul_lt_mul'' hα.2 (by linarith only [hlα.1]) α_pos.le (by linarith only [hlα.2])
  have hm2_lo : (3690702463 / 10 ^ 10 : ℝ) * (9967682818 / 10 ^ 10 : ℝ) < (1 - α) * (-Real.log (1 - α)) :=
    mul_lt_mul'' h1α_lo (by linarith only [hl1α.2]) (by norm_num) (by norm_num)
  have hm2_hi : (1 - α) * (-Real.log (1 - α)) < (3690702466 / 10 ^ 10 : ℝ) * (9967682846 / 10 ^ 10 : ℝ) :=
    mul_lt_mul'' h1α_hi (by linarith only [hl1α.1]) one_sub_α_pos.le (by linarith only [hl1α.2])
  have heq : -α * (Real.log α / Real.log 2) - (1 - α) * (Real.log (1 - α) / Real.log 2) =
      (α * (-Real.log α) + (1 - α) * (-Real.log (1 - α))) / Real.log 2 := by ring
  rw [heq]
  constructor
  · rw [lt_div_iff₀ h2pos]; linarith only [hm1_lo, hm2_lo, h2.2]
  · rw [div_lt_iff₀ h2pos]; linarith only [hm1_hi, hm2_hi, h2.1]

theorem H2α_pos : 0 < H2α := lt_trans (by norm_num) H2α_bounds.1
theorem H2α_lt_one : H2α < 1 := lt_trans H2α_bounds.2 (by norm_num)

theorem η_bounds :
    (5004447 / 10 ^ 8 : ℝ) < η ∧ η < (5004448 / 10 ^ 8 : ℝ) := by
  unfold η
  have := H2α_bounds
  constructor <;> linarith

theorem η_pos : 0 < η := lt_trans (by norm_num) η_bounds.1

theorem pL_bounds :
    (48807712 / 10 ^ 8 : ℝ) < pL ∧ pL < (48807714 / 10 ^ 8 : ℝ) := by
  unfold pL Real.logb
  have h2 := log_two_bounds
  have h2pos : 0 < Real.log 2 := by linarith [h2.1]
  have hα := α_bounds
  have hlθ := log_θ_bounds
  have hm_lo : (630929753 / 10 ^ 9 : ℝ) * (53620753 / 10 ^ 8 : ℝ) < α * Real.log θ :=
    mul_lt_mul'' hα.1 hlθ.1 (by norm_num) (by norm_num)
  have hm_hi : α * Real.log θ < (630929754 / 10 ^ 9 : ℝ) * (53620754 / 10 ^ 8 : ℝ) :=
    mul_lt_mul'' hα.2 hlθ.2 α_pos.le (by linarith [hlθ.1])
  have heq : α * (Real.log θ / Real.log 2) = (α * Real.log θ) / Real.log 2 := by ring
  rw [heq]
  constructor
  · rw [lt_div_iff₀ h2pos]; linarith [hm_lo, h2.2]
  · rw [div_lt_iff₀ h2pos]; linarith [hm_hi, h2.1]

theorem pL_pos : 0 < pL := lt_trans (by norm_num) pL_bounds.1

theorem pL_div_H2α_bounds :
    (51378944 / 10 ^ 8 : ℝ) < pL / H2α ∧ pL / H2α < (51378947 / 10 ^ 8 : ℝ) := by
  have hp := pL_bounds
  have hh := H2α_bounds
  have hhpos := H2α_pos
  constructor
  · rw [lt_div_iff₀ hhpos]; linarith [hp.1, hh.2]
  · rw [div_lt_iff₀ hhpos]; linarith [hp.2, hh.1]

theorem β_exact_bounds :
    (98621053 / 10 ^ 8 : ℝ) < β_exact ∧ β_exact < (98621056 / 10 ^ 8 : ℝ) := by
  unfold β_exact
  have := pL_div_H2α_bounds
  constructor <;> linarith

theorem β_star_lt_β_exact : β_star < β_exact := by
  unfold β_star
  linarith [β_exact_bounds.1]

theorem inv_H2α_bounds :
    (10526808 / 10 ^ 7 : ℝ) < 1 / H2α ∧ 1 / H2α < (10526809 / 10 ^ 7 : ℝ) := by
  have hh := H2α_bounds
  have hhpos := H2α_pos
  constructor
  · rw [lt_div_iff₀ hhpos]; linarith [hh.2]
  · rw [div_lt_iff₀ hhpos]; linarith [hh.1]

theorem β_star_div_H2α_bounds :
    (10381538 / 10 ^ 7 : ℝ) < β_star / H2α ∧ β_star / H2α < (10381540 / 10 ^ 7 : ℝ) := by
  unfold β_star
  have hh := H2α_bounds
  have hhpos := H2α_pos
  constructor
  · rw [lt_div_iff₀ hhpos]; linarith [hh.2]
  · rw [div_lt_iff₀ hhpos]; linarith [hh.1]

private theorem exp_one_div_five_bounds :
    (12214027489 / 10 ^ 10 : ℝ) ≤ Real.exp (1 / 5 : ℝ) ∧
    Real.exp (1 / 5 : ℝ) ≤ (12214027640 / 10 ^ 10 : ℝ) := by
  have h0 := exp_tiny (y := (1 / 160 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 160)] at h0
  have he0_lo : (10062695718 / 10 ^ 10 : ℝ) ≤ Real.exp (1 / 160 : ℝ) := by linarith only [h0.1]
  have he0_hi : Real.exp (1 / 160 : ℝ) ≤ (10062695721 / 10 ^ 10 : ℝ) := by linarith only [h0.2]
  have hsq : ∀ {z lo hi lo2 hi2 : ℝ}, 0 ≤ lo → lo ≤ z → z ≤ hi →
      lo2 ≤ lo * lo → hi * hi ≤ hi2 → lo2 ≤ z * z ∧ z * z ≤ hi2 := fun hlo h1 h2 h3 h4 =>
    ⟨le_trans h3 (mul_le_mul h1 h1 hlo (le_trans hlo h1)),
     le_trans (mul_le_mul h2 h2 (le_trans hlo h1) (le_trans hlo (le_trans h1 h2))) h4⟩
  have h1 := hsq (by norm_num) he0_lo he0_hi (by norm_num : (10125784511 / 10 ^ 10 : ℝ) ≤ _) (by norm_num : _ ≤ (10125784518 / 10 ^ 10 : ℝ))
  rw [← Real.exp_add, show (1 / 160 : ℝ) + 1 / 160 = 1 / 80 by norm_num] at h1
  have h2 := hsq (by norm_num) h1.1 h1.2 (by norm_num : (10253151196 / 10 ^ 10 : ℝ) ≤ _) (by norm_num : _ ≤ (10253151211 / 10 ^ 10 : ℝ))
  rw [← Real.exp_add, show (1 / 80 : ℝ) + 1 / 80 = 1 / 40 by norm_num] at h2
  have h3 := hsq (by norm_num) h2.1 h2.2 (by norm_num : (10512710944 / 10 ^ 10 : ℝ) ≤ _) (by norm_num : _ ≤ (10512710976 / 10 ^ 10 : ℝ))
  rw [← Real.exp_add, show (1 / 40 : ℝ) + 1 / 40 = 1 / 20 by norm_num] at h3
  have h4 := hsq (by norm_num) h3.1 h3.2 (by norm_num : (11051709139 / 10 ^ 10 : ℝ) ≤ _) (by norm_num : _ ≤ (11051709207 / 10 ^ 10 : ℝ))
  rw [← Real.exp_add, show (1 / 20 : ℝ) + 1 / 20 = 1 / 10 by norm_num] at h4
  have h5 := hsq (by norm_num) h4.1 h4.2 (by norm_num : (12214027489 / 10 ^ 10 : ℝ) ≤ _) (by norm_num : _ ≤ (12214027640 / 10 ^ 10 : ℝ))
  rw [← Real.exp_add, show (1 / 10 : ℝ) + 1 / 10 = 1 / 5 by norm_num] at h5
  exact h5

/-- Certified 8-digit bounds on `θ^{1-α} = exp((1-α) log θ)` via `exp(1/5) * exp(y)`. -/
private theorem θ_rpow_one_sub_α_bounds_8 :
    (121883835 / 10 ^ 8 : ℝ) < θ ^ (1 - α) ∧ θ ^ (1 - α) < (121883838 / 10 ^ 8 : ℝ) := by
  rw [Real.rpow_def_of_pos θ_pos, mul_comm]
  have hα := α_bounds_10
  have h1α_lo : (3690702463 / 10 ^ 10 : ℝ) < 1 - α := by linarith only [hα.2]
  have h1α_hi : 1 - α < (3690702466 / 10 ^ 10 : ℝ) := by linarith only [hα.1]
  have hlθ := log_θ_bounds_9
  have he5 := exp_one_div_five_bounds
  have hprod_lo : (3690702463 / 10 ^ 10 : ℝ) * (536207532 / 10 ^ 9 : ℝ) < (1 - α) * Real.log θ :=
    mul_lt_mul'' h1α_lo hlθ.1 (by norm_num) (by norm_num)
  have hprod_hi : (1 - α) * Real.log θ < (3690702466 / 10 ^ 10 : ℝ) * (536207538 / 10 ^ 9 : ℝ) :=
    mul_lt_mul'' h1α_hi hlθ.2 one_sub_α_pos.le (by linarith only [hlθ.1])
  obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = (1 - α) * Real.log θ - (1 / 5 : ℝ) := ⟨_, rfl⟩
  have hy_lo : (-2101755 / 10 ^ 9 : ℝ) < y := by rw [hy_def]; linarith only [hprod_lo]
  have hy_hi : y < (-2101751 / 10 ^ 9 : ℝ) := by rw [hy_def]; linarith only [hprod_hi]
  have hmy_pos : 0 < -y := by linarith only [hy_hi]
  have hy_abs : |y| ≤ 1 := by rw [abs_le]; exact ⟨by linarith only [hy_lo], by linarith only [hy_hi]⟩
  have hy_abs_eq : |y| = -y := abs_of_neg (by linarith only [hy_hi])
  have hty := exp_tiny hy_abs
  rw [hy_abs_eq] at hty
  have hmy_lo : (2101751 / 10 ^ 9 : ℝ) < -y := by linarith only [hy_hi]
  have hmy_hi : -y < (2101755 / 10 ^ 9 : ℝ) := by linarith only [hy_lo]
  have hy2_lo : (2101751 / 10 ^ 9 : ℝ) ^ 2 < y ^ 2 := by
    have : (-y) ^ 2 = y ^ 2 := by ring
    rw [← this]; exact pow_lt_pow_left₀ hmy_lo (by norm_num) (by decide)
  have hy2_hi : y ^ 2 < (2101755 / 10 ^ 9 : ℝ) ^ 2 := by
    have : (-y) ^ 2 = y ^ 2 := by ring
    rw [← this]; exact pow_lt_pow_left₀ hmy_hi hmy_pos.le (by decide)
  have hy3_lo : -((2101755 / 10 ^ 9 : ℝ) ^ 3) < y ^ 3 := by
    have h1 : (-y) ^ 3 < (2101755 / 10 ^ 9 : ℝ) ^ 3 := pow_lt_pow_left₀ hmy_hi hmy_pos.le (by decide)
    linarith only [h1, show (-y) ^ 3 = -(y ^ 3) by ring]
  have hy3_hi : y ^ 3 < 0 := by
    have h1 : 0 < (-y) ^ 3 := pow_pos hmy_pos 3
    linarith only [h1, show (-y) ^ 3 = -(y ^ 3) by ring]
  have hy4_hi : (-y) ^ 4 < (2101755 / 10 ^ 9 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hmy_hi hmy_pos.le (by decide)
  have hey_lo : (997900452 / 10 ^ 9 : ℝ) < Real.exp y := by
    linarith only [hty.1, hy_lo, hy2_lo, hy3_lo, hy4_hi]
  have hey_hi : Real.exp y < (997900458 / 10 ^ 9 : ℝ) := by
    linarith only [hty.2, hy_hi, hy2_hi, hy3_hi, hy4_hi]
  have hsplit : (1 - α) * Real.log θ = (1 / 5 : ℝ) + y := by rw [hy_def]; ring
  rw [hsplit, Real.exp_add]
  have hfin_lo : (12214027489 / 10 ^ 10 : ℝ) * (997900452 / 10 ^ 9 : ℝ) <
      Real.exp (1 / 5 : ℝ) * Real.exp y :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right he5.1 (by norm_num))
      (mul_lt_mul_of_pos_left hey_lo (Real.exp_pos _))
  have hfin_hi : Real.exp (1 / 5 : ℝ) * Real.exp y <
      (12214027640 / 10 ^ 10 : ℝ) * (997900458 / 10 ^ 9 : ℝ) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hey_hi (Real.exp_pos _))
      (mul_le_mul_of_nonneg_right he5.2 (by norm_num))
  exact ⟨by linarith only [hfin_lo], by linarith only [hfin_hi]⟩

theorem θ_rpow_one_sub_α_bounds :
    (12188383 / 10 ^ 7 : ℝ) < θ ^ (1 - α) ∧ θ ^ (1 - α) < (12188385 / 10 ^ 7 : ℝ) :=
  ⟨by linarith only [θ_rpow_one_sub_α_bounds_8.1], by linarith only [θ_rpow_one_sub_α_bounds_8.2]⟩

theorem Sigma_rev_subterms_bounds :
    qθ * (2 - α) < (8008548 / 10 ^ 7 : ℝ) ∧
    θ ^ (1 - α) / (Real.exp 1 * Real.log θ) < (8362165 / 10 ^ 7 : ℝ) ∧
    qθ / (1 - qθ) ^ 2 + (1 - α) / (1 - qθ) - (1 - α) - (2 - α) * qθ < (31152086 / 10 ^ 7 : ℝ) ∧
    Sigma_rev < (4752280 / 10 ^ 6 : ℝ) := by
  have hα := α_bounds_10
  have hq := qθ_bounds_9
  have hlθ := log_θ_bounds_9
  have he := Real.exp_one_gt_d9
  have hth := θ_rpow_one_sub_α_bounds_8
  have h1mq_pos : 0 < 1 - qθ := sub_pos.mpr qθ_lt_one
  have h1mq_lo : (415037498 / 10 ^ 9 : ℝ) < 1 - qθ := by linarith only [hq.2]
  have h2mα_lo : (13690702463 / 10 ^ 10 : ℝ) < 2 - α := by linarith only [hα.2]
  have h2mα_hi : 2 - α < (13690702466 / 10 ^ 10 : ℝ) := by linarith only [hα.1]
  have hm0 : qθ * (2 - α) < (8008548 / 10 ^ 7 : ℝ) := by
    have h := mul_lt_mul'' hq.2 h2mα_hi qθ_pos.le (by linarith only [h2mα_lo])
    linarith only [h]
  have hm0_lo : (80085475 / 10 ^ 8 : ℝ) < (2 - α) * qθ := by
    have h := mul_lt_mul'' h2mα_lo hq.1 (by norm_num) (by norm_num)
    linarith only [h]
  have hm1 : θ ^ (1 - α) / (Real.exp 1 * Real.log θ) < (8362165 / 10 ^ 7 : ℝ) := by
    rw [div_lt_iff₀ (mul_pos (Real.exp_pos 1) (by linarith only [hlθ.1]))]
    have hden := mul_lt_mul'' he hlθ.1 (by norm_num) (by norm_num)
    linarith only [hth.2, hden]
  have h1mq_sq : (415037498 / 10 ^ 9 : ℝ) ^ 2 < (1 - qθ) ^ 2 :=
    pow_lt_pow_left₀ h1mq_lo (by norm_num) (by decide)
  have hq_div_sq2 : qθ / (1 - qθ) ^ 2 < (339588798 / 10 ^ 8 : ℝ) := by
    rw [div_lt_iff₀ (pow_pos h1mq_pos 2)]
    linarith only [hq.2, h1mq_sq]
  have homa_div2 : (1 - α) / (1 - qθ) < (88924555 / 10 ^ 8 : ℝ) := by
    rw [div_lt_iff₀ h1mq_pos]
    linarith only [hα.1, h1mq_lo]
  have hm2 : qθ / (1 - qθ) ^ 2 + (1 - α) / (1 - qθ) - (1 - α) - (2 - α) * qθ <
      (31152086 / 10 ^ 7 : ℝ) := by
    linarith only [hα.2, hq_div_sq2, homa_div2, hm0_lo]
  have hsum_eq : Sigma_rev = qθ * (2 - α) + θ ^ (1 - α) / (Real.exp 1 * Real.log θ) +
      (qθ / (1 - qθ) ^ 2 + (1 - α) / (1 - qθ) - (1 - α) - (2 - α) * qθ) := by
    unfold Sigma_rev
    field_simp [h1mq_pos.ne']
    ring
  refine ⟨hm0, hm1, hm2, ?_⟩
  rw [hsum_eq]
  linarith only [hm0, hm1, hm2]

/-! ### Exact Exponential-Tilt Algebraic Identities -/

theorem pL_eq_logb3_θ : pL = Real.logb 3 θ := by
  unfold pL α Real.logb
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [h2]; ring

theorem tilt_base_identity :
    α ^ (-α) * (1 - α) ^ (-(1 - α)) = (2 : ℝ) ^ H2α := by
  have hpos : 0 < α ^ (-α) * (1 - α) ^ (-(1 - α)) := by
    exact mul_pos (Real.rpow_pos_of_pos α_pos _) (Real.rpow_pos_of_pos one_sub_α_pos _)
  have h2pos : 0 < (2 : ℝ) ^ H2α := Real.rpow_pos_of_pos (by norm_num) _
  apply Real.log_injOn_pos hpos h2pos
  rw [Real.log_mul (Real.rpow_pos_of_pos α_pos _).ne' (Real.rpow_pos_of_pos one_sub_α_pos _).ne',
      Real.log_rpow α_pos, Real.log_rpow one_sub_α_pos, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  unfold H2α H2 Real.logb
  have hl2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hl2]
  ring

theorem θ_rpow_barrier_eq (s : ℕ) {ε : ℝ} (hε : ε < 1) :
    θ ^ (α * ((s : ℝ) + 1) + Real.logb 3 (1 / (1 - ε))) =
      ((2 : ℝ) ^ (s + 1)) ^ pL * (1 - ε) ^ (-pL) := by
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε
  have hlhs_pos : 0 < θ ^ (α * ((s : ℝ) + 1) + Real.logb 3 (1 / (1 - ε))) :=
    Real.rpow_pos_of_pos θ_pos _
  have hrhs_pos : 0 < ((2 : ℝ) ^ (s + 1)) ^ pL * (1 - ε) ^ (-pL) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos h1mε _)
  apply Real.log_injOn_pos hlhs_pos hrhs_pos
  rw [Real.log_rpow θ_pos, Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
        (Real.rpow_pos_of_pos h1mε _).ne',
      Real.log_rpow (by positivity : (0 : ℝ) < (2 : ℝ) ^ (s + 1)),
      Real.log_pow, Real.log_rpow h1mε]
  rw [one_div, Real.logb_inv]
  unfold pL α Real.logb
  have hl2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hl3 : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  push_cast
  field_simp [hl2, hl3]
  ring

/-! ### Strict Monotonicity of `ψ`, `φ`, and `F(Λ) = Λ^{H2α} Ψ(Λ)` -/

theorem two_mul_β_star_mul_log_two_gt_one : 1 < 2 * β_star * Real.log 2 := by
  unfold β_star
  linarith [log_two_bounds.1]

theorem ψ_pos {u : ℝ} (hu : 0 < u) : 0 < ψ u := by
  unfold ψ Real.logb
  have hlog : 0 < Real.log (u + 4) := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : 0 < u ^ β_star := Real.rpow_pos_of_pos hu _
  positivity

theorem φ_pos {m : ℝ} (hm : 0 ≤ m) : 0 < φ m := by
  unfold φ Real.logb
  have hlog : 0 < Real.log (m + 4) := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : 0 < (m + 1) ^ β_star := Real.rpow_pos_of_pos (by linarith) _
  positivity

/-- `ψ` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_ψ : StrictAntiOn ψ (Set.Ioi 0) := by
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x => Real.log (ψ x))
        (1 / ((u + 4) * Real.log (u + 4)) - β_star / u) u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hu4_pos : 0 < u + 4 := by linarith
    have hlog4_pos : 0 < Real.log (u + 4) := Real.log_pos (by linarith)
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hEq : (fun x => Real.log (ψ x)) =ᶠ[nhds u]
        (fun x => Real.log (Real.log (x + 4)) - Real.log (Real.log 2) - β_star * Real.log x) := by
      filter_upwards [eventually_gt_nhds hu_pos] with x hx
      have hx4 : 0 < x + 4 := by linarith
      have hlx4 : 0 < Real.log (x + 4) := Real.log_pos (by linarith)
      unfold ψ Real.logb
      rw [Real.log_div (div_pos hlx4 hl2_pos).ne' (Real.rpow_pos_of_pos hx _).ne',
          Real.log_div hlx4.ne' hl2_pos.ne', Real.log_rpow hx]
    refine (HasDerivAt.congr_of_eventuallyEq ?_ hEq)
    have hd1 : HasDerivAt (fun x => Real.log (x + 4)) (1 / (u + 4)) u := by
      simpa using ((hasDerivAt_id u).add_const (4 : ℝ)).log hu4_pos.ne'
    have hd2 : HasDerivAt (fun x => Real.log (Real.log (x + 4)))
        (1 / ((u + 4) * Real.log (u + 4))) u := by
      have := hd1.log hlog4_pos.ne'
      convert this using 1
      field_simp [hu4_pos.ne', hlog4_pos.ne']
    have hd3 : HasDerivAt (fun x => β_star * Real.log x) (β_star / u) u := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hu_pos.ne').const_mul β_star
    convert (hd2.sub_const (Real.log (Real.log 2))).sub hd3 using 1
  have hlog_anti : StrictAntiOn (fun x => Real.log (ψ x)) (Set.Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · intro u hu
      exact (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      rw [(hderiv u hu).deriv]
      have hu_pos : 0 < u := hu
      have hlog4_ge : 2 * Real.log 2 ≤ Real.log (u + 4) := by
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
          rw [this, Real.log_pow]; norm_num
        rw [← h4]
        exact Real.log_le_log (by norm_num) (by linarith)
      have hden_ge : u * (2 * Real.log 2) < (u + 4) * Real.log (u + 4) := by
        have h2l2 : 0 < 2 * Real.log 2 := by linarith [log_two_bounds.1]
        nlinarith
      have hinv : 1 / ((u + 4) * Real.log (u + 4)) < 1 / (u * (2 * Real.log 2)) :=
        one_div_lt_one_div_of_lt (by positivity) hden_ge
      have hβ : 1 / (u * (2 * Real.log 2)) < β_star / u := by
        have h2l2 : 0 < 2 * Real.log 2 := by linarith [log_two_bounds.1]
        rw [div_lt_div_iff₀ (by positivity) hu_pos]
        have := two_mul_β_star_mul_log_two_gt_one
        nlinarith
      linarith
  intro x hx y hy hxy
  have := hlog_anti hx hy hxy
  exact (Real.log_lt_log_iff (ψ_pos hy) (ψ_pos hx)).mp this

/-- `φ` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_φ : StrictAntiOn φ (Set.Ici 0) := by
  have hderiv : ∀ m ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x => Real.log (φ x))
        (1 / ((m + 4) * Real.log (m + 4)) - β_star / (m + 1)) m := by
    intro m hm
    have hm1_pos : 0 < m + 1 := by linarith [Set.mem_Ioi.mp hm]
    have hm4_pos : 0 < m + 4 := by linarith [Set.mem_Ioi.mp hm]
    have hlog4_pos : 0 < Real.log (m + 4) := Real.log_pos (by linarith [Set.mem_Ioi.mp hm])
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hEq : (fun x => Real.log (φ x)) =ᶠ[nhds m]
        (fun x => Real.log (Real.log (x + 4)) - Real.log (Real.log 2) - β_star * Real.log (x + 1)) := by
      filter_upwards [eventually_gt_nhds (Set.mem_Ioi.mp hm)] with x hx
      have hx1 : 0 < x + 1 := by linarith
      have hx4 : 0 < x + 4 := by linarith
      have hlx4 : 0 < Real.log (x + 4) := Real.log_pos (by linarith)
      unfold φ Real.logb
      rw [Real.log_div (div_pos hlx4 hl2_pos).ne' (Real.rpow_pos_of_pos hx1 _).ne',
          Real.log_div hlx4.ne' hl2_pos.ne', Real.log_rpow hx1]
    refine (HasDerivAt.congr_of_eventuallyEq ?_ hEq)
    have hd1 : HasDerivAt (fun x => Real.log (x + 4)) (1 / (m + 4)) m := by
      simpa using ((hasDerivAt_id m).add_const (4 : ℝ)).log hm4_pos.ne'
    have hd2 : HasDerivAt (fun x => Real.log (Real.log (x + 4)))
        (1 / ((m + 4) * Real.log (m + 4))) m := by
      have := hd1.log hlog4_pos.ne'
      convert this using 1
      field_simp [hm4_pos.ne', hlog4_pos.ne']
    have hd3 : HasDerivAt (fun x => β_star * Real.log (x + 1)) (β_star / (m + 1)) m := by
      simpa [div_eq_mul_inv] using
        (((hasDerivAt_id m).add_const (1 : ℝ)).log hm1_pos.ne').const_mul β_star
    convert (hd2.sub_const (Real.log (Real.log 2))).sub hd3 using 1
  have hlog_anti : StrictAntiOn (fun x => Real.log (φ x)) (Set.Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · intro m hm
      have hm1 : 0 < m + 1 := by linarith [Set.mem_Ici.mp hm]
      have hm4 : 0 < m + 4 := by linarith [Set.mem_Ici.mp hm]
      have hlog4 : 0 < Real.log (m + 4) := Real.log_pos (by linarith [Set.mem_Ici.mp hm])
      have hφ_cont : ContinuousAt φ m := by
        unfold φ Real.logb
        exact (((continuousAt_id.add continuousAt_const).log hm4.ne').div_const _).div
          ((continuousAt_id.add continuousAt_const).rpow_const (Or.inl hm1.ne'))
          (Real.rpow_pos_of_pos hm1 _).ne'
      exact (hφ_cont.log (φ_pos (Set.mem_Ici.mp hm)).ne').continuousWithinAt
    · intro m hm
      rw [interior_Ici] at hm
      rw [(hderiv m hm).deriv]
      have hm_pos : 0 < m := hm
      have hm1_pos : 0 < m + 1 := by linarith
      have hlog4_ge : 2 * Real.log 2 ≤ Real.log (m + 4) := by
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
          rw [this, Real.log_pow]; norm_num
        rw [← h4]
        exact Real.log_le_log (by norm_num) (by linarith)
      have hden_ge : (m + 1) * (2 * Real.log 2) < (m + 4) * Real.log (m + 4) := by
        have h2l2 : 0 < 2 * Real.log 2 := by linarith [log_two_bounds.1]
        nlinarith
      have hinv : 1 / ((m + 4) * Real.log (m + 4)) < 1 / ((m + 1) * (2 * Real.log 2)) :=
        one_div_lt_one_div_of_lt (by positivity) hden_ge
      have hβ : 1 / ((m + 1) * (2 * Real.log 2)) < β_star / (m + 1) := by
        have h2l2 : 0 < 2 * Real.log 2 := by linarith [log_two_bounds.1]
        rw [div_lt_div_iff₀ (by positivity) hm1_pos]
        have := two_mul_β_star_mul_log_two_gt_one
        nlinarith
      linarith
  intro x hx y hy hxy
  have := hlog_anti hx hy hxy
  exact (Real.log_lt_log_iff (φ_pos hy) (φ_pos hx)).mp this

/-- `F(Λ) = Λ^{H2α} Ψ(Λ)` is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_cycleEnvelope :
    StrictMonoOn (fun Λ => Λ ^ H2α * Ψ Λ) (Set.Ioi 1) := by
  have hlog2_gt : ∀ Λ ∈ Set.Ioi (1 : ℝ), 0 < Real.logb 2 (Λ + 4) := by
    intro Λ hΛ
    exact Real.logb_pos (by norm_num) (by linarith [Set.mem_Ioi.mp hΛ])
  -- Show `Λ ↦ Λ^{H2α} / (log_2(Λ+4))^{β_*}` is strictly increasing, and `log_2(log_2(Λ+4)+4)` is strictly increasing.
  have hnum_mono : StrictMonoOn (fun Λ => Real.logb 2 (Real.logb 2 (Λ + 4) + 4)) (Set.Ioi 1) := by
    intro x hx y hy hxy
    have hx4 : 0 < x + 4 := by linarith [Set.mem_Ioi.mp hx]
    have h1 : Real.logb 2 (x + 4) < Real.logb 2 (y + 4) :=
      Real.logb_lt_logb (by norm_num) hx4 (by linarith)
    have h2 : 0 < Real.logb 2 (x + 4) + 4 := by linarith [hlog2_gt x hx]
    exact Real.logb_lt_logb (by norm_num) h2 (by linarith)
  have hcore_pos : ∀ Λ ∈ Set.Ioi (1 : ℝ), 0 < Λ ^ H2α / (Real.logb 2 (Λ + 4)) ^ β_star := by
    intro Λ hΛ
    have hΛpos : 0 < Λ := lt_trans zero_lt_one hΛ
    exact div_pos (Real.rpow_pos_of_pos hΛpos _) (Real.rpow_pos_of_pos (hlog2_gt Λ hΛ) _)
  have hcore_mono : StrictMonoOn (fun Λ => Λ ^ H2α / (Real.logb 2 (Λ + 4)) ^ β_star) (Set.Ioi 1) := by
    have hderiv : ∀ Λ ∈ Set.Ioi (1 : ℝ),
        HasDerivAt (fun x => Real.log (x ^ H2α / (Real.logb 2 (x + 4)) ^ β_star))
          (H2α / Λ - β_star / ((Λ + 4) * Real.log (Λ + 4))) Λ := by
      intro Λ hΛ
      have hΛpos : 0 < Λ := lt_trans zero_lt_one hΛ
      have hΛ4 : 0 < Λ + 4 := by linarith
      have hlΛ4 : 0 < Real.log (Λ + 4) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hEq : (fun x => Real.log (x ^ H2α / (Real.logb 2 (x + 4)) ^ β_star)) =ᶠ[nhds Λ]
          (fun x => H2α * Real.log x - β_star * (Real.log (Real.log (x + 4)) - Real.log (Real.log 2))) := by
        filter_upwards [eventually_gt_nhds hΛ] with x hx
        have hxpos : 0 < x := lt_trans zero_lt_one hx
        have hx4 : 0 < x + 4 := by linarith
        have hlx4 : 0 < Real.log (x + 4) := Real.log_pos (by linarith)
        have hlb : 0 < Real.logb 2 (x + 4) := div_pos hlx4 hl2
        rw [Real.log_div (Real.rpow_pos_of_pos hxpos _).ne' (Real.rpow_pos_of_pos hlb _).ne',
            Real.log_rpow hxpos, Real.log_rpow hlb]
        unfold Real.logb
        rw [Real.log_div hlx4.ne' hl2.ne']
      refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
      have hd1 : HasDerivAt (fun x => H2α * Real.log x) (H2α / Λ) Λ := by
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hΛpos.ne').const_mul H2α
      have hd2a : HasDerivAt (fun x => Real.log (x + 4)) (1 / (Λ + 4)) Λ := by
        simpa using ((hasDerivAt_id Λ).add_const (4 : ℝ)).log hΛ4.ne'
      have hd2b : HasDerivAt (fun x => Real.log (Real.log (x + 4)) - Real.log (Real.log 2))
          (1 / ((Λ + 4) * Real.log (Λ + 4))) Λ := by
        have := (hd2a.log hlΛ4.ne').sub_const (Real.log (Real.log 2))
        convert this using 1
        field_simp [hΛ4.ne', hlΛ4.ne']
      have hd2 := hd2b.const_mul β_star
      convert hd1.sub hd2 using 1
      ring
    have hlog_mono : StrictMonoOn
        (fun x => Real.log (x ^ H2α / (Real.logb 2 (x + 4)) ^ β_star)) (Set.Ioi 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi 1)
      · intro Λ hΛ
        exact (hderiv Λ hΛ).continuousAt.continuousWithinAt
      · intro Λ hΛ
        rw [interior_Ioi] at hΛ
        rw [(hderiv Λ hΛ).deriv]
        have hΛpos : 0 < Λ := lt_trans zero_lt_one hΛ
        have hlog5 : (3 / 2 : ℝ) < Real.log 5 := by
          -- log 5 > log 4 = 2 log 2 > 1.386; actually log(5) > log(e^{3/2}) since e^3 < 25!
          have he3 : Real.exp (3 / 2 : ℝ) < 5 := by
            have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 < 5 ^ 2 := by
              rw [← Real.exp_nat_mul]
              have h3 : (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) * (1 : ℝ) := by norm_num
              rw [h3, Real.exp_nat_mul]
              have : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
                pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
              linarith [show (2.72 : ℝ) ^ 3 < 5 ^ 2 by norm_num]
            nlinarith [Real.exp_pos (3 / 2 : ℝ)]
          have := Real.log_lt_log (Real.exp_pos _) he3
          rwa [Real.log_exp] at this
        have hlΛ4 : (3 / 2 : ℝ) < Real.log (Λ + 4) :=
          lt_trans hlog5 (Real.log_lt_log (by norm_num) (by linarith [Set.mem_Ioi.mp hΛ]))
        have hden : Λ * (3 / 2) < (Λ + 4) * Real.log (Λ + 4) := by nlinarith
        have hinv : β_star / ((Λ + 4) * Real.log (Λ + 4)) < β_star / (Λ * (3 / 2)) := by
          unfold β_star
          exact div_lt_div_of_pos_left (by norm_num) (by positivity) hden
        have hcmp : β_star / (Λ * (3 / 2)) < H2α / Λ := by
          rw [div_lt_div_iff₀ (by positivity) hΛpos]
          unfold β_star
          have := H2α_bounds.1
          nlinarith
        linarith
    intro x hx y hy hxy
    exact (Real.log_lt_log_iff (hcore_pos x hx) (hcore_pos y hy)).mp (hlog_mono hx hy hxy)
  intro x hx y hy hxy
  have hfac : ∀ Λ, Λ ^ H2α * Ψ Λ =
      (Λ ^ H2α / (Real.logb 2 (Λ + 4)) ^ β_star) * Real.logb 2 (Real.logb 2 (Λ + 4) + 4) := by
    intro Λ; unfold Ψ ψ; ring
  dsimp only
  rw [hfac x, hfac y]
  have h1 := hcore_mono hx hy hxy
  have h2 := hnum_mono hx hy hxy
  have hpos1 := hcore_pos x hx
  have hpos2 : 0 < Real.logb 2 (Real.logb 2 (x + 4) + 4) :=
    Real.logb_pos (by norm_num) (by linarith [hlog2_gt x hx])
  exact mul_lt_mul'' h1 h2 hpos1.le hpos2.le

end Paper2Formalization
