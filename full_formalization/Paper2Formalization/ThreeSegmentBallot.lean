import Paper2Formalization.Basic
import Paper2Formalization.PlungeInjection
import Paper2Formalization.Constants
import Paper2Formalization.LocalBinomial
import Paper2Formalization.BallotSurvival

/-!
# Section 3.4: Non-Asymptotic Three-Segment Ballot Bound (Proposition 3.3)

Formalizes Proposition 3.3 (`prop:ballot`) in full:
- Exact finite exponential tilt identity (3.2) and slope-cone inclusion `V_odd ⊆ E(c)`.
- Three-segment split `L = L₁ + L₂ + L₃` with `27(L₁ - 1) L₂ L₃ ≥ L²(L - 3)` (3.9).
- Exact level-set partition `E(c) = ⊔_m E_m` and independent 3-segment factorization.
- Uniform-in-`γ₀` reversed tail bound `∑_m θ^{-y_m}(y_m + 1 - α) ≤ Sigma_rev < 4.752280`.
- Certified constants `C_bal(316) ≤ 146.3245` and `C_bal(129) ≤ 147.3517`.
-/

namespace Paper2Formalization

open scoped Classical BigOperators
open Real Finset

/-! ### Exact Ballot Event `E(c)`, Tilt Identity (3.2), and `V_odd ⊆ E(c)` -/

/-- The ballot event `E(L, c) = {w ∈ {0,1}^L : w_0 = 1 and Z_t(w) ≥ -c for all 1 ≤ t ≤ L}`. -/
noncomputable def E_ballot (L : ℕ) (c : ℝ) : Finset (List Bool) :=
  (allWords L).filter (fun w => w.head? = some true ∧ survWalk false c L w)

/-- Pointwise exact exponential tilt identity:
`1 = wordWeight w * (2^{H_2(α) L} * θ^c * θ^{-(Z_L(w) + c)})`. -/
theorem pointwise_tilt_identity (L : ℕ) (c : ℝ) (w : List Bool) (hw : w.length = L) :
    (1 : ℝ) = wordWeight w * ((2 : ℝ) ^ (H2α * (L : ℝ)) * θ ^ c * θ ^ (-(Z_walk false L w + c))) := by
  have htake : w.take L = w := List.take_of_length_le hw.le
  have hZ : Z_walk false L w = (oddCount w : ℝ) - α * (L : ℝ) := by
    simp [Z_walk, htake]
  have hS_le : oddCount w ≤ L := by rw [← hw]; exact oddCount_le_length w
  have hlhs_pos : (0 : ℝ) < 1 := zero_lt_one
  have hrhs_pos : 0 < wordWeight w * ((2 : ℝ) ^ (H2α * (L : ℝ)) * θ ^ c * θ ^ (-(Z_walk false L w + c))) := by
    have h1 := wordWeight_pos w
    have h2 : 0 < (2 : ℝ) ^ (H2α * (L : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : 0 < θ ^ c := Real.rpow_pos_of_pos θ_pos _
    have h4 : 0 < θ ^ (-(Z_walk false L w + c)) := Real.rpow_pos_of_pos θ_pos _
    positivity
  apply Real.log_injOn_pos hlhs_pos hrhs_pos
  rw [Real.log_one]
  rw [Real.log_mul (wordWeight_pos w).ne'
        (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos θ_pos _))
          (Real.rpow_pos_of_pos θ_pos _)).ne',
      Real.log_mul (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos θ_pos _)).ne'
        (Real.rpow_pos_of_pos θ_pos _).ne',
      Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.rpow_pos_of_pos θ_pos _).ne']
  unfold wordWeight
  rw [hw, Real.log_mul (pow_pos α_pos _).ne' (pow_pos one_sub_α_pos _).ne',
      Real.log_pow, Real.log_pow,
      Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow θ_pos, Real.log_rpow θ_pos]
  rw [hZ, Nat.cast_sub hS_le]
  have hlogθ : Real.log θ = Real.log α - Real.log (1 - α) := by
    unfold θ; exact Real.log_div α_pos.ne' one_sub_α_pos.ne'
  rw [hlogθ]
  unfold H2α H2 Real.logb
  have hl2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hl2]
  ring

/-- Equation (3.2): Exact finite exponential tilt identity for `|E(L, c)|`. -/
theorem exact_tilt_identity (L : ℕ) (c : ℝ) :
    ((E_ballot L c).card : ℝ) =
      (2 : ℝ) ^ (H2α * (L : ℝ)) * θ ^ c *
        ∑ w ∈ E_ballot L c, wordWeight w * θ ^ (-(Z_walk false L w + c)) := by
  have hsum : ((E_ballot L c).card : ℝ) = ∑ _w ∈ E_ballot L c, (1 : ℝ) := by
    simp
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hlen : w.length = L := (mem_allWords_iff _ _).mp (Finset.mem_filter.mp hw).1
  have hpt := pointwise_tilt_identity L c w hlen
  rw [hpt]; ring

/-- Equation (3.1): Inclusion `V_odd(L, A_{k-s}, 2 A_k - 1, d) ⊆ E_ballot L c`
for any `c ≥ α(s + 1) + log_3(1 / (1 - ε_d))`. -/
theorem V_odd_subset_E_ballot (d : ℤ) (_hd_ge : -1 ≤ d)
    (L s A_low A_k : ℕ) (_hL : 1 ≤ L) (hA_low : 1 ≤ A_low) (hAk : A_k = 2 ^ s * A_low)
    (hcarry : max d 0 * (L : ℤ) < 3 * (A_low : ℤ))
    {c : ℝ} (hc : α * ((s : ℝ) + 1) +
        Real.logb 3 (1 / (1 - ((max d 0 : ℤ) : ℝ) * (L : ℝ) / (3 * (A_low : ℝ)))) ≤ c) :
    V_odd L A_low (2 * A_k - 1) d ⊆ E_ballot L c := by
  set ε : ℝ := ((max d 0 : ℤ) : ℝ) * (L : ℝ) / (3 * (A_low : ℝ))
  have hAlow_pos : (0 : ℝ) < (A_low : ℝ) := by exact_mod_cast (by omega : 0 < A_low)
  have hε_lt : ε < 1 := by
    dsimp only [ε]
    rw [div_lt_one (by positivity)]
    exact_mod_cast hcarry
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt
  have h2Ak_lt : ((2 * A_k - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (s + 1) * (A_low : ℝ) := by
    have hnat : 2 * A_k - 1 < 2 ^ (s + 1) * A_low := by
      have hpos : 1 ≤ 2 * A_k := by
        rw [hAk]; have := Nat.two_pow_pos s; nlinarith
      have hpow : 2 * (2 ^ s * A_low) = 2 ^ (s + 1) * A_low := by ring
      omega
    exact_mod_cast hnat
  intro w hw
  rw [mem_V_odd_iff] at hw
  rcases hw with ⟨hlen, hhead, hcone⟩
  simp only [E_ballot, Finset.mem_filter, mem_allWords_iff]
  refine ⟨hlen, hhead, fun t ht1 htL => ?_⟩
  have hct := hcone t ht1 htL
  have hpow3_gt : ((1 - ε) / (2 : ℝ) ^ (s + 1)) * (2 : ℝ) ^ t <
      (3 : ℝ) ^ oddCount (w.take t) := by
    by_cases hd1 : 1 ≤ d
    · simp only [hd1, ↓reduceIte] at hct
      have hmax : max d 0 = d := max_eq_left (by omega)
      have hctR : (3 * (A_low : ℝ) - (d : ℝ) * (L : ℝ)) * (2 : ℝ) ^ t ≤
          3 * ((2 * A_k - 1 : ℕ) : ℝ) * (3 : ℝ) ^ oddCount (w.take t) := by
        exact_mod_cast hct
      have hε_eq : 3 * (A_low : ℝ) - (d : ℝ) * (L : ℝ) = 3 * (A_low : ℝ) * (1 - ε) := by
        dsimp only [ε]; rw [hmax]; field_simp [hAlow_pos.ne']
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ oddCount (w.take t) := by positivity
      have hstrict : 3 * ((2 * A_k - 1 : ℕ) : ℝ) * (3 : ℝ) ^ oddCount (w.take t) <
          3 * ((2 : ℝ) ^ (s + 1) * (A_low : ℝ)) * (3 : ℝ) ^ oddCount (w.take t) := by
        have h1 : 3 * ((2 * A_k - 1 : ℕ) : ℝ) < 3 * ((2 : ℝ) ^ (s + 1) * (A_low : ℝ)) := by linarith
        exact mul_lt_mul_of_pos_right h1 h3pos
      have hlt2 : (3 * (A_low : ℝ) * (1 - ε)) * (2 : ℝ) ^ t <
          3 * ((2 : ℝ) ^ (s + 1) * (A_low : ℝ)) * (3 : ℝ) ^ oddCount (w.take t) := by
        rw [hε_eq] at hctR; exact lt_of_le_of_lt hctR hstrict
      have hdiv_pos : (0 : ℝ) < 3 * (A_low : ℝ) * (2 : ℝ) ^ (s + 1) := by positivity
      have hlt3 : (3 * (A_low : ℝ) * (2 : ℝ) ^ (s + 1)) * (((1 - ε) / (2 : ℝ) ^ (s + 1)) * (2 : ℝ) ^ t) <
          (3 * (A_low : ℝ) * (2 : ℝ) ^ (s + 1)) * (3 : ℝ) ^ oddCount (w.take t) := by
        have hl : (3 * (A_low : ℝ) * (2 : ℝ) ^ (s + 1)) * (((1 - ε) / (2 : ℝ) ^ (s + 1)) * (2 : ℝ) ^ t) =
            (3 * (A_low : ℝ) * (1 - ε)) * (2 : ℝ) ^ t := by
          have : (2 : ℝ) ^ (s + 1) ≠ 0 := by positivity
          field_simp [this]; ring
        linarith
      exact lt_of_mul_lt_mul_left hlt3 hdiv_pos.le
    · simp only [hd1, ↓reduceIte] at hct
      have hmax : max d 0 = 0 := max_eq_right (by omega)
      have hε0 : ε = 0 := by simp [ε, hmax]
      have hctR : (A_low : ℝ) * (2 : ℝ) ^ t ≤
          ((2 * A_k - 1 : ℕ) : ℝ) * (3 : ℝ) ^ oddCount (w.take t) := by
        exact_mod_cast hct
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ oddCount (w.take t) := by positivity
      have hstrict : ((2 * A_k - 1 : ℕ) : ℝ) * (3 : ℝ) ^ oddCount (w.take t) <
          ((2 : ℝ) ^ (s + 1) * (A_low : ℝ)) * (3 : ℝ) ^ oddCount (w.take t) :=
        mul_lt_mul_of_pos_right h2Ak_lt h3pos
      have hlt2 : (A_low : ℝ) * (2 : ℝ) ^ t <
          ((2 : ℝ) ^ (s + 1) * (A_low : ℝ)) * (3 : ℝ) ^ oddCount (w.take t) :=
        lt_of_le_of_lt hctR hstrict
      rw [hε0, sub_zero]
      have hdiv_pos : (0 : ℝ) < (A_low : ℝ) * (2 : ℝ) ^ (s + 1) := by positivity
      have hlt3 : ((A_low : ℝ) * (2 : ℝ) ^ (s + 1)) * ((1 / (2 : ℝ) ^ (s + 1)) * (2 : ℝ) ^ t) <
          ((A_low : ℝ) * (2 : ℝ) ^ (s + 1)) * (3 : ℝ) ^ oddCount (w.take t) := by
        have hl : ((A_low : ℝ) * (2 : ℝ) ^ (s + 1)) * ((1 / (2 : ℝ) ^ (s + 1)) * (2 : ℝ) ^ t) =
            (A_low : ℝ) * (2 : ℝ) ^ t := by
          have : (2 : ℝ) ^ (s + 1) ≠ 0 := by positivity
          field_simp [this]; ring
        linarith
      exact lt_of_mul_lt_mul_left hlt3 hdiv_pos.le
  -- Take `Real.log` of `hpow3_gt` and divide by `Real.log 3 > 0`
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_lt := Real.log_lt_log (by positivity) hpow3_gt
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div h1mε_pos.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog_lt
  have hdiv_lt := (div_lt_div_iff_of_pos_right hl3_pos).mpr hlog_lt
  have hZ_gt : -(α * ((s : ℝ) + 1) + Real.logb 3 (1 / (1 - ε))) < Z_walk false t w := by
    unfold Z_walk
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [one_div, Real.logb_inv]
    unfold α Real.logb at *
    have hl3 : Real.log 3 ≠ 0 := hl3_pos.ne'
    have hL : (Real.log (1 - ε) - ↑(s + 1) * Real.log 2 + ↑t * Real.log 2) / Real.log 3 =
        Real.log (1 - ε) / Real.log 3 - ((s : ℝ) + 1) * (Real.log 2 / Real.log 3) +
        (t : ℝ) * (Real.log 2 / Real.log 3) := by
      push_cast; field_simp [hl3]
    have hR : (↑(oddCount (w.take t)) * Real.log 3) / Real.log 3 = (oddCount (w.take t) : ℝ) := by
      field_simp [hl3]
    rw [hL, hR] at hdiv_lt
    linarith
  linarith

/-! ### Three-Segment Split Inequality (eq. (3.9)) -/

/-- Equation (3.9): `27 (L₁ - 1) L₂ L₃ ≥ L² (L - 3)` for all `L ≥ 4`. -/
theorem three_seg_prod_ge (L : ℕ) (hL : 4 ≤ L) :
    L * L * (L - 3) ≤ 27 * ((L - 1) / 3) * (L / 3) * ((L + 1) / 3) := by
  set q := L / 3
  have hdiv := Nat.div_add_mod L 3
  have hmod : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hLq : L = 3 * q := by omega
    have h1' : (L - 1) / 3 = q - 1 := by omega
    have h3' : (L + 1) / 3 = q := by omega
    have hq1 : 1 ≤ q := by omega
    rw [h1', h3', hLq]
    have hZ : ((3 * q) * (3 * q) * (3 * q - 3) : ℤ) ≤ 27 * (q - 1 : ℤ) * q * q := by
      have : (3 * q - 3 : ℤ) = 3 * ((q : ℤ) - 1) := by ring
      nlinarith
    zify [hq1, (by omega : 3 ≤ 3 * q)]
    linarith
  · have hLq : L = 3 * q + 1 := by omega
    have h1' : (L - 1) / 3 = q := by omega
    have h3' : (L + 1) / 3 = q := by omega
    have hq1 : 1 ≤ q := by omega
    rw [h1', h3', hLq]
    zify [(by omega : 3 ≤ 3 * q + 1)]
    nlinarith
  · have hLq : L = 3 * q + 2 := by omega
    have h1' : (L - 1) / 3 = q := by omega
    have h3' : (L + 1) / 3 = q + 1 := by omega
    have hq1 : 1 ≤ q := by omega
    rw [h1', h3', hLq]
    zify [(by omega : 3 ≤ 3 * q + 2)]
    nlinarith

private theorem three_seg_sqrt_le (L L_min : ℕ) (hmin : 10 ≤ L_min) (hL : L_min ≤ L) :
    1 / Real.sqrt ((((L - 1) / 3 : ℕ) : ℝ) * ((L / 3 : ℕ) : ℝ) * (((L + 1) / 3 : ℕ) : ℝ)) ≤
      Real.sqrt (27 * (L_min : ℝ) / ((L_min : ℝ) - 3)) / (L : ℝ) ^ ((3 : ℝ) / 2) := by
  have hL4 : 4 ≤ L := by omega
  have hprod_nat := three_seg_prod_ge L hL4
  have hL1_pos : (0 : ℝ) < (((L - 1) / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (L - 1) / 3)
  have hL2_pos : (0 : ℝ) < ((L / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L / 3)
  have hL3_pos : (0 : ℝ) < (((L + 1) / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (L + 1) / 3)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLmin_pos : (0 : ℝ) < (L_min : ℝ) := by exact_mod_cast (by omega : 0 < L_min)
  have hLmin3_pos : (0 : ℝ) < (L_min : ℝ) - 3 := by
    have h10 : (10 : ℝ) ≤ (L_min : ℝ) := by exact_mod_cast hmin
    linarith
  have hL3_le : (L : ℝ) - 3 ≥ (L : ℝ) * (((L_min : ℝ) - 3) / (L_min : ℝ)) := by
    have hLe : (L_min : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have : (L : ℝ) - 3 - (L : ℝ) * (((L_min : ℝ) - 3) / (L_min : ℝ)) =
        3 * ((L : ℝ) - (L_min : ℝ)) / (L_min : ℝ) := by field_simp [hLmin_pos.ne']; ring
    have hnn : 0 ≤ 3 * ((L : ℝ) - (L_min : ℝ)) / (L_min : ℝ) := by
      exact div_nonneg (by linarith) hLmin_pos.le
    linarith
  have hprodR : (L : ℝ) ^ 2 * ((L : ℝ) - 3) ≤
      27 * (((L - 1) / 3 : ℕ) : ℝ) * ((L / 3 : ℕ) : ℝ) * (((L + 1) / 3 : ℕ) : ℝ) := by
    have hcast : ((L * L * (L - 3) : ℕ) : ℝ) ≤
        ((27 * ((L - 1) / 3) * (L / 3) * ((L + 1) / 3) : ℕ) : ℝ) := by exact_mod_cast hprod_nat
    push_cast [Nat.cast_sub (by omega : 3 ≤ L)] at hcast
    linarith [show (L : ℝ) * (L : ℝ) = (L : ℝ) ^ 2 by ring]
  have hcube_eq : (L : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt ((L : ℝ) ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L : ℝ) 3, ← Real.rpow_mul hL_pos.le]
    norm_num
  rw [hcube_eq, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have h1 : (L : ℝ) ^ 3 * (((L_min : ℝ) - 3) / (L_min : ℝ)) ≤ (L : ℝ) ^ 2 * ((L : ℝ) - 3) := by
    have := mul_le_mul_of_nonneg_left hL3_le (sq_nonneg (L : ℝ))
    linarith [show (L : ℝ) ^ 2 * ((L : ℝ) * (((L_min : ℝ) - 3) / (L_min : ℝ))) =
        (L : ℝ) ^ 3 * (((L_min : ℝ) - 3) / (L_min : ℝ)) by ring]
  have h2 := le_trans h1 hprodR
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (L_min : ℝ) / ((L_min : ℝ) - 3))
  have hL_simp : (L_min : ℝ) / ((L_min : ℝ) - 3) * ((L : ℝ) ^ 3 * (((L_min : ℝ) - 3) / (L_min : ℝ))) =
      (L : ℝ) ^ 3 := by field_simp [hLmin_pos.ne', hLmin3_pos.ne']; ring
  have hR_simp : (L_min : ℝ) / ((L_min : ℝ) - 3) *
        (27 * (((L - 1) / 3 : ℕ) : ℝ) * ((L / 3 : ℕ) : ℝ) * (((L + 1) / 3 : ℕ) : ℝ)) =
      27 * (L_min : ℝ) / ((L_min : ℝ) - 3) *
        ((((L - 1) / 3 : ℕ) : ℝ) * ((L / 3 : ℕ) : ℝ) * (((L + 1) / 3 : ℕ) : ℝ)) := by ring
  rw [hL_simp, hR_simp] at h3
  exact h3

/-! ### Uniform-in-`γ₀` Reversed Tail Bound `≤ Sigma_rev` -/

private theorem m0_bound {γ₀ : ℝ} (h0 : 0 ≤ γ₀) (h1 : γ₀ ≤ 1) :
    θ ^ (-γ₀) * (γ₀ + 1 - α) ≤ qθ * (2 - α) := by
  let g : ℝ → ℝ := fun x => θ ^ (-x) * (x + 1 - α)
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (θ ^ (-x) * (1 - (x + 1 - α) * Real.log θ)) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ => θ ^ (-t)) (θ ^ (-x) * Real.log θ * (-1)) x := by
      have heq : (fun t : ℝ => θ ^ (-t)) = fun t : ℝ => Real.exp (Real.log θ * (-t)) := by
        ext t; exact Real.rpow_def_of_pos θ_pos (-t)
      rw [heq]
      have harg : HasDerivAt (fun t : ℝ => Real.log θ * (-t)) (Real.log θ * (-1)) x :=
        (hasDerivAt_id x).neg.const_mul (Real.log θ)
      have hexp := harg.exp
      rw [← Real.rpow_def_of_pos θ_pos (-x)] at hexp
      convert hexp using 1; ring
    have hd2 : HasDerivAt (fun t : ℝ => t + 1 - α) 1 x := by
      simpa using ((hasDerivAt_id x).add_const (1 : ℝ)).sub_const α
    convert hd1.mul hd2 using 1; ring
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
      rw [(hderiv x hx_mem).deriv]
      have hpos : 0 < θ ^ (-x) := Real.rpow_pos_of_pos θ_pos _
      have hx1 : x + 1 - α ≤ 2 - α := by linarith [hx_mem.2]
      have h2mα : 2 - α < 1369070247 / 10 ^ 9 := by linarith [α_bounds.1]
      have hlθ := log_θ_bounds.2
      have hprod : (x + 1 - α) * Real.log θ < 1 := by
        have h1' : (x + 1 - α) * Real.log θ ≤ (2 - α) * Real.log θ :=
          mul_le_mul_of_nonneg_right hx1 (by linarith [log_θ_bounds.1])
        have h2' : (2 - α) * Real.log θ < (1369070247 / 10 ^ 9 : ℝ) * (53620754 / 10 ^ 8 : ℝ) :=
          mul_lt_mul'' h2mα hlθ (by linarith [one_sub_α_pos]) (by linarith [log_θ_bounds.1])
        linarith
      exact mul_nonneg hpos.le (by linarith)
  have hle := hmono ⟨h0, h1⟩ ⟨by norm_num, le_rfl⟩ h1
  dsimp only [g] at hle
  have hq : θ ^ (-(1 : ℝ)) = qθ := by unfold qθ; rw [Real.rpow_neg_one]
  rw [hq, show (1 : ℝ) + 1 - α = 2 - α by ring] at hle
  exact hle

private theorem m1_bound {γ₀ : ℝ} (h0 : 0 ≤ γ₀) :
    θ ^ (-(1 + γ₀)) * (2 + γ₀ - α) ≤ θ ^ (1 - α) / (Real.exp 1 * Real.log θ) := by
  have hlθ_pos : 0 < Real.log θ := lt_trans (by norm_num) log_θ_bounds.1
  set t : ℝ := (2 + γ₀ - α) * Real.log θ
  have ht_pos : 0 < t := mul_pos (by linarith [α_lt_one]) hlθ_pos
  have hexp_t : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  have hte : t * Real.exp (-t) ≤ 1 / Real.exp 1 := by
    rw [Real.exp_sub] at hexp_t
    have hmul := mul_le_mul_of_nonneg_right hexp_t (Real.exp_pos (-t)).le
    have hcancel : Real.exp t / Real.exp 1 * Real.exp (-t) = 1 / Real.exp 1 := by
      rw [div_mul_eq_mul_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have heq : θ ^ (-(1 + γ₀)) * (2 + γ₀ - α) = (θ ^ (1 - α) / Real.log θ) * (t * Real.exp (-t)) := by
    rw [Real.rpow_def_of_pos θ_pos, Real.rpow_def_of_pos θ_pos]
    dsimp only [t]
    rw [show Real.exp (Real.log θ * (1 - α)) / Real.log θ *
          ((2 + γ₀ - α) * Real.log θ * Real.exp (-((2 + γ₀ - α) * Real.log θ))) =
        (2 + γ₀ - α) * (Real.exp (Real.log θ * (1 - α)) * Real.exp (-((2 + γ₀ - α) * Real.log θ))) by
      field_simp [hlθ_pos.ne']; ring]
    rw [← Real.exp_add]
    have hexp_eq : Real.log θ * (1 - α) + -((2 + γ₀ - α) * Real.log θ) = Real.log θ * -(1 + γ₀) := by ring
    rw [hexp_eq]; ring
  rw [heq]
  have hfac_pos : 0 < θ ^ (1 - α) / Real.log θ := div_pos (Real.rpow_pos_of_pos θ_pos _) hlθ_pos
  calc
    θ ^ (1 - α) / Real.log θ * (t * Real.exp (-t))
        ≤ θ ^ (1 - α) / Real.log θ * (1 / Real.exp 1) :=
          mul_le_mul_of_nonneg_left hte hfac_pos.le
    _ = θ ^ (1 - α) / (Real.exp 1 * Real.log θ) := by ring

private theorem m_ge2_term_bound {γ₀ : ℝ} (h0 : 0 ≤ γ₀) (m : ℕ) (hm : 2 ≤ m) :
    θ ^ (-((m : ℝ) + γ₀)) * ((m : ℝ) + γ₀ + 1 - α) ≤ ((m : ℝ) + 1 - α) * qθ ^ m := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden_pos : 0 < (m : ℝ) + 1 - α := by linarith [α_lt_one]
  have hlθ := log_θ_bounds.1
  have h3mα : 2369070246 / 10 ^ 9 < (m : ℝ) + 1 - α := by linarith [α_bounds.2]
  have hprod_gt1 : 1 < ((m : ℝ) + 1 - α) * Real.log θ := by
    have := mul_lt_mul'' h3mα hlθ (by norm_num) (by norm_num)
    linarith
  have hdiv_le : γ₀ / ((m : ℝ) + 1 - α) ≤ γ₀ * Real.log θ := by
    rw [div_le_iff₀ hden_pos]
    have := mul_le_mul_of_nonneg_left hprod_gt1.le h0
    linarith
  have hexp1 : 1 + γ₀ / ((m : ℝ) + 1 - α) ≤ θ ^ γ₀ := by
    calc
      1 + γ₀ / ((m : ℝ) + 1 - α) ≤ Real.exp (γ₀ / ((m : ℝ) + 1 - α)) := by
        linarith [Real.add_one_le_exp (γ₀ / ((m : ℝ) + 1 - α))]
      _ ≤ Real.exp (γ₀ * Real.log θ) := Real.exp_le_exp.mpr hdiv_le
      _ = θ ^ γ₀ := by rw [Real.rpow_def_of_pos θ_pos, mul_comm]
  have hmul : (m : ℝ) + γ₀ + 1 - α ≤ ((m : ℝ) + 1 - α) * θ ^ γ₀ := by
    have := mul_le_mul_of_nonneg_left hexp1 hden_pos.le
    have hL : ((m : ℝ) + 1 - α) * (1 + γ₀ / ((m : ℝ) + 1 - α)) = (m : ℝ) + γ₀ + 1 - α := by
      field_simp [hden_pos.ne']; ring
    linarith
  have hpow_eq : θ ^ (-((m : ℝ) + γ₀)) = qθ ^ m * θ ^ (-γ₀) := by
    rw [neg_add, Real.rpow_add θ_pos, Real.rpow_neg θ_pos.le, Real.rpow_natCast]
    unfold qθ; rw [inv_pow]
  rw [hpow_eq]
  have hcancel : θ ^ (-γ₀) * θ ^ γ₀ = 1 := by
    rw [← Real.rpow_add θ_pos, neg_add_cancel, Real.rpow_zero]
  calc
    qθ ^ m * θ ^ (-γ₀) * ((m : ℝ) + γ₀ + 1 - α)
        ≤ qθ ^ m * θ ^ (-γ₀) * (((m : ℝ) + 1 - α) * θ ^ γ₀) :=
          mul_le_mul_of_nonneg_left hmul (mul_nonneg (pow_nonneg qθ_pos.le m) (Real.rpow_pos_of_pos θ_pos _).le)
    _ = ((m : ℝ) + 1 - α) * qθ ^ m * (θ ^ (-γ₀) * θ ^ γ₀) := by ring
    _ = ((m : ℝ) + 1 - α) * qθ ^ m := by rw [hcancel, mul_one]

/-- Exact finite geometric sum bound for `∑_{m=0}^{N-1} (m + 1 - α) q^m`. -/
private theorem finite_arith_geom_sum_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, ((m : ℝ) + 1 - α) * q ^ m ≤
      q / (1 - q) ^ 2 + (1 - α) / (1 - q) := by
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have hsum_m : (1 - q) ^ 2 * ∑ m ∈ Finset.range N, (m : ℝ) * q ^ m =
      q - (N : ℝ) * q ^ N + ((N : ℝ) - 1) * q ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; rw [pow_succ, pow_succ]
      ring
  have hsum_geom : ∑ m ∈ Finset.range N, q ^ m = (1 - q ^ N) / (1 - q) := by
    have := geom_sum_eq hq1.ne N
    rw [this]; field_simp [h1mq.ne', (sub_ne_zero.mpr hq1.ne)]; ring
  have h1 : ∑ m ∈ Finset.range N, q ^ m ≤ 1 / (1 - q) := by
    rw [hsum_geom]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le N]) h1mq.le
  have h2 : ∑ m ∈ Finset.range N, (m : ℝ) * q ^ m ≤ q / (1 - q) ^ 2 := by
    rw [le_div_iff₀ (pow_pos h1mq 2), mul_comm, hsum_m]
    have hdiff : -((N : ℝ) * q ^ N) + ((N : ℝ) - 1) * q ^ (N + 1) =
        -(q ^ N * ((N : ℝ) * (1 - q) + q)) := by rw [pow_succ]; ring
    have hnn : 0 ≤ q ^ N * ((N : ℝ) * (1 - q) + q) := by positivity
    linarith
  have hsplit : ∑ m ∈ Finset.range N, ((m : ℝ) + 1 - α) * q ^ m =
      (∑ m ∈ Finset.range N, (m : ℝ) * q ^ m) + (1 - α) * (∑ m ∈ Finset.range N, q ^ m) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsplit]
  have h1' := mul_le_mul_of_nonneg_left h1 one_sub_α_pos.le
  have : (1 - α) * (1 / (1 - q)) = (1 - α) / (1 - q) := by ring
  linarith

/-- Uniform-in-`γ₀` finite reversed tail sum bound `≤ Sigma_rev`. -/
theorem reversed_tail_sum_le_Sigma_rev {γ₀ : ℝ} (h0 : 0 ≤ γ₀) (h1 : γ₀ ≤ 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, θ ^ (-((m : ℝ) + γ₀)) * ((m : ℝ) + γ₀ + 1 - α) ≤ Sigma_rev := by
  have hterm_nn : ∀ m : ℕ, 0 ≤ θ ^ (-((m : ℝ) + γ₀)) * ((m : ℝ) + γ₀ + 1 - α) := fun m =>
    mul_nonneg (Real.rpow_pos_of_pos θ_pos _).le (by linarith [@Nat.cast_nonneg ℝ _ m, α_lt_one])
  have hle_max : ∑ m ∈ Finset.range N, θ ^ (-((m : ℝ) + γ₀)) * ((m : ℝ) + γ₀ + 1 - α) ≤
      ∑ m ∈ Finset.range (max N 2), θ ^ (-((m : ℝ) + γ₀)) * ((m : ℝ) + γ₀ + 1 - α) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N 2))
      (fun m _ _ => hterm_nn m)
  refine le_trans hle_max ?_
  set M := max N 2
  have hM2 : 2 ≤ M := le_max_right N 2
  have hsplit : ∑ m ∈ Finset.range M, θ ^ (-((m : ℝ) + γ₀)) * ((m : ℝ) + γ₀ + 1 - α) =
      θ ^ (-γ₀) * (γ₀ + 1 - α) +
      θ ^ (-(1 + γ₀)) * (2 + γ₀ - α) +
      ∑ m ∈ Finset.Ico 2 M, θ ^ (-((m : ℝ) + γ₀)) * ((m : ℝ) + γ₀ + 1 - α) := by
    have hrange : Finset.range M = Finset.range 2 ∪ Finset.Ico 2 M := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_union (by rw [Finset.disjoint_left]; intro m h1' h2'; simp at h1' h2'; omega)]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, show (1 : ℝ) + γ₀ + 1 - α = 2 + γ₀ - α by ring]
  rw [hsplit]
  have hb0 := m0_bound h0 h1
  have hb1 := m1_bound h0
  have hb2 : ∑ m ∈ Finset.Ico 2 M, θ ^ (-((m : ℝ) + γ₀)) * ((m : ℝ) + γ₀ + 1 - α) ≤
      qθ / (1 - qθ) ^ 2 + (1 - α) / (1 - qθ) - (1 - α) - (2 - α) * qθ := by
    have hle_q : ∑ m ∈ Finset.Ico 2 M, θ ^ (-((m : ℝ) + γ₀)) * ((m : ℝ) + γ₀ + 1 - α) ≤
        ∑ m ∈ Finset.Ico 2 M, ((m : ℝ) + 1 - α) * qθ ^ m :=
      Finset.sum_le_sum fun m hm => m_ge2_term_bound h0 m (Finset.mem_Ico.mp hm).1
    have htot := finite_arith_geom_sum_le qθ_pos qθ_lt_one M
    have hrange2 : Finset.range M = Finset.range 2 ∪ Finset.Ico 2 M := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hrange2, Finset.sum_union (by rw [Finset.disjoint_left]; intro m h1' h2'; simp at h1' h2'; omega),
        Finset.sum_range_succ, Finset.sum_range_one] at htot
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, Nat.cast_one, pow_one] at htot
    linarith [show (1 : ℝ) + 1 - α = 2 - α by ring]
  have h1mq_ne : 1 - qθ ≠ 0 := (sub_pos.mpr qθ_lt_one).ne'
  have hSig_eq : Sigma_rev = qθ * (2 - α) + θ ^ (1 - α) / (Real.exp 1 * Real.log θ) +
      (qθ / (1 - qθ) ^ 2 + (1 - α) / (1 - qθ) - (1 - α) - (2 - α) * qθ) := by
    unfold Sigma_rev; field_simp [h1mq_ne]; ring
  rw [hSig_eq]
  linarith

/-! ### Proposition 3.3: Main Three-Segment Ballot Bound -/

/-- Exact analytic ballot constant `C_bal_raw(L_min)` prior to `10^{-6}` ceiling. -/
noncomputable def C_bal_raw (L_min : ℕ) : ℝ :=
  Real.sqrt (27 * (L_min : ℝ) / ((L_min : ℝ) - 3)) * α * C_B_fwd * C_loc * C_B_rev * Sigma_rev

/-- Proposition 3.3 (`prop:ballot`): Non-asymptotic three-segment ballot bound for `|E(L, c)|`. -/
theorem three_segment_ballot_bound (L L_min : ℕ) (hmin : 10 ≤ L_min) (hL : L_min ≤ L)
    {c : ℝ} (hc : 0 ≤ c) :
    ((E_ballot L c).card : ℝ) ≤
      C_bal_raw L_min * ((c + 1) / (L : ℝ) ^ ((3 : ℝ) / 2)) *
        (2 : ℝ) ^ (H2α * (L : ℝ)) * θ ^ c := by
  rw [exact_tilt_identity L c]
  set L₁ : ℕ := (L - 1) / 3 + 1
  set L₂ : ℕ := L / 3
  set L₃ : ℕ := (L + 1) / 3
  have hLsum : L₁ + L₂ + L₃ = L := by dsimp only [L₁, L₂, L₃]; omega
  have hL1_ge2 : 2 ≤ L₁ := by dsimp only [L₁]; omega
  have hL2_pos : 1 ≤ L₂ := by dsimp only [L₂]; omega
  have hL3_pos : 1 ≤ L₃ := by dsimp only [L₃]; omega
  set r₀ : ℤ := Int.ceil (α * (L : ℝ) - c)
  set γ₀ : ℝ := (r₀ : ℝ) - (α * (L : ℝ) - c)
  have hγ₀_ge : 0 ≤ γ₀ := sub_nonneg.mpr (Int.le_ceil _)
  have hγ₀_lt : γ₀ < 1 := by
    have := Int.ceil_lt_add_one (α * (L : ℝ) - c)
    dsimp only [γ₀, r₀]; linarith
  -- Partition `E_ballot L c` by `m(w) = Nat.floor (Z_walk false L w + c) ∈ range M_top`
  set M_top : ℕ := Nat.floor ((L : ℝ) + c) + 1
  let mfun : List Bool → ℕ := fun w => Nat.floor (Z_walk false L w + c)
  have hmaps : ∀ w ∈ E_ballot L c, mfun w ∈ Finset.range M_top := by
    intro w hw
    have hlen : w.length = L := (mem_allWords_iff _ _).mp (Finset.mem_filter.mp hw).1
    have htake : w.take L = w := List.take_of_length_le hlen.le
    have hodd : (oddCount w : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by rw [← hlen]; exact oddCount_le_length w)
    have hZ_le : Z_walk false L w + c ≤ (L : ℝ) + c := by
      unfold Z_walk; simp only [Bool.false_eq_true, ↓reduceIte]; rw [htake]
      linarith [mul_nonneg α_pos.le (Nat.cast_nonneg L)]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hZ_le))
  -- On fiber `mfun w = m`, `oddCount w = r₀ + m` and `Z_L(w) + c = m + γ₀`!
  have hfiber_val : ∀ m ∈ Finset.range M_top, ∀ w ∈ (E_ballot L c).filter (fun w => mfun w = m),
      ((oddCount w : ℤ) = r₀ + (m : ℤ)) ∧ Z_walk false L w + c = (m : ℝ) + γ₀ := by
    intro m _ w hw
    have hwE := (Finset.mem_filter.mp hw).1
    have hmw := (Finset.mem_filter.mp hw).2
    have hlen : w.length = L := (mem_allWords_iff _ _).mp (Finset.mem_filter.mp hwE).1
    have hsurv := (Finset.mem_filter.mp hwE).2.2
    have hZnn : 0 ≤ Z_walk false L w + c := by
      have := hsurv L (by omega) le_rfl; linarith
    have hm_le : (m : ℝ) ≤ Z_walk false L w + c := by
      rw [← hmw]; exact Nat.floor_le hZnn
    have hm_lt : Z_walk false L w + c < (m : ℝ) + 1 := by
      rw [← hmw]; exact Nat.lt_floor_add_one _
    have htake : w.take L = w := List.take_of_length_le hlen.le
    have hZeq : Z_walk false L w = (oddCount w : ℝ) - α * (L : ℝ) := by
      simp [Z_walk, htake]
    rw [hZeq] at hm_le hm_lt
    have hr_ge : r₀ + (m : ℤ) ≤ (oddCount w : ℤ) := by
      have h1 : α * (L : ℝ) - c ≤ ((oddCount w : ℤ) - (m : ℤ) : ℤ) := by push_cast; linarith
      have h2 := Int.ceil_le.mpr h1
      dsimp only [r₀]; omega
    have hr_le : (oddCount w : ℤ) ≤ r₀ + (m : ℤ) := by
      have h1 : (r₀ : ℝ) < α * (L : ℝ) - c + 1 := Int.ceil_lt_add_one _
      have h2 : ((oddCount w : ℤ) : ℝ) < ((r₀ + (m : ℤ) : ℤ) : ℝ) + 1 := by
        push_cast; linarith [Int.le_ceil (α * (L : ℝ) - c)]
      have h3 : (oddCount w : ℤ) < r₀ + (m : ℤ) + 1 := by exact_mod_cast h2
      omega
    have hr_eq : (oddCount w : ℤ) = r₀ + (m : ℤ) := le_antisymm hr_le hr_ge
    refine ⟨hr_eq, ?_⟩
    rw [hZeq]
    have hrR : (oddCount w : ℝ) = (r₀ : ℝ) + (m : ℝ) := by exact_mod_cast hr_eq
    dsimp only [γ₀]
    linarith
  -- Segment 1 bound: `P_α(A) ≤ C_B_fwd * α * (c + 1) / √(L₁ - 1)`
  set A_seg := (allWords L₁).filter (fun u => u.head? = some true ∧ survWalk false c L₁ u)
  have hSeg1 : ∑ u ∈ A_seg, wordWeight u ≤
      C_B_fwd * (α * (c + 1)) / Real.sqrt (((L₁ - 1 : ℕ) : ℝ)) := by
    have hL1_succ : L₁ = (L₁ - 1) + 1 := by omega
    have hbij : A_seg = ((allWords (L₁ - 1)).filter (survWalk false (c + 1 - α) (L₁ - 1))).image (List.cons true) := by
      ext u
      simp only [A_seg, Finset.mem_filter, Finset.mem_image, mem_allWords_iff]
      constructor
      · rintro ⟨hlen, hhead, hsurv⟩
        cases u with
        | nil => simp at hhead
        | cons b u' =>
          have hb : b = true := by simpa using hhead
          subst hb
          refine ⟨u', ⟨by simp at hlen; omega, fun t ht1 htle => ?_⟩, rfl⟩
          have hs := hsurv (t + 1) (by omega) (by omega)
          have hZ : Z_walk false (t + 1) (true :: u') = (1 - α) + Z_walk false t u' := by
            unfold Z_walk
            simp only [Bool.false_eq_true, ↓reduceIte, List.take_succ_cons, oddCount_cons_true]
            push_cast; ring
          rw [hZ] at hs; linarith
      · rintro ⟨u', ⟨hlen, hsurv'⟩, rfl⟩
        refine ⟨by rw [List.length_cons, hlen]; omega, rfl, fun t ht1 htle => ?_⟩
        cases t with
        | zero => omega
        | succ t' =>
          have hZ : Z_walk false (t' + 1) (true :: u') = (1 - α) + Z_walk false t' u' := by
            unfold Z_walk
            simp only [Bool.false_eq_true, ↓reduceIte, List.take_succ_cons, oddCount_cons_true]
            push_cast; ring
          rw [hZ]
          by_cases ht0 : t' = 0
          · subst ht0; simp; linarith [one_sub_α_pos]
          · have hs := hsurv' t' (by omega) (by omega)
            linarith
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
    have hwt : ∀ u' ∈ (allWords (L₁ - 1)).filter (survWalk false (c + 1 - α) (L₁ - 1)),
        wordWeight (true :: u') = α * wordWeight u' := fun u' _ => wordWeight_cons_true u'
    rw [Finset.sum_congr rfl hwt, ← Finset.mul_sum, ← probA_eq_sum_filter]
    have hpf := p_fwd_le (L₁ - 1) (by omega) (by linarith [one_sub_α_pos] : 0 ≤ c + 1 - α)
    have hmul := mul_le_mul_of_nonneg_left hpf α_pos.le
    calc
      α * p_fwd (L₁ - 1) (c + 1 - α)
          ≤ α * (C_B_fwd * (c + 1 - α + α) / Real.sqrt (((L₁ - 1 : ℕ) : ℝ))) := hmul
      _ = C_B_fwd * (α * (c + 1)) / Real.sqrt (((L₁ - 1 : ℕ) : ℝ)) := by ring
  -- Segment 3 + Segment 2 + Segment 1 factorization on each fiber `E_m`
  have hfiber_prob : ∀ m ∈ Finset.range M_top,
      ∑ w ∈ (E_ballot L c).filter (fun w => mfun w = m), wordWeight w ≤
        (α * C_B_fwd * C_loc * C_B_rev /
          Real.sqrt ((((L₁ - 1 : ℕ) : ℝ) * (L₂ : ℝ) * (L₃ : ℝ)))) *
          (c + 1) * ((m : ℝ) + γ₀ + 1 - α) := by
    intro m hm
    set y_m : ℝ := (m : ℝ) + γ₀
    have hy_m_nn : 0 ≤ y_m := by positivity
    set B_seg := (allWords L₃).filter (fun w' => survWalk true y_m L₃ w'.reverse)
    have hSeg3 : ∑ w' ∈ B_seg, wordWeight w' ≤ C_B_rev * (y_m + 1 - α) / Real.sqrt (L₃ : ℝ) := by
      have hbij : B_seg = ((allWords L₃).filter (survWalk true y_m L₃)).image List.reverse := by
        ext w'
        simp only [B_seg, Finset.mem_filter, Finset.mem_image, mem_allWords_iff]
        constructor
        · intro ⟨hlen, hsurv⟩
          exact ⟨w'.reverse, ⟨by rw [List.length_reverse, hlen], hsurv⟩, List.reverse_reverse w'⟩
        · rintro ⟨v, ⟨hlen, hsurv⟩, rfl⟩
          exact ⟨by rw [List.length_reverse, hlen], by rwa [List.reverse_reverse]⟩
      rw [hbij, Finset.sum_image (fun _ _ _ _ h => List.reverse_injective h)]
      have hwt : ∀ v ∈ (allWords L₃).filter (survWalk true y_m L₃),
          wordWeight v.reverse = wordWeight v := fun v _ => wordWeight_reverse v
      rw [Finset.sum_congr rfl hwt, ← probA_eq_sum_filter]
      simpa only [add_sub_assoc] using p_rev_le L₃ hL3_pos hy_m_nn
    -- Rewrite fiber sum over `u ∈ allWords L₁, v ∈ allWords L₂, w' ∈ allWords L₃`
    set F_m := (E_ballot L c).filter (fun w => mfun w = m)
    have hF_split : ∑ w ∈ F_m, wordWeight w ≤
        ∑ u ∈ A_seg, wordWeight u *
          ∑ w' ∈ B_seg, wordWeight w' *
            ∑ v ∈ (allWords L₂).filter (fun v => (oddCount (u ++ v ++ w') : ℤ) = r₀ + (m : ℤ)),
              wordWeight v := by
      have hsum_all : ∑ w ∈ F_m, wordWeight w =
          ∑ w ∈ allWords L, (if w ∈ F_m then wordWeight w else 0) := by
        rw [← Finset.sum_filter]
        congr 1; ext w; simp only [Finset.mem_filter, F_m, E_ballot]; tauto
      rw [hsum_all, ← hLsum, sum_allWords_add (L₁ + L₂) L₃, sum_allWords_add L₁ L₂]
      -- Swap `v` and `w'` in inner double sum and restrict to `u ∈ A_seg`, `w' ∈ B_seg`, `oddCount = r₀ + m`
      have hinner_u : ∀ u ∈ allWords L₁,
          (∑ v ∈ allWords L₂, ∑ w' ∈ allWords L₃, if u ++ v ++ w' ∈ F_m then wordWeight (u ++ v ++ w') else 0) ≤
          if u ∈ A_seg then
            wordWeight u * ∑ w' ∈ B_seg, wordWeight w' *
              ∑ v ∈ (allWords L₂).filter (fun v => (oddCount (u ++ v ++ w') : ℤ) = r₀ + (m : ℤ)),
                wordWeight v
          else 0 := by
        intro u hu
        have hulen : u.length = L₁ := (mem_allWords_iff _ _).mp hu
        rw [Finset.sum_comm]
        by_cases huA : u ∈ A_seg
        · rw [if_pos huA]
          have hle_w' : ∀ w' ∈ allWords L₃,
              (∑ v ∈ allWords L₂, if u ++ v ++ w' ∈ F_m then wordWeight (u ++ v ++ w') else 0) ≤
              if w' ∈ B_seg then
                wordWeight u * (wordWeight w' *
                  ∑ v ∈ (allWords L₂).filter (fun v => (oddCount (u ++ v ++ w') : ℤ) = r₀ + (m : ℤ)),
                    wordWeight v)
              else 0 := by
            intro w' hw'
            have hw'len : w'.length = L₃ := (mem_allWords_iff _ _).mp hw'
            by_cases hw'B : w' ∈ B_seg
            · rw [if_pos hw'B, ← mul_assoc, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_le_sum fun v _ => ?_
              split_ifs with h1 h2
              · rw [wordWeight_append, wordWeight_append]; linarith
              · exfalso; exact h2 (hfiber_val m hm _ h1).1
              · exact mul_nonneg (mul_nonneg (wordWeight_nonneg u) (wordWeight_nonneg w')) (wordWeight_nonneg v)
              · exact le_rfl
            · rw [if_neg hw'B]
              refine le_of_eq (Finset.sum_eq_zero fun v hv => ?_)
              have hvlen : v.length = L₂ := (mem_allWords_iff _ _).mp hv
              rw [if_neg]
              intro hmem
              apply hw'B
              simp only [B_seg, Finset.mem_filter]
              refine ⟨hw', fun j hj1 hjL3 => ?_⟩
              -- Verify `Z_rev j w'.reverse ≥ -y_m` from `Z_fwd (L - j) (u ++ v ++ w') ≥ -c`
              have hE := (Finset.mem_filter.mp hmem).1
              have hsurv_full := (Finset.mem_filter.mp hE).2.2
              have hZy := (hfiber_val m hm _ hmem).2
              have hLj_ge : 1 ≤ L - j := by omega
              have hLj_le : L - j ≤ L := by omega
              have hZLj := hsurv_full (L - j) hLj_ge hLj_le
              -- Key identity: `oddCount (w'.reverse.take j) = oddCount (u ++ v ++ w') - oddCount ((u ++ v ++ w').take (L - j))`
              set w := u ++ v ++ w'
              have hwlen : w.length = L := by
                simp only [w, List.length_append, hulen, hvlen, hw'len]; omega
              have hdrop_eq : w.drop (L - j) = (w'.reverse.take j).reverse := by
                have h1 : w = (u ++ v) ++ w' := rfl
                have huv_len : (u ++ v).length = L₁ + L₂ := by simp [hulen, hvlen]
                rw [h1, show L - j = (u ++ v).length + (L₃ - j) by omega, List.drop_append]
                -- `w'.drop (L₃ - j) = (w'.reverse.take j).reverse`
                have hrev_take : ∀ (l : List Bool) (k : ℕ), k ≤ l.length →
                    l.drop (l.length - k) = (l.reverse.take k).reverse := by
                  intro l k hk
                  have hrev := congrArg List.reverse (List.take_append_drop k l.reverse)
                  rw [List.reverse_append, List.reverse_reverse] at hrev
                  have hlen_drop : (l.reverse.drop k).reverse.length = l.length - k := by
                    simp [List.length_drop]
                  have h2 := congrArg (List.drop (l.length - k)) hrev
                  rw [← hlen_drop, List.drop_left, hlen_drop] at h2
                  exact h2.symm
                simpa [hw'len] using hrev_take w' j (by omega)
              have hodd_split : oddCount w = oddCount (w.take (L - j)) + oddCount (w'.reverse.take j) := by
                have h := congrArg oddCount (List.take_append_drop (L - j) w)
                rw [oddCount_append, hdrop_eq, oddCount_reverse] at h
                exact h.symm
              have hZ_rel : Z_walk true j w'.reverse = Z_walk false (L - j) w - Z_walk false L w := by
                have htakeL : w.take L = w := List.take_of_length_le hwlen.le
                unfold Z_walk
                simp only [↓reduceIte, Bool.false_eq_true, htakeL]
                have hoddR : (oddCount w : ℝ) = (oddCount (w.take (L - j)) : ℝ) + (oddCount (w'.reverse.take j) : ℝ) := by
                  exact_mod_cast hodd_split
                have hsubR : ((L - j : ℕ) : ℝ) = (L : ℝ) - (j : ℝ) := Nat.cast_sub (by omega : j ≤ L)
                rw [hoddR, hsubR]; ring
              rw [hZ_rel]
              dsimp only [y_m]
              linarith
          calc
            (∑ w' ∈ allWords L₃, ∑ v ∈ allWords L₂, if u ++ v ++ w' ∈ F_m then wordWeight (u ++ v ++ w') else 0)
                ≤ (∑ w' ∈ allWords L₃, if w' ∈ B_seg then
                    wordWeight u * (wordWeight w' *
                      ∑ v ∈ (allWords L₂).filter (fun v => (oddCount (u ++ v ++ w') : ℤ) = r₀ + (m : ℤ)),
                        wordWeight v)
                  else 0) := Finset.sum_le_sum hle_w'
            _ = wordWeight u * ∑ w' ∈ B_seg, wordWeight w' *
                  ∑ v ∈ (allWords L₂).filter (fun v => (oddCount (u ++ v ++ w') : ℤ) = r₀ + (m : ℤ)),
                    wordWeight v := by
              rw [← Finset.sum_filter, ← Finset.mul_sum]
              congr 1; congr 1; ext w'; simp only [Finset.mem_filter, B_seg]; tauto
        · rw [if_neg huA]
          refine le_of_eq (Finset.sum_eq_zero fun w' _ => Finset.sum_eq_zero fun v _ => ?_)
          rw [if_neg]
          intro hmem
          apply huA
          have hE := (Finset.mem_filter.mp hmem).1
          have hhead := (Finset.mem_filter.mp hE).2.1
          have hsurv := (Finset.mem_filter.mp hE).2.2
          simp only [A_seg, Finset.mem_filter]
          refine ⟨hu, ?_, fun t ht1 htL1 => ?_⟩
          · cases u with
            | nil => simp at hulen; omega
            | cons b us => simpa using hhead
          · have hs := hsurv t ht1 (by omega)
            rw [List.append_assoc, Z_walk_append_of_le false u (v ++ w') (by omega)] at hs
            exact hs
      calc
        (∑ u ∈ allWords L₁, ∑ v ∈ allWords L₂, ∑ w' ∈ allWords L₃,
            if u ++ v ++ w' ∈ F_m then wordWeight (u ++ v ++ w') else 0)
            ≤ (∑ u ∈ allWords L₁, if u ∈ A_seg then
                wordWeight u * ∑ w' ∈ B_seg, wordWeight w' *
                  ∑ v ∈ (allWords L₂).filter (fun v => (oddCount (u ++ v ++ w') : ℤ) = r₀ + (m : ℤ)),
                    wordWeight v
              else 0) := Finset.sum_le_sum hinner_u
        _ = ∑ u ∈ A_seg, wordWeight u * ∑ w' ∈ B_seg, wordWeight w' *
              ∑ v ∈ (allWords L₂).filter (fun v => (oddCount (u ++ v ++ w') : ℤ) = r₀ + (m : ℤ)),
                wordWeight v := by
          rw [← Finset.sum_filter]
          congr 1; ext u; simp only [Finset.mem_filter, A_seg]; tauto
    -- Bound inner `v` sum by `C_loc / √L₂`
    have hSeg2 : ∀ u w',
        ∑ v ∈ (allWords L₂).filter (fun v => (oddCount (u ++ v ++ w') : ℤ) = r₀ + (m : ℤ)),
          wordWeight v ≤ C_loc / Real.sqrt (L₂ : ℝ) := by
      intro u w'
      set target : ℤ := r₀ + (m : ℤ) - (oddCount u : ℤ) - (oddCount w' : ℤ)
      by_cases ht_nn : 0 ≤ target
      · set r_v : ℕ := target.toNat
        have hsub : (allWords L₂).filter (fun v => (oddCount (u ++ v ++ w') : ℤ) = r₀ + (m : ℤ)) ⊆
            (allWords L₂).filter (fun v => oddCount v = r_v) := by
          intro v hv
          simp only [Finset.mem_filter] at hv ⊢
          refine ⟨hv.1, ?_⟩
          have h1 : (oddCount u : ℤ) + (oddCount v : ℤ) + (oddCount w' : ℤ) = r₀ + (m : ℤ) := by
            have := hv.2; rw [oddCount_append, oddCount_append] at this; push_cast at this; linarith
          dsimp only [r_v, target]; omega
        calc
          _ ≤ ∑ v ∈ (allWords L₂).filter (fun v => oddCount v = r_v), wordWeight v :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => wordWeight_nonneg v)
          _ = probA L₂ (fun v => oddCount v = r_v) := (probA_eq_sum_filter _ _).symm
          _ ≤ C_loc / Real.sqrt (L₂ : ℝ) := probA_oddCount_eq_le L₂ hL2_pos r_v
      · have hemp : (allWords L₂).filter (fun v => (oddCount (u ++ v ++ w') : ℤ) = r₀ + (m : ℤ)) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.not_mem_empty, iff_false, not_and]
          intro _ heq
          rw [oddCount_append, oddCount_append] at heq; push_cast at heq; dsimp only [target] at ht_nn; omega
        rw [hemp, Finset.sum_empty]
        unfold C_loc; positivity
    have hF_prod : ∑ w ∈ F_m, wordWeight w ≤
        (∑ u ∈ A_seg, wordWeight u) * (C_loc / Real.sqrt (L₂ : ℝ)) * (∑ w' ∈ B_seg, wordWeight w') := by
      refine le_trans hF_split ?_
      have h1 : ∀ u ∈ A_seg,
          wordWeight u * ∑ w' ∈ B_seg, wordWeight w' *
            ∑ v ∈ (allWords L₂).filter (fun v => (oddCount (u ++ v ++ w') : ℤ) = r₀ + (m : ℤ)), wordWeight v ≤
          wordWeight u * ((C_loc / Real.sqrt (L₂ : ℝ)) * ∑ w' ∈ B_seg, wordWeight w') := by
        intro u _
        refine mul_le_mul_of_nonneg_left ?_ (wordWeight_nonneg u)
        calc
          ∑ w' ∈ B_seg, wordWeight w' *
              ∑ v ∈ (allWords L₂).filter (fun v => (oddCount (u ++ v ++ w') : ℤ) = r₀ + (m : ℤ)), wordWeight v
              ≤ ∑ w' ∈ B_seg, wordWeight w' * (C_loc / Real.sqrt (L₂ : ℝ)) :=
                Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (hSeg2 u w') (wordWeight_nonneg w')
          _ = (C_loc / Real.sqrt (L₂ : ℝ)) * ∑ w' ∈ B_seg, wordWeight w' := by
                rw [← Finset.sum_mul, mul_comm]
      calc
        _ ≤ ∑ u ∈ A_seg, wordWeight u * ((C_loc / Real.sqrt (L₂ : ℝ)) * ∑ w' ∈ B_seg, wordWeight w') :=
              Finset.sum_le_sum h1
        _ = (∑ u ∈ A_seg, wordWeight u) * (C_loc / Real.sqrt (L₂ : ℝ)) * (∑ w' ∈ B_seg, wordWeight w') := by
              rw [← Finset.sum_mul, mul_assoc]
    have hCloc_nn : 0 ≤ C_loc / Real.sqrt (L₂ : ℝ) := by unfold C_loc; positivity
    have hA_nn : 0 ≤ ∑ u ∈ A_seg, wordWeight u := Finset.sum_nonneg fun u _ => wordWeight_nonneg u
    have hB_nn : 0 ≤ ∑ w' ∈ B_seg, wordWeight w' := Finset.sum_nonneg fun w' _ => wordWeight_nonneg w'
    have h3prod : (∑ u ∈ A_seg, wordWeight u) * (C_loc / Real.sqrt (L₂ : ℝ)) * (∑ w' ∈ B_seg, wordWeight w') ≤
        (C_B_fwd * (α * (c + 1)) / Real.sqrt (((L₁ - 1 : ℕ) : ℝ))) *
          (C_loc / Real.sqrt (L₂ : ℝ)) *
          (C_B_rev * (y_m + 1 - α) / Real.sqrt (L₃ : ℝ)) := by
      have h12 := mul_le_mul_of_nonneg_right hSeg1 hCloc_nn
      have hαp := α_pos
      exact mul_le_mul h12 hSeg3 hB_nn (by unfold C_B_fwd C_loc; positivity)
    refine le_trans (le_trans hF_prod h3prod) ?_
    have hsqrt_eq : Real.sqrt (((L₁ - 1 : ℕ) : ℝ)) * Real.sqrt (L₂ : ℝ) * Real.sqrt (L₃ : ℝ) =
        Real.sqrt ((((L₁ - 1 : ℕ) : ℝ) * (L₂ : ℝ) * (L₃ : ℝ))) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity)]
    have heq : (C_B_fwd * (α * (c + 1)) / Real.sqrt (((L₁ - 1 : ℕ) : ℝ))) *
          (C_loc / Real.sqrt (L₂ : ℝ)) * (C_B_rev * (y_m + 1 - α) / Real.sqrt (L₃ : ℝ)) =
        (α * C_B_fwd * C_loc * C_B_rev /
          Real.sqrt ((((L₁ - 1 : ℕ) : ℝ) * (L₂ : ℝ) * (L₃ : ℝ)))) *
          (c + 1) * (y_m + 1 - α) := by
      rw [← hsqrt_eq]; ring
    exact heq.le
  -- Sum over all fibers `m ∈ range M_top`
  have htilted_sum : ∑ w ∈ E_ballot L c, wordWeight w * θ ^ (-(Z_walk false L w + c)) ≤
      (α * C_B_fwd * C_loc * C_B_rev /
        Real.sqrt ((((L₁ - 1 : ℕ) : ℝ) * (L₂ : ℝ) * (L₃ : ℝ)))) * (c + 1) * Sigma_rev := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber_le : ∀ m ∈ Finset.range M_top,
        ∑ w ∈ (E_ballot L c).filter (fun w => mfun w = m),
          wordWeight w * θ ^ (-(Z_walk false L w + c)) ≤
        (α * C_B_fwd * C_loc * C_B_rev /
          Real.sqrt ((((L₁ - 1 : ℕ) : ℝ) * (L₂ : ℝ) * (L₃ : ℝ)))) * (c + 1) *
          (θ ^ (-((m : ℝ) + γ₀)) * ((m : ℝ) + γ₀ + 1 - α)) := by
      intro m hm
      have hconst : ∀ w ∈ (E_ballot L c).filter (fun w => mfun w = m),
          wordWeight w * θ ^ (-(Z_walk false L w + c)) = wordWeight w * θ ^ (-((m : ℝ) + γ₀)) := by
        intro w hw; rw [(hfiber_val m hm w hw).2]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
      have hp := hfiber_prob m hm
      have hmul := mul_le_mul_of_nonneg_right hp (Real.rpow_pos_of_pos θ_pos (-((m : ℝ) + γ₀))).le
      exact le_trans hmul (le_of_eq (by ring))
    calc
      ∑ m ∈ Finset.range M_top, ∑ w ∈ (E_ballot L c).filter (fun w => mfun w = m),
          wordWeight w * θ ^ (-(Z_walk false L w + c))
          ≤ ∑ m ∈ Finset.range M_top,
              (α * C_B_fwd * C_loc * C_B_rev /
                Real.sqrt ((((L₁ - 1 : ℕ) : ℝ) * (L₂ : ℝ) * (L₃ : ℝ)))) * (c + 1) *
                (θ ^ (-((m : ℝ) + γ₀)) * ((m : ℝ) + γ₀ + 1 - α)) :=
            Finset.sum_le_sum hfiber_le
      _ = (α * C_B_fwd * C_loc * C_B_rev /
            Real.sqrt ((((L₁ - 1 : ℕ) : ℝ) * (L₂ : ℝ) * (L₃ : ℝ)))) * (c + 1) *
            ∑ m ∈ Finset.range M_top, θ ^ (-((m : ℝ) + γ₀)) * ((m : ℝ) + γ₀ + 1 - α) := by
            rw [← Finset.mul_sum]
      _ ≤ (α * C_B_fwd * C_loc * C_B_rev /
            Real.sqrt ((((L₁ - 1 : ℕ) : ℝ) * (L₂ : ℝ) * (L₃ : ℝ)))) * (c + 1) * Sigma_rev := by
            refine mul_le_mul_of_nonneg_left (reversed_tail_sum_le_Sigma_rev hγ₀_ge hγ₀_lt.le M_top) ?_
            have hαp := α_pos; unfold C_B_fwd C_loc C_B_rev; positivity
  -- Apply `three_seg_sqrt_le` and multiply by `2^{H2α L} * θ^c`
  have hseg := three_seg_sqrt_le L L_min hmin hL
  have hL1_sub : L₁ - 1 = (L - 1) / 3 := by dsimp only [L₁]; omega
  rw [hL1_sub] at htilted_sum
  have hC_pos : 0 ≤ α * C_B_fwd * C_loc * C_B_rev * (c + 1) * Sigma_rev := by
    have h1 := α_pos
    have h2 : 0 < Sigma_rev := by
      unfold Sigma_rev
      have hθp := θ_pos; have hqp := qθ_pos; have h1mqp := sub_pos.mpr qθ_lt_one; have h1mαp := one_sub_α_pos
      have hlθp : 0 < Real.log θ := lt_trans (by norm_num : (0 : ℝ) < 53620753 / 10 ^ 8) log_θ_bounds.1
      positivity
    unfold C_B_fwd C_loc C_B_rev; positivity
  have htilted2 : ∑ w ∈ E_ballot L c, wordWeight w * θ ^ (-(Z_walk false L w + c)) ≤
      C_bal_raw L_min * ((c + 1) / (L : ℝ) ^ ((3 : ℝ) / 2)) := by
    refine le_trans htilted_sum ?_
    have hmul := mul_le_mul_of_nonneg_right hseg hC_pos
    have hL_rew : (α * C_B_fwd * C_loc * C_B_rev /
          Real.sqrt ((((L - 1) / 3 : ℕ) : ℝ) * (L₂ : ℝ) * (L₃ : ℝ))) * (c + 1) * Sigma_rev =
        (1 / Real.sqrt ((((L - 1) / 3 : ℕ) : ℝ) * ((L / 3 : ℕ) : ℝ) * (((L + 1) / 3 : ℕ) : ℝ))) *
          (α * C_B_fwd * C_loc * C_B_rev * (c + 1) * Sigma_rev) := by
      dsimp only [L₂, L₃]; ring
    have hR_rew : Real.sqrt (27 * (L_min : ℝ) / ((L_min : ℝ) - 3)) / (L : ℝ) ^ ((3 : ℝ) / 2) *
          (α * C_B_fwd * C_loc * C_B_rev * (c + 1) * Sigma_rev) =
        C_bal_raw L_min * ((c + 1) / (L : ℝ) ^ ((3 : ℝ) / 2)) := by
      unfold C_bal_raw; ring
    rw [hL_rew, ← hR_rew]
    exact hmul
  have hfac_nn : 0 ≤ (2 : ℝ) ^ (H2α * (L : ℝ)) * θ ^ c :=
    mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le (Real.rpow_pos_of_pos θ_pos _).le
  have hfinal := mul_le_mul_of_nonneg_left htilted2 hfac_nn
  exact le_trans hfinal (le_of_eq (by ring))

/-! ### Certified Values `C_bal(316) ≤ 146.3245` and `C_bal(129) ≤ 147.3517` -/

theorem C_bal_raw_316_le : C_bal_raw 316 ≤ 1463245 / 10 ^ 4 := by
  unfold C_bal_raw C_B_fwd C_loc C_B_rev
  have hsq : Real.sqrt (27 * (316 : ℝ) / ((316 : ℝ) - 3)) ≤ 52209948 / 10 ^ 7 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
  have hα := α_bounds.2
  have hSig := Sigma_rev_subterms_bounds.2.2.2
  have h1 : Real.sqrt (27 * (316 : ℝ) / ((316 : ℝ) - 3)) * α ≤
      (52209948 / 10 ^ 7 : ℝ) * (630929754 / 10 ^ 9 : ℝ) :=
    mul_le_mul hsq hα.le α_pos.le (by norm_num)
  have h2 : Real.sqrt (27 * (316 : ℝ) / ((316 : ℝ) - 3)) * α *
        (3313138 / 10 ^ 6 : ℝ) * (828221 / 10 ^ 6 : ℝ) * (3406394 / 10 ^ 6 : ℝ) ≤
      (52209948 / 10 ^ 7 : ℝ) * (630929754 / 10 ^ 9 : ℝ) *
        (3313138 / 10 ^ 6 : ℝ) * (828221 / 10 ^ 6 : ℝ) * (3406394 / 10 ^ 6 : ℝ) := by
    nlinarith only [h1]
  have hSig_nn : 0 ≤ Sigma_rev := by
    unfold Sigma_rev; have hθp := θ_pos; have hqp := qθ_pos; have h1mqp := sub_pos.mpr qθ_lt_one
    have h1mαp := one_sub_α_pos
    have hlθp : 0 < Real.log θ := lt_trans (by norm_num : (0 : ℝ) < 53620753 / 10 ^ 8) log_θ_bounds.1
    positivity
  have h3 := mul_le_mul h2 hSig.le hSig_nn (by norm_num)
  have hnum : ((52209948 / 10 ^ 7 : ℝ) * (630929754 / 10 ^ 9 : ℝ) *
        (3313138 / 10 ^ 6 : ℝ) * (828221 / 10 ^ 6 : ℝ) * (3406394 / 10 ^ 6 : ℝ)) *
        (4752280 / 10 ^ 6 : ℝ) ≤ 1463245 / 10 ^ 4 := by norm_num
  linarith only [h3, hnum]

theorem C_bal_raw_129_le : C_bal_raw 129 ≤ 1473517 / 10 ^ 4 := by
  unfold C_bal_raw C_B_fwd C_loc C_B_rev
  have hsq : Real.sqrt (27 * (129 : ℝ) / ((129 : ℝ) - 3)) ≤ 52576475 / 10 ^ 7 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
  have hα := α_bounds.2
  have hSig := Sigma_rev_subterms_bounds.2.2.2
  have h1 : Real.sqrt (27 * (129 : ℝ) / ((129 : ℝ) - 3)) * α ≤
      (52576475 / 10 ^ 7 : ℝ) * (630929754 / 10 ^ 9 : ℝ) :=
    mul_le_mul hsq hα.le α_pos.le (by norm_num)
  have h2 : Real.sqrt (27 * (129 : ℝ) / ((129 : ℝ) - 3)) * α *
        (3313138 / 10 ^ 6 : ℝ) * (828221 / 10 ^ 6 : ℝ) * (3406394 / 10 ^ 6 : ℝ) ≤
      (52576475 / 10 ^ 7 : ℝ) * (630929754 / 10 ^ 9 : ℝ) *
        (3313138 / 10 ^ 6 : ℝ) * (828221 / 10 ^ 6 : ℝ) * (3406394 / 10 ^ 6 : ℝ) := by
    nlinarith only [h1]
  have hSig_nn : 0 ≤ Sigma_rev := by
    unfold Sigma_rev; have hθp := θ_pos; have hqp := qθ_pos; have h1mqp := sub_pos.mpr qθ_lt_one
    have h1mαp := one_sub_α_pos
    have hlθp : 0 < Real.log θ := lt_trans (by norm_num : (0 : ℝ) < 53620753 / 10 ^ 8) log_θ_bounds.1
    positivity
  have h3 := mul_le_mul h2 hSig.le hSig_nn (by norm_num)
  have hnum : ((52576475 / 10 ^ 7 : ℝ) * (630929754 / 10 ^ 9 : ℝ) *
        (3313138 / 10 ^ 6 : ℝ) * (828221 / 10 ^ 6 : ℝ) * (3406394 / 10 ^ 6 : ℝ)) *
        (4752280 / 10 ^ 6 : ℝ) ≤ 1473517 / 10 ^ 4 := by norm_num
  linarith only [h3, hnum]

/-- Direct corollary of Proposition 3.3 for `|V_odd(L, A_{k-s}, 2A_k - 1, d)|`. -/
theorem V_odd_ballot_bound (d : ℤ) (hd_ge : -1 ≤ d)
    (L L_min s A_low A_k : ℕ) (hmin : 10 ≤ L_min) (hL : L_min ≤ L)
    (hA_low : 1 ≤ A_low) (hAk : A_k = 2 ^ s * A_low)
    (hcarry : max d 0 * (L : ℤ) < 3 * (A_low : ℤ))
    {c : ℝ} (hc_ge : α * ((s : ℝ) + 1) +
        Real.logb 3 (1 / (1 - ((max d 0 : ℤ) : ℝ) * (L : ℝ) / (3 * (A_low : ℝ)))) ≤ c) :
    ((V_odd L A_low (2 * A_k - 1) d).card : ℝ) ≤
      C_bal_raw L_min * ((c + 1) / (L : ℝ) ^ ((3 : ℝ) / 2)) *
        (2 : ℝ) ^ (H2α * (L : ℝ)) * θ ^ c := by
  have hAlow_pos : (0 : ℝ) < (A_low : ℝ) := by exact_mod_cast (by omega : 0 < A_low)
  have hε_nn : 0 ≤ ((max d 0 : ℤ) : ℝ) * (L : ℝ) / (3 * (A_low : ℝ)) := by
    have hmax0 : (0 : ℤ) ≤ max d 0 := le_max_right d 0
    have hmaxR : (0 : ℝ) ≤ ((max d 0 : ℤ) : ℝ) := by exact_mod_cast hmax0
    positivity
  have hε_lt : ((max d 0 : ℤ) : ℝ) * (L : ℝ) / (3 * (A_low : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast hcarry
  have hlog_nn : 0 ≤ Real.logb 3 (1 / (1 - ((max d 0 : ℤ) : ℝ) * (L : ℝ) / (3 * (A_low : ℝ)))) := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ (sub_pos.mpr hε_lt)]; linarith
  have hc_nn : 0 ≤ c := by
    have : 0 ≤ α * ((s : ℝ) + 1) := mul_nonneg α_pos.le (by positivity)
    linarith
  have hsub := V_odd_subset_E_ballot d hd_ge L s A_low A_k (by omega) hA_low hAk hcarry hc_ge
  have hcard : ((V_odd L A_low (2 * A_k - 1) d).card : ℝ) ≤ ((E_ballot L c).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans hcard (three_segment_ballot_bound L L_min hmin hL hc_nn)

end Paper2Formalization
