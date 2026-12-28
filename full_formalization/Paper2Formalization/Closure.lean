import Paper2Formalization.Basic
import Paper2Formalization.PlungeInjection
import Paper2Formalization.Constants
import Paper2Formalization.ThreeSegmentBallot

/-!
# Section 4: Coupled Negative-Log Geometric-Decay Strong-Induction Closure (Theorem 4.1)

Formalizes:
- Theorem 4.1 (`thm:closure`): Coupled strong induction closing the single-shell recurrence
  above any shell-bit threshold `M₀ ≥ 80`, eliminating the integer rounding penalty `2^{p_L}`
  and yielding both `q_k ≤ C φ(m_k) A_k^{-η}` and
  `q_k^odd ≤ (1 - 2^{-H_2(α)} R_even) C φ(m_k) A_k^{-η}` for all `m_k ≥ M₀`.
- Exact quasiconvex endpoint supremum theorem for `f(M) = M^{p_L/H_2(α)} / (A - B/M)` on `[μ, M_hi]`,
  plus Remark 4.2's `n_sub`-subinterval supremum certification lemma.
- Concrete certified instantiations:
  - Divergent-orbit closure (`M₀ = 320, Δ_L = 4, μ = 4.8, A₁ = 1`): `C_tail ≤ 523.800516`.
  - Cycle-counting closure (`M₀ = 134, Δ_L = 5, μ = 5.0`, arbitrary `A₁ ≥ 1`):
    `C_tail ≤ 644.1954` and `C_odd ≤ 308.2746`.
-/

namespace Paper2Formalization

open Real Finset

/-! ### Auxiliary Analytical Monotonicity Lemmas for Conditions (C1)–(C2) -/

/-- Under `(C1)` (`log (M_hi * L_min) > 1 + (Δ_L + 1) / L_min`), the ratio
`L ↦ log_2 (M_hi * L) / (L + Δ_L + 1)` is decreasing on `[L_min, ∞)`. -/
private theorem antiOn_log2_div_shift {M_hi : ℝ} (hM : 0 < M_hi) (Δ_L : ℕ)
    {L_min : ℝ} (hLmin : 0 < L_min)
    (hC1 : 1 + ((Δ_L : ℝ) + 1) / L_min < Real.log (M_hi * L_min)) :
    AntitoneOn (fun L : ℝ => Real.logb 2 (M_hi * L) / (L + (Δ_L : ℝ) + 1)) (Set.Ici L_min) := by
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hderiv : ∀ L ∈ Set.Ioi L_min,
      HasDerivAt (fun x : ℝ => Real.log (M_hi * x) / (x + (Δ_L : ℝ) + 1))
        (((L + (Δ_L : ℝ) + 1) / L - Real.log (M_hi * L)) / (L + (Δ_L : ℝ) + 1) ^ 2) L := by
    intro L hL
    have hLpos : 0 < L := lt_trans hLmin hL
    have hden_pos : 0 < L + (Δ_L : ℝ) + 1 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (M_hi * x)) (1 / L) L := by
      have hmul : HasDerivAt (fun x : ℝ => M_hi * x) M_hi L := by
        simpa using (hasDerivAt_id L).const_mul M_hi
      have := hmul.log (mul_pos hM hLpos).ne'
      convert this using 1; field_simp [hM.ne', hLpos.ne']
    have hd2 : HasDerivAt (fun x : ℝ => x + (Δ_L : ℝ) + 1) 1 L := by
      simpa using ((hasDerivAt_id L).add_const (Δ_L : ℝ)).add_const (1 : ℝ)
    convert hd1.div hd2 hden_pos.ne' using 1
    field_simp [hLpos.ne', hden_pos.ne']
  have hanti_log : AntitoneOn (fun x : ℝ => Real.log (M_hi * x) / (x + (Δ_L : ℝ) + 1)) (Set.Ici L_min) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici L_min)
    · intro L hL
      have hLpos : 0 < L := lt_of_lt_of_le hLmin hL
      have hden_pos : 0 < L + (Δ_L : ℝ) + 1 := by positivity
      exact (((continuousAt_const.mul continuousAt_id).log (mul_pos hM hLpos).ne').div
        ((continuousAt_id.add continuousAt_const).add continuousAt_const) hden_pos.ne').continuousWithinAt
    · intro L hL
      rw [interior_Ici] at hL
      exact (hderiv L hL).differentiableAt.differentiableWithinAt
    · intro L hL
      rw [interior_Ici] at hL
      rw [(hderiv L hL).deriv]
      have hLpos : 0 < L := lt_trans hLmin hL
      have hden_pos : 0 < L + (Δ_L : ℝ) + 1 := by positivity
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have h1 : (L + (Δ_L : ℝ) + 1) / L = 1 + ((Δ_L : ℝ) + 1) / L := by
        field_simp [hLpos.ne']; ring
      have h2 : ((Δ_L : ℝ) + 1) / L ≤ ((Δ_L : ℝ) + 1) / L_min :=
        div_le_div_of_nonneg_left (by positivity) hLmin hL.le
      have h3 : Real.log (M_hi * L_min) ≤ Real.log (M_hi * L) :=
        Real.log_le_log (mul_pos hM hLmin) (mul_le_mul_of_nonneg_left hL.le hM.le)
      linarith
  intro x hx y hy hxy
  dsimp only
  have h := hanti_log hx hy hxy
  unfold Real.logb
  have hrew : ∀ z, Real.log (M_hi * z) / Real.log 2 / (z + (Δ_L : ℝ) + 1) =
      (Real.log (M_hi * z) / (z + (Δ_L : ℝ) + 1)) / Real.log 2 := fun z => by ring
  rw [hrew x, hrew y]
  exact div_le_div_of_nonneg_right h hl2_pos.le

/-- Carry-error monotonicity in `m ≥ M₀` for `L_min = M₀ - Δ_L ≥ 70`. -/
private theorem carry_error_step_le (M₀ Δ_L : ℕ) (hLmin : 70 ≤ M₀ - Δ_L)
    {M_hi : ℝ} (hM : 0 < M_hi) (m : ℕ) (hm : M₀ ≤ m) :
    ((m - Δ_L : ℕ) : ℝ) / (6 * (2 : ℝ) ^ m) * (M_hi * ((m - Δ_L : ℕ) : ℝ)) ^ (1 / H2α) ≤
      ((M₀ - Δ_L : ℕ) : ℝ) / (6 * (2 : ℝ) ^ M₀) * (M_hi * ((M₀ - Δ_L : ℕ) : ℝ)) ^ (1 / H2α) := by
  have hstep : ∀ n : ℕ, M₀ ≤ n →
      (((n + 1 - Δ_L : ℕ) : ℝ) / (6 * (2 : ℝ) ^ (n + 1)) * (M_hi * ((n + 1 - Δ_L : ℕ) : ℝ)) ^ (1 / H2α)) ≤
      (((n - Δ_L : ℕ) : ℝ) / (6 * (2 : ℝ) ^ n) * (M_hi * ((n - Δ_L : ℕ) : ℝ)) ^ (1 / H2α)) := by
    intro n hn
    set L := n - Δ_L
    have hL70 : 70 ≤ L := by omega
    have hL1 : n + 1 - Δ_L = L + 1 := by omega
    rw [hL1]
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hL1pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L + 1)
    have h2pos : (0 : ℝ) < 6 * (2 : ℝ) ^ n := by positivity
    have hratio : ((L + 1 : ℕ) : ℝ) / (L : ℝ) ≤ 71 / 70 := by
      rw [div_le_iff₀ hLpos]; push_cast
      have h70R : (70 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL70
      linarith
    have hexp_le : 1 + 1 / H2α ≤ 3 := by linarith [inv_H2α_bounds.2]
    have hpow_le : (((L + 1 : ℕ) : ℝ) / (L : ℝ)) ^ (1 + 1 / H2α) ≤ 2 := by
      have hge1 : 1 ≤ ((L + 1 : ℕ) : ℝ) / (L : ℝ) := by
        rw [one_le_div hLpos]; push_cast; linarith
      calc
        (((L + 1 : ℕ) : ℝ) / (L : ℝ)) ^ (1 + 1 / H2α)
            ≤ (((L + 1 : ℕ) : ℝ) / (L : ℝ)) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hexp_le
        _ ≤ (71 / 70 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow (by positivity) hratio (by norm_num)
        _ = (71 / 70 : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ 3
        _ ≤ 2 := by norm_num
    have hfactor : (((L + 1 : ℕ) : ℝ) * (M_hi * ((L + 1 : ℕ) : ℝ)) ^ (1 / H2α)) =
        (((L + 1 : ℕ) : ℝ) / (L : ℝ)) ^ (1 + 1 / H2α) * ((L : ℝ) * (M_hi * (L : ℝ)) ^ (1 / H2α)) := by
      rw [Real.mul_rpow hM.le hL1pos.le, Real.mul_rpow hM.le hLpos.le,
          Real.rpow_add (div_pos hL1pos hLpos), Real.rpow_one,
          Real.div_rpow hL1pos.le hLpos.le]
      field_simp [hLpos.ne', (Real.rpow_pos_of_pos hLpos _).ne']; ring
    have hrhs_nn : 0 ≤ (L : ℝ) * (M_hi * (L : ℝ)) ^ (1 / H2α) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hpow_le hrhs_nn
    rw [← hfactor] at hmul
    rw [pow_succ]
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 6 * ((2 : ℝ) ^ n * 2))
    calc
      ((L + 1 : ℕ) : ℝ) / (6 * ((2 : ℝ) ^ n * 2)) * (M_hi * ((L + 1 : ℕ) : ℝ)) ^ (1 / H2α)
          = (((L + 1 : ℕ) : ℝ) * (M_hi * ((L + 1 : ℕ) : ℝ)) ^ (1 / H2α)) / (6 * ((2 : ℝ) ^ n * 2)) := by ring
      _ ≤ (2 * ((L : ℝ) * (M_hi * (L : ℝ)) ^ (1 / H2α))) / (6 * ((2 : ℝ) ^ n * 2)) := hdiv
      _ = (L : ℝ) / (6 * (2 : ℝ) ^ n) * (M_hi * (L : ℝ)) ^ (1 / H2α) := by
          field_simp [h2pos.ne']; ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    have hidx : M₀ + (k + 1) = (M₀ + k) + 1 := by omega
    rw [hidx]
    exact le_trans (hstep (M₀ + k) (by omega)) ih

/-- Exact CRT ratio bound: `M_crt(A_k, L_k) / (2 A_k) * 2^{H2α L_k} = M_crt(A_k, L_k) / (2 u_k^{H2α}) * A_k^{-η}`. -/
theorem M_crt_ratio_eq (A_k L_k : ℕ) (hAk : 1 ≤ A_k) :
    ((M_crt A_k L_k : ℝ) / (2 * (A_k : ℝ))) * (2 : ℝ) ^ (H2α * (L_k : ℝ)) =
      ((M_crt A_k L_k : ℝ) / (2 * ((A_k : ℝ) / (2 : ℝ) ^ L_k) ^ H2α)) * (A_k : ℝ) ^ (-η) := by
  have hAk_pos : (0 : ℝ) < (A_k : ℝ) := by exact_mod_cast (by omega : 0 < A_k)
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L_k := by positivity
  rw [Real.div_rpow hAk_pos.le h2L_pos.le, ← Real.rpow_natCast (2 : ℝ) L_k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (L_k : ℝ) H2α]
  have hAη : (A_k : ℝ) ^ (-η) = (A_k : ℝ) ^ H2α / (A_k : ℝ) := by
    unfold η
    have : -(1 - H2α) = H2α - 1 := by ring
    rw [this, Real.rpow_sub hAk_pos, Real.rpow_one]
  rw [hAη]
  have hAp : (A_k : ℝ) ^ H2α ≠ 0 := (Real.rpow_pos_of_pos hAk_pos _).ne'
  have h2p : (2 : ℝ) ^ (H2α * (L_k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [hAk_pos.ne', hAp, h2p]; ring

/-! ### Theorem 4.1: Coupled Negative-Log Strong-Induction Closure -/

/-- Parameter bundle for Theorem 4.1 (`thm:closure`). -/
structure ClosureParams where
  d : ℤ
  hd_pm : d = 1 ∨ d = -1
  A₁ : ℕ
  hA₁ : 1 ≤ A₁
  M₀ : ℕ
  hM₀ : 80 ≤ M₀
  Δ_L : ℕ
  hΔ : 2 ≤ Δ_L
  hLmin : 70 ≤ M₀ - Δ_L
  μ : ℝ
  hμ : (2 : ℝ) ^ H2α / ((M₀ - Δ_L : ℕ) : ℝ) < μ
  γ_crt : ℝ
  hγ_crt : ∀ k : ℕ, 1 ≤ k → M₀ ≤ shellBit A₁ k →
    (M_crt (shellLo A₁ k) (shellBit A₁ k - Δ_L) : ℝ) /
      (2 * ((shellLo A₁ k : ℝ) / (2 : ℝ) ^ (shellBit A₁ k - Δ_L)) ^ H2α) ≤ γ_crt
  C_bal : ℝ
  hC_bal : C_bal_raw (M₀ - Δ_L) ≤ C_bal
  hC1_log : 1 + ((Δ_L : ℝ) + 1) / ((M₀ - Δ_L : ℕ) : ℝ) <
      Real.log (((2 : ℝ) ^ H2α * μ) * ((M₀ - Δ_L : ℕ) : ℝ))
  hC1_srat : Real.logb 2 (((2 : ℝ) ^ H2α * μ) * ((M₀ - Δ_L : ℕ) : ℝ)) /
      (H2α * ((M₀ : ℝ) + 1)) < 1 / 4
  hC2_eps : ((max d 0 : ℤ) : ℝ) * ((M₀ - Δ_L : ℕ) : ℝ) / (6 * (2 : ℝ) ^ M₀) *
      (((2 : ℝ) ^ H2α * μ) * ((M₀ - Δ_L : ℕ) : ℝ)) ^ (1 / H2α) < 1 / 100
  hC3_fb : (2 : ℝ) ^ (-H2α) * (((M₀ : ℝ) + 1) / (M₀ : ℝ)) ^ β_star +
      (1 - Real.logb 2 (((2 : ℝ) ^ H2α * μ) * ((M₀ - Δ_L : ℕ) : ℝ)) /
        (H2α * ((M₀ : ℝ) + 1))) ^ (-β_star) / μ < 1

namespace ClosureParams

noncomputable def L_min (P : ClosureParams) : ℕ := P.M₀ - P.Δ_L
noncomputable def M_hi (P : ClosureParams) : ℝ := (2 : ℝ) ^ H2α * P.μ
noncomputable def s_rat (P : ClosureParams) : ℝ :=
  Real.logb 2 (P.M_hi * (P.L_min : ℝ)) / (H2α * ((P.M₀ : ℝ) + 1))
noncomputable def eps_star (P : ClosureParams) : ℝ :=
  ((max P.d 0 : ℤ) : ℝ) * (P.L_min : ℝ) / (6 * (2 : ℝ) ^ P.M₀) *
    (P.M_hi * (P.L_min : ℝ)) ^ (1 / H2α)
noncomputable def R_even (P : ClosureParams) : ℝ := (((P.M₀ : ℝ) + 1) / (P.M₀ : ℝ)) ^ β_star
noncomputable def R_plunge (P : ClosureParams) : ℝ := (1 - P.s_rat) ^ (-β_star)
noncomputable def K_c (P : ClosureParams) : ℝ :=
  Real.logb 2 P.M_hi + (H2α / α) * (1 + Real.logb 3 (1 / (1 - P.eps_star)))
noncomputable def base_stay (P : ClosureParams) : ℝ :=
  P.γ_crt * P.C_bal * (1 - P.eps_star) ^ (-pL) *
    (α / H2α) * (1 + P.K_c / Real.logb 2 (P.L_min : ℝ)) *
    (((P.M₀ : ℝ) + 1) / (P.L_min : ℝ)) ^ β_star *
    (P.L_min : ℝ) ^ (-(β_exact - β_star))

theorem μ_pos (P : ClosureParams) : 0 < P.μ := by
  have hL : (0 : ℝ) < ((P.M₀ - P.Δ_L : ℕ) : ℝ) := by exact_mod_cast (by have := P.hLmin; omega : 0 < P.M₀ - P.Δ_L)
  exact lt_trans (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hL) P.hμ

theorem M_hi_gt_μ (P : ClosureParams) : P.μ < P.M_hi := by
  unfold M_hi
  have h2 : (1 : ℝ) < (2 : ℝ) ^ H2α := Real.one_lt_rpow (by norm_num) H2α_pos
  have := P.μ_pos
  nlinarith

theorem eps_star_nonneg (P : ClosureParams) : 0 ≤ P.eps_star := by
  unfold eps_star L_min M_hi
  have h1 : (0 : ℤ) ≤ max P.d 0 := le_max_right P.d 0
  have h2 : (0 : ℝ) ≤ ((max P.d 0 : ℤ) : ℝ) := by exact_mod_cast h1
  have h3 : (0 : ℝ) < ((P.M₀ - P.Δ_L : ℕ) : ℝ) := by exact_mod_cast (by have := P.hLmin; omega : 0 < P.M₀ - P.Δ_L)
  have := P.μ_pos
  positivity

theorem eps_star_lt_one (P : ClosureParams) : P.eps_star < 1 :=
  lt_trans P.hC2_eps (by norm_num)

theorem R_even_pos (P : ClosureParams) : 0 < P.R_even := by
  unfold R_even
  have hM : (0 : ℝ) < (P.M₀ : ℝ) := by exact_mod_cast (by have := P.hM₀; omega : 0 < P.M₀)
  exact Real.rpow_pos_of_pos (by positivity) _

theorem M_hi_pos (P : ClosureParams) : 0 < P.M_hi :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) P.μ_pos

theorem s_rat_lt_quarter (P : ClosureParams) : P.s_rat < 1 / 4 := P.hC1_srat

theorem fb_lt_one (P : ClosureParams) :
    (2 : ℝ) ^ (-H2α) * P.R_even + P.R_plunge / P.μ < 1 := P.hC3_fb

theorem C1_log_gt (P : ClosureParams) :
    1 + ((P.Δ_L : ℝ) + 1) / (P.L_min : ℝ) < Real.log (P.M_hi * (P.L_min : ℝ)) := P.hC1_log

theorem R_plunge_pos (P : ClosureParams) : 0 < P.R_plunge := by
  unfold R_plunge
  have h1ms : 0 < 1 - P.s_rat := by linarith [P.s_rat_lt_quarter]
  exact Real.rpow_pos_of_pos h1ms _

end ClosureParams

set_option maxHeartbeats 800000 in
/-- Theorem 4.1 (`thm:closure`): Coupled negative-log geometric-decay strong induction. -/
theorem coupled_ballot_closure (P : ClosureParams) {S : Set ℤ}
    (hS : AdmissibleSet P.d P.A₁ S)
    {C : ℝ} (hC_pos : 0 < C)
    (hC_tail : ∀ M_eff : ℝ, P.μ ≤ M_eff → M_eff ≤ P.M_hi →
      P.base_stay * (M_eff ^ (pL / H2α) /
        (1 - (2 : ℝ) ^ (-H2α) * P.R_even - P.R_plunge / M_eff)) ≤ C)
    (hbase : ∀ k : ℕ, 1 ≤ k → shellBit P.A₁ k < P.M₀ →
      q_tot P.A₁ k S ≤ C * φ (shellBit P.A₁ k : ℝ) * (shellLo P.A₁ k : ℝ) ^ (-η)) :
    ∀ k : ℕ, 1 ≤ k → P.M₀ ≤ shellBit P.A₁ k →
      q_tot P.A₁ k S ≤ C * φ (shellBit P.A₁ k : ℝ) * (shellLo P.A₁ k : ℝ) ^ (-η) ∧
      q_odd P.A₁ k S ≤ (1 - (2 : ℝ) ^ (-H2α) * P.R_even) *
        C * φ (shellBit P.A₁ k : ℝ) * (shellLo P.A₁ k : ℝ) ^ (-η) := by
  have hd2 : P.d % 2 = 1 := by rcases P.hd_pm with h | h <;> simp [h]
  have hd_ge : -1 ≤ P.d := by rcases P.hd_pm with h | h <;> omega
  -- Prove the total density bound for all `k ≥ 1` by strong induction, returning both inequalities for `m_k ≥ M₀`.
  suffices hmain : ∀ k : ℕ, 1 ≤ k →
      q_tot P.A₁ k S ≤ C * φ (shellBit P.A₁ k : ℝ) * (shellLo P.A₁ k : ℝ) ^ (-η) ∧
      (P.M₀ ≤ shellBit P.A₁ k →
        q_odd P.A₁ k S ≤ (1 - (2 : ℝ) ^ (-H2α) * P.R_even) *
          C * φ (shellBit P.A₁ k : ℝ) * (shellLo P.A₁ k : ℝ) ^ (-η)) by
    intro k hk hm
    exact ⟨(hmain k hk).1, (hmain k hk).2 hm⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hlt : shellBit P.A₁ k < P.M₀
    · exact ⟨hbase k hk hlt, fun hm => by omega⟩
    · set m_k : ℕ := shellBit P.A₁ k
      have hm : P.M₀ ≤ m_k := Nat.le_of_not_lt hlt
      set A_k : ℕ := shellLo P.A₁ k
      set L_k : ℕ := m_k - P.Δ_L
      have hLmin_le : P.L_min ≤ L_k := by unfold ClosureParams.L_min; omega
      have hL70 : 70 ≤ L_k := le_trans P.hLmin hLmin_le
      have hLk_pos : (0 : ℝ) < (L_k : ℝ) := by exact_mod_cast (by omega : 0 < L_k)
      have hLmin_pos : (0 : ℝ) < (P.L_min : ℝ) := by
        exact_mod_cast (by unfold ClosureParams.L_min; have := P.hLmin; omega : 0 < P.L_min)
      have hAk_pos : (0 : ℝ) < (A_k : ℝ) := by exact_mod_cast shellLo_pos P.A₁ k P.hA₁
      have hΔ_le_M0 : P.Δ_L ≤ P.M₀ := by have := P.hLmin; omega
      have hm_eq : m_k = L_k + P.Δ_L := (Nat.sub_add_cancel (le_trans hΔ_le_M0 hm)).symm
      -- Choose minimal `s_tgt ≥ 1` such that `2^{H2α (s_tgt + 1)} ≥ μ * L_k` (kept opaque to avoid `Nat.find` unfolding)
      obtain ⟨s_tgt, hs_tgt_ge1, hs_tgt_lo, hs_tgt_hi, hs_tgt_min⟩ :
          ∃ s_tgt : ℕ, 1 ≤ s_tgt ∧ P.μ * (L_k : ℝ) ≤ (2 : ℝ) ^ (H2α * ((s_tgt : ℝ) + 1)) ∧
            (2 : ℝ) ^ (H2α * ((s_tgt : ℝ) + 1)) < P.M_hi * (L_k : ℝ) ∧
            (∀ t : ℕ, 1 ≤ t → t < s_tgt → (2 : ℝ) ^ (H2α * ((t : ℝ) + 1)) < P.μ * (L_k : ℝ)) := by
        have hex_s : ∃ s : ℕ, 1 ≤ s ∧ P.μ * (L_k : ℝ) ≤ (2 : ℝ) ^ (H2α * ((s : ℝ) + 1)) := by
          have hbase_gt1 : (1 : ℝ) < (2 : ℝ) ^ H2α := Real.one_lt_rpow (by norm_num) H2α_pos
          obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (P.μ * (L_k : ℝ)) hbase_gt1
          refine ⟨n + 1, by omega, ?_⟩
          have hpow_eq : ((2 : ℝ) ^ H2α) ^ (n + 2) = (2 : ℝ) ^ (H2α * (((n + 1 : ℕ) : ℝ) + 1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            push_cast; congr 1; ring
          have hle_pow : ((2 : ℝ) ^ H2α) ^ n ≤ ((2 : ℝ) ^ H2α) ^ (n + 2) :=
            pow_le_pow_right₀ hbase_gt1.le (by omega)
          linarith only [hn, hpow_eq, hle_pow]
        let st : ℕ := Nat.find hex_s
        have hst_spec := Nat.find_spec hex_s
        have hst_ge1 : 1 ≤ st := hst_spec.1
        have hst_lo : P.μ * (L_k : ℝ) ≤ (2 : ℝ) ^ (H2α * ((st : ℝ) + 1)) := hst_spec.2
        have hst_min : ∀ t : ℕ, 1 ≤ t → t < st → (2 : ℝ) ^ (H2α * ((t : ℝ) + 1)) < P.μ * (L_k : ℝ) := by
          intro t ht1 hlt_st
          have hmin := Nat.find_min hex_s hlt_st
          push_neg at hmin
          exact hmin ht1
        have hst_hi : (2 : ℝ) ^ (H2α * ((st : ℝ) + 1)) < P.M_hi * (L_k : ℝ) := by
          have hprev_lt : (2 : ℝ) ^ (H2α * (st : ℝ)) < P.μ * (L_k : ℝ) := by
            by_cases hs1 : st = 1
            · rw [hs1, Nat.cast_one, mul_one]
              have hμL : (2 : ℝ) ^ H2α / (P.L_min : ℝ) < P.μ := P.hμ
              have h1 : (2 : ℝ) ^ H2α < P.μ * (P.L_min : ℝ) := (div_lt_iff₀ hLmin_pos).mp hμL
              have hLle : (P.L_min : ℝ) ≤ (L_k : ℝ) := by exact_mod_cast hLmin_le
              have hμp := P.μ_pos
              nlinarith only [h1, hLle, hμp]
            · have hlt' := hst_min (st - 1) (by omega) (by omega)
              have hcast : ((st - 1 : ℕ) : ℝ) + 1 = (st : ℝ) := by
                rw [Nat.cast_sub hst_ge1]; simp
              rwa [hcast] at hlt'
          have hsplit : (2 : ℝ) ^ (H2α * ((st : ℝ) + 1)) = (2 : ℝ) ^ H2α * (2 : ℝ) ^ (H2α * (st : ℝ)) := by
            rw [mul_add, mul_one, Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm]
          rw [hsplit]
          unfold ClosureParams.M_hi
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ H2α := Real.rpow_pos_of_pos (by norm_num) _
          have hmul := mul_lt_mul_of_pos_left hprev_lt h2pos
          linarith only [hmul]
        exact ⟨st, hst_ge1, hst_lo, hst_hi, hst_min⟩
      obtain ⟨M_eff, hMeff_eq⟩ : ∃ M_eff : ℝ, M_eff = (2 : ℝ) ^ (H2α * ((s_tgt : ℝ) + 1)) / (L_k : ℝ) := ⟨_, rfl⟩
      have hMeff_lo : P.μ ≤ M_eff := by rw [hMeff_eq]; exact (le_div_iff₀ hLk_pos).mpr hs_tgt_lo
      have hMeff_hi : M_eff < P.M_hi := by rw [hMeff_eq]; exact (div_lt_iff₀ hLk_pos).mpr hs_tgt_hi
      set s : ℕ := min s_tgt (k - 1)
      have hs_le_k1 : s ≤ k - 1 := min_le_right _ _
      have hs_le_tgt : s ≤ s_tgt := min_le_left _ _
      -- Bound `(s + 1) / (m_k + 1) < s_rat < 1/4`
      have hs_rat_bound : ((s : ℝ) + 1) / ((m_k : ℝ) + 1) < P.s_rat := by
        have hsR : (s : ℝ) + 1 ≤ (s_tgt : ℝ) + 1 := by exact_mod_cast (by omega : s + 1 ≤ s_tgt + 1)
        have hlog_lt : H2α * ((s_tgt : ℝ) + 1) < Real.logb 2 (P.M_hi * (L_k : ℝ)) := by
          have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
            (Real.rpow_pos_of_pos (by norm_num) _) hs_tgt_hi
          rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
        have hs_lt : (s_tgt : ℝ) + 1 < Real.logb 2 (P.M_hi * (L_k : ℝ)) / H2α :=
          (lt_div_iff₀ H2α_pos).mpr (by linarith only [hlog_lt])
        have hanti := antiOn_log2_div_shift P.M_hi_pos P.Δ_L hLmin_pos P.C1_log_gt
        have hLmin_R : (P.L_min : ℝ) ≤ (L_k : ℝ) := by exact_mod_cast hLmin_le
        have hanti_ap := hanti Set.left_mem_Ici hLmin_R hLmin_R
        dsimp only at hanti_ap
        have hmk_eq : (L_k : ℝ) + (P.Δ_L : ℝ) + 1 = (m_k : ℝ) + 1 := by
          have : L_k + P.Δ_L + 1 = m_k + 1 := by omega
          exact_mod_cast this
        have hM0_eq : (P.L_min : ℝ) + (P.Δ_L : ℝ) + 1 = (P.M₀ : ℝ) + 1 := by
          have : P.L_min + P.Δ_L + 1 = P.M₀ + 1 := by unfold ClosureParams.L_min; have := P.hLmin; omega
          exact_mod_cast this
        rw [hmk_eq, hM0_eq] at hanti_ap
        have hm1_pos : (0 : ℝ) < (m_k : ℝ) + 1 := by positivity
        calc
          ((s : ℝ) + 1) / ((m_k : ℝ) + 1)
              ≤ ((s_tgt : ℝ) + 1) / ((m_k : ℝ) + 1) := div_le_div_of_nonneg_right hsR hm1_pos.le
          _ < (Real.logb 2 (P.M_hi * (L_k : ℝ)) / H2α) / ((m_k : ℝ) + 1) :=
                div_lt_div_of_pos_right hs_lt hm1_pos
          _ = (Real.logb 2 (P.M_hi * (L_k : ℝ)) / ((m_k : ℝ) + 1)) / H2α := by ring
          _ ≤ (Real.logb 2 (P.M_hi * (P.L_min : ℝ)) / ((P.M₀ : ℝ) + 1)) / H2α :=
                div_le_div_of_nonneg_right hanti_ap H2α_pos.le
          _ = P.s_rat := by unfold ClosureParams.s_rat; rw [div_div, mul_comm ((P.M₀ : ℝ) + 1) H2α]
      -- Bound carry error `ε_d ≤ eps_star < 1/100 < 1`
      set A_low : ℕ := shellLo P.A₁ (k - s)
      set ε_d : ℝ := ((max P.d 0 : ℤ) : ℝ) * (L_k : ℝ) / (3 * (A_low : ℝ))
      have hA_low_pos : 1 ≤ A_low := shellLo_pos P.A₁ (k - s) P.hA₁
      have hA_low_R : (0 : ℝ) < (A_low : ℝ) := by exact_mod_cast hA_low_pos
      have hε_le : ε_d ≤ P.eps_star := by
        have h2s_le : (2 : ℝ) ^ (s + 1) ≤ (P.M_hi * (L_k : ℝ)) ^ (1 / H2α) := by
          have hpow1 : (2 : ℝ) ^ (H2α * ((s : ℝ) + 1)) ≤ P.M_hi * (L_k : ℝ) := by
            have hle : H2α * ((s : ℝ) + 1) ≤ H2α * ((s_tgt : ℝ) + 1) := by
              have : (s : ℝ) + 1 ≤ (s_tgt : ℝ) + 1 := by exact_mod_cast (by omega : s + 1 ≤ s_tgt + 1)
              exact mul_le_mul_of_nonneg_left this H2α_pos.le
            exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle) hs_tgt_hi.le
          have hpow2 := Real.rpow_le_rpow (Real.rpow_pos_of_pos (by norm_num) _).le hpow1
            (div_nonneg zero_le_one H2α_pos.le)
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow2
          have hexp : H2α * ((s : ℝ) + 1) * (1 / H2α) = ((s + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [H2α_pos.ne']
          rw [hexp, Real.rpow_natCast] at hpow2
          exact hpow2
        have hAk_ge_2mk : (2 : ℝ) ^ m_k ≤ (A_k : ℝ) := by
          have := pow_two_shellBit_le P.A₁ k P.hA₁
          exact_mod_cast this
        have hAk_shift : (A_k : ℝ) = (2 : ℝ) ^ s * (A_low : ℝ) := by
          exact_mod_cast shellLo_sub_shift P.A₁ k s hk hs_le_k1
        have h3Alow : 6 * (2 : ℝ) ^ m_k ≤ 3 * (A_low : ℝ) * (P.M_hi * (L_k : ℝ)) ^ (1 / H2α) := by
          have h1 : 2 * (2 : ℝ) ^ m_k ≤ 2 * ((2 : ℝ) ^ s * (A_low : ℝ)) := by
            linarith only [hAk_ge_2mk, hAk_shift]
          have h3 : 2 * (2 : ℝ) ^ m_k ≤ (A_low : ℝ) * (2 : ℝ) ^ (s + 1) :=
            le_trans h1 (le_of_eq (by rw [pow_succ]; ring))
          have h4 := mul_le_mul_of_nonneg_left h2s_le hA_low_R.le
          linarith only [h3, h4]
        have hd_nn : (0 : ℝ) ≤ ((max P.d 0 : ℤ) : ℝ) := by exact_mod_cast (le_max_right P.d 0)
        have hstep1 : ε_d ≤ ((max P.d 0 : ℤ) : ℝ) * ((L_k : ℝ) / (6 * (2 : ℝ) ^ m_k) *
            (P.M_hi * (L_k : ℝ)) ^ (1 / H2α)) := by
          unfold ε_d
          have h1 : 1 / (3 * (A_low : ℝ)) ≤ (P.M_hi * (L_k : ℝ)) ^ (1 / H2α) / (6 * (2 : ℝ) ^ m_k) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            linarith only [h3Alow]
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd_nn hLk_pos.le)
          linarith only [h2,
            show ((max P.d 0 : ℤ) : ℝ) * (L_k : ℝ) * (1 / (3 * (A_low : ℝ))) =
              ((max P.d 0 : ℤ) : ℝ) * (L_k : ℝ) / (3 * (A_low : ℝ)) by ring,
            show ((max P.d 0 : ℤ) : ℝ) * (L_k : ℝ) * ((P.M_hi * (L_k : ℝ)) ^ (1 / H2α) / (6 * (2 : ℝ) ^ m_k)) =
              ((max P.d 0 : ℤ) : ℝ) * ((L_k : ℝ) / (6 * (2 : ℝ) ^ m_k) * (P.M_hi * (L_k : ℝ)) ^ (1 / H2α)) by ring]
        have hstep2 := carry_error_step_le P.M₀ P.Δ_L P.hLmin P.M_hi_pos m_k hm
        have hmul := mul_le_mul_of_nonneg_left hstep2 hd_nn
        refine le_trans hstep1 (le_trans hmul ?_)
        unfold ClosureParams.eps_star ClosureParams.L_min
        have : ((max P.d 0 : ℤ) : ℝ) * (((P.M₀ - P.Δ_L : ℕ) : ℝ) / (6 * (2 : ℝ) ^ P.M₀) *
            (P.M_hi * ((P.M₀ - P.Δ_L : ℕ) : ℝ)) ^ (1 / H2α)) =
            ((max P.d 0 : ℤ) : ℝ) * ((P.M₀ - P.Δ_L : ℕ) : ℝ) / (6 * (2 : ℝ) ^ P.M₀) *
            (P.M_hi * ((P.M₀ - P.Δ_L : ℕ) : ℝ)) ^ (1 / H2α) := by ring
        exact this.le
      have hcarry : max P.d 0 * (L_k : ℤ) < 3 * (A_low : ℤ) := by
        have hε_lt1 : ε_d < 1 := lt_of_le_of_lt hε_le P.eps_star_lt_one
        have hR : ((max P.d 0 : ℤ) : ℝ) * (L_k : ℝ) < 3 * (A_low : ℝ) :=
          (div_lt_one (by positivity)).mp hε_lt1
        exact_mod_cast hR
      -- Apply Proposition 2.4 (`single_shell_density_le`)
      have ⟨hEven, hOdd⟩ := single_shell_density_le hd2 hd_ge hS k s L_k hk hs_le_k1 (by omega) hcarry
      -- (1) Even feedback bound
      have hEven_bd : q_even P.A₁ k S ≤
          (2 : ℝ) ^ (-H2α) * P.R_even * C * φ (m_k : ℝ) * (A_k : ℝ) ^ (-η) := by
        by_cases hk1 : k = 1
        · subst hk1
          have hq0 : q_tot P.A₁ 0 S = 0 := q_tot_zero P.A₁ S
          rw [Nat.sub_self, hq0, mul_zero] at hEven
          refine le_trans hEven ?_
          have hRp := P.R_even_pos
          have hφp := φ_pos (Nat.cast_nonneg m_k)
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-H2α)).le hRp.le) hC_pos.le) hφp.le)
            (Real.rpow_pos_of_pos hAk_pos _).le
        · have hk1' : 1 ≤ k - 1 := by omega
          have hih := (ih (k - 1) (by omega) hk1').1
          have hsh : (shellLo P.A₁ (k - 1) : ℝ) = (A_k : ℝ) / 2 := by
            have h := shellLo_succ P.A₁ (k - 1) hk1'
            have hidx : k - 1 + 1 = k := by omega
            rw [hidx] at h
            have hR : (A_k : ℝ) = 2 * (shellLo P.A₁ (k - 1) : ℝ) := by exact_mod_cast h
            linarith
          have hA_eta : (shellLo P.A₁ (k - 1) : ℝ) ^ (-η) = (2 : ℝ) ^ η * (A_k : ℝ) ^ (-η) := by
            rw [hsh, Real.div_rpow hAk_pos.le (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
          have hhalf_eta : (1 / 2 : ℝ) * (2 : ℝ) ^ η = (2 : ℝ) ^ (-H2α) := by
            unfold η
            rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num,
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          have hm_prev : shellBit P.A₁ (k - 1) + 1 = m_k := by
            have h1 := shellBit_eq_add P.A₁ (k - 1) P.hA₁ hk1'
            have h2 := shellBit_eq_add P.A₁ k P.hA₁ hk
            dsimp only [m_k]; omega
          have hφ_ratio : φ (shellBit P.A₁ (k - 1) : ℝ) ≤ P.R_even * φ (m_k : ℝ) := by
            have hm_ge1 : 1 ≤ m_k := by have := P.hM₀; omega
            have hm_prev_R : (shellBit P.A₁ (k - 1) : ℝ) = (m_k : ℝ) - 1 := by
              have : (shellBit P.A₁ (k - 1) : ℝ) + 1 = (m_k : ℝ) := by exact_mod_cast hm_prev
              linarith only [this]
            rw [hm_prev_R]
            unfold φ ClosureParams.R_even
            have hmk_pos : (0 : ℝ) < (m_k : ℝ) := by exact_mod_cast (by omega : 0 < m_k)
            have hM0_pos : (0 : ℝ) < (P.M₀ : ℝ) := by exact_mod_cast (by have := P.hM₀; omega : 0 < P.M₀)
            have hlog_le : Real.logb 2 ((m_k : ℝ) - 1 + 4) ≤ Real.logb 2 ((m_k : ℝ) + 4) :=
              Real.logb_le_logb_of_le (by norm_num) (by linarith only [hmk_pos]) (by linarith only)
            have hfrac_le : ((m_k : ℝ) + 1) / (m_k : ℝ) ≤ ((P.M₀ : ℝ) + 1) / (P.M₀ : ℝ) := by
              rw [div_le_div_iff₀ hmk_pos hM0_pos]
              have hmR : (P.M₀ : ℝ) ≤ (m_k : ℝ) := by exact_mod_cast hm
              nlinarith only [hmk_pos, hM0_pos, hmR]
            have hpow_le : (((m_k : ℝ) + 1) / (m_k : ℝ)) ^ β_star ≤
                (((P.M₀ : ℝ) + 1) / (P.M₀ : ℝ)) ^ β_star :=
              Real.rpow_le_rpow (by positivity) hfrac_le (by unfold β_star; norm_num)
            have hsimp : (m_k : ℝ) - 1 + 1 = (m_k : ℝ) := by ring
            rw [hsimp]
            have hlog_nn : 0 ≤ Real.logb 2 ((m_k : ℝ) + 4) :=
              Real.logb_nonneg (by norm_num) (by linarith only [hmk_pos])
            have hdiv1 : Real.logb 2 ((m_k : ℝ) - 1 + 4) / (m_k : ℝ) ^ β_star ≤
                Real.logb 2 ((m_k : ℝ) + 4) / (m_k : ℝ) ^ β_star :=
              div_le_div_of_nonneg_right hlog_le (Real.rpow_pos_of_pos hmk_pos _).le
            refine le_trans hdiv1 ?_
            have heq : Real.logb 2 ((m_k : ℝ) + 4) / (m_k : ℝ) ^ β_star =
                (((m_k : ℝ) + 1) / (m_k : ℝ)) ^ β_star *
                  (Real.logb 2 ((m_k : ℝ) + 4) / ((m_k : ℝ) + 1) ^ β_star) := by
              rw [Real.div_rpow (by positivity) hmk_pos.le]
              have hp1 : ((m_k : ℝ) + 1) ^ β_star ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
              have hp2 : (m_k : ℝ) ^ β_star ≠ 0 := (Real.rpow_pos_of_pos hmk_pos _).ne'
              field_simp [hp1, hp2]; ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right hpow_le
              (div_nonneg hlog_nn (Real.rpow_pos_of_pos (by positivity) _).le)
          calc
            q_even P.A₁ k S ≤ (1 / 2 : ℝ) * q_tot P.A₁ (k - 1) S := hEven
            _ ≤ (1 / 2 : ℝ) * (C * φ (shellBit P.A₁ (k - 1) : ℝ) * (shellLo P.A₁ (k - 1) : ℝ) ^ (-η)) :=
                  mul_le_mul_of_nonneg_left hih (by norm_num)
            _ = C * ((1 / 2 : ℝ) * (2 : ℝ) ^ η) * φ (shellBit P.A₁ (k - 1) : ℝ) * (A_k : ℝ) ^ (-η) := by
                  rw [hA_eta]; ring
            _ = (2 : ℝ) ^ (-H2α) * C * φ (shellBit P.A₁ (k - 1) : ℝ) * (A_k : ℝ) ^ (-η) := by
                  rw [hhalf_eta]; ring
            _ ≤ (2 : ℝ) ^ (-H2α) * C * (P.R_even * φ (m_k : ℝ)) * (A_k : ℝ) ^ (-η) := by
                  have h1 := mul_le_mul_of_nonneg_left hφ_ratio
                    (mul_nonneg (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-H2α)).le hC_pos.le)
                  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hAk_pos _).le
            _ = (2 : ℝ) ^ (-H2α) * P.R_even * C * φ (m_k : ℝ) * (A_k : ℝ) ^ (-η) := by ring
      -- (3) Type-1 stay term bound (common algebra for Case 1 with M_val = M_eff, Case 2 with M_val = μ)
      have hStay_aux : ∀ M_val : ℝ, 0 < M_val → M_val ≤ P.M_hi →
          (2 : ℝ) ^ (H2α * ((s : ℝ) + 1)) ≤ M_val * (L_k : ℝ) →
          ((M_crt A_k L_k : ℝ) / (2 * (A_k : ℝ))) *
            ((V_odd L_k A_low (2 * A_k - 1) P.d).card : ℝ) ≤
          P.base_stay * M_val ^ (pL / H2α) * φ (m_k : ℝ) * (A_k : ℝ) ^ (-η) := by
        intro M_val hMval_pos hMval_hi hpow_s
        set c_bar : ℝ := α * ((s : ℝ) + 1) + Real.logb 3 (1 / (1 - ε_d))
        have hV := V_odd_ballot_bound P.d hd_ge L_k P.L_min s A_low A_k
          (by unfold ClosureParams.L_min; have := P.hLmin; omega) hLmin_le hA_low_pos
          (shellLo_sub_shift P.A₁ k s hk hs_le_k1) hcarry (c := c_bar) le_rfl
        have hθc_eq : θ ^ c_bar = ((2 : ℝ) ^ (s + 1)) ^ pL * (1 - ε_d) ^ (-pL) :=
          θ_rpow_barrier_eq s (lt_of_le_of_lt hε_le P.eps_star_lt_one)
        -- Bound `(2^{s+1})^{pL} ≤ (M_val * L_k)^{pL / H2α}`
        have h2s_pL : ((2 : ℝ) ^ (s + 1)) ^ pL ≤ (M_val * (L_k : ℝ)) ^ (pL / H2α) := by
          have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos (by norm_num) _).le hpow_s
            (div_nonneg pL_pos.le H2α_pos.le)
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
          have hexp : H2α * ((s : ℝ) + 1) * (pL / H2α) = ((s + 1 : ℕ) : ℝ) * pL := by
            push_cast; field_simp [H2α_pos.ne']; ring
          rw [hexp, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] at h1
          exact h1
        have h1mε_pL : (1 - ε_d) ^ (-pL) ≤ (1 - P.eps_star) ^ (-pL) := by
          have hpos1 : 0 < 1 - P.eps_star := sub_pos.mpr P.eps_star_lt_one
          rw [Real.rpow_neg (by linarith [P.eps_star_lt_one]), Real.rpow_neg hpos1.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hpos1 _)
            (Real.rpow_le_rpow hpos1.le (by linarith) pL_pos.le)
        -- Bound `c_bar + 1 ≤ (α / H2α) * (1 + K_c / log_2 L_min) * log_2(m_k + 4)`
        have hc1_le : c_bar + 1 ≤ (α / H2α) * (1 + P.K_c / Real.logb 2 (P.L_min : ℝ)) *
            Real.logb 2 ((m_k : ℝ) + 4) := by
          have hs_log : (s : ℝ) + 1 ≤ Real.logb 2 (P.M_hi * (L_k : ℝ)) / H2α := by
            have hle : (2 : ℝ) ^ (H2α * ((s : ℝ) + 1)) ≤ P.M_hi * (L_k : ℝ) :=
              le_trans hpow_s (mul_le_mul_of_nonneg_right hMval_hi hLk_pos.le)
            have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
              (Real.rpow_pos_of_pos (by norm_num) _) hle
            rw [Real.logb_rpow (by norm_num) (by norm_num)] at hl
            exact (le_div_iff₀ H2α_pos).mpr (by linarith)
          have hlog3_le : Real.logb 3 (1 / (1 - ε_d)) ≤ Real.logb 3 (1 / (1 - P.eps_star)) := by
            apply Real.logb_le_logb_of_le (by norm_num)
            · exact one_div_pos.mpr (sub_pos.mpr (lt_of_le_of_lt hε_le P.eps_star_lt_one))
            · exact one_div_le_one_div_of_le (sub_pos.mpr P.eps_star_lt_one) (by linarith)
          have hlog2_split : Real.logb 2 (P.M_hi * (L_k : ℝ)) =
              Real.logb 2 P.M_hi + Real.logb 2 (L_k : ℝ) :=
            Real.logb_mul P.M_hi_pos.ne' hLk_pos.ne'
          have hc_eq : c_bar + 1 ≤ (α / H2α) * (Real.logb 2 (L_k : ℝ) + P.K_c) := by
            have h1 : α * ((s : ℝ) + 1) ≤ α * (Real.logb 2 (P.M_hi * (L_k : ℝ)) / H2α) :=
              mul_le_mul_of_nonneg_left hs_log α_pos.le
            unfold ClosureParams.K_c
            rw [hlog2_split] at h1
            have hrew : (α / H2α) * (Real.logb 2 (L_k : ℝ) +
                (Real.logb 2 P.M_hi + (H2α / α) * (1 + Real.logb 3 (1 / (1 - P.eps_star))))) =
                α * ((Real.logb 2 P.M_hi + Real.logb 2 (L_k : ℝ)) / H2α) +
                (1 + Real.logb 3 (1 / (1 - P.eps_star))) := by
              field_simp [α_pos.ne', H2α_pos.ne']; ring
            dsimp only [c_bar]; linarith only [h1, hlog3_le, hrew]
          have hlogL_ge : Real.logb 2 (P.L_min : ℝ) ≤ Real.logb 2 (L_k : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) hLmin_pos (by exact_mod_cast hLmin_le)
          have hlogLmin_pos : 0 < Real.logb 2 (P.L_min : ℝ) := by
            have h70 : (70 : ℝ) ≤ (P.L_min : ℝ) := by exact_mod_cast P.hLmin
            exact Real.logb_pos (by norm_num) (by linarith only [h70])
          have hlogLk_le : Real.logb 2 (L_k : ℝ) ≤ Real.logb 2 ((m_k : ℝ) + 4) := by
            have hleR : (L_k : ℝ) ≤ (m_k : ℝ) := by exact_mod_cast (by omega : L_k ≤ m_k)
            exact Real.logb_le_logb_of_le (by norm_num) hLk_pos (by linarith only [hleR])
          have hKc_nn : 0 ≤ P.K_c := by
            -- From `hC3_fb`, `2^{-H2α} R_even + R_plunge / μ < 1`, and `R_plunge ≥ 1`, so `μ > 1` and `M_hi > 1`!
            have hs_pos : 0 < P.s_rat := by
              unfold ClosureParams.s_rat
              have hlog_pos : 0 < Real.log (P.M_hi * (P.L_min : ℝ)) := lt_trans (by positivity) P.C1_log_gt
              have hlogb_pos : 0 < Real.logb 2 (P.M_hi * (P.L_min : ℝ)) :=
                div_pos hlog_pos (Real.log_pos (by norm_num))
              exact div_pos hlogb_pos (mul_pos H2α_pos (by positivity))
            have hRpl_ge1 : 1 ≤ P.R_plunge := by
              unfold ClosureParams.R_plunge
              have h1ms_pos : 0 < 1 - P.s_rat := by linarith only [P.s_rat_lt_quarter]
              have h1ms_le1 : 1 - P.s_rat ≤ 1 := by linarith only [hs_pos]
              rw [Real.rpow_neg h1ms_pos.le]
              exact one_le_inv₀ (Real.rpow_pos_of_pos h1ms_pos _)
                |>.mpr (Real.rpow_le_one h1ms_pos.le h1ms_le1 (by unfold β_star; norm_num))
            have hμ_gt1 : 1 < P.μ := by
              have hfb : (2 : ℝ) ^ (-H2α) * P.R_even + P.R_plunge / P.μ < 1 := P.fb_lt_one
              have hterm1 : 0 < (2 : ℝ) ^ (-H2α) * P.R_even :=
                mul_pos (Real.rpow_pos_of_pos (by norm_num) _) P.R_even_pos
              have hRμ : P.R_plunge / P.μ < 1 := by linarith only [hfb, hterm1]
              have hlt : P.R_plunge < P.μ := (div_lt_one P.μ_pos).mp hRμ
              linarith only [hRpl_ge1, hlt]
            have hMhi_gt1 : 1 < P.M_hi := lt_trans hμ_gt1 P.M_hi_gt_μ
            unfold ClosureParams.K_c
            have h1 : 0 < Real.logb 2 P.M_hi := Real.logb_pos (by norm_num) hMhi_gt1
            have h2 : 0 ≤ Real.logb 3 (1 / (1 - P.eps_star)) := by
              apply Real.logb_nonneg (by norm_num)
              rw [one_le_div (sub_pos.mpr P.eps_star_lt_one)]
              linarith only [P.eps_star_nonneg]
            have h3 : 0 < H2α / α := div_pos H2α_pos α_pos
            nlinarith only [h1, h2, h3]
          have hstep_Kc : Real.logb 2 (L_k : ℝ) + P.K_c ≤
              (1 + P.K_c / Real.logb 2 (P.L_min : ℝ)) * Real.logb 2 ((m_k : ℝ) + 4) := by
            have hmul_K : P.K_c ≤ (P.K_c / Real.logb 2 (P.L_min : ℝ)) * Real.logb 2 (L_k : ℝ) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hlogLmin_pos]
              exact mul_le_mul_of_nonneg_left hlogL_ge hKc_nn
            have hsum_L : Real.logb 2 (L_k : ℝ) + P.K_c ≤
                (1 + P.K_c / Real.logb 2 (P.L_min : ℝ)) * Real.logb 2 (L_k : ℝ) := by linarith only [hmul_K]
            exact le_trans hsum_L (mul_le_mul_of_nonneg_left hlogLk_le (by positivity))
          exact le_trans (le_trans hc_eq (mul_le_mul_of_nonneg_left hstep_Kc (div_nonneg α_pos.le H2α_pos.le)))
            (le_of_eq (by ring))
        -- Bound `L_k^{pL/H2α} / L_k^{3/2} ≤ (m_k + 1)^{-β_*} ((M₀+1)/L_min)^{β_*} L_min^{-(β_exact - β_*)}`
        have hLk_pow : (L_k : ℝ) ^ (pL / H2α) / (L_k : ℝ) ^ ((3 : ℝ) / 2) ≤
            ((m_k : ℝ) + 1) ^ (-β_star) * (((P.M₀ : ℝ) + 1) / (P.L_min : ℝ)) ^ β_star *
              (P.L_min : ℝ) ^ (-(β_exact - β_star)) := by
          have hexp1 : (L_k : ℝ) ^ (pL / H2α) / (L_k : ℝ) ^ ((3 : ℝ) / 2) = (L_k : ℝ) ^ (-β_exact) := by
            rw [← Real.rpow_sub hLk_pos]; unfold β_exact; congr 1; ring
          have hexp2 : (L_k : ℝ) ^ (-β_exact) =
              ((m_k : ℝ) + 1) ^ (-β_star) * (((m_k : ℝ) + 1) / (L_k : ℝ)) ^ β_star *
                (L_k : ℝ) ^ (-(β_exact - β_star)) := by
            rw [Real.div_rpow (by positivity) hLk_pos.le,
                Real.rpow_neg (by positivity : (0 : ℝ) ≤ (m_k : ℝ) + 1)]
            have h1 : (((m_k : ℝ) + 1) ^ β_star)⁻¹ * (((m_k : ℝ) + 1) ^ β_star / (L_k : ℝ) ^ β_star) =
                (L_k : ℝ) ^ (-β_star) := by
              rw [Real.rpow_neg hLk_pos.le]
              have hp : ((m_k : ℝ) + 1) ^ β_star ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
              field_simp [hp]
            rw [h1, ← Real.rpow_add hLk_pos]
            congr 1; ring
          rw [hexp1, hexp2]
          have hfrac : ((m_k : ℝ) + 1) / (L_k : ℝ) ≤ ((P.M₀ : ℝ) + 1) / (P.L_min : ℝ) := by
            have h1 : ((m_k : ℝ) + 1) / (L_k : ℝ) = 1 + ((P.Δ_L : ℝ) + 1) / (L_k : ℝ) := by
              have : (m_k : ℝ) = (L_k : ℝ) + (P.Δ_L : ℝ) := by exact_mod_cast hm_eq
              rw [this]; field_simp [hLk_pos.ne']; ring
            have h2 : ((P.M₀ : ℝ) + 1) / (P.L_min : ℝ) = 1 + ((P.Δ_L : ℝ) + 1) / (P.L_min : ℝ) := by
              have : (P.M₀ : ℝ) = (P.L_min : ℝ) + (P.Δ_L : ℝ) := by
                unfold ClosureParams.L_min; have := P.hLmin; exact_mod_cast (by omega : P.M₀ = (P.M₀ - P.Δ_L) + P.Δ_L)
              rw [this]; field_simp [hLmin_pos.ne']; ring
            rw [h1, h2]
            have hle : ((P.Δ_L : ℝ) + 1) / (L_k : ℝ) ≤ ((P.Δ_L : ℝ) + 1) / (P.L_min : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hLmin_pos (by exact_mod_cast hLmin_le)
            linarith only [hle]
          have hpowA : (((m_k : ℝ) + 1) / (L_k : ℝ)) ^ β_star ≤ (((P.M₀ : ℝ) + 1) / (P.L_min : ℝ)) ^ β_star :=
            Real.rpow_le_rpow (by positivity) hfrac (by unfold β_star; norm_num)
          have hpowB : (L_k : ℝ) ^ (-(β_exact - β_star)) ≤ (P.L_min : ℝ) ^ (-(β_exact - β_star)) := by
            have hdiff_pos : 0 < β_exact - β_star := sub_pos.mpr β_star_lt_β_exact
            rw [Real.rpow_neg hLk_pos.le, Real.rpow_neg hLmin_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hLmin_pos _)
              (Real.rpow_le_rpow hLmin_pos.le (by exact_mod_cast hLmin_le) hdiff_pos.le)
          have hprod := mul_le_mul hpowA hpowB (Real.rpow_pos_of_pos hLk_pos _).le (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hprod
            (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (m_k : ℝ) + 1) (-β_star)).le
          linarith only [hmul]
        -- Combine CRT ratio, ballot bound, `h2s_pL`, `h1mε_pL`, `hc1_le`, `hLk_pow`
        have hCRT : ((M_crt A_k L_k : ℝ) / (2 * (A_k : ℝ))) * (2 : ℝ) ^ (H2α * (L_k : ℝ)) ≤
            P.γ_crt * (A_k : ℝ) ^ (-η) := by
          rw [M_crt_ratio_eq A_k L_k (shellLo_pos P.A₁ k P.hA₁)]
          exact mul_le_mul_of_nonneg_right (P.hγ_crt k hk hm) (Real.rpow_pos_of_pos hAk_pos _).le
        have hCRT_nn : 0 ≤ (M_crt A_k L_k : ℝ) / (2 * (A_k : ℝ)) := by positivity
        have hstepA := mul_le_mul_of_nonneg_left hV hCRT_nn
        have hCbal_nn : 0 ≤ C_bal_raw P.L_min := by
          unfold C_bal_raw C_B_fwd C_loc C_B_rev Sigma_rev
          have hαp := α_pos
          have hθp := θ_pos
          have hqp := qθ_pos
          have h1mqp := sub_pos.mpr qθ_lt_one
          have h1mαp := one_sub_α_pos
          have hlθp : 0 < Real.log θ :=
            lt_trans (by norm_num : (0 : ℝ) < 53620753 / 10 ^ 8) log_θ_bounds.1
          have h70 : (70 : ℝ) ≤ (P.L_min : ℝ) := by exact_mod_cast P.hLmin
          have hL3 : (0 : ℝ) < (P.L_min : ℝ) - 3 := by linarith only [h70]
          positivity
        have hθc_le : θ ^ c_bar ≤ M_val ^ (pL / H2α) * (L_k : ℝ) ^ (pL / H2α) * (1 - P.eps_star) ^ (-pL) := by
          rw [hθc_eq]
          have hmul := mul_le_mul h2s_pL h1mε_pL (Real.rpow_pos_of_pos (sub_pos.mpr (lt_of_le_of_lt hε_le P.eps_star_lt_one)) _).le
            (Real.rpow_pos_of_pos (mul_pos hMval_pos hLk_pos) _).le
          rw [Real.mul_rpow hMval_pos.le hLk_pos.le] at hmul
          exact hmul
        have hφ_eq : φ (m_k : ℝ) = Real.logb 2 ((m_k : ℝ) + 4) * ((m_k : ℝ) + 1) ^ (-β_star) := by
          unfold φ; rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (m_k : ℝ) + 1), div_eq_mul_inv]
        have hγ_nn : 0 ≤ P.γ_crt := by
          have h0 : 0 ≤ ((M_crt A_k L_k : ℝ) / (2 * ((A_k : ℝ) / (2 : ℝ) ^ L_k) ^ H2α)) := by positivity
          exact le_trans h0 (P.hγ_crt k hk hm)
        have hCbal_pos : 0 ≤ P.C_bal := le_trans hCbal_nn P.hC_bal
        have hc_nn : 0 ≤ c_bar + 1 := by
          have h1 : 0 ≤ Real.logb 3 (1 / (1 - ε_d)) := by
            apply Real.logb_nonneg (by norm_num)
            rw [one_le_div (sub_pos.mpr (lt_of_le_of_lt hε_le P.eps_star_lt_one))]
            have hd_nn : (0 : ℝ) ≤ ((max P.d 0 : ℤ) : ℝ) := by exact_mod_cast (le_max_right P.d 0)
            have : 0 ≤ ε_d := by unfold ε_d; positivity
            linarith
          have : 0 ≤ α * ((s : ℝ) + 1) := mul_nonneg α_pos.le (by positivity)
          dsimp only [c_bar]; linarith
        refine le_trans hstepA ?_
        have hrew1 : (M_crt A_k L_k : ℝ) / (2 * (A_k : ℝ)) *
              (C_bal_raw P.L_min * ((c_bar + 1) / (L_k : ℝ) ^ ((3 : ℝ) / 2)) *
                (2 : ℝ) ^ (H2α * (L_k : ℝ)) * θ ^ c_bar) =
            ((M_crt A_k L_k : ℝ) / (2 * (A_k : ℝ)) * (2 : ℝ) ^ (H2α * (L_k : ℝ))) *
              (C_bal_raw P.L_min * ((c_bar + 1) / (L_k : ℝ) ^ ((3 : ℝ) / 2)) * θ ^ c_bar) := by ring
        rw [hrew1]
        have hprod1 : C_bal_raw P.L_min * ((c_bar + 1) / (L_k : ℝ) ^ ((3 : ℝ) / 2)) * θ ^ c_bar ≤
            P.C_bal * (1 - P.eps_star) ^ (-pL) *
              ((α / H2α) * (1 + P.K_c / Real.logb 2 (P.L_min : ℝ)) * Real.logb 2 ((m_k : ℝ) + 4)) *
              (((m_k : ℝ) + 1) ^ (-β_star) * (((P.M₀ : ℝ) + 1) / (P.L_min : ℝ)) ^ β_star *
                (P.L_min : ℝ) ^ (-(β_exact - β_star))) * M_val ^ (pL / H2α) := by
          have hb1 : C_bal_raw P.L_min * ((c_bar + 1) / (L_k : ℝ) ^ ((3 : ℝ) / 2)) * θ ^ c_bar ≤
              P.C_bal * ((c_bar + 1) / (L_k : ℝ) ^ ((3 : ℝ) / 2)) *
                (M_val ^ (pL / H2α) * (L_k : ℝ) ^ (pL / H2α) * (1 - P.eps_star) ^ (-pL)) := by
            have h1 := mul_le_mul_of_nonneg_right P.hC_bal (div_nonneg hc_nn (Real.rpow_pos_of_pos hLk_pos ((3 : ℝ) / 2)).le)
            exact mul_le_mul h1 hθc_le (Real.rpow_pos_of_pos θ_pos c_bar).le
              (mul_nonneg hCbal_pos (div_nonneg hc_nn (Real.rpow_pos_of_pos hLk_pos ((3 : ℝ) / 2)).le))
          refine le_trans hb1 ?_
          have hrew2 : P.C_bal * ((c_bar + 1) / (L_k : ℝ) ^ ((3 : ℝ) / 2)) *
                (M_val ^ (pL / H2α) * (L_k : ℝ) ^ (pL / H2α) * (1 - P.eps_star) ^ (-pL)) =
              (P.C_bal * (1 - P.eps_star) ^ (-pL) * M_val ^ (pL / H2α)) *
                ((c_bar + 1) * ((L_k : ℝ) ^ (pL / H2α) / (L_k : ℝ) ^ ((3 : ℝ) / 2))) := by ring
          rw [hrew2]
          have hfac_nn : 0 ≤ P.C_bal * (1 - P.eps_star) ^ (-pL) * M_val ^ (pL / H2α) := by
            have h1 := Real.rpow_pos_of_pos (sub_pos.mpr P.eps_star_lt_one) (-pL)
            have h2 := Real.rpow_pos_of_pos hMval_pos (pL / H2α)
            positivity
          have hinner := mul_le_mul hc1_le hLk_pow
            (div_nonneg (Real.rpow_pos_of_pos hLk_pos (pL / H2α)).le (Real.rpow_pos_of_pos hLk_pos ((3 : ℝ) / 2)).le)
            (le_trans hc_nn hc1_le)
          have htot := mul_le_mul_of_nonneg_left hinner hfac_nn
          linarith only [htot]
        have htot2 := mul_le_mul hCRT hprod1
          (by have hθp := Real.rpow_pos_of_pos θ_pos c_bar; positivity)
          (mul_nonneg hγ_nn (Real.rpow_pos_of_pos hAk_pos _).le)
        refine le_trans htot2 ?_
        unfold ClosureParams.base_stay
        rw [hφ_eq]
        have heq_final : P.γ_crt * (A_k : ℝ) ^ (-η) *
            (P.C_bal * (1 - P.eps_star) ^ (-pL) *
              (α / H2α * (1 + P.K_c / Real.logb 2 (P.L_min : ℝ)) * Real.logb 2 ((m_k : ℝ) + 4)) *
              (((m_k : ℝ) + 1) ^ (-β_star) * (((P.M₀ : ℝ) + 1) / (P.L_min : ℝ)) ^ β_star *
                (P.L_min : ℝ) ^ (-(β_exact - β_star))) * M_val ^ (pL / H2α)) =
            P.γ_crt * P.C_bal * (1 - P.eps_star) ^ (-pL) * (α / H2α) *
              (1 + P.K_c / Real.logb 2 (P.L_min : ℝ)) * (((P.M₀ : ℝ) + 1) / (P.L_min : ℝ)) ^ β_star *
              (P.L_min : ℝ) ^ (-(β_exact - β_star)) * M_val ^ (pL / H2α) *
              (Real.logb 2 ((m_k : ℝ) + 4) * ((m_k : ℝ) + 1) ^ (-β_star)) * (A_k : ℝ) ^ (-η) := by ring
        exact heq_final.le
      -- Now split Case 1 (`s_tgt ≤ k - 1`) vs Case 2 (`k - 1 < s_tgt`)
      have hOdd_bd : q_odd P.A₁ k S ≤
          (1 - (2 : ℝ) ^ (-H2α) * P.R_even) * C * φ (m_k : ℝ) * (A_k : ℝ) ^ (-η) := by
        by_cases hcase1 : s_tgt ≤ k - 1
        · -- Case 1: `s = s_tgt`, `2^{H2α(s+1)} = M_eff * L_k`
          have hs_eq : s = s_tgt := min_eq_left hcase1
          have hpow_eq : (2 : ℝ) ^ (H2α * ((s : ℝ) + 1)) = M_eff * (L_k : ℝ) := by
            rw [hs_eq, hMeff_eq]; field_simp [hLk_pos.ne']
          have hStay := hStay_aux M_eff (lt_of_lt_of_le P.μ_pos hMeff_lo) hMeff_hi.le hpow_eq.le
          -- Type-2 plunge feedback bound
          have hPlunge : ((L_k : ℝ) / (2 : ℝ) ^ (s + 1)) * q_tot P.A₁ (k - 1 - s) S ≤
              (P.R_plunge / M_eff) * C * φ (m_k : ℝ) * (A_k : ℝ) ^ (-η) := by
            by_cases hj0 : k - 1 - s = 0
            · rw [hj0, q_tot_zero, mul_zero]
              have hRp := P.R_plunge_pos
              have hMp := lt_of_lt_of_le P.μ_pos hMeff_lo
              have hφp := φ_pos (Nat.cast_nonneg m_k)
              exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hRp.le hMp.le) hC_pos.le) hφp.le)
                (Real.rpow_pos_of_pos hAk_pos _).le
            · have hj1 : 1 ≤ k - 1 - s := by omega
              have hih_j := (ih (k - 1 - s) (by omega) hj1).1
              have hsh_j : (A_k : ℝ) = (2 : ℝ) ^ (s + 1) * (shellLo P.A₁ (k - 1 - s) : ℝ) := by
                have h := shellLo_sub_shift P.A₁ k (s + 1) hk (by omega)
                have hidx : k - (s + 1) = k - 1 - s := by omega
                rw [hidx] at h; exact_mod_cast h
              have hAj_pos : (0 : ℝ) < (shellLo P.A₁ (k - 1 - s) : ℝ) := by
                exact_mod_cast shellLo_pos P.A₁ (k - 1 - s) P.hA₁
              have hAj_eta : (shellLo P.A₁ (k - 1 - s) : ℝ) ^ (-η) =
                  (2 : ℝ) ^ (η * ((s : ℝ) + 1)) * (A_k : ℝ) ^ (-η) := by
                have hdiv : (shellLo P.A₁ (k - 1 - s) : ℝ) = (A_k : ℝ) / (2 : ℝ) ^ (s + 1) := by
                  rw [hsh_j]; field_simp [pow_ne_zero (s + 1) (by norm_num : (2 : ℝ) ≠ 0)]
                rw [hdiv, Real.div_rpow hAk_pos.le (by positivity),
                    ← Real.rpow_natCast (2 : ℝ) (s + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                    show ((s + 1 : ℕ) : ℝ) * -η = -(η * ((s : ℝ) + 1)) by push_cast; ring,
                    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
              have hcoeff_eq : ((L_k : ℝ) / (2 : ℝ) ^ (s + 1)) * (2 : ℝ) ^ (η * ((s : ℝ) + 1)) = 1 / M_eff := by
                have h2s : ((2 : ℝ) ^ (s + 1))⁻¹ * (2 : ℝ) ^ (η * ((s : ℝ) + 1)) =
                    ((2 : ℝ) ^ (H2α * ((s : ℝ) + 1)))⁻¹ := by
                  rw [← Real.rpow_natCast (2 : ℝ) (s + 1), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
                  unfold η; push_cast; congr 1; ring
                have h1 : (L_k : ℝ) / (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ (η * ((s : ℝ) + 1)) =
                    (L_k : ℝ) * (((2 : ℝ) ^ (s + 1))⁻¹ * (2 : ℝ) ^ (η * ((s : ℝ) + 1))) := by ring
                rw [h1, h2s, hpow_eq]
                have hMeff_pos : 0 < M_eff := lt_of_lt_of_le P.μ_pos hMeff_lo
                field_simp [hLk_pos.ne', hMeff_pos.ne']; ring
              -- Bound `φ(m_{k-1-s}) ≤ R_plunge * φ(m_k)`
              have hm_j : shellBit P.A₁ (k - 1 - s) + (s + 1) = m_k := by
                have hbit := shellBit_eq_add P.A₁ (k - 1 - s) P.hA₁ hj1
                have hbitk := shellBit_eq_add P.A₁ k P.hA₁ hk
                dsimp only [m_k]; omega
              have hφ_j : φ (shellBit P.A₁ (k - 1 - s) : ℝ) ≤ P.R_plunge * φ (m_k : ℝ) := by
                set m_j := shellBit P.A₁ (k - 1 - s)
                have hmj_R : (m_j : ℝ) + 1 = ((m_k : ℝ) + 1) * (1 - ((s : ℝ) + 1) / ((m_k : ℝ) + 1)) := by
                  have h1 : (m_j : ℝ) + ((s : ℝ) + 1) = (m_k : ℝ) := by exact_mod_cast hm_j
                  have hmk1_ne : (m_k : ℝ) + 1 ≠ 0 := by positivity
                  field_simp [hmk1_ne]; linarith only [h1]
                have h1m_pos : 0 < 1 - ((s : ℝ) + 1) / ((m_k : ℝ) + 1) := by
                  linarith only [hs_rat_bound, P.s_rat_lt_quarter]
                have hlog_le : Real.logb 2 ((m_j : ℝ) + 4) ≤ Real.logb 2 ((m_k : ℝ) + 4) := by
                  have hleR : (m_j : ℝ) ≤ (m_k : ℝ) := by exact_mod_cast (by omega : m_j ≤ m_k)
                  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith only [hleR])
                have hpow_le : (1 - ((s : ℝ) + 1) / ((m_k : ℝ) + 1)) ^ (-β_star) ≤ P.R_plunge := by
                  unfold ClosureParams.R_plunge
                  have h1ms_pos : 0 < 1 - P.s_rat := by linarith only [P.s_rat_lt_quarter]
                  rw [Real.rpow_neg h1m_pos.le, Real.rpow_neg h1ms_pos.le]
                  exact inv_anti₀ (Real.rpow_pos_of_pos h1ms_pos _)
                    (Real.rpow_le_rpow h1ms_pos.le (by linarith only [hs_rat_bound]) (by unfold β_star; norm_num))
                unfold φ
                have hdiv1 : Real.logb 2 ((m_j : ℝ) + 4) / ((m_j : ℝ) + 1) ^ β_star ≤
                    Real.logb 2 ((m_k : ℝ) + 4) / ((m_j : ℝ) + 1) ^ β_star :=
                  div_le_div_of_nonneg_right hlog_le (Real.rpow_pos_of_pos (by positivity) _).le
                refine le_trans hdiv1 ?_
                rw [hmj_R, Real.mul_rpow (by positivity) h1m_pos.le]
                have heq : Real.logb 2 ((m_k : ℝ) + 4) /
                      (((m_k : ℝ) + 1) ^ β_star * (1 - ((s : ℝ) + 1) / ((m_k : ℝ) + 1)) ^ β_star) =
                    (1 - ((s : ℝ) + 1) / ((m_k : ℝ) + 1)) ^ (-β_star) *
                      (Real.logb 2 ((m_k : ℝ) + 4) / ((m_k : ℝ) + 1) ^ β_star) := by
                  rw [Real.rpow_neg h1m_pos.le]; ring
                rw [heq]
                have hlog_nn : 0 ≤ Real.logb 2 ((m_k : ℝ) + 4) := Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) m_k])
                exact mul_le_mul_of_nonneg_right hpow_le
                  (div_nonneg hlog_nn (Real.rpow_pos_of_pos (by positivity) _).le)
              calc
                ((L_k : ℝ) / (2 : ℝ) ^ (s + 1)) * q_tot P.A₁ (k - 1 - s) S
                    ≤ ((L_k : ℝ) / (2 : ℝ) ^ (s + 1)) *
                        (C * φ (shellBit P.A₁ (k - 1 - s) : ℝ) * (shellLo P.A₁ (k - 1 - s) : ℝ) ^ (-η)) :=
                      mul_le_mul_of_nonneg_left hih_j (by positivity)
                _ = ((L_k : ℝ) / (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ (η * ((s : ℝ) + 1))) *
                      C * φ (shellBit P.A₁ (k - 1 - s) : ℝ) * (A_k : ℝ) ^ (-η) := by
                      rw [hAj_eta]; ring
                _ = (1 / M_eff) * C * φ (shellBit P.A₁ (k - 1 - s) : ℝ) * (A_k : ℝ) ^ (-η) := by
                      rw [hcoeff_eq]
                _ ≤ (1 / M_eff) * C * (P.R_plunge * φ (m_k : ℝ)) * (A_k : ℝ) ^ (-η) := by
                      have h1 := mul_le_mul_of_nonneg_left hφ_j
                        (mul_nonneg (div_nonneg zero_le_one (lt_of_lt_of_le P.μ_pos hMeff_lo).le) hC_pos.le)
                      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hAk_pos _).le
                _ = (P.R_plunge / M_eff) * C * φ (m_k : ℝ) * (A_k : ℝ) ^ (-η) := by ring
          -- Close Case 1 using `hC_tail M_eff`
          have hden_pos : 0 < 1 - (2 : ℝ) ^ (-H2α) * P.R_even - P.R_plunge / M_eff := by
            have h1 : P.R_plunge / M_eff ≤ P.R_plunge / P.μ :=
              div_le_div_of_nonneg_left P.R_plunge_pos.le P.μ_pos hMeff_lo
            have hfb : (2 : ℝ) ^ (-H2α) * P.R_even + P.R_plunge / P.μ < 1 := P.fb_lt_one
            linarith only [h1, hfb]
          have hCt := hC_tail M_eff hMeff_lo hMeff_hi.le
          have hCt2 : P.base_stay * M_eff ^ (pL / H2α) ≤
              C * (1 - (2 : ℝ) ^ (-H2α) * P.R_even - P.R_plunge / M_eff) := by
            have h1 : P.base_stay * M_eff ^ (pL / H2α) / (1 - (2 : ℝ) ^ (-H2α) * P.R_even - P.R_plunge / M_eff) ≤ C := by
              linarith only [hCt, show P.base_stay * (M_eff ^ (pL / H2α) /
                (1 - (2 : ℝ) ^ (-H2α) * P.R_even - P.R_plunge / M_eff)) =
                P.base_stay * M_eff ^ (pL / H2α) /
                (1 - (2 : ℝ) ^ (-H2α) * P.R_even - P.R_plunge / M_eff) by ring]
            exact (div_le_iff₀ hden_pos).mp h1
          have hcomb_coeff : P.base_stay * M_eff ^ (pL / H2α) + (P.R_plunge / M_eff) * C ≤
              (1 - (2 : ℝ) ^ (-H2α) * P.R_even) * C := by linarith only [hCt2]
          have hφA_nn : 0 ≤ φ (m_k : ℝ) * (A_k : ℝ) ^ (-η) :=
            mul_nonneg (φ_pos (Nat.cast_nonneg m_k)).le (Real.rpow_pos_of_pos hAk_pos _).le
          have htot := le_trans hOdd (add_le_add hStay hPlunge)
          have hmul := mul_le_mul_of_nonneg_right hcomb_coeff hφA_nn
          linarith only [htot, hmul]
        · -- Case 2: `k - 1 < s_tgt`, so `s = k - 1`, `q_{k - 1 - s} = q_0 = 0`, `2^{H2α(s+1)} < μ * L_k`
          have hs_eq : s = k - 1 := min_eq_right (by omega)
          have hq0 : q_tot P.A₁ (k - 1 - s) S = 0 := by rw [hs_eq, Nat.sub_self, q_tot_zero]
          rw [hq0, mul_zero, add_zero] at hOdd
          have hpow_lt : (2 : ℝ) ^ (H2α * ((s : ℝ) + 1)) < P.μ * (L_k : ℝ) := by
            by_cases hs0 : s = 0
            · rw [hs0, Nat.cast_zero, zero_add, mul_one]
              have h1 : (2 : ℝ) ^ H2α < P.μ * (P.L_min : ℝ) := (div_lt_iff₀ hLmin_pos).mp P.hμ
              have h2 : (P.L_min : ℝ) ≤ (L_k : ℝ) := by exact_mod_cast hLmin_le
              have hμp := P.μ_pos
              nlinarith only [h1, h2, hμp]
            · exact hs_tgt_min s (by omega) (by omega)
          have hStay := hStay_aux P.μ P.μ_pos P.M_hi_gt_μ.le hpow_lt.le
          have hden_pos : 0 < 1 - (2 : ℝ) ^ (-H2α) * P.R_even - P.R_plunge / P.μ := by
            have hfb : (2 : ℝ) ^ (-H2α) * P.R_even + P.R_plunge / P.μ < 1 := P.fb_lt_one
            linarith only [hfb]
          have hCt := hC_tail P.μ le_rfl P.M_hi_gt_μ.le
          have hCt2 : P.base_stay * P.μ ^ (pL / H2α) ≤
              C * (1 - (2 : ℝ) ^ (-H2α) * P.R_even - P.R_plunge / P.μ) := by
            have h1 : P.base_stay * P.μ ^ (pL / H2α) / (1 - (2 : ℝ) ^ (-H2α) * P.R_even - P.R_plunge / P.μ) ≤ C := by
              linarith only [hCt, show P.base_stay * (P.μ ^ (pL / H2α) /
                (1 - (2 : ℝ) ^ (-H2α) * P.R_even - P.R_plunge / P.μ)) =
                P.base_stay * P.μ ^ (pL / H2α) /
                (1 - (2 : ℝ) ^ (-H2α) * P.R_even - P.R_plunge / P.μ) by ring]
            exact (div_le_iff₀ hden_pos).mp h1
          have hdrop : C * (1 - (2 : ℝ) ^ (-H2α) * P.R_even - P.R_plunge / P.μ) ≤
              (1 - (2 : ℝ) ^ (-H2α) * P.R_even) * C := by
            have hpos : 0 < C * (P.R_plunge / P.μ) := mul_pos hC_pos (div_pos P.R_plunge_pos P.μ_pos)
            linarith only [hpos]
          have hφA_nn : 0 ≤ φ (m_k : ℝ) * (A_k : ℝ) ^ (-η) :=
            mul_nonneg (φ_pos (Nat.cast_nonneg m_k)).le (Real.rpow_pos_of_pos hAk_pos _).le
          have hmul := mul_le_mul_of_nonneg_right (le_trans hCt2 hdrop) hφA_nn
          linarith only [hOdd, hStay, hmul]
      refine ⟨?_, fun _ => hOdd_bd⟩
      rw [q_tot_eq_even_add_odd]
      linarith only [hEven_bd, hOdd_bd]

/-! ### Exact Quasiconvex Endpoint Supremum & Remark 4.2 Subinterval Certification -/

/-- Exact supremum of `f(M) = M^p / (A - B / M)` on `[μ, M_hi]` is attained at the endpoints
`μ` or `M_hi`, because `(d/dM) log f(M) = (p A M - (1 + p) B) / (M (A M - B))` has a unique root. -/
theorem quasiconvex_endpoint_sup {p A B μ M_hi : ℝ}
    (hp : 0 < p) (hA : 0 < A) (hB : 0 < B) (_hμ : 0 < μ) (hBA : B / A < μ) (_hle : μ ≤ M_hi)
    {M : ℝ} (hM1 : μ ≤ M) (hM2 : M ≤ M_hi) :
    M ^ p / (A - B / M) ≤ max (μ ^ p / (A - B / μ)) (M_hi ^ p / (A - B / M_hi)) := by
  let f : ℝ → ℝ := fun x => x ^ p / (A - B / x)
  have hf_pos : ∀ x > B / A, 0 < f x := by
    intro x hx
    have hxpos : 0 < x := lt_trans (div_pos hB hA) hx
    have hden : 0 < A - B / x := by
      have : B < A * x := (div_lt_iff₀ hA).mp hx |> fun h => by linarith
      have : B / x < A := (div_lt_iff₀ hxpos).mpr (by linarith)
      linarith
    exact div_pos (Real.rpow_pos_of_pos hxpos _) hden
  have hderiv : ∀ x > B / A,
      HasDerivAt (fun t => Real.log (f t)) ((p * A * x - (1 + p) * B) / (x * (A * x - B))) x := by
    intro x hx
    have hxpos : 0 < x := lt_trans (div_pos hB hA) hx
    have hAxB : 0 < A * x - B := by
      have := (div_lt_iff₀ hA).mp hx; linarith
    have hEq : (fun t => Real.log (f t)) =ᶠ[nhds x]
        (fun t => (p + 1) * Real.log t - Real.log (A * t - B)) := by
      filter_upwards [eventually_gt_nhds hx] with t ht
      have htpos : 0 < t := lt_trans (div_pos hB hA) ht
      have hAtB : 0 < A * t - B := by have := (div_lt_iff₀ hA).mp ht; linarith
      have hrew : f t = t ^ (p + 1) / (A * t - B) := by
        dsimp only [f]
        rw [Real.rpow_add htpos, Real.rpow_one]
        have hden : A - B / t = (A * t - B) / t := by field_simp [htpos.ne']
        rw [hden]; field_simp [htpos.ne', hAtB.ne']
      rw [hrew, Real.log_div (Real.rpow_pos_of_pos htpos _).ne' hAtB.ne', Real.log_rpow htpos]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
    have hd1 : HasDerivAt (fun t => (p + 1) * Real.log t) ((p + 1) / x) x := by
      convert (Real.hasDerivAt_log hxpos.ne').const_mul (p + 1) using 1
    have hd2 : HasDerivAt (fun t => Real.log (A * t - B)) (A / (A * x - B)) x := by
      have hlin : HasDerivAt (fun t => A * t - B) A x := by
        simpa using ((hasDerivAt_id x).const_mul A).sub_const B
      exact hlin.log hAxB.ne'
    convert hd1.sub hd2 using 1
    field_simp [hxpos.ne', hAxB.ne']
    ring
  set Mstar : ℝ := (1 + p) * B / (p * A)
  have hMstar_gt : B / A < Mstar := by
    dsimp only [Mstar]
    rw [div_lt_div_iff₀ hA (mul_pos hp hA)]
    nlinarith
  by_cases hMle : M ≤ Mstar
  · -- Antitone on `(B / A, Mstar]`: `f M ≤ f μ`
    have hanti : AntitoneOn (fun t => Real.log (f t)) (Set.Ioc (B / A) Mstar) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc (B / A) Mstar)
      · intro x hx; exact (hderiv x hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hderiv x hx.1).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hderiv x hx.1).deriv]
        have hxpos : 0 < x := lt_trans (div_pos hB hA) hx.1
        have hAxB : 0 < A * x - B := by have := (div_lt_iff₀ hA).mp hx.1; linarith
        apply div_nonpos_of_nonpos_of_nonneg _ (mul_pos hxpos hAxB).le
        have hxM : x ≤ (1 + p) * B / (p * A) := hx.2.le
        have := (le_div_iff₀ (mul_pos hp hA)).mp hxM
        linarith
    have hlog := hanti ⟨hBA, le_trans hM1 hMle⟩ ⟨lt_of_lt_of_le hBA hM1, hMle⟩ hM1
    have hle_f : f M ≤ f μ :=
      (Real.log_le_log_iff (hf_pos M (lt_of_lt_of_le hBA hM1)) (hf_pos μ hBA)).mp hlog
    exact le_trans hle_f (le_max_left _ _)
  · -- Monotone on `[Mstar, ∞)`: `f M ≤ f M_hi`
    push_neg at hMle
    have hmono : MonotoneOn (fun t => Real.log (f t)) (Set.Ici Mstar) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici Mstar)
      · intro x hx; exact (hderiv x (lt_of_lt_of_le hMstar_gt hx)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hderiv x (lt_trans hMstar_gt hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hderiv x (lt_trans hMstar_gt hx)).deriv]
        have hxpos : 0 < x := lt_trans (div_pos hB hA) (lt_trans hMstar_gt hx)
        have hAxB : 0 < A * x - B := by have := (div_lt_iff₀ hA).mp (lt_trans hMstar_gt hx); linarith
        apply div_nonneg _ (mul_pos hxpos hAxB).le
        have hxM : (1 + p) * B / (p * A) ≤ x := hx.le
        have := (div_le_iff₀ (mul_pos hp hA)).mp hxM
        linarith
    have hlog := hmono hMle.le (le_trans hMle.le hM2) hM2
    have hle_f : f M ≤ f M_hi :=
      (Real.log_le_log_iff (hf_pos M (lt_trans hMstar_gt hMle)) (hf_pos M_hi (lt_of_lt_of_le (lt_trans hMstar_gt hMle) hM2))).mp hlog
    exact le_trans hle_f (le_max_right _ _)

/-- Remark 4.2: General `n_sub`-subinterval certification lemma for the supremum in (4.1). -/
theorem subinterval_sup_le {p A B μ M_hi K : ℝ} (n_sub : ℕ) (hn : 1 ≤ n_sub)
    (hp : 0 < p) (hB : 0 < B) (hμ : 0 < μ) (hle : μ < M_hi)
    (hden : 0 < A - B / μ)
    (hgrid : ∀ i : ℕ, i < n_sub →
      let step := (M_hi - μ) / (n_sub : ℝ)
      let M_i := μ + (i : ℝ) * step
      let M_ip1 := μ + ((i + 1 : ℕ) : ℝ) * step
      M_ip1 ^ p / (A - B / M_i) ≤ K)
    {M : ℝ} (hM1 : μ ≤ M) (hM2 : M ≤ M_hi) :
    M ^ p / (A - B / M) ≤ K := by
  have hn_pos : (0 : ℝ) < (n_sub : ℝ) := by exact_mod_cast (by omega : 0 < n_sub)
  set step : ℝ := (M_hi - μ) / (n_sub : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hle) hn_pos
  set i : ℕ := min (n_sub - 1) (Nat.floor ((M - μ) / step))
  have hi_lt : i < n_sub := lt_of_le_of_lt (min_le_left _ _) (by omega)
  have hMi_le : μ + (i : ℝ) * step ≤ M := by
    have hfl : (i : ℝ) ≤ (M - μ) / step := by
      have h1 : (i : ℝ) ≤ (Nat.floor ((M - μ) / step) : ℝ) := by exact_mod_cast min_le_right _ _
      exact le_trans h1 (Nat.floor_le (div_nonneg (sub_nonneg.mpr hM1) hstep_pos.le))
    have := (le_div_iff₀ hstep_pos).mp hfl
    linarith
  have hM_le_ip1 : M ≤ μ + ((i + 1 : ℕ) : ℝ) * step := by
    by_cases htop : Nat.floor ((M - μ) / step) < n_sub - 1
    · have hi_eq : i = Nat.floor ((M - μ) / step) := min_eq_right htop.le
      rw [hi_eq]; push_cast
      have hlt := Nat.lt_floor_add_one ((M - μ) / step)
      have := (div_lt_iff₀ hstep_pos).mp hlt
      linarith
    · have hi_eq : i = n_sub - 1 := min_eq_left (by omega)
      rw [hi_eq, Nat.sub_add_cancel hn]
      have hfull : μ + (n_sub : ℝ) * step = M_hi := by
        dsimp only [step]; field_simp [hn_pos.ne']
      linarith
  have hMi_pos : 0 < μ + (i : ℝ) * step := by positivity
  have hden_i : 0 < A - B / (μ + (i : ℝ) * step) := by
    have h1 : B / (μ + (i : ℝ) * step) ≤ B / μ :=
      div_le_div_of_nonneg_left hB.le hμ (by linarith [mul_nonneg (Nat.cast_nonneg i) hstep_pos.le])
    linarith
  have hden_mono : A - B / (μ + (i : ℝ) * step) ≤ A - B / M := by
    have h1 : B / M ≤ B / (μ + (i : ℝ) * step) := div_le_div_of_nonneg_left hB.le hMi_pos hMi_le
    linarith
  have hnum_mono : M ^ p ≤ (μ + ((i + 1 : ℕ) : ℝ) * step) ^ p :=
    Real.rpow_le_rpow (lt_of_lt_of_le hμ hM1).le hM_le_ip1 hp.le
  calc
    M ^ p / (A - B / M)
        ≤ (μ + ((i + 1 : ℕ) : ℝ) * step) ^ p / (A - B / (μ + (i : ℝ) * step)) :=
          div_le_div₀ (by positivity) hnum_mono hden_i hden_mono
    _ ≤ K := hgrid i hi_lt

/-! ### Certified `2^{H_2(α)}` Brackets and Concrete H1 / H2 Closure Instantiations -/

/-- Certified 5-digit bounds on `2^{H_2(α)}` and `2^{-H_2(α)}` via 20th-power comparison. -/
theorem two_rpow_H2α_bounds :
    (193181 / 10 ^ 5 : ℝ) < (2 : ℝ) ^ H2α ∧ (2 : ℝ) ^ H2α < (193182 / 10 ^ 5 : ℝ) ∧
    (51764 / 10 ^ 5 : ℝ) < (2 : ℝ) ^ (-H2α) ∧ (2 : ℝ) ^ (-H2α) < (51765 / 10 ^ 5 : ℝ) := by
  have hh := H2α_bounds
  have hl2 := log_two_bounds
  -- `(2^H2α)^20 = 2^19 * exp(-20 * (19/20 - H2α) * log 2)`
  set δ : ℝ := (19 / 20 : ℝ) - H2α
  have hδ_lo : (4447 / 10 ^ 8 : ℝ) < δ := by dsimp only [δ]; linarith [hh.2]
  have hδ_hi : δ < (4448 / 10 ^ 8 : ℝ) := by dsimp only [δ]; linarith [hh.1]
  set x : ℝ := 20 * δ * Real.log 2
  have hx_lo : (6164 / 10 ^ 7 : ℝ) < x := by
    have h1 := mul_lt_mul'' (by linarith [hδ_lo] : (20 * (4447 / 10 ^ 8 : ℝ)) < 20 * δ) hl2.1
      (by norm_num) (by norm_num)
    dsimp only [x]; linarith
  have hx_hi : x < (6167 / 10 ^ 7 : ℝ) := by
    have hδ_pos : 0 < δ := lt_trans (by norm_num) hδ_lo
    have hl2_pos : 0 < Real.log 2 := lt_trans (by norm_num) hl2.1
    have h1 := mul_lt_mul'' (by linarith only [hδ_hi] : 20 * δ < 20 * (4448 / 10 ^ 8 : ℝ)) hl2.2
      (by linarith only [hδ_pos]) hl2_pos.le
    dsimp only [x]; norm_num at h1 ⊢; linarith only [h1]
  have hexp_lo : (999383 / 10 ^ 6 : ℝ) < Real.exp (-x) := by
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    linarith only [h1, hx_hi]
  have hexp_hi : Real.exp (-x) < (999384 / 10 ^ 6 : ℝ) := by
    have hmx_abs : |-x| ≤ 1 := by rw [abs_neg, abs_of_pos (by linarith only [hx_lo])]; linarith only [hx_hi]
    have ht := (exp_tiny hmx_abs).2
    rw [abs_neg, abs_of_pos (by linarith only [hx_lo])] at ht
    have hx2 : x ^ 2 < (6167 / 10 ^ 7 : ℝ) ^ 2 := pow_lt_pow_left₀ hx_hi (by linarith only [hx_lo]) (by decide)
    have hx3 : 0 < x ^ 3 := pow_pos (by linarith only [hx_lo]) 3
    have hx4 : x ^ 4 < (6167 / 10 ^ 7 : ℝ) ^ 4 := pow_lt_pow_left₀ hx_hi (by linarith only [hx_lo]) (by decide)
    have hcube : (-x) ^ 3 = -(x ^ 3) := by ring
    have hsq : (-x) ^ 2 = x ^ 2 := by ring
    linarith only [ht, hx_lo, hx2, hx3, hx4, hcube, hsq]
  have hpow20 : ((2 : ℝ) ^ H2α) ^ 20 = (524288 : ℝ) * Real.exp (-x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h524 : (524288 : ℝ) = Real.exp (19 * Real.log 2) := by
      have : (524288 : ℝ) = (2 : ℝ) ^ (19 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
    rw [h524, ← Real.exp_add]
    congr 1; dsimp only [x, δ]; push_cast; ring
  have h20_lo : ((193181 / 10 ^ 5 : ℝ)) ^ 20 < ((2 : ℝ) ^ H2α) ^ 20 := by
    rw [hpow20]
    have h1 : (524288 : ℝ) * (999383 / 10 ^ 6 : ℝ) < (524288 : ℝ) * Real.exp (-x) :=
      mul_lt_mul_of_pos_left hexp_lo (by norm_num)
    have h2 : ((193181 / 10 ^ 5 : ℝ)) ^ 20 < (524288 : ℝ) * (999383 / 10 ^ 6 : ℝ) := by
      have h5 : ((193181 / 10 ^ 5 : ℝ)) ^ 5 < (269044 / 10 ^ 4 : ℝ) := by norm_num
      have h20 : ((193181 / 10 ^ 5 : ℝ)) ^ 20 = (((193181 / 10 ^ 5 : ℝ)) ^ 5) ^ 4 := by rw [← pow_mul]
      rw [h20]
      have h4 := pow_lt_pow_left₀ h5 (by positivity) (by decide : 4 ≠ 0)
      exact lt_trans h4 (by norm_num)
    exact lt_trans h2 h1
  have h20_hi : ((2 : ℝ) ^ H2α) ^ 20 < ((193182 / 10 ^ 5 : ℝ)) ^ 20 := by
    rw [hpow20]
    have h1 : (524288 : ℝ) * Real.exp (-x) < (524288 : ℝ) * (999384 / 10 ^ 6 : ℝ) :=
      mul_lt_mul_of_pos_left hexp_hi (by norm_num)
    have h2 : (524288 : ℝ) * (999384 / 10 ^ 6 : ℝ) < ((193182 / 10 ^ 5 : ℝ)) ^ 20 := by
      have h5 : (269050 / 10 ^ 4 : ℝ) < ((193182 / 10 ^ 5 : ℝ)) ^ 5 := by norm_num
      have h20 : ((193182 / 10 ^ 5 : ℝ)) ^ 20 = (((193182 / 10 ^ 5 : ℝ)) ^ 5) ^ 4 := by rw [← pow_mul]
      rw [h20]
      have h4 := pow_lt_pow_left₀ h5 (by norm_num) (by decide : 4 ≠ 0)
      exact lt_trans (by norm_num) h4
    exact lt_trans h1 h2
  have hlo : (193181 / 10 ^ 5 : ℝ) < (2 : ℝ) ^ H2α := by
    by_contra hle; push_neg at hle
    have h20 := pow_le_pow_left₀ (Real.rpow_pos_of_pos (by norm_num) _).le hle 20
    exact h20_lo.not_le h20
  have hhi : (2 : ℝ) ^ H2α < (193182 / 10 ^ 5 : ℝ) := by
    by_contra hge; push_neg at hge
    have h20 := pow_le_pow_left₀ (by norm_num) hge 20
    exact h20_hi.not_le h20
  have hneg_eq : (2 : ℝ) ^ (-H2α) = ((2 : ℝ) ^ H2α)⁻¹ := Real.rpow_neg (by norm_num) H2α
  refine ⟨hlo, hhi, ?_, ?_⟩
  · rw [hneg_eq, inv_eq_one_div, lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]; linarith only [hhi]
  · rw [hneg_eq, inv_eq_one_div, div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]; linarith only [hlo]

/-- Helper: bound `x ^ (pL / H2α) ≤ √x * r` whenever `1 ≤ x ≤ r ^ 72` (using `pL/H2α - 1/2 < 1/72`). -/
private theorem rpow_pL_div_H2α_le {x r : ℝ} (hx : 1 ≤ x) (hr : 0 < r) (hpow : x ≤ r ^ 72) :
    x ^ (pL / H2α) ≤ Real.sqrt x * r := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hexp : pL / H2α ≤ (1 / 2 : ℝ) + 1 / 72 := by linarith [pL_div_H2α_bounds.2]
  have h1 : x ^ (pL / H2α) ≤ x ^ ((1 / 2 : ℝ) + 1 / 72) :=
    Real.rpow_le_rpow_of_exponent_le hx hexp
  rw [Real.rpow_add hxpos, ← Real.sqrt_eq_rpow] at h1
  have h72 : x ^ ((1 : ℝ) / 72) ≤ r := by
    have ha := Real.rpow_le_rpow hxpos.le hpow (by norm_num : (0 : ℝ) ≤ 1 / 72)
    rw [← Real.rpow_natCast r 72, ← Real.rpow_mul hr.le] at ha
    norm_num at ha
    exact ha
  exact le_trans h1 (mul_le_mul_of_nonneg_left h72 (Real.sqrt_nonneg x))

/-- Concavity secant lower bound for `x ^ H2α` on `[32, 64]`:
`u ^ H2α ≥ 32^H2α * (1 + (2^H2α - 1) * (u - 32) / 32)`. -/
private theorem rpow_H2α_secant_32_64 {u : ℝ} (hlo : 32 ≤ u) (hhi : u ≤ 64) :
    (32 : ℝ) ^ H2α * (1 + ((2 : ℝ) ^ H2α - 1) * (u - 32) / 32) ≤ u ^ H2α := by
  have hd1 : ∀ x ∈ Set.Ioo (32 : ℝ) 64,
      HasDerivAt (fun t : ℝ => t ^ H2α) (H2α * x ^ (H2α - 1)) x := fun x hx =>
    Real.hasDerivAt_rpow_const (Or.inl (by linarith only [hx.1]))
  have hd2 : ∀ x ∈ Set.Ioo (32 : ℝ) 64,
      HasDerivAt (deriv (fun t : ℝ => t ^ H2α)) (H2α * ((H2α - 1) * x ^ (H2α - 1 - 1))) x := by
    intro x hx
    have hEq : deriv (fun t : ℝ => t ^ H2α) =ᶠ[nhds x] (fun t : ℝ => H2α * t ^ (H2α - 1)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact (hd1 t ht).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
    exact (Real.hasDerivAt_rpow_const (Or.inl (by linarith only [hx.1]))).const_mul H2α
  have hconc : ConcaveOn ℝ (Set.Icc (32 : ℝ) 64) (fun x : ℝ => x ^ H2α) := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc (32 : ℝ) 64)
    · intro x hx
      exact (Real.continuousAt_rpow_const x H2α (Or.inl (by linarith only [hx.1]))).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd1 x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd2 x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      change deriv (deriv (fun t : ℝ => t ^ H2α)) x ≤ 0
      rw [(hd2 x hx).deriv]
      have hxp : 0 < x ^ (H2α - 1 - 1) := Real.rpow_pos_of_pos (by linarith only [hx.1]) _
      have hH1 : H2α - 1 < 0 := by linarith only [H2α_lt_one]
      have hHp : 0 < H2α := H2α_pos
      exact mul_nonpos_of_nonneg_of_nonpos hHp.le (mul_nonpos_of_nonpos_of_nonneg hH1.le hxp.le)
  set t : ℝ := (u - 32) / 32
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith only [hlo]
  have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith only [hhi]
  have hcomb : (1 - t) * 32 + t * 64 = u := by dsimp only [t]; ring
  have hineq := hconc.2 (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    ht1 ht0 (by ring)
  simp only [smul_eq_mul] at hineq
  rw [hcomb] at hineq
  have h64 : (64 : ℝ) ^ H2α = (2 : ℝ) ^ H2α * (32 : ℝ) ^ H2α := by
    rw [show (64 : ℝ) = 2 * 32 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  rw [h64] at hineq
  have heq : (1 - t) * (32 : ℝ) ^ H2α + t * ((2 : ℝ) ^ H2α * (32 : ℝ) ^ H2α) =
      (32 : ℝ) ^ H2α * (1 + ((2 : ℝ) ^ H2α - 1) * (u - 32) / 32) := by
    dsimp only [t]; ring
  linarith only [hineq, heq]

private def check32Step (j : ℕ) : Bool :=
  Nat.ble (((j + 1) - (j + 1) / 3) * 32 * 100000000000000)
    (2 * 42319 * 269043 * (32 * 100000 + 93181 * (j - 32)))

private def check32Loop : ℕ → Bool
  | 0 => true
  | k + 1 => check32Step (32 + k) && check32Loop k

private theorem check32Loop_sound (m : ℕ) (h : check32Loop m = true) :
    ∀ k, k < m → check32Step (32 + k) = true := by
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    simp only [check32Loop, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

private theorem check32Loop_ok : check32Loop 32 = true := by decide

/-- Non-power-of-2 CRT cap for `Δ_L = 5`: `M_crt A_k L_k / (2 u_k^{H2α}) ≤ 42319 / 10^5`. -/
theorem gamma_crt_delta5_le (A₁ k : ℕ) (hA₁ : 1 ≤ A₁) (_hk : 1 ≤ k) (hm : 5 ≤ shellBit A₁ k) :
    (M_crt (shellLo A₁ k) (shellBit A₁ k - 5) : ℝ) /
      (2 * ((shellLo A₁ k : ℝ) / (2 : ℝ) ^ (shellBit A₁ k - 5)) ^ H2α) ≤ 42319 / 10 ^ 5 := by
  set A_k := shellLo A₁ k
  set L_k := shellBit A₁ k - 5
  have hA_lo : 2 ^ shellBit A₁ k ≤ A_k := pow_two_shellBit_le A₁ k hA₁
  have hA_hi : A_k < 2 ^ (shellBit A₁ k + 1) := shellLo_lt_pow_two_shellBit_succ A₁ k
  have hpow5 : 2 ^ shellBit A₁ k = 32 * 2 ^ L_k := by
    have : shellBit A₁ k = L_k + 5 := by omega
    rw [this, pow_add]; ring
  have hpow6 : 2 ^ (shellBit A₁ k + 1) = 64 * 2 ^ L_k := by
    have : shellBit A₁ k + 1 = L_k + 6 := by omega
    rw [this, pow_add]; ring
  set n : ℕ := A_k / 2 ^ L_k
  have hn_lo : 32 ≤ n := by
    have h2pos : 0 < 2 ^ L_k := Nat.two_pow_pos L_k
    have : 32 * 2 ^ L_k ≤ A_k := by omega
    exact (Nat.le_div_iff_mul_le h2pos).mpr this
  have hn_hi : n ≤ 63 := by
    have h2pos : 0 < 2 ^ L_k := Nat.two_pow_pos L_k
    have : A_k < 64 * 2 ^ L_k := by omega
    have hlt : A_k / 2 ^ L_k < 64 := (Nat.div_lt_iff_lt_mul h2pos).mpr this
    omega
  have hm_le : (A_k + 2 ^ L_k - 1) / 2 ^ L_k ≤ n + 1 := by
    have h2pos : 0 < 2 ^ L_k := Nat.two_pow_pos L_k
    have hdiv := Nat.div_add_mod A_k (2 ^ L_k)
    have hmod := Nat.mod_lt A_k h2pos
    have : A_k + 2 ^ L_k - 1 < (n + 2) * 2 ^ L_k := by
      rw [show (n + 2) * 2 ^ L_k = 2 ^ L_k * n + 2 ^ L_k + 2 ^ L_k by ring]
      dsimp only [n] at *; omega
    have hlt := (Nat.div_lt_iff_lt_mul h2pos).mpr this
    omega
  have hMcrt_le : M_crt A_k L_k ≤ (n + 1) - (n + 1) / 3 := by
    dsimp only [M_crt]
    omega
  have hu_ge : (n : ℝ) ≤ (A_k : ℝ) / (2 : ℝ) ^ L_k := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : n * 2 ^ L_k ≤ A_k := Nat.div_mul_le_self A_k (2 ^ L_k)
    exact_mod_cast h1
  have hu_le : (A_k : ℝ) / (2 : ℝ) ^ L_k ≤ 64 := by
    rw [div_le_iff₀ (by positivity)]
    have : A_k ≤ 64 * 2 ^ L_k := by omega
    exact_mod_cast this
  have hnR_lo : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
  have hnR_hi : (n : ℝ) ≤ 64 := by exact_mod_cast (by omega : n ≤ 64)
  have h2H := two_rpow_H2α_bounds
  have h32H : (269043 / 10 ^ 4 : ℝ) < (32 : ℝ) ^ H2α := by
    have heq : (32 : ℝ) ^ H2α = ((2 : ℝ) ^ H2α) ^ 5 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [heq]
    have h1 : ((193181 / 10 ^ 5 : ℝ)) ^ 5 < ((2 : ℝ) ^ H2α) ^ 5 :=
      pow_lt_pow_left₀ h2H.1 (by norm_num) (by decide)
    linarith only [h1, show (269043 / 10 ^ 4 : ℝ) < ((193181 / 10 ^ 5 : ℝ)) ^ 5 by norm_num]
  have hsec := rpow_H2α_secant_32_64 hnR_lo hnR_hi
  have hsec_num : (269043 / 10 ^ 4 : ℝ) * (1 + (93181 / 10 ^ 5 : ℝ) * ((n : ℝ) - 32) / 32) ≤ (n : ℝ) ^ H2α := by
    have h1 : 1 + (93181 / 10 ^ 5 : ℝ) * ((n : ℝ) - 32) / 32 ≤
        1 + ((2 : ℝ) ^ H2α - 1) * ((n : ℝ) - 32) / 32 := by
      have hn32 : 0 ≤ ((n : ℝ) - 32) / 32 := by linarith only [hnR_lo]
      nlinarith only [hn32, h2H.1]
    have h2 := mul_le_mul h32H.le h1 (by linarith only [hnR_lo]) (Real.rpow_pos_of_pos (by norm_num) _).le
    exact le_trans h2 hsec
  have hu_pow : (n : ℝ) ^ H2α ≤ ((A_k : ℝ) / (2 : ℝ) ^ L_k) ^ H2α :=
    Real.rpow_le_rpow (by linarith only [hnR_lo]) hu_ge H2α_pos.le
  -- Finite check on `32 ≤ n ≤ 63` via fast `Nat.ble` recursion!
  have hcheck32 : ∀ j : ℕ, 32 ≤ j → j ≤ 63 →
      ((j + 1) - (j + 1) / 3) * 32 * 100000000000000 ≤
        2 * 42319 * 269043 * (32 * 100000 + 93181 * (j - 32)) := by
    intro j hj1 hj2
    have hstep := check32Loop_sound 32 check32Loop_ok (j - 32) (by omega)
    have hj_eq : 32 + (j - 32) = j := by omega
    rw [hj_eq] at hstep
    exact Nat.le_of_ble_eq_true hstep
  have hchkR : (((n + 1) - (n + 1) / 3 : ℕ) : ℝ) * 32 * 100000000000000 ≤
      2 * 42319 * 269043 * (32 * 100000 + 93181 * ((n : ℝ) - 32)) := by
    have hn_nat := hcheck32 n hn_lo hn_hi
    have hR : ((((n + 1) - (n + 1) / 3) * 32 * 100000000000000 : ℕ) : ℝ) ≤
        ((2 * 42319 * 269043 * (32 * 100000 + 93181 * (n - 32)) : ℕ) : ℝ) := by exact_mod_cast hn_nat
    push_cast [Nat.cast_sub hn_lo] at hR
    norm_num at hR ⊢
    exact hR
  have hden_pos : 0 < 2 * ((A_k : ℝ) / (2 : ℝ) ^ L_k) ^ H2α :=
    mul_pos two_pos (Real.rpow_pos_of_pos (div_pos (by exact_mod_cast shellLo_pos A₁ k hA₁) (by positivity)) _)
  rw [div_le_iff₀ hden_pos]
  have hM_R : (M_crt A_k L_k : ℝ) ≤ (((n + 1) - (n + 1) / 3 : ℕ) : ℝ) := by exact_mod_cast hMcrt_le
  have hsec_pos : (269043 / 10 ^ 4 : ℝ) * (1 + (93181 / 10 ^ 5 : ℝ) * ((n : ℝ) - 32) / 32) ≤
      ((A_k : ℝ) / (2 : ℝ) ^ L_k) ^ H2α := le_trans hsec_num hu_pow
  have hbound : (((n + 1) - (n + 1) / 3 : ℕ) : ℝ) ≤
      (42319 / 10 ^ 5 : ℝ) * (2 * ((269043 / 10 ^ 4 : ℝ) * (1 + (93181 / 10 ^ 5 : ℝ) * ((n : ℝ) - 32) / 32))) := by
    linarith only [hchkR]
  nlinarith only [hM_R, hsec_pos, hbound]

/-- Power-of-2 CRT cap for `A₁ = 1, Δ_L = 4`: `M_crt(2^{k-1}, k - 5) / (2 * 16^{H2α}) ≤ 39492 / 10^5`. -/
theorem gamma_crt_pow2_delta4_le (k : ℕ) (hk : 1 ≤ k) (hm : 4 ≤ shellBit 1 k) :
    (M_crt (shellLo 1 k) (shellBit 1 k - 4) : ℝ) /
      (2 * ((shellLo 1 k : ℝ) / (2 : ℝ) ^ (shellBit 1 k - 4)) ^ H2α) ≤ 39492 / 10 ^ 5 := by
  have hbit : shellBit 1 k = k - 1 := by
    rw [shellBit_eq_add 1 k le_rfl hk]
    unfold shellBit
    rw [shellLo_one, Nat.log_one_right, zero_add]
  have hlo : shellLo 1 k = 2 ^ (k - 1) := by unfold shellLo; simp
  have hL : shellBit 1 k - 4 = k - 5 := by omega
  rw [hlo, hL]
  have hpow : 2 ^ (k - 1) = 16 * 2 ^ (k - 5) := by
    have : k - 1 = (k - 5) + 4 := by omega
    rw [this, pow_add]; ring
  have hMcrt : M_crt (2 ^ (k - 1)) (k - 5) = 11 := by
    unfold M_crt
    have h2pos : 0 < 2 ^ (k - 5) := Nat.two_pow_pos _
    have hdiv : (2 ^ (k - 1) + 2 ^ (k - 5) - 1) / 2 ^ (k - 5) = 16 := by
      rw [hpow]
      have h1 : 16 * 2 ^ (k - 5) ≤ 16 * 2 ^ (k - 5) + 2 ^ (k - 5) - 1 := by omega
      have h2 : 16 * 2 ^ (k - 5) + 2 ^ (k - 5) - 1 < 17 * 2 ^ (k - 5) := by omega
      have hge := (Nat.le_div_iff_mul_le h2pos).mpr h1
      have hlt := (Nat.div_lt_iff_lt_mul h2pos).mpr h2
      omega
    rw [hdiv]
  rw [hMcrt]
  have hu : ((2 ^ (k - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (k - 5) = 16 := by
    have : ((2 ^ (k - 1) : ℕ) : ℝ) = 16 * (2 : ℝ) ^ (k - 5) := by exact_mod_cast hpow
    rw [this]; field_simp [pow_ne_zero (k - 5) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hu]
  have h16 : (16 : ℝ) ^ H2α = ((2 : ℝ) ^ H2α) ^ 4 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [h16]
  have h2H := two_rpow_H2α_bounds.1
  have h4 : ((193181 / 10 ^ 5 : ℝ)) ^ 4 < ((2 : ℝ) ^ H2α) ^ 4 :=
    pow_lt_pow_left₀ h2H (by norm_num) (by decide)
  rw [div_le_iff₀ (by positivity)]
  have hnum : (11 : ℝ) ≤ (39492 / 10 ^ 5 : ℝ) * (2 * ((193181 / 10 ^ 5 : ℝ)) ^ 4) := by norm_num
  nlinarith only [h4, hnum]

/-- Certified `ClosureParams` for Section 5 (Divergent Orbits, `M₀ = 320, Δ_L = 4, μ = 4.8, A₁ = 1`). -/
noncomputable def closureParams_H1 (d : ℤ) (hd : d = 1 ∨ d = -1) : ClosureParams where
  d := d
  hd_pm := hd
  A₁ := 1
  hA₁ := le_rfl
  M₀ := 320
  hM₀ := by decide
  Δ_L := 4
  hΔ := by decide
  hLmin := by decide
  μ := 48 / 10
  hμ := by
    have h2 := two_rpow_H2α_bounds.2.1
    rw [div_lt_iff₀ (by norm_num)]; norm_num at h2 ⊢; linarith
  γ_crt := 39492 / 10 ^ 5
  hγ_crt := fun k hk hm => gamma_crt_pow2_delta4_le k hk (by omega)
  C_bal := 1463245 / 10 ^ 4
  hC_bal := C_bal_raw_316_le
  hC1_log := by
    have h2 := two_rpow_H2α_bounds.1
    have hprod : (2 : ℝ) ^ (10 : ℕ) ≤ ((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ) := by
      norm_num; linarith
    have hl := Real.log_le_log (by positivity) hprod
    rw [Real.log_pow] at hl
    have hl2 := log_two_bounds.1
    norm_num at hl ⊢; linarith
  hC1_srat := by
    have h2 := two_rpow_H2α_bounds.2.1
    have hprod : ((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ) < (2 : ℝ) ^ (12 : ℕ) := by
      norm_num; linarith
    have hl : Real.logb 2 (((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ)) < 12 := by
      have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hprod
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    rw [div_lt_iff₀ (mul_pos H2α_pos (by norm_num))]
    have hh := H2α_bounds.1
    norm_num at hl ⊢; linarith
  hC2_eps := by
    have h2 := two_rpow_H2α_bounds.2.1
    have hprod : ((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) := by
      norm_num; linarith
    have hpow : (((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ)) ^ (1 / H2α) ≤ (2 : ℝ) ^ (24 : ℕ) := by
      have h1 : (((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ)) ^ (1 / H2α) ≤
          ((2 : ℝ) ^ (12 : ℕ)) ^ (1 / H2α) :=
        Real.rpow_le_rpow (by positivity) hprod (div_nonneg zero_le_one H2α_pos.le)
      have h2' : ((2 : ℝ) ^ (12 : ℕ)) ^ (1 / H2α) ≤ ((2 : ℝ) ^ (12 : ℕ)) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [inv_H2α_bounds.2])
      have h3 : ((2 : ℝ) ^ (12 : ℕ)) ^ (2 : ℝ) = (2 : ℝ) ^ (24 : ℕ) := by
        rw [Real.rpow_two]; norm_num
      linarith
    have hd_le : ((max d 0 : ℤ) : ℝ) ≤ 1 := by
      rcases hd with rfl | rfl <;> norm_num
    have hd_nn : (0 : ℝ) ≤ ((max d 0 : ℤ) : ℝ) := by exact_mod_cast (le_max_right d 0)
    have h1 : ((max d 0 : ℤ) : ℝ) * ((320 - 4 : ℕ) : ℝ) / (6 * (2 : ℝ) ^ 320) ≤
        (316 : ℝ) / (6 * (2 : ℝ) ^ 320) := by
      have : ((320 - 4 : ℕ) : ℝ) = 316 := by norm_num
      rw [this]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2_mul := mul_le_mul h1 hpow (by positivity) (by positivity)
    have h2_320 : (2 : ℝ) ^ (24 : ℕ) * (316 : ℝ) * 100 < 6 * (2 : ℝ) ^ (320 : ℕ) := by
      have hle : (2 : ℝ) ^ (40 : ℕ) < (2 : ℝ) ^ (320 : ℕ) :=
        pow_lt_pow_right₀ (by norm_num) (by decide)
      have hsmall : (2 : ℝ) ^ (24 : ℕ) * (316 : ℝ) * 100 < 6 * (2 : ℝ) ^ (40 : ℕ) := by norm_num
      exact lt_trans hsmall (mul_lt_mul_of_pos_left hle (by norm_num))
    have hdiv_lt : (316 : ℝ) / (6 * (2 : ℝ) ^ 320) * (2 : ℝ) ^ (24 : ℕ) < 1 / 100 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num),
          show (316 : ℝ) * (2 : ℝ) ^ (24 : ℕ) * 100 = (2 : ℝ) ^ (24 : ℕ) * (316 : ℝ) * 100 by ring,
          one_mul]
      exact h2_320
    exact lt_of_le_of_lt h2_mul hdiv_lt
  hC3_fb := by
    have h2m := two_rpow_H2α_bounds.2.2.2
    have hReven : (((320 : ℝ) + 1) / (320 : ℝ)) ^ β_star ≤ 321 / 320 := by
      calc
        (((320 : ℝ) + 1) / (320 : ℝ)) ^ β_star ≤ (((320 : ℝ) + 1) / (320 : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold β_star; norm_num)
        _ = 321 / 320 := by rw [Real.rpow_one]; norm_num
    have h2 := two_rpow_H2α_bounds.2.1
    have hprod : ((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ) < (2 : ℝ) ^ (12 : ℕ) := by
      norm_num; linarith
    have hl : Real.logb 2 (((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ)) < 12 := by
      have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hprod
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    have hs_lt : Real.logb 2 (((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ)) /
        (H2α * ((320 : ℝ) + 1)) < 394 / 10 ^ 4 := by
      rw [div_lt_iff₀ (mul_pos H2α_pos (by norm_num))]
      linarith [H2α_bounds.1]
    have hRpl : (1 - Real.logb 2 (((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ)) /
        (H2α * ((320 : ℝ) + 1))) ^ (-β_star) ≤ 1 / (1 - 394 / 10 ^ 4) := by
      have hpos : 0 < 1 - Real.logb 2 (((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ)) /
          (H2α * ((320 : ℝ) + 1)) := by linarith
      rw [Real.rpow_neg hpos.le, ← inv_rpow hpos.le]
      have hge1 : 1 ≤ (1 - Real.logb 2 (((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ)) /
          (H2α * ((320 : ℝ) + 1)))⁻¹ := by
        rw [one_le_inv₀ hpos]
        have : 0 < Real.logb 2 (((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ)) := by
          apply Real.logb_pos (by norm_num)
          have := two_rpow_H2α_bounds.1; norm_num; linarith
        have : 0 < Real.logb 2 (((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ)) /
            (H2α * ((320 : ℝ) + 1)) := div_pos this (mul_pos H2α_pos (by norm_num))
        linarith
      calc
        _ ≤ (1 - Real.logb 2 (((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ)) /
              (H2α * ((320 : ℝ) + 1)))⁻¹ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by unfold β_star; norm_num)
        _ = (1 - Real.logb 2 (((2 : ℝ) ^ H2α * (48 / 10 : ℝ)) * ((320 - 4 : ℕ) : ℝ)) /
              (H2α * ((320 : ℝ) + 1)))⁻¹ := Real.rpow_one _
        _ ≤ (1 - 394 / 10 ^ 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        _ = 1 / (1 - 394 / 10 ^ 4) := by rw [one_div]
    have h1 : (2 : ℝ) ^ (-H2α) * (((320 : ℝ) + 1) / (320 : ℝ)) ^ β_star ≤ (51765 / 10 ^ 5 : ℝ) * (321 / 320) :=
      mul_le_mul h2m.le hReven (by positivity) (by norm_num)
    linarith

set_option maxHeartbeats 400000 in
/-- Certified `C_tail = 523.800516` for Section 5 (Divergent Orbits, both `T_+` and `T_-`). -/
theorem closure_H1_Ctail (d : ℤ) (hd : d = 1 ∨ d = -1) :
    let P := closureParams_H1 d hd
    ∀ M_eff : ℝ, P.μ ≤ M_eff → M_eff ≤ P.M_hi →
      P.base_stay * (M_eff ^ (pL / H2α) /
        (1 - (2 : ℝ) ^ (-H2α) * P.R_even - P.R_plunge / M_eff)) ≤ 523800516 / 10 ^ 6 := by
  intro P M_eff hM1 hM2
  have h2H := two_rpow_H2α_bounds
  have hμ_eq : P.μ = 48 / 10 := rfl
  have hM0_nat : P.M₀ = 320 := rfl
  have hLmin_nat : P.L_min = 316 := rfl
  have hM0_R : (P.M₀ : ℝ) = 320 := by rw [hM0_nat]; norm_num
  have hLmin_R : (P.L_min : ℝ) = 316 := by rw [hLmin_nat]; norm_num
  have hMhi_lo : (927268 / 10 ^ 5 : ℝ) < P.M_hi := by
    unfold ClosureParams.M_hi; rw [hμ_eq]; linarith [h2H.1]
  have hMhi_hi : P.M_hi < (927274 / 10 ^ 5 : ℝ) := by
    unfold ClosureParams.M_hi; rw [hμ_eq]; linarith [h2H.2.1]
  have hReven_hi : P.R_even ≤ 321 / 320 := by
    unfold ClosureParams.R_even
    rw [hM0_R]
    calc
      (((320 : ℝ) + 1) / (320 : ℝ)) ^ β_star ≤ (((320 : ℝ) + 1) / (320 : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold β_star; norm_num)
      _ = 321 / 320 := by rw [Real.rpow_one]; norm_num
  have hs_lt : P.s_rat < 394 / 10 ^ 4 := by
    unfold ClosureParams.s_rat
    rw [hM0_R, hLmin_R]
    have hprod : P.M_hi * (316 : ℝ) < (2 : ℝ) ^ (12 : ℕ) := by norm_num; linarith
    have hl : Real.logb 2 (P.M_hi * (316 : ℝ)) < 12 := by
      have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hprod
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    rw [div_lt_iff₀ (mul_pos H2α_pos (by norm_num))]
    linarith [H2α_bounds.1]
  have hRpl_hi : P.R_plunge ≤ 1 / (1 - 394 / 10 ^ 4) := by
    unfold ClosureParams.R_plunge
    have hpos : 0 < 1 - P.s_rat := by linarith
    rw [Real.rpow_neg hpos.le, ← inv_rpow hpos.le]
    have hs_pos : 0 < P.s_rat := by
      unfold ClosureParams.s_rat
      rw [hM0_R, hLmin_R]
      have : 1 < P.M_hi * (316 : ℝ) := by linarith
      exact div_pos (Real.logb_pos (by norm_num) this) (mul_pos H2α_pos (by norm_num))
    have hge1 : 1 ≤ (1 - P.s_rat)⁻¹ := (one_le_inv₀ hpos).mpr (by linarith)
    calc
      (1 - P.s_rat)⁻¹ ^ β_star ≤ (1 - P.s_rat)⁻¹ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hge1 (by unfold β_star; norm_num)
      _ = (1 - P.s_rat)⁻¹ := Real.rpow_one _
      _ ≤ (1 - 394 / 10 ^ 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 1 / (1 - 394 / 10 ^ 4) := by rw [one_div]
  -- Bound `eps_star < 10^{-6}`
  have heps_tiny : P.eps_star < 1 / 10 ^ 6 := by
    unfold ClosureParams.eps_star
    rw [hM0_nat, hLmin_R]
    have hprod : P.M_hi * (316 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) := by norm_num; linarith
    have hpow : (P.M_hi * (316 : ℝ)) ^ (1 / H2α) ≤ (2 : ℝ) ^ (24 : ℕ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hprod (div_nonneg zero_le_one H2α_pos.le)
      have h2 : ((2 : ℝ) ^ (12 : ℕ)) ^ (1 / H2α) ≤ ((2 : ℝ) ^ (12 : ℕ)) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [inv_H2α_bounds.2])
      have h3 : ((2 : ℝ) ^ (12 : ℕ)) ^ (2 : ℝ) = (2 : ℝ) ^ (24 : ℕ) := by
        rw [Real.rpow_two]; norm_num
      exact le_trans h1 (le_trans h2 h3.le)
    have hd_le : ((max P.d 0 : ℤ) : ℝ) ≤ 1 := by
      have : P.d = 1 ∨ P.d = -1 := P.hd_pm
      rcases this with h | h <;> rw [h] <;> norm_num
    have h1 : ((max P.d 0 : ℤ) : ℝ) * (316 : ℝ) / (6 * (2 : ℝ) ^ 320) ≤
        (316 : ℝ) / (6 * (2 : ℝ) ^ 320) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2_mul := mul_le_mul h1 hpow (by positivity) (by positivity)
    have h2_320 : (2 : ℝ) ^ (24 : ℕ) * (316 : ℝ) * (10 ^ 6) < 6 * (2 : ℝ) ^ (320 : ℕ) := by
      have hle : (2 : ℝ) ^ (50 : ℕ) < (2 : ℝ) ^ (320 : ℕ) := pow_lt_pow_right₀ (by norm_num) (by decide)
      have hsmall : (2 : ℝ) ^ (24 : ℕ) * (316 : ℝ) * (10 ^ 6) < 6 * (2 : ℝ) ^ (50 : ℕ) := by norm_num
      exact lt_trans hsmall (mul_lt_mul_of_pos_left hle (by norm_num))
    have hdiv_lt : (316 : ℝ) / (6 * (2 : ℝ) ^ 320) * (2 : ℝ) ^ (24 : ℕ) < 1 / 10 ^ 6 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num),
          show (316 : ℝ) * (2 : ℝ) ^ (24 : ℕ) * 10 ^ 6 = (2 : ℝ) ^ (24 : ℕ) * (316 : ℝ) * 10 ^ 6 by ring,
          one_mul]
      exact h2_320
    exact lt_of_le_of_lt h2_mul hdiv_lt
  -- Endpoint supremum bound via `quasiconvex_endpoint_sup`
  set A_c : ℝ := 1 - (2 : ℝ) ^ (-H2α) * P.R_even
  have hA_lo : 1 - (51765 / 10 ^ 5 : ℝ) * (321 / 320) ≤ A_c := by
    have := mul_le_mul h2H.2.2.2.le hReven_hi P.R_even_pos.le (by norm_num)
    dsimp only [A_c]; linarith
  have hA_pos : 0 < A_c := lt_of_lt_of_le (by norm_num) hA_lo
  have hBA : P.R_plunge / A_c < P.μ := by
    rw [div_lt_iff₀ hA_pos, hμ_eq]
    norm_num at hA_lo hRpl_hi ⊢
    linarith only [hA_lo, hRpl_hi]
  have hsup := quasiconvex_endpoint_sup (div_pos pL_pos H2α_pos) hA_pos P.R_plunge_pos
    P.μ_pos hBA P.M_hi_gt_μ.le hM1 hM2
  -- Bound `f(μ)` and `f(M_hi)` using `rpow_pL_div_H2α_le`
  have hf_mu : P.μ ^ (pL / H2α) / (A_c - P.R_plunge / P.μ) ≤ 849 / 100 := by
    have hμ_pow : P.μ ^ (pL / H2α) ≤ (21909 / 10 ^ 4 : ℝ) * (10221 / 10 ^ 4 : ℝ) := by
      have h1 : P.μ ≤ (10221 / 10 ^ 4 : ℝ) ^ 72 := by
        rw [hμ_eq]
        have h9 : (12174 / 10 ^ 4 : ℝ) ≤ (10221 / 10 ^ 4 : ℝ) ^ 9 := by norm_num
        have h72 : (10221 / 10 ^ 4 : ℝ) ^ 72 = ((10221 / 10 ^ 4 : ℝ) ^ 9) ^ 8 := by rw [← pow_mul]
        rw [h72]
        have h8 := pow_le_pow_left₀ (by norm_num) h9 8
        exact le_trans (by norm_num) h8
      have hsq : Real.sqrt P.μ ≤ 21909 / 10 ^ 4 := by
        rw [hμ_eq, Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
      have hrp := rpow_pL_div_H2α_le (by rw [hμ_eq]; norm_num) (by norm_num) h1
      nlinarith only [hsq, hrp]
    have hden_lo : 1 - (51765 / 10 ^ 5 : ℝ) * (321 / 320) - (1 / (1 - 394 / 10 ^ 4)) / (48 / 10) ≤
        A_c - P.R_plunge / P.μ := by
      have h1 : P.R_plunge / P.μ ≤ (1 / (1 - 394 / 10 ^ 4)) / (48 / 10) := by
        rw [hμ_eq]; exact div_le_div_of_nonneg_right hRpl_hi (by norm_num)
      linarith only [hA_lo, h1]
    norm_num at hden_lo hμ_pow
    rw [div_le_iff₀ (by linarith only [hden_lo])]
    nlinarith only [hμ_pow, hden_lo]
  have hf_Mhi : P.M_hi ^ (pL / H2α) / (A_c - P.R_plunge / P.M_hi) ≤ 8525 / 1000 := by
    have hMhi_pow : P.M_hi ^ (pL / H2α) ≤ (30452 / 10 ^ 4 : ℝ) * (10315 / 10 ^ 4 : ℝ) := by
      have h1 : P.M_hi ≤ (10315 / 10 ^ 4 : ℝ) ^ 72 := by
        have h9 : (13219 / 10 ^ 4 : ℝ) ≤ (10315 / 10 ^ 4 : ℝ) ^ 9 := by norm_num
        have h72 : (10315 / 10 ^ 4 : ℝ) ^ 72 = ((10315 / 10 ^ 4 : ℝ) ^ 9) ^ 8 := by rw [← pow_mul]
        rw [h72]
        have h8 := pow_le_pow_left₀ (by norm_num) h9 8
        exact le_trans hMhi_hi.le (le_trans (by norm_num) h8)
      have hsq : Real.sqrt P.M_hi ≤ 30452 / 10 ^ 4 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, le_trans hMhi_hi.le (by norm_num)⟩
      have hrp := rpow_pL_div_H2α_le (lt_trans (by norm_num) hMhi_lo).le (by norm_num) h1
      nlinarith only [hsq, hrp]
    have hden_lo : 1 - (51765 / 10 ^ 5 : ℝ) * (321 / 320) - (1 / (1 - 394 / 10 ^ 4)) / (927268 / 10 ^ 5) ≤
        A_c - P.R_plunge / P.M_hi := by
      have h1 : P.R_plunge / P.M_hi ≤ (1 / (1 - 394 / 10 ^ 4)) / (927268 / 10 ^ 5) :=
        div_le_div₀ (by norm_num) hRpl_hi (by norm_num) hMhi_lo.le
      linarith only [hA_lo, h1]
    norm_num at hden_lo hMhi_pow
    rw [div_le_iff₀ (by linarith only [hden_lo])]
    nlinarith only [hMhi_pow, hden_lo]
  have hmax_le : M_eff ^ (pL / H2α) / (A_c - P.R_plunge / M_eff) ≤ 8525 / 1000 :=
    le_trans hsup (max_le (by linarith) hf_Mhi)
  have hKc_nn : 0 ≤ P.K_c := by
    unfold ClosureParams.K_c
    have h1' : 0 < Real.logb 2 P.M_hi := Real.logb_pos (by norm_num) (lt_trans (by norm_num) hMhi_lo)
    have h2' : 0 ≤ Real.logb 3 (1 / (1 - P.eps_star)) :=
      Real.logb_nonneg (by norm_num) (by rw [one_le_div (by norm_num at heps_tiny; linarith only [heps_tiny])]; linarith only [P.eps_star_nonneg])
    have h3' : 0 < H2α / α := div_pos H2α_pos α_pos
    nlinarith only [h1', h2', h3']
  -- Bound `P.base_stay ≤ 61.347`
  have hbs_le : P.base_stay ≤ 61347 / 1000 := by
    unfold ClosureParams.base_stay
    have h1mε : (1 - P.eps_star) ^ (-pL) ≤ 100001 / 10 ^ 5 := by
      have hpos : 0 < 1 - P.eps_star := by norm_num at heps_tiny; linarith only [heps_tiny]
      rw [Real.rpow_neg hpos.le, ← inv_rpow hpos.le]
      have hge1 : 1 ≤ (1 - P.eps_star)⁻¹ := (one_le_inv₀ hpos).mpr (by linarith only [P.eps_star_nonneg])
      calc
        (1 - P.eps_star)⁻¹ ^ pL ≤ (1 - P.eps_star)⁻¹ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [pL_bounds.2])
        _ = (1 - P.eps_star)⁻¹ := Real.rpow_one _
        _ ≤ (1 - 1 / 10 ^ 6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [heps_tiny])
        _ ≤ 100001 / 10 ^ 5 := by norm_num
    have hlogMhi : Real.logb 2 P.M_hi ≤ 325 / 100 := by
      have h4 : P.M_hi ^ (4 : ℕ) < (2 : ℝ) ^ (13 : ℕ) := by
        have h := pow_lt_pow_left₀ hMhi_hi (lt_trans (by norm_num) hMhi_lo).le (by decide : 4 ≠ 0)
        exact lt_trans h (by norm_num)
      have hl := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (pow_pos (lt_trans (by norm_num) hMhi_lo) 4) h4
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
      norm_num at hl ⊢; linarith only [hl]
    have hlog3 : Real.logb 3 (1 / (1 - P.eps_star)) ≤ 1 / 10 ^ 5 := by
      have hpos : 0 < 1 - P.eps_star := by norm_num at heps_tiny; linarith only [heps_tiny]
      have h1 : 1 / (1 - P.eps_star) ≤ 1 + 2 / 10 ^ 6 := by
        rw [div_le_iff₀ hpos]; norm_num at heps_tiny ⊢; linarith only [heps_tiny]
      have hlog_le : Real.log (1 / (1 - P.eps_star)) ≤ 2 / 10 ^ 6 := by
        have h2 := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hpos)
        linarith only [h1, h2]
      unfold Real.logb
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      have hl3 := log_three_bounds.1
      norm_num at hl3 hlog_le ⊢; linarith only [hl3, hlog_le]
    have hKc_le : P.K_c ≤ 476 / 100 := by
      unfold ClosureParams.K_c
      have hHα : H2α / α ≤ 150565 / 10 ^ 5 := by
        rw [div_le_iff₀ α_pos]
        have h1 := H2α_bounds.2; have h2 := α_bounds.1
        norm_num at h1 h2 ⊢; linarith only [h1, h2]
      have hlog3_nn : 0 ≤ Real.logb 3 (1 / (1 - P.eps_star)) := by
        apply Real.logb_nonneg (by norm_num)
        rw [one_le_div (by norm_num at heps_tiny; linarith only [heps_tiny])]
        linarith only [P.eps_star_nonneg]
      have hmul := mul_le_mul hHα (show 1 + Real.logb 3 (1 / (1 - P.eps_star)) ≤ 1 + 1 / 10 ^ 5 by linarith only [hlog3])
        (by linarith only [hlog3_nn]) (by norm_num)
      norm_num at hmul ⊢; linarith only [hlogMhi, hmul]
    have hlog316 : (83 / 10 : ℝ) < Real.logb 2 (316 : ℝ) := by
      have h10 : (2 : ℝ) ^ (83 : ℕ) < (316 : ℝ) ^ (10 : ℕ) := by norm_num
      have hl := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h10
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
      norm_num at hl ⊢; linarith only [hl]
    have hlog316_pos : 0 < Real.logb 2 (316 : ℝ) := by linarith only [hlog316]
    have hαH : α / H2α ≤ 66417 / 10 ^ 5 := by
      rw [div_le_iff₀ H2α_pos]
      have h1 := α_bounds.2; have h2 := H2α_bounds.1
      norm_num at h1 h2 ⊢; linarith only [h1, h2]
    have hratio : (((320 : ℝ) + 1) / (316 : ℝ)) ^ β_star ≤ 321 / 316 := by
      calc
        (((320 : ℝ) + 1) / (316 : ℝ)) ^ β_star ≤ (((320 : ℝ) + 1) / (316 : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold β_star; norm_num)
        _ = 321 / 316 := by rw [Real.rpow_one]; norm_num
    have hLneg : (316 : ℝ) ^ (-(β_exact - β_star)) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (sub_pos.mpr β_star_lt_β_exact).le)
    have hKc_fac : 1 + P.K_c / Real.logb 2 (316 : ℝ) ≤ 1 + (476 / 100) / (83 / 10) := by
      have h1 : P.K_c / Real.logb 2 (316 : ℝ) ≤ (476 / 100) / (83 / 10) :=
        div_le_div₀ (by norm_num) hKc_le (by norm_num) hlog316.le
      linarith only [h1]
    have hγ_eq : P.γ_crt = 39492 / 10 ^ 5 := rfl
    have hCbal_eq : P.C_bal = 1463245 / 10 ^ 4 := rfl
    rw [hγ_eq, hCbal_eq, hM0_R, hLmin_R]
    have hp1 : (39492 / 10 ^ 5 : ℝ) * (1463245 / 10 ^ 4) * (1 - P.eps_star) ^ (-pL) ≤
        (39492 / 10 ^ 5) * (1463245 / 10 ^ 4) * (100001 / 10 ^ 5) :=
      mul_le_mul_of_nonneg_left h1mε (by norm_num)
    have hp2 : (α / H2α) * (1 + P.K_c / Real.logb 2 (316 : ℝ)) ≤
        (66417 / 10 ^ 5) * (1 + (476 / 100) / (83 / 10)) :=
      mul_le_mul hαH hKc_fac (by positivity) (by norm_num)
    have hp3 : (((320 : ℝ) + 1) / (316 : ℝ)) ^ β_star * (316 : ℝ) ^ (-(β_exact - β_star)) ≤ 321 / 316 := by
      have := mul_le_mul hratio hLneg (by positivity) (by norm_num); linarith only [this]
    have hprod12 : (39492 / 10 ^ 5 : ℝ) * (1463245 / 10 ^ 4) * (1 - P.eps_star) ^ (-pL) *
          ((α / H2α) * (1 + P.K_c / Real.logb 2 (316 : ℝ))) ≤
        (39492 / 10 ^ 5) * (1463245 / 10 ^ 4) * (100001 / 10 ^ 5) *
          ((66417 / 10 ^ 5) * (1 + (476 / 100) / (83 / 10))) :=
      mul_le_mul hp1 hp2 (mul_nonneg (div_nonneg α_pos.le H2α_pos.le) (by positivity)) (by norm_num)
    have hprod123 := mul_le_mul hprod12 hp3 (by positivity) (by norm_num)
    have hrew : (39492 / 10 ^ 5 : ℝ) * (1463245 / 10 ^ 4) * (1 - P.eps_star) ^ (-pL) *
        (α / H2α) * (1 + P.K_c / Real.logb 2 (316 : ℝ)) *
        (((320 : ℝ) + 1) / (316 : ℝ)) ^ β_star * (316 : ℝ) ^ (-(β_exact - β_star)) =
        (39492 / 10 ^ 5 : ℝ) * (1463245 / 10 ^ 4) * (1 - P.eps_star) ^ (-pL) *
        ((α / H2α) * (1 + P.K_c / Real.logb 2 (316 : ℝ))) *
        ((((320 : ℝ) + 1) / (316 : ℝ)) ^ β_star * (316 : ℝ) ^ (-(β_exact - β_star))) := by ring
    rw [hrew]
    exact le_trans hprod123 (by norm_num)
  have hMeff_pos : 0 < M_eff := lt_of_lt_of_le P.μ_pos hM1
  have hden_pos : 0 < A_c - P.R_plunge / M_eff := by
    have : P.R_plunge / M_eff ≤ P.R_plunge / P.μ := div_le_div_of_nonneg_left P.R_plunge_pos.le P.μ_pos hM1
    have := (div_lt_iff₀ hA_pos).mp hBA
    have : P.R_plunge / P.μ < A_c := (div_lt_iff₀ P.μ_pos).mpr (by linarith)
    linarith
  have hfin := mul_le_mul hbs_le hmax_le (div_nonneg (Real.rpow_pos_of_pos hMeff_pos _).le hden_pos.le) (by norm_num)
  dsimp only [A_c] at hfin
  exact le_trans hfin (by norm_num)

/-- Certified `ClosureParams` for Section 6 (Cycle Counting, `M₀ = 134, Δ_L = 5, μ = 5.0`, ANY `A₁ ≥ 1`). -/
noncomputable def closureParams_H2 (A₁ : ℕ) (hA₁ : 1 ≤ A₁) : ClosureParams where
  d := 1
  hd_pm := Or.inl rfl
  A₁ := A₁
  hA₁ := hA₁
  M₀ := 134
  hM₀ := by decide
  Δ_L := 5
  hΔ := by decide
  hLmin := by decide
  μ := 5
  hμ := by
    have h2 := two_rpow_H2α_bounds.2.1
    rw [div_lt_iff₀ (by norm_num)]; norm_num at h2 ⊢; linarith
  γ_crt := 42319 / 10 ^ 5
  hγ_crt := fun k hk hm => gamma_crt_delta5_le A₁ k hA₁ hk (by omega)
  C_bal := 1473517 / 10 ^ 4
  hC_bal := C_bal_raw_129_le
  hC1_log := by
    have h2 := two_rpow_H2α_bounds.1
    have hprod : (2 : ℝ) ^ (10 : ℕ) ≤ ((2 : ℝ) ^ H2α * 5) * ((134 - 5 : ℕ) : ℝ) := by
      norm_num; linarith
    have hl := Real.log_le_log (by positivity) hprod
    rw [Real.log_pow] at hl
    have hl2 := log_two_bounds.1
    norm_num at hl ⊢; linarith
  hC1_srat := by
    have h2 := two_rpow_H2α_bounds.2.1
    have hprod : ((2 : ℝ) ^ H2α * 5) * ((134 - 5 : ℕ) : ℝ) < (2 : ℝ) ^ (11 : ℕ) := by
      norm_num; linarith
    have hl : Real.logb 2 (((2 : ℝ) ^ H2α * 5) * ((134 - 5 : ℕ) : ℝ)) < 11 := by
      have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hprod
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    rw [div_lt_iff₀ (mul_pos H2α_pos (by norm_num))]
    have hh := H2α_bounds.1
    norm_num at hl ⊢; linarith
  hC2_eps := by
    have h2 := two_rpow_H2α_bounds.2.1
    have hprod : ((2 : ℝ) ^ H2α * 5) * ((134 - 5 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) := by
      norm_num; linarith
    have hpow : (((2 : ℝ) ^ H2α * 5) * ((134 - 5 : ℕ) : ℝ)) ^ (1 / H2α) ≤ (2 : ℝ) ^ (22 : ℕ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hprod (div_nonneg zero_le_one H2α_pos.le)
      have h2' : ((2 : ℝ) ^ (11 : ℕ)) ^ (1 / H2α) ≤ ((2 : ℝ) ^ (11 : ℕ)) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [inv_H2α_bounds.2])
      have h3 : ((2 : ℝ) ^ (11 : ℕ)) ^ (2 : ℝ) = (2 : ℝ) ^ (22 : ℕ) := by
        rw [Real.rpow_two]; norm_num
      exact le_trans h1 (le_trans h2' h3.le)
    have hmax1 : ((max (1 : ℤ) 0 : ℤ) : ℝ) = 1 := by norm_num
    rw [hmax1, one_mul]
    have h2_134 : (2 : ℝ) ^ (22 : ℕ) * (129 : ℝ) * 100 < 6 * (2 : ℝ) ^ (134 : ℕ) := by
      have hle : (2 : ℝ) ^ (40 : ℕ) < (2 : ℝ) ^ (134 : ℕ) := pow_lt_pow_right₀ (by norm_num) (by decide)
      have hsmall : (2 : ℝ) ^ (22 : ℕ) * (129 : ℝ) * 100 < 6 * (2 : ℝ) ^ (40 : ℕ) := by norm_num
      exact lt_trans hsmall (mul_lt_mul_of_pos_left hle (by norm_num))
    have h129 : ((134 - 5 : ℕ) : ℝ) = 129 := by norm_num
    rw [h129]
    have hdiv_lt : (129 : ℝ) / (6 * (2 : ℝ) ^ 134) * (2 : ℝ) ^ (22 : ℕ) < 1 / 100 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num),
          show (129 : ℝ) * (2 : ℝ) ^ (22 : ℕ) * 100 = (2 : ℝ) ^ (22 : ℕ) * (129 : ℝ) * 100 by ring,
          one_mul]
      exact h2_134
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (129 : ℝ) / (6 * (2 : ℝ) ^ 134))
    exact lt_of_le_of_lt hmul hdiv_lt
  hC3_fb := by
    have h2m := two_rpow_H2α_bounds.2.2.2
    have hReven : (((134 : ℝ) + 1) / (134 : ℝ)) ^ β_star ≤ 135 / 134 := by
      calc
        (((134 : ℝ) + 1) / (134 : ℝ)) ^ β_star ≤ (((134 : ℝ) + 1) / (134 : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold β_star; norm_num)
        _ = 135 / 134 := by rw [Real.rpow_one]; norm_num
    have h2 := two_rpow_H2α_bounds.2.1
    have hprod : ((2 : ℝ) ^ H2α * 5) * ((134 - 5 : ℕ) : ℝ) < (2 : ℝ) ^ (11 : ℕ) := by norm_num; linarith
    have hl : Real.logb 2 (((2 : ℝ) ^ H2α * 5) * ((134 - 5 : ℕ) : ℝ)) < 11 := by
      have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hprod
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    have hs_lt : Real.logb 2 (((2 : ℝ) ^ H2α * 5) * ((134 - 5 : ℕ) : ℝ)) /
        (H2α * ((134 : ℝ) + 1)) < 858 / 10 ^ 4 := by
      rw [div_lt_iff₀ (mul_pos H2α_pos (by norm_num))]
      have hh := H2α_bounds.1
      norm_num at hl hh ⊢; linarith only [hl, hh]
    have hRpl : (1 - Real.logb 2 (((2 : ℝ) ^ H2α * 5) * ((134 - 5 : ℕ) : ℝ)) /
        (H2α * ((134 : ℝ) + 1))) ^ (-β_star) ≤ 1 / (1 - 858 / 10 ^ 4) := by
      have hpos : 0 < 1 - Real.logb 2 (((2 : ℝ) ^ H2α * 5) * ((134 - 5 : ℕ) : ℝ)) /
          (H2α * ((134 : ℝ) + 1)) := by norm_num at hs_lt; linarith only [hs_lt]
      rw [Real.rpow_neg hpos.le, ← inv_rpow hpos.le]
      have hge1 : 1 ≤ (1 - Real.logb 2 (((2 : ℝ) ^ H2α * 5) * ((134 - 5 : ℕ) : ℝ)) /
          (H2α * ((134 : ℝ) + 1)))⁻¹ := by
        rw [one_le_inv₀ hpos]
        have hlb : 0 < Real.logb 2 (((2 : ℝ) ^ H2α * 5) * ((134 - 5 : ℕ) : ℝ)) := by
          apply Real.logb_pos (by norm_num)
          have h2lo := two_rpow_H2α_bounds.1; norm_num at h2lo ⊢; linarith only [h2lo]
        have hdiv_pos : 0 < Real.logb 2 (((2 : ℝ) ^ H2α * 5) * ((134 - 5 : ℕ) : ℝ)) /
            (H2α * ((134 : ℝ) + 1)) := div_pos hlb (mul_pos H2α_pos (by norm_num))
        linarith only [hdiv_pos]
      calc
        _ ≤ (1 - Real.logb 2 (((2 : ℝ) ^ H2α * 5) * ((134 - 5 : ℕ) : ℝ)) /
              (H2α * ((134 : ℝ) + 1)))⁻¹ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by unfold β_star; norm_num)
        _ = (1 - Real.logb 2 (((2 : ℝ) ^ H2α * 5) * ((134 - 5 : ℕ) : ℝ)) /
              (H2α * ((134 : ℝ) + 1)))⁻¹ := Real.rpow_one _
        _ ≤ (1 - 858 / 10 ^ 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [hs_lt])
        _ = 1 / (1 - 858 / 10 ^ 4) := by rw [one_div]
    have h1 : (2 : ℝ) ^ (-H2α) * (((134 : ℝ) + 1) / (134 : ℝ)) ^ β_star ≤ (51765 / 10 ^ 5 : ℝ) * (135 / 134) :=
      mul_le_mul h2m.le hReven (by positivity) (by norm_num)
    norm_num at h1 hRpl ⊢; linarith only [h1, hRpl]

set_option maxHeartbeats 400000 in
/-- Certified `C_tail ≤ 641.3 ≤ 644.1954` and `(1 - 2^{-H2α} R_even) * 641.3 ≤ 307.0 ≤ 308.2746` for Section 6. -/
theorem closure_H2_Ctail (A₁ : ℕ) (hA₁ : 1 ≤ A₁) :
    let P := closureParams_H2 A₁ hA₁
    (∀ M_eff : ℝ, P.μ ≤ M_eff → M_eff ≤ P.M_hi →
      P.base_stay * (M_eff ^ (pL / H2α) /
        (1 - (2 : ℝ) ^ (-H2α) * P.R_even - P.R_plunge / M_eff)) ≤ 6413 / 10) ∧
    (1 - (2 : ℝ) ^ (-H2α) * P.R_even) * (6413 / 10 : ℝ) ≤ 3070 / 10 := by
  intro P
  have h2H := two_rpow_H2α_bounds
  have hμ_eq : P.μ = 5 := rfl
  have hM0_nat : P.M₀ = 134 := rfl
  have hLmin_nat : P.L_min = 129 := rfl
  have hM0_R : (P.M₀ : ℝ) = 134 := by rw [hM0_nat]; norm_num
  have hLmin_R : (P.L_min : ℝ) = 129 := by rw [hLmin_nat]; norm_num
  have hMhi_lo : (965905 / 10 ^ 5 : ℝ) < P.M_hi := by
    unfold ClosureParams.M_hi; rw [hμ_eq]; linarith [h2H.1]
  have hMhi_hi : P.M_hi < (965910 / 10 ^ 5 : ℝ) := by
    unfold ClosureParams.M_hi; rw [hμ_eq]; linarith [h2H.2.1]
  have hReven_hi : P.R_even ≤ 135 / 134 := by
    unfold ClosureParams.R_even
    rw [hM0_R]
    calc
      (((134 : ℝ) + 1) / (134 : ℝ)) ^ β_star ≤ (((134 : ℝ) + 1) / (134 : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold β_star; norm_num)
      _ = 135 / 134 := by rw [Real.rpow_one]; norm_num
  have hReven_lo : (10073 / 10 ^ 4 : ℝ) ≤ P.R_even := by
    unfold ClosureParams.R_even
    rw [hM0_R]
    have hge1 : (1 : ℝ) ≤ ((134 : ℝ) + 1) / 134 := by norm_num
    have h49 : (49 / 50 : ℝ) ≤ β_star := by unfold β_star; norm_num
    have h1 := Real.rpow_le_rpow_of_exponent_le hge1 h49
    refine le_trans ?_ h1
    -- `1.0073^50 ≤ (135/134)^49` via 5th & 10th powers
    have h50 : (10073 / 10 ^ 4 : ℝ) ^ 50 ≤ (((134 : ℝ) + 1) / 134) ^ 49 := by
      have ha : (10073 / 10 ^ 4 : ℝ) ^ 10 ≤ (107545 / 10 ^ 5 : ℝ) := by norm_num
      have hb : (107718 / 10 ^ 5 : ℝ) ≤ (((134 : ℝ) + 1) / 134) ^ 10 := by norm_num
      have h5a : (10073 / 10 ^ 4 : ℝ) ^ 50 = ((10073 / 10 ^ 4 : ℝ) ^ 10) ^ 5 := by rw [← pow_mul]
      have h49b : (((134 : ℝ) + 1) / 134) ^ 49 * (((134 : ℝ) + 1) / 134) = ((((134 : ℝ) + 1) / 134) ^ 10) ^ 5 := by
        rw [← pow_succ, ← pow_mul]
      have h5a_le := pow_le_pow_left₀ (by norm_num) ha 5
      have h5b_ge := pow_le_pow_left₀ (by norm_num) hb 5
      have hnum : (107545 / 10 ^ 5 : ℝ) ^ 5 * (135 / 134) ≤ (107718 / 10 ^ 5 : ℝ) ^ 5 := by norm_num
      have h135 : ((134 : ℝ) + 1) / 134 = 135 / 134 := by norm_num
      rw [h135] at h49b h5b_ge ⊢
      have hmul : (10073 / 10 ^ 4 : ℝ) ^ 50 * (135 / 134) ≤ (135 / 134 : ℝ) ^ 49 * (135 / 134) :=
        calc
          (10073 / 10 ^ 4 : ℝ) ^ 50 * (135 / 134)
              = ((10073 / 10 ^ 4 : ℝ) ^ 10) ^ 5 * (135 / 134) := by rw [h5a]
          _ ≤ (107545 / 10 ^ 5 : ℝ) ^ 5 * (135 / 134) :=
                mul_le_mul_of_nonneg_right h5a_le (by norm_num)
          _ ≤ (107718 / 10 ^ 5 : ℝ) ^ 5 := hnum
          _ ≤ ((135 / 134 : ℝ) ^ 10) ^ 5 := h5b_ge
          _ = (135 / 134 : ℝ) ^ 49 * (135 / 134) := h49b.symm
      exact le_of_mul_le_mul_right hmul (by norm_num)
    have hr := Real.rpow_le_rpow (by positivity) h50 (by norm_num : (0 : ℝ) ≤ 1 / 50)
    rw [← Real.rpow_natCast _ 50, ← Real.rpow_natCast _ 49,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hr
    norm_num at hr ⊢
    exact hr
  refine ⟨?_, ?_⟩
  · intro M_eff hM1 hM2
    have hs_lt : P.s_rat < 806 / 10 ^ 4 := by
      unfold ClosureParams.s_rat
      rw [hM0_R, hLmin_R]
      have hprod1 : P.M_hi * (129 : ℝ) < 124603 / 100 := by norm_num at hMhi_hi ⊢; linarith only [hMhi_hi]
      have hprod3 : (P.M_hi * (129 : ℝ)) ^ (3 : ℕ) < (2 : ℝ) ^ (31 : ℕ) := by
        have h := pow_lt_pow_left₀ hprod1 (mul_pos (lt_trans (by norm_num) hMhi_lo) (by norm_num)).le (by decide : 3 ≠ 0)
        exact lt_trans h (by norm_num)
      have hl : Real.logb 2 (P.M_hi * (129 : ℝ)) < 31 / 3 := by
        have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (pow_pos (mul_pos (lt_trans (by norm_num) hMhi_lo) (by norm_num)) 3) hprod3
        rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
        norm_num at h ⊢; linarith only [h]
      rw [div_lt_iff₀ (mul_pos H2α_pos (by norm_num))]
      have hh := H2α_bounds.1
      norm_num at hl hh ⊢; linarith only [hl, hh]
    have hRpl_hi : P.R_plunge ≤ 1 / (1 - 806 / 10 ^ 4) := by
      unfold ClosureParams.R_plunge
      have hpos : 0 < 1 - P.s_rat := by norm_num at hs_lt; linarith only [hs_lt]
      rw [Real.rpow_neg hpos.le, ← inv_rpow hpos.le]
      have hs_pos : 0 < P.s_rat := by
        unfold ClosureParams.s_rat
        rw [hM0_R, hLmin_R]
        have : 1 < P.M_hi * (129 : ℝ) := by norm_num at hMhi_lo ⊢; linarith only [hMhi_lo]
        exact div_pos (Real.logb_pos (by norm_num) this) (mul_pos H2α_pos (by norm_num))
      have hge1 : 1 ≤ (1 - P.s_rat)⁻¹ := (one_le_inv₀ hpos).mpr (by linarith only [hs_pos])
      calc
        (1 - P.s_rat)⁻¹ ^ β_star ≤ (1 - P.s_rat)⁻¹ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by unfold β_star; norm_num)
        _ = (1 - P.s_rat)⁻¹ := Real.rpow_one _
        _ ≤ (1 - 806 / 10 ^ 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [hs_lt])
        _ = 1 / (1 - 806 / 10 ^ 4) := by rw [one_div]
    have heps_tiny : P.eps_star < 1 / 10 ^ 6 := by
      unfold ClosureParams.eps_star
      rw [hM0_nat, hLmin_R]
      have hprod : P.M_hi * (129 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) := by norm_num at hMhi_hi ⊢; linarith only [hMhi_hi]
      have hpow : (P.M_hi * (129 : ℝ)) ^ (1 / H2α) ≤ (2 : ℝ) ^ (22 : ℕ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hprod (div_nonneg zero_le_one H2α_pos.le)
        have h2 : ((2 : ℝ) ^ (11 : ℕ)) ^ (1 / H2α) ≤ ((2 : ℝ) ^ (11 : ℕ)) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [inv_H2α_bounds.2])
        have h3 : ((2 : ℝ) ^ (11 : ℕ)) ^ (2 : ℝ) = (2 : ℝ) ^ (22 : ℕ) := by
          rw [Real.rpow_two]; norm_num
        exact le_trans h1 (le_trans h2 h3.le)
      have hmax1 : ((max P.d 0 : ℤ) : ℝ) = 1 := by change ((max (1 : ℤ) 0 : ℤ) : ℝ) = 1; norm_num
      rw [hmax1, one_mul]
      have h2_134 : (2 : ℝ) ^ (22 : ℕ) * (129 : ℝ) * (10 ^ 6) < 6 * (2 : ℝ) ^ (134 : ℕ) := by
        have hle : (2 : ℝ) ^ (50 : ℕ) < (2 : ℝ) ^ (134 : ℕ) := pow_lt_pow_right₀ (by norm_num) (by decide)
        have hsmall : (2 : ℝ) ^ (22 : ℕ) * (129 : ℝ) * (10 ^ 6) < 6 * (2 : ℝ) ^ (50 : ℕ) := by norm_num
        exact lt_trans hsmall (mul_lt_mul_of_pos_left hle (by norm_num))
      have hdiv_lt : (129 : ℝ) / (6 * (2 : ℝ) ^ 134) * (2 : ℝ) ^ (22 : ℕ) < 1 / 10 ^ 6 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num),
            show (129 : ℝ) * (2 : ℝ) ^ (22 : ℕ) * 10 ^ 6 = (2 : ℝ) ^ (22 : ℕ) * (129 : ℝ) * 10 ^ 6 by ring,
            one_mul]
        exact h2_134
      have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (129 : ℝ) / (6 * (2 : ℝ) ^ 134))
      exact lt_of_le_of_lt hmul hdiv_lt
    set A_c : ℝ := 1 - (2 : ℝ) ^ (-H2α) * P.R_even
    have hA_lo : 1 - (51765 / 10 ^ 5 : ℝ) * (135 / 134) ≤ A_c := by
      have := mul_le_mul h2H.2.2.2.le hReven_hi P.R_even_pos.le (by norm_num)
      dsimp only [A_c]; linarith
    have hA_pos : 0 < A_c := lt_of_lt_of_le (by norm_num) hA_lo
    have hBA : P.R_plunge / A_c < P.μ := by
      rw [div_lt_iff₀ hA_pos, hμ_eq]
      exact lt_of_le_of_lt hRpl_hi
        (lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left hA_lo (by norm_num)))
    have hsup := quasiconvex_endpoint_sup (div_pos pL_pos H2α_pos) hA_pos P.R_plunge_pos
      P.μ_pos hBA P.M_hi_gt_μ.le hM1 hM2
    have hf_mu : P.μ ^ (pL / H2α) / (A_c - P.R_plunge / P.μ) ≤ 8765 / 1000 := by
      have hμ_pow : P.μ ^ (pL / H2α) ≤ (22361 / 10 ^ 4 : ℝ) * (10227 / 10 ^ 4 : ℝ) := by
        have h1 : P.μ ≤ (10227 / 10 ^ 4 : ℝ) ^ 72 := by
          rw [hμ_eq]
          have h9 : (12238 / 10 ^ 4 : ℝ) ≤ (10227 / 10 ^ 4 : ℝ) ^ 9 := by norm_num
          have h72 : (10227 / 10 ^ 4 : ℝ) ^ 72 = ((10227 / 10 ^ 4 : ℝ) ^ 9) ^ 8 := by rw [← pow_mul]
          rw [h72]
          have h8 := pow_le_pow_left₀ (by norm_num) h9 8
          exact le_trans (by norm_num) h8
        have hsq : Real.sqrt P.μ ≤ 22361 / 10 ^ 4 := by
          rw [hμ_eq, Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
        have hrp := rpow_pL_div_H2α_le (by rw [hμ_eq]; norm_num) (by norm_num) h1
        nlinarith only [hsq, hrp]
      have hden_lo : 1 - (51765 / 10 ^ 5 : ℝ) * (135 / 134) - (1 / (1 - 806 / 10 ^ 4)) / 5 ≤
          A_c - P.R_plunge / P.μ := by
        have h1 : P.R_plunge / P.μ ≤ (1 / (1 - 806 / 10 ^ 4)) / 5 := by
          rw [hμ_eq]; exact div_le_div_of_nonneg_right hRpl_hi (by norm_num)
        linarith only [hA_lo, h1]
      norm_num at hden_lo hμ_pow
      rw [div_le_iff₀ (by linarith only [hden_lo])]
      nlinarith only [hμ_pow, hden_lo]
    have hf_Mhi : P.M_hi ^ (pL / H2α) / (A_c - P.R_plunge / P.M_hi) ≤ 8769 / 1000 := by
      have hMhi_pow : P.M_hi ^ (pL / H2α) ≤ (31080 / 10 ^ 4 : ℝ) * (10321 / 10 ^ 4 : ℝ) := by
        have h1 : P.M_hi ≤ (10321 / 10 ^ 4 : ℝ) ^ 72 := by
          have h9 : (13288 / 10 ^ 4 : ℝ) ≤ (10321 / 10 ^ 4 : ℝ) ^ 9 := by norm_num
          have h72 : (10321 / 10 ^ 4 : ℝ) ^ 72 = ((10321 / 10 ^ 4 : ℝ) ^ 9) ^ 8 := by rw [← pow_mul]
          rw [h72]
          have h8 := pow_le_pow_left₀ (by norm_num) h9 8
          exact le_trans hMhi_hi.le (le_trans (by norm_num) h8)
        have hsq : Real.sqrt P.M_hi ≤ 31080 / 10 ^ 4 := by
          rw [Real.sqrt_le_iff]; exact ⟨by norm_num, le_trans hMhi_hi.le (by norm_num)⟩
        have hrp := rpow_pL_div_H2α_le (lt_trans (by norm_num) hMhi_lo).le (by norm_num) h1
        nlinarith only [hsq, hrp]
      have hden_lo : 1 - (51765 / 10 ^ 5 : ℝ) * (135 / 134) - (1 / (1 - 806 / 10 ^ 4)) / (965905 / 10 ^ 5) ≤
          A_c - P.R_plunge / P.M_hi := by
        have h1 : P.R_plunge / P.M_hi ≤ (1 / (1 - 806 / 10 ^ 4)) / (965905 / 10 ^ 5) :=
          div_le_div₀ (by norm_num) hRpl_hi (by norm_num) hMhi_lo.le
        linarith only [hA_lo, h1]
      norm_num at hden_lo hMhi_pow
      rw [div_le_iff₀ (by linarith only [hden_lo])]
      nlinarith only [hMhi_pow, hden_lo]
    have hmax_le : M_eff ^ (pL / H2α) / (A_c - P.R_plunge / M_eff) ≤ 8769 / 1000 :=
      le_trans hsup (max_le (by linarith only [hf_mu]) hf_Mhi)
    have hbs_le : P.base_stay ≤ 7313 / 100 := by
      unfold ClosureParams.base_stay
      have h1mε : (1 - P.eps_star) ^ (-pL) ≤ 100001 / 10 ^ 5 := by
        have hpos : 0 < 1 - P.eps_star := by norm_num at heps_tiny; linarith only [heps_tiny]
        rw [Real.rpow_neg hpos.le, ← inv_rpow hpos.le]
        have hge1 : 1 ≤ (1 - P.eps_star)⁻¹ := (one_le_inv₀ hpos).mpr (by linarith only [P.eps_star_nonneg])
        calc
          (1 - P.eps_star)⁻¹ ^ pL ≤ (1 - P.eps_star)⁻¹ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [pL_bounds.2])
          _ = (1 - P.eps_star)⁻¹ := Real.rpow_one _
          _ ≤ (1 - 1 / 10 ^ 6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [heps_tiny])
          _ ≤ 100001 / 10 ^ 5 := by norm_num
      have hlogMhi : Real.logb 2 P.M_hi ≤ 33 / 10 := by
        have h10 : P.M_hi ^ (10 : ℕ) < (2 : ℝ) ^ (33 : ℕ) := by
          have h5 : P.M_hi ^ (5 : ℕ) < (84080 : ℝ) := by
            have h := pow_lt_pow_left₀ hMhi_hi (lt_trans (by norm_num) hMhi_lo).le (by decide : 5 ≠ 0)
            exact lt_trans h (by norm_num)
          have h10' : P.M_hi ^ (10 : ℕ) = (P.M_hi ^ (5 : ℕ)) ^ 2 := by rw [← pow_mul]
          rw [h10']
          have h := pow_lt_pow_left₀ h5 (by positivity) (by decide : 2 ≠ 0)
          exact lt_trans h (by norm_num)
        have hl := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (pow_pos (lt_trans (by norm_num) hMhi_lo) 10) h10
        rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
        norm_num at hl ⊢; linarith only [hl]
      have hlog3 : Real.logb 3 (1 / (1 - P.eps_star)) ≤ 1 / 10 ^ 5 := by
        have hpos : 0 < 1 - P.eps_star := by norm_num at heps_tiny; linarith only [heps_tiny]
        have h1 : 1 / (1 - P.eps_star) ≤ 1 + 2 / 10 ^ 6 := by
          rw [div_le_iff₀ hpos]; norm_num at heps_tiny ⊢; linarith only [heps_tiny]
        have hlog_le : Real.log (1 / (1 - P.eps_star)) ≤ 2 / 10 ^ 6 := by
          have h2 := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hpos)
          linarith only [h1, h2]
        unfold Real.logb
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        have hl3 := log_three_bounds.1
        norm_num at hl3 hlog_le ⊢; linarith only [hl3, hlog_le]
      have hKc_le : P.K_c ≤ 481 / 100 := by
        unfold ClosureParams.K_c
        have hHα : H2α / α ≤ 150565 / 10 ^ 5 := by
          rw [div_le_iff₀ α_pos]
          have h1 := H2α_bounds.2; have h2 := α_bounds.1
          norm_num at h1 h2 ⊢; linarith only [h1, h2]
        have hlog3_nn : 0 ≤ Real.logb 3 (1 / (1 - P.eps_star)) := by
          apply Real.logb_nonneg (by norm_num)
          rw [one_le_div (by norm_num at heps_tiny; linarith only [heps_tiny])]
          linarith only [P.eps_star_nonneg]
        have hmul := mul_le_mul hHα (show 1 + Real.logb 3 (1 / (1 - P.eps_star)) ≤ 1 + 1 / 10 ^ 5 by linarith only [hlog3])
          (by linarith only [hlog3_nn]) (by norm_num)
        norm_num at hmul ⊢; linarith only [hlogMhi, hmul]
      have hlog129 : (7 : ℝ) < Real.logb 2 (129 : ℝ) := by
        have h7 : (2 : ℝ) ^ (7 : ℕ) < (129 : ℝ) := by norm_num
        have hl := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h7
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
        norm_num at hl; exact hl
      have hlog129_pos : 0 < Real.logb 2 (129 : ℝ) := by linarith only [hlog129]
      have hαH : α / H2α ≤ 66417 / 10 ^ 5 := by
        rw [div_le_iff₀ H2α_pos]
        have h1 := α_bounds.2; have h2 := H2α_bounds.1
        norm_num at h1 h2 ⊢; linarith only [h1, h2]
      have hratio : (((134 : ℝ) + 1) / (129 : ℝ)) ^ β_star ≤ 135 / 129 := by
        calc
          (((134 : ℝ) + 1) / (129 : ℝ)) ^ β_star ≤ (((134 : ℝ) + 1) / (129 : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold β_star; norm_num)
          _ = 135 / 129 := by rw [Real.rpow_one]; norm_num
      have hLneg : (129 : ℝ) ^ (-(β_exact - β_star)) ≤ 1 := by
        rw [Real.rpow_neg (by norm_num)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (sub_pos.mpr β_star_lt_β_exact).le)
      have hKc_nn : 0 ≤ P.K_c := by
        unfold ClosureParams.K_c
        have h1' : 0 < Real.logb 2 P.M_hi := Real.logb_pos (by norm_num) (lt_trans (by norm_num) hMhi_lo)
        have h2' : 0 ≤ Real.logb 3 (1 / (1 - P.eps_star)) :=
          Real.logb_nonneg (by norm_num) (by rw [one_le_div (by norm_num at heps_tiny; linarith only [heps_tiny])]; linarith only [P.eps_star_nonneg])
        have h3' : 0 < H2α / α := div_pos H2α_pos α_pos
        nlinarith only [h1', h2', h3']
      have hKc_fac : 1 + P.K_c / Real.logb 2 (129 : ℝ) ≤ 1 + (481 / 100) / 7 := by
        have h1 := div_le_div₀ (by norm_num) hKc_le (by norm_num) hlog129.le
        linarith only [h1]
      have hγ_eq : P.γ_crt = 42319 / 10 ^ 5 := rfl
      have hCbal_eq : P.C_bal = 1473517 / 10 ^ 4 := rfl
      rw [hγ_eq, hCbal_eq, hM0_R, hLmin_R]
      have hp1 : (42319 / 10 ^ 5 : ℝ) * (1473517 / 10 ^ 4) * (1 - P.eps_star) ^ (-pL) ≤
          (42319 / 10 ^ 5) * (1473517 / 10 ^ 4) * (100001 / 10 ^ 5) :=
        mul_le_mul_of_nonneg_left h1mε (by norm_num)
      have hp2 : (α / H2α) * (1 + P.K_c / Real.logb 2 (129 : ℝ)) ≤
          (66417 / 10 ^ 5) * (1 + (481 / 100) / 7) :=
        mul_le_mul hαH hKc_fac (by positivity) (by norm_num)
      have hp3 : (((134 : ℝ) + 1) / (129 : ℝ)) ^ β_star * (129 : ℝ) ^ (-(β_exact - β_star)) ≤ 135 / 129 := by
        have := mul_le_mul hratio hLneg (by positivity) (by norm_num); linarith only [this]
      have hprod12 := mul_le_mul hp1 hp2
        (mul_nonneg (div_nonneg α_pos.le H2α_pos.le) (by positivity)) (by norm_num)
      have hprod123 := mul_le_mul hprod12 hp3 (by positivity) (by norm_num)
      have hrew : (42319 / 10 ^ 5 : ℝ) * (1473517 / 10 ^ 4) * (1 - P.eps_star) ^ (-pL) *
          (α / H2α) * (1 + P.K_c / Real.logb 2 (129 : ℝ)) *
          (((134 : ℝ) + 1) / (129 : ℝ)) ^ β_star * (129 : ℝ) ^ (-(β_exact - β_star)) =
          (42319 / 10 ^ 5 : ℝ) * (1473517 / 10 ^ 4) * (1 - P.eps_star) ^ (-pL) *
          ((α / H2α) * (1 + P.K_c / Real.logb 2 (129 : ℝ))) *
          ((((134 : ℝ) + 1) / (129 : ℝ)) ^ β_star * (129 : ℝ) ^ (-(β_exact - β_star))) := by ring
      rw [hrew]
      exact le_trans hprod123 (by norm_num)
    have hMeff_pos : 0 < M_eff := lt_of_lt_of_le P.μ_pos hM1
    have hden_pos : 0 < A_c - P.R_plunge / M_eff := by
      have : P.R_plunge / M_eff ≤ P.R_plunge / P.μ := div_le_div_of_nonneg_left P.R_plunge_pos.le P.μ_pos hM1
      have := (div_lt_iff₀ hA_pos).mp hBA
      have : P.R_plunge / P.μ < A_c := (div_lt_iff₀ P.μ_pos).mpr (by linarith)
      linarith
    have hfin := mul_le_mul hbs_le hmax_le (div_nonneg (Real.rpow_pos_of_pos hMeff_pos _).le hden_pos.le) (by norm_num)
    dsimp only [A_c] at hfin
    exact le_trans hfin (by norm_num)
  · -- `(1 - 2^{-H2α} R_even) * 641.3 ≤ 307.0`
    have hprod : (51764 / 10 ^ 5 : ℝ) * (10073 / 10 ^ 4) ≤ (2 : ℝ) ^ (-H2α) * P.R_even :=
      mul_le_mul h2H.2.2.1.le hReven_lo (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).le
    norm_num at hprod ⊢; linarith only [hprod]

end Paper2Formalization
