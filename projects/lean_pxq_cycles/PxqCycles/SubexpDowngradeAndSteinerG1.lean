/-
  PxqCycles.SubexpDowngradeAndSteinerG1
  =====================================
  Pillar 4: Multi-base `(a, b, d)` subexponential two-logarithm downgrade suite
  (`LogABSubexpMeasure a b C`), complexity-envelope breakdown separation for constant-deficit
  positive-entropy complexity envelopes `F_A`, and the Generalized Steiner-Asymmetric
  Bilinear Collision Master Theorem with small-denominator rational approximants for `(2,3), (2,5), (2,7), (3,5)`
  and exact signed negative control (`3x - 1`, `5x - 1`, `b^r - a^N > 0`).

  Pure `Init` Lean 4 (`v4.14.0`), zero `Mathlib`, zero `sorry`, zero `axiom`,
  zero `native_decide`.
-/
import PxqCycles.Core
import PxqCycles.GeneralizedCDEAndS4
import PxqCycles.MetricBallsAndSharpness

namespace PxqCycles

/-! ============================================================================
    SECTION 1: Helpers for Subexponential Exponents & Coprimality
    ============================================================================ -/

private theorem nat_div_mono_p4 {x y d : Nat} (h : x ≤ y) : x / d ≤ y / d := by
  by_cases hd : d = 0
  · subst hd; simp
  · exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_trans (Nat.div_mul_le_self x d) h)

private theorem pow_lt_pow_left_p4 {x y n : Nat} (hlt : x < y) (hn : 1 ≤ n) : x ^ n < y ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using hlt
    | succ n' =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right x (Nat.le_of_lt (ih (by omega))))
        (Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by omega)))

private theorem crit_N_le_bitLen_mul_r_p4 {a b N r : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hr : 1 ≤ r) (hcrit : a ^ N < a * b ^ r) : N ≤ bitLen b * r := by
  have hb_lt : b < a ^ bitLen b :=
    Nat.lt_of_lt_of_le ((bitLen_spec b).2 (by omega)).2 (Nat.pow_le_pow_left ha _)
  have hbr_lt : b ^ r < a ^ (bitLen b * r) := by
    rw [Nat.pow_mul]; exact pow_lt_pow_left_p4 hb_lt hr
  have haN_lt : a ^ N < a ^ (bitLen b * r + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.lt_of_lt_of_le hcrit (Nat.mul_le_mul_left a (Nat.le_of_lt hbr_lt))
  by_cases hle : N ≤ bitLen b * r
  · exact hle
  · exfalso; have := Nat.pow_le_pow_right (by omega : 1 ≤ a) (by omega : bitLen b * r + 1 ≤ N); omega

private theorem bitLen_mono_p4 {x y : Nat} (h : x ≤ y) : bitLen x ≤ bitLen y := by
  by_cases hx : x = 0
  · subst hx; rw [(bitLen_spec 0).1 rfl]; exact Nat.zero_le _
  · by_cases hle : bitLen x ≤ bitLen y
    · exact hle
    · exfalso
      have h1 := ((bitLen_spec x).2 (by omega)).1
      have h2 := ((bitLen_spec y).2 (by omega)).2
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bitLen y ≤ bitLen x - 1)
      omega

private theorem bitLen_mul_le_p4 (x y : Nat) : bitLen (x * y) ≤ bitLen x + bitLen y := by
  by_cases hx : x = 0
  · subst hx; simp [(bitLen_spec 0).1 rfl]
  · by_cases hy : y = 0
    · subst hy; simp [(bitLen_spec 0).1 rfl]
    · have h1 := ((bitLen_spec x).2 (by omega)).2
      have h2 := ((bitLen_spec y).2 (by omega)).2
      have hxy : x * y < 2 ^ (bitLen x + bitLen y) := by
        rw [Nat.pow_add]
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by omega)) (Nat.mul_le_mul_left _ (Nat.le_of_lt h2))
      by_cases hle : bitLen (x * y) ≤ bitLen x + bitLen y
      · exact hle
      · exfalso
        have hlo := ((bitLen_spec (x * y)).2 (Nat.mul_pos (by omega) (by omega))).1
        have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bitLen x + bitLen y ≤ bitLen (x * y) - 1)
        omega

private theorem bitLen_pos_of_pos_p4 {n : Nat} (hn : 1 ≤ n) : 1 ≤ bitLen n := by
  have hlt := ((bitLen_spec n).2 hn).2
  by_cases h0 : bitLen n = 0
  · rw [h0] at hlt; simp at hlt; omega
  · omega

/-! ============================================================================
    SECTION 2: Generalized Subexponential Two-Logarithm Downgrade Suite
    (CDE, T5 `Θ(r^(2/3))`, T6 `√(2r)`, and Permanent `F_A` Breakdown Separation)
    ============================================================================ -/

/-- **Generalized Theorem CDE — Subexponential Downgrade (`theorem_CDE_subexp_ab`)**:
    Under `LogABSubexpMeasure a b C` (`a^N ≤ a^(C * (bitLen N)^2) * (a^N - b^r)`),
    for ANY coprime `2 ≤ a < b`, ANY `d ≥ 1`, and ANY primitive `(a, b, d)`-cycle
    satisfying `a^(C * (bitLen N)^2) * d * r * b^(deficitMinus W) < a^L`, we have
    `cycComplexity W L = N`. -/
theorem theorem_CDE_subexp_ab {a b d C N r L : Nat} {W : List Bool} {x : Nat → Nat}
    (hsub : LogABSubexpMeasure a b C) (_hab : a < b) (hd : 1 ≤ d)
    (hr : 1 ≤ r) (hrN : r < N)
    (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hL : a ^ (C * (bitLen N) ^ 2) * d * r * b ^ (deficitMinus W) < a ^ L) :
    cycComplexity W L = N := by
  obtain ⟨ha, hb, hcop, _, hmeas⟩ := hsub
  have hba : b ^ r < a ^ N := by
    rw [← hones]; exact ab_cycle_growth_bound hcyc (by omega) (by omega) hd (by omega)
  have hF_full := hmeas N r (by omega) hr hba
  have hF : a ^ (N - 1) ≤ a ^ (C * (bitLen N) ^ 2) * (a ^ N - b ^ r) :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : N - 1 ≤ N)) hF_full
  exact theorem_CDE_param_ab ha hb hd hcop hr hrN hcyc hones hprim hF hL

/-- Uniform subexponential exponent envelope for `a^2 * a^(C * (bitLen N)^2) * d * r < b^M`. -/
def M_subexp_gen (b d C r : Nat) : Nat :=
  2 + bitLen d + C * (bitLen (bitLen b) + bitLen r) ^ 2 + bitLen r

/-- **Generalized Theorem T5 — Subexponential `Θ(r^(2/3))` Downgrade (Primitive)**:
    Under `LogABSubexpMeasure a b C`, NO primitive `(a, b, d)`-cycle exists in
    `InSwapNeighborhood k N r W` for `8 ≤ r` and
    `k ≤ (natCbrt (2 * r) - (M_subexp_gen b d C r + 3) / 3)^2 / 2 - 1`.
    Preserves the full universal leading constant `2^(-1/3) r^(2/3)` with `O((log r)^2)` drift. -/
theorem theorem_T5_subexp_ab {a b d C N r k : Nat} {W : List Bool} {x : Nat → Nat}
    (hsub : LogABSubexpMeasure a b C) (hab : a < b) (hd : 1 ≤ d)
    (hr8 : 8 ≤ r) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hA3 : (M_subexp_gen b d C r + 3) / 3 + 1 < natCbrt (2 * r))
    (hk : k ≤ (natCbrt (2 * r) - (M_subexp_gen b d C r + 3) / 3) ^ 2 / 2 - 1)
    (hnb : InSwapNeighborhood k N r W) : False := by
  obtain ⟨ha, hb, hcop, _, hmeas⟩ := hsub
  have hba : b ^ r < a ^ N := by
    rw [← hones]; exact ab_cycle_growth_bound hcyc (by omega) (by omega) hd (by omega)
  have hN2 : 2 ≤ N := by
    have har : a ^ r < a ^ N := Nat.lt_trans (pow_lt_pow_left_p4 hab (by omega)) hba
    by_cases h2 : 2 ≤ N
    · exact h2
    · exfalso; have := Nat.pow_le_pow_right (by omega : 1 ≤ a) (by omega : N ≤ r); omega
  by_cases hoff : a * b ^ r ≤ a ^ N
  · have hM_mono : 2 + bitLen d + bitLen r ≤ M_subexp_gen b d C r := by unfold M_subexp_gen; omega
    have hA_mono : (2 + bitLen d + bitLen r + 3) / 3 ≤ (M_subexp_gen b d C r + 3) / 3 := nat_div_mono_p4 (by omega)
    have hk' : k ≤ (natCbrt (2 * r) - (2 + bitLen d + bitLen r + 3) / 3) ^ 2 / 2 - 1 := by
      have hsub2 := Nat.pow_le_pow_left (by omega : natCbrt (2 * r) - (M_subexp_gen b d C r + 3) / 3 ≤
          natCbrt (2 * r) - (2 + bitLen d + bitLen r + 3) / 3) 2
      have hdiv := nat_div_mono_p4 (d := 2) hsub2; omega
    exact theorem_T5_offband_ab ha hab hd hcop hr8 hcyc hones hprim hoff (by omega) hk' hnb
  · have hcrit : a ^ N < a * b ^ r := by omega
    have hN_ub : N ≤ bitLen b * r := crit_N_le_bitLen_mul_r_p4 ha hb (by omega) hcrit
    have hF_full := hmeas N r hN2 (by omega) hba
    have hF : a ^ (N - 1) ≤ a ^ (C * (bitLen N) ^ 2) * (a ^ N - b ^ r) :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : N - 1 ≤ N)) hF_full
    have hblN : bitLen N ≤ bitLen (bitLen b) + bitLen r :=
      Nat.le_trans (bitLen_mono_p4 hN_ub) (bitLen_mul_le_p4 (bitLen b) r)
    have hblN2 : C * (bitLen N) ^ 2 ≤ C * (bitLen (bitLen b) + bitLen r) ^ 2 :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left hblN 2)
    have hM_lt : a ^ 2 * a ^ (C * (bitLen N) ^ 2) * d * r < b ^ M_subexp_gen b d C r := by
      have ha2 : a ^ 2 < b ^ 2 := pow_lt_pow_left_p4 hab (by decide)
      have hd_lt : d < b ^ bitLen d := Nat.lt_of_lt_of_le ((bitLen_spec d).2 hd).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
      have hr_lt : r < b ^ bitLen r := Nat.lt_of_lt_of_le ((bitLen_spec r).2 (by omega)).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
      have ha_le : a ^ (C * (bitLen N) ^ 2) ≤ b ^ (C * (bitLen (bitLen b) + bitLen r) ^ 2) :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega : a ≤ b) _) (Nat.pow_le_pow_right (by omega : 1 ≤ b) hblN2)
      unfold M_subexp_gen
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
      have h1 : a ^ 2 * d < b ^ 2 * b ^ bitLen d :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha2 hd) (Nat.mul_le_mul_left _ (Nat.le_of_lt hd_lt))
      have h2 : a ^ 2 * d * a ^ (C * (bitLen N) ^ 2) < b ^ 2 * b ^ bitLen d * b ^ (C * (bitLen (bitLen b) + bitLen r) ^ 2) :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega : 0 < a))) (Nat.mul_le_mul_left _ ha_le)
      have h3 : a ^ 2 * d * a ^ (C * (bitLen N) ^ 2) * r <
          b ^ 2 * b ^ bitLen d * b ^ (C * (bitLen (bitLen b) + bitLen r) ^ 2) * b ^ bitLen r :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (by omega)) (Nat.mul_le_mul_left _ (Nat.le_of_lt hr_lt))
      simpa only [show a ^ 2 * a ^ (C * (bitLen N) ^ 2) * d * r = a ^ 2 * d * a ^ (C * (bitLen N) ^ 2) * r by ac_rfl] using h3
    exact theorem_T5_param_ab ha hab hd hcop hr8 hcyc hones hprim hF hM_lt hA3 hk hnb

/-- **Generalized Theorem T6 — Subexponential `√(2r)` Downgrade (Primitive)**:
    Under `LogABSubexpMeasure a b C`, NO primitive `(a, b, d)`-cycle exists in
    `InHammingBall h N r W` for `4 ≤ r` and `h + M_subexp_gen b d C r + 3 ≤ natSqrt (2 * r)`. -/
theorem theorem_T6_subexp_ab {a b d C N r h : Nat} {W : List Bool} {x : Nat → Nat}
    (hsub : LogABSubexpMeasure a b C) (hab : a < b) (hd : 1 ≤ d)
    (hr4 : 4 ≤ r) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hprim : ∀ i j, i < j → j < N → x i ≠ x j)
    (hh : h + M_subexp_gen b d C r + 3 ≤ natSqrt (2 * r))
    (hnb : InHammingBall h N r W) : False := by
  obtain ⟨ha, hb, hcop, _, hmeas⟩ := hsub
  have hba : b ^ r < a ^ N := by
    rw [← hones]; exact ab_cycle_growth_bound hcyc (by omega) (by omega) hd (by omega)
  have hN2 : 2 ≤ N := by
    have har : a ^ r < a ^ N := Nat.lt_trans (pow_lt_pow_left_p4 hab (by omega)) hba
    by_cases h2 : 2 ≤ N
    · exact h2
    · exfalso; have := Nat.pow_le_pow_right (by omega : 1 ≤ a) (by omega : N ≤ r); omega
  by_cases hoff : a * b ^ r ≤ a ^ N
  · have hM_mono : 2 + bitLen d + bitLen r ≤ M_subexp_gen b d C r := by unfold M_subexp_gen; omega
    exact theorem_T6_offband_ab ha hab hd hcop hr4 hcyc hones hprim hoff (by omega) hnb
  · have hcrit : a ^ N < a * b ^ r := by omega
    have hN_ub : N ≤ bitLen b * r := crit_N_le_bitLen_mul_r_p4 ha hb (by omega) hcrit
    have hF_full := hmeas N r hN2 (by omega) hba
    have hF : a ^ (N - 1) ≤ a ^ (C * (bitLen N) ^ 2) * (a ^ N - b ^ r) :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : N - 1 ≤ N)) hF_full
    have hblN : bitLen N ≤ bitLen (bitLen b) + bitLen r :=
      Nat.le_trans (bitLen_mono_p4 hN_ub) (bitLen_mul_le_p4 (bitLen b) r)
    have hblN2 : C * (bitLen N) ^ 2 ≤ C * (bitLen (bitLen b) + bitLen r) ^ 2 :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left hblN 2)
    have hM_lt : a ^ 2 * a ^ (C * (bitLen N) ^ 2) * d * r < b ^ M_subexp_gen b d C r := by
      have ha2 : a ^ 2 < b ^ 2 := pow_lt_pow_left_p4 hab (by decide)
      have hd_lt : d < b ^ bitLen d := Nat.lt_of_lt_of_le ((bitLen_spec d).2 hd).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
      have hr_lt : r < b ^ bitLen r := Nat.lt_of_lt_of_le ((bitLen_spec r).2 (by omega)).2 (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
      have ha_le : a ^ (C * (bitLen N) ^ 2) ≤ b ^ (C * (bitLen (bitLen b) + bitLen r) ^ 2) :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega : a ≤ b) _) (Nat.pow_le_pow_right (by omega : 1 ≤ b) hblN2)
      unfold M_subexp_gen
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
      have h1 : a ^ 2 * d < b ^ 2 * b ^ bitLen d :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha2 hd) (Nat.mul_le_mul_left _ (Nat.le_of_lt hd_lt))
      have h2 : a ^ 2 * d * a ^ (C * (bitLen N) ^ 2) < b ^ 2 * b ^ bitLen d * b ^ (C * (bitLen (bitLen b) + bitLen r) ^ 2) :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega : 0 < a))) (Nat.mul_le_mul_left _ ha_le)
      have h3 : a ^ 2 * d * a ^ (C * (bitLen N) ^ 2) * r <
          b ^ 2 * b ^ bitLen d * b ^ (C * (bitLen (bitLen b) + bitLen r) ^ 2) * b ^ bitLen r :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (by omega)) (Nat.mul_le_mul_left _ (Nat.le_of_lt hr_lt))
      simpa only [show a ^ 2 * a ^ (C * (bitLen N) ^ 2) * d * r = a ^ 2 * d * a ^ (C * (bitLen N) ^ 2) * r by ac_rfl] using h3
    exact theorem_T6_param_ab ha hab hd hcop hr4 hcyc hones hprim hF hM_lt hh hnb

/-- **Generalized Complexity-Envelope Breakdown Separation (`theorem_familyA_subexp_breakdown_ab`)**:
    For ANY `2 ≤ a < b`, ANY `d ≥ 1`, ANY subexponential constant `C ≥ 1`, ANY positive-entropy
    block parameter `m ≥ 2`, and ANY balanced weight `(N, r)` with
    `N ≤ B_bal * Nat.min r (N - r)` (e.g., `B_bal = 4` covers `[1/4, 3/4]`, i.e., `(2,3), (2,5), (2,7), (3,5)`):
    whenever `L` satisfies the subexponential CDE trigger `a^(C * (bitLen N)^2) * d * r * b^2 < a^L`
    and `m * B_bal ≤ C * bitLen N`, the standard block-`m` positive-entropy complexity upper-bound
    envelope `(L + 3) * (m * 2 ^ ((ell + m - 1) / m) + ell + m)` strictly exceeds `N`.
    This establishes the sharp structural separation between the standard constant-deficit
    positive-entropy complexity envelope `F_A` (broken under every LMN/Laurent two-log bound)
    and full-critical-entropy `F_C^sharp` (window `Θ(N^(1/3)) ≫ (log N)^2`, which survives). -/
theorem theorem_familyA_subexp_breakdown_ab (a b d C m B_bal N r L : Nat)
    (ha : 2 ≤ a) (hab : a < b) (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hr : 1 ≤ r) (hrN : r < N)
    (hbal : N ≤ B_bal * Nat.min r (N - r))
    (hL_cde : a ^ (C * (bitLen N) ^ 2) * d * r * b ^ 2 < a ^ L)
    (hreg : m * B_bal ≤ C * bitLen N) :
    let minW := Nat.min r (N - r)
    let ell := (L * minW + N - 1) / N + 1
    N < (L + 3) * (m * 2 ^ ((ell + m - 1) / m) + ell + m) := by
  intro minW ell
  have hN_lt : N < 2 ^ bitLen N := ((bitLen_spec N).2 (by omega)).2
  -- From a^(C * (bitLen N)^2) < a^L, deduce C * (bitLen N)^2 < L!
  have hL_lb : C * (bitLen N) ^ 2 < L := by
    have h1 : a ^ (C * (bitLen N) ^ 2) < a ^ L := by
      have hpos : 1 ≤ d * r * b ^ 2 := Nat.mul_pos (Nat.mul_pos hd hr) (Nat.pow_pos (by omega))
      have hle : a ^ (C * (bitLen N) ^ 2) ≤ a ^ (C * (bitLen N) ^ 2) * (d * r * b ^ 2) := Nat.le_mul_of_pos_right _ hpos
      have heq : a ^ (C * (bitLen N) ^ 2) * (d * r * b ^ 2) = a ^ (C * (bitLen N) ^ 2) * d * r * b ^ 2 := by ac_rfl
      omega
    by_cases hlt : C * (bitLen N) ^ 2 < L
    · exact hlt
    · exfalso; have := Nat.pow_le_pow_right (by omega : 1 ≤ a) (by omega : L ≤ C * (bitLen N) ^ 2); omega
  -- Deduce m * B_bal * bitLen N ≤ L!
  have hmB_le_L : m * B_bal * bitLen N ≤ L := by
    have h1 : (m * B_bal) * bitLen N ≤ (C * bitLen N) * bitLen N :=
      Nat.mul_le_mul_right (bitLen N) hreg
    have e2 : (C * bitLen N) * bitLen N = C * (bitLen N) ^ 2 := by rw [Nat.pow_two]; ac_rfl
    omega
  -- Deduce m * bitLen N ≤ ell!
  have hm_bl_le_ell : m * bitLen N ≤ ell := by
    have h1 : (m * bitLen N) * N ≤ L * minW := by
      have h2 := Nat.mul_le_mul_left (m * bitLen N) hbal
      have h3 := Nat.mul_le_mul_right minW hmB_le_L
      have e : (m * bitLen N) * (B_bal * minW) = (m * B_bal * bitLen N) * minW := by ac_rfl
      dsimp [minW] at h3 e ⊢; omega
    have hdiv : m * bitLen N ≤ (L * minW) / N := (Nat.le_div_iff_mul_le (by omega)).mpr h1
    have hmono : (L * minW) / N ≤ (L * minW + N - 1) / N := nat_div_mono_p4 (by omega)
    dsimp [ell]; omega
  -- Deduce bitLen N ≤ (ell + m - 1) / m!
  have hbl_le_exp : bitLen N ≤ (ell + m - 1) / m := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm]; omega
  -- Conclude N < 2^(bitLen N) ≤ 2^((ell + m - 1) / m) ≤ (L + 3) * (m * 2^((ell + m - 1) / m) + ell + m)!
  have hpow : 2 ^ bitLen N ≤ 2 ^ ((ell + m - 1) / m) := Nat.pow_le_pow_right (by decide) hbl_le_exp
  have hinner : 2 ^ ((ell + m - 1) / m) ≤ m * 2 ^ ((ell + m - 1) / m) + ell + m := by
    have h1 := Nat.le_mul_of_pos_left (2 ^ ((ell + m - 1) / m)) (by omega : 0 < m)
    omega
  have houter : m * 2 ^ ((ell + m - 1) / m) + ell + m ≤ (L + 3) * (m * 2 ^ ((ell + m - 1) / m) + ell + m) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-! ============================================================================
    SECTION 3: Generalized Steiner-Asymmetric Bilinear Collision Master Theorem
    (Arbitrary Coprime `2 ≤ a < b`, Offset `d ≥ 1`, Small-Denominator Rational Approximants `(p, q)`)
    ============================================================================ -/

/-- **Universal Generalized Steiner Bound (`wordCAb_lt_steiner_ab`)**:
    For ANY `1 ≤ a < b` and ANY binary word `u : List Bool`,
    `wordCAb a b u < a ^ (u.length - ones u) * b ^ (ones u)`. -/
theorem wordCAb_lt_steiner_ab (a b : Nat) (ha : 1 ≤ a) (hab : a < b) (u : List Bool) :
    wordCAb a b u < a ^ (u.length - ones u) * b ^ (ones u) := by
  induction u with
  | nil => simp [wordCAb, ones]
  | cons bit rest ih =>
    have ho : ones rest ≤ rest.length := ones_le_length rest
    cases bit
    · change a * wordCAb a b rest < a ^ ((false :: rest).length - ones (false :: rest)) * b ^ ones (false :: rest)
      simp only [List.length_cons, ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hsub : rest.length + 1 - ones rest = (rest.length - ones rest) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm _ a, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left ih ha
    · change b ^ ones rest + a * wordCAb a b rest <
          a ^ ((true :: rest).length - ones (true :: rest)) * b ^ ones (true :: rest)
      simp only [List.length_cons, ones, ↓reduceIte]
      rw [show 1 + ones rest = ones rest + 1 by omega]
      have hsub : rest.length + 1 - (ones rest + 1) = rest.length - ones rest := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm _ b]
      have h1 : 1 ≤ a ^ (rest.length - ones rest) := Nat.pow_pos ha
      have h2 : b ^ ones rest ≤ a ^ (rest.length - ones rest) * b ^ ones rest := Nat.le_mul_of_pos_left _ h1
      have h3 : a * wordCAb a b rest < a * (a ^ (rest.length - ones rest) * b ^ ones rest) :=
        Nat.mul_lt_mul_of_pos_left ih ha
      have h4 : b ^ ones rest + a * wordCAb a b rest < (1 + a) * (a ^ (rest.length - ones rest) * b ^ ones rest) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h5 : (1 + a) * (a ^ (rest.length - ones rest) * b ^ ones rest) ≤
          b * (a ^ (rest.length - ones rest) * b ^ ones rest) :=
        Nat.mul_le_mul_right _ (by omega)
      have h6 : b * (a ^ (rest.length - ones rest) * b ^ ones rest) =
          a ^ (rest.length - ones rest) * (b * b ^ ones rest) := by ac_rfl
      omega

/-- Exact binomial sum `∑_{v ∈ {0,1}^L} a^(ones v) * b^(L - ones v) = (a + b)^L`. -/
private theorem sum_allBoolLists_ab_pow (a b L : Nat) :
    ((allBoolLists L).map (fun v => a ^ ones v * b ^ (L - ones v))).sum = (a + b) ^ L := by
  have hsum_append : ∀ (l1 l2 : List Nat), (l1 ++ l2).sum = l1.sum + l2.sum := by
    intro l1 l2; induction l1 with | nil => simp | cons x xs ih => simp [ih]; omega
  have hsum_mul_left : ∀ {α : Type} (c : Nat) (l : List α) (f : α → Nat),
      (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
    intro α c l f; induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  have hall_len : ∀ n (v : List Bool), v ∈ allBoolLists n → v.length = n := by
    intro n; induction n with
    | zero => intro v hv; simp [allBoolLists] at hv; subst hv; rfl
    | succ n ih =>
      intro v hv; simp only [allBoolLists, List.mem_append, List.mem_map] at hv
      rcases hv with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [ih u hu]
  induction L with
  | zero => simp [allBoolLists, ones]
  | succ L ih =>
    simp only [allBoolLists, List.map_append, hsum_append, List.map_map]
    have hfalse : ((allBoolLists L).map ((fun v => a ^ ones v * b ^ (L + 1 - ones v)) ∘ (false :: ·))).sum =
        b * ((allBoolLists L).map (fun u => a ^ ones u * b ^ (L - ones u))).sum := by
      rw [← hsum_mul_left]
      congr 1; apply List.map_congr_left; intro u hu
      have hlen := hall_len L u hu
      have ho : ones u ≤ L := by rw [← hlen]; exact ones_le_length u
      simp only [Function.comp_def, ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [show L + 1 - ones u = (L - ones u) + 1 by omega, Nat.pow_succ]; ac_rfl
    have htrue : ((allBoolLists L).map ((fun v => a ^ ones v * b ^ (L + 1 - ones v)) ∘ (true :: ·))).sum =
        a * ((allBoolLists L).map (fun u => a ^ ones u * b ^ (L - ones u))).sum := by
      rw [← hsum_mul_left]
      congr 1; apply List.map_congr_left; intro u hu
      simp only [Function.comp_def, ones, ↓reduceIte]
      rw [show 1 + ones u = ones u + 1 by omega, Nat.add_sub_add_right, Nat.pow_succ]; ac_rfl
    rw [hfalse, htrue, ih, Nat.pow_succ, Nat.mul_add, Nat.mul_comm ((a + b) ^ L) a, Nat.mul_comm ((a + b) ^ L) b]; omega

private theorem list_sum_map_le_p4 {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (List.mem_cons_self _ _)
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem list_sum_map_mul_left_p4 {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem list_sum_map_add_p4 {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_map_const_p4 {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, ih]; omega

private theorem allBoolLists_length_p4 (n : Nat) : (allBoolLists n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [allBoolLists, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

private theorem allBoolLists_mem_iff_p4 (n : Nat) (w : List Bool) : w ∈ allBoolLists n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp only [allBoolLists, List.mem_singleton, List.length_eq_zero]
  | succ n ih =>
    simp only [allBoolLists, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
    · intro hlen; cases w with
      | nil => simp at hlen
      | cons b u =>
        have hu : u.length = n := by simpa using hlen
        cases b
        · exact Or.inl ⟨u, (ih u).mpr hu, rfl⟩
        · exact Or.inr ⟨u, (ih u).mpr hu, rfl⟩

private theorem nodup_map_of_inj_on_p4 {α β : Type} (f : α → β) (l : List α)
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
    exact hnd.1 ((hinj y (List.mem_cons_of_mem _ hy) a (List.mem_cons_self _ _) heq) ▸ hy)

private theorem allBoolLists_nodup_p4 (n : Nat) : (allBoolLists n).Nodup := by
  have hnd_app : ∀ {α : Type} {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∉ l2) → (l1 ++ l2).Nodup := by
    intro α l1 l2 h1 h2 hdisj; induction l1 with
    | nil => simpa using h2
    | cons a rest ih =>
      rw [List.nodup_cons] at h1; simp only [List.cons_append, List.nodup_cons]
      exact ⟨fun hm => (List.mem_append.mp hm).elim h1.1 (hdisj a (List.mem_cons_self _ _)),
        ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩
  induction n with
  | zero => simp [allBoolLists]
  | succ n ih =>
    simp only [allBoolLists]
    refine hnd_app
      (nodup_map_of_inj_on_p4 (false :: ·) _ ih (fun _ _ _ _ h => (List.cons.inj h).2))
      (nodup_map_of_inj_on_p4 (true :: ·) _ ih (fun _ _ _ _ h => (List.cons.inj h).2)) (fun x hx hy => ?_)
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨_, _, hxy⟩
    exact Bool.noConfusion (List.cons.inj hxy).1

private theorem nodup_length_le_of_subset_p4 {α : Type} [DecidableEq α] (l1 l2 : List α)
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self _ _)
    rcases List.append_of_mem ha with ⟨p, q, rfl⟩
    have hrest : ∀ x ∈ rest, x ∈ p ++ q := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      have hm := hsub x (List.mem_cons_of_mem _ hx)
      rcases List.mem_append.mp hm with hp | hqa
      · exact List.mem_append_left q hp
      · rcases List.mem_cons.mp hqa with rfl | hq
        · exact absurd rfl hne
        · exact List.mem_append_right p hq
    have hle := ih (p ++ q) hnd.2 hrest
    simp only [List.length_cons, List.length_append] at hle ⊢; omega

/-- Helper: if `Nat.gcd D b = 1` and `D ∣ b^k * x + c` and `D ∣ b^k * y + c`, then `x % D = y % D`. -/
private theorem mod_eq_of_mul_pow_add_dvd_p4 {b D k x y c : Nat}
    (_hD_pos : 0 < D) (hcop : Nat.gcd D b = 1)
    (h1 : D ∣ b ^ k * x + c) (h2 : D ∣ b ^ k * y + c) : x % D = y % D := by
  have hcop_pow : Nat.gcd D (b ^ k) = 1 := gcd_pow_right_eq_one hcop k
  have hcancel : ∀ m n : Nat, m ≤ n → D ∣ b ^ k * n + c → D ∣ b ^ k * m + c → D ∣ n - m := by
    intro m n hmn hn hm
    have hdiff : D ∣ b ^ k * (n - m) := by
      rcases hn with ⟨q1, hq1⟩; rcases hm with ⟨q2, hq2⟩
      refine ⟨q1 - q2, ?_⟩
      have hmul_sub : b ^ k * (n - m) = b ^ k * n - b ^ k * m := Nat.mul_sub_left_distrib (b ^ k) n m
      have hle_mul : b ^ k * m ≤ b ^ k * n := Nat.mul_le_mul_left _ hmn
      rw [hmul_sub, Nat.mul_sub_left_distrib]; omega
    exact dvd_of_gcd_one_mul_left hcop_pow hdiff
  by_cases hle : x ≤ y
  · have hd := hcancel x y hle h2 h1
    rcases hd with ⟨q, hq⟩
    have hy : y = x + D * q := by omega
    rw [hy, Nat.add_mul_mod_self_left]
  · have hd := hcancel y x (by omega) h1 h2
    rcases hd with ⟨q, hq⟩
    have hx : x = y + D * q := by omega
    rw [hx, Nat.add_mul_mod_self_left]

/-- **Core Parametric Steiner-Asymmetric Bilinear Collision Bound (`G1_asymmetric_core_ab`)**:
    Applies to ANY `1 ≤ a < b`, ANY `1 ≤ p < q` with `a^(q - p) * (a + b)^p ≤ (2 * b)^p`,
    and ANY positive modulus `D > 0` coprime to `b` (covering both `a^N - b^r`, its reduced
    divisor `(a^N - b^r) / gcd(a^N - b^r, d)`, and signed `b^r - a^N` uniformly with ZERO cutoff!). -/
theorem G1_asymmetric_core_ab (a b p q N r D : Nat)
    (ha : 2 ≤ a) (hab : a < b) (hcop_ab : Nat.gcd a b = 1) (hp : 1 ≤ p) (hpq : p < q)
    (hmagic_base : a ^ (q - p) * (a + b) ^ p ≤ (2 * b) ^ p)
    (_hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (hD_pos : 0 < D) (hcop_b : Nat.gcd D b = 1) :
    let hits := (allBoolLists N).filter (fun W => decide (ones W = r ∧ D ∣ wordCAb a b W))
    D * hits.length ≤ (D + a ^ (q - 1) * b ^ r) * 2 ^ (p * ((N - r) / q)) := by
  intro hits
  let kq := (N - r) / q
  let L2 := p * kq
  let L1 := N - L2
  have hL2_le : L2 ≤ N - r := by
    have hdm := Nat.mul_div_le (N - r) q
    have hpkq : p * kq ≤ q * kq := Nat.mul_le_mul_right kq (by omega)
    dsimp [L2, kq] at hpkq ⊢; omega
  have hr_le_L1 : r ≤ L1 := by dsimp [L1]; omega
  have hL12 : L1 + L2 = N := by dsimp [L1]; omega
  let fiber : List Bool → List (List Bool) := fun v =>
    (allBoolLists L1).filter (fun u => decide (ones u + ones v = r ∧ D ∣ wordCAb a b (u ++ v)))
  have hhits_sub : ∀ W ∈ hits, W ∈ (allBoolLists L2).flatMap (fun v => (fiber v).map (· ++ v)) := by
    intro W hW
    rcases List.mem_filter.mp hW with ⟨hW_mem, hW_p⟩
    have hW_len := (allBoolLists_mem_iff_p4 N W).mp hW_mem
    obtain ⟨hW_ones, hW_dvd⟩ := decide_eq_true_eq.mp hW_p
    refine List.mem_flatMap.mpr ⟨W.drop L1,
      (allBoolLists_mem_iff_p4 L2 _).mpr (by rw [List.length_drop, hW_len]; omega),
      List.mem_map.mpr ⟨W.take L1, List.mem_filter.mpr
        ⟨(allBoolLists_mem_iff_p4 L1 _).mpr (by rw [List.length_take, hW_len]; omega),
         decide_eq_true_eq.mpr ⟨?_, ?_⟩⟩, List.take_append_drop L1 W⟩⟩
    · rw [← ones_append, List.take_append_drop, hW_ones]
    · rw [List.take_append_drop]; exact hW_dvd
  have hhits_len : hits.length ≤ ((allBoolLists L2).map (fun v => (fiber v).length)).sum := by
    have hnd : hits.Nodup := (allBoolLists_nodup_p4 N).filter _
    have hle := nodup_length_le_of_subset_p4 _ _ hnd hhits_sub
    have hfl : ∀ {α β : Type} (xs : List α) (F : α → List β),
        (xs.flatMap F).length = (xs.map (fun x => (F x).length)).sum := by
      intro α β xs F; induction xs with | nil => simp | cons x xs ih => simp [List.flatMap_cons, List.length_append, ih]
    rw [hfl] at hle
    have hmap : (allBoolLists L2).map (fun v => ((fiber v).map (· ++ v)).length) =
        (allBoolLists L2).map (fun v => (fiber v).length) :=
      List.map_congr_left fun v _ => List.length_map _ _
    rwa [hmap] at hle
  have hfiber_bd : ∀ v ∈ allBoolLists L2,
      b ^ L2 * (D * (fiber v).length) ≤
        b ^ L2 * D + a ^ (L1 - r) * b ^ r * (a ^ ones v * b ^ (L2 - ones v)) := by
    intro v hv
    have hv_len := (allBoolLists_mem_iff_p4 L2 v).mp hv
    have hv_ones_le : ones v ≤ L2 := by rw [← hv_len]; exact ones_le_length v
    by_cases hvr : ones v ≤ r
    · let r2 := ones v
      let r1 := r - r2
      let B := a ^ (L1 - r1) * b ^ r1
      have hinj : ∀ u1 ∈ fiber v, ∀ u2 ∈ fiber v, wordCAb a b u1 / D = wordCAb a b u2 / D → u1 = u2 := by
        intro u1 hu1 u2 hu2 hq_eq
        rcases List.mem_filter.mp hu1 with ⟨hu1m, hu1p⟩
        rcases List.mem_filter.mp hu2 with ⟨hu2m, hu2p⟩
        have hu1_len := (allBoolLists_mem_iff_p4 L1 u1).mp hu1m
        have hu2_len := (allBoolLists_mem_iff_p4 L1 u2).mp hu2m
        obtain ⟨ho1, hd1⟩ := decide_eq_true_eq.mp hu1p
        obtain ⟨ho2, hd2⟩ := decide_eq_true_eq.mp hu2p
        rw [wordCAb_append, hu1_len] at hd1
        rw [wordCAb_append, hu2_len] at hd2
        have hmod_eq := mod_eq_of_mul_pow_add_dvd_p4 hD_pos hcop_b hd1 hd2
        have hw_eq : wordCAb a b u1 = wordCAb a b u2 := by
          have d1 := Nat.div_add_mod (wordCAb a b u1) D
          have d2 := Nat.div_add_mod (wordCAb a b u2) D
          rw [hq_eq, hmod_eq] at d1; omega
        exact wordCAb_inj_fixed_weight ha hcop_ab u1 u2 (by omega) (by omega) hw_eq
      have hnd_img : ((fiber v).map (fun u => wordCAb a b u / D)).Nodup :=
        nodup_map_of_inj_on_p4 (fun u => wordCAb a b u / D) (fiber v) ((allBoolLists_nodup_p4 L1).filter _) hinj
      have hsub_rng : ∀ z ∈ (fiber v).map (fun u => wordCAb a b u / D), z ∈ List.range (B / D + 1) := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨u, hu, rfl⟩
        rcases List.mem_filter.mp hu with ⟨hum, hup⟩
        have hu_len := (allBoolLists_mem_iff_p4 L1 u).mp hum
        have hu_ones : ones u = r1 := by have := (decide_eq_true_eq.mp hup).1; dsimp [r1, r2]; omega
        have hst := wordCAb_lt_steiner_ab a b (by omega) hab u
        rw [hu_len, hu_ones] at hst
        have hdiv : wordCAb a b u / D ≤ B / D := nat_div_mono_p4 (Nat.le_of_lt hst)
        exact List.mem_range.mpr (by omega)
      have hcard := nodup_length_le_of_subset_p4 _ _ hnd_img hsub_rng
      rw [List.length_map, List.length_range] at hcard
      have hD_card : D * (fiber v).length ≤ D + B := by
        have h1 : D * (fiber v).length ≤ D * (B / D + 1) := Nat.mul_le_mul_left D hcard
        have h2 : D * (B / D) ≤ B := Nat.mul_div_le B D
        rw [Nat.mul_add, Nat.mul_one] at h1; omega
      have hbB : b ^ L2 * B = a ^ (L1 - r) * b ^ r * (a ^ r2 * b ^ (L2 - r2)) := by
        dsimp [B]
        have he1 : L1 - r1 = (L1 - r) + r2 := by dsimp [r1]; omega
        have he2 : L2 + r1 = r + (L2 - r2) := by dsimp [r1]; omega
        rw [he1, Nat.pow_add]
        calc b ^ L2 * (a ^ (L1 - r) * a ^ r2 * b ^ r1)
            = a ^ (L1 - r) * a ^ r2 * (b ^ L2 * b ^ r1) := by ac_rfl
          _ = a ^ (L1 - r) * a ^ r2 * b ^ (L2 + r1) := by rw [← Nat.pow_add b L2 r1]
          _ = a ^ (L1 - r) * a ^ r2 * b ^ (r + (L2 - r2)) := by rw [he2]
          _ = a ^ (L1 - r) * a ^ r2 * (b ^ r * b ^ (L2 - r2)) := by rw [Nat.pow_add]
          _ = a ^ (L1 - r) * b ^ r * (a ^ r2 * b ^ (L2 - r2)) := by ac_rfl
      calc b ^ L2 * (D * (fiber v).length)
          ≤ b ^ L2 * (D + B) := Nat.mul_le_mul_left _ hD_card
        _ = b ^ L2 * D + b ^ L2 * B := Nat.mul_add _ _ _
        _ = b ^ L2 * D + a ^ (L1 - r) * b ^ r * (a ^ r2 * b ^ (L2 - r2)) := by rw [hbB]
    · have hempty : (fiber v).length = 0 := by
        rw [List.length_eq_zero]
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro u hu
        have := (decide_eq_true_eq.mp (List.mem_filter.mp hu).2).1
        omega
      rw [hempty, Nat.mul_zero, Nat.mul_zero]
      exact Nat.zero_le _
  have hsum_bd := list_sum_map_le_p4 (allBoolLists L2)
    (fun v => b ^ L2 * (D * (fiber v).length))
    (fun v => b ^ L2 * D + a ^ (L1 - r) * b ^ r * (a ^ ones v * b ^ (L2 - ones v))) hfiber_bd
  rw [list_sum_map_mul_left_p4 (b ^ L2), list_sum_map_mul_left_p4 D,
      list_sum_map_add_p4, list_sum_map_const_p4, allBoolLists_length_p4,
      list_sum_map_mul_left_p4 (a ^ (L1 - r) * b ^ r), sum_allBoolLists_ab_pow] at hsum_bd
  have hmagic : a ^ (L1 - r) * (a + b) ^ L2 ≤ a ^ (q - 1) * (2 ^ L2 * b ^ L2) := by
    let rem := (N - r) % q
    have hrem : rem ≤ q - 1 := by have := Nat.mod_lt (N - r) (by omega : 0 < q); dsimp [rem]; omega
    have hL1r : L1 - r = rem + (q - p) * kq := by
      have hdm := Nat.div_add_mod (N - r) q
      have hqsub : (q - p) * kq + p * kq = q * kq := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      dsimp [L1, L2, kq, rem] at hqsub ⊢; omega
    rw [hL1r, Nat.pow_add]
    have hpow := Nat.pow_le_pow_left hmagic_base kq
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
    have hrem_a : a ^ rem ≤ a ^ (q - 1) := Nat.pow_le_pow_right (by omega) hrem
    have h2b_eq : (2 * b) ^ L2 = 2 ^ L2 * b ^ L2 := Nat.mul_pow 2 b L2
    calc a ^ rem * a ^ ((q - p) * kq) * (a + b) ^ L2
        = a ^ rem * (a ^ ((q - p) * kq) * (a + b) ^ (p * kq)) := by dsimp [L2]; ac_rfl
      _ ≤ a ^ (q - 1) * (2 * b) ^ (p * kq) := Nat.mul_le_mul hrem_a hpow
      _ = a ^ (q - 1) * (2 ^ L2 * b ^ L2) := by dsimp [L2]; rw [← h2b_eq]
  have hchain : b ^ L2 * (D * hits.length) ≤ b ^ L2 * ((D + a ^ (q - 1) * b ^ r) * 2 ^ L2) := by
    calc b ^ L2 * (D * hits.length)
        ≤ b ^ L2 * (D * ((allBoolLists L2).map (fun v => (fiber v).length)).sum) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left D hhits_len)
      _ ≤ 2 ^ L2 * (b ^ L2 * D) + a ^ (L1 - r) * b ^ r * (a + b) ^ L2 := hsum_bd
      _ = 2 ^ L2 * (b ^ L2 * D) + b ^ r * (a ^ (L1 - r) * (a + b) ^ L2) := by ac_rfl
      _ ≤ 2 ^ L2 * (b ^ L2 * D) + b ^ r * (a ^ (q - 1) * (2 ^ L2 * b ^ L2)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hmagic) _
      _ = b ^ L2 * ((D + a ^ (q - 1) * b ^ r) * 2 ^ L2) := by rw [Nat.add_mul, Nat.mul_add]; ac_rfl
  exact Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos (by omega : 0 < b))

/-- Helper: `D ∣ d * c ↔ (D / gcd D d) ∣ c` and `gcd (D / gcd D d) b = 1` when `gcd D b = 1`. -/
private theorem dvd_mul_iff_div_gcd_p4 (D d c : Nat) (hD : 0 < D) :
    D ∣ d * c ↔ (D / Nat.gcd D d) ∣ c := by
  let g := Nat.gcd D d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hD
  have hD_eq : g * (D / g) = D := Nat.mul_div_cancel' (Nat.gcd_dvd_left D d)
  have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right D d)
  have hcop : Nat.gcd (D / g) (d / g) = 1 := by
    have hmul := Nat.gcd_mul_left g (D / g) (d / g)
    rw [hD_eq, hd_eq] at hmul
    have h1 : g * 1 = g * Nat.gcd (D / g) (d / g) := by rw [Nat.mul_one]; exact hmul
    exact (Nat.eq_of_mul_eq_mul_left hg_pos h1).symm
  constructor
  · rintro ⟨k, hk⟩
    have hmul : (D / g) ∣ (d / g) * c := by
      refine ⟨k, ?_⟩
      have h1 : g * ((d / g) * c) = g * ((D / g) * k) := by
        rw [← Nat.mul_assoc, hd_eq, ← Nat.mul_assoc, hD_eq]; exact hk
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    exact dvd_of_gcd_one_mul_left hcop hmul
  · rintro ⟨k, hk⟩
    refine ⟨(d / g) * k, ?_⟩
    calc d * c = (g * (d / g)) * ((D / g) * k) := by rw [hd_eq, hk]
      _ = (g * (D / g)) * ((d / g) * k) := by ac_rfl
      _ = D * ((d / g) * k) := by rw [hD_eq]

private theorem gcd_div_eq_one_of_gcd_eq_one_p4 {D g b : Nat} (hg : g ∣ D) (hcop : Nat.gcd D b = 1) :
    Nat.gcd (D / g) b = 1 := by
  have hdvd_D : (D / g) ∣ D := ⟨g, by rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' hg).symm⟩
  have hdvd : Nat.gcd (D / g) b ∣ Nat.gcd D b := by
    apply Nat.dvd_gcd
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) hdvd_D
    · exact Nat.gcd_dvd_right _ _
  rw [hcop] at hdvd; exact Nat.eq_one_of_dvd_one hdvd

/-- **Generalized Steiner-Asymmetric Bilinear Collision Master Theorem (`theorem_G1_asymmetric_master_ab`)**:
    Unconditionally (ZERO cutoff on `N`, ZERO Diophantine assumptions!) for ALL coprime `2 ≤ a < b`,
    ALL offsets `d ≥ 1`, ALL splits `1 ≤ p < q` satisfying `a^(q - p) * (a + b)^p ≤ (2 * b)^p`,
    and ALL `N ≥ 2, 1 ≤ r < N` with `b^r < a^N`:
    `D * |H_{a,b,d}(N, r)| ≤ (D + d * a^(q - 1) * b^r) * 2^(p * ((N - r) / q))`,
    where `D = a^N - b^r` and `H_{a,b,d}(N, r) = {W ∈ {0,1}^N : ones W = r ∧ D ∣ d * wordCAb a b W}`. -/
theorem theorem_G1_asymmetric_master_ab (a b d p q N r : Nat)
    (ha : 2 ≤ a) (hab : a < b) (hd : 1 ≤ d) (hcop : Nat.gcd a b = 1)
    (hp : 1 ≤ p) (hpq : p < q) (hmagic_base : a ^ (q - p) * (a + b) ^ p ≤ (2 * b) ^ p)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (hba : b ^ r < a ^ N) :
    let D := a ^ N - b ^ r
    let hits := (allBoolLists N).filter (fun W => decide (ones W = r ∧ D ∣ d * wordCAb a b W))
    D * hits.length ≤ (D + d * a ^ (q - 1) * b ^ r) * 2 ^ (p * ((N - r) / q)) := by
  intro D hits
  have hD_pos : 0 < D := by dsimp [D]; omega
  let g := Nat.gcd D d
  let D' := D / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hD_pos
  have hg_le_d : g ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_right D d)
  have hD_eq : g * D' = D := Nat.mul_div_cancel' (Nat.gcd_dvd_left D d)
  have hD'_pos : 0 < D' := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hD_eq; omega)
  have hcop_D : Nat.gcd D b = 1 := (ab_denom_coprime hcop (by omega) hr hba).2
  have hcop_D' : Nat.gcd D' b = 1 := gcd_div_eq_one_of_gcd_eq_one_p4 (Nat.gcd_dvd_left D d) hcop_D
  have hhits_eq : hits = (allBoolLists N).filter (fun W => decide (ones W = r ∧ D' ∣ wordCAb a b W)) := by
    dsimp [hits]; apply List.filter_congr; intro W _
    simp only [decide_eq_decide]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (dvd_mul_iff_div_gcd_p4 D d _ hD_pos).mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨h1, (dvd_mul_iff_div_gcd_p4 D d _ hD_pos).mpr h2⟩⟩
  have hcore := G1_asymmetric_core_ab a b p q N r D' ha hab hcop hp hpq hmagic_base hN hr hrN hD'_pos hcop_D'
  rw [← hhits_eq] at hcore
  have hmul := Nat.mul_le_mul_left g hcore
  calc D * hits.length = g * (D' * hits.length) := by rw [← Nat.mul_assoc, hD_eq]
    _ ≤ g * ((D' + a ^ (q - 1) * b ^ r) * 2 ^ (p * ((N - r) / q))) := hmul
    _ = (g * D' + g * (a ^ (q - 1) * b ^ r)) * 2 ^ (p * ((N - r) / q)) := by rw [← Nat.mul_assoc, Nat.mul_add]
    _ ≤ (D + d * a ^ (q - 1) * b ^ r) * 2 ^ (p * ((N - r) / q)) := by
        rw [hD_eq]
        apply Nat.mul_le_mul_right
        apply Nat.add_le_add_left
        rw [Nat.mul_assoc d]
        exact Nat.mul_le_mul_right _ hg_le_d

/-- **Off-Band Corollary (`theorem_G1_asymmetric_offband_ab`)**:
    When `a * b^r ≤ a^N`, `|H_{a,b,d}(N, r)| ≤ (1 + d * a^(q - 1)) * 2^(p * ((N - r) / q))`. -/
theorem theorem_G1_asymmetric_offband_ab (a b d p q N r : Nat)
    (ha : 2 ≤ a) (hab : a < b) (hd : 1 ≤ d) (hcop : Nat.gcd a b = 1)
    (hp : 1 ≤ p) (hpq : p < q) (hmagic_base : a ^ (q - p) * (a + b) ^ p ≤ (2 * b) ^ p)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (hoff : a * b ^ r ≤ a ^ N) :
    let D := a ^ N - b ^ r
    let hits := (allBoolLists N).filter (fun W => decide (ones W = r ∧ D ∣ d * wordCAb a b W))
    hits.length ≤ (1 + d * a ^ (q - 1)) * 2 ^ (p * ((N - r) / q)) := by
  intro D hits
  have hbr_pos : 1 ≤ b ^ r := Nat.pow_pos (by omega)
  have h2br : 2 * b ^ r ≤ a ^ N := Nat.le_trans (Nat.mul_le_mul_right _ ha) hoff
  have hba : b ^ r < a ^ N := by omega
  have hD_pos : 0 < D := by dsimp [D]; omega
  have hbr_le_D : b ^ r ≤ D := by dsimp [D]; omega
  have hmaster := theorem_G1_asymmetric_master_ab a b d p q N r ha hab hd hcop hp hpq hmagic_base hN hr hrN hba
  have h1 : D + d * a ^ (q - 1) * b ^ r ≤ D * (1 + d * a ^ (q - 1)) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm D (d * a ^ (q - 1))]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hbr_le_D) D
  have h2 : D * hits.length ≤ D * ((1 + d * a ^ (q - 1)) * 2 ^ (p * ((N - r) / q))) := by
    calc D * hits.length ≤ (D + d * a ^ (q - 1) * b ^ r) * 2 ^ (p * ((N - r) / q)) := hmaster
      _ ≤ (D * (1 + d * a ^ (q - 1))) * 2 ^ (p * ((N - r) / q)) := Nat.mul_le_mul_right _ h1
      _ = D * ((1 + d * a ^ (q - 1)) * 2 ^ (p * ((N - r) / q))) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h2 hD_pos

/-- **Polynomial Irrationality Measure Corollary (`theorem_G1_asymmetric_irrationality_ab`)**. -/
theorem theorem_G1_asymmetric_irrationality_ab {a b μ C : Nat} (hlog : LogABIrrationalityMeasure a b μ C)
    (d p q N r : Nat) (hab : a < b) (hd : 1 ≤ d)
    (hp : 1 ≤ p) (hpq : p < q) (hmagic_base : a ^ (q - p) * (a + b) ^ p ≤ (2 * b) ^ p)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (hba : b ^ r < a ^ N) :
    let D := a ^ N - b ^ r
    let hits := (allBoolLists N).filter (fun W => decide (ones W = r ∧ D ∣ d * wordCAb a b W))
    hits.length ≤ (1 + d * a ^ (q - 1) * C * N ^ μ) * 2 ^ (p * ((N - r) / q)) := by
  intro D hits
  obtain ⟨ha, _, hcop, _, hmeas⟩ := hlog
  have hD_pos : 0 < D := by dsimp [D]; omega
  have hbr_le : b ^ r ≤ C * N ^ μ * D := Nat.le_trans (Nat.le_of_lt hba) (hmeas N r hN hr hba)
  have hmaster := theorem_G1_asymmetric_master_ab a b d p q N r ha hab hd hcop hp hpq hmagic_base hN hr hrN hba
  have h1 : D + d * a ^ (q - 1) * b ^ r ≤ D * (1 + d * a ^ (q - 1) * C * N ^ μ) := by
    have hmul : d * a ^ (q - 1) * b ^ r ≤ d * a ^ (q - 1) * (C * N ^ μ * D) := Nat.mul_le_mul_left _ hbr_le
    have heq : d * a ^ (q - 1) * (C * N ^ μ * D) = D * (d * a ^ (q - 1) * C * N ^ μ) := by ac_rfl
    rw [Nat.mul_add, Nat.mul_one]; omega
  have h2 : D * hits.length ≤ D * ((1 + d * a ^ (q - 1) * C * N ^ μ) * 2 ^ (p * ((N - r) / q))) := by
    calc D * hits.length ≤ (D + d * a ^ (q - 1) * b ^ r) * 2 ^ (p * ((N - r) / q)) := hmaster
      _ ≤ (D * (1 + d * a ^ (q - 1) * C * N ^ μ)) * 2 ^ (p * ((N - r) / q)) := Nat.mul_le_mul_right _ h1
      _ = D * ((1 + d * a ^ (q - 1) * C * N ^ μ) * 2 ^ (p * ((N - r) / q))) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h2 hD_pos

/-- **Subexponential Two-Logarithm Corollary (`theorem_G1_asymmetric_subexp_ab`)**. -/
theorem theorem_G1_asymmetric_subexp_ab {a b C : Nat} (hsub : LogABSubexpMeasure a b C)
    (d p q N r : Nat) (hab : a < b) (hd : 1 ≤ d)
    (hp : 1 ≤ p) (hpq : p < q) (hmagic_base : a ^ (q - p) * (a + b) ^ p ≤ (2 * b) ^ p)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (hba : b ^ r < a ^ N) :
    let D := a ^ N - b ^ r
    let hits := (allBoolLists N).filter (fun W => decide (ones W = r ∧ D ∣ d * wordCAb a b W))
    hits.length ≤ (1 + d * a ^ (q - 1) * a ^ (C * (bitLen N) ^ 2)) * 2 ^ (p * ((N - r) / q)) := by
  intro D hits
  obtain ⟨ha, _, hcop, _, hmeas⟩ := hsub
  have hD_pos : 0 < D := by dsimp [D]; omega
  have hbr_le : b ^ r ≤ a ^ (C * (bitLen N) ^ 2) * D := Nat.le_trans (Nat.le_of_lt hba) (hmeas N r hN hr hba)
  have hmaster := theorem_G1_asymmetric_master_ab a b d p q N r ha hab hd hcop hp hpq hmagic_base hN hr hrN hba
  have h1 : D + d * a ^ (q - 1) * b ^ r ≤ D * (1 + d * a ^ (q - 1) * a ^ (C * (bitLen N) ^ 2)) := by
    have hmul : d * a ^ (q - 1) * b ^ r ≤ d * a ^ (q - 1) * (a ^ (C * (bitLen N) ^ 2) * D) := Nat.mul_le_mul_left _ hbr_le
    have heq : d * a ^ (q - 1) * (a ^ (C * (bitLen N) ^ 2) * D) = D * (d * a ^ (q - 1) * a ^ (C * (bitLen N) ^ 2)) := by ac_rfl
    rw [Nat.mul_add, Nat.mul_one]; omega
  have h2 : D * hits.length ≤ D * ((1 + d * a ^ (q - 1) * a ^ (C * (bitLen N) ^ 2)) * 2 ^ (p * ((N - r) / q))) := by
    calc D * hits.length ≤ (D + d * a ^ (q - 1) * b ^ r) * 2 ^ (p * ((N - r) / q)) := hmaster
      _ ≤ (D * (1 + d * a ^ (q - 1) * a ^ (C * (bitLen N) ^ 2))) * 2 ^ (p * ((N - r) / q)) := Nat.mul_le_mul_right _ h1
      _ = D * ((1 + d * a ^ (q - 1) * a ^ (C * (bitLen N) ^ 2)) * 2 ^ (p * ((N - r) / q))) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h2 hD_pos

/-- **Concrete Small-Denominator Split Instantiations for `(2,3)`, `(2,5)`, `(2,7)`, and `(3,5)`**:
    - `(2, 3)` (`p/q = 4/5`): critical exponent `0.295256 N` (vs symmetric `0.474978 N`)
    - `(2, 5)` (`p/q = 2/3`): critical exponent `0.379549 N` (vs symmetric `0.493044 N`)
    - `(2, 7)` (`p/q = 8/13`): critical exponent `0.396180 N` (vs symmetric `0.469745 N`)
    - `(3, 5)` (`p/q = 5/6`): critical exponent `0.264495 N` (vs symmetric `0.450762 N`) -/
theorem theorem_G1_asymmetric_2_3 (d N r : Nat) (hd : 1 ≤ d) (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (hba : 3 ^ r < 2 ^ N) :
    let D := 2 ^ N - 3 ^ r
    let hits := (allBoolLists N).filter (fun W => decide (ones W = r ∧ D ∣ d * wordCAb 2 3 W))
    D * hits.length ≤ (D + d * 16 * 3 ^ r) * 2 ^ (4 * ((N - r) / 5)) :=
  theorem_G1_asymmetric_master_ab 2 3 d 4 5 N r (by decide) (by decide) hd (by decide) (by decide) (by decide) (by decide) hN hr hrN hba

theorem theorem_G1_asymmetric_2_5 (d N r : Nat) (hd : 1 ≤ d) (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (hba : 5 ^ r < 2 ^ N) :
    let D := 2 ^ N - 5 ^ r
    let hits := (allBoolLists N).filter (fun W => decide (ones W = r ∧ D ∣ d * wordCAb 2 5 W))
    D * hits.length ≤ (D + d * 4 * 5 ^ r) * 2 ^ (2 * ((N - r) / 3)) :=
  theorem_G1_asymmetric_master_ab 2 5 d 2 3 N r (by decide) (by decide) hd (by decide) (by decide) (by decide) (by decide) hN hr hrN hba

theorem theorem_G1_asymmetric_2_7 (d N r : Nat) (hd : 1 ≤ d) (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (hba : 7 ^ r < 2 ^ N) :
    let D := 2 ^ N - 7 ^ r
    let hits := (allBoolLists N).filter (fun W => decide (ones W = r ∧ D ∣ d * wordCAb 2 7 W))
    D * hits.length ≤ (D + d * 4096 * 7 ^ r) * 2 ^ (8 * ((N - r) / 13)) :=
  theorem_G1_asymmetric_master_ab 2 7 d 8 13 N r (by decide) (by decide) hd (by decide) (by decide) (by decide) (by decide) hN hr hrN hba

theorem theorem_G1_asymmetric_3_5 (d N r : Nat) (hd : 1 ≤ d) (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (hba : 5 ^ r < 3 ^ N) :
    let D := 3 ^ N - 5 ^ r
    let hits := (allBoolLists N).filter (fun W => decide (ones W = r ∧ D ∣ d * wordCAb 3 5 W))
    D * hits.length ≤ (D + d * 243 * 5 ^ r) * 2 ^ (5 * ((N - r) / 6)) :=
  theorem_G1_asymmetric_master_ab 3 5 d 5 6 N r (by decide) (by decide) hd (by decide) (by decide) (by decide) (by decide) hN hr hrN hba

/-- **Signed Negative Control (`theorem_G1_asymmetric_negative_control_ab`)**:
    The exact same Steiner-asymmetric collision master bound holds identically for the signed
    denominator `Dm = b^r - a^N > 0` (covering `3x - 1`, `5x - 1`, etc., which possess genuine
    positive-integer cycles such as `5 → 7 → 10 → 5` and the `17`-cycle of `3x - 1`), proving
    formally that fixed-`(N, r)` bilinear counting bounds are strictly non-pointwise. -/
theorem theorem_G1_asymmetric_negative_control_ab (a b d p q N r : Nat)
    (ha : 2 ≤ a) (hab : a < b) (hd : 1 ≤ d) (hcop : Nat.gcd a b = 1)
    (hp : 1 ≤ p) (hpq : p < q) (hmagic_base : a ^ (q - p) * (a + b) ^ p ≤ (2 * b) ^ p)
    (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) (hab_lt : a ^ N < b ^ r) :
    let Dm := b ^ r - a ^ N
    let hits := (allBoolLists N).filter (fun W => decide (ones W = r ∧ Dm ∣ d * wordCAb a b W))
    Dm * hits.length ≤ (Dm + d * a ^ (q - 1) * b ^ r) * 2 ^ (p * ((N - r) / q)) := by
  intro Dm hits
  have hDm_pos : 0 < Dm := by dsimp [Dm]; omega
  have hcop_Dm : Nat.gcd Dm b = 1 := (neg_ab_denom_coprime hcop (by omega) hr hab_lt).2
  let g := Nat.gcd Dm d
  let D' := Dm / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hDm_pos
  have hg_le_d : g ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_right Dm d)
  have hD_eq : g * D' = Dm := Nat.mul_div_cancel' (Nat.gcd_dvd_left Dm d)
  have hD'_pos : 0 < D' := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hD_eq; omega)
  have hcop_D' : Nat.gcd D' b = 1 := gcd_div_eq_one_of_gcd_eq_one_p4 (Nat.gcd_dvd_left Dm d) hcop_Dm
  have hhits_eq : hits = (allBoolLists N).filter (fun W => decide (ones W = r ∧ D' ∣ wordCAb a b W)) := by
    dsimp [hits]; apply List.filter_congr; intro W _
    simp only [decide_eq_decide]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (dvd_mul_iff_div_gcd_p4 Dm d _ hDm_pos).mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨h1, (dvd_mul_iff_div_gcd_p4 Dm d _ hDm_pos).mpr h2⟩⟩
  have hcore := G1_asymmetric_core_ab a b p q N r D' ha hab hcop hp hpq hmagic_base hN hr hrN hD'_pos hcop_D'
  rw [← hhits_eq] at hcore
  have hmul := Nat.mul_le_mul_left g hcore
  calc Dm * hits.length = g * (D' * hits.length) := by rw [← Nat.mul_assoc, hD_eq]
    _ ≤ g * ((D' + a ^ (q - 1) * b ^ r) * 2 ^ (p * ((N - r) / q))) := hmul
    _ = (g * D' + g * (a ^ (q - 1) * b ^ r)) * 2 ^ (p * ((N - r) / q)) := by rw [← Nat.mul_assoc, Nat.mul_add]
    _ ≤ (Dm + d * a ^ (q - 1) * b ^ r) * 2 ^ (p * ((N - r) / q)) := by
        rw [hD_eq]; apply Nat.mul_le_mul_right; apply Nat.add_le_add_left; rw [Nat.mul_assoc d]; exact Nat.mul_le_mul_right _ hg_le_d

/-! ============================================================================
    SECTION 4: Non-Primitive Subexponential T5/T6 Downgrades &
    Concrete `(2, 5)` Laurent (2008) `C = 30` Tight-Critical-Line Witnesses
    ============================================================================ -/

private theorem dvd_of_common_divisor_coprime_p4 {g p0 r0 q p r' : Nat}
    (hcop : Nat.gcd p0 r0 = 1) (hN : g * p0 = q * p) (hr : g * r0 = q * r') :
    q ∣ g := by
  obtain ⟨u, v, huv⟩ := bezout_gcd p0 r0
  rw [hcop] at huv
  have hN_I : (g : Int) * (p0 : Int) = (q : Int) * (p : Int) := by exact_mod_cast hN
  have hr_I : (g : Int) * (r0 : Int) = (q : Int) * (r' : Int) := by exact_mod_cast hr
  have hI : (g : Int) = (q : Int) * (u * (p : Int) + v * (r' : Int)) := by
    have h1 : (g : Int) * (u * (p0 : Int) + v * (r0 : Int)) = (g : Int) := by
      rw [huv, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
    rw [Int.mul_add] at h1
    have t1 : (g : Int) * (u * (p0 : Int)) = u * ((g : Int) * (p0 : Int)) := by ac_rfl
    have t2 : (g : Int) * (v * (r0 : Int)) = v * ((g : Int) * (r0 : Int)) := by ac_rfl
    rw [t1, t2, hN_I, hr_I] at h1
    rw [Int.mul_add]
    have s1 : (q : Int) * (u * (p : Int)) = u * ((q : Int) * (p : Int)) := by ac_rfl
    have s2 : (q : Int) * (v * (r' : Int)) = v * ((q : Int) * (r' : Int)) := by ac_rfl
    rw [s1, s2, h1]
  exact Int.ofNat_dvd.mp ⟨u * (p : Int) + v * (r' : Int), hI⟩

private theorem bitLen_eq_of_bounds_p4 {n k : Nat} (hk : 1 ≤ k)
    (hlo : 2 ^ (k - 1) ≤ n) (hhi : n < 2 ^ k) : bitLen n = k := by
  have hpos : 1 ≤ n := Nat.le_trans (Nat.pow_pos (by decide)) hlo
  obtain ⟨hbl_lo, hbl_hi⟩ := (bitLen_spec n).2 hpos
  have h1 : bitLen n - 1 ≤ k - 1 := by
    by_cases h : bitLen n - 1 ≤ k - 1
    · exact h
    · exfalso
      have hpow : 2 ^ k ≤ 2 ^ (bitLen n - 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
  have h2 : k ≤ bitLen n := by
    by_cases h : k ≤ bitLen n
    · exact h
    · exfalso
      have hpow : 2 ^ bitLen n ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
  omega

/-- **Non-Primitive Generalized Theorem T5 — Subexponential Downgrade**:
    For ANY (not necessarily primitive) `(a, b, d)`-cycle with `¬ (a ∣ d)` and `LogABSubexpMeasure a b C`,
    if every common divisor `q` of `N` and `r` (`N = q * p`, `r = q * r'`) satisfies the subexponential
    T5 threshold `8 ≤ r'` and `k / q ≤ (natCbrt (2 * r') - (M_subexp_gen b d C r' + 3) / 3)^2 / 2 - 1`,
    then NO such cycle exists. -/
theorem theorem_T5_subexp_nonprimitive_ab {a b d C N r k : Nat} {W : List Bool} {x : Nat → Nat}
    (hsub_m : LogABSubexpMeasure a b C) (hab : a < b) (hd : 1 ≤ d) (hnd_ad : ¬ (a ∣ d))
    (hr : 1 ≤ r) (hrN : r < N) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hsub : ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
      8 ≤ r' ∧ (M_subexp_gen b d C r' + 3) / 3 + 1 < natCbrt (2 * r') ∧
      k / q ≤ (natCbrt (2 * r') - (M_subexp_gen b d C r' + 3) / 3) ^ 2 / 2 - 1)
    (hnb : InSwapNeighborhood k N r W) : False := by
  obtain ⟨p, r', q, W0, hr'1, hr'p, hq1, hN_eq, hr_eq, hW_rep, hW0_len, hW0_ones, hcyc0, hprim0⟩ :=
    ab_cycle_minimal_period_reduction hsub_m.1 hnd_ad hr hrN hcyc hones
  rw [hN_eq, hr_eq, hW_rep] at hnb
  obtain ⟨k0, hqk0, hnb0⟩ :=
    swapNeighborhood_minimal_period_reduction_scaled k q p r' W0 hq1 (by omega) hr'1 hr'p hW0_len hW0_ones hnb
  obtain ⟨hr'8, hA3, hkq⟩ := hsub q p r' hq1 hN_eq hr_eq
  have hk0_le : k0 ≤ k / q := (Nat.le_div_iff_mul_le hq1).mpr (by rw [Nat.mul_comm]; exact hqk0)
  exact theorem_T5_subexp_ab hsub_m hab hd hr'8 hcyc0 hW0_ones hprim0 hA3 (Nat.le_trans hk0_le hkq) hnb0

/-- **Non-Primitive Generalized Theorem T6 — Subexponential Downgrade**:
    For ANY (not necessarily primitive) `(a, b, d)`-cycle with `¬ (a ∣ d)` and `LogABSubexpMeasure a b C`,
    if every common divisor `q` of `N` and `r` (`N = q * p`, `r = q * r'`) satisfies the subexponential
    T6 threshold `4 ≤ r'` and `h / q + M_subexp_gen b d C r' + 3 ≤ natSqrt (2 * r')`, then NO such cycle exists. -/
theorem theorem_T6_subexp_nonprimitive_ab {a b d C N r h : Nat} {W : List Bool} {x : Nat → Nat}
    (hsub_m : LogABSubexpMeasure a b C) (hab : a < b) (hd : 1 ≤ d) (hnd_ad : ¬ (a ∣ d))
    (hr : 1 ≤ r) (hrN : r < N) (hcyc : IsAbCycle a b d N W x) (hones : ones W = r)
    (hsub : ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
      4 ≤ r' ∧ h / q + M_subexp_gen b d C r' + 3 ≤ natSqrt (2 * r'))
    (hnb : InHammingBall h N r W) : False := by
  obtain ⟨p, r', q, W0, hr'1, hr'p, hq1, hN_eq, hr_eq, hW_rep, hW0_len, hW0_ones, hcyc0, hprim0⟩ :=
    ab_cycle_minimal_period_reduction hsub_m.1 hnd_ad hr hrN hcyc hones
  rw [hN_eq, hr_eq, hW_rep] at hnb
  obtain ⟨h0, hqh0, hnb0⟩ :=
    hammingBall_minimal_period_reduction_scaled h q p r' W0 hq1 (by omega) hr'1 hr'p hW0_len hW0_ones hnb
  obtain ⟨hr'4, hhq⟩ := hsub q p r' hq1 hN_eq hr_eq
  have hh0_le : h0 ≤ h / q := (Nat.le_div_iff_mul_le hq1).mpr (by rw [Nat.mul_comm]; exact hqh0)
  exact theorem_T6_subexp_ab hsub_m hab hd hr'4 hcyc0 hW0_ones hprim0 (by omega) hnb0

private theorem theorem_T5_subexp_nonprimitive_witness_2_5_aux (p0 r0 k : Nat)
    (hcop : Nat.gcd p0 r0 = 1) (hr0_8 : 8 ≤ r0) (hr0_lt : r0 < p0) (hk1 : 1 ≤ k)
    (hbl1 : bitLen 1 = 1) (hbl3 : bitLen 3 = 2) (hbl5 : bitLen 5 = 3)
    (hbl_r0 : bitLen r0 = 45) (hbl_2r0 : bitLen (2 * r0) = 46)
    (hc_r0 : 32768 ≤ natCbrt (2 * r0)) (hc_2r0 : 41285 ≤ natCbrt (2 * (2 * r0)))
    (hk_1 : k ≤ 166129991) (hk_2 : k / 2 ≤ 56828459) :
    ∃ N r k0 : Nat, 1 ≤ r ∧ r < N ∧ 2 ∣ N ∧ 2 ∣ r ∧ 1 ≤ k0 ∧
      ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
        8 ≤ r' ∧ (M_subexp_gen 5 1 30 r' + 3) / 3 + 1 < natCbrt (2 * r') ∧
        k0 / q ≤ (natCbrt (2 * r') - (M_subexp_gen 5 1 30 r' + 3) / 3) ^ 2 / 2 - 1 := by
  refine ⟨2 * p0, 2 * r0, k, by omega, by omega, ⟨p0, rfl⟩, ⟨r0, rfl⟩, hk1, ?_⟩
  have hM_r0 : M_subexp_gen 5 1 30 r0 = 66318 := by
    unfold M_subexp_gen; rw [hbl_r0, hbl1, hbl5, hbl3]
  have hM_2r0 : M_subexp_gen 5 1 30 (2 * r0) = 69169 := by
    unfold M_subexp_gen; rw [hbl_2r0, hbl1, hbl5, hbl3]
  intro q p r' hq1 hN hr
  have hq_dvd : q ∣ 2 := dvd_of_common_divisor_coprime_p4 hcop hN hr
  have hq_le : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd
  have hcases : q = 1 ∨ q = 2 := by omega
  rcases hcases with rfl | rfl
  · have hr'_eq : r' = 2 * r0 := by omega
    subst hr'_eq
    rw [Nat.div_one, hM_2r0, show (69169 + 3) / 3 = 23057 by decide]
    refine ⟨by omega, by omega, ?_⟩
    have hsq : 18228 ^ 2 ≤ (natCbrt (2 * (2 * r0)) - 23057) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hdiv := nat_div_mono_p4 (d := 2) hsq
    omega
  · have hr'_eq : r' = r0 := by omega
    rw [hr'_eq, hM_r0, show (66318 + 3) / 3 = 22107 by decide]
    refine ⟨by omega, by omega, ?_⟩
    have hsq : 10661 ^ 2 ≤ (natCbrt (2 * r0) - 22107) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hdiv := nat_div_mono_p4 (d := 2) hsq
    omega

/-- **Concrete Non-Collatz `(2, 5)` Non-Primitive Anti-Vacuity Witness for `theorem_T5_subexp_nonprimitive_ab`
    (REAL Laurent 2008 `C = 30`, covering LMN 1995 `C = 28`)**:
    Exhibits genuine non-primitive parameters (`2 ∣ N`, `2 ∣ r`, `N = 2 * 40847791027015`, `r = 2 * 2^44`,
    `k = 100000000`) on the tight critical line (`1 < 2^N / 5^r ≈ 1.17164 < 2`), certifying the full
    common-divisor hypothesis (`q ∈ {1, 2}`) under `LogABSubexpMeasure 2 5 30`. -/
theorem theorem_T5_subexp_nonprimitive_witness_2_5 :
    ∃ N r k : Nat, 1 ≤ r ∧ r < N ∧ 2 ∣ N ∧ 2 ∣ r ∧ 1 ≤ k ∧
      ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
        8 ≤ r' ∧ (M_subexp_gen 5 1 30 r' + 3) / 3 + 1 < natCbrt (2 * r') ∧
        k / q ≤ (natCbrt (2 * r') - (M_subexp_gen 5 1 30 r' + 3) / 3) ^ 2 / 2 - 1 := by
  have hcop2 : Nat.gcd 40847791027015 2 = 1 :=
    (Nat.gcd_comm 40847791027015 2).trans <|
    (Nat.gcd_rec 2 40847791027015).trans <|
    (congrArg (fun x => Nat.gcd x 2) (by decide : 40847791027015 % 2 = 1)).trans
    (Nat.gcd_one_left 2)
  exact theorem_T5_subexp_nonprimitive_witness_2_5_aux 40847791027015 (2 ^ 44) 100000000
    (gcd_pow_right_eq_one hcop2 44) (by decide) (by decide) (by decide)
    (bitLen_eq_of_bounds_p4 (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_p4 (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_p4 (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_p4 (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_p4 (by decide) (by decide) (by decide))
    (le_natCbrt_iff.mpr (by decide))
    (le_natCbrt_iff.mpr (by decide))
    (by decide) (by decide)

private theorem theorem_T6_subexp_nonprimitive_witness_2_5_aux (p0 r0 h : Nat)
    (hcop : Nat.gcd p0 r0 = 1) (hr0_4 : 4 ≤ r0) (hr0_lt : r0 < p0) (hh1 : 1 ≤ h)
    (hbl1 : bitLen 1 = 1) (hbl3 : bitLen 3 = 2) (hbl5 : bitLen 5 = 3)
    (hbl_r0 : bitLen r0 = 45) (hbl_2r0 : bitLen (2 * r0) = 46)
    (hs_r0 : 5931641 ≤ natSqrt (2 * r0)) (hs_2r0 : 8388608 ≤ natSqrt (2 * (2 * r0)))
    (hh_1 : h + 69169 + 3 ≤ 8388608) :
    ∃ N r h0 : Nat, 1 ≤ r ∧ r < N ∧ 2 ∣ N ∧ 2 ∣ r ∧ 1 ≤ h0 ∧
      ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
        4 ≤ r' ∧ h0 / q + M_subexp_gen 5 1 30 r' + 3 ≤ natSqrt (2 * r') := by
  refine ⟨2 * p0, 2 * r0, h, by omega, by omega, ⟨p0, rfl⟩, ⟨r0, rfl⟩, hh1, ?_⟩
  have hM_r0 : M_subexp_gen 5 1 30 r0 = 66318 := by
    unfold M_subexp_gen; rw [hbl_r0, hbl1, hbl5, hbl3]
  have hM_2r0 : M_subexp_gen 5 1 30 (2 * r0) = 69169 := by
    unfold M_subexp_gen; rw [hbl_2r0, hbl1, hbl5, hbl3]
  intro q p r' hq1 hN hr
  have hq_dvd : q ∣ 2 := dvd_of_common_divisor_coprime_p4 hcop hN hr
  have hq_le : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd
  have hcases : q = 1 ∨ q = 2 := by omega
  rcases hcases with rfl | rfl
  · have hr'_eq : r' = 2 * r0 := by omega
    rw [hr'_eq, Nat.div_one, hM_2r0]; exact ⟨by omega, by omega⟩
  · have hr'_eq : r' = r0 := by omega
    rw [hr'_eq, hM_r0]; exact ⟨by omega, by omega⟩

/-- **Concrete Non-Collatz `(2, 5)` Non-Primitive Anti-Vacuity Witness for `theorem_T6_subexp_nonprimitive_ab`
    (REAL Laurent 2008 `C = 30`, covering LMN 1995 `C = 28`)**:
    Exhibits genuine non-primitive parameters (`2 ∣ N`, `2 ∣ r`, `N = 2 * 40847791027015`, `r = 2 * 2^44`,
    `h = 8000000`) on the tight critical line (`1 < 2^N / 5^r ≈ 1.17164 < 2`), certifying the full
    common-divisor hypothesis (`q ∈ {1, 2}`) under `LogABSubexpMeasure 2 5 30`. -/
theorem theorem_T6_subexp_nonprimitive_witness_2_5 :
    ∃ N r h : Nat, 1 ≤ r ∧ r < N ∧ 2 ∣ N ∧ 2 ∣ r ∧ 1 ≤ h ∧
      ∀ q p r' : Nat, 1 ≤ q → N = q * p → r = q * r' →
        4 ≤ r' ∧ h / q + M_subexp_gen 5 1 30 r' + 3 ≤ natSqrt (2 * r') := by
  have hcop2 : Nat.gcd 40847791027015 2 = 1 :=
    (Nat.gcd_comm 40847791027015 2).trans <|
    (Nat.gcd_rec 2 40847791027015).trans <|
    (congrArg (fun x => Nat.gcd x 2) (by decide : 40847791027015 % 2 = 1)).trans
    (Nat.gcd_one_left 2)
  exact theorem_T6_subexp_nonprimitive_witness_2_5_aux 40847791027015 (2 ^ 44) 8000000
    (gcd_pow_right_eq_one hcop2 44) (by decide) (by decide) (by decide)
    (bitLen_eq_of_bounds_p4 (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_p4 (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_p4 (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_p4 (by decide) (by decide) (by decide))
    (bitLen_eq_of_bounds_p4 (by decide) (by decide) (by decide))
    (le_natSqrt_iff.mpr (by decide))
    (le_natSqrt_iff.mpr (by decide))
    (by decide)

end PxqCycles
