import CollatzResearch.BoundedSurplusInEKImpossibility
import CollatzResearch.SymbolicDynamicsAndZeroEntropyCollapse

/-!
# Stage 4 — Module 66 (`S4-C2`): Supercritical Linear-Complexity Band & Polylog Shannon Exclusion

Pure `Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorryAx`, zero `native_decide`):
Reuses `HeavyWords`, `sumUpTo`, `bitPack_lt_pow2`, `hammingWeight_bitPack_eq_oddCount`,
`heavyWords_35_bound`, `heavyWords_5_lt_4_pow2`, `mul_heavyWords_lt_pow2`, and
`pow_succ_linear_dominates` directly from `CollatzResearch.BoundedSurplusInEKImpossibility`,
and `density_enhanced_bitPack_exclusion` from `CollatzResearch.SymbolicDynamicsAndZeroEntropyCollapse`.

1. **Shared Pure-`Nat` Ratio Lemmas**:
   - `nat_pow_add_one_mul_sub_le`, `two_mul_pow_add_one_le_three_mul_pow`
2. **S4-C2a (Arbitrary Linear-Complexity `1 ≤ C` Supercritical Band)**:
   - `supercritical_band_nonempty_and_rational_witness`
   - `general_linear_complexity_supercritical_exclusion`
3. **S4-C2b (Shannon Entropy-Deviation Phase Transition & Polylog / `k^(1/22)` Closure)**:
   - `monotone_surplus_orbit_and_bitPack_exclusion`
   - `heavyBlocks`, `poly_deviation_heavyWords_phase_transition_obstruction`
   - `polylogR0`, `KBreakPolylog`, `polylog_surplus_shannon_exclusion_and_inEK_impossibility`,
     `polylog_surplus_global_inEK_impossibility`
   - `sublinear_pow22_surplus_shannon_exclusion`
-/

namespace CollatzResearch

-- ============================================================================
-- Section 1: Shared Pure-Nat Bernoulli / Ratio & Counting Lemmas
-- ============================================================================

private theorem pow_lt_pow_left_s4c2 {a b q : Nat} (hab : a < b) (hq : 1 ≤ q) : a ^ q < b ^ q := by
  by_cases ha0 : a = 0
  · subst ha0
    have hq_eq : q = (q - 1) + 1 := by omega
    rw [hq_eq, Nat.pow_succ 0, Nat.mul_zero]
    exact Nat.pow_pos (Nat.zero_lt_of_lt hab)
  · induction q with
    | zero => omega
    | succ q ih =>
      cases q with
      | zero => simpa using hab
      | succ q' =>
        have hih := ih (by omega)
        rw [Nat.pow_succ a (q' + 1), Nat.pow_succ b (q' + 1)]
        have hpos : 0 < b ^ (q' + 1) := Nat.pow_pos (by omega)
        have h1 : a ^ (q' + 1) * a < b ^ (q' + 1) * a :=
          Nat.mul_lt_mul_of_pos_right hih (by omega)
        have h2 : b ^ (q' + 1) * a < b ^ (q' + 1) * b :=
          Nat.mul_lt_mul_of_pos_left hab hpos
        exact Nat.lt_trans h1 h2

private theorem lt_of_pow_lt_pow_left {x y q : Nat} (hpow : x ^ q < y ^ q) : x < y := by
  rcases Nat.lt_or_ge x y with hlt | hge
  · exact hlt
  · have hle : y ^ q ≤ x ^ q := Nat.pow_le_pow_left hge q
    omega

private theorem le_of_mul_le_mul_right_s4c2 {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  exact Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm c a, Nat.mul_comm c b]; exact h) hc

/-- Pure-`Nat` Bernoulli ratio inequality: `(a + 1)^j * (a - j) ≤ a^(j + 1)` for `j ≤ a`. -/
theorem nat_pow_add_one_mul_sub_le (a j : Nat) (hj : j ≤ a) :
    (a + 1) ^ j * (a - j) ≤ a ^ (j + 1) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hj_le : j ≤ a := by omega
    have hih := ih hj_le
    let d := a - (j + 1)
    have hd_eq : a - j = d + 1 := by dsimp [d]; omega
    have hstep : (a + 1) * d + (j + 1) = a * (a - j) := by
      rw [hd_eq, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      dsimp [d]
      omega
    have hmul_le : (a + 1) * d ≤ a * (a - j) := by omega
    have h1 : (a + 1) ^ (j + 1) * (a - (j + 1)) = (a + 1) ^ j * ((a + 1) * d) := by
      rw [Nat.pow_succ (a + 1) j, Nat.mul_assoc]
    have h2 : (a + 1) ^ j * ((a + 1) * d) ≤ (a + 1) ^ j * (a * (a - j)) :=
      Nat.mul_le_mul_left ((a + 1) ^ j) hmul_le
    have h3 : (a + 1) ^ j * (a * (a - j)) = a * ((a + 1) ^ j * (a - j)) := by ac_rfl
    have h4 : a * ((a + 1) ^ j * (a - j)) ≤ a * a ^ (j + 1) :=
      Nat.mul_le_mul_left a hih
    have h5 : a * a ^ (j + 1) = a ^ (j + 2) := by
      rw [Nat.pow_succ a (j + 1), Nat.mul_comm]
    rw [h1]
    exact Nat.le_trans h2 (by rw [h3]; exact Nat.le_trans h4 (by rw [h5]; exact Nat.le_refl _))

private theorem nat_pow_add_one_mul_sub_lt (a j : Nat) (ha : 1 ≤ a) (hj1 : 1 ≤ j) (hj : j ≤ a) :
    (a + 1) ^ j * (a - j) < a ^ (j + 1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      rw [Nat.pow_one]
      let d := a - 1
      have hd : a = d + 1 := by dsimp [d]; omega
      have hmul : (a + 1) * d + 1 = a * a := by
        calc (a + 1) * d + 1 = (d + 1 + 1) * d + 1 := by rw [← hd]
          _ = d * d + 2 * d + 1 := by
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
          _ = (d + 1) * (d + 1) := by
              rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
          _ = a * a := by rw [← hd]
      have hsq : a ^ (1 + 1) = a * a := by rw [Nat.pow_succ, Nat.pow_one]
      rw [hsq]
      change (a + 1) * d < a * a
      omega
    | succ j' =>
      have hih := ih (by omega) (by omega)
      let d := a - (j' + 2)
      have hd_eq : a - (j' + 1) = d + 1 := by dsimp [d]; omega
      have hstep : (a + 1) * d + (j' + 2) = a * (a - (j' + 1)) := by
        rw [hd_eq, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        dsimp [d]
        omega
      have hmul_le : (a + 1) * d ≤ a * (a - (j' + 1)) := by omega
      have h1 : (a + 1) ^ (j' + 2) * (a - (j' + 2)) = (a + 1) ^ (j' + 1) * ((a + 1) * d) := by
        rw [Nat.pow_succ (a + 1) (j' + 1), Nat.mul_assoc]
      have h2 : (a + 1) ^ (j' + 1) * ((a + 1) * d) ≤ (a + 1) ^ (j' + 1) * (a * (a - (j' + 1))) :=
        Nat.mul_le_mul_left _ hmul_le
      have h3 : (a + 1) ^ (j' + 1) * (a * (a - (j' + 1))) =
          a * ((a + 1) ^ (j' + 1) * (a - (j' + 1))) := by ac_rfl
      have h4 : a * ((a + 1) ^ (j' + 1) * (a - (j' + 1))) < a * a ^ (j' + 2) :=
        Nat.mul_lt_mul_of_pos_left hih ha
      have h5 : a * a ^ (j' + 2) = a ^ (j' + 3) := by
        rw [Nat.pow_succ a (j' + 2), Nat.mul_comm]
      rw [h1]
      exact Nat.lt_of_le_of_lt h2 (by rw [h3, ← h5]; exact h4)

/-- Uniform pure-`Nat` growth cap: for `1 ≤ a` and `3 * d ≤ a`, `2 * (a + 1)^d ≤ 3 * a^d`. -/
theorem two_mul_pow_add_one_le_three_mul_pow (a d : Nat) (ha : 1 ≤ a) (hda : 3 * d ≤ a) :
    2 * (a + 1) ^ d ≤ 3 * a ^ d := by
  cases d with
  | zero => simp
  | succ d' =>
    let d := d' + 1
    have hj : d ≤ a := by dsimp [d]; omega
    have hdiff_pos : 0 < a - d := by dsimp [d]; omega
    have hbern := nat_pow_add_one_mul_sub_le a d hj
    have hm2 : 2 * (a + 1) ^ d * (a - d) ≤ 2 * a ^ (d + 1) := by
      have hL : 2 * (a + 1) ^ d * (a - d) = 2 * ((a + 1) ^ d * (a - d)) := by ac_rfl
      rw [hL]
      exact Nat.mul_le_mul_left 2 hbern
    have h2a_le : 2 * a ≤ 3 * (a - d) := by dsimp [d]; omega
    have hR : 2 * a ^ (d + 1) ≤ (3 * a ^ d) * (a - d) := by
      have hL : 2 * a ^ (d + 1) = (2 * a) * a ^ d := by
        rw [Nat.pow_succ a d]; ac_rfl
      have hM : (2 * a) * a ^ d ≤ (3 * (a - d)) * a ^ d :=
        Nat.mul_le_mul_right (a ^ d) h2a_le
      have hR' : (3 * (a - d)) * a ^ d = (3 * a ^ d) * (a - d) := by ac_rfl
      rw [hL]
      exact Nat.le_trans hM (by rw [hR']; exact Nat.le_refl _)
    exact le_of_mul_le_mul_right_s4c2 (Nat.le_trans hm2 hR) hdiff_pos

private theorem len2_le_self (k : Nat) : len2 k ≤ k := by
  cases k with
  | zero => simp [len2]
  | succ k' =>
    have h1 : 1 ≤ k' + 1 := by omega
    have hlo := (pow2_len2_bounds h1).2.1
    have hlt_pow : ∀ m : Nat, m < 2 ^ m := by
      intro m
      induction m with
      | zero => decide
      | succ m ih =>
        rw [Nat.pow_succ]
        have hpos : 1 ≤ 2 ^ m := Nat.pow_pos (by decide)
        omega
    have hlt : 2 ^ (len2 (k' + 1) - 1) < 2 ^ (k' + 1) :=
      Nat.lt_of_le_of_lt hlo (hlt_pow (k' + 1))
    rcases Nat.lt_or_ge (len2 (k' + 1) - 1) (k' + 1) with hok | hbad
    · omega
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
      omega

private theorem len2_le_succ_of_le_pow2 {m k : Nat} (hm : 1 ≤ m) (hle : m ≤ 2 ^ k) :
    len2 m ≤ k + 1 := by
  have hlo := (pow2_len2_bounds hm).2.1
  have hlt : 2 ^ (len2 m - 1) ≤ 2 ^ k := Nat.le_trans hlo hle
  rcases Nat.lt_or_ge k (len2 m - 1) with hbad | hok
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k + 1 ≤ len2 m - 1)
    have hpow : 2 ^ k < 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      have hp : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      omega
    omega
  · omega

private theorem pow2_mul_pow243_le_pow256 (r : Nat) :
    2 ^ r * 243 ^ (14 * r) ≤ 256 ^ (14 * r) := by
  have hbase : 2 * 243 ^ 14 ≤ 256 ^ 14 := by
    have h7 : 10 * 243 ^ 7 ≤ 7 * 256 ^ 7 := by decide
    have hsq := Nat.mul_le_mul h7 h7
    have h100 : 100 * 243 ^ 14 = (10 * 243 ^ 7) * (10 * 243 ^ 7) := by
      change (10 * 10) * 243 ^ (7 + 7) = (10 * 243 ^ 7) * (10 * 243 ^ 7)
      rw [Nat.pow_add]
    have h49 : 49 * 256 ^ 14 = (7 * 256 ^ 7) * (7 * 256 ^ 7) := by
      change (7 * 7) * 256 ^ (7 + 7) = (7 * 256 ^ 7) * (7 * 256 ^ 7)
      rw [Nat.pow_add]
    rw [← h100, ← h49] at hsq
    have h2 : 2 * 243 ^ 14 ≤ 100 * 243 ^ 14 := Nat.mul_le_mul_right _ (by decide)
    have h1 : 49 * 256 ^ 14 ≤ 100 * 256 ^ 14 := Nat.mul_le_mul_right _ (by decide)
    have hdiv : 2 * 243 ^ 14 ≤ 49 * 256 ^ 14 := Nat.le_trans h2 hsq
    omega
  have hpow := Nat.pow_le_pow_left hbase r
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
  exact hpow

-- ============================================================================
-- Section 2: S4-C2a — General Linear Complexity `1 ≤ C` Supercritical Band
-- ============================================================================

private def findMinGePowAux (q T : Nat) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => if T ≤ k ^ q then k else findMinGePowAux q T fuel (k + 1)

private theorem findMinGePowAux_spec (q T : Nat) (_hq : 1 ≤ q) :
    ∀ fuel k : Nat, T ≤ (k + fuel) ^ q → (∀ j : Nat, j < k → j ^ q < T) →
      let R := findMinGePowAux q T fuel k
      T ≤ R ^ q ∧ ∀ j : Nat, j < R → j ^ q < T := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hT hlt
    dsimp [findMinGePowAux]
    exact ⟨hT, hlt⟩
  | succ fuel ih =>
    intro k hT hlt
    dsimp only [findMinGePowAux]
    by_cases hle : T ≤ k ^ q
    · rw [if_pos hle]
      exact ⟨hle, hlt⟩
    · rw [if_neg hle]
      have hk_lt : k ^ q < T := by omega
      have hlt' : ∀ j : Nat, j < k + 1 → j ^ q < T := by
        intro j hj
        by_cases hjk : j < k
        · exact hlt j hjk
        · have hjeq : j = k := by omega
          subst hjeq
          exact hk_lt
      have hT' : T ≤ (k + 1 + fuel) ^ q := by
        have heq : k + 1 + fuel = k + (fuel + 1) := by omega
        rw [heq]
        exact hT
      exact ih (k + 1) hT' hlt'

private theorem self_le_pow {T q : Nat} (hq : 1 ≤ q) : T ≤ T ^ q := by
  cases T with
  | zero =>
    have hq_eq : q = (q - 1) + 1 := by omega
    rw [hq_eq, Nat.pow_succ]; simp
  | succ T' =>
    have h1 : (T' + 1) ^ 1 ≤ (T' + 1) ^ q := Nat.pow_le_pow_right (by omega) hq
    simpa using h1

/-- **S4-C2a.1 (Non-Emptiness & Rational Witness of the Supercritical Band `α < log₃ 2 + 1/(C log₂ 3)`)**:
    For every `1 ≤ C`:
    1. Explicit supercritical witness `D = C, R = 2 * C + 1` satisfying `1 ≤ D`, `2 * D < R`,
       and `R ^ C < 2 * (2 * D) ^ C`.
    2. Rational-density witness: for every `1 ≤ q` and `p : Nat` with
       `3 ^ (C * p) < 2 ^ ((C + 1) * q)`, there exist `D R : Nat` with `1 ≤ D`, `2 * D ≤ R`,
       `D ^ q * 3 ^ p ≤ R ^ q`, and `R ^ C < 2 * (2 * D) ^ C`. -/
theorem supercritical_band_nonempty_and_rational_witness (C : Nat) (hC : 1 ≤ C) :
    (let D := C
     let R := 2 * C + 1
     1 ≤ D ∧ 2 * D < R ∧ R ^ C < 2 * (2 * D) ^ C) ∧
    (∀ p q : Nat, 1 ≤ q → 3 ^ (C * p) < 2 ^ ((C + 1) * q) →
      ∃ D R : Nat, 1 ≤ D ∧ 2 * D ≤ R ∧ D ^ q * 3 ^ p ≤ R ^ q ∧ R ^ C < 2 * (2 * D) ^ C) := by
  refine ⟨⟨hC, by omega, ?_⟩, ?_⟩
  · have hlt := nat_pow_add_one_mul_sub_lt (2 * C) C (by omega) hC (by omega)
    have hsub : 2 * C - C = C := by omega
    have hR : (2 * C) ^ (C + 1) = (2 * (2 * C) ^ C) * C := by
      rw [Nat.pow_succ (2 * C) C]; ac_rfl
    rw [hsub, hR] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  · intro p q hq hpq
    by_cases hsub : 3 ^ p ≤ 2 ^ q
    · refine ⟨1, 2, by omega, by omega, ?_, ?_⟩
      · simpa using hsub
      · have hpos : 1 ≤ 2 ^ C := Nat.pow_pos (by decide)
        have hpow : (2 : Nat) ^ C = (2 * 1) ^ C := by simp
        omega
    · have h3gt2 : 2 ^ q < 3 ^ p := by omega
      let a := 3 ^ (C * p)
      let b := 2 ^ ((C + 1) * q)
      let N := C * q
      let D := (a + 2) * N
      let T := D ^ q * 3 ^ p
      have ha_pos : 1 ≤ a := Nat.pow_pos (by decide)
      have hN_pos : 1 ≤ N := Nat.mul_pos hC hq
      have hD_pos : 1 ≤ D := Nat.mul_pos (by omega) hN_pos
      have hT_le : T ≤ (0 + T) ^ q := by
        rw [Nat.zero_add]
        exact self_le_pow hq
      have hR_spec := findMinGePowAux_spec q T hq T 0 hT_le (fun _ hj => by omega)
      let R := findMinGePowAux q T T 0
      have hTR : T ≤ R ^ q := hR_spec.1
      have hRmin : ∀ j : Nat, j < R → j ^ q < T := hR_spec.2
      have h2Dq_lt : (2 * D) ^ q < R ^ q := by
        have h1 : (2 * D) ^ q = D ^ q * 2 ^ q := by rw [Nat.mul_pow]; ac_rfl
        have h2 : D ^ q * 2 ^ q < D ^ q * 3 ^ p :=
          Nat.mul_lt_mul_of_pos_left h3gt2 (Nat.pow_pos hD_pos)
        exact Nat.lt_of_lt_of_le (by rw [h1]; exact h2) hTR
      have h2D_lt_R : 2 * D < R := lt_of_pow_lt_pow_left h2Dq_lt
      have hR_pos : 1 ≤ R := by omega
      have hRm1_lt : (R - 1) ^ q < T := hRmin (R - 1) (by omega)
      have hRD_le : R * D ≤ (R - 1) * (D + 1) := by
        let r' := R - 1
        have hr' : R = r' + 1 := by dsimp [r']; omega
        have hDr' : D ≤ r' := by dsimp [r']; omega
        have hsub_r : R - 1 = r' := rfl
        rw [hsub_r, hr']
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        omega
      have hRq_lt : R ^ q < (D + 1) ^ q * 3 ^ p := by
        have h1 : R ^ q * D ^ q = (R * D) ^ q := (Nat.mul_pow R D q).symm
        have h2 : (R * D) ^ q ≤ ((R - 1) * (D + 1)) ^ q := Nat.pow_le_pow_left hRD_le q
        have h3 : ((R - 1) * (D + 1)) ^ q = (R - 1) ^ q * (D + 1) ^ q := Nat.mul_pow (R - 1) (D + 1) q
        have h4 : (R - 1) ^ q * (D + 1) ^ q < T * (D + 1) ^ q :=
          Nat.mul_lt_mul_of_pos_right hRm1_lt (Nat.pow_pos (by omega))
        have h5 : T * (D + 1) ^ q = D ^ q * ((D + 1) ^ q * 3 ^ p) := by
          dsimp [T]; ac_rfl
        have hfull : R ^ q * D ^ q < D ^ q * ((D + 1) ^ q * 3 ^ p) := by
          rw [h1]
          exact Nat.lt_of_le_of_lt h2 (by rw [h3, ← h5]; exact h4)
        rw [Nat.mul_comm (R ^ q) (D ^ q)] at hfull
        exact Nat.lt_of_mul_lt_mul_left hfull
      have hRC_lt : (R ^ C) ^ q < ((D + 1) ^ N * a) := by
        have hpowC := pow_lt_pow_left_s4c2 hRq_lt hC
        have hL : (R ^ q) ^ C = (R ^ C) ^ q := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm q C]
        have hR : ((D + 1) ^ q * 3 ^ p) ^ C = (D + 1) ^ N * a := by
          rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm q C, Nat.mul_comm p C]
        rw [← hL, ← hR]
        exact hpowC
      have hN_le_D : N ≤ D := by
        have h2le : 1 ≤ a + 2 := by omega
        calc N = 1 * N := (Nat.one_mul N).symm
          _ ≤ (a + 2) * N := Nat.mul_le_mul_right N h2le
      have hDN_sub : D - N = (a + 1) * N := by
        dsimp [D]
        have ha2 : a + 2 = (a + 1) + 1 := by omega
        rw [ha2, Nat.add_mul, Nat.one_mul]
        omega
      have hbern := nat_pow_add_one_mul_sub_le D N hN_le_D
      have hDN_le : (D + 1) ^ N * (a + 1) ≤ D ^ N * (a + 2) := by
        have hmul : ((D + 1) ^ N * (a + 1)) * N ≤ (D ^ N * (a + 2)) * N := by
          calc ((D + 1) ^ N * (a + 1)) * N
              = (D + 1) ^ N * ((a + 1) * N) := by ac_rfl
            _ = (D + 1) ^ N * (D - N) := by rw [← hDN_sub]
            _ ≤ D ^ (N + 1) := hbern
            _ = D ^ N * D := by rw [Nat.pow_succ D N]
            _ = (D ^ N * (a + 2)) * N := by dsimp [D]; ac_rfl
        exact le_of_mul_le_mul_right_s4c2 hmul hN_pos
      have hNa_lt : (D + 1) ^ N * a < D ^ N * (a + 1) := by
        have hm := Nat.mul_le_mul_left a hDN_le
        have hL : a * ((D + 1) ^ N * (a + 1)) = ((D + 1) ^ N * a) * (a + 1) := by ac_rfl
        have hquad : a * (a + 2) < (a + 1) ^ 2 := by
          have h1 : a * (a + 2) = a * a + 2 * a := by rw [Nat.mul_add]; omega
          have h2 : (a + 1) ^ 2 = a * a + 2 * a + 1 := by
            rw [Nat.pow_succ, Nat.pow_one, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul]
            omega
          omega
        have hR1 : a * (D ^ N * (a + 2)) = D ^ N * (a * (a + 2)) := by ac_rfl
        have hR2 : D ^ N * (a * (a + 2)) < D ^ N * (a + 1) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hquad (Nat.pow_pos hD_pos)
        have hR3 : D ^ N * (a + 1) ^ 2 = (D ^ N * (a + 1)) * (a + 1) := by
          rw [Nat.pow_succ, Nat.pow_one]; ac_rfl
        have hfull : ((D + 1) ^ N * a) * (a + 1) < (D ^ N * (a + 1)) * (a + 1) :=
          Nat.lt_of_le_of_lt (by rw [← hL]; exact hm) (by rw [hR1, ← hR3]; exact hR2)
        exact Nat.lt_of_mul_lt_mul_right hfull
      have hNb_le : D ^ N * (a + 1) ≤ (2 * (2 * D) ^ C) ^ q := by
        have hab1 : a + 1 ≤ b := hpq
        have h1 : D ^ N * (a + 1) ≤ D ^ N * b := Nat.mul_le_mul_left (D ^ N) hab1
        have hR : (2 * (2 * D) ^ C) ^ q = D ^ N * b := by
          rw [Nat.mul_pow 2 ((2 * D) ^ C) q, Nat.mul_pow 2 D C, Nat.mul_pow (2 ^ C) (D ^ C) q,
            ← Nat.pow_mul 2 C q, ← Nat.pow_mul D C q]
          have h2q : 2 ^ q * 2 ^ (C * q) = b := by
            dsimp [b]
            rw [← Nat.pow_add 2 q (C * q), Nat.add_mul, Nat.one_mul, Nat.add_comm]
          have hassoc : 2 ^ q * (2 ^ (C * q) * D ^ (C * q)) =
              D ^ (C * q) * (2 ^ q * 2 ^ (C * q)) := by ac_rfl
          rw [hassoc, h2q]
        rw [hR]
        exact h1
      have hfin : (R ^ C) ^ q < (2 * (2 * D) ^ C) ^ q :=
        Nat.lt_trans hRC_lt (Nat.lt_of_lt_of_le hNa_lt hNb_le)
      exact ⟨D, R, hD_pos, by omega, hTR, lt_of_pow_lt_pow_left hfin⟩

/-- **S4-C2a.2 (General `1 ≤ C` Linear-Complexity Supercritical Exclusion)**:
    1. (**Explicit Finite-Horizon Exclusion**): Under shift-uniform `(D, R)`-deviation
       with `R^C < 2 * (2*D)^C`, any `L`-bit cover of size `≤ C * L` satisfying the
       finite-horizon bound with `max R (2 * D)` forces `EventuallyPeriodicParity n`.
    2. (**Explicit Threshold `L₀`**): There exists `L₀` such that every `L ≥ L₀` with a
       `≤ C * L` cover forces `EventuallyPeriodicParity n`.
    3. (**Rational Density `p / q` Version**): For `1 ≤ q` and `3^(C*p) < 2^((C+1)*q)`,
       `∀ t m, q * oddCount m (iterT t n) ≤ p * m + r` forces `EventuallyPeriodicParity n`
       for all `L ≥ L₀` with `p_b(L) ≤ C * L`.
    4. (**`C = 3, α = 5/6` Resolution**): `D = 2, R = 5` (`5^3 < 2 * 4^3`) closes `p_b(L) ≤ 3 * L`. -/
theorem general_linear_complexity_supercritical_exclusion :
    (∀ {n M₁ C D R B : Nat}, 1 ≤ n → 1 ≤ M₁ → 1 ≤ C → 1 ≤ D → 1 ≤ R →
      R ^ C < 2 * (2 * D) ^ C →
      (∀ t m : Nat, D ^ m * 3 ^ oddCount m (iterT t n) ≤ M₁ * (m + 1) ^ B * R ^ m) →
      (∀ (L : Nat) (S : List Nat), S.length ≤ C * L →
        (∀ t : Nat, t ≤ C * L → bitPack L t n ∈ S) →
        M₁ * (C * L + 1) ^ B * (2 * n + C * L) * (max R (2 * D)) ^ (C * L) <
          2 ^ (L + 1) * (2 * D) ^ (C * L) →
        EventuallyPeriodicParity n) ∧
      (∃ L₀ : Nat, ∀ L : Nat, L₀ ≤ L → ∀ S : List Nat,
        S.length ≤ C * L → (∀ t : Nat, t ≤ C * L → bitPack L t n ∈ S) →
        EventuallyPeriodicParity n)) ∧
    (∀ {n C p q r : Nat}, 1 ≤ n → 1 ≤ C → 1 ≤ q →
      3 ^ (C * p) < 2 ^ ((C + 1) * q) →
      (∀ t m : Nat, q * oddCount m (iterT t n) ≤ p * m + r) →
      ∃ L₀ : Nat, ∀ L : Nat, L₀ ≤ L → ∀ S : List Nat,
        S.length ≤ C * L → (∀ t : Nat, t ≤ C * L → bitPack L t n ∈ S) →
        EventuallyPeriodicParity n) ∧
    (∀ {n M₁ B : Nat}, 1 ≤ n → 1 ≤ M₁ →
      (∀ t m : Nat, 2 ^ m * 3 ^ oddCount m (iterT t n) ≤ M₁ * (m + 1) ^ B * 5 ^ m) →
      5 ^ 3 < 2 * (2 * 2) ^ 3 ∧
      ∃ L₀ : Nat, ∀ L : Nat, L₀ ≤ L → ∀ S : List Nat,
        S.length ≤ 3 * L → (∀ t : Nat, t ≤ 3 * L → bitPack L t n ∈ S) →
        EventuallyPeriodicParity n) := by
  have hpart12 :
      ∀ {n M₁ C D R B : Nat}, 1 ≤ n → 1 ≤ M₁ → 1 ≤ C → 1 ≤ D → 1 ≤ R →
        R ^ C < 2 * (2 * D) ^ C →
        (∀ t m : Nat, D ^ m * 3 ^ oddCount m (iterT t n) ≤ M₁ * (m + 1) ^ B * R ^ m) →
        (∀ (L : Nat) (S : List Nat), S.length ≤ C * L →
          (∀ t : Nat, t ≤ C * L → bitPack L t n ∈ S) →
          M₁ * (C * L + 1) ^ B * (2 * n + C * L) * (max R (2 * D)) ^ (C * L) <
            2 ^ (L + 1) * (2 * D) ^ (C * L) →
          EventuallyPeriodicParity n) ∧
        (∃ L₀ : Nat, ∀ L : Nat, L₀ ≤ L → ∀ S : List Nat,
          S.length ≤ C * L → (∀ t : Nat, t ≤ C * L → bitPack L t n ∈ S) →
          EventuallyPeriodicParity n) := by
    intro n M₁ C D R B hn hM1 hC hD hR hband hpoly
    let R' := max R (2 * D)
    have hDR' : 2 * D ≤ R' := Nat.le_max_right R (2 * D)
    have hR_le_R' : R ≤ R' := Nat.le_max_left R (2 * D)
    have hpoly' : ∀ t m : Nat, D ^ m * 3 ^ oddCount m (iterT t n) ≤ M₁ * (m + 1) ^ B * R' ^ m := by
      intro t m
      exact Nat.le_trans (hpoly t m)
        (Nat.mul_le_mul_left (M₁ * (m + 1) ^ B) (Nat.pow_le_pow_left hR_le_R' m))
    have hfinite : ∀ (L : Nat) (S : List Nat), S.length ≤ C * L →
        (∀ t : Nat, t ≤ C * L → bitPack L t n ∈ S) →
        M₁ * (C * L + 1) ^ B * (2 * n + C * L) * R' ^ (C * L) < 2 ^ (L + 1) * (2 * D) ^ (C * L) →
        EventuallyPeriodicParity n := by
      intro L S hlen hcov hlt
      exact ((density_enhanced_bitPack_exclusion hn).2 M₁ B D R' hM1 hD hDR' hpoly').2.2
        S L (C * L) hlen hcov hlt
    refine ⟨hfinite, ?_⟩
    have hR'C_lt : R' ^ C < 2 * (2 * D) ^ C := by
      by_cases hcmp : R ≤ 2 * D
      · have hR'eq : R' = 2 * D := Nat.max_eq_right hcmp
        rw [hR'eq]
        have hpos : 1 ≤ (2 * D) ^ C := Nat.pow_pos (by omega)
        omega
      · have hR'eq : R' = R := Nat.max_eq_left (by omega)
        rw [hR'eq]
        exact hband
    let K := R' ^ C
    let A := (2 * D) ^ C
    have hK_pos : 1 ≤ K := Nat.pow_pos (by omega)
    have hA_pos : 1 ≤ A := Nat.pow_pos (by omega)
    have hKA : K + 1 ≤ 2 * A := hR'C_lt
    have hbernK : 2 * K ^ K ≤ (2 * A) ^ K :=
      Nat.le_trans (pow_succ_ge_two_mul_pow hK_pos) (Nat.pow_le_pow_left hKA K)
    have hKL_bound : ∀ L : Nat, 2 ^ (L / K) * K ^ L ≤ 2 ^ L * A ^ L := by
      intro L
      let q := L / K
      let r := L % K
      have hdiv : q * K + r = L := by
        have h := Nat.div_add_mod L K
        rw [Nat.mul_comm K q] at h
        exact h
      have hpow_q : 2 ^ q * K ^ (q * K) ≤ (2 * A) ^ (q * K) := by
        have h1 := Nat.pow_le_pow_left hbernK q
        rw [Nat.mul_pow, ← Nat.pow_mul K K q, Nat.mul_comm K q] at h1
        rw [← Nat.pow_mul (2 * A) K q, Nat.mul_comm K q] at h1
        exact h1
      have hpow_r : K ^ r ≤ (2 * A) ^ r := Nat.pow_le_pow_left (by omega : K ≤ 2 * A) r
      have hmul := Nat.mul_le_mul hpow_q hpow_r
      have hL_eq : (2 ^ q * K ^ (q * K)) * K ^ r = 2 ^ q * K ^ L := by
        rw [← hdiv, Nat.pow_add K (q * K) r]; ac_rfl
      have hR_eq : (2 * A) ^ (q * K) * (2 * A) ^ r = 2 ^ L * A ^ L := by
        rw [← Nat.pow_add (2 * A) (q * K) r, hdiv, Nat.mul_pow]
      rw [hL_eq, hR_eq] at hmul
      exact hmul
    let d := B + 1
    let A₀ := 2 * n * M₁ * (C * K + 1) ^ d
    let q₁ := max 1 (3 * d)
    let s := len2 (A₀ * (q₁ + 1) ^ d)
    let q₀ := q₁ + 3 * s
    let L₀ := K * q₀
    refine ⟨L₀, fun L hL S hlen hcov => ?_⟩
    let q := L / K
    have hq_ge : q₀ ≤ q := by
      have h1 : q₀ * K ≤ L := by dsimp [L₀] at hL; rw [Nat.mul_comm] at hL; exact hL
      rcases Nat.lt_or_ge q q₀ with hlt | hge
      · have hdiv : K * q + L % K = L := Nat.div_add_mod L K
        have hmod : L % K < K := Nat.mod_lt L hK_pos
        have hmul : K * (q + 1) ≤ K * q₀ := Nat.mul_le_mul_left K hlt
        rw [Nat.mul_add, Nat.mul_one] at hmul
        rw [Nat.mul_comm q₀ K] at h1
        omega
      · exact hge
    let k := q - q₀
    have hq_eq : q = q₁ + (3 * s + k) := by dsimp [q₀, k]; omega
    have hstep_t : ∀ t : Nat, 2 ^ t * (q₁ + t + 1) ^ d ≤ 3 ^ t * (q₁ + 1) ^ d := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        let u := q₁ + t + 1
        have hu1 : 1 ≤ u := by dsimp [u, q₁]; omega
        have h3d : 3 * d ≤ u := by dsimp [u, q₁]; omega
        have htwo := two_mul_pow_add_one_le_three_mul_pow u d hu1 h3d
        have hL_eq : 2 ^ (t + 1) * (q₁ + (t + 1) + 1) ^ d =
            2 ^ t * (2 * (u + 1) ^ d) := by
          have heq : q₁ + (t + 1) + 1 = u + 1 := by dsimp [u]; omega
          rw [heq, Nat.pow_succ 2 t]; ac_rfl
        have h1 : 2 ^ t * (2 * (u + 1) ^ d) ≤ 2 ^ t * (3 * u ^ d) :=
          Nat.mul_le_mul_left (2 ^ t) htwo
        have h2 : 2 ^ t * (3 * u ^ d) = 3 * (2 ^ t * (q₁ + t + 1) ^ d) := by
          dsimp [u]; ac_rfl
        have h3 : 3 * (2 ^ t * (q₁ + t + 1) ^ d) ≤ 3 * (3 ^ t * (q₁ + 1) ^ d) :=
          Nat.mul_le_mul_left 3 ih
        have h4 : 3 * (3 ^ t * (q₁ + 1) ^ d) = 3 ^ (t + 1) * (q₁ + 1) ^ d := by
          rw [Nat.pow_succ 3 t]; ac_rfl
        rw [hL_eq]
        exact Nat.le_trans h1 (by rw [h2]; exact Nat.le_trans h3 (by rw [h4]; exact Nat.le_refl _))
    have hA₀_pos : 1 ≤ A₀ := by
      have hCK : 1 ≤ (C * K + 1) ^ d := Nat.pow_pos (by omega)
      have h2nM : 1 ≤ 2 * n * M₁ := Nat.mul_pos (by omega) hM1
      dsimp [A₀]
      exact Nat.mul_pos h2nM hCK
    have hAq₁_pos : 1 ≤ A₀ * (q₁ + 1) ^ d :=
      Nat.mul_pos hA₀_pos (Nat.pow_pos (by omega))
    have hs_lt : A₀ * (q₁ + 1) ^ d < 2 ^ s := (pow2_len2_bounds hAq₁_pos).2.2
    have hpow_q : A₀ * (q + 1) ^ d < 2 ^ (q + 1) := by
      let t := 3 * s + k
      have hst := hstep_t t
      have hqt : q₁ + t + 1 = q + 1 := by dsimp [t]; omega
      rw [hqt] at hst
      have hm1 : 2 ^ t * (A₀ * (q + 1) ^ d) ≤ 3 ^ t * (A₀ * (q₁ + 1) ^ d) := by
        have hL : 2 ^ t * (A₀ * (q + 1) ^ d) = A₀ * (2 ^ t * (q + 1) ^ d) := by ac_rfl
        have hR : 3 ^ t * (A₀ * (q₁ + 1) ^ d) = A₀ * (3 ^ t * (q₁ + 1) ^ d) := by ac_rfl
        rw [hL, hR]
        exact Nat.mul_le_mul_left A₀ hst
      have hm2 : 3 ^ t * (A₀ * (q₁ + 1) ^ d) < 3 ^ t * 2 ^ s :=
        Nat.mul_lt_mul_of_pos_left hs_lt (Nat.pow_pos (by decide))
      have h3t_le : 3 ^ t * 2 ^ s ≤ 2 ^ t * 2 ^ (q + 1) := by
        have h3s : 3 ^ (3 * s) * 2 ^ s ≤ 2 ^ (3 * s) * 2 ^ (3 * s) := by
          have h54 : (3 ^ 3 * 2) ^ s ≤ (2 ^ 3 * 2 ^ 3) ^ s :=
            Nat.pow_le_pow_left (by decide : 3 ^ 3 * 2 ≤ 2 ^ 3 * 2 ^ 3) s
          rw [Nat.mul_pow, ← Nat.pow_mul 3 3 s, Nat.mul_pow, ← Nat.pow_mul 2 3 s] at h54
          exact h54
        have h3k : 3 ^ k ≤ 2 ^ k * 2 ^ k := by
          have h34 : 3 ^ k ≤ (2 * 2) ^ k := Nat.pow_le_pow_left (by decide : 3 ≤ 2 * 2) k
          rw [Nat.mul_pow] at h34
          exact h34
        have hm := Nat.mul_le_mul h3s h3k
        have hL : (3 ^ (3 * s) * 2 ^ s) * 3 ^ k = 3 ^ t * 2 ^ s := by
          dsimp [t]; rw [Nat.pow_add 3]; ac_rfl
        have hR1 : (2 ^ (3 * s) * 2 ^ (3 * s)) * (2 ^ k * 2 ^ k) = 2 ^ t * 2 ^ t := by
          dsimp [t]; rw [Nat.pow_add 2 (3 * s) k]; ac_rfl
        have hR2 : 2 ^ t * 2 ^ t ≤ 2 ^ t * 2 ^ (q + 1) := by
          apply Nat.mul_le_mul_left (2 ^ t)
          exact Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega)
        rw [← hL]
        exact Nat.le_trans hm (by rw [hR1]; exact hR2)
      have hfull : 2 ^ t * (A₀ * (q + 1) ^ d) < 2 ^ t * 2 ^ (q + 1) :=
        Nat.lt_of_le_of_lt hm1 (Nat.lt_of_lt_of_le hm2 h3t_le)
      exact Nat.lt_of_mul_lt_mul_left hfull
    have hL_lt : L < K * (q + 1) := by
      have hdiv : K * q + L % K = L := Nat.div_add_mod L K
      have hmod : L % K < K := Nat.mod_lt L hK_pos
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hCL_le : C * L + 1 ≤ (C * K + 1) * (q + 1) := by
      have h1 : C * L ≤ C * (K * (q + 1)) := Nat.mul_le_mul_left C (by omega)
      have h2 : C * (K * (q + 1)) + 1 ≤ C * K * (q + 1) + (q + 1) := by
        rw [← Nat.mul_assoc C K (q + 1)]
        omega
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2n_le : 2 * n + C * L ≤ 2 * n * (C * L + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have h1 : C * L ≤ 2 * n * (C * L) := Nat.le_mul_of_pos_left (C * L) (by omega)
      omega
    have hpoly_le : M₁ * (C * L + 1) ^ B * (2 * n + C * L) ≤ A₀ * (q + 1) ^ d := by
      have h1 : M₁ * (C * L + 1) ^ B * (2 * n + C * L) ≤
          2 * n * M₁ * (C * L + 1) ^ d := by
        have hm := Nat.mul_le_mul_left (M₁ * (C * L + 1) ^ B) h2n_le
        have hR : M₁ * (C * L + 1) ^ B * (2 * n * (C * L + 1)) =
            2 * n * M₁ * (C * L + 1) ^ d := by
          dsimp [d]; rw [Nat.pow_succ (C * L + 1) B]; ac_rfl
        rwa [hR] at hm
      have h2 : 2 * n * M₁ * (C * L + 1) ^ d ≤ 2 * n * M₁ * ((C * K + 1) * (q + 1)) ^ d :=
        Nat.mul_le_mul_left (2 * n * M₁) (Nat.pow_le_pow_left hCL_le d)
      have h3 : 2 * n * M₁ * ((C * K + 1) * (q + 1)) ^ d = A₀ * (q + 1) ^ d := by
        dsimp [A₀]; rw [Nat.mul_pow]; ac_rfl
      exact Nat.le_trans h1 (by rw [← h3]; exact h2)
    have hfin_lt : M₁ * (C * L + 1) ^ B * (2 * n + C * L) * R' ^ (C * L) <
        2 ^ (L + 1) * (2 * D) ^ (C * L) := by
      have hm1 : M₁ * (C * L + 1) ^ B * (2 * n + C * L) < 2 ^ (q + 1) :=
        Nat.lt_of_le_of_lt hpoly_le hpow_q
      have hR'pos : 0 < R' ^ (C * L) := Nat.pow_pos (by omega)
      have hm2 : M₁ * (C * L + 1) ^ B * (2 * n + C * L) * R' ^ (C * L) <
          2 ^ (q + 1) * R' ^ (C * L) :=
        Nat.mul_lt_mul_of_pos_right hm1 hR'pos
      have hKL_eq : R' ^ (C * L) = K ^ L := by dsimp [K]; rw [← Nat.pow_mul]
      have hAL_eq : (2 * D) ^ (C * L) = A ^ L := by dsimp [A]; rw [← Nat.pow_mul]
      have hbound_KL := hKL_bound L
      have hm3 : 2 ^ (q + 1) * K ^ L ≤ 2 ^ (L + 1) * A ^ L := by
        have hL : 2 ^ (q + 1) * K ^ L = 2 * (2 ^ q * K ^ L) := by
          rw [Nat.pow_succ 2 q]; ac_rfl
        have hR : 2 ^ (L + 1) * A ^ L = 2 * (2 ^ L * A ^ L) := by
          rw [Nat.pow_succ 2 L]; ac_rfl
        rw [hL, hR]
        exact Nat.mul_le_mul_left 2 hbound_KL
      rw [hKL_eq] at hm2
      rw [hKL_eq, hAL_eq]
      exact Nat.lt_of_lt_of_le hm2 hm3
    exact hfinite L S hlen hcov hfin_lt
  refine ⟨hpart12, ?_, ?_⟩
  · intro n C p q r hn hC hq hpq hdens
    obtain ⟨D, R, hD, hDR, hDq3p, hband⟩ :=
      (supercritical_band_nonempty_and_rational_witness C hC).2 p q hq hpq
    have hR_pos : 1 ≤ R := by omega
    have hpoly : ∀ t m : Nat, D ^ m * 3 ^ oddCount m (iterT t n) ≤ 3 ^ r * (m + 1) ^ 0 * R ^ m := by
      intro t m
      have hpow_q : (D ^ m * 3 ^ oddCount m (iterT t n)) ^ q ≤ (3 ^ r * R ^ m) ^ q := by
        have hL : (D ^ m * 3 ^ oddCount m (iterT t n)) ^ q =
            D ^ (m * q) * 3 ^ (q * oddCount m (iterT t n)) := by
          rw [Nat.mul_pow, ← Nat.pow_mul D m q, ← Nat.pow_mul 3 (oddCount m (iterT t n)) q,
            Nat.mul_comm (oddCount m (iterT t n)) q]
        have h3_le : 3 ^ (q * oddCount m (iterT t n)) ≤ 3 ^ (p * m + r) :=
          Nat.pow_le_pow_right (by decide) (hdens t m)
        have h1 : D ^ (m * q) * 3 ^ (q * oddCount m (iterT t n)) ≤
            D ^ (m * q) * 3 ^ (p * m + r) :=
          Nat.mul_le_mul_left (D ^ (m * q)) h3_le
        have h2 : D ^ (m * q) * 3 ^ (p * m + r) = 3 ^ r * (D ^ q * 3 ^ p) ^ m := by
          rw [Nat.pow_add 3 (p * m) r, Nat.mul_pow,
            ← Nat.pow_mul D q m, ← Nat.pow_mul 3 p m, Nat.mul_comm q m]
          ac_rfl
        have h3 : 3 ^ r * (D ^ q * 3 ^ p) ^ m ≤ 3 ^ r * (R ^ q) ^ m :=
          Nat.mul_le_mul_left (3 ^ r) (Nat.pow_le_pow_left hDq3p m)
        have h4 : 3 ^ r * (R ^ q) ^ m ≤ (3 ^ r * R ^ m) ^ q := by
          have h3r_le : 3 ^ r ≤ (3 ^ r) ^ q := self_le_pow hq
          rw [Nat.mul_pow, ← Nat.pow_mul R q m, ← Nat.pow_mul R m q, Nat.mul_comm q m]
          exact Nat.mul_le_mul_right (R ^ (m * q)) h3r_le
        rw [hL]
        exact Nat.le_trans h1 (by rw [h2]; exact Nat.le_trans h3 h4)
      rcases Nat.lt_or_ge (3 ^ r * R ^ m) (D ^ m * 3 ^ oddCount m (iterT t n)) with hbad | hok
      · have hlt_q := pow_lt_pow_left_s4c2 hbad hq
        omega
      · simpa [Nat.pow_zero, Nat.mul_one] using hok
    exact (hpart12 hn (Nat.pow_pos (by decide)) hC hD hR_pos hband hpoly).2
  · intro n M₁ B hn hM1 hpoly
    have h25 : 5 ^ 3 < 2 * (2 * 2) ^ 3 := by decide
    refine ⟨h25, (hpart12 hn hM1 (by decide) (by decide) (by decide) h25 hpoly).2⟩

-- ============================================================================
-- Section 3: S4-C2b.1 — Monotone Surplus Orbit & `bitPack` Exclusion
-- ============================================================================

private theorem pow3_odd_s4c2 (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem euclid_pow2_dvd_s4c2 : ∀ (L S z : Nat), 2 ^ L ∣ 3 ^ S * z → 2 ^ L ∣ z := by
  intro L
  induction L with
  | zero => intro _ z _; exact Nat.one_dvd z
  | succ L ih =>
    intro S z hdvd
    rcases hdvd with ⟨q, hq⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ L) 2] at hq
    have hmod : (3 ^ S * z) % 2 = 0 := by rw [hq, Nat.mul_assoc]; omega
    have h3odd := pow3_odd_s4c2 S
    have hz_even : z % 2 = 0 := by
      have hm := Nat.mul_mod (3 ^ S) z 2
      rw [hmod, h3odd, Nat.one_mul] at hm
      omega
    have hz2 : z = 2 * (z / 2) := by omega
    rw [hz2, Nat.mul_left_comm (3 ^ S) 2 (z / 2), Nat.mul_assoc 2 (2 ^ L) q] at hq
    have hL_eq : 2 ^ L * q = 3 ^ S * (z / 2) := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq.symm
    obtain ⟨r, hr⟩ := ih S (z / 2) ⟨q, hL_eq.symm⟩
    refine ⟨r, ?_⟩
    rw [hz2, hr, Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc]

private theorem iterT_eq_of_parity_window_s4c2 {n t₁ t₂ L : Nat}
    (hlt1 : iterT t₁ n < 2 ^ L) (hlt2 : iterT t₂ n < 2 ^ L)
    (hpar : ∀ j : Nat, j < L → parity (t₁ + j) n = parity (t₂ + j) n) :
    iterT t₂ n = iterT t₁ n := by
  let x := iterT t₁ n
  let y := iterT t₂ n
  have hpar_xy : ∀ j : Nat, j < L → parity j x = parity j y := by
    intro j hj
    dsimp only [x, y]
    unfold parity
    rw [← iterT_add t₁ j n, ← iterT_add t₂ j n]
    exact hpar j hj
  obtain ⟨hS, hC⟩ := oddCount_and_correction_eq_of_parity_eq L x y hpar_xy
  have hid1 := trajectory_identity L x
  have hid2 := trajectory_identity L y
  rw [hS, hC] at hid1
  have h2L_pos : 0 < 2 ^ L := Nat.pow_pos (by decide)
  rcases Nat.lt_or_ge x y with hxy | hyx
  · have h2le : 2 ^ L * iterT L x ≤ 2 ^ L * iterT L y := by
      have hmul : 3 ^ oddCount L y * x ≤ 3 ^ oddCount L y * y :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hxy)
      omega
    have hL_le : iterT L x ≤ iterT L y := Nat.le_of_mul_le_mul_left h2le h2L_pos
    have hdiff_eq : 2 ^ L * (iterT L y - iterT L x) = 3 ^ oddCount L y * (y - x) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      omega
    have hdvd : 2 ^ L ∣ y - x :=
      euclid_pow2_dvd_s4c2 L (oddCount L y) (y - x) ⟨iterT L y - iterT L x, hdiff_eq.symm⟩
    have hsub_zero : y - x = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have h1 : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right (2 ^ L) (by omega)
        omega
    dsimp only [x, y] at hxy hsub_zero
    omega
  · have h2le : 2 ^ L * iterT L y ≤ 2 ^ L * iterT L x := by
      have hmul : 3 ^ oddCount L y * y ≤ 3 ^ oddCount L y * x :=
        Nat.mul_le_mul_left _ hyx
      omega
    have hL_le : iterT L y ≤ iterT L x := Nat.le_of_mul_le_mul_left h2le h2L_pos
    have hdiff_eq : 2 ^ L * (iterT L x - iterT L y) = 3 ^ oddCount L y * (x - y) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      omega
    have hdvd : 2 ^ L ∣ x - y :=
      euclid_pow2_dvd_s4c2 L (oddCount L y) (x - y) ⟨iterT L x - iterT L y, hdiff_eq.symm⟩
    have hsub_zero : x - y = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have h1 : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right (2 ^ L) (by omega)
        omega
    dsimp only [x, y] at hyx hsub_zero
    omega

private theorem filter_length_lt_of_mem_s4c2 {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (a : α), a ∈ xs → p a = false → (xs.filter p).length < xs.length := by
  intro xs
  induction xs with
  | nil => intro _ hmem _; simp at hmem
  | cons x xs ih =>
    intro a hmem hpa
    have hle : (xs.filter p).length ≤ xs.length := by
      clear ih hmem hpa a
      induction xs with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.filter_cons]
        cases hpy : p y
        · simp only [hpy, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · simp only [hpy, ↓reduceIte, List.length_cons]; omega
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have hlt := ih a htl hpa
      simp only [List.filter_cons]
      cases hpx : p x
      · simp only [hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [hpx, ↓reduceIte, List.length_cons]; omega

private theorem mem_filter_of_mem_s4c2 {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (a : α), a ∈ xs → p a = true → a ∈ xs.filter p := by
  intro xs
  induction xs with
  | nil => intro _ hmem _; simp at hmem
  | cons x xs ih =>
    intro a hmem hpa
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.filter_cons, hpa]
    · simp only [List.filter_cons]
      cases p x
      · exact ih a htl hpa
      · exact List.mem_cons_of_mem _ (ih a htl hpa)

private theorem list_pigeonhole_nat_s4c2 :
    ∀ P : Nat, ∀ (S : List Nat) (f : Nat → Nat),
      S.length ≤ P → (∀ t : Nat, t ≤ P → f t ∈ S) →
      ∃ t₁ t₂ : Nat, t₁ < t₂ ∧ t₂ ≤ P ∧ f t₁ = f t₂ := by
  intro P
  induction P with
  | zero =>
    intro S f hlen hmem
    have hnil : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hm := hmem 0 (by omega)
    rw [hnil] at hm
    simp at hm
  | succ P ih =>
    intro S f hlen hmem
    by_cases hhit : ∃ t : Nat, t ≤ P ∧ f t = f (P + 1)
    · rcases hhit with ⟨t, htP, hfeq⟩
      exact ⟨t, P + 1, by omega, by omega, hfeq⟩
    · let p : Nat → Bool := fun x => !decide (x = f (P + 1))
      let S' := S.filter p
      have hm_end : f (P + 1) ∈ S := hmem (P + 1) (by omega)
      have hp_false : p (f (P + 1)) = false := by simp [p]
      have hlt_len : S'.length < S.length :=
        filter_length_lt_of_mem_s4c2 p S (f (P + 1)) hm_end hp_false
      have hlen' : S'.length ≤ P := by omega
      have hmem' : ∀ t : Nat, t ≤ P → f t ∈ S' := by
        intro t htP
        have hne : f t ≠ f (P + 1) := fun heq => hhit ⟨t, htP, heq⟩
        have hpt : p (f t) = true := by simp [p, hne]
        exact mem_filter_of_mem_s4c2 p S (f t) (hmem t (by omega)) hpt
      obtain ⟨t₁, t₂, hlt, hle, heq⟩ := ih S' f hlen' hmem'
      exact ⟨t₁, t₂, hlt, by omega, heq⟩

private theorem bitPack_eq_imp_parity_eq_s4c2 :
    ∀ L t₁ t₂ n : Nat,
      bitPack L t₁ n = bitPack L t₂ n →
      ∀ j : Nat, j < L → parity (t₁ + j) n = parity (t₂ + j) n := by
  intro L
  induction L with
  | zero => intro _ _ _ _ j hj; omega
  | succ L ih =>
    intro t₁ t₂ n hpack j hj
    simp only [bitPack] at hpack
    have hp1 : parity t₁ n < 2 := by unfold parity; omega
    have hp2 : parity t₂ n < 2 := by unfold parity; omega
    have hp_eq : parity t₁ n = parity t₂ n := by omega
    have htail_eq : bitPack L (t₁ + 1) n = bitPack L (t₂ + 1) n := by omega
    cases j with
    | zero => simpa using hp_eq
    | succ j' =>
      have hj' : j' < L := by omega
      have h1 : t₁ + (j' + 1) = (t₁ + 1) + j' := by omega
      have h2 : t₂ + (j' + 1) = (t₂ + 1) + j' := by omega
      rw [h1, h2]
      exact ih (t₁ + 1) (t₂ + 1) n htail_eq j' hj'

/-- **S4-C2b.1 (Monotone-Surplus Orbit Bound & `bitPack` Pigeonhole Exclusion)**:
    Generalizes Module 57 Part 1b from `(m + 1)^B` to any monotone `f : Nat → Nat`. -/
theorem monotone_surplus_orbit_and_bitPack_exclusion
    {n : Nat} (_hn : 1 ≤ n) (f : Nat → Nat) (hf_mono : ∀ a b : Nat, a ≤ b → f a ≤ f b)
    (hsurp : ∀ t m : Nat, 3 ^ oddCount m (iterT t n) ≤ f m * 2 ^ m) :
    (∀ m t : Nat, 2 * correctionTerm m (iterT t n) ≤ m * f m * 2 ^ m) ∧
    (∀ k : Nat, 2 * iterT k n ≤ f k * (2 * n + k)) ∧
    (∀ (S : List Nat) (L P : Nat), S.length ≤ P →
      (∀ t : Nat, t ≤ P → bitPack L t n ∈ S) →
      f P * (2 * n + P) < 2 ^ (L + 1) →
      EventuallyPeriodicParity n) := by
  have hC : ∀ m t : Nat, 2 * correctionTerm m (iterT t n) ≤ m * f m * 2 ^ m := by
    intro m
    induction m with
    | zero =>
      intro t
      simp [correctionTerm]
    | succ m ih =>
      intro t
      have hadd := correctionTerm_add 1 m (iterT t n)
      have h1m : 1 + m = m + 1 := Nat.add_comm 1 m
      rw [h1m] at hadd
      have hT1 : iterT 1 (iterT t n) = iterT (t + 1) n := by rw [iterT_add t 1 n]
      rw [hT1] at hadd
      have hih := ih (t + 1)
      have hfm := hsurp (t + 1) m
      have hf_step : f m ≤ f (m + 1) := hf_mono m (m + 1) (by omega)
      by_cases hp0 : parity 0 (iterT t n) = 0
      · have hC1 : correctionTerm 1 (iterT t n) = 0 := by simp [correctionTerm, hp0]
        rw [hC1, Nat.mul_zero, Nat.zero_add, Nat.pow_one] at hadd
        have h2m : 2 * correctionTerm (m + 1) (iterT t n) =
            2 * (2 * correctionTerm m (iterT (t + 1) n)) := by rw [hadd]
        have hstep : 2 * (2 * correctionTerm m (iterT (t + 1) n)) ≤ m * f m * 2 ^ (m + 1) := by
          have h2pow : 2 * (m * f m * 2 ^ m) = m * f m * 2 ^ (m + 1) := by
            rw [Nat.pow_succ 2 m]; ac_rfl
          omega
        have hmono1 : m * f m * 2 ^ (m + 1) ≤ (m + 1) * f m * 2 ^ (m + 1) :=
          Nat.mul_le_mul_right (2 ^ (m + 1)) (Nat.mul_le_mul_right (f m) (by omega))
        have hmono2 : (m + 1) * f m * 2 ^ (m + 1) ≤ (m + 1) * f (m + 1) * 2 ^ (m + 1) :=
          Nat.mul_le_mul_right (2 ^ (m + 1)) (Nat.mul_le_mul_left (m + 1) hf_step)
        exact Nat.le_trans (by rw [h2m]; exact hstep) (Nat.le_trans hmono1 hmono2)
      · have hp1 : parity 0 (iterT t n) = 1 := by unfold parity at hp0 ⊢; omega
        have hC1 : correctionTerm 1 (iterT t n) = 1 := by simp [correctionTerm, hp1]
        rw [hC1, Nat.mul_one, Nat.pow_one] at hadd
        have h2m : 2 * correctionTerm (m + 1) (iterT t n) =
            2 * 3 ^ oddCount m (iterT (t + 1) n) + 2 * (2 * correctionTerm m (iterT (t + 1) n)) := by
          rw [hadd]; omega
        have hterm1 : 2 * 3 ^ oddCount m (iterT (t + 1) n) ≤ f m * 2 ^ (m + 1) := by
          have h2pow : 2 * (f m * 2 ^ m) = f m * 2 ^ (m + 1) := by
            rw [Nat.pow_succ 2 m]; ac_rfl
          omega
        have hterm2 : 2 * (2 * correctionTerm m (iterT (t + 1) n)) ≤ m * f m * 2 ^ (m + 1) := by
          have h2pow : 2 * (m * f m * 2 ^ m) = m * f m * 2 ^ (m + 1) := by
            rw [Nat.pow_succ 2 m]; ac_rfl
          omega
        have hsum_eq : f m * 2 ^ (m + 1) + m * f m * 2 ^ (m + 1) = (m + 1) * f m * 2 ^ (m + 1) := by
          have hm1 : 1 * (f m * 2 ^ (m + 1)) + m * (f m * 2 ^ (m + 1)) =
              (1 + m) * (f m * 2 ^ (m + 1)) := by rw [Nat.add_mul]
          rw [Nat.one_mul, Nat.add_comm 1 m] at hm1
          have hR1 : m * f m * 2 ^ (m + 1) = m * (f m * 2 ^ (m + 1)) := by ac_rfl
          have hR2 : (m + 1) * f m * 2 ^ (m + 1) = (m + 1) * (f m * 2 ^ (m + 1)) := by ac_rfl
          rw [hR1, hR2, ← hm1]
        have hmono2 : (m + 1) * f m * 2 ^ (m + 1) ≤ (m + 1) * f (m + 1) * 2 ^ (m + 1) :=
          Nat.mul_le_mul_right (2 ^ (m + 1)) (Nat.mul_le_mul_left (m + 1) hf_step)
        rw [h2m]
        exact Nat.le_trans (Nat.add_le_add hterm1 hterm2) (Nat.le_trans (Nat.le_of_eq hsum_eq) hmono2)
  have horb : ∀ k : Nat, 2 * iterT k n ≤ f k * (2 * n + k) := by
    intro k
    have hid := trajectory_identity k n
    have hS := hsurp 0 k
    simp only [iterT] at hS
    have hCk := hC k 0
    simp only [iterT] at hCk
    have hmul2 : 2 ^ k * (2 * iterT k n) = 2 * 3 ^ oddCount k n * n + 2 * correctionTerm k n := by
      have hL : 2 * 3 ^ oddCount k n * n + 2 * correctionTerm k n =
          2 * (3 ^ oddCount k n * n + correctionTerm k n) := by
        rw [Nat.mul_add, ← Nat.mul_assoc]
      rw [hL, ← hid]; ac_rfl
    have hterm1 : 2 * 3 ^ oddCount k n * n ≤ f k * (2 * n) * 2 ^ k := by
      have hm := Nat.mul_le_mul_left (2 * n) hS
      have hL : 2 * 3 ^ oddCount k n * n = 2 * n * 3 ^ oddCount k n := by ac_rfl
      have hR : f k * (2 * n) * 2 ^ k = 2 * n * (f k * 2 ^ k) := by ac_rfl
      rw [hL, hR]
      exact hm
    have hterm2 : 2 * correctionTerm k n ≤ f k * k * 2 ^ k := by
      have hR : f k * k * 2 ^ k = k * f k * 2 ^ k := by ac_rfl
      rw [hR]
      exact hCk
    have hsum : 2 ^ k * (2 * iterT k n) ≤ 2 ^ k * (f k * (2 * n + k)) := by
      have hR : 2 ^ k * (f k * (2 * n + k)) = f k * (2 * n) * 2 ^ k + f k * k * 2 ^ k := by
        rw [Nat.mul_add (f k) (2 * n) k, Nat.mul_add (2 ^ k),
          Nat.mul_comm (2 ^ k) (f k * (2 * n)), Nat.mul_comm (2 ^ k) (f k * k)]
      rw [hR, hmul2]
      exact Nat.add_le_add hterm1 hterm2
    exact Nat.le_of_mul_le_mul_left hsum (Nat.pow_pos (by decide))
  refine ⟨hC, horb, fun S L P hlen hcov hlt => ?_⟩
  have hlt_k : ∀ k : Nat, k ≤ P → iterT k n < 2 ^ L := by
    intro k hkP
    have hk_bound := horb k
    have hmono : f k * (2 * n + k) ≤ f P * (2 * n + P) :=
      Nat.mul_le_mul (hf_mono k P hkP) (by omega)
    have h2lt : 2 * iterT k n < 2 * 2 ^ L := by
      have hL1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [← hL1]
      exact Nat.lt_of_le_of_lt (Nat.le_trans hk_bound hmono) hlt
    omega
  obtain ⟨t₁, t₂, ht12, ht2P, hpack⟩ :=
    list_pigeonhole_nat_s4c2 P S (fun t => bitPack L t n) hlen hcov
  have hpar := bitPack_eq_imp_parity_eq_s4c2 L t₁ t₂ n hpack
  have heq := iterT_eq_of_parity_window_s4c2 (hlt_k t₁ (by omega)) (hlt_k t₂ ht2P) hpar
  have hp_eq : t₁ + (t₂ - t₁) = t₂ := by omega
  exact (evPer_parity_iff_evPer_orbit n).mpr ⟨t₁, t₂ - t₁, by omega, by rw [hp_eq]; exact heq⟩

-- ============================================================================
-- Section 4: S4-C2b.2 — Heavy Blocks & `B ≥ 1` Phase-Transition Obstruction
-- ============================================================================

/-- Explicit heavy-block concatenation in base `256` built from `HeavyWords 8 5`. -/
def heavyBlocks : Nat → List Nat
  | 0 => [0]
  | q + 1 => ((HeavyWords 8 5).map (fun b => (heavyBlocks q).map (fun rest => b + 256 * rest))).flatten

private def pascalTail : Nat → Nat → Nat
  | L, 0 => 2 ^ L
  | 0, _ + 1 => 0
  | L + 1, s + 1 => pascalTail L (s + 1) + pascalTail L s

private theorem filter_length_eq_sumUpTo (p : Nat → Bool) (N : Nat) :
    ((List.range N).filter p).length = sumUpTo (fun w => if p w then 1 else 0) N := by
  induction N with
  | zero => simp [sumUpTo]
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append, sumUpTo, ih]
    cases hp : p N <;> simp [hp]

private theorem sumUpTo_double_s4c2 (g : Nat → Nat) (N : Nat) :
    sumUpTo g (2 * N) = sumUpTo (fun u => g (2 * u) + g (2 * u + 1)) N := by
  induction N with
  | zero => simp [sumUpTo]
  | succ N ih =>
    have h2 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
    rw [h2, sumUpTo, sumUpTo, sumUpTo, ih]
    omega

private theorem sumUpTo_add_s4c2 (f g : Nat → Nat) (N : Nat) :
    sumUpTo (fun u => f u + g u) N = sumUpTo f N + sumUpTo g N := by
  induction N with
  | zero => simp [sumUpTo]
  | succ N ih =>
    simp only [sumUpTo, ih]
    omega

private theorem sumUpTo_congr_s4c2 (f g : Nat → Nat) (N : Nat)
    (h : ∀ u : Nat, u < N → f u = g u) : sumUpTo f N = sumUpTo g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumUpTo]
    rw [ih (fun u hu => h u (by omega)), h N (by omega)]

private theorem heavyWords_length_eq_pascalTail (L s : Nat) :
    (HeavyWords L s).length = pascalTail L s := by
  induction L generalizing s with
  | zero =>
    cases s with
    | zero =>
      unfold HeavyWords pascalTail
      rw [List.range_succ, List.range_zero, List.nil_append, List.filter_cons]
      simp [hammingWeight_zero]
    | succ s' =>
      unfold HeavyWords pascalTail
      rw [List.range_succ, List.range_zero, List.nil_append, List.filter_cons]
      simp [hammingWeight_zero]
  | succ L ih =>
    cases s with
    | zero =>
      unfold HeavyWords pascalTail
      have hall : ((List.range (2 ^ (L + 1))).filter (fun w => decide (0 ≤ hammingWeight w))).length =
          (List.range (2 ^ (L + 1))).length := by
        rw [filter_length_eq_sumUpTo]
        have hones : sumUpTo (fun w => if decide (0 ≤ hammingWeight w) then 1 else 0) (2 ^ (L + 1)) =
            sumUpTo (fun _ => 1) (2 ^ (L + 1)) := by
          apply sumUpTo_congr_s4c2
          intro u _
          simp
        have hsum1 : ∀ N : Nat, sumUpTo (fun _ => 1) N = N := by
          intro N
          induction N with
          | zero => simp [sumUpTo]
          | succ N ihn => simp [sumUpTo, ihn]
        rw [hones, hsum1, List.length_range]
      rw [hall, List.length_range]
    | succ s' =>
      unfold HeavyWords
      rw [filter_length_eq_sumUpTo, Nat.pow_succ 2 L, Nat.mul_comm (2 ^ L) 2, sumUpTo_double_s4c2]
      have hcongr :
          sumUpTo (fun u =>
            (if decide (s' + 1 ≤ hammingWeight (2 * u)) then 1 else 0) +
            (if decide (s' + 1 ≤ hammingWeight (2 * u + 1)) then 1 else 0)) (2 ^ L) =
          sumUpTo (fun u =>
            (if decide (s' + 1 ≤ hammingWeight u) then 1 else 0) +
            (if decide (s' ≤ hammingWeight u) then 1 else 0)) (2 ^ L) := by
        apply sumUpTo_congr_s4c2
        intro u _
        rw [hammingWeight_two_mul, hammingWeight_two_mul_add_one]
        by_cases h1 : s' + 1 ≤ hammingWeight u <;> by_cases h2 : s' ≤ hammingWeight u <;>
          simp [h1, h2] <;> omega
      rw [hcongr, sumUpTo_add_s4c2]
      have hs1 : sumUpTo (fun u => if decide (s' + 1 ≤ hammingWeight u) then 1 else 0) (2 ^ L) =
          (HeavyWords L (s' + 1)).length := by
        unfold HeavyWords; rw [filter_length_eq_sumUpTo]
      have hs0 : sumUpTo (fun u => if decide (s' ≤ hammingWeight u) then 1 else 0) (2 ^ L) =
          (HeavyWords L s').length := by
        unfold HeavyWords; rw [filter_length_eq_sumUpTo]
      rw [hs1, hs0, ih (s' + 1), ih s', pascalTail]

private theorem mem_heavyWords_iff_s4c2 (L s w : Nat) :
    w ∈ HeavyWords L s ↔ w < 2 ^ L ∧ s ≤ hammingWeight w := by
  unfold HeavyWords
  rw [List.mem_filter, List.mem_range]
  simp

private theorem nodup_filter_s4c2 {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup := by
  intro xs hnd
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd
    have htl := ih hnd.2
    simp only [List.filter_cons]
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]
      exact htl
    · simp only [List.filter_cons, hpx, ↓reduceIte]
      rw [List.Nodup, List.pairwise_cons]
      refine ⟨fun y hy heq => ?_, htl⟩
      rw [List.mem_filter] at hy
      exact hnd.1 y hy.1 heq

private theorem nodup_map_s4c2 {α β : Type} (f : α → β) (hinj : ∀ x y : α, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup := by
  intro xs hnd
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd
    rw [List.map_cons, List.Nodup, List.pairwise_cons]
    refine ⟨fun y hy heq => ?_, ih hnd.2⟩
    rcases List.mem_map.mp hy with ⟨x', hx', rfl⟩
    exact hnd.1 x' hx' (hinj x x' heq)

private theorem nodup_append_s4c2 {α : Type} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ x ∈ xs, x ∉ ys) → (xs ++ ys).Nodup := by
  intro xs ys hxs hys hdisj
  induction xs with
  | nil => simpa using hys
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at hxs
    rw [List.cons_append, List.Nodup, List.pairwise_cons]
    refine ⟨fun y hy heq => ?_, ih hxs.2 (fun z hz => hdisj z (List.mem_cons_of_mem x hz))⟩
    rcases List.mem_append.mp hy with hy1 | hy2
    · exact hxs.1 y hy1 heq
    · exact hdisj x (List.mem_cons_self x xs) (by simpa [heq] using hy2)

private theorem nodup_flatten_map_s4c2 {α β : Type} (f : α → List β) :
    ∀ {xs : List α}, xs.Nodup →
      (∀ x ∈ xs, (f x).Nodup) →
      (∀ x y : α, x ∈ xs → y ∈ xs → x ≠ y → ∀ z : β, z ∈ f x → z ∉ f y) →
      (xs.map f).flatten.Nodup := by
  intro xs hnd hfx hdisj
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.Nodup, List.pairwise_cons] at hnd
    simp only [List.map_cons, List.flatten_cons]
    apply nodup_append_s4c2
    · exact hfx x (List.mem_cons_self _ _)
    · exact ih hnd.2 (fun y hy => hfx y (List.mem_cons_of_mem _ hy))
        (fun a b ha hb => hdisj a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))
    · intro z hz hz_flat
      rcases List.mem_flatten.mp hz_flat with ⟨l, hl, hzl⟩
      rcases List.mem_map.mp hl with ⟨y, hy, rfl⟩
      have hne : x ≠ y := hnd.1 y hy
      exact hdisj x y (List.mem_cons_self _ _) (List.mem_cons_of_mem _ hy) hne z hz hzl

private theorem length_flatten_map_const_s4c2 {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (hk : ∀ x ∈ xs, (f x).length = k) :
    (xs.map f).flatten.length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    rw [hk x (List.mem_cons_self _ _), ih (fun y hy => hk y (List.mem_cons_of_mem _ hy))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm k]

private theorem nodup_subset_length_le_s4c2 :
    ∀ (xs ys : List Nat), xs.Nodup → (∀ x : Nat, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro ys _ _; simp
  | cons x xs ih =>
    intro ys hnd hsub
    rw [List.Nodup, List.pairwise_cons] at hnd
    have hx_mem : x ∈ ys := hsub x (List.mem_cons_self _ _)
    let p : Nat → Bool := fun y => !decide (y = x)
    let ys' := ys.filter p
    have hlt_len : ys'.length < ys.length :=
      filter_length_lt_of_mem_s4c2 p ys x hx_mem (by simp [p])
    have hsub' : ∀ z : Nat, z ∈ xs → z ∈ ys' := by
      intro z hz
      have hne : x ≠ z := hnd.1 z hz
      have hpt : p z = true := by simp [p, Ne.symm hne]
      exact mem_filter_of_mem_s4c2 p ys z (hsub z (List.mem_cons_of_mem _ hz)) hpt
    have hle := ih ys' hnd.2 hsub'
    simp only [List.length_cons]
    omega

/-- **S4-C2b.2 (`B ≥ 1` Polynomial Deviation `HeavyWords` Phase-Transition Obstruction)**:
    1. `(HeavyWords 8 5).length = 93`, `(heavyBlocks q).length = 93 ^ q`, `(heavyBlocks q).Nodup`.
    2. `2 ^ (6 * q) ≤ 93 ^ q ≤ (HeavyWords (8 * q) (5 * q)).length` alongside Shannon's upper
       bound `84375 ^ q * (HeavyWords (8 * q) (5 * q)).length ≤ 16777216 ^ q`.
    3. For every `1 ≤ q, 1 ≤ B, 1 ≤ M₁, 1 ≤ n`, letting `P := (HeavyWords (8 * q) (5 * q)).length`:
       `2 ^ (8 * q + 1) < (P + 1) ^ (B + 1) < M₁ * (P + 1) ^ B * (2 * n + P)`.
    4. For `1 ≤ q, 2 ≤ B`: `2 ^ (8 * q) < (P + 1) ^ B`. -/
theorem poly_deviation_heavyWords_phase_transition_obstruction :
    ((HeavyWords 8 5).length = 93) ∧
    (∀ q : Nat, (heavyBlocks q).length = 93 ^ q ∧ (heavyBlocks q).Nodup) ∧
    (∀ q : Nat, 2 ^ (6 * q) ≤ 93 ^ q ∧
      93 ^ q ≤ (HeavyWords (8 * q) (5 * q)).length ∧
      84375 ^ q * (HeavyWords (8 * q) (5 * q)).length ≤ 16777216 ^ q) ∧
    (∀ q B M₁ n : Nat, 1 ≤ q → 1 ≤ B → 1 ≤ M₁ → 1 ≤ n →
      let P := (HeavyWords (8 * q) (5 * q)).length
      2 ^ (8 * q + 1) < (P + 1) ^ (B + 1) ∧
      (P + 1) ^ (B + 1) < M₁ * (P + 1) ^ B * (2 * n + P)) ∧
    (∀ q B : Nat, 1 ≤ q → 2 ≤ B →
      2 ^ (8 * q) < ((HeavyWords (8 * q) (5 * q)).length + 1) ^ B) := by
  have h85 : (HeavyWords 8 5).length = 93 := by
    rw [heavyWords_length_eq_pascalTail]
    decide
  have h85_nd : (HeavyWords 8 5).Nodup := by
    unfold HeavyWords
    exact nodup_filter_s4c2 _ (List.nodup_range _)
  have hblk_spec : ∀ q : Nat,
      (heavyBlocks q).length = 93 ^ q ∧
      (heavyBlocks q).Nodup ∧
      (∀ w : Nat, w ∈ heavyBlocks q → w ∈ HeavyWords (8 * q) (5 * q)) := by
    intro q
    induction q with
    | zero =>
      refine ⟨by simp [heavyBlocks], ?_, ?_⟩
      · simp [heavyBlocks, List.Nodup]
      · intro w hw
        simp only [heavyBlocks, List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw
        rw [mem_heavyWords_iff_s4c2]
        simp [hammingWeight_zero]
    | succ q ih =>
      have hlen : (heavyBlocks (q + 1)).length = 93 ^ (q + 1) := by
        simp only [heavyBlocks]
        rw [length_flatten_map_const_s4c2 (HeavyWords 8 5)
          (fun b => (heavyBlocks q).map (fun rest => b + 256 * rest)) (93 ^ q)]
        · rw [h85, Nat.pow_succ, Nat.mul_comm]
        · intro b _
          rw [List.length_map, ih.1]
      have hnd : (heavyBlocks (q + 1)).Nodup := by
        simp only [heavyBlocks]
        apply nodup_flatten_map_s4c2
        · exact h85_nd
        · intro b _
          apply nodup_map_s4c2
          · intro r₁ r₂ heq; omega
          · exact ih.2.1
        · intro b₁ b₂ hb1 hb2 hne z hz1 hz2
          rcases List.mem_map.mp hz1 with ⟨r₁, _, rfl⟩
          rcases List.mem_map.mp hz2 with ⟨r₂, _, heq⟩
          have hb1_lt : b₁ < 256 := ((mem_heavyWords_iff_s4c2 8 5 b₁).mp hb1).1
          have hb2_lt : b₂ < 256 := ((mem_heavyWords_iff_s4c2 8 5 b₂).mp hb2).1
          omega
      have hmem : ∀ w : Nat, w ∈ heavyBlocks (q + 1) → w ∈ HeavyWords (8 * (q + 1)) (5 * (q + 1)) := by
        intro w hw
        simp only [heavyBlocks] at hw
        rcases List.mem_flatten.mp hw with ⟨l, hl, hwl⟩
        rcases List.mem_map.mp hl with ⟨b, hb, rfl⟩
        rcases List.mem_map.mp hwl with ⟨rest, hrest, rfl⟩
        have hb_spec := (mem_heavyWords_iff_s4c2 8 5 b).mp hb
        have hrest_spec := (mem_heavyWords_iff_s4c2 (8 * q) (5 * q) rest).mp (ih.2.2 rest hrest)
        rw [mem_heavyWords_iff_s4c2]
        refine ⟨?_, ?_⟩
        · have h1 : b + 256 * rest < 256 * (rest + 1) := by omega
          have h2 : 256 * (rest + 1) ≤ 256 * 2 ^ (8 * q) :=
            Nat.mul_le_mul_left 256 hrest_spec.1
          have h3 : 256 * 2 ^ (8 * q) = 2 ^ (8 * (q + 1)) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (8 * q) 8, Nat.pow_add 2 8 (8 * q)]
          omega
        · have hsplit : hammingWeight (2 ^ 8 * rest + b) =
              hammingWeight rest + hammingWeight b :=
            hammingWeight_split_pow2 8 rest b hb_spec.1
          have heq_w : b + 256 * rest = 2 ^ 8 * rest + b := by omega
          rw [heq_w, hsplit]
          omega
      exact ⟨hlen, hnd, hmem⟩
  refine ⟨h85, fun q => ⟨(hblk_spec q).1, (hblk_spec q).2.1⟩, ?_, ?_, ?_⟩
  · intro q
    have h64 : 2 ^ (6 * q) ≤ 93 ^ q := by
      rw [Nat.pow_mul 2 6 q]
      exact Nat.pow_le_pow_left (by decide : 2 ^ 6 ≤ 93) q
    have hle : 93 ^ q ≤ (HeavyWords (8 * q) (5 * q)).length := by
      rw [← (hblk_spec q).1]
      exact nodup_subset_length_le_s4c2 (heavyBlocks q) (HeavyWords (8 * q) (5 * q))
        (hblk_spec q).2.1 (hblk_spec q).2.2
    exact ⟨h64, hle, heavyWords_35_bound q⟩
  · intro q B M₁ n hq hB hM1 hn P
    have h64 : 2 ^ (6 * q) ≤ 93 ^ q := by
      rw [Nat.pow_mul 2 6 q]
      exact Nat.pow_le_pow_left (by decide : 2 ^ 6 ≤ 93) q
    have h93_le : 93 ^ q ≤ P := by
      dsimp [P]
      rw [← (hblk_spec q).1]
      exact nodup_subset_length_le_s4c2 (heavyBlocks q) (HeavyWords (8 * q) (5 * q))
        (hblk_spec q).2.1 (hblk_spec q).2.2
    have h2_6q_lt : 2 ^ (6 * q) < P + 1 := by omega
    have hlt1 : 2 ^ (8 * q + 1) < (P + 1) ^ (B + 1) := by
      have h12q : 2 ^ (8 * q + 1) < (2 ^ (6 * q)) ^ 2 := by
        rw [← Nat.pow_mul 2 (6 * q) 2]
        have hpos : 0 < 2 ^ (8 * q + 1) := Nat.pow_pos (by decide)
        have hexp : 8 * q + 2 ≤ 6 * q * 2 := by omega
        have h2 : 2 ^ (8 * q + 1) < 2 ^ (8 * q + 2) := by
          conv => rhs; rw [show 8 * q + 2 = (8 * q + 1) + 1 from rfl, Nat.pow_succ, Nat.mul_comm (2 ^ (8 * q + 1)) 2]
          omega
        exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hexp)
      have h2_le : (2 ^ (6 * q)) ^ 2 ≤ (P + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hB_le : (P + 1) ^ 2 ≤ (P + 1) ^ (B + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.lt_of_lt_of_le h12q (Nat.le_trans h2_le hB_le)
    have hlt2 : (P + 1) ^ (B + 1) < M₁ * (P + 1) ^ B * (2 * n + P) := by
      have h1 : (P + 1) ^ (B + 1) = (P + 1) ^ B * (P + 1) := Nat.pow_succ (P + 1) B
      have hpos : 0 < (P + 1) ^ B := Nat.pow_pos (by omega)
      have h2 : (P + 1) ^ B * (P + 1) < (P + 1) ^ B * (2 * n + P) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos
      have h3 : (P + 1) ^ B * (2 * n + P) ≤ M₁ * (P + 1) ^ B * (2 * n + P) := by
        have h4 := Nat.mul_le_mul_right ((P + 1) ^ B * (2 * n + P)) hM1
        simpa [Nat.one_mul, Nat.mul_assoc] using h4
      rw [h1]
      exact Nat.lt_of_lt_of_le h2 h3
    exact ⟨hlt1, hlt2⟩
  · intro q B hq hB
    have h64 : 2 ^ (6 * q) ≤ 93 ^ q := by
      rw [Nat.pow_mul 2 6 q]
      exact Nat.pow_le_pow_left (by decide : 2 ^ 6 ≤ 93) q
    have h93_le : 93 ^ q ≤ (HeavyWords (8 * q) (5 * q)).length := by
      rw [← (hblk_spec q).1]
      exact nodup_subset_length_le_s4c2 (heavyBlocks q) (HeavyWords (8 * q) (5 * q))
        (hblk_spec q).2.1 (hblk_spec q).2.2
    have hlt1 : 2 ^ (8 * q) < (2 ^ (6 * q)) ^ 2 := by
      rw [← Nat.pow_mul 2 (6 * q) 2]
      have h1 : 2 ^ (8 * q) < 2 ^ (8 * q + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ (8 * q)) 2]
        have := Nat.pow_pos (by decide : 0 < 2) (n := 8 * q)
        omega
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : (2 ^ (6 * q)) ^ 2 ≤ ((HeavyWords (8 * q) (5 * q)).length + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h3 : ((HeavyWords (8 * q) (5 * q)).length + 1) ^ 2 ≤
        ((HeavyWords (8 * q) (5 * q)).length + 1) ^ B :=
      Nat.pow_le_pow_right (by omega) hB
    exact Nat.lt_of_lt_of_le hlt1 (Nat.le_trans h2 h3)

-- ============================================================================
-- Section 5: S4-C2b.3 — Polylogarithmic Surplus `InEK` & Two-Sided Closure
-- ============================================================================

/-- Explicit threshold parameter `r₀(n, M₁, M₂, B₁, B₂)` (`q := 14 * r₀`) ensuring
    all three `S4-C2b.3` Shannon/`bitPack` bounds hold simultaneously. -/
def polylogR0 (n M₁ M₂ B₁ B₂ : Nat) : Nat :=
  let M := max M₁ M₂
  let B := max B₁ B₂
  let r₁ := max 1 (3 * B)
  let s := len2 (2 * n * M * (112 * r₁ + 1) ^ B)
  r₁ + 3 * s

/-- Explicit `InEK`-exit breakthrough bound for polylogarithmic surplus `M₁ * (len2 (m + 1)) ^ B * 2 ^ m`. -/
def KBreakPolylog (n M₁ B : Nat) : Nat :=
  let q := 14 * polylogR0 n M₁ M₁ B B
  let P := (HeavyWords (8 * q) (5 * q)).length
  let fP := M₁ * (len2 (P + 1)) ^ B
  max (P + 8 * q) (P + P * 2 ^ P * len2 fP)

private theorem polylogR0_bounds (n M₁ M₂ B₁ B₂ : Nat)
    (hn : 1 ≤ n) (hM1 : 1 ≤ M₁) (hM2 : 1 ≤ M₂) :
    let r₀ := polylogR0 n M₁ M₂ B₁ B₂
    let q := 14 * r₀
    1 ≤ r₀ ∧ 14 ≤ q ∧
    M₁ * (8 * q + 1) ^ B₁ * 243 ^ q ≤ 256 ^ q ∧
    M₂ * (8 * q + 1) ^ B₂ * 243 ^ q ≤ 256 ^ q ∧
    M₁ * (8 * q + 1) ^ B₁ * (2 * n) < 2 ^ (8 * q) := by
  let M := max M₁ M₂
  let B := max B₁ B₂
  let r₁ := max 1 (3 * B)
  let A := 2 * n * M * (112 * r₁ + 1) ^ B
  let s := len2 A
  let r₀ := r₁ + 3 * s
  let q := 14 * r₀
  have hM_pos : 1 ≤ M := by dsimp [M]; omega
  have hM1_le : M₁ ≤ M := Nat.le_max_left M₁ M₂
  have hM2_le : M₂ ≤ M := Nat.le_max_right M₁ M₂
  have hB1_le : B₁ ≤ B := Nat.le_max_left B₁ B₂
  have hB2_le : B₂ ≤ B := Nat.le_max_right B₁ B₂
  have hr1_pos : 1 ≤ r₁ := Nat.le_max_left 1 (3 * B)
  have h3B_le : 3 * B ≤ r₁ := Nat.le_max_right 1 (3 * B)
  have hA_pos : 1 ≤ A := by
    have hpow : 1 ≤ (112 * r₁ + 1) ^ B := Nat.pow_pos (by omega)
    have h2nM : 1 ≤ 2 * n * M := Nat.mul_pos (by omega) hM_pos
    dsimp [A]
    exact Nat.mul_pos h2nM hpow
  have hs_bounds := pow2_len2_bounds hA_pos
  have hs_pos : 1 ≤ s := hs_bounds.1
  have hA_lt : A < 2 ^ s := hs_bounds.2.2
  have hr0_pos : 1 ≤ r₀ := by dsimp [r₀]; omega
  have hq_ge : 14 ≤ q := by dsimp [q]; omega
  have hstep1 : ∀ r : Nat, 1 ≤ r → 3 * B ≤ r →
      2 * (112 * (r + 1) + 1) ^ B ≤ 3 * (112 * r + 1) ^ B := by
    intro r hr h3B
    have hlin : (112 * (r + 1) + 1) * r ≤ (112 * r + 1) * (r + 1) := by
      calc (112 * (r + 1) + 1) * r
          = (112 * r + 112 + 1) * r := by rw [Nat.mul_add, Nat.mul_one]
        _ = (112 * r) * r + 113 * r := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
        _ ≤ (112 * r) * r + 113 * r + 1 := by omega
        _ = (112 * r + 1) * (r + 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
    have hpow := Nat.pow_le_pow_left hlin B
    rw [Nat.mul_pow, Nat.mul_pow] at hpow
    have htwo := two_mul_pow_add_one_le_three_mul_pow r B hr h3B
    have hm1 : 2 * (112 * (r + 1) + 1) ^ B * r ^ B ≤
        (112 * r + 1) ^ B * (2 * (r + 1) ^ B) := by
      have hL : 2 * (112 * (r + 1) + 1) ^ B * r ^ B =
          2 * ((112 * (r + 1) + 1) ^ B * r ^ B) := by ac_rfl
      have hR : (112 * r + 1) ^ B * (2 * (r + 1) ^ B) =
          2 * ((112 * r + 1) ^ B * (r + 1) ^ B) := by ac_rfl
      rw [hL, hR]
      exact Nat.mul_le_mul_left 2 hpow
    have hm2 : (112 * r + 1) ^ B * (2 * (r + 1) ^ B) ≤
        (112 * r + 1) ^ B * (3 * r ^ B) :=
      Nat.mul_le_mul_left _ htwo
    have hm3 : (112 * r + 1) ^ B * (3 * r ^ B) = (3 * (112 * r + 1) ^ B) * r ^ B := by ac_rfl
    have hrB_pos : 0 < r ^ B := Nat.pow_pos hr
    exact le_of_mul_le_mul_right_s4c2 (Nat.le_trans hm1 (by rw [← hm3]; exact hm2)) hrB_pos
  have hstep3 : ∀ r : Nat, 1 ≤ r → 3 * B ≤ r →
      8 * (112 * (r + 3) + 1) ^ B ≤ 27 * (112 * r + 1) ^ B := by
    intro r hr h3B
    let x₀ := (112 * r + 1) ^ B
    let x₁ := (112 * (r + 1) + 1) ^ B
    let x₂ := (112 * (r + 2) + 1) ^ B
    let x₃ := (112 * (r + 3) + 1) ^ B
    have h1 : 2 * x₃ ≤ 3 * x₂ := by
      have heq : r + 3 = (r + 2) + 1 := by omega
      dsimp [x₃, x₂]; rw [heq]; exact hstep1 (r + 2) (by omega) (by omega)
    have h2 : 2 * x₂ ≤ 3 * x₁ := by
      have heq : r + 2 = (r + 1) + 1 := by omega
      dsimp [x₂, x₁]; rw [heq]; exact hstep1 (r + 1) (by omega) (by omega)
    have h3 : 2 * x₁ ≤ 3 * x₀ := hstep1 r hr h3B
    change 8 * x₃ ≤ 27 * x₀
    omega
  have hind : ∀ t : Nat, 8 ^ t * (112 * (r₁ + 3 * t) + 1) ^ B ≤ 27 ^ t * (112 * r₁ + 1) ^ B := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hst := hstep3 (r₁ + 3 * t) (by omega) (by omega)
      have heq : r₁ + 3 * (t + 1) = (r₁ + 3 * t) + 3 := by omega
      rw [heq, Nat.pow_succ 8 t]
      have hL : 8 ^ t * 8 * (112 * (r₁ + 3 * t + 3) + 1) ^ B =
          8 ^ t * (8 * (112 * (r₁ + 3 * t + 3) + 1) ^ B) := by ac_rfl
      have hm1 : 8 ^ t * (8 * (112 * (r₁ + 3 * t + 3) + 1) ^ B) ≤
          8 ^ t * (27 * (112 * (r₁ + 3 * t) + 1) ^ B) :=
        Nat.mul_le_mul_left (8 ^ t) hst
      have hM : 8 ^ t * (27 * (112 * (r₁ + 3 * t) + 1) ^ B) =
          27 * (8 ^ t * (112 * (r₁ + 3 * t) + 1) ^ B) := by ac_rfl
      have hm2 : 27 * (8 ^ t * (112 * (r₁ + 3 * t) + 1) ^ B) ≤
          27 * (27 ^ t * (112 * r₁ + 1) ^ B) :=
        Nat.mul_le_mul_left 27 ih
      have hR : 27 * (27 ^ t * (112 * r₁ + 1) ^ B) = 27 ^ (t + 1) * (112 * r₁ + 1) ^ B := by
        rw [Nat.pow_succ 27 t]; ac_rfl
      rw [hL]
      exact Nat.le_trans hm1 (by rw [hM]; exact Nat.le_trans hm2 (by rw [hR]; exact Nat.le_refl _))
  have hmaster : 2 * n * M * (112 * r₀ + 1) ^ B < 2 ^ r₀ := by
    have h8s := Nat.mul_le_mul_left (2 * n * M) (hind s)
    have hL : 2 * n * M * (8 ^ s * (112 * r₀ + 1) ^ B) =
        8 ^ s * (2 * n * M * (112 * r₀ + 1) ^ B) := by dsimp [r₀]; ac_rfl
    have hR : 2 * n * M * (27 ^ s * (112 * r₁ + 1) ^ B) = 27 ^ s * A := by dsimp [A]; ac_rfl
    have hlt27 : 27 ^ s * A < 27 ^ s * 2 ^ s :=
      Nat.mul_lt_mul_of_pos_left hA_lt (Nat.pow_pos (by decide))
    have h54 : 27 ^ s * 2 ^ s ≤ 64 ^ s := by
      rw [← Nat.mul_pow 27 2 s]
      exact Nat.pow_le_pow_left (by decide : 27 * 2 ≤ 64) s
    have h64 : 64 ^ s ≤ 8 ^ s * 2 ^ r₀ := by
      have h64_eq : 64 ^ s = 8 ^ s * 2 ^ (3 * s) := by
        have h64_8 : (64 : Nat) = 8 * 2 ^ 3 := by decide
        rw [h64_8, Nat.mul_pow, ← Nat.pow_mul 2 3 s]
      have hpow_r0 : 2 ^ (3 * s) ≤ 2 ^ r₀ :=
        Nat.pow_le_pow_right (by decide) (by dsimp [r₀]; omega)
      rw [h64_eq]
      exact Nat.mul_le_mul_left (8 ^ s) hpow_r0
    have hfull : 8 ^ s * (2 * n * M * (112 * r₀ + 1) ^ B) < 8 ^ s * 2 ^ r₀ := by
      rw [← hL]
      exact Nat.lt_of_le_of_lt (by rw [← hR]; exact h8s) (Nat.lt_of_lt_of_le hlt27 (Nat.le_trans h54 h64))
    exact Nat.lt_of_mul_lt_mul_left hfull
  have h8q_eq : 8 * q + 1 = 112 * r₀ + 1 := by dsimp [q]; omega
  have hpow243 := pow2_mul_pow243_le_pow256 r₀
  have h1_lt : M₁ * (8 * q + 1) ^ B₁ * (2 * n) < 2 ^ r₀ := by
    have h1 : M₁ * (8 * q + 1) ^ B₁ * (2 * n) ≤ 2 * n * M * (112 * r₀ + 1) ^ B := by
      rw [h8q_eq]
      have hpowB : (112 * r₀ + 1) ^ B₁ ≤ (112 * r₀ + 1) ^ B :=
        Nat.pow_le_pow_right (by omega) hB1_le
      have hm := Nat.mul_le_mul (Nat.mul_le_mul hM1_le hpowB) (Nat.le_refl (2 * n))
      have hR : M * (112 * r₀ + 1) ^ B * (2 * n) = 2 * n * M * (112 * r₀ + 1) ^ B := by ac_rfl
      rwa [hR] at hm
    exact Nat.lt_of_le_of_lt h1 hmaster
  have h1_r0 : M₁ * (8 * q + 1) ^ B₁ ≤ 2 ^ r₀ := by
    have hle : M₁ * (8 * q + 1) ^ B₁ ≤ M₁ * (8 * q + 1) ^ B₁ * (2 * n) :=
      Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt hle h1_lt)
  have h2_r0 : M₂ * (8 * q + 1) ^ B₂ ≤ 2 ^ r₀ := by
    rw [h8q_eq]
    have hpowB : (112 * r₀ + 1) ^ B₂ ≤ (112 * r₀ + 1) ^ B :=
      Nat.pow_le_pow_right (by omega) hB2_le
    have h1 : M₂ * (112 * r₀ + 1) ^ B₂ ≤ 2 * n * M * (112 * r₀ + 1) ^ B := by
      have hm := Nat.mul_le_mul hM2_le hpowB
      have h2n : M * (112 * r₀ + 1) ^ B ≤ 2 * n * (M * (112 * r₀ + 1) ^ B) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hR : 2 * n * (M * (112 * r₀ + 1) ^ B) = 2 * n * M * (112 * r₀ + 1) ^ B := by ac_rfl
      rw [← hR]
      exact Nat.le_trans hm h2n
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt h1 hmaster)
  have hb1 : M₁ * (8 * q + 1) ^ B₁ * 243 ^ q ≤ 256 ^ q :=
    Nat.le_trans (Nat.mul_le_mul_right (243 ^ q) h1_r0) hpow243
  have hb2 : M₂ * (8 * q + 1) ^ B₂ * 243 ^ q ≤ 256 ^ q :=
    Nat.le_trans (Nat.mul_le_mul_right (243 ^ q) h2_r0) hpow243
  have hb3 : M₁ * (8 * q + 1) ^ B₁ * (2 * n) < 2 ^ (8 * q) := by
    have hr0_8q : r₀ ≤ 8 * q := by dsimp [q]; omega
    exact Nat.lt_of_lt_of_le h1_lt (Nat.pow_le_pow_right (by decide) hr0_8q)
  exact ⟨hr0_pos, hq_ge, hb1, hb2, hb3⟩

private theorem heavyWords_mem_of_window_lower_s4c2 {n M q t : Nat}
    (hM_le : M * 243 ^ q ≤ 256 ^ q)
    (hlo : 2 ^ (8 * q) ≤ M * 3 ^ oddCount (8 * q) (iterT t n)) :
    bitPack (8 * q) t n ∈ HeavyWords (8 * q) (5 * q) := by
  rw [mem_heavyWords_iff_s4c2]
  refine ⟨bitPack_lt_pow2 (8 * q) t n, ?_⟩
  rw [hammingWeight_bitPack_eq_oddCount]
  by_cases hlt : oddCount (8 * q) (iterT t n) < 5 * q
  · exfalso
    have h3_lt : 3 ^ oddCount (8 * q) (iterT t n) < 3 ^ (5 * q) := by
      let m := oddCount (8 * q) (iterT t n)
      let d := 5 * q - m
      have hm_eq : 5 * q = m + d := by dsimp [m, d]; omega
      have hd1 : 1 ≤ d := by dsimp [m, d]; omega
      have h3d : 1 < 3 ^ d := by
        have h31 : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd1
        omega
      rw [hm_eq, Nat.pow_add 3 m d]
      have hm_pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
      simpa using Nat.mul_lt_mul_of_pos_left h3d hm_pos
    have h243 : 3 ^ (5 * q) = 243 ^ q := by
      have h : 3 ^ 5 = 243 := by decide
      rw [Nat.pow_mul, h]
    have h256 : 2 ^ (8 * q) = 256 ^ q := by
      have h : 2 ^ 8 = 256 := by decide
      rw [Nat.pow_mul, h]
    cases M with
    | zero =>
      simp only [Nat.zero_mul] at hlo
      have hpos : 0 < 2 ^ (8 * q) := Nat.pow_pos (by decide)
      omega
    | succ M' =>
      have hmul : (M' + 1) * 3 ^ oddCount (8 * q) (iterT t n) < (M' + 1) * 243 ^ q :=
        Nat.mul_lt_mul_of_pos_left (by rw [← h243]; exact h3_lt) (by omega)
      have hfull : 2 ^ (8 * q) < 2 ^ (8 * q) := by
        rw [h256]
        exact Nat.lt_of_le_of_lt (by rw [← h256]; exact hlo) (Nat.lt_of_lt_of_le hmul hM_le)
      omega
  · omega

private theorem heavyWords_len_lt_pow2 {q : Nat} (hq : 1 ≤ q) :
    (HeavyWords (8 * q) (5 * q)).length < 2 ^ (8 * q) := by
  have hw := heavyWords_5_lt_4_pow2 q hq
  have h45 : 4 ^ q * 2 ^ (8 * q) ≤ 5 ^ q * 2 ^ (8 * q) :=
    Nat.mul_le_mul_right (2 ^ (8 * q)) (Nat.pow_le_pow_left (by decide : 4 ≤ 5) q)
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hw h45)

/-- **S4-C2b.3 Positive Closure (Polylogarithmic Surplus `M₁ * (len2 (m + 1)) ^ B * 2 ^ m`)**:
    1. (**`InEK` + Polylogarithmic Surplus Explicit Breakpoint `KBreakPolylog`**):
       For all `n ≥ 1`, `M₁ ≥ 1`, `B : Nat`, if
       `∀ t m : Nat, 3 ^ oddCount m (iterT t n) ≤ M₁ * (len2 (m + 1)) ^ B * 2 ^ m`,
       then `∃ k : Nat, 1 ≤ k ∧ k ≤ KBreakPolylog n M₁ B ∧ 3 ^ oddCount k n ≤ 2 ^ k`.
    2. (**Two-Sided Polylogarithmic Critical-Slope Exclusion — Zero `InEK`**):
       For all `n ≥ 1`, `M₁ ≥ 1`, `M₂ ≥ 1`, `B₁ B₂ : Nat`, if
       `(∀ t m : Nat, 2 ^ m ≤ M₂ * (len2 (m + 1)) ^ B₂ * 3 ^ oddCount m (iterT t n))` and
       `(∀ t m : Nat, 3 ^ oddCount m (iterT t n) ≤ M₁ * (len2 (m + 1)) ^ B₁ * 2 ^ m)`,
       then `EventuallyPeriodicParity n`. -/
theorem polylog_surplus_shannon_exclusion_and_inEK_impossibility :
    (∀ n M₁ B : Nat, 1 ≤ n → 1 ≤ M₁ →
      (∀ t m : Nat, 3 ^ oddCount m (iterT t n) ≤ M₁ * (len2 (m + 1)) ^ B * 2 ^ m) →
      ∃ k : Nat, 1 ≤ k ∧ k ≤ KBreakPolylog n M₁ B ∧ 3 ^ oddCount k n ≤ 2 ^ k) ∧
    (∀ n M₁ M₂ B₁ B₂ : Nat, 1 ≤ n → 1 ≤ M₁ → 1 ≤ M₂ →
      (∀ t m : Nat, 2 ^ m ≤ M₂ * (len2 (m + 1)) ^ B₂ * 3 ^ oddCount m (iterT t n)) →
      (∀ t m : Nat, 3 ^ oddCount m (iterT t n) ≤ M₁ * (len2 (m + 1)) ^ B₁ * 2 ^ m) →
      EventuallyPeriodicParity n) := by
  constructor
  · intro n M₁ B hn hM1 hsurp
    let q := 14 * polylogR0 n M₁ M₁ B B
    let S := HeavyWords (8 * q) (5 * q)
    let P := S.length
    have hrb := polylogR0_bounds n M₁ M₁ B B hn hM1 hM1
    have hq14 : 14 ≤ q := hrb.2.1
    have hq1 : 1 ≤ q := by omega
    have hb1 : M₁ * (8 * q + 1) ^ B * 243 ^ q ≤ 256 ^ q := hrb.2.2.1
    have hb3 : M₁ * (8 * q + 1) ^ B * (2 * n) < 2 ^ (8 * q) := hrb.2.2.2.2
    have hP_lt : P < 2 ^ (8 * q) := heavyWords_len_lt_pow2 hq1
    have hlen_P : len2 (P + 1) ≤ 8 * q + 1 := len2_le_succ_of_le_pow2 (by omega) (by omega)
    let f : Nat → Nat := fun m => M₁ * (len2 (m + 1)) ^ B
    have hf_mono : ∀ a b : Nat, a ≤ b → f a ≤ f b := by
      intro a b hab
      exact Nat.mul_le_mul_left M₁ (Nat.pow_le_pow_left (len2_mono (by omega)) B)
    have hfP_le : f P ≤ M₁ * (8 * q + 1) ^ B :=
      Nat.mul_le_mul_left M₁ (Nat.pow_le_pow_left hlen_P B)
    have hM_eff_pos : 1 ≤ M₁ * (8 * q + 1) ^ B :=
      Nat.mul_le_mul hM1 (Nat.pow_pos (by omega))
    have hfP_pos : 1 ≤ f P := by
      have hlen_pos : 1 ≤ len2 (P + 1) := (pow2_len2_bounds (by omega : 1 ≤ P + 1)).1
      exact Nat.mul_le_mul hM1 (Nat.pow_pos hlen_pos)
    have hMP_lt : M₁ * (8 * q + 1) ^ B * P < 2 ^ (8 * q) :=
      mul_heavyWords_lt_pow2 hM_eff_pos hq1 hb1
    have hfP_P_lt : f P * P < 2 ^ (8 * q) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right P hfP_le) hMP_lt
    have hfP_2n_lt : f P * (2 * n) < 2 ^ (8 * q) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2 * n) hfP_le) hb3
    have hfP_sum_lt : f P * (2 * n + P) < 2 ^ (8 * q + 1) := by
      rw [Nat.mul_add, Nat.pow_succ, Nat.mul_comm (2 ^ (8 * q)) 2]
      omega
    by_cases hfail : ∃ k : Nat, 1 ≤ k ∧ k ≤ P + 8 * q ∧ 3 ^ oddCount k n ≤ 2 ^ k
    · rcases hfail with ⟨k, hk1, hk2, hle⟩
      exact ⟨k, hk1, Nat.le_trans hk2 (Nat.le_max_left _ _), hle⟩
    · have hInEK : ∀ k : Nat, 1 ≤ k → k ≤ P + 8 * q → 2 ^ k < 3 ^ oddCount k n := by
        intro k hk1 hk2
        by_cases hle : 3 ^ oddCount k n ≤ 2 ^ k
        · exact False.elim (hfail ⟨k, hk1, hk2, hle⟩)
        · omega
      have horb := (monotone_surplus_orbit_and_bitPack_exclusion hn f hf_mono hsurp).2.1
      have hlt_k : ∀ k : Nat, k ≤ P → iterT k n < 2 ^ (8 * q) := by
        intro k hkP
        have hbk := horb k
        have hmono : f k * (2 * n + k) ≤ f P * (2 * n + P) :=
          Nat.mul_le_mul (hf_mono k P hkP) (by omega)
        have h2lt : 2 * iterT k n < 2 * 2 ^ (8 * q) := by
          have hL1 : 2 ^ (8 * q + 1) = 2 * 2 ^ (8 * q) := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [← hL1]
          exact Nat.lt_of_le_of_lt (Nat.le_trans hbk hmono) hfP_sum_lt
        omega
      have hmem : ∀ t : Nat, t ≤ P → bitPack (8 * q) t n ∈ S := by
        intro t htP
        have htL_pos : 1 ≤ t + 8 * q := by omega
        have htL_le : t + 8 * q ≤ P + 8 * q := by omega
        have hIn := hInEK (t + 8 * q) htL_pos htL_le
        have hUp_t : 3 ^ oddCount t n ≤ f P * 2 ^ t := by
          have h0 := hsurp 0 t
          simp only [iterT] at h0
          exact Nat.le_trans h0 (Nat.mul_le_mul_right (2 ^ t) (hf_mono t P htP))
        have hadd := oddCount_add t (8 * q) n
        have hmul : 2 ^ t * 2 ^ (8 * q) < 2 ^ t * (M₁ * (8 * q + 1) ^ B * 3 ^ oddCount (8 * q) (iterT t n)) := by
          have h1 : 2 ^ t * 2 ^ (8 * q) = 2 ^ (t + 8 * q) := by rw [Nat.pow_add]
          have h2 : 3 ^ oddCount (t + 8 * q) n =
              3 ^ oddCount t n * 3 ^ oddCount (8 * q) (iterT t n) := by
            rw [hadd, Nat.pow_add]
          have h3 : 3 ^ oddCount t n * 3 ^ oddCount (8 * q) (iterT t n) ≤
              (M₁ * (8 * q + 1) ^ B * 2 ^ t) * 3 ^ oddCount (8 * q) (iterT t n) :=
            Nat.mul_le_mul_right _ (Nat.le_trans hUp_t (Nat.mul_le_mul_right (2 ^ t) hfP_le))
          have h4 : (M₁ * (8 * q + 1) ^ B * 2 ^ t) * 3 ^ oddCount (8 * q) (iterT t n) =
              2 ^ t * (M₁ * (8 * q + 1) ^ B * 3 ^ oddCount (8 * q) (iterT t n)) := by ac_rfl
          rw [h1]
          rw [h2] at hIn
          rw [h4] at h3
          exact Nat.lt_of_lt_of_le hIn h3
        have hlo : 2 ^ (8 * q) ≤ M₁ * (8 * q + 1) ^ B * 3 ^ oddCount (8 * q) (iterT t n) :=
          Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hmul)
        exact heavyWords_mem_of_window_lower_s4c2 hb1 hlo
      obtain ⟨t₁, t₂, ht12, ht2P, hpack⟩ :=
        list_pigeonhole_nat_s4c2 P S (fun t => bitPack (8 * q) t n) (Nat.le_refl P) hmem
      have hpar := bitPack_eq_imp_parity_eq_s4c2 (8 * q) t₁ t₂ n hpack
      have heq := iterT_eq_of_parity_window_s4c2 (hlt_k t₁ (by omega)) (hlt_k t₂ ht2P) hpar
      let p := t₂ - t₁
      have hp : 1 ≤ p := by dsimp [p]; omega
      have hp_le_P : p ≤ P := by dsimp [p]; omega
      let x := iterT t₁ n
      have hcyc : iterT p x = x := by
        dsimp [x, p]
        rw [← iterT_add t₁ (t₂ - t₁) n]
        have hp_eq : t₁ + (t₂ - t₁) = t₂ := by omega
        rw [hp_eq]
        exact heq
      let sp := oddCount p x
      have hsp_lt : 3 ^ sp < 2 ^ p := by
        by_cases h0 : sp = 0
        · rw [h0, Nat.pow_zero]
          have h2p : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
          omega
        · exact cycle_growth_bound hcyc (by omega)
      have hcycm : ∀ m : Nat, iterT (m * p) x = x ∧ oddCount (m * p) x = m * sp := by
        intro m
        induction m with
        | zero => simp [iterT, oddCount]
        | succ m ih =>
          have hm_eq : (m + 1) * p = m * p + p := by rw [Nat.add_mul, Nat.one_mul]
          rw [hm_eq, iterT_add, oddCount_add, ih.1, ih.2, hcyc]
          refine ⟨rfl, ?_⟩
          rw [Nat.add_mul, Nat.one_mul]
      let a := 2 ^ p - 1
      have ha_pos : 1 ≤ a := by
        have h2p : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
        dsimp [a]; omega
      have ha_succ : a + 1 = 2 ^ p := by
        have h2p : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
        dsimp [a]; omega
      have h3sp_le : 3 ^ sp ≤ a := by dsimp [a]; omega
      have hbern_a : 2 * a ^ (2 ^ p) ≤ (2 ^ p) ^ (2 ^ p) := by
        have hb := pow_succ_ge_two_mul_pow ha_pos
        rw [ha_succ] at hb
        have hmul := Nat.mul_le_mul hb (Nat.le_of_lt (by omega : a < 2 ^ p))
        have hL : (2 * a ^ a) * a = 2 * a ^ (2 ^ p) := by
          rw [← ha_succ, Nat.pow_succ a a]; ac_rfl
        have hR : (2 ^ p) ^ a * (2 ^ p) = (2 ^ p) ^ (2 ^ p) := by
          rw [← ha_succ, Nat.pow_succ (a + 1) a]
        rw [← hL, ← hR]
        exact hmul
      let ℓ := len2 (f P)
      have hℓ_bounds := pow2_len2_bounds hfP_pos
      have hℓ_pos : 1 ≤ ℓ := hℓ_bounds.1
      have hfP_lt_pow : f P < 2 ^ ℓ := hℓ_bounds.2.2
      let m := ℓ * 2 ^ p
      have hℓ_kill : 2 ^ ℓ * a ^ m ≤ 2 ^ (m * p) := by
        have hpow := Nat.pow_le_pow_left hbern_a ℓ
        rw [Nat.mul_pow, ← Nat.pow_mul a (2 ^ p) ℓ, Nat.mul_comm (2 ^ p) ℓ] at hpow
        have hR : ((2 ^ p) ^ (2 ^ p)) ^ ℓ = 2 ^ (m * p) := by
          rw [← Nat.pow_mul (2 ^ p) (2 ^ p) ℓ, Nat.mul_comm (2 ^ p) ℓ,
            ← Nat.pow_mul 2 p m, Nat.mul_comm p m]
        rwa [hR] at hpow
      let kStar := t₁ + m * p
      have hkStar_pos : 1 ≤ kStar := by
        have hm1 : 1 ≤ m := Nat.mul_le_mul hℓ_pos (Nat.pow_pos (by decide))
        have hmp : 1 ≤ m * p := Nat.mul_le_mul hm1 hp
        dsimp [kStar]; omega
      have hkStar_le : kStar ≤ KBreakPolylog n M₁ B := by
        have hm_le : m ≤ 2 ^ P * ℓ := by
          have h2p_le : 2 ^ p ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hp_le_P
          dsimp [m]
          rw [Nat.mul_comm ℓ (2 ^ p)]
          exact Nat.mul_le_mul_right ℓ h2p_le
        have hmp_le : m * p ≤ P * 2 ^ P * ℓ := by
          have hm1 := Nat.mul_le_mul hm_le hp_le_P
          have hR : (2 ^ P * ℓ) * P = P * 2 ^ P * ℓ := by ac_rfl
          rwa [hR] at hm1
        have hsum_le : t₁ + m * p ≤ P + P * 2 ^ P * ℓ := by omega
        exact Nat.le_trans hsum_le (Nat.le_max_right _ _)
      have hS_kStar : oddCount kStar n = oddCount t₁ n + m * sp := by
        dsimp [kStar]
        rw [oddCount_add t₁ (m * p) n, (hcycm m).2]
      have hUp_t1 : 3 ^ oddCount t₁ n ≤ f P * 2 ^ t₁ := by
        have h0 := hsurp 0 t₁
        simp only [iterT] at h0
        exact Nat.le_trans h0 (Nat.mul_le_mul_right (2 ^ t₁) (hf_mono t₁ P (by omega)))
      have h3_le_2 : 3 ^ oddCount kStar n ≤ 2 ^ kStar := by
        rw [hS_kStar, Nat.pow_add 3, Nat.mul_comm m sp, Nat.pow_mul 3 sp m]
        have h1 : 3 ^ oddCount t₁ n * (3 ^ sp) ^ m ≤ (f P * 2 ^ t₁) * a ^ m :=
          Nat.mul_le_mul hUp_t1 (Nat.pow_le_pow_left h3sp_le m)
        have h2 : (f P * 2 ^ t₁) * a ^ m ≤ (2 ^ ℓ * 2 ^ t₁) * a ^ m :=
          Nat.mul_le_mul_right (a ^ m) (Nat.mul_le_mul_right (2 ^ t₁) (Nat.le_of_lt hfP_lt_pow))
        have h3 : (2 ^ ℓ * 2 ^ t₁) * a ^ m = 2 ^ t₁ * (2 ^ ℓ * a ^ m) := by ac_rfl
        have h4 : 2 ^ t₁ * (2 ^ ℓ * a ^ m) ≤ 2 ^ t₁ * 2 ^ (m * p) :=
          Nat.mul_le_mul_left (2 ^ t₁) hℓ_kill
        have h5 : 2 ^ t₁ * 2 ^ (m * p) = 2 ^ kStar := by
          dsimp [kStar]; rw [← Nat.pow_add 2]
        exact Nat.le_trans h1 (Nat.le_trans h2 (by rw [h3, ← h5]; exact h4))
      exact ⟨kStar, hkStar_pos, hkStar_le, h3_le_2⟩
  · intro n M₁ M₂ B₁ B₂ hn hM1 hM2 hlo hhi
    let q := 14 * polylogR0 n M₁ M₂ B₁ B₂
    let S := HeavyWords (8 * q) (5 * q)
    let P := S.length
    have hrb := polylogR0_bounds n M₁ M₂ B₁ B₂ hn hM1 hM2
    have hq14 : 14 ≤ q := hrb.2.1
    have hq1 : 1 ≤ q := by omega
    have hb1 : M₁ * (8 * q + 1) ^ B₁ * 243 ^ q ≤ 256 ^ q := hrb.2.2.1
    have hb2 : M₂ * (8 * q + 1) ^ B₂ * 243 ^ q ≤ 256 ^ q := hrb.2.2.2.1
    have hb3 : M₁ * (8 * q + 1) ^ B₁ * (2 * n) < 2 ^ (8 * q) := hrb.2.2.2.2
    have hP_lt : P < 2 ^ (8 * q) := heavyWords_len_lt_pow2 hq1
    have hlen_P : len2 (P + 1) ≤ 8 * q + 1 := len2_le_succ_of_le_pow2 (by omega) (by omega)
    let f : Nat → Nat := fun m => M₁ * (len2 (m + 1)) ^ B₁
    have hf_mono : ∀ a b : Nat, a ≤ b → f a ≤ f b := by
      intro a b hab
      exact Nat.mul_le_mul_left M₁ (Nat.pow_le_pow_left (len2_mono (by omega)) B₁)
    have hfP_le : f P ≤ M₁ * (8 * q + 1) ^ B₁ :=
      Nat.mul_le_mul_left M₁ (Nat.pow_le_pow_left hlen_P B₁)
    have hM_eff_pos : 1 ≤ M₁ * (8 * q + 1) ^ B₁ :=
      Nat.mul_le_mul hM1 (Nat.pow_pos (by omega))
    have hMP_lt : M₁ * (8 * q + 1) ^ B₁ * P < 2 ^ (8 * q) :=
      mul_heavyWords_lt_pow2 hM_eff_pos hq1 hb1
    have hfP_P_lt : f P * P < 2 ^ (8 * q) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right P hfP_le) hMP_lt
    have hfP_2n_lt : f P * (2 * n) < 2 ^ (8 * q) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2 * n) hfP_le) hb3
    have hfP_sum_lt : f P * (2 * n + P) < 2 ^ (8 * q + 1) := by
      rw [Nat.mul_add, Nat.pow_succ, Nat.mul_comm (2 ^ (8 * q)) 2]
      omega
    have hmem : ∀ t : Nat, t ≤ P → bitPack (8 * q) t n ∈ S := by
      intro t _
      have hlo_t := hlo t (8 * q)
      have hlen_8q : len2 (8 * q + 1) ≤ 8 * q + 1 := len2_le_self (8 * q + 1)
      have hpowB2 : (len2 (8 * q + 1)) ^ B₂ ≤ (8 * q + 1) ^ B₂ :=
        Nat.pow_le_pow_left hlen_8q B₂
      have hlo' : 2 ^ (8 * q) ≤ (M₂ * (8 * q + 1) ^ B₂) * 3 ^ oddCount (8 * q) (iterT t n) := by
        have h1 : M₂ * (len2 (8 * q + 1)) ^ B₂ * 3 ^ oddCount (8 * q) (iterT t n) ≤
            (M₂ * (8 * q + 1) ^ B₂) * 3 ^ oddCount (8 * q) (iterT t n) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M₂ hpowB2)
        exact Nat.le_trans hlo_t h1
      exact heavyWords_mem_of_window_lower_s4c2 hb2 hlo'
    exact (monotone_surplus_orbit_and_bitPack_exclusion hn f hf_mono hhi).2.2
      S (8 * q) P (Nat.le_refl P) hmem hfP_sum_lt

/-- Direct global `InEK` + polylogarithmic-surplus impossibility corollary of `S4-C2b.3`. -/
theorem polylog_surplus_global_inEK_impossibility :
    ¬ ∃ (n M₁ B : Nat), 1 ≤ n ∧ 1 ≤ M₁ ∧
      (∀ k : Nat, 1 ≤ k → 2 ^ k < 3 ^ oddCount k n) ∧
      (∀ t m : Nat, 3 ^ oddCount m (iterT t n) ≤ M₁ * (len2 (m + 1)) ^ B * 2 ^ m) := by
  rintro ⟨n, M₁, B, hn, hM1, hInEK, hsurp⟩
  obtain ⟨k, hk1, _, hle⟩ :=
    polylog_surplus_shannon_exclusion_and_inEK_impossibility.1 n M₁ B hn hM1 hsurp
  have hlt := hInEK k hk1
  omega

-- ============================================================================
-- Section 6: S4-C2b.4 — Sublinear Power `k ^ (1 / 22)` Shannon Closure
-- ============================================================================

private theorem pow2_1128_helper {A B C D : Nat}
    (h1 : 13 * A ≤ 8 * C) (h2 : 14 * B ≤ 9 * D) :
    2 * (2 * A * B) ^ 3 ≤ (C * D) ^ 3 := by
  have h91 : 2 * 72 ^ 3 ≤ 91 ^ 3 := by decide
  have hprod : 91 * (2 * A * B) ≤ 72 * (C * D) := by
    have hm := Nat.mul_le_mul h1 h2
    have hL : (13 * A) * (14 * B) = 91 * (2 * A * B) := by
      have h1314 : 13 * 14 = 91 * 2 := by decide
      calc (13 * A) * (14 * B) = (13 * 14) * (A * B) := by ac_rfl
        _ = (91 * 2) * (A * B) := by rw [h1314]
        _ = 91 * (2 * A * B) := by ac_rfl
    have hR : (8 * C) * (9 * D) = 72 * (C * D) := by
      have h89 : 8 * 9 = 72 := by decide
      calc (8 * C) * (9 * D) = (8 * 9) * (C * D) := by ac_rfl
        _ = 72 * (C * D) := by rw [h89]
    rwa [hL, hR] at hm
  have hcube := Nat.pow_le_pow_left hprod 3
  rw [Nat.mul_pow 91 (2 * A * B) 3, Nat.mul_pow 72 (C * D) 3] at hcube
  have hm1 : 72 ^ 3 * (2 * (2 * A * B) ^ 3) ≤ 91 ^ 3 * (2 * A * B) ^ 3 := by
    have hL : 72 ^ 3 * (2 * (2 * A * B) ^ 3) = (2 * 72 ^ 3) * (2 * A * B) ^ 3 := by ac_rfl
    rw [hL]
    exact Nat.mul_le_mul_right _ h91
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans hm1 hcube) (by decide : 0 < 72 ^ 3)

private theorem heavyWords_23_base_helper {A B C D E F G : Nat}
    (hcore : 2 * (2 * A * B) ^ 3 ≤ (C * D) ^ 3)
    (hL_eq : (2 * A * B) ^ 3 * E = F)
    (hR_eq : (C * D) ^ 3 = G) :
    2 * F ≤ G * E := by
  have hm := Nat.mul_le_mul_left E hcore
  have hL1 : E * (2 * (2 * A * B) ^ 3) = 2 * ((2 * A * B) ^ 3 * E) := by ac_rfl
  rw [hL1, hL_eq, hR_eq, Nat.mul_comm E G] at hm
  exact hm

private theorem pow_2_376_528_helper (x : Nat) :
    (x * x ^ 212 * x ^ 163) ^ 3 * (x ^ 24) ^ 22 = (x ^ 24) ^ 69 := by
  have h212 : x ^ 212 = x ^ 188 * x ^ 24 := by
    rw [← Nat.pow_add x 188 24]
  have h188 : x * x ^ 24 * x ^ 163 = x ^ 188 := by
    rw [Nat.mul_assoc x (x ^ 24) (x ^ 163), ← Nat.pow_add x 24 163,
      Nat.mul_comm x (x ^ (24 + 163)), ← Nat.pow_succ x (24 + 163)]
  have hprod : x * x ^ 212 * x ^ 163 = (x ^ 47) ^ 4 * (x ^ 47) ^ 4 := by
    have h1 : x * x ^ 212 * x ^ 163 = x ^ 188 * x ^ 188 := by
      calc x * x ^ 212 * x ^ 163
          = x * (x ^ 188 * x ^ 24) * x ^ 163 := by rw [h212]
        _ = x ^ 188 * (x * x ^ 24 * x ^ 163) := by ac_rfl
        _ = x ^ 188 * x ^ 188 := by rw [h188]
    have h47 : x ^ 188 = (x ^ 47) ^ 4 := by rw [← Nat.pow_mul x 47 4]
    rw [h1, h47]
  have hcube : (x * x ^ 212 * x ^ 163) ^ 3 = (x ^ 24) ^ 47 := by
    rw [hprod, Nat.mul_pow, ← Nat.pow_mul (x ^ 47) 4 3,
      ← Nat.pow_add (x ^ 47) (4 * 3) (4 * 3), ← Nat.pow_mul x 47 (4 * 3 + 4 * 3),
      Nat.mul_comm 47 24, Nat.pow_mul x 24 47]
  rw [hcube, ← Nat.pow_add (x ^ 24) 47 22]

private theorem pow_84375_69_helper (x : Nat) :
    (x ^ 13 * x ^ 10) ^ 3 = x ^ 69 := by
  rw [← Nat.pow_add x 13 10, ← Nat.pow_mul x (13 + 10) 3]

private theorem heavyWords_23_pow_bound (k : Nat) :
    2 ^ k * 16777216 ^ (23 * (3 * k)) ≤ 84375 ^ (23 * (3 * k)) * 2 ^ (176 * (3 * k)) := by
  have h13 : 13 * 2 ^ 212 ≤ 8 * 84375 ^ 13 := by decide
  have h14 : 14 * 2 ^ 163 ≤ 9 * 84375 ^ 10 := by decide
  have hcore := pow2_1128_helper h13 h14
  have h16 : (16777216 : Nat) = 2 ^ 24 := by decide
  have hL_eq : (2 * 2 ^ 212 * 2 ^ 163) ^ 3 * (2 ^ 24) ^ 22 = 16777216 ^ 69 := by
    rw [pow_2_376_528_helper 2, ← h16]
  have hR_eq : (84375 ^ 13 * 84375 ^ 10) ^ 3 = 84375 ^ 69 := pow_84375_69_helper 84375
  have hbase : 2 * 16777216 ^ 69 ≤ 84375 ^ 69 * (2 ^ 24) ^ 22 :=
    heavyWords_23_base_helper hcore hL_eq hR_eq
  have hpow := Nat.pow_le_pow_left hbase k
  rw [Nat.mul_pow, Nat.mul_pow,
    ← Nat.pow_mul 16777216 69 k, ← Nat.pow_mul 84375 69 k,
    ← Nat.pow_mul (2 ^ 24) 22 k, ← Nat.pow_mul 2 24 (22 * k)] at hpow
  have h1 : 69 * k = 23 * (3 * k) := by omega
  have h2 : 24 * (22 * k) = 176 * (3 * k) := by omega
  rw [h1, h2] at hpow
  exact hpow

private theorem heavyWords_nonempty_of_pos {q : Nat} (hq : 1 ≤ q) :
    1 ≤ (HeavyWords (8 * q) (5 * q)).length := by
  have h8pos : 1 ≤ 2 ^ (8 * q) := Nat.pow_pos (by decide)
  let w := 2 ^ (8 * q) - 1
  have hw_lt : w < 2 ^ (8 * q) := by dsimp [w]; omega
  have hwt_all : ∀ k : Nat, hammingWeight (2 ^ k - 1) = k := by
    intro k
    induction k with
    | zero => simp [hammingWeight_zero]
    | succ k ih =>
      have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      have heq : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
        rw [Nat.pow_succ]; omega
      rw [heq, hammingWeight_two_mul_add_one, ih]
  have hw_mem : w ∈ HeavyWords (8 * q) (5 * q) := by
    rw [mem_heavyWords_iff_s4c2]
    refine ⟨hw_lt, ?_⟩
    dsimp [w]
    rw [hwt_all (8 * q)]
    omega
  cases hlist : HeavyWords (8 * q) (5 * q) with
  | nil => rw [hlist] at hw_mem; simp at hw_mem
  | cons _ _ => simp

/-- **S4-C2b.4 (Sublinear Power `k ^ (1 / 22)` Closure)**:
    `1 / 22 ≈ 0.04545 < (1 - H₂(5/8)) / H₂(5/8) ≈ 0.04774`.
    For all `n ≥ 1`, `M₁ ≥ 1`, `M₂ ≥ 1`, and monotone `f : Nat → Nat` with
    `∀ m : Nat, (f m) ^ 22 ≤ M₁ ^ 22 * (m + 1)`:
    two-sided bounded deviation `2^m ≤ M₂ * 3^{S_m(T^t n)}` and `3^{S_m(T^t n)} ≤ f m * 2^m`
    unconditionally forces `EventuallyPeriodicParity n`. -/
theorem sublinear_pow22_surplus_shannon_exclusion
    {n M₁ M₂ : Nat} (hn : 1 ≤ n) (hM1 : 1 ≤ M₁) (hM2 : 1 ≤ M₂)
    (f : Nat → Nat) (hf_mono : ∀ a b : Nat, a ≤ b → f a ≤ f b)
    (hsub : ∀ m : Nat, (f m) ^ 22 ≤ M₁ ^ 22 * (m + 1))
    (hlo : ∀ t m : Nat, 2 ^ m ≤ M₂ * 3 ^ oddCount m (iterT t n))
    (hhi : ∀ t m : Nat, 3 ^ oddCount m (iterT t n) ≤ f m * 2 ^ m) :
    EventuallyPeriodicParity n := by
  let r := max 1 (len2 M₂ + len2 (2 * M₁ ^ 22) + len2 (M₁ ^ 22 * (2 * n) ^ 22))
  let q := 42 * r
  let S := HeavyWords (8 * q) (5 * q)
  let P := S.length
  have hr1 : 1 ≤ r := Nat.le_max_left _ _
  have hq1 : 1 ≤ q := by dsimp [q]; omega
  have hM2_lt : M₂ < 2 ^ len2 M₂ := (pow2_len2_bounds hM2).2.2
  have hM2_le_pow : M₂ ≤ 2 ^ (3 * r) := by
    have hlen : len2 M₂ ≤ 3 * r := by
      have h1 : len2 M₂ ≤ r := Nat.le_trans (by omega) (Nat.le_max_right _ _)
      omega
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le hM2_lt (Nat.pow_le_pow_right (by decide) hlen))
  have hM2_243 : M₂ * 243 ^ q ≤ 256 ^ q := by
    have hpow := pow2_mul_pow243_le_pow256 (3 * r)
    have hq_eq : 14 * (3 * r) = q := by dsimp [q]; omega
    rw [hq_eq] at hpow
    exact Nat.le_trans (Nat.mul_le_mul_right (243 ^ q) hM2_le_pow) hpow
  have hmem : ∀ t : Nat, t ≤ P → bitPack (8 * q) t n ∈ S := fun t _ =>
    heavyWords_mem_of_window_lower_s4c2 hM2_243 (hlo t (8 * q))
  have hP_pos : 1 ≤ P := heavyWords_nonempty_of_pos hq1
  have hP_lt : P < 2 ^ (8 * q) := heavyWords_len_lt_pow2 hq1
  have h2M1_pos : 1 ≤ 2 * M₁ ^ 22 := by
    have h := Nat.pow_pos (by omega : 0 < M₁) (n := 22)
    omega
  have h2M1_lt : 2 * M₁ ^ 22 < 2 ^ (14 * r) := by
    have hlt := (pow2_len2_bounds h2M1_pos).2.2
    have hlen : len2 (2 * M₁ ^ 22) ≤ 14 * r := by
      have h1 : len2 (2 * M₁ ^ 22) ≤ r := Nat.le_trans (by omega) (Nat.le_max_right _ _)
      omega
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hlen)
  have hfP_P_lt : f P * P < 2 ^ (8 * q) := by
    have hsubP := hsub P
    have hP1 : P + 1 ≤ 2 * P := by omega
    have hpow22 : (f P * P) ^ 22 < 2 ^ (14 * r) * P ^ 23 := by
      rw [Nat.mul_pow]
      have h1 : (f P) ^ 22 * P ^ 22 ≤ M₁ ^ 22 * (P + 1) * P ^ 22 :=
        Nat.mul_le_mul_right (P ^ 22) hsubP
      have h2 : M₁ ^ 22 * (P + 1) * P ^ 22 ≤ (2 * M₁ ^ 22) * P ^ 23 := by
        have hP23 : (2 * P) * P ^ 22 = 2 * P ^ 23 := by
          rw [Nat.pow_succ P 22]; ac_rfl
        have hm := Nat.mul_le_mul_left (M₁ ^ 22) (Nat.mul_le_mul_right (P ^ 22) hP1)
        rw [hP23] at hm
        have hL : M₁ ^ 22 * ((P + 1) * P ^ 22) = M₁ ^ 22 * (P + 1) * P ^ 22 := by ac_rfl
        have hR : M₁ ^ 22 * (2 * P ^ 23) = (2 * M₁ ^ 22) * P ^ 23 := by ac_rfl
        rwa [hL, hR] at hm
      have h3 : (2 * M₁ ^ 22) * P ^ 23 < 2 ^ (14 * r) * P ^ 23 :=
        Nat.mul_lt_mul_of_pos_right h2M1_lt (Nat.pow_pos hP_pos)
      exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) h3
    have h84_pos : 0 < 84375 ^ (23 * q) := Nat.pow_pos (by decide)
    have hmul := Nat.mul_lt_mul_of_pos_left hpow22 h84_pos
    have hhw23 : 84375 ^ (23 * q) * P ^ 23 ≤ 16777216 ^ (23 * q) := by
      have h1 := Nat.pow_le_pow_left (heavyWords_35_bound q) 23
      rw [Nat.mul_pow, ← Nat.pow_mul 84375 q 23, ← Nat.pow_mul 16777216 q 23, Nat.mul_comm q 23] at h1
      exact h1
    have hgap := heavyWords_23_pow_bound (14 * r)
    have h3k_eq : 3 * (14 * r) = q := by dsimp [q]; omega
    rw [h3k_eq] at hgap
    have hL_eq : 84375 ^ (23 * q) * (2 ^ (14 * r) * P ^ 23) =
        2 ^ (14 * r) * (84375 ^ (23 * q) * P ^ 23) := by ac_rfl
    have h1 : 2 ^ (14 * r) * (84375 ^ (23 * q) * P ^ 23) ≤ 2 ^ (14 * r) * 16777216 ^ (23 * q) :=
      Nat.mul_le_mul_left (2 ^ (14 * r)) hhw23
    have hR_eq : 84375 ^ (23 * q) * 2 ^ (176 * q) = 84375 ^ (23 * q) * (2 ^ (8 * q)) ^ 22 := by
      rw [← Nat.pow_mul 2 (8 * q) 22]
      have heq : 8 * q * 22 = 176 * q := by omega
      rw [heq]
    have hfull : 84375 ^ (23 * q) * (f P * P) ^ 22 < 84375 ^ (23 * q) * (2 ^ (8 * q)) ^ 22 := by
      refine Nat.lt_of_lt_of_le hmul ?_
      rw [hL_eq, ← hR_eq]
      exact Nat.le_trans h1 hgap
    exact lt_of_pow_lt_pow_left (Nat.lt_of_mul_lt_mul_left hfull)
  have hfP_2n_lt : f P * (2 * n) < 2 ^ (8 * q) := by
    have hM2n_pos : 1 ≤ M₁ ^ 22 * (2 * n) ^ 22 :=
      Nat.mul_le_mul (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hM2n_lt : M₁ ^ 22 * (2 * n) ^ 22 < 2 ^ (168 * q) := by
      have hlt := (pow2_len2_bounds hM2n_pos).2.2
      have hlen : len2 (M₁ ^ 22 * (2 * n) ^ 22) ≤ 168 * q := by
        have h1 : len2 (M₁ ^ 22 * (2 * n) ^ 22) ≤ r := Nat.le_trans (by omega) (Nat.le_max_right _ _)
        dsimp [q]
        omega
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hlen)
    have hpow22 : (f P * (2 * n)) ^ 22 < (2 ^ (8 * q)) ^ 22 := by
      rw [Nat.mul_pow]
      have h1 : (f P) ^ 22 * (2 * n) ^ 22 ≤ M₁ ^ 22 * (P + 1) * (2 * n) ^ 22 :=
        Nat.mul_le_mul_right ((2 * n) ^ 22) (hsub P)
      have h2 : M₁ ^ 22 * (P + 1) * (2 * n) ^ 22 ≤ (M₁ ^ 22 * (2 * n) ^ 22) * 2 ^ (8 * q) := by
        have hL : M₁ ^ 22 * (P + 1) * (2 * n) ^ 22 = (M₁ ^ 22 * (2 * n) ^ 22) * (P + 1) := by ac_rfl
        rw [hL]
        exact Nat.mul_le_mul_left _ (by omega : P + 1 ≤ 2 ^ (8 * q))
      have h3 : (M₁ ^ 22 * (2 * n) ^ 22) * 2 ^ (8 * q) < 2 ^ (168 * q) * 2 ^ (8 * q) :=
        Nat.mul_lt_mul_of_pos_right hM2n_lt (Nat.pow_pos (by decide))
      have hR : 2 ^ (168 * q) * 2 ^ (8 * q) = (2 ^ (8 * q)) ^ 22 := by
        rw [← Nat.pow_add 2 (168 * q) (8 * q), ← Nat.pow_mul 2 (8 * q) 22]
        have heq : 168 * q + 8 * q = 8 * q * 22 := by omega
        rw [heq]
      rw [← hR]
      exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) h3
    exact lt_of_pow_lt_pow_left hpow22
  have hfP_sum_lt : f P * (2 * n + P) < 2 ^ (8 * q + 1) := by
    rw [Nat.mul_add, Nat.pow_succ, Nat.mul_comm (2 ^ (8 * q)) 2]
    omega
  exact (monotone_surplus_orbit_and_bitPack_exclusion hn f hf_mono hhi).2.2
    S (8 * q) P (Nat.le_refl P) hmem hfP_sum_lt

end CollatzResearch
