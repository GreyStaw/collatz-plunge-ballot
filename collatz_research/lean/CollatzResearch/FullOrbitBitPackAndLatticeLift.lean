import CollatzResearch.Core
import CollatzResearch.HalfDecomposition
import CollatzResearch.AntipodalAndCyclotomicObstruction
import CollatzResearch.MultiEpochInEKTowerAndSharpCorrectionEnvelope
import CollatzResearch.BernsteinCriticalSlopeExclusion
import CollatzResearch.FullOrbitPeakAndExactCyclotomicLTE

/-!
# Stage 4 (`S4-B2`): Full-Orbit `bitPack` Parity-Window Uniqueness & Quadratic/Lattice Lift

Pure `Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorryAx`, zero custom `axiom`,
zero `native_decide`, zero large-range brute force) of the **S4-B2** cross-half confluence
between Module 60 (`bitPack` 2-adic injectivity) and Module 62 (`x_t^{100} < D^{37}`):

1. **S4-B2a (`orbit_pow100_lt_D_pow37_imp_lt_pow2`,
   `cycle_bitPack_uniqueness_and_nonprimitive_iff`,
   `cycle_rhin14_parity_window_uniqueness_and_subword_caps`,
   `nonprimitive_cycle_bitPack_collision_witnesses`)**:
   - Consumes `cycle_full_orbit_peak_supercompression_rhin14` directly (`x_t^100 < D^37`)
     without modifying constants `100, 37`.
   - Establishes `∀ t, iterT t n < 2 ^ winLen37 k` at `winLen37 k := (37 * k + 99) / 100`.
   - Proves all `k` cyclic `L`-bit parity windows `bitPack L i n` (`i < k`) are pairwise
     distinct for primitive cycles (`hsim`), characterizes `bitPack` equality as `i % k = j % k`,
     and derives strict `< 0.37k` (`100 * m < 37 * k`) caps on repeated subwords and constant
     runs (`0^m`, `1^m`), plus `< L + p` caps on locally `p`-periodic segments.
   - Proves `hsim` is necessary and sufficient for `bitPack` uniqueness under `x_t < 2^L`,
     with explicit `(n = 1, k = 4)` and parametric `k = g * k₀` (`g ≥ 2`) collision witnesses.

2. **S4-B2b (`cycle_quad_and_lattice_lift_of_pow100_lt_D37`,
   `cycle_rhin14_quadratic_congruence_and_lattice_lift_lock`)**:
   - Proves `C_k(x_t) = D * x_t`, `x_a * x_b < D`, and exact quadratic congruence lifting
     `C_k(x_a) * C_k(x_b) ≡ C_k(x_c) * C_k(x_d) (mod D^3) ↔ x_a * x_b ≡ x_c * x_d (mod D)
     → x_a * x_b = x_c * x_d`.
   - Proves linear (`(coeffL1Norm terms)^100 ≤ D^63`, concrete `≤ 2^68`) and bilinear/quadratic
     (`(quadL1Norm qterms)^100 ≤ D^26`, concrete `≤ 2^28`) `mod D → = 0` lattice lift locks,
     bypassing Module 63 No-Go #2 (`abc_on_3S_plus_D_unclosability_witness`).
-/

namespace CollatzResearch

/-! ## Public Definitions -/

/-- Ceiling of `37 * k / 100`, the cyclic parity-window length forced by `x_t^100 < D^37`. -/
def winLen37 (k : Nat) : Nat :=
  (37 * k + 99) / 100

/-- Linear combination `∑ c_i * x_{t_i}` along the orbit of `n`. -/
def orbitLinComb (n : Nat) : List (Int × Nat) → Int
  | [] => 0
  | (c, t) :: rest => c * (iterT t n : Int) + orbitLinComb n rest

/-- Linear combination `∑ c_i * C_k(x_{t_i})` of `k`-step correction terms along the orbit of `n`. -/
def corrLinComb (k n : Nat) : List (Int × Nat) → Int
  | [] => 0
  | (c, t) :: rest => c * (correctionTerm k (iterT t n) : Int) + corrLinComb k n rest

/-- `L^1`-norm `∑ |c_i|` of coefficients in a linear combination. -/
def coeffL1Norm : List (Int × Nat) → Nat
  | [] => 0
  | (c, _) :: rest => c.natAbs + coeffL1Norm rest

/-- Maximum orbit value `max_i x_{t_i}` appearing in a linear combination (0 if empty). -/
def orbitMax (n : Nat) : List (Int × Nat) → Nat
  | [] => 0
  | (_, t) :: rest => max (iterT t n) (orbitMax n rest)

/-- Bilinear / quadratic combination `∑ c_m * x_{a_m} * x_{b_m}` along the orbit of `n`. -/
def orbitQuadComb (n : Nat) : List (Int × Nat × Nat) → Int
  | [] => 0
  | (c, a, b) :: rest => c * (iterT a n : Int) * (iterT b n : Int) + orbitQuadComb n rest

/-- Bilinear / quadratic combination `∑ c_m * C_k(x_{a_m}) * C_k(x_{b_m})` along the orbit of `n`. -/
def corrQuadComb (k n : Nat) : List (Int × Nat × Nat) → Int
  | [] => 0
  | (c, a, b) :: rest =>
      c * (correctionTerm k (iterT a n) : Int) * (correctionTerm k (iterT b n) : Int) +
      corrQuadComb k n rest

/-- `L^1`-norm `∑ |c_m|` of coefficients in a quadratic combination. -/
def quadL1Norm : List (Int × Nat × Nat) → Nat
  | [] => 0
  | (c, _, _) :: rest => c.natAbs + quadL1Norm rest

/-- Maximum quadratic product `max_m (x_{a_m} * x_{b_m})` appearing in a quadratic combination (0 if empty). -/
def orbitQuadMax (n : Nat) : List (Int × Nat × Nat) → Nat
  | [] => 0
  | (_, a, b) :: rest => max (iterT a n * iterT b n) (orbitQuadMax n rest)

/-! ## Private Arithmetic, 2-adic, and Cycle-Shift Helpers -/

private theorem pow_lt_pow_right_s4b2 {a : Nat} (ha : 1 < a) :
    ∀ {m n : Nat}, m < n → a ^ m < a ^ n := by
  intro m n hmn
  have hdiff : n = m + (n - m) := by omega
  rw [hdiff, Nat.pow_add]
  have hpos : 1 ≤ a ^ m := Nat.pow_pos (by omega)
  have hgt : 1 < a ^ (n - m) := by
    have h1 : 1 ≤ n - m := by omega
    have hpow := Nat.pow_le_pow_right (by omega : 0 < a) h1
    simp only [Nat.pow_one] at hpow
    omega
  exact Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left (a ^ m) hgt)

private theorem pow_lt_imp_lt_s4b2 {a b e : Nat} (hlt : a ^ e < b ^ e) : a < b := by
  rcases Nat.lt_or_ge a b with h | h
  · exact h
  · have hle : b ^ e ≤ a ^ e := Nat.pow_le_pow_left h e
    omega

private theorem mul_lt_mul_strict_s4b2 {a b c d : Nat} (hab : a < b) (hcd : c < d) :
    a * c < b * d := by
  have hb : 0 < b := by omega
  have hd : 0 < d := by omega
  cases c with
  | zero =>
    rw [Nat.mul_zero]
    exact Nat.mul_pos hb hd
  | succ c' =>
    have h1 : a * (c' + 1) < b * (c' + 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
    have h2 : b * (c' + 1) ≤ b * d := Nat.mul_le_mul_left b (Nat.le_of_lt hcd)
    omega

private theorem pow3_odd_s4b2 (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.pow_succ]
    omega

private theorem euclid_pow2_dvd_s4b2 : ∀ (L S z : Nat), 2 ^ L ∣ 3 ^ S * z → 2 ^ L ∣ z := by
  intro L
  induction L with
  | zero => intro _ z _; exact Nat.one_dvd z
  | succ L ih =>
    intro S z hdvd
    rcases hdvd with ⟨q, hq⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ L) 2] at hq
    have hmod : (3 ^ S * z) % 2 = 0 := by rw [hq, Nat.mul_assoc]; omega
    have h3odd := pow3_odd_s4b2 S
    have hz_even : z % 2 = 0 := by
      have hm := Nat.mul_mod (3 ^ S) z 2
      rw [hmod, h3odd, Nat.one_mul] at hm
      omega
    have hz2 : z = 2 * (z / 2) := by omega
    rw [hz2, Nat.mul_left_comm (3 ^ S) 2 (z / 2), Nat.mul_assoc 2 (2 ^ L) q] at hq
    have hL_eq : 2 ^ L * q = 3 ^ S * (z / 2) :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq.symm
    obtain ⟨r, hr⟩ := ih S (z / 2) ⟨q, hL_eq.symm⟩
    refine ⟨r, ?_⟩
    rw [hz2, hr, Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc]

private theorem bitPack_eq_imp_parity_eq_s4b2 :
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

private theorem parity_eq_imp_bitPack_eq_s4b2 :
    ∀ L t₁ t₂ n : Nat,
      (∀ j : Nat, j < L → parity (t₁ + j) n = parity (t₂ + j) n) →
      bitPack L t₁ n = bitPack L t₂ n := by
  intro L
  induction L with
  | zero => intro _ _ _ _; rfl
  | succ L ih =>
    intro t₁ t₂ n hpar
    simp only [bitPack]
    have h0 : parity t₁ n = parity t₂ n := by
      simpa using hpar 0 (by omega)
    have htail : bitPack L (t₁ + 1) n = bitPack L (t₂ + 1) n := by
      apply ih
      intro j hj
      have h1 : t₁ + 1 + j = t₁ + (j + 1) := by omega
      have h2 : t₂ + 1 + j = t₂ + (j + 1) := by omega
      rw [h1, h2]
      exact hpar (j + 1) (by omega)
    omega

private theorem bitPack_eq_iff_parity_eq_s4b2 (L t₁ t₂ n : Nat) :
    bitPack L t₁ n = bitPack L t₂ n ↔
      ∀ j : Nat, j < L → parity (t₁ + j) n = parity (t₂ + j) n :=
  ⟨bitPack_eq_imp_parity_eq_s4b2 L t₁ t₂ n, parity_eq_imp_bitPack_eq_s4b2 L t₁ t₂ n⟩

private theorem iterT_eq_of_parity_window_eq_s4b2 {n t₁ t₂ L : Nat}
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
      euclid_pow2_dvd_s4b2 L (oddCount L y) (y - x) ⟨iterT L y - iterT L x, hdiff_eq.symm⟩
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
      euclid_pow2_dvd_s4b2 L (oddCount L y) (x - y) ⟨iterT L x - iterT L y, hdiff_eq.symm⟩
    have hsub_zero : x - y = 0 := by
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => simpa using hq
      | succ q' =>
        have h1 : 2 ^ L ≤ 2 ^ L * (q' + 1) := Nat.le_mul_of_pos_right (2 ^ L) (by omega)
        omega
    dsimp only [x, y] at hyx hsub_zero
    omega

private theorem iterT_mul_cycle_s4b2 {k n : Nat} (hcyc : iterT k n = n) :
    ∀ q : Nat, iterT (q * k) n = n := by
  intro q
  induction q with
  | zero => simp [iterT]
  | succ q ih =>
    rw [Nat.succ_mul, iterT_add, ih, hcyc]

private theorem iterT_mod_cycle_s4b2 {k n : Nat} (_hk : 1 ≤ k) (hcyc : iterT k n = n)
    (t : Nat) : iterT t n = iterT (t % k) n := by
  have hdiv : t = (t / k) * k + t % k := by
    have := Nat.div_add_mod t k
    rw [Nat.mul_comm] at this
    exact this.symm
  have hiter : iterT t n = iterT ((t / k) * k + t % k) n := by rw [← hdiv]
  rw [hiter, iterT_add, iterT_mul_cycle_s4b2 hcyc]

private theorem iterT_cycle_shift_s4b2 {k n : Nat} (hcyc : iterT k n = n) (j : Nat) :
    iterT k (iterT j n) = iterT j n := by
  rw [← iterT_add, Nat.add_comm j k, iterT_add, hcyc]

private theorem parity_mod_cycle_s4b2 {k n : Nat} (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (t : Nat) : parity t n = parity (t % k) n := by
  unfold parity
  rw [iterT_mod_cycle_s4b2 hk hcyc t]

private theorem bitPack_mod_cycle_s4b2 {k n L : Nat} (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (t : Nat) : bitPack L t n = bitPack L (t % k) n := by
  apply parity_eq_imp_bitPack_eq_s4b2
  intro j _
  rw [parity_mod_cycle_s4b2 hk hcyc (t + j), parity_mod_cycle_s4b2 hk hcyc (t % k + j)]
  have hmod : (t + j) % k = (t % k + j) % k := by
    rw [Nat.add_mod t j k, Nat.add_mod (t % k) j k, Nat.mod_mod]
  rw [hmod]

private theorem oddCount_pos_of_cycle_s4b2 {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hcyc : iterT k n = n) : 1 ≤ oddCount k n := by
  rcases Nat.eq_zero_or_pos (oddCount k n) with hzero | hpos
  · exfalso
    have hall_zero : ∀ m : Nat, oddCount m n = 0 → correctionTerm m n = 0 := by
      intro m
      induction m with
      | zero => intro _; simp [correctionTerm]
      | succ m ih =>
        intro hm
        simp only [oddCount] at hm
        have h1 : oddCount m n = 0 := by omega
        have hp : parity m n = 0 := by omega
        simp [correctionTerm, hp, ih h1]
    have hC : correctionTerm k n = 0 := hall_zero k hzero
    have hid := trajectory_identity k n
    rw [hcyc, hzero, hC] at hid
    simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero] at hid
    have hpow : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      simpa using this
    have hlt : n < 2 ^ k * n := by
      have : 2 * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n hpow
      omega
    omega
  · exact hpos

private theorem all_zero_run_imples_s4b2 :
    ∀ (L x : Nat), (∀ d : Nat, d < L → parity d x = 0) →
      oddCount L x = 0 ∧ correctionTerm L x = 0 := by
  intro L
  induction L with
  | zero =>
    intro x _
    simp [oddCount, correctionTerm]
  | succ L ih =>
    intro x hpar
    have hprev := ih x (fun d hd => hpar d (by omega))
    have hL := hpar L (by omega)
    constructor
    · simp [oddCount, hprev.1, hL]
    · simp [correctionTerm, hprev.2, hL]

private theorem all_one_run_implies_s4b2 :
    ∀ (L x : Nat), (∀ d : Nat, d < L → parity d x = 1) →
      oddCount L x = L ∧ correctionTerm L x + 2 ^ L = 3 ^ L := by
  intro L
  induction L with
  | zero =>
    intro x _
    simp [oddCount, correctionTerm]
  | succ L ih =>
    intro x hpar
    have hprev := ih x (fun d hd => hpar d (by omega))
    have hL := hpar L (by omega)
    constructor
    · simp [oddCount, hprev.1, hL]
    · simp only [correctionTerm, hL, Nat.one_ne_zero, ↓reduceIte]
      rw [Nat.pow_succ 2 L, Nat.pow_succ 3 L]
      omega

private theorem pow2_add_one_le_pow3_s4b2 :
    ∀ L : Nat, 1 ≤ L → 2 ^ L + 1 ≤ 3 ^ L := by
  intro L hL
  induction L with
  | zero => omega
  | succ L ih =>
    cases L with
    | zero => decide
    | succ L' =>
      have hih := ih (by omega)
      rw [Nat.pow_succ 2, Nat.pow_succ 3]
      omega

private theorem winLen37_bounds_s4b2 {k : Nat} (hk : 2 ≤ k) :
    1 ≤ winLen37 k ∧ winLen37 k < k ∧ 37 * k ≤ 100 * winLen37 k ∧
      100 * (winLen37 k - 1) < 37 * k := by
  unfold winLen37
  have hdiv := Nat.div_add_mod (37 * k + 99) 100
  have hmod : (37 * k + 99) % 100 < 100 := Nat.mod_lt _ (by decide)
  omega

private theorem natAbs_cast_s4b2 (n : Nat) : (n : Int).natAbs = n := rfl

private theorem natAbsDiff_mul_left_s4b2 (d a b : Nat) :
    natAbsDiff (d * a) (d * b) = d * natAbsDiff a b := by
  cases d with
  | zero => simp [natAbsDiff]
  | succ d' =>
    unfold natAbsDiff
    by_cases h : a ≤ b
    · have hm : (d' + 1) * a ≤ (d' + 1) * b := Nat.mul_le_mul_left (d' + 1) h
      simp [h, hm, Nat.mul_sub_left_distrib]
    · have h' : b ≤ a := by omega
      have hnot : ¬ ((d' + 1) * a ≤ (d' + 1) * b) := by
        intro hle
        have := Nat.le_of_mul_le_mul_left hle (by omega : 0 < d' + 1)
        omega
      simp [h, hnot, Nat.mul_sub_left_distrib]

private theorem mod_eq_iff_dvd_natAbsDiff_s4b2 {m x y : Nat} (hm : 1 ≤ m) :
    x % m = y % m ↔ m ∣ natAbsDiff x y := by
  unfold natAbsDiff
  by_cases hxy : x ≤ y
  · simp only [hxy, ↓reduceIte]
    constructor
    · intro hmod
      have hx : x = m * (x / m) + x % m := by
        have := Nat.div_add_mod x m; omega
      have hy : y = m * (y / m) + y % m := by
        have := Nat.div_add_mod y m; omega
      have hmul_le : m * (x / m) ≤ m * (y / m) := by omega
      have hdiv_le : x / m ≤ y / m := Nat.le_of_mul_le_mul_left hmul_le (by omega)
      refine ⟨y / m - x / m, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    · rintro ⟨q, hq⟩
      have hy : y = x + m * q := by omega
      rw [hy, Nat.add_mul_mod_self_left]
  · simp only [hxy, ↓reduceIte]
    constructor
    · intro hmod
      have hx : x = m * (x / m) + x % m := by
        have := Nat.div_add_mod x m; omega
      have hy : y = m * (y / m) + y % m := by
        have := Nat.div_add_mod y m; omega
      have hmul_le : m * (y / m) ≤ m * (x / m) := by omega
      have hdiv_le : y / m ≤ x / m := Nat.le_of_mul_le_mul_left hmul_le (by omega)
      refine ⟨x / m - y / m, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    · rintro ⟨q, hq⟩
      have hx : x = y + m * q := by omega
      rw [hx, Nat.add_mul_mod_self_left]

private theorem orbitLinComb_natAbs_le_s4b2 (n : Nat) :
    ∀ terms : List (Int × Nat),
      (orbitLinComb n terms).natAbs ≤ coeffL1Norm terms * orbitMax n terms := by
  intro terms
  induction terms with
  | nil => simp [orbitLinComb, coeffL1Norm, orbitMax]
  | cons hd rest ih =>
    rcases hd with ⟨c, t⟩
    simp only [orbitLinComb, coeffL1Norm, orbitMax]
    have htri := Int.natAbs_add_le (c * (iterT t n : Int)) (orbitLinComb n rest)
    have hmul : (c * (iterT t n : Int)).natAbs = c.natAbs * iterT t n := by
      rw [Int.natAbs_mul, natAbs_cast_s4b2]
    have hleft : c.natAbs * iterT t n ≤ c.natAbs * max (iterT t n) (orbitMax n rest) :=
      Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
    have hright : coeffL1Norm rest * orbitMax n rest ≤
        coeffL1Norm rest * max (iterT t n) (orbitMax n rest) :=
      Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
    rw [Nat.add_mul]
    omega

private theorem orbitMax_pow100_lt_s4b2 {n D : Nat}
    (hbound : ∀ t : Nat, (iterT t n) ^ 100 < D ^ 37) :
    ∀ terms : List (Int × Nat), terms ≠ [] → (orbitMax n terms) ^ 100 < D ^ 37 := by
  intro terms hne
  induction terms with
  | nil => contradiction
  | cons hd rest ih =>
    rcases hd with ⟨c, t⟩
    simp only [orbitMax]
    cases rest with
    | nil =>
      simp only [orbitMax]
      have hmax : max (iterT t n) 0 = iterT t n := Nat.max_eq_left (Nat.zero_le _)
      rw [hmax]
      exact hbound t
    | cons hd2 rest2 =>
      have hih := ih (by simp)
      by_cases hm : iterT t n ≤ orbitMax n (hd2 :: rest2)
      · rw [Nat.max_eq_right hm]
        exact hih
      · rw [Nat.max_eq_left (by omega)]
        exact hbound t

private theorem corrLinComb_eq_mul_s4b2 {k n D : Nat}
    (hC : ∀ t : Nat, correctionTerm k (iterT t n) = D * iterT t n) :
    ∀ terms : List (Int × Nat),
      corrLinComb k n terms = (D : Int) * orbitLinComb n terms := by
  intro terms
  induction terms with
  | nil => simp [corrLinComb, orbitLinComb]
  | cons hd rest ih =>
    rcases hd with ⟨c, t⟩
    simp only [corrLinComb, orbitLinComb, hC t, Int.natCast_mul]
    rw [ih, Int.mul_add]
    have hterm : c * ((D : Int) * (iterT t n : Int)) =
        (D : Int) * (c * (iterT t n : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm c (D : Int), Int.mul_assoc]
    rw [hterm]

private theorem orbitQuadComb_natAbs_le_s4b2 (n : Nat) :
    ∀ qterms : List (Int × Nat × Nat),
      (orbitQuadComb n qterms).natAbs ≤ quadL1Norm qterms * orbitQuadMax n qterms := by
  intro qterms
  induction qterms with
  | nil => simp [orbitQuadComb, quadL1Norm, orbitQuadMax]
  | cons hd rest ih =>
    rcases hd with ⟨c, a, b⟩
    simp only [orbitQuadComb, quadL1Norm, orbitQuadMax]
    have htri := Int.natAbs_add_le (c * (iterT a n : Int) * (iterT b n : Int)) (orbitQuadComb n rest)
    have hmul : (c * (iterT a n : Int) * (iterT b n : Int)).natAbs =
        c.natAbs * (iterT a n * iterT b n) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_cast_s4b2, natAbs_cast_s4b2, Nat.mul_assoc]
    have hleft : c.natAbs * (iterT a n * iterT b n) ≤
        c.natAbs * max (iterT a n * iterT b n) (orbitQuadMax n rest) :=
      Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
    have hright : quadL1Norm rest * orbitQuadMax n rest ≤
        quadL1Norm rest * max (iterT a n * iterT b n) (orbitQuadMax n rest) :=
      Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
    rw [Nat.add_mul]
    omega

private theorem orbitQuadMax_pow100_lt_s4b2 {n D : Nat}
    (hquad : ∀ a b : Nat, (iterT a n * iterT b n) ^ 100 < D ^ 74) :
    ∀ qterms : List (Int × Nat × Nat), qterms ≠ [] → (orbitQuadMax n qterms) ^ 100 < D ^ 74 := by
  intro qterms hne
  induction qterms with
  | nil => contradiction
  | cons hd rest ih =>
    rcases hd with ⟨c, a, b⟩
    simp only [orbitQuadMax]
    cases rest with
    | nil =>
      simp only [orbitQuadMax]
      have hmax : max (iterT a n * iterT b n) 0 = iterT a n * iterT b n :=
        Nat.max_eq_left (Nat.zero_le _)
      rw [hmax]
      exact hquad a b
    | cons hd2 rest2 =>
      have hih := ih (by simp)
      by_cases hm : iterT a n * iterT b n ≤ orbitQuadMax n (hd2 :: rest2)
      · rw [Nat.max_eq_right hm]
        exact hih
      · rw [Nat.max_eq_left (by omega)]
        exact hquad a b

private theorem corrQuadComb_eq_mul_s4b2 {k n D : Nat}
    (hC : ∀ t : Nat, correctionTerm k (iterT t n) = D * iterT t n) :
    ∀ qterms : List (Int × Nat × Nat),
      corrQuadComb k n qterms = (D : Int) * (D : Int) * orbitQuadComb n qterms := by
  intro qterms
  induction qterms with
  | nil => simp [corrQuadComb, orbitQuadComb]
  | cons hd rest ih =>
    rcases hd with ⟨c, a, b⟩
    simp only [corrQuadComb, orbitQuadComb, hC a, hC b, Int.natCast_mul]
    rw [ih, Int.mul_add]
    have hterm : c * ((D : Int) * (iterT a n : Int)) * ((D : Int) * (iterT b n : Int)) =
        (D : Int) * (D : Int) * (c * (iterT a n : Int) * (iterT b n : Int)) := by
      ac_rfl
    rw [hterm]

private theorem int_mul_dvd_mul_iff_left_s4b2 {a b c : Int} (ha : a ≠ 0) :
    (a * b) ∣ (a * c) ↔ b ∣ c := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h1 : a * c = a * (b * q) := by
      calc a * c = (a * b) * q := hq
        _ = a * (b * q) := Int.mul_assoc a b q
    exact Int.eq_of_mul_eq_mul_left ha h1
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [hq, Int.mul_assoc]

/-! ## Public Theorems: S4-B2a & S4-B2b -/

/-- **S4-B2a (Layer 1 — Power-Bound Bridge)**:
    If `∀ t, x_t^100 < D^37` along a cycle and `37 * k ≤ 100 * L`, then `∀ t, x_t < 2^L`. -/
theorem orbit_pow100_lt_D_pow37_imp_lt_pow2
    {n k L : Nat} (_hcyc : iterT k n = n) (_hS : 1 ≤ oddCount k n)
    (hbound : ∀ t : Nat, (iterT t n) ^ 100 < (2 ^ k - 3 ^ oddCount k n) ^ 37)
    (hL : 37 * k ≤ 100 * L) :
    ∀ t : Nat, iterT t n < 2 ^ L := by
  intro t
  let D := 2 ^ k - 3 ^ oddCount k n
  have hD_le : D ≤ 2 ^ k := Nat.sub_le (2 ^ k) (3 ^ oddCount k n)
  have hpow37 : D ^ 37 ≤ (2 ^ k) ^ 37 := Nat.pow_le_pow_left hD_le 37
  have hpow2_mul1 : (2 ^ k) ^ 37 = 2 ^ (37 * k) := by
    rw [← Nat.pow_mul, Nat.mul_comm k 37]
  have hpow2_le : 2 ^ (37 * k) ≤ 2 ^ (100 * L) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hL
  have hpow2_mul2 : 2 ^ (100 * L) = (2 ^ L) ^ 100 := by
    rw [Nat.mul_comm 100 L, Nat.pow_mul]
  have hlt_pow : (iterT t n) ^ 100 < (2 ^ L) ^ 100 := by
    have h1 := hbound t
    change (iterT t n) ^ 100 < D ^ 37 at h1
    omega
  exact pow_lt_imp_lt_s4b2 hlt_pow

/-- **S4-B2a (Layer 1 — `bitPack` Uniqueness ↔ Primitivity Equivalence)**:
    Under `iterT k n = n` (`1 ≤ k`) and `∀ t, iterT t n < 2^L`, pairwise distinctness of
    the `k` cyclic `L`-bit `bitPack` windows is equivalent to primitivity (`hsim`), and
    forces `bitPack L i n = bitPack L j n ↔ i % k = j % k` for all `i, j : Nat`. -/
theorem cycle_bitPack_uniqueness_and_nonprimitive_iff
    {n k L : Nat} (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hlt : ∀ t : Nat, iterT t n < 2 ^ L) :
    ((∀ i j : Nat, i < j → j < k → bitPack L i n ≠ bitPack L j n) ↔
      (∀ i j : Nat, i < j → j < k → iterT i n ≠ iterT j n)) ∧
    ((∀ i j : Nat, i < j → j < k → iterT i n ≠ iterT j n) →
      ∀ i j : Nat, bitPack L i n = bitPack L j n ↔ i % k = j % k) := by
  have hchar : (∀ i j : Nat, i < j → j < k → iterT i n ≠ iterT j n) →
      ∀ i j : Nat, bitPack L i n = bitPack L j n ↔ i % k = j % k := by
    intro hsim i j
    constructor
    · intro hpack
      have heq_orb : iterT j n = iterT i n :=
        iterT_eq_of_parity_window_eq_s4b2 (hlt i) (hlt j)
          (bitPack_eq_imp_parity_eq_s4b2 L i j n hpack)
      rw [iterT_mod_cycle_s4b2 hk hcyc i, iterT_mod_cycle_s4b2 hk hcyc j] at heq_orb
      have hi_lt : i % k < k := Nat.mod_lt i hk
      have hj_lt : j % k < k := Nat.mod_lt j hk
      rcases Nat.lt_trichotomy (i % k) (j % k) with hlt_mod | heq_mod | hgt_mod
      · exfalso
        exact hsim (i % k) (j % k) hlt_mod hj_lt heq_orb.symm
      · exact heq_mod
      · exfalso
        exact hsim (j % k) (i % k) hgt_mod hi_lt heq_orb
    · intro hmod
      rw [bitPack_mod_cycle_s4b2 hk hcyc i, bitPack_mod_cycle_s4b2 hk hcyc j, hmod]
  refine ⟨?_, hchar⟩
  constructor
  · intro huniq i j hij hjk heq
    apply huniq i j hij hjk
    apply parity_eq_imp_bitPack_eq_s4b2
    intro d _
    unfold parity
    rw [iterT_add i d n, iterT_add j d n, heq]
  · intro hsim i j hij hjk hpack
    have hmod := (hchar hsim i j).mp hpack
    have hi : i % k = i := Nat.mod_eq_of_lt (by omega)
    have hj : j % k = j := Nat.mod_eq_of_lt hjk
    omega

/-- **S4-B2a (Layer 2 — Rhin-14 Full-Orbit Parity-Window Uniqueness & Subword Caps)**:
    For any primitive minimal cycle with `1670000000000 ≤ n` under Rhin `(14, 458)`, at
    `L := winLen37 k = ⌈37k/100⌉`, all `k` cyclic `L`-bit `bitPack` windows are distinct,
    every repeated cyclic subword and every constant run (`0^m` or `1^m`) has length
    strictly `< L` and `< 0.37 * k` (`100 * m < 37 * k`), and every locally `p`-periodic
    segment (`¬ k ∣ p`) has length `< L + p`. -/
theorem cycle_rhin14_parity_window_uniqueness_and_subword_caps
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n)
    (hn : 1670000000000 ≤ n) :
    let L := winLen37 k
    (2 ≤ k ∧ 1 ≤ L ∧ L < k ∧ 37 * k ≤ 100 * L) ∧
    (∀ t : Nat, iterT t n < 2 ^ L) ∧
    (∀ i j : Nat, i < j → j < k → bitPack L i n ≠ bitPack L j n) ∧
    (∀ i j : Nat, bitPack L i n = bitPack L j n ↔ i % k = j % k) ∧
    (∀ i j m : Nat, i % k ≠ j % k →
      (∀ d : Nat, d < m → parity (i + d) n = parity (j + d) n) →
      m < L ∧ 100 * m < 37 * k) ∧
    (∀ i m b : Nat,
      (∀ d : Nat, d < m → parity (i + d) n = b) →
      m < L ∧ 100 * m < 37 * k) ∧
    (∀ i p m : Nat, ¬ (k ∣ p) →
      (∀ d : Nat, d + p < m → parity (i + d) n = parity (i + d + p) n) →
      m < L + p) := by
  intro L
  have hn2 : 2 ≤ n := by omega
  have hS : 1 ≤ oddCount k n := oddCount_pos_of_cycle_s4b2 hn2 hk hcyc
  have h3lt2 := (cycle_sharp_global_upper_bound hcyc hS).1
  have hk2 : 2 ≤ k := by
    by_cases hk1 : 2 ≤ k
    · exact hk1
    · have hkeq : k = 1 := by omega
      have h3ge : 3 ≤ 3 ^ oddCount k n := by
        have := Nat.pow_le_pow_right (by decide : 0 < 3) hS
        simpa using this
      have h2lt : 3 ^ oddCount k n < 2 ^ 1 := by
        simpa [hkeq] using h3lt2
      omega
  obtain ⟨hL1, hLk, hL_ge, hL_lt⟩ := winLen37_bounds_s4b2 hk2
  have hsuper := (cycle_full_orbit_peak_supercompression_rhin14 hlog hk hcyc hsim hmin).2 hn
  have hbound : ∀ t : Nat, (iterT t n) ^ 100 < (2 ^ k - 3 ^ oddCount k n) ^ 37 := hsuper.1
  have hlt_pow2 : ∀ t : Nat, iterT t n < 2 ^ L :=
    orbit_pow100_lt_D_pow37_imp_lt_pow2 hcyc hS hbound hL_ge
  have hbp := cycle_bitPack_uniqueness_and_nonprimitive_iff hk hcyc hlt_pow2
  have huniq : ∀ i j : Nat, i < j → j < k → bitPack L i n ≠ bitPack L j n :=
    hbp.1.mpr hsim
  have hiff : ∀ i j : Nat, bitPack L i n = bitPack L j n ↔ i % k = j % k :=
    hbp.2 hsim
  have hrep : ∀ i j m : Nat, i % k ≠ j % k →
      (∀ d : Nat, d < m → parity (i + d) n = parity (j + d) n) →
      m < L ∧ 100 * m < 37 * k := by
    intro i j m hne hpar
    have hm_lt : m < L := by
      rcases Nat.lt_or_ge m L with hltm | hLm
      · exact hltm
      · exfalso
        have hpack : bitPack L i n = bitPack L j n :=
          parity_eq_imp_bitPack_eq_s4b2 L i j n (fun d hd => hpar d (by omega))
        exact hne ((hiff i j).mp hpack)
    have h100 : 100 * m < 37 * k := by
      have hm_le : m ≤ L - 1 := by omega
      have : 100 * m ≤ 100 * (L - 1) := Nat.mul_le_mul_left 100 hm_le
      omega
    exact ⟨hm_lt, h100⟩
  have hrun : ∀ i m b : Nat,
      (∀ d : Nat, d < m → parity (i + d) n = b) →
      m < L ∧ 100 * m < 37 * k := by
    intro i m b hpar
    have hm_lt : m < L := by
      rcases Nat.lt_or_ge m L with hltm | hLm
      · exact hltm
      · exfalso
        let x := iterT i n
        have hx_pos : 1 ≤ x := iterT_pos i (by omega)
        have hpar_x : ∀ d : Nat, d < L → parity d x = b := by
          intro d hd
          dsimp only [x]
          unfold parity
          rw [← iterT_add i d n]
          exact hpar d (by omega)
        have hb_eq : b = parity 0 x := (hpar_x 0 (by omega)).symm
        have hb_lt2 : b < 2 := by
          rw [hb_eq]
          unfold parity
          omega
        rcases Nat.lt_or_ge b 1 with hb0 | hb1
        · have hb_zero : b = 0 := by omega
          have hpar0 : ∀ d : Nat, d < L → parity d x = 0 := by
            intro d hd
            rw [hpar_x d hd, hb_zero]
          obtain ⟨hS0, hC0⟩ := all_zero_run_imples_s4b2 L x hpar0
          have hid := trajectory_identity L x
          rw [hS0, hC0] at hid
          simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero] at hid
          have hLx_pos : 1 ≤ iterT L x := iterT_pos L hx_pos
          have h2L_le : 2 ^ L ≤ x := by
            rw [← hid]
            exact Nat.le_mul_of_pos_right (2 ^ L) hLx_pos
          have hlt_x : x < 2 ^ L := hlt_pow2 i
          omega
        · have hb_one : b = 1 := by omega
          have hpar1 : ∀ d : Nat, d < L → parity d x = 1 := by
            intro d hd
            rw [hpar_x d hd, hb_one]
          obtain ⟨hSL, hCL⟩ := all_one_run_implies_s4b2 L x hpar1
          have hid := trajectory_identity L x
          rw [hSL] at hid
          have hmul_eq : 2 ^ L * (iterT L x + 1) = 3 ^ L * (x + 1) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one, hid]
            omega
          have hdvd : 2 ^ L ∣ (x + 1) :=
            euclid_pow2_dvd_s4b2 L L (x + 1) ⟨iterT L x + 1, hmul_eq.symm⟩
          have hx_lt : x < 2 ^ L := hlt_pow2 i
          have hxeq : x + 1 = 2 ^ L := by
            rcases hdvd with ⟨q, hq⟩
            cases q with
            | zero => omega
            | succ q' =>
              cases q' with
              | zero => simpa using hq
              | succ q'' =>
                have hq' : x + 1 = 2 ^ L * (q'' + 2) := by
                  simpa [Nat.add_assoc] using hq
                have hge : 2 ^ L * 2 ≤ 2 ^ L * (q'' + 2) :=
                  Nat.mul_le_mul_left (2 ^ L) (by omega)
                omega
          have h3_eq : 2 ^ L * (iterT L x + 1) = 2 ^ L * 3 ^ L := by
            rw [hmul_eq, hxeq, Nat.mul_comm (3 ^ L) (2 ^ L)]
          have hiter_eq : iterT L x + 1 = 3 ^ L :=
            Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h3_eq
          have hpow_cmp : 2 ^ L + 1 ≤ 3 ^ L := pow2_add_one_le_pow3_s4b2 L hL1
          have hiter_lt : iterT L x < 2 ^ L := by
            dsimp only [x]
            rw [← iterT_add i L n]
            exact hlt_pow2 (i + L)
          omega
    have h100 : 100 * m < 37 * k := by
      have hm_le : m ≤ L - 1 := by omega
      have : 100 * m ≤ 100 * (L - 1) := Nat.mul_le_mul_left 100 hm_le
      omega
    exact ⟨hm_lt, h100⟩
  have hper : ∀ i p m : Nat, ¬ (k ∣ p) →
      (∀ d : Nat, d + p < m → parity (i + d) n = parity (i + d + p) n) →
      m < L + p := by
    intro i p m hndvd hpar
    rcases Nat.lt_or_ge m (L + p) with hltm | hLp
    · exact hltm
    · exfalso
      have hpack : bitPack L i n = bitPack L (i + p) n := by
        apply parity_eq_imp_bitPack_eq_s4b2
        intro d hd
        have h1 : i + d + p = i + p + d := by omega
        rw [← h1]
        exact hpar d (by omega)
      have hmod := (hiff i (i + p)).mp hpack
      have hi : i = k * (i / k) + i % k := by
        have := Nat.div_add_mod i k; omega
      have hip : i + p = k * ((i + p) / k) + (i + p) % k := by
        have := Nat.div_add_mod (i + p) k; omega
      have hmul_le : k * (i / k) ≤ k * ((i + p) / k) := by omega
      have hdiv_le : i / k ≤ (i + p) / k := Nat.le_of_mul_le_mul_left hmul_le hk
      apply hndvd
      refine ⟨(i + p) / k - i / k, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
  exact ⟨⟨hk2, hL1, hLk, hL_ge⟩, hlt_pow2, huniq, hiff, hrep, hrun, hper⟩

/-- **S4-B2a (Layer 3 — Non-Primitive `bitPack` Collision Witnesses)**:
    (1) Explicit `(n = 1, k = 4)` witness satisfying `iterT 4 1 = 1`, `hmin`, and
    `∀ t, (iterT t 1)^100 < D^37`, yet colliding at `bitPack (winLen37 4) 0 1 = bitPack (winLen37 4) 2 1`;
    (2) General period-multiplied cycle `k = g * k₀` (`2 ≤ g`) colliding at `(0, k₀)`. -/
theorem nonprimitive_cycle_bitPack_collision_witnesses :
    (let n := 1; let k := 4; let D := 2 ^ k - 3 ^ oddCount k n; let L := winLen37 k
     iterT k n = n ∧ (∀ j : Nat, j < k → n ≤ iterT j n) ∧
     (∀ t : Nat, (iterT t n) ^ 100 < D ^ 37) ∧
     0 < 2 ∧ 2 < k ∧ bitPack L 0 n = bitPack L 2 n) ∧
    (∀ n k₀ g L : Nat, 1 ≤ k₀ → 2 ≤ g → iterT k₀ n = n →
      let k := g * k₀
      iterT k n = n ∧
      ((∀ j : Nat, j < k₀ → n ≤ iterT j n) → ∀ j : Nat, j < k → n ≤ iterT j n) ∧
      0 < k₀ ∧ k₀ < k ∧ bitPack L 0 n = bitPack L k₀ n) := by
  constructor
  · dsimp only
    have hcyc1 : iterT 4 1 = 1 := by decide
    have hD_eq : 2 ^ 4 - 3 ^ oddCount 4 1 = 7 := by decide
    have hL_eq : winLen37 4 = 2 := by decide
    have hmin1 : ∀ j : Nat, j < 4 → 1 ≤ iterT j 1 :=
      fun j _ => iterT_pos j (by decide)
    have hbound1 : ∀ t : Nat, (iterT t 1) ^ 100 < (2 ^ 4 - 3 ^ oddCount 4 1) ^ 37 := by
      intro t
      rw [hD_eq]
      have hle2 : iterT t 1 ≤ 2 := by
        rw [iterT_mod_cycle_s4b2 (by decide : 1 ≤ 4) hcyc1 t]
        have hlt4 : t % 4 < 4 := Nat.mod_lt t (by decide)
        match h : t % 4 with
        | 0 => decide
        | 1 => decide
        | 2 => decide
        | 3 => decide
        | _ + 4 => omega
      have hpow_le : (iterT t 1) ^ 100 ≤ 2 ^ 100 := Nat.pow_le_pow_left hle2 100
      have h14 : 2 ^ 14 < 7 ^ 5 := by decide
      have h98 : 2 ^ 98 < 7 ^ 35 := by
        have hpow7 : (2 ^ 14) ^ 7 < (7 ^ 5) ^ 7 := by
          clear hpow_le hle2
          have hpos : ∀ a b : Nat, a < b → 0 < a → a ^ 7 < b ^ 7 := by
            intro a b hab ha
            have h2 := mul_lt_mul_strict_s4b2 hab hab
            have h3 := mul_lt_mul_strict_s4b2 h2 hab
            have h4 := mul_lt_mul_strict_s4b2 h3 hab
            have h5 := mul_lt_mul_strict_s4b2 h4 hab
            have h6 := mul_lt_mul_strict_s4b2 h5 hab
            have h7 := mul_lt_mul_strict_s4b2 h6 hab
            simpa [Nat.pow_succ] using h7
          exact hpos (2 ^ 14) (7 ^ 5) h14 (by decide)
        rw [← Nat.pow_mul, ← Nat.pow_mul] at hpow7
        exact hpow7
      have h2_7 : 2 ^ 2 < 7 ^ 2 := by decide
      have h100_37 : 2 ^ 100 < 7 ^ 37 := by
        have hm := mul_lt_mul_strict_s4b2 h98 h2_7
        rw [← Nat.pow_add, ← Nat.pow_add] at hm
        exact hm
      omega
    have hpack1 : bitPack (winLen37 4) 0 1 = bitPack (winLen37 4) 2 1 := by
      rw [hL_eq]
      decide
    exact ⟨hcyc1, hmin1, hbound1, by decide, by decide, hpack1⟩
  · intro n k₀ g L hk0 hg hcyc0 k
    have hcyc_k : iterT k n = n := iterT_mul_cycle_s4b2 hcyc0 g
    have hmin_k : (∀ j : Nat, j < k₀ → n ≤ iterT j n) → ∀ j : Nat, j < k → n ≤ iterT j n := by
      intro hmin j _
      rw [iterT_mod_cycle_s4b2 hk0 hcyc0 j]
      exact hmin (j % k₀) (Nat.mod_lt j hk0)
    have hk0_lt : k₀ < k := by
      dsimp only [k]
      have : 1 * k₀ < g * k₀ := Nat.mul_lt_mul_of_pos_right (by omega) hk0
      simpa using this
    have hpack : bitPack L 0 n = bitPack L k₀ n := by
      apply parity_eq_imp_bitPack_eq_s4b2
      intro d _
      unfold parity
      rw [Nat.zero_add, iterT_add k₀ d n, hcyc0]
    exact ⟨hcyc_k, hmin_k, hk0, hk0_lt, hpack⟩

/-- **S4-B2b (Layer 1 — Full-Orbit Quadratic Congruence Lifting & Linear/Bilinear Lattice Lift)**:
    Assuming `iterT k n = n`, `1 ≤ oddCount k n`, and `∀ t, x_t^100 < D^37`:
    (1) `1 ≤ D` and `C_k(x_t) = D * x_t`;
    (2) `x_a * x_b < D` and `|x_a * x_b - x_c * x_d| < D`;
    (3) `C_k(x_a)*C_k(x_b) ≡ C_k(x_c)*C_k(x_d) (mod D^3) ↔ x_a*x_b ≡ x_c*x_d (mod D) → x_a*x_b = x_c*x_d`;
    (4) Linear lift lock: `(coeffL1Norm terms)^100 ≤ D^63 → |∑ c_i x_{t_i}| < D`, so `mod D` (or `mod D^2` on `C_k`) forces exact `0` in `ℤ`;
    (5) Bilinear lift lock: `(quadL1Norm qterms)^100 ≤ D^26 → |∑ c_m x_{a_m} x_{b_m}| < D`, so `mod D` (or `mod D^3` on `C_k`) forces exact `0` in `ℤ`. -/
theorem cycle_quad_and_lattice_lift_of_pow100_lt_D37
    {n k : Nat} (hcyc : iterT k n = n) (hS : 1 ≤ oddCount k n)
    (hbound : ∀ t : Nat, (iterT t n) ^ 100 < (2 ^ k - 3 ^ oddCount k n) ^ 37) :
    let D := 2 ^ k - 3 ^ oddCount k n
    1 ≤ D ∧
    (∀ t : Nat, correctionTerm k (iterT t n) = D * iterT t n) ∧
    (∀ a b : Nat, iterT a n * iterT b n < D) ∧
    (∀ a b c d : Nat,
      natAbsDiff (iterT a n * iterT b n) (iterT c n * iterT d n) < D ∧
      ((correctionTerm k (iterT a n) * correctionTerm k (iterT b n)) % (D ^ 3) =
        (correctionTerm k (iterT c n) * correctionTerm k (iterT d n)) % (D ^ 3) ↔
        (iterT a n * iterT b n) % D = (iterT c n * iterT d n) % D) ∧
      ((iterT a n * iterT b n) % D = (iterT c n * iterT d n) % D →
        iterT a n * iterT b n = iterT c n * iterT d n)) ∧
    (∀ terms : List (Int × Nat), (coeffL1Norm terms) ^ 100 ≤ D ^ 63 →
      (orbitLinComb n terms).natAbs < D ∧
      corrLinComb k n terms = (D : Int) * orbitLinComb n terms ∧
      (((D : Int) ^ 2) ∣ corrLinComb k n terms ↔ (D : Int) ∣ orbitLinComb n terms) ∧
      ((D : Int) ∣ orbitLinComb n terms →
        orbitLinComb n terms = 0 ∧ corrLinComb k n terms = 0)) ∧
    (∀ qterms : List (Int × Nat × Nat), (quadL1Norm qterms) ^ 100 ≤ D ^ 26 →
      (orbitQuadComb n qterms).natAbs < D ∧
      corrQuadComb k n qterms = (D : Int) * (D : Int) * orbitQuadComb n qterms ∧
      (((D : Int) ^ 3) ∣ corrQuadComb k n qterms ↔ (D : Int) ∣ orbitQuadComb n qterms) ∧
      ((D : Int) ∣ orbitQuadComb n qterms →
        orbitQuadComb n qterms = 0 ∧ corrQuadComb k n qterms = 0)) := by
  intro D
  have h3lt2 := (cycle_sharp_global_upper_bound hcyc hS).1
  have hD_pos : 1 ≤ D := by dsimp only [D]; omega
  have hC_eq : ∀ t : Nat, correctionTerm k (iterT t n) = D * iterT t n := by
    intro t
    have htr := trajectory_identity k (iterT t n)
    rw [iterT_cycle_shift_s4b2 hcyc t, oddCount_cycle_shift hcyc t] at htr
    dsimp only [D]
    rw [Nat.mul_sub_right_distrib]
    have hle : 3 ^ oddCount k n * iterT t n ≤ 2 ^ k * iterT t n :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt h3lt2)
    omega
  have hquad_pow100 : ∀ a b : Nat, (iterT a n * iterT b n) ^ 100 < D ^ 74 := by
    intro a b
    rw [Nat.mul_pow]
    have hm := mul_lt_mul_strict_s4b2 (hbound a) (hbound b)
    rw [← Nat.pow_add] at hm
    exact hm
  have hquad_lt : ∀ a b : Nat, iterT a n * iterT b n < D := by
    intro a b
    have h1 := hquad_pow100 a b
    have h74_100 : D ^ 74 ≤ D ^ 100 := Nat.pow_le_pow_right hD_pos (by decide : 74 ≤ 100)
    exact pow_lt_imp_lt_s4b2 (Nat.lt_of_lt_of_le h1 h74_100)
  have hquad_cong : ∀ a b c d : Nat,
      natAbsDiff (iterT a n * iterT b n) (iterT c n * iterT d n) < D ∧
      ((correctionTerm k (iterT a n) * correctionTerm k (iterT b n)) % (D ^ 3) =
        (correctionTerm k (iterT c n) * correctionTerm k (iterT d n)) % (D ^ 3) ↔
        (iterT a n * iterT b n) % D = (iterT c n * iterT d n) % D) ∧
      ((iterT a n * iterT b n) % D = (iterT c n * iterT d n) % D →
        iterT a n * iterT b n = iterT c n * iterT d n) := by
    intro a b c d
    let u := iterT a n * iterT b n
    let v := iterT c n * iterT d n
    have hu : u < D := hquad_lt a b
    have hv : v < D := hquad_lt c d
    have hdiff_lt : natAbsDiff u v < D := by
      unfold natAbsDiff
      by_cases huv : u ≤ v
      · simp [huv]; omega
      · simp [huv]; omega
    have hD2_pos : 1 ≤ D ^ 2 := Nat.pow_pos hD_pos
    have hD3_pos : 1 ≤ D ^ 3 := Nat.pow_pos hD_pos
    have hD3_eq : D ^ 3 = D ^ 2 * D := by
      rw [Nat.pow_succ]
    have hprod1 : correctionTerm k (iterT a n) * correctionTerm k (iterT b n) = D ^ 2 * u := by
      rw [hC_eq a, hC_eq b]
      dsimp only [u]
      rw [Nat.pow_two]
      ac_rfl
    have hprod2 : correctionTerm k (iterT c n) * correctionTerm k (iterT d n) = D ^ 2 * v := by
      rw [hC_eq c, hC_eq d]
      dsimp only [v]
      rw [Nat.pow_two]
      ac_rfl
    have hiff : (correctionTerm k (iterT a n) * correctionTerm k (iterT b n)) % (D ^ 3) =
        (correctionTerm k (iterT c n) * correctionTerm k (iterT d n)) % (D ^ 3) ↔
        u % D = v % D := by
      rw [hprod1, hprod2, mod_eq_iff_dvd_natAbsDiff_s4b2 hD3_pos,
        mod_eq_iff_dvd_natAbsDiff_s4b2 hD_pos, natAbsDiff_mul_left_s4b2, hD3_eq]
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hq' : D ^ 2 * natAbsDiff u v = D ^ 2 * (D * q) := by
          calc D ^ 2 * natAbsDiff u v = D ^ 2 * D * q := hq
            _ = D ^ 2 * (D * q) := Nat.mul_assoc (D ^ 2) D q
        exact Nat.eq_of_mul_eq_mul_left hD2_pos hq'
      · rintro ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [hq, Nat.mul_assoc]
    have hlift : u % D = v % D → u = v := by
      intro hmod
      have hdvd : D ∣ natAbsDiff u v := (mod_eq_iff_dvd_natAbsDiff_s4b2 hD_pos).mp hmod
      have hzero : natAbsDiff u v = 0 := by
        rcases hdvd with ⟨q, hq⟩
        cases q with
        | zero => simpa using hq
        | succ q' =>
          have hge : D ≤ D * (q' + 1) := Nat.le_mul_of_pos_right D (by omega)
          omega
      unfold natAbsDiff at hzero
      by_cases huv : u ≤ v
      · simp [huv] at hzero; omega
      · simp [huv] at hzero; omega
    exact ⟨hdiff_lt, hiff, hlift⟩
  have hlin : ∀ terms : List (Int × Nat), (coeffL1Norm terms) ^ 100 ≤ D ^ 63 →
      (orbitLinComb n terms).natAbs < D ∧
      corrLinComb k n terms = (D : Int) * orbitLinComb n terms ∧
      (((D : Int) ^ 2) ∣ corrLinComb k n terms ↔ (D : Int) ∣ orbitLinComb n terms) ∧
      ((D : Int) ∣ orbitLinComb n terms →
        orbitLinComb n terms = 0 ∧ corrLinComb k n terms = 0) := by
    intro terms hB
    have hcorr : corrLinComb k n terms = (D : Int) * orbitLinComb n terms :=
      corrLinComb_eq_mul_s4b2 hC_eq terms
    have hD_ne : (D : Int) ≠ 0 := by omega
    have hdvd_iff : ((D : Int) ^ 2) ∣ corrLinComb k n terms ↔ (D : Int) ∣ orbitLinComb n terms := by
      have hpow2 : (D : Int) ^ 2 = (D : Int) * (D : Int) := by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [hcorr, hpow2]
      exact int_mul_dvd_mul_iff_left_s4b2 hD_ne
    have hnatAbs_lt : (orbitLinComb n terms).natAbs < D := by
      have htri := orbitLinComb_natAbs_le_s4b2 n terms
      cases hB0 : coeffL1Norm terms with
      | zero =>
        rw [hB0, Nat.zero_mul] at htri
        omega
      | succ B' =>
        have hne : terms ≠ [] := by
          intro hnil
          rw [hnil] at hB0
          simp [coeffL1Norm] at hB0
        have hmax := orbitMax_pow100_lt_s4b2 hbound terms hne
        have hBpos : 0 < (coeffL1Norm terms) ^ 100 := by
          rw [hB0]
          exact Nat.pow_pos (by omega)
        have hpow_tri : ((orbitLinComb n terms).natAbs) ^ 100 ≤
            (coeffL1Norm terms) ^ 100 * (orbitMax n terms) ^ 100 := by
          rw [← Nat.mul_pow]
          exact Nat.pow_le_pow_left htri 100
        have hlt_prod : (coeffL1Norm terms) ^ 100 * (orbitMax n terms) ^ 100 <
            (coeffL1Norm terms) ^ 100 * D ^ 37 :=
          Nat.mul_lt_mul_of_pos_left hmax hBpos
        have hle_D : (coeffL1Norm terms) ^ 100 * D ^ 37 ≤ D ^ 63 * D ^ 37 :=
          Nat.mul_le_mul_right (D ^ 37) hB
        have hD100 : D ^ 63 * D ^ 37 = D ^ 100 := by
          rw [← Nat.pow_add]
        have hlt_D100 : ((orbitLinComb n terms).natAbs) ^ 100 < D ^ 100 := by
          omega
        exact pow_lt_imp_lt_s4b2 hlt_D100
    have hzero_imp : (D : Int) ∣ orbitLinComb n terms →
        orbitLinComb n terms = 0 ∧ corrLinComb k n terms = 0 := by
      rintro ⟨q, hq⟩
      have hdvd_nat : D ∣ (orbitLinComb n terms).natAbs := by
        refine ⟨q.natAbs, ?_⟩
        rw [hq, Int.natAbs_mul, natAbs_cast_s4b2]
      have hnat_zero : (orbitLinComb n terms).natAbs = 0 := by
        rcases hdvd_nat with ⟨m, hm⟩
        cases m with
        | zero => simpa using hm
        | succ m' =>
          have hge : D ≤ D * (m' + 1) := Nat.le_mul_of_pos_right D (by omega)
          omega
      have hcomb_zero : orbitLinComb n terms = 0 := Int.natAbs_eq_zero.mp hnat_zero
      refine ⟨hcomb_zero, ?_⟩
      rw [hcorr, hcomb_zero, Int.mul_zero]
    exact ⟨hnatAbs_lt, hcorr, hdvd_iff, hzero_imp⟩
  have hquad_lock : ∀ qterms : List (Int × Nat × Nat), (quadL1Norm qterms) ^ 100 ≤ D ^ 26 →
      (orbitQuadComb n qterms).natAbs < D ∧
      corrQuadComb k n qterms = (D : Int) * (D : Int) * orbitQuadComb n qterms ∧
      (((D : Int) ^ 3) ∣ corrQuadComb k n qterms ↔ (D : Int) ∣ orbitQuadComb n qterms) ∧
      ((D : Int) ∣ orbitQuadComb n qterms →
        orbitQuadComb n qterms = 0 ∧ corrQuadComb k n qterms = 0) := by
    intro qterms hBq
    have hcorr : corrQuadComb k n qterms = (D : Int) * (D : Int) * orbitQuadComb n qterms :=
      corrQuadComb_eq_mul_s4b2 hC_eq qterms
    have hD2_ne : (D : Int) * (D : Int) ≠ 0 := by
      intro heq
      have hD_pos_int : (1 : Int) ≤ (D : Int) := by omega
      have : (1 : Int) ≤ (D : Int) * (D : Int) := Int.mul_le_mul hD_pos_int hD_pos_int (by omega) (by omega)
      omega
    have hdvd_iff : ((D : Int) ^ 3) ∣ corrQuadComb k n qterms ↔ (D : Int) ∣ orbitQuadComb n qterms := by
      rw [hcorr]
      have hpow3 : (D : Int) ^ 3 = (D : Int) * (D : Int) * (D : Int) := by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [hpow3]
      exact int_mul_dvd_mul_iff_left_s4b2 hD2_ne
    have hnatAbs_lt : (orbitQuadComb n qterms).natAbs < D := by
      have htri := orbitQuadComb_natAbs_le_s4b2 n qterms
      cases hB0 : quadL1Norm qterms with
      | zero =>
        rw [hB0, Nat.zero_mul] at htri
        omega
      | succ B' =>
        have hne : qterms ≠ [] := by
          intro hnil
          rw [hnil] at hB0
          simp [quadL1Norm] at hB0
        have hmax := orbitQuadMax_pow100_lt_s4b2 hquad_pow100 qterms hne
        have hBpos : 0 < (quadL1Norm qterms) ^ 100 := by
          rw [hB0]
          exact Nat.pow_pos (by omega)
        have hpow_tri : ((orbitQuadComb n qterms).natAbs) ^ 100 ≤
            (quadL1Norm qterms) ^ 100 * (orbitQuadMax n qterms) ^ 100 := by
          rw [← Nat.mul_pow]
          exact Nat.pow_le_pow_left htri 100
        have hlt_prod : (quadL1Norm qterms) ^ 100 * (orbitQuadMax n qterms) ^ 100 <
            (quadL1Norm qterms) ^ 100 * D ^ 74 :=
          Nat.mul_lt_mul_of_pos_left hmax hBpos
        have hle_D : (quadL1Norm qterms) ^ 100 * D ^ 74 ≤ D ^ 26 * D ^ 74 :=
          Nat.mul_le_mul_right (D ^ 74) hBq
        have hD100 : D ^ 26 * D ^ 74 = D ^ 100 := by
          rw [← Nat.pow_add]
        have hlt_D100 : ((orbitQuadComb n qterms).natAbs) ^ 100 < D ^ 100 := by
          omega
        exact pow_lt_imp_lt_s4b2 hlt_D100
    have hzero_imp : (D : Int) ∣ orbitQuadComb n qterms →
        orbitQuadComb n qterms = 0 ∧ corrQuadComb k n qterms = 0 := by
      rintro ⟨q, hq⟩
      have hdvd_nat : D ∣ (orbitQuadComb n qterms).natAbs := by
        refine ⟨q.natAbs, ?_⟩
        rw [hq, Int.natAbs_mul, natAbs_cast_s4b2]
      have hnat_zero : (orbitQuadComb n qterms).natAbs = 0 := by
        rcases hdvd_nat with ⟨m, hm⟩
        cases m with
        | zero => simpa using hm
        | succ m' =>
          have hge : D ≤ D * (m' + 1) := Nat.le_mul_of_pos_right D (by omega)
          omega
      have hcomb_zero : orbitQuadComb n qterms = 0 := Int.natAbs_eq_zero.mp hnat_zero
      refine ⟨hcomb_zero, ?_⟩
      rw [hcorr, hcomb_zero, Int.mul_zero]
    exact ⟨hnatAbs_lt, hcorr, hdvd_iff, hzero_imp⟩
  exact ⟨hD_pos, hC_eq, hquad_lt, hquad_cong, hlin, hquad_lock⟩

/-- **S4-B2b (Layer 2 — Rhin-14 Quadratic Congruence & Concrete Lattice Lift Lock)**:
    For any primitive minimal cycle with `1670000000000 ≤ n` under Rhin `(14, 458)`,
    `x_a * x_b < D`, quadratic congruences modulo `D^3` on `C_k` (or `mod D` on `x`) lift
    to `x_a * x_b = x_c * x_d`, every linear combination with `coeffL1Norm terms ≤ 2^68`
    vanishes identically from `mod D` (`mod D^2` on `C_k`), and every quadratic combination
    with `quadL1Norm qterms ≤ 2^28` vanishes identically from `mod D` (`mod D^3` on `C_k`). -/
theorem cycle_rhin14_quadratic_congruence_and_lattice_lift_lock
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n)
    (hn : 1670000000000 ≤ n) :
    let D := 2 ^ k - 3 ^ oddCount k n
    (∀ a b : Nat, iterT a n * iterT b n < D) ∧
    (∀ a b c d : Nat,
      ((correctionTerm k (iterT a n) * correctionTerm k (iterT b n)) % (D ^ 3) =
        (correctionTerm k (iterT c n) * correctionTerm k (iterT d n)) % (D ^ 3) ↔
        (iterT a n * iterT b n) % D = (iterT c n * iterT d n) % D) ∧
      ((iterT a n * iterT b n) % D = (iterT c n * iterT d n) % D →
        iterT a n * iterT b n = iterT c n * iterT d n)) ∧
    (∀ terms : List (Int × Nat), coeffL1Norm terms ≤ 2 ^ 68 →
      ((D : Int) ∣ orbitLinComb n terms → orbitLinComb n terms = 0) ∧
      (((D : Int) ^ 2) ∣ corrLinComb k n terms → corrLinComb k n terms = 0)) ∧
    (∀ qterms : List (Int × Nat × Nat), quadL1Norm qterms ≤ 2 ^ 28 →
      ((D : Int) ∣ orbitQuadComb n qterms → orbitQuadComb n qterms = 0) ∧
      (((D : Int) ^ 3) ∣ corrQuadComb k n qterms → corrQuadComb k n qterms = 0)) := by
  intro D
  have hn2 : 2 ≤ n := by omega
  have hS : 1 ≤ oddCount k n := oddCount_pos_of_cycle_s4b2 hn2 hk hcyc
  have hsuper := (cycle_full_orbit_peak_supercompression_rhin14 hlog hk hcyc hsim hmin).2 hn
  have hbound : ∀ t : Nat, (iterT t n) ^ 100 < D ^ 37 := hsuper.1
  obtain ⟨_, _, hquad_lt, hquad_cong, hlin_gen, hquad_gen⟩ :=
    cycle_quad_and_lattice_lift_of_pow100_lt_D37 hcyc hS hbound
  have h2_4000 : (2 ^ 40) ^ 100 < D ^ 37 := by
    have h40 : 2 ^ 40 ≤ n := Nat.le_trans (by decide : 2 ^ 40 ≤ 1670000000000) hn
    have hpow : (2 ^ 40) ^ 100 ≤ n ^ 100 := Nat.pow_le_pow_left h40 100
    have hn0 : n ^ 100 < D ^ 37 := by
      simpa [iterT] using hbound 0
    omega
  have hpow2_cube : ∀ a b c d e f : Nat, a * (b * c) ≤ d * (e * f) →
      ((2 ^ a) ^ b) ^ c ≤ ((2 ^ d) ^ e) ^ f := by
    intro a b c d e f hle
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hle
  have hpow_comm : ∀ x m r : Nat, (x ^ m) ^ r = (x ^ r) ^ m := by
    intro x m r
    rw [← Nat.pow_mul, Nat.mul_comm m r, Nat.pow_mul]
  have hlin_lock : ∀ terms : List (Int × Nat), coeffL1Norm terms ≤ 2 ^ 68 →
      ((D : Int) ∣ orbitLinComb n terms → orbitLinComb n terms = 0) ∧
      (((D : Int) ^ 2) ∣ corrLinComb k n terms → corrLinComb k n terms = 0) := by
    intro terms hB
    have hB100_le : (coeffL1Norm terms) ^ 100 ≤ D ^ 63 := by
      have h1 : ((coeffL1Norm terms) ^ 100) ^ 37 ≤ ((2 ^ 68) ^ 100) ^ 37 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left hB 100) 37
      have h2 : ((2 ^ 68) ^ 100) ^ 37 ≤ ((2 ^ 40) ^ 100) ^ 63 :=
        hpow2_cube 68 100 37 40 100 63 (by decide)
      have h5 : ((2 ^ 40) ^ 100) ^ 63 ≤ (D ^ 37) ^ 63 :=
        Nat.pow_le_pow_left (Nat.le_of_lt h2_4000) 63
      have h6 : (D ^ 37) ^ 63 = (D ^ 63) ^ 37 := hpow_comm D 37 63
      have hpow_le : ((coeffL1Norm terms) ^ 100) ^ 37 ≤ (D ^ 63) ^ 37 := by omega
      rcases Nat.lt_or_ge (D ^ 63) ((coeffL1Norm terms) ^ 100) with hgt | hle
      · have : (D ^ 63) ^ 37 < ((coeffL1Norm terms) ^ 100) ^ 37 := by
          clear h1 h2 h5 h6 hpow_le
          have hpos : ∀ a b : Nat, a < b → a ^ 37 < b ^ 37 := by
            intro a b hab
            rcases Nat.eq_zero_or_pos a with rfl | ha
            · simp only [Nat.zero_pow (by decide : 0 < 37)]
              exact Nat.pow_pos (by omega)
            · have hle_succ : a + 1 ≤ b := hab
              have hpow_lt : a ^ 37 < (a + 1) ^ 37 := by
                have hlt1 : a < a + 1 := by omega
                have hk_lt : ∀ m : Nat, 1 ≤ m → a ^ m < (a + 1) ^ m := by
                  intro m hm
                  induction m with
                  | zero => omega
                  | succ m ih =>
                    cases m with
                    | zero => simp [hlt1]
                    | succ m' =>
                      rw [Nat.pow_succ, Nat.pow_succ]
                      exact mul_lt_mul_strict_s4b2 (ih (by omega)) hlt1
                exact hk_lt 37 (by decide)
              exact Nat.lt_of_lt_of_le hpow_lt (Nat.pow_le_pow_left hle_succ 37)
          exact hpos _ _ hgt
        omega
      · exact hle
    obtain ⟨_, _, hdvd_iff, hzero⟩ := hlin_gen terms hB100_le
    constructor
    · intro hd
      exact (hzero hd).1
    · intro hd2
      exact (hzero (hdvd_iff.mp hd2)).2
  have hquad_lock : ∀ qterms : List (Int × Nat × Nat), quadL1Norm qterms ≤ 2 ^ 28 →
      ((D : Int) ∣ orbitQuadComb n qterms → orbitQuadComb n qterms = 0) ∧
      (((D : Int) ^ 3) ∣ corrQuadComb k n qterms → corrQuadComb k n qterms = 0) := by
    intro qterms hBq
    have hBq100_le : (quadL1Norm qterms) ^ 100 ≤ D ^ 26 := by
      have h1 : ((quadL1Norm qterms) ^ 100) ^ 37 ≤ ((2 ^ 28) ^ 100) ^ 37 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left hBq 100) 37
      have h2 : ((2 ^ 28) ^ 100) ^ 37 ≤ ((2 ^ 40) ^ 100) ^ 26 :=
        hpow2_cube 28 100 37 40 100 26 (by decide)
      have h5 : ((2 ^ 40) ^ 100) ^ 26 ≤ (D ^ 37) ^ 26 :=
        Nat.pow_le_pow_left (Nat.le_of_lt h2_4000) 26
      have h6 : (D ^ 37) ^ 26 = (D ^ 26) ^ 37 := hpow_comm D 37 26
      have hpow_le : ((quadL1Norm qterms) ^ 100) ^ 37 ≤ (D ^ 26) ^ 37 := by omega
      rcases Nat.lt_or_ge (D ^ 26) ((quadL1Norm qterms) ^ 100) with hgt | hle
      · have : (D ^ 26) ^ 37 < ((quadL1Norm qterms) ^ 100) ^ 37 := by
          clear h1 h2 h5 h6 hpow_le
          have hpos : ∀ a b : Nat, a < b → a ^ 37 < b ^ 37 := by
            intro a b hab
            rcases Nat.eq_zero_or_pos a with rfl | ha
            · simp only [Nat.zero_pow (by decide : 0 < 37)]
              exact Nat.pow_pos (by omega)
            · have hle_succ : a + 1 ≤ b := hab
              have hlt1 : a < a + 1 := by omega
              have hk_lt : ∀ m : Nat, 1 ≤ m → a ^ m < (a + 1) ^ m := by
                intro m hm
                induction m with
                | zero => omega
                | succ m ih =>
                  cases m with
                  | zero => simp [hlt1]
                  | succ m' =>
                    rw [Nat.pow_succ, Nat.pow_succ]
                    exact mul_lt_mul_strict_s4b2 (ih (by omega)) hlt1
              exact Nat.lt_of_lt_of_le (hk_lt 37 (by decide)) (Nat.pow_le_pow_left hle_succ 37)
          exact hpos _ _ hgt
        omega
      · exact hle
    obtain ⟨_, _, hdvd_iff, hzero⟩ := hquad_gen qterms hBq100_le
    constructor
    · intro hd
      exact (hzero hd).1
    · intro hd3
      exact (hzero (hdvd_iff.mp hd3)).2
  exact ⟨hquad_lt, (fun a b c d => (hquad_cong a b c d).2), hlin_lock, hquad_lock⟩

end CollatzResearch
