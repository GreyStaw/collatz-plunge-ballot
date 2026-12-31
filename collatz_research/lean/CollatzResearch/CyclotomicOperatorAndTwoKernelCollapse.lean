import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.DualCharSeries
import CollatzResearch.CartierMahler
import CollatzResearch.DualCharEventuallyPeriodicCollapse
import CollatzResearch.WittMod9AndAdjointCartierRigidity
import CollatzResearch.FullOrbitPeakAndExactCyclotomicLTE
import CollatzResearch.LMinusBifurcationAndQuasiPeriodicCollapse

/-!
# Module 69: Cyclotomic Operator Algebra (`S4-A1`) & Two-Kernel / AP Collapse (`S4-A2`)

Pure `Init` Lean 4 (`leanprover/lean4:v4.14.0`, `namespace CollatzResearch`, zero Mathlib,
zero `sorryAx`, zero custom axioms, zero `native_decide`, zero large-range brute force):

1. **`S4-A1.1` (`LPlus_vs_LMinus_poly_functional_eq`)**:
   Exact `ℤ[z]`, coefficientwise (`coeffPoly`), and cyclic quotient `ℤ[z]/(z^m - 1)` functional
   equations for finite-support fixed points of `LPlus` and `LMinus`.
2. **`S4-A1.2` (`LPlus_vs_LMinus_mod8_mod12_mod24_cyclotomic_bifurcation`)**:
   Exact mod-8, mod-12, mod-24, full mod-9 shift channels, and `Φ_8`, `Φ_{12}`, `Φ_{24}` parity
   formulas separating `LPlus` from `LMinus`.
3. **`S4-A1.3` (`LPlus_vs_LMinus_strict_neg_and_cyclotomic_nondivisibility` &
   `cycle_support_LPlus_degree_lt_sqrtD_no_wraparound`)**:
   Strict negativity `evenMass < oddMass` (`P(-1) < 0`), universal cyclotomic non-divisibility
   `Φ_m ∤ P` for `m ∈ {1, 2, 3, 4, 6, 8, 9, 12, 24}`, and Module 62 `xmax^2 < D` zero-wrap-around
   modulo `(z^D - 1)` for primitive cycles with `556000000 ≤ n`.
4. **`S4-A2.1`**:
   `2`-adic AP constancy collapse (`coupled_twoAdicAP_const_collapse`, `tminus_twoAdicAP_const_collapse`),
   explicit `G_5` non-constancy on every `2`-adic AP (`tminus_G5_no_constant_twoAdicAP`),
   synchronizing `2`-kernel collapse (`dualChar_synchronizing_twoKernel_collapse`),
   and unconditional depth `≤ 2` `2`-kernel collapse (`coupled_depth2_twoKernel_collapse`).
5. **`S4-A2.2`**:
   Widened defect density `< 1/(6P + 1)` (`coupled_widerSmallDensity_collapse`),
   progression-avoidance collapse (`coupled_progressionAvoidance_collapse`), and
   `2`-adic AP escape collapse for dyadic periods (`coupled_quasiPeriodic_twoAdicAP_escape_collapse`).
-/

namespace CollatzResearch

/-! ## Part S4-A1: Polynomial Algebra, Cyclotomic Bifurcations & Cycle Support Bounds -/

/-- Coefficient of `z^d` for finite-support `a : Nat → Nat` truncated at `N` (with `a 0 = 0`). -/
def coeffPoly (a : Nat → Nat) (N : Nat) (d : Nat) : Int :=
  if 1 ≤ d ∧ d ≤ N then (a d : Int) else 0

/-- Remainder coefficient of `∑_{n=1}^N a n * z^n` modulo `z^m - 1` at degree `r < m`. -/
def polyModCyclicCoeff (a : Nat → Nat) (N m r : Nat) : Int :=
  (resMass r m a N : Int)

/-- Exact `ℤ[ζ_8]` basis coefficients modulo `Φ_8(z) = z^4 + 1`. -/
def phi8Coeffs (a : Nat → Nat) (N : Nat) : Int × Int × Int × Int :=
  let r := fun k => (resMass k 8 a N : Int)
  (r 0 - r 4, r 1 - r 5, r 2 - r 6, r 3 - r 7)

/-- Exact `ℤ[ζ_{12}]` basis coefficients modulo `Φ_{12}(z) = z^4 - z^2 + 1`. -/
def phi12Coeffs (a : Nat → Nat) (N : Nat) : Int × Int × Int × Int :=
  let r := fun k => (resMass k 12 a N : Int)
  (r 0 - r 4 - r 6 + r 10,
   r 1 - r 5 - r 7 + r 11,
   r 2 + r 4 - r 8 - r 10,
   r 3 + r 5 - r 9 - r 11)

/-- Exact `ℤ[ζ_{24}]` basis coefficients modulo `Φ_{24}(z) = z^8 - z^4 + 1`. -/
def phi24Coeffs (a : Nat → Nat) (N : Nat) : Fin 8 → Int :=
  let r := fun k => (resMass k 24 a N : Int)
  fun i => match i.val with
    | 0 => r 0 - r 8 - r 12 + r 20
    | 1 => r 1 - r 9 - r 13 + r 21
    | 2 => r 2 - r 10 - r 14 + r 22
    | 3 => r 3 - r 11 - r 15 + r 23
    | 4 => r 4 + r 8 - r 16 - r 20
    | 5 => r 5 + r 9 - r 17 - r 21
    | 6 => r 6 + r 10 - r 18 - r 22
    | _ => r 7 + r 11 - r 19 - r 23

/-! ### `Int`-weighted `sum1ToZ` and `Nat`-weighted `sum1To` master identities -/

private theorem sum1ToZ_congr {f g : Nat → Int} (N : Nat)
    (hfg : ∀ n : Nat, 1 ≤ n → n ≤ N → f n = g n) :
    sum1ToZ f N = sum1ToZ g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sum1ToZ]
    rw [ih (fun n hn1 hn2 => hfg n hn1 (by omega)), hfg (N + 1) (by omega) (by omega)]

private theorem sum1ToZ_add (f g : Nat → Int) (N : Nat) :
    sum1ToZ (fun n => f n + g n) N = sum1ToZ f N + sum1ToZ g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sum1ToZ, ih]
    omega

private theorem sum1ToZ_sub (f g : Nat → Int) (N : Nat) :
    sum1ToZ (fun n => f n - g n) N = sum1ToZ f N - sum1ToZ g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sum1ToZ, ih]
    omega

private theorem sum1ToZ_mul_left (c : Int) (f : Nat → Int) (N : Nat) :
    c * sum1ToZ f N = sum1ToZ (fun n => c * f n) N := by
  induction N with
  | zero => simp [sum1ToZ]
  | succ N ih =>
    simp only [sum1ToZ, Int.mul_add, ih]

private theorem sum1ToZ_zero_fn (N : Nat) : sum1ToZ (fun _ => (0 : Int)) N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [sum1ToZ, ih]

private theorem sum1ToZ_ge_const {f : Nat → Int} {N M : Nat} (hNM : N ≤ M)
    (hz : ∀ n : Nat, N < n → f n = 0) :
    sum1ToZ f M = sum1ToZ f N := by
  induction M with
  | zero =>
    have : N = 0 := by omega
    subst this; rfl
  | succ M ih =>
    rcases Nat.eq_or_lt_of_le hNM with rfl | hlt
    · rfl
    · simp only [sum1ToZ, ih (by omega), hz (M + 1) (by omega), Int.add_zero]

private theorem sum1ToZ_even_reindex (w : Nat → Int) (a : Nat → Nat) (K : Nat) :
    sum1ToZ (fun y => w y * (a (2 * y) : Int)) K =
      sum1ToZ (fun x => if x % 2 = 0 then w (x / 2) * (a x : Int) else 0) (2 * K) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h2K : 2 * (K + 1) = (2 * K + 1) + 1 := by omega
    rw [h2K]
    change sum1ToZ (fun y => w y * (a (2 * y) : Int)) K + w (K + 1) * (a (2 * (K + 1)) : Int) =
      sum1ToZ (fun x => if x % 2 = 0 then w (x / 2) * (a x : Int) else 0) (2 * K) +
        (if (2 * K + 1) % 2 = 0 then w ((2 * K + 1) / 2) * (a (2 * K + 1) : Int) else 0) +
        (if (2 * K + 2) % 2 = 0 then w ((2 * K + 2) / 2) * (a (2 * K + 2) : Int) else 0)
    rw [ih]
    have hodd : (2 * K + 1) % 2 ≠ 0 := by omega
    have heven : (2 * (K + 1)) % 2 = 0 := by omega
    have hdiv : (2 * (K + 1)) / 2 = K + 1 := by omega
    have hmul : 2 * K + 2 = 2 * (K + 1) := by omega
    rw [hmul, if_neg hodd, if_pos heven, hdiv]
    omega

private theorem sum1ToZ_LPlus_odd_reindex (w : Nat → Int) (a : Nat → Nat) (K : Nat) :
    sum1ToZ (fun y => if y % 3 = 2 then w y * (a (2 * (y / 3) + 1) : Int) else 0) (3 * K) =
      sum1ToZ (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * (a m : Int) else 0) (2 * K) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h3K : 3 * (K + 1) = (3 * K + 2) + 1 := by omega
    have h2K : 2 * (K + 1) = (2 * K + 1) + 1 := by omega
    rw [h3K, h2K]
    change sum1ToZ (fun y => if y % 3 = 2 then w y * (a (2 * (y / 3) + 1) : Int) else 0) (3 * K) +
        (if (3 * K + 1) % 3 = 2 then w (3 * K + 1) * (a (2 * ((3 * K + 1) / 3) + 1) : Int) else 0) +
        (if (3 * K + 2) % 3 = 2 then w (3 * K + 2) * (a (2 * ((3 * K + 2) / 3) + 1) : Int) else 0) +
        (if (3 * K + 3) % 3 = 2 then w (3 * K + 3) * (a (2 * ((3 * K + 3) / 3) + 1) : Int) else 0) =
      sum1ToZ (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * (a m : Int) else 0) (2 * K) +
        (if (2 * K + 1) % 2 = 1 then w ((3 * (2 * K + 1) + 1) / 2) * (a (2 * K + 1) : Int) else 0) +
        (if (2 * K + 2) % 2 = 1 then w ((3 * (2 * K + 2) + 1) / 2) * (a (2 * K + 2) : Int) else 0)
    rw [ih]
    have a1 : (3 * K + 1) % 3 ≠ 2 := by omega
    have a2 : (3 * K + 2) % 3 = 2 := by omega
    have a3 : (3 * K + 3) % 3 ≠ 2 := by omega
    have a4 : 2 * ((3 * K + 2) / 3) + 1 = 2 * K + 1 := by omega
    have b1 : (2 * K + 1) % 2 = 1 := by omega
    have b2 : (2 * K + 2) % 2 ≠ 1 := by omega
    have b3 : (3 * (2 * K + 1) + 1) / 2 = 3 * K + 2 := by omega
    simp only [a1, a2, a3, a4, b1, b2, b3, ite_false, ite_true, Int.add_zero]

private theorem sum1ToZ_LMinus_odd_reindex (w : Nat → Int) (a : Nat → Nat) (K : Nat) :
    sum1ToZ (fun y => if y % 3 = 1 then w y * (a (2 * (y / 3) + 1) : Int) else 0) (3 * K) =
      sum1ToZ (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * (a m : Int) else 0) (2 * K) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h3K : 3 * (K + 1) = (3 * K + 2) + 1 := by omega
    have h2K : 2 * (K + 1) = (2 * K + 1) + 1 := by omega
    rw [h3K, h2K]
    change sum1ToZ (fun y => if y % 3 = 1 then w y * (a (2 * (y / 3) + 1) : Int) else 0) (3 * K) +
        (if (3 * K + 1) % 3 = 1 then w (3 * K + 1) * (a (2 * ((3 * K + 1) / 3) + 1) : Int) else 0) +
        (if (3 * K + 2) % 3 = 1 then w (3 * K + 2) * (a (2 * ((3 * K + 2) / 3) + 1) : Int) else 0) +
        (if (3 * K + 3) % 3 = 1 then w (3 * K + 3) * (a (2 * ((3 * K + 3) / 3) + 1) : Int) else 0) =
      sum1ToZ (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * (a m : Int) else 0) (2 * K) +
        (if (2 * K + 1) % 2 = 1 then w ((3 * (2 * K + 1) - 1) / 2) * (a (2 * K + 1) : Int) else 0) +
        (if (2 * K + 2) % 2 = 1 then w ((3 * (2 * K + 2) - 1) / 2) * (a (2 * K + 2) : Int) else 0)
    rw [ih]
    have a1 : (3 * K + 1) % 3 = 1 := by omega
    have a2 : (3 * K + 2) % 3 ≠ 1 := by omega
    have a3 : (3 * K + 3) % 3 ≠ 1 := by omega
    have a4 : 2 * ((3 * K + 1) / 3) + 1 = 2 * K + 1 := by omega
    have b1 : (2 * K + 1) % 2 = 1 := by omega
    have b2 : (2 * K + 2) % 2 ≠ 1 := by omega
    have b3 : (3 * (2 * K + 1) - 1) / 2 = 3 * K + 1 := by omega
    simp only [a1, a2, a3, a4, b1, b2, b3, ite_false, ite_true, Int.add_zero]

private theorem LPlus_sum1ToZ_master (a : Nat → Nat) {N : Nat}
    (hsupp : ∀ n : Nat, N < n → a n = 0) (hfix : ∀ y : Nat, LPlus a y = a y)
    (w : Nat → Int) :
    sum1ToZ (fun y => w y * (a y : Int)) N =
      sum1ToZ (fun x => if x % 2 = 0 then w (x / 2) * (a x : Int) else 0) N +
      sum1ToZ (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * (a m : Int) else 0) N := by
  have hL_eq : sum1ToZ (fun y => w y * (a y : Int)) N =
      sum1ToZ (fun y => w y * (a (2 * y) : Int)) N +
      sum1ToZ (fun y => if y % 3 = 2 then w y * (a (2 * (y / 3) + 1) : Int) else 0) N := by
    rw [← sum1ToZ_add]
    apply sum1ToZ_congr
    intro y hy1 _
    have hy_eq : y = (y - 1) + 1 := by omega
    have hLy := hfix y
    conv at hLy => lhs; rw [hy_eq]; simp only [LPlus]
    rw [← hy_eq] at hLy
    have hLyZ : (a y : Int) = (a (2 * y) : Int) +
        (if y % 3 = 2 then (a (2 * (y / 3) + 1) : Int) else 0) := by
      by_cases hm3 : y % 3 = 2 <;> simp [hm3] at hLy ⊢ <;> omega
    rw [hLyZ, Int.mul_add]
    by_cases hm3 : y % 3 = 2 <;> simp [hm3]
  have hev : sum1ToZ (fun y => w y * (a (2 * y) : Int)) N =
      sum1ToZ (fun x => if x % 2 = 0 then w (x / 2) * (a x : Int) else 0) N := by
    rw [sum1ToZ_even_reindex]
    exact sum1ToZ_ge_const (by omega : N ≤ 2 * N) (fun x hx => by
      by_cases h2 : x % 2 = 0 <;> simp [h2, hsupp x hx])
  have hodd : sum1ToZ (fun y => if y % 3 = 2 then w y * (a (2 * (y / 3) + 1) : Int) else 0) N =
      sum1ToZ (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * (a m : Int) else 0) N := by
    have h1 : sum1ToZ (fun y => if y % 3 = 2 then w y * (a (2 * (y / 3) + 1) : Int) else 0) (3 * N) =
        sum1ToZ (fun y => if y % 3 = 2 then w y * (a (2 * (y / 3) + 1) : Int) else 0) N :=
      sum1ToZ_ge_const (by omega : N ≤ 3 * N) (fun y hy => by
        by_cases hm : y % 3 = 2
        · have hy_pos : 1 ≤ y := by omega
          have hy_eq : y = (y - 1) + 1 := by omega
          have hLy := hfix y
          conv at hLy => lhs; rw [hy_eq]; simp only [LPlus]
          rw [← hy_eq, if_pos hm] at hLy
          have ha0 : a y = 0 := hsupp y hy
          have hsub : a (2 * (y / 3) + 1) = 0 := by omega
          simp [hm, hsub]
        · simp [hm])
    have h2 : sum1ToZ (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * (a m : Int) else 0) (2 * N) =
        sum1ToZ (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * (a m : Int) else 0) N :=
      sum1ToZ_ge_const (by omega : N ≤ 2 * N) (fun m hm => by
        by_cases h2 : m % 2 = 1 <;> simp [h2, hsupp m hm])
    rw [← h1, sum1ToZ_LPlus_odd_reindex, h2]
  rw [hL_eq, hev, hodd]

private theorem LMinus_sum1ToZ_master (a : Nat → Nat) {N : Nat}
    (hsupp : ∀ n : Nat, N < n → a n = 0) (hfix : ∀ y : Nat, LMinus a y = a y)
    (w : Nat → Int) :
    sum1ToZ (fun y => w y * (a y : Int)) N =
      sum1ToZ (fun x => if x % 2 = 0 then w (x / 2) * (a x : Int) else 0) N +
      sum1ToZ (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * (a m : Int) else 0) N := by
  have hL_eq : sum1ToZ (fun y => w y * (a y : Int)) N =
      sum1ToZ (fun y => w y * (a (2 * y) : Int)) N +
      sum1ToZ (fun y => if y % 3 = 1 then w y * (a (2 * (y / 3) + 1) : Int) else 0) N := by
    rw [← sum1ToZ_add]
    apply sum1ToZ_congr
    intro y hy1 _
    have hy_eq : y = (y - 1) + 1 := by omega
    have hLy := hfix y
    conv at hLy => lhs; rw [hy_eq]; simp only [LMinus]
    rw [← hy_eq] at hLy
    have hLyZ : (a y : Int) = (a (2 * y) : Int) +
        (if y % 3 = 1 then (a (2 * (y / 3) + 1) : Int) else 0) := by
      by_cases hm3 : y % 3 = 1 <;> simp [hm3] at hLy ⊢ <;> omega
    rw [hLyZ, Int.mul_add]
    by_cases hm3 : y % 3 = 1 <;> simp [hm3]
  have hev : sum1ToZ (fun y => w y * (a (2 * y) : Int)) N =
      sum1ToZ (fun x => if x % 2 = 0 then w (x / 2) * (a x : Int) else 0) N := by
    rw [sum1ToZ_even_reindex]
    exact sum1ToZ_ge_const (by omega : N ≤ 2 * N) (fun x hx => by
      by_cases h2 : x % 2 = 0 <;> simp [h2, hsupp x hx])
  have hodd : sum1ToZ (fun y => if y % 3 = 1 then w y * (a (2 * (y / 3) + 1) : Int) else 0) N =
      sum1ToZ (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * (a m : Int) else 0) N := by
    have h1 : sum1ToZ (fun y => if y % 3 = 1 then w y * (a (2 * (y / 3) + 1) : Int) else 0) (3 * N) =
        sum1ToZ (fun y => if y % 3 = 1 then w y * (a (2 * (y / 3) + 1) : Int) else 0) N :=
      sum1ToZ_ge_const (by omega : N ≤ 3 * N) (fun y hy => by
        by_cases hm : y % 3 = 1
        · have hy_pos : 1 ≤ y := by omega
          have hy_eq : y = (y - 1) + 1 := by omega
          have hLy := hfix y
          conv at hLy => lhs; rw [hy_eq]; simp only [LMinus]
          rw [← hy_eq, if_pos hm] at hLy
          have ha0 : a y = 0 := hsupp y hy
          have hsub : a (2 * (y / 3) + 1) = 0 := by omega
          simp [hm, hsub]
        · simp [hm])
    have h2 : sum1ToZ (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * (a m : Int) else 0) (2 * N) =
        sum1ToZ (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * (a m : Int) else 0) N :=
      sum1ToZ_ge_const (by omega : N ≤ 2 * N) (fun m hm => by
        by_cases h2 : m % 2 = 1 <;> simp [h2, hsupp m hm])
    rw [← h1, sum1ToZ_LMinus_odd_reindex, h2]
  rw [hL_eq, hev, hodd]

private theorem int_pow_two_mul (z : Int) (k : Nat) : (z * z) ^ k = z ^ (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Int.pow_succ, Int.pow_succ]
    ac_rfl

private theorem int_pow_three_mul (z : Int) (k : Nat) : (z ^ 3) ^ k = z ^ (3 * k) := by
  have hz3 : z ^ 3 = z * z * z := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ (z ^ 3) k, ih, hz3]
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega, Int.pow_succ, Int.pow_succ, Int.pow_succ]
    ac_rfl

private theorem int_neg_pow_parity (w : Int) (k : Nat) :
    (-w) ^ k = if k % 2 = 0 then w ^ k else -(w ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ, ih]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp only [hk, hk1, ite_true, ite_false, Int.pow_succ]
      rw [Int.mul_neg]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk, hk1, ite_true, ite_false, Int.pow_succ]
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem sum1ToZ_indicator_eq_coeffPoly (a : Nat → Nat) (N k : Nat) :
    sum1ToZ (fun n => if n = k then (a n : Int) else 0) N = coeffPoly a N k := by
  unfold coeffPoly
  induction N with
  | zero =>
    simp only [sum1ToZ]
    have hnot : ¬ (1 ≤ k ∧ k ≤ 0) := by omega
    rw [if_neg hnot]
  | succ N ih =>
    simp only [sum1ToZ]
    by_cases hkN : N + 1 = k
    · subst hkN
      have h1 : ¬ (1 ≤ N + 1 ∧ N + 1 ≤ N) := by omega
      have h2 : 1 ≤ N + 1 ∧ N + 1 ≤ N + 1 := by omega
      rw [if_neg h1] at ih
      rw [ih, if_pos rfl, if_pos h2, Int.zero_add]
    · rw [if_neg hkN, Int.add_zero, ih]
      have hiff : (1 ≤ k ∧ k ≤ N) ↔ (1 ≤ k ∧ k ≤ N + 1) := by omega
      by_cases h : 1 ≤ k ∧ k ≤ N
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

/-- **`S4-A1.1`**: Exact `ℤ[z]`, coefficientwise (`coeffPoly`), and cyclic quotient
    `ℤ[z]/(z^m - 1)` functional equations for `LPlus` and `LMinus` fixed points. -/
theorem LPlus_vs_LMinus_poly_functional_eq
    (a : Nat → Nat) (N : Nat) (_ha0 : a 0 = 0) (hsupp : ∀ n : Nat, N < n → a n = 0) :
    ((∀ y : Nat, LPlus a y = a y) →
      (∀ z : Int,
        2 * polyEvalZ a N (z * z) =
          (polyEvalZ a N z + polyEvalZ a N (-z)) +
          z * (polyEvalZ a N (z ^ 3) - polyEvalZ a N (-z ^ 3))) ∧
      (∀ d : Nat,
        2 * (if d % 2 = 0 then coeffPoly a N (d / 2) else 0) =
          (if d % 2 = 0 then 2 * coeffPoly a N d else 0) +
          (if d ≥ 1 ∧ (d - 1) % 6 = 3 then 2 * coeffPoly a N ((d - 1) / 3) else 0)) ∧
      (∀ m : Nat, 1 ≤ m → m % 2 = 0 → ∀ r : Nat, r < m →
        2 * sum1ToZ (fun y => if (2 * y) % m = r then (a y : Int) else 0) N =
          2 * sum1ToZ (fun x => if x % 2 = 0 ∧ x % m = r then (a x : Int) else 0) N +
          2 * sum1ToZ (fun x => if x % 2 = 1 ∧ (3 * x + 1) % m = r then (a x : Int) else 0) N)) ∧
    ((∀ y : Nat, LMinus a y = a y) →
      (∀ z : Int,
        2 * z * polyEvalZ a N (z * z) =
          z * (polyEvalZ a N z + polyEvalZ a N (-z)) +
          (polyEvalZ a N (z ^ 3) - polyEvalZ a N (-z ^ 3))) ∧
      (∀ d : Nat,
        2 * (if d ≥ 1 ∧ (d - 1) % 2 = 0 then coeffPoly a N ((d - 1) / 2) else 0) =
          (if d ≥ 1 ∧ (d - 1) % 2 = 0 then 2 * coeffPoly a N (d - 1) else 0) +
          (if d % 6 = 3 then 2 * coeffPoly a N (d / 3) else 0)) ∧
      (∀ m : Nat, 1 ≤ m → m % 2 = 0 → ∀ r : Nat, r < m →
        2 * sum1ToZ (fun y => if (2 * y + 1) % m = r then (a y : Int) else 0) N =
          2 * sum1ToZ (fun x => if x % 2 = 0 ∧ (x + 1) % m = r then (a x : Int) else 0) N +
          2 * sum1ToZ (fun x => if x % 2 = 1 ∧ (3 * x) % m = r then (a x : Int) else 0) N)) := by
  constructor
  · intro hfix
    refine ⟨?_, ?_, ?_⟩
    · intro z
      have hm := LPlus_sum1ToZ_master a hsupp hfix (fun y => (z * z) ^ y)
      have h2 : 2 * sum1ToZ (fun y => (z * z) ^ y * (a y : Int)) N =
          2 * (sum1ToZ (fun x => if x % 2 = 0 then (z * z) ^ (x / 2) * (a x : Int) else 0) N +
               sum1ToZ (fun m => if m % 2 = 1 then (z * z) ^ ((3 * m + 1) / 2) * (a m : Int) else 0) N) := by
        rw [hm]
      rw [Int.mul_add, sum1ToZ_mul_left, sum1ToZ_mul_left, sum1ToZ_mul_left] at h2
      have hL : sum1ToZ (fun y => 2 * ((z * z) ^ y * (a y : Int))) N =
          2 * polyEvalZ a N (z * z) := by
        unfold polyEvalZ
        rw [sum1ToZ_mul_left]
        apply sum1ToZ_congr; intro y _ _
        rw [Int.mul_comm (a y : Int) ((z * z) ^ y)]
      have hR1 : sum1ToZ (fun x => 2 * (if x % 2 = 0 then (z * z) ^ (x / 2) * (a x : Int) else 0)) N =
          polyEvalZ a N z + polyEvalZ a N (-z) := by
        unfold polyEvalZ
        rw [← sum1ToZ_add]
        apply sum1ToZ_congr; intro x _ _
        rw [int_neg_pow_parity z x]
        by_cases hx : x % 2 = 0
        · simp only [hx, ite_true]
          have h2x : 2 * (x / 2) = x := by omega
          rw [int_pow_two_mul, h2x, Int.mul_comm (z ^ x) (a x : Int)]
          omega
        · simp only [hx, ite_false, Int.mul_zero]
          rw [Int.mul_neg]
          omega
      have hR2 : sum1ToZ (fun m => 2 * (if m % 2 = 1 then (z * z) ^ ((3 * m + 1) / 2) * (a m : Int) else 0)) N =
          z * (polyEvalZ a N (z ^ 3) - polyEvalZ a N (-z ^ 3)) := by
        unfold polyEvalZ
        rw [← sum1ToZ_sub, sum1ToZ_mul_left]
        apply sum1ToZ_congr; intro m _ _
        rw [int_neg_pow_parity (z ^ 3) m]
        by_cases hm0 : m % 2 = 0
        · have hm1 : m % 2 ≠ 1 := by omega
          rw [if_neg hm1, if_pos hm0, Int.sub_self, Int.mul_zero, Int.mul_zero]
        · have hm1 : m % 2 = 1 := by omega
          rw [if_pos hm1, if_neg hm0]
          have h2m : 2 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
          rw [int_pow_two_mul, h2m, Int.pow_succ, int_pow_three_mul, Int.mul_neg]
          have hmul_sub : (a m : Int) * z ^ (3 * m) - -((a m : Int) * z ^ (3 * m)) =
              2 * ((a m : Int) * z ^ (3 * m)) := by omega
          rw [hmul_sub]
          ac_rfl
      rw [hL, hR1, hR2] at h2
      exact h2
    · intro d
      have hm := LPlus_sum1ToZ_master a hsupp hfix (fun y => if 2 * y = d then 1 else 0)
      have h2 : 2 * sum1ToZ (fun y => (if 2 * y = d then (1 : Int) else 0) * (a y : Int)) N =
          2 * (sum1ToZ (fun x => if x % 2 = 0 then (if 2 * (x / 2) = d then (1 : Int) else 0) * (a x : Int) else 0) N +
               sum1ToZ (fun m => if m % 2 = 1 then (if 2 * ((3 * m + 1) / 2) = d then (1 : Int) else 0) * (a m : Int) else 0) N) := by
        rw [hm]
      rw [Int.mul_add, sum1ToZ_mul_left, sum1ToZ_mul_left, sum1ToZ_mul_left] at h2
      have hL : sum1ToZ (fun y => 2 * ((if 2 * y = d then (1 : Int) else 0) * (a y : Int))) N =
          2 * (if d % 2 = 0 then coeffPoly a N (d / 2) else 0) := by
        rw [← sum1ToZ_mul_left]
        apply congrArg (fun t => 2 * t)
        by_cases hd : d % 2 = 0
        · rw [if_pos hd, ← sum1ToZ_indicator_eq_coeffPoly a N (d / 2)]
          apply sum1ToZ_congr; intro y _ _
          have hiff : 2 * y = d ↔ y = d / 2 := by omega
          by_cases hy : y = d / 2
          · rw [if_pos hy, if_pos (hiff.mpr hy), hy, Int.one_mul]
          · rw [if_neg hy, if_neg (fun h => hy (hiff.mp h)), Int.zero_mul]
        · rw [if_neg hd]
          have hz : sum1ToZ (fun y => (if 2 * y = d then (1 : Int) else 0) * (a y : Int)) N =
              sum1ToZ (fun _ => (0 : Int)) N := by
            apply sum1ToZ_congr; intro y _ _
            have hne : 2 * y ≠ d := by omega
            simp [hne]
          rw [hz, sum1ToZ_zero_fn]
      have hR1 : sum1ToZ (fun x => 2 * (if x % 2 = 0 then (if 2 * (x / 2) = d then (1 : Int) else 0) * (a x : Int) else 0)) N =
          (if d % 2 = 0 then 2 * coeffPoly a N d else 0) := by
        by_cases hd : d % 2 = 0
        · rw [if_pos hd, ← sum1ToZ_mul_left, ← sum1ToZ_indicator_eq_coeffPoly a N d]
          apply congrArg (fun t => 2 * t)
          apply sum1ToZ_congr; intro x _ _
          by_cases hx2 : x % 2 = 0
          · have h2x : 2 * (x / 2) = x := by omega
            simp only [hx2, ite_true, h2x]
            by_cases hxd : x = d <;> simp [hxd]
          · have hxd : x ≠ d := by omega
            simp [hx2, hxd]
        · rw [if_neg hd]
          have hz : sum1ToZ (fun x => 2 * (if x % 2 = 0 then (if 2 * (x / 2) = d then (1 : Int) else 0) * (a x : Int) else 0)) N =
              sum1ToZ (fun _ => (0 : Int)) N := by
            apply sum1ToZ_congr; intro x _ _
            by_cases hx2 : x % 2 = 0
            · have hne : 2 * (x / 2) ≠ d := by omega
              simp [hx2, hne]
            · simp [hx2]
          rw [hz, sum1ToZ_zero_fn]
      have hR2 : sum1ToZ (fun m => 2 * (if m % 2 = 1 then (if 2 * ((3 * m + 1) / 2) = d then (1 : Int) else 0) * (a m : Int) else 0)) N =
          (if d ≥ 1 ∧ (d - 1) % 6 = 3 then 2 * coeffPoly a N ((d - 1) / 3) else 0) := by
        by_cases hd : d ≥ 1 ∧ (d - 1) % 6 = 3
        · rw [if_pos hd, ← sum1ToZ_mul_left, ← sum1ToZ_indicator_eq_coeffPoly a N ((d - 1) / 3)]
          apply congrArg (fun t => 2 * t)
          apply sum1ToZ_congr; intro m _ _
          by_cases hm2 : m % 2 = 1
          · have h2m : 2 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
            have hiff : 3 * m + 1 = d ↔ m = (d - 1) / 3 := by omega
            simp only [hm2, ite_true, h2m]
            by_cases hmd : m = (d - 1) / 3
            · rw [if_pos hmd, if_pos (hiff.mpr hmd), hmd, Int.one_mul]
            · rw [if_neg hmd, if_neg (fun h => hmd (hiff.mp h)), Int.zero_mul]
          · have hmd : m ≠ (d - 1) / 3 := by omega
            simp [hm2, hmd]
        · rw [if_neg hd]
          have hz : sum1ToZ (fun m => 2 * (if m % 2 = 1 then (if 2 * ((3 * m + 1) / 2) = d then (1 : Int) else 0) * (a m : Int) else 0)) N =
              sum1ToZ (fun _ => (0 : Int)) N := by
            apply sum1ToZ_congr; intro m _ _
            by_cases hm2 : m % 2 = 1
            · have hne : 2 * ((3 * m + 1) / 2) ≠ d := by omega
              simp [hm2, hne]
            · simp [hm2]
          rw [hz, sum1ToZ_zero_fn]
      rw [hL, hR1, hR2] at h2
      exact h2
    · intro m _ _ r _
      have hm := LPlus_sum1ToZ_master a hsupp hfix (fun y => if (2 * y) % m = r then 1 else 0)
      have h2 : 2 * sum1ToZ (fun y => (if (2 * y) % m = r then (1 : Int) else 0) * (a y : Int)) N =
          2 * (sum1ToZ (fun x => if x % 2 = 0 then (if (2 * (x / 2)) % m = r then (1 : Int) else 0) * (a x : Int) else 0) N +
               sum1ToZ (fun x => if x % 2 = 1 then (if (2 * ((3 * x + 1) / 2)) % m = r then (1 : Int) else 0) * (a x : Int) else 0) N) := by
        rw [hm]
      rw [Int.mul_add, sum1ToZ_mul_left, sum1ToZ_mul_left, sum1ToZ_mul_left] at h2
      have hL : sum1ToZ (fun y => 2 * ((if (2 * y) % m = r then (1 : Int) else 0) * (a y : Int))) N =
          2 * sum1ToZ (fun y => if (2 * y) % m = r then (a y : Int) else 0) N := by
        rw [← sum1ToZ_mul_left]
        apply congrArg (fun t => 2 * t)
        apply sum1ToZ_congr; intro y _ _
        by_cases hy : (2 * y) % m = r <;> simp [hy]
      have hR1 : sum1ToZ (fun x => 2 * (if x % 2 = 0 then (if (2 * (x / 2)) % m = r then (1 : Int) else 0) * (a x : Int) else 0)) N =
          2 * sum1ToZ (fun x => if x % 2 = 0 ∧ x % m = r then (a x : Int) else 0) N := by
        rw [← sum1ToZ_mul_left]
        apply congrArg (fun t => 2 * t)
        apply sum1ToZ_congr; intro x _ _
        by_cases hx2 : x % 2 = 0
        · have h2x : 2 * (x / 2) = x := by omega
          rw [if_pos hx2, h2x]
          by_cases hxm : x % m = r <;> simp [hx2, hxm]
        · simp [hx2]
      have hR2 : sum1ToZ (fun x => 2 * (if x % 2 = 1 then (if (2 * ((3 * x + 1) / 2)) % m = r then (1 : Int) else 0) * (a x : Int) else 0)) N =
          2 * sum1ToZ (fun x => if x % 2 = 1 ∧ (3 * x + 1) % m = r then (a x : Int) else 0) N := by
        rw [← sum1ToZ_mul_left]
        apply congrArg (fun t => 2 * t)
        apply sum1ToZ_congr; intro x _ _
        by_cases hx2 : x % 2 = 1
        · have h2x : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
          rw [if_pos hx2, h2x]
          by_cases hxm : (3 * x + 1) % m = r <;> simp [hx2, hxm]
        · simp [hx2]
      rw [hL, hR1, hR2] at h2
      exact h2
  · intro hfix
    refine ⟨?_, ?_, ?_⟩
    · intro z
      have hm := LMinus_sum1ToZ_master a hsupp hfix (fun y => (z * z) ^ y)
      have h2 : 2 * z * sum1ToZ (fun y => (z * z) ^ y * (a y : Int)) N =
          2 * z * (sum1ToZ (fun x => if x % 2 = 0 then (z * z) ^ (x / 2) * (a x : Int) else 0) N +
                   sum1ToZ (fun m => if m % 2 = 1 then (z * z) ^ ((3 * m - 1) / 2) * (a m : Int) else 0) N) := by
        rw [hm]
      rw [Int.mul_add, sum1ToZ_mul_left, sum1ToZ_mul_left, sum1ToZ_mul_left] at h2
      have hL : sum1ToZ (fun y => 2 * z * ((z * z) ^ y * (a y : Int))) N =
          2 * z * polyEvalZ a N (z * z) := by
        unfold polyEvalZ
        rw [sum1ToZ_mul_left]
        apply sum1ToZ_congr; intro y _ _
        rw [Int.mul_comm (a y : Int) ((z * z) ^ y)]
      have hR1 : sum1ToZ (fun x => 2 * z * (if x % 2 = 0 then (z * z) ^ (x / 2) * (a x : Int) else 0)) N =
          z * (polyEvalZ a N z + polyEvalZ a N (-z)) := by
        unfold polyEvalZ
        rw [← sum1ToZ_add, sum1ToZ_mul_left]
        apply sum1ToZ_congr; intro x _ _
        rw [int_neg_pow_parity z x]
        by_cases hx : x % 2 = 0
        · simp only [hx, ite_true]
          have h2x : 2 * (x / 2) = x := by omega
          rw [int_pow_two_mul, h2x]
          have htwo : 2 * z * (z ^ x * (a x : Int)) =
              z * ((a x : Int) * z ^ x + (a x : Int) * z ^ x) := by
            have h2a : 2 * ((a x : Int) * z ^ x) = (a x : Int) * z ^ x + (a x : Int) * z ^ x := by omega
            rw [← h2a]
            ac_rfl
          exact htwo
        · simp only [hx, ite_false, Int.mul_zero]
          rw [Int.mul_neg]
          have h0 : (a x : Int) * z ^ x + -((a x : Int) * z ^ x) = 0 := by omega
          rw [h0, Int.mul_zero]
      have hR2 : sum1ToZ (fun m => 2 * z * (if m % 2 = 1 then (z * z) ^ ((3 * m - 1) / 2) * (a m : Int) else 0)) N =
          polyEvalZ a N (z ^ 3) - polyEvalZ a N (-z ^ 3) := by
        unfold polyEvalZ
        rw [← sum1ToZ_sub]
        apply sum1ToZ_congr; intro m hm1 _
        rw [int_neg_pow_parity (z ^ 3) m]
        by_cases hm0 : m % 2 = 0
        · have hm_odd : m % 2 ≠ 1 := by omega
          rw [if_neg hm_odd, if_pos hm0, Int.mul_zero, Int.sub_self]
        · have hm_odd : m % 2 = 1 := by omega
          rw [if_pos hm_odd, if_neg hm0]
          have h2m : 2 * ((3 * m - 1) / 2) = 3 * m - 1 := by omega
          have h3m : 3 * m = (3 * m - 1) + 1 := by omega
          rw [int_pow_two_mul, h2m, int_pow_three_mul]
          conv => rhs; rw [h3m, Int.pow_succ]
          rw [Int.mul_neg]
          have hsub : (a m : Int) * (z ^ (3 * m - 1) * z) - -((a m : Int) * (z ^ (3 * m - 1) * z)) =
              2 * ((a m : Int) * (z ^ (3 * m - 1) * z)) := by omega
          rw [hsub]
          ac_rfl
      rw [hL, hR1, hR2] at h2
      exact h2
    · intro d
      have hm := LMinus_sum1ToZ_master a hsupp hfix (fun y => if 2 * y + 1 = d then 1 else 0)
      have h2 : 2 * sum1ToZ (fun y => (if 2 * y + 1 = d then (1 : Int) else 0) * (a y : Int)) N =
          2 * (sum1ToZ (fun x => if x % 2 = 0 then (if 2 * (x / 2) + 1 = d then (1 : Int) else 0) * (a x : Int) else 0) N +
               sum1ToZ (fun m => if m % 2 = 1 then (if 2 * ((3 * m - 1) / 2) + 1 = d then (1 : Int) else 0) * (a m : Int) else 0) N) := by
        rw [hm]
      rw [Int.mul_add, sum1ToZ_mul_left, sum1ToZ_mul_left, sum1ToZ_mul_left] at h2
      have hL : sum1ToZ (fun y => 2 * ((if 2 * y + 1 = d then (1 : Int) else 0) * (a y : Int))) N =
          2 * (if d ≥ 1 ∧ (d - 1) % 2 = 0 then coeffPoly a N ((d - 1) / 2) else 0) := by
        rw [← sum1ToZ_mul_left]
        apply congrArg (fun t => 2 * t)
        by_cases hd : d ≥ 1 ∧ (d - 1) % 2 = 0
        · rw [if_pos hd, ← sum1ToZ_indicator_eq_coeffPoly a N ((d - 1) / 2)]
          apply sum1ToZ_congr; intro y _ _
          have hiff : 2 * y + 1 = d ↔ y = (d - 1) / 2 := by omega
          by_cases hy : y = (d - 1) / 2
          · rw [if_pos hy, if_pos (hiff.mpr hy), hy, Int.one_mul]
          · rw [if_neg hy, if_neg (fun h => hy (hiff.mp h)), Int.zero_mul]
        · rw [if_neg hd]
          have hz : sum1ToZ (fun y => (if 2 * y + 1 = d then (1 : Int) else 0) * (a y : Int)) N =
              sum1ToZ (fun _ => (0 : Int)) N := by
            apply sum1ToZ_congr; intro y _ _
            have hne : 2 * y + 1 ≠ d := by omega
            simp [hne]
          rw [hz, sum1ToZ_zero_fn]
      have hR1 : sum1ToZ (fun x => 2 * (if x % 2 = 0 then (if 2 * (x / 2) + 1 = d then (1 : Int) else 0) * (a x : Int) else 0)) N =
          (if d ≥ 1 ∧ (d - 1) % 2 = 0 then 2 * coeffPoly a N (d - 1) else 0) := by
        by_cases hd : d ≥ 1 ∧ (d - 1) % 2 = 0
        · rw [if_pos hd, ← sum1ToZ_mul_left, ← sum1ToZ_indicator_eq_coeffPoly a N (d - 1)]
          apply congrArg (fun t => 2 * t)
          apply sum1ToZ_congr; intro x _ _
          by_cases hx2 : x % 2 = 0
          · have h2x : 2 * (x / 2) + 1 = x + 1 := by omega
            have hiff : x + 1 = d ↔ x = d - 1 := by omega
            simp only [hx2, ite_true, h2x]
            by_cases hxd : x = d - 1
            · rw [if_pos hxd, if_pos (hiff.mpr hxd), hxd, Int.one_mul]
            · rw [if_neg hxd, if_neg (fun h => hxd (hiff.mp h)), Int.zero_mul]
          · have hxd : x ≠ d - 1 := by omega
            simp [hx2, hxd]
        · rw [if_neg hd]
          have hz : sum1ToZ (fun x => 2 * (if x % 2 = 0 then (if 2 * (x / 2) + 1 = d then (1 : Int) else 0) * (a x : Int) else 0)) N =
              sum1ToZ (fun _ => (0 : Int)) N := by
            apply sum1ToZ_congr; intro x _ _
            by_cases hx2 : x % 2 = 0
            · have hne : 2 * (x / 2) + 1 ≠ d := by omega
              simp [hx2, hne]
            · simp [hx2]
          rw [hz, sum1ToZ_zero_fn]
      have hR2 : sum1ToZ (fun m => 2 * (if m % 2 = 1 then (if 2 * ((3 * m - 1) / 2) + 1 = d then (1 : Int) else 0) * (a m : Int) else 0)) N =
          (if d % 6 = 3 then 2 * coeffPoly a N (d / 3) else 0) := by
        by_cases hd : d % 6 = 3
        · rw [if_pos hd, ← sum1ToZ_mul_left, ← sum1ToZ_indicator_eq_coeffPoly a N (d / 3)]
          apply congrArg (fun t => 2 * t)
          apply sum1ToZ_congr; intro m hm1 _
          by_cases hm2 : m % 2 = 1
          · have h2m : 2 * ((3 * m - 1) / 2) + 1 = 3 * m := by omega
            have hiff : 3 * m = d ↔ m = d / 3 := by omega
            simp only [hm2, ite_true, h2m]
            by_cases hmd : m = d / 3
            · rw [if_pos hmd, if_pos (hiff.mpr hmd), hmd, Int.one_mul]
            · rw [if_neg hmd, if_neg (fun h => hmd (hiff.mp h)), Int.zero_mul]
          · have hmd : m ≠ d / 3 := by omega
            simp [hm2, hmd]
        · rw [if_neg hd]
          have hz : sum1ToZ (fun m => 2 * (if m % 2 = 1 then (if 2 * ((3 * m - 1) / 2) + 1 = d then (1 : Int) else 0) * (a m : Int) else 0)) N =
              sum1ToZ (fun _ => (0 : Int)) N := by
            apply sum1ToZ_congr; intro m hm1 _
            by_cases hm2 : m % 2 = 1
            · have hne : 2 * ((3 * m - 1) / 2) + 1 ≠ d := by omega
              simp [hm2, hne]
            · simp [hm2]
          rw [hz, sum1ToZ_zero_fn]
      rw [hL, hR1, hR2] at h2
      exact h2
    · intro m _ _ r _
      have hm := LMinus_sum1ToZ_master a hsupp hfix (fun y => if (2 * y + 1) % m = r then 1 else 0)
      have h2 : 2 * sum1ToZ (fun y => (if (2 * y + 1) % m = r then (1 : Int) else 0) * (a y : Int)) N =
          2 * (sum1ToZ (fun x => if x % 2 = 0 then (if (2 * (x / 2) + 1) % m = r then (1 : Int) else 0) * (a x : Int) else 0) N +
               sum1ToZ (fun x => if x % 2 = 1 then (if (2 * ((3 * x - 1) / 2) + 1) % m = r then (1 : Int) else 0) * (a x : Int) else 0) N) := by
        rw [hm]
      rw [Int.mul_add, sum1ToZ_mul_left, sum1ToZ_mul_left, sum1ToZ_mul_left] at h2
      have hL : sum1ToZ (fun y => 2 * ((if (2 * y + 1) % m = r then (1 : Int) else 0) * (a y : Int))) N =
          2 * sum1ToZ (fun y => if (2 * y + 1) % m = r then (a y : Int) else 0) N := by
        rw [← sum1ToZ_mul_left]
        apply congrArg (fun t => 2 * t)
        apply sum1ToZ_congr; intro y _ _
        by_cases hy : (2 * y + 1) % m = r <;> simp [hy]
      have hR1 : sum1ToZ (fun x => 2 * (if x % 2 = 0 then (if (2 * (x / 2) + 1) % m = r then (1 : Int) else 0) * (a x : Int) else 0)) N =
          2 * sum1ToZ (fun x => if x % 2 = 0 ∧ (x + 1) % m = r then (a x : Int) else 0) N := by
        rw [← sum1ToZ_mul_left]
        apply congrArg (fun t => 2 * t)
        apply sum1ToZ_congr; intro x _ _
        by_cases hx2 : x % 2 = 0
        · have h2x : 2 * (x / 2) + 1 = x + 1 := by omega
          rw [if_pos hx2, h2x]
          by_cases hxm : (x + 1) % m = r <;> simp [hx2, hxm]
        · simp [hx2]
      have hR2 : sum1ToZ (fun x => 2 * (if x % 2 = 1 then (if (2 * ((3 * x - 1) / 2) + 1) % m = r then (1 : Int) else 0) * (a x : Int) else 0)) N =
          2 * sum1ToZ (fun x => if x % 2 = 1 ∧ (3 * x) % m = r then (a x : Int) else 0) N := by
        rw [← sum1ToZ_mul_left]
        apply congrArg (fun t => 2 * t)
        apply sum1ToZ_congr; intro x hx1 _
        by_cases hx2 : x % 2 = 1
        · have h2x : 2 * ((3 * x - 1) / 2) + 1 = 3 * x := by omega
          rw [if_pos hx2, h2x]
          by_cases hxm : (3 * x) % m = r <;> simp [hx2, hxm]
        · simp [hx2]
      rw [hL, hR1, hR2] at h2
      exact h2

/-! ### `Nat`-weighted `sum1To` master & `S4-A1.2` mod-8, mod-12, mod-24, mod-9, `Φ_8/12/24` -/

private theorem sum1To_congr_a {f g : Nat → Nat} (N : Nat)
    (hfg : ∀ n : Nat, 1 ≤ n → n ≤ N → f n = g n) :
    sum1To f N = sum1To g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sum1To]
    rw [ih (fun n hn1 hn2 => hfg n hn1 (by omega)), hfg (N + 1) (by omega) (by omega)]

private theorem sum1To_add_a (f g : Nat → Nat) (N : Nat) :
    sum1To (fun n => f n + g n) N = sum1To f N + sum1To g N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sum1To, ih]; omega

private theorem sum1To_zero_a (N : Nat) : sum1To (fun _ => 0) N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [sum1To, ih]

private theorem sum1To_ge_const_a {f : Nat → Nat} {N M : Nat} (hNM : N ≤ M)
    (hz : ∀ n : Nat, N < n → f n = 0) :
    sum1To f M = sum1To f N := by
  induction M with
  | zero =>
    have : N = 0 := by omega
    subst this; rfl
  | succ M ih =>
    rcases Nat.eq_or_lt_of_le hNM with rfl | hlt
    · rfl
    · simp only [sum1To, ih (by omega), hz (M + 1) (by omega), Nat.add_zero]

private theorem sum1To_even_reindex_a (w a : Nat → Nat) (K : Nat) :
    sum1To (fun y => w y * a (2 * y)) K =
      sum1To (fun x => if x % 2 = 0 then w (x / 2) * a x else 0) (2 * K) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h2K : 2 * (K + 1) = (2 * K + 1) + 1 := by omega
    rw [h2K]
    change sum1To (fun y => w y * a (2 * y)) K + w (K + 1) * a (2 * (K + 1)) =
      sum1To (fun x => if x % 2 = 0 then w (x / 2) * a x else 0) (2 * K) +
        (if (2 * K + 1) % 2 = 0 then w ((2 * K + 1) / 2) * a (2 * K + 1) else 0) +
        (if (2 * K + 2) % 2 = 0 then w ((2 * K + 2) / 2) * a (2 * K + 2) else 0)
    rw [ih]
    have hodd : (2 * K + 1) % 2 ≠ 0 := by omega
    have heven : (2 * (K + 1)) % 2 = 0 := by omega
    have hdiv : (2 * (K + 1)) / 2 = K + 1 := by omega
    have hmul : 2 * K + 2 = 2 * (K + 1) := by omega
    rw [hmul, if_neg hodd, if_pos heven, hdiv]
    omega

private theorem sum1To_LPlus_odd_reindex_a (w a : Nat → Nat) (K : Nat) :
    sum1To (fun y => if y % 3 = 2 then w y * a (2 * (y / 3) + 1) else 0) (3 * K) =
      sum1To (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * a m else 0) (2 * K) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h3K : 3 * (K + 1) = (3 * K + 2) + 1 := by omega
    have h2K : 2 * (K + 1) = (2 * K + 1) + 1 := by omega
    rw [h3K, h2K]
    change sum1To (fun y => if y % 3 = 2 then w y * a (2 * (y / 3) + 1) else 0) (3 * K) +
        (if (3 * K + 1) % 3 = 2 then w (3 * K + 1) * a (2 * ((3 * K + 1) / 3) + 1) else 0) +
        (if (3 * K + 2) % 3 = 2 then w (3 * K + 2) * a (2 * ((3 * K + 2) / 3) + 1) else 0) +
        (if (3 * K + 3) % 3 = 2 then w (3 * K + 3) * a (2 * ((3 * K + 3) / 3) + 1) else 0) =
      sum1To (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * a m else 0) (2 * K) +
        (if (2 * K + 1) % 2 = 1 then w ((3 * (2 * K + 1) + 1) / 2) * a (2 * K + 1) else 0) +
        (if (2 * K + 2) % 2 = 1 then w ((3 * (2 * K + 2) + 1) / 2) * a (2 * K + 2) else 0)
    rw [ih]
    have a1 : (3 * K + 1) % 3 ≠ 2 := by omega
    have a2 : (3 * K + 2) % 3 = 2 := by omega
    have a3 : (3 * K + 3) % 3 ≠ 2 := by omega
    have a4 : 2 * ((3 * K + 2) / 3) + 1 = 2 * K + 1 := by omega
    have b1 : (2 * K + 1) % 2 = 1 := by omega
    have b2 : (2 * K + 2) % 2 ≠ 1 := by omega
    have b3 : (3 * (2 * K + 1) + 1) / 2 = 3 * K + 2 := by omega
    simp only [a1, a2, a3, a4, b1, b2, b3, ite_false, ite_true, Nat.add_zero]

private theorem sum1To_LMinus_odd_reindex_a (w a : Nat → Nat) (K : Nat) :
    sum1To (fun y => if y % 3 = 1 then w y * a (2 * (y / 3) + 1) else 0) (3 * K) =
      sum1To (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * a m else 0) (2 * K) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h3K : 3 * (K + 1) = (3 * K + 2) + 1 := by omega
    have h2K : 2 * (K + 1) = (2 * K + 1) + 1 := by omega
    rw [h3K, h2K]
    change sum1To (fun y => if y % 3 = 1 then w y * a (2 * (y / 3) + 1) else 0) (3 * K) +
        (if (3 * K + 1) % 3 = 1 then w (3 * K + 1) * a (2 * ((3 * K + 1) / 3) + 1) else 0) +
        (if (3 * K + 2) % 3 = 1 then w (3 * K + 2) * a (2 * ((3 * K + 2) / 3) + 1) else 0) +
        (if (3 * K + 3) % 3 = 1 then w (3 * K + 3) * a (2 * ((3 * K + 3) / 3) + 1) else 0) =
      sum1To (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * a m else 0) (2 * K) +
        (if (2 * K + 1) % 2 = 1 then w ((3 * (2 * K + 1) - 1) / 2) * a (2 * K + 1) else 0) +
        (if (2 * K + 2) % 2 = 1 then w ((3 * (2 * K + 2) - 1) / 2) * a (2 * K + 2) else 0)
    rw [ih]
    have a1 : (3 * K + 1) % 3 = 1 := by omega
    have a2 : (3 * K + 2) % 3 ≠ 1 := by omega
    have a3 : (3 * K + 3) % 3 ≠ 1 := by omega
    have a4 : 2 * ((3 * K + 1) / 3) + 1 = 2 * K + 1 := by omega
    have b1 : (2 * K + 1) % 2 = 1 := by omega
    have b2 : (2 * K + 2) % 2 ≠ 1 := by omega
    have b3 : (3 * (2 * K + 1) - 1) / 2 = 3 * K + 1 := by omega
    simp only [a1, a2, a3, a4, b1, b2, b3, ite_false, ite_true, Nat.add_zero]

private theorem LPlus_sum1To_master_a (a : Nat → Nat) {N : Nat}
    (hsupp : ∀ n : Nat, N < n → a n = 0) (hfix : ∀ y : Nat, LPlus a y = a y)
    (w : Nat → Nat) :
    sum1To (fun y => w y * a y) N =
      sum1To (fun x => if x % 2 = 0 then w (x / 2) * a x else 0) N +
      sum1To (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * a m else 0) N := by
  have hL_eq : sum1To (fun y => w y * a y) N =
      sum1To (fun y => w y * a (2 * y)) N +
      sum1To (fun y => if y % 3 = 2 then w y * a (2 * (y / 3) + 1) else 0) N := by
    rw [← sum1To_add_a]
    apply sum1To_congr_a
    intro y hy1 _
    have hy_eq : y = (y - 1) + 1 := by omega
    have hLy := hfix y
    conv at hLy => lhs; rw [hy_eq]; simp only [LPlus]
    rw [← hy_eq] at hLy
    rw [← hLy, Nat.mul_add]
    by_cases hm3 : y % 3 = 2 <;> simp [hm3]
  have hev : sum1To (fun y => w y * a (2 * y)) N =
      sum1To (fun x => if x % 2 = 0 then w (x / 2) * a x else 0) N := by
    rw [sum1To_even_reindex_a]
    exact sum1To_ge_const_a (by omega : N ≤ 2 * N) (fun x hx => by
      by_cases h2 : x % 2 = 0 <;> simp [h2, hsupp x hx])
  have hodd : sum1To (fun y => if y % 3 = 2 then w y * a (2 * (y / 3) + 1) else 0) N =
      sum1To (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * a m else 0) N := by
    have h1 : sum1To (fun y => if y % 3 = 2 then w y * a (2 * (y / 3) + 1) else 0) (3 * N) =
        sum1To (fun y => if y % 3 = 2 then w y * a (2 * (y / 3) + 1) else 0) N :=
      sum1To_ge_const_a (by omega : N ≤ 3 * N) (fun y hy => by
        by_cases hm : y % 3 = 2
        · have hy_pos : 1 ≤ y := by omega
          have hy_eq : y = (y - 1) + 1 := by omega
          have hLy := hfix y
          conv at hLy => lhs; rw [hy_eq]; simp only [LPlus]
          rw [← hy_eq, if_pos hm] at hLy
          have ha0 : a y = 0 := hsupp y hy
          have hsub : a (2 * (y / 3) + 1) = 0 := by omega
          simp [hm, hsub]
        · simp [hm])
    have h2 : sum1To (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * a m else 0) (2 * N) =
        sum1To (fun m => if m % 2 = 1 then w ((3 * m + 1) / 2) * a m else 0) N :=
      sum1To_ge_const_a (by omega : N ≤ 2 * N) (fun m hm => by
        by_cases h2 : m % 2 = 1 <;> simp [h2, hsupp m hm])
    rw [← h1, sum1To_LPlus_odd_reindex_a, h2]
  rw [hL_eq, hev, hodd]

private theorem LMinus_sum1To_master_a (a : Nat → Nat) {N : Nat}
    (hsupp : ∀ n : Nat, N < n → a n = 0) (hfix : ∀ y : Nat, LMinus a y = a y)
    (w : Nat → Nat) :
    sum1To (fun y => w y * a y) N =
      sum1To (fun x => if x % 2 = 0 then w (x / 2) * a x else 0) N +
      sum1To (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * a m else 0) N := by
  have hL_eq : sum1To (fun y => w y * a y) N =
      sum1To (fun y => w y * a (2 * y)) N +
      sum1To (fun y => if y % 3 = 1 then w y * a (2 * (y / 3) + 1) else 0) N := by
    rw [← sum1To_add_a]
    apply sum1To_congr_a
    intro y hy1 _
    have hy_eq : y = (y - 1) + 1 := by omega
    have hLy := hfix y
    conv at hLy => lhs; rw [hy_eq]; simp only [LMinus]
    rw [← hy_eq] at hLy
    rw [← hLy, Nat.mul_add]
    by_cases hm3 : y % 3 = 1 <;> simp [hm3]
  have hev : sum1To (fun y => w y * a (2 * y)) N =
      sum1To (fun x => if x % 2 = 0 then w (x / 2) * a x else 0) N := by
    rw [sum1To_even_reindex_a]
    exact sum1To_ge_const_a (by omega : N ≤ 2 * N) (fun x hx => by
      by_cases h2 : x % 2 = 0 <;> simp [h2, hsupp x hx])
  have hodd : sum1To (fun y => if y % 3 = 1 then w y * a (2 * (y / 3) + 1) else 0) N =
      sum1To (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * a m else 0) N := by
    have h1 : sum1To (fun y => if y % 3 = 1 then w y * a (2 * (y / 3) + 1) else 0) (3 * N) =
        sum1To (fun y => if y % 3 = 1 then w y * a (2 * (y / 3) + 1) else 0) N :=
      sum1To_ge_const_a (by omega : N ≤ 3 * N) (fun y hy => by
        by_cases hm : y % 3 = 1
        · have hy_pos : 1 ≤ y := by omega
          have hy_eq : y = (y - 1) + 1 := by omega
          have hLy := hfix y
          conv at hLy => lhs; rw [hy_eq]; simp only [LMinus]
          rw [← hy_eq, if_pos hm] at hLy
          have ha0 : a y = 0 := hsupp y hy
          have hsub : a (2 * (y / 3) + 1) = 0 := by omega
          simp [hm, hsub]
        · simp [hm])
    have h2 : sum1To (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * a m else 0) (2 * N) =
        sum1To (fun m => if m % 2 = 1 then w ((3 * m - 1) / 2) * a m else 0) N :=
      sum1To_ge_const_a (by omega : N ≤ 2 * N) (fun m hm => by
        by_cases h2 : m % 2 = 1 <;> simp [h2, hsupp m hm])
    rw [← h1, sum1To_LMinus_odd_reindex_a, h2]
  rw [hL_eq, hev, hodd]

private theorem pow2_gt_self_a (t : Nat) : t < 2 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hp : 1 ≤ 2 ^ t := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega

private theorem LMinus_finite_support_C3_zero_a (a : Nat → Nat)
    (ha0 : a 0 = 0) (hsupp : ∃ N : Nat, ∀ n : Nat, N < n → a n = 0)
    (hfix : ∀ y : Nat, LMinus a y = a y) :
    ∀ m : Nat, a (3 * m) = 0 := by
  intro m
  by_cases hm0 : m = 0
  · subst hm0; simpa using ha0
  · obtain ⟨N, hN⟩ := hsupp
    have hshift : ∀ t : Nat, a (3 * m) = a (2 ^ t * (3 * m)) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [ih]
        have hpos : 1 ≤ 2 ^ t * (3 * m) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
        let y := 2 ^ t * (3 * m)
        have hy_eq : y = (y - 1) + 1 := by omega
        have hL := hfix y
        have hmod3 : y % 3 ≠ 1 := by
          have hy3 : y = 3 * (2 ^ t * m) := by dsimp only [y]; ac_rfl
          rw [hy3]; omega
        have hL_eval : LMinus a y = a (2 * y) := by
          conv => lhs; rw [hy_eq]
          simp only [LMinus]
          rw [← hy_eq, if_neg hmod3, Nat.add_zero]
        rw [hL_eval] at hL
        have h2y : 2 ^ (t + 1) * (3 * m) = 2 * y := by
          dsimp only [y]; rw [Nat.pow_succ]; ac_rfl
        rw [h2y, hL]
    rw [hshift (N + 1)]
    apply hN
    have hlt := pow2_gt_self_a (N + 1)
    have hmul : 2 ^ (N + 1) ≤ 2 ^ (N + 1) * (3 * m) := Nat.le_mul_of_pos_right _ (by omega)
    omega

private theorem mod_mul2_iff (n K r : Nat) (hr : r < K) :
    n % K = r ↔ n % (2 * K) = r ∨ n % (2 * K) = r + K := by
  have hK : 0 < K := by omega
  have hdvd : K ∣ 2 * K := ⟨2, Nat.mul_comm 2 K⟩
  constructor
  · intro h
    have hmod_lt : n % (2 * K) < K * 2 := by
      rw [Nat.mul_comm K 2]; exact Nat.mod_lt n (by omega)
    have hq_lt : (n % (2 * K)) / K < 2 := Nat.div_lt_of_lt_mul hmod_lt
    have hdiv := Nat.div_add_mod (n % (2 * K)) K
    have hmodK : (n % (2 * K)) % K = r := by
      rw [Nat.mod_mod_of_dvd n hdvd, h]
    rw [hmodK] at hdiv
    have hq_le : (n % (2 * K)) / K ≤ 1 := Nat.le_of_lt_succ hq_lt
    cases hq : (n % (2 * K)) / K with
    | zero =>
      left; rw [hq, Nat.mul_zero, Nat.zero_add] at hdiv; exact hdiv.symm
    | succ q' =>
      have hq'0 : q' = 0 := by omega
      subst hq'0
      right; rw [hq, Nat.zero_add, Nat.mul_one, Nat.add_comm K r] at hdiv; exact hdiv.symm
  · rintro (h0 | h1)
    · rw [← Nat.mod_mod_of_dvd n hdvd, h0]
      exact Nat.mod_eq_of_lt hr
    · rw [← Nat.mod_mod_of_dvd n hdvd, h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hr

private theorem mod_mul3_iff (n K r : Nat) (hr : r < K) :
    n % K = r ↔ n % (3 * K) = r ∨ n % (3 * K) = r + K ∨ n % (3 * K) = r + 2 * K := by
  have hK : 0 < K := by omega
  have hdvd : K ∣ 3 * K := ⟨3, Nat.mul_comm 3 K⟩
  constructor
  · intro h
    have hmod_lt : n % (3 * K) < K * 3 := by
      rw [Nat.mul_comm K 3]; exact Nat.mod_lt n (by omega)
    have hq_lt : (n % (3 * K)) / K < 3 := Nat.div_lt_of_lt_mul hmod_lt
    have hdiv := Nat.div_add_mod (n % (3 * K)) K
    have hmodK : (n % (3 * K)) % K = r := by
      rw [Nat.mod_mod_of_dvd n hdvd, h]
    rw [hmodK] at hdiv
    have hq_le : (n % (3 * K)) / K ≤ 2 := Nat.le_of_lt_succ hq_lt
    cases hq : (n % (3 * K)) / K with
    | zero =>
      left; rw [hq, Nat.mul_zero, Nat.zero_add] at hdiv; exact hdiv.symm
    | succ q' =>
      cases q' with
      | zero =>
        right; left; rw [hq, Nat.zero_add, Nat.mul_one, Nat.add_comm K r] at hdiv; exact hdiv.symm
      | succ q'' =>
        have hq''0 : q'' = 0 := by omega
        subst hq''0
        right; right; rw [hq, Nat.zero_add, Nat.mul_comm K 2, Nat.add_comm (2 * K) r] at hdiv; exact hdiv.symm
  · rintro (h0 | h1 | h2)
    · rw [← Nat.mod_mod_of_dvd n hdvd, h0]
      exact Nat.mod_eq_of_lt hr
    · rw [← Nat.mod_mod_of_dvd n hdvd, h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hr
    · rw [← Nat.mod_mod_of_dvd n hdvd, h2, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt hr

private theorem resMass_split2 (r K : Nat) (hr : r < K) (a : Nat → Nat) (N : Nat) :
    resMass r K a N = resMass r (2 * K) a N + resMass (r + K) (2 * K) a N := by
  unfold resMass
  rw [← sum1To_add_a]
  apply sum1To_congr_a
  intro n _ _
  have hiff := mod_mul2_iff n K r hr
  have hK : 0 < K := by omega
  by_cases h0 : n % (2 * K) = r
  · have hm : n % K = r := hiff.mpr (Or.inl h0)
    have hne : n % (2 * K) ≠ r + K := by omega
    rw [if_pos hm, if_pos h0, if_neg hne, Nat.add_zero]
  · by_cases h1 : n % (2 * K) = r + K
    · have hm : n % K = r := hiff.mpr (Or.inr h1)
      rw [if_pos hm, if_neg h0, if_pos h1, Nat.zero_add]
    · have hm : n % K ≠ r := fun hh => by rcases hiff.mp hh with hh'|hh' <;> omega
      rw [if_neg hm, if_neg h0, if_neg h1, Nat.add_zero]

private theorem resMass_split3 (r K : Nat) (hr : r < K) (a : Nat → Nat) (N : Nat) :
    resMass r K a N = resMass r (3 * K) a N + resMass (r + K) (3 * K) a N + resMass (r + 2 * K) (3 * K) a N := by
  unfold resMass
  rw [← sum1To_add_a, ← sum1To_add_a]
  apply sum1To_congr_a
  intro n _ _
  have hiff := mod_mul3_iff n K r hr
  have hK : 0 < K := by omega
  by_cases h0 : n % (3 * K) = r
  · have hm : n % K = r := hiff.mpr (Or.inl h0)
    have h1 : n % (3 * K) ≠ r + K := by omega
    have h2 : n % (3 * K) ≠ r + 2 * K := by omega
    rw [if_pos hm, if_pos h0, if_neg h1, if_neg h2, Nat.add_zero]
  · by_cases h1 : n % (3 * K) = r + K
    · have hm : n % K = r := hiff.mpr (Or.inr (Or.inl h1))
      have h2 : n % (3 * K) ≠ r + 2 * K := by omega
      rw [if_pos hm, if_neg h0, if_pos h1, if_neg h2, Nat.zero_add, Nat.add_zero]
    · by_cases h2 : n % (3 * K) = r + 2 * K
      · have hm : n % K = r := hiff.mpr (Or.inr (Or.inr h2))
        rw [if_pos hm, if_neg h0, if_neg h1, if_pos h2, Nat.zero_add]
      · have hm : n % K ≠ r := fun hh => by rcases hiff.mp hh with hh'|hh'|hh' <;> omega
        rw [if_neg hm, if_neg h0, if_neg h1, if_neg h2, Nat.add_zero]

private theorem resMass_zero_of_C3 (a : Nat → Nat) (N : Nat) (hC3 : ∀ m, a (3 * m) = 0)
    (r M : Nat) (h3M : ∃ Q : Nat, M = 3 * Q) (hr3 : r % 3 = 0) :
    resMass r M a N = 0 := by
  unfold resMass
  obtain ⟨Q, rfl⟩ := h3M
  have hdvd : 3 ∣ 3 * Q := ⟨Q, rfl⟩
  have hz : sum1To (fun n => if n % (3 * Q) = r then a n else 0) N = sum1To (fun _ => 0) N := by
    apply sum1To_congr_a
    intro n _ _
    by_cases hn : n % (3 * Q) = r
    · have hm3 : n % 3 = 0 := by
        rw [← Nat.mod_mod_of_dvd n hdvd, hn, hr3]
      have hm : n = 3 * (n / 3) := by omega
      rw [if_pos hn, hm, hC3 (n / 3)]
    · rw [if_neg hn]
  rw [hz]
  exact sum1To_zero_a N

private theorem resMass_eq_even_add_odd_a (r M : Nat) (a : Nat → Nat) (N : Nat) :
    resMass r M a N = evenResMass r M a N + oddResMass r M a N := by
  unfold resMass evenResMass oddResMass
  rw [← sum1To_add_a]
  apply sum1To_congr_a
  intro y _ _
  by_cases hm : y % M = r <;> by_cases h2 : y % 2 = 0
  · simp [hm, h2]
  · have h1 : y % 2 = 1 := by omega
    simp [hm, h2, h1]
  · simp [hm, h2]
  · simp [hm, h2]

private theorem polyEvalZ_neg_one_eq_a (a : Nat → Nat) (N : Nat) :
    polyEvalZ a N (-1) = (evenMass a N : Int) - (oddMass a N : Int) := by
  unfold polyEvalZ evenMass oddMass
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sum1ToZ, sum1To] at ih ⊢
    rw [int_neg_pow_parity 1 (N + 1)]
    have h1pow : (1 : Int) ^ (N + 1) = 1 := by
      clear ih
      induction (N + 1) with
      | zero => rfl
      | succ k ihk => rw [Int.pow_succ, ihk, Int.one_mul]
    rw [h1pow]
    by_cases hev : (N + 1) % 2 = 0
    · have hn1 : (N + 1) % 2 ≠ 1 := by omega
      rw [if_pos hev, if_pos hev, if_neg hn1]
      omega
    · have hodd : (N + 1) % 2 = 1 := by omega
      rw [if_neg hev, if_neg hev, if_pos hodd]
      omega

private theorem evenMass_eq_res8 (a : Nat → Nat) (N : Nat) :
    evenMass a N = resMass 0 8 a N + resMass 2 8 a N + resMass 4 8 a N + resMass 6 8 a N := by
  unfold evenMass resMass
  rw [← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a]
  apply sum1To_congr_a; intro n _ _
  have h : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
           n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> simp [h, show n % 2 = 0 ↔ (n % 8) % 2 = 0 by omega]

private theorem oddMass_eq_res8 (a : Nat → Nat) (N : Nat) :
    oddMass a N = resMass 1 8 a N + resMass 3 8 a N + resMass 5 8 a N + resMass 7 8 a N := by
  unfold oddMass resMass
  rw [← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a]
  apply sum1To_congr_a; intro n _ _
  have h : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
           n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> simp [h, show n % 2 = 1 ↔ (n % 8) % 2 = 1 by omega]

private theorem evenMass_eq_res12 (a : Nat → Nat) (N : Nat) :
    evenMass a N = resMass 0 12 a N + resMass 2 12 a N + resMass 4 12 a N +
                   resMass 6 12 a N + resMass 8 12 a N + resMass 10 12 a N := by
  unfold evenMass resMass
  rw [← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a]
  apply sum1To_congr_a; intro n _ _
  have h : n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨
           n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨
           n % 12 = 8 ∨ n % 12 = 9 ∨ n % 12 = 10 ∨ n % 12 = 11 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h, show n % 2 = 0 ↔ (n % 12) % 2 = 0 by omega]

private theorem oddMass_eq_res12 (a : Nat → Nat) (N : Nat) :
    oddMass a N = resMass 1 12 a N + resMass 3 12 a N + resMass 5 12 a N +
                  resMass 7 12 a N + resMass 9 12 a N + resMass 11 12 a N := by
  unfold oddMass resMass
  rw [← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a]
  apply sum1To_congr_a; intro n _ _
  have h : n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨
           n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨
           n % 12 = 8 ∨ n % 12 = 9 ∨ n % 12 = 10 ∨ n % 12 = 11 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h, show n % 2 = 1 ↔ (n % 12) % 2 = 1 by omega]

private theorem evenMass_eq_res24 (a : Nat → Nat) (N : Nat) :
    evenMass a N =
      resMass 0 24 a N + resMass 2 24 a N + resMass 4 24 a N + resMass 6 24 a N +
      resMass 8 24 a N + resMass 10 24 a N + resMass 12 24 a N + resMass 14 24 a N +
      resMass 16 24 a N + resMass 18 24 a N + resMass 20 24 a N + resMass 22 24 a N := by
  have h12 := evenMass_eq_res12 a N
  rw [resMass_split2 0 12 (by decide), resMass_split2 2 12 (by decide),
      resMass_split2 4 12 (by decide), resMass_split2 6 12 (by decide),
      resMass_split2 8 12 (by decide), resMass_split2 10 12 (by decide)] at h12
  simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceMul] at h12
  omega

private theorem oddMass_eq_res24 (a : Nat → Nat) (N : Nat) :
    oddMass a N =
      resMass 1 24 a N + resMass 3 24 a N + resMass 5 24 a N + resMass 7 24 a N +
      resMass 9 24 a N + resMass 11 24 a N + resMass 13 24 a N + resMass 15 24 a N +
      resMass 17 24 a N + resMass 19 24 a N + resMass 21 24 a N + resMass 23 24 a N := by
  have h12 := oddMass_eq_res12 a N
  rw [resMass_split2 1 12 (by decide), resMass_split2 3 12 (by decide),
      resMass_split2 5 12 (by decide), resMass_split2 7 12 (by decide),
      resMass_split2 9 12 (by decide), resMass_split2 11 12 (by decide)] at h12
  simp only [Nat.reduceAdd, Nat.reduceMul] at h12
  omega

/-- **`S4-A1.2`**: Mod-8, mod-12, mod-24 bifurcations, full mod-9 shift channels, and exact
    `Φ_8`, `Φ_{12}`, `Φ_{24}` parity formulas for `LPlus` vs `LMinus`. -/
theorem LPlus_vs_LMinus_mod8_mod12_mod24_cyclotomic_bifurcation
    (a : Nat → Nat) (N : Nat) (ha0 : a 0 = 0) (hsupp : ∀ n : Nat, N < n → a n = 0) :
    ((∀ y : Nat, LPlus a y = a y) →
      resMass 4 8 a N = resMass 5 8 a N ∧
      resMass 3 8 a N = resMass 6 8 a N ∧
      resMass 1 12 a N + resMass 7 12 a N = resMass 2 12 a N ∧
      resMass 4 12 a N + resMass 10 12 a N = resMass 8 12 a N ∧
      resMass 5 12 a N = resMass 7 12 a N + resMass 10 12 a N ∧
      resMass 1 24 a N + resMass 13 24 a N = resMass 2 24 a N ∧
      resMass 7 24 a N + resMass 19 24 a N = resMass 14 24 a N ∧
      resMass 4 24 a N + resMass 16 24 a N = resMass 8 24 a N ∧
      resMass 10 24 a N + resMass 22 24 a N = resMass 20 24 a N ∧
      resMass 11 24 a N = resMass 7 24 a N + resMass 22 24 a N ∧
      resMass 1 9 a N = evenResMass 2 9 a N ∧
      resMass 4 9 a N = evenResMass 8 9 a N ∧
      resMass 7 9 a N = evenResMass 5 9 a N ∧
      (let (c0, c1, c2, c3) := phi8Coeffs a N
       polyEvalZ a N (-1) = c0 - c1 + c2 + c3) ∧
      (let (c0, c1, c2, c3) := phi12Coeffs a N
       polyEvalZ a N (-1) = -2 * c0 + c1 - c2 + 2 * c3) ∧
      (let d := phi24Coeffs a N
       polyEvalZ a N (-1) = -2 * d 0 - d 1 + d 2 - 2 * d 3 - d 4 + d 5 + 2 * d 6 - d 7)) ∧
    ((∀ y : Nat, LMinus a y = a y) →
      resMass 2 8 a N = resMass 5 8 a N ∧
      resMass 3 8 a N = resMass 4 8 a N ∧
      resMass 2 12 a N + resMass 8 12 a N = resMass 4 12 a N ∧
      resMass 5 12 a N + resMass 11 12 a N = resMass 10 12 a N ∧
      resMass 7 12 a N = resMass 2 12 a N + resMass 5 12 a N ∧
      resMass 5 24 a N + resMass 17 24 a N = resMass 10 24 a N ∧
      resMass 8 24 a N + resMass 20 24 a N = resMass 16 24 a N ∧
      resMass 11 24 a N + resMass 23 24 a N = resMass 22 24 a N ∧
      resMass 2 9 a N = evenResMass 4 9 a N ∧
      resMass 5 9 a N = evenResMass 1 9 a N ∧
      resMass 8 9 a N = evenResMass 7 9 a N ∧
      (let (c0, c1, c2, c3) := phi8Coeffs a N
       polyEvalZ a N (-1) = c0 - c1 - c2 + c3) ∧
      (let (c0, c1, c2, c3) := phi12Coeffs a N
       polyEvalZ a N (-1) = -2 * c0 - c1 - c2 - 2 * c3) ∧
      (let d := phi24Coeffs a N
       polyEvalZ a N (-1) = -2 * d 0 - d 1 - d 2 - 2 * d 3 - d 4 + d 5 - 2 * d 6 - d 7)) := by
  constructor
  · intro hfix
    have hC3 := LPlus_finite_support_C3_zero a ha0 ⟨N, hsupp⟩ hfix
    have lp_mod_eq : ∀ K r : Nat, r < K →
        resMass r K a N =
          sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % K = r then a x else 0) N +
          sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % K = r then a m else 0) N := by
      intro K r _
      have hm := LPlus_sum1To_master_a a hsupp hfix (fun y => if y % K = r then 1 else 0)
      have hL : sum1To (fun y => (if y % K = r then 1 else 0) * a y) N = resMass r K a N := by
        unfold resMass; apply sum1To_congr_a; intro y _ _; by_cases h : y % K = r <;> simp [h]
      have hR1 : sum1To (fun x => if x % 2 = 0 then (if (x / 2) % K = r then 1 else 0) * a x else 0) N =
          sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % K = r then a x else 0) N := by
        apply sum1To_congr_a; intro x _ _
        by_cases h1 : x % 2 = 0 <;> by_cases h2 : (x / 2) % K = r <;> simp [h1, h2]
      have hR2 : sum1To (fun m => if m % 2 = 1 then (if ((3 * m + 1) / 2) % K = r then 1 else 0) * a m else 0) N =
          sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % K = r then a m else 0) N := by
        apply sum1To_congr_a; intro m _ _
        by_cases h1 : m % 2 = 1 <;> by_cases h2 : ((3 * m + 1) / 2) % K = r <;> simp [h1, h2]
      rw [hL, hR1, hR2] at hm
      exact hm
    -- Mod 8
    have hm8_45 : resMass 4 8 a N = resMass 5 8 a N := by
      have h := lp_mod_eq 4 0 (by decide)
      have hL := resMass_split2 0 4 (by decide) a N
      simp only [Nat.zero_add, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 4 = 0 then a x else 0) N = resMass 0 8 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 4 = 0) ↔ x % 8 = 0 := by omega
        by_cases h0 : x % 8 = 0 <;> simp [h0, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 4 = 0 then a m else 0) N = resMass 5 8 a N := by
        unfold resMass; apply sum1To_congr_a; intro m _ _
        have hiff : (m % 2 = 1 ∧ ((3 * m + 1) / 2) % 4 = 0) ↔ m % 8 = 5 := by omega
        by_cases h5 : m % 8 = 5 <;> simp [h5, hiff]
      rw [hL, hR1, hR2] at h; omega
    have hm8_36 : resMass 3 8 a N = resMass 6 8 a N := by
      have h := lp_mod_eq 4 3 (by decide)
      have hL := resMass_split2 3 4 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 4 = 3 then a x else 0) N = resMass 6 8 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 4 = 3) ↔ x % 8 = 6 := by omega
        by_cases h6 : x % 8 = 6 <;> simp [h6, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 4 = 3 then a m else 0) N = resMass 7 8 a N := by
        unfold resMass; apply sum1To_congr_a; intro m _ _
        have hiff : (m % 2 = 1 ∧ ((3 * m + 1) / 2) % 4 = 3) ↔ m % 8 = 7 := by omega
        by_cases h7 : m % 8 = 7 <;> simp [h7, hiff]
      rw [hL, hR1, hR2] at h; omega
    -- Mod 12
    have hm12_1 : resMass 1 12 a N + resMass 7 12 a N = resMass 2 12 a N := by
      have h := lp_mod_eq 6 1 (by decide)
      have hL := resMass_split2 1 6 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 6 = 1 then a x else 0) N = resMass 2 12 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 6 = 1) ↔ x % 12 = 2 := by omega
        by_cases h2 : x % 12 = 2 <;> simp [h2, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 6 = 1 then a m else 0) N = 0 := by
        have hz : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 6 = 1 then a m else 0) N = sum1To (fun _ => 0) N := by
          apply sum1To_congr_a; intro m _ _
          have hno : ¬ (m % 2 = 1 ∧ ((3 * m + 1) / 2) % 6 = 1) := by omega
          simp [hno]
        rw [hz, sum1To_zero_a]
      rw [hL, hR1, hR2] at h; omega
    have hm12_4 : resMass 4 12 a N + resMass 10 12 a N = resMass 8 12 a N := by
      have h := lp_mod_eq 6 4 (by decide)
      have hL := resMass_split2 4 6 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 6 = 4 then a x else 0) N = resMass 8 12 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 6 = 4) ↔ x % 12 = 8 := by omega
        by_cases h8 : x % 12 = 8 <;> simp [h8, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 6 = 4 then a m else 0) N = 0 := by
        have hz : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 6 = 4 then a m else 0) N = sum1To (fun _ => 0) N := by
          apply sum1To_congr_a; intro m _ _
          have hno : ¬ (m % 2 = 1 ∧ ((3 * m + 1) / 2) % 6 = 4) := by omega
          simp [hno]
        rw [hz, sum1To_zero_a]
      rw [hL, hR1, hR2] at h; omega
    have hm12_5 : resMass 5 12 a N = resMass 7 12 a N + resMass 10 12 a N := by
      have h := lp_mod_eq 6 5 (by decide)
      have hL := resMass_split2 5 6 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hr3_zero := resMass_zero_of_C3 a N hC3 3 12 ⟨4, rfl⟩ (by decide)
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 6 = 5 then a x else 0) N = resMass 10 12 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 6 = 5) ↔ x % 12 = 10 := by omega
        by_cases h10 : x % 12 = 10 <;> simp [h10, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 6 = 5 then a m else 0) N =
          resMass 3 12 a N + resMass 7 12 a N + resMass 11 12 a N := by
        unfold resMass; rw [← sum1To_add_a, ← sum1To_add_a]
        apply sum1To_congr_a; intro m _ _
        have hrem : (m % 2 = 1 ∧ ((3 * m + 1) / 2) % 6 = 5) ↔
            (m % 12 = 3 ∨ m % 12 = 7 ∨ m % 12 = 11) := by omega
        have hm12 : m % 12 = 3 ∨ m % 12 = 7 ∨ m % 12 = 11 ∨
            (m % 12 ≠ 3 ∧ m % 12 ≠ 7 ∧ m % 12 ≠ 11) := by omega
        rcases hm12 with hm|hm|hm|hm
        · simp [hm, hrem.mpr (Or.inl hm)]
        · simp [hm, hrem.mpr (Or.inr (Or.inl hm))]
        · simp [hm, hrem.mpr (Or.inr (Or.inr hm))]
        · have hno : ¬ (m % 2 = 1 ∧ ((3 * m + 1) / 2) % 6 = 5) := fun hh => by
            rcases hrem.mp hh with h'|h'|h' <;> omega
          simp [hm.1, hm.2.1, hm.2.2, hno]
      rw [hL, hR1, hR2, hr3_zero] at h; omega
    -- Mod 24
    have hm24_1 : resMass 1 24 a N + resMass 13 24 a N = resMass 2 24 a N := by
      have h := lp_mod_eq 12 1 (by decide)
      have hL := resMass_split2 1 12 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 12 = 1 then a x else 0) N = resMass 2 24 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 12 = 1) ↔ x % 24 = 2 := by omega
        by_cases hx : x % 24 = 2 <;> simp [hx, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 12 = 1 then a m else 0) N = 0 := by
        have hz : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 12 = 1 then a m else 0) N = sum1To (fun _ => 0) N := by
          apply sum1To_congr_a; intro m _ _
          have hno : ¬ (m % 2 = 1 ∧ ((3 * m + 1) / 2) % 12 = 1) := by omega
          simp [hno]
        rw [hz, sum1To_zero_a]
      rw [hL, hR1, hR2] at h; omega
    have hm24_7 : resMass 7 24 a N + resMass 19 24 a N = resMass 14 24 a N := by
      have h := lp_mod_eq 12 7 (by decide)
      have hL := resMass_split2 7 12 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 12 = 7 then a x else 0) N = resMass 14 24 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 12 = 7) ↔ x % 24 = 14 := by omega
        by_cases hx : x % 24 = 14 <;> simp [hx, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 12 = 7 then a m else 0) N = 0 := by
        have hz : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 12 = 7 then a m else 0) N = sum1To (fun _ => 0) N := by
          apply sum1To_congr_a; intro m _ _
          have hno : ¬ (m % 2 = 1 ∧ ((3 * m + 1) / 2) % 12 = 7) := by omega
          simp [hno]
        rw [hz, sum1To_zero_a]
      rw [hL, hR1, hR2] at h; omega
    have hm24_4 : resMass 4 24 a N + resMass 16 24 a N = resMass 8 24 a N := by
      have h := lp_mod_eq 12 4 (by decide)
      have hL := resMass_split2 4 12 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 12 = 4 then a x else 0) N = resMass 8 24 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 12 = 4) ↔ x % 24 = 8 := by omega
        by_cases hx : x % 24 = 8 <;> simp [hx, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 12 = 4 then a m else 0) N = 0 := by
        have hz : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 12 = 4 then a m else 0) N = sum1To (fun _ => 0) N := by
          apply sum1To_congr_a; intro m _ _
          have hno : ¬ (m % 2 = 1 ∧ ((3 * m + 1) / 2) % 12 = 4) := by omega
          simp [hno]
        rw [hz, sum1To_zero_a]
      rw [hL, hR1, hR2] at h; omega
    have hm24_10 : resMass 10 24 a N + resMass 22 24 a N = resMass 20 24 a N := by
      have h := lp_mod_eq 12 10 (by decide)
      have hL := resMass_split2 10 12 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 12 = 10 then a x else 0) N = resMass 20 24 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 12 = 10) ↔ x % 24 = 20 := by omega
        by_cases hx : x % 24 = 20 <;> simp [hx, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 12 = 10 then a m else 0) N = 0 := by
        have hz : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 12 = 10 then a m else 0) N = sum1To (fun _ => 0) N := by
          apply sum1To_congr_a; intro m _ _
          have hno : ¬ (m % 2 = 1 ∧ ((3 * m + 1) / 2) % 12 = 10) := by omega
          simp [hno]
        rw [hz, sum1To_zero_a]
      rw [hL, hR1, hR2] at h; omega
    have hm24_11 : resMass 11 24 a N = resMass 7 24 a N + resMass 22 24 a N := by
      have h := lp_mod_eq 12 11 (by decide)
      have hL := resMass_split2 11 12 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hr15_zero := resMass_zero_of_C3 a N hC3 15 24 ⟨8, rfl⟩ (by decide)
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 12 = 11 then a x else 0) N = resMass 22 24 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 12 = 11) ↔ x % 24 = 22 := by omega
        by_cases hx : x % 24 = 22 <;> simp [hx, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 12 = 11 then a m else 0) N =
          resMass 7 24 a N + resMass 15 24 a N + resMass 23 24 a N := by
        unfold resMass; rw [← sum1To_add_a, ← sum1To_add_a]
        apply sum1To_congr_a; intro m _ _
        have hrem : (m % 2 = 1 ∧ ((3 * m + 1) / 2) % 12 = 11) ↔
            (m % 24 = 7 ∨ m % 24 = 15 ∨ m % 24 = 23) := by omega
        have hm24 : m % 24 = 7 ∨ m % 24 = 15 ∨ m % 24 = 23 ∨
            (m % 24 ≠ 7 ∧ m % 24 ≠ 15 ∧ m % 24 ≠ 23) := by omega
        rcases hm24 with hm|hm|hm|hm
        · simp [hm, hrem.mpr (Or.inl hm)]
        · simp [hm, hrem.mpr (Or.inr (Or.inl hm))]
        · simp [hm, hrem.mpr (Or.inr (Or.inr hm))]
        · have hno : ¬ (m % 2 = 1 ∧ ((3 * m + 1) / 2) % 12 = 11) := fun hh => by
            rcases hrem.mp hh with h'|h'|h' <;> omega
          simp [hm.1, hm.2.1, hm.2.2, hno]
      rw [hL, hR1, hR2, hr15_zero] at h; omega
    -- Mod 9 channels
    have lp_mod9 : ∀ r t : Nat, r < 9 → (r = 1 ∧ t = 2 ∨ r = 4 ∧ t = 8 ∨ r = 7 ∧ t = 5) →
        resMass r 9 a N = evenResMass t 9 a N := by
      intro r t hr hrt
      have h := lp_mod_eq 9 r hr
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 9 = r then a x else 0) N =
          evenResMass t 9 a N := by
        unfold evenResMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 9 = r) ↔ (x % 2 = 0 ∧ x % 9 = t) := by
          rcases hrt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        by_cases h2 : x % 2 = 0 <;> by_cases h9 : x % 9 = t
        · have h9' : (x / 2) % 9 = r := (hiff.mpr ⟨h2, h9⟩).2
          simp only [h2, h9, h9', and_self, ite_true]
        · have h9' : (x / 2) % 9 ≠ r := fun hh => h9 (hiff.mp ⟨h2, hh⟩).2
          simp only [h2, h9, h9', and_false, ite_false]
        · simp only [h2, false_and, ite_false]
        · simp only [h2, false_and, ite_false]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 9 = r then a m else 0) N = 0 := by
        have hz : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m + 1) / 2) % 9 = r then a m else 0) N = sum1To (fun _ => 0) N := by
          apply sum1To_congr_a; intro m _ _
          have hno : ¬ (m % 2 = 1 ∧ ((3 * m + 1) / 2) % 9 = r) := by
            rcases hrt with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          simp [hno]
        rw [hz, sum1To_zero_a]
      rw [hR1, hR2, Nat.add_zero] at h
      exact h
    have hm9_1 := lp_mod9 1 2 (by decide) (Or.inl ⟨rfl, rfl⟩)
    have hm9_4 := lp_mod9 4 8 (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hm9_7 := lp_mod9 7 5 (by decide) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    -- Phi8, Phi12, Phi24 parity formulas
    have hphi8 : let (c0, c1, c2, c3) := phi8Coeffs a N
        polyEvalZ a N (-1) = c0 - c1 + c2 + c3 := by
      dsimp only [phi8Coeffs]
      rw [polyEvalZ_neg_one_eq_a, evenMass_eq_res8, oddMass_eq_res8]
      omega
    have hphi12 : let (c0, c1, c2, c3) := phi12Coeffs a N
        polyEvalZ a N (-1) = -2 * c0 + c1 - c2 + 2 * c3 := by
      dsimp only [phi12Coeffs]
      rw [polyEvalZ_neg_one_eq_a, evenMass_eq_res12, oddMass_eq_res12]
      have z0 := resMass_zero_of_C3 a N hC3 0 12 ⟨4, rfl⟩ (by decide)
      have z3 := resMass_zero_of_C3 a N hC3 3 12 ⟨4, rfl⟩ (by decide)
      have z6 := resMass_zero_of_C3 a N hC3 6 12 ⟨4, rfl⟩ (by decide)
      have z9 := resMass_zero_of_C3 a N hC3 9 12 ⟨4, rfl⟩ (by decide)
      omega
    have hphi24 : let d := phi24Coeffs a N
        polyEvalZ a N (-1) = -2 * d 0 - d 1 + d 2 - 2 * d 3 - d 4 + d 5 + 2 * d 6 - d 7 := by
      dsimp only [phi24Coeffs]
      rw [polyEvalZ_neg_one_eq_a, evenMass_eq_res24, oddMass_eq_res24]
      have z0 := resMass_zero_of_C3 a N hC3 0 24 ⟨8, rfl⟩ (by decide)
      have z3 := resMass_zero_of_C3 a N hC3 3 24 ⟨8, rfl⟩ (by decide)
      have z6 := resMass_zero_of_C3 a N hC3 6 24 ⟨8, rfl⟩ (by decide)
      have z9 := resMass_zero_of_C3 a N hC3 9 24 ⟨8, rfl⟩ (by decide)
      have z12 := resMass_zero_of_C3 a N hC3 12 24 ⟨8, rfl⟩ (by decide)
      have z15 := resMass_zero_of_C3 a N hC3 15 24 ⟨8, rfl⟩ (by decide)
      have z18 := resMass_zero_of_C3 a N hC3 18 24 ⟨8, rfl⟩ (by decide)
      have z21 := resMass_zero_of_C3 a N hC3 21 24 ⟨8, rfl⟩ (by decide)
      have hs4 := resMass_split3 4 8 (by decide) a N
      have hs5 := resMass_split3 5 8 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hs4 hs5
      omega
    exact ⟨hm8_45, hm8_36, hm12_1, hm12_4, hm12_5,
           hm24_1, hm24_7, hm24_4, hm24_10, hm24_11,
           hm9_1, hm9_4, hm9_7, hphi8, hphi12, hphi24⟩
  · intro hfix
    have hC3 := LMinus_finite_support_C3_zero_a a ha0 ⟨N, hsupp⟩ hfix
    have lm_mod_eq : ∀ K r : Nat, r < K →
        resMass r K a N =
          sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % K = r then a x else 0) N +
          sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % K = r then a m else 0) N := by
      intro K r _
      have hm := LMinus_sum1To_master_a a hsupp hfix (fun y => if y % K = r then 1 else 0)
      have hL : sum1To (fun y => (if y % K = r then 1 else 0) * a y) N = resMass r K a N := by
        unfold resMass; apply sum1To_congr_a; intro y _ _; by_cases h : y % K = r <;> simp [h]
      have hR1 : sum1To (fun x => if x % 2 = 0 then (if (x / 2) % K = r then 1 else 0) * a x else 0) N =
          sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % K = r then a x else 0) N := by
        apply sum1To_congr_a; intro x _ _
        by_cases h1 : x % 2 = 0 <;> by_cases h2 : (x / 2) % K = r <;> simp [h1, h2]
      have hR2 : sum1To (fun m => if m % 2 = 1 then (if ((3 * m - 1) / 2) % K = r then 1 else 0) * a m else 0) N =
          sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % K = r then a m else 0) N := by
        apply sum1To_congr_a; intro m _ _
        by_cases h1 : m % 2 = 1 <;> by_cases h2 : ((3 * m - 1) / 2) % K = r <;> simp [h1, h2]
      rw [hL, hR1, hR2] at hm
      exact hm
    -- Mod 8
    have hm8_25 : resMass 2 8 a N = resMass 5 8 a N := by
      have h := lm_mod_eq 4 1 (by decide)
      have hL := resMass_split2 1 4 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 4 = 1 then a x else 0) N = resMass 2 8 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 4 = 1) ↔ x % 8 = 2 := by omega
        by_cases hx : x % 8 = 2 <;> simp [hx, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 4 = 1 then a m else 0) N = resMass 1 8 a N := by
        unfold resMass; apply sum1To_congr_a; intro m hm1 _
        have hiff : (m % 2 = 1 ∧ ((3 * m - 1) / 2) % 4 = 1) ↔ m % 8 = 1 := by omega
        by_cases hm : m % 8 = 1 <;> simp [hm, hiff]
      rw [hL, hR1, hR2] at h; omega
    have hm8_34 : resMass 3 8 a N = resMass 4 8 a N := by
      have h := lm_mod_eq 4 0 (by decide)
      have hL := resMass_split2 0 4 (by decide) a N
      simp only [Nat.zero_add, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 4 = 0 then a x else 0) N = resMass 0 8 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 4 = 0) ↔ x % 8 = 0 := by omega
        by_cases hx : x % 8 = 0 <;> simp [hx, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 4 = 0 then a m else 0) N = resMass 3 8 a N := by
        unfold resMass; apply sum1To_congr_a; intro m hm1 _
        have hiff : (m % 2 = 1 ∧ ((3 * m - 1) / 2) % 4 = 0) ↔ m % 8 = 3 := by omega
        by_cases hm : m % 8 = 3 <;> simp [hm, hiff]
      rw [hL, hR1, hR2] at h; omega
    -- Mod 12
    have hm12_2 : resMass 2 12 a N + resMass 8 12 a N = resMass 4 12 a N := by
      have h := lm_mod_eq 6 2 (by decide)
      have hL := resMass_split2 2 6 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 6 = 2 then a x else 0) N = resMass 4 12 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 6 = 2) ↔ x % 12 = 4 := by omega
        by_cases hx : x % 12 = 4 <;> simp [hx, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 6 = 2 then a m else 0) N = 0 := by
        have hz : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 6 = 2 then a m else 0) N = sum1To (fun _ => 0) N := by
          apply sum1To_congr_a; intro m hm1 _
          have hno : ¬ (m % 2 = 1 ∧ ((3 * m - 1) / 2) % 6 = 2) := by omega
          simp [hno]
        rw [hz, sum1To_zero_a]
      rw [hL, hR1, hR2] at h; omega
    have hm12_5 : resMass 5 12 a N + resMass 11 12 a N = resMass 10 12 a N := by
      have h := lm_mod_eq 6 5 (by decide)
      have hL := resMass_split2 5 6 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 6 = 5 then a x else 0) N = resMass 10 12 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 6 = 5) ↔ x % 12 = 10 := by omega
        by_cases hx : x % 12 = 10 <;> simp [hx, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 6 = 5 then a m else 0) N = 0 := by
        have hz : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 6 = 5 then a m else 0) N = sum1To (fun _ => 0) N := by
          apply sum1To_congr_a; intro m hm1 _
          have hno : ¬ (m % 2 = 1 ∧ ((3 * m - 1) / 2) % 6 = 5) := by omega
          simp [hno]
        rw [hz, sum1To_zero_a]
      rw [hL, hR1, hR2] at h; omega
    have hm12_7 : resMass 7 12 a N = resMass 2 12 a N + resMass 5 12 a N := by
      have h := lm_mod_eq 6 1 (by decide)
      have hL := resMass_split2 1 6 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hr9_zero := resMass_zero_of_C3 a N hC3 9 12 ⟨4, rfl⟩ (by decide)
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 6 = 1 then a x else 0) N = resMass 2 12 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 6 = 1) ↔ x % 12 = 2 := by omega
        by_cases hx : x % 12 = 2 <;> simp [hx, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 6 = 1 then a m else 0) N =
          resMass 1 12 a N + resMass 5 12 a N + resMass 9 12 a N := by
        unfold resMass; rw [← sum1To_add_a, ← sum1To_add_a]
        apply sum1To_congr_a; intro m hm1 _
        have hrem : (m % 2 = 1 ∧ ((3 * m - 1) / 2) % 6 = 1) ↔
            (m % 12 = 1 ∨ m % 12 = 5 ∨ m % 12 = 9) := by omega
        have hm12 : m % 12 = 1 ∨ m % 12 = 5 ∨ m % 12 = 9 ∨
            (m % 12 ≠ 1 ∧ m % 12 ≠ 5 ∧ m % 12 ≠ 9) := by omega
        rcases hm12 with hm|hm|hm|hm
        · simp [hm, hrem.mpr (Or.inl hm)]
        · simp [hm, hrem.mpr (Or.inr (Or.inl hm))]
        · simp [hm, hrem.mpr (Or.inr (Or.inr hm))]
        · have hno : ¬ (m % 2 = 1 ∧ ((3 * m - 1) / 2) % 6 = 1) := fun hh => by
            rcases hrem.mp hh with h'|h'|h' <;> omega
          simp [hm.1, hm.2.1, hm.2.2, hno]
      rw [hL, hR1, hR2, hr9_zero] at h; omega
    -- Mod 24
    have hm24_2 : resMass 2 24 a N + resMass 14 24 a N = resMass 4 24 a N := by
      have h := lm_mod_eq 12 2 (by decide)
      have hL := resMass_split2 2 12 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 12 = 2 then a x else 0) N = resMass 4 24 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 12 = 2) ↔ x % 24 = 4 := by omega
        by_cases hx : x % 24 = 4 <;> simp [hx, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 12 = 2 then a m else 0) N = 0 := by
        have hz : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 12 = 2 then a m else 0) N = sum1To (fun _ => 0) N := by
          apply sum1To_congr_a; intro m hm1 _
          have hno : ¬ (m % 2 = 1 ∧ ((3 * m - 1) / 2) % 12 = 2) := by omega
          simp [hno]
        rw [hz, sum1To_zero_a]
      rw [hL, hR1, hR2] at h; omega
    have hm24_5 : resMass 5 24 a N + resMass 17 24 a N = resMass 10 24 a N := by
      have h := lm_mod_eq 12 5 (by decide)
      have hL := resMass_split2 5 12 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 12 = 5 then a x else 0) N = resMass 10 24 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 12 = 5) ↔ x % 24 = 10 := by omega
        by_cases hx : x % 24 = 10 <;> simp [hx, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 12 = 5 then a m else 0) N = 0 := by
        have hz : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 12 = 5 then a m else 0) N = sum1To (fun _ => 0) N := by
          apply sum1To_congr_a; intro m hm1 _
          have hno : ¬ (m % 2 = 1 ∧ ((3 * m - 1) / 2) % 12 = 5) := by omega
          simp [hno]
        rw [hz, sum1To_zero_a]
      rw [hL, hR1, hR2] at h; omega
    have hm24_8 : resMass 8 24 a N + resMass 20 24 a N = resMass 16 24 a N := by
      have h := lm_mod_eq 12 8 (by decide)
      have hL := resMass_split2 8 12 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 12 = 8 then a x else 0) N = resMass 16 24 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 12 = 8) ↔ x % 24 = 16 := by omega
        by_cases hx : x % 24 = 16 <;> simp [hx, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 12 = 8 then a m else 0) N = 0 := by
        have hz : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 12 = 8 then a m else 0) N = sum1To (fun _ => 0) N := by
          apply sum1To_congr_a; intro m hm1 _
          have hno : ¬ (m % 2 = 1 ∧ ((3 * m - 1) / 2) % 12 = 8) := by omega
          simp [hno]
        rw [hz, sum1To_zero_a]
      rw [hL, hR1, hR2] at h; omega
    have hm24_11 : resMass 11 24 a N + resMass 23 24 a N = resMass 22 24 a N := by
      have h := lm_mod_eq 12 11 (by decide)
      have hL := resMass_split2 11 12 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 12 = 11 then a x else 0) N = resMass 22 24 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 12 = 11) ↔ x % 24 = 22 := by omega
        by_cases hx : x % 24 = 22 <;> simp [hx, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 12 = 11 then a m else 0) N = 0 := by
        have hz : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 12 = 11 then a m else 0) N = sum1To (fun _ => 0) N := by
          apply sum1To_congr_a; intro m hm1 _
          have hno : ¬ (m % 2 = 1 ∧ ((3 * m - 1) / 2) % 12 = 11) := by omega
          simp [hno]
        rw [hz, sum1To_zero_a]
      rw [hL, hR1, hR2] at h; omega
    have hm24_13 : resMass 13 24 a N = resMass 2 24 a N + resMass 17 24 a N := by
      have h := lm_mod_eq 12 1 (by decide)
      have hL := resMass_split2 1 12 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hL
      have hr9_zero := resMass_zero_of_C3 a N hC3 9 24 ⟨8, rfl⟩ (by decide)
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 12 = 1 then a x else 0) N = resMass 2 24 a N := by
        unfold resMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 12 = 1) ↔ x % 24 = 2 := by omega
        by_cases hx : x % 24 = 2 <;> simp [hx, hiff]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 12 = 1 then a m else 0) N =
          resMass 1 24 a N + resMass 9 24 a N + resMass 17 24 a N := by
        unfold resMass; rw [← sum1To_add_a, ← sum1To_add_a]
        apply sum1To_congr_a; intro m hm1 _
        have hrem : (m % 2 = 1 ∧ ((3 * m - 1) / 2) % 12 = 1) ↔
            (m % 24 = 1 ∨ m % 24 = 9 ∨ m % 24 = 17) := by omega
        have hm24 : m % 24 = 1 ∨ m % 24 = 9 ∨ m % 24 = 17 ∨
            (m % 24 ≠ 1 ∧ m % 24 ≠ 9 ∧ m % 24 ≠ 17) := by omega
        rcases hm24 with hm|hm|hm|hm
        · simp [hm, hrem.mpr (Or.inl hm)]
        · simp [hm, hrem.mpr (Or.inr (Or.inl hm))]
        · simp [hm, hrem.mpr (Or.inr (Or.inr hm))]
        · have hno : ¬ (m % 2 = 1 ∧ ((3 * m - 1) / 2) % 12 = 1) := fun hh => by
            rcases hrem.mp hh with h'|h'|h' <;> omega
          simp [hm.1, hm.2.1, hm.2.2, hno]
      rw [hL, hR1, hR2, hr9_zero] at h; omega
    -- Mod 9 channels
    have lm_mod9 : ∀ r t : Nat, r < 9 → (r = 2 ∧ t = 4 ∨ r = 5 ∧ t = 1 ∨ r = 8 ∧ t = 7) →
        resMass r 9 a N = evenResMass t 9 a N := by
      intro r t hr hrt
      have h := lm_mod_eq 9 r hr
      have hR1 : sum1To (fun x => if x % 2 = 0 ∧ (x / 2) % 9 = r then a x else 0) N =
          evenResMass t 9 a N := by
        unfold evenResMass; apply sum1To_congr_a; intro x _ _
        have hiff : (x % 2 = 0 ∧ (x / 2) % 9 = r) ↔ (x % 2 = 0 ∧ x % 9 = t) := by
          rcases hrt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        by_cases h2 : x % 2 = 0 <;> by_cases h9 : x % 9 = t
        · have h9' : (x / 2) % 9 = r := (hiff.mpr ⟨h2, h9⟩).2
          simp only [h2, h9, h9', and_self, ite_true]
        · have h9' : (x / 2) % 9 ≠ r := fun hh => h9 (hiff.mp ⟨h2, hh⟩).2
          simp only [h2, h9, h9', and_false, ite_false]
        · simp only [h2, false_and, ite_false]
        · simp only [h2, false_and, ite_false]
      have hR2 : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 9 = r then a m else 0) N = 0 := by
        have hz : sum1To (fun m => if m % 2 = 1 ∧ ((3 * m - 1) / 2) % 9 = r then a m else 0) N = sum1To (fun _ => 0) N := by
          apply sum1To_congr_a; intro m hm1 _
          have hno : ¬ (m % 2 = 1 ∧ ((3 * m - 1) / 2) % 9 = r) := by
            rcases hrt with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          simp [hno]
        rw [hz, sum1To_zero_a]
      rw [hR1, hR2, Nat.add_zero] at h
      exact h
    have hm9_2 := lm_mod9 2 4 (by decide) (Or.inl ⟨rfl, rfl⟩)
    have hm9_5 := lm_mod9 5 1 (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hm9_8 := lm_mod9 8 7 (by decide) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    -- Phi8, Phi12, Phi24 parity formulas
    have hphi8 : let (c0, c1, c2, c3) := phi8Coeffs a N
        polyEvalZ a N (-1) = c0 - c1 - c2 + c3 := by
      dsimp only [phi8Coeffs]
      rw [polyEvalZ_neg_one_eq_a, evenMass_eq_res8, oddMass_eq_res8]
      omega
    have hphi12 : let (c0, c1, c2, c3) := phi12Coeffs a N
        polyEvalZ a N (-1) = -2 * c0 - c1 - c2 - 2 * c3 := by
      dsimp only [phi12Coeffs]
      rw [polyEvalZ_neg_one_eq_a, evenMass_eq_res12, oddMass_eq_res12]
      have z0 := resMass_zero_of_C3 a N hC3 0 12 ⟨4, rfl⟩ (by decide)
      have z3 := resMass_zero_of_C3 a N hC3 3 12 ⟨4, rfl⟩ (by decide)
      have z6 := resMass_zero_of_C3 a N hC3 6 12 ⟨4, rfl⟩ (by decide)
      have z9 := resMass_zero_of_C3 a N hC3 9 12 ⟨4, rfl⟩ (by decide)
      omega
    have hphi24 : let d := phi24Coeffs a N
        polyEvalZ a N (-1) = -2 * d 0 - d 1 - d 2 - 2 * d 3 - d 4 + d 5 - 2 * d 6 - d 7 := by
      dsimp only [phi24Coeffs]
      rw [polyEvalZ_neg_one_eq_a, evenMass_eq_res24, oddMass_eq_res24]
      have z0 := resMass_zero_of_C3 a N hC3 0 24 ⟨8, rfl⟩ (by decide)
      have z3 := resMass_zero_of_C3 a N hC3 3 24 ⟨8, rfl⟩ (by decide)
      have z6 := resMass_zero_of_C3 a N hC3 6 24 ⟨8, rfl⟩ (by decide)
      have z9 := resMass_zero_of_C3 a N hC3 9 24 ⟨8, rfl⟩ (by decide)
      have z12 := resMass_zero_of_C3 a N hC3 12 24 ⟨8, rfl⟩ (by decide)
      have z15 := resMass_zero_of_C3 a N hC3 15 24 ⟨8, rfl⟩ (by decide)
      have z18 := resMass_zero_of_C3 a N hC3 18 24 ⟨8, rfl⟩ (by decide)
      have z21 := resMass_zero_of_C3 a N hC3 21 24 ⟨8, rfl⟩ (by decide)
      have hs2 := resMass_split3 2 8 (by decide) a N
      have hs5 := resMass_split3 5 8 (by decide) a N
      have hs3 := resMass_split3 3 8 (by decide) a N
      have hs4 := resMass_split3 4 8 (by decide) a N
      simp only [Nat.reduceAdd, Nat.reduceMul] at hs2 hs5 hs3 hs4
      omega
    exact ⟨hm8_25, hm8_34, hm12_2, hm12_5, hm12_7,
           hm24_5, hm24_8, hm24_11,
           hm9_2, hm9_5, hm9_8, hphi8, hphi12, hphi24⟩

/-! ### `S4-A1.3`: Strict Negativity `P(-1) < 0`, Universal Cyclotomic Non-Divisibility & Cycle Support -/

private def prod1To (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | N + 1 => prod1To f N * f (N + 1)

private def countBool (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | N + 1 => countBool s N + if s (N + 1) then 1 else 0

private def supportProd (s : Nat → Bool) (g : Nat → Nat) (N : Nat) : Nat :=
  prod1To (fun x => if s x then g x else 1) N

private theorem prod1To_congr {f g : Nat → Nat} (N : Nat)
    (hfg : ∀ n : Nat, 1 ≤ n → n ≤ N → f n = g n) :
    prod1To f N = prod1To g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [prod1To]
    rw [ih (fun n hn1 hn2 => hfg n hn1 (by omega)), hfg (N + 1) (by omega) (by omega)]

private theorem prod1To_pos {f : Nat → Nat} (N : Nat) (hf : ∀ n : Nat, 1 ≤ n → n ≤ N → 1 ≤ f n) :
    1 ≤ prod1To f N := by
  induction N with
  | zero => simp [prod1To]
  | succ N ih =>
    simp only [prod1To]
    exact Nat.mul_pos (ih (fun n h1 h2 => hf n h1 (by omega))) (hf (N + 1) (by omega) (by omega))

private theorem prod1To_mul {f g : Nat → Nat} (N : Nat) :
    prod1To (fun n => f n * g n) N = prod1To f N * prod1To g N := by
  induction N with
  | zero => simp [prod1To]
  | succ N ih =>
    simp only [prod1To, ih]
    ac_rfl

private theorem prod1To_le_of_pointwise {f g : Nat → Nat} (N : Nat)
    (hle : ∀ n : Nat, 1 ≤ n → n ≤ N → f n ≤ g n) :
    prod1To f N ≤ prod1To g N := by
  induction N with
  | zero => exact Nat.le_refl 1
  | succ N ih =>
    simp only [prod1To]
    exact Nat.mul_le_mul (ih (fun n h1 h2 => hle n h1 (by omega))) (hle (N + 1) (by omega) (by omega))

private theorem prod1To_lt_of_pointwise {f g : Nat → Nat} (N k : Nat)
    (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hfpos : ∀ n : Nat, 1 ≤ n → n ≤ N → 1 ≤ f n)
    (hle : ∀ n : Nat, 1 ≤ n → n ≤ N → f n ≤ g n)
    (hlt : f k < g k) :
    prod1To f N < prod1To g N := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [prod1To]
    rcases Nat.eq_or_lt_of_le hkN with heq | hklt
    · subst heq
      have hle_N := prod1To_le_of_pointwise N (fun n h1 h2 => hle n h1 (by omega))
      have hpos_N := prod1To_pos N (fun n h1 h2 => hfpos n h1 (by omega))
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt hpos_N)
        (Nat.mul_le_mul_right (g (N + 1)) hle_N)
    · have ih' := ih (by omega) (fun n h1 h2 => hfpos n h1 (by omega))
        (fun n h1 h2 => hle n h1 (by omega))
      have hlast : f (N + 1) ≤ g (N + 1) := hle (N + 1) (by omega) (by omega)
      have hpos : 1 ≤ f (N + 1) := hfpos (N + 1) (by omega) (by omega)
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih' hpos)
        (Nat.mul_le_mul_left (prod1To g N) hlast)

private theorem supportProd_erase (s : Nat → Bool) (g : Nat → Nat) (N x₀ : Nat)
    (hx1 : 1 ≤ x₀) (hxN : x₀ ≤ N) (hs : s x₀ = true) :
    supportProd s g N = g x₀ * supportProd (fun x => if x = x₀ then false else s x) g N := by
  unfold supportProd
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [prod1To]
    by_cases heq : N + 1 = x₀
    · subst heq
      have hf : (if (if N + 1 = N + 1 then false else s (N + 1)) = true then g (N + 1) else 1) = 1 := by
        simp
      have hcongr : prod1To (fun x => if s x then g x else 1) N =
          prod1To (fun x => if (if x = N + 1 then false else s x) = true then g x else 1) N := by
        apply prod1To_congr
        intro x _ hxN'
        simp [show x ≠ N + 1 by omega]
      rw [if_pos hs, hf, hcongr, Nat.mul_one, Nat.mul_comm]
    · have hle : x₀ ≤ N := by omega
      have h1 := ih hle
      have hf : (if (if N + 1 = x₀ then false else s (N + 1)) = true then g (N + 1) else 1) =
          (if s (N + 1) = true then g (N + 1) else 1) := by
        simp [heq]
      rw [h1, hf]
      ac_rfl

private theorem countBool_zero_all_false (s : Nat → Bool) (N : Nat) (hz : countBool s N = 0) :
    ∀ x : Nat, 1 ≤ x → x ≤ N → s x = false := by
  induction N with
  | zero => intro x h1 h2; omega
  | succ N ih =>
    simp only [countBool] at hz
    intro x hx1 hxN
    by_cases heq : x = N + 1
    · subst heq
      by_cases hs : s (N + 1) = true
      · rw [if_pos hs] at hz; omega
      · cases h : s (N + 1) <;> simp_all
    · have hN0 : countBool s N = 0 := by omega
      exact ih hN0 x hx1 (by omega)

private theorem countBool_pos_exists (s : Nat → Bool) (N : Nat) (hp : 0 < countBool s N) :
    ∃ x : Nat, 1 ≤ x ∧ x ≤ N ∧ s x = true := by
  induction N with
  | zero => simp [countBool] at hp
  | succ N ih =>
    simp only [countBool] at hp
    by_cases hs : s (N + 1) = true
    · exact ⟨N + 1, by omega, by omega, hs⟩
    · rw [if_neg hs, Nat.add_zero] at hp
      obtain ⟨x, h1, h2, hx⟩ := ih hp
      exact ⟨x, h1, by omega, hx⟩

private theorem countBool_congr (s₁ s₂ : Nat → Bool) (N : Nat)
    (h : ∀ x : Nat, 1 ≤ x → x ≤ N → s₁ x = s₂ x) :
    countBool s₁ N = countBool s₂ N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [countBool, ih (fun x h1 h2 => h x h1 (by omega)), h (N + 1) (by omega) (by omega)]

private theorem countBool_erase_gen (s : Nat → Bool) (x₀ M : Nat)
    (hs : s x₀ = true) (hx1 : 1 ≤ x₀) (hxM : x₀ ≤ M) :
    countBool (fun x => if x = x₀ then false else s x) M + 1 = countBool s M := by
  induction M with
  | zero => omega
  | succ M ih =>
    simp only [countBool]
    by_cases heq : M + 1 = x₀
    · subst heq
      have hcongr : countBool (fun x => if x = M + 1 then false else s x) M = countBool s M :=
        countBool_congr _ _ M (fun x _ hxM' => if_neg (by omega))
      have hf : (if (if M + 1 = M + 1 then false else s (M + 1)) = true then 1 else 0) = 0 := by
        simp
      rw [hf, hcongr, if_pos hs]
    · have hf : (if (if M + 1 = x₀ then false else s (M + 1)) = true then 1 else 0) =
          (if s (M + 1) = true then 1 else 0) := by
        simp [heq]
      rw [hf]
      have := ih (by omega)
      omega

private theorem supportProd_bij (f : Nat → Nat) (N : Nat) :
    ∀ k : Nat, ∀ s₁ s₂ : Nat → Bool,
      countBool s₁ N = k →
      (∀ x, 1 ≤ x → x ≤ N → s₁ x = true → 1 ≤ f x ∧ f x ≤ N ∧ s₂ (f x) = true) →
      (∀ x₁ x₂, 1 ≤ x₁ → x₁ ≤ N → 1 ≤ x₂ → x₂ ≤ N → s₁ x₁ = true → s₁ x₂ = true → f x₁ = f x₂ → x₁ = x₂) →
      (∀ y, 1 ≤ y → y ≤ N → s₂ y = true → ∃ x, 1 ≤ x ∧ x ≤ N ∧ s₁ x = true ∧ f x = y) →
      supportProd s₁ f N = supportProd s₂ id N := by
  intro k
  induction k with
  | zero =>
    intro s₁ s₂ hk hmap _ hsurj
    have hs1 : ∀ x, 1 ≤ x → x ≤ N → s₁ x = false := countBool_zero_all_false s₁ N hk
    have hs2 : ∀ y, 1 ≤ y → y ≤ N → s₂ y = false := by
      intro y hy1 hyN
      by_cases hy : s₂ y = true
      · obtain ⟨x, hx1, hxN, hx, _⟩ := hsurj y hy1 hyN hy
        have := hs1 x hx1 hxN
        simp [hx] at this
      · cases h : s₂ y <;> simp_all
    unfold supportProd
    have h1 : prod1To (fun x => if s₁ x = true then f x else 1) N = prod1To (fun _ => 1) N :=
      prod1To_congr N (fun x h1 h2 => by rw [hs1 x h1 h2]; rfl)
    have h2 : prod1To (fun y => if s₂ y = true then id y else 1) N = prod1To (fun _ => 1) N :=
      prod1To_congr N (fun y h1 h2 => by rw [hs2 y h1 h2]; rfl)
    rw [h1, h2]
  | succ k ih =>
    intro s₁ s₂ hk hmap hinj hsurj
    obtain ⟨x₀, hx1, hxN, hsx₀⟩ := countBool_pos_exists s₁ N (by omega)
    obtain ⟨hy1, hyN, hsy₀⟩ := hmap x₀ hx1 hxN hsx₀
    let y₀ := f x₀
    let s₁' : Nat → Bool := fun x => if x = x₀ then false else s₁ x
    let s₂' : Nat → Bool := fun y => if y = y₀ then false else s₂ y
    have hcnt : countBool s₁' N = k := by
      have h := countBool_erase_gen s₁ x₀ N hsx₀ hx1 hxN
      dsimp only [s₁']
      omega
    have he1 := supportProd_erase s₁ f N x₀ hx1 hxN hsx₀
    have he2 := supportProd_erase s₂ id N y₀ hy1 hyN hsy₀
    have hih := ih s₁' s₂' hcnt
      (fun x h1 h2 hsx => by
        dsimp only [s₁', s₂'] at hsx ⊢
        by_cases heq : x = x₀
        · simp [heq] at hsx
        · rw [if_neg heq] at hsx
          obtain ⟨hfx1, hfxN, hfx2⟩ := hmap x h1 h2 hsx
          have hne : f x ≠ y₀ := fun h => heq (hinj x x₀ h1 h2 hx1 hxN hsx hsx₀ h)
          exact ⟨hfx1, hfxN, by rw [if_neg hne]; exact hfx2⟩)
      (fun x₁ x₂ h1 h2 h3 h4 hs1 hs2 hfeq => by
        dsimp only [s₁'] at hs1 hs2
        by_cases e1 : x₁ = x₀ <;> by_cases e2 : x₂ = x₀
        · simp [e1] at hs1
        · simp [e1] at hs1
        · simp [e2] at hs2
        · rw [if_neg e1] at hs1; rw [if_neg e2] at hs2
          exact hinj x₁ x₂ h1 h2 h3 h4 hs1 hs2 hfeq)
      (fun y hy1' hyN' hsy => by
        dsimp only [s₁', s₂'] at hsy ⊢
        by_cases heq : y = y₀
        · simp [heq] at hsy
        · rw [if_neg heq] at hsy
          obtain ⟨x, hx1', hxN', hsx, hfx⟩ := hsurj y hy1' hyN' hsy
          have hnex : x ≠ x₀ := fun h => heq (by rw [← hfx, h])
          exact ⟨x, hx1', hxN', by rw [if_neg hnex]; exact hsx, hfx⟩)
    rw [he1, he2]
    change f x₀ * supportProd s₁' f N = id y₀ * supportProd s₂' id N
    rw [hih]
    rfl

private theorem prod1To_pow2_mask (s : Nat → Bool) (N : Nat) :
    prod1To (fun x => if s x then 2 else 1) N = 2 ^ countBool s N := by
  induction N with
  | zero => simp [prod1To, countBool]
  | succ N ih =>
    simp only [prod1To, countBool, ih]
    by_cases hs : s (N + 1) = true
    · simp [hs, Nat.pow_succ]
    · have hns : ¬ (s (N + 1) = true) := hs
      simp [hns]

private theorem countBool_eq_sum1To (s : Nat → Bool) (N : Nat) :
    countBool s N = sum1To (fun x => if s x then 1 else 0) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [countBool, sum1To, ih]

private theorem min_pos_witness_idem_a (a : Nat → Nat)
    (hidem : ∀ n : Nat, a n = 0 ∨ a n = 1) :
    ∀ n₀ : Nat, 1 ≤ n₀ → a n₀ = 1 →
      ∃ xmin : Nat, 1 ≤ xmin ∧ a xmin = 1 ∧ (∀ j : Nat, 1 ≤ j → j < xmin → a j = 0) := by
  intro n₀
  induction n₀ using Nat.strongRecOn with
  | _ n₀ ih =>
    intro hn₀ ha_n₀
    by_cases hmin : ∀ j : Nat, 1 ≤ j → j < n₀ → a j = 0
    · exact ⟨n₀, hn₀, ha_n₀, hmin⟩
    · have hex : ∃ j : Nat, 1 ≤ j ∧ j < n₀ ∧ a j = 1 := by
        apply Classical.byContradiction
        intro hno
        apply hmin
        intro j hj1 hj2
        rcases hidem j with h0 | h1
        · exact h0
        · exfalso; exact hno ⟨j, hj1, hj2, h1⟩
      rcases hex with ⟨j, hj1, hj2, hj_eq⟩
      exact ih j hj2 hj1 hj_eq

private theorem LPlus_forward_idem_a (a : Nat → Nat)
    (hidem : ∀ n : Nat, a n = 0 ∨ a n = 1)
    (hfix : ∀ y : Nat, LPlus a y = a y) :
    ∀ x : Nat, 1 ≤ x → a x = 1 → a (T x) = 1 := by
  intro x hx hax
  have hTx_pos : 1 ≤ T x := T_pos hx
  have hL := hfix (T x)
  have hTx_eq : T x = (T x - 1) + 1 := by omega
  have hge1 : 1 ≤ LPlus a (T x) := by
    by_cases hev : x % 2 = 0
    · have hTx_val : T x = x / 2 := by unfold T; simp [hev]
      have h2T : 2 * T x = x := by omega
      conv => rhs; rw [hTx_eq]
      simp only [LPlus]
      rw [← hTx_eq, h2T, hax]; omega
    · let m := x / 2
      have hTx_val : T x = 3 * m + 2 := by unfold T; simp [hev]; omega
      have hmod3 : T x % 3 = 2 := by omega
      have hdiv3 : 2 * (T x / 3) + 1 = x := by omega
      conv => rhs; rw [hTx_eq]
      simp only [LPlus]
      rw [← hTx_eq, if_pos hmod3, hdiv3, hax]; omega
  rcases hidem (T x) with h0 | h1
  · omega
  · exact h1

private theorem LMinus_forward_idem_a (a : Nat → Nat)
    (hidem : ∀ n : Nat, a n = 0 ∨ a n = 1)
    (hfix : ∀ y : Nat, LMinus a y = a y) :
    ∀ x : Nat, 1 ≤ x → a x = 1 → a (TMinus x) = 1 := by
  intro x hx hax
  have hTm_pos : 1 ≤ TMinus x := by
    unfold TMinus
    by_cases hev : x % 2 = 0 <;> simp [hev] <;> omega
  have hL := hfix (TMinus x)
  have hTm_eq : TMinus x = (TMinus x - 1) + 1 := by omega
  have hge1 : 1 ≤ LMinus a (TMinus x) := by
    by_cases hev : x % 2 = 0
    · have hTm_val : TMinus x = x / 2 := by unfold TMinus; simp [hev]
      have h2T : 2 * TMinus x = x := by omega
      conv => rhs; rw [hTm_eq]
      simp only [LMinus]
      rw [← hTm_eq, h2T, hax]; omega
    · let m := x / 2
      have hTm_val : TMinus x = 3 * m + 1 := by unfold TMinus; simp [hev]; omega
      have hmod3 : TMinus x % 3 = 1 := by omega
      have hdiv3 : 2 * (TMinus x / 3) + 1 = x := by omega
      conv => rhs; rw [hTm_eq]
      simp only [LMinus]
      rw [← hTm_eq, if_pos hmod3, hdiv3, hax]; omega
  rcases hidem (TMinus x) with h0 | h1
  · omega
  · exact h1

private theorem evenMass_lt_oddMass_of_idem_fixed
    (a : Nat → Nat) (N : Nat) (f : Nat → Nat)
    (_ha0 : a 0 = 0) (ha1 : a 1 = 0) (ha2 : a 2 = 0)
    (hidem : ∀ n : Nat, a n = 0 ∨ a n = 1)
    (hsupp : ∀ n : Nat, N < n → a n = 0)
    (hnz : ∃ n₀ : Nat, 1 ≤ n₀ ∧ a n₀ = 1)
    (hf_even : ∀ x, x % 2 = 0 → f x = x / 2)
    (hf_odd_lt : ∀ x, 3 ≤ x → x % 2 = 1 → 2 * f x < 4 * x)
    (hf_pos : ∀ x, 1 ≤ x → 1 ≤ f x)
    (hf_map : ∀ x, 1 ≤ x → a x = 1 → a (f x) = 1)
    (hf_inj : ∀ x₁ x₂, 1 ≤ x₁ → 1 ≤ x₂ → a x₁ = 1 → a x₂ = 1 → f x₁ = f x₂ → x₁ = x₂)
    (hf_surj : ∀ y, 1 ≤ y → a y = 1 → ∃ x, 1 ≤ x ∧ a x = 1 ∧ f x = y) :
    evenMass a N < oddMass a N := by
  obtain ⟨n₀, hn₀, han₀⟩ := hnz
  obtain ⟨xmin, hxmin_pos, haxmin, hxmin_min⟩ := min_pos_witness_idem_a a hidem n₀ hn₀ han₀
  have hxmin_ge3 : 3 ≤ xmin := by
    by_cases h1 : xmin = 1
    · subst h1; omega
    · by_cases h2 : xmin = 2
      · subst h2; omega
      · omega
  have hxmin_leN : xmin ≤ N := by
    by_cases hgt : N < xmin
    · have := hsupp xmin hgt; omega
    · omega
  have hxmin_odd : xmin % 2 = 1 := by
    by_cases hev : xmin % 2 = 0
    · have hf_val : f xmin = xmin / 2 := hf_even xmin hev
      have h1 : 1 ≤ f xmin := by rw [hf_val]; omega
      have h2 : f xmin < xmin := by rw [hf_val]; omega
      have ha_f : a (f xmin) = 1 := hf_map xmin hxmin_pos haxmin
      have ha_0 : a (f xmin) = 0 := hxmin_min (f xmin) h1 h2
      omega
    · omega
  let s : Nat → Bool := fun x => decide (a x = 1)
  have hs_true : ∀ x, s x = true ↔ a x = 1 := fun x => by
    dsimp only [s]; simp
  have hs_ge3 : ∀ x, 1 ≤ x → s x = true → 3 ≤ x := fun x hx h => by
    rw [hs_true] at h
    by_cases h1 : x = 1
    · subst h1; omega
    · by_cases h2 : x = 2
      · subst h2; omega
      · omega
  have hs_leN : ∀ x, a x = 1 → x ≤ N := fun x h => by
    by_cases hgt : N < x
    · have := hsupp x hgt; omega
    · omega
  have hbij : supportProd s f N = supportProd s id N := by
    apply supportProd_bij f N (countBool s N) s s rfl
    · intro x hx1 _ hsx
      rw [hs_true] at hsx
      have hfx := hf_map x hx1 hsx
      exact ⟨hf_pos x hx1, hs_leN (f x) hfx, (hs_true (f x)).mpr hfx⟩
    · intro x₁ x₂ h1 _ h3 _ hs1 hs2 heq
      exact hf_inj x₁ x₂ h1 h3 ((hs_true x₁).mp hs1) ((hs_true x₂).mp hs2) heq
    · intro y hy1 _ hsy
      obtain ⟨x, hx1, hax, hfx⟩ := hf_surj y hy1 ((hs_true y).mp hsy)
      exact ⟨x, hx1, hs_leN x hax, (hs_true x).mpr hax, hfx⟩
  let g_bound : Nat → Nat := fun x => if x % 2 = 0 then x else 4 * x
  have hlt_prod : supportProd s (fun x => 2 * f x) N < supportProd s g_bound N := by
    unfold supportProd
    apply prod1To_lt_of_pointwise N xmin hxmin_pos hxmin_leN
    · intro x hx1 _
      by_cases hs : s x = true
      · simp only [hs, ite_true]; have := hf_pos x hx1; omega
      · simp [hs]
    · intro x hx1 _
      by_cases hs : s x = true
      · simp only [hs, ite_true]
        have hx3 := hs_ge3 x hx1 hs
        dsimp only [g_bound]
        by_cases hev : x % 2 = 0
        · rw [if_pos hev, hf_even x hev]; omega
        · rw [if_neg hev]; exact Nat.le_of_lt (hf_odd_lt x hx3 (by omega))
      · simp [hs]
    · have hsx : s xmin = true := (hs_true xmin).mpr haxmin
      simp only [hsx, ite_true, g_bound, show xmin % 2 ≠ 0 by omega, ite_false]
      exact hf_odd_lt xmin hxmin_ge3 hxmin_odd
  have hLHS : supportProd s (fun x => 2 * f x) N =
      2 ^ (evenMass a N + oddMass a N) * supportProd s id N := by
    unfold supportProd
    have hmul : prod1To (fun x => if s x then 2 * f x else 1) N =
        prod1To (fun x => (if s x then 2 else 1) * (if s x then f x else 1)) N := by
      apply prod1To_congr; intro x _ _
      by_cases hs : s x = true <;> simp [hs]
    rw [hmul, prod1To_mul, prod1To_pow2_mask]
    change 2 ^ countBool s N * supportProd s f N = 2 ^ (evenMass a N + oddMass a N) * supportProd s id N
    rw [hbij, countBool_eq_sum1To]
    have hcnt_eq : sum1To (fun x => if s x then 1 else 0) N = evenMass a N + oddMass a N := by
      unfold evenMass oddMass
      rw [← sum1To_add_a]
      apply sum1To_congr_a; intro x _ _
      rcases hidem x with h0 | h1
      · have hns : s x = false := by dsimp only [s]; simp [h0]
        simp [hns, h0]
      · have hsx : s x = true := (hs_true x).mpr h1
        by_cases hev : x % 2 = 0
        · simp [hsx, h1, hev]
        · have hodd : x % 2 = 1 := by omega
          simp [hsx, h1, hev, hodd]
    rw [hcnt_eq]
  have hRHS : supportProd s g_bound N = 2 ^ (2 * oddMass a N) * supportProd s id N := by
    unfold supportProd
    let s_odd : Nat → Bool := fun x => s x && decide (x % 2 = 1)
    have hmul : prod1To (fun x => if s x then g_bound x else 1) N =
        prod1To (fun x => (if s_odd x then 4 else 1) * (if s x then id x else 1)) N := by
      apply prod1To_congr; intro x _ _
      dsimp only [s_odd, g_bound]
      by_cases hs : s x = true
      · by_cases hev : x % 2 = 0
        · simp [hs, hev, show x % 2 ≠ 1 by omega]
        · have hodd : x % 2 = 1 := by omega
          simp [hs, hev, hodd]
      · have hns : ¬ (s x = true) := hs
        have hns' : s x = false := by cases h : s x <;> simp_all
        simp [hns, hns']
    rw [hmul, prod1To_mul]
    have h4pow : prod1To (fun x => if s_odd x then 4 else 1) N = 2 ^ (2 * oddMass a N) := by
      have hsq : prod1To (fun x => if s_odd x then 4 else 1) N =
          prod1To (fun x => (if s_odd x then 2 else 1) * (if s_odd x then 2 else 1)) N := by
        apply prod1To_congr; intro x _ _
        by_cases hso : s_odd x = true <;> simp [hso]
      rw [hsq, prod1To_mul, prod1To_pow2_mask, ← Nat.pow_add]
      have hcnt_odd : countBool s_odd N = oddMass a N := by
        rw [countBool_eq_sum1To]
        unfold oddMass
        apply sum1To_congr_a; intro x _ _
        dsimp only [s_odd]
        rcases hidem x with h0 | h1
        · have hns : s x = false := by dsimp only [s]; simp [h0]
          simp [hns, h0]
        · have hsx : s x = true := (hs_true x).mpr h1
          by_cases hodd : x % 2 = 1 <;> simp [hsx, h1, hodd]
      rw [hcnt_odd, show oddMass a N + oddMass a N = 2 * oddMass a N by omega]
    rw [h4pow]
  rw [hLHS, hRHS] at hlt_prod
  have hprod_pos : 1 ≤ supportProd s id N := by
    unfold supportProd
    apply prod1To_pos; intro x hx1 _
    by_cases hs : s x = true <;> simp [hs, hx1]
  have hpow_lt : 2 ^ (evenMass a N + oddMass a N) < 2 ^ (2 * oddMass a N) :=
    Nat.lt_of_mul_lt_mul_right hlt_prod
  have hexp_lt : evenMass a N + oddMass a N < 2 * oddMass a N := by
    by_cases hge : 2 * oddMass a N ≤ evenMass a N + oddMass a N
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
      omega
    · omega
  omega

/-- **`S4-A1.3` (Part a)**: Strict negativity of `P(-1)` and universal cyclotomic non-divisibility
    for every nonzero idempotent finite-support fixed point (`m ∈ {1, 2, 3, 4, 6, 8, 9, 12, 24}`). -/
theorem LPlus_vs_LMinus_strict_neg_and_cyclotomic_nondivisibility
    (a : Nat → Nat) (N : Nat)
    (ha0 : a 0 = 0)
    (hidem : ∀ n : Nat, a n = 0 ∨ a n = 1)
    (hsupp : ∀ n : Nat, N < n → a n = 0)
    (hnz : ∃ n₀ : Nat, 1 ≤ n₀ ∧ a n₀ = 1) :
    ((a 1 = 0 ∧ a 2 = 0 ∧ ∀ y : Nat, LPlus a y = a y) →
      evenMass a N < oddMass a N ∧
      polyEvalZ a N (-1) < 0 ∧
      resMass 0 4 a N < resMass 3 4 a N ∧
      polyEvalZ a N 1 ≠ 0 ∧
      polyEvalZ a N (-1) ≠ 0 ∧
      ¬ (resMass 1 3 a N = resMass 0 3 a N ∧ resMass 2 3 a N = resMass 0 3 a N) ∧
      ¬ (resMass 0 4 a N = resMass 2 4 a N ∧ resMass 1 4 a N = resMass 3 4 a N) ∧
      ¬ (resMass 0 6 a N - resMass 2 6 a N - resMass 3 6 a N + resMass 5 6 a N = 0 ∧
         resMass 1 6 a N + resMass 2 6 a N - resMass 4 6 a N - resMass 5 6 a N = 0) ∧
      phi8Coeffs a N ≠ (0, 0, 0, 0) ∧
      ¬ (∀ k : Fin 3, resMass k.val 9 a N = resMass (k.val + 6) 9 a N ∧
                      resMass (k.val + 3) 9 a N = resMass (k.val + 6) 9 a N) ∧
      phi12Coeffs a N ≠ (0, 0, 0, 0) ∧
      (∃ i : Fin 8, phi24Coeffs a N i ≠ 0)) ∧
    ((a 1 = 0 ∧ ∀ y : Nat, LMinus a y = a y) →
      evenMass a N < oddMass a N ∧
      polyEvalZ a N (-1) < 0 ∧
      resMass 0 4 a N < resMass 1 4 a N ∧
      polyEvalZ a N 1 ≠ 0 ∧
      polyEvalZ a N (-1) ≠ 0 ∧
      ¬ (resMass 1 3 a N = resMass 0 3 a N ∧ resMass 2 3 a N = resMass 0 3 a N) ∧
      ¬ (resMass 0 4 a N = resMass 2 4 a N ∧ resMass 1 4 a N = resMass 3 4 a N) ∧
      ¬ (resMass 0 6 a N - resMass 2 6 a N - resMass 3 6 a N + resMass 5 6 a N = 0 ∧
         resMass 1 6 a N + resMass 2 6 a N - resMass 4 6 a N - resMass 5 6 a N = 0) ∧
      phi8Coeffs a N ≠ (0, 0, 0, 0) ∧
      ¬ (∀ k : Fin 3, resMass k.val 9 a N = resMass (k.val + 6) 9 a N ∧
                      resMass (k.val + 3) 9 a N = resMass (k.val + 6) 9 a N) ∧
      phi12Coeffs a N ≠ (0, 0, 0, 0) ∧
      (∃ i : Fin 8, phi24Coeffs a N i ≠ 0)) := by
  have hpoly1 : polyEvalZ a N 1 = (evenMass a N : Int) + (oddMass a N : Int) := by
    clear ha0 hidem hsupp hnz
    unfold polyEvalZ evenMass oddMass
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [sum1ToZ]
      have h1p : (1 : Int) ^ (N + 1) = 1 := by
        clear ih
        induction (N + 1) with
        | zero => rfl
        | succ k ihk => rw [Int.pow_succ, ihk, Int.one_mul]
      rw [h1p, Int.mul_one, ih]
      simp only [sum1To]
      by_cases h2 : (N + 1) % 2 = 0
      · have hne : ¬ ((N + 1) % 2 = 1) := by omega
        rw [if_pos h2, if_neg hne, Nat.add_zero]
        omega
      · have h1 : (N + 1) % 2 = 1 := by omega
        rw [if_neg h2, if_pos h1, Nat.add_zero]
        omega
  have htotal_pos : 1 ≤ evenMass a N + oddMass a N := by
    obtain ⟨n₀, hn₀, han₀⟩ := hnz
    have hn₀_le : n₀ ≤ N := by
      by_cases hgt : N < n₀
      · have := hsupp n₀ hgt; omega
      · omega
    have hsplit : evenMass a N + oddMass a N = sum1To a N := by
      unfold evenMass oddMass
      rw [← sum1To_add_a]
      apply sum1To_congr_a; intro n _ _
      by_cases h2 : n % 2 = 0
      · simp [h2, show n % 2 ≠ 1 by omega]
      · simp [h2, show n % 2 = 1 by omega]
    rw [hsplit]
    have hmem : ∀ M : Nat, n₀ ≤ M → 1 ≤ sum1To a M := by
      intro M hM
      induction M with
      | zero => omega
      | succ M ihM =>
        simp only [sum1To]
        rcases Nat.eq_or_lt_of_le hM with rfl | hlt
        · rw [han₀]; omega
        · have := ihM (by omega); omega
    exact hmem N hn₀_le
  have hsum_mod3 : evenMass a N + oddMass a N = resMass 0 3 a N + resMass 1 3 a N + resMass 2 3 a N := by
    unfold evenMass oddMass resMass
    rw [← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a]
    apply sum1To_congr_a; intro n _ _
    have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h2 with h2|h2 <;> rcases h3 with h3|h3|h3 <;> simp [h2, h3]
  have heven_mod6 : evenMass a N = resMass 0 6 a N + resMass 2 6 a N + resMass 4 6 a N := by
    unfold evenMass resMass
    rw [← sum1To_add_a, ← sum1To_add_a]
    apply sum1To_congr_a; intro n _ _
    have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases h6 with h|h|h|h|h|h <;> simp [h, show n % 2 = 0 ↔ (n % 6) % 2 = 0 by omega]
  have hodd_mod6 : oddMass a N = resMass 1 6 a N + resMass 3 6 a N + resMass 5 6 a N := by
    unfold oddMass resMass
    rw [← sum1To_add_a, ← sum1To_add_a]
    apply sum1To_congr_a; intro n _ _
    have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases h6 with h|h|h|h|h|h <;> simp [h, show n % 2 = 1 ↔ (n % 6) % 2 = 1 by omega]
  have heven_mod9 : evenMass a N = evenResMass 0 9 a N + evenResMass 1 9 a N + evenResMass 2 9 a N +
      evenResMass 3 9 a N + evenResMass 4 9 a N + evenResMass 5 9 a N +
      evenResMass 6 9 a N + evenResMass 7 9 a N + evenResMass 8 9 a N := by
    unfold evenMass evenResMass
    rw [← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a,
        ← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a]
    apply sum1To_congr_a; intro n _ _
    have h9 : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨
              n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
    by_cases h2 : n % 2 = 0
    · rcases h9 with h|h|h|h|h|h|h|h|h <;> simp [h2, h]
    · simp [h2]
  have hodd_mod9 : oddMass a N = oddResMass 0 9 a N + oddResMass 1 9 a N + oddResMass 2 9 a N +
      oddResMass 3 9 a N + oddResMass 4 9 a N + oddResMass 5 9 a N +
      oddResMass 6 9 a N + oddResMass 7 9 a N + oddResMass 8 9 a N := by
    unfold oddMass oddResMass
    rw [← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a,
        ← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a, ← sum1To_add_a]
    apply sum1To_congr_a; intro n _ _
    have h9 : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨
              n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
    by_cases h2 : n % 2 = 1
    · rcases h9 with h|h|h|h|h|h|h|h|h <;> simp [h2, h]
    · simp [h2]
  have heven_res9_zero : ∀ r, r % 3 = 0 → (∀ m, a (3 * m) = 0) → evenResMass r 9 a N = 0 := by
    intro r hr hC3
    have hle := resMass_eq_even_add_odd_a r 9 a N
    have hz := resMass_zero_of_C3 a N hC3 r 9 ⟨3, rfl⟩ hr
    omega
  have hodd_res9_zero : ∀ r, r % 3 = 0 → (∀ m, a (3 * m) = 0) → oddResMass r 9 a N = 0 := by
    intro r hr hC3
    have hle := resMass_eq_even_add_odd_a r 9 a N
    have hz := resMass_zero_of_C3 a N hC3 r 9 ⟨3, rfl⟩ hr
    omega
  constructor
  · rintro ⟨ha1, ha2, hfix⟩
    have hC3 := LPlus_finite_support_C3_zero a ha0 ⟨N, hsupp⟩ hfix
    have hlt_mass : evenMass a N < oddMass a N := by
      apply evenMass_lt_oddMass_of_idem_fixed a N T ha0 ha1 ha2 hidem hsupp hnz
      · intro x hx; unfold T; simp [hx]
      · intro x hx3 hx1; unfold T; simp [show x % 2 ≠ 0 by omega]; omega
      · intro x hx; exact T_pos hx
      · intro x hx hax; exact LPlus_forward_idem_a a hidem hfix x hx hax
      · intro x₁ x₂ h1 h2 ha₁ ha₂ heq
        by_cases p1 : x₁ % 2 = 0 <;> by_cases p2 : x₂ % 2 = 0
        · have e1 : T x₁ = x₁ / 2 := by unfold T; simp [p1]
          have e2 : T x₂ = x₂ / 2 := by unfold T; simp [p2]
          omega
        · exfalso
          let y := T x₁
          have hy_pos : 1 ≤ y := T_pos h1
          have hy_eq : y = (y - 1) + 1 := by omega
          have he1 : x₁ = 2 * y := by dsimp only [y]; unfold T; simp [p1]; omega
          have ho2 : T x₂ = y := heq.symm
          have ho2_val : T x₂ = 3 * (x₂ / 2) + 2 := by unfold T; simp [p2]; omega
          have hmod3 : y % 3 = 2 ∧ x₂ = 2 * (y / 3) + 1 := by
            rw [ho2_val] at ho2
            omega
          have hL := hfix y
          conv at hL => lhs; rw [hy_eq]; simp only [LPlus]
          rw [← hy_eq, if_pos hmod3.1, ← he1, ← hmod3.2, ha₁, ha₂] at hL
          rcases hidem y with h0 | h1' <;> omega
        · exfalso
          let y := T x₁
          have hy_pos : 1 ≤ y := T_pos h1
          have hy_eq : y = (y - 1) + 1 := by omega
          have he2 : x₂ = 2 * y := by dsimp only [y]; rw [heq]; unfold T; simp [p2]; omega
          have ho1_val : T x₁ = 3 * (x₁ / 2) + 2 := by unfold T; simp [p1]; omega
          have hmod3 : y % 3 = 2 ∧ x₁ = 2 * (y / 3) + 1 := by
            have hy_val : y = 3 * (x₁ / 2) + 2 := ho1_val
            omega
          have hL := hfix y
          conv at hL => lhs; rw [hy_eq]; simp only [LPlus]
          rw [← hy_eq, if_pos hmod3.1, ← he2, ← hmod3.2, ha₁, ha₂] at hL
          rcases hidem y with h0 | h1' <;> omega
        · have o1 : T x₁ = 3 * (x₁ / 2) + 2 := by unfold T; simp [p1]; omega
          have o2 : T x₂ = 3 * (x₂ / 2) + 2 := by unfold T; simp [p2]; omega
          omega
      · intro y hy1 hay
        have hy_eq : y = (y - 1) + 1 := by omega
        have hL := hfix y
        conv at hL => lhs; rw [hy_eq]; simp only [LPlus]
        rw [← hy_eq, hay] at hL
        by_cases hm3 : y % 3 = 2
        · rw [if_pos hm3] at hL
          rcases hidem (2 * y) with he0 | he1
          · have ho1 : a (2 * (y / 3) + 1) = 1 := by omega
            refine ⟨2 * (y / 3) + 1, by omega, ho1, ?_⟩
            unfold T; simp [show (2 * (y / 3) + 1) % 2 ≠ 0 by omega]; omega
          · refine ⟨2 * y, by omega, he1, ?_⟩
            unfold T; simp
        · rw [if_neg hm3, Nat.add_zero] at hL
          refine ⟨2 * y, by omega, hL, ?_⟩
          unfold T; simp
    have hneg : polyEvalZ a N (-1) < 0 := by rw [polyEvalZ_neg_one_eq_a]; omega
    have hm64 := (LPlus_vs_LMinus_moment_poly_mod4_mod9_bifurcation a N ha0 hsupp).1 hfix
    rcases (LPlus_vs_LMinus_mod8_mod12_mod24_cyclotomic_bifurcation a N ha0 hsupp).1 hfix with
      ⟨_, _, _, _, _, _, _, _, _, _, hm9_1, hm9_4, hm9_7, hphi8, hphi12, hphi24⟩
    have hr03 : resMass 0 4 a N < resMass 3 4 a N := by
      have hpe := hm64.2.2.2.1
      omega
    have hp1_ne : polyEvalZ a N 1 ≠ 0 := by rw [hpoly1]; omega
    have hpm1_ne : polyEvalZ a N (-1) ≠ 0 := by omega
    have hnot3 : ¬ (resMass 1 3 a N = resMass 0 3 a N ∧ resMass 2 3 a N = resMass 0 3 a N) := by
      rintro ⟨h1, h2⟩
      have hz := resMass_zero_of_C3 a N hC3 0 3 ⟨1, rfl⟩ (by decide)
      omega
    have hnot4 : ¬ (resMass 0 4 a N = resMass 2 4 a N ∧ resMass 1 4 a N = resMass 3 4 a N) := by
      rintro ⟨h1, h2⟩
      have h24 := hm64.2.2.1
      omega
    have hnot6 : ¬ (resMass 0 6 a N - resMass 2 6 a N - resMass 3 6 a N + resMass 5 6 a N = 0 ∧
         resMass 1 6 a N + resMass 2 6 a N - resMass 4 6 a N - resMass 5 6 a N = 0) := by
      rintro ⟨h1, h2⟩
      have z0 := resMass_zero_of_C3 a N hC3 0 6 ⟨2, rfl⟩ (by decide)
      have z3 := resMass_zero_of_C3 a N hC3 3 6 ⟨2, rfl⟩ (by decide)
      omega
    have hnot8 : phi8Coeffs a N ≠ (0, 0, 0, 0) := by
      intro heq
      rw [heq] at hphi8
      dsimp at hphi8
      omega
    have hnot9 : ¬ (∀ k : Fin 3, resMass k.val 9 a N = resMass (k.val + 6) 9 a N ∧
                      resMass (k.val + 3) 9 a N = resMass (k.val + 6) 9 a N) := by
      intro hall
      have h1 := hall ⟨1, by decide⟩
      have h2 := hall ⟨2, by decide⟩
      dsimp at h1 h2
      have hm9_5 := hm64.2.2.2.2.2.2
      have hs1 := resMass_eq_even_add_odd_a 1 9 a N
      have hs2 := resMass_eq_even_add_odd_a 2 9 a N
      have hs4 := resMass_eq_even_add_odd_a 4 9 a N
      have hs5 := resMass_eq_even_add_odd_a 5 9 a N
      have hs7 := resMass_eq_even_add_odd_a 7 9 a N
      have hs8 := resMass_eq_even_add_odd_a 8 9 a N
      have ez0 := heven_res9_zero 0 (by decide) hC3
      have ez3 := heven_res9_zero 3 (by decide) hC3
      have ez6 := heven_res9_zero 6 (by decide) hC3
      have oz0 := hodd_res9_zero 0 (by decide) hC3
      have oz3 := hodd_res9_zero 3 (by decide) hC3
      have oz6 := hodd_res9_zero 6 (by decide) hC3
      omega
    have hnot12 : phi12Coeffs a N ≠ (0, 0, 0, 0) := by
      intro heq
      rw [heq] at hphi12
      dsimp at hphi12
      omega
    have hnot24 : ∃ i : Fin 8, phi24Coeffs a N i ≠ 0 := by
      apply Classical.byContradiction
      intro hno
      have hall : ∀ i : Fin 8, phi24Coeffs a N i = 0 := fun i => by
        by_cases hi : phi24Coeffs a N i = 0
        · exact hi
        · exfalso; exact hno ⟨i, hi⟩
      dsimp at hphi24
      rw [hall 0, hall 1, hall 2, hall 3, hall 4, hall 5, hall 6, hall 7] at hphi24
      omega
    exact ⟨hlt_mass, hneg, hr03, hp1_ne, hpm1_ne, hnot3, hnot4, hnot6, hnot8, hnot9, hnot12, hnot24⟩
  · rintro ⟨ha1, hfix⟩
    have ha2 : a 2 = 0 := by
      have hL := hfix 1
      change a 2 + (if 1 % 3 = 1 then a 1 else 0) = a 1 at hL
      rw [if_pos rfl, ha1] at hL
      omega
    have hC3 := LMinus_finite_support_C3_zero_a a ha0 ⟨N, hsupp⟩ hfix
    have hlt_mass : evenMass a N < oddMass a N := by
      apply evenMass_lt_oddMass_of_idem_fixed a N TMinus ha0 ha1 ha2 hidem hsupp hnz
      · intro x hx; unfold TMinus; simp [hx]
      · intro x hx3 hx1; unfold TMinus; simp [show x % 2 ≠ 0 by omega]; omega
      · intro x hx; unfold TMinus; by_cases hev : x % 2 = 0 <;> simp [hev] <;> omega
      · intro x hx hax; exact LMinus_forward_idem_a a hidem hfix x hx hax
      · intro x₁ x₂ h1 h2 ha₁ ha₂ heq
        have hTm_pos : 1 ≤ TMinus x₁ := by
          unfold TMinus; by_cases hev : x₁ % 2 = 0 <;> simp [hev] <;> omega
        by_cases p1 : x₁ % 2 = 0 <;> by_cases p2 : x₂ % 2 = 0
        · have e1 : TMinus x₁ = x₁ / 2 := by unfold TMinus; simp [p1]
          have e2 : TMinus x₂ = x₂ / 2 := by unfold TMinus; simp [p2]
          omega
        · exfalso
          let y := TMinus x₁
          have hy_eq : y = (y - 1) + 1 := by omega
          have he1 : x₁ = 2 * y := by dsimp only [y]; unfold TMinus; simp [p1]; omega
          have ho2 : TMinus x₂ = y := heq.symm
          have ho2_val : TMinus x₂ = 3 * (x₂ / 2) + 1 := by unfold TMinus; simp [p2]; omega
          have hmod3 : y % 3 = 1 ∧ x₂ = 2 * (y / 3) + 1 := by
            rw [ho2_val] at ho2
            omega
          have hL := hfix y
          conv at hL => lhs; rw [hy_eq]; simp only [LMinus]
          rw [← hy_eq, if_pos hmod3.1, ← he1, ← hmod3.2, ha₁, ha₂] at hL
          rcases hidem y with h0 | h1' <;> omega
        · exfalso
          let y := TMinus x₁
          have hy_eq : y = (y - 1) + 1 := by omega
          have he2 : x₂ = 2 * y := by dsimp only [y]; rw [heq]; unfold TMinus; simp [p2]; omega
          have ho1_val : TMinus x₁ = 3 * (x₁ / 2) + 1 := by unfold TMinus; simp [p1]; omega
          have hmod3 : y % 3 = 1 ∧ x₁ = 2 * (y / 3) + 1 := by
            have hy_val : y = 3 * (x₁ / 2) + 1 := ho1_val
            omega
          have hL := hfix y
          conv at hL => lhs; rw [hy_eq]; simp only [LMinus]
          rw [← hy_eq, if_pos hmod3.1, ← he2, ← hmod3.2, ha₁, ha₂] at hL
          rcases hidem y with h0 | h1' <;> omega
        · have o1 : TMinus x₁ = 3 * (x₁ / 2) + 1 := by unfold TMinus; simp [p1]; omega
          have o2 : TMinus x₂ = 3 * (x₂ / 2) + 1 := by unfold TMinus; simp [p2]; omega
          omega
      · intro y hy1 hay
        have hy_eq : y = (y - 1) + 1 := by omega
        have hL := hfix y
        conv at hL => lhs; rw [hy_eq]; simp only [LMinus]
        rw [← hy_eq, hay] at hL
        by_cases hm3 : y % 3 = 1
        · rw [if_pos hm3] at hL
          rcases hidem (2 * y) with he0 | he1
          · have ho1 : a (2 * (y / 3) + 1) = 1 := by omega
            refine ⟨2 * (y / 3) + 1, by omega, ho1, ?_⟩
            unfold TMinus; simp [show (2 * (y / 3) + 1) % 2 ≠ 0 by omega]; omega
          · refine ⟨2 * y, by omega, he1, ?_⟩
            unfold TMinus; simp
        · rw [if_neg hm3, Nat.add_zero] at hL
          refine ⟨2 * y, by omega, hL, ?_⟩
          unfold TMinus; simp
    have hneg : polyEvalZ a N (-1) < 0 := by rw [polyEvalZ_neg_one_eq_a]; omega
    have hm64 := (LPlus_vs_LMinus_moment_poly_mod4_mod9_bifurcation a N ha0 hsupp).2.1 hfix
    rcases (LPlus_vs_LMinus_mod8_mod12_mod24_cyclotomic_bifurcation a N ha0 hsupp).2 hfix with
      ⟨_, _, _, _, _, _, _, _, hm9_2, hm9_5, hm9_8, hphi8, hphi12, hphi24⟩
    have hr01 : resMass 0 4 a N < resMass 1 4 a N := by
      have hpe := hm64.2.2.2.1
      omega
    have hp1_ne : polyEvalZ a N 1 ≠ 0 := by rw [hpoly1]; omega
    have hpm1_ne : polyEvalZ a N (-1) ≠ 0 := by omega
    have hnot3 : ¬ (resMass 1 3 a N = resMass 0 3 a N ∧ resMass 2 3 a N = resMass 0 3 a N) := by
      rintro ⟨h1, h2⟩
      have hz := resMass_zero_of_C3 a N hC3 0 3 ⟨1, rfl⟩ (by decide)
      omega
    have hnot4 : ¬ (resMass 0 4 a N = resMass 2 4 a N ∧ resMass 1 4 a N = resMass 3 4 a N) := by
      rintro ⟨h1, h2⟩
      have h24 := hm64.2.2.1
      omega
    have hnot6 : ¬ (resMass 0 6 a N - resMass 2 6 a N - resMass 3 6 a N + resMass 5 6 a N = 0 ∧
         resMass 1 6 a N + resMass 2 6 a N - resMass 4 6 a N - resMass 5 6 a N = 0) := by
      rintro ⟨h1, h2⟩
      have z0 := resMass_zero_of_C3 a N hC3 0 6 ⟨2, rfl⟩ (by decide)
      have z3 := resMass_zero_of_C3 a N hC3 3 6 ⟨2, rfl⟩ (by decide)
      omega
    have hnot8 : phi8Coeffs a N ≠ (0, 0, 0, 0) := by
      intro heq
      rw [heq] at hphi8
      dsimp at hphi8
      omega
    have hnot9 : ¬ (∀ k : Fin 3, resMass k.val 9 a N = resMass (k.val + 6) 9 a N ∧
                      resMass (k.val + 3) 9 a N = resMass (k.val + 6) 9 a N) := by
      intro hall
      have h1 := hall ⟨1, by decide⟩
      have h2 := hall ⟨2, by decide⟩
      dsimp at h1 h2
      have hm9_4 := hm64.2.2.2.2.2.2
      have hs1 := resMass_eq_even_add_odd_a 1 9 a N
      have hs2 := resMass_eq_even_add_odd_a 2 9 a N
      have hs4 := resMass_eq_even_add_odd_a 4 9 a N
      have hs5 := resMass_eq_even_add_odd_a 5 9 a N
      have hs7 := resMass_eq_even_add_odd_a 7 9 a N
      have hs8 := resMass_eq_even_add_odd_a 8 9 a N
      have ez0 := heven_res9_zero 0 (by decide) hC3
      have ez3 := heven_res9_zero 3 (by decide) hC3
      have ez6 := heven_res9_zero 6 (by decide) hC3
      have oz0 := hodd_res9_zero 0 (by decide) hC3
      have oz3 := hodd_res9_zero 3 (by decide) hC3
      have oz6 := hodd_res9_zero 6 (by decide) hC3
      omega
    have hnot12 : phi12Coeffs a N ≠ (0, 0, 0, 0) := by
      intro heq
      rw [heq] at hphi12
      dsimp at hphi12
      omega
    have hnot24 : ∃ i : Fin 8, phi24Coeffs a N i ≠ 0 := by
      apply Classical.byContradiction
      intro hno
      have hall : ∀ i : Fin 8, phi24Coeffs a N i = 0 := fun i => by
        by_cases hi : phi24Coeffs a N i = 0
        · exact hi
        · exfalso; exact hno ⟨i, hi⟩
      dsimp at hphi24
      rw [hall 0, hall 1, hall 2, hall 3, hall 4, hall 5, hall 6, hall 7] at hphi24
      omega
    exact ⟨hlt_mass, hneg, hr01, hp1_ne, hpm1_ne, hnot3, hnot4, hnot6, hnot8, hnot9, hnot12, hnot24⟩

/-! ### Cycle Support Bridge (`S4-A1.3` Part b) -/

private def sum0ToA (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => sum0ToA f T + f T

private theorem sum0ToA_congr {f g : Nat → Nat} (K : Nat)
    (h : ∀ t : Nat, t < K → f t = g t) :
    sum0ToA f K = sum0ToA g K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [sum0ToA, ih (fun t ht => h t (by omega)), h K (by omega)]

private theorem sum0ToA_erase (f : Nat → Nat) (k t₀ : Nat) (ht : t₀ < k) :
    sum0ToA f k = f t₀ + sum0ToA (fun t => if t = t₀ then 0 else f t) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [sum0ToA]
    by_cases heq : k = t₀
    · subst heq
      have hcongr : sum0ToA f k = sum0ToA (fun t => if t = k then 0 else f t) k :=
        sum0ToA_congr k (fun t ht' => (if_neg (by omega : t ≠ k)).symm)
      rw [if_pos rfl, Nat.add_zero, hcongr]
      omega
    · rw [if_neg heq, ih (by omega)]
      omega

private theorem sum1To_erase_mask (s : Nat → Bool) (g : Nat → Nat) (N x₀ : Nat)
    (hx1 : 1 ≤ x₀) (hxN : x₀ ≤ N) (hs : s x₀ = true) :
    sum1To (fun x => if s x then g x else 0) N =
      g x₀ + sum1To (fun x => if (if x = x₀ then false else s x) then g x else 0) N := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [sum1To]
    by_cases heq : N + 1 = x₀
    · subst heq
      have hf : (if N + 1 = N + 1 then false else s (N + 1)) = false := if_pos rfl
      have hcongr : sum1To (fun x => if s x then g x else 0) N =
          sum1To (fun x => if (if x = N + 1 then false else s x) = true then g x else 0) N :=
        sum1To_congr_a N (fun x _ hxN' => by simp [show x ≠ N + 1 by omega])
      rw [if_pos hs, hf, if_neg (show ¬ (false = true) by decide), Nat.add_zero, hcongr]
      omega
    · have hf : (if N + 1 = x₀ then false else s (N + 1)) = s (N + 1) := if_neg heq
      rw [hf, ih (by omega)]
      omega

private theorem sum0To_bij_sum1To (f : Nat → Nat) (k N : Nat) (g : Nat → Nat) :
    ∀ m : Nat, ∀ mt : Nat → Bool, ∀ mx : Nat → Bool,
      sum0ToA (fun t => if mt t then 1 else 0) k = m →
      (∀ t, t < k → mt t = true → 1 ≤ f t ∧ f t ≤ N ∧ mx (f t) = true) →
      (∀ t₁ t₂, t₁ < k → t₂ < k → mt t₁ = true → mt t₂ = true → f t₁ = f t₂ → t₁ = t₂) →
      (∀ x, 1 ≤ x → x ≤ N → mx x = true → ∃ t, t < k ∧ mt t = true ∧ f t = x) →
      sum0ToA (fun t => if mt t then g (f t) else 0) k =
        sum1To (fun x => if mx x then g x else 0) N := by
  intro m
  induction m with
  | zero =>
    intro mt mx hm hmap _ hsurj
    have hmt0 : ∀ t, t < k → mt t = false := by
      clear hmap hsurj
      have hgen : ∀ K : Nat, sum0ToA (fun t => if mt t then 1 else 0) K = 0 →
          ∀ t, t < K → mt t = false := by
        intro K hK
        induction K with
        | zero => intro t ht; omega
        | succ K ihK =>
          simp only [sum0ToA] at hK
          intro t ht
          by_cases heq : t = K
          · subst heq
            by_cases hmtK : mt t = true
            · rw [if_pos hmtK] at hK; omega
            · cases h : mt t <;> simp_all
          · exact ihK (by omega) t (by omega)
      exact hgen k hm
    have hmx0 : ∀ x, 1 ≤ x → x ≤ N → mx x = false := by
      intro x hx1 hxN
      by_cases hmx : mx x = true
      · obtain ⟨t, htk, hmt, _⟩ := hsurj x hx1 hxN hmx
        have := hmt0 t htk
        simp [hmt] at this
      · cases h : mx x <;> simp_all
    have hL : sum0ToA (fun t => if mt t then g (f t) else 0) k = 0 := by
      have hgen : ∀ K : Nat, (∀ t, t < K → mt t = false) →
          sum0ToA (fun t => if mt t then g (f t) else 0) K = 0 := by
        intro K hK
        induction K with
        | zero => rfl
        | succ K ihK =>
          simp only [sum0ToA, hK K (by omega), ite_false, Nat.add_zero]
          exact ihK (fun t ht => hK t (by omega))
      exact hgen k hmt0
    have hR : sum1To (fun x => if mx x then g x else 0) N = 0 := by
      have hz : sum1To (fun x => if mx x then g x else 0) N = sum1To (fun _ => 0) N :=
        sum1To_congr_a N (fun x hx1 hxN => by rw [hmx0 x hx1 hxN]; rfl)
      rw [hz, sum1To_zero_a]
    rw [hL, hR]
  | succ m ih =>
    intro mt mx hm hmap hinj hsurj
    have hex_t : ∃ t₀, t₀ < k ∧ mt t₀ = true := by
      clear hmap hinj hsurj
      have hgen : ∀ K : Nat, 0 < sum0ToA (fun t => if mt t then 1 else 0) K →
          ∃ t₀, t₀ < K ∧ mt t₀ = true := by
        intro K hK
        induction K with
        | zero => simp [sum0ToA] at hK
        | succ K ihK =>
          simp only [sum0ToA] at hK
          by_cases hmtK : mt K = true
          · exact ⟨K, by omega, hmtK⟩
          · rw [if_neg hmtK, Nat.add_zero] at hK
            obtain ⟨t₀, ht₀, hmt₀⟩ := ihK hK
            exact ⟨t₀, by omega, hmt₀⟩
      exact hgen k (by omega)
    obtain ⟨t₀, ht₀, hmt₀⟩ := hex_t
    obtain ⟨hx1, hxN, hmx₀⟩ := hmap t₀ ht₀ hmt₀
    let x₀ := f t₀
    let mt' : Nat → Bool := fun t => if t = t₀ then false else mt t
    let mx' : Nat → Bool := fun x => if x = x₀ then false else mx x
    have hcnt' : sum0ToA (fun t => if mt' t then 1 else 0) k = m := by
      have her := sum0ToA_erase (fun t => if mt t then 1 else 0) k t₀ ht₀
      have hcongr : sum0ToA (fun t => if mt' t then 1 else 0) k =
          sum0ToA (fun t => if t = t₀ then 0 else if mt t = true then 1 else 0) k :=
        sum0ToA_congr k (fun t _ => by dsimp only [mt']; by_cases heq : t = t₀ <;> simp [heq])
      rw [hcongr]
      simp only [hmt₀, ite_true] at her
      omega
    have hL_erase : sum0ToA (fun t => if mt t then g (f t) else 0) k =
        g x₀ + sum0ToA (fun t => if mt' t then g (f t) else 0) k := by
      have her := sum0ToA_erase (fun t => if mt t then g (f t) else 0) k t₀ ht₀
      have hcongr : sum0ToA (fun t => if mt' t then g (f t) else 0) k =
          sum0ToA (fun t => if t = t₀ then 0 else if mt t = true then g (f t) else 0) k :=
        sum0ToA_congr k (fun t _ => by dsimp only [mt']; by_cases heq : t = t₀ <;> simp [heq])
      rw [her, hcongr]
      simp only [hmt₀, ite_true]
    have hR_erase := sum1To_erase_mask mx g N x₀ hx1 hxN hmx₀
    have hih := ih mt' mx' hcnt'
      (fun t htk hmt => by
        dsimp only [mt', mx'] at hmt ⊢
        by_cases heq : t = t₀
        · simp [heq] at hmt
        · rw [if_neg heq] at hmt
          obtain ⟨h1, h2, h3⟩ := hmap t htk hmt
          have hne : f t ≠ x₀ := fun h => heq (hinj t t₀ htk ht₀ hmt hmt₀ h)
          exact ⟨h1, h2, by rw [if_neg hne]; exact h3⟩)
      (fun t₁ t₂ h1 h2 hs1 hs2 heq => by
        dsimp only [mt'] at hs1 hs2
        by_cases e1 : t₁ = t₀ <;> by_cases e2 : t₂ = t₀
        · simp [e1] at hs1
        · simp [e1] at hs1
        · simp [e2] at hs2
        · rw [if_neg e1] at hs1; rw [if_neg e2] at hs2
          exact hinj t₁ t₂ h1 h2 hs1 hs2 heq)
      (fun x hx1' hxN' hmx => by
        dsimp only [mt', mx'] at hmx ⊢
        by_cases heq : x = x₀
        · simp [heq] at hmx
        · rw [if_neg heq] at hmx
          obtain ⟨t, htk, hmt, hft⟩ := hsurj x hx1' hxN' hmx
          have hne : t ≠ t₀ := fun h => heq (by rw [← hft, h])
          exact ⟨t, htk, by rw [if_neg hne]; exact hmt, hft⟩)
    rw [hL_erase, hR_erase, hih]

private theorem iterT_cycle_mod_a {k n : Nat} (hcyc : iterT k n = n) :
    ∀ t : Nat, iterT t n = iterT (t % k) n := by
  intro t
  have hdiv : t = k * (t / k) + t % k := by
    have := Nat.div_add_mod t k; omega
  have hmul : ∀ q : Nat, iterT (k * q) n = n := by
    intro q
    induction q with
    | zero => simp [iterT]
    | succ q ih =>
      rw [Nat.mul_succ, iterT_add, ih, hcyc]
  conv => lhs; rw [hdiv, iterT_add, hmul (t / k)]

private theorem oddCount_eq_sum0ToA (k n : Nat) :
    oddCount k n = sum0ToA (fun t => (iterT t n) % 2) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [oddCount, sum0ToA, parity, ih]

/-- **`S4-A1.3` (Part b)**: Module 62 cycle support bridge (`xmax^2 < D` & zero wrap-around
    modulo `z^D - 1` for primitive cycles with `556000000 ≤ n`). -/
theorem cycle_support_LPlus_degree_lt_sqrtD_no_wraparound
    (hlog : Log23IrrationalityMeasure 14 458)
    {n k : Nat} (hk : 1 ≤ k) (hcyc : iterT k n = n)
    (hsim : ∀ i j, i < j → j < k → iterT i n ≠ iterT j n)
    (hmin : ∀ j : Nat, j < k → n ≤ iterT j n)
    (hn556 : 556000000 ≤ n) :
    let S := oddCount k n
    let D := 2 ^ k - 3 ^ S
    let a : Nat → Nat := fun x => if ∃ t : Nat, t < k ∧ iterT t n = x then 1 else 0
    ∃ xmax : Nat,
      a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧
      (∀ x : Nat, a x = 0 ∨ a x = 1) ∧
      (∀ y : Nat, LPlus a y = a y) ∧
      a xmax = 1 ∧ (∀ j : Nat, xmax < j → a j = 0) ∧
      xmax ^ 2 < D ∧ 3 * xmax + 1 < D ∧
      polyEvalZ a xmax 1 = (k : Int) ∧
      polyEvalZ a xmax (-1) = (k : Int) - 2 * (S : Int) ∧
      polyEvalZ a xmax (-1) < 0 ∧
      (∀ d : Nat, d < D →
        2 * sum1ToZ (fun y => if (2 * y) % D = d then (a y : Int) else 0) xmax =
          2 * (if d % 2 = 0 ∧ d ≤ xmax then (a d : Int) else 0) +
          2 * (if d ≥ 1 ∧ (d - 1) % 6 = 3 ∧ (d - 1) / 3 ≤ xmax then (a ((d - 1) / 3) : Int) else 0)) := by
  classical
  intro S D a
  have ha_ge : ∀ x : Nat, a x = 1 → 556000000 ≤ x := by
    intro x hax
    dsimp only [a] at hax
    by_cases hex : ∃ t : Nat, t < k ∧ iterT t n = x
    · obtain ⟨t, htk, rfl⟩ := hex
      exact Nat.le_trans hn556 (hmin t htk)
    · simp [hex] at hax
  have ha0 : a 0 = 0 := by
    dsimp only [a]; rw [if_neg]
    rintro ⟨t, htk, ht0⟩
    have := ha_ge 0 (by dsimp only [a]; rw [if_pos ⟨t, htk, ht0⟩])
    omega
  have ha1 : a 1 = 0 := by
    dsimp only [a]; rw [if_neg]
    rintro ⟨t, htk, ht1⟩
    have := ha_ge 1 (by dsimp only [a]; rw [if_pos ⟨t, htk, ht1⟩])
    omega
  have ha2 : a 2 = 0 := by
    dsimp only [a]; rw [if_neg]
    rintro ⟨t, htk, ht2⟩
    have := ha_ge 2 (by dsimp only [a]; rw [if_pos ⟨t, htk, ht2⟩])
    omega
  have hidem : ∀ x : Nat, a x = 0 ∨ a x = 1 := fun x => by
    dsimp only [a]; split <;> simp
  have hcyc_mod := iterT_cycle_mod_a hcyc
  have hT_inj_cyc : ∀ t₁ t₂, t₁ < k → t₂ < k →
      T (iterT t₁ n) = T (iterT t₂ n) → t₁ = t₂ := by
    intro t₁ t₂ h1 h2 heq
    have hs1 : iterT ((t₁ + 1) % k) n = T (iterT t₁ n) := by
      rw [← hcyc_mod (t₁ + 1), iterT_succ_right]
    have hs2 : iterT ((t₂ + 1) % k) n = T (iterT t₂ n) := by
      rw [← hcyc_mod (t₂ + 1), iterT_succ_right]
    have h_it : iterT ((t₁ + 1) % k) n = iterT ((t₂ + 1) % k) n := by rw [hs1, hs2, heq]
    have hm1 : (t₁ + 1) % k < k := Nat.mod_lt _ hk
    have hm2 : (t₂ + 1) % k < k := Nat.mod_lt _ hk
    have hmod_eq : (t₁ + 1) % k = (t₂ + 1) % k := by
      rcases Nat.lt_trichotomy ((t₁ + 1) % k) ((t₂ + 1) % k) with hlt | heq' | hgt
      · exfalso; exact hsim _ _ hlt hm2 h_it
      · exact heq'
      · exfalso; exact hsim _ _ hgt hm1 h_it.symm
    rcases Nat.eq_or_lt_of_le (show t₁ + 1 ≤ k by omega) with e1 | l1 <;>
    rcases Nat.eq_or_lt_of_le (show t₂ + 1 ≤ k by omega) with e2 | l2
    · omega
    · rw [e1, Nat.mod_self, Nat.mod_eq_of_lt l2] at hmod_eq; omega
    · rw [e2, Nat.mod_self, Nat.mod_eq_of_lt l1] at hmod_eq; omega
    · rw [Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at hmod_eq; omega
  have hLfix : ∀ y : Nat, LPlus a y = a y := by
    intro y
    cases y with
    | zero => simp [LPlus, ha0]
    | succ y' =>
      let y := y' + 1
      change a (2 * y) + (if y % 3 = 2 then a (2 * (y / 3) + 1) else 0) = a y
      have hno_both : ¬ (a (2 * y) = 1 ∧ (y % 3 = 2 ∧ a (2 * (y / 3) + 1) = 1)) := by
        rintro ⟨h2y, hm3, ho⟩
        dsimp only [a] at h2y ho
        split at h2y <;> simp at h2y
        split at ho <;> simp at ho
        rename_i hex1 hex2
        obtain ⟨t₁, ht₁, hxt₁⟩ := hex1
        obtain ⟨t₂, ht₂, hxt₂⟩ := hex2
        have hT1 : T (iterT t₁ n) = y := by rw [hxt₁]; unfold T; simp
        have hT2 : T (iterT t₂ n) = y := by
          rw [hxt₂]; unfold T
          have : (2 * (y / 3) + 1) % 2 ≠ 0 := by omega
          simp [this]; omega
        have ht_eq := hT_inj_cyc t₁ t₂ ht₁ ht₂ (by rw [hT1, hT2])
        rw [ht_eq, hxt₂] at hxt₁
        omega
      by_cases hay : a y = 1
      · have hay_eq : a y = 1 := hay
        dsimp only [a] at hay
        split at hay <;> simp at hay
        rename_i hexy
        obtain ⟨t, htk, hxt⟩ := hexy
        let t' := if t = 0 then k - 1 else t - 1
        have ht'k : t' < k := by dsimp only [t']; split <;> omega
        have ht'_succ : (t' + 1) % k = t := by
          dsimp only [t']
          split
          · next h => subst h; rw [show k - 1 + 1 = k by omega, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hTt' : T (iterT t' n) = y := by
          rw [← hxt, ← iterT_succ_right, hcyc_mod (t' + 1), ht'_succ]
        have ha_x : a (iterT t' n) = 1 := by dsimp only [a]; rw [if_pos ⟨t', ht'k, rfl⟩]
        by_cases hev : (iterT t' n) % 2 = 0
        · have hx_eq : iterT t' n = 2 * y := by
            unfold T at hTt'; simp [hev] at hTt'; omega
          rw [← hx_eq, ha_x]
          by_cases hm3 : y % 3 = 2
          · have ho0 : a (2 * (y / 3) + 1) = 0 := by
              rcases hidem (2 * (y / 3) + 1) with h0 | h1
              · exact h0
              · exfalso; exact hno_both ⟨by rw [← hx_eq]; exact ha_x, hm3, h1⟩
            simp [hm3, ho0, hay_eq]
          · simp [hm3, hay_eq]
        · have hm3 : y % 3 = 2 ∧ iterT t' n = 2 * (y / 3) + 1 := by
            unfold T at hTt'; simp [hev] at hTt'; omega
          rw [if_pos hm3.1, ← hm3.2, ha_x]
          have he0 : a (2 * y) = 0 := by
            rcases hidem (2 * y) with h0 | h1
            · exact h0
            · exfalso; exact hno_both ⟨h1, hm3.1, by rw [← hm3.2]; exact ha_x⟩
          rw [he0, hay_eq]
      · have hay0 : a y = 0 := by
          rcases hidem y with h0 | h1
          · exact h0
          · exact absurd h1 hay
        have he0 : a (2 * y) = 0 := by
          rcases hidem (2 * y) with h0 | h1
          · exact h0
          · exfalso
            dsimp only [a] at h1; split at h1 <;> simp at h1
            rename_i hex
            obtain ⟨t, htk, hxt⟩ := hex
            have hT : y = iterT ((t + 1) % k) n := by
              rw [← hcyc_mod (t + 1), iterT_succ_right, hxt]; unfold T; simp
            have ha_y1 : a y = 1 := by dsimp only [a]; rw [if_pos ⟨(t + 1) % k, Nat.mod_lt _ hk, hT.symm⟩]
            omega
        have ho0 : (if y % 3 = 2 then a (2 * (y / 3) + 1) else 0) = 0 := by
          by_cases hm3 : y % 3 = 2
          · rw [if_pos hm3]
            rcases hidem (2 * (y / 3) + 1) with h0 | h1
            · exact h0
            · exfalso
              dsimp only [a] at h1; split at h1 <;> simp at h1
              rename_i hex
              obtain ⟨t, htk, hxt⟩ := hex
              have hT : y = iterT ((t + 1) % k) n := by
                rw [← hcyc_mod (t + 1), iterT_succ_right, hxt]; unfold T
                simp [show (2 * (y / 3) + 1) % 2 ≠ 0 by omega]; omega
              have ha_y1 : a y = 1 := by dsimp only [a]; rw [if_pos ⟨(t + 1) % k, Nat.mod_lt _ hk, hT.symm⟩]
              omega
          · rw [if_neg hm3]
        rw [he0, ho0, hay0]
  have hbound : ∃ N : Nat, ∀ x : Nat, N < x → a x = 0 := by
    have hmax_k : ∀ M : Nat, ∃ N : Nat, ∀ t : Nat, t < M → iterT t n ≤ N := by
      intro M
      induction M with
      | zero => exact ⟨0, fun t ht => by omega⟩
      | succ M ih =>
        obtain ⟨N, hN⟩ := ih
        refine ⟨max N (iterT M n), fun t ht => ?_⟩
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | hlt
        · exact Nat.le_max_right _ _
        · exact Nat.le_trans (hN t hlt) (Nat.le_max_left _ _)
    obtain ⟨N, hN⟩ := hmax_k k
    refine ⟨N, fun x hx => ?_⟩
    dsimp only [a]
    rw [if_neg]
    rintro ⟨t, htk, rfl⟩
    have := hN t htk
    omega
  obtain ⟨N, hN⟩ := hbound
  have han1 : a n = 1 := by dsimp only [a]; rw [if_pos ⟨0, hk, rfl⟩]
  have hn1 : 1 ≤ n := by omega
  have hex_max : ∃ xmax : Nat, 1 ≤ xmax ∧ a xmax = 1 ∧ (∀ j : Nat, xmax < j → a j = 0) := by
    have hex_below : ∀ K : Nat, (∃ n₀, 1 ≤ n₀ ∧ n₀ ≤ K ∧ a n₀ = 1) →
        (∀ j, K < j → a j = 0) →
        ∃ xmax, 1 ≤ xmax ∧ a xmax = 1 ∧ (∀ j, xmax < j → a j = 0) := by
      intro K
      induction K with
      | zero => rintro ⟨n₀, hn₀, hle, _⟩ _; omega
      | succ K ih =>
        rintro ⟨n₀, hn₀, hle, ha0'⟩ habove
        by_cases htop : a (K + 1) = 1
        · exact ⟨K + 1, by omega, htop, habove⟩
        · have hK1_zero : a (K + 1) = 0 := by
            rcases hidem (K + 1) with h0 | h1
            · exact h0
            · exact absurd h1 htop
          have hle_K : n₀ ≤ K := by
            by_cases heq : n₀ = K + 1
            · subst heq; omega
            · omega
          apply ih ⟨n₀, hn₀, hle_K, ha0'⟩
          intro j hj
          by_cases heq : j = K + 1
          · subst heq; exact hK1_zero
          · exact habove j (by omega)
    have hn_le_N : n ≤ N := by
      by_cases hgt : N < n
      · have := hN n hgt; omega
      · omega
    exact hex_below N ⟨n, hn1, hn_le_N, han1⟩ hN
  obtain ⟨xmax, hxmax_pos, haxmax, hxmax_supp⟩ := hex_max
  have hsuper := (cycle_full_orbit_peak_supercompression_rhin14 hlog hk hcyc hsim hmin).1 hn556
  have hxmax_sq : xmax ^ 2 < D := by
    have hax := haxmax
    dsimp only [a] at hax
    split at hax <;> simp at hax
    rename_i hex
    obtain ⟨t, _, rfl⟩ := hex
    exact (hsuper.1 t).1
  have hxmax_ge : 556000000 ≤ xmax := ha_ge xmax haxmax
  have h3x1_lt_D : 3 * xmax + 1 < D := by
    have hsq : 3 * xmax + 1 < xmax * xmax := by
      have h1 : 4 * xmax ≤ xmax * xmax := Nat.mul_le_mul_right xmax (by omega : 4 ≤ xmax)
      omega
    rw [show xmax ^ 2 = xmax * xmax by simp [Nat.pow_succ]] at hxmax_sq
    omega
  let mt_all : Nat → Bool := fun _ => true
  let mx_all : Nat → Bool := fun x => decide (a x = 1)
  have hcnt_k : sum0ToA (fun t => if mt_all t then 1 else 0) k = k := by
    have hgen : ∀ m : Nat, sum0ToA (fun _ => 1) m = m := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [sum0ToA, ih]
    simp only [mt_all, ite_true]
    exact hgen k
  have hmap_all : ∀ t, t < k → mt_all t = true → 1 ≤ iterT t n ∧ iterT t n ≤ xmax ∧ mx_all (iterT t n) = true := by
    intro t htk _
    have h1 : 1 ≤ iterT t n := iterT_pos t hn1
    have ha_t : a (iterT t n) = 1 := by dsimp only [a]; rw [if_pos ⟨t, htk, rfl⟩]
    have h2 : iterT t n ≤ xmax := by
      by_cases hgt : xmax < iterT t n
      · have := hxmax_supp (iterT t n) hgt; omega
      · omega
    exact ⟨h1, h2, by dsimp only [mx_all]; simp [ha_t]⟩
  have hinj_all : ∀ t₁ t₂, t₁ < k → t₂ < k → mt_all t₁ = true → mt_all t₂ = true →
      iterT t₁ n = iterT t₂ n → t₁ = t₂ := by
    intro t₁ t₂ h1 h2 _ _ heq
    rcases Nat.lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exfalso; exact hsim t₁ t₂ hlt h2 heq
    · rfl
    · exfalso; exact hsim t₂ t₁ hgt h1 heq.symm
  have hsurj_all : ∀ x, 1 ≤ x → x ≤ xmax → mx_all x = true → ∃ t, t < k ∧ mt_all t = true ∧ iterT t n = x := by
    intro x _ _ hmx
    dsimp only [mx_all] at hmx
    have hax : a x = 1 := by simp at hmx; exact hmx
    dsimp only [a] at hax
    split at hax <;> simp at hax
    rename_i hex
    obtain ⟨t, htk, hxt⟩ := hex
    exact ⟨t, htk, rfl, hxt⟩
  have hsum_k : sum1To a xmax = k := by
    have hbij := sum0To_bij_sum1To (fun t => iterT t n) k xmax (fun _ => 1) k mt_all mx_all
      hcnt_k hmap_all hinj_all hsurj_all
    have hL : sum0ToA (fun t => if mt_all t then 1 else 0) k = k := hcnt_k
    have hR : sum1To (fun x => if mx_all x then 1 else 0) xmax = sum1To a xmax := by
      apply sum1To_congr_a; intro x _ _
      dsimp only [mx_all]
      rcases hidem x with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hL, hR] at hbij
    exact hbij.symm
  have hsum_S : oddMass a xmax = S := by
    have hbij := sum0To_bij_sum1To (fun t => iterT t n) k xmax (fun x => x % 2) k mt_all mx_all
      hcnt_k hmap_all hinj_all hsurj_all
    have hL : sum0ToA (fun t => if mt_all t then (iterT t n) % 2 else 0) k = S := by
      dsimp only [S]
      rw [oddCount_eq_sum0ToA]
      clear hbij
      induction k with
      | zero => rfl
      | succ k ih => simp [sum0ToA, mt_all, ih]
    have hR : sum1To (fun x => if mx_all x then x % 2 else 0) xmax = oddMass a xmax := by
      unfold oddMass
      apply sum1To_congr_a; intro x _ _
      dsimp only [mx_all]
      rcases hidem x with h0 | h1
      · simp [h0]
      · by_cases h2 : x % 2 = 1
        · simp [h1, h2]
        · have h0' : x % 2 = 0 := by omega
          simp [h1, h2, h0']
    rw [hL, hR] at hbij
    exact hbij.symm
  have heven_plus_odd : evenMass a xmax + oddMass a xmax = sum1To a xmax := by
    unfold evenMass oddMass
    rw [← sum1To_add_a]
    apply sum1To_congr_a; intro x _ _
    by_cases h2 : x % 2 = 0
    · simp [h2, show x % 2 ≠ 1 by omega]
    · simp [h2, show x % 2 = 1 by omega]
  have hpoly1 : polyEvalZ a xmax 1 = (k : Int) := by
    have h1 : ∀ M : Nat, polyEvalZ a M 1 = (sum1To a M : Int) := fun M => by
      unfold polyEvalZ
      induction M with
      | zero => rfl
      | succ M ih =>
        rw [sum1ToZ, sum1To, ih]
        have hp : (1 : Int) ^ (M + 1) = 1 := by
          clear ih
          induction (M + 1) with
          | zero => rfl
          | succ m ihm => rw [Int.pow_succ, ihm, Int.one_mul]
        rw [hp, Int.mul_one, Int.natCast_add]
    rw [h1 xmax, hsum_k]
  have hpoly_m1 : polyEvalZ a xmax (-1) = (k : Int) - 2 * (S : Int) := by
    rw [polyEvalZ_neg_one_eq_a]
    omega
  have hstrict := (LPlus_vs_LMinus_strict_neg_and_cyclotomic_nondivisibility a xmax ha0 hidem hxmax_supp
    ⟨n, hn1, han1⟩).1 ⟨ha1, ha2, hLfix⟩
  have hpoly_neg : polyEvalZ a xmax (-1) < 0 := hstrict.2.1
  have hnowrap : ∀ d : Nat, d < D →
      2 * sum1ToZ (fun y => if (2 * y) % D = d then (a y : Int) else 0) xmax =
        2 * (if d % 2 = 0 ∧ d ≤ xmax then (a d : Int) else 0) +
        2 * (if d ≥ 1 ∧ (d - 1) % 6 = 3 ∧ (d - 1) / 3 ≤ xmax then (a ((d - 1) / 3) : Int) else 0) := by
    intro d hd
    have hm := LPlus_sum1ToZ_master a hxmax_supp hLfix (fun y => if (2 * y) % D = d then 1 else 0)
    have h2 : 2 * sum1ToZ (fun y => (if (2 * y) % D = d then (1 : Int) else 0) * (a y : Int)) xmax =
        2 * (sum1ToZ (fun x => if x % 2 = 0 then (if (2 * (x / 2)) % D = d then (1 : Int) else 0) * (a x : Int) else 0) xmax +
             sum1ToZ (fun m => if m % 2 = 1 then (if (2 * ((3 * m + 1) / 2)) % D = d then (1 : Int) else 0) * (a m : Int) else 0) xmax) := by
      rw [hm]
    rw [Int.mul_add, sum1ToZ_mul_left, sum1ToZ_mul_left, sum1ToZ_mul_left] at h2
    have hL : sum1ToZ (fun y => 2 * ((if (2 * y) % D = d then (1 : Int) else 0) * (a y : Int))) xmax =
        2 * sum1ToZ (fun y => if (2 * y) % D = d then (a y : Int) else 0) xmax := by
      rw [← sum1ToZ_mul_left]
      apply congrArg (fun t => 2 * t)
      apply sum1ToZ_congr; intro y _ _
      by_cases hy : (2 * y) % D = d <;> simp [hy]
    have hR1 : sum1ToZ (fun x => 2 * (if x % 2 = 0 then (if (2 * (x / 2)) % D = d then (1 : Int) else 0) * (a x : Int) else 0)) xmax =
        2 * (if d % 2 = 0 ∧ d ≤ xmax then (a d : Int) else 0) := by
      by_cases hd_cond : d % 2 = 0 ∧ d ≤ xmax
      · have hcoeff : coeffPoly a xmax d = (a d : Int) := by
          unfold coeffPoly
          by_cases hd0 : d = 0
          · subst hd0; simp [ha0]
          · rw [if_pos (by omega : 1 ≤ d ∧ d ≤ xmax)]
        rw [if_pos hd_cond, ← sum1ToZ_mul_left, ← hcoeff, ← sum1ToZ_indicator_eq_coeffPoly a xmax d]
        apply congrArg (fun t => 2 * t)
        apply sum1ToZ_congr; intro x hx1 hxM
        have hx_lt : x < D := by omega
        by_cases hx2 : x % 2 = 0
        · have h2x : 2 * (x / 2) = x := by omega
          rw [if_pos hx2, h2x, Nat.mod_eq_of_lt hx_lt]
          by_cases hxd : x = d <;> simp [hxd]
        · have hxd : x ≠ d := by omega
          simp [hx2, hxd]
      · rw [if_neg hd_cond, Int.mul_zero]
        have hz : sum1ToZ (fun x => 2 * (if x % 2 = 0 then (if (2 * (x / 2)) % D = d then (1 : Int) else 0) * (a x : Int) else 0)) xmax =
            sum1ToZ (fun _ => (0 : Int)) xmax := by
          apply sum1ToZ_congr; intro x hx1 hxM
          have hx_lt : x < D := by omega
          by_cases hx2 : x % 2 = 0
          · have h2x : 2 * (x / 2) = x := by omega
            have hxd : x ≠ d := by omega
            rw [if_pos hx2, h2x, Nat.mod_eq_of_lt hx_lt, if_neg hxd, Int.zero_mul, Int.mul_zero]
          · simp [hx2]
        rw [hz, sum1ToZ_zero_fn]
    have hR2 : sum1ToZ (fun m => 2 * (if m % 2 = 1 then (if (2 * ((3 * m + 1) / 2)) % D = d then (1 : Int) else 0) * (a m : Int) else 0)) xmax =
        2 * (if d ≥ 1 ∧ (d - 1) % 6 = 3 ∧ (d - 1) / 3 ≤ xmax then (a ((d - 1) / 3) : Int) else 0) := by
      by_cases hd_cond : d ≥ 1 ∧ (d - 1) % 6 = 3 ∧ (d - 1) / 3 ≤ xmax
      · have hcoeff : coeffPoly a xmax ((d - 1) / 3) = (a ((d - 1) / 3) : Int) := by
          unfold coeffPoly
          rw [if_pos (by omega : 1 ≤ (d - 1) / 3 ∧ (d - 1) / 3 ≤ xmax)]
        rw [if_pos hd_cond, ← sum1ToZ_mul_left, ← hcoeff, ← sum1ToZ_indicator_eq_coeffPoly a xmax ((d - 1) / 3)]
        apply congrArg (fun t => 2 * t)
        apply sum1ToZ_congr; intro m hm1 hmM
        have hm_lt : 3 * m + 1 < D := by omega
        by_cases hm2 : m % 2 = 1
        · have h2m : 2 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
          have hiff : 3 * m + 1 = d ↔ m = (d - 1) / 3 := by omega
          rw [if_pos hm2, h2m, Nat.mod_eq_of_lt hm_lt]
          by_cases hmd : m = (d - 1) / 3
          · rw [if_pos hmd, if_pos (hiff.mpr hmd), hmd, Int.one_mul]
          · rw [if_neg hmd, if_neg (fun h => hmd (hiff.mp h)), Int.zero_mul]
        · have hmd : m ≠ (d - 1) / 3 := by omega
          simp [hm2, hmd]
      · rw [if_neg hd_cond, Int.mul_zero]
        have hz : sum1ToZ (fun m => 2 * (if m % 2 = 1 then (if (2 * ((3 * m + 1) / 2)) % D = d then (1 : Int) else 0) * (a m : Int) else 0)) xmax =
            sum1ToZ (fun _ => (0 : Int)) xmax := by
          apply sum1ToZ_congr; intro m hm1 hmM
          have hm_lt : 3 * m + 1 < D := by omega
          by_cases hm2 : m % 2 = 1
          · have h2m : 2 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
            have hne : 3 * m + 1 ≠ d := by omega
            rw [if_pos hm2, h2m, Nat.mod_eq_of_lt hm_lt, if_neg hne, Int.zero_mul, Int.mul_zero]
          · simp [hm2]
        rw [hz, sum1ToZ_zero_fn]
    rw [hL, hR1, hR2] at h2
    exact h2
  exact ⟨xmax, ha0, ha1, ha2, hidem, hLfix, haxmax, hxmax_supp, hxmax_sq, h3x1_lt_D,
         hpoly1, hpoly_m1, hpoly_neg, hnowrap⟩

/-! ## Part S4-A2: Two-Adic AP Collapse, Two-Kernel Exclusion & Wider Defect Collapse -/

/-- `g` is eventually constant on some `2`-adic arithmetic progression `2^a * t + b` (`t ≥ N₀`). -/
def HasConstantTwoAdicAP {α : Type _} (g : Nat → α) : Prop :=
  ∃ (a b N₀ : Nat) (c : α), ∀ t : Nat, N₀ ≤ t → g (2 ^ a * t + b) = c

/-- `g` has finite `2`-kernel depth `≤ K`: every branch `(a, b)` (`b < 2^a`) equals
    some branch `(a', b')` with `a' ≤ K`, `b' < 2^{a'}` on all `n ≥ 1`. -/
def HasFiniteTwoKernelDepth {α : Type _} (K : Nat) (g : Nat → α) : Prop :=
  ∀ a b : Nat, b < 2 ^ a →
    ∃ a' b' : Nat, a' ≤ K ∧ b' < 2 ^ a' ∧
      ∀ n : Nat, 1 ≤ n → g (2 ^ a * n + b) = g (2 ^ a' * n + b')

/-- Synchronizing / constant `2`-kernel branch: `b < 2^a` and `g (2^a * t + b) = c` for `t ≥ N₀`. -/
def HasConstantTwoKernelBranch {α : Type _} (g : Nat → α) : Prop :=
  ∃ (a b N₀ : Nat) (c : α), b < 2 ^ a ∧ ∀ t : Nat, N₀ ≤ t → g (2 ^ a * t + b) = c

/-- Widened defect density bound `< 1 / (6 * P + 1)` (strictly wider than `16 * P`). -/
def HasWiderSmallDensityForPeriod (E : Nat → Prop) [DecidablePred E] (P : Nat) : Prop :=
  ∃ X₀ : Nat, ∀ X : Nat, X₀ ≤ X → (6 * P + 1) * countPred E X < X

/-- Progression-avoidance condition (allows positive-density defect sets up to density `1/2+`). -/
def HasProgressionAvoidance (E : Nat → Prop) (P : Nat) : Prop :=
  ∀ N₀ r : Nat, r < P →
    ∃ x : Nat, N₀ ≤ x ∧ 1 ≤ x ∧ x % P = r ∧
      ¬ E x ∧ ¬ E (2 * x) ∧ ¬ E (2 * x + 1) ∧ ¬ E (3 * x + 2)

/-! ### `S4-A2.1`: `2`-Adic AP Constancy Collapse & `2`-Kernel Exclusion -/

private theorem coupled_iter_pow2_s4 {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m) :
    ∀ a n : Nat, 1 ≤ n → g (2 ^ a * n) = g n := by
  intro a
  induction a with
  | zero => intro n _; simp
  | succ a ih =>
    intro n hn
    have hmul : 2 ^ (a + 1) * n = 2 * (2 ^ a * n) := by rw [Nat.pow_succ]; ac_rfl
    have hpos : 1 ≤ 2 ^ a * n := Nat.mul_pos (Nat.pow_pos (by decide)) hn
    rw [hmul, heven (2 ^ a * n) hpos, ih n hn]

private theorem twoAdic_factor_s4 : ∀ n : Nat, 1 ≤ n →
    ∃ v u : Nat, 1 ≤ u ∧ u % 2 = 1 ∧ n = 2 ^ v * u := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hev : n % 2 = 0
    · have hhalf_pos : 1 ≤ n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      obtain ⟨v, u, hu_pos, hu_odd, heq⟩ := ih (n / 2) hhalf_lt hhalf_pos
      refine ⟨v + 1, u, hu_pos, hu_odd, ?_⟩
      have h2 : n = 2 * (n / 2) := by omega
      rw [h2, heq, Nat.pow_succ]; ac_rfl
    · exact ⟨0, n, hn, by omega, by simp⟩

private theorem oddCount_succ_left_s4 (k n : Nat) :
    oddCount (k + 1) n = n % 2 + oddCount k (T n) := by
  induction k with
  | zero => simp [oddCount, parity, iterT]
  | succ k ih =>
    rw [oddCount, ih, oddCount]
    have hp : parity (k + 1) n = parity k (T n) := by rfl
    rw [hp]
    omega

private theorem iterT_affine_step (a : Nat) :
    ∀ t b : Nat, iterT a (2 ^ a * t + b) = 3 ^ oddCount a b * t + iterT a b := by
  induction a with
  | zero => intro t b; simp [iterT, oddCount]
  | succ a ih =>
    intro t b
    have hpow : 2 ^ (a + 1) * t + b = 2 * (2 ^ a * t + b / 2) + b % 2 := by
      rw [Nat.pow_succ, Nat.mul_right_comm]; omega
    by_cases hb : b % 2 = 0
    · have hT1 : T (2 ^ (a + 1) * t + b) = 2 ^ a * t + T b := by
        unfold T
        have hp : (2 ^ (a + 1) * t + b) % 2 = 0 := by rw [hpow, hb]; omega
        rw [if_pos hp, if_pos hb, hpow, hb]; omega
      rw [iterT, hT1, ih t (T b), oddCount_succ_left_s4 a b, hb, Nat.zero_add]
      rfl
    · have hb1 : b % 2 = 1 := by omega
      have hpow1 : 2 ^ (a + 1) * t + b = 2 * (2 ^ a * t + b / 2) + 1 := by
        rw [Nat.pow_succ, Nat.mul_right_comm]; omega
      have hT1 : T (2 ^ (a + 1) * t + b) = 2 ^ a * (3 * t) + T b := by
        unfold T
        have hp : (2 ^ (a + 1) * t + b) % 2 ≠ 0 := by rw [hpow1]; omega
        rw [if_neg hp, if_neg hb, hpow1]
        have h1 : (3 * (2 * (2 ^ a * t + b / 2) + 1) + 1) / 2 =
            3 * (2 ^ a * t + b / 2) + 2 := by omega
        have h2 : (3 * b + 1) / 2 = 3 * (b / 2) + 2 := by omega
        rw [h1, h2, Nat.mul_add]
        ac_rfl
      rw [iterT, hT1, ih (3 * t) (T b), oddCount_succ_left_s4 a b, hb1]
      have h3p : 3 ^ (1 + oddCount a (T b)) = 3 ^ oddCount a (T b) * 3 := by
        rw [Nat.add_comm 1, Nat.pow_succ]
      rw [h3p]
      change 3 ^ oddCount a (T b) * (3 * t) + iterT a (T b) =
          3 ^ oddCount a (T b) * 3 * t + iterT (a + 1) b
      rw [Nat.mul_assoc]
      rfl

private def oddCountMinus_s4 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => oddCountMinus_s4 k n + (iterTMinus k n) % 2

private theorem TMinus_pos_s4 {n : Nat} (hn : 1 ≤ n) : 1 ≤ TMinus n := by
  unfold TMinus
  by_cases hev : n % 2 = 0 <;> simp [hev] <;> omega

private theorem iterTMinus_pos_s4 (k : Nat) {n : Nat} (hn : 1 ≤ n) : 1 ≤ iterTMinus k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (TMinus_pos_s4 hn)

private theorem oddCountMinus_succ_left (k n : Nat) :
    oddCountMinus_s4 (k + 1) n = n % 2 + oddCountMinus_s4 k (TMinus n) := by
  induction k with
  | zero => simp [oddCountMinus_s4, iterTMinus]
  | succ k ih =>
    rw [oddCountMinus_s4, ih, oddCountMinus_s4]
    have hp : (iterTMinus (k + 1) n) % 2 = (iterTMinus k (TMinus n)) % 2 := by rfl
    rw [hp]
    omega

private theorem iterTMinus_affine_step (a : Nat) :
    ∀ t b : Nat, iterTMinus a (2 ^ a * t + b) = 3 ^ oddCountMinus_s4 a b * t + iterTMinus a b := by
  induction a with
  | zero => intro t b; simp [iterTMinus, oddCountMinus_s4]
  | succ a ih =>
    intro t b
    have hpow : 2 ^ (a + 1) * t + b = 2 * (2 ^ a * t + b / 2) + b % 2 := by
      rw [Nat.pow_succ, Nat.mul_right_comm]; omega
    by_cases hb : b % 2 = 0
    · have hT1 : TMinus (2 ^ (a + 1) * t + b) = 2 ^ a * t + TMinus b := by
        unfold TMinus
        have hp : (2 ^ (a + 1) * t + b) % 2 = 0 := by rw [hpow, hb]; omega
        rw [if_pos hp, if_pos hb, hpow, hb]; omega
      rw [iterTMinus, hT1, ih t (TMinus b), oddCountMinus_succ_left a b, hb, Nat.zero_add]
      rfl
    · have hb1 : b % 2 = 1 := by omega
      have hpow1 : 2 ^ (a + 1) * t + b = 2 * (2 ^ a * t + b / 2) + 1 := by
        rw [Nat.pow_succ, Nat.mul_right_comm]; omega
      have hT1 : TMinus (2 ^ (a + 1) * t + b) = 2 ^ a * (3 * t) + TMinus b := by
        unfold TMinus
        have hp : (2 ^ (a + 1) * t + b) % 2 ≠ 0 := by rw [hpow1]; omega
        rw [if_neg hp, if_neg hb, hpow1]
        have h1 : (3 * (2 * (2 ^ a * t + b / 2) + 1) - 1) / 2 =
            3 * (2 ^ a * t + b / 2) + 1 := by omega
        have h2 : (3 * b - 1) / 2 = 3 * (b / 2) + 1 := by omega
        rw [h1, h2, Nat.mul_add]
        ac_rfl
      rw [iterTMinus, hT1, ih (3 * t) (TMinus b), oddCountMinus_succ_left a b, hb1]
      rw [show 1 + oddCountMinus_s4 a (TMinus b) = oddCountMinus_s4 a (TMinus b) + 1 by omega, Nat.pow_succ]
      have hr : 3 ^ oddCountMinus_s4 a (TMinus b) * (3 * t) = 3 ^ oddCountMinus_s4 a (TMinus b) * 3 * t := by ac_rfl
      rw [hr]
      rfl

private theorem pow3_pos_s4 (k : Nat) : 1 ≤ 3 ^ k := Nat.pow_pos (by decide)

private theorem pow2_mod3_ne0 (k : Nat) : (2 ^ k) % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem pow2_lift_mod_pow3 (S : Nat) (hS : 1 ≤ S) :
    (2 ^ (2 * 3 ^ (S - 1))) % 3 ^ S = 1 ∧
    ∃ u : Nat, u % 3 ≠ 0 ∧ (2 ^ (2 * 3 ^ (S - 1))) % 3 ^ (S + 1) = 1 + u * 3 ^ S := by
  induction S with
  | zero => omega
  | succ S' ih =>
    cases S' with
    | zero =>
      refine ⟨by decide, 1, by decide, by decide⟩
    | succ S'' =>
      have hS1 : 1 ≤ S'' + 1 := by omega
      obtain ⟨_, u, hu3, hmod⟩ := ih hS1
      simp only [Nat.add_sub_cancel] at hmod
      let P := 2 * 3 ^ S''
      have hlt : 1 + u * 3 ^ (S'' + 1) < 3 ^ (S'' + 1 + 1) := by
        have hmod_lt : (2 ^ P) % 3 ^ (S'' + 1 + 1) < 3 ^ (S'' + 1 + 1) :=
          Nat.mod_lt _ (pow3_pos_s4 _)
        dsimp only [P] at hmod_lt
        rw [hmod] at hmod_lt
        exact hmod_lt
      let q := 2 ^ P / 3 ^ (S'' + 1 + 1)
      have h2P_eq : 2 ^ P = 1 + (u + 3 * q) * 3 ^ (S'' + 1) := by
        have hdiv : 3 ^ (S'' + 1 + 1) * q + (1 + u * 3 ^ (S'' + 1)) = 2 ^ P := by
          have := Nat.div_add_mod (2 ^ P) (3 ^ (S'' + 1 + 1))
          rw [hmod] at this
          exact this
        have h3pow : 3 ^ (S'' + 1 + 1) = 3 * 3 ^ (S'' + 1) := by
          conv => lhs; rw [Nat.pow_succ]
          ac_rfl
        rw [← hdiv, h3pow, Nat.add_mul]
        ac_rfl
      let A := u + 3 * q
      have hA3 : A % 3 ≠ 0 := by dsimp only [A]; omega
      let M := 3 ^ (S'' + 1)
      have hM_mul : M = 3 * 3 ^ S'' := by dsimp only [M]; rw [Nat.pow_succ]; ac_rfl
      have hM_sq : M * M = 3 ^ S'' * (3 * M) := by
        conv => lhs; lhs; rw [hM_mul]
        ac_rfl
      have hM_cb : M * M * M = 3 ^ (2 * S'') * (3 * (3 * M)) := by
        have h2S : 3 ^ (2 * S'') = 3 ^ S'' * 3 ^ S'' := by
          rw [show 2 * S'' = S'' + S'' by omega, Nat.pow_add]
        rw [h2S]
        calc M * M * M
            = (3 * 3 ^ S'') * (3 * 3 ^ S'') * M := by conv => lhs; lhs; rw [hM_mul]
          _ = 3 ^ S'' * 3 ^ S'' * (3 * (3 * M)) := by ac_rfl
      have hcube : (1 + A * M) ^ 3 = 1 + A * (3 * M) + (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) * (3 * (3 * M)) := by
        have h3pow_expand : (1 + A * M) ^ 3 =
            1 + 3 * (A * M) + 3 * (A ^ 2 * (M * M)) + A ^ 3 * (M * M * M) := by
          have h1 : (1 + A * M) ^ 3 = (1 + A * M) * (1 + A * M) * (1 + A * M) := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          have h2 : A ^ 2 = A * A := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          have h3 : A ^ 3 = A * A * A := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          have hsq_step : (1 + A * M) * (1 + A * M) = 1 + 2 * (A * M) + (A * M) * (A * M) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
          rw [h1, h2, h3, hsq_step]
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have h23 : 2 * (A * M) + A * M = 3 * (A * M) := by omega
          have hsq : 2 * (A * M) * (A * M) + (A * M) * (A * M) = 3 * (A * A * (M * M)) := by
            have haa : (A * M) * (A * M) = A * A * (M * M) := by ac_rfl
            rw [Nat.mul_assoc 2, haa]; omega
          have hcb : (A * M) * (A * M) * (A * M) = A * A * A * (M * M * M) := by ac_rfl
          rw [hcb]
          omega
        rw [h3pow_expand, hM_cb]
        have hmid : 3 * (A ^ 2 * (M * M)) = A ^ 2 * 3 ^ S'' * (3 * (3 * M)) := by
          rw [hM_sq]; ac_rfl
        have h3am : 3 * (A * M) = A * (3 * M) := by ac_rfl
        have hdist : (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) * (3 * (3 * M)) =
            A ^ 2 * 3 ^ S'' * (3 * (3 * M)) + A ^ 3 * 3 ^ (2 * S'') * (3 * (3 * M)) :=
          Nat.add_mul _ _ _
        rw [hmid, h3am, hdist]
        ac_rfl
      have hP_next : 2 * 3 ^ (S'' + 1 + 1 - 1) = 3 * P := by
        dsimp only [P]
        rw [show S'' + 1 + 1 - 1 = S'' + 1 by omega, Nat.pow_succ]
        ac_rfl
      have hpow_cube : 2 ^ (3 * P) = (2 ^ P) ^ 3 := by
        rw [Nat.mul_comm 3 P, Nat.pow_mul]
      rw [hP_next, hpow_cube, h2P_eq, hcube]
      have h3M_eq : 3 * M = 3 ^ (S'' + 1 + 1) := by
        dsimp only [M]
        conv => rhs; rw [Nat.pow_succ]
        ac_rfl
      have h9M_eq : 3 * (3 * M) = 3 ^ (S'' + 1 + 1 + 1) := by
        rw [h3M_eq]
        conv => rhs; rw [Nat.pow_succ]
        ac_rfl
      have hmod1 : (1 + A * (3 * M) + (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) * (3 * (3 * M))) % 3 ^ (S'' + 1 + 1) = 1 := by
        rw [h3M_eq]
        have hpow_step : 3 ^ (S'' + 1 + 1 + 1) = 3 * 3 ^ (S'' + 1 + 1) := by
          conv => lhs; rw [Nat.pow_succ]
          ac_rfl
        have hfac : 1 + A * 3 ^ (S'' + 1 + 1) +
            (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) * (3 * 3 ^ (S'' + 1 + 1)) =
            1 + (A + (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) * 3) * 3 ^ (S'' + 1 + 1) := by
          rw [Nat.add_mul A ((A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) * 3) (3 ^ (S'' + 1 + 1)),
              Nat.mul_assoc (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) 3 (3 ^ (S'' + 1 + 1))]
          ac_rfl
        rw [hfac, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by
          have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ S'' + 1 + 1 by omega)
          omega)]
      refine ⟨hmod1, A % 3, by omega, ?_⟩
      rw [h9M_eq, h3M_eq]
      have hA_split : A = A % 3 + 3 * (A / 3) := by omega
      have hpow_step : 3 ^ (S'' + 1 + 1 + 1) = 3 * 3 ^ (S'' + 1 + 1) := by
        conv => lhs; rw [Nat.pow_succ]
        ac_rfl
      have hfac2 : 1 + A * 3 ^ (S'' + 1 + 1) +
          (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) * 3 ^ (S'' + 1 + 1 + 1) =
          (1 + (A % 3) * 3 ^ (S'' + 1 + 1)) +
          ((A / 3) + (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S''))) * 3 ^ (S'' + 1 + 1 + 1) := by
        conv => lhs; lhs; rhs; lhs; rw [hA_split]
        rw [Nat.add_mul (A % 3) (3 * (A / 3)) (3 ^ (S'' + 1 + 1)),
            hpow_step,
            Nat.add_mul (A / 3) (A ^ 2 * 3 ^ S'' + A ^ 3 * 3 ^ (2 * S'')) (3 * 3 ^ (S'' + 1 + 1))]
        have h3a : 3 * (A / 3) * 3 ^ (S'' + 1 + 1) = (A / 3) * (3 * 3 ^ (S'' + 1 + 1)) := by ac_rfl
        rw [h3a]
        ac_rfl
      rw [hfac2, Nat.add_mul_mod_self_right]
      have hlt2 : 1 + (A % 3) * 3 ^ (S'' + 1 + 1) < 3 ^ (S'' + 1 + 1 + 1) := by
        rw [hpow_step]
        have : A % 3 ≤ 2 := by omega
        have hp : 1 ≤ 3 ^ (S'' + 1 + 1) := pow3_pos_s4 _
        have hm : (A % 3) * 3 ^ (S'' + 1 + 1) ≤ 2 * 3 ^ (S'' + 1 + 1) := Nat.mul_le_mul_right _ this
        omega
      rw [Nat.mod_eq_of_lt hlt2]

private theorem nat_lt3_cases (n : Nat) (hn : n < 3) : n = 0 ∨ n = 1 ∨ n = 2 := by omega

private theorem pow2_primitive_root_mod_pow3 (S : Nat) (hS : 1 ≤ S) :
    ∀ x : Nat, x % 3 ≠ 0 → ∃ k : Nat, (2 ^ k) % 3 ^ S = x % 3 ^ S := by
  induction S with
  | zero => omega
  | succ S' ih =>
    cases S' with
    | zero =>
      intro x hx
      have hrem : x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hrem with h1 | h2
      · exact ⟨0, by simp [h1]⟩
      · exact ⟨1, by simp [h2]⟩
    | succ S'' =>
      intro x hx
      have hS1 : 1 ≤ S'' + 1 := by omega
      obtain ⟨k, hk⟩ := ih hS1 x hx
      obtain ⟨_, u, hu3, hmod⟩ := pow2_lift_mod_pow3 (S'' + 1) hS1
      simp only [Nat.add_sub_cancel] at hmod
      let P := 2 * 3 ^ S''
      let M := 3 ^ (S'' + 1)
      have hM3 : 3 ^ (S'' + 1 + 1) = 3 * M := by
        dsimp only [M]
        conv => lhs; rw [Nat.pow_succ]
        ac_rfl
      have h2k_mod : (2 ^ k) % 3 ≠ 0 := pow2_mod3_ne0 k
      have hdiff_modM : (x % (3 * M)) % M = ((2 ^ k) % (3 * M)) % M := by
        have h1 : (x % (3 * M)) % M = x % M := Nat.mod_mod_of_dvd x (by exact ⟨3, by ac_rfl⟩)
        have h2 : ((2 ^ k) % (3 * M)) % M = (2 ^ k) % M := Nat.mod_mod_of_dvd (2 ^ k) (by exact ⟨3, by ac_rfl⟩)
        rw [h1, h2]; exact hk.symm
      have hpow_lin : ∀ t : Nat, ((2 ^ P) ^ t) % (3 * M) = (1 + t * u * M) % (3 * M) := by
        intro t
        induction t with
        | zero =>
          have h1 : 1 < 3 * M := by
            have := pow3_pos_s4 (S'' + 1)
            dsimp only [M]; omega
          simp [Nat.mod_eq_of_lt h1]
        | succ t iht =>
          rw [Nat.pow_succ, Nat.mul_mod ((2 ^ P) ^ t) (2 ^ P), iht]
          have h2P_mod : (2 ^ P) % (3 * M) = (1 + u * M) % (3 * M) := by
            rw [← hM3]
            dsimp only [P, M]
            rw [hmod]
            have hlt' : 1 + u * 3 ^ (S'' + 1) < 3 ^ (S'' + 1 + 1) := by
              have := Nat.mod_lt (2 ^ (2 * 3 ^ S'')) (pow3_pos_s4 (S'' + 1 + 1))
              rw [hmod] at this
              exact this
            exact (Nat.mod_eq_of_lt hlt').symm
          rw [h2P_mod, ← Nat.mul_mod]
          have hexp : (1 + t * u * M) * (1 + u * M) =
              (1 + (t + 1) * u * M) + (t * u * u) * (M * M) := by
            rw [Nat.add_mul 1 (t * u * M) (1 + u * M),
                Nat.mul_add 1 1 (u * M), Nat.mul_add (t * u * M) 1 (u * M),
                Nat.add_mul t 1 u]
            simp only [Nat.one_mul, Nat.mul_one]
            rw [Nat.add_mul (t * u) u M]
            ac_rfl
          have hMM : M * M = (3 ^ S'') * (3 * M) := by
            have hM_eq : M = 3 * 3 ^ S'' := by dsimp only [M]; rw [Nat.pow_succ]; ac_rfl
            conv => lhs; lhs; rw [hM_eq]
            ac_rfl
          have hM3_eq : (1 + (t + 1) * u * M) + (t * u * u) * (M * M) =
              (1 + (t + 1) * u * M) + (t * u * u * 3 ^ S'') * (3 * M) := by
            rw [hMM]; ac_rfl
          rw [hexp, hM3_eq, Nat.add_mul_mod_self_right]
      have hpow_t : ∀ t : Nat, (2 ^ (k + t * P)) % (3 * M) =
          ((2 ^ k) * (1 + t * u * M)) % (3 * M) := by
        intro t
        rw [Nat.pow_add, Nat.mul_comm t P, Nat.pow_mul, Nat.mul_mod, hpow_lin t, ← Nat.mul_mod]
      let r0 := (2 ^ k) % M
      have hq1 : (2 ^ k) % (3 * M) = r0 + (((2 ^ k) % (3 * M)) / M) * M := by
        have hdiv := Nat.div_add_mod (2 ^ k % (3 * M)) M
        have hrm : (2 ^ k % (3 * M)) % M = r0 := Nat.mod_mod_of_dvd (2 ^ k) ⟨3, by ac_rfl⟩
        rw [hrm, Nat.mul_comm M] at hdiv
        dsimp only [r0]; omega
      have hq2 : x % (3 * M) = r0 + ((x % (3 * M)) / M) * M := by
        have hdiv := Nat.div_add_mod (x % (3 * M)) M
        rw [hdiff_modM] at hdiv
        have hrm : (2 ^ k % (3 * M)) % M = r0 := Nat.mod_mod_of_dvd (2 ^ k) ⟨3, by ac_rfl⟩
        rw [hrm, Nat.mul_comm M] at hdiv
        dsimp only [r0]; omega
      let a1 := ((2 ^ k) % (3 * M)) / M
      let a2 := (x % (3 * M)) / M
      let d := (a2 + 3 - a1) % 3
      have ha1_lt : a1 < 3 := by
        dsimp only [a1]
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm M 3]
        exact Nat.mod_lt _ (by have := pow3_pos_s4 (S'' + 1); dsimp only [M]; omega)
      have ha2_lt : a2 < 3 := by
        dsimp only [a2]
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm M 3]
        exact Nat.mod_lt _ (by have := pow3_pos_s4 (S'' + 1); dsimp only [M]; omega)
      have hex_t : ∃ t : Nat, (2 ^ k * u * t) % 3 = d := by
        have hrem : (2 ^ k * u) % 3 = 1 ∨ (2 ^ k * u) % 3 = 2 := by
          have : (2 ^ k * u) % 3 ≠ 0 := by
            intro h0
            have hm := Nat.mul_mod (2 ^ k) u 3
            rw [h0] at hm
            have h1 : (2 ^ k) % 3 = 1 ∨ (2 ^ k) % 3 = 2 := by omega
            have h2 : u % 3 = 1 ∨ u % 3 = 2 := by omega
            rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> simp [h1, h2] at hm
          omega
        rcases hrem with h1 | h2
        · refine ⟨d, ?_⟩
          rw [Nat.mul_mod (2 ^ k * u) d 3, h1, Nat.one_mul, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 3)]
          dsimp only [d]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
        · refine ⟨(2 * d) % 3, ?_⟩
          rw [Nat.mul_mod (2 ^ k * u) ((2 * d) % 3) 3, h2]
          dsimp only [d]
          omega
      obtain ⟨t, ht⟩ := hex_t
      refine ⟨k + t * P, ?_⟩
      rw [hM3, hpow_t t]
      have hmul_expand : 2 ^ k * (1 + t * u * M) = 2 ^ k + (2 ^ k * u * t) * M := by
        rw [Nat.mul_add, Nat.mul_one]; ac_rfl
      rw [hmul_expand]
      have hsplit_2k : 2 ^ k = (2 ^ k % (3 * M)) + (2 ^ k / (3 * M)) * (3 * M) := by
        have hdiv := Nat.div_add_mod (2 ^ k) (3 * M)
        rw [Nat.mul_comm (3 * M)] at hdiv; omega
      have hsplit_t : 2 ^ k * u * t = d + 3 * ((2 ^ k * u * t) / 3) := by
        have hdiv := Nat.div_add_mod (2 ^ k * u * t) 3
        rw [ht] at hdiv; omega
      have hcomb : 2 ^ k + (2 ^ k * u * t) * M =
          (r0 + (a1 + d) * M) + (2 ^ k / (3 * M) + (2 ^ k * u * t) / 3) * (3 * M) := by
        conv => lhs; lhs; rw [hsplit_2k]
        conv => lhs; rhs; lhs; rw [hsplit_t]
        rw [hq1]
        change r0 + a1 * M + 2 ^ k / (3 * M) * (3 * M) + (d + 3 * ((2 ^ k * u * t) / 3)) * M = _
        rw [Nat.add_mul, Nat.add_mul]
        have h3M : 3 * ((2 ^ k * u * t) / 3) * M = ((2 ^ k * u * t) / 3) * (3 * M) := by ac_rfl
        rw [h3M, Nat.add_mul (2 ^ k / (3 * M)) ((2 ^ k * u * t) / 3) (3 * M)]
        ac_rfl
      rw [hcomb, Nat.add_mul_mod_self_right]
      have ha1d : (a1 + d) % 3 = a2 := by
        dsimp only [d]
        have ha1' := nat_lt3_cases a1 ha1_lt
        have ha2' := nat_lt3_cases a2 ha2_lt
        rcases ha1' with h1 | h1 | h1 <;> rcases ha2' with h2 | h2 | h2 <;> simp [h1, h2]
      have hsplit_a : a1 + d = a2 + 3 * ((a1 + d) / 3) := by
        have hdiv := Nat.div_add_mod (a1 + d) 3
        rw [ha1d] at hdiv; omega
      have hcomb2 : r0 + (a1 + d) * M = (r0 + a2 * M) + ((a1 + d) / 3) * (3 * M) := by
        conv => lhs; rhs; lhs; rw [hsplit_a]
        rw [Nat.add_mul]
        have h3M : 3 * ((a1 + d) / 3) * M = ((a1 + d) / 3) * (3 * M) := by ac_rfl
        rw [h3M]
        ac_rfl
      rw [hcomb2, Nat.add_mul_mod_self_right, ← hq2, Nat.mod_mod_of_dvd x (Nat.dvd_refl (3 * M))]

private theorem coupled_twoAdicAP_const_collapse_gen {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (step : Nat → Nat)
    (hstep_pos : ∀ x, 1 ≤ x → 1 ≤ step x)
    (hstep_inv : ∀ x, 1 ≤ x → g (step x) = g x)
    (hstep_odd_n3 : ∀ m : Nat, (step (2 * m + 1)) % 3 ≠ 0)
    (iterStep : Nat → Nat → Nat)
    (hiter_zero : ∀ x, iterStep 0 x = x)
    (hiter_succ : ∀ k x, iterStep (k + 1) x = iterStep k (step x))
    (iter_pos : ∀ k x, 1 ≤ x → 1 ≤ iterStep k x)
    (S_fn : Nat → Nat → Nat)
    (h_affine : ∀ a t b, iterStep a (2 ^ a * t + b) = 3 ^ (S_fn a b) * t + iterStep a b)
    (hS_pos : ∀ a b, 1 ≤ a → b % 2 = 1 → 1 ≤ S_fn a b)
    (hstep_3m : ∀ S r, 1 ≤ S → r % 2 = 1 →
      ∃ r1 : Nat, 1 ≤ r1 ∧ r1 % 3 ≠ 0 ∧ ∀ m : Nat, step (3 ^ S * (2 * m) + r) = 3 ^ (S + 1) * m + r1)
    (hap : HasConstantTwoAdicAP g) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  have hiter_inv : ∀ k x, 1 ≤ x → g (iterStep k x) = g x := by
    intro k
    induction k with
    | zero => intro x _; rw [hiter_zero]
    | succ k ih =>
      intro x hx
      rw [hiter_succ, ih (step x) (hstep_pos x hx), hstep_inv x hx]
  obtain ⟨a, b, N₀, c, hap_eq⟩ := hap
  let q := b / 2 ^ a
  let b' := b % 2 ^ a
  have hb'_lt : b' < 2 ^ a := Nat.mod_lt b (Nat.pow_pos (by decide))
  have hap' : ∀ t : Nat, N₀ + q ≤ t → g (2 ^ a * t + b') = c := by
    intro t ht
    have hsplit : 2 ^ a * t + b' = 2 ^ a * (t - q) + b := by
      have hdiv : q * 2 ^ a + b' = b := by
        dsimp only [q, b']; rw [Nat.mul_comm]; exact Nat.div_add_mod b (2 ^ a)
      have hsub : 2 ^ a * t = 2 ^ a * (t - q) + 2 ^ a * q := by
        rw [← Nat.mul_add, show (t - q) + q = t by omega]
      rw [hsub, Nat.add_assoc, Nat.mul_comm (2 ^ a) q, hdiv]
    rw [hsplit]
    exact hap_eq (t - q) (by omega)
  let N₁ := N₀ + q
  have hall_c : ∀ n : Nat, 1 ≤ n → g n = c := by
    by_cases hb0 : b' = 0
    · rw [hb0] at hap'
      intro n hn
      let k := N₁ + 1
      have h2k_ge : N₁ ≤ 2 ^ k * n := by
        have h1 : N₁ ≤ 2 ^ k := by
          have := pow2_gt_self_a k
          dsimp only [k] at this ⊢; omega
        exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hn)
      have hval := hap' (2 ^ k * n) h2k_ge
      rw [Nat.add_zero, ← Nat.mul_assoc, ← Nat.pow_add,
          coupled_iter_pow2_s4 g heven (a + k) n hn] at hval
      exact hval
    · have hb_pos : 1 ≤ b' := by omega
      obtain ⟨v, b₀, hb₀_pos, hb₀_odd, hbfac⟩ := twoAdic_factor_s4 b' hb_pos
      have hv_lt : v < a := by
        by_cases hle : a ≤ v
        · have hd : 2 ^ a ≤ 2 ^ v := Nat.pow_le_pow_right (by decide : 0 < 2) hle
          have hm : 2 ^ v ≤ 2 ^ v * b₀ := Nat.le_mul_of_pos_right _ hb₀_pos
          omega
        · omega
      let a' := a - v
      have ha'_pos : 1 ≤ a' := by omega
      have hap'' : ∀ t : Nat, N₁ ≤ t → g (2 ^ a' * t + b₀) = c := by
        intro t ht
        have hmul : 2 ^ a * t + b' = 2 ^ v * (2 ^ a' * t + b₀) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, show v + a' = a by omega, hbfac]
        have hpos : 1 ≤ 2 ^ a' * t + b₀ := by omega
        rw [← coupled_iter_pow2_s4 g heven v (2 ^ a' * t + b₀) hpos, ← hmul]
        exact hap' t ht
      let S := S_fn a' b₀
      let r := iterStep a' b₀
      have hS1 : 1 ≤ S := hS_pos a' b₀ ha'_pos hb₀_odd
      have hr1 : 1 ≤ r := iter_pos a' b₀ hb₀_pos
      have hap_3 : ∀ t : Nat, N₁ ≤ t → g (3 ^ S * t + r) = c := by
        intro t ht
        have hpos : 1 ≤ 2 ^ a' * t + b₀ := by omega
        rw [← hap'' t ht, ← hiter_inv a' (2 ^ a' * t + b₀) hpos, h_affine a' t b₀]
      obtain ⟨w, r₀, hr₀_pos, hr₀_odd, hrfac⟩ := twoAdic_factor_s4 r hr1
      have hap_3_odd : ∀ u : Nat, N₁ ≤ u → g (3 ^ S * u + r₀) = c := by
        intro u hu
        have h2w_pos : 1 ≤ 2 ^ w := Nat.pow_pos (by decide)
        have htu : N₁ ≤ 2 ^ w * u := Nat.le_trans hu (Nat.le_mul_of_pos_left u h2w_pos)
        have hval := hap_3 (2 ^ w * u) htu
        have heq : 3 ^ S * (2 ^ w * u) + r = 2 ^ w * (3 ^ S * u + r₀) := by
          rw [hrfac, Nat.mul_add]; ac_rfl
        rw [heq, coupled_iter_pow2_s4 g heven w (3 ^ S * u + r₀) (by omega)] at hval
        exact hval
      have hex_n3 : ∃ S₁ r₁ : Nat, 1 ≤ S₁ ∧ 1 ≤ r₁ ∧ r₁ % 3 ≠ 0 ∧
          ∀ m : Nat, N₁ ≤ m → g (3 ^ S₁ * m + r₁) = c := by
        by_cases hr3 : r₀ % 3 = 0
        · obtain ⟨r₁, hr₁_pos, hr₁_n3, hstep_eq⟩ := hstep_3m S r₀ hS1 hr₀_odd
          refine ⟨S + 1, r₁, by omega, hr₁_pos, hr₁_n3, fun m hm => ?_⟩
          have hm2 : N₁ ≤ 2 * m := by omega
          have hpos : 1 ≤ 3 ^ S * (2 * m) + r₀ := by omega
          have hg_eq := hstep_inv (3 ^ S * (2 * m) + r₀) hpos
          rw [hstep_eq m, hap_3_odd (2 * m) hm2] at hg_eq
          exact hg_eq
        · exact ⟨S, r₀, hS1, hr₀_pos, hr3, hap_3_odd⟩
      obtain ⟨S₁, r₁, hS₁_pos, hr₁_pos, hr₁_n3, hap_final⟩ := hex_n3
      have h_n3_c : ∀ n : Nat, 1 ≤ n → n % 3 ≠ 0 → g n = c := by
        intro n hn hn3
        obtain ⟨kn, hkn⟩ := pow2_primitive_root_mod_pow3 S₁ hS₁_pos n hn3
        obtain ⟨kr, hkr⟩ := pow2_primitive_root_mod_pow3 S₁ hS₁_pos r₁ hr₁_n3
        let P := 2 * 3 ^ (S₁ - 1)
        have hP_mod : (2 ^ P) % 3 ^ S₁ = 1 := (pow2_lift_mod_pow3 S₁ hS₁_pos).1
        have hP_pos : 1 ≤ P := by dsimp only [P]; have := pow3_pos_s4 (S₁ - 1); omega
        let M := kn + 3 ^ S₁ * N₁ + r₁ + 1
        let e := M * P - kn + kr
        have hMP_ge : kn ≤ M * P := by
          have h1 : kn ≤ M := by dsimp only [M]; omega
          have h2 : M ≤ M * P := Nat.le_mul_of_pos_right M hP_pos
          omega
        have he_ge : 3 ^ S₁ * N₁ + r₁ ≤ e := by
          have h1 : 3 ^ S₁ * N₁ + r₁ + kn ≤ M := by dsimp only [M]; omega
          have h2 : M ≤ M * P := Nat.le_mul_of_pos_right M hP_pos
          dsimp only [e]; omega
        have h2e_ge : 3 ^ S₁ * N₁ + r₁ ≤ 2 ^ e * n := by
          have hlt := pow2_gt_self_a e
          have hmul : 2 ^ e ≤ 2 ^ e * n := Nat.le_mul_of_pos_right _ hn
          omega
        have h2e_mod : (2 ^ e * n) % 3 ^ S₁ = r₁ % 3 ^ S₁ := by
          have h_add : kn + e = M * P + kr := by dsimp only [e]; omega
          have h_powM : (2 ^ (M * P)) % 3 ^ S₁ = 1 := by
            rw [Nat.pow_mul]
            clear h_add he_ge h2e_ge hMP_ge
            induction M with
            | zero =>
              have : 1 < 3 ^ S₁ := by
                have := Nat.pow_le_pow_right (by decide : 0 < 3) hS₁_pos; omega
              simp [Nat.mod_eq_of_lt this]
            | succ m ihm =>
              rw [Nat.pow_succ, Nat.mul_pow, Nat.mul_mod, ihm, hP_mod, Nat.mul_one, Nat.mod_eq_of_lt (by
                have := Nat.pow_le_pow_right (by decide : 0 < 3) hS₁_pos; omega)]
          have h_rhs : (2 ^ kr) % 3 ^ S₁ = (2 ^ (M * P + kr)) % 3 ^ S₁ := by
            rw [Nat.pow_add, Nat.mul_mod, h_powM, Nat.one_mul,
                Nat.mod_mod_of_dvd (2 ^ kr) (Nat.dvd_refl _)]
          rw [Nat.mul_mod, ← hkn, ← Nat.mul_mod, ← Nat.pow_add, Nat.add_comm e kn, h_add,
              ← h_rhs, hkr]
        have hdiv3 : (2 ^ e * n - r₁) % 3 ^ S₁ = 0 := by
          have hge_r : r₁ ≤ 2 ^ e * n := by omega
          have hs1 : (2 ^ e * n) = 3 ^ S₁ * (2 ^ e * n / 3 ^ S₁) + (2 ^ e * n) % 3 ^ S₁ := by
            have := Nat.div_add_mod (2 ^ e * n) (3 ^ S₁); omega
          have hs2 : r₁ = 3 ^ S₁ * (r₁ / 3 ^ S₁) + r₁ % 3 ^ S₁ := by
            have := Nat.div_add_mod r₁ (3 ^ S₁); omega
          have hq_ge : r₁ / 3 ^ S₁ ≤ 2 ^ e * n / 3 ^ S₁ := by
            apply (Nat.le_div_iff_mul_le (pow3_pos_s4 S₁)).mpr
            have hmul : (r₁ / 3 ^ S₁) * 3 ^ S₁ ≤ r₁ := by
              rw [Nat.mul_comm]; omega
            omega
          have hsub : 2 ^ e * n - r₁ = (2 ^ e * n / 3 ^ S₁ - r₁ / 3 ^ S₁) * 3 ^ S₁ := by
            have hmul_sub : (2 ^ e * n / 3 ^ S₁ - r₁ / 3 ^ S₁) * 3 ^ S₁ =
                3 ^ S₁ * (2 ^ e * n / 3 ^ S₁) - 3 ^ S₁ * (r₁ / 3 ^ S₁) := by
              have hle_m : 3 ^ S₁ * (r₁ / 3 ^ S₁) ≤ 3 ^ S₁ * (2 ^ e * n / 3 ^ S₁) :=
                Nat.mul_le_mul_left _ hq_ge
              have hadd_m : (2 ^ e * n / 3 ^ S₁ - r₁ / 3 ^ S₁) * 3 ^ S₁ + 3 ^ S₁ * (r₁ / 3 ^ S₁) =
                  3 ^ S₁ * (2 ^ e * n / 3 ^ S₁) := by
                rw [Nat.mul_comm (3 ^ S₁) (r₁ / 3 ^ S₁), ← Nat.add_mul,
                    show (2 ^ e * n / 3 ^ S₁ - r₁ / 3 ^ S₁) + r₁ / 3 ^ S₁ = 2 ^ e * n / 3 ^ S₁ by omega,
                    Nat.mul_comm]
              omega
            rw [hmul_sub]
            conv => lhs; lhs; rw [hs1]
            conv => lhs; rhs; rw [hs2]
            rw [h2e_mod]
            omega
          rw [hsub, Nat.mul_mod_left]
        let u := (2 ^ e * n - r₁) / 3 ^ S₁
        have hu_ge : N₁ ≤ u := by
          dsimp only [u]
          have h1 : 3 ^ S₁ * N₁ ≤ 2 ^ e * n - r₁ := by omega
          have h2 : N₁ * 3 ^ S₁ ≤ 2 ^ e * n - r₁ := by rw [Nat.mul_comm]; exact h1
          exact (Nat.le_div_iff_mul_le (pow3_pos_s4 S₁)).mpr h2
        have h2en_eq : 2 ^ e * n = 3 ^ S₁ * u + r₁ := by
          have hdiv := Nat.div_add_mod (2 ^ e * n - r₁) (3 ^ S₁)
          rw [hdiv3, Nat.add_zero] at hdiv
          dsimp only [u]
          omega
        rw [← coupled_iter_pow2_s4 g heven e n hn, h2en_eq]
        exact hap_final u hu_ge
      intro n hn
      obtain ⟨vn, w, hw_pos, hw_odd, hnu⟩ := twoAdic_factor_s4 n hn
      rw [hnu, coupled_iter_pow2_s4 g heven vn w hw_pos]
      by_cases hw3 : w % 3 = 0
      · let m := w / 2
        have hm_eq : w = 2 * m + 1 := by omega
        rw [← hstep_inv w hw_pos, hm_eq]
        exact h_n3_c (step (2 * m + 1)) (by rw [← hm_eq]; exact hstep_pos w hw_pos) (hstep_odd_n3 m)
      · exact h_n3_c w hw_pos hw3
  intro n hn
  rw [hall_c n hn, hall_c 1 (by decide)]

/-- **`S4-A2.1` (Part a)**: Any coupled `3n+1` Collatz sequence constant on ANY `2`-adic
    arithmetic progression `2^a * t + b` (`t ≥ N₀`) collapses globally on `Nat ≥ 1`. -/
theorem coupled_twoAdicAP_const_collapse {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2))
    (hap : HasConstantTwoAdicAP g) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  refine coupled_twoAdicAP_const_collapse_gen g heven T ?_ ?_ ?_ iterT ?_ ?_ ?_ oddCount ?_ ?_ ?_ hap
  · intro x hx; exact T_pos hx
  · intro x hx
    by_cases hev : x % 2 = 0
    · have h1 : T x = x / 2 := by unfold T; simp [hev]
      have h2 : x = 2 * (x / 2) := by omega
      rw [h1]; conv => rhs; rw [h2]
      exact (heven (x / 2) (by omega)).symm
    · have h1 : T x = 3 * (x / 2) + 2 := by unfold T; simp [hev]; omega
      have h2 : x = 2 * (x / 2) + 1 := by omega
      rw [h1]; conv => rhs; rw [h2]
      exact (hodd (x / 2)).symm
  · intro m; unfold T; simp [show (2 * m + 1) % 2 ≠ 0 by omega]; omega
  · intro x; rfl
  · intro k x; rfl
  · intro k x hx; exact iterT_pos k hx
  · exact iterT_affine_step
  · intro a b ha hb
    cases a with
    | zero => omega
    | succ a' =>
      rw [oddCount_succ_left_s4, hb]
      omega
  · intro S r hS hr
    refine ⟨3 * (r / 2) + 2, by omega, by omega, fun m => ?_⟩
    have hodd_x : (3 ^ S * (2 * m) + r) % 2 ≠ 0 := by
      have h3e : (3 ^ S * (2 * m)) % 2 = 0 := by
        rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ S) 2, Nat.mul_assoc]; omega
      omega
    unfold T
    rw [if_neg hodd_x, Nat.pow_succ]
    have hr_eq : r = 2 * (r / 2) + 1 := by omega
    have h3m_eq : 3 * (3 ^ S * (2 * m) + r) + 1 = 2 * (3 ^ S * 3 * m + (3 * (r / 2) + 2)) := by
      have h3s : 3 * (3 ^ S * (2 * m)) = 2 * (3 ^ S * 3 * m) := by ac_rfl
      rw [hr_eq, Nat.mul_add, Nat.mul_add, h3s]
      omega
    rw [h3m_eq, Nat.mul_div_right _ (by decide)]

/-- **`S4-A2.1` (Part b)**: Exact `3n-1` twin version — any `TMinus`-coupled sequence
    constant on ANY `2`-adic arithmetic progression collapses globally on `Nat ≥ 1`. -/
theorem tminus_twoAdicAP_const_collapse {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 1))
    (hap : HasConstantTwoAdicAP g) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  refine coupled_twoAdicAP_const_collapse_gen g heven TMinus ?_ ?_ ?_ iterTMinus ?_ ?_ ?_ oddCountMinus_s4 ?_ ?_ ?_ hap
  · intro x hx; exact TMinus_pos_s4 hx
  · intro x hx
    by_cases hev : x % 2 = 0
    · have h1 : TMinus x = x / 2 := by unfold TMinus; simp [hev]
      have h2 : x = 2 * (x / 2) := by omega
      rw [h1]; conv => rhs; rw [h2]
      exact (heven (x / 2) (by omega)).symm
    · have h1 : TMinus x = 3 * (x / 2) + 1 := by unfold TMinus; simp [hev]; omega
      have h2 : x = 2 * (x / 2) + 1 := by omega
      rw [h1]; conv => rhs; rw [h2]
      exact (hodd (x / 2)).symm
  · intro m; unfold TMinus; simp [show (2 * m + 1) % 2 ≠ 0 by omega]; omega
  · intro x; rfl
  · intro k x; rfl
  · intro k x hx; exact iterTMinus_pos_s4 k hx
  · exact iterTMinus_affine_step
  · intro a b ha hb
    cases a with
    | zero => omega
    | succ a' =>
      rw [oddCountMinus_succ_left, hb]
      omega
  · intro S r hS hr
    refine ⟨3 * (r / 2) + 1, by omega, by omega, fun m => ?_⟩
    have hodd_x : (3 ^ S * (2 * m) + r) % 2 ≠ 0 := by
      have h3e : (3 ^ S * (2 * m)) % 2 = 0 := by
        rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ S) 2, Nat.mul_assoc]; omega
      omega
    unfold TMinus
    rw [if_neg hodd_x, Nat.pow_succ]
    have hr_eq : r = 2 * (r / 2) + 1 := by omega
    have h3m_eq : 3 * (3 ^ S * (2 * m) + r) - 1 = 2 * (3 ^ S * 3 * m + (3 * (r / 2) + 1)) := by
      have h3s : 3 * (3 ^ S * (2 * m)) = 2 * (3 ^ S * 3 * m) := by ac_rfl
      rw [hr_eq, Nat.mul_add, Nat.mul_add, h3s]
      omega
    rw [h3m_eq, Nat.mul_div_right _ (by decide)]

/-- **`S4-A2.1` (Part b, `G_5` separation)**: `G_5` (`TMinusDiffEq` live non-constant witness)
    is NOT constant on any `2`-adic arithmetic progression `2^a * t + b` (`t ≥ N₀`). -/
theorem tminus_G5_no_constant_twoAdicAP :
    ∃ g : FPS3, g 0 = 0 ∧ FPS3.TMinusDiffEq g ∧ g 5 ≠ g 1 ∧
      ∀ (a b N₀ : Nat) (c : Fin 3), ∃ t : Nat, N₀ ≤ t ∧ g (2 ^ a * t + b) ≠ c := by
  classical
  let InBasin5 : Nat → Prop := fun x => ∃ k : Nat, iterTMinus k x = 5
  let g : FPS3 := fun x => if x = 0 then 0 else if InBasin5 x then 1 else 0
  have hTMinus_even : ∀ m, TMinus (2 * m) = m := by
    intro m; unfold TMinus; simp
  have hTMinus_odd : ∀ m, TMinus (2 * m + 1) = 3 * m + 1 := by
    intro m; unfold TMinus; simp [show (2 * m + 1) % 2 ≠ 0 by omega]; omega
  have hInv : ∀ x, InBasin5 (TMinus x) ↔ InBasin5 x := by
    intro x
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k + 1, hk⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero =>
        simp [iterTMinus] at hk
        subst hk
        exact ⟨2, by decide⟩
      | succ k' =>
        exact ⟨k', hk⟩
  have heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m := by
    intro m hm
    have h2m0 : 2 * m ≠ 0 := by omega
    have hm0 : m ≠ 0 := by omega
    simp only [g, h2m0, hm0, ite_false]
    have hiff : InBasin5 (2 * m) ↔ InBasin5 m := by
      have := hInv (2 * m); rw [hTMinus_even] at this; exact this.symm
    by_cases h : InBasin5 m
    · simp [h, hiff.mpr h]
    · have hn : ¬ InBasin5 (2 * m) := fun h2 => h (hiff.mp h2)
      simp [h, hn]
  have hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 1) := by
    intro m
    have h1 : 2 * m + 1 ≠ 0 := by omega
    have h2 : 3 * m + 1 ≠ 0 := by omega
    simp only [g, h1, h2, ite_false]
    have hiff : InBasin5 (2 * m + 1) ↔ InBasin5 (3 * m + 1) := by
      have := hInv (2 * m + 1); rw [hTMinus_odd] at this; exact this.symm
    by_cases h : InBasin5 (3 * m + 1)
    · simp [h, hiff.mpr h]
    · have hn : ¬ InBasin5 (2 * m + 1) := fun h2 => h (hiff.mp h2)
      simp [h, hn]
  have h1_not_5 : ¬ InBasin5 1 := by
    rintro ⟨k, hk⟩
    have hfix1 : ∀ j, iterTMinus j 1 = 1 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        have hT1 : TMinus 1 = 1 := by decide
        simpa [iterTMinus, hT1] using ih
    rw [hfix1 k] at hk
    omega
  have h5_in_5 : InBasin5 5 := ⟨0, rfl⟩
  have h5_ne_1 : g 5 ≠ g 1 := by simp [g, h5_in_5, h1_not_5]
  refine ⟨g, rfl, FPS3.tminusDiffEq_of_coupled g rfl heven hodd, h5_ne_1, ?_⟩
  intro a b N₀ c
  apply Classical.byContradiction
  intro hno
  have hall : ∀ t : Nat, N₀ ≤ t → g (2 ^ a * t + b) = c := fun t ht => by
    by_cases heq : g (2 ^ a * t + b) = c
    · exact heq
    · exfalso; exact hno ⟨t, ht, heq⟩
  have h5eq1 := tminus_twoAdicAP_const_collapse g heven hodd ⟨a, b, N₀, c, hall⟩ 5 (by decide)
  exact h5_ne_1 h5eq1

/-- **`S4-A2.1` (Part c)**: Synchronizing / constant-branch `2`-kernel exclusion
    specialized to `FPS2.CollatzEq`, `FPS3.CollatzDiffEq`, `FPSZ.Char0CollatzEq`, and
    `CartierMahler.IsFixedShift`. -/
theorem dualChar_synchronizing_twoKernel_collapse :
    (∀ g : FPS2, g 0 = false → FPS2.CollatzEq g → HasConstantTwoKernelBranch g → ∀ n, 1 ≤ n → g n = g 1) ∧
    (∀ g : FPS3, g 0 = 0 → FPS3.CollatzDiffEq g → HasConstantTwoKernelBranch g → ∀ n, 1 ≤ n → g n = g 1) ∧
    (∀ a : FPSZ, a 0 = 0 → FPSZ.Char0CollatzEq a → HasConstantTwoKernelBranch a → ∀ n, 1 ≤ n → a n = a 1) ∧
    (∀ F : FPS3, CartierMahler.IsFixedShift F → HasConstantTwoKernelBranch (fun k => F (k + 1)) →
      ∀ n, 1 ≤ n → F (n + 1) = F 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg0 heq ⟨a, b, N₀, c, _, hconst⟩
    have hinv : IsTInvariant (fun n => g n = true) := (FPS2.collatzEq_iff_isTInvariant g hg0).mp heq
    have hc := (isTInvariant_iff_coupled (fun n => g n = true)).mp hinv
    have heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m := by
      intro m hm; have hiff := hc.1 m hm
      cases h2 : g (2 * m) <;> cases h1 : g m <;> simp [h2, h1] at hiff ⊢
    have hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2) := by
      intro m; have hiff := hc.2 m
      cases h2 : g (2 * m + 1) <;> cases h1 : g (3 * m + 2) <;> simp [h2, h1] at hiff ⊢
    exact coupled_twoAdicAP_const_collapse g heven hodd ⟨a, b, N₀, c, hconst⟩
  · intro g hg0 heq ⟨a, b, N₀, c, _, hconst⟩
    have hc := (FPS3.collatzDiffEq_iff_coupled g hg0).mp heq
    exact coupled_twoAdicAP_const_collapse g hc.1 hc.2 ⟨a, b, N₀, c, hconst⟩
  · intro a ha0 heq ⟨ka, kb, N₀, c, _, hconst⟩
    have hc := (FPSZ.char0Eq_iff_coupled a ha0).mp heq
    exact coupled_twoAdicAP_const_collapse a hc.1 hc.2 ⟨ka, kb, N₀, c, hconst⟩
  · intro F hfix ⟨a, b, N₀, c, _, hconst⟩
    rcases hfix with ⟨hF0, hF1, hM⟩
    have hc := (CartierMahler.isFixedShift_iff_coupled F hF0 hF1).mp ⟨hF0, hF1, hM⟩
    let g : Nat → Fin 3 := fun k => F (k + 1)
    have heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m := fun m hm => hc.1 m hm
    have hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2) := by
      intro m; dsimp only [g]
      have h1 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
      have h2 : 3 * m + 2 + 1 = 3 * m + 3 := by omega
      rw [h1, h2]; exact hc.2 m
    exact coupled_twoAdicAP_const_collapse g heven hodd ⟨a, b, N₀, c, hconst⟩

/-- **`S4-A2.1` (Part d)**: Unconditional depth `K ≤ 2` `2`-kernel exclusion (no constant branch
    needed — rules out Thue–Morse-style alternating `2`-kernels for `3n+1`). -/
theorem coupled_depth2_twoKernel_collapse {α : Type _} (g : Nat → α)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2))
    (hker : HasFiniteTwoKernelDepth 2 g) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  have hg2 : g 2 = g 1 := heven 1 (by decide)
  have hg4 : g 4 = g 1 := by rw [show (4 : Nat) = 2 * 2 by rfl, heven 2 (by decide), hg2]
  have hg8 : g 8 = g 1 := by rw [show (8 : Nat) = 2 * 4 by rfl, heven 4 (by decide), hg4]
  have hg5 : g 5 = g 1 := by rw [show (5 : Nat) = 2 * 2 + 1 by rfl, hodd 2, hg8]
  have hg3 : g 3 = g 1 := by rw [show (3 : Nat) = 2 * 1 + 1 by rfl, hodd 1, hg5]
  have hg6 : g 6 = g 1 := by rw [show (6 : Nat) = 2 * 3 by rfl, heven 3 (by decide), hg3]
  have hg10 : g 10 = g 1 := by rw [show (10 : Nat) = 2 * 5 by rfl, heven 5 (by decide), hg5]
  have hg20 : g 20 = g 1 := by rw [show (20 : Nat) = 2 * 10 by rfl, heven 10 (by decide), hg10]
  have hg13 : g 13 = g 1 := by rw [show (13 : Nat) = 2 * 6 + 1 by rfl, hodd 6, hg20]
  have hg26 : g 26 = g 1 := by rw [show (26 : Nat) = 2 * 13 by rfl, heven 13 (by decide), hg13]
  have hg17 : g 17 = g 1 := by rw [show (17 : Nat) = 2 * 8 + 1 by rfl, hodd 8, hg26]
  have hg11 : g 11 = g 1 := by rw [show (11 : Nat) = 2 * 5 + 1 by rfl, hodd 5, hg17]
  have hg7 : g 7 = g 1 := by rw [show (7 : Nat) = 2 * 3 + 1 by rfl, hodd 3, hg11]
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hlt8 : n < 8
    · have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rfl
      · exact hg2
      · exact hg3
      · exact hg4
      · exact hg5
      · exact hg6
      · exact hg7
    · let q := n / 8
      let b := n % 8
      have hq1 : 1 ≤ q := by dsimp only [q]; omega
      have hb_lt : b < 2 ^ 3 := by dsimp only [b]; omega
      have hn_eq : n = 2 ^ 3 * q + b := by dsimp only [q, b]; omega
      obtain ⟨a', b', ha', hb', hbranch⟩ := hker 3 b hb_lt
      have heq := hbranch q hq1
      have h2a_le : 2 ^ a' ≤ 4 := by
        have : a' = 0 ∨ a' = 1 ∨ a' = 2 := by omega
        rcases this with rfl|rfl|rfl <;> decide
      have h1_le : 1 ≤ 2 ^ a' * q + b' := by
        have hmul_pos : 1 ≤ 2 ^ a' * q := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hq1
        omega
      have hlt_n : 2 ^ a' * q + b' < n := by
        have hmul : 2 ^ a' * q ≤ 4 * q := Nat.mul_le_mul_right q h2a_le
        have hn_eq' : n = 8 * q + b := by dsimp only [q, b]; omega
        omega
      rw [hn_eq, heq]
      exact ih (2 ^ a' * q + b') hlt_n h1_le

/-! ### `S4-A2.2`: Widened Defect Density (`< 1/(6P + 1)`) & Positive-Density AP-Escape Collapse -/

private theorem gper_step_mul_s4 {α : Type _} (g_per : Nat → α) {P N₀ : Nat}
    (hper : ∀ n : Nat, N₀ ≤ n → g_per (n + P) = g_per n) :
    ∀ t n : Nat, N₀ ≤ n → g_per (n + t * P) = g_per n := by
  intro t
  induction t with
  | zero => intro n _; simp
  | succ t ih =>
    intro n hn
    have hadd : n + (t + 1) * P = (n + t * P) + P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hadd, hper (n + t * P) (by omega), ih n hn]

private theorem coupled_quasiPeriodic_background_collapse_of_avoid {α : Type _}
    (g g_per : Nat → α) (P N₀ : Nat) (E : Nat → Prop)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2))
    (hqp : IsQuasiPeriodicWithDefect g g_per P N₀ E)
    (heven_avoid : ∀ r : Nat, r < P →
      ∃ x : Nat, N₀ ≤ x ∧ 1 ≤ x ∧ x % P = r ∧ ¬ E x ∧ ¬ E (2 * x))
    (hodd_avoid : ∀ r : Nat, r < P →
      ∃ x : Nat, N₀ ≤ x ∧ 1 ≤ x ∧ x % P = r ∧ ¬ E (2 * x + 1) ∧ ¬ E (3 * x + 2)) :
    ∃ c : α, (∀ n : Nat, N₀ ≤ n → g_per n = c) ∧
             (∀ n : Nat, N₀ ≤ n → ¬ E n → g n = c) := by
  rcases hqp with ⟨hP, hper, hagree⟩
  let h : Nat → α := fun n => g_per (n + N₀ * P)
  have hN₀_le_NP : N₀ ≤ N₀ * P := Nat.le_mul_of_pos_right N₀ hP
  have hh_per : ∀ n : Nat, 0 ≤ n → h (n + P) = h n := by
    intro n _
    dsimp only [h]
    rw [show (n + P) + N₀ * P = (n + N₀ * P) + P by omega]
    exact hper (n + N₀ * P) (by omega)
  have hh_even : ∀ m : Nat, 1 ≤ m → h (2 * m) = h m := by
    intro m hm
    obtain ⟨x, hx_N, hx_pos, hx_mod, hn0, hn1⟩ := heven_avoid (m % P) (Nat.mod_lt m hP)
    have hx_eq : x = m % P + (x / P) * P := by
      have := Nat.div_add_mod x P
      rw [Nat.mul_comm, hx_mod] at this; omega
    have hm_eq : m = m % P + (m / P) * P := by
      have := Nat.div_add_mod m P
      rw [Nat.mul_comm] at this; omega
    have h_hx : h m = g_per x := by
      dsimp only [h]
      have heq1 : m + N₀ * P = (m % P + N₀ * P) + (m / P) * P := by
        calc m + N₀ * P = m % P + (m / P) * P + N₀ * P := by rw [← hm_eq]
          _ = (m % P + N₀ * P) + (m / P) * P := by omega
      have heq2 : x + N₀ * P = (m % P + N₀ * P) + (x / P) * P := by
        calc x + N₀ * P = m % P + (x / P) * P + N₀ * P := by rw [← hx_eq]
          _ = (m % P + N₀ * P) + (x / P) * P := by omega
      have ha := gper_step_mul_s4 g_per hper (m / P) (m % P + N₀ * P) (by omega)
      have hb := gper_step_mul_s4 g_per hper (x / P) (m % P + N₀ * P) (by omega)
      have hc := gper_step_mul_s4 g_per hper N₀ x hx_N
      rw [← heq1] at ha
      rw [← heq2] at hb
      rw [ha, ← hb, hc]
    have h_h2x : h (2 * m) = g_per (2 * x) := by
      dsimp only [h]
      have heq1 : 2 * m + N₀ * P = (2 * (m % P) + N₀ * P) + (2 * (m / P)) * P := by
        have : 2 * m = 2 * (m % P) + (2 * (m / P)) * P := by
          conv => lhs; rw [hm_eq]
          rw [Nat.mul_add, Nat.mul_assoc]
        omega
      have heq2 : 2 * x + N₀ * P = (2 * (m % P) + N₀ * P) + (2 * (x / P)) * P := by
        have : 2 * x = 2 * (m % P) + (2 * (x / P)) * P := by
          conv => lhs; rw [hx_eq]
          rw [Nat.mul_add, Nat.mul_assoc]
        omega
      have ha := gper_step_mul_s4 g_per hper (2 * (m / P)) (2 * (m % P) + N₀ * P) (by omega)
      have hb := gper_step_mul_s4 g_per hper (2 * (x / P)) (2 * (m % P) + N₀ * P) (by omega)
      have hc := gper_step_mul_s4 g_per hper N₀ (2 * x) (by omega)
      rw [← heq1] at ha
      rw [← heq2] at hb
      rw [ha, ← hb, hc]
    rw [h_h2x, h_hx, ← hagree (2 * x) (by omega) hn1, ← hagree x hx_N hn0, heven x hx_pos]
  have hh_odd : ∀ m : Nat, h (2 * m + 1) = h (3 * m + 2) := by
    intro m
    obtain ⟨x, hx_N, _, hx_mod, hn2, hn3⟩ := hodd_avoid (m % P) (Nat.mod_lt m hP)
    have hx_eq : x = m % P + (x / P) * P := by
      have := Nat.div_add_mod x P
      rw [Nat.mul_comm, hx_mod] at this; omega
    have hm_eq : m = m % P + (m / P) * P := by
      have := Nat.div_add_mod m P
      rw [Nat.mul_comm] at this; omega
    have h_h2x1 : h (2 * m + 1) = g_per (2 * x + 1) := by
      dsimp only [h]
      have heq1 : (2 * m + 1) + N₀ * P = (2 * (m % P) + 1 + N₀ * P) + (2 * (m / P)) * P := by
        have : 2 * m + 1 = 2 * (m % P) + 1 + (2 * (m / P)) * P := by
          conv => lhs; lhs; rw [hm_eq]
          rw [Nat.mul_add, Nat.mul_assoc]; omega
        omega
      have heq2 : (2 * x + 1) + N₀ * P = (2 * (m % P) + 1 + N₀ * P) + (2 * (x / P)) * P := by
        have : 2 * x + 1 = 2 * (m % P) + 1 + (2 * (x / P)) * P := by
          conv => lhs; lhs; rw [hx_eq]
          rw [Nat.mul_add, Nat.mul_assoc]; omega
        omega
      have ha := gper_step_mul_s4 g_per hper (2 * (m / P)) (2 * (m % P) + 1 + N₀ * P) (by omega)
      have hb := gper_step_mul_s4 g_per hper (2 * (x / P)) (2 * (m % P) + 1 + N₀ * P) (by omega)
      have hc := gper_step_mul_s4 g_per hper N₀ (2 * x + 1) (by omega)
      rw [← heq1] at ha
      rw [← heq2] at hb
      rw [ha, ← hb, hc]
    have h_h3x2 : h (3 * m + 2) = g_per (3 * x + 2) := by
      dsimp only [h]
      have heq1 : (3 * m + 2) + N₀ * P = (3 * (m % P) + 2 + N₀ * P) + (3 * (m / P)) * P := by
        have : 3 * m + 2 = 3 * (m % P) + 2 + (3 * (m / P)) * P := by
          conv => lhs; lhs; rw [hm_eq]
          rw [Nat.mul_add, Nat.mul_assoc]; omega
        omega
      have heq2 : (3 * x + 2) + N₀ * P = (3 * (m % P) + 2 + N₀ * P) + (3 * (x / P)) * P := by
        have : 3 * x + 2 = 3 * (m % P) + 2 + (3 * (x / P)) * P := by
          conv => lhs; lhs; rw [hx_eq]
          rw [Nat.mul_add, Nat.mul_assoc]; omega
        omega
      have ha := gper_step_mul_s4 g_per hper (3 * (m / P)) (3 * (m % P) + 2 + N₀ * P) (by omega)
      have hb := gper_step_mul_s4 g_per hper (3 * (x / P)) (3 * (m % P) + 2 + N₀ * P) (by omega)
      have hc := gper_step_mul_s4 g_per hper N₀ (3 * x + 2) (by omega)
      rw [← heq1] at ha
      rw [← heq2] at hb
      rw [ha, ← hb, hc]
    rw [h_h2x1, h_h3x2, ← hagree (2 * x + 1) (by omega) hn2, ← hagree (3 * x + 2) (by omega) hn3,
        hodd x]
  have hconst := coupled_eventuallyPeriodic_const h hh_even hh_odd hP hh_per
  refine ⟨h 1, ?_, ?_⟩
  · intro n hn
    have heq := gper_step_mul_s4 g_per hper (N₀ + 1) n hn
    have hge : 1 ≤ n + (N₀ + 1) * P - N₀ * P := by
      have : P ≤ (N₀ + 1) * P - N₀ * P := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hsplit : n + (N₀ + 1) * P = (n + (N₀ + 1) * P - N₀ * P) + N₀ * P := by
      have : N₀ * P ≤ (N₀ + 1) * P := Nat.mul_le_mul_right P (by omega)
      omega
    rw [← heq, hsplit]
    exact hconst _ hge
  · intro n hn hne
    rw [hagree n hn hne]
    have heq := gper_step_mul_s4 g_per hper (N₀ + 1) n hn
    have hge : 1 ≤ n + (N₀ + 1) * P - N₀ * P := by
      have : P ≤ (N₀ + 1) * P - N₀ * P := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hsplit : n + (N₀ + 1) * P = (n + (N₀ + 1) * P - N₀ * P) + N₀ * P := by
      have : N₀ * P ≤ (N₀ + 1) * P := Nat.mul_le_mul_right P (by omega)
      omega
    rw [← heq, hsplit]
    exact hconst _ hge

private theorem countPred_mono_s4 (E : Nat → Prop) [DecidablePred E] :
    ∀ {X Y : Nat}, X ≤ Y → countPred E X ≤ countPred E Y := by
  intro X Y hXY
  induction Y with
  | zero =>
    have : X = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ Y ih =>
    rcases Nat.eq_or_lt_of_le hXY with heq | hlt
    · subst heq; exact Nat.le_refl _
    · have := ih (by omega)
      simp only [countPred]; omega

private theorem sum0To_inc_le_countPred_s4 (E : Nat → Prop) [DecidablePred E]
    (f : Nat → Nat) (hf_inc : ∀ t : Nat, f t < f (t + 1)) :
    ∀ (B T : Nat), (∀ t : Nat, t < T → f t < B) →
      sum0ToA (fun t => if E (f t) then 1 else 0) T ≤ countPred E B := by
  intro B
  induction B with
  | zero =>
    intro T hlt
    cases T with
    | zero => simp [sum0ToA]
    | succ T => exfalso; exact Nat.not_lt_zero _ (hlt 0 (by omega))
  | succ B ih =>
    intro T hlt
    cases T with
    | zero => simp [sum0ToA]
    | succ T =>
      have hf_all_lt : ∀ t : Nat, t < T → f t < B := by
        intro t ht
        have hstep : f t < f T := by
          have hgen : ∀ d : Nat, f t < f (t + d + 1) := by
            intro d
            induction d with
            | zero => exact hf_inc t
            | succ d ihd => exact Nat.lt_trans ihd (hf_inc (t + d + 1))
          have hTd : T = t + (T - t - 1) + 1 := by omega
          rw [hTd]; exact hgen (T - t - 1)
        have hTB : f T < B + 1 := hlt T (by omega)
        omega
      have hTB : f T ≤ B := by have := hlt T (by omega); omega
      rcases Nat.lt_or_eq_of_le hTB with hltB | heqB
      · have hle := ih (T + 1) (fun t ht => by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h1 | h2
          · exact hf_all_lt t h1
          · rw [h2]; exact hltB)
        exact Nat.le_trans hle (countPred_mono_s4 E (by omega))
      · have hle := ih T hf_all_lt
        simp only [sum0ToA, countPred, heqB]
        omega

private theorem sum0ToA_add (f g : Nat → Nat) (T : Nat) :
    sum0ToA (fun t => f t + g t) T = sum0ToA f T + sum0ToA g T := by
  induction T with
  | zero => rfl
  | succ T ih => simp only [sum0ToA, ih]; omega

private theorem sum0ToA_pigeonhole (f : Nat → Nat) (T : Nat)
    (hf : ∀ t : Nat, t < T → 1 ≤ f t) :
    T ≤ sum0ToA f T := by
  induction T with
  | zero => simp [sum0ToA]
  | succ T ih =>
    simp only [sum0ToA]
    have := ih (fun t ht => hf t (by omega))
    have := hf T (by omega)
    omega

private theorem two_even_avoid_defect (E : Nat → Prop) [DecidablePred E]
    {P : Nat} (hden : HasWiderSmallDensityForPeriod E P) (hP : 1 ≤ P) (N₀ r : Nat) (hr : r < P) :
    ∃ x : Nat, N₀ ≤ x ∧ 1 ≤ x ∧ x % P = r ∧ ¬ E x ∧ ¬ E (2 * x) := by
  obtain ⟨X₀, hX₀⟩ := hden
  let base := r + (N₀ + 1) * P
  let T := max X₀ (4 * base + 2)
  let B := 2 * (base + T * P) + 1
  have hTB : X₀ ≤ B := by
    have h1 : X₀ ≤ T := Nat.le_max_left _ _
    have h2 : T ≤ T * P := Nat.le_mul_of_pos_right T hP
    omega
  have hdenB := hX₀ B hTB
  have h2B_le : 2 * B ≤ (6 * P + 1) * T := by
    have hbase : 4 * base + 2 ≤ T := Nat.le_max_right _ _
    have h4TP : 4 * (T * P) = 4 * P * T := by ac_rfl
    have h2B : 2 * B = 4 * P * T + (4 * base + 2) := by
      dsimp only [B]
      rw [Nat.mul_add 2 (2 * (base + T * P)) 1, Nat.mul_add 2 base (T * P),
          Nat.mul_add 2 (2 * base) (2 * (T * P)), ← Nat.mul_assoc 2 2, ← Nat.mul_assoc 2 2,
          show 2 * 2 = 4 by rfl, h4TP]
      omega
    have h4le6 : 4 * P * T ≤ 6 * P * T := Nat.mul_le_mul_right T (by omega)
    have hadd : 6 * P * T + T = (6 * P + 1) * T := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2cnt_lt_T : 2 * countPred E B < T := by
    have hlt : 2 * ((6 * P + 1) * countPred E B) < 2 * B :=
      Nat.mul_lt_mul_of_pos_left hdenB (by decide)
    have hlt' : (6 * P + 1) * (2 * countPred E B) < (6 * P + 1) * T := by
      have heq : (6 * P + 1) * (2 * countPred E B) = 2 * ((6 * P + 1) * countPred E B) := by ac_rfl
      rw [heq]
      exact Nat.lt_of_lt_of_le hlt h2B_le
    exact Nat.lt_of_mul_lt_mul_left hlt'
  let f₀ : Nat → Nat := fun t => base + t * P
  let f₁ : Nat → Nat := fun t => 2 * f₀ t
  have hinc₀ : ∀ t, f₀ t < f₀ (t + 1) := fun t => by
    dsimp only [f₀]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hinc₁ : ∀ t, f₁ t < f₁ (t + 1) := fun t => by
    dsimp only [f₁]; have := hinc₀ t; omega
  have hbd₁ : ∀ t, t < T → f₁ t < B := fun t ht => by
    dsimp only [f₁, f₀, B]
    have htp : t * P < T * P := Nat.mul_lt_mul_of_pos_right ht hP
    have h2tp : 2 * (t * P) < 2 * (T * P) := Nat.mul_lt_mul_of_pos_left htp (by decide)
    rw [Nat.mul_add 2 base (t * P), Nat.mul_add 2 base (T * P)]
    omega
  have hbase_pos : 1 ≤ base := by
    have hmul_pos : 1 ≤ (N₀ + 1) * P := Nat.mul_pos (by omega) hP
    dsimp only [base]; omega
  have hs₀ := sum0To_inc_le_countPred_s4 E f₀ hinc₀ B T (fun t ht => by
    have hf0_pos : 1 ≤ f₀ t := by dsimp only [f₀]; omega
    exact Nat.lt_trans (by dsimp only [f₁]; omega) (hbd₁ t ht))
  have hs₁ := sum0To_inc_le_countPred_s4 E f₁ hinc₁ B T hbd₁
  have hex_t : ∃ t : Nat, t < T ∧ ¬ E (f₀ t) ∧ ¬ E (f₁ t) := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ t : Nat, t < T →
        1 ≤ (if E (f₀ t) then 1 else 0) + (if E (f₁ t) then 1 else 0) := by
      intro t ht
      by_cases h0 : E (f₀ t) <;> by_cases h1 : E (f₁ t)
      all_goals try simp [h0, h1]
      exfalso; exact hno ⟨t, ht, h0, h1⟩
    have hge := sum0ToA_pigeonhole _ T hall
    rw [sum0ToA_add] at hge
    omega
  rcases hex_t with ⟨t, _, hn0, hn1⟩
  refine ⟨f₀ t, ?_, ?_, ?_, hn0, hn1⟩
  · dsimp only [f₀, base]
    have h2 : N₀ ≤ (N₀ + 1) * P := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (N₀ + 1) hP)
    omega
  · dsimp only [f₀, base]
    have h1 : P ≤ (N₀ + 1) * P := Nat.le_mul_of_pos_left P (by omega)
    omega
  · dsimp only [f₀, base]
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hr

private theorem two_odd_avoid_defect (E : Nat → Prop) [DecidablePred E]
    {P : Nat} (hden : HasWiderSmallDensityForPeriod E P) (hP : 1 ≤ P) (N₀ r : Nat) (hr : r < P) :
    ∃ x : Nat, N₀ ≤ x ∧ 1 ≤ x ∧ x % P = r ∧ ¬ E (2 * x + 1) ∧ ¬ E (3 * x + 2) := by
  obtain ⟨X₀, hX₀⟩ := hden
  let base := r + (N₀ + 1) * P
  let T := max X₀ (6 * base + 4)
  let B := 3 * (base + T * P) + 2
  have hTB : X₀ ≤ B := by
    have h1 : X₀ ≤ T := Nat.le_max_left _ _
    have h2 : T ≤ T * P := Nat.le_mul_of_pos_right T hP
    omega
  have hdenB := hX₀ B hTB
  have h2B_le : 2 * B ≤ (6 * P + 1) * T := by
    have hbase : 6 * base + 4 ≤ T := Nat.le_max_right _ _
    have h6TP : 6 * (T * P) = 6 * P * T := by ac_rfl
    have h2B : 2 * B = 6 * P * T + (6 * base + 4) := by
      dsimp only [B]
      rw [Nat.mul_add 3 base (T * P), Nat.mul_add 2 (3 * base + 3 * (T * P)) 2,
          Nat.mul_add 2 (3 * base) (3 * (T * P)), ← Nat.mul_assoc 2 3, ← Nat.mul_assoc 2 3,
          show 2 * 3 = 6 by rfl, h6TP]
      omega
    have hadd : 6 * P * T + T = (6 * P + 1) * T := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2cnt_lt_T : 2 * countPred E B < T := by
    have hlt : 2 * ((6 * P + 1) * countPred E B) < 2 * B :=
      Nat.mul_lt_mul_of_pos_left hdenB (by decide)
    have hlt' : (6 * P + 1) * (2 * countPred E B) < (6 * P + 1) * T := by
      have heq : (6 * P + 1) * (2 * countPred E B) = 2 * ((6 * P + 1) * countPred E B) := by ac_rfl
      rw [heq]
      exact Nat.lt_of_lt_of_le hlt h2B_le
    exact Nat.lt_of_mul_lt_mul_left hlt'
  let f₀ : Nat → Nat := fun t => base + t * P
  let f₂ : Nat → Nat := fun t => 2 * f₀ t + 1
  let f₃ : Nat → Nat := fun t => 3 * f₀ t + 2
  have hinc₀ : ∀ t, f₀ t < f₀ (t + 1) := fun t => by
    dsimp only [f₀]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hinc₂ : ∀ t, f₂ t < f₂ (t + 1) := fun t => by
    dsimp only [f₂]; have := hinc₀ t; omega
  have hinc₃ : ∀ t, f₃ t < f₃ (t + 1) := fun t => by
    dsimp only [f₃]; have := hinc₀ t; omega
  have hbd₃ : ∀ t, t < T → f₃ t < B := fun t ht => by
    dsimp only [f₃, f₀, B]
    have htp : t * P < T * P := Nat.mul_lt_mul_of_pos_right ht hP
    have h3tp : 3 * (t * P) < 3 * (T * P) := Nat.mul_lt_mul_of_pos_left htp (by decide)
    rw [Nat.mul_add 3 base (t * P), Nat.mul_add 3 base (T * P)]
    omega
  have hs₂ := sum0To_inc_le_countPred_s4 E f₂ hinc₂ B T (fun t ht => Nat.lt_trans (by dsimp only [f₃, f₂]; omega) (hbd₃ t ht))
  have hs₃ := sum0To_inc_le_countPred_s4 E f₃ hinc₃ B T hbd₃
  have hex_t : ∃ t : Nat, t < T ∧ ¬ E (f₂ t) ∧ ¬ E (f₃ t) := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ t : Nat, t < T →
        1 ≤ (if E (f₂ t) then 1 else 0) + (if E (f₃ t) then 1 else 0) := by
      intro t ht
      by_cases h2 : E (f₂ t) <;> by_cases h3 : E (f₃ t)
      all_goals try simp [h2, h3]
      exfalso; exact hno ⟨t, ht, h2, h3⟩
    have hge := sum0ToA_pigeonhole _ T hall
    rw [sum0ToA_add] at hge
    omega
  rcases hex_t with ⟨t, _, hn2, hn3⟩
  refine ⟨f₀ t, ?_, ?_, ?_, hn2, hn3⟩
  · dsimp only [f₀, base]
    have h2 : N₀ ≤ (N₀ + 1) * P := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (N₀ + 1) hP)
    omega
  · dsimp only [f₀, base]
    have h1 : P ≤ (N₀ + 1) * P := Nat.le_mul_of_pos_left P (by omega)
    omega
  · dsimp only [f₀, base]
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hr

/-- **`S4-A2.2` (Part a)**: Strictly widens Module 64's `16 * P` threshold to `6 * P + 1`. -/
theorem coupled_widerSmallDensity_collapse {α : Type _}
    (g g_per : Nat → α) (P N₀ : Nat) (E : Nat → Prop) [DecidablePred E]
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2))
    (hqp : IsQuasiPeriodicWithDefect g g_per P N₀ E)
    (hden : HasWiderSmallDensityForPeriod E P) :
    ∃ c : α, (∀ n : Nat, N₀ ≤ n → g_per n = c) ∧
             (∀ n : Nat, N₀ ≤ n → ¬ E n → g n = c) := by
  have hP := hqp.1
  exact coupled_quasiPeriodic_background_collapse_of_avoid g g_per P N₀ E heven hodd hqp
    (fun r hr => two_even_avoid_defect E hden hP N₀ r hr)
    (fun r hr => two_odd_avoid_defect E hden hP N₀ r hr)

/-- **`S4-A2.2` (Part b)**: Positive-density collapse under `HasProgressionAvoidance`,
    plus global collapse on `Nat ≥ 1` when combined with `Has23Escape`. -/
theorem coupled_progressionAvoidance_collapse {α : Type _}
    (g g_per : Nat → α) (P N₀ : Nat) (E : Nat → Prop)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2))
    (hqp : IsQuasiPeriodicWithDefect g g_per P N₀ E)
    (havoid : HasProgressionAvoidance E P) :
    ∃ c : α, (∀ n : Nat, N₀ ≤ n → g_per n = c) ∧
             (∀ n : Nat, N₀ ≤ n → ¬ E n → g n = c) ∧
             (Has23Escape N₀ E → ∀ n : Nat, 1 ≤ n → g n = g 1) := by
  obtain ⟨c, hper_c, hgc⟩ := coupled_quasiPeriodic_background_collapse_of_avoid g g_per P N₀ E
    heven hodd hqp
    (fun r hr => by
      obtain ⟨x, hxN, hx1, hmod, h0, h1, _, _⟩ := havoid N₀ r hr
      exact ⟨x, hxN, hx1, hmod, h0, h1⟩)
    (fun r hr => by
      obtain ⟨x, hxN, hx1, hmod, _, _, h2, h3⟩ := havoid N₀ r hr
      exact ⟨x, hxN, hx1, hmod, h2, h3⟩)
  refine ⟨c, hper_c, hgc, ?_⟩
  intro hesc
  have h_n3 : ∀ y : Nat, 1 ≤ y → y % 3 ≠ 0 → g y = c := by
    intro y hy hy3
    obtain ⟨a, ha_N, hcases⟩ := hesc y hy hy3
    have h2ay := coupled_iter_pow2_s4 g heven a y hy
    rcases hcases with hnot | ⟨m, hm_N, hnm, h3m2⟩
    · rw [← h2ay]
      exact hgc (2 ^ a * y) ha_N hnot
    · rw [← h2ay, ← h3m2, ← hodd m]
      exact hgc (2 * m + 1) hm_N hnm
  have h_all : ∀ n : Nat, 1 ≤ n → g n = c := by
    intro n hn
    obtain ⟨v, u, hu_pos, _, hnu⟩ := twoAdic_factor_s4 n hn
    rw [hnu, coupled_iter_pow2_s4 g heven v u hu_pos]
    by_cases h3 : u % 3 = 0
    · let m := u / 2
      have hm_eq : u = 2 * m + 1 := by omega
      rw [hm_eq, hodd m]
      exact h_n3 (3 * m + 2) (by omega) (by omega)
    · exact h_n3 u hu_pos h3
  intro n hn
  rw [h_all n hn, h_all 1 (by decide)]

/-- **`S4-A2.2` (Part c)**: Positive density up to `1 - 1/2^a` escape collapse for dyadic
    periods `P ∣ 2^a` when `E` avoids a single `2`-adic arithmetic progression `2^a * t + b`. -/
theorem coupled_quasiPeriodic_twoAdicAP_escape_collapse {α : Type _}
    (g g_per : Nat → α) (P N₀ : Nat) (E : Nat → Prop)
    (heven : ∀ m : Nat, 1 ≤ m → g (2 * m) = g m)
    (hodd : ∀ m : Nat, g (2 * m + 1) = g (3 * m + 2))
    (hqp : IsQuasiPeriodicWithDefect g g_per P N₀ E)
    (a b N₁ : Nat) (hdvd : P ∣ 2 ^ a)
    (hescAP : ∀ t : Nat, N₁ ≤ t → ¬ E (2 ^ a * t + b)) :
    ∀ n : Nat, 1 ≤ n → g n = g 1 := by
  rcases hqp with ⟨hP, hper, hagree⟩
  obtain ⟨q, hq⟩ := hdvd
  let N₂ := max N₀ N₁
  let c := g_per (2 ^ a * N₂ + b)
  have hap : HasConstantTwoAdicAP g := by
    refine ⟨a, b, N₂, c, fun t ht => ?_⟩
    have ht_N0 : N₀ ≤ 2 ^ a * t + b := by
      have h2a : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
      have hN0_le : N₀ ≤ t := Nat.le_trans (Nat.le_max_left _ _) ht
      have hmul : t ≤ 2 ^ a * t := Nat.le_mul_of_pos_left t h2a
      omega
    have ht_N1 : N₁ ≤ t := Nat.le_trans (Nat.le_max_right _ _) ht
    rw [hagree (2 ^ a * t + b) ht_N0 (hescAP t ht_N1)]
    have hsplit : 2 ^ a * t + b = (2 ^ a * N₂ + b) + ((t - N₂) * q) * P := by
      have ht_ge : N₂ ≤ t := ht
      have h2a_eq : 2 ^ a * t = 2 ^ a * N₂ + 2 ^ a * (t - N₂) := by
        rw [← Nat.mul_add, show N₂ + (t - N₂) = t by omega]
      rw [h2a_eq, hq]
      have hmul : P * q * (t - N₂) = (t - N₂) * q * P := by ac_rfl
      rw [hmul]
      omega
    have hN2_ge : N₀ ≤ 2 ^ a * N₂ + b := by
      have h2a : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
      have hN0_le : N₀ ≤ N₂ := Nat.le_max_left _ _
      have hmul : N₂ ≤ 2 ^ a * N₂ := Nat.le_mul_of_pos_left N₂ h2a
      omega
    rw [hsplit]
    exact gper_step_mul_s4 g_per hper ((t - N₂) * q) (2 ^ a * N₂ + b) hN2_ge
  exact coupled_twoAdicAP_const_collapse g heven hodd hap

end CollatzResearch
