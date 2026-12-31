import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.SymmetryObstruction

/-!
# CoupledDescentCert: Single-Certificate Coupled Modular-Distinguishability Descent Tool

Pure-`Init` Lean `v4.14.0` formalization (zero `Mathlib`, zero `sorry`, zero `axiom`,
zero `native_decide`, axioms strictly within `{propext, Quot.sound}`).

Directly addresses `TZ_neg_intertwine` / `modular_symmetry_no_go` (`SymmetryObstruction.lean`)
without splitting sign and modulus into separable gates:

- **R1 (Single Certificate Soundness)**: ONE unified `2^N`-modular congruence predicate
  `Cert d N r0` (`∃ w, IsFirstDescentWord N w ∧ (3^(ones w) * r0 + d * wordC w) % 2^N = 0`)
  implies pointwise strict descent for `T_+` (`CollatzResearch.iterT`) and `T_-` (`iterTMinus`).
- **R2 (Anti-Invariant Verification Condition)**: Under the involution `ι : d ↦ -d`
  (fixing `(N, r0)`), `∀ x : CertInput, CertX x → ¬ CertX (iota x)`.
- **R3 (Coupling Theorem)**: Replacing the `2^N`-modular congruence by `True` (`CertTrivialMod`)
  or weakening it to `mod 2` (`CertMod2`) formally breaks R2; truncating it to `mod 4`
  breaks R1 at `N = 4` (`r0 = 7 ≡ 3 (mod 4)`).
- **R4 (Quantitative Coverage, Exponential Decay & Stratified Lifting)**:
  Single-level exact coverage decays exponentially (`covered^2 * 128^N ≤ 8 * total^2 * 121^N`);
  stratified lifting `StratifiedCert d N r0` restores soundness, preserves stratum-wise R2,
  satisfies `stratCovered / total ≥ 1/2` for all `N ≥ 2`, and drives the uncovered fraction
  exponentially to `0` (`uncov^2 * 128^N ≤ 4 * total^2 * 121^N`).
- **R5 (Complete Search)**: Total decision procedures `decideCert`, `classify`, `stratClassify`
  cover the entire parameter space with zero bounded-height truncation, plus kernel-verified
  exhaustive tables for `N = 2..7`.
- **Formalized No-Go Records**: `nogo_full_conj_invariant_violates_R2`,
  `nogo_unstratified_contraction_violates_R2`, `nogo_separable_sign_mod_violates_R3`.
-/

namespace CollatzResearch.CoupledDescentCert

/-! ## Section 1: Unified Dynamics, Repo Bridges, Parity Words & Wave Sum -/

private theorem one_le_pow {a : Nat} (ha : 1 ≤ a) : ∀ k : Nat, 1 ≤ a ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (one_le_pow ha k) ha

private theorem pow3_odd (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem pow2_even {N : Nat} (hN : 1 ≤ N) : 2 ^ N % 2 = 0 := by
  cases N with
  | zero => omega
  | succ k => rw [Nat.pow_succ]; omega

/-- Unified compressed Collatz map on `ℤ` parameterized by `d ∈ {1, -1}`:
    `d = 1` is `TZ` (`T_+`), `d = -1` is `TZMinus` (`T_-`). -/
def TadZ (d z : Int) : Int :=
  if z % 2 = 0 then z / 2 else (3 * z + d) / 2

def iterTadZ : Nat → Int → Int → Int
  | 0, _, z => z
  | k + 1, d, z => iterTadZ k d (TadZ d z)

theorem TadZ_one_eq_TZ (z : Int) : TadZ 1 z = CollatzResearch.TZ z := rfl

theorem TadZ_neg_one_eq_TZMinus (z : Int) : TadZ (-1) z = CollatzResearch.TZMinus z := by
  unfold TadZ CollatzResearch.TZMinus
  by_cases hz : z % 2 = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have h : 3 * z + (-1) = 3 * z - 1 := by omega
    rw [h]

theorem iterTadZ_one_eq_iterTZ (k : Nat) (z : Int) :
    iterTadZ k 1 z = CollatzResearch.iterTZ k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => simpa [iterTadZ, CollatzResearch.iterTZ, TadZ_one_eq_TZ] using ih (TZ z)

theorem iterTadZ_neg_one_eq_iterTZMinus (k : Nat) (z : Int) :
    iterTadZ k (-1) z = CollatzResearch.iterTZMinus k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    simp only [iterTadZ, CollatzResearch.iterTZMinus, TadZ_neg_one_eq_TZMinus]
    exact ih (TZMinus z)

theorem TadZ_nat_plus (n : Nat) : TadZ 1 (n : Int) = ((CollatzResearch.T n : Nat) : Int) := by
  unfold TadZ CollatzResearch.T
  by_cases h : n % 2 = 0
  · have hI : (n : Int) % 2 = 0 := by omega
    simp only [h, hI, ↓reduceIte]; omega
  · have hI : (n : Int) % 2 ≠ 0 := by omega
    simp only [h, hI, ↓reduceIte]; omega

theorem iterTadZ_nat_plus (k n : Nat) :
    iterTadZ k 1 (n : Int) = ((CollatzResearch.iterT k n : Nat) : Int) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [iterTadZ, CollatzResearch.iterT, TadZ_nat_plus]
    exact ih (CollatzResearch.T n)

theorem TMinus_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ CollatzResearch.TMinus n := by
  unfold CollatzResearch.TMinus
  split <;> omega

theorem TadZ_nat_minus {n : Nat} (hn : 1 ≤ n) :
    TadZ (-1) (n : Int) = ((CollatzResearch.TMinus n : Nat) : Int) := by
  unfold TadZ CollatzResearch.TMinus
  by_cases h : n % 2 = 0
  · have hI : (n : Int) % 2 = 0 := by omega
    simp only [h, hI, ↓reduceIte]; omega
  · have hI : (n : Int) % 2 ≠ 0 := by omega
    simp only [h, hI, ↓reduceIte]; omega

theorem iterTadZ_nat_minus (k : Nat) {n : Nat} (hn : 1 ≤ n) :
    iterTadZ k (-1) (n : Int) = ((CollatzResearch.iterTMinus k n : Nat) : Int) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [iterTadZ, CollatzResearch.iterTMinus, TadZ_nat_minus hn]
    exact ih (TMinus_pos hn)

/-- Exact `z ↦ -z` conjugation reusing `TZ_neg_intertwine`. -/
theorem TadZ_neg_intertwine (d z : Int) (hd : d = 1 ∨ d = -1) :
    TadZ (-d) (-z) = - TadZ d z := by
  rcases hd with rfl | rfl
  · rw [TadZ_one_eq_TZ, TadZ_neg_one_eq_TZMinus]
    have h := CollatzResearch.TZ_neg_intertwine (-z)
    have hnn : -(-z) = z := Int.neg_neg z
    rw [hnn] at h
    omega
  · have h1 : -(-1 : Int) = 1 := by decide
    rw [h1, TadZ_one_eq_TZ, TadZ_neg_one_eq_TZMinus]
    exact CollatzResearch.TZ_neg_intertwine z

theorem iterTadZ_neg_intertwine (k : Nat) (d z : Int) (hd : d = 1 ∨ d = -1) :
    iterTadZ k (-d) (-z) = - iterTadZ k d z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    simp only [iterTadZ, TadZ_neg_intertwine d z hd]
    exact ih (TadZ d z)

def ones : List Bool → Nat
  | [] => 0
  | true :: xs => ones xs + 1
  | false :: xs => ones xs

theorem ones_append (u v : List Bool) : ones (u ++ v) = ones u + ones v := by
  induction u with
  | nil => simp [ones]
  | cons b u ih => cases b <;> simp [ones, ih] <;> omega

def parityBitZ (z : Int) : Bool := decide (z % 2 ≠ 0)

def parityWordZ : Nat → Int → Int → List Bool
  | 0, _, _ => []
  | k + 1, d, z => parityBitZ z :: parityWordZ k d (TadZ d z)

theorem parityWordZ_length (k : Nat) (d z : Int) : (parityWordZ k d z).length = k := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => simp [parityWordZ, ih]

theorem parityWordZ_take (k N : Nat) (hk : k ≤ N) (d z : Int) :
    (parityWordZ N d z).take k = parityWordZ k d z := by
  induction k generalizing N z with
  | zero => simp [parityWordZ]
  | succ k ih =>
    cases N with
    | zero => omega
    | succ N' =>
      simp only [parityWordZ, List.take_succ_cons]
      exact congrArg (parityBitZ z :: ·) (ih N' (by omega) (TadZ d z))

theorem parityWordZ_mod_pow2 (k : Nat) (d z1 z2 : Int) (hd : d = 1 ∨ d = -1)
    (hmod : (z1 - z2) % ((2 ^ k : Nat) : Int) = 0) :
    parityWordZ k d z1 = parityWordZ k d z2 := by
  induction k generalizing z1 z2 with
  | zero => rfl
  | succ k ih =>
    have hpow : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
      rw [Nat.pow_succ, Int.natCast_mul]; omega
    have h2 : (z1 - z2) % 2 = 0 := by
      have hdiv : ((2 ^ (k + 1) : Nat) : Int) ∣ (z1 - z2) := Int.dvd_of_emod_eq_zero hmod
      rcases hdiv with ⟨t, ht⟩
      rw [hpow, Int.mul_assoc] at ht
      omega
    have hbit : parityBitZ z1 = parityBitZ z2 := by
      unfold parityBitZ
      by_cases h1 : z1 % 2 = 0
      · have h2' : z2 % 2 = 0 := by omega
        simp [h1, h2']
      · have h2' : z2 % 2 ≠ 0 := by omega
        simp [h1, h2']
    simp only [parityWordZ, hbit]
    refine congrArg (parityBitZ z2 :: ·) (ih (TadZ d z1) (TadZ d z2) ?_)
    have hdiv : ((2 ^ (k + 1) : Nat) : Int) ∣ (z1 - z2) := Int.dvd_of_emod_eq_zero hmod
    rcases hdiv with ⟨t, ht⟩
    rw [hpow, Int.mul_assoc] at ht
    have hstep1 : 2 * TadZ d z1 = if z1 % 2 = 0 then z1 else 3 * z1 + d := by
      unfold TadZ; rcases hd with rfl | rfl <;> (by_cases hz : z1 % 2 = 0 <;> simp [hz] <;> omega)
    have hstep2 : 2 * TadZ d z2 = if z2 % 2 = 0 then z2 else 3 * z2 + d := by
      unfold TadZ; rcases hd with rfl | rfl <;> (by_cases hz : z2 % 2 = 0 <;> simp [hz] <;> omega)
    have hdiff : TadZ d z1 - TadZ d z2 = ((2 ^ k : Nat) : Int) * (if z1 % 2 = 0 then t else 3 * t) := by
      by_cases hz1 : z1 % 2 = 0
      · have hz2 : z2 % 2 = 0 := by omega
        simp only [hz1, hz2, ↓reduceIte] at hstep1 hstep2 ⊢
        omega
      · have hz2 : z2 % 2 ≠ 0 := by omega
        simp only [hz1, hz2, ↓reduceIte] at hstep1 hstep2 ⊢
        have h3 : 3 * (z1 - z2) = 2 * (((2 ^ k : Nat) : Int) * (3 * t)) := by
          rw [ht, ← Int.mul_assoc 3 2, Int.mul_comm 3 2, Int.mul_assoc 2 3,
              ← Int.mul_assoc 3 ((2 ^ k : Nat) : Int) t, Int.mul_comm 3 ((2 ^ k : Nat) : Int),
              Int.mul_assoc ((2 ^ k : Nat) : Int) 3 t]
        omega
    rw [hdiff, Int.mul_emod_right]

/-- Wave sum `W_3(w)` matching `2^k * iterTadZ k d z = 3^(ones w) * z + d * wordC w`. -/
def wordC : List Bool → Nat
  | [] => 0
  | true :: xs => 3 ^ ones xs + 2 * wordC xs
  | false :: xs => 2 * wordC xs

theorem wordC_pos_of_ones {w : List Bool} (hr : 1 ≤ ones w) : 1 ≤ wordC w := by
  induction w with
  | nil => simp [ones] at hr
  | cons b w ih =>
    cases b with
    | true =>
      simp only [wordC]
      have hp : 1 ≤ 3 ^ ones w := one_le_pow (by decide) (ones w)
      omega
    | false =>
      simp only [ones] at hr
      simp only [wordC]
      have h := ih hr
      omega

theorem wordC_le_bound (w : List Bool) : wordC w ≤ 3 ^ ones w * (2 ^ w.length - 1) := by
  induction w with
  | nil => simp [wordC]
  | cons b w ih =>
    have h2 : 1 ≤ 2 ^ w.length := one_le_pow (by decide) w.length
    cases b with
    | false =>
      simp only [wordC, ones, List.length_cons, Nat.pow_succ]
      have hmul : 2 * wordC w ≤ 2 * (3 ^ ones w * (2 ^ w.length - 1)) :=
        Nat.mul_le_mul_left 2 ih
      have hre : 2 * (3 ^ ones w * (2 ^ w.length - 1)) = 3 ^ ones w * (2 * (2 ^ w.length - 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (3 ^ ones w), Nat.mul_assoc]
      have hsub : 2 * (2 ^ w.length - 1) ≤ 2 ^ w.length * 2 - 1 := by omega
      exact Nat.le_trans hmul (by rw [hre]; exact Nat.mul_le_mul_left _ hsub)
    | true =>
      simp only [wordC, ones, List.length_cons, Nat.pow_succ]
      have hmul : 2 * wordC w ≤ 2 * (3 ^ ones w * (2 ^ w.length - 1)) :=
        Nat.mul_le_mul_left 2 ih
      have hre : 3 ^ ones w + 2 * (3 ^ ones w * (2 ^ w.length - 1)) =
          3 ^ ones w * (1 + 2 * (2 ^ w.length - 1)) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm 2 (3 ^ ones w), Nat.mul_assoc]
      have hsub : 1 + 2 * (2 ^ w.length - 1) = 2 ^ w.length * 2 - 1 := by omega
      have h1 : 3 ^ ones w + 2 * wordC w ≤ 3 ^ ones w * (2 ^ w.length * 2 - 1) := by
        rw [← hsub, ← hre]; omega
      have h3 : 3 ^ ones w ≤ 3 ^ ones w * 3 := by omega
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h3)

theorem TadZ_step_identity (d z : Int) (hd : d = 1 ∨ d = -1) :
    2 * TadZ d z = if parityBitZ z then 3 * z + d else z := by
  unfold TadZ parityBitZ
  rcases hd with rfl | rfl
  · by_cases hz : z % 2 = 0
    · have hpb : decide (z % 2 ≠ 0) = false := by simp [hz]
      rw [if_pos hz, hpb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have hpb : decide (z % 2 ≠ 0) = true := by simp [hz]
      rw [if_neg hz, hpb]; simp only [↓reduceIte]; omega
  · by_cases hz : z % 2 = 0
    · have hpb : decide (z % 2 ≠ 0) = false := by simp [hz]
      rw [if_pos hz, hpb]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have hpb : decide (z % 2 ≠ 0) = true := by simp [hz]
      rw [if_neg hz, hpb]; simp only [↓reduceIte]; omega

theorem trajectory_identity_TadZ (k : Nat) (d z : Int) (hd : d = 1 ∨ d = -1) :
    ((2 ^ k : Nat) : Int) * iterTadZ k d z =
      ((3 ^ ones (parityWordZ k d z) : Nat) : Int) * z +
        d * ((wordC (parityWordZ k d z) : Nat) : Int) := by
  induction k generalizing z with
  | zero => simp [iterTadZ, parityWordZ, ones, wordC]
  | succ k ih =>
    simp only [iterTadZ, parityWordZ]
    have hih := ih (TadZ d z)
    have h2 : ((2 ^ (k + 1) : Nat) : Int) * iterTadZ k d (TadZ d z) =
        2 * (((2 ^ k : Nat) : Int) * iterTadZ k d (TadZ d z)) := by
      rw [Nat.pow_succ, Int.natCast_mul]
      change ((2 ^ k : Nat) : Int) * 2 * iterTadZ k d (TadZ d z) =
        2 * (((2 ^ k : Nat) : Int) * iterTadZ k d (TadZ d z))
      rw [Int.mul_comm ((2 ^ k : Nat) : Int) 2, Int.mul_assoc]
    rw [h2, hih, Int.mul_add]
    have hstep := TadZ_step_identity d z hd
    have hleft :
        2 * (((3 ^ ones (parityWordZ k d (TadZ d z)) : Nat) : Int) * TadZ d z) =
        ((3 ^ ones (parityWordZ k d (TadZ d z)) : Nat) : Int) * (2 * TadZ d z) := by
      rw [← Int.mul_assoc, Int.mul_comm 2, Int.mul_assoc]
    rw [hleft, hstep]
    cases hb : parityBitZ z with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ones, wordC, Int.natCast_mul]
      change ((3 ^ ones (parityWordZ k d (TadZ d z)) : Nat) : Int) * z +
          2 * (d * ((wordC (parityWordZ k d (TadZ d z)) : Nat) : Int)) =
        ((3 ^ ones (parityWordZ k d (TadZ d z)) : Nat) : Int) * z +
          d * (2 * ((wordC (parityWordZ k d (TadZ d z)) : Nat) : Int))
      rw [← Int.mul_assoc 2 d, Int.mul_comm 2 d, Int.mul_assoc]
    | true =>
      simp only [↓reduceIte, ones, wordC, Nat.pow_succ, Int.natCast_add, Int.natCast_mul]
      change ((3 ^ ones (parityWordZ k d (TadZ d z)) : Nat) : Int) * (3 * z + d) +
          2 * (d * ((wordC (parityWordZ k d (TadZ d z)) : Nat) : Int)) =
        ((3 ^ ones (parityWordZ k d (TadZ d z)) : Nat) : Int) * 3 * z +
          d * (((3 ^ ones (parityWordZ k d (TadZ d z)) : Nat) : Int) +
            2 * ((wordC (parityWordZ k d (TadZ d z)) : Nat) : Int))
      rw [Int.mul_add, Int.mul_add]
      rw [← Int.mul_assoc ((3 ^ ones (parityWordZ k d (TadZ d z)) : Nat) : Int) 3 z,
          Int.mul_comm ((3 ^ ones (parityWordZ k d (TadZ d z)) : Nat) : Int) d,
          ← Int.mul_assoc 2 d, Int.mul_comm 2 d, Int.mul_assoc d 2, Int.add_assoc]

/-! ## Section 2: R1 — Single Unified Certificate `Cert` & Pointwise Descent Soundness -/

/-- Parameter domain for odd residue classes mod `2^N` with map sign `d ∈ {1, -1}`. -/
structure CertInput where
  d       : Int
  hd      : d = 1 ∨ d = -1
  N       : Nat
  hN      : 2 ≤ N
  r0      : Nat
  hr0_lt  : r0 < 2 ^ N
  hr0_odd : r0 % 2 = 1

/-- Explicit parameter involution `ι : d ↦ -d` (fixing `(N, r0)`). -/
def iota (x : CertInput) : CertInput :=
  { d       := -x.d
    hd      := by rcases x.hd with h | h <;> simp [h]
    N       := x.N
    hN      := x.hN
    r0      := x.r0
    hr0_lt  := x.hr0_lt
    hr0_odd := x.hr0_odd }

theorem iota_invol (x : CertInput) : iota (iota x) = x := by
  cases x with
  | mk d hd N hN r0 hr0_lt hr0_odd =>
    simp only [iota, Int.neg_neg]

/-- Purely combinatorial `d`-independent exact first-descent parity word predicate. -/
def IsFirstDescentWord (N : Nat) (w : List Bool) : Prop :=
  w.length = N ∧
  (∀ k : Nat, 1 ≤ k → k < N → 2 ^ k < 3 ^ ones (w.take k)) ∧
  3 ^ ones w < 2 ^ N

/-- **R1 Single Unified Certificate Predicate**:
    Carries BOTH the `2^N`-modular trajectory congruence AND sign distinguishability
    inside ONE indivisible predicate (no separate sign gate + mod gate). -/
def Cert (d : Int) (N r0 : Nat) : Prop :=
  ∃ w : List Bool, IsFirstDescentWord N w ∧
    (((3 ^ ones w : Nat) : Int) * (r0 : Int) + d * ((wordC w : Nat) : Int)) %
      ((2 ^ N : Nat) : Int) = 0

def CertX (x : CertInput) : Prop := Cert x.d x.N x.r0

/-- Core algebraic bridge: the `2^N`-modular congruence uniquely determines the entire
    `N`-step parity trajectory `parityWordZ N d z = w`. -/
theorem congruence_forces_parityWord
    (N : Nat) (w : List Bool) (d z : Int)
    (hd : d = 1 ∨ d = -1) (hlen : w.length = N)
    (hmod : (((3 ^ ones w : Nat) : Int) * z + d * ((wordC w : Nat) : Int)) %
      ((2 ^ N : Nat) : Int) = 0) :
    parityWordZ N d z = w := by
  induction N generalizing w z with
  | zero =>
    cases w with
    | nil => rfl
    | cons _ _ => cases hlen
  | succ k ih =>
    cases w with
    | nil => cases hlen
    | cons b ws =>
      have hws_len : ws.length = k := Nat.succ.inj hlen
      have hpow : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
        rw [Nat.pow_succ, Int.natCast_mul]; omega
      have hdiv : ((2 ^ (k + 1) : Nat) : Int) ∣
          (((3 ^ ones (b :: ws) : Nat) : Int) * z + d * ((wordC (b :: ws) : Nat) : Int)) :=
        Int.dvd_of_emod_eq_zero hmod
      rcases hdiv with ⟨t, ht⟩
      rw [hpow, Int.mul_assoc] at ht
      have h3odd : (3 ^ ones ws : Nat) % 2 = 1 := pow3_odd (ones ws)
      have hstep := TadZ_step_identity d z hd
      cases b with
      | false =>
        simp only [ones, wordC] at ht
        have hz_even : z % 2 = 0 := by
          have h3I : ((3 ^ ones ws : Nat) : Int) % 2 = 1 := by omega
          have hmul : (((3 ^ ones ws : Nat) : Int) * z) % 2 =
              (((3 ^ ones ws : Nat) : Int) % 2 * (z % 2)) % 2 := Int.mul_emod _ _ 2
          have hsum_even : (((3 ^ ones ws : Nat) : Int) * z + d * ((2 * wordC ws : Nat) : Int)) % 2 = 0 := by
            rw [ht]; omega
          have h2w : (d * ((2 * wordC ws : Nat) : Int)) % 2 = 0 := by
            have hcast : ((2 * wordC ws : Nat) : Int) = 2 * ((wordC ws : Nat) : Int) := by
              rw [Int.natCast_mul]; rfl
            rw [hcast, ← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc]; omega
          have hprod_even : (((3 ^ ones ws : Nat) : Int) * z) % 2 = 0 := by omega
          rw [hprod_even, h3I, Int.one_mul] at hmul
          omega
        have hpb : parityBitZ z = false := by unfold parityBitZ; simp [hz_even]
        rw [hpb] at hstep
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        have hnext : (((3 ^ ones ws : Nat) : Int) * TadZ d z + d * ((wordC ws : Nat) : Int)) =
            ((2 ^ k : Nat) : Int) * t := by
          have h2eq : 2 * (((3 ^ ones ws : Nat) : Int) * TadZ d z + d * ((wordC ws : Nat) : Int)) =
              2 * (((2 ^ k : Nat) : Int) * t) := by
            rw [Int.mul_add, ← Int.mul_assoc 2, Int.mul_comm 2 ((3 ^ ones ws : Nat) : Int),
                Int.mul_assoc, hstep, ← Int.mul_assoc 2 d, Int.mul_comm 2 d, Int.mul_assoc d 2]
            have hcast : ((2 * wordC ws : Nat) : Int) = 2 * ((wordC ws : Nat) : Int) := by
              rw [Int.natCast_mul]; rfl
            rwa [hcast] at ht
          omega
        have hmod' : (((3 ^ ones ws : Nat) : Int) * TadZ d z + d * ((wordC ws : Nat) : Int)) %
            ((2 ^ k : Nat) : Int) = 0 := by
          rw [hnext, Int.mul_emod_right]
        simp only [parityWordZ, hpb]
        exact congrArg (false :: ·) (ih ws (TadZ d z) hws_len hmod')
      | true =>
        simp only [ones, wordC] at ht
        have hz_odd : z % 2 ≠ 0 := by
          have h3I : ((3 ^ (ones ws + 1) : Nat) : Int) % 2 = 1 := by
            have := pow3_odd (ones ws + 1); omega
          have h3wI : ((3 ^ ones ws : Nat) : Int) % 2 = 1 := by omega
          intro hze
          have hmul0 : (((3 ^ (ones ws + 1) : Nat) : Int) * z) % 2 = 0 := by
            have := Int.mul_emod ((3 ^ (ones ws + 1) : Nat) : Int) z 2
            rw [hze, Int.mul_zero] at this; simpa using this
          have hdw_odd : (d * ((3 ^ ones ws + 2 * wordC ws : Nat) : Int)) % 2 ≠ 0 := by
            rcases hd with rfl | rfl <;> omega
          have hsum_even : (((3 ^ (ones ws + 1) : Nat) : Int) * z +
              d * ((3 ^ ones ws + 2 * wordC ws : Nat) : Int)) % 2 = 0 := by
            rw [ht]; omega
          omega
        have hpb : parityBitZ z = true := by unfold parityBitZ; simp [hz_odd]
        rw [hpb] at hstep
        simp only [↓reduceIte] at hstep
        have hnext : (((3 ^ ones ws : Nat) : Int) * TadZ d z + d * ((wordC ws : Nat) : Int)) =
            ((2 ^ k : Nat) : Int) * t := by
          have h2eq : 2 * (((3 ^ ones ws : Nat) : Int) * TadZ d z + d * ((wordC ws : Nat) : Int)) =
              2 * (((2 ^ k : Nat) : Int) * t) := by
            rw [Int.mul_add, ← Int.mul_assoc 2, Int.mul_comm 2 ((3 ^ ones ws : Nat) : Int),
                Int.mul_assoc, hstep, Int.mul_add,
                ← Int.mul_assoc 2 d, Int.mul_comm 2 d, Int.mul_assoc d 2]
            have h3p : ((3 ^ (ones ws + 1) : Nat) : Int) * z =
                ((3 ^ ones ws : Nat) : Int) * (3 * z) := by
              rw [Nat.pow_succ, Int.natCast_mul, Int.mul_assoc]; rfl
            have hadd : d * ((3 ^ ones ws + 2 * wordC ws : Nat) : Int) =
                ((3 ^ ones ws : Nat) : Int) * d + d * (2 * ((wordC ws : Nat) : Int)) := by
              rw [Int.natCast_add, Int.natCast_mul, Int.mul_add, Int.mul_comm d ((3 ^ ones ws : Nat) : Int)]
              rfl
            rw [h3p, hadd, ← Int.add_assoc] at ht
            exact ht
          omega
        have hmod' : (((3 ^ ones ws : Nat) : Int) * TadZ d z + d * ((wordC ws : Nat) : Int)) %
            ((2 ^ k : Nat) : Int) = 0 := by
          rw [hnext, Int.mul_emod_right]
        simp only [parityWordZ, hpb]
        exact congrArg (true :: ·) (ih ws (TadZ d z) hws_len hmod')

/-- Converse: the actual parity word ALWAYS satisfies the `2^N`-modular congruence. -/
theorem parityWordZ_satisfies_congruence (N : Nat) (d z : Int) (hd : d = 1 ∨ d = -1) :
    (((3 ^ ones (parityWordZ N d z) : Nat) : Int) * z +
      d * ((wordC (parityWordZ N d z) : Nat) : Int)) % ((2 ^ N : Nat) : Int) = 0 := by
  have h := trajectory_identity_TadZ N d z hd
  rw [← h, Int.mul_emod_right]

/-- **R1 Soundness (Unified `TadZ`, Exact Threshold & Uniform `4^N` Threshold)**:
    `Cert d N r0` implies pointwise strict descent `iterTadZ N d n < n` for every
    `n ≡ r0 (mod 2^N)` with `n ≥ 4^N` (and for `d = -1`, every `n ≥ 1`). -/
theorem cert_sound_TadZ {d : Int} {N r0 : Nat} (hd : d = 1 ∨ d = -1)
    (hcert : Cert d N r0) :
    (∀ n : Nat, n % 2 ^ N = r0 % 2 ^ N → 4 ^ N ≤ n → iterTadZ N d (n : Int) < (n : Int)) ∧
    (d = -1 → ∀ n : Nat, 1 ≤ n → n % 2 ^ N = r0 % 2 ^ N → iterTadZ N d (n : Int) < (n : Int)) := by
  rcases hcert with ⟨w, ⟨hlen, _, h3lt2⟩, hmod⟩
  have hpw_r0 : parityWordZ N d (r0 : Int) = w :=
    congruence_forces_parityWord N w d (r0 : Int) hd hlen hmod
  have hpw_n : ∀ n : Nat, n % 2 ^ N = r0 % 2 ^ N → parityWordZ N d (n : Int) = w := by
    intro n hnm
    have hdiff : ((n : Int) - (r0 : Int)) % ((2 ^ N : Nat) : Int) = 0 := by
      have h1 : (n : Int) % ((2 ^ N : Nat) : Int) = (r0 : Int) % ((2 ^ N : Nat) : Int) := by
        exact_mod_cast hnm
      rw [Int.sub_emod, h1, Int.sub_self, Int.zero_emod]
    rw [parityWordZ_mod_pow2 N d (n : Int) (r0 : Int) hd hdiff, hpw_r0]
  have hwc_lt : wordC w < 4 ^ N := by
    have hb := wordC_le_bound w
    rw [hlen] at hb
    have h1 : 3 ^ ones w * (2 ^ N - 1) < 2 ^ N * 2 ^ N := by
      have hsub : 2 ^ N - 1 < 2 ^ N := by have := one_le_pow (by decide : 1 ≤ 2) N; omega
      have hle1 : 3 ^ ones w * (2 ^ N - 1) ≤ 2 ^ N * (2 ^ N - 1) :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt h3lt2)
      have hlt2 : 2 ^ N * (2 ^ N - 1) < 2 ^ N * 2 ^ N :=
        Nat.mul_lt_mul_of_pos_left hsub (one_le_pow (by decide : 1 ≤ 2) N)
      exact Nat.lt_of_le_of_lt hle1 hlt2
    have h4 : 2 ^ N * 2 ^ N = 4 ^ N := (Nat.mul_pow 2 2 N).symm
    omega
  constructor
  · intro n hnm hge
    have hid := trajectory_identity_TadZ N d (n : Int) hd
    rw [hpw_n n hnm] at hid
    have hD_pos : (1 : Int) ≤ ((2 ^ N : Nat) : Int) - ((3 ^ ones w : Nat) : Int) := by omega
    have hmul_le : ((wordC w : Nat) : Int) < (((2 ^ N : Nat) : Int) - ((3 ^ ones w : Nat) : Int)) * (n : Int) := by
      have hn : (4 ^ N : Int) ≤ (n : Int) := by exact_mod_cast hge
      have h1 : (1 : Int) * (n : Int) ≤ (((2 ^ N : Nat) : Int) - ((3 ^ ones w : Nat) : Int)) * (n : Int) :=
        Int.mul_le_mul_of_nonneg_right hD_pos (by omega)
      omega
    have hlt : ((2 ^ N : Nat) : Int) * iterTadZ N d (n : Int) < ((2 ^ N : Nat) : Int) * (n : Int) := by
      rw [hid]
      rcases hd with rfl | rfl
      · rw [Int.sub_mul] at hmul_le; omega
      · rw [Int.sub_mul] at hmul_le; omega
    have h2pos : (0 : Int) < ((2 ^ N : Nat) : Int) := by
      have := one_le_pow (by decide : 1 ≤ 2) N; omega
    by_cases hres : iterTadZ N d (n : Int) < (n : Int)
    · exact hres
    · have hge' : (n : Int) ≤ iterTadZ N d (n : Int) := by omega
      have hmul' := Int.mul_le_mul_of_nonneg_left hge' (by omega : (0 : Int) ≤ ((2 ^ N : Nat) : Int))
      omega
  · intro hdm n hn1 hnm
    subst hdm
    have hid := trajectory_identity_TadZ N (-1) (n : Int) (Or.inr rfl)
    rw [hpw_n n hnm] at hid
    have h3lt_n : ((3 ^ ones w : Nat) : Int) * (n : Int) < ((2 ^ N : Nat) : Int) * (n : Int) :=
      Int.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hlt : ((2 ^ N : Nat) : Int) * iterTadZ N (-1) (n : Int) < ((2 ^ N : Nat) : Int) * (n : Int) := by
      rw [hid]; omega
    by_cases hres : iterTadZ N (-1) (n : Int) < (n : Int)
    · exact hres
    · have hge' : (n : Int) ≤ iterTadZ N (-1) (n : Int) := by omega
      have hmul' := Int.mul_le_mul_of_nonneg_left hge' (by omega : (0 : Int) ≤ ((2 ^ N : Nat) : Int))
      omega

/-- **R1 Direct Bridge to `CollatzResearch.iterT` (`T_+`)**. -/
theorem cert_plus_sound_iterT {N r0 : Nat} (hcert : Cert 1 N r0) :
    ∀ n : Nat, n % 2 ^ N = r0 % 2 ^ N → 4 ^ N ≤ n → CollatzResearch.iterT N n < n := by
  intro n hnm hge
  have h := (cert_sound_TadZ (Or.inl rfl) hcert).1 n hnm hge
  rw [iterTadZ_nat_plus] at h
  omega

/-- **R1 Direct Bridge to `CollatzResearch.iterTMinus` (`T_-`, ALL `n ≥ 1`)**. -/
theorem cert_minus_sound_iterTMinus {N r0 : Nat} (hcert : Cert (-1) N r0) :
    ∀ n : Nat, 1 ≤ n → n % 2 ^ N = r0 % 2 ^ N → CollatzResearch.iterTMinus N n < n := by
  intro n hn1 hnm
  have h := (cert_sound_TadZ (Or.inr rfl) hcert).2 rfl n hn1 hnm
  rw [iterTadZ_nat_minus N hn1] at h
  omega

/-- **R1 Exact Sharp Threshold Soundness (covers `n = 3` at `N = 4`, `n = 11` at `N = 5`, etc.)**. -/
theorem cert_plus_sound_sharp {N r0 : Nat} {w : List Bool}
    (hw : IsFirstDescentWord N w)
    (hmod : (((3 ^ ones w : Nat) : Int) * (r0 : Int) + ((wordC w : Nat) : Int)) %
      ((2 ^ N : Nat) : Int) = 0) :
    ∀ n : Nat, n % 2 ^ N = r0 % 2 ^ N → wordC w < (2 ^ N - 3 ^ ones w) * n →
      CollatzResearch.iterT N n < n := by
  intro n hnm hsharp
  have hpw_r0 : parityWordZ N 1 (r0 : Int) = w :=
    congruence_forces_parityWord N w 1 (r0 : Int) (Or.inl rfl) hw.1 (by simpa using hmod)
  have hdiff : ((n : Int) - (r0 : Int)) % ((2 ^ N : Nat) : Int) = 0 := by
    have h1 : (n : Int) % ((2 ^ N : Nat) : Int) = (r0 : Int) % ((2 ^ N : Nat) : Int) := by
      exact_mod_cast hnm
    rw [Int.sub_emod, h1, Int.sub_self, Int.zero_emod]
  have hpw_n : parityWordZ N 1 (n : Int) = w := by
    rw [parityWordZ_mod_pow2 N 1 (n : Int) (r0 : Int) (Or.inl rfl) hdiff, hpw_r0]
  have hid := trajectory_identity_TadZ N 1 (n : Int) (Or.inl rfl)
  rw [hpw_n, iterTadZ_nat_plus, Int.one_mul] at hid
  have hnat : 2 ^ N * CollatzResearch.iterT N n = 3 ^ ones w * n + wordC w := by omega
  have hsub : (2 ^ N - 3 ^ ones w) * n = 2 ^ N * n - 3 ^ ones w * n :=
    Nat.mul_sub_right_distrib (2 ^ N) (3 ^ ones w) n
  have hle : 3 ^ ones w * n ≤ 2 ^ N * n := Nat.mul_le_mul_right n (Nat.le_of_lt hw.2.2)
  have hlt : 2 ^ N * CollatzResearch.iterT N n < 2 ^ N * n := by omega
  by_cases hres : CollatzResearch.iterT N n < n
  · exact hres
  · have hge : n ≤ CollatzResearch.iterT N n := by omega
    have hmul := Nat.mul_le_mul_left (2 ^ N) hge
    omega

/-! ## Section 3: R2 — Anti-Invariant Verification Condition Under `ι : d ↦ -d` -/

/-- Step-1 parity flip for odd `r0`: `T_+(r0)` and `T_-(r0)` always have opposite parity! -/
theorem step1_parity_flip (d : Int) (r0 : Nat) (hd : d = 1 ∨ d = -1) (hodd : r0 % 2 = 1) :
    parityBitZ (TadZ (-d) (r0 : Int)) ≠ parityBitZ (TadZ d (r0 : Int)) := by
  unfold TadZ parityBitZ
  have hro : (r0 : Int) % 2 ≠ 0 := by omega
  simp only [hro, ↓reduceIte]
  rcases hd with rfl | rfl
  · by_cases h1 : ((3 * (r0 : Int) + 1) / 2) % 2 = 0
    · have h2 : ((3 * (r0 : Int) + -1) / 2) % 2 ≠ 0 := by omega
      simp [h1, h2]
    · have h2 : ((3 * (r0 : Int) + -1) / 2) % 2 = 0 := by omega
      simp [h1, h2]
  · by_cases h1 : ((3 * (r0 : Int) + -1) / 2) % 2 = 0
    · have h2 : ((3 * (r0 : Int) + 1) / 2) % 2 ≠ 0 := by omega
      have hneg1 : -(-1 : Int) = 1 := by decide
      rw [hneg1]; simp [h1, h2]
    · have h2 : ((3 * (r0 : Int) + 1) / 2) % 2 = 0 := by omega
      have hneg1 : -(-1 : Int) = 1 := by decide
      rw [hneg1]; simp [h1, h2]

/-- **R2 Main Theorem (Anti-Invariant Verification Condition)**:
    Under `ι : d ↦ -d`, the SINGLE predicate `CertX` strictly flips:
    `∀ x : CertInput, CertX x → ¬ CertX (iota x)`. -/
theorem cert_anti_invariant : ∀ x : CertInput, CertX x → ¬ CertX (iota x) := by
  intro x hx hix
  rcases hx with ⟨w1, ⟨hlen1, hpre1, hfin1⟩, hmod1⟩
  rcases hix with ⟨w2, ⟨hlen2, hpre2, hfin2⟩, hmod2⟩
  dsimp only [iota] at hlen2 hpre2 hfin2 hmod2
  have hpw1 : parityWordZ x.N x.d (x.r0 : Int) = w1 :=
    congruence_forces_parityWord x.N w1 x.d (x.r0 : Int) x.hd hlen1 hmod1
  have hd_neg : -x.d = 1 ∨ -x.d = -1 := by rcases x.hd with h | h <;> simp [h]
  have hpw2 : parityWordZ x.N (-x.d) (x.r0 : Int) = w2 :=
    congruence_forces_parityWord x.N w2 (-x.d) (x.r0 : Int) hd_neg hlen2 hmod2
  have ht1 : w1.take 2 = parityWordZ 2 x.d (x.r0 : Int) := by
    rw [← hpw1]; exact parityWordZ_take 2 x.N x.hN x.d (x.r0 : Int)
  have ht2 : w2.take 2 = parityWordZ 2 (-x.d) (x.r0 : Int) := by
    rw [← hpw2]; exact parityWordZ_take 2 x.N x.hN (-x.d) (x.r0 : Int)
  have hb0 : parityBitZ (x.r0 : Int) = true := by
    unfold parityBitZ
    have hro := x.hr0_odd
    have h1 : (x.r0 : Int) % 2 ≠ 0 := by omega
    simp [h1]
  have hflip := step1_parity_flip x.d x.r0 x.hd x.hr0_odd
  have hsum_ones : ones (w1.take 2) + ones (w2.take 2) = 3 := by
    rw [ht1, ht2]
    simp only [parityWordZ, hb0]
    cases hb1 : parityBitZ (TadZ x.d (x.r0 : Int)) <;>
      cases hb2 : parityBitZ (TadZ (-x.d) (x.r0 : Int))
    · exfalso; exact hflip (by rw [hb1, hb2])
    · simp [ones]
    · simp [ones]
    · exfalso; exact hflip (by rw [hb1, hb2])
  have hle1 : ones (w1.take 2) ≤ 2 := by
    rw [ht1]; simp only [parityWordZ, hb0]
    cases parityBitZ (TadZ x.d (x.r0 : Int)) <;> decide
  have hle2 : ones (w2.take 2) ≤ 2 := by
    rw [ht2]; simp only [parityWordZ, hb0]
    cases parityBitZ (TadZ (-x.d) (x.r0 : Int)) <;> decide
  by_cases hN2 : x.N = 2
  · have heq1 : w1.take 2 = w1 := by rw [← hN2, ← hlen1]; exact List.take_length w1
    have heq2 : w2.take 2 = w2 := by rw [← hN2, ← hlen2]; exact List.take_length w2
    rw [heq1, heq2] at hsum_ones
    rw [hN2] at hfin1 hfin2
    have h1 : ones w1 ≤ 1 := by
      by_cases h : ones w1 ≤ 1
      · exact h
      · have hp : 3 ^ 2 ≤ 3 ^ ones w1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have h2 : ones w2 ≤ 1 := by
      by_cases h : ones w2 ≤ 1
      · exact h
      · have hp : 3 ^ 2 ≤ 3 ^ ones w2 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    omega
  · have hNge := x.hN
    have h2lt : 2 < x.N := by omega
    have hp1 := hpre1 2 (by decide) h2lt
    have hp2 := hpre2 2 (by decide) h2lt
    have h1 : 2 ≤ ones (w1.take 2) := by
      by_cases h : 2 ≤ ones (w1.take 2)
      · exact h
      · have : ones (w1.take 2) ≤ 1 := by omega
        have : 3 ^ ones (w1.take 2) ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) this
        omega
    have h2 : 2 ≤ ones (w2.take 2) := by
      by_cases h : 2 ≤ ones (w2.take 2)
      · exact h
      · have : ones (w2.take 2) ≤ 1 := by omega
        have : 3 ^ ones (w2.take 2) ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) this
        omega
    omega

/-! ## Section 4: R3 — Coupling Theorems (Deleting/Weakening Modular Info Breaks R2; Truncating Breaks R1) -/

/-- `Cert` with its `2^N`-modular congruence replaced by `True`. -/
def CertTrivialMod (x : CertInput) : Prop :=
  ∃ w : List Bool, IsFirstDescentWord x.N w ∧ True

/-- `Cert` with its `2^N`-modular congruence degraded to fixed `mod 2`. -/
def CertMod2 (x : CertInput) : Prop :=
  ∃ w : List Bool, IsFirstDescentWord x.N w ∧
    (((3 ^ ones w : Nat) : Int) * (x.r0 : Int) + x.d * ((wordC w : Nat) : Int)) % 2 = 0

private def witnessInputN4r3 : CertInput :=
  { d := 1, hd := Or.inl rfl, N := 4, hN := by decide,
    r0 := 3, hr0_lt := by decide, hr0_odd := by decide }

private theorem w_1100_isFirstDescent : IsFirstDescentWord 4 [true, true, false, false] := by
  refine ⟨rfl, ?_, by decide⟩
  intro k hk1 hk4
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

/-- **R3 Coupling Theorem A**: Replacing the `2^N`-modular congruence by `True` destroys R2! -/
theorem coupling_trivial_mod_breaks_R2 :
    ¬ (∀ x : CertInput, CertTrivialMod x → ¬ CertTrivialMod (iota x)) := by
  intro hall
  have h1 : CertTrivialMod witnessInputN4r3 := ⟨[true, true, false, false], w_1100_isFirstDescent, trivial⟩
  have h2 : CertTrivialMod (iota witnessInputN4r3) := ⟨[true, true, false, false], w_1100_isFirstDescent, trivial⟩
  exact hall witnessInputN4r3 h1 h2

/-- **R3 Coupling Theorem B**: Even degrading `mod 2^N` to fixed `mod 2` destroys R2! -/
theorem coupling_mod2_breaks_R2 :
    ¬ (∀ x : CertInput, CertMod2 x → ¬ CertMod2 (iota x)) := by
  intro hall
  have h1 : CertMod2 witnessInputN4r3 := ⟨[true, true, false, false], w_1100_isFirstDescent, by decide⟩
  have h2 : CertMod2 (iota witnessInputN4r3) := ⟨[true, true, false, false], w_1100_isFirstDescent, by decide⟩
  exact hall witnessInputN4r3 h1 h2

/-- **R3 Complementary Theorem C (Modulus Truncation Breaks R1)**:
    Degrading `mod 2^N` to fixed `mod 4` at `N = 4` fails pointwise descent soundness:
    `r0 = 7` satisfies `7 ≡ 3 (mod 4)` (same mod-4 residue as `witnessInputN4r3`),
    yet `iterT 4 (7 + 16 * k) > 7 + 16 * k` for ALL `k : Nat`! -/
theorem coupling_mod4_breaks_R1 :
    (7 % 4 = 3 % 4) ∧
    (∀ k : Nat, 7 + 16 * k < CollatzResearch.iterT 4 (7 + 16 * k)) := by
  refine ⟨by decide, fun k => ?_⟩
  have hpw : parityWordZ 4 1 ((7 + 16 * k : Nat) : Int) = [true, true, true, false] := by
    have hmod : (((7 + 16 * k : Nat) : Int) - (7 : Int)) % ((2 ^ 4 : Nat) : Int) = 0 := by
      have : ((7 + 16 * k : Nat) : Int) - 7 = 16 * (k : Int) := by omega
      rw [this]; exact Int.mul_emod_right 16 (k : Int)
    rw [parityWordZ_mod_pow2 4 1 _ 7 (Or.inl rfl) hmod]
    decide
  have hid := trajectory_identity_TadZ 4 1 ((7 + 16 * k : Nat) : Int) (Or.inl rfl)
  rw [hpw, iterTadZ_nat_plus] at hid
  have hones : ones [true, true, true, false] = 3 := by decide
  have hwc : wordC [true, true, true, false] = 19 := by decide
  rw [hones, hwc] at hid
  omega

/-! ## Section 5: R5 Complete Decision Procedures & Exhaustive Parameter Classification -/

/-- Decidable check for `IsFirstDescentWord N w` over ALL `1 ≤ k < N` (no truncation). -/
def checkFirstDescentPrefix : Nat → List Bool → Bool
  | 0, _ => true
  | 1, _ => true
  | k + 1, w =>
    checkFirstDescentPrefix k w && decide (2 ^ k < 3 ^ ones (w.take k))

private theorem checkFirstDescentPrefix_iff (m : Nat) (w : List Bool) :
    checkFirstDescentPrefix m w = true ↔
      ∀ k : Nat, 1 ≤ k → k < m → 2 ^ k < 3 ^ ones (w.take k) := by
  induction m with
  | zero =>
    simp only [checkFirstDescentPrefix, true_iff]
    intro k hk1 hk0; omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [checkFirstDescentPrefix, true_iff]
      intro k hk1 hk0; omega
    | succ m' =>
      simp only [checkFirstDescentPrefix, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨hpre, htop⟩ k hk1 hklt
        by_cases hkeq : k = m' + 1
        · subst hkeq; exact htop
        · exact hpre k hk1 (by omega)
      · intro hall
        exact ⟨fun k hk1 hklt => hall k hk1 (by omega), hall (m' + 1) (by omega) (by omega)⟩

def isFirstDescentWordB (N : Nat) (w : List Bool) : Bool :=
  decide (w.length = N) && checkFirstDescentPrefix N w && decide (3 ^ ones w < 2 ^ N)

theorem isFirstDescentWordB_iff (N : Nat) (w : List Bool) :
    isFirstDescentWordB N w = true ↔ IsFirstDescentWord N w := by
  unfold isFirstDescentWordB IsFirstDescentWord
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkFirstDescentPrefix_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- Total computable `O(N)` decider for `Cert d N r0`. -/
def decideCert (d : Int) (N r0 : Nat) : Bool :=
  isFirstDescentWordB N (parityWordZ N d (r0 : Int))

/-- **R5 Exact Reflection**: `decideCert` decides `Cert` completely with zero truncation! -/
theorem decideCert_iff_Cert (d : Int) (N r0 : Nat) (hd : d = 1 ∨ d = -1) :
    decideCert d N r0 = true ↔ Cert d N r0 := by
  unfold decideCert Cert
  rw [isFirstDescentWordB_iff]
  constructor
  · intro hw
    exact ⟨parityWordZ N d (r0 : Int), hw, parityWordZ_satisfies_congruence N d (r0 : Int) hd⟩
  · rintro ⟨w, hw, hmod⟩
    have hpw := congruence_forces_parityWord N w d (r0 : Int) hd hw.1 hmod
    rw [hpw]
    exact hw

theorem decideCert_anti_invariant (x : CertInput) :
    decideCert x.d x.N x.r0 = true → decideCert (iota x).d (iota x).N (iota x).r0 = false := by
  intro h
  have hc : CertX x := (decideCert_iff_Cert x.d x.N x.r0 x.hd).mp h
  have hnc : ¬ CertX (iota x) := cert_anti_invariant x hc
  cases h2 : decideCert (iota x).d (iota x).N (iota x).r0 with
  | false => rfl
  | true =>
    exfalso
    exact hnc ((decideCert_iff_Cert (iota x).d (iota x).N (iota x).r0 (iota x).hd).mp h2)

/-- Complete trichotomy verdict over the entire parameter space `(d, N, r0)`. -/
inductive DescentVerdict where
  | good (w : List Bool)
  | earlyDescent (k : Nat)
  | noDescentUpToN
  deriving DecidableEq, Repr

/-- Exhaustive scan over ALL `k = 1, ..., limit` for the first descent step (`3^S_k < 2^k`). -/
def findFirstDescentAux (d : Int) (r0 : Nat) : Nat → Nat → Option Nat
  | _, 0 => Option.none
  | k, fuel + 1 =>
    if 3 ^ ones (parityWordZ k d (r0 : Int)) < 2 ^ k then Option.some k
    else findFirstDescentAux d r0 (k + 1) fuel

private theorem findFirstDescentAux_some {d : Int} {r0 start fuel k : Nat} (hstart : 1 ≤ start)
    (h : findFirstDescentAux d r0 start fuel = Option.some k) :
    start ≤ k ∧ k < start + fuel ∧
    3 ^ ones (parityWordZ k d (r0 : Int)) < 2 ^ k ∧
    ∀ j, start ≤ j → j < k → 2 ^ j < 3 ^ ones (parityWordZ j d (r0 : Int)) := by
  induction fuel generalizing start with
  | zero => cases h
  | succ fuel ih =>
    unfold findFirstDescentAux at h
    split at h
    · rename_i hlt
      injection h with hk
      subst hk
      exact ⟨Nat.le_refl _, by omega, hlt, fun j h1 h2 => by omega⟩
    · rename_i hge
      rcases ih (by omega) h with ⟨h1, h2, h3, h4⟩
      refine ⟨by omega, by omega, h3, fun j hj1 hj2 => ?_⟩
      by_cases hjeq : j = start
      · subst hjeq
        have he := pow2_even hstart
        have ho := pow3_odd (ones (parityWordZ j d (r0 : Int)))
        omega
      · exact h4 j (by omega) hj2

private theorem findFirstDescentAux_none {d : Int} {r0 start fuel : Nat} (hstart : 1 ≤ start)
    (h : findFirstDescentAux d r0 start fuel = Option.none) :
    ∀ j, start ≤ j → j < start + fuel → 2 ^ j < 3 ^ ones (parityWordZ j d (r0 : Int)) := by
  induction fuel generalizing start with
  | zero => intro j h1 h2; omega
  | succ fuel ih =>
    unfold findFirstDescentAux at h
    split at h
    · cases h
    · rename_i hge
      intro j hj1 hj2
      by_cases hjeq : j = start
      · subst hjeq
        have he := pow2_even hstart
        have ho := pow3_odd (ones (parityWordZ j d (r0 : Int)))
        omega
      · exact ih (by omega) h j (by omega) (by omega)

/-- **R5 Complete Classifier** over the entire parameter space `(d, N, r0)` (zero truncation!). -/
def classify (d : Int) (N r0 : Nat) : DescentVerdict :=
  match findFirstDescentAux d r0 1 N with
  | Option.some k =>
    if k = N then .good (parityWordZ N d (r0 : Int))
    else .earlyDescent k
  | Option.none => .noDescentUpToN

/-- **R5 Search Completeness & Soundness Theorem**:
    Every verdict (`good`, `earlyDescent`, `noDescentUpToN`) is exact and covers
    the entire range `1 ≤ k ≤ N` with zero truncated search. -/
theorem classify_complete_and_sound (x : CertInput) :
    match classify x.d x.N x.r0 with
    | .good w => CertX x ∧ parityWordZ x.N x.d (x.r0 : Int) = w
    | .earlyDescent k =>
        1 ≤ k ∧ k < x.N ∧
        3 ^ ones (parityWordZ k x.d (x.r0 : Int)) < 2 ^ k ∧
        ¬ CertX x
    | .noDescentUpToN =>
        (∀ k, 1 ≤ k → k ≤ x.N → 2 ^ k < 3 ^ ones (parityWordZ k x.d (x.r0 : Int))) ∧
        ¬ CertX x := by
  unfold classify
  cases hfind : findFirstDescentAux x.d x.r0 1 x.N with
  | none =>
    have hall := findFirstDescentAux_none (by decide) hfind
    refine ⟨fun k h1 h2 => hall k h1 (by omega), ?_⟩
    intro hcert
    rcases hcert with ⟨w, ⟨hlen, _, h3lt2⟩, hmod⟩
    have hpw := congruence_forces_parityWord x.N w x.d (x.r0 : Int) x.hd hlen hmod
    have hgt := hall x.N (by have := x.hN; omega) (by omega)
    rw [hpw] at hgt
    omega
  | some k =>
    rcases findFirstDescentAux_some (by decide) hfind with ⟨hk1, hklt, h3lt, hpre⟩
    dsimp only
    by_cases hkeq : k = x.N
    · rw [if_pos hkeq]
      refine ⟨?_, rfl⟩
      unfold CertX
      rw [← hkeq]
      refine ⟨parityWordZ k x.d (x.r0 : Int), ⟨parityWordZ_length _ _ _, ?_, h3lt⟩,
              parityWordZ_satisfies_congruence k x.d (x.r0 : Int) x.hd⟩
      intro j hj1 hjk
      rw [parityWordZ_take j k (Nat.le_of_lt hjk)]
      exact hpre j hj1 hjk
    · rw [if_neg hkeq]
      refine ⟨hk1, by omega, h3lt, ?_⟩
      intro hcert
      rcases hcert with ⟨w, ⟨hlen, hpreW, _⟩, hmod⟩
      have hpw := congruence_forces_parityWord x.N w x.d (x.r0 : Int) x.hd hlen hmod
      have hgt := hpreW k hk1 (by omega)
      rw [← hpw, parityWordZ_take k x.N (by omega)] at hgt
      omega

/-! ## Section 6: R4 — Quantitative Coverage, Exponential Decay & Stratified Lifting Remediation -/

/-- Complete list of all `2^(N - 1)` odd residues in `{0, ..., 2^N - 1}`. -/
def oddResidues (N : Nat) : List Nat :=
  (List.range (2 ^ (N - 1))).map (fun i => 2 * i + 1)

def totalCount (N : Nat) : Nat := (oddResidues N).length

def coveredCount (d : Int) (N : Nat) : Nat :=
  (oddResidues N).countP (fun r0 => decideCert d N r0)

theorem totalCount_eq (N : Nat) : totalCount N = 2 ^ (N - 1) := by
  simp [totalCount, oddResidues]

/-- Stratified lifting remediation: `r0 (mod 2^N)` is covered if ANY stratum `2 ≤ k ≤ N`
    certifies `Cert d k (r0 % 2^k)`. -/
def StratifiedCert (d : Int) (N r0 : Nat) : Prop :=
  ∃ k : Nat, 2 ≤ k ∧ k ≤ N ∧ Cert d k (r0 % 2 ^ k)

def decideStratified (d : Int) (N r0 : Nat) : Bool :=
  match findFirstDescentAux d r0 1 N with
  | Option.some k => decide (2 ≤ k)
  | Option.none => false

def stratCoveredCount (d : Int) (N : Nat) : Nat :=
  (oddResidues N).countP (fun r0 => decideStratified d N r0)

def stratUncovCount (d : Int) (N : Nat) : Nat :=
  totalCount N - stratCoveredCount d N

/-- **R4 Stratified Soundness (`T_+` and `T_-`)**:
    Lifting any certified stratum `2 ≤ k ≤ N` preserves pointwise strict descent. -/
theorem stratified_sound_iterT {N r0 : Nat} (hs : StratifiedCert 1 N r0) :
    ∃ k : Nat, 2 ≤ k ∧ k ≤ N ∧
      ∀ n : Nat, n % 2 ^ N = r0 % 2 ^ N → 4 ^ k ≤ n → CollatzResearch.iterT k n < n := by
  rcases hs with ⟨k, hk2, hkN, hcert⟩
  refine ⟨k, hk2, hkN, fun n hnm hge => ?_⟩
  have h2k_dvd : 2 ^ k ∣ 2 ^ N := by
    have hsplit : 2 ^ N = 2 ^ k * 2 ^ (N - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hkN]
    exact ⟨2 ^ (N - k), hsplit⟩
  have hnm_k : n % 2 ^ k = (r0 % 2 ^ k) % 2 ^ k := by
    rw [Nat.mod_mod]
    rcases h2k_dvd with ⟨q, hq⟩
    have h1 : n % 2 ^ k = (n % (2 ^ k * q)) % 2 ^ k := (Nat.mod_mul_right_mod n (2 ^ k) q).symm
    have h2 : r0 % 2 ^ k = (r0 % (2 ^ k * q)) % 2 ^ k := (Nat.mod_mul_right_mod r0 (2 ^ k) q).symm
    rw [← hq] at h1 h2
    rw [h1, h2, hnm]
  exact cert_plus_sound_iterT hcert n hnm_k hge

theorem stratified_sound_iterTMinus {N r0 : Nat} (hs : StratifiedCert (-1) N r0) :
    ∃ k : Nat, 2 ≤ k ∧ k ≤ N ∧
      ∀ n : Nat, 1 ≤ n → n % 2 ^ N = r0 % 2 ^ N → CollatzResearch.iterTMinus k n < n := by
  rcases hs with ⟨k, hk2, hkN, hcert⟩
  refine ⟨k, hk2, hkN, fun n hn1 hnm => ?_⟩
  have h2k_dvd : 2 ^ k ∣ 2 ^ N := ⟨2 ^ (N - k), by rw [← Nat.pow_add, Nat.add_sub_cancel' hkN]⟩
  have hnm_k : n % 2 ^ k = (r0 % 2 ^ k) % 2 ^ k := by
    rw [Nat.mod_mod]
    rcases h2k_dvd with ⟨q, hq⟩
    have h1 := (Nat.mod_mul_right_mod n (2 ^ k) q).symm
    have h2 := (Nat.mod_mul_right_mod r0 (2 ^ k) q).symm
    rw [← hq] at h1 h2
    rw [h1, h2, hnm]
  exact cert_minus_sound_iterTMinus hcert n hn1 hnm_k

/-- Every witness stratum `k` of `StratifiedCert` preserves R2 anti-invariance! -/
theorem stratified_stratum_anti_invariant {d : Int} {k r0 : Nat}
    (hd : d = 1 ∨ d = -1) (hk2 : 2 ≤ k) (hodd : r0 % 2 = 1)
    (hc : Cert d k (r0 % 2 ^ k)) :
    ¬ Cert (-d) k (r0 % 2 ^ k) := by
  have hlt : r0 % 2 ^ k < 2 ^ k := Nat.mod_lt r0 (one_le_pow (by decide : 1 ≤ 2) k)
  have hodd_k : (r0 % 2 ^ k) % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ k := ⟨2 ^ (k - 1), by cases k with | zero => omega | succ k' => simp [Nat.pow_succ, Nat.mul_comm]⟩
    rcases h2dvd with ⟨q, hq⟩
    have := Nat.mod_mul_right_mod r0 2 q
    rw [← hq] at this
    rw [this, hodd]
  let x : CertInput := ⟨d, hd, k, hk2, r0 % 2 ^ k, hlt, hodd_k⟩
  exact cert_anti_invariant x hc

/-- Exact reflection for `decideStratified` on odd `r0`. -/
theorem decideStratified_iff_StratifiedCert (d : Int) (N r0 : Nat)
    (hd : d = 1 ∨ d = -1) (hodd : r0 % 2 = 1) :
    decideStratified d N r0 = true ↔ StratifiedCert d N r0 := by
  unfold decideStratified StratifiedCert
  cases hfind : findFirstDescentAux d r0 1 N with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨k, hk2, hkN, hc⟩
    rcases hc with ⟨w, ⟨hlen, _, h3lt⟩, hmod⟩
    have hpw_mod := congruence_forces_parityWord k w d ((r0 % 2 ^ k : Nat) : Int) hd hlen hmod
    have hdiff : ((r0 : Int) - ((r0 % 2 ^ k : Nat) : Int)) % ((2 ^ k : Nat) : Int) = 0 := by
      have : (r0 : Int) - ((r0 % 2 ^ k : Nat) : Int) = ((2 ^ k : Nat) : Int) * ((r0 / 2 ^ k : Nat) : Int) := by
        have hdiv := Nat.div_add_mod r0 (2 ^ k)
        omega
      rw [this, Int.mul_emod_right]
    have hpw := parityWordZ_mod_pow2 k d (r0 : Int) ((r0 % 2 ^ k : Nat) : Int) hd hdiff
    rw [hpw_mod] at hpw
    have hgt := findFirstDescentAux_none (by decide) hfind k (by omega) (by omega)
    rw [hpw] at hgt
    omega
  | some k =>
    rcases findFirstDescentAux_some (by decide) hfind with ⟨hk1, hklt, h3lt, hpre⟩
    have hk2 : 2 ≤ k := by
      by_cases h1 : k = 1
      · subst h1
        have hb : parityBitZ (r0 : Int) = true := decide_eq_true (by omega)
        simp only [parityWordZ, hb, ones] at h3lt
        omega
      · omega
    dsimp only
    have hdec : decide (2 ≤ k) = true := decide_eq_true hk2
    rw [hdec]
    simp only [true_iff]
    refine ⟨k, hk2, by omega, ?_⟩
    have hdiff : (((r0 % 2 ^ k : Nat) : Int) - (r0 : Int)) % ((2 ^ k : Nat) : Int) = 0 := by
      have hdiv := Nat.div_add_mod r0 (2 ^ k)
      have : ((r0 % 2 ^ k : Nat) : Int) - (r0 : Int) = ((2 ^ k : Nat) : Int) * (-((r0 / 2 ^ k : Nat) : Int)) := by
        rw [Int.mul_neg]; omega
      rw [this, Int.mul_emod_right]
    have hpw_eq : parityWordZ k d ((r0 % 2 ^ k : Nat) : Int) = parityWordZ k d (r0 : Int) :=
      parityWordZ_mod_pow2 k d _ _ hd hdiff
    refine ⟨parityWordZ k d (r0 : Int), ⟨parityWordZ_length _ _ _, ?_, h3lt⟩, ?_⟩
    · intro j hj1 hjk
      rw [parityWordZ_take j k (Nat.le_of_lt hjk)]
      exact hpre j hj1 hjk
    · rw [← hpw_eq]
      exact parityWordZ_satisfies_congruence k d ((r0 % 2 ^ k : Nat) : Int) hd

/-- **R4 Constant Floor (`≥ 1/2` for ALL `N ≥ 2`)**:
    Stratified lifting covers at least half of all odd residue classes mod `2^N` at every `N ≥ 2`. -/
theorem stratified_coverage_ge_half (d : Int) (N : Nat) (hd : d = 1 ∨ d = -1) (hN : 2 ≤ N) :
    totalCount N ≤ 2 * stratCoveredCount d N := by
  have hcount_pair : ∀ (m : Nat) (p : Nat → Bool),
      (∀ i, p (2 * (2 * i) + 1) = true ∨ p (2 * (2 * i + 1) + 1) = true) →
      2 * m ≤ 2 * ((List.range (2 * m)).map (fun i => 2 * i + 1)).countP p := by
    intro m p hp
    induction m with
    | zero => simp
    | succ m ih =>
      have hrange : List.range (2 * (m + 1)) = List.range (2 * m) ++ [2 * m, 2 * m + 1] := by
        have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h1, List.range_succ, List.range_succ, List.append_assoc]
        rfl
      rw [hrange, List.map_append, List.countP_append]
      simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
      rcases hp m with h0 | h1
      · rw [h0]; simp only [↓reduceIte]; omega
      · rw [h1]; simp only [↓reduceIte]; omega
  have h2pow : 2 ^ (N - 1) = 2 * 2 ^ (N - 2) := by
    have hsplit : N - 1 = (N - 2) + 1 := by omega
    rw [hsplit, Nat.pow_succ, Nat.mul_comm]
  have hp : ∀ i : Nat,
      decideStratified d N (2 * (2 * i) + 1) = true ∨
      decideStratified d N (2 * (2 * i + 1) + 1) = true := by
    intro i
    rcases hd with rfl | rfl
    · left
      rw [decideStratified_iff_StratifiedCert 1 N _ (Or.inl rfl) (by omega)]
      refine ⟨2, Nat.le_refl 2, hN, [true, false], ⟨rfl, ?_, by decide⟩, ?_⟩
      · intro k hk1 hk2; have hk : k = 1 := by omega
        rw [hk]; decide
      · have hmod4 : (2 * (2 * i) + 1) % 4 = 1 := by omega
        rw [hmod4]; decide
    · right
      rw [decideStratified_iff_StratifiedCert (-1) N _ (Or.inr rfl) (by omega)]
      refine ⟨2, Nat.le_refl 2, hN, [true, false], ⟨rfl, ?_, by decide⟩, ?_⟩
      · intro k hk1 hk2; have hk : k = 1 := by omega
        rw [hk]; decide
      · have hmod4 : (2 * (2 * i + 1) + 1) % 4 = 3 := by omega
        rw [hmod4]; decide
  unfold totalCount stratCoveredCount oddResidues
  rw [h2pow]
  have hlen : ((List.range (2 * 2 ^ (N - 2))).map (fun i => 2 * i + 1)).length = 2 * 2 ^ (N - 2) := by
    simp
  rw [hlen]
  exact hcount_pair (2 ^ (N - 2)) (decideStratified d N) hp

/-! ### Pure-`Init` Exponential-Decay Engine (Zero Real Analysis, Zero Binomial Coefficients) -/

private theorem gcd_bezout :
    ∀ b a : Nat, ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int)
  | 0, a => ⟨1, 0, by simp [Nat.gcd_zero_right]⟩
  | b + 1, a => by
    have _ : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
    obtain ⟨x', y', hxy⟩ := gcd_bezout (a % (b + 1)) (b + 1)
    have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) :=
      (Nat.gcd_comm a (b + 1)).trans ((Nat.gcd_rec (b + 1) a).trans (Nat.gcd_comm _ _))
    refine ⟨y', x' - ((a / (b + 1) : Nat) : Int) * y', ?_⟩
    have hdiv := Nat.div_add_mod a (b + 1)
    rw [hgcd, ← hxy]
    have h1 : (a : Int) * y' + ((b + 1 : Nat) : Int) * (x' - ((a / (b + 1) : Nat) : Int) * y') =
        ((b + 1 : Nat) : Int) * x' +
          ((a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int)) * y' := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_comm (a : Int) y',
          Int.mul_comm ((b + 1 : Nat) : Int) x', Int.mul_assoc]
      omega
    rw [h1]
    have hrem : (a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) =
        ((a % (b + 1) : Nat) : Int) := by omega
    rw [hrem]
termination_by b _ => b

private theorem dvd_of_gcd_one_mul {m u v : Nat} (hcop : Nat.gcd m u = 1) (hdvd : m ∣ u * v) :
    m ∣ v := by
  obtain ⟨x, y, hxy⟩ := gcd_bezout u m
  rw [hcop] at hxy
  rcases hdvd with ⟨k, hk⟩
  have hInt : (m : Int) ∣ (v : Int) := by
    refine ⟨x * (v : Int) + y * (k : Int), ?_⟩
    have hmul : ((m : Int) * x + (u : Int) * y) * (v : Int) = 1 * (v : Int) :=
      congrArg (· * (v : Int)) (by simpa using hxy)
    have hkI : (u : Int) * (v : Int) = (m : Int) * (k : Int) := by exact_mod_cast hk
    have hstep : (m : Int) * (x * (v : Int) + y * (k : Int)) =
        ((m : Int) * x + (u : Int) * y) * (v : Int) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_assoc,
          Int.mul_comm ((u : Int) * y) (v : Int), ← Int.mul_assoc (v : Int),
          Int.mul_comm (v : Int) (u : Int), hkI,
          Int.mul_assoc (m : Int) (k : Int) y, Int.mul_comm (k : Int) y,
          ← Int.mul_assoc (m : Int) y (k : Int)]
    rw [hstep, hmul, Int.one_mul]
  rcases hInt with ⟨t, ht⟩
  by_cases hm : m = 0
  · subst hm; simp at ht; exact ⟨0, by omega⟩
  · have ht0 : 0 ≤ t := by
      by_cases h0 : 0 ≤ t
      · exact h0
      · have hneg : (m : Int) * t < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
        omega
    refine ⟨t.natAbs, ?_⟩
    have hcast : ((m * t.natAbs : Nat) : Int) = (v : Int) := by
      rw [Int.natCast_mul, Int.natAbs_of_nonneg ht0, ← ht]
    omega

private theorem gcd_pow2_pow3 (N s : Nat) : Nat.gcd (2 ^ N) (3 ^ s) = 1 := by
  have hcop2 : ∀ k, Nat.gcd (2 ^ k) 3 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hle : Nat.gcd (2 ^ (k + 1)) 3 ≤ 3 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
      have hpos : 0 < Nat.gcd (2 ^ (k + 1)) 3 := Nat.gcd_pos_of_pos_right _ (by decide)
      have hdv3 := Nat.gcd_dvd_right (2 ^ (k + 1)) 3
      have hdv2 := Nat.gcd_dvd_left (2 ^ (k + 1)) 3
      by_cases h3 : Nat.gcd (2 ^ (k + 1)) 3 = 3
      · rw [h3] at hdv2
        have hnot : ¬ (3 ∣ 2 ^ (k + 1)) := by
          intro h
          have hcop : Nat.gcd 3 2 = 1 := by decide
          have : 3 ∣ 2 ^ k := dvd_of_gcd_one_mul hcop (by rw [Nat.pow_succ, Nat.mul_comm] at h; exact h)
          have hgd : 3 ∣ Nat.gcd (2 ^ k) 3 := Nat.dvd_gcd this (Nat.dvd_refl 3)
          rw [ih] at hgd
          have := Nat.le_of_dvd (by decide) hgd
          omega
        exact False.elim (hnot hdv2)
      · rcases hdv3 with ⟨q, hq⟩
        have h12 : Nat.gcd (2 ^ (k + 1)) 3 = 1 ∨ Nat.gcd (2 ^ (k + 1)) 3 = 2 := by omega
        rcases h12 with h1 | h2
        · exact h1
        · rw [h2] at hq; omega
  induction s with
  | zero => simp [Nat.gcd_one_right]
  | succ s ih =>
    rw [Nat.pow_succ]
    let g := Nat.gcd (2 ^ N) (3 ^ s * 3)
    have hgm : g ∣ 2 ^ N := Nat.gcd_dvd_left _ _
    have hg3s3 : g ∣ 3 ^ s * 3 := Nat.gcd_dvd_right _ _
    have hg3 : Nat.gcd g 3 = 1 := by
      have hd : Nat.gcd g 3 ∣ Nat.gcd (2 ^ N) 3 :=
        Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left g 3) hgm) (Nat.gcd_dvd_right g 3)
      rw [hcop2 N] at hd
      exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) (Nat.gcd_pos_of_pos_right g (by decide))
    have hg_3s : g ∣ 3 ^ s := dvd_of_gcd_one_mul hg3 (by rw [Nat.mul_comm]; exact hg3s3)
    have hgd : g ∣ Nat.gcd (2 ^ N) (3 ^ s) := Nat.dvd_gcd hgm hg_3s
    rw [ih] at hgd
    exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hgd)
      (Nat.gcd_pos_of_pos_left _ (one_le_pow (by decide : 1 ≤ 2) N))

/-- **Bernstein Injectivity Mod `2^N`**: Distinct residues `< 2^N` yield distinct `N`-bit parity words. -/
theorem parityWordZ_inj_mod_pow2 (N : Nat) (d : Int) (hd : d = 1 ∨ d = -1)
    {r1 r2 : Nat} (h1 : r1 < 2 ^ N) (h2 : r2 < 2 ^ N)
    (heq : parityWordZ N d (r1 : Int) = parityWordZ N d (r2 : Int)) :
    r1 = r2 := by
  have hid1 := trajectory_identity_TadZ N d (r1 : Int) hd
  have hid2 := trajectory_identity_TadZ N d (r2 : Int) hd
  rw [heq] at hid1
  have hsub : ((2 ^ N : Nat) : Int) * (iterTadZ N d (r1 : Int) - iterTadZ N d (r2 : Int)) =
      ((3 ^ ones (parityWordZ N d (r2 : Int)) : Nat) : Int) * ((r1 : Int) - (r2 : Int)) := by
    rw [Int.mul_sub, Int.mul_sub, hid1, hid2]; omega
  have habs := congrArg Int.natAbs hsub
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_ofNat, Int.natAbs_ofNat] at habs
  have hdvd : 2 ^ N ∣ 3 ^ ones (parityWordZ N d (r2 : Int)) * ((r1 : Int) - (r2 : Int)).natAbs :=
    ⟨(iterTadZ N d (r1 : Int) - iterTadZ N d (r2 : Int)).natAbs, habs.symm⟩
  have hdvd' : 2 ^ N ∣ ((r1 : Int) - (r2 : Int)).natAbs :=
    dvd_of_gcd_one_mul (gcd_pow2_pow3 N (ones (parityWordZ N d (r2 : Int)))) hdvd
  rcases hdvd' with ⟨q, hq⟩
  cases q with
  | zero =>
    simp at hq
    omega
  | succ q' =>
    have hge : 2 ^ N ≤ ((r1 : Int) - (r2 : Int)).natAbs := by
      rw [hq, Nat.mul_succ]; omega
    omega

/-- All `2^N` binary words of length `N`. -/
def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | N + 1 => (allWords N).map (true :: ·) ++ (allWords N).map (false :: ·)

private theorem mem_allWords_of_length {N : Nat} {w : List Bool} (h : w.length = N) :
    w ∈ allWords N := by
  induction N generalizing w with
  | zero =>
    cases w with
    | nil => exact List.Mem.head _
    | cons _ _ => cases h
  | succ N ih =>
    cases w with
    | nil => cases h
    | cons b ws =>
      have hws : ws ∈ allWords N := ih (Nat.succ.inj h)
      cases b with
      | true =>
        exact List.mem_append_left _ (List.mem_map_of_mem (true :: ·) hws)
      | false =>
        exact List.mem_append_right _ (List.mem_map_of_mem (false :: ·) hws)

/-- Exponential Chernoff weight `wt(w) = 7^(ones w) * 4^(zeros w)`. -/
def wordWt : List Bool → Nat
  | [] => 1
  | true :: xs => 7 * wordWt xs
  | false :: xs => 4 * wordWt xs

private def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

private theorem sumNat_append (a b : List Nat) : sumNat (a ++ b) = sumNat a + sumNat b := by
  induction a with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_assoc]

private theorem sumNat_map_mul (c : Nat) (l : List α) (f : α → Nat) :
    sumNat (l.map (fun x => c * f x)) = c * sumNat (l.map f) := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.mul_add]

private theorem sumNat_allWords_wt (N : Nat) : sumNat ((allWords N).map wordWt) = 11 ^ N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [allWords, List.map_append, sumNat_append, List.map_map]
    have h1 : (allWords N).map (wordWt ∘ (true :: ·)) = (allWords N).map (fun w => 7 * wordWt w) := rfl
    have h2 : (allWords N).map (wordWt ∘ (false :: ·)) = (allWords N).map (fun w => 4 * wordWt w) := rfl
    rw [h1, h2, sumNat_map_mul, sumNat_map_mul, ih, Nat.pow_succ]
    omega

private theorem wordWt_sq_ge (w : List Bool) :
    3 ^ ones w * 16 ^ w.length ≤ wordWt w * wordWt w := by
  induction w with
  | nil => decide
  | cons b xs ih =>
    cases b with
    | false =>
      simp only [ones, List.length_cons, wordWt, Nat.pow_succ]
      have hre1 : 3 ^ ones xs * (16 ^ xs.length * 16) = 16 * (3 ^ ones xs * 16 ^ xs.length) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ ones xs * 16 ^ xs.length) 16]
      have hre2 : 4 * wordWt xs * (4 * wordWt xs) = 16 * (wordWt xs * wordWt xs) := by
        rw [Nat.mul_assoc 4, ← Nat.mul_assoc (wordWt xs) 4, Nat.mul_comm (wordWt xs) 4,
            Nat.mul_assoc 4 (wordWt xs), ← Nat.mul_assoc 4 4]
      rw [hre1, hre2]
      exact Nat.mul_le_mul_left 16 ih
    | true =>
      simp only [ones, List.length_cons, wordWt, Nat.pow_succ]
      have hre1 : 3 ^ ones xs * 3 * (16 ^ xs.length * 16) = 48 * (3 ^ ones xs * 16 ^ xs.length) := by
        rw [Nat.mul_assoc (3 ^ ones xs) 3, ← Nat.mul_assoc 3 (16 ^ xs.length),
            Nat.mul_comm 3 (16 ^ xs.length), Nat.mul_assoc (16 ^ xs.length) 3 16,
            ← Nat.mul_assoc (3 ^ ones xs), Nat.mul_comm (3 ^ ones xs * 16 ^ xs.length) (3 * 16)]
      have hre2 : 7 * wordWt xs * (7 * wordWt xs) = 49 * (wordWt xs * wordWt xs) := by
        rw [Nat.mul_assoc 7, ← Nat.mul_assoc (wordWt xs) 7, Nat.mul_comm (wordWt xs) 7,
            Nat.mul_assoc 7 (wordWt xs), ← Nat.mul_assoc 7 7]
      rw [hre1, hre2]
      have h48 : 48 * (3 ^ ones xs * 16 ^ xs.length) ≤ 49 * (3 ^ ones xs * 16 ^ xs.length) :=
        Nat.mul_le_mul_right _ (by decide)
      exact Nat.le_trans h48 (Nat.mul_le_mul_left 49 ih)

private theorem le_of_sq_le_sq {a b : Nat} (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hmul : b * b < a * a := by
      have h1 : b * b ≤ b * a := Nat.mul_le_mul_left b (by omega)
      have h2 : b * a < a * a := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      exact Nat.lt_of_le_of_lt h1 h2
    omega

private theorem sum_sq_weight_bound {α : Type} (c M : Nat) (f : α → Nat) (L : List α)
    (_hc : 1 ≤ c) (hL : ∀ x ∈ L, M ≤ c * (f x * f x)) :
    L.length * L.length * M ≤ c * (sumNat (L.map f) * sumNat (L.map f)) := by
  have hcross : ∀ x ∈ L, ∀ y ∈ L, M ≤ c * (f x * f y) := by
    intro x hx y hy
    have hfx := hL x hx
    have hfy := hL y hy
    apply le_of_sq_le_sq
    have hmul := Nat.mul_le_mul hfx hfy
    have hre : c * (f x * f x) * (c * (f y * f y)) = c * (f x * f y) * (c * (f x * f y)) := by
      have h1 : ∀ a b u v : Nat, a * (b * u) * (a * (v * v)) = a * (b * v) * (a * (u * v)) := by
        intro a b u v
        simp only [Nat.mul_assoc]
        -- bring `u` and `v` into canonical order `a * b * a * u * v * v`
        have hl : b * (u * (a * (v * v))) = b * (v * (a * (u * v))) := by
          have ha1 : u * (a * (v * v)) = a * (u * (v * v)) := by
            rw [← Nat.mul_assoc u a, Nat.mul_comm u a, Nat.mul_assoc]
          have ha2 : v * (a * (u * v)) = a * (v * (u * v)) := by
            rw [← Nat.mul_assoc v a, Nat.mul_comm v a, Nat.mul_assoc]
          have ha3 : u * (v * v) = v * (u * v) := by
            rw [← Nat.mul_assoc u v v, Nat.mul_comm u v, Nat.mul_assoc, Nat.mul_comm v u]
          rw [ha1, ha2, ha3]
        exact congrArg (a * ·) hl
      exact h1 c (f x) (f x) (f y)
    rw [← hre]
    exact hmul
  induction L with
  | nil => simp [sumNat]
  | cons x xs ih =>
    have hx : x ∈ x :: xs := List.Mem.head xs
    have hxs_sub : ∀ y ∈ xs, M ≤ c * (f y * f y) := fun y hy => hL y (List.Mem.tail x hy)
    have hxs_cross : ∀ y ∈ xs, ∀ z ∈ xs, M ≤ c * (f y * f z) :=
      fun y hy z hz => hcross y (List.Mem.tail x hy) z (List.Mem.tail x hz)
    have hih := ih hxs_sub hxs_cross
    have hlin : xs.length * M ≤ c * (f x * sumNat (xs.map f)) := by
      have hxy : ∀ y ∈ xs, M ≤ c * (f x * f y) := fun y hy => hcross x hx y (List.Mem.tail x hy)
      clear ih hih hxs_sub hxs_cross hL hcross hx
      induction xs with
      | nil => simp [sumNat]
      | cons y ys ihy =>
        simp only [List.length_cons, List.map_cons, sumNat, Nat.add_mul, Nat.one_mul, Nat.mul_add]
        have h1 := hxy y (List.Mem.head ys)
        have h2 := ihy (fun z hz => hxy z (List.Mem.tail y hz))
        omega
    have hfx : M ≤ c * (f x * f x) := hL x hx
    simp only [List.length_cons, List.map_cons, sumNat]
    have hlhs : (xs.length + 1) * (xs.length + 1) * M =
        xs.length * xs.length * M + 2 * (xs.length * M) + M := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.add_mul, Nat.add_mul,
          Nat.add_mul, Nat.one_mul]
      omega
    have hrhs : c * ((f x + sumNat (xs.map f)) * (f x + sumNat (xs.map f))) =
        c * (sumNat (xs.map f) * sumNat (xs.map f)) +
        2 * (c * (f x * sumNat (xs.map f))) + c * (f x * f x) := by
      have hsq : (f x + sumNat (xs.map f)) * (f x + sumNat (xs.map f)) =
          sumNat (xs.map f) * sumNat (xs.map f) + 2 * (f x * sumNat (xs.map f)) + f x * f x := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (sumNat (xs.map f)) (f x)]
        omega
      rw [hsq, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc c 2, Nat.mul_comm c 2, Nat.mul_assoc 2 c]
    rw [hlhs, hrhs]
    omega

/-- Clean version of `sumNat_nodup_le` using `List.erase`. -/
private theorem sumNat_erase {α : Type} [DecidableEq α] (f : α → Nat) (x : α) (U : List α)
    (hx : x ∈ U) : sumNat (U.map f) = f x + sumNat ((U.erase x).map f) := by
  induction U with
  | nil => cases hx
  | cons u us ih =>
    by_cases hux : u = x
    · subst hux
      simp [List.erase_cons_head, sumNat]
    · have hbeq : (u == x) = false := beq_false_of_ne hux
      have hxus : x ∈ us := by
        cases hx with
        | head => exact False.elim (hux rfl)
        | tail _ h => exact h
      simp only [List.erase_cons, hbeq, List.map_cons, sumNat, ih hxus]
      omega

private theorem mem_erase_of_ne {α : Type} [DecidableEq α] {x y : α} {U : List α}
    (hy : y ∈ U) (hne : y ≠ x) : y ∈ U.erase x := by
  induction U with
  | nil => cases hy
  | cons u us ih =>
    by_cases hux : u = x
    · subst hux
      simp only [List.erase_cons_head]
      cases hy with
      | head => exact False.elim (hne rfl)
      | tail _ h => exact h
    · have hbeq : (u == x) = false := beq_false_of_ne hux
      simp only [List.erase_cons, hbeq]
      cases hy with
      | head => exact List.Mem.head _
      | tail _ h => exact List.Mem.tail u (ih h)

private theorem sumNat_nodup_le {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (L U : List α), L.Nodup → (∀ x ∈ L, x ∈ U) → sumNat (L.map f) ≤ sumNat (U.map f)
  | [], _, _, _ => by simp [sumNat]
  | x :: xs, U, hnodup, hsub => by
    have hxU : x ∈ U := hsub x (List.Mem.head xs)
    have hnotmem : x ∉ xs := (List.nodup_cons.mp hnodup).1
    have hnodup_xs : xs.Nodup := (List.nodup_cons.mp hnodup).2
    have hsub' : ∀ y ∈ xs, y ∈ U.erase x := fun y hy =>
      mem_erase_of_ne (hsub y (List.Mem.tail x hy)) (fun heq => hnotmem (heq ▸ hy))
    have hih := sumNat_nodup_le f xs (U.erase x) hnodup_xs hsub'
    rw [sumNat_erase f x U hxU]
    simp only [List.map_cons, sumNat]
    omega

private theorem nodup_map_inj_on {α β : Type} (f : α → β) {L : List α}
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxs : xs.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs (fun a ha b hb => hinj a (List.Mem.tail x ha) b (List.Mem.tail x hb))⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    have heq := hinj y (List.Mem.tail x hy) x (List.Mem.head xs) hfy
    subst heq
    exact hx hy

private theorem mem_range_lt_clean : ∀ {n i : Nat}, i ∈ List.range n → i < n
  | 0, _, h => by cases h
  | n + 1, i, h => by
    rw [List.range_succ] at h
    rcases List.mem_append.mp h with h1 | h2
    · exact Nat.lt_succ_of_lt (mem_range_lt_clean h1)
    · cases h2 with
      | head => exact Nat.lt_succ_self n
      | tail _ h3 => cases h3

private theorem nodup_append_clean {α : Type} {a b : List α}
    (ha : a.Nodup) (hb : b.Nodup) (hdisj : ∀ x ∈ a, x ∉ b) : (a ++ b).Nodup := by
  induction a with
  | nil => exact hb
  | cons x xs ih =>
    have hx : x ∉ xs := (List.nodup_cons.mp ha).1
    have hxs : xs.Nodup := (List.nodup_cons.mp ha).2
    refine List.nodup_cons.mpr ⟨?_, ih hxs (fun y hy => hdisj y (List.Mem.tail x hy))⟩
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hx h1
    · exact hdisj x (List.Mem.head xs) h2

private theorem nodup_range_clean : ∀ n : Nat, (List.range n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    rw [List.range_succ]
    refine nodup_append_clean (nodup_range_clean n)
      (List.nodup_cons.mpr ⟨(fun h => by cases h), List.nodup_nil⟩) ?_
    intro x hx hmem
    have hlt := mem_range_lt_clean hx
    cases hmem with
    | head => exact Nat.lt_irrefl n hlt
    | tail _ h2 => cases h2

private theorem nodup_oddResidues (N : Nat) : (oddResidues N).Nodup := by
  unfold oddResidues
  exact nodup_map_inj_on (fun i => 2 * i + 1) (nodup_range_clean (2 ^ (N - 1)))
    (fun _ _ _ _ h => by dsimp only at h; omega)

private theorem nodup_filter {α : Type} (p : α → Bool) {L : List α} (h : L.Nodup) :
    (L.filter p).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∉ xs := (List.nodup_cons.mp h).1
    have hxs : xs.Nodup := (List.nodup_cons.mp h).2
    simp only [List.filter_cons]
    cases p x with
    | false => exact ih hxs
    | true =>
      exact List.nodup_cons.mpr ⟨fun hm => hx (List.mem_filter.mp hm).1, ih hxs⟩

private theorem countP_eq_filter_length {α : Type} (p : α → Bool) (L : List α) :
    L.countP p = (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, List.filter_cons]
    cases p x <;> simp [ih]

private theorem mem_oddResidues_lt {N r0 : Nat} (hN : 1 ≤ N) (h : r0 ∈ oddResidues N) :
    r0 < 2 ^ N ∧ r0 % 2 = 1 := by
  unfold oddResidues at h
  rcases List.mem_map.mp h with ⟨i, hi, rfl⟩
  have hilt : i < 2 ^ (N - 1) := mem_range_lt_clean hi
  have h2pow : 2 ^ N = 2 * 2 ^ (N - 1) := by
    cases N with
    | zero => omega
    | succ k =>
      change 2 ^ (k + 1) = 2 * 2 ^ k
      rw [Nat.pow_succ, Nat.mul_comm]
  exact ⟨by omega, by omega⟩

/-- **R4 Exponential Decay Theorem for Single-Level Exact Coverage**:
    For ALL `N ≥ 2` and `d ∈ {1, -1}`:
      `(coveredCount d N)^2 * 128^N ≤ 8 * (totalCount N)^2 * 121^N`
    (equivalently `coveredCount / totalCount ≤ √8 · (121/128)^(N/2) ≈ 2.83 · 0.9723^N`). -/
theorem single_level_coverage_exp_decay (d : Int) (N : Nat) (hd : d = 1 ∨ d = -1) (hN : 2 ≤ N) :
    coveredCount d N * coveredCount d N * 128 ^ N ≤
      8 * (totalCount N * totalCount N * 121 ^ N) := by
  let S := (oddResidues N).filter (fun r0 => decideCert d N r0)
  let W := S.map (fun (r0 : Nat) => parityWordZ N d (r0 : Int))
  have hlenS : S.length = coveredCount d N := (countP_eq_filter_length _ _).symm
  have hlenW : W.length = coveredCount d N := by simp [W, hlenS]
  have hW_nodup : W.Nodup := by
    refine nodup_map_inj_on _ (nodup_filter _ (nodup_oddResidues N)) ?_
    intro r1 hr1 r2 hr2 heq
    have h1 := (mem_oddResidues_lt (by omega) (List.mem_filter.mp hr1).1).1
    have h2 := (mem_oddResidues_lt (by omega) (List.mem_filter.mp hr2).1).1
    exact parityWordZ_inj_mod_pow2 N d hd h1 h2 heq
  have hW_sub : ∀ w ∈ W, w ∈ allWords N := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨r0, _, rfl⟩
    exact mem_allWords_of_length (parityWordZ_length N d (r0 : Int))
  have hW_wt : ∀ w ∈ W, 32 ^ N ≤ 2 * (wordWt w * wordWt w) := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨r0, hr0, rfl⟩
    have hdec : decideCert d N r0 = true := (List.mem_filter.mp hr0).2
    have hfd : IsFirstDescentWord N (parityWordZ N d (r0 : Int)) :=
      (isFirstDescentWordB_iff N _).mp hdec
    have hpre := hfd.2.1 (N - 1) (by omega) (by omega)
    have hones_le : ones ((parityWordZ N d (r0 : Int)).take (N - 1)) ≤ ones (parityWordZ N d (r0 : Int)) := by
      have hsplit := List.take_append_drop (N - 1) (parityWordZ N d (r0 : Int))
      have := congrArg ones hsplit
      rw [ones_append] at this
      omega
    have h3ge : 2 ^ (N - 1) < 3 ^ ones (parityWordZ N d (r0 : Int)) :=
      Nat.lt_of_lt_of_le hpre (Nat.pow_le_pow_right (by decide) hones_le)
    have h2N : 2 ^ N ≤ 2 * 3 ^ ones (parityWordZ N d (r0 : Int)) := by
      have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
        cases N with | zero => omega | succ k => simp [Nat.pow_succ, Nat.mul_comm]
      omega
    have hwsq := wordWt_sq_ge (parityWordZ N d (r0 : Int))
    rw [parityWordZ_length] at hwsq
    have h32 : 32 ^ N = 2 ^ N * 16 ^ N := by
      rw [← Nat.mul_pow]
    rw [h32]
    have h1 : 2 ^ N * 16 ^ N ≤ 2 * 3 ^ ones (parityWordZ N d (r0 : Int)) * 16 ^ N :=
      Nat.mul_le_mul_right _ h2N
    rw [Nat.mul_assoc] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 2 hwsq)
  have hsum_le : sumNat (W.map wordWt) ≤ 11 ^ N := by
    rw [← sumNat_allWords_wt N]
    exact sumNat_nodup_le wordWt W (allWords N) hW_nodup hW_sub
  have hbd := sum_sq_weight_bound 2 (32 ^ N) wordWt W (by decide) hW_wt
  rw [hlenW] at hbd
  have h121 : sumNat (W.map wordWt) * sumNat (W.map wordWt) ≤ 121 ^ N := by
    have hsq := Nat.mul_le_mul hsum_le hsum_le
    have h11 : 11 ^ N * 11 ^ N = 121 ^ N := by rw [← Nat.mul_pow]
    rwa [h11] at hsq
  have hcore : coveredCount d N * coveredCount d N * 32 ^ N ≤ 2 * 121 ^ N :=
    Nat.le_trans hbd (Nat.mul_le_mul_left 2 h121)
  have h4N : 4 ^ N = 4 * (totalCount N * totalCount N) := by
    rw [totalCount_eq]
    have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
      cases N with | zero => omega | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    have h4 : 4 ^ N = 2 ^ N * 2 ^ N := by rw [← Nat.mul_pow]
    rw [h4, hpow]
    rw [Nat.mul_assoc 2, ← Nat.mul_assoc (2 ^ (N - 1)) 2, Nat.mul_comm (2 ^ (N - 1)) 2,
        Nat.mul_assoc 2 (2 ^ (N - 1)), ← Nat.mul_assoc 2 2]
  have h128 : 128 ^ N = 32 ^ N * 4 ^ N := by rw [← Nat.mul_pow]
  rw [h128, ← Nat.mul_assoc]
  have hmul := Nat.mul_le_mul_right (4 ^ N) hcore
  have hre : 2 * 121 ^ N * 4 ^ N = 8 * (totalCount N * totalCount N * 121 ^ N) := by
    rw [h4N]
    have hmul24 : ∀ A B : Nat, 2 * A * (4 * B) = 8 * (B * A) := by
      intro A B
      rw [Nat.mul_assoc 2 A (4 * B), Nat.mul_comm A (4 * B), Nat.mul_assoc 4 B A,
          ← Nat.mul_assoc 2 4 (B * A)]
    exact hmul24 (121 ^ N) (totalCount N * totalCount N)
  exact Nat.le_trans hmul (Nat.le_of_eq hre)

/-- **R4 Stratified Uncovered Exponential Decay (Coverage `≥ 1 - 2 · (121/128)^(N/2) → 1`)**:
    For ALL `N ≥ 2` and `d ∈ {1, -1}`:
      `(stratUncovCount d N)^2 * 128^N ≤ 4 * (totalCount N)^2 * 121^N`. -/
theorem stratified_uncovered_exp_decay (d : Int) (N : Nat) (hd : d = 1 ∨ d = -1) (hN : 2 ≤ N) :
    stratUncovCount d N * stratUncovCount d N * 128 ^ N ≤
      4 * (totalCount N * totalCount N * 121 ^ N) := by
  let U := (oddResidues N).filter (fun r0 => !(decideStratified d N r0))
  let W := U.map (fun (r0 : Nat) => parityWordZ N d (r0 : Int))
  have hcompl : ∀ (p : Nat → Bool) (L : List Nat),
      L.countP p + L.countP (fun x => !(p x)) = L.length := by
    intro p L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.countP_cons, List.length_cons]
      cases p x <;> simp <;> omega
  have hlenU : U.length = stratUncovCount d N := by
    have hc := hcompl (fun r0 => decideStratified d N r0) (oddResidues N)
    have h1 := countP_eq_filter_length (fun r0 => !(decideStratified d N r0)) (oddResidues N)
    dsimp only [U]
    rw [← h1]
    unfold stratUncovCount stratCoveredCount totalCount
    omega
  have hlenW : W.length = stratUncovCount d N := by simp [W, hlenU]
  have hW_nodup : W.Nodup := by
    refine nodup_map_inj_on _ (nodup_filter _ (nodup_oddResidues N)) ?_
    intro r1 hr1 r2 hr2 heq
    have h1 := (mem_oddResidues_lt (by omega) (List.mem_filter.mp hr1).1).1
    have h2 := (mem_oddResidues_lt (by omega) (List.mem_filter.mp hr2).1).1
    exact parityWordZ_inj_mod_pow2 N d hd h1 h2 heq
  have hW_sub : ∀ w ∈ W, w ∈ allWords N := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨r0, _, rfl⟩
    exact mem_allWords_of_length (parityWordZ_length N d (r0 : Int))
  have hW_wt : ∀ w ∈ W, 32 ^ N ≤ 1 * (wordWt w * wordWt w) := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨r0, hr0, rfl⟩
    have hnot : decideStratified d N r0 = false := by
      have hf := (List.mem_filter.mp hr0).2
      cases hd0 : decideStratified d N r0
      · rfl
      · rw [hd0] at hf; simp at hf
    have hodd := (mem_oddResidues_lt (by omega) (List.mem_filter.mp hr0).1).2
    have hnot_strat : ¬ StratifiedCert d N r0 := by
      intro hs
      have ht := (decideStratified_iff_StratifiedCert d N r0 hd hodd).mpr hs
      rw [hnot] at ht; cases ht
    -- Since `decideStratified = false`, `findFirstDescentAux d r0 1 N = none`, so `2^N < 3^(ones w)`!
    have hnone : findFirstDescentAux d r0 1 N = Option.none := by
      unfold decideStratified at hnot
      cases hfa : findFirstDescentAux d r0 1 N with
      | none => rfl
      | some k =>
        rw [hfa] at hnot
        rcases findFirstDescentAux_some (by decide) hfa with ⟨hk1, _, h3lt, _⟩
        have hk2 : 2 ≤ k := by
          by_cases h1 : k = 1
          · subst h1
            have hb : parityBitZ (r0 : Int) = true := decide_eq_true (by omega)
            simp only [parityWordZ, hb, ones] at h3lt; omega
          · omega
        dsimp only at hnot
        have hd2 : decide (2 ≤ k) = true := decide_eq_true hk2
        rw [hd2] at hnot
        cases hnot
    have hgt := findFirstDescentAux_none (by decide) hnone N (by omega) (by omega)
    have hwsq := wordWt_sq_ge (parityWordZ N d (r0 : Int))
    rw [parityWordZ_length] at hwsq
    have h32 : 32 ^ N = 2 ^ N * 16 ^ N := by rw [← Nat.mul_pow]
    rw [h32, Nat.one_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hgt)) hwsq
  have hsum_le : sumNat (W.map wordWt) ≤ 11 ^ N := by
    rw [← sumNat_allWords_wt N]
    exact sumNat_nodup_le wordWt W (allWords N) hW_nodup hW_sub
  have hbd := sum_sq_weight_bound 1 (32 ^ N) wordWt W (by decide) hW_wt
  rw [hlenW, Nat.one_mul] at hbd
  have h121 : sumNat (W.map wordWt) * sumNat (W.map wordWt) ≤ 121 ^ N := by
    have hsq := Nat.mul_le_mul hsum_le hsum_le
    have h11 : 11 ^ N * 11 ^ N = 121 ^ N := by rw [← Nat.mul_pow]
    rwa [h11] at hsq
  have hcore : stratUncovCount d N * stratUncovCount d N * 32 ^ N ≤ 121 ^ N :=
    Nat.le_trans hbd h121
  have h4N : 4 ^ N = 4 * (totalCount N * totalCount N) := by
    rw [totalCount_eq]
    have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
      cases N with | zero => omega | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    have h4 : 4 ^ N = 2 ^ N * 2 ^ N := by rw [← Nat.mul_pow]
    rw [h4, hpow]
    rw [Nat.mul_assoc 2, ← Nat.mul_assoc (2 ^ (N - 1)) 2, Nat.mul_comm (2 ^ (N - 1)) 2,
        Nat.mul_assoc 2 (2 ^ (N - 1)), ← Nat.mul_assoc 2 2]
  have h128 : 128 ^ N = 32 ^ N * 4 ^ N := by rw [← Nat.mul_pow]
  rw [h128, ← Nat.mul_assoc]
  have hmul := Nat.mul_le_mul_right (4 ^ N) hcore
  have hre : 121 ^ N * 4 ^ N = 4 * (totalCount N * totalCount N * 121 ^ N) := by
    rw [h4N, Nat.mul_comm (121 ^ N) (4 * (totalCount N * totalCount N)), Nat.mul_assoc 4]
  exact Nat.le_trans hmul (Nat.le_of_eq hre)

/-! ## Section 7: Exhaustive Finite Verification & Non-Trivial Witnesses -/

/-- Exhaustive kernel-checked verification of exact single-level counts, stratified counts,
    and R2 anti-invariance across ALL odd residues for `N = 2..7`. -/
theorem exhaustive_counts_and_R2_N2_to_N7 :
    coveredCount 1 2 = 1 ∧ coveredCount (-1) 2 = 1 ∧ stratCoveredCount 1 2 = 1 ∧
    coveredCount 1 3 = 0 ∧ coveredCount (-1) 3 = 0 ∧ stratCoveredCount 1 3 = 2 ∧
    coveredCount 1 4 = 1 ∧ coveredCount (-1) 4 = 1 ∧ stratCoveredCount 1 4 = 5 ∧
    coveredCount 1 5 = 2 ∧ coveredCount (-1) 5 = 2 ∧ stratCoveredCount 1 5 = 12 ∧
    coveredCount 1 6 = 0 ∧ coveredCount (-1) 6 = 0 ∧ stratCoveredCount 1 6 = 24 ∧
    coveredCount 1 7 = 3 ∧ coveredCount (-1) 7 = 3 ∧ stratCoveredCount 1 7 = 51 ∧
    (oddResidues 7).all (fun r0 => !(decideCert 1 7 r0 && decideCert (-1) 7 r0)) = true := by
  decide

/-- Non-trivial witnesses simultaneously satisfying R1, R2, R3:
    `N = 4, r0 = 3` (`3 → 5 → 8 → 4 → 2 < 3`),
    `N = 5, r0 = 11` (`11 → 17 → 26 → 13 → 20 → 10 < 11`),
    `N = 7, r0 = 7` (`7 → 11 → 17 → 26 → 13 → 20 → 10 → 5 < 7`). -/
theorem witnesses_nontrivial_R1_R2 :
    Cert 1 4 3 ∧ ¬ Cert (-1) 4 3 ∧ CollatzResearch.iterT 4 3 = 2 ∧
    Cert 1 5 11 ∧ ¬ Cert (-1) 5 11 ∧ CollatzResearch.iterT 5 11 = 10 ∧
    Cert 1 7 7 ∧ ¬ Cert (-1) 7 7 ∧ CollatzResearch.iterT 7 7 = 5 := by
  refine ⟨?_, ?_, by decide, ?_, ?_, by decide, ?_, ?_, by decide⟩
  · exact (decideCert_iff_Cert 1 4 3 (Or.inl rfl)).mp (by decide)
  · intro h; exact cert_anti_invariant ⟨1, Or.inl rfl, 4, by decide, 3, by decide, by decide⟩
      ((decideCert_iff_Cert 1 4 3 (Or.inl rfl)).mp (by decide)) h
  · exact (decideCert_iff_Cert 1 5 11 (Or.inl rfl)).mp (by decide)
  · intro h; exact cert_anti_invariant ⟨1, Or.inl rfl, 5, by decide, 11, by decide, by decide⟩
      ((decideCert_iff_Cert 1 5 11 (Or.inl rfl)).mp (by decide)) h
  · exact (decideCert_iff_Cert 1 7 7 (Or.inl rfl)).mp (by decide)
  · intro h; exact cert_anti_invariant ⟨1, Or.inl rfl, 7, by decide, 7, by decide, by decide⟩
      ((decideCert_iff_Cert 1 7 7 (Or.inl rfl)).mp (by decide)) h

/-- All-depth separation on the `T_-` cycle `5 → 7 → 10 → 5`:
    `T_+` certifies descent of `5` already at `k = 2` (`T_+^2(5) = 4 < 5`),
    whereas `T_-` NEVER certifies `StratifiedCert (-1) N (5 % 2^N)` for ANY `N ≥ 2`! -/
theorem witness_Tminus_cycle5_all_N_separated :
    Cert 1 2 (5 % 4) ∧
    (∀ N : Nat, 2 ≤ N → ¬ StratifiedCert (-1) N (5 % 2 ^ N)) := by
  constructor
  · exact (decideCert_iff_Cert 1 2 1 (Or.inl rfl)).mp (by decide)
  · intro N hN hs
    rcases stratified_sound_iterTMinus hs with ⟨k, hk2, hkN, hdesc⟩
    have hlt := hdesc 5 (by decide) (by rw [Nat.mod_mod])
    -- Yet every iterate of `5` under `TMinus` stays in `{5, 7, 10}`, hence `≥ 5`!
    have hge5 : ∀ m : Nat, 5 ≤ CollatzResearch.iterTMinus m 5 := by
      have hcyc : ∀ m : Nat, CollatzResearch.iterTMinus m 5 = 5 ∨
          CollatzResearch.iterTMinus m 5 = 7 ∨ CollatzResearch.iterTMinus m 5 = 10 := by
        intro m
        induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          have hstep : CollatzResearch.iterTMinus (m + 1) 5 =
              CollatzResearch.TMinus (CollatzResearch.iterTMinus m 5) := by
            have h := iterTadZ_nat_minus (m + 1) (by decide : 1 ≤ 5)
            have h1 := iterTadZ_nat_minus m (by decide : 1 ≤ 5)
            have hrec : ∀ t (z : Int), iterTadZ (t + 1) (-1) z = TadZ (-1) (iterTadZ t (-1) z) := by
              intro t
              induction t with
              | zero => intro z; rfl
              | succ t iht => intro z; simpa [iterTadZ] using iht (TadZ (-1) z)
            have h2 := hrec m ((5 : Nat) : Int)
            rw [h, h1] at h2
            have hpos : 1 ≤ CollatzResearch.iterTMinus m 5 := by
              rcases ih with h5 | h7 | h10 <;> omega
            rw [TadZ_nat_minus hpos] at h2
            omega
          rw [hstep]
          rcases ih with h5 | h7 | h10
          · rw [h5]; exact Or.inr (Or.inl (by decide))
          · rw [h7]; exact Or.inr (Or.inr (by decide))
          · rw [h10]; exact Or.inl (by decide)
      intro m
      rcases hcyc m with h5 | h7 | h10 <;> omega
    have := hge5 k
    omega

/-! ## Section 8: Deliverable 5 — Formalized No-Go Theorems for Failed Approaches -/

/-- Full conjugation involution `(d, r0) ↦ (-d, (2^N - r0) % 2^N)` from `TZ_neg_intertwine`. -/
def iotaFull (x : CertInput) : CertInput :=
  { d       := -x.d
    hd      := by rcases x.hd with h | h <;> simp [h]
    N       := x.N
    hN      := x.hN
    r0      := 2 ^ x.N - x.r0
    hr0_lt  := by have := x.hr0_lt; have := x.hr0_odd; omega
    hr0_odd := by
      have he := pow2_even (by have := x.hN; omega : 1 ≤ x.N)
      have := x.hr0_lt; have := x.hr0_odd; omega }

private theorem parityWordZ_full_conj (x : CertInput) :
    parityWordZ x.N (iotaFull x).d ((iotaFull x).r0 : Int) = parityWordZ x.N x.d (x.r0 : Int) := by
  dsimp only [iotaFull]
  have hd_neg : -x.d = 1 ∨ -x.d = -1 := by rcases x.hd with h | h <;> simp [h]
  have hmod : (((2 ^ x.N - x.r0 : Nat) : Int) - (-(x.r0 : Int))) % ((2 ^ x.N : Nat) : Int) = 0 := by
    have hlt := x.hr0_lt
    have : ((2 ^ x.N - x.r0 : Nat) : Int) - (-(x.r0 : Int)) = ((2 ^ x.N : Nat) : Int) := by omega
    rw [this, Int.emod_self]
  rw [parityWordZ_mod_pow2 x.N (-x.d) _ (-(x.r0 : Int)) hd_neg hmod]
  -- Now prove `parityWordZ k (-d) (-z) = parityWordZ k d z`
  suffices ∀ k (z : Int), parityWordZ k (-x.d) (-z) = parityWordZ k x.d z from this x.N (x.r0 : Int)
  intro k
  induction k with
  | zero => intro z; rfl
  | succ k ih =>
    intro z
    have hbit : parityBitZ (-z) = parityBitZ z := by
      unfold parityBitZ
      by_cases hz : z % 2 = 0
      · have hnz : (-z) % 2 = 0 := by omega
        simp [hz, hnz]
      · have hnz : (-z) % 2 ≠ 0 := by omega
        simp [hz, hnz]
    simp only [parityWordZ, hbit, TadZ_neg_intertwine x.d z x.hd]
    exact congrArg (parityBitZ z :: ·) (ih (TadZ x.d z))

/-- **No-Go 1 (Full-Conjugation Obstruction)**:
    Any certificate `P` that depends only on the `N`-step parity word (`P x ↔ Q x.N (parityWordZ ...)`)
    is invariant under `iotaFull` (`(d, r0) ↦ (-d, 2^N - r0)`), hence CANNOT satisfy R2 under `iotaFull`
    whenever `P` is nonempty! -/
theorem nogo_full_conj_invariant_violates_R2
    (P : CertInput → Prop) (Q : Nat → List Bool → Prop)
    (hfac : ∀ x : CertInput, P x ↔ Q x.N (parityWordZ x.N x.d (x.r0 : Int)))
    (hnonempty : ∃ x : CertInput, P x) :
    ¬ (∀ x : CertInput, P x → ¬ P (iotaFull x)) := by
  intro hall
  rcases hnonempty with ⟨x, hx⟩
  have hqx : Q x.N (parityWordZ x.N x.d (x.r0 : Int)) := (hfac x).mp hx
  have hpw := parityWordZ_full_conj x
  have hix : P (iotaFull x) := (hfac (iotaFull x)).mpr (by
    change Q x.N (parityWordZ x.N (iotaFull x).d ((iotaFull x).r0 : Int))
    rw [hpw]
    exact hqx)
  exact hall x hx hix

/-- Unstratified contraction predicate (drops the first-hitting prefix condition). -/
def UnstratifiedContraction (x : CertInput) : Prop :=
  3 ^ ones (parityWordZ x.N x.d (x.r0 : Int)) < 2 ^ x.N

/-- **No-Go 2 (Unstratified Contraction Violates R2)**:
    Dropping the exact first-hitting condition breaks R2 at `N = 4, r0 = 3`:
    BOTH `T_+` (`w = 1100, S = 2`) and `T_-` (`w = 1001, S = 2`) satisfy `3^2 < 16`! -/
theorem nogo_unstratified_contraction_violates_R2 :
    ¬ (∀ x : CertInput, UnstratifiedContraction x → ¬ UnstratifiedContraction (iota x)) := by
  intro hall
  have h1 : UnstratifiedContraction witnessInputN4r3 := by unfold UnstratifiedContraction; decide
  have h2 : UnstratifiedContraction (iota witnessInputN4r3) := by unfold UnstratifiedContraction; decide
  exact hall witnessInputN4r3 h1 h2

/-- **No-Go 3 (Separable `Sign ∧ Mod` Predicates Cannot Satisfy R3)**:
    If a certificate decomposes as `Sign x ∧ Mod x` where `Sign` alone is `ι`-anti-invariant
    (like BSDMTool's parallel sign gate + mod gate), then replacing `Mod` by `True` STILL
    satisfies R2 — making R3 (`¬(∀ x, Cert' x → ¬ Cert' (ι x))`) provably impossible! -/
theorem nogo_separable_sign_mod_violates_R3
    {α : Type} (ι : α → α) (Sign : α → Prop)
    (hSign_anti : ∀ x : α, Sign x → ¬ Sign (ι x)) :
    let CertTriv := fun x : α => Sign x ∧ True
    ∀ x : α, CertTriv x → ¬ CertTriv (ι x) := by
  intro CertTriv x ⟨hs, _⟩ ⟨hsi, _⟩
  exact hSign_anti x hs hsi

end CollatzResearch.CoupledDescentCert
