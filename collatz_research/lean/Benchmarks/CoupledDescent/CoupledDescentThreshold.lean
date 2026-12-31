import Benchmarks.CoupledDescent.CoupledDescentCert

/-!
# CoupledDescentThreshold: Sharp Modulus & Prefix Threshold Classification (T1–T5)

Pure-`Init` Lean `v4.14.0` formalization (zero `Mathlib`, zero `sorry`, zero `axiom`,
zero `native_decide`, zero `Classical.choice`; axioms strictly within `{propext, Quot.sound}`).

Upgrades `CoupledDescentCert.lean` (kept 100% read-only) into a sharp classification over the
modulus parameter `m ≥ 1` and prefix depth `j`:

- **Core**: `CertMod m d N r0` with `CertMod_self_iff_Cert : CertMod N d N r0 ↔ Cert d N r0`,
  prefix-word forcing `congruence_forces_parityWord_prefix`, full iff
  `parityWord_prefix_iff_congruence`, and exact active-depth characterization
  `activeDepth_iff_exists_pow3_between`.
- **T1 (`T1_anti_invariant_threshold`)**: `∀ m N, 2 ≤ m → ∀ x : CertInput, CertMod m x.d x.N x.r0 → ¬ CertMod m (-x.d) x.N x.r0`.
- **T2 (`T2_mod2_anti_invariant_failure`, `T2_mod2_fails_all_active`)**: `m = 1` breaks anti-invariance.
- **T3 (`T3_soundness_threshold_active`, `T3_soundness_threshold_active_both_signs`)**:
  Unified adversarial construction `w_bad = w.take m ++ 1^(N - m)` proving soundness fails for
  every active `N` and every `1 ≤ m < N`; plus `T3_impossible_unconstrained_at_N3` formally
  proving why `ActiveDepth N` cannot be dropped (at `N = 3`, `CertMod` is identically `False`).
- **T4 (`T4_prefix_ge2_still_anti_invariant`, `T4_prefix_N2_N3_always_anti_invariant`,
  `T4_prefix_le1_breaks_R2_all_N_ge4`)**: Exact sharp prefix threshold is `j = 2` (NOT `j = N - 1`):
  R2 already holds for all `j ≥ 2` (refuting naive `j < N` failure for `2 ≤ j < N`), while
  for `j ≤ 1` R2 fails at every `N ≥ 4` (and still holds at `N ∈ {2, 3}`).
- **T5 (`T5_classification_truncated_iff`, `T5_classification_unrestricted_periodic_iff`,
  `T5_nogo_unrestricted_m_gt_N_counterexample`)**: Exact `↔ m = N` classification under `1 ≤ m ≤ N`
  or `Periodic2PowN`, plus the formal counterexample `(N = 4, m = 5)` showing `m > N` breaks
  the unrestricted `→ m = N` direction without `Periodic2PowN`.
-/

namespace CollatzResearch.CoupledDescentThreshold

open CollatzResearch.CoupledDescentCert

/-! ## Section 1: `CertMod`, Wave-Sum Append, Prefix Forcing & Active Depth -/

private theorem one_le_pow {a : Nat} (ha : 1 ≤ a) : ∀ k : Nat, 1 ≤ a ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (one_le_pow ha k) ha

private theorem pow3_odd (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem pow2_even {N : Nat} (hN : 1 ≤ N) : 2 ^ N % 2 = 0 := by
  cases N with
  | zero => omega
  | succ k => rw [Nat.pow_succ]; omega

/-- Generalized modulus-`2^m` certificate predicate (`1 ≤ m`). -/
def CertMod (m : Nat) (d : Int) (N r0 : Nat) : Prop :=
  ∃ w : List Bool, IsFirstDescentWord N w ∧
    (((3 ^ ones w : Nat) : Int) * (r0 : Int) + d * ((wordC w : Nat) : Int)) %
      ((2 ^ m : Nat) : Int) = 0

/-- Exact equivalence `CertMod N ↔ Cert`. -/
theorem CertMod_self_iff_Cert (d : Int) (N r0 : Nat) :
    CertMod N d N r0 ↔ Cert d N r0 := Iff.rfl

/-- Exact wave-sum append law: `W_3(u ++ v) = 3^(ones v) * W_3(u) + 2^(u.length) * W_3(v)`. -/
theorem wordC_append (u v : List Bool) :
    wordC (u ++ v) = 3 ^ ones v * wordC u + 2 ^ u.length * wordC v := by
  induction u with
  | nil => simp [wordC]
  | cons b u ih =>
    cases b with
    | false =>
      change 2 * wordC (u ++ v) =
        3 ^ ones v * (2 * wordC u) + 2 ^ (u.length + 1) * wordC v
      rw [ih, Nat.mul_add, Nat.pow_succ,
          ← Nat.mul_assoc 2 (3 ^ ones v), Nat.mul_comm 2 (3 ^ ones v), Nat.mul_assoc,
          ← Nat.mul_assoc 2 (2 ^ u.length), Nat.mul_comm 2 (2 ^ u.length)]
    | true =>
      change 3 ^ ones (u ++ v) + 2 * wordC (u ++ v) =
        3 ^ ones v * (3 ^ ones u + 2 * wordC u) + 2 ^ (u.length + 1) * wordC v
      rw [ones_append, ih, Nat.pow_add, Nat.pow_succ, Nat.mul_add, Nat.mul_add,
          Nat.mul_comm (3 ^ ones u) (3 ^ ones v),
          ← Nat.mul_assoc 2 (3 ^ ones v), Nat.mul_comm 2 (3 ^ ones v), Nat.mul_assoc,
          ← Nat.mul_assoc 2 (2 ^ u.length), Nat.mul_comm 2 (2 ^ u.length), Nat.add_assoc]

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

private theorem dvd_of_gcd_one_mul_nat {m u v : Nat} (hcop : Nat.gcd m u = 1) (hdvd : m ∣ u * v) :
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

private theorem gcd_pow2_pow3 (m s : Nat) : Nat.gcd (2 ^ m) (3 ^ s) = 1 := by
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
          have : 3 ∣ 2 ^ k := dvd_of_gcd_one_mul_nat hcop (by rw [Nat.pow_succ, Nat.mul_comm] at h; exact h)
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
    let g := Nat.gcd (2 ^ m) (3 ^ s * 3)
    have hgm : g ∣ 2 ^ m := Nat.gcd_dvd_left _ _
    have hg3s3 : g ∣ 3 ^ s * 3 := Nat.gcd_dvd_right _ _
    have hg3 : Nat.gcd g 3 = 1 := by
      have hd : Nat.gcd g 3 ∣ Nat.gcd (2 ^ m) 3 :=
        Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left g 3) hgm) (Nat.gcd_dvd_right g 3)
      rw [hcop2 m] at hd
      exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) (Nat.gcd_pos_of_pos_right g (by decide))
    have hg_3s : g ∣ 3 ^ s := dvd_of_gcd_one_mul_nat hg3 (by rw [Nat.mul_comm]; exact hg3s3)
    have hgd : g ∣ Nat.gcd (2 ^ m) (3 ^ s) := Nat.dvd_gcd hgm hg_3s
    rw [ih] at hgd
    exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hgd)
      (Nat.gcd_pos_of_pos_left _ (one_le_pow (by decide : 1 ≤ 2) m))

private theorem dvd_int_of_gcd_pow2_pow3 {m s : Nat} {v : Int}
    (hdvd : ((2 ^ m : Nat) : Int) ∣ ((3 ^ s : Nat) : Int) * v) :
    ((2 ^ m : Nat) : Int) ∣ v := by
  obtain ⟨x, y, hxy⟩ := gcd_bezout (3 ^ s) (2 ^ m)
  rw [gcd_pow2_pow3 m s] at hxy
  rcases hdvd with ⟨k, hk⟩
  refine ⟨x * v + y * k, ?_⟩
  have h1 : (((2 ^ m : Nat) : Int) * x + ((3 ^ s : Nat) : Int) * y) * v = 1 * v :=
    congrArg (· * v) (by simpa using hxy)
  have hstep : ((2 ^ m : Nat) : Int) * (x * v + y * k) =
      (((2 ^ m : Nat) : Int) * x + ((3 ^ s : Nat) : Int) * y) * v := by
    rw [Int.add_mul, Int.mul_add, Int.mul_assoc,
        Int.mul_comm (((3 ^ s : Nat) : Int) * y) v, ← Int.mul_assoc v,
        Int.mul_comm v ((3 ^ s : Nat) : Int), hk,
        Int.mul_assoc ((2 ^ m : Nat) : Int) k y, Int.mul_comm k y,
        ← Int.mul_assoc ((2 ^ m : Nat) : Int) y k]
  rw [hstep, h1, Int.one_mul]

/-- Key prefix reduction: for any `m ≤ w.length`, `3^(ones w) * z + d * wordC w ≡ 0 (mod 2^m)`
    holds iff the prefix `u = w.take m` satisfies `3^(ones u) * z + d * wordC u ≡ 0 (mod 2^m)`. -/
theorem congruence_prefix_reduction_iff (m : Nat) (w : List Bool) (d z : Int)
    (hm : m ≤ w.length) :
    (((3 ^ ones w : Nat) : Int) * z + d * ((wordC w : Nat) : Int)) % ((2 ^ m : Nat) : Int) = 0 ↔
    (((3 ^ ones (w.take m) : Nat) : Int) * z + d * ((wordC (w.take m) : Nat) : Int)) %
      ((2 ^ m : Nat) : Int) = 0 := by
  let u := w.take m
  let v := w.drop m
  have hw : w = u ++ v := (List.take_append_drop m w).symm
  have hu_len : u.length = m := by
    dsimp only [u]; rw [List.length_take, Nat.min_eq_left hm]
  have hident :
      ((3 ^ ones w : Nat) : Int) * z + d * ((wordC w : Nat) : Int) =
      ((3 ^ ones v : Nat) : Int) *
        (((3 ^ ones u : Nat) : Int) * z + d * ((wordC u : Nat) : Int)) +
      ((2 ^ m : Nat) : Int) * (d * ((wordC v : Nat) : Int)) := by
    conv => lhs; rw [hw, ones_append, wordC_append, hu_len]
    rw [Nat.pow_add, Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
        Int.mul_add, Int.mul_add]
    have h1 : ((3 ^ ones u : Nat) : Int) * ((3 ^ ones v : Nat) : Int) * z =
        ((3 ^ ones v : Nat) : Int) * (((3 ^ ones u : Nat) : Int) * z) := by
      rw [Int.mul_comm ((3 ^ ones u : Nat) : Int), Int.mul_assoc]
    have h2 : d * (((3 ^ ones v : Nat) : Int) * ((wordC u : Nat) : Int)) =
        ((3 ^ ones v : Nat) : Int) * (d * ((wordC u : Nat) : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm d ((3 ^ ones v : Nat) : Int), Int.mul_assoc]
    have h3 : d * (((2 ^ m : Nat) : Int) * ((wordC v : Nat) : Int)) =
        ((2 ^ m : Nat) : Int) * (d * ((wordC v : Nat) : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm d ((2 ^ m : Nat) : Int), Int.mul_assoc]
    rw [h1, h2, h3, Int.add_assoc]
  constructor
  · intro hfull
    have hdvd_full : ((2 ^ m : Nat) : Int) ∣
        (((3 ^ ones w : Nat) : Int) * z + d * ((wordC w : Nat) : Int)) :=
      Int.dvd_of_emod_eq_zero hfull
    rw [hident] at hdvd_full
    rcases hdvd_full with ⟨t, ht⟩
    have hdvd_prod : ((2 ^ m : Nat) : Int) ∣
        ((3 ^ ones v : Nat) : Int) *
          (((3 ^ ones u : Nat) : Int) * z + d * ((wordC u : Nat) : Int)) := by
      refine ⟨t - d * ((wordC v : Nat) : Int), ?_⟩
      rw [Int.mul_sub]; omega
    have hdvd_u := dvd_int_of_gcd_pow2_pow3 hdvd_prod
    rcases hdvd_u with ⟨q, hq⟩
    rw [hq, Int.mul_emod_right]
  · intro hu_mod
    have hdvd_u : ((2 ^ m : Nat) : Int) ∣
        (((3 ^ ones u : Nat) : Int) * z + d * ((wordC u : Nat) : Int)) :=
      Int.dvd_of_emod_eq_zero hu_mod
    rcases hdvd_u with ⟨q, hq⟩
    rw [hident, hq]
    have hfac : ((3 ^ ones v : Nat) : Int) * (((2 ^ m : Nat) : Int) * q) +
        ((2 ^ m : Nat) : Int) * (d * ((wordC v : Nat) : Int)) =
        ((2 ^ m : Nat) : Int) * (((3 ^ ones v : Nat) : Int) * q + d * ((wordC v : Nat) : Int)) := by
      rw [Int.mul_add, ← Int.mul_assoc ((3 ^ ones v : Nat) : Int),
          Int.mul_comm ((3 ^ ones v : Nat) : Int) ((2 ^ m : Nat) : Int), Int.mul_assoc]
    rw [hfac, Int.mul_emod_right]

/-- **Prefix Generalization of `congruence_forces_parityWord` (for T1)**:
    For any `m ≤ N`, `2^m`-modular congruence forces the first `m` parity bits `parityWordZ m d z = w.take m`. -/
theorem congruence_forces_parityWord_prefix
    (m N : Nat) (hmN : m ≤ N) (w : List Bool) (d z : Int)
    (hd : d = 1 ∨ d = -1) (hlen : w.length = N)
    (hmod : (((3 ^ ones w : Nat) : Int) * z + d * ((wordC w : Nat) : Int)) %
      ((2 ^ m : Nat) : Int) = 0) :
    parityWordZ m d z = w.take m := by
  have hpre := (congruence_prefix_reduction_iff m w d z (by omega)).mp hmod
  have hlen_u : (w.take m).length = m := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  exact congruence_forces_parityWord m (w.take m) d z hd hlen_u hpre

/-- Full equivalence between `2^m`-congruence and `m`-bit parity prefix match (`m ≤ N`). -/
theorem parityWord_prefix_iff_congruence
    (m N : Nat) (hmN : m ≤ N) (w : List Bool) (d z : Int)
    (hd : d = 1 ∨ d = -1) (hlen : w.length = N) :
    parityWordZ m d z = w.take m ↔
      (((3 ^ ones w : Nat) : Int) * z + d * ((wordC w : Nat) : Int)) %
        ((2 ^ m : Nat) : Int) = 0 := by
  constructor
  · intro hpw
    have hmod_u := parityWordZ_satisfies_congruence m d z hd
    rw [hpw] at hmod_u
    exact (congruence_prefix_reduction_iff m w d z (by omega)).mpr hmod_u
  · exact congruence_forces_parityWord_prefix m N hmN w d z hd hlen

/-- Downward modulus monotonicity: `m1 ≤ m2` implies `2^m2`-congruence yields `2^m1`-congruence. -/
theorem mod_pow2_of_le {m1 m2 : Nat} {v : Int} (hle : m1 ≤ m2)
    (h : v % ((2 ^ m2 : Nat) : Int) = 0) :
    v % ((2 ^ m1 : Nat) : Int) = 0 := by
  rcases Int.dvd_of_emod_eq_zero h with ⟨t, ht⟩
  have hpow : 2 ^ m2 = 2 ^ m1 * 2 ^ (m2 - m1) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hle]
  rw [hpow, Int.natCast_mul, Int.mul_assoc] at ht
  rw [ht, Int.mul_emod_right]

/-- Constructive Bernstein surjectivity mod `2^N` (pure `Init`, zero `Classical.choice`):
    every `N`-bit word `w` is realized by an explicit residue `r0 < 2^N`. -/
theorem bernstein_exists_r0_for_word (N : Nat) (w : List Bool) (d : Int)
    (hd : d = 1 ∨ d = -1) (hlen : w.length = N) :
    ∃ r0 : Nat, r0 < 2 ^ N ∧ parityWordZ N d (r0 : Int) = w := by
  obtain ⟨x, y, hxy⟩ := gcd_bezout (3 ^ ones w) (2 ^ N)
  rw [gcd_pow2_pow3 N (ones w)] at hxy
  -- `2^N * x + 3^s * y = 1`, so `z0 := (-d * wordC w) * y` satisfies `3^s * z0 + d * wordC w ≡ 0 (mod 2^N)`
  let M : Int := ((2 ^ N : Nat) : Int)
  have hMpos : (0 : Int) < M := by
    have := one_le_pow (by decide : 1 ≤ 2) N
    dsimp only [M]; omega
  let z0 : Int := (-d * ((wordC w : Nat) : Int)) * y
  let r0I : Int := z0 % M
  have hr0_nonneg : 0 ≤ r0I := Int.emod_nonneg z0 (by omega)
  have hr0_ltI : r0I < M := Int.emod_lt_of_pos z0 hMpos
  let r0 : Nat := r0I.toNat
  have hr0_cast : (r0 : Int) = r0I := Int.toNat_of_nonneg hr0_nonneg
  have hr0_lt : r0 < 2 ^ N := by dsimp only [M] at hr0_ltI; omega
  refine ⟨r0, hr0_lt, congruence_forces_parityWord N w d (r0 : Int) hd hlen ?_⟩
  have hz_congr : (((3 ^ ones w : Nat) : Int) * z0 + d * ((wordC w : Nat) : Int)) % M = 0 := by
    have hre : ((3 ^ ones w : Nat) : Int) * z0 + d * ((wordC w : Nat) : Int) =
        M * (x * (d * ((wordC w : Nat) : Int))) := by
      have h1 : (((2 ^ N : Nat) : Int) * x + ((3 ^ ones w : Nat) : Int) * y) *
          (d * ((wordC w : Nat) : Int)) = 1 * (d * ((wordC w : Nat) : Int)) :=
        congrArg (· * (d * ((wordC w : Nat) : Int))) (by simpa using hxy)
      rw [Int.add_mul, Int.one_mul] at h1
      have h2 : ((3 ^ ones w : Nat) : Int) * z0 =
          - (((3 ^ ones w : Nat) : Int) * y * (d * ((wordC w : Nat) : Int))) := by
        dsimp only [z0]
        rw [Int.neg_mul, Int.neg_mul, Int.mul_neg,
            Int.mul_comm (d * ((wordC w : Nat) : Int)) y,
            ← Int.mul_assoc ((3 ^ ones w : Nat) : Int) y]
      have h3 : ((2 ^ N : Nat) : Int) * x * (d * ((wordC w : Nat) : Int)) =
          M * (x * (d * ((wordC w : Nat) : Int))) := by
        dsimp only [M]; rw [Int.mul_assoc]
      rw [h2]
      omega
    rw [hre, Int.mul_emod_right]
  have hdiff : ((r0 : Int) - z0) % M = 0 := by
    rw [hr0_cast]
    dsimp only [r0I]
    have hdiv := Int.ediv_add_emod z0 M
    have heq : z0 % M - z0 = M * (-(z0 / M)) := by rw [Int.mul_neg]; omega
    rw [heq, Int.mul_emod_right]
  rcases Int.dvd_of_emod_eq_zero hdiff with ⟨q, hq⟩
  rcases Int.dvd_of_emod_eq_zero hz_congr with ⟨t, ht⟩
  have hfull : ((3 ^ ones w : Nat) : Int) * (r0 : Int) + d * ((wordC w : Nat) : Int) =
      M * (((3 ^ ones w : Nat) : Int) * q + t) := by
    have hr_eq : (r0 : Int) = z0 + M * q := by omega
    rw [hr_eq, Int.mul_add, Int.mul_add, ← Int.mul_assoc ((3 ^ ones w : Nat) : Int) M q,
        Int.mul_comm ((3 ^ ones w : Nat) : Int) M, Int.mul_assoc M]
    omega
  rw [hfull, Int.mul_emod_right]

/-- Active depth predicate: length `N` admits at least one exact first-descent parity word. -/
def ActiveDepth (N : Nat) : Prop := ∃ w : List Bool, IsFirstDescentWord N w

private theorem ones_replicate_true (c : Nat) : ones (List.replicate c true) = c := by
  induction c with
  | zero => rfl
  | succ c ih => simp [List.replicate_succ, ones, ih]

private theorem ones_replicate_false (e : Nat) : ones (List.replicate e false) = 0 := by
  induction e with
  | zero => rfl
  | succ e ih => simp [List.replicate_succ, ones, ih]

private theorem pow2_lt_pow3 {k : Nat} (hk : 1 ≤ k) : 2 ^ k < 3 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have h1 := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      omega

/-- Exact arithmetic characterization of active depths (`N ≥ 2`):
    `ActiveDepth N ↔ ∃ s ≥ 1, 2^(N - 1) < 3^s < 2^N`. -/
theorem activeDepth_iff_exists_pow3_between {N : Nat} (hN : 2 ≤ N) :
    ActiveDepth N ↔ ∃ s : Nat, 1 ≤ s ∧ 2 ^ (N - 1) < 3 ^ s ∧ 3 ^ s < 2 ^ N := by
  constructor
  · rintro ⟨w, hlen, hpre, hfin⟩
    refine ⟨ones w, ?_, ?_, hfin⟩
    · have h1 := hpre 1 (Nat.le_refl 1) (by omega)
      have hle : ones (w.take 1) ≤ ones w := by
        have hs := congrArg ones (List.take_append_drop 1 w)
        rw [ones_append] at hs; omega
      by_cases h0 : ones w = 0
      · rw [h0] at hle
        have h0' : ones (w.take 1) = 0 := by omega
        rw [h0'] at h1; omega
      · omega
    · have hnm1 := hpre (N - 1) (by omega) (by omega)
      have hle : ones (w.take (N - 1)) ≤ ones w := by
        have hs := congrArg ones (List.take_append_drop (N - 1) w)
        rw [ones_append] at hs; omega
      exact Nat.lt_of_lt_of_le hnm1 (Nat.pow_le_pow_right (by decide) hle)
  · rintro ⟨s, hs1, hlo, hhi⟩
    have hsN : s < N := by
      by_cases h : s < N
      · exact h
      · have hle : N ≤ s := by omega
        have h1 : 2 ^ N < 3 ^ N := pow2_lt_pow3 (by omega)
        have h2 : 3 ^ N ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) hle
        omega
    let w := List.replicate s true ++ List.replicate (N - s) false
    refine ⟨w, ?_, ?_, ?_⟩
    · simp only [w, List.length_append, List.length_replicate]; omega
    · intro k hk1 hkN
      by_cases hks : k ≤ s
      · have htake : w.take k = List.replicate k true := by
          dsimp only [w]
          rw [List.take_append_of_le_length (by simp [List.length_replicate]; exact hks),
              List.take_replicate, Nat.min_eq_left hks]
        rw [htake, ones_replicate_true]
        exact pow2_lt_pow3 hk1
      · have htake : w.take k = List.replicate s true ++ List.replicate (k - s) false := by
          dsimp only [w]
          have hk_eq : k = (List.replicate s true).length + (k - s) := by
            rw [List.length_replicate]; omega
          rw [hk_eq, List.take_append, List.take_replicate, Nat.min_eq_left (by omega),
              List.length_replicate, Nat.add_sub_cancel_left]
        rw [htake, ones_append, ones_replicate_true, ones_replicate_false, Nat.add_zero]
        have h2le : 2 ^ k ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.lt_of_le_of_lt h2le hlo
    · simp only [w, ones_append, ones_replicate_true, ones_replicate_false, Nat.add_zero]
      exact hhi

/-! ## Section 2: T1 (Anti-Invariance Threshold `m ≥ 2`) & T2 (`m = 1` Failure) -/

/-- **T1 (Sharp Anti-Invariance Threshold)**:
    For EVERY `m ≥ 2` (whether `2 ≤ m ≤ N` or `m > N`) and EVERY `x : CertInput`,
    `CertMod m x.d x.N x.r0 → ¬ CertMod m (-x.d) x.N x.r0`. -/
theorem T1_anti_invariant_threshold :
    ∀ m N : Nat, 2 ≤ m → ∀ x : CertInput, x.N = N →
      CertMod m x.d N x.r0 → ¬ CertMod m (-x.d) N x.r0 := by
  intro m N hm x hN h1 h2
  subst hN
  rcases h1 with ⟨w1, ⟨hlen1, hpre1, hfin1⟩, hmod1⟩
  rcases h2 with ⟨w2, ⟨hlen2, hpre2, hfin2⟩, hmod2⟩
  have hmod1_2 := mod_pow2_of_le hm hmod1
  have hmod2_2 := mod_pow2_of_le hm hmod2
  have hd_neg : -x.d = 1 ∨ -x.d = -1 := by rcases x.hd with h | h <;> simp [h]
  have ht1 : w1.take 2 = parityWordZ 2 x.d (x.r0 : Int) :=
    (congruence_forces_parityWord_prefix 2 x.N x.hN w1 x.d (x.r0 : Int) x.hd hlen1 hmod1_2).symm
  have ht2 : w2.take 2 = parityWordZ 2 (-x.d) (x.r0 : Int) :=
    (congruence_forces_parityWord_prefix 2 x.N x.hN w2 (-x.d) (x.r0 : Int) hd_neg hlen2 hmod2_2).symm
  have hb0 : parityBitZ (x.r0 : Int) = true := by
    have hro := x.hr0_odd
    exact decide_eq_true (by omega)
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
  by_cases hN2 : x.N = 2
  · have heq1 : w1.take 2 = w1 := by rw [← hN2, ← hlen1]; exact List.take_length w1
    have heq2 : w2.take 2 = w2 := by rw [← hN2, ← hlen2]; exact List.take_length w2
    rw [heq1, heq2] at hsum_ones
    rw [hN2] at hfin1 hfin2
    have h1le : ones w1 ≤ 1 := by
      by_cases h : ones w1 ≤ 1
      · exact h
      · have hp : 3 ^ 2 ≤ 3 ^ ones w1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have h2le : ones w2 ≤ 1 := by
      by_cases h : ones w2 ≤ 1
      · exact h
      · have hp : 3 ^ 2 ≤ 3 ^ ones w2 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    omega
  · have hNge := x.hN
    have h2lt : 2 < x.N := by omega
    have hp1 := hpre1 2 (by decide) h2lt
    have hp2 := hpre2 2 (by decide) h2lt
    have h1ge : 2 ≤ ones (w1.take 2) := by
      by_cases h : 2 ≤ ones (w1.take 2)
      · exact h
      · have : ones (w1.take 2) ≤ 1 := by omega
        have : 3 ^ ones (w1.take 2) ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) this
        omega
    have h2ge : 2 ≤ ones (w2.take 2) := by
      by_cases h : 2 ≤ ones (w2.take 2)
      · exact h
      · have : ones (w2.take 2) ≤ 1 := by omega
        have : 3 ^ ones (w2.take 2) ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) this
        omega
    omega

/-- Convenient direct form of T1 matching `∀ m, 2 ≤ m → ∀ x : CertInput, ...`. -/
theorem T1_anti_invariant_threshold_direct (m : Nat) (hm : 2 ≤ m) (x : CertInput) :
    CertMod m x.d x.N x.r0 → ¬ CertMod m (-x.d) x.N x.r0 :=
  T1_anti_invariant_threshold m x.N hm x rfl

private theorem w_1100_firstDescent : IsFirstDescentWord 4 [true, true, false, false] := by
  refine ⟨rfl, ?_, by decide⟩
  intro k hk1 hk4
  have h : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl <;> decide

/-- **T2 (`m = 1` Anti-Invariance Failure)**: Explicit witness `(d = 1, N = 4, r0 = 3)`. -/
theorem T2_mod2_anti_invariant_failure :
    ∃ x : CertInput, CertMod 1 x.d x.N x.r0 ∧ CertMod 1 (-x.d) x.N x.r0 := by
  refine ⟨⟨1, Or.inl rfl, 4, by decide, 3, by decide, by decide⟩, ?_, ?_⟩
  · exact ⟨[true, true, false, false], w_1100_firstDescent, by decide⟩
  · exact ⟨[true, true, false, false], w_1100_firstDescent, by decide⟩

/-- **T2 Strengthened (`m = 1` Fails at EVERY Active Depth `N ≥ 2`)**. -/
theorem T2_mod2_fails_all_active (N : Nat) (hN : 2 ≤ N) (hact : ActiveDepth N) :
    ∃ x : CertInput, x.N = N ∧ CertMod 1 x.d N x.r0 ∧ CertMod 1 (-x.d) N x.r0 := by
  rcases hact with ⟨w, hw⟩
  have h1lt : 1 < 2 ^ N := by
    have : 2 ^ 2 ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hN
    omega
  have hwc_odd : wordC w % 2 = 1 := by
    cases w with
    | nil => have hlen := hw.1; simp only [List.length_nil] at hlen; omega
    | cons b ws =>
      have h1 := hw.2.1 1 (Nat.le_refl 1) (by omega)
      cases b with
      | false => simp [ones] at h1
      | true =>
        simp only [wordC]
        have h3 := pow3_odd (ones ws)
        omega
  have h3o := pow3_odd (ones w)
  have h3d : 3 ^ ones w = 2 * (3 ^ ones w / 2) + 1 := by omega
  have hwd : wordC w = 2 * (wordC w / 2) + 1 := by omega
  have h21 : ((2 ^ 1 : Nat) : Int) = 2 := rfl
  refine ⟨⟨1, Or.inl rfl, N, hN, 1, h1lt, rfl⟩, rfl, ?_, ?_⟩
  · refine ⟨w, hw, ?_⟩
    dsimp only
    rw [h21, h3d, hwd, Int.natCast_add, Int.natCast_mul, Int.natCast_add, Int.natCast_mul]
    have hfac : (((2 : Nat) : Int) * ((3 ^ ones w / 2 : Nat) : Int) + ((1 : Nat) : Int)) * ((1 : Nat) : Int) +
        1 * (((2 : Nat) : Int) * ((wordC w / 2 : Nat) : Int) + ((1 : Nat) : Int)) =
        2 * (((3 ^ ones w / 2 : Nat) : Int) + ((wordC w / 2 : Nat) : Int) + 1) := by omega
    rw [hfac, Int.mul_emod_right]
  · refine ⟨w, hw, ?_⟩
    dsimp only
    rw [h21, h3d, hwd, Int.natCast_add, Int.natCast_mul, Int.natCast_add, Int.natCast_mul]
    have hfac : (((2 : Nat) : Int) * ((3 ^ ones w / 2 : Nat) : Int) + ((1 : Nat) : Int)) * ((1 : Nat) : Int) +
        (-1) * (((2 : Nat) : Int) * ((wordC w / 2 : Nat) : Int) + ((1 : Nat) : Int)) =
        2 * (((3 ^ ones w / 2 : Nat) : Int) - ((wordC w / 2 : Nat) : Int)) := by omega
    rw [hfac, Int.mul_emod_right]

/-! ## Section 3: T3 (Sharp Soundness Threshold `m < N` + Inactive-`N` Impossibility) -/

/-- **T3 Unified Adversarial Construction (Both Signs, All Active `N`, All `1 ≤ m < N`)**:
    Given `w` with `IsFirstDescentWord N w` and `1 ≤ m < N`, let `w_bad = w.take m ++ 1^(N - m)`.
    Its Bernstein residue `r0 < 2^N` is odd, satisfies `CertMod m d N r0` (via `w`),
    yet has `3^(ones w_bad) = 3^(ones (w.take m)) * 3^(N - m) > 2^m * 3^(N - m) ≥ (3/2) * 2^N`,
    forcing `¬ (iterTadZ N d n < n)` for EVERY `n ≥ 4^N` with `n ≡ r0 (mod 2^N)`! -/
theorem T3_soundness_threshold_active_both_signs (m N : Nat) (hm1 : 1 ≤ m) (hmN : m < N)
    (hact : ActiveDepth N) (d : Int) (hd : d = 1 ∨ d = -1) :
    ∃ r0 : Nat, r0 < 2 ^ N ∧ r0 % 2 = 1 ∧
      CertMod m d N r0 ∧
      ∀ n : Nat, n % 2 ^ N = r0 % 2 ^ N → 4 ^ N ≤ n → ¬ (iterTadZ N d (n : Int) < (n : Int)) := by
  rcases hact with ⟨w, ⟨hlen, hpre, hfin⟩⟩
  let u := w.take m
  let w_bad := u ++ List.replicate (N - m) true
  have hu_len : u.length = m := by
    dsimp only [u]; rw [List.length_take, Nat.min_eq_left (by omega)]
  have hbad_len : w_bad.length = N := by
    simp only [w_bad, List.length_append, List.length_replicate, hu_len]; omega
  obtain ⟨r0, hr0_lt, hpw_bad⟩ := bernstein_exists_r0_for_word N w_bad d hd hbad_len
  -- 1. Show `r0` is odd (first bit of `w_bad` = first bit of `w` = `true`)
  have hr0_odd : r0 % 2 = 1 := by
    have h1_w := hpre 1 (Nat.le_refl 1) (by omega)
    have htake1_bad : w_bad.take 1 = w.take 1 := by
      dsimp only [w_bad]
      rw [List.take_append_of_le_length (by rw [hu_len]; exact hm1)]
      dsimp only [u]
      rw [List.take_take, Nat.min_eq_left hm1]
    have hpw1 : parityWordZ 1 d (r0 : Int) = w.take 1 := by
      rw [← parityWordZ_take 1 N (by omega) d (r0 : Int), hpw_bad, htake1_bad]
    have hb : parityBitZ (r0 : Int) = true := by
      cases hbit : parityBitZ (r0 : Int) with
      | true => rfl
      | false =>
        have h0 : ones (parityWordZ 1 d (r0 : Int)) = 0 := by simp [parityWordZ, hbit, ones]
        rw [hpw1] at h0
        rw [h0] at h1_w
        omega
    unfold parityBitZ at hb
    have hne : (r0 : Int) % 2 ≠ 0 := of_decide_eq_true hb
    omega
  -- 2. Show `CertMod m d N r0` holds via `w` (since `parityWordZ m d r0 = w_bad.take m = w.take m`)
  have hcertm : CertMod m d N r0 := by
    refine ⟨w, ⟨hlen, hpre, hfin⟩, ?_⟩
    apply (parityWord_prefix_iff_congruence m N (Nat.le_of_lt hmN) w d (r0 : Int) hd hlen).mp
    rw [← parityWordZ_take m N (Nat.le_of_lt hmN) d (r0 : Int), hpw_bad]
    dsimp only [w_bad]
    rw [List.take_append_of_le_length (by rw [hu_len]; exact Nat.le_refl m),
        ← hu_len, List.take_length, hu_len]
  -- 3. Show `3 * 2^N < 2 * 3^(ones w_bad)` (hence `3^(ones w_bad) - 2^N > (1/3) * 3^(ones w_bad)`)
  have h3bad : 3 * 2 ^ N < 2 * 3 ^ ones w_bad := by
    have hpre_m : 2 ^ m < 3 ^ ones u := hpre m hm1 hmN
    have hones_bad : ones w_bad = ones u + (N - m) := by
      simp only [w_bad, ones_append, ones_replicate_true]
    rw [hones_bad, Nat.pow_add]
    have h2N : 2 ^ N = 2 ^ m * 2 ^ (N - m) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hmN)]
    have hnm1 : 1 ≤ N - m := by omega
    have h32_gap : 3 * 2 ^ (N - m) ≤ 2 * 3 ^ (N - m) := by
      have hsplit : N - m = (N - m - 1) + 1 := by omega
      rw [hsplit, Nat.pow_succ, Nat.pow_succ]
      have hle : 2 ^ (N - m - 1) ≤ 3 ^ (N - m - 1) := Nat.pow_le_pow_left (by decide) _
      have h1 : 3 * (2 ^ (N - m - 1) * 2) = 6 * 2 ^ (N - m - 1) := by
        rw [Nat.mul_comm (2 ^ (N - m - 1)) 2, ← Nat.mul_assoc]
      have h2 : 2 * (3 ^ (N - m - 1) * 3) = 6 * 3 ^ (N - m - 1) := by
        rw [Nat.mul_comm (3 ^ (N - m - 1)) 3, ← Nat.mul_assoc]
      rw [h1, h2]
      exact Nat.mul_le_mul_left 6 hle
    rw [h2N]
    have hl : 3 * (2 ^ m * 2 ^ (N - m)) = 2 ^ m * (3 * 2 ^ (N - m)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ m), Nat.mul_assoc]
    have hr : 2 * (3 ^ ones u * 3 ^ (N - m)) = 3 ^ ones u * (2 * 3 ^ (N - m)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (3 ^ ones u), Nat.mul_assoc]
    rw [hl, hr]
    have hpos : 0 < 2 * 3 ^ (N - m) := Nat.mul_pos (by decide) (one_le_pow (by decide) _)
    have hstep1 : 2 ^ m * (3 * 2 ^ (N - m)) ≤ 2 ^ m * (2 * 3 ^ (N - m)) :=
      Nat.mul_le_mul_left _ h32_gap
    have hstep2 : 2 ^ m * (2 * 3 ^ (N - m)) < 3 ^ ones u * (2 * 3 ^ (N - m)) :=
      Nat.mul_lt_mul_of_pos_right hpre_m hpos
    exact Nat.lt_of_le_of_lt hstep1 hstep2
  -- 4. Conclude `¬ (iterTadZ N d n < n)` for ALL `n ≡ r0 (mod 2^N)` with `n ≥ 4^N`
  refine ⟨r0, hr0_lt, hr0_odd, hcertm, fun n hnm hge hlt => ?_⟩
  have hdiff : ((n : Int) - (r0 : Int)) % ((2 ^ N : Nat) : Int) = 0 := by
    have h1 : (n : Int) % ((2 ^ N : Nat) : Int) = (r0 : Int) % ((2 ^ N : Nat) : Int) := by
      exact_mod_cast hnm
    rw [Int.sub_emod, h1, Int.sub_self, Int.zero_emod]
  have hpw_n : parityWordZ N d (n : Int) = w_bad := by
    rw [parityWordZ_mod_pow2 N d (n : Int) (r0 : Int) hd hdiff, hpw_bad]
  have hid := trajectory_identity_TadZ N d (n : Int) hd
  rw [hpw_n] at hid
  have h2Npos : (0 : Int) < ((2 ^ N : Nat) : Int) := by
    have := one_le_pow (by decide : 1 ≤ 2) N; omega
  have hmul_lt : ((2 ^ N : Nat) : Int) * iterTadZ N d (n : Int) < ((2 ^ N : Nat) : Int) * (n : Int) :=
    Int.mul_lt_mul_of_pos_left hlt h2Npos
  rw [hid] at hmul_lt
  rcases hd with rfl | rfl
  · -- `d = 1`: `3^(ones w_bad) * n + W > 2^N * n` immediately!
    have h3gt : ((2 ^ N : Nat) : Int) < ((3 ^ ones w_bad : Nat) : Int) := by omega
    have hmul_gt : ((2 ^ N : Nat) : Int) * (n : Int) ≤ ((3 ^ ones w_bad : Nat) : Int) * (n : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · -- `d = -1`: `W ≤ 3^(ones w_bad) * 2^N` while `(3^(ones w_bad) - 2^N) * n ≥ (1/3) * 3^(ones w_bad) * 4^N ≥ 3^(ones w_bad) * 2^N`!
    have hwc_le := wordC_le_bound w_bad
    rw [hbad_len] at hwc_le
    have hwc_le2 : wordC w_bad ≤ 3 ^ ones w_bad * 2 ^ N :=
      Nat.le_trans hwc_le (Nat.mul_le_mul_left _ (by omega))
    have h4N : 4 ^ N = 2 ^ N * 2 ^ N := Nat.mul_pow 2 2 N
    have h2N_ge4 : 4 ≤ 2 ^ N := by
      have : 2 ^ 2 ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h3mul : 3 * (2 ^ N * n) + 3 * wordC w_bad ≤ 3 * (3 ^ ones w_bad * n) := by
      -- Show `3 * wordC w_bad ≤ 3 * (3^S - 2^N) * n` using `3 * (3^S - 2^N) ≥ 3^S` and `n ≥ 4^N ≥ 3 * 2^N`
      have hgap : 3 ^ ones w_bad ≤ 3 * (3 ^ ones w_bad - 2 ^ N) := by omega
      have h3W : 3 * wordC w_bad ≤ 3 ^ ones w_bad * (3 * 2 ^ N) := by
        have h1 := Nat.mul_le_mul_left 3 hwc_le2
        have hre : 3 * (3 ^ ones w_bad * 2 ^ N) = 3 ^ ones w_bad * (3 * 2 ^ N) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ ones w_bad), Nat.mul_assoc]
        rwa [hre] at h1
      have h32n : 3 * 2 ^ N ≤ n := by
        have hle : 3 * 2 ^ N ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul_right (2 ^ N) (by omega)
        rw [← h4N] at hle; omega
      have hstepA : 3 * wordC w_bad ≤ 3 ^ ones w_bad * n :=
        Nat.le_trans h3W (Nat.mul_le_mul_left _ h32n)
      have hstepB : 3 ^ ones w_bad * n ≤ 3 * (3 ^ ones w_bad - 2 ^ N) * n :=
        Nat.mul_le_mul_right n hgap
      have hstepC : 3 * (3 ^ ones w_bad - 2 ^ N) * n = 3 * (3 ^ ones w_bad * n) - 3 * (2 ^ N * n) := by
        rw [Nat.mul_assoc 3, Nat.mul_sub_right_distrib, Nat.mul_sub_left_distrib]
      have hle_big : 3 * (2 ^ N * n) ≤ 3 * (3 ^ ones w_bad * n) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right n (by omega))
      omega
    rw [← Int.natCast_mul, ← Int.natCast_mul] at hmul_lt
    omega

/-- **T3 Standard Statement (for ALL active `N` and ALL `1 ≤ m < N`)**. -/
theorem T3_soundness_threshold_active (m N : Nat) (hm1 : 1 ≤ m) (hmN : m < N)
    (hact : ActiveDepth N) :
    ∃ (d : Int) (r0 : Nat),
      CertMod m d N r0 ∧ ∃ n : Nat, n % 2 ^ N = r0 % 2 ^ N ∧ 4 ^ N ≤ n ∧
        ¬ (iterTadZ N d (n : Int) < (n : Int)) := by
  obtain ⟨r0, hr0_lt, _, hcert, hnd⟩ :=
    T3_soundness_threshold_active_both_signs m N hm1 hmN hact 1 (Or.inl rfl)
  refine ⟨1, r0, hcert, r0 + 4 ^ N, ?_, by omega, hnd (r0 + 4 ^ N) ?_ (by omega)⟩
  · have h4N : 4 ^ N = 2 ^ N * 2 ^ N := Nat.mul_pow 2 2 N
    rw [h4N, Nat.add_mul_mod_self_left]
  · have h4N : 4 ^ N = 2 ^ N * 2 ^ N := Nat.mul_pow 2 2 N
    rw [h4N, Nat.add_mul_mod_self_left]

/-- **T3 Inactive-`N` Impossibility (No-Go for dropping `ActiveDepth N`)**:
    At `N = 3` (and every `N` with no power of `3` in `(2^(N-1), 2^N)`), `IsFirstDescentWord N`
    is empty, so `CertMod m d 3 r0` is identically `False` for all `m, d, r0`.
    Hence the unconstrained universal `∀ m N, 1 ≤ m → m < N → ∃ d r0, CertMod m d N r0 ∧ ...`
    is provably FALSE! -/
theorem not_activeDepth_3 : ¬ ActiveDepth 3 := by
  intro h
  rcases (activeDepth_iff_exists_pow3_between (by decide : 2 ≤ 3)).mp h with ⟨s, hs1, hlo, hhi⟩
  by_cases hs2 : s ≤ 1
  · have hs : s = 1 := by omega
    rw [hs] at hlo; omega
  · have hp : 3 ^ 2 ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem T3_impossible_unconstrained_at_N3 :
    ¬ (∀ m N : Nat, 1 ≤ m → m < N →
        ∃ (d : Int) (r0 : Nat), CertMod m d N r0 ∧
          ∃ n : Nat, n % 2 ^ N = r0 % 2 ^ N ∧ 4 ^ N ≤ n ∧
            ¬ (iterTadZ N d (n : Int) < (n : Int))) := by
  intro hall
  rcases hall 2 3 (by decide) (by decide) with ⟨d, r0, ⟨w, hw, _⟩, _⟩
  exact not_activeDepth_3 ⟨w, hw⟩

/-! ## Section 4: T4 (Prefix Truncation Dimension — Exact Sharp Threshold `j = 2`) -/

/-- `j`-truncated prefix descent word predicate: enforces prefix inequalities only for `1 ≤ k ≤ j`. -/
def IsPrefixTruncWord (j N : Nat) (w : List Bool) : Prop :=
  w.length = N ∧
  (∀ k : Nat, 1 ≤ k → k ≤ j → k < N → 2 ^ k < 3 ^ ones (w.take k)) ∧
  3 ^ ones w < 2 ^ N

def CertPrefix (j : Nat) (d : Int) (N r0 : Nat) : Prop :=
  ∃ w : List Bool, IsPrefixTruncWord j N w ∧
    (((3 ^ ones w : Nat) : Int) * (r0 : Int) + d * ((wordC w : Nat) : Int)) %
      ((2 ^ N : Nat) : Int) = 0

/-- **T4 Sharp Impossibility of Counterexamples for `j ≥ 2`**:
    Even when `2 ≤ j < N`, truncating the prefix condition to `1 ≤ k ≤ j` STILL preserves R2!
    Hence no anti-invariance counterexample can exist for any `j ≥ 2`. -/
theorem T4_prefix_ge2_still_anti_invariant (j : Nat) (hj : 2 ≤ j) (x : CertInput) :
    CertPrefix j x.d x.N x.r0 → ¬ CertPrefix j (-x.d) x.N x.r0 := by
  intro h1 h2
  rcases h1 with ⟨w1, ⟨hlen1, hpre1, hfin1⟩, hmod1⟩
  rcases h2 with ⟨w2, ⟨hlen2, hpre2, hfin2⟩, hmod2⟩
  have hd_neg : -x.d = 1 ∨ -x.d = -1 := by rcases x.hd with h | h <;> simp [h]
  have hpw1 := congruence_forces_parityWord x.N w1 x.d (x.r0 : Int) x.hd hlen1 hmod1
  have hpw2 := congruence_forces_parityWord x.N w2 (-x.d) (x.r0 : Int) hd_neg hlen2 hmod2
  have ht1 : w1.take 2 = parityWordZ 2 x.d (x.r0 : Int) := by
    rw [← hpw1]; exact parityWordZ_take 2 x.N x.hN x.d (x.r0 : Int)
  have ht2 : w2.take 2 = parityWordZ 2 (-x.d) (x.r0 : Int) := by
    rw [← hpw2]; exact parityWordZ_take 2 x.N x.hN (-x.d) (x.r0 : Int)
  have hb0 : parityBitZ (x.r0 : Int) = true := by
    have hro := x.hr0_odd; exact decide_eq_true (by omega)
  have hflip := step1_parity_flip x.d x.r0 x.hd x.hr0_odd
  have hsum_ones : ones (w1.take 2) + ones (w2.take 2) = 3 := by
    rw [ht1, ht2]; simp only [parityWordZ, hb0]
    cases hb1 : parityBitZ (TadZ x.d (x.r0 : Int)) <;>
      cases hb2 : parityBitZ (TadZ (-x.d) (x.r0 : Int))
    · exfalso; exact hflip (by rw [hb1, hb2])
    · simp [ones]
    · simp [ones]
    · exfalso; exact hflip (by rw [hb1, hb2])
  by_cases hN2 : x.N = 2
  · have heq1 : w1.take 2 = w1 := by rw [← hN2, ← hlen1]; exact List.take_length w1
    have heq2 : w2.take 2 = w2 := by rw [← hN2, ← hlen2]; exact List.take_length w2
    rw [heq1, heq2] at hsum_ones
    rw [hN2] at hfin1 hfin2
    have h1le : ones w1 ≤ 1 := by
      by_cases h : ones w1 ≤ 1
      · exact h
      · have hp : 3 ^ 2 ≤ 3 ^ ones w1 := Nat.pow_le_pow_right (by decide) (by omega); omega
    have h2le : ones w2 ≤ 1 := by
      by_cases h : ones w2 ≤ 1
      · exact h
      · have hp : 3 ^ 2 ≤ 3 ^ ones w2 := Nat.pow_le_pow_right (by decide) (by omega); omega
    omega
  · have hNge := x.hN
    have h2lt : 2 < x.N := by omega
    have hp1 := hpre1 2 (by decide) hj h2lt
    have hp2 := hpre2 2 (by decide) hj h2lt
    have h1ge : 2 ≤ ones (w1.take 2) := by
      by_cases h : 2 ≤ ones (w1.take 2)
      · exact h
      · have : ones (w1.take 2) ≤ 1 := by omega
        have : 3 ^ ones (w1.take 2) ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) this; omega
    have h2ge : 2 ≤ ones (w2.take 2) := by
      by_cases h : 2 ≤ ones (w2.take 2)
      · exact h
      · have : ones (w2.take 2) ≤ 1 := by omega
        have : 3 ^ ones (w2.take 2) ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) this; omega
    omega

/-- For `N ∈ {2, 3}`, even `j = 0, 1` still satisfy anti-invariance (since `3^S < 2^N` already forces `S ≤ 1`). -/
theorem T4_prefix_N2_N3_always_anti_invariant (j : Nat) (x : CertInput) (hN : x.N = 2 ∨ x.N = 3) :
    CertPrefix j x.d x.N x.r0 → ¬ CertPrefix j (-x.d) x.N x.r0 := by
  intro h1 h2
  rcases h1 with ⟨w1, ⟨hlen1, _, hfin1⟩, hmod1⟩
  rcases h2 with ⟨w2, ⟨hlen2, _, hfin2⟩, hmod2⟩
  have hd_neg : -x.d = 1 ∨ -x.d = -1 := by rcases x.hd with h | h <;> simp [h]
  have hpw1 := congruence_forces_parityWord x.N w1 x.d (x.r0 : Int) x.hd hlen1 hmod1
  have hpw2 := congruence_forces_parityWord x.N w2 (-x.d) (x.r0 : Int) hd_neg hlen2 hmod2
  have ht1 : w1.take 2 = parityWordZ 2 x.d (x.r0 : Int) := by
    rw [← hpw1]; exact parityWordZ_take 2 x.N x.hN x.d (x.r0 : Int)
  have ht2 : w2.take 2 = parityWordZ 2 (-x.d) (x.r0 : Int) := by
    rw [← hpw2]; exact parityWordZ_take 2 x.N x.hN (-x.d) (x.r0 : Int)
  have hb0 : parityBitZ (x.r0 : Int) = true := by
    have hro := x.hr0_odd; exact decide_eq_true (by omega)
  have hflip := step1_parity_flip x.d x.r0 x.hd x.hr0_odd
  have hsum_ones : ones (w1.take 2) + ones (w2.take 2) = 3 := by
    rw [ht1, ht2]; simp only [parityWordZ, hb0]
    cases hb1 : parityBitZ (TadZ x.d (x.r0 : Int)) <;>
      cases hb2 : parityBitZ (TadZ (-x.d) (x.r0 : Int))
    · exfalso; exact hflip (by rw [hb1, hb2])
    · simp [ones]
    · simp [ones]
    · exfalso; exact hflip (by rw [hb1, hb2])
  have hle1 : ones (w1.take 2) ≤ ones w1 := by
    have hs := congrArg ones (List.take_append_drop 2 w1); rw [ones_append] at hs; omega
  have hle2 : ones (w2.take 2) ≤ ones w2 := by
    have hs := congrArg ones (List.take_append_drop 2 w2); rw [ones_append] at hs; omega
  have h1le : ones w1 ≤ 1 := by
    by_cases h : ones w1 ≤ 1
    · exact h
    · have hp : 3 ^ 2 ≤ 3 ^ ones w1 := Nat.pow_le_pow_right (by decide) (by omega)
      rcases hN with hN' | hN' <;> rw [hN'] at hfin1 <;> omega
  have h2le : ones w2 ≤ 1 := by
    by_cases h : ones w2 ≤ 1
    · exact h
    · have hp : 3 ^ 2 ≤ 3 ^ ones w2 := Nat.pow_le_pow_right (by decide) (by omega)
      rcases hN with hN' | hN' <;> rw [hN'] at hfin2 <;> omega
  omega

private theorem parityWordZ_zero_all_false (k : Nat) (d : Int) (hd : d = 1 ∨ d = -1) :
    ones (parityWordZ k d 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 : TadZ d 0 = 0 := by unfold TadZ; rcases hd with rfl | rfl <;> decide
    have hb : parityBitZ 0 = false := by decide
    simp only [parityWordZ, hb, h0, ones]
    exact ih

private theorem ones_parityWordZ_one_plus :
    ∀ k : Nat, ones (parityWordZ k 1 1) = (k + 1) / 2 ∧ ones (parityWordZ k 1 2) = k / 2
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    have ih := ones_parityWordZ_one_plus k
    have h1 : TadZ 1 1 = 2 := by decide
    have h2 : TadZ 1 2 = 1 := by decide
    have hb1 : parityBitZ 1 = true := by decide
    have hb2 : parityBitZ 2 = false := by decide
    constructor
    · simp only [parityWordZ, hb1, h1, ones, ih.2]; omega
    · simp only [parityWordZ, hb2, h2, ones, ih.1]

private theorem pow3_half_succ_lt_pow2 : ∀ N : Nat, 7 ≤ N → 3 ^ (N / 2 + 1) < 2 ^ N := by
  intro N hN
  -- Strong induction with step 2 (`N = 7`, `N = 8`, `N + 2`)
  suffices ∀ t : Nat, (3 ^ ((7 + 2 * t) / 2 + 1) < 2 ^ (7 + 2 * t)) ∧
      (3 ^ ((8 + 2 * t) / 2 + 1) < 2 ^ (8 + 2 * t)) by
    have hpar : N = 7 + 2 * ((N - 7) / 2) ∨ N = 8 + 2 * ((N - 7) / 2) := by omega
    rcases hpar with h | h
    · rw [h]; exact (this ((N - 7) / 2)).1
    · rw [h]; exact (this ((N - 7) / 2)).2
  intro t
  induction t with
  | zero => constructor <;> decide
  | succ t ih =>
    constructor
    · have h1 : (7 + 2 * (t + 1)) / 2 + 1 = ((7 + 2 * t) / 2 + 1) + 1 := by omega
      have h2 : 7 + 2 * (t + 1) = (7 + 2 * t) + 2 := by omega
      rw [h1, h2, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      have := ih.1; omega
    · have h1 : (8 + 2 * (t + 1)) / 2 + 1 = ((8 + 2 * t) / 2 + 1) + 1 := by omega
      have h2 : 8 + 2 * (t + 1) = (8 + 2 * t) + 2 := by omega
      rw [h1, h2, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      have := ih.2; omega

private theorem pow2_mod3_cases (N : Nat) :
    (N % 2 = 0 → 2 ^ N % 3 = 1) ∧ (N % 2 = 1 → 2 ^ N % 3 = 2) := by
  induction N with
  | zero => exact ⟨fun _ => rfl, fun h => by omega⟩
  | succ k ih =>
    constructor
    · intro he
      have hk := ih.2 (by omega)
      rw [Nat.pow_succ, Nat.mul_mod, hk]
    · intro ho
      have hk := ih.1 (by omega)
      rw [Nat.pow_succ, Nat.mul_mod, hk]

/-- **T4 Exact Failure for `j ≤ 1` Across ALL `N ≥ 4`**:
    For every `N ≥ 4` and `j ≤ 1`, there exists `x : CertInput` with `x.N = N`
    satisfying BOTH `CertPrefix j x.d N x.r0` AND `CertPrefix j (-x.d) N x.r0`. -/
theorem T4_prefix_le1_breaks_R2_all_N_ge4 (N j : Nat) (hN : 4 ≤ N) (hj : j ≤ 1) :
    ∃ x : CertInput, x.N = N ∧ CertPrefix j x.d N x.r0 ∧ CertPrefix j (-x.d) N x.r0 := by
  -- Helper: from `r0 < 2^N`, `r0 % 2 = 1`, `3^(ones w+) < 2^N`, `3^(ones w-) < 2^N`, conclude both `CertPrefix j`.
  have hbuild : ∀ (r0 : Nat), r0 < 2 ^ N → r0 % 2 = 1 →
      3 ^ ones (parityWordZ N 1 (r0 : Int)) < 2 ^ N →
      3 ^ ones (parityWordZ N (-1) (r0 : Int)) < 2 ^ N →
      ∃ x : CertInput, x.N = N ∧ CertPrefix j x.d N x.r0 ∧ CertPrefix j (-x.d) N x.r0 := by
    intro r0 hrlt hrodd h3p h3m
    have hpre1 : ∀ d : Int, (d = 1 ∨ d = -1) →
        ∀ k, 1 ≤ k → k ≤ j → k < N → 2 ^ k < 3 ^ ones ((parityWordZ N d (r0 : Int)).take k) := by
      intro d _ k hk1 hkj _
      have hk : k = 1 := by omega
      subst hk
      rw [parityWordZ_take 1 N (by omega)]
      have hb : parityBitZ (r0 : Int) = true := decide_eq_true (by omega)
      simp [parityWordZ, hb, ones]
    refine ⟨⟨1, Or.inl rfl, N, by omega, r0, hrlt, hrodd⟩, rfl, ?_, ?_⟩
    · exact ⟨parityWordZ N 1 (r0 : Int), ⟨parityWordZ_length _ _ _, hpre1 1 (Or.inl rfl), h3p⟩,
             parityWordZ_satisfies_congruence N 1 (r0 : Int) (Or.inl rfl)⟩
    · exact ⟨parityWordZ N (-1) (r0 : Int), ⟨parityWordZ_length _ _ _, hpre1 (-1) (Or.inr rfl), h3m⟩,
             parityWordZ_satisfies_congruence N (-1) (r0 : Int) (Or.inr rfl)⟩
  by_cases hN4 : N = 4
  · subst hN4; exact hbuild 3 (by decide) (by decide) (by decide) (by decide)
  · by_cases hN5 : N = 5
    · subst hN5; exact hbuild 11 (by decide) (by decide) (by decide) (by decide)
    · by_cases hN6 : N = 6
      · subst hN6; exact hbuild 11 (by decide) (by decide) (by decide) (by decide)
      · have hN7 : 7 ≤ N := by omega
        -- Closed-form `r0`: `(2^N + 1)/3` if `N` odd, `(2^(N+1) + 1)/3` if `N` even;
        -- satisfies `3 * r0 - 1 ∈ {2^N, 2^(N+1)}`, so `T_-(r0) ≡ 0 (mod 2^(N-1))` and `T_+(r0) ≡ 1 (mod 2^(N-1))`!
        let r0 : Nat := if N % 2 = 1 then (2 ^ N + 1) / 3 else (2 ^ (N + 1) + 1) / 3
        have h3r0_sub : 3 * r0 - 1 = 2 ^ N ∨ 3 * r0 - 1 = 2 ^ (N + 1) := by
          dsimp only [r0]
          by_cases ho : N % 2 = 1
          · rw [if_pos ho]
            have hm3 := (pow2_mod3_cases N).2 ho
            have hdiv := Nat.div_add_mod (2 ^ N + 1) 3
            have hmod0 : (2 ^ N + 1) % 3 = 0 := by rw [Nat.add_mod, hm3]
            rw [hmod0, Nat.add_zero] at hdiv
            left; rw [hdiv, Nat.add_sub_cancel]
          · rw [if_neg ho]
            have hm3 := (pow2_mod3_cases (N + 1)).2 (by omega)
            have hdiv := Nat.div_add_mod (2 ^ (N + 1) + 1) 3
            have hmod0 : (2 ^ (N + 1) + 1) % 3 = 0 := by rw [Nat.add_mod, hm3]
            rw [hmod0, Nat.add_zero] at hdiv
            right; rw [hdiv, Nat.add_sub_cancel]
        have hr0_lt : r0 < 2 ^ N := by
          have h2N1 : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
          have hpos : 4 ≤ 2 ^ N := by
            have : 2 ^ 2 ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega); omega
          rcases h3r0_sub with h | h <;> omega
        have hr0_odd : r0 % 2 = 1 := by
          have heN := pow2_even (by omega : 1 ≤ N)
          have heN1 := pow2_even (by omega : 1 ≤ N + 1)
          rcases h3r0_sub with h | h <;> omega
        have hTm_mod : (TadZ (-1) (r0 : Int) - 0) % ((2 ^ (N - 1) : Nat) : Int) = 0 := by
          have hstep := TadZ_step_identity (-1) (r0 : Int) (Or.inr rfl)
          have hb : parityBitZ (r0 : Int) = true := decide_eq_true (by omega)
          rw [hb] at hstep; simp only [↓reduceIte] at hstep
          have h2N : 2 ^ N = 2 * 2 ^ (N - 1) := by
            cases N with | zero => omega | succ k => change 2 ^ (k + 1) = 2 * 2 ^ k; rw [Nat.pow_succ, Nat.mul_comm]
          have h2N1 : 2 ^ (N + 1) = 4 * 2 ^ (N - 1) := by rw [Nat.pow_succ, h2N]; omega
          rcases h3r0_sub with h | h
          · have heq : TadZ (-1) (r0 : Int) = ((2 ^ (N - 1) : Nat) : Int) := by omega
            rw [heq, Int.sub_zero, Int.emod_self]
          · have heq : TadZ (-1) (r0 : Int) = ((2 ^ (N - 1) : Nat) : Int) * 2 := by omega
            rw [heq, Int.sub_zero, Int.mul_emod_right]
        have hTp_mod : (TadZ 1 (r0 : Int) - 1) % ((2 ^ (N - 1) : Nat) : Int) = 0 := by
          have hstepP := TadZ_step_identity 1 (r0 : Int) (Or.inl rfl)
          have hstepM := TadZ_step_identity (-1) (r0 : Int) (Or.inr rfl)
          have hb : parityBitZ (r0 : Int) = true := decide_eq_true (by omega)
          rw [hb] at hstepP hstepM; simp only [↓reduceIte] at hstepP hstepM
          have hrel : TadZ 1 (r0 : Int) - 1 = TadZ (-1) (r0 : Int) - 0 := by omega
          rw [hrel]; exact hTm_mod
        have h3m : 3 ^ ones (parityWordZ N (-1) (r0 : Int)) < 2 ^ N := by
          have hsplit : N = (N - 1) + 1 := by omega
          have hpw : parityWordZ N (-1) (r0 : Int) =
              parityBitZ (r0 : Int) :: parityWordZ (N - 1) (-1) (TadZ (-1) (r0 : Int)) := by
            cases N with | zero => omega | succ k => rfl
          have hb : parityBitZ (r0 : Int) = true := decide_eq_true (by omega)
          rw [hpw, hb, ones, parityWordZ_mod_pow2 (N - 1) (-1) _ 0 (Or.inr rfl) hTm_mod,
              parityWordZ_zero_all_false (N - 1) (-1) (Or.inr rfl)]
          have : 2 ^ 2 ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have h3p : 3 ^ ones (parityWordZ N 1 (r0 : Int)) < 2 ^ N := by
          have hpw : parityWordZ N 1 (r0 : Int) =
              parityBitZ (r0 : Int) :: parityWordZ (N - 1) 1 (TadZ 1 (r0 : Int)) := by
            cases N with | zero => omega | succ k => rfl
          have hb : parityBitZ (r0 : Int) = true := decide_eq_true (by omega)
          rw [hpw, hb, ones, parityWordZ_mod_pow2 (N - 1) 1 _ 1 (Or.inl rfl) hTp_mod,
              (ones_parityWordZ_one_plus (N - 1)).1]
          have hidx : (N - 1 + 1) / 2 + 1 = N / 2 + 1 := by omega
          rw [hidx]
          exact pow3_half_succ_lt_pow2 N hN7
        exact hbuild r0 hr0_lt hr0_odd h3p h3m

/-! ## Section 5: T5 — Complete Classification Corollaries & `m > N` Counterexample -/

/-- Level-`N` pointwise descent soundness of `CertMod m`. -/
def SoundAt (m N : Nat) : Prop :=
  ∀ (d : Int) (r0 : Nat), (d = 1 ∨ d = -1) → CertMod m d N r0 →
    ∀ n : Nat, n % 2 ^ N = r0 % 2 ^ N → 4 ^ N ≤ n → iterTadZ N d (n : Int) < (n : Int)

/-- Level-`N` anti-invariance of `CertMod m` under `ι : d ↦ -d`. -/
def AntiInvAt (m N : Nat) : Prop :=
  ∀ x : CertInput, x.N = N → CertMod m x.d N x.r0 → ¬ CertMod m (-x.d) N x.r0

/-- Level-`N` non-emptiness of `CertMod m` on `CertInput`. -/
def NonemptyAt (m N : Nat) : Prop :=
  ∃ x : CertInput, x.N = N ∧ CertMod m x.d N x.r0

/-- Well-definedness on residue classes mod `2^N`: `CertMod m d N r0 → CertMod m d N (r0 + 2^N)`. -/
def Periodic2PowN (m N : Nat) : Prop :=
  ∀ (d : Int) (r0 : Nat), (d = 1 ∨ d = -1) → CertMod m d N r0 → CertMod m d N (r0 + 2 ^ N)

theorem soundAt_of_ge (m N : Nat) (hge : N ≤ m) : SoundAt m N := by
  intro d r0 hd ⟨w, hw, hmod⟩ n hnm h4N
  have hcert : Cert d N r0 := ⟨w, hw, mod_pow2_of_le hge hmod⟩
  exact (cert_sound_TadZ hd hcert).1 n hnm h4N

theorem nonemptyAt_self {N : Nat} (hN : 2 ≤ N) (hact : ActiveDepth N) : NonemptyAt N N := by
  rcases hact with ⟨w, hw⟩
  obtain ⟨r0, hr0_lt, hpw⟩ := bernstein_exists_r0_for_word N w 1 (Or.inl rfl) hw.1
  have hr0_odd : r0 % 2 = 1 := by
    have h1 := hw.2.1 1 (Nat.le_refl 1) (by omega)
    have hpw1 : parityWordZ 1 1 (r0 : Int) = w.take 1 := by
      rw [← parityWordZ_take 1 N (by omega) 1 (r0 : Int), hpw]
    have hb : parityBitZ (r0 : Int) = true := by
      cases hbit : parityBitZ (r0 : Int) with
      | true => rfl
      | false =>
        have h0 : ones (parityWordZ 1 1 (r0 : Int)) = 0 := by simp [parityWordZ, hbit, ones]
        rw [hpw1] at h0; rw [h0] at h1; omega
    have hne : (r0 : Int) % 2 ≠ 0 := of_decide_eq_true hb
    omega
  refine ⟨⟨1, Or.inl rfl, N, hN, r0, hr0_lt, hr0_odd⟩, rfl, w, hw, ?_⟩
  rw [← hpw]
  exact parityWordZ_satisfies_congruence N 1 (r0 : Int) (Or.inl rfl)

theorem periodic2PowN_self (N : Nat) : Periodic2PowN N N := by
  intro d r0 _ ⟨w, hw, hmod⟩
  refine ⟨w, hw, ?_⟩
  rcases Int.dvd_of_emod_eq_zero hmod with ⟨t, ht⟩
  have hre : ((3 ^ ones w : Nat) : Int) * ((r0 + 2 ^ N : Nat) : Int) + d * ((wordC w : Nat) : Int) =
      ((2 ^ N : Nat) : Int) * (t + ((3 ^ ones w : Nat) : Int)) := by
    rw [Int.natCast_add, Int.mul_add, Int.mul_add]
    have hcomm : ((3 ^ ones w : Nat) : Int) * ((2 ^ N : Nat) : Int) =
        ((2 ^ N : Nat) : Int) * ((3 ^ ones w : Nat) : Int) := Int.mul_comm _ _
    omega
  rw [hre, Int.mul_emod_right]

/-- Any `m > N` violates `Periodic2PowN m N` whenever `NonemptyAt m N` holds! -/
theorem not_periodic2PowN_of_gt {m N : Nat} (hgt : N < m) (hne : NonemptyAt m N) :
    ¬ Periodic2PowN m N := by
  intro hper
  rcases hne with ⟨x, hN, hcm⟩
  subst hN
  have hcm2 := hper x.d x.r0 x.hd hcm
  rcases hcm with ⟨w1, hw1, hmod1⟩
  rcases hcm2 with ⟨w2, hw2, hmod2⟩
  -- Both `r0` and `r0 + 2^N` have the EXACT same `N`-bit parity word, so `w1 = w2`!
  have hpw1 := congruence_forces_parityWord x.N w1 x.d (x.r0 : Int) x.hd hw1.1
    (mod_pow2_of_le (Nat.le_of_lt hgt) hmod1)
  have hpw2 := congruence_forces_parityWord x.N w2 x.d ((x.r0 + 2 ^ x.N : Nat) : Int) x.hd hw2.1
    (mod_pow2_of_le (Nat.le_of_lt hgt) hmod2)
  have hsame : parityWordZ x.N x.d ((x.r0 + 2 ^ x.N : Nat) : Int) = parityWordZ x.N x.d (x.r0 : Int) := by
    apply parityWordZ_mod_pow2 x.N x.d _ _ x.hd
    have : ((x.r0 + 2 ^ x.N : Nat) : Int) - (x.r0 : Int) = ((2 ^ x.N : Nat) : Int) := by omega
    rw [this, Int.emod_self]
  have hw_eq : w2 = w1 := by rw [← hpw2, hsame, hpw1]
  rw [hw_eq] at hmod2
  -- Subtract the two mod-`2^m` congruences: `2^m ∣ 3^(ones w1) * 2^N`, impossible since `N < m`!
  rcases Int.dvd_of_emod_eq_zero hmod1 with ⟨t1, ht1⟩
  rcases Int.dvd_of_emod_eq_zero hmod2 with ⟨t2, ht2⟩
  have hdiff : ((3 ^ ones w1 : Nat) : Int) * ((2 ^ x.N : Nat) : Int) =
      ((2 ^ m : Nat) : Int) * (t2 - t1) := by
    rw [Int.natCast_add, Int.mul_add] at ht2
    rw [Int.mul_sub]; omega
  have hsplit : 2 ^ m = 2 ^ x.N * 2 ^ (m - x.N) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hgt)]
  rw [hsplit, Int.natCast_mul, Int.mul_assoc] at hdiff
  have h2Npos : (0 : Int) < ((2 ^ x.N : Nat) : Int) := by
    have := one_le_pow (by decide : 1 ≤ 2) x.N; omega
  have hcancel : ((3 ^ ones w1 : Nat) : Int) = ((2 ^ (m - x.N) : Nat) : Int) * (t2 - t1) := by
    have hcomm : ((3 ^ ones w1 : Nat) : Int) * ((2 ^ x.N : Nat) : Int) =
        ((2 ^ x.N : Nat) : Int) * ((3 ^ ones w1 : Nat) : Int) := Int.mul_comm _ _
    rw [hcomm] at hdiff
    exact Int.eq_of_mul_eq_mul_left (by omega) hdiff
  have heven : ((2 ^ (m - x.N) : Nat) : Int) % 2 = 0 := by
    have := pow2_even (by omega : 1 ≤ m - x.N); omega
  have h3o : ((3 ^ ones w1 : Nat) : Int) % 2 = 1 := by
    have := pow3_odd (ones w1); omega
  have hprod_even : (((2 ^ (m - x.N) : Nat) : Int) * (t2 - t1)) % 2 = 0 := by
    rw [Int.mul_emod, heven, Int.zero_mul]; decide
  rw [hcancel] at h3o
  omega

/-- **T5a (Sharp Classification Corollary on Truncation Moduli `1 ≤ m ≤ N`)**:
    Derived directly from T1, T2, T3: for every active `N ≥ 2` and every `1 ≤ m ≤ N`,
    `CertMod m` satisfies Soundness + Anti-Invariance + Non-emptiness **iff** `m = N`. -/
theorem T5_classification_truncated_iff (m N : Nat) (hN : 2 ≤ N) (hact : ActiveDepth N)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (SoundAt m N ∧ AntiInvAt m N ∧ NonemptyAt m N) ↔ m = N := by
  constructor
  · rintro ⟨hsound, _, _⟩
    by_cases heq : m = N
    · exact heq
    · exfalso
      obtain ⟨r0, _, _, hcert, hnd⟩ :=
        T3_soundness_threshold_active_both_signs m N hm1 (by omega) hact 1 (Or.inl rfl)
      have h4N : 4 ^ N = 2 ^ N * 2 ^ N := Nat.mul_pow 2 2 N
      have hmod : (r0 + 4 ^ N) % 2 ^ N = r0 % 2 ^ N := by
        rw [h4N, Nat.add_mul_mod_self_left]
      exact hnd (r0 + 4 ^ N) hmod (by omega) (hsound 1 r0 (Or.inl rfl) hcert (r0 + 4 ^ N) hmod (by omega))
  · intro heq
    subst heq
    exact ⟨soundAt_of_ge m m (Nat.le_refl m),
           fun x hx => T1_anti_invariant_threshold m m hN x hx,
           nonemptyAt_self hN hact⟩

/-- **T5b (Unrestricted `m ≥ 1` Sharp Classification Corollary with `2^N`-Periodicity)**:
    Over ALL `m ≥ 1` (no upper bound `m ≤ N`), for every active `N ≥ 2`:
    `CertMod m` satisfies Soundness + Anti-Invariance + Non-emptiness + `2^N`-Periodicity **iff** `m = N`. -/
theorem T5_classification_unrestricted_periodic_iff (m N : Nat) (hN : 2 ≤ N)
    (hact : ActiveDepth N) (hm1 : 1 ≤ m) :
    (SoundAt m N ∧ AntiInvAt m N ∧ NonemptyAt m N ∧ Periodic2PowN m N) ↔ m = N := by
  constructor
  · rintro ⟨hsound, hanti, hne, hper⟩
    by_cases hle : m ≤ N
    · exact (T5_classification_truncated_iff m N hN hact hm1 hle).mp ⟨hsound, hanti, hne⟩
    · exfalso
      exact not_periodic2PowN_of_gt (by omega) hne hper
  · intro heq
    subst heq
    exact ⟨soundAt_of_ge m m (Nat.le_refl m),
           fun x hx => T1_anti_invariant_threshold m m hN x hx,
           nonemptyAt_self hN hact,
           periodic2PowN_self m⟩

/-- **T5c (Formal Counterexample Model for Unrestricted `m > N` Without `Periodic2PowN`)**:
    At `N = 4, m = 5`, `CertMod 5` satisfies Soundness + Anti-Invariance + Non-emptiness
    (witness `d = 1, r0 = 3, w = 1100`: `9 * 3 + 5 = 32 ≡ 0 (mod 32)`), yet `5 ≠ 4`!
    This proves that either `m ≤ N` or `Periodic2PowN m N` is strictly required for `→ m = N`. -/
theorem T5_nogo_unrestricted_m_gt_N_counterexample :
    SoundAt 5 4 ∧ AntiInvAt 5 4 ∧ NonemptyAt 5 4 ∧ ¬ Periodic2PowN 5 4 ∧ (5 ≠ 4) := by
  have hne : NonemptyAt 5 4 :=
    ⟨⟨1, Or.inl rfl, 4, by decide, 3, by decide, by decide⟩, rfl,
     [true, true, false, false], w_1100_firstDescent, by decide⟩
  exact ⟨soundAt_of_ge 5 4 (by decide),
         fun x hx => T1_anti_invariant_threshold 5 4 (by decide) x hx,
         hne,
         not_periodic2PowN_of_gt (by decide) hne,
         by decide⟩

end CollatzResearch.CoupledDescentThreshold
