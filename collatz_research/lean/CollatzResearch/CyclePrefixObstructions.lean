import CollatzResearch.Core
import CollatzResearch.UnconditionalCycleObstructions

/-!
# CyclePrefixObstructions: Unconditional Common-Prefix Obstructions (G1.1–G1.5) & Exact Method Ceiling (B)

Zero `Mathlib`, zero `sorry`, zero `axiom`, zero `native_decide`, zero `Classical.choice`
(axioms of EVERY public theorem strictly within `{propext, Quot.sound}`).
Zero unproved hypotheses (no Barina `< 2^68`/`< 2^71`, no Rhin `Log23IrrationalityMeasure`, no Baker).

## Main Results
1. **G1.1 (`cycle_denom_dvd_rotDiff`)**: Universal rotation-difference divisibility
   `((2^N - 3^(oddCount N x0) : Nat) : Int) ∣ rotDiff (parityWord N x0) s t`.
2. **G1.2 (`rotDiff_common_prefix_eq`, `cycle_common_prefix_dvd`, `cycle_common_cyclic_run_dvd`)**:
   Exact `2^p` common-prefix cancellation, equal suffix weights `ones U = ones V`,
   `D ∣ (wordC U - wordC V)`, sharp extremal defect bound
   `natAbsDiff (wordC U) (wordC V) ≤ (2^(N - p - w) - 1) * (3^w - 2^w)`,
   and prime `q ≡ 5, 7 (mod 8)` divisor on every nonzero defect.
3. **G1.3 (`cycle_no_long_common_prefix_of_ne`, `primitive_cycle_no_long_common_prefix`,
   `g13_without_primitivity_iff_no_nontrivial_cycle`)**:
   Unconditional no-long-common-prefix bound `2^N - 3^r < 3^(N - p)` and `2^N - 3^r ≤ 6^(N - p)`
   for every primitive nontrivial positive cycle (and every distinct rotation pair `iterT s x0 ≠ iterT t x0`),
   plus exact proof that dropping primitivity makes G1.3 logically equivalent to O1.
4. **G1.4 (`nontrivial_cycle_N_ge_10`, `primitive_cycle_common_prefix_le_sub_6`,
   `primitive_cycle_common_prefix_le_sub_7`, `pow2_sub_pow3_lt_pow2_sub2_counterexample`,
   `knight_from_common_prefix`, `morphic_from_common_prefix`)**:
   Purely algebraic `N ≥ 10` (eliminating `N = 9` via `2^N * 3^r ≤ 10^r`, zero orbit checks),
   unconditional `p + 7 ≤ N` (i.e. `p ≤ N - 7`) for every primitive nontrivial positive cycle,
   explicit refutation of the heuristic `D ≥ 2^(N - 2)` at `(27, 17)`,
   and unified recovery of Knight (`p = N - 2`) and Round 1 Part B (`p = |Q|, m = |u| + |v|`).
5. **G1.5 & Method Ceiling B (Sections 4–5)**:
   Exact counting bound `|C(N, p)| ≤ (N * (N - 1) / 2) * 2^(N - p)`,
   exponential thinness of `C(N, p)` inside both `Crit(N)` and `CritBand(10t)` even at the
   Baker/Rhin `3^(N - p)` threshold `p = 3t = 0.30 N` (as well as `p = 6t = 0.60 N`),
   constructive failure of G1.3 outside `C(10t, 3t)` (`t ≥ 21`),
   explicit `3n + d` positive integer cycle models for every critical word, and the exact
   primitive signed `3n + 1` 11-cycle `x0 = -17` (`|D| = 139 < 3^(11 - 4)`) outside `C(11, 5)`.
-/

namespace CollatzResearch.CyclePrefixObstructions

open CollatzResearch
open CollatzResearch.UnconditionalCycleObstructions

/-! ## Section 1 (G1.1 & G1.2): Rotation-Difference Divisibility & Common-Prefix Cancellation -/

/-- Signed wave-sum difference between two left cyclic rotations `s` and `t` of `W`. -/
def rotDiff (W : List Bool) (s t : Nat) : Int :=
  (wordC (rotL s W) : Int) - (wordC (rotL t W) : Int)

/-- A primitive (minimal-period) nontrivial positive Collatz cycle of period `N` starting at `x0`. -/
def IsPrimitiveCycle (N x0 : Nat) : Prop :=
  1 ≤ N ∧ iterT N x0 = x0 ∧ (∀ j < N, 2 ≤ iterT j x0) ∧
    (∀ k : Nat, 1 ≤ k → k < N → iterT k x0 ≠ x0)

/-- **Theorem G1.1 (Universal Rotation-Difference Divisibility)**:
    For EVERY nontrivial positive Collatz cycle `(N, x0)` and ALL shift indices `s, t`,
    the cycle denominator `D = 2^N - 3^(oddCount N x0)` divides `rotDiff (parityWord N x0) s t`. -/
theorem cycle_denom_dvd_rotDiff {N x0 : Nat} (s t : Nat)
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0) :
    ((2 ^ N - 3 ^ oddCount N x0 : Nat) : Int) ∣ rotDiff (parityWord N x0) s t := by
  have hprops := nontrivial_cycle_denom_props hN hcyc hmin
  dsimp only at hprops
  let D := 2 ^ N - 3 ^ oddCount N x0
  have hs : D * iterT s x0 = wordC (rotL s (parityWord N x0)) := hprops.2.2.2.2.2.2.2.2 s
  have ht : D * iterT t x0 = wordC (rotL t (parityWord N x0)) := hprops.2.2.2.2.2.2.2.2 t
  refine ⟨(iterT s x0 : Int) - (iterT t x0 : Int), ?_⟩
  unfold rotDiff
  have hsI : ((wordC (rotL s (parityWord N x0)) : Nat) : Int) = (D : Int) * (iterT s x0 : Int) := by
    rw [← Int.ofNat_mul, hs]
  have htI : ((wordC (rotL t (parityWord N x0)) : Nat) : Int) = (D : Int) * (iterT t x0 : Int) := by
    rw [← Int.ofNat_mul, ht]
  rw [hsI, htI, Int.mul_sub]

/-- On any nontrivial positive cycle, two rotations have equal parity words iff their start points coincide. -/
theorem cycle_rotL_eq_iff_iterT_eq {N x0 s t : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0) :
    rotL s (parityWord N x0) = rotL t (parityWord N x0) ↔ iterT s x0 = iterT t x0 := by
  constructor
  · intro heq
    have hprops := nontrivial_cycle_denom_props hN hcyc hmin
    dsimp only at hprops
    have hD5 := hprops.2.2.2.2.1
    have hs := hprops.2.2.2.2.2.2.2.2 s
    have ht := hprops.2.2.2.2.2.2.2.2 t
    have hmul : (2 ^ N - 3 ^ oddCount N x0) * iterT s x0 =
        (2 ^ N - 3 ^ oddCount N x0) * iterT t x0 := by
      rw [hs, ht, heq]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 ^ N - 3 ^ oddCount N x0) hmul
  · intro heq
    rw [parityWord_cycle_rotL hN hcyc s, parityWord_cycle_rotL hN hcyc t, heq]

/-- On a primitive nontrivial positive cycle, any two distinct indices `s, t < N` yield distinct
    orbit elements and distinct cyclic rotations. -/
theorem primitive_cycle_distinct_rot {N x0 s t : Nat}
    (hprim : IsPrimitiveCycle N x0) (hs : s < N) (ht : t < N) (hst : s ≠ t) :
    iterT s x0 ≠ iterT t x0 ∧ rotL s (parityWord N x0) ≠ rotL t (parityWord N x0) := by
  rcases hprim with ⟨hN, hcyc, hmin, hminp⟩
  have hne : iterT s x0 ≠ iterT t x0 := by
    intro heq
    have hstep : ∀ a b : Nat, a < b → b < N → iterT a x0 = iterT b x0 → False := by
      intro a b hab hbN hab_eq
      have hba : iterT (b - a) (iterT a x0) = iterT b x0 := by
        rw [← iterT_add]; congr 1; omega
      have hfix_a : iterT (b - a) (iterT a x0) = iterT a x0 := hba.trans hab_eq.symm
      have hshift : iterT (N - a) (iterT (b - a) (iterT a x0)) = iterT (N - a) (iterT a x0) :=
        congrArg (iterT (N - a)) hfix_a
      have hN_a : iterT (N - a) (iterT a x0) = x0 := by
        rw [← iterT_add, show a + (N - a) = N by omega, hcyc]
      have hcomm : iterT (N - a) (iterT (b - a) (iterT a x0)) = iterT (b - a) x0 := by
        rw [← iterT_add, ← iterT_add,
            show a + (b - a + (N - a)) = (a + (N - a)) + (b - a) by omega,
            iterT_add, show a + (N - a) = N by omega, hcyc]
      rw [hcomm, hN_a] at hshift
      exact hminp (b - a) (by omega) (by omega) hshift
    by_cases hlt : s < t
    · exact hstep s t hlt ht heq
    · exact hstep t s (by omega) hs heq.symm
  exact ⟨hne, fun hrot => hne ((cycle_rotL_eq_iff_iterT_eq hN hcyc hmin).mp hrot)⟩

/-! ### Exact Extremal Wave-Sum Bounds -/

/-- Exact lower bound on `wordC`: `3^(ones w) - 2^(ones w) ≤ wordC w` (attained by `1^r 0^{m-r}`). -/
theorem wordC_lower_bound (w : List Bool) :
    3 ^ ones w - 2 ^ ones w ≤ wordC w := by
  induction w with
  | nil => simp [ones, wordC]
  | cons b ws ih =>
    have h2le3 : 2 ^ ones ws ≤ 3 ^ ones ws := Nat.pow_le_pow_left (by decide) (ones ws)
    cases b with
    | false =>
      simp only [ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, wordC]
      omega
    | true =>
      simp only [ones, ↓reduceIte, wordC]
      rw [Nat.add_comm 1 (ones ws), Nat.pow_succ 3 (ones ws), Nat.pow_succ 2 (ones ws)]
      omega

/-- Exact upper bound on `wordC`: `wordC w ≤ 2^(|w| - ones w) * (3^(ones w) - 2^(ones w))`
    (attained by `0^{m-r} 1^r`). -/
theorem wordC_le_mul_sub (w : List Bool) :
    wordC w ≤ 2 ^ (w.length - ones w) * (3 ^ ones w - 2 ^ ones w) := by
  have hub := wordC_upper_bound w
  have hle := ones_le_length w
  have hpow : 2 ^ (w.length - ones w) * 2 ^ ones w = 2 ^ w.length := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [Nat.mul_sub_left_distrib, hpow]
  omega

/-- Sharp extremal bound on `|wordC U - wordC V|` for equal-length, equal-weight words `U, V`. -/
theorem wordC_diff_sharp_bound {U V : List Bool}
    (hlen : U.length = V.length) (hones : ones U = ones V) :
    natAbsDiff (wordC U) (wordC V) ≤
      (2 ^ (U.length - ones U) - 1) * (3 ^ ones U - 2 ^ ones U) := by
  have hUlo := wordC_lower_bound U
  have hUhi := wordC_le_mul_sub U
  have hVlo := wordC_lower_bound V
  have hVhi := wordC_le_mul_sub V
  rw [← hlen, ← hones] at hVhi
  rw [← hones] at hVlo
  have hsub_mul : (2 ^ (U.length - ones U) - 1) * (3 ^ ones U - 2 ^ ones U) =
      2 ^ (U.length - ones U) * (3 ^ ones U - 2 ^ ones U) - (3 ^ ones U - 2 ^ ones U) := by
    rw [Nat.mul_sub_right_distrib, Nat.one_mul]
  rw [hsub_mul]
  unfold natAbsDiff
  split <;> omega

private theorem getD_eq_getElem_of_lt :
    ∀ (l : List Bool) (i : Nat) (hi : i < l.length), l.getD i false = l[i]'hi
  | [], _, hi => by cases hi
  | b :: _, 0, _ => rfl
  | _ :: bs, i + 1, hi =>
    getD_eq_getElem_of_lt bs i (by simp only [List.length_cons] at hi; omega)

private theorem take_eq_of_getD_agree {u v : List Bool} {p : Nat}
    (hu : p ≤ u.length) (hv : p ≤ v.length)
    (hag : ∀ i < p, u.getD i false = v.getD i false) :
    u.take p = v.take p := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_take, Nat.min_eq_left hu, Nat.min_eq_left hv]
  · intro i hi1 hi2
    have hip : i < p := by rw [List.length_take, Nat.min_eq_left hu] at hi1; exact hi1
    rw [List.getElem_take, List.getElem_take,
        ← getD_eq_getElem_of_lt u i (by omega),
        ← getD_eq_getElem_of_lt v i (by omega)]
    exact hag i hip

/-- **Theorem G1.2a (Common-Prefix `2^p` Cancellation Identity)**:
    If two rotations `rotL s W` and `rotL t W` of a word `W` of length `N` agree on their first `p ≤ N`
    bits, with suffixes `U = (rotL s W).drop p` and `V = (rotL t W).drop p`, then
    `U.length = N - p`, `V.length = N - p`, `ones U = ones V`, and
    `rotDiff W s t = 2^p * (wordC U - wordC V)`. -/
theorem rotDiff_common_prefix_eq {W : List Bool} {N s t p : Nat}
    (hWlen : W.length = N) (hp : p ≤ N)
    (hag : ∀ i < p, (rotL s W).getD i false = (rotL t W).getD i false) :
    let U := (rotL s W).drop p
    let V := (rotL t W).drop p
    U.length = N - p ∧
    V.length = N - p ∧
    ones U = ones V ∧
    rotDiff W s t = ((2 ^ p : Nat) : Int) * ((wordC U : Int) - (wordC V : Int)) := by
  intro U V
  have hslen : (rotL s W).length = N := by rw [rotL_length, hWlen]
  have htlen : (rotL t W).length = N := by rw [rotL_length, hWlen]
  have hUlen : U.length = N - p := by dsimp [U]; rw [List.length_drop, hslen]
  have hVlen : V.length = N - p := by dsimp [V]; rw [List.length_drop, htlen]
  let Q := (rotL s W).take p
  have hQeq : (rotL s W).take p = (rotL t W).take p :=
    take_eq_of_getD_agree (by omega) (by omega) hag
  have hQlen : Q.length = p := by
    dsimp [Q]; rw [List.length_take, hslen]; exact Nat.min_eq_left hp
  have hs_split : rotL s W = Q ++ U := (List.take_append_drop p (rotL s W)).symm
  have ht_split : rotL t W = Q ++ V := by
    dsimp [Q, V]; rw [hQeq]; exact (List.take_append_drop p (rotL t W)).symm
  have hones_UV : ones U = ones V := by
    have hs1 : ones (Q ++ U) = ones W := by rw [← hs_split, ones_rotL]
    have ht1 : ones (Q ++ V) = ones W := by rw [← ht_split, ones_rotL]
    rw [ones_append] at hs1 ht1
    omega
  refine ⟨hUlen, hVlen, hones_UV, ?_⟩
  unfold rotDiff
  rw [hs_split, ht_split, wordC_append, wordC_append, hQlen, hones_UV,
      Int.ofNat_add, Int.ofNat_add, Int.ofNat_mul, Int.ofNat_mul, Int.mul_sub]
  omega

/-- **Theorem G1.2b (Common-Prefix Defect Divisibility & Prime `5, 7 mod 8` Obstruction)**:
    On EVERY nontrivial positive Collatz cycle `(N, x0)`, if `rotL s W` and `rotL t W` agree on
    the first `p ≤ N` bits with suffixes `U, V`, then `D = 2^N - 3^r` divides `(wordC U - wordC V)`
    (and `core23 |wordC U - wordC V|`). Moreover, if `U ≠ V`, then `D ≤ |wordC U - wordC V|` and
    `|wordC U - wordC V|` has a prime factor `q ≡ 5, 7 (mod 8)`. -/
theorem cycle_common_prefix_dvd {N x0 s t p : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hp : p ≤ N)
    (hag : ∀ i < p, (rotL s (parityWord N x0)).getD i false =
                    (rotL t (parityWord N x0)).getD i false) :
    let W := parityWord N x0
    let U := (rotL s W).drop p
    let V := (rotL t W).drop p
    let D := 2 ^ N - 3 ^ oddCount N x0
    U.length = N - p ∧ V.length = N - p ∧ ones U = ones V ∧
    ((D : Nat) : Int) ∣ ((wordC U : Int) - (wordC V : Int)) ∧
    D ∣ natAbsDiff (wordC U) (wordC V) ∧
    D ∣ core23 (natAbsDiff (wordC U) (wordC V)) ∧
    (U ≠ V →
      0 < natAbsDiff (wordC U) (wordC V) ∧
      D ≤ natAbsDiff (wordC U) (wordC V) ∧
      ∃ q : Nat, IsPrime q ∧ q ∣ natAbsDiff (wordC U) (wordC V) ∧ (q % 8 = 5 ∨ q % 8 = 7)) := by
  intro W U V D
  have hpref := rotDiff_common_prefix_eq (parityWord_length N x0) hp hag
  dsimp only at hpref
  rcases hpref with ⟨hUlen, hVlen, hones_UV, hrot_eq⟩
  have hdvd_rot := cycle_denom_dvd_rotDiff s t hN hcyc hmin
  have hprops := nontrivial_cycle_denom_props hN hcyc hmin
  dsimp only at hprops
  have hD_gcd2 : Nat.gcd D 2 = 1 := hprops.2.2.2.2.2.2.1
  have hD_gcd3 : Nat.gcd D 3 = 1 := hprops.2.2.2.2.2.2.2.1
  -- Lift divisibility to natAbsDiff and strip 2^p
  have hnat_int : ∀ a b : Nat, ((a : Int) - (b : Int)).natAbs = natAbsDiff a b := by
    intro a b
    unfold natAbsDiff
    by_cases hle : a ≤ b
    · simp only [hle, ↓reduceIte]
      have heq : (a : Int) - (b : Int) = -((b - a : Nat) : Int) := by omega
      rw [heq, Int.natAbs_neg, Int.natAbs_ofNat]
    · simp only [hle, ↓reduceIte]
      have heq : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
      rw [heq, Int.natAbs_ofNat]
  have hD_dvd_2p_diff : D ∣ 2 ^ p * natAbsDiff (wordC U) (wordC V) := by
    rcases hdvd_rot with ⟨q, hq⟩
    rw [hrot_eq] at hq
    have habs := congrArg Int.natAbs hq
    rw [Int.natAbs_mul, Int.natAbs_ofNat, Int.natAbs_mul, Int.natAbs_ofNat, hnat_int] at habs
    exact ⟨q.natAbs, habs⟩
  have hD_dvd_diff : D ∣ natAbsDiff (wordC U) (wordC V) :=
    dvd_of_gcd_one_mul_left (gcd_pow_right_eq_one hD_gcd2 p) hD_dvd_2p_diff
  have hD_dvd_core : D ∣ core23 (natAbsDiff (wordC U) (wordC V)) :=
    dvd_core23_of_dvd hD_gcd2 hD_gcd3 hD_dvd_diff
  have hD_dvd_int : ((D : Nat) : Int) ∣ ((wordC U : Int) - (wordC V : Int)) := by
    rcases hD_dvd_diff with ⟨q, hq⟩
    unfold natAbsDiff at hq
    by_cases hle : wordC U ≤ wordC V
    · simp only [hle, ↓reduceIte] at hq
      refine ⟨-(q : Int), ?_⟩
      have h1 : ((wordC V - wordC U : Nat) : Int) = (D : Int) * (q : Int) := by
        rw [← Int.ofNat_mul, hq]
      rw [Int.mul_neg]; omega
    · simp only [hle, ↓reduceIte] at hq
      refine ⟨(q : Int), ?_⟩
      have h1 : ((wordC U - wordC V : Nat) : Int) = (D : Int) * (q : Int) := by
        rw [← Int.ofNat_mul, hq]
      omega
  refine ⟨hUlen, hVlen, hones_UV, hD_dvd_int, hD_dvd_diff, hD_dvd_core, ?_⟩
  intro hUV_ne
  have hC_ne : wordC U ≠ wordC V := fun hC =>
    hUV_ne (wordC_inj_fixed_weight U V (hUlen.trans hVlen.symm) hones_UV hC)
  have hpos : 0 < natAbsDiff (wordC U) (wordC V) := by
    unfold natAbsDiff; split <;> omega
  have hle_diff : D ≤ natAbsDiff (wordC U) (wordC V) := Nat.le_of_dvd hpos hD_dvd_diff
  obtain ⟨q, hq_p, hq_dvd_D, hq57⟩ := exists_prime_5_or_7_mod8_of_mod8 D hprops.2.2.2.2.2.1
  exact ⟨hpos, hle_diff, q, hq_p, Nat.dvd_trans hq_dvd_D hD_dvd_diff, hq57⟩

/-- **Cyclic-Run Invariance of G1.2**:
    If `rotL s W` and `rotL t W` agree on ANY cyclic interval of length `p` starting at offset `off`,
    then shifting both rotations by `off` gives a common prefix of length `p`, so the same defect
    divisibility holds. -/
theorem cycle_common_cyclic_run_dvd {N x0 s t off p : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hp : p ≤ N)
    (hag : ∀ i < p, (rotL s (parityWord N x0)).getD ((off + i) % N) false =
                    (rotL t (parityWord N x0)).getD ((off + i) % N) false) :
    let W := parityWord N x0
    let U := (rotL (s + off) W).drop p
    let V := (rotL (t + off) W).drop p
    ((2 ^ N - 3 ^ oddCount N x0 : Nat) : Int) ∣ ((wordC U : Int) - (wordC V : Int)) := by
  intro W U V
  have hWlen : W.length = N := parityWord_length N x0
  have hag' : ∀ i < p, (rotL (s + off) W).getD i false = (rotL (t + off) W).getD i false := by
    intro i hi
    have hslen : (rotL (s + off) W).length = N := by rw [rotL_length, hWlen]
    have htlen : (rotL (t + off) W).length = N := by rw [rotL_length, hWlen]
    have hslen0 : (rotL s W).length = N := by rw [rotL_length, hWlen]
    have htlen0 : (rotL t W).length = N := by rw [rotL_length, hWlen]
    have hmod_lt : (off + i) % N < N := Nat.mod_lt _ (by omega)
    rw [getD_eq_getElem_of_lt _ i (by omega), getD_eq_getElem_of_lt _ i (by omega)]
    have h1 : (rotL (s + off) W)[i]'(by omega) = (rotL s W)[(off + i) % N]'(by omega) := by
      have hrot : rotL (s + off) W = rotL off (rotL s W) := (rotL_add off s W).symm
      have hg := getElem_rotL off (rotL s W) i (by rw [rotL_length, hslen0]; omega)
      have hi_eq : (i + off) % (rotL s W).length = (off + i) % N := by
        rw [hslen0, Nat.add_comm]
      have hL : (rotL (s + off) W)[i]'(by omega) =
          (rotL off (rotL s W))[i]'(by rw [rotL_length, hslen0]; omega) := by
        congr 1
      rw [hL, hg]; congr 1
    have h2 : (rotL (t + off) W)[i]'(by omega) = (rotL t W)[(off + i) % N]'(by omega) := by
      have hrot : rotL (t + off) W = rotL off (rotL t W) := (rotL_add off t W).symm
      have hg := getElem_rotL off (rotL t W) i (by rw [rotL_length, htlen0]; omega)
      have hi_eq : (i + off) % (rotL t W).length = (off + i) % N := by
        rw [htlen0, Nat.add_comm]
      have hL : (rotL (t + off) W)[i]'(by omega) =
          (rotL off (rotL t W))[i]'(by rw [rotL_length, htlen0]; omega) := by
        congr 1
      rw [hL, hg]; congr 1
    rw [h1, h2, ← getD_eq_getElem_of_lt _ ((off + i) % N) (by omega),
        ← getD_eq_getElem_of_lt _ ((off + i) % N) (by omega)]
    exact hag i hi
  exact (cycle_common_prefix_dvd hN hcyc hmin hp hag').2.2.2.1

/-! ## Section 2 (G1.3): No-Long-Common-Prefix Theorem & Exact Primitivity Equivalence -/

private theorem eq_replicate_false_of_ones_zero :
    ∀ w : List Bool, ones w = 0 → w = List.replicate w.length false
  | [], _ => rfl
  | false :: ws, h => by
    simp only [ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (false :: ·) (eq_replicate_false_of_ones_zero ws h)
  | true :: _, h => by simp only [ones, ↓reduceIte] at h; omega

private theorem eq_replicate_true_of_ones_eq_length :
    ∀ w : List Bool, ones w = w.length → w = List.replicate w.length true
  | [], _ => rfl
  | true :: ws, h => by
    simp only [ones, ↓reduceIte, List.length_cons] at h
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (true :: ·) (eq_replicate_true_of_ones_eq_length ws (by omega))
  | false :: ws, h => by
    have hle := ones_le_length ws
    simp only [ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.length_cons] at h
    omega

private theorem sharp_defect_lt_pow3 {m w : Nat} (hw1 : 1 ≤ w) (hwm : w < m) :
    (2 ^ (m - w) - 1) * (3 ^ w - 2 ^ w) < 3 ^ m ∧ 3 ^ m ≤ 6 ^ m := by
  have h1 : 1 ≤ 2 ^ (m - w) := Nat.pow_pos (by decide)
  have h2 : 1 ≤ 3 ^ w := Nat.pow_pos (by decide)
  have h23 : 2 ^ w < 3 ^ w := by
    have h3 : 2 ^ 1 < 3 ^ 1 := by decide
    induction w with
    | zero => omega
    | succ w' ih =>
      by_cases hw0 : w' = 0
      · subst hw0; decide
      · have hih := ih (by omega) (by omega) (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
        rw [Nat.pow_succ 2 w', Nat.pow_succ 3 w']
        have hp2 : 0 < 2 := by decide
        have hp3 : 0 < 3 ^ w' := Nat.pow_pos (by decide)
        exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hih hp2)
          (Nat.mul_lt_mul_of_pos_left (by decide : 2 < 3) hp3)
  have hmw : 1 ≤ m - w := by omega
  have hpow2lt3 : 2 ^ (m - w) < 3 ^ (m - w) := by
    generalize hmw_eq : m - w = d
    rw [hmw_eq] at hmw
    clear hmw_eq
    induction d with
    | zero => omega
    | succ d' ih =>
      by_cases hd0 : d' = 0
      · subst hd0; decide
      · have hih := ih (by omega)
        rw [Nat.pow_succ 2 d', Nat.pow_succ 3 d']
        exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hih (by decide : 0 < 2))
          (Nat.mul_lt_mul_of_pos_left (by decide : 2 < 3) (Nat.pow_pos (by decide)))
  have hlt1 : (2 ^ (m - w) - 1) * (3 ^ w - 2 ^ w) < 2 ^ (m - w) * 3 ^ w := by
    have ha : 2 ^ (m - w) - 1 < 2 ^ (m - w) := by omega
    have hb : 3 ^ w - 2 ^ w ≤ 3 ^ w := Nat.sub_le _ _
    have hpos : 0 < 3 ^ w := Nat.pow_pos (by decide)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hb) (Nat.mul_lt_mul_of_pos_right ha hpos)
  have hlt2 : 2 ^ (m - w) * 3 ^ w < 3 ^ m := by
    have heq : 3 ^ m = 3 ^ (m - w) * 3 ^ w := by rw [← Nat.pow_add]; congr 1; omega
    rw [heq]
    exact Nat.mul_lt_mul_of_pos_right hpow2lt3 (Nat.pow_pos (by decide))
  have h36 : 3 ^ m ≤ 6 ^ m := Nat.pow_le_pow_left (by decide) m
  exact ⟨Nat.lt_trans hlt1 hlt2, h36⟩

/-- **Theorem G1.3a (General Sharp No-Long-Common-Prefix Theorem)**:
    On ANY nontrivial positive cycle `(N, x0)` (primitive or not), whenever two rotations with
    distinct starting values `iterT s x0 ≠ iterT t x0` agree on a prefix of length `p ≤ N`,
    letting `w = ones ((rotL s (parityWord N x0)).drop p)` we have `1 ≤ w < N - p` and
    `2^N - 3^r ≤ (2^(N - p - w) - 1) * (3^w - 2^w) < 3^(N - p) ≤ 6^(N - p)`. -/
theorem cycle_no_long_common_prefix_of_ne {N x0 s t p : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hne : iterT s x0 ≠ iterT t x0) (hp : p ≤ N)
    (hag : ∀ i < p, (rotL s (parityWord N x0)).getD i false =
                    (rotL t (parityWord N x0)).getD i false) :
    let U := (rotL s (parityWord N x0)).drop p
    1 ≤ ones U ∧ ones U < N - p ∧
    2 ^ N - 3 ^ oddCount N x0 ≤ (2 ^ (N - p - ones U) - 1) * (3 ^ ones U - 2 ^ ones U) ∧
    2 ^ N - 3 ^ oddCount N x0 < 3 ^ (N - p) ∧
    2 ^ N - 3 ^ oddCount N x0 ≤ 6 ^ (N - p) := by
  intro U
  let W := parityWord N x0
  let V := (rotL t W).drop p
  have hrot_ne : rotL s W ≠ rotL t W := fun h =>
    hne ((cycle_rotL_eq_iff_iterT_eq hN hcyc hmin).mp h)
  have hUV_ne : U ≠ V := by
    intro hUV
    have hWlen := parityWord_length N x0
    have htake : (rotL s W).take p = (rotL t W).take p :=
      take_eq_of_getD_agree (by rw [rotL_length, hWlen]; exact hp)
        (by rw [rotL_length, hWlen]; exact hp) hag
    have heq : rotL s W = rotL t W := by
      rw [← List.take_append_drop p (rotL s W), ← List.take_append_drop p (rotL t W), htake]
      exact congrArg ((rotL t W).take p ++ ·) hUV
    exact hrot_ne heq
  have hres := cycle_common_prefix_dvd hN hcyc hmin hp hag
  dsimp only at hres
  have hUlen : U.length = N - p := hres.1
  have hVlen : V.length = N - p := hres.2.1
  have hones_UV : ones U = ones V := hres.2.2.1
  have hD_le_diff : 2 ^ N - 3 ^ oddCount N x0 ≤ natAbsDiff (wordC U) (wordC V) :=
    (hres.2.2.2.2.2.2 hUV_ne).2.1
  have hsharp := wordC_diff_sharp_bound (hUlen.trans hVlen.symm) hones_UV
  rw [hUlen] at hsharp
  have hD_le_sharp : 2 ^ N - 3 ^ oddCount N x0 ≤
      (2 ^ (N - p - ones U) - 1) * (3 ^ ones U - 2 ^ ones U) :=
    Nat.le_trans hD_le_diff hsharp
  have hw_le : ones U ≤ N - p := by rw [← hUlen]; exact ones_le_length U
  have hw1 : 1 ≤ ones U := by
    by_cases h0 : ones U = 0
    · exfalso
      have hU0 := eq_replicate_false_of_ones_zero U h0
      have hV0 := eq_replicate_false_of_ones_zero V (hones_UV.symm.trans h0)
      rw [hUlen] at hU0; rw [hVlen] at hV0
      exact hUV_ne (hU0.trans hV0.symm)
    · exact Nat.pos_of_ne_zero h0
  have hwm : ones U < N - p := by
    by_cases htop : ones U = N - p
    · exfalso
      have hU1 := eq_replicate_true_of_ones_eq_length U (htop.trans hUlen.symm)
      have hV1 := eq_replicate_true_of_ones_eq_length V (hones_UV.symm.trans (htop.trans hVlen.symm))
      rw [hUlen] at hU1; rw [hVlen] at hV1
      exact hUV_ne (hU1.trans hV1.symm)
    · exact Nat.lt_of_le_of_ne hw_le htop
  have hlt36 := sharp_defect_lt_pow3 hw1 hwm
  exact ⟨hw1, hwm, hD_le_sharp, Nat.lt_of_le_of_lt hD_le_sharp hlt36.1,
    Nat.le_trans (Nat.le_of_lt (Nat.lt_of_le_of_lt hD_le_sharp hlt36.1)) hlt36.2⟩

/-- **Theorem G1.3b (No-Long-Common-Prefix Theorem for All Primitive Cycles)**:
    For EVERY primitive nontrivial positive Collatz cycle `(N, x0)`, ALL distinct `s, t < N`,
    and ANY common prefix length `p ≤ N` of `rotL s (parityWord N x0)` and `rotL t (parityWord N x0)`:
    `2^N - 3^(oddCount N x0) < 3^(N - p)` and `2^N - 3^(oddCount N x0) ≤ 6^(N - p)`. -/
theorem primitive_cycle_no_long_common_prefix {N x0 s t p : Nat}
    (hprim : IsPrimitiveCycle N x0)
    (hs : s < N) (ht : t < N) (hst : s ≠ t) (hp : p ≤ N)
    (hag : ∀ i < p, (rotL s (parityWord N x0)).getD i false =
                    (rotL t (parityWord N x0)).getD i false) :
    2 ^ N - 3 ^ oddCount N x0 < 3 ^ (N - p) ∧
    2 ^ N - 3 ^ oddCount N x0 ≤ 6 ^ (N - p) := by
  have hne := (primitive_cycle_distinct_rot hprim hs ht hst).1
  have hres := cycle_no_long_common_prefix_of_ne hprim.1 hprim.2.1 hprim.2.2.1 hne hp hag
  dsimp only at hres
  exact ⟨hres.2.2.2.1, hres.2.2.2.2⟩

/-- **Theorem G1.3c (Primitivity Necessity — Exact Equivalence with O1)**:
    Dropping primitivity (or `iterT s x0 ≠ iterT t x0`) from G1.3 produces a statement that is
    logically equivalent to the full Collatz no-nontrivial-cycle conjecture (O1), because any
    cycle `(L, x0)` doubled to `(2 * L, x0)` has identical rotations at `s = 0, t = L` (`p = 2 * L`). -/
theorem g13_without_primitivity_iff_no_nontrivial_cycle :
    (∀ (N x0 s t p : Nat), 1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
      s < N → t < N → s ≠ t → p ≤ N →
      (∀ i < p, (rotL s (parityWord N x0)).getD i false =
                (rotL t (parityWord N x0)).getD i false) →
      2 ^ N - 3 ^ oddCount N x0 ≤ 6 ^ (N - p)) ↔
    (∀ (N x0 : Nat), ¬ (1 ≤ N ∧ iterT N x0 = x0 ∧ ∀ j < N, 2 ≤ iterT j x0)) := by
  constructor
  · intro hg13 L x0 ⟨hL, hcyc, hmin⟩
    have h2L_pos : 1 ≤ 2 * L := by omega
    have h2L_cyc : iterT (2 * L) x0 = x0 := by
      rw [Nat.two_mul, iterT_add, hcyc, hcyc]
    have h2L_min : ∀ j < 2 * L, 2 ≤ iterT j x0 := by
      intro j hj
      by_cases hlt : j < L
      · exact hmin j hlt
      · have hshift : iterT j x0 = iterT (j - L) x0 := by
          have heq : j = L + (j - L) := by omega
          conv => lhs; rw [heq, iterT_add, hcyc]
        rw [hshift]
        exact hmin (j - L) (by omega)
    have hrot_eq : rotL 0 (parityWord (2 * L) x0) = rotL L (parityWord (2 * L) x0) := by
      rw [parityWord_cycle_rotL h2L_pos h2L_cyc 0, parityWord_cycle_rotL h2L_pos h2L_cyc L,
          iterT, hcyc]
    have hle1 := hg13 (2 * L) x0 0 L (2 * L) h2L_pos h2L_cyc h2L_min
      (by omega) (by omega) (by omega) (Nat.le_refl _) (fun i _ => by rw [hrot_eq])
    rw [Nat.sub_self] at hle1
    have hge5 := (nontrivial_cycle_denom_props h2L_pos h2L_cyc h2L_min).2.2.2.2.1
    omega
  · intro hno N x0 _ _ _ hN hcyc hmin
    exact False.elim (hno N x0 ⟨hN, hcyc, hmin⟩)

/-! ## Section 3 (G1.4 & Unconditional `N ≥ 10`, `p ≤ N - 7`) -/

/-! ### Purely Algebraic Odd-Step Product Bound & Unconditional `N ≥ 10` -/

private def orbitProd : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, n => n * orbitProd k (T n)

private theorem orbitProd_pos :
    ∀ (k n : Nat), (∀ j < k, 2 ≤ iterT j n) → 1 ≤ orbitProd k n
  | 0, _, _ => Nat.le_refl 1
  | k + 1, n, hmin => by
    have h0 : 2 ≤ n := hmin 0 (Nat.succ_pos k)
    have htl : 1 ≤ orbitProd k (T n) :=
      orbitProd_pos k (T n) (fun j hj => by
        have := hmin (j + 1) (by omega)
        simpa [iterT] using this)
    simp only [orbitProd]
    exact Nat.mul_pos (by omega) htl

private theorem orbitProd_succ_right (k n : Nat) :
    orbitProd (k + 1) n = orbitProd k n * iterT k n := by
  induction k generalizing n with
  | zero => simp [orbitProd, iterT]
  | succ k ih =>
    calc orbitProd (k + 2) n = n * orbitProd (k + 1) (T n) := rfl
      _ = n * (orbitProd k (T n) * iterT k (T n)) := by rw [ih (T n)]
      _ = (n * orbitProd k (T n)) * iterT k (T n) := (Nat.mul_assoc _ _ _).symm
      _ = orbitProd (k + 1) n * iterT (k + 1) n := rfl

private theorem orbitProd_cycle_shift {N x0 : Nat} (hcyc : iterT N x0 = x0) (hx0 : 1 ≤ x0) :
    orbitProd N (T x0) = orbitProd N x0 := by
  have h1 : x0 * orbitProd N (T x0) = orbitProd N x0 * x0 := by
    calc x0 * orbitProd N (T x0) = orbitProd (N + 1) x0 := rfl
      _ = orbitProd N x0 * iterT N x0 := orbitProd_succ_right N x0
      _ = orbitProd N x0 * x0 := by rw [hcyc]
  rw [Nat.mul_comm (orbitProd N x0) x0] at h1
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < x0) h1

private theorem odd_step_product_aux :
    ∀ (k n : Nat), (∀ j < k, 2 ≤ iterT j n) →
      2 ^ k * 3 ^ oddCount k n * orbitProd k (T n) ≤ 10 ^ oddCount k n * orbitProd k n
  | 0, _, _ => by simp [oddCount, orbitProd]
  | k + 1, n, hmin => by
    have h0 : 2 ≤ n := hmin 0 (Nat.succ_pos k)
    have hmin_tl : ∀ j < k, 2 ≤ iterT j (T n) := fun j hj => by
      have := hmin (j + 1) (by omega)
      simpa [iterT] using this
    have ih := odd_step_product_aux k (T n) hmin_tl
    have hodd_step : oddCount (k + 1) n = (if n % 2 = 1 then 1 else 0) + oddCount k (T n) := by
      have h1 := oddCount_add 1 k n
      rw [Nat.add_comm 1 k] at h1
      rw [h1]
      simp only [oddCount, parity, iterT]
      by_cases hp : n % 2 = 1
      · simp [hp]
      · have hp0 : n % 2 = 0 := by omega
        simp [hp0]
    have hprod_L : orbitProd (k + 1) (T n) = T n * orbitProd k (T (T n)) := rfl
    have hprod_R : orbitProd (k + 1) n = n * orbitProd k (T n) := rfl
    rw [hodd_step, hprod_L, hprod_R]
    by_cases hpar : n % 2 = 1
    · -- Odd step: n ≥ 3, so 2 * 3 * T n = 9 * n + 3 ≤ 10 * n
      have hT : 2 * T n = 3 * n + 1 := by unfold T; simp [hpar]; omega
      have hstep_le : 2 * 3 * T n ≤ 10 * n := by omega
      simp only [hpar, ↓reduceIte]
      rw [Nat.add_comm 1 (oddCount k (T n)), Nat.pow_succ 2 k, Nat.pow_succ 3 (oddCount k (T n)),
          Nat.pow_succ 10 (oddCount k (T n))]
      have hmul := Nat.mul_le_mul hstep_le ih
      have hL : (2 * 3 * T n) * (2 ^ k * 3 ^ oddCount k (T n) * orbitProd k (T (T n))) =
          2 ^ k * 2 * (3 ^ oddCount k (T n) * 3) * (T n * orbitProd k (T (T n))) := by ac_rfl
      have hR : (10 * n) * (10 ^ oddCount k (T n) * orbitProd k (T n)) =
          10 ^ oddCount k (T n) * 10 * (n * orbitProd k (T n)) := by ac_rfl
      rw [← hL, ← hR]
      exact hmul
    · -- Even step: 2 * T n = n
      have hT : 2 * T n = n := by
        unfold T
        have h0' : n % 2 = 0 := by omega
        simp only [h0', ↓reduceIte]
        omega
      simp only [hpar, ↓reduceIte, Nat.zero_add]
      rw [Nat.pow_succ 2 k]
      have hmul := Nat.mul_le_mul_left (2 * T n) ih
      have hL : 2 * T n * (2 ^ k * 3 ^ oddCount k (T n) * orbitProd k (T (T n))) =
          2 ^ k * 2 * 3 ^ oddCount k (T n) * (T n * orbitProd k (T (T n))) := by ac_rfl
      have hR : 2 * T n * (10 ^ oddCount k (T n) * orbitProd k (T n)) =
          10 ^ oddCount k (T n) * (n * orbitProd k (T n)) := by rw [hT]; ac_rfl
      rw [← hL, ← hR]
      exact hmul

/-- **Purely Algebraic Odd-Step Product Bound (Zero Orbit Checks)**:
    Every nontrivial positive Collatz cycle (`∀ j < N, 2 ≤ iterT j x0`) satisfies
    `2^N * 3^(oddCount N x0) ≤ 10^(oddCount N x0)`. -/
theorem cycle_odd_step_product_bound {N x0 : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0) :
    2 ^ N * 3 ^ oddCount N x0 ≤ 10 ^ oddCount N x0 := by
  have hx0 : 2 ≤ x0 := hmin 0 (by omega)
  have hprod := odd_step_product_aux N x0 hmin
  rw [orbitProd_cycle_shift hcyc (by omega)] at hprod
  have hpos : 0 < orbitProd N x0 := orbitProd_pos N x0 hmin
  by_cases hgt : 10 ^ oddCount N x0 < 2 ^ N * 3 ^ oddCount N x0
  · exfalso
    have hlt := Nat.mul_lt_mul_of_pos_right hgt hpos
    omega
  · omega

/-- **Unconditional Period Lower Bound `N ≥ 10` (Zero Barina / Rhin / Baker)**:
    Eliminates `N = 9` purely algebraically from `2^N * 3^r ≤ 10^r` (zero checking of `2^9` words),
    upgrading Round 1's `9 ≤ N` to `10 ≤ N`. -/
theorem nontrivial_cycle_N_ge_10 {N x0 : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0) :
    10 ≤ N ∧ 101 ≤ 2 ^ N - 3 ^ oddCount N x0 := by
  have h101 := nontrivial_cycle_denom_ge_101 hN hcyc hmin
  have hN9 : N ≠ 9 := by
    intro h9
    subst h9
    have hprops := nontrivial_cycle_denom_props (by decide) hcyc hmin
    dsimp only at hprops
    have h3lt2 := hprops.2.2.2.1
    have hprod := cycle_odd_step_product_bound (by decide) hcyc hmin
    have hr_le5 : oddCount 9 x0 ≤ 5 := by
      by_cases h6 : 6 ≤ oddCount 9 x0
      · have h729 : 729 ≤ 3 ^ oddCount 9 x0 :=
          Nat.le_trans (by decide : 729 ≤ 3 ^ 6) (Nat.pow_le_pow_right (by decide) h6)
        have h512 : 2 ^ 9 = 512 := by decide
        omega
      · omega
    generalize oddCount 9 x0 = r at hprod hr_le5
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hprod (by decide)
  exact ⟨by omega, h101.2⟩

/-! ### Unconditional Common-Prefix Gap `p ≤ N - 6` and Upgrade to `p ≤ N - 7` -/

/-- **Theorem G1.4a (Direct Unconditional Gap `p + 6 ≤ N` from `D ≥ 101`)**:
    Every primitive nontrivial positive Collatz cycle satisfies `p + 6 ≤ N` for every common
    prefix length `p` shared by two distinct rotations `s ≠ t < N`. -/
theorem primitive_cycle_common_prefix_le_sub_6 {N x0 s t p : Nat}
    (hprim : IsPrimitiveCycle N x0)
    (hs : s < N) (ht : t < N) (hst : s ≠ t) (hp : p ≤ N)
    (hag : ∀ i < p, (rotL s (parityWord N x0)).getD i false =
                    (rotL t (parityWord N x0)).getD i false) :
    p + 6 ≤ N := by
  have hD101 := (nontrivial_cycle_denom_ge_101 hprim.1 hprim.2.1 hprim.2.2.1).2
  have hne := (primitive_cycle_distinct_rot hprim hs ht hst).1
  have hres := cycle_no_long_common_prefix_of_ne hprim.1 hprim.2.1 hprim.2.2.1 hne hp hag
  dsimp only at hres
  rcases hres with ⟨hw1, hwm, hD_sharp, _, _⟩
  by_cases hlt6 : N - p ≤ 5
  · exfalso
    have hle65 : (2 ^ (N - p - ones ((rotL s (parityWord N x0)).drop p)) - 1) *
        (3 ^ ones ((rotL s (parityWord N x0)).drop p) -
         2 ^ ones ((rotL s (parityWord N x0)).drop p)) ≤ 65 := by
      generalize N - p = m at hwm hlt6 ⊢
      generalize ones ((rotL s (parityWord N x0)).drop p) = w at hw1 hwm ⊢
      have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm_cases with rfl | rfl | rfl | rfl
      · have : w = 1 := by omega
        subst this; decide
      · have : w = 1 ∨ w = 2 := by omega
        rcases this with rfl | rfl <;> decide
      · have : w = 1 ∨ w = 2 ∨ w = 3 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      · have : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
    omega
  · omega

private theorem pow_mod_per_small {a e m : Nat} (h1 : a ^ e % m = 1) (n : Nat) :
    a ^ n % m = a ^ (n % e) % m := by
  have hq : ∀ q : Nat, (a ^ e) ^ q % m = 1 % m := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.pow_succ, Nat.mul_mod, ih, h1, Nat.mul_one, Nat.mod_mod]
  have hdiv := Nat.div_add_mod n e
  conv => lhs; rw [← hdiv, Nat.pow_add, Nat.pow_mul]
  rw [Nat.mul_mod, hq (n / e), ← Nat.mul_mod, Nat.one_mul]

private theorem diff_sq_bound_175 {t s d : Nat}
    (hd : d ≤ 175) (hlt : 3 ^ (2 * s) < 2 ^ (2 * t))
    (heq : 2 ^ (2 * t) - 3 ^ (2 * s) = d) :
    t ≤ 4 := by
  have h2sq : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [Nat.two_mul, Nat.pow_add]
  have h3sq : 3 ^ (2 * s) = 3 ^ s * 3 ^ s := by rw [Nat.two_mul, Nat.pow_add]
  have h3lt2 : 3 ^ s < 2 ^ t := by
    by_cases hge : 2 ^ t ≤ 3 ^ s
    · exfalso; have := Nat.mul_le_mul hge hge; omega
    · omega
  have hfact : (2 ^ t - 3 ^ s) * (2 ^ t + 3 ^ s) = d := by
    rw [Nat.mul_add, Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
    have hle1 : 3 ^ s * 2 ^ t ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) (by omega)
    have hle2 : 3 ^ s * 3 ^ s ≤ 2 ^ t * 3 ^ s := Nat.mul_le_mul_right (3 ^ s) (by omega)
    have hcomm : 3 ^ s * 2 ^ t = 2 ^ t * 3 ^ s := Nat.mul_comm _ _
    omega
  have hdiff_pos : 1 ≤ 2 ^ t - 3 ^ s := by omega
  have hsum_le : 2 ^ t + 3 ^ s ≤ d := by
    calc 2 ^ t + 3 ^ s = 1 * (2 ^ t + 3 ^ s) := (Nat.one_mul _).symm
      _ ≤ (2 ^ t - 3 ^ s) * (2 ^ t + 3 ^ s) := Nat.mul_le_mul_right _ hdiff_pos
      _ = d := hfact
  by_cases ht5 : 5 ≤ t
  · exfalso
    by_cases ht7 : 7 ≤ t
    · have h2t_ge : 128 ≤ 2 ^ t :=
        Nat.le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) ht7)
      have h3s_le : 3 ^ s ≤ 47 := by omega
      have hprod : 81 * 128 ≤ (2 ^ t - 3 ^ s) * (2 ^ t + 3 ^ s) :=
        Nat.mul_le_mul (by omega) (Nat.le_trans h2t_ge (Nat.le_add_right _ _))
      omega
    · have ht56 : t = 5 ∨ t = 6 := by omega
      rcases ht56 with rfl | rfl
      · have h2_5 : 2 ^ 5 = 32 := by decide
        rw [h2_5] at h3lt2 hfact
        have hs_le : s ≤ 3 := by
          by_cases hs4 : 4 ≤ s
          · have := Nat.le_trans (by decide : 81 ≤ 3 ^ 4) (Nat.pow_le_pow_right (by decide) hs4)
            omega
          · omega
        have h3s_le : 3 ^ s ≤ 27 :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide) hs_le) (by decide : 3 ^ 3 ≤ 27)
        have hprod : 5 * 32 ≤ (32 - 3 ^ s) * (32 + 3 ^ s) :=
          Nat.mul_le_mul (by omega) (Nat.le_add_right 32 (3 ^ s))
        -- For s = 3: (32 - 27)*(32 + 27) = 295 > 175; for s ≤ 2: 3^s ≤ 9, (32 - 9)*32 = 736 > 175
        have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
        rcases hs_cases with rfl | rfl | rfl | rfl <;> omega
      · have h2_6 : 2 ^ 6 = 64 := by decide
        rw [h2_6] at h3lt2 hfact
        have hs_le : s ≤ 3 := by
          by_cases hs4 : 4 ≤ s
          · have := Nat.le_trans (by decide : 81 ≤ 3 ^ 4) (Nat.pow_le_pow_right (by decide) hs4)
            omega
          · omega
        have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
        rcases hs_cases with rfl | rfl | rfl | rfl <;> omega
  · omega

private theorem pow2_sub_pow3_ne_mod16_mod5 {N r d : Nat}
    (hN4 : 4 ≤ N) (hlt : 3 ^ r < 2 ^ N) (heq : 2 ^ N - 3 ^ r = d)
    (hbad : ∀ r0 < 4, (3 ^ r0 + d) % 16 = 0 → (3 ^ r0 + d) % 5 = 0) : False := by
  have hsum : 2 ^ N = 3 ^ r + d := by omega
  have h16_dvd : 16 ∣ 2 ^ N := by
    refine ⟨2 ^ (N - 4), ?_⟩
    have h16 : 16 = 2 ^ 4 := by decide
    rw [h16, ← Nat.pow_add]; congr 1; omega
  have hmod16 : (3 ^ r + d) % 16 = 0 := by rw [← hsum]; exact Nat.mod_eq_zero_of_dvd h16_dvd
  have h3_16 : 3 ^ 4 % 16 = 1 := by decide
  have h3_5 : 3 ^ 4 % 5 = 1 := by decide
  have hr16 : (3 ^ (r % 4) + d) % 16 = 0 := by
    rw [Nat.add_mod, ← pow_mod_per_small h3_16 r, ← Nat.add_mod]; exact hmod16
  have hr5 : (3 ^ (r % 4) + d) % 5 = 0 := hbad (r % 4) (Nat.mod_lt r (by decide)) hr16
  have h2N5 : 2 ^ N % 5 = 0 := by
    rw [hsum, Nat.add_mod, pow_mod_per_small h3_5 r, ← Nat.add_mod]; exact hr5
  have h2_5 : 2 ^ 4 % 5 = 1 := by decide
  rw [pow_mod_per_small h2_5 N] at h2N5
  have hlt4 : N % 4 < 4 := Nat.mod_lt N (by decide)
  have hc : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  rcases hc with h | h | h | h <;> rw [h] at h2N5 <;> simp at h2N5

/-- Elementary elimination of the 4 admissible length-6 defect denominators `{103, 133, 157, 175}`
    for all `N ≥ 9`. -/
theorem pow2_sub_pow3_ne_103_133_157_175 {N r : Nat}
    (hN9 : 9 ≤ N) (hr : 1 ≤ r) (hlt : 3 ^ r < 2 ^ N) :
    2 ^ N - 3 ^ r ≠ 103 ∧ 2 ^ N - 3 ^ r ≠ 133 ∧ 2 ^ N - 3 ^ r ≠ 157 ∧ 2 ^ N - 3 ^ r ≠ 175 := by
  have hdiff3 : ∀ d : Nat, d ≤ 175 → d % 8 = 7 → d % 3 = 1 → 2 ^ N - 3 ^ r = d → False := by
    intro d hd175 hd8 hd3 heq
    have hsum : 2 ^ N = 3 ^ r + d := by omega
    have h8_dvd : 8 ∣ 2 ^ N := ⟨2 ^ (N - 3), by
      have h8 : 8 = 2 ^ 3 := by decide
      rw [h8, ← Nat.pow_add]; congr 1; omega⟩
    have h3r_8 : 3 ^ r % 8 = 1 := by
      have h0 : (3 ^ r + d) % 8 = 0 := by rw [← hsum]; exact Nat.mod_eq_zero_of_dvd h8_dvd
      omega
    have hr_even : r % 2 = 0 := by
      have hper := pow_mod_per_small (by decide : 3 ^ 2 % 8 = 1) r
      rw [h3r_8] at hper
      have hlt2 := Nat.mod_lt r (by decide : 0 < 2)
      by_cases h1 : r % 2 = 1
      · rw [h1] at hper; simp at hper
      · omega
    have h3_dvd : 3 ∣ 3 ^ r := ⟨3 ^ (r - 1), by
      conv => lhs; rw [show r = (r - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
    have h2N_3 : 2 ^ N % 3 = 1 := by
      rw [hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd h3_dvd, Nat.zero_add, Nat.mod_mod, hd3]
    have hN_even : N % 2 = 0 := by
      have hper := pow_mod_per_small (by decide : 2 ^ 2 % 3 = 1) N
      rw [h2N_3] at hper
      have hlt2 := Nat.mod_lt N (by decide : 0 < 2)
      by_cases h1 : N % 2 = 1
      · rw [h1] at hper; simp at hper
      · omega
    have hr_eq : r = 2 * (r / 2) := by omega
    have hN_eq : N = 2 * (N / 2) := by omega
    rw [hr_eq, hN_eq] at hlt heq
    have ht4 := diff_sq_bound_175 hd175 hlt heq
    omega
  refine ⟨fun h => hdiff3 103 (by decide) (by decide) (by decide) h,
    fun h => ?_, fun h => ?_,
    fun h => hdiff3 175 (by decide) (by decide) (by decide) h⟩
  · exact pow2_sub_pow3_ne_mod16_mod5 (by omega) hlt h (fun r0 hr0 h16 => by
      have hc : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 ∨ r0 = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · exact absurd h16 (by decide)
      · exact absurd h16 (by decide)
      · exact absurd h16 (by decide)
      · decide)
  · exact pow2_sub_pow3_ne_mod16_mod5 (by omega) hlt h (fun r0 hr0 h16 => by
      have hc : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 ∨ r0 = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · exact absurd h16 (by decide)
      · decide
      · exact absurd h16 (by decide)
      · exact absurd h16 (by decide))

private def allWords6 : List (List Bool) :=
  let step := fun (ls : List (List Bool)) => ls.map (false :: ·) ++ ls.map (true :: ·)
  step (step (step (step (step (step [[]])))))

private theorem mem_allWords6 : ∀ w : List Bool, w.length = 6 → w ∈ allWords6 := by
  intro w hw
  have hstep : ∀ (ls : List (List Bool)) (b : Bool) (u : List Bool),
      u ∈ ls → (b :: u) ∈ (ls.map (false :: ·) ++ ls.map (true :: ·)) := by
    intro ls b u hu
    apply List.mem_append.mpr
    cases b with
    | false => left; exact List.mem_map.mpr ⟨u, hu, rfl⟩
    | true => right; exact List.mem_map.mpr ⟨u, hu, rfl⟩
  match w with
  | [b0, b1, b2, b3, b4, b5] =>
    unfold allWords6
    dsimp only
    exact hstep _ b0 _ (hstep _ b1 _ (hstep _ b2 _ (hstep _ b3 _ (hstep _ b4 _
      (hstep _ b5 [] (List.mem_cons_self [] []))))))
  | [] => simp only [List.length_nil] at hw; omega
  | [_] => simp only [List.length_cons, List.length_nil] at hw; omega
  | [_, _] => simp only [List.length_cons, List.length_nil] at hw; omega
  | [_, _, _] => simp only [List.length_cons, List.length_nil] at hw; omega
  | [_, _, _, _] => simp only [List.length_cons, List.length_nil] at hw; omega
  | [_, _, _, _, _] => simp only [List.length_cons, List.length_nil] at hw; omega
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at hw; omega

private def admissibleD6 : List Nat :=
  (List.range 111).filterMap fun k =>
    let d := 101 + k
    if (d % 8 == 5 || d % 8 == 7) && d % 3 != 0 &&
       d != 103 && d != 133 && d != 157 && d != 175 then some d else none

private def checkLen6NoOtherD : Bool :=
  allWords6.all fun U =>
    allWords6.all fun V =>
      if ones U == ones V && U != V then
        let diff := natAbsDiff (wordC U) (wordC V)
        admissibleD6.all fun d => diff % d != 0
      else true

private theorem checkLen6NoOtherD_true : checkLen6NoOtherD = true := by decide

/-- **Theorem G1.4b (Upgraded Unconditional Common-Prefix Gap `p + 7 ≤ N`)**:
    For EVERY primitive nontrivial positive Collatz cycle `(N, x0)` and ALL distinct `s, t < N`,
    any common prefix length `p` shared by `rotL s (parityWord N x0)` and `rotL t (parityWord N x0)`
    unconditionally satisfies `p + 7 ≤ N` (i.e., `p ≤ N - 7`), with zero Barina/Rhin/Baker. -/
theorem primitive_cycle_common_prefix_le_sub_7 {N x0 s t p : Nat}
    (hprim : IsPrimitiveCycle N x0)
    (hs : s < N) (ht : t < N) (hst : s ≠ t) (hp : p ≤ N)
    (hag : ∀ i < p, (rotL s (parityWord N x0)).getD i false =
                    (rotL t (parityWord N x0)).getD i false) :
    p + 7 ≤ N := by
  have hge6 := primitive_cycle_common_prefix_le_sub_6 hprim hs ht hst hp hag
  by_cases h6 : N - p = 6
  · exfalso
    have hD101 := nontrivial_cycle_denom_ge_101 hprim.1 hprim.2.1 hprim.2.2.1
    have hprops := nontrivial_cycle_denom_props hprim.1 hprim.2.1 hprim.2.2.1
    dsimp only at hprops
    have hne := (primitive_cycle_distinct_rot hprim hs ht hst).1
    have hrot_ne := (primitive_cycle_distinct_rot hprim hs ht hst).2
    let W := parityWord N x0
    let U := (rotL s W).drop p
    let V := (rotL t W).drop p
    let D := 2 ^ N - 3 ^ oddCount N x0
    have hUV_ne : U ≠ V := by
      intro hUV
      have hWlen := parityWord_length N x0
      have htake := take_eq_of_getD_agree (by rw [rotL_length, hWlen]; omega)
        (by rw [rotL_length, hWlen]; omega) hag
      have heq : rotL s W = rotL t W := by
        rw [← List.take_append_drop p (rotL s W), ← List.take_append_drop p (rotL t W), htake]
        exact congrArg ((rotL t W).take p ++ ·) hUV
      exact hrot_ne heq
    have hpref := cycle_common_prefix_dvd hprim.1 hprim.2.1 hprim.2.2.1 hp hag
    dsimp only at hpref
    rcases hpref with ⟨hUlen, hVlen, hones_UV, _, hD_dvd_diff, _, _⟩
    have hU6 : U.length = 6 := by rw [hUlen, h6]
    have hV6 : V.length = 6 := by rw [hVlen, h6]
    have hsharp := wordC_diff_sharp_bound (hU6.trans hV6.symm) hones_UV
    have hres_ne := cycle_no_long_common_prefix_of_ne hprim.1 hprim.2.1 hprim.2.2.1 hne hp hag
    dsimp only at hres_ne
    have hD_le_211 : D ≤ 211 := by
      have hD_le := hres_ne.2.2.1
      have hw1 := hres_ne.1
      have hwm := hres_ne.2.1
      rw [h6] at hD_le hwm
      have hle211 : (2 ^ (6 - ones U) - 1) * (3 ^ ones U - 2 ^ ones U) ≤ 211 := by
        generalize ones U = w at hw1 hwm ⊢
        have hc : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
      exact Nat.le_trans hD_le hle211
    have hne4 := pow2_sub_pow3_ne_103_133_157_175 hD101.1 hprops.2.1 hprops.2.2.2.1
    have hD_mod8 := hprops.2.2.2.2.2.1
    have hD_mod3 : D % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ D := Nat.dvd_of_mod_eq_zero h0
      have h1 : 3 ∣ 1 := by
        rw [← hprops.2.2.2.2.2.2.2.1]; exact Nat.dvd_gcd h3d (Nat.dvd_refl 3)
      exact absurd (Nat.eq_one_of_dvd_one h1) (by decide)
    have hD_mem : D ∈ admissibleD6 := by
      unfold admissibleD6
      apply List.mem_filterMap.mpr
      refine ⟨D - 101, List.mem_range.mpr (by omega), ?_⟩
      have hsum : 101 + (D - 101) = D := by omega
      rw [hsum]
      have h8b : (D % 8 == 5 || D % 8 == 7) = true := by
        rcases hD_mod8 with h | h <;> simp [h]
      have h3b : (D % 3 != 0) = true := by simp [hD_mod3]
      have hb1 : (D != 103) = true := by simp [hne4.1]
      have hb2 : (D != 133) = true := by simp [hne4.2.1]
      have hb3 : (D != 157) = true := by simp [hne4.2.2.1]
      have hb4 : (D != 175) = true := by simp [hne4.2.2.2]
      simp [h8b, h3b, hb1, hb2, hb3, hb4]
    have hU_mem : U ∈ allWords6 := mem_allWords6 U hU6
    have hV_mem : V ∈ allWords6 := mem_allWords6 V hV6
    have hchk := checkLen6NoOtherD_true
    unfold checkLen6NoOtherD at hchk
    have h1 := (List.all_eq_true.mp hchk) U hU_mem
    have h2 := (List.all_eq_true.mp h1) V hV_mem
    have hcond : (ones U == ones V && U != V) = true := by
      simp [hones_UV, hUV_ne]
    simp only [hcond, ↓reduceIte] at h2
    have h3 := (List.all_eq_true.mp h2) D hD_mem
    have hmod0 : natAbsDiff (wordC U) (wordC V) % D = 0 := Nat.mod_eq_zero_of_dvd hD_dvd_diff
    simp [hmod0] at h3
  · omega

/-- **Refutation of the Naive Exponential Lower Bound `D ≥ 2^(N - 2)`**:
    Explicitly verifies that `2^N - 3^r ≥ 2^(N - 2)` is FALSE even for `N ≥ 20` (witnessed by
    `(N, r) = (27, 17)`, where `2^27 - 3^17 = 5,077,565 < 33,554,432 = 2^25`), explaining why
    deriving a linear prefix bound `p ≤ (1 - c) * N` from G1.3 requires an effective irrationality
    measure for `log_2 3` (Baker/Rhin). -/
theorem pow2_sub_pow3_lt_pow2_sub2_counterexample :
    ∃ N r : Nat, 20 ≤ N ∧ 1 ≤ r ∧ 3 ^ r < 2 ^ N ∧ 2 ^ N - 3 ^ r < 2 ^ (N - 2) := by
  refine ⟨27, 17, by decide, by decide, ?_, ?_⟩
  · have h3_17 : 3 ^ 17 = 3 ^ 8 * 3 ^ 8 * 3 := by
      have h1 : 3 ^ 17 = 3 ^ 16 * 3 := by rfl
      have h2 : 3 ^ 16 = 3 ^ 8 * 3 ^ 8 := by rw [← Nat.pow_add]
      rw [h1, h2]
    have h2_27 : 2 ^ 27 = 2 ^ 13 * 2 ^ 14 := by rw [← Nat.pow_add]
    rw [h3_17, h2_27]; decide
  · have h3_17 : 3 ^ 17 = 3 ^ 8 * 3 ^ 8 * 3 := by
      have h1 : 3 ^ 17 = 3 ^ 16 * 3 := by rfl
      have h2 : 3 ^ 16 = 3 ^ 8 * 3 ^ 8 := by rw [← Nat.pow_add]
      rw [h1, h2]
    have h2_27 : 2 ^ 27 = 2 ^ 13 * 2 ^ 14 := by rw [← Nat.pow_add]
    have h2_25 : 2 ^ (27 - 2) = 2 ^ 12 * 2 ^ 13 := by rw [← Nat.pow_add]
    rw [h3_17, h2_27, h2_25]; decide

/-- **Unified Special Case 1 (Knight `p = N - 2` Recovered Directly from G1.4b)**:
    For every primitive Christoffel word `dStar N r` (`1 ≤ r < N`, `gcd N r = 1`),
    `christoffel_swap_pair` gives two distinct rotations sharing a prefix of length `p = N - 2`,
    which immediately contradicts `p + 7 ≤ N` (and even `D ≤ 1 < 5`). -/
theorem knight_from_common_prefix {N x0 r s : Nat}
    (hprim : IsPrimitiveCycle N x0) (hr1 : 1 ≤ r) (hrN : r < N) (hcop : Nat.gcd N r = 1) :
    parityWord N x0 ≠ rotL s (dStar N r) := by
  intro hpw
  obtain ⟨P, s₁, s₂, hs1, hs2⟩ := christoffel_swap_pair hr1 hrN hcop
  -- Unrotate parityWord N x0 = rotL s (dStar N r) by shifting x0
  have hWlen : (dStar N r).length = N := dStar_length N r
  let s' := (N - s % N) % N
  let x1 := iterT s' x0
  have hcyc1 : iterT N x1 = x1 := iterT_cycle_shift hprim.2.1 s'
  have hmin1 : ∀ j < N, 2 ≤ iterT j x1 := by
    intro j _
    have hsh : iterT j x1 = iterT ((s' + j) % N) x0 := by
      dsimp [x1]; rw [← iterT_add]
      have hdiv := Nat.div_add_mod (s' + j) N
      have hq : ∀ q, iterT (N * q) x0 = x0 := by
        intro q; induction q with
        | zero => simp [iterT]
        | succ q ih => rw [Nat.mul_succ, iterT_add, ih, hprim.2.1]
      conv => lhs; rw [← hdiv, iterT_add, hq ((s' + j) / N)]
    rw [hsh]; exact hprim.2.2.1 _ (Nat.mod_lt _ (by omega))
  have hpw1 : parityWord N x1 = dStar N r := by
    dsimp [x1]
    rw [← parityWord_cycle_rotL hprim.1 hprim.2.1 s', hpw, rotL_add]
    have hsum : (s + s') % (dStar N r).length = 0 := by
      rw [hWlen]; dsimp [s']
      have hlt : s % N < N := Nat.mod_lt s (by omega)
      by_cases h0 : s % N = 0
      · rw [Nat.add_mod, h0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.zero_mod]
      · rw [Nat.add_mod, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : N - s % N < N),
            show s % N + (N - s % N) = N by omega, Nat.mod_self]
    rw [← rotL_mod, hsum, rotL_zero]
  have hPlen : P.length = N - 2 := by
    have h1 := congrArg List.length hs1
    rw [rotL_length, hWlen, List.length_append] at h1
    simp only [List.length_cons, List.length_nil] at h1
    omega
  have hrot_ne : rotL s₁ (dStar N r) ≠ rotL s₂ (dStar N r) := by
    rw [hs1, hs2]
    intro heq
    have htail : [true, false] = [false, true] := by
      have hdrop := congrArg (List.drop P.length) heq
      rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _),
          List.nil_append, List.drop_append_of_le_length (Nat.le_refl _),
          List.drop_of_length_le (Nat.le_refl _), List.nil_append] at hdrop
      exact hdrop
    exact absurd htail (by decide)
  have hiter_ne : iterT s₁ x1 ≠ iterT s₂ x1 := fun h =>
    hrot_ne (by rw [← hpw1]; exact (cycle_rotL_eq_iff_iterT_eq hprim.1 hcyc1 hmin1).mpr h)
  have hag : ∀ i < N - 2, (rotL s₁ (parityWord N x1)).getD i false =
      (rotL s₂ (parityWord N x1)).getD i false := by
    intro i hi
    rw [hpw1, hs1, hs2]
    have hlt1 : i < (P ++ [true, false]).length := by rw [List.length_append, hPlen]; omega
    have hlt2 : i < (P ++ [false, true]).length := by rw [List.length_append, hPlen]; omega
    rw [getD_eq_getElem_of_lt _ i hlt1, getD_eq_getElem_of_lt _ i hlt2,
        List.getElem_append_left (by omega : i < P.length),
        List.getElem_append_left (by omega : i < P.length)]
  have hbound := cycle_no_long_common_prefix_of_ne hprim.1 hcyc1 hmin1 hiter_ne (by omega : N - 2 ≤ N) hag
  dsimp only at hbound
  have hN2 : N - (N - 2) = 2 := by omega
  have hw1 : ones ((rotL s₁ (parityWord N x1)).drop (N - 2)) = 1 := by
    rw [hpw1, hs1, ← hPlen, List.drop_append_of_le_length (Nat.le_refl _),
        List.drop_of_length_le (Nat.le_refl _), List.nil_append]; decide
  have hDle1 := hbound.2.2.1
  rw [hN2, hw1] at hDle1
  have hD5 := (nontrivial_cycle_denom_props hprim.1 hcyc1 hmin1).2.2.2.2.1
  omega

/-- **Unified Special Case 2 (Round 1 Part B `p = |Q|, m = |u| + |v|` as Direct G1.2 Corollary)**:
    When `W = applyMorph u v (dStar n m)`, `christoffel_swap_pair` produces two rotations sharing
    prefix `Q = applyMorph u v P` of length `p = N - (|u| + |v|)` with suffixes `U = u ++ v` and
    `V = v ++ u`, so `cycle_common_prefix_dvd` directly recovers `(D : Int) ∣ commutatorGamma u v`. -/
theorem morphic_from_common_prefix {N x0 n m : Nat} {u v : List Bool}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1)
    (hpw : parityWord N x0 = applyMorph u v (dStar n m)) :
    ((2 ^ N - 3 ^ oddCount N x0 : Nat) : Int) ∣ commutatorGamma u v := by
  obtain ⟨P, s₁, s₂, hs1, hs2⟩ := christoffel_swap_pair hm hmn hcop
  obtain ⟨t₁, ht1⟩ := applyMorph_rotL_exists u v s₁ (dStar n m)
  obtain ⟨t₂, ht2⟩ := applyMorph_rotL_exists u v s₂ (dStar n m)
  rw [hs1, applyMorph_append] at ht1
  rw [hs2, applyMorph_append] at ht2
  let Q := applyMorph u v P
  have htf : applyMorph u v [true, false] = u ++ v := by simp [applyMorph]
  have hft : applyMorph u v [false, true] = v ++ u := by simp [applyMorph]
  rw [htf] at ht1; rw [hft] at ht2
  have hQle : Q.length ≤ N := by
    have h1 := congrArg List.length ht1
    rw [rotL_length, ← hpw, parityWord_length, List.length_append] at h1
    dsimp only [Q]
    omega
  have hag : ∀ i < Q.length, (rotL t₁ (parityWord N x0)).getD i false =
      (rotL t₂ (parityWord N x0)).getD i false := by
    intro i hi
    rw [hpw, ht1, ht2]
    have hlt1 : i < (Q ++ (u ++ v)).length := by rw [List.length_append]; omega
    have hlt2 : i < (Q ++ (v ++ u)).length := by rw [List.length_append]; omega
    rw [getD_eq_getElem_of_lt _ i hlt1, getD_eq_getElem_of_lt _ i hlt2,
        List.getElem_append_left hi, List.getElem_append_left hi]
  have hdvd := (cycle_common_prefix_dvd hN hcyc hmin hQle hag).2.2.2.1
  have hdrop1 : (rotL t₁ (parityWord N x0)).drop Q.length = u ++ v := by
    rw [hpw, ht1, List.drop_append_of_le_length (Nat.le_refl _),
        List.drop_of_length_le (Nat.le_refl _), List.nil_append]
  have hdrop2 : (rotL t₂ (parityWord N x0)).drop Q.length = v ++ u := by
    rw [hpw, ht2, List.drop_append_of_le_length (Nat.le_refl _),
        List.drop_of_length_le (Nat.le_refl _), List.nil_append]
  rw [hdrop1, hdrop2] at hdvd
  exact hdvd

/-! ## Section 4 (G1.5): Exact Counting Upper Bound & Exponential Thinness of `C(N, p)` -/

/-! ### Constructive Word Spaces, Fixed-Weight Pascal Generator & Injection Counting -/

/-- All `2^N` binary words of length `N`. -/
def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | N + 1 => (allWords N).map (false :: ·) ++ (allWords N).map (true :: ·)

/-- Constructive duplicate-free list predicate. -/
private def ListNodupP {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (x ∉ xs) ∧ ListNodupP xs

private theorem listNodupP_append {α : Type} {l₁ l₂ : List α}
    (h1 : ListNodupP l₁) (h2 : ListNodupP l₂) (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) :
    ListNodupP (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact h2
  | cons a tl ih =>
    refine ⟨?_, ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with htl | hl2
    · exact h1.1 htl
    · exact hdisj a (List.mem_cons_self a tl) hl2

private theorem listNodupP_map_inj {α β : Type} {f : α → β}
    (hinj : ∀ x y, f x = f y → x = y) {l : List α} (h : ListNodupP l) :
    ListNodupP (l.map f) := by
  induction l with
  | nil => trivial
  | cons a tl ih =>
    refine ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    have hab := hinj b a hfab
    subst hab
    exact h.1 hb

private theorem listNodupP_filter {α : Type} (p : α → Bool) :
    ∀ l : List α, ListNodupP l → ListNodupP (l.filter p)
  | [], _ => trivial
  | x :: xs, hnd => by
    simp only [List.filter_cons]
    cases p x
    · exact listNodupP_filter p xs hnd.2
    · refine ⟨?_, listNodupP_filter p xs hnd.2⟩
      intro hmem
      exact hnd.1 (List.mem_filter.mp hmem).1

private theorem list_flatten_len_const {α : Type} (m : Nat) :
    ∀ ls : List (List α), (∀ l ∈ ls, l.length = m) → ls.flatten.length = ls.length * m
  | [], _ => by simp
  | l :: ls, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      h l (List.mem_cons_self _ _),
      list_flatten_len_const m ls (fun x hx => h x (List.mem_cons_of_mem _ hx)), Nat.succ_mul]
    omega

private theorem allWords_props (N : Nat) :
    (allWords N).length = 2 ^ N ∧ ListNodupP (allWords N) ∧
    (∀ w : List Bool, w ∈ allWords N ↔ w.length = N) := by
  induction N with
  | zero =>
    refine ⟨rfl, ⟨(fun h => nomatch h), trivial⟩, ?_⟩
    intro w
    constructor
    · intro hw
      cases hw with
      | head => rfl
      | tail _ h => exact nomatch h
    · intro hw
      cases w with
      | nil => exact List.mem_cons_self _ _
      | cons _ _ => cases hw
  | succ N ih =>
    rcases ih with ⟨hlen, hnd, hmem⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [allWords, List.length_append, List.length_map, hlen, Nat.pow_succ, Nat.mul_two]
    · apply listNodupP_append
      · exact listNodupP_map_inj (fun _ _ h => (List.cons.inj h).2) hnd
      · exact listNodupP_map_inj (fun _ _ h => (List.cons.inj h).2) hnd
      · intro x hx1 hx2
        rcases List.mem_map.mp hx1 with ⟨u, _, rfl⟩
        rcases List.mem_map.mp hx2 with ⟨v, _, hv⟩
        exact Bool.noConfusion (List.cons.inj hv).1
    · intro w
      constructor
      · intro hw
        rcases List.mem_append.mp hw with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨u, hu, rfl⟩
          simp only [List.length_cons, (hmem u).mp hu]
        · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
          simp only [List.length_cons, (hmem u).mp hu]
      · intro hw
        cases w with
        | nil => cases hw
        | cons b u =>
          have hu : u.length = N := by simp only [List.length_cons] at hw; omega
          have hum : u ∈ allWords N := (hmem u).mpr hu
          apply List.mem_append.mpr
          cases b with
          | false => left; exact List.mem_map.mpr ⟨u, hum, rfl⟩
          | true => right; exact List.mem_map.mpr ⟨u, hum, rfl⟩

/-- Constructive single-occurrence erasure for Pigeonhole / injection counting. -/
private def eraseOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseOne a xs

private theorem eraseOne_length {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, a ∈ l → (eraseOne a l).length + 1 = l.length
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [eraseOne]
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte, List.length_cons]
    · simp only [hxa, ↓reduceIte, List.length_cons]
      have hmem : a ∈ xs := by
        cases h with
        | head => exact False.elim (hxa rfl)
        | tail _ hxs => exact hxs
      have ih := eraseOne_length a xs hmem
      omega

private theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {a y : α} (hne : y ≠ a) :
    ∀ l : List α, y ∈ l → y ∈ eraseOne a l
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [eraseOne]
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte]
      cases h with
      | head => exact False.elim (hne hxa)
      | tail _ hxs => exact hxs
    · simp only [hxa, ↓reduceIte]
      cases h with
      | head => exact List.mem_cons_self _ _
      | tail _ hxs => exact List.mem_cons_of_mem _ (mem_eraseOne_of_ne hne xs hxs)

private theorem list_length_le_of_inj {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (L : List α) (M : List β), ListNodupP L →
      (∀ x ∈ L, f x ∈ M) →
      (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) →
      L.length ≤ M.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: rest, M, hnd, hmap, hinj => by
    have hfa : f a ∈ M := hmap a (List.mem_cons_self _ _)
    have hM' := eraseOne_length (f a) M hfa
    have hrest : rest.length ≤ (eraseOne (f a) M).length := by
      apply list_length_le_of_inj f rest (eraseOne (f a) M) hnd.2
      · intro x hx
        have hne : f x ≠ f a := fun heq =>
          hnd.1 (by
            have hxa := hinj x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self _ _) heq
            rwa [← hxa])
        exact mem_eraseOne_of_ne hne M (hmap x (List.mem_cons_of_mem _ hx))
      · intro x hx y hy hxy
        exact hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy
    simp only [List.length_cons]
    omega

/-- Constructive Pigeonhole witness: if `M.length < L.length` and `ListNodupP L`,
    there exists `x ∈ L` with `x ∉ M` (zero `Classical.choice`). -/
private theorem exists_mem_not_mem_of_length_lt {α : Type} [DecidableEq α] :
    ∀ (L M : List α), ListNodupP L → M.length < L.length → ∃ x : α, x ∈ L ∧ x ∉ M
  | [], _, _, hlt => by simp only [List.length_nil] at hlt; omega
  | a :: rest, M, hnd, hlt => by
    by_cases haM : a ∈ M
    · have hM' := eraseOne_length a M haM
      have hlt' : (eraseOne a M).length < rest.length := by
        simp only [List.length_cons] at hlt; omega
      obtain ⟨x, hx_rest, hx_not⟩ :=
        exists_mem_not_mem_of_length_lt rest (eraseOne a M) hnd.2 hlt'
      have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx_rest)
      refine ⟨x, List.mem_cons_of_mem _ hx_rest, ?_⟩
      intro hxM
      exact hx_not (mem_eraseOne_of_ne hxa M hxM)
    · exact ⟨a, List.mem_cons_self _ _, haM⟩

/-! ### Common-Prefix Predicates, Target Space `C(N, p)`, and Orbit-Acyclicity Injection -/

/-- Decidable check that `u` and `v` agree on their first `p` positions (defaulting to `false`). -/
def agreePrefix (p : Nat) (u v : List Bool) : Bool :=
  (List.range p).all (fun i => u.getD i false == v.getD i false)

theorem agreePrefix_iff (p : Nat) (u v : List Bool) :
    agreePrefix p u v = true ↔ ∀ i < p, u.getD i false = v.getD i false := by
  unfold agreePrefix
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have hb := h i (List.mem_range.mpr hi)
    simpa using hb
  · intro h i hi
    have hip := List.mem_range.mp hi
    rw [h i hip]
    simp

/-- Decidable predicate: `W` has two distinct cyclic rotations `s < t < N` sharing a prefix of length `p`. -/
def hasDistinctRotPrefix (N p : Nat) (W : List Bool) : Bool :=
  (List.range N).any fun s =>
    (List.range N).any fun t =>
      decide (s < t) && decide (rotL s W ≠ rotL t W) && agreePrefix p (rotL s W) (rotL t W)

/-- All length-`N` binary words having two distinct rotations sharing a length-`p` prefix. -/
def commonPrefixWords (N p : Nat) : List (List Bool) :=
  (allWords N).filter (hasDistinctRotPrefix N p)

/-- All critical-side length-`N` words `3^(ones W) < 2^N`. -/
def criticalWords (N : Nat) : List (List Bool) :=
  (allWords N).filter (fun W => decide (3 ^ ones W < 2 ^ N))

/-- The G1.5 target class `C(N, p) = {W : |W| = N, 3^(ones W) < 2^N, ∃ s < t < N, rotL s W ≠ rotL t W ∧ agreePrefix p}`. -/
def criticalCommonPrefixWords (N p : Nat) : List (List Bool) :=
  (criticalWords N).filter (hasDistinctRotPrefix N p)

/-- Tight critical-band words `3^(ones W) < 2^N ∧ N < 2 * ones W`. -/
def criticalBandWords (N : Nat) : List (List Bool) :=
  (allWords N).filter (fun W => decide (3 ^ ones W < 2 ^ N) && decide (N < 2 * ones W))

/-- All pairs `(s, t)` with `s < t < N` (exact cardinality `N * (N - 1) / 2`). -/
def allPairsLt : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => allPairsLt n ++ (List.range n).map (fun s => (s, n))

private theorem allPairsLt_length (N : Nat) : (allPairsLt N).length = N * (N - 1) / 2 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [allPairsLt, List.length_append, List.length_map, List.length_range, ih]
    cases n with
    | zero => rfl
    | succ m =>
      have heq : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
        rw [Nat.add_mul (m + 1) 1 (m + 1), Nat.one_mul, Nat.mul_add (m + 1) m 1, Nat.mul_one]
        omega
      have hsum : (m + 1 + 1 - 1) = m + 1 := by omega
      have hsub : (m + 1 - 1) = m := by omega
      rw [hsum, hsub, heq, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem mem_allPairsLt_iff (N : Nat) (s t : Nat) :
    (s, t) ∈ allPairsLt N ↔ s < t ∧ t < N := by
  induction N with
  | zero =>
    constructor
    · intro h; exact nomatch h
    · intro ⟨_, htn⟩; omega
  | succ n ih =>
    simp only [allPairsLt, List.mem_append, List.mem_map, List.mem_range, ih]
    constructor
    · intro h
      rcases h with ⟨hst, htn⟩ | ⟨s', hs', heq⟩
      · exact ⟨hst, by omega⟩
      · have hs_eq : s' = s := (Prod.mk.inj heq).1
        have ht_eq : n = t := (Prod.mk.inj heq).2
        exact ⟨by omega, by omega⟩
    · intro ⟨hst, htn⟩
      by_cases hteq : t = n
      · right; exact ⟨s, by omega, by rw [hteq]⟩
      · left; exact ⟨hst, by omega⟩

/-- Constructively extract the first valid witness pair `(s, t)` from `allPairsLt N`. -/
private def findWitnessInList (p : Nat) (W : List Bool) : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | (s, t) :: rest =>
    if decide (rotL s W ≠ rotL t W) && agreePrefix p (rotL s W) (rotL t W) then (s, t)
    else findWitnessInList p W rest

private theorem findWitnessInList_spec (p : Nat) (W : List Bool) :
    ∀ ls : List (Nat × Nat),
      (∃ s t, (s, t) ∈ ls ∧ rotL s W ≠ rotL t W ∧ agreePrefix p (rotL s W) (rotL t W) = true) →
      let st := findWitnessInList p W ls
      st ∈ ls ∧ rotL st.1 W ≠ rotL st.2 W ∧ agreePrefix p (rotL st.1 W) (rotL st.2 W) = true
  | [], ⟨_, _, hmem, _, _⟩ => nomatch hmem
  | (s, t) :: rest, hex => by
    simp only [findWitnessInList]
    by_cases hok : (decide (rotL s W ≠ rotL t W) && agreePrefix p (rotL s W) (rotL t W)) = true
    · simp only [hok, ↓reduceIte]
      rcases Bool.and_eq_true_iff.mp hok with ⟨hne, hag⟩
      exact ⟨List.mem_cons_self _ _, of_decide_eq_true hne, hag⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]
      have hex' : ∃ s' t', (s', t') ∈ rest ∧
          rotL s' W ≠ rotL t' W ∧ agreePrefix p (rotL s' W) (rotL t' W) = true := by
        rcases hex with ⟨s', t', hmem, hne', hag'⟩
        cases hmem with
        | head =>
          have htrue : (decide (rotL s W ≠ rotL t W) && agreePrefix p (rotL s W) (rotL t W)) = true := by
            simp [hne', hag']
          exact False.elim (hok htrue)
        | tail _ hrest => exact ⟨s', t', hrest, hne', hag'⟩
      have hrec := findWitnessInList_spec p W rest hex'
      exact ⟨List.mem_cons_of_mem _ hrec.1, hrec.2.1, hrec.2.2⟩

private theorem hasDistinctRotPrefix_iff {N p : Nat} {W : List Bool} :
    hasDistinctRotPrefix N p W = true ↔
      ∃ s t : Nat, s < t ∧ t < N ∧ rotL s W ≠ rotL t W ∧
        ∀ i < p, (rotL s W).getD i false = (rotL t W).getD i false := by
  unfold hasDistinctRotPrefix
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, agreePrefix_iff]
  constructor
  · rintro ⟨s, _, t, ht, ⟨⟨hst, hne⟩, hag⟩⟩
    exact ⟨s, t, hst, ht, hne, hag⟩
  · rintro ⟨s, t, hst, ht, hne, hag⟩
    exact ⟨s, by omega, t, ht, ⟨⟨hst, hne⟩, hag⟩⟩

/-! ### Orbit-Acyclicity & Suffix-Determination Theorem -/

private theorem gcd_div_coprime {d N : Nat} (hd : 1 ≤ d) :
    let g := Nat.gcd d N
    1 ≤ g ∧ g * (d / g) = d ∧ g * (N / g) = N ∧ Nat.gcd (d / g) (N / g) = 1 := by
  intro g
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left N (by omega)
  have hgd : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d N)
  have hgN : g * (N / g) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right d N)
  have hcop : Nat.gcd (d / g) (N / g) = 1 := by
    let h := Nat.gcd (d / g) (N / g)
    have hh1 : h ∣ d / g := Nat.gcd_dvd_left _ _
    have hh2 : h ∣ N / g := Nat.gcd_dvd_right _ _
    have hgh1 : g * h ∣ d := by
      rcases hh1 with ⟨q, hq⟩; refine ⟨q, ?_⟩; rw [Nat.mul_assoc, ← hq, hgd]
    have hgh2 : g * h ∣ N := by
      rcases hh2 with ⟨q, hq⟩; refine ⟨q, ?_⟩; rw [Nat.mul_assoc, ← hq, hgN]
    have hgh_g : g * h ∣ g := Nat.dvd_gcd hgh1 hgh2
    rcases hgh_g with ⟨q, hq⟩
    have hhq : h * q = 1 := by
      have h1 : g * (h * q) = g * 1 := by rw [← Nat.mul_assoc, ← hq, Nat.mul_one]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) h1
    have hh_dvd : h ∣ 1 := ⟨q, hhq.symm⟩
    exact Nat.eq_one_of_dvd_one hh_dvd
  exact ⟨hg_pos, hgd, hgN, hcop⟩

/-- **Orbit-Periodicity Threshold (`p ≥ N - gcd(d, N)`)**:
    If `Y` has length `N`, `1 ≤ d < N`, `N - gcd(d, N) ≤ p`, and `Y` agrees with `rotL d Y` on
    the first `p` positions, then `rotL d Y = Y` globally. -/
theorem shift_periodic_of_common_prefix_ge_sub_gcd {Y : List Bool} {N d p : Nat}
    (hYlen : Y.length = N) (hd1 : 1 ≤ d) (hdN : d < N)
    (hp : N - Nat.gcd d N ≤ p)
    (hag : ∀ i < p, Y.getD i false = (rotL d Y).getD i false) :
    rotL d Y = Y := by
  have hN1 : 1 ≤ N := by omega
  have hgd := gcd_div_coprime (N := N) hd1
  dsimp only at hgd
  let g := Nat.gcd d N
  let d' := d / g
  let n' := N / g
  rcases hgd with ⟨hg_pos, hgd_eq, hgN_eq, hcop⟩
  change 1 ≤ g at hg_pos
  change g * d' = d at hgd_eq
  change g * n' = N at hgN_eq
  change Nat.gcd d' n' = 1 at hcop
  have hn'_ge2 : 2 ≤ n' := by
    have hg_le_d : g ≤ d := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d N)
    have h1 : g * 1 < g * n' := by rw [Nat.mul_one, hgN_eq]; omega
    by_cases hlt2 : n' ≤ 1
    · exfalso; have := Nat.mul_le_mul_left g hlt2; omega
    · omega
  have hstep_get : ∀ (j : Nat) (hj : j < N), j < p →
      Y[j]'(by omega) = Y[(j + d) % N]'(by rw [hYlen]; exact Nat.mod_lt _ (by omega)) := by
    intro j hj hjp
    have hrot_len : (rotL d Y).length = N := by rw [rotL_length, hYlen]
    have h0 := hag j hjp
    rw [getD_eq_getElem_of_lt Y j (by omega), getD_eq_getElem_of_lt (rotL d Y) j (by omega),
        getElem_rotL] at h0
    simpa [hYlen] using h0
  apply List.ext_getElem
  · rw [rotL_length]
  · intro k hk1 hk2
    have hkN : k < N := by rw [hYlen] at hk2; exact hk2
    rw [getElem_rotL]
    simp only [hYlen]
    by_cases hkp : k < p
    · exact (hstep_get k hkN hkp).symm
    · -- k ≥ p ≥ N - g, so every other element x < N in the same residue class mod g satisfies x < p
      have hge_Ng : N - g ≤ k := by omega
      have hmod_g_lt : ∀ x : Nat, x < N → x % g = k % g → x ≠ k → x < p := by
        intro x hxN hxg hxk
        have hdiv_x := Nat.div_add_mod x g
        have hdiv_k := Nat.div_add_mod k g
        have hkg_eq : k / g = n' - 1 := by
          have h1 : g * (n' - 1) = N - g := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, hgN_eq]
          have hlt_k : k % g < g := Nat.mod_lt k (by omega)
          have hlo : g * (n' - 1) ≤ g * (k / g) + k % g := by omega
          have hhi : g * (k / g) + k % g < g * n' := by omega
          have hge1 : n' - 1 ≤ k / g := by
            by_cases hlt : k / g < n' - 1
            · exfalso
              have hle2 : k / g + 1 ≤ n' - 1 := by omega
              have hmul := Nat.mul_le_mul_left g hle2
              rw [Nat.mul_add, Nat.mul_one] at hmul
              omega
            · omega
          have hle1 : k / g ≤ n' - 1 := by
            by_cases hgt : n' ≤ k / g
            · exfalso; have := Nat.mul_le_mul_left g hgt; omega
            · omega
          omega
        have hxg_lt : x / g < n' - 1 := by
          have hle1 : x / g ≤ n' - 1 := by
            by_cases hgt : n' ≤ x / g
            · exfalso; have := Nat.mul_le_mul_left g hgt; omega
            · omega
          by_cases heq : x / g = n' - 1
          · exfalso; rw [heq, ← hkg_eq, hxg] at hdiv_x; omega
          · omega
        have hlt_x : x % g < g := Nat.mod_lt x (by omega)
        have hmul : g * (x / g + 1) ≤ g * (n' - 1) := Nat.mul_le_mul_left g (by omega)
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_sub_left_distrib, Nat.mul_one, hgN_eq] at hmul
        omega
      -- Walk m = 0, ..., n' - 1 along x(m) = (k + (m + 1) * d) % N
      have hwalk : ∀ m : Nat, m ≤ n' - 1 →
          Y[(k + d) % N]'(by rw [hYlen]; exact Nat.mod_lt _ (by omega)) =
          Y[(k + (m + 1) * d) % N]'(by rw [hYlen]; exact Nat.mod_lt _ (by omega)) := by
        intro m
        induction m with
        | zero => intro _; simp [Nat.one_mul]
        | succ m ih =>
          intro hm
          have hih := ih (by omega)
          let xm := (k + (m + 1) * d) % N
          have hxm_lt : xm < N := Nat.mod_lt _ (by omega)
          have hxm_ne : xm ≠ k := by
            intro heq
            have hmod_eq : (k + (m + 1) * d) % N = k % N := by
              rw [Nat.mod_eq_of_lt hkN]; exact heq
            have hN_dvd : N ∣ (m + 1) * d := by
              have hadd := Nat.add_mod k ((m + 1) * d) N
              rw [hmod_eq] at hadd
              have hlt1 : ((m + 1) * d) % N < N := Nat.mod_lt _ (by omega)
              have hmod0 : ((m + 1) * d) % N = 0 := by
                by_cases hsum : k % N + ((m + 1) * d) % N < N
                · rw [Nat.mod_eq_of_lt hsum] at hadd; omega
                · have hwrap : (k % N + ((m + 1) * d) % N) % N =
                      k % N + ((m + 1) * d) % N - N := by
                    have heq' : k % N + ((m + 1) * d) % N =
                        (k % N + ((m + 1) * d) % N - N) + N := by omega
                    conv => lhs; rw [heq']
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hwrap] at hadd; omega
              exact Nat.dvd_of_mod_eq_zero hmod0
            have hn'_dvd : n' ∣ (m + 1) * d' := by
              rcases hN_dvd with ⟨q, hq⟩
              refine ⟨q, ?_⟩
              have h1 : g * ((m + 1) * d') = g * (n' * q) := by
                calc g * ((m + 1) * d') = (m + 1) * (g * d') := by ac_rfl
                  _ = (m + 1) * d := by rw [hgd_eq]
                  _ = N * q := hq
                  _ = (g * n') * q := by rw [hgN_eq]
                  _ = g * (n' * q) := Nat.mul_assoc g n' q
              exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) h1
            have hn'_dvd_m : n' ∣ m + 1 :=
              dvd_of_gcd_one_mul_right (by rw [Nat.gcd_comm]; exact hcop) hn'_dvd
            have hle_m := Nat.le_of_dvd (by omega) hn'_dvd_m
            omega
          have hxm_modg : xm % g = k % g := by
            have hg_dvd_N : g ∣ N := Nat.gcd_dvd_right d N
            have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d N
            dsimp only [xm]
            rw [Nat.mod_mod_of_dvd _ hg_dvd_N]
            rcases hg_dvd_d with ⟨q, hq⟩
            have hmul : (m + 1) * d = g * ((m + 1) * q) := by rw [hq]; ac_rfl
            rw [hmul, Nat.add_mul_mod_self_left]
          have hxm_lt_p : xm < p := hmod_g_lt xm hxm_lt hxm_modg hxm_ne
          have hnext := hstep_get xm hxm_lt hxm_lt_p
          have hidx_eq : (xm + d) % N = (k + (m + 1 + 1) * d) % N := by
            dsimp only [xm]
            rw [Nat.add_mod ((k + (m + 1) * d) % N) d N, Nat.mod_mod, ← Nat.add_mod]
            congr 1
            rw [Nat.add_mul (m + 1) 1 d, Nat.one_mul]; omega
          rw [hih, hnext]
          congr 1
      have hfinal := hwalk (n' - 1) (Nat.le_refl _)
      have hend : (k + (n' - 1 + 1) * d) % N = k := by
        have h1 : (n' - 1 + 1) * d = N * d' := by
          have hn1 : n' - 1 + 1 = n' := by omega
          calc (n' - 1 + 1) * d = n' * (g * d') := by rw [hn1, hgd_eq]
            _ = (g * n') * d' := by ac_rfl
            _ = N * d' := by rw [hgN_eq]
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hkN]
      rw [hfinal]
      congr 1

/-- **Suffix-Determination Theorem (Core Injection Lemma for G1.5)**:
    If `Y₁, Y₂` have length `N`, `1 ≤ d < N`, `p ≤ N`, `rotL d Y₁ ≠ Y₁`, `Y₁.drop p = Y₂.drop p`,
    and both agree with their own `d`-shift on `[0, p)`, then `Y₁ = Y₂`. -/
theorem eq_of_common_prefix_and_same_drop {Y₁ Y₂ : List Bool} {N d p : Nat}
    (h1len : Y₁.length = N) (h2len : Y₂.length = N)
    (hd1 : 1 ≤ d) (hdN : d < N) (hp : p ≤ N)
    (hnonper : rotL d Y₁ ≠ Y₁)
    (hag1 : ∀ i < p, Y₁.getD i false = (rotL d Y₁).getD i false)
    (hag2 : ∀ i < p, Y₂.getD i false = (rotL d Y₂).getD i false)
    (hdrop : Y₁.drop p = Y₂.drop p) :
    Y₁ = Y₂ := by
  have hN1 : 1 ≤ N := by omega
  have hp_lt_Ng : p < N - Nat.gcd d N := by
    by_cases hge : N - Nat.gcd d N ≤ p
    · exact False.elim (hnonper (shift_periodic_of_common_prefix_ge_sub_gcd h1len hd1 hdN hge hag1))
    · omega
  have hgd := gcd_div_coprime (N := N) hd1
  dsimp only at hgd
  let g := Nat.gcd d N
  let d' := d / g
  let n' := N / g
  rcases hgd with ⟨hg_pos, hgd_eq, hgN_eq, hcop⟩
  change 1 ≤ g at hg_pos
  change g * d' = d at hgd_eq
  change g * n' = N at hgN_eq
  change Nat.gcd d' n' = 1 at hcop
  have hn'_ge2 : 2 ≤ n' := by
    have hg_le_d : g ≤ d := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d N)
    by_cases hlt2 : n' ≤ 1
    · exfalso; have := Nat.mul_le_mul_left g hlt2; omega
    · omega
  have hdrop_get : ∀ (j : Nat) (hj : j < N), p ≤ j →
      Y₁[j]'(by omega) = Y₂[j]'(by omega) := by
    intro j hj hjp
    have h1d : (Y₁.drop p).length = N - p := by rw [List.length_drop, h1len]
    have h2d : (Y₂.drop p).length = N - p := by rw [List.length_drop, h2len]
    have hidx : j - p < N - p := by omega
    have hget := congrArg (fun l => l.getD (j - p) false) hdrop
    dsimp only at hget
    rw [getD_eq_getElem_of_lt _ (j - p) (by omega), getD_eq_getElem_of_lt _ (j - p) (by omega),
        List.getElem_drop, List.getElem_drop] at hget
    have hsum : p + (j - p) = j := by omega
    simpa [hsum] using hget
  have hstep1 : ∀ (j : Nat) (hj : j < N), j < p →
      Y₁[j]'(by omega) = Y₁[(j + d) % N]'(by rw [h1len]; exact Nat.mod_lt _ (by omega)) := by
    intro j hj hjp
    have h0 := hag1 j hjp
    rw [getD_eq_getElem_of_lt Y₁ j (by omega),
        getD_eq_getElem_of_lt (rotL d Y₁) j (by rw [rotL_length, h1len]; omega),
        getElem_rotL] at h0
    simpa [h1len] using h0
  have hstep2 : ∀ (j : Nat) (hj : j < N), j < p →
      Y₂[j]'(by omega) = Y₂[(j + d) % N]'(by rw [h2len]; exact Nat.mod_lt _ (by omega)) := by
    intro j hj hjp
    have h0 := hag2 j hjp
    rw [getD_eq_getElem_of_lt Y₂ j (by omega),
        getD_eq_getElem_of_lt (rotL d Y₂) j (by rw [rotL_length, h2len]; omega),
        getElem_rotL] at h0
    simpa [h2len] using h0
  have hreach_eq : ∀ (fuel k m : Nat) (hk : k < N),
      m ≤ fuel → p ≤ (k + m * d) % N → Y₁[k]'(by omega) = Y₂[k]'(by omega) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k m hk hm hpm
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hk] at hpm
      exact hdrop_get k hk hpm
    | succ fuel ih =>
      intro k m hk hm hpm
      by_cases hkp : p ≤ k
      · exact hdrop_get k hk hkp
      · have hk_lt_p : k < p := by omega
        have hm_pos : 1 ≤ m := by
          by_cases hm0 : m = 0
          · subst hm0; simp only [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hk] at hpm; omega
          · omega
        have hnext_pm : p ≤ ((k + d) % N + (m - 1) * d) % N := by
          have heq : ((k + d) % N + (m - 1) * d) % N = (k + m * d) % N := by
            rw [Nat.add_mod ((k + d) % N) _ N, Nat.mod_mod, ← Nat.add_mod]
            congr 1
            have hmd : d + (m - 1) * d = m * d := by
              calc d + (m - 1) * d = 1 * d + (m - 1) * d := by rw [Nat.one_mul]
                _ = (1 + (m - 1)) * d := (Nat.add_mul 1 (m - 1) d).symm
                _ = m * d := by congr 1; omega
            omega
          rw [heq]; exact hpm
        have hnext_eq := ih ((k + d) % N) (m - 1) (Nat.mod_lt _ (by omega)) (by omega) hnext_pm
        rw [hstep1 k hk hk_lt_p, hstep2 k hk hk_lt_p]
        exact hnext_eq
  -- For every k < N, reach target = N - g + k % g ≥ N - g > p in ≤ n' steps
  obtain ⟨inv, hinv_lt, hinv⟩ := exists_mod_inv_of_gcd_one hn'_ge2 (by rw [Nat.gcd_comm]; exact hcop)
  apply List.ext_getElem
  · rw [h1len, h2len]
  · intro k hk1 hk2
    have hkN : k < N := by rw [h1len] at hk1; exact hk1
    let target := N - g + k % g
    have hdiv_k := Nat.div_add_mod k g
    have hkg_le : k / g ≤ n' - 1 := by
      by_cases hgt : n' ≤ k / g
      · exfalso; have := Nat.mul_le_mul_left g hgt; omega
      · omega
    let q := (n' - 1) - k / g
    have hkt : k + g * q = target := by
      have h1 : g * (n' - 1) = N - g := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, hgN_eq]
      have h2 : g * (k / g) + g * q = g * (n' - 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      dsimp only [target]; omega
    let m0 := (q * inv) % n'
    apply hreach_eq n' k m0 hkN (Nat.le_of_lt (Nat.mod_lt _ (by omega)))
    have hm0_d' : (m0 * d') % n' = q % n' := by
      dsimp only [m0]
      calc ((q * inv) % n' * d') % n'
        _ = (q * inv * d') % n' := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = (q * (inv * d')) % n' := by rw [Nat.mul_assoc]
        _ = (q % n' * ((inv * d') % n')) % n' := Nat.mul_mod _ _ _
        _ = (q % n' * 1) % n' := by rw [hinv]
        _ = q % n' := by rw [Nat.mul_one, Nat.mod_mod]
    have hm0_d : (m0 * d) % N = (g * q) % N := by
      calc (m0 * d) % N
        _ = (m0 * (g * d')) % (g * n') := by rw [hgd_eq, hgN_eq]
        _ = (g * (m0 * d')) % (g * n') := by congr 1; ac_rfl
        _ = g * ((m0 * d') % n') := Nat.mul_mod_mul_left g (m0 * d') n'
        _ = g * (q % n') := by rw [hm0_d']
        _ = (g * q) % (g * n') := (Nat.mul_mod_mul_left g q n').symm
        _ = (g * q) % N := by rw [hgN_eq]
    have hhit : (k + m0 * d) % N = target := by
      calc (k + m0 * d) % N
        _ = (k % N + (m0 * d) % N) % N := Nat.add_mod _ _ _
        _ = (k % N + (g * q) % N) % N := by rw [hm0_d]
        _ = (k + g * q) % N := (Nat.add_mod _ _ _).symm
        _ = target % N := by rw [hkt]
        _ = target := Nat.mod_eq_of_lt (by dsimp only [target]; have := Nat.mod_lt k (by omega : 0 < g); omega)
    rw [hhit]
    dsimp only [target]
    omega

/-- **Theorem G1.5a (Exact Upper Bound on `|C(N, p)|`)**:
    For ALL `N ≥ 1` and ALL `p ≤ N`:
    `(commonPrefixWords N p).length ≤ (N * (N - 1) / 2) * 2 ^ (N - p)`
    and `(criticalCommonPrefixWords N p).length ≤ (N * (N - 1) / 2) * 2 ^ (N - p)`. -/
theorem commonPrefixWords_card_le (N p : Nat) (hp : p ≤ N) :
    (commonPrefixWords N p).length ≤ (N * (N - 1) / 2) * 2 ^ (N - p) := by
  let M : List ((Nat × Nat) × List Bool) :=
    ((allPairsLt N).map fun st => (allWords (N - p)).map fun suf => (st, suf)).flatten
  have hMlen : M.length = (N * (N - 1) / 2) * 2 ^ (N - p) := by
    dsimp only [M]
    have hconst := list_flatten_len_const (2 ^ (N - p))
      ((allPairsLt N).map fun st => (allWords (N - p)).map fun suf => (st, suf)) (by
        intro l hl
        rcases List.mem_map.mp hl with ⟨st, _, rfl⟩
        rw [List.length_map, (allWords_props (N - p)).1])
    rw [hconst, List.length_map, allPairsLt_length]
  rw [← hMlen]
  let f : List Bool → (Nat × Nat) × List Bool := fun W =>
    let st := findWitnessInList p W (allPairsLt N)
    (st, (rotL st.1 W).drop p)
  apply list_length_le_of_inj f (commonPrefixWords N p) M
  · exact listNodupP_filter _ _ (allWords_props N).2.1
  · intro W hW
    rcases List.mem_filter.mp hW with ⟨hWall, hhas⟩
    have hWlen : W.length = N := ((allWords_props N).2.2 W).mp hWall
    obtain ⟨s0, t0, hst0, ht0, hne0, hag0⟩ := hasDistinctRotPrefix_iff.mp hhas
    have hex : ∃ s t, (s, t) ∈ allPairsLt N ∧ rotL s W ≠ rotL t W ∧
        agreePrefix p (rotL s W) (rotL t W) = true :=
      ⟨s0, t0, (mem_allPairsLt_iff N s0 t0).mpr ⟨hst0, ht0⟩, hne0,
        (agreePrefix_iff p _ _).mpr hag0⟩
    have hspec := findWitnessInList_spec p W (allPairsLt N) hex
    dsimp only [f, M]
    apply List.mem_flatten.mpr
    refine ⟨(allWords (N - p)).map (fun suf => (findWitnessInList p W (allPairsLt N), suf)),
      List.mem_map.mpr ⟨_, hspec.1, rfl⟩, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
    apply ((allWords_props (N - p)).2.2 _).mpr
    rw [List.length_drop, rotL_length, hWlen]
  · intro W1 hW1 W2 hW2 hfeq
    rcases List.mem_filter.mp hW1 with ⟨hW1all, hhas1⟩
    rcases List.mem_filter.mp hW2 with ⟨hW2all, hhas2⟩
    have hW1len : W1.length = N := ((allWords_props N).2.2 W1).mp hW1all
    have hW2len : W2.length = N := ((allWords_props N).2.2 W2).mp hW2all
    obtain ⟨s1, t1, hst1, ht1, hne1, hag1⟩ := hasDistinctRotPrefix_iff.mp hhas1
    obtain ⟨s2, t2, hst2, ht2, hne2, hag2⟩ := hasDistinctRotPrefix_iff.mp hhas2
    have hspec1 := findWitnessInList_spec p W1 (allPairsLt N)
      ⟨s1, t1, (mem_allPairsLt_iff N s1 t1).mpr ⟨hst1, ht1⟩, hne1, (agreePrefix_iff p _ _).mpr hag1⟩
    have hspec2 := findWitnessInList_spec p W2 (allPairsLt N)
      ⟨s2, t2, (mem_allPairsLt_iff N s2 t2).mpr ⟨hst2, ht2⟩, hne2, (agreePrefix_iff p _ _).mpr hag2⟩
    have hst_eq : findWitnessInList p W1 (allPairsLt N) = findWitnessInList p W2 (allPairsLt N) :=
      (Prod.mk.inj hfeq).1
    have hdrop_eq : (rotL (findWitnessInList p W1 (allPairsLt N)).1 W1).drop p =
        (rotL (findWitnessInList p W2 (allPairsLt N)).1 W2).drop p := (Prod.mk.inj hfeq).2
    let s := (findWitnessInList p W1 (allPairsLt N)).1
    let t := (findWitnessInList p W1 (allPairsLt N)).2
    rw [← hst_eq] at hdrop_eq hspec2
    have hst_lt : s < t ∧ t < N := (mem_allPairsLt_iff N s t).mp hspec1.1
    let d := t - s
    let Y1 := rotL s W1
    let Y2 := rotL s W2
    have hY1_rot : rotL d Y1 = rotL t W1 := by
      dsimp only [Y1, d]; rw [rotL_add, show s + (t - s) = t by omega]
    have hY2_rot : rotL d Y2 = rotL t W2 := by
      dsimp only [Y2, d]; rw [rotL_add, show s + (t - s) = t by omega]
    have hY1_eq_Y2 : Y1 = Y2 :=
      eq_of_common_prefix_and_same_drop
        (by dsimp only [Y1]; rw [rotL_length, hW1len])
        (by dsimp only [Y2]; rw [rotL_length, hW2len])
        (by omega : 1 ≤ d) (by omega : d < N) hp
        (by rw [hY1_rot]; exact fun h => hspec1.2.1 h.symm)
        (by rw [hY1_rot]; exact (agreePrefix_iff p _ _).mp hspec1.2.2)
        (by rw [hY2_rot]; exact (agreePrefix_iff p _ _).mp hspec2.2.2)
        hdrop_eq
    -- Unrotate Y1 = Y2 back by N - s to recover W1 = W2
    have hrot_back := congrArg (rotL (N - s)) hY1_eq_Y2
    dsimp only [Y1, Y2] at hrot_back
    rw [rotL_add, rotL_add, show s + (N - s) = N by omega,
        ← rotL_mod N W1, ← rotL_mod N W2, hW1len, hW2len, Nat.mod_self, rotL_zero, rotL_zero]
      at hrot_back
    exact hrot_back

theorem criticalCommonPrefixWords_card_le (N p : Nat) (hp : p ≤ N) :
    (criticalCommonPrefixWords N p).length ≤ (N * (N - 1) / 2) * 2 ^ (N - p) := by
  have hle : (criticalCommonPrefixWords N p).length ≤ (commonPrefixWords N p).length := by
    apply list_length_le_of_inj id
    · exact listNodupP_filter _ _ (listNodupP_filter _ _ (allWords_props N).2.1)
    · intro W hW
      rcases List.mem_filter.mp hW with ⟨hcrit, hhas⟩
      rcases List.mem_filter.mp hcrit with ⟨hall, _⟩
      exact List.mem_filter.mpr ⟨hall, hhas⟩
    · intro _ _ _ _ h; exact h
  exact Nat.le_trans hle (commonPrefixWords_card_le N p hp)

/-! ### Exponential Thinness Inside `Crit(N)` and Tight Critical Band `CritBand(10t)` -/

private theorem ones_map_not (w : List Bool) : ones (w.map (!·)) + ones w = w.length := by
  induction w with
  | nil => rfl
  | cons b ws ih => cases b <;> simp only [List.map_cons, Bool.not_true, Bool.not_false,
      ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.length_cons] <;> omega

private theorem pow3_lt_pow2_of_two_mul_le {N r : Nat} (hN : 1 ≤ N) (h2r : 2 * r ≤ N) :
    3 ^ r < 2 ^ N := by
  have hle_all : ∀ k : Nat, 3 ^ k ≤ 2 ^ (2 * k) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [Nat.pow_succ 3 k, h2, Nat.pow_add 2 (2 * k) 2]
      exact Nat.mul_le_mul ih (by decide : 3 ≤ 2 ^ 2)
  cases r with
  | zero =>
    have h2 : 2 ^ 1 ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hN
    omega
  | succ r' =>
    have hstrict : 3 ^ (r' + 1) < 2 ^ (2 * (r' + 1)) := by
      have h2 : 2 * (r' + 1) = 2 * r' + 2 := by omega
      rw [Nat.pow_succ 3 r', h2, Nat.pow_add 2 (2 * r') 2]
      have hpos : 0 < 2 ^ (2 * r') := Nat.pow_pos (by decide)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 3 (hle_all r'))
        (Nat.mul_lt_mul_of_pos_left (by decide : 3 < 2 ^ 2) hpos)
    exact Nat.lt_of_lt_of_le hstrict (Nat.pow_le_pow_right (by decide) h2r)

/-- At least half of all length-`N` words lie in `Crit(N)` (`|Crit(N)| ≥ 2^(N - 1)` for `N ≥ 1`). -/
theorem criticalWords_card_ge_half {N : Nat} (hN : 1 ≤ N) :
    2 ^ (N - 1) ≤ (criticalWords N).length := by
  let M := criticalWords N ++ (criticalWords N).map (fun w => w.map (!·))
  have hMlen : M.length = 2 * (criticalWords N).length := by
    dsimp only [M]; rw [List.length_append, List.length_map]; omega
  have hinv_all : ∀ u : List Bool, (u.map (!·)).map (!·) = u := by
    intro u
    induction u with
    | nil => rfl
    | cons b ws ih => cases b <;> simp only [List.map_cons, Bool.not_true, Bool.not_false, ih]
  have hle : (allWords N).length ≤ M.length := by
    apply list_length_le_of_inj id (allWords N) M (allWords_props N).2.1
    · intro W hW
      have hWlen : W.length = N := ((allWords_props N).2.2 W).mp hW
      by_cases h2r : 2 * ones W ≤ N
      · apply List.mem_append.mpr; left
        exact List.mem_filter.mpr ⟨hW, decide_eq_true (pow3_lt_pow2_of_two_mul_le hN h2r)⟩
      · apply List.mem_append.mpr; right
        have hcomp_len : (W.map (!·)).length = N := by rw [List.length_map, hWlen]
        have hcomp_ones := ones_map_not W
        have h2rc : 2 * ones (W.map (!·)) ≤ N := by omega
        have hcomp_mem : W.map (!·) ∈ criticalWords N :=
          List.mem_filter.mpr ⟨((allWords_props N).2.2 _).mpr hcomp_len,
            decide_eq_true (pow3_lt_pow2_of_two_mul_le hN h2rc)⟩
        exact List.mem_map.mpr ⟨W.map (!·), hcomp_mem, hinv_all W⟩
    · intro _ _ _ _ h; exact h
  rw [(allWords_props N).1, hMlen] at hle
  have h2N : 2 ^ N = 2 * 2 ^ (N - 1) := by
    conv => lhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  omega

/-- **Theorem G1.5b (Exponential Thinness of `C(N, p)` in `Crit(N)`)**:
    For ALL `N ≥ 1` and `p ≤ N`:
    `2^p * |C(N, p)| ≤ N * (N - 1) * |Crit(N)|`.
    In particular, at `p ≈ 0.61 N` (and even at the Baker/Rhin `3^(N-p)` optimum `p ≈ 0.37 N`),
    the fraction `|C(N, p)| / |Crit(N)|` decays exponentially (`≤ N^2 * 2^(-p)`). -/
theorem criticalCommonPrefix_exp_thin_in_critical {N p : Nat} (hN : 1 ≤ N) (hp : p ≤ N) :
    2 ^ p * (criticalCommonPrefixWords N p).length ≤
      N * (N - 1) * (criticalWords N).length := by
  have h1 := criticalCommonPrefixWords_card_le N p hp
  have h2 := criticalWords_card_ge_half hN
  have hmul := Nat.mul_le_mul_left (2 ^ p) h1
  have hpow : 2 ^ p * 2 ^ (N - p) = 2 ^ N := by rw [← Nat.pow_add]; congr 1; omega
  have h2N : 2 ^ N = 2 * 2 ^ (N - 1) := by
    conv => lhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hdiv2 : 2 * (N * (N - 1) / 2) ≤ N * (N - 1) := Nat.mul_div_le (N * (N - 1)) 2
  calc 2 ^ p * (criticalCommonPrefixWords N p).length
    _ ≤ 2 ^ p * ((N * (N - 1) / 2) * 2 ^ (N - p)) := hmul
    _ = (N * (N - 1) / 2) * (2 ^ p * 2 ^ (N - p)) := by ac_rfl
    _ = (2 * (N * (N - 1) / 2)) * 2 ^ (N - 1) := by rw [hpow, h2N]; ac_rfl
    _ ≤ (N * (N - 1)) * 2 ^ (N - 1) := Nat.mul_le_mul_right _ hdiv2
    _ ≤ N * (N - 1) * (criticalWords N).length := Nat.mul_le_mul_left _ h2

/-! ### Constructive Pascal Fixed-Weight Generator & Tight Critical Band `CritBand(10t)` -/

/-- All binary words of length `n` and exact Hamming weight `k` (Pascal recursion). -/
def chooseWords (n : Nat) : Nat → List (List Bool)
  | 0 => [List.replicate n false]
  | k + 1 =>
    match n with
    | 0 => []
    | n' + 1 =>
      (chooseWords n' (k + 1)).map (false :: ·) ++ (chooseWords n' k).map (true :: ·)

private def pascalBinom (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    match n with
    | 0 => 0
    | n' + 1 => pascalBinom n' (k + 1) + pascalBinom n' k

private theorem chooseWords_props :
    ∀ n k : Nat,
      (chooseWords n k).length = pascalBinom n k ∧
      ListNodupP (chooseWords n k) ∧
      (∀ w ∈ chooseWords n k, w.length = n ∧ ones w = k)
  | n, 0 => by
    have hc : chooseWords n 0 = [List.replicate n false] := by cases n <;> rfl
    have hp : pascalBinom n 0 = 1 := by cases n <;> rfl
    rw [hc, hp]
    refine ⟨rfl, ⟨(fun h => nomatch h), trivial⟩, ?_⟩
    intro w hw
    cases hw with
    | head => exact ⟨List.length_replicate n false, ones_replicate_false n⟩
    | tail _ h => exact nomatch h
  | 0, k + 1 => ⟨rfl, trivial, fun _ h => nomatch h⟩
  | n + 1, k + 1 => by
    rcases chooseWords_props n (k + 1) with ⟨hl1, hnd1, hm1⟩
    rcases chooseWords_props n k with ⟨hl2, hnd2, hm2⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [chooseWords, pascalBinom, List.length_append, List.length_map, hl1, hl2]
    · apply listNodupP_append
      · exact listNodupP_map_inj (fun _ _ h => (List.cons.inj h).2) hnd1
      · exact listNodupP_map_inj (fun _ _ h => (List.cons.inj h).2) hnd2
      · intro x hx1 hx2
        rcases List.mem_map.mp hx1 with ⟨u, _, rfl⟩
        rcases List.mem_map.mp hx2 with ⟨v, _, hv⟩
        exact Bool.noConfusion (List.cons.inj hv).1
    · intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨u, hu, rfl⟩
        rcases hm1 u hu with ⟨hul, huo⟩
        exact ⟨by simp only [List.length_cons, hul],
          by simp only [ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, huo]⟩
      · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
        rcases hm2 u hu with ⟨hul, huo⟩
        exact ⟨by simp only [List.length_cons, hul],
          by simp only [ones, ↓reduceIte, huo]; omega⟩

/-- `210^t` distinct words of length `10*t` and weight `6*t` inside `CritBand(10*t)`. -/
def critBand10t : Nat → List (List Bool)
  | 0 => [[]]
  | t + 1 => ((chooseWords 10 6).map (fun b => (critBand10t t).map (b ++ ·))).flatten

private theorem list_append_cancel_left {α : Type} :
    ∀ (p x y : List α), p ++ x = p ++ y → x = y
  | [], _, _, h => h
  | _ :: ps, x, y, h => list_append_cancel_left ps x y (List.cons.inj h).2

private theorem listNodupP_flatten {α : Type} :
    ∀ ls : List (List α),
      (∀ l ∈ ls, ListNodupP l) →
      (∀ (i j : Nat) (hi : i < ls.length) (hj : j < ls.length), i ≠ j →
        ∀ x, x ∈ ls[i]'hi → x ∉ ls[j]'hj) →
      ListNodupP ls.flatten
  | [], _, _ => trivial
  | l :: rest, hnd, hdisj => by
    simp only [List.flatten_cons]
    apply listNodupP_append
    · exact hnd l (List.mem_cons_self _ _)
    · apply listNodupP_flatten rest (fun x hx => hnd x (List.mem_cons_of_mem _ hx))
      intro i j hi hj hij x hx1 hx2
      exact hdisj (i + 1) (j + 1) (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega) (by omega) x hx1 hx2
    · intro x hxl hxr
      rcases List.mem_flatten.mp hxr with ⟨l', hl'mem, hxl'⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl'mem
      exact hdisj 0 (j + 1) (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega) (by omega) x hxl hxl'

private theorem nodup_getElem_inj {α : Type} :
    ∀ (l : List α), ListNodupP l →
      ∀ (p q : Nat) (hp : p < l.length) (hq : q < l.length), l[p]'hp = l[q]'hq → p = q
  | [], _, _, _, hp, _, _ => nomatch hp
  | _ :: xs, hnd, 0, 0, _, _, _ => rfl
  | _ :: xs, hnd, 0, q' + 1, _, hq, hpq => by
    exfalso
    have hmemq : xs[q']'(by simp only [List.length_cons] at hq; omega) ∈ xs := List.getElem_mem _
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpq
    rw [← hpq] at hmemq
    exact hnd.1 hmemq
  | _ :: xs, hnd, p' + 1, 0, hp, _, hpq => by
    exfalso
    have hmemp : xs[p']'(by simp only [List.length_cons] at hp; omega) ∈ xs := List.getElem_mem _
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpq
    rw [hpq] at hmemp
    exact hnd.1 hmemp
  | _ :: xs, hnd, p' + 1, q' + 1, hp, hq, hpq => by
    simp only [List.getElem_cons_succ] at hpq
    exact congrArg Nat.succ (nodup_getElem_inj xs hnd.2 p' q'
      (by simp only [List.length_cons] at hp; omega)
      (by simp only [List.length_cons] at hq; omega) hpq)

private theorem critBand10t_props (t : Nat) :
    (critBand10t t).length = 210 ^ t ∧
    ListNodupP (critBand10t t) ∧
    (∀ w ∈ critBand10t t, w.length = 10 * t ∧ ones w = 6 * t) := by
  have h10_6 := chooseWords_props 10 6
  have hbin : pascalBinom 10 6 = 210 := by decide
  rw [hbin] at h10_6
  rcases h10_6 with ⟨hblen, hbnd, hbmem⟩
  induction t with
  | zero =>
    refine ⟨rfl, ⟨(fun h => nomatch h), trivial⟩, ?_⟩
    intro w hw
    cases hw with
    | head => exact ⟨rfl, rfl⟩
    | tail _ h => exact nomatch h
  | succ t ih =>
    rcases ih with ⟨hlen, hnd, hmem⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [critBand10t]
      have hconst := list_flatten_len_const (210 ^ t)
        ((chooseWords 10 6).map (fun b => (critBand10t t).map (b ++ ·))) (by
          intro l hl
          rcases List.mem_map.mp hl with ⟨b, _, rfl⟩
          rw [List.length_map, hlen])
      rw [hconst, List.length_map, hblen, Nat.pow_succ, Nat.mul_comm]
    · dsimp only [critBand10t]
      apply listNodupP_flatten
      · intro l hl
        rcases List.mem_map.mp hl with ⟨b, _, rfl⟩
        exact listNodupP_map_inj (fun x y h => list_append_cancel_left b x y h) hnd
      · intro i j hi hj hij x hxi hxj
        rw [List.length_map] at hi hj
        rw [List.getElem_map] at hxi hxj
        rcases List.mem_map.mp hxi with ⟨u1, _, hx1⟩
        rcases List.mem_map.mp hxj with ⟨u2, _, hx2⟩
        have hb1 : ((chooseWords 10 6)[i]'hi).length = 10 := (hbmem _ (List.getElem_mem hi)).1
        have hb2 : ((chooseWords 10 6)[j]'hj).length = 10 := (hbmem _ (List.getElem_mem hj)).1
        have heq : (chooseWords 10 6)[i]'hi ++ u1 = (chooseWords 10 6)[j]'hj ++ u2 :=
          hx1.trans hx2.symm
        have hbeq : (chooseWords 10 6)[i]'hi = (chooseWords 10 6)[j]'hj :=
          (List.append_inj heq (hb1.trans hb2.symm)).1
        exact hij (nodup_getElem_inj (chooseWords 10 6) hbnd i j hi hj hbeq)
    · intro w hw
      dsimp only [critBand10t] at hw
      rcases List.mem_flatten.mp hw with ⟨l, hl, hwl⟩
      rcases List.mem_map.mp hl with ⟨b, hb, rfl⟩
      rcases List.mem_map.mp hwl with ⟨u, hu, rfl⟩
      rcases hbmem b hb with ⟨hbl, hbo⟩
      rcases hmem u hu with ⟨hul, huo⟩
      exact ⟨by rw [List.length_append, hbl, hul, Nat.mul_succ, Nat.add_comm],
        by rw [ones_append, hbo, huo, Nat.mul_succ, Nat.add_comm]⟩

private theorem pow3_6t_lt_pow2_10t {t : Nat} (ht : 1 ≤ t) :
    3 ^ (6 * t) < 2 ^ (10 * t) := by
  have hbase : 3 ^ 6 < 2 ^ 10 := by decide
  rw [Nat.pow_mul, Nat.pow_mul]
  induction t with
  | zero => omega
  | succ t' ih =>
    by_cases ht0 : t' = 0
    · subst ht0; simp [hbase]
    · have hih := ih (by omega)
      rw [Nat.pow_succ (3 ^ 6) t', Nat.pow_succ (2 ^ 10) t']
      exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hih (by decide : 0 < 3 ^ 6))
        (Nat.mul_lt_mul_of_pos_left hbase (Nat.pow_pos (by decide)))

/-- Lower bound `210^t ≤ |CritBand(10 * t)|` for all `t ≥ 1`. -/
theorem criticalBand_10t_card_ge {t : Nat} (ht : 1 ≤ t) :
    210 ^ t ≤ (criticalBandWords (10 * t)).length := by
  rcases critBand10t_props t with ⟨hlen, hnd, hmem⟩
  rw [← hlen]
  apply list_length_le_of_inj id (critBand10t t) (criticalBandWords (10 * t)) hnd
  · intro W hW
    rcases hmem W hW with ⟨hWl, hWo⟩
    apply List.mem_filter.mpr
    refine ⟨((allWords_props (10 * t)).2.2 W).mpr hWl, ?_⟩
    have h1 : 3 ^ ones W < 2 ^ (10 * t) := by rw [hWo]; exact pow3_6t_lt_pow2_10t ht
    have h2 : 10 * t < 2 * ones W := by omega
    simp [h1, h2]
  · intro _ _ _ _ h; exact h

/-- **Theorem G1.5c (Exponential Thinness in the Tight Critical Band `CritBand(10t)`)**:
    For ALL `t ≥ 1`:
    1. Even at the Baker/Rhin `3^(N-p)` threshold `p = 3t = 0.30 N`,
       `|C(10t, 3t)| * 105^t ≤ 50 * t^2 * 64^t * |CritBand(10t)|` (exponential decay `(64/105)^t → 0`).
    2. At the `6^(N-p)` threshold `p = 6t = 0.60 N` (`≈ 0.61 N`),
       `|C(10t, 6t)| * 105^t ≤ 50 * t^2 * 8^t * |CritBand(10t)|` (exponential decay `(8/105)^t → 0`). -/
theorem criticalCommonPrefix_exp_thin_in_critBand_10t {t : Nat} (ht : 1 ≤ t) :
    (criticalCommonPrefixWords (10 * t) (3 * t)).length * 105 ^ t ≤
      50 * t ^ 2 * 64 ^ t * (criticalBandWords (10 * t)).length ∧
    (criticalCommonPrefixWords (10 * t) (6 * t)).length * 105 ^ t ≤
      50 * t ^ 2 * 8 ^ t * (criticalBandWords (10 * t)).length := by
  have hband := criticalBand_10t_card_ge ht
  have hpairs : (10 * t) * (10 * t - 1) / 2 ≤ 50 * t ^ 2 := by
    have hle1 : (10 * t) * (10 * t - 1) ≤ (10 * t) * (10 * t) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    have hsq : (10 * t) * (10 * t) = 2 * (50 * t ^ 2) := by
      rw [Nat.pow_succ, Nat.pow_one]; ac_rfl
    have hdiv := Nat.div_add_mod ((10 * t) * (10 * t - 1)) 2
    omega
  constructor
  · have hup := criticalCommonPrefixWords_card_le (10 * t) (3 * t) (by omega)
    have hsub : 10 * t - 3 * t = 7 * t := by omega
    rw [hsub] at hup
    have hpow : 2 ^ (7 * t) * 105 ^ t = 64 ^ t * 210 ^ t := by
      rw [Nat.pow_mul 2 7 t]
      have h128 : 2 ^ 7 = 128 := by decide
      rw [h128]
      have hmul : ∀ k : Nat, 128 ^ k * 105 ^ k = 64 ^ k * 210 ^ k := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          rw [Nat.pow_succ 128 k, Nat.pow_succ 105 k, Nat.pow_succ 64 k, Nat.pow_succ 210 k]
          have heq : 128 ^ k * 128 * (105 ^ k * 105) = (128 ^ k * 105 ^ k) * (128 * 105) := by ac_rfl
          have heq2 : 64 ^ k * 64 * (210 ^ k * 210) = (64 ^ k * 210 ^ k) * (64 * 210) := by ac_rfl
          have hnum : 128 * 105 = 64 * 210 := by decide
          rw [heq, heq2, ih, hnum]
      exact hmul t
    calc (criticalCommonPrefixWords (10 * t) (3 * t)).length * 105 ^ t
      _ ≤ ((10 * t * (10 * t - 1) / 2) * 2 ^ (7 * t)) * 105 ^ t := Nat.mul_le_mul_right _ hup
      _ = (10 * t * (10 * t - 1) / 2) * (2 ^ (7 * t) * 105 ^ t) := Nat.mul_assoc _ _ _
      _ = (10 * t * (10 * t - 1) / 2) * (64 ^ t * 210 ^ t) := by rw [hpow]
      _ ≤ (50 * t ^ 2) * (64 ^ t * 210 ^ t) := Nat.mul_le_mul_right _ hpairs
      _ = 50 * t ^ 2 * 64 ^ t * 210 ^ t := by ac_rfl
      _ ≤ 50 * t ^ 2 * 64 ^ t * (criticalBandWords (10 * t)).length := Nat.mul_le_mul_left _ hband
  · have hup := criticalCommonPrefixWords_card_le (10 * t) (6 * t) (by omega)
    have hsub : 10 * t - 6 * t = 4 * t := by omega
    rw [hsub] at hup
    have hpow : 2 ^ (4 * t) * 105 ^ t = 8 ^ t * 210 ^ t := by
      rw [Nat.pow_mul 2 4 t]
      have h16 : 2 ^ 4 = 16 := by decide
      rw [h16]
      have hmul : ∀ k : Nat, 16 ^ k * 105 ^ k = 8 ^ k * 210 ^ k := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          rw [Nat.pow_succ 16 k, Nat.pow_succ 105 k, Nat.pow_succ 8 k, Nat.pow_succ 210 k]
          have heq : 16 ^ k * 16 * (105 ^ k * 105) = (16 ^ k * 105 ^ k) * (16 * 105) := by ac_rfl
          have heq2 : 8 ^ k * 8 * (210 ^ k * 210) = (8 ^ k * 210 ^ k) * (8 * 210) := by ac_rfl
          have hnum : 16 * 105 = 8 * 210 := by decide
          rw [heq, heq2, ih, hnum]
      exact hmul t
    calc (criticalCommonPrefixWords (10 * t) (6 * t)).length * 105 ^ t
      _ ≤ ((10 * t * (10 * t - 1) / 2) * 2 ^ (4 * t)) * 105 ^ t := Nat.mul_le_mul_right _ hup
      _ = (10 * t * (10 * t - 1) / 2) * (2 ^ (4 * t) * 105 ^ t) := Nat.mul_assoc _ _ _
      _ = (10 * t * (10 * t - 1) / 2) * (8 ^ t * 210 ^ t) := by rw [hpow]
      _ ≤ (50 * t ^ 2) * (8 ^ t * 210 ^ t) := Nat.mul_le_mul_right _ hpairs
      _ = 50 * t ^ 2 * 8 ^ t * 210 ^ t := by ac_rfl
      _ ≤ 50 * t ^ 2 * 8 ^ t * (criticalBandWords (10 * t)).length := Nat.mul_le_mul_left _ hband

/-! ## Section 5 (Method Ceiling Theorem B): Failure Outside `C` & Counterexample Models -/

/-- **Theorem B1 (Method Ceiling Theorem — Constructive Failure Outside `C`)**:
    For ALL `t ≥ 21`, letting `N = 10 * t` and `p_0 = 3 * t` (strictly below the Baker/Rhin
    `3^(N - p)` optimum `0.369 N`), there constructively exists a tight critical-band word
    `W ∈ criticalBandWords (10 * t)` OUTSIDE `criticalCommonPrefixWords (10 * t) (3 * t)` such that:
    for EVERY distinct rotation pair `rotL s W ≠ rotL s' W` (`s < s' < 10 * t`) sharing any prefix
    of length `p ≤ 10 * t`, we have `p < 3 * t` AND the G1.3 size inequality
    `2^(10 * t) - 3^(ones W) < 3^(10 * t - p) ≤ 6^(10 * t - p)` holds automatically without
    producing any contradiction (so the common-prefix size method CANNOT exclude `W`, even with an
    exact oracle for `D = 2^N - 3^r`). -/
theorem method_ceiling_outside_C_exists {t : Nat} (ht : 21 ≤ t) :
    ∃ W : List Bool,
      W ∈ criticalBandWords (10 * t) ∧
      W ∉ criticalCommonPrefixWords (10 * t) (3 * t) ∧
      W.length = 10 * t ∧
      3 ^ ones W < 2 ^ (10 * t) ∧
      10 * t < 2 * ones W ∧
      (∀ s s' p : Nat, s < s' → s' < 10 * t → rotL s W ≠ rotL s' W → p ≤ 10 * t →
        (∀ i < p, (rotL s W).getD i false = (rotL s' W).getD i false) →
        p < 3 * t ∧
        2 ^ (10 * t) - 3 ^ ones W < 3 ^ (10 * t - p) ∧
        2 ^ (10 * t) - 3 ^ ones W ≤ 6 ^ (10 * t - p)) := by
  have h50 : 50 * t ^ 2 * 64 ^ t < 105 ^ t := by
    -- Induction from t = 21: at t = 21, 50*21^2 = 22050, (105/64)^21 > 32747!
    induction t with
    | zero => omega
    | succ k ih =>
      by_cases hk20 : k = 20
      · subst hk20
        -- 22050 * 64^21 < 105^21: 64^5 * 11 < 105^5 => (64^5 * 11)^4 * (64 * 1) < (105^5)^4 * 105?
        -- Better: 64^3 * 44 < 105^3 * 10 (11,534,336 < 11,576,250)!
        -- Raise to 7th power: 64^21 * 44^7 < 105^21 * 10^7; 44^7 = 319,277,809,664; 22050 * 10^7 = 220,500,000,000!
        have h3 : 64 ^ 3 * 44 < 105 ^ 3 * 10 := by decide
        have h2 : (64 ^ 3 * 44) * (64 ^ 3 * 44) < (105 ^ 3 * 10) * (105 ^ 3 * 10) :=
          Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h3 (by decide))
            (Nat.mul_lt_mul_of_pos_left h3 (by decide))
        have h4 : ((64 ^ 3 * 44) * (64 ^ 3 * 44)) * ((64 ^ 3 * 44) * (64 ^ 3 * 44)) <
            ((105 ^ 3 * 10) * (105 ^ 3 * 10)) * ((105 ^ 3 * 10) * (105 ^ 3 * 10)) :=
          Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h2 (by decide))
            (Nat.mul_lt_mul_of_pos_left h2 (by decide))
        have h6 : ((64 ^ 3 * 44) * (64 ^ 3 * 44)) * ((64 ^ 3 * 44) * (64 ^ 3 * 44)) *
            ((64 ^ 3 * 44) * (64 ^ 3 * 44)) <
            ((105 ^ 3 * 10) * (105 ^ 3 * 10)) * ((105 ^ 3 * 10) * (105 ^ 3 * 10)) *
            ((105 ^ 3 * 10) * (105 ^ 3 * 10)) :=
          Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h4 (by decide))
            (Nat.mul_lt_mul_of_pos_left h2 (by decide))
        have h7 : ((64 ^ 3 * 44) * (64 ^ 3 * 44)) * ((64 ^ 3 * 44) * (64 ^ 3 * 44)) *
            ((64 ^ 3 * 44) * (64 ^ 3 * 44)) * (64 ^ 3 * 44) <
            ((105 ^ 3 * 10) * (105 ^ 3 * 10)) * ((105 ^ 3 * 10) * (105 ^ 3 * 10)) *
            ((105 ^ 3 * 10) * (105 ^ 3 * 10)) * (105 ^ 3 * 10) :=
          Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h6 (by decide))
            (Nat.mul_lt_mul_of_pos_left h3 (by decide))
        have hpow7 : ∀ a b : Nat,
            ((a * b) * (a * b)) * ((a * b) * (a * b)) * ((a * b) * (a * b)) * (a * b) =
              ((a * a) * (a * a) * (a * a) * a) * ((b * b) * (b * b) * (b * b) * b) := by
          intro a b; ac_rfl
        have h64_6 : 64 ^ 3 * 64 ^ 3 = 64 ^ 6 := (Nat.pow_add 64 3 3).symm
        have h64_21 : (64 ^ 3 * 64 ^ 3) * (64 ^ 3 * 64 ^ 3) * (64 ^ 3 * 64 ^ 3) * 64 ^ 3 =
            64 ^ 21 := by
          rw [h64_6, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
        have h105_6 : 105 ^ 3 * 105 ^ 3 = 105 ^ 6 := (Nat.pow_add 105 3 3).symm
        have h105_21 : (105 ^ 3 * 105 ^ 3) * (105 ^ 3 * 105 ^ 3) * (105 ^ 3 * 105 ^ 3) * 105 ^ 3 =
            105 ^ 21 := by
          rw [h105_6, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
        have h44 : (44 * 44) * (44 * 44) * (44 * 44) * 44 = 44 ^ 7 := by decide
        have h10 : (10 * 10) * (10 * 10) * (10 * 10) * 10 = 10 ^ 7 := by decide
        rw [hpow7 (64 ^ 3) 44, hpow7 (105 ^ 3) 10, h64_21, h105_21, h44, h10] at h7
        have hcoef : 50 * 21 ^ 2 * 10 ^ 7 ≤ 44 ^ 7 := by decide
        have hmul := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (64 ^ 21) hcoef) h7
        have hre : 64 ^ 21 * (50 * 21 ^ 2 * 10 ^ 7) = (50 * 21 ^ 2 * 64 ^ 21) * 10 ^ 7 := by ac_rfl
        rw [hre] at hmul
        by_cases hge : 105 ^ 21 ≤ 50 * 21 ^ 2 * 64 ^ 21
        · exfalso; have := Nat.mul_le_mul_right (10 ^ 7) hge; omega
        · omega
      · have hih := ih (by omega)
        have hstep_sq : (k + 1) ^ 2 * 64 ≤ k ^ 2 * 105 := by
          rw [Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_one]
          have h1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          rw [h1]
          have h2 : 41 * (k * k) ≥ 64 * (2 * k + 1) := by
            have hk21 : 21 ≤ k := by omega
            have hsq : 21 * k ≤ k * k := Nat.mul_le_mul_right k hk21
            omega
          omega
        rw [Nat.pow_succ 64 k, Nat.pow_succ 105 k]
        calc 50 * (k + 1) ^ 2 * (64 ^ k * 64)
          _ = 50 * ((k + 1) ^ 2 * 64) * 64 ^ k := by ac_rfl
          _ ≤ 50 * (k ^ 2 * 105) * 64 ^ k :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 50 hstep_sq)
          _ = (50 * k ^ 2 * 64 ^ k) * 105 := by ac_rfl
          _ < 105 ^ k * 105 := Nat.mul_lt_mul_of_pos_right hih (by decide)
  have hthin := (criticalCommonPrefix_exp_thin_in_critBand_10t (by omega : 1 ≤ t)).1
  have hband_pos : 0 < (criticalBandWords (10 * t)).length := by
    have h210 := criticalBand_10t_card_ge (by omega : 1 ≤ t)
    have hp : 0 < 210 ^ t := Nat.pow_pos (by decide)
    omega
  have hcard_lt : (criticalCommonPrefixWords (10 * t) (3 * t)).length <
      (criticalBandWords (10 * t)).length := by
    have hlt_mul : (criticalCommonPrefixWords (10 * t) (3 * t)).length * 105 ^ t <
        (criticalBandWords (10 * t)).length * 105 ^ t := by
      have h1 := Nat.mul_lt_mul_of_pos_right h50 hband_pos
      have h2 : 105 ^ t * (criticalBandWords (10 * t)).length =
          (criticalBandWords (10 * t)).length * 105 ^ t := Nat.mul_comm _ _
      omega
    by_cases hge : (criticalBandWords (10 * t)).length ≤
        (criticalCommonPrefixWords (10 * t) (3 * t)).length
    · exfalso; have := Nat.mul_le_mul_right (105 ^ t) hge; omega
    · omega
  have hnd_band : ListNodupP (criticalBandWords (10 * t)) :=
    listNodupP_filter _ _ (allWords_props (10 * t)).2.1
  obtain ⟨W, hW_band, hW_not⟩ :=
    exists_mem_not_mem_of_length_lt (criticalBandWords (10 * t))
      (criticalCommonPrefixWords (10 * t) (3 * t)) hnd_band hcard_lt
  rcases List.mem_filter.mp hW_band with ⟨hW_all, hW_cond⟩
  have hW_len : W.length = 10 * t := ((allWords_props (10 * t)).2.2 W).mp hW_all
  rcases Bool.and_eq_true_iff.mp hW_cond with ⟨h3lt2_b, hlt2r_b⟩
  have h3lt2 : 3 ^ ones W < 2 ^ (10 * t) := of_decide_eq_true h3lt2_b
  have hlt2r : 10 * t < 2 * ones W := of_decide_eq_true hlt2r_b
  refine ⟨W, hW_band, hW_not, hW_len, h3lt2, hlt2r, ?_⟩
  intro s s' p hss' hs'N hrot_ne hp hag
  have hp_lt : p < 3 * t := by
    by_cases hge : 3 * t ≤ p
    · exfalso
      have hag3 : ∀ i < 3 * t, (rotL s W).getD i false = (rotL s' W).getD i false :=
        fun i hi => hag i (by omega)
      have hhas : hasDistinctRotPrefix (10 * t) (3 * t) W = true :=
        hasDistinctRotPrefix_iff.mpr ⟨s, s', hss', hs'N, hrot_ne, hag3⟩
      have hcrit : W ∈ criticalWords (10 * t) :=
        List.mem_filter.mpr ⟨hW_all, decide_eq_true h3lt2⟩
      exact hW_not (List.mem_filter.mpr ⟨hcrit, hhas⟩)
    · omega
  have h2lt3 : 2 ^ (10 * t) < 3 ^ (7 * t) := by
    have hbase : 2 ^ 10 < 3 ^ 7 := by decide
    rw [Nat.pow_mul 2 10 t, Nat.pow_mul 3 7 t]
    have hgen : ∀ m : Nat, 1 ≤ m → (2 ^ 10) ^ m < (3 ^ 7) ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; rw [Nat.zero_add, Nat.pow_one, Nat.pow_one]; exact hbase
        · have hih := ih (by omega)
          rw [Nat.pow_succ (2 ^ 10) k, Nat.pow_succ (3 ^ 7) k]
          exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hih (by decide : 0 < 2 ^ 10))
            (Nat.mul_lt_mul_of_pos_left hbase (Nat.pow_pos (by decide)))
    exact hgen t (by omega)
  have h3_le : 3 ^ (7 * t) ≤ 3 ^ (10 * t - p) := Nat.pow_le_pow_right (by decide) (by omega)
  have hD_lt_2 : 2 ^ (10 * t) - 3 ^ ones W < 2 ^ (10 * t) := by
    have h3pos : 1 ≤ 3 ^ ones W := Nat.pow_pos (by decide)
    omega
  have hD_lt_3 : 2 ^ (10 * t) - 3 ^ ones W < 3 ^ (10 * t - p) :=
    Nat.lt_of_lt_of_le (Nat.lt_trans hD_lt_2 h2lt3) h3_le
  have h3_le_6 : 3 ^ (10 * t - p) ≤ 6 ^ (10 * t - p) := Nat.pow_le_pow_left (by decide) _
  exact ⟨hp_lt, hD_lt_3, Nat.le_trans (Nat.le_of_lt hD_lt_3) h3_le_6⟩

/-! ### Counterexample Model B2: Exact Positive Integer `3n + d` Cycles for Every Critical Word -/

/-- Odd-modulus Collatz map `T_d(n) = n / 2` if even, `(3 * n + d) / 2` if odd. -/
def Td (d n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + d) / 2

/-- `k`-fold iterate of `Td d`. -/
def iterTd (d : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterTd d k (Td d n)

private theorem wordC_rotL_one_step (w : List Bool) (hw : 1 ≤ w.length) (h3lt2 : 3 ^ ones w < 2 ^ w.length) :
    match w with
    | [] => True
    | false :: _ => 2 * wordC (rotL 1 w) = wordC w
    | true :: _ => 2 * wordC (rotL 1 w) = 3 * wordC w + (2 ^ w.length - 3 ^ ones w) := by
  cases w with
  | nil => simp only [List.length_nil] at hw; omega
  | cons b ws =>
    have hrot : rotL 1 (b :: ws) = ws ++ [b] := by
      have h := rotL_append_left [b] ws
      simpa using h
    rw [hrot]
    cases b with
    | false =>
      rw [wordC_append]
      simp only [wordC, ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.pow_zero,
        Nat.one_mul, Nat.mul_zero, Nat.add_zero]
    | true =>
      rw [wordC_append]
      simp only [wordC, ones, ↓reduceIte, Nat.add_zero, Nat.pow_zero, Nat.pow_one, Nat.mul_zero,
        Nat.mul_one, List.length_cons] at h3lt2 ⊢
      rw [Nat.pow_succ 2 ws.length, Nat.add_comm 1 (ones ws), Nat.pow_succ 3 (ones ws)] at h3lt2 ⊢
      omega

/-- **Theorem B2 (Exact Positive-Integer `3n + d` Counterexample Realization)**:
    For EVERY critical word `W` (`1 ≤ ones W`, `3^(ones W) < 2^W.length`) — in particular for
    EVERY word `W` outside `C(10t, 3t)` produced by Theorem B1 — letting `D = 2^|W| - 3^(ones W)`,
    `g = gcd D (wordC W)`, `d = D / g`, and `x0 = wordC W / g`, we get an odd modulus `d ≥ 1` and
    a positive integer `x0 ≥ 1` closing an exact cycle `iterTd d W.length x0 = x0` of `3n + d`
    with exact parity word `W`, exact denominator `D`, and `D ∣ d * rotDiff W s t` for all `s, t`. -/
theorem counterexample_model_3n_plus_d_cycle {W : List Bool}
    (hones : 1 ≤ ones W) (h3lt2 : 3 ^ ones W < 2 ^ W.length) :
    let D := 2 ^ W.length - 3 ^ ones W
    let g := Nat.gcd D (wordC W)
    let d := D / g
    let x0 := wordC W / g
    1 ≤ d ∧ d % 2 = 1 ∧ 1 ≤ x0 ∧
    (∀ s : Nat, D * iterTd d s x0 = d * wordC (rotL s W)) ∧
    iterTd d W.length x0 = x0 ∧
    (∀ s : Nat, s < W.length → iterTd d s x0 % 2 = if W.getD s false then 1 else 0) ∧
    (∀ s t : Nat, ((D : Nat) : Int) ∣ (d : Int) * rotDiff W s t) := by
  intro D g d x0
  have hWpos : 1 ≤ W.length := by have := ones_le_length W; omega
  have hD_pos : 1 ≤ D := by dsimp only [D]; omega
  have hD_odd : D % 2 = 1 := by
    have h2e : 2 ^ W.length % 2 = 0 := by
      have : 2 ∣ 2 ^ W.length := ⟨2 ^ (W.length - 1), by
        conv => lhs; rw [show W.length = (W.length - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
      exact Nat.mod_eq_zero_of_dvd this
    have h3o := pow3_odd (ones W)
    dsimp only [D]; omega
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ hD_pos
  have hgD : g * d = D := Nat.mul_div_cancel' (Nat.gcd_dvd_left D (wordC W))
  have hgC : g * x0 = wordC W := Nat.mul_div_cancel' (Nat.gcd_dvd_right D (wordC W))
  have hd_pos : 1 ≤ d := by
    by_cases h0 : d = 0
    · rw [h0, Nat.mul_zero] at hgD; omega
    · exact Nat.pos_of_ne_zero h0
  have hd_odd : d % 2 = 1 := by
    by_cases h0 : d % 2 = 0
    · exfalso
      have hmul : (g * d) % 2 = 1 := by rw [hgD]; exact hD_odd
      rw [Nat.mul_mod, h0, Nat.mul_zero] at hmul
      omega
    · omega
  have hC_pos : 1 ≤ wordC W := wordC_pos_of_ones_pos hones
  have hx0_pos : 1 ≤ x0 := by
    by_cases h0 : x0 = 0
    · rw [h0, Nat.mul_zero] at hgC; omega
    · exact Nat.pos_of_ne_zero h0
  have hstep_eq : ∀ s : Nat, D * iterTd d s x0 = d * wordC (rotL s W) := by
    intro s
    have hgen : ∀ k : Nat, D * iterTd d k x0 = d * wordC (rotL k W) := by
      intro k
      induction k with
      | zero =>
        simp only [iterTd, rotL_zero]
        have h1 : g * (D * x0) = g * (d * wordC W) := by
          calc g * (D * x0) = D * (g * x0) := by ac_rfl
            _ = D * wordC W := by rw [hgC]
            _ = (g * d) * wordC W := by rw [hgD]
            _ = g * (d * wordC W) := Nat.mul_assoc g d (wordC W)
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) h1
      | succ k ih =>
        have hiter_sr : iterTd d (k + 1) x0 = Td d (iterTd d k x0) := by
          have hadd : ∀ a b n, iterTd d (a + b) n = iterTd d b (iterTd d a n) := by
            intro a
            induction a with
            | zero => intro b n; simp [iterTd]
            | succ a iha => intro b n; rw [Nat.succ_add, iterTd, iha b (Td d n), iterTd]
          exact hadd k 1 x0
        rw [hiter_sr]
        have hrot_step : rotL (k + 1) W = rotL 1 (rotL k W) := (rotL_add 1 k W).symm
        rw [hrot_step]
        have hlen_k : (rotL k W).length = W.length := rotL_length k W
        have hones_k : ones (rotL k W) = ones W := ones_rotL k W
        have hws := wordC_rotL_one_step (rotL k W) (by omega) (by rw [hlen_k, hones_k]; exact h3lt2)
        cases hwk : rotL k W with
        | nil => rw [hwk] at hlen_k; simp only [List.length_nil] at hlen_k; omega
        | cons b bs =>
          rw [hwk] at hws ih
          cases b with
          | false =>
            have hC_even : wordC (false :: bs) % 2 = 0 := by simp [wordC]
            have hx_even : iterTd d k x0 % 2 = 0 := by
              have hmod := congrArg (· % 2) ih
              dsimp only at hmod
              rw [Nat.mul_mod D, Nat.mul_mod d, hD_odd, hC_even] at hmod
              omega
            have hTd : 2 * Td d (iterTd d k x0) = iterTd d k x0 := by
              unfold Td; simp only [hx_even, ↓reduceIte]; omega
            have h2mul : 2 * (D * Td d (iterTd d k x0)) = 2 * (d * wordC (rotL 1 (false :: bs))) := by
              calc 2 * (D * Td d (iterTd d k x0)) = D * (2 * Td d (iterTd d k x0)) := by ac_rfl
                _ = D * iterTd d k x0 := by rw [hTd]
                _ = d * wordC (false :: bs) := ih
                _ = d * (2 * wordC (rotL 1 (false :: bs))) := by rw [hws]
                _ = 2 * (d * wordC (rotL 1 (false :: bs))) := by ac_rfl
            exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2mul
          | true =>
            have hC_odd : wordC (true :: bs) % 2 = 1 := by
              simp only [wordC]
              have ho := pow3_odd (ones bs)
              omega
            have hx_odd : iterTd d k x0 % 2 = 1 := by
              have hmod := congrArg (· % 2) ih
              dsimp only at hmod
              rw [Nat.mul_mod D, Nat.mul_mod d, hD_odd, hd_odd, hC_odd] at hmod
              omega
            have hTd : 2 * Td d (iterTd d k x0) = 3 * iterTd d k x0 + d := by
              unfold Td
              have hne0 : ¬ (iterTd d k x0 % 2 = 0) := by omega
              simp only [hne0, ↓reduceIte]
              omega
            have hD_eq : 2 ^ (true :: bs).length - 3 ^ ones (true :: bs) = D := by
              rw [← hwk, hlen_k, hones_k]
            rw [hD_eq] at hws
            have h2mul : 2 * (D * Td d (iterTd d k x0)) = 2 * (d * wordC (rotL 1 (true :: bs))) := by
              calc 2 * (D * Td d (iterTd d k x0)) = D * (2 * Td d (iterTd d k x0)) := by ac_rfl
                _ = D * (3 * iterTd d k x0 + d) := by rw [hTd]
                _ = 3 * (D * iterTd d k x0) + d * D := by rw [Nat.mul_add]; congr 1 <;> ac_rfl
                _ = 3 * (d * wordC (true :: bs)) + d * D := by rw [ih]
                _ = d * (3 * wordC (true :: bs) + D) := by rw [Nat.mul_add]; congr 1 <;> ac_rfl
                _ = d * (2 * wordC (rotL 1 (true :: bs))) := by rw [hws]
                _ = 2 * (d * wordC (rotL 1 (true :: bs))) := by ac_rfl
            exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2mul
    exact hgen s
  have hcyc_W : iterTd d W.length x0 = x0 := by
    have hN := hstep_eq W.length
    have h0 := hstep_eq 0
    rw [← rotL_mod W.length W, Nat.mod_self, rotL_zero] at hN
    simp only [iterTd, rotL_zero] at h0
    have heq : D * iterTd d W.length x0 = D * x0 := hN.trans h0.symm
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) heq
  have hpar_W : ∀ s < W.length, iterTd d s x0 % 2 = if W.getD s false then 1 else 0 := by
    intro s hs
    have hEq := hstep_eq s
    have h0_rot : (rotL s W).length = W.length := rotL_length s W
    cases hwk : rotL s W with
    | nil => rw [hwk] at h0_rot; simp only [List.length_nil] at h0_rot; omega
    | cons b bs =>
      have hb_eq : b = W.getD s false := by
        have hg := getElem_rotL s W 0 (by rw [hwk]; simp)
        simp only [hwk, List.getElem_cons_zero, Nat.zero_add, Nat.mod_eq_of_lt hs] at hg
        rw [getD_eq_getElem_of_lt W s hs]
        exact hg
      rw [hwk] at hEq
      have hmod := congrArg (· % 2) hEq
      dsimp only at hmod
      rw [Nat.mul_mod D, Nat.mul_mod d, hD_odd, hd_odd] at hmod
      rw [← hb_eq]
      cases b with
      | false =>
        have hCe : wordC (false :: bs) % 2 = 0 := by simp [wordC]
        rw [hCe] at hmod; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      | true =>
        have hCo : wordC (true :: bs) % 2 = 1 := by
          simp only [wordC]; have := pow3_odd (ones bs); omega
        rw [hCo] at hmod; simp only [↓reduceIte]; omega
  have hdvd_rot : ∀ s t : Nat, ((D : Nat) : Int) ∣ (d : Int) * rotDiff W s t := by
    intro s t
    refine ⟨(iterTd d s x0 : Int) - (iterTd d t x0 : Int), ?_⟩
    unfold rotDiff
    have hs := hstep_eq s
    have ht := hstep_eq t
    have hsI : (d : Int) * (wordC (rotL s W) : Int) = (D : Int) * (iterTd d s x0 : Int) := by
      rw [← Int.ofNat_mul, ← Int.ofNat_mul, hs]
    have htI : (d : Int) * (wordC (rotL t W) : Int) = (D : Int) * (iterTd d t x0 : Int) := by
      rw [← Int.ofNat_mul, ← Int.ofNat_mul, ht]
    rw [Int.mul_sub, Int.mul_sub, hsI, htI]
  exact ⟨hd_pos, hd_odd, hx0_pos, hstep_eq, hcyc_W, hpar_W, hdvd_rot⟩

/-! ### Counterexample Model B3: Exact Primitive Signed `3n + 1` 11-Cycle `x0 = -17` Outside `C(11, 5)` -/

/-- Exact signed Collatz map `3n + 1` on `ℤ` (`d = 1` literally). -/
def TInt (z : Int) : Int :=
  if z % 2 = 0 then z / 2 else (3 * z + 1) / 2

def iterTInt : Nat → Int → Int
  | 0, z => z
  | k + 1, z => iterTInt k (TInt z)

/-- Parity word of the primitive signed `3n + 1` 11-cycle starting at `x0 = -17` (`|D| = 139`). -/
def W17 : List Bool :=
  [true, true, true, true, false, true, true, true, false, false, false]

/-- **Theorem B3 (Exact Signed `3n + 1` Counterexample Model Outside `C(11, 5)`)**:
    On `ℤ` with the exact `3n + 1` map (`d = 1`), `x0 = -17` closes a primitive 11-cycle with
    parity word `W17`, `3^(ones W17) - 2^(W17.length) = 139`, satisfying rotation-difference
    divisibility `(139 : Int) ∣ rotDiff W17 s t` for all `s, t < 11`, YET sitting strictly outside
    `C(11, 5)` (`lcp_cyc(W17) = 4`, so `139 < 3^(11 - 4) = 2187`). This formally demonstrates that
    the common-prefix / rotation-difference method cannot refute integer `3n + 1` cycles outside `C`
    without using the positive-side sign `2^N > 3^r` (and quadratic character `D % 8 ∈ {5, 7}`). -/
theorem counterexample_model_signed_3n_plus_1_neg17 :
    iterTInt 11 (-17) = -17 ∧
    (∀ k : Nat, 1 ≤ k → k < 11 → iterTInt k (-17) ≠ -17) ∧
    (∀ j : Nat, j < 11 → decide (iterTInt j (-17) % 2 = 1) = W17.getD j false) ∧
    3 ^ ones W17 - 2 ^ W17.length = 139 ∧
    (∀ s : Nat, s < 11 → ∀ t : Nat, t < 11 → (139 : Int) ∣ rotDiff W17 s t) ∧
    (∀ s : Nat, s < 11 → ∀ t : Nat, t < 11 → s < t →
      agreePrefix 5 (rotL s W17) (rotL t W17) = false) ∧
    W17 ∉ commonPrefixWords 11 5 := by
  have h1 : iterTInt 11 (-17) = -17 := by decide
  have h2 : ∀ k : Nat, 1 ≤ k → k < 11 → iterTInt k (-17) ≠ -17 := by
    intro k hk1 hk11
    have hc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by
      omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h3 : ∀ j : Nat, j < 11 → decide (iterTInt j (-17) % 2 = 1) = W17.getD j false := by
    intro j hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by
      omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h4 : 3 ^ ones W17 - 2 ^ W17.length = 139 := by decide
  have h5_all : ((List.range 11).all fun s => (List.range 11).all fun t =>
      rotDiff W17 s t % 139 == 0) = true := by decide
  have h5 : ∀ s < 11, ∀ t < 11, (139 : Int) ∣ rotDiff W17 s t := by
    intro s hs t ht
    have h1' := (List.all_eq_true.mp h5_all) s (List.mem_range.mpr hs)
    have h2' := (List.all_eq_true.mp h1') t (List.mem_range.mpr ht)
    have hmod0 : rotDiff W17 s t % 139 = 0 := by simpa using h2'
    exact Int.dvd_of_emod_eq_zero hmod0
  have h6_all : ((List.range 11).all fun s => (List.range 11).all fun t =>
      if s < t then !agreePrefix 5 (rotL s W17) (rotL t W17) else true) = true := by decide
  have h6 : ∀ s < 11, ∀ t < 11, s < t → agreePrefix 5 (rotL s W17) (rotL t W17) = false := by
    intro s hs t ht hst
    have h1' := (List.all_eq_true.mp h6_all) s (List.mem_range.mpr hs)
    have h2' := (List.all_eq_true.mp h1') t (List.mem_range.mpr ht)
    simp only [hst, ↓reduceIte, Bool.not_eq_true'] at h2'
    exact h2'
  have h7 : W17 ∉ commonPrefixWords 11 5 := by
    intro hmem
    rcases List.mem_filter.mp hmem with ⟨_, hhas⟩
    obtain ⟨s, t, hst, ht11, _, hag⟩ := hasDistinctRotPrefix_iff.mp hhas
    have htrue : agreePrefix 5 (rotL s W17) (rotL t W17) = true := (agreePrefix_iff 5 _ _).mpr hag
    have hfalse := h6 s (by omega) t ht11 hst
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end CollatzResearch.CyclePrefixObstructions
