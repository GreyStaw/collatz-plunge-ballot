import CollatzResearch.QuotientRingCyclotomicAndFareyWitness
import CollatzResearch.EffectiveABCBridgeAndHalf2NoGo

/-!
# Stage 4 Line S4-B1: `ℤ[U]` Radical Ideal Membership Equivalence & `3n+1` vs `3n-1` Sign/Embedding Rigidity

Pure `Init` Lean 4.14.0 formalization (zero Mathlib, zero `sorryAx`, zero custom axioms,
zero `native_decide`, zero large-range enumeration) of:
1. Lightweight univariate integer polynomial ring `IntPoly := List Int` (`ℤ[U]`) with canonical
   trailing-zero normalization `polyTrim`, coefficient extensionality, evaluation homomorphism
   `intPolyEvalZ` (avoiding collision with `CollatzResearch.polyEvalZ` in Module 64), and monic
   Euclidean division `polyDivRemXPowSubZ` by `U^S - c` (`1 ≤ S`) with remainder uniqueness.
2. **Theorem B1.1 (`polyQZ_diff_waveSum_and_D_in_ideal`)**:
   Unconditional `ℤ[U]` ideal identity `polyQZ bs - [2 * waveSum bs] = Ap * (U^k - 3) + B0 * (U^S - 2)`
   with `AllNonnegZ Ap` (and `2 ≤ polyCoeff Ap 0` for `2 ≤ S`), plus the resultant norm identity
   `AD * (U^k - 3) - BD * (U^S - 2) = [2^k - 3^S]`.
3. **Theorem B1.2 (`ideal_membership_waveSum_iff`)**:
   Exact three-way equivalence `D_abs ∣ waveSum bs ↔ InIdeal2Z (U^k - 3) (U^S - 2) (polyQZ bs) ↔ ∀ i < S, (D_abs : Int) ∣ polyCoeff P_bs i`
   for all coprime `(k, S)` (`1 ≤ D_abs`, covering `D = 1`, `3n+1`, and `3n-1`).
4. **Theorem B1.3 (`canonical_quotient_rigidity_3n1_vs_3nm1`)**:
   Constant-term relation `2 * B(0) = -3 * A(0)`, strict positivity `0 < P_bs[i]` for all `i < S`,
   and canonical quotient sign dichotomy separating `3n+1` (`bar_A > 0`, `bar_B(0) < 0`) from
   `3n-1` (`bar_A < 0`, `bar_B(0) > 0`).
5. **Theorem B1.4 (`real_embedding_eval_rigidity_3n1_vs_3nm1`)**:
   Pure-`Nat` real-embedding evaluation `evalHomNat R_bs (S - 1) a b` separating `S = 1` equality
   from `2 ≤ S` strict `>` (`3n+1`) vs `<` (`3n-1`) via explicit Bernoulli rational sandwiches.
6. **Theorem B1.5 (`s4_b1_live_witnesses_and_nogo_separation`)**:
   Verified live witnesses (`3n+1` `n=1`, `3n-1` `n=5` and `n=17`) and non-divisible block-list
   obstruction (`[(1,1),(2,1)]`, `D=5 ∤ 29`) bypassing Module 55 and Module 63 scalar No-Go witnesses.
-/

namespace CollatzResearch

/-! ## Part 1: Pure-`Init` `ℤ[U]` (`IntPoly`) Infrastructure -/

/-- Univariate integer polynomials in little-endian coefficient order. -/
abbrev IntPoly := List Int

/-- Canonical trailing-zero normalization for `IntPoly`. -/
def polyTrim : List Int → IntPoly
  | [] => []
  | c :: cs =>
      let t := polyTrim cs
      if t.isEmpty && c == 0 then [] else c :: t

/-- Coefficient of `U^i` in `p`. -/
def polyCoeff (p : IntPoly) (i : Nat) : Int := p.getD i 0

/-- Raw pointwise addition without trimming. -/
private def polyAddRaw : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAddRaw p q

/-- Canonical polynomial addition in `ℤ[U]`. -/
def polyAddZ (p q : IntPoly) : IntPoly := polyTrim (polyAddRaw p q)

/-- Canonical polynomial negation in `ℤ[U]`. -/
def polyNegZ (p : IntPoly) : IntPoly := polyTrim (p.map (- ·))

/-- Canonical polynomial subtraction in `ℤ[U]`. -/
def polySubZ (p q : IntPoly) : IntPoly := polyAddZ p (polyNegZ q)

/-- Canonical scalar multiplication in `ℤ[U]`. -/
def polyScaleZ (c : Int) (p : IntPoly) : IntPoly :=
  if c == 0 then [] else polyTrim (p.map (c * ·))

/-- Raw polynomial multiplication without trimming. -/
private def polyMulRaw : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => polyAddRaw (q.map (a * ·)) (0 :: polyMulRaw p q)

/-- Canonical polynomial multiplication in `ℤ[U]`. -/
def polyMulZ (p q : IntPoly) : IntPoly := polyTrim (polyMulRaw p q)

/-- Monomial `c * U^deg`. -/
def polyMonomialZ (deg : Nat) (c : Int) : IntPoly :=
  if c == 0 then [] else List.replicate deg 0 ++ [c]

/-- Binomial `U^n - c`. -/
def polyXPowSubZ (n : Nat) (c : Int) : IntPoly :=
  polySubZ (polyMonomialZ n 1) [c]

/-- Horner integer evaluation of `IntPoly` at `x : Int`. -/
def intPolyEvalZ : IntPoly → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * intPolyEvalZ cs x

/-- Polynomial quotient `∑_{j=0}^{m-1} c^{m-1-j} X^j` satisfying `powDiffQuotZ X c m * (X - [c]) = X^m - [c^m]`. -/
def powDiffQuotZ (X : IntPoly) (c : Int) : Nat → IntPoly
  | 0 => []
  | m + 1 => polyAddZ (polyScaleZ (c ^ m) [1]) (polyMulZ X (powDiffQuotZ X c m))

/-- Two-generator ideal membership `p ∈ (f, g) ⊆ ℤ[U]`. -/
def InIdeal2Z (f g p : IntPoly) : Prop :=
  ∃ A B : IntPoly, polyAddZ (polyMulZ A f) (polyMulZ B g) = polyTrim p

/-- Every stored coefficient of `p` is non-negative. -/
def AllNonnegZ (p : IntPoly) : Prop := ∀ c ∈ p, (0 : Int) ≤ c

/-! ### Coefficient & Trimming Lemmas -/

private theorem polyCoeff_nil (i : Nat) : polyCoeff [] i = 0 := by
  simp [polyCoeff]

private theorem polyCoeff_cons_zero (c : Int) (cs : IntPoly) :
    polyCoeff (c :: cs) 0 = c := by
  simp [polyCoeff]

private theorem polyCoeff_cons_succ (c : Int) (cs : IntPoly) (i : Nat) :
    polyCoeff (c :: cs) (i + 1) = polyCoeff cs i := by
  simp [polyCoeff]

private theorem polyCoeff_eq_zero_of_length_le :
    ∀ (p : IntPoly) (i : Nat), p.length ≤ i → polyCoeff p i = 0
  | [], _, _ => by simp [polyCoeff]
  | _ :: cs, 0, hlen => by simp at hlen
  | _ :: cs, i + 1, hlen => by
      simp only [List.length_cons] at hlen
      rw [polyCoeff_cons_succ]
      exact polyCoeff_eq_zero_of_length_le cs i (by omega)

private theorem polyCoeff_polyTrim :
    ∀ (p : IntPoly) (i : Nat), polyCoeff (polyTrim p) i = polyCoeff p i
  | [], _ => rfl
  | c :: cs, i => by
      dsimp only [polyTrim]
      by_cases h : (polyTrim cs).isEmpty && c == 0
      · rw [if_pos h]
        have hnil : polyTrim cs = [] := by
          cases ht : polyTrim cs <;> simp [ht] at h
          rfl
        have hc : c = 0 := by
          cases ht : polyTrim cs <;> simp [ht] at h
          exact h
        cases i with
        | zero => simp [polyCoeff, hc]
        | succ i' =>
          rw [polyCoeff_nil, polyCoeff_cons_succ, ← polyCoeff_polyTrim cs i', hnil, polyCoeff_nil]
      · rw [if_neg h]
        cases i with
        | zero => simp [polyCoeff]
        | succ i' => rw [polyCoeff_cons_succ, polyCoeff_cons_succ, polyCoeff_polyTrim cs i']

private theorem polyTrim_length_le :
    ∀ (p : IntPoly), (polyTrim p).length ≤ p.length
  | [] => Nat.le_refl 0
  | c :: cs => by
      dsimp only [polyTrim]
      split
      · simp
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (polyTrim_length_le cs)

private theorem polyTrim_idem :
    ∀ (p : IntPoly), polyTrim (polyTrim p) = polyTrim p
  | [] => rfl
  | c :: cs => by
      dsimp only [polyTrim]
      by_cases h : (polyTrim cs).isEmpty && c == 0
      · rw [if_pos h]; rfl
      · rw [if_neg h]
        dsimp only [polyTrim]
        rw [polyTrim_idem cs]
        rw [if_neg h]

private theorem polyTrim_eq_nil_iff :
    ∀ (p : IntPoly), polyTrim p = [] ↔ ∀ i : Nat, polyCoeff p i = 0
  | [] => by simp [polyTrim, polyCoeff]
  | c :: cs => by
      constructor
      · intro htrim i
        rw [← polyCoeff_polyTrim (c :: cs) i, htrim, polyCoeff_nil]
      · intro hall
        have hc : c = 0 := by simpa [polyCoeff] using hall 0
        have hcs : ∀ i : Nat, polyCoeff cs i = 0 := fun i => by
          simpa [polyCoeff] using hall (i + 1)
        have hnil : polyTrim cs = [] := (polyTrim_eq_nil_iff cs).mpr hcs
        dsimp only [polyTrim]
        have hcond : (polyTrim cs).isEmpty && c == 0 := by simp [hnil, hc]
        rw [if_pos hcond]

private theorem polyTrim_eq_iff :
    ∀ (p q : IntPoly), polyTrim p = polyTrim q ↔ ∀ i : Nat, polyCoeff p i = polyCoeff q i
  | p, q => by
      constructor
      · intro h i
        rw [← polyCoeff_polyTrim p i, h, polyCoeff_polyTrim q i]
      · intro hall
        induction p generalizing q with
        | nil =>
          have hq : ∀ i : Nat, polyCoeff q i = 0 := fun i => (hall i).symm.trans (polyCoeff_nil i)
          exact ((polyTrim_eq_nil_iff q).mpr hq).symm
        | cons a p' ih =>
          by_cases hpa : polyTrim (a :: p') = []
          · rw [hpa]
            have hp0 : ∀ i : Nat, polyCoeff (a :: p') i = 0 := (polyTrim_eq_nil_iff (a :: p')).mp hpa
            have hq0 : ∀ i : Nat, polyCoeff q i = 0 := fun i => (hall i).symm.trans (hp0 i)
            exact ((polyTrim_eq_nil_iff q).mpr hq0).symm
          · have hnot0 : ¬ ((polyTrim p').isEmpty && a == 0) := by
              intro hbad
              apply hpa
              dsimp only [polyTrim]
              rw [if_pos hbad]
            have hqne : q ≠ [] := by
              intro hqnil
              subst hqnil
              apply hpa
              exact (polyTrim_eq_nil_iff (a :: p')).mpr (fun i => (hall i).trans (polyCoeff_nil i))
            cases q with
            | nil => exact absurd rfl hqne
            | cons b q' =>
              have hab : a = b := by simpa [polyCoeff] using hall 0
              have hrest : ∀ i : Nat, polyCoeff p' i = polyCoeff q' i := fun i => by
                simpa [polyCoeff] using hall (i + 1)
              have iht := ih q' hrest
              have hnot0q : ¬ ((polyTrim q').isEmpty && b == 0) := by
                rw [← iht, ← hab]
                exact hnot0
              dsimp only [polyTrim]
              rw [if_neg hnot0, if_neg hnot0q, hab, iht]

private theorem polyTrim_last_ne_zero :
    ∀ (p : IntPoly), polyTrim p ≠ [] → polyCoeff p ((polyTrim p).length - 1) ≠ 0
  | [], hne => absurd rfl hne
  | c :: cs, hne => by
      dsimp only [polyTrim] at hne ⊢
      by_cases h : (polyTrim cs).isEmpty && c == 0
      · rw [if_pos h] at hne
        exact absurd rfl hne
      · rw [if_neg h] at hne ⊢
        cases ht : polyTrim cs with
        | nil =>
          have hc : c ≠ 0 := by
            intro hc0
            apply h
            simp [ht, hc0]
          simp [polyCoeff, hc]
        | cons d ds =>
          have hcs_ne : polyTrim cs ≠ [] := by rw [ht]; exact List.cons_ne_nil d ds
          have ih := polyTrim_last_ne_zero cs hcs_ne
          rw [ht] at ih
          change polyCoeff (c :: cs) (ds.length + 1) ≠ 0
          rw [polyCoeff_cons_succ]
          exact ih

private theorem polyCoeff_polyAddRaw :
    ∀ (p q : IntPoly) (i : Nat), polyCoeff (polyAddRaw p q) i = polyCoeff p i + polyCoeff q i
  | [], q, i => by simp [polyAddRaw, polyCoeff]
  | a :: p, [], i => by simp [polyAddRaw, polyCoeff]
  | a :: p, b :: q, 0 => by simp [polyAddRaw, polyCoeff]
  | a :: p, b :: q, i + 1 => by
      simp only [polyAddRaw]
      rw [polyCoeff_cons_succ, polyCoeff_cons_succ, polyCoeff_cons_succ]
      exact polyCoeff_polyAddRaw p q i

private theorem polyAddRaw_length_le :
    ∀ (p q : IntPoly), (polyAddRaw p q).length ≤ max p.length q.length
  | [], q => by simp [polyAddRaw]
  | a :: p, [] => by simp [polyAddRaw]
  | a :: p, b :: q => by
      simp only [polyAddRaw, List.length_cons]
      have ih := polyAddRaw_length_le p q
      omega

private theorem polyCoeff_map_neg :
    ∀ (p : IntPoly) (i : Nat), polyCoeff (p.map (- ·)) i = - polyCoeff p i
  | [], _ => by simp [polyCoeff]
  | c :: cs, 0 => by simp [polyCoeff]
  | c :: cs, i + 1 => by
      simp only [List.map_cons]
      rw [polyCoeff_cons_succ, polyCoeff_cons_succ]
      exact polyCoeff_map_neg cs i

private theorem polyCoeff_map_mul (a : Int) :
    ∀ (p : IntPoly) (i : Nat), polyCoeff (p.map (a * ·)) i = a * polyCoeff p i
  | [], _ => by simp [polyCoeff]
  | c :: cs, 0 => by simp [polyCoeff]
  | c :: cs, i + 1 => by
      simp only [List.map_cons]
      rw [polyCoeff_cons_succ, polyCoeff_cons_succ]
      exact polyCoeff_map_mul a cs i

private theorem polyCoeff_polyAddZ (p q : IntPoly) (i : Nat) :
    polyCoeff (polyAddZ p q) i = polyCoeff p i + polyCoeff q i := by
  rw [polyAddZ, polyCoeff_polyTrim, polyCoeff_polyAddRaw]

private theorem polyCoeff_polyNegZ (p : IntPoly) (i : Nat) :
    polyCoeff (polyNegZ p) i = - polyCoeff p i := by
  rw [polyNegZ, polyCoeff_polyTrim, polyCoeff_map_neg]

private theorem polyCoeff_polySubZ (p q : IntPoly) (i : Nat) :
    polyCoeff (polySubZ p q) i = polyCoeff p i - polyCoeff q i := by
  rw [polySubZ, polyCoeff_polyAddZ, polyCoeff_polyNegZ, Int.sub_eq_add_neg]

private theorem polyCoeff_polyScaleZ (c : Int) (p : IntPoly) (i : Nat) :
    polyCoeff (polyScaleZ c p) i = c * polyCoeff p i := by
  dsimp only [polyScaleZ]
  by_cases hc : c == 0
  · rw [if_pos hc]
    have hc0 : c = 0 := beq_iff_eq.mp hc
    simp [hc0, polyCoeff]
  · rw [if_neg hc, polyCoeff_polyTrim, polyCoeff_map_mul]

private theorem polyScaleZ_length_le (c : Int) (p : IntPoly) :
    (polyScaleZ c p).length ≤ p.length := by
  dsimp only [polyScaleZ]
  split
  · simp
  · exact Nat.le_trans (polyTrim_length_le _) (by simp)

private theorem polyAddZ_length_le (p q : IntPoly) :
    (polyAddZ p q).length ≤ max p.length q.length :=
  Nat.le_trans (polyTrim_length_le _) (polyAddRaw_length_le p q)

private theorem polyMulRaw_length_le :
    ∀ (p q : IntPoly), (polyMulRaw p q).length ≤ p.length + q.length
  | [], _ => by simp [polyMulRaw]
  | a :: p, q => by
      simp only [polyMulRaw, List.length_cons]
      have h1 := polyAddRaw_length_le (q.map (a * ·)) (0 :: polyMulRaw p q)
      have ih := polyMulRaw_length_le p q
      simp only [List.length_map, List.length_cons] at h1
      omega

private theorem polyMulZ_length_le (p q : IntPoly) :
    (polyMulZ p q).length ≤ p.length + q.length :=
  Nat.le_trans (polyTrim_length_le _) (polyMulRaw_length_le p q)

private theorem polyTrim_polyAddZ (p q : IntPoly) :
    polyTrim (polyAddZ p q) = polyAddZ p q := polyTrim_idem _

private theorem polyTrim_polyNegZ (p : IntPoly) :
    polyTrim (polyNegZ p) = polyNegZ p := polyTrim_idem _

private theorem polyTrim_polySubZ (p q : IntPoly) :
    polyTrim (polySubZ p q) = polySubZ p q := polyTrim_idem _

private theorem polyTrim_polyScaleZ (c : Int) (p : IntPoly) :
    polyTrim (polyScaleZ c p) = polyScaleZ c p := by
  dsimp only [polyScaleZ]
  split
  · rfl
  · exact polyTrim_idem _

private theorem polyTrim_polyMulZ (p q : IntPoly) :
    polyTrim (polyMulZ p q) = polyMulZ p q := polyTrim_idem _

private theorem polyTrim_polyMonomialZ (d : Nat) (c : Int) :
    polyTrim (polyMonomialZ d c) = polyMonomialZ d c := by
  dsimp only [polyMonomialZ]
  split
  · rfl
  · induction d with
    | zero =>
      rename_i hc
      simp [polyTrim, hc]
    | succ d ih =>
      simp only [List.replicate_succ, List.cons_append]
      dsimp only [polyTrim]
      rw [ih]
      have hne : ¬ ((List.replicate d (0 : Int) ++ [c]).isEmpty && (0 : Int) == 0) := by
        cases hrep : List.replicate d (0 : Int) <;> simp
      rw [if_neg hne]

private theorem polyTrim_polyXPowSubZ (n : Nat) (c : Int) :
    polyTrim (polyXPowSubZ n c) = polyXPowSubZ n c := polyTrim_idem _

private theorem polyEq_of_coeff {p q : IntPoly} (hp : polyTrim p = p) (hq : polyTrim q = q)
    (h : ∀ i : Nat, polyCoeff p i = polyCoeff q i) : p = q := by
  rw [← hp, ← hq]
  exact (polyTrim_eq_iff p q).mpr h

private theorem polyCoeff_polyMulRaw_cons (a : Int) (p q : IntPoly) :
    (polyCoeff (polyMulRaw (a :: p) q) 0 = a * polyCoeff q 0) ∧
    (∀ i : Nat, polyCoeff (polyMulRaw (a :: p) q) (i + 1) =
      a * polyCoeff q (i + 1) + polyCoeff (polyMulRaw p q) i) := by
  constructor
  · dsimp only [polyMulRaw]
    rw [polyCoeff_polyAddRaw, polyCoeff_map_mul, polyCoeff_cons_zero]
    omega
  · intro i
    dsimp only [polyMulRaw]
    rw [polyCoeff_polyAddRaw, polyCoeff_map_mul, polyCoeff_cons_succ]

private theorem polyCoeff_polyMulRaw_add_left :
    ∀ (p1 p2 q : IntPoly) (i : Nat),
      polyCoeff (polyMulRaw (polyAddRaw p1 p2) q) i =
        polyCoeff (polyMulRaw p1 q) i + polyCoeff (polyMulRaw p2 q) i
  | [], p2, q, i => by simp [polyAddRaw, polyMulRaw, polyCoeff]
  | a :: p1, [], q, i => by simp [polyAddRaw, polyMulRaw, polyCoeff]
  | a :: p1, b :: p2, q, 0 => by
      simp only [polyAddRaw]
      rw [(polyCoeff_polyMulRaw_cons (a + b) (polyAddRaw p1 p2) q).1,
          (polyCoeff_polyMulRaw_cons a p1 q).1,
          (polyCoeff_polyMulRaw_cons b p2 q).1, Int.add_mul]
  | a :: p1, b :: p2, q, i + 1 => by
      simp only [polyAddRaw]
      rw [(polyCoeff_polyMulRaw_cons (a + b) (polyAddRaw p1 p2) q).2 i,
          (polyCoeff_polyMulRaw_cons a p1 q).2 i,
          (polyCoeff_polyMulRaw_cons b p2 q).2 i,
          polyCoeff_polyMulRaw_add_left p1 p2 q i, Int.add_mul]
      omega

private theorem polyCoeff_polyMulRaw_add_right :
    ∀ (p q1 q2 : IntPoly) (i : Nat),
      polyCoeff (polyMulRaw p (polyAddRaw q1 q2)) i =
        polyCoeff (polyMulRaw p q1) i + polyCoeff (polyMulRaw p q2) i
  | [], _, _, _ => by simp [polyMulRaw, polyCoeff]
  | a :: p, q1, q2, 0 => by
      rw [(polyCoeff_polyMulRaw_cons a p (polyAddRaw q1 q2)).1,
          (polyCoeff_polyMulRaw_cons a p q1).1,
          (polyCoeff_polyMulRaw_cons a p q2).1,
          polyCoeff_polyAddRaw, Int.mul_add]
  | a :: p, q1, q2, i + 1 => by
      rw [(polyCoeff_polyMulRaw_cons a p (polyAddRaw q1 q2)).2 i,
          (polyCoeff_polyMulRaw_cons a p q1).2 i,
          (polyCoeff_polyMulRaw_cons a p q2).2 i,
          polyCoeff_polyAddRaw, Int.mul_add,
          polyCoeff_polyMulRaw_add_right p q1 q2 i]
      omega

private theorem polyCoeff_polyMulRaw_trim_left :
    ∀ (p q : IntPoly) (i : Nat),
      polyCoeff (polyMulRaw (polyTrim p) q) i = polyCoeff (polyMulRaw p q) i := by
  intro p
  induction p with
  | nil => intro _ _; rfl
  | cons a p' ih =>
    intro q i
    dsimp only [polyTrim]
    by_cases h : (polyTrim p').isEmpty && a == 0
    · rw [if_pos h]
      have hnil : polyTrim p' = [] := by
        cases ht : polyTrim p' <;> simp [ht] at h; rfl
      have ha : a = 0 := by
        cases ht : polyTrim p' <;> simp [ht] at h
        exact h
      have ih0 : ∀ j, polyCoeff (polyMulRaw p' q) j = 0 := fun j => by
        rw [← ih q j, hnil]; simp [polyMulRaw, polyCoeff]
      cases i with
      | zero =>
        rw [(polyCoeff_polyMulRaw_cons a p' q).1, ha]
        simp [polyMulRaw, polyCoeff]
      | succ i' =>
        rw [(polyCoeff_polyMulRaw_cons a p' q).2 i', ha, ih0 i']
        simp [polyMulRaw, polyCoeff]
    · rw [if_neg h]
      cases i with
      | zero =>
        rw [(polyCoeff_polyMulRaw_cons a (polyTrim p') q).1,
            (polyCoeff_polyMulRaw_cons a p' q).1]
      | succ i' =>
        rw [(polyCoeff_polyMulRaw_cons a (polyTrim p') q).2 i',
            (polyCoeff_polyMulRaw_cons a p' q).2 i', ih q i']

private theorem polyCoeff_polyMulRaw_trim_right :
    ∀ (p q : IntPoly) (i : Nat),
      polyCoeff (polyMulRaw p (polyTrim q)) i = polyCoeff (polyMulRaw p q) i
  | [], _, _ => rfl
  | a :: p, q, 0 => by
      rw [(polyCoeff_polyMulRaw_cons a p (polyTrim q)).1,
          (polyCoeff_polyMulRaw_cons a p q).1, polyCoeff_polyTrim]
  | a :: p, q, i + 1 => by
      rw [(polyCoeff_polyMulRaw_cons a p (polyTrim q)).2 i,
          (polyCoeff_polyMulRaw_cons a p q).2 i,
          polyCoeff_polyTrim, polyCoeff_polyMulRaw_trim_right p q i]

private theorem polyCoeff_polyMulRaw_shift_right :
    ∀ (p q : IntPoly) (i : Nat),
      (polyCoeff (polyMulRaw p (0 :: q)) 0 = 0) ∧
      (polyCoeff (polyMulRaw p (0 :: q)) (i + 1) = polyCoeff (polyMulRaw p q) i)
  | [], q, i => by simp [polyMulRaw, polyCoeff]
  | a :: p, q, i => by
      constructor
      · rw [(polyCoeff_polyMulRaw_cons a p (0 :: q)).1, polyCoeff_cons_zero]; simp
      · rw [(polyCoeff_polyMulRaw_cons a p (0 :: q)).2 i, polyCoeff_cons_succ]
        cases i with
        | zero =>
          rw [(polyCoeff_polyMulRaw_shift_right p q 0).1,
              (polyCoeff_polyMulRaw_cons a p q).1, Int.add_zero]
        | succ j =>
          rw [(polyCoeff_polyMulRaw_shift_right p q j).2,
              (polyCoeff_polyMulRaw_cons a p q).2 j]

private theorem polyCoeff_polyMulRaw_scale_left (c : Int) :
    ∀ (p q : IntPoly) (i : Nat),
      polyCoeff (polyMulRaw (p.map (c * ·)) q) i = c * polyCoeff (polyMulRaw p q) i
  | [], _, _ => by simp [polyMulRaw, polyCoeff]
  | a :: p, q, 0 => by
      simp only [List.map_cons]
      rw [(polyCoeff_polyMulRaw_cons (c * a) (p.map (c * ·)) q).1,
          (polyCoeff_polyMulRaw_cons a p q).1, Int.mul_assoc]
  | a :: p, q, i + 1 => by
      simp only [List.map_cons]
      rw [(polyCoeff_polyMulRaw_cons (c * a) (p.map (c * ·)) q).2 i,
          (polyCoeff_polyMulRaw_cons a p q).2 i,
          polyCoeff_polyMulRaw_scale_left c p q i, Int.mul_add, Int.mul_assoc]

private theorem polyCoeff_polyMulRaw_scale_right (c : Int) :
    ∀ (p q : IntPoly) (i : Nat),
      polyCoeff (polyMulRaw p (q.map (c * ·))) i = c * polyCoeff (polyMulRaw p q) i
  | [], _, _ => by simp [polyMulRaw, polyCoeff]
  | a :: p, q, 0 => by
      rw [(polyCoeff_polyMulRaw_cons a p (q.map (c * ·))).1,
          (polyCoeff_polyMulRaw_cons a p q).1, polyCoeff_map_mul]
      exact Int.mul_left_comm a c (polyCoeff q 0)
  | a :: p, q, i + 1 => by
      rw [(polyCoeff_polyMulRaw_cons a p (q.map (c * ·))).2 i,
          (polyCoeff_polyMulRaw_cons a p q).2 i,
          polyCoeff_map_mul, polyCoeff_polyMulRaw_scale_right c p q i, Int.mul_add]
      rw [Int.mul_left_comm a c (polyCoeff q (i + 1))]

private theorem polyCoeff_polyMulRaw_assoc :
    ∀ (p q r : IntPoly) (i : Nat),
      polyCoeff (polyMulRaw (polyMulRaw p q) r) i =
        polyCoeff (polyMulRaw p (polyMulRaw q r)) i
  | [], _, _, _ => by simp [polyMulRaw, polyCoeff]
  | a :: p, q, r, i => by
      simp only [polyMulRaw]
      rw [polyCoeff_polyMulRaw_add_left, polyCoeff_polyMulRaw_scale_left]
      cases i with
      | zero =>
        rw [(polyCoeff_polyMulRaw_cons 0 (polyMulRaw p q) r).1]
        rw [Int.zero_mul, Int.add_zero]
        exact (polyCoeff_polyMulRaw_cons a p (polyMulRaw q r)).1.symm
      | succ i' =>
        rw [(polyCoeff_polyMulRaw_cons 0 (polyMulRaw p q) r).2 i']
        rw [Int.zero_mul, Int.zero_add, polyCoeff_polyMulRaw_assoc p q r i']
        have hc := (polyCoeff_polyMulRaw_cons a p (polyMulRaw q r)).2 i'
        exact hc.symm

private theorem polyCoeff_polyMulRaw_nil_right :
    ∀ (p : IntPoly) (i : Nat), polyCoeff (polyMulRaw p []) i = 0
  | [], _ => rfl
  | a :: p, 0 => by rw [(polyCoeff_polyMulRaw_cons a p []).1, polyCoeff_nil, Int.mul_zero]
  | a :: p, i + 1 => by
      rw [(polyCoeff_polyMulRaw_cons a p []).2 i, polyCoeff_nil, Int.mul_zero, Int.zero_add]
      exact polyCoeff_polyMulRaw_nil_right p i

private theorem polyCoeff_polyMulRaw_comm :
    ∀ (p q : IntPoly) (i : Nat),
      polyCoeff (polyMulRaw p q) i = polyCoeff (polyMulRaw q p) i
  | [], q, i => by
      dsimp only [polyMulRaw]
      rw [polyCoeff_nil, polyCoeff_polyMulRaw_nil_right]
  | a :: p, [], i => by
      rw [polyCoeff_polyMulRaw_nil_right]
      dsimp only [polyMulRaw]
      rw [polyCoeff_nil]
  | a :: p, b :: q, 0 => by
      rw [(polyCoeff_polyMulRaw_cons a p (b :: q)).1,
          (polyCoeff_polyMulRaw_cons b q (a :: p)).1,
          polyCoeff_cons_zero, polyCoeff_cons_zero, Int.mul_comm]
  | a :: p, b :: q, i + 1 => by
      rw [(polyCoeff_polyMulRaw_cons a p (b :: q)).2 i,
          (polyCoeff_polyMulRaw_cons b q (a :: p)).2 i,
          polyCoeff_cons_succ, polyCoeff_cons_succ,
          polyCoeff_polyMulRaw_comm p (b :: q) i,
          ← polyCoeff_polyMulRaw_comm (a :: p) q i]
      cases i with
      | zero =>
        have h1 := (polyCoeff_polyMulRaw_cons b q p).1
        have h2 := (polyCoeff_polyMulRaw_cons a p q).1
        omega
      | succ i' =>
        have h1 := (polyCoeff_polyMulRaw_cons b q p).2 i'
        have h2 := (polyCoeff_polyMulRaw_cons a p q).2 i'
        have ih := polyCoeff_polyMulRaw_comm q p i'
        omega

/-! ### Ring Identities for `IntPoly` -/

private theorem polyAddZ_trim_left (p q : IntPoly) :
    polyAddZ (polyTrim p) q = polyAddZ p q := by
  apply (polyTrim_eq_iff _ _).mpr; intro i
  simp only [polyAddZ, polyCoeff_polyTrim, polyCoeff_polyAddRaw]

private theorem polyAddZ_trim_right (p q : IntPoly) :
    polyAddZ p (polyTrim q) = polyAddZ p q := by
  apply (polyTrim_eq_iff _ _).mpr; intro i
  simp only [polyAddZ, polyCoeff_polyTrim, polyCoeff_polyAddRaw]

private theorem polyAddZ_comm (p q : IntPoly) :
    polyAddZ p q = polyAddZ q p := by
  apply (polyTrim_eq_iff _ _).mpr; intro i
  simp only [polyAddZ, polyCoeff_polyTrim, polyCoeff_polyAddRaw]; omega

private theorem polyAddZ_assoc (p q r : IntPoly) :
    polyAddZ (polyAddZ p q) r = polyAddZ p (polyAddZ q r) := by
  apply (polyTrim_eq_iff _ _).mpr; intro i
  simp only [polyAddZ, polyCoeff_polyTrim, polyCoeff_polyAddRaw]; omega

private theorem polyAddZ_zero_left (p : IntPoly) :
    polyAddZ [] p = polyTrim p := by
  rw [← polyTrim_polyAddZ]
  apply (polyTrim_eq_iff _ _).mpr; intro i
  rw [polyCoeff_polyAddZ, polyCoeff_nil, Int.zero_add]

private theorem polyAddZ_zero_right (p : IntPoly) :
    polyAddZ p [] = polyTrim p := by
  rw [polyAddZ_comm, polyAddZ_zero_left]

private theorem polyAddZ_neg_cancel (p : IntPoly) :
    polyAddZ p (polyNegZ p) = [] := by
  rw [← polyTrim_polyAddZ]
  apply (polyTrim_eq_nil_iff _).mpr; intro i
  rw [polyCoeff_polyAddZ, polyCoeff_polyNegZ]; omega

private theorem polySubZ_eq_add_neg (p q : IntPoly) :
    polySubZ p q = polyAddZ p (polyNegZ q) := rfl

private theorem polySubZ_self (p : IntPoly) :
    polySubZ p p = [] := by
  rw [polySubZ_eq_add_neg, polyAddZ_neg_cancel]

private theorem polyNegZ_add (p q : IntPoly) :
    polyNegZ (polyAddZ p q) = polyAddZ (polyNegZ p) (polyNegZ q) := by
  apply (polyTrim_eq_iff _ _).mpr; intro i
  simp only [polyNegZ, polyAddZ, polyCoeff_polyTrim, polyCoeff_map_neg, polyCoeff_polyAddRaw]
  omega

private theorem polyMulZ_trim_left (p q : IntPoly) :
    polyMulZ (polyTrim p) q = polyMulZ p q := by
  apply (polyTrim_eq_iff _ _).mpr; intro i
  simp only [polyMulZ, polyCoeff_polyTrim, polyCoeff_polyMulRaw_trim_left]

private theorem polyMulZ_trim_right (p q : IntPoly) :
    polyMulZ p (polyTrim q) = polyMulZ p q := by
  apply (polyTrim_eq_iff _ _).mpr; intro i
  simp only [polyMulZ, polyCoeff_polyTrim, polyCoeff_polyMulRaw_trim_right]

private theorem polyMulZ_comm (p q : IntPoly) :
    polyMulZ p q = polyMulZ q p := by
  apply (polyTrim_eq_iff _ _).mpr; intro i
  simp only [polyMulZ, polyCoeff_polyTrim, polyCoeff_polyMulRaw_comm]

private theorem polyMulZ_assoc (p q r : IntPoly) :
    polyMulZ (polyMulZ p q) r = polyMulZ p (polyMulZ q r) := by
  apply (polyTrim_eq_iff _ _).mpr; intro i
  simp only [polyMulZ, polyCoeff_polyTrim, polyCoeff_polyMulRaw_trim_left,
    polyCoeff_polyMulRaw_trim_right, polyCoeff_polyMulRaw_assoc]

private theorem polyMulZ_add_left (p q r : IntPoly) :
    polyMulZ (polyAddZ p q) r = polyAddZ (polyMulZ p r) (polyMulZ q r) := by
  apply (polyTrim_eq_iff _ _).mpr; intro i
  simp only [polyMulZ, polyAddZ, polyCoeff_polyTrim, polyCoeff_polyMulRaw_trim_left,
    polyCoeff_polyMulRaw_add_left, polyCoeff_polyAddRaw]

private theorem polyMulZ_add_right (p q r : IntPoly) :
    polyMulZ p (polyAddZ q r) = polyAddZ (polyMulZ p q) (polyMulZ p r) := by
  rw [polyMulZ_comm, polyMulZ_add_left, polyMulZ_comm q p, polyMulZ_comm r p]

private theorem polyMulZ_neg_left (p q : IntPoly) :
    polyMulZ (polyNegZ p) q = polyNegZ (polyMulZ p q) := by
  apply (polyTrim_eq_iff _ _).mpr; intro i
  simp only [polyMulZ, polyNegZ, polyCoeff_polyTrim, polyCoeff_polyMulRaw_trim_left,
    polyCoeff_map_neg]
  have h : polyCoeff (polyMulRaw (p.map (- ·)) q) i = (-1 : Int) * polyCoeff (polyMulRaw p q) i := by
    have hm : p.map (- ·) = p.map ((-1 : Int) * ·) := by
      induction p with
      | nil => rfl
      | cons a p' ih => simp [ih]
    rw [hm, polyCoeff_polyMulRaw_scale_left]
  rw [h]; omega

private theorem polyMulZ_neg_right (p q : IntPoly) :
    polyMulZ p (polyNegZ q) = polyNegZ (polyMulZ p q) := by
  rw [polyMulZ_comm, polyMulZ_neg_left, polyMulZ_comm]

private theorem polyMulZ_sub_left (p q r : IntPoly) :
    polyMulZ (polySubZ p q) r = polySubZ (polyMulZ p r) (polyMulZ q r) := by
  rw [polySubZ_eq_add_neg, polyMulZ_add_left, polyMulZ_neg_left, ← polySubZ_eq_add_neg]

private theorem polyMulZ_sub_right (p q r : IntPoly) :
    polyMulZ p (polySubZ q r) = polySubZ (polyMulZ p q) (polyMulZ p r) := by
  rw [polySubZ_eq_add_neg, polyMulZ_add_right, polyMulZ_neg_right, ← polySubZ_eq_add_neg]

private theorem polyMulZ_zero_left (p : IntPoly) : polyMulZ [] p = [] := rfl

private theorem polyMulZ_zero_right (p : IntPoly) : polyMulZ p [] = [] := by
  rw [polyMulZ_comm]; rfl

private theorem polyMulZ_one_left (p : IntPoly) : polyMulZ [1] p = polyTrim p := by
  rw [← polyTrim_polyMulZ]
  apply (polyTrim_eq_iff _ _).mpr; intro i
  rw [polyMulZ, polyCoeff_polyTrim]
  cases i with
  | zero => rw [(polyCoeff_polyMulRaw_cons 1 [] p).1]; simp
  | succ i' =>
    rw [(polyCoeff_polyMulRaw_cons 1 [] p).2 i']
    dsimp only [polyMulRaw]
    rw [polyCoeff_nil, Int.add_zero, Int.one_mul]

private theorem polyMulZ_one_right (p : IntPoly) : polyMulZ p [1] = polyTrim p := by
  rw [polyMulZ_comm, polyMulZ_one_left]

private theorem polyScaleZ_eq_mul_singleton (c : Int) (p : IntPoly) :
    polyScaleZ c p = polyMulZ [c] p := by
  rw [← polyTrim_polyScaleZ, ← polyTrim_polyMulZ]
  apply (polyTrim_eq_iff _ _).mpr; intro i
  rw [polyCoeff_polyScaleZ, polyMulZ, polyCoeff_polyTrim]
  cases i with
  | zero => rw [(polyCoeff_polyMulRaw_cons c [] p).1]
  | succ i' =>
    rw [(polyCoeff_polyMulRaw_cons c [] p).2 i']
    dsimp only [polyMulRaw]
    rw [polyCoeff_nil, Int.add_zero]

private theorem polyMulZ_scale_left (c : Int) (p q : IntPoly) :
    polyMulZ (polyScaleZ c p) q = polyScaleZ c (polyMulZ p q) := by
  rw [polyScaleZ_eq_mul_singleton, polyScaleZ_eq_mul_singleton, polyMulZ_assoc]

private theorem polyMulZ_scale_right (c : Int) (p q : IntPoly) :
    polyMulZ p (polyScaleZ c q) = polyScaleZ c (polyMulZ p q) := by
  rw [polyMulZ_comm, polyMulZ_scale_left, polyMulZ_comm]

private theorem polyScaleZ_add (c : Int) (p q : IntPoly) :
    polyScaleZ c (polyAddZ p q) = polyAddZ (polyScaleZ c p) (polyScaleZ c q) := by
  rw [polyScaleZ_eq_mul_singleton, polyScaleZ_eq_mul_singleton, polyScaleZ_eq_mul_singleton,
      polyMulZ_add_right]

private theorem polyScaleZ_mul (a b : Int) (p : IntPoly) :
    polyScaleZ a (polyScaleZ b p) = polyScaleZ (a * b) p := by
  rw [← polyTrim_polyScaleZ a _, ← polyTrim_polyScaleZ (a * b) p]
  apply (polyTrim_eq_iff _ _).mpr; intro i
  simp only [polyCoeff_polyScaleZ, Int.mul_assoc]

private theorem polyCoeff_polyMonomialZ (d : Nat) (c : Int) (i : Nat) :
    polyCoeff (polyMonomialZ d c) i = if i = d then c else 0 := by
  dsimp only [polyMonomialZ]
  by_cases hc : c == 0
  · rw [if_pos hc]
    have hc0 : c = 0 := beq_iff_eq.mp hc
    simp [hc0, polyCoeff]
  · rw [if_neg hc]
    induction d generalizing i with
    | zero =>
      cases i with
      | zero => simp [polyCoeff]
      | succ i' => simp [polyCoeff]
    | succ d' ih =>
      cases i with
      | zero => simp [List.replicate_succ, polyCoeff]
      | succ i' =>
        simp only [List.replicate_succ, List.cons_append]
        rw [polyCoeff_cons_succ, ih i']
        by_cases h : i' = d' <;> simp [h]

private theorem polyCoeff_mul_polyMonomialZ_one (p : IntPoly) :
    ∀ (d i : Nat),
      polyCoeff (polyMulZ p (polyMonomialZ d 1)) i = if i < d then 0 else polyCoeff p (i - d) := by
  intro d
  induction d with
  | zero =>
    intro i
    change polyCoeff (polyMulZ p [1]) i = polyCoeff p (i - 0)
    rw [polyMulZ_one_right, polyCoeff_polyTrim, Nat.sub_zero]
  | succ d ih =>
    intro i
    have hmon : polyMonomialZ (d + 1) 1 = 0 :: polyMonomialZ d 1 := by
      simp [polyMonomialZ, List.replicate_succ]
    rw [polyMulZ, polyCoeff_polyTrim, hmon]
    cases i with
    | zero =>
      rw [(polyCoeff_polyMulRaw_shift_right p (polyMonomialZ d 1) 0).1]
      simp
    | succ i' =>
      rw [(polyCoeff_polyMulRaw_shift_right p (polyMonomialZ d 1) i').2]
      have hprev := ih i'
      rw [polyMulZ, polyCoeff_polyTrim] at hprev
      rw [hprev]
      by_cases hlt : i' < d
      · have hlt' : i' + 1 < d + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ (i' + 1 < d + 1) := by omega
        have hsub : i' + 1 - (d + 1) = i' - d := by omega
        simp [hlt, hlt', hsub]

private theorem polyMulZ_monomial_add (a b : Nat) :
    polyMulZ (polyMonomialZ a 1) (polyMonomialZ b 1) = polyMonomialZ (a + b) 1 := by
  rw [← polyTrim_polyMulZ, ← polyTrim_polyMonomialZ (a + b) 1]
  apply (polyTrim_eq_iff _ _).mpr; intro i
  rw [polyCoeff_mul_polyMonomialZ_one, polyCoeff_polyMonomialZ, polyCoeff_polyMonomialZ]
  by_cases h1 : i < b
  · have hne : i ≠ a + b := by omega
    simp [h1, hne]
  · by_cases h2 : i - b = a
    · have heq : i = a + b := by omega
      simp [h1, h2, heq]
    · have hne : i ≠ a + b := by omega
      simp [h1, h2, hne]

private theorem polyCoeff_mul_polyXPowSubZ (p : IntPoly) {_hS : 1 ≤ S} (c : Int) (i : Nat) :
    polyCoeff (polyMulZ p (polyXPowSubZ S c)) i =
      (if i < S then 0 else polyCoeff p (i - S)) - c * polyCoeff p i := by
  rw [polyXPowSubZ, polyMulZ_sub_right, polyCoeff_polySubZ, polyCoeff_mul_polyMonomialZ_one,
      polyMulZ_comm p [c], ← polyScaleZ_eq_mul_singleton, polyCoeff_polyScaleZ]

/-! ### Evaluation Homomorphism `intPolyEvalZ` -/

private theorem intPolyEvalZ_polyTrim :
    ∀ (p : IntPoly) (x : Int), intPolyEvalZ (polyTrim p) x = intPolyEvalZ p x
  | [], _ => rfl
  | c :: cs, x => by
      dsimp only [polyTrim]
      by_cases h : (polyTrim cs).isEmpty && c == 0
      · rw [if_pos h]
        have hnil : polyTrim cs = [] := by
          cases ht : polyTrim cs <;> simp [ht] at h; rfl
        have hc : c = 0 := by
          cases ht : polyTrim cs <;> simp [ht] at h
          exact h
        have hcs : intPolyEvalZ cs x = 0 := by
          rw [← intPolyEvalZ_polyTrim cs x, hnil]; rfl
        simp [intPolyEvalZ, hc, hcs]
      · rw [if_neg h]
        simp only [intPolyEvalZ]
        rw [intPolyEvalZ_polyTrim cs x]

private theorem intPolyEvalZ_polyAddRaw :
    ∀ (p q : IntPoly) (x : Int),
      intPolyEvalZ (polyAddRaw p q) x = intPolyEvalZ p x + intPolyEvalZ q x
  | [], q, _ => by simp [polyAddRaw, intPolyEvalZ]
  | a :: p, [], _ => by simp [polyAddRaw, intPolyEvalZ]
  | a :: p, b :: q, x => by
      simp only [polyAddRaw, intPolyEvalZ]
      rw [intPolyEvalZ_polyAddRaw p q x, Int.mul_add]
      omega

private theorem intPolyEvalZ_polyAddZ (p q : IntPoly) (x : Int) :
    intPolyEvalZ (polyAddZ p q) x = intPolyEvalZ p x + intPolyEvalZ q x := by
  rw [polyAddZ, intPolyEvalZ_polyTrim, intPolyEvalZ_polyAddRaw]

private theorem intPolyEvalZ_map_neg :
    ∀ (p : IntPoly) (x : Int), intPolyEvalZ (p.map (- ·)) x = - intPolyEvalZ p x
  | [], _ => rfl
  | c :: cs, x => by
      simp only [List.map_cons, intPolyEvalZ]
      rw [intPolyEvalZ_map_neg cs x, Int.mul_neg]
      omega

private theorem intPolyEvalZ_polyNegZ (p : IntPoly) (x : Int) :
    intPolyEvalZ (polyNegZ p) x = - intPolyEvalZ p x := by
  rw [polyNegZ, intPolyEvalZ_polyTrim, intPolyEvalZ_map_neg]

private theorem intPolyEvalZ_polySubZ (p q : IntPoly) (x : Int) :
    intPolyEvalZ (polySubZ p q) x = intPolyEvalZ p x - intPolyEvalZ q x := by
  rw [polySubZ, intPolyEvalZ_polyAddZ, intPolyEvalZ_polyNegZ, Int.sub_eq_add_neg]

private theorem intPolyEvalZ_map_mul (c : Int) :
    ∀ (p : IntPoly) (x : Int), intPolyEvalZ (p.map (c * ·)) x = c * intPolyEvalZ p x
  | [], _ => by simp [intPolyEvalZ]
  | a :: p, x => by
      simp only [List.map_cons, intPolyEvalZ]
      rw [intPolyEvalZ_map_mul c p x, Int.mul_add, Int.mul_left_comm x c (intPolyEvalZ p x)]

private theorem intPolyEvalZ_polyScaleZ (c : Int) (p : IntPoly) (x : Int) :
    intPolyEvalZ (polyScaleZ c p) x = c * intPolyEvalZ p x := by
  dsimp only [polyScaleZ]
  split
  · next hc =>
    have hc0 : c = 0 := beq_iff_eq.mp hc
    simp [hc0, intPolyEvalZ]
  · rw [intPolyEvalZ_polyTrim, intPolyEvalZ_map_mul]

private theorem intPolyEvalZ_polyMulRaw :
    ∀ (p q : IntPoly) (x : Int),
      intPolyEvalZ (polyMulRaw p q) x = intPolyEvalZ p x * intPolyEvalZ q x
  | [], _, _ => by simp [polyMulRaw, intPolyEvalZ]
  | a :: p, q, x => by
      simp only [polyMulRaw, intPolyEvalZ]
      rw [intPolyEvalZ_polyAddRaw, intPolyEvalZ_map_mul]
      simp only [intPolyEvalZ]
      rw [intPolyEvalZ_polyMulRaw p q x, Int.add_mul, Int.mul_assoc]
      omega

private theorem intPolyEvalZ_polyMulZ (p q : IntPoly) (x : Int) :
    intPolyEvalZ (polyMulZ p q) x = intPolyEvalZ p x * intPolyEvalZ q x := by
  rw [polyMulZ, intPolyEvalZ_polyTrim, intPolyEvalZ_polyMulRaw]

private theorem intPolyEvalZ_polyMonomialZ (d : Nat) (c x : Int) :
    intPolyEvalZ (polyMonomialZ d c) x = c * x ^ d := by
  dsimp only [polyMonomialZ]
  split
  · next hc =>
    have hc0 : c = 0 := beq_iff_eq.mp hc
    simp [hc0, intPolyEvalZ]
  · induction d with
    | zero => simp [intPolyEvalZ, Int.pow_zero]
    | succ d ih =>
      simp only [List.replicate_succ, List.cons_append, intPolyEvalZ]
      change 0 + x * intPolyEvalZ (List.replicate d 0 ++ [c]) x = c * x ^ (d + 1)
      rw [ih, Int.zero_add, Int.pow_succ]
      rw [Int.mul_left_comm x c (x ^ d), Int.mul_comm (x ^ d) x]

private theorem intPolyEvalZ_polyXPowSubZ (n : Nat) (c x : Int) :
    intPolyEvalZ (polyXPowSubZ n c) x = x ^ n - c := by
  rw [polyXPowSubZ, intPolyEvalZ_polySubZ, intPolyEvalZ_polyMonomialZ, Int.one_mul]
  simp [intPolyEvalZ]

/-! ### `AllNonnegZ` Closure & `powDiffQuotZ` Identity -/

private theorem allNonnegZ_iff_coeff (p : IntPoly) :
    AllNonnegZ p ↔ ∀ i : Nat, (0 : Int) ≤ polyCoeff p i := by
  constructor
  · intro h i
    induction p generalizing i with
    | nil => simp [polyCoeff]
    | cons a p' ih =>
      cases i with
      | zero => exact h a (List.mem_cons_self _ _)
      | succ i' => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) i'
  · intro h c hc
    induction p with
    | nil => contradiction
    | cons a p' ih =>
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact h 0
      · exact ih (fun i => h (i + 1)) hc'

private theorem allNonnegZ_polyTrim {p : IntPoly} (h : AllNonnegZ p) :
    AllNonnegZ (polyTrim p) := by
  rw [allNonnegZ_iff_coeff] at h ⊢
  intro i
  rw [polyCoeff_polyTrim]
  exact h i

private theorem allNonnegZ_polyAddZ {p q : IntPoly} (hp : AllNonnegZ p) (hq : AllNonnegZ q) :
    AllNonnegZ (polyAddZ p q) := by
  rw [allNonnegZ_iff_coeff] at hp hq ⊢
  intro i
  rw [polyCoeff_polyAddZ]
  exact Int.add_nonneg (hp i) (hq i)

private theorem allNonnegZ_polyScaleZ {c : Int} (hc : 0 ≤ c) {p : IntPoly} (hp : AllNonnegZ p) :
    AllNonnegZ (polyScaleZ c p) := by
  rw [allNonnegZ_iff_coeff] at hp ⊢
  intro i
  rw [polyCoeff_polyScaleZ]
  exact Int.mul_nonneg hc (hp i)

private theorem allNonnegZ_polyMulRaw {p q : IntPoly} (hp : AllNonnegZ p) (hq : AllNonnegZ q) :
    AllNonnegZ (polyMulRaw p q) := by
  rw [allNonnegZ_iff_coeff] at hp hq ⊢
  intro i
  induction p generalizing i with
  | nil => simp [polyMulRaw, polyCoeff]
  | cons a p' ih =>
    have ha : 0 ≤ a := hp 0
    have hp' : ∀ j, 0 ≤ polyCoeff p' j := fun j => hp (j + 1)
    cases i with
    | zero =>
      rw [(polyCoeff_polyMulRaw_cons a p' q).1]
      have hmul : 0 ≤ a * polyCoeff q 0 := Int.mul_nonneg ha (hq 0)
      omega
    | succ i' =>
      rw [(polyCoeff_polyMulRaw_cons a p' q).2 i']
      exact Int.add_nonneg (Int.mul_nonneg ha (hq (i' + 1))) (ih hp' i')

private theorem allNonnegZ_polyMulZ {p q : IntPoly} (hp : AllNonnegZ p) (hq : AllNonnegZ q) :
    AllNonnegZ (polyMulZ p q) :=
  allNonnegZ_polyTrim (allNonnegZ_polyMulRaw hp hq)

private theorem allNonnegZ_polyMonomialZ (d : Nat) {c : Int} (hc : 0 ≤ c) :
    AllNonnegZ (polyMonomialZ d c) := by
  rw [allNonnegZ_iff_coeff]
  intro i
  rw [polyCoeff_polyMonomialZ]
  by_cases hid : i = d
  · rw [if_pos hid]; exact hc
  · rw [if_neg hid]; exact Int.le_refl 0

private theorem int_pow_nonneg {c : Int} (hc : 0 ≤ c) : ∀ m : Nat, 0 ≤ c ^ m
  | 0 => by simp [Int.pow_zero]
  | m + 1 => by rw [Int.pow_succ]; exact Int.mul_nonneg (int_pow_nonneg hc m) hc

private theorem allNonnegZ_powDiffQuotZ {X : IntPoly} (hX : AllNonnegZ X) {c : Int} (hc : 0 ≤ c) :
    ∀ m : Nat, AllNonnegZ (powDiffQuotZ X c m)
  | 0 => by simp [powDiffQuotZ, AllNonnegZ]
  | m + 1 => by
      simp only [powDiffQuotZ]
      apply allNonnegZ_polyAddZ
      · exact allNonnegZ_polyScaleZ (int_pow_nonneg hc m) (allNonnegZ_polyMonomialZ 0 (by decide : (0 : Int) ≤ 1))
      · exact allNonnegZ_polyMulZ hX (allNonnegZ_powDiffQuotZ hX hc m)

private def polyPowZ (X : IntPoly) : Nat → IntPoly
  | 0 => [1]
  | m + 1 => polyMulZ X (polyPowZ X m)

private theorem polyPowZ_monomial (d : Nat) :
    ∀ m : Nat, polyPowZ (polyMonomialZ d 1) m = polyMonomialZ (d * m) 1
  | 0 => by simp [polyPowZ, polyMonomialZ]
  | m + 1 => by
      simp only [polyPowZ]
      rw [polyPowZ_monomial d m, polyMulZ_monomial_add]
      have h : d + d * m = d * (m + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [h]

private theorem powDiffQuotZ_mul_sub (X : IntPoly) (c : Int) :
    ∀ m : Nat,
      polyMulZ (powDiffQuotZ X c m) (polySubZ X [c]) = polySubZ (polyPowZ X m) [c ^ m]
  | 0 => by simp [powDiffQuotZ, polyPowZ, polyMulZ_zero_left, polySubZ_self, Int.pow_zero]
  | m + 1 => by
      simp only [powDiffQuotZ, polyPowZ]
      rw [polyMulZ_add_left, polyMulZ_scale_left, polyMulZ_one_left,
          polyMulZ_assoc, powDiffQuotZ_mul_sub X c m]
      rw [polyScaleZ_eq_mul_singleton, polyMulZ_sub_right, polyMulZ_trim_right, polyMulZ_sub_right]
      have h1 : polyMulZ [c ^ m] [c] = polyTrim [c ^ (m + 1)] := by
        rw [← polyTrim_polyMulZ]
        apply (polyTrim_eq_iff _ _).mpr; intro i
        rw [← polyScaleZ_eq_mul_singleton, polyCoeff_polyScaleZ]
        cases i with
        | zero => simp [polyCoeff, Int.pow_succ, Int.mul_comm]
        | succ i' => simp [polyCoeff]
      have h2 : polyMulZ X [c ^ m] = polyMulZ [c ^ m] X := polyMulZ_comm X [c ^ m]
      have hsub_trim : ∀ a b : IntPoly, polySubZ a (polyTrim b) = polySubZ a b := by
        intro a b
        apply polyEq_of_coeff (polyTrim_polySubZ _ _) (polyTrim_polySubZ _ _)
        intro i
        simp only [polyCoeff_polySubZ, polyCoeff_polyTrim]
      rw [h1, h2, hsub_trim]
      apply polyEq_of_coeff (polyTrim_polyAddZ _ _) (polyTrim_polySubZ _ _)
      intro i
      simp only [polyCoeff_polySubZ, polyCoeff_polyAddZ, polyCoeff_polyTrim]
      omega

private theorem powDiffQuotZ_monomial_resultant (k S : Nat) :
    polySubZ
      (polyMulZ (powDiffQuotZ (polyMonomialZ k 1) 3 S) (polyXPowSubZ k 3))
      (polyMulZ (powDiffQuotZ (polyMonomialZ S 1) 2 k) (polyXPowSubZ S 2)) =
      polyTrim [(2 ^ k : Int) - (3 ^ S : Int)] := by
  have hA := powDiffQuotZ_mul_sub (polyMonomialZ k 1) 3 S
  have hB := powDiffQuotZ_mul_sub (polyMonomialZ S 1) 2 k
  change polyMulZ (powDiffQuotZ (polyMonomialZ k 1) 3 S) (polyXPowSubZ k 3) =
    polySubZ (polyPowZ (polyMonomialZ k 1) S) [3 ^ S] at hA
  change polyMulZ (powDiffQuotZ (polyMonomialZ S 1) 2 k) (polyXPowSubZ S 2) =
    polySubZ (polyPowZ (polyMonomialZ S 1) k) [2 ^ k] at hB
  rw [hA, hB, polyPowZ_monomial, polyPowZ_monomial, Nat.mul_comm S k]
  rw [← polyTrim_polySubZ]
  apply (polyTrim_eq_iff _ _).mpr; intro i
  simp only [polyCoeff_polySubZ]
  cases i with
  | zero => simp only [polyCoeff_cons_zero]; omega
  | succ i' => simp only [polyCoeff_cons_succ, polyCoeff_nil]; omega

/-! ### Monic Division by `U^S - c` (`1 ≤ S`) -/

private theorem div_step_len {S : Nat} (hS : 1 ≤ S) (c : Int) {p : IntPoly} (hlen : ¬ p.length ≤ S) :
    (polyAddZ (p.take S) (polyScaleZ c (p.drop S))).length < p.length := by
  have h1 := polyAddZ_length_le (p.take S) (polyScaleZ c (p.drop S))
  have h2 : (p.take S).length ≤ S := by
    rw [List.length_take]; exact Nat.min_le_left _ _
  have h3 : (polyScaleZ c (p.drop S)).length ≤ (p.drop S).length := polyScaleZ_length_le _ _
  have h4 : (p.drop S).length = p.length - S := List.length_drop S p
  omega

/-- Monic Euclidean division by `U^S - c` (`1 ≤ S`) in `ℤ[U]`. -/
def polyDivRemXPowSubZ (S : Nat) (hS : 1 ≤ S) (c : Int) (p : IntPoly) : IntPoly × IntPoly :=
  if hlen : p.length ≤ S then ([], polyTrim p)
  else
    let lo := p.take S
    let hi := p.drop S
    let next := polyAddZ lo (polyScaleZ c hi)
    have _hdec : next.length < p.length := div_step_len hS c hlen
    let qr := polyDivRemXPowSubZ S hS c next
    (polyAddZ hi qr.1, qr.2)
termination_by p.length

private theorem polyCoeff_take :
    ∀ (S : Nat) (p : IntPoly) (i : Nat), i < S → polyCoeff (p.take S) i = polyCoeff p i
  | 0, _, _, hi => by omega
  | _ + 1, [], _, _ => by simp [polyCoeff]
  | _ + 1, a :: _, 0, _ => by simp [List.take, polyCoeff]
  | S' + 1, a :: p', i' + 1, hi => by
      simp only [List.take]
      rw [polyCoeff_cons_succ, polyCoeff_cons_succ]
      exact polyCoeff_take S' p' i' (by omega)

private theorem polyCoeff_drop :
    ∀ (S : Nat) (p : IntPoly) (i : Nat), S ≤ i → polyCoeff (p.drop S) (i - S) = polyCoeff p i
  | 0, p, i, _ => by simp
  | _ + 1, [], _, _ => by simp [polyCoeff]
  | S' + 1, _ :: p', 0, hi => by omega
  | S' + 1, _ :: p', i' + 1, hi => by
      simp only [List.drop, Nat.succ_sub_succ_eq_sub]
      rw [polyCoeff_cons_succ]
      exact polyCoeff_drop S' p' i' (by omega)

private theorem polyCoeff_take_drop_split (S : Nat) (p : IntPoly) (i : Nat) :
    polyCoeff (polyAddZ (p.take S) (polyMulZ (p.drop S) (polyMonomialZ S 1))) i = polyCoeff p i := by
  rw [polyCoeff_polyAddZ, polyCoeff_mul_polyMonomialZ_one]
  by_cases hi : i < S
  · rw [if_pos hi, Int.add_zero]
    exact polyCoeff_take S p i hi
  · have hlo : (p.take S).length ≤ i := by
      rw [List.length_take]
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    rw [polyCoeff_eq_zero_of_length_le (p.take S) i hlo, if_neg hi, Int.zero_add]
    exact polyCoeff_drop S p i (by omega)

private theorem polyDivRemXPowSubZ_spec_aux (S : Nat) (hS : 1 ≤ S) (c : Int) :
    ∀ (n : Nat) (p : IntPoly), p.length ≤ n →
      let qr := polyDivRemXPowSubZ S hS c p
      polyAddZ (polyMulZ qr.1 (polyXPowSubZ S c)) qr.2 = polyTrim p ∧
      qr.2.length ≤ S ∧
      polyTrim qr.2 = qr.2
  | n, p, hlen_n => by
      unfold polyDivRemXPowSubZ
      by_cases hlen : p.length ≤ S
      · rw [dif_pos hlen]
        refine ⟨?_, ?_, polyTrim_idem p⟩
        · rw [polyMulZ_zero_left, polyAddZ_zero_left, polyTrim_idem]
        · exact Nat.le_trans (polyTrim_length_le p) hlen
      · rw [dif_neg hlen]
        have hdec : (polyAddZ (p.take S) (polyScaleZ c (p.drop S))).length < p.length :=
          div_step_len hS c hlen
        have hsub_len : (polyAddZ (p.take S) (polyScaleZ c (p.drop S))).length ≤ n - 1 := by omega
        cases n with
        | zero => omega
        | succ n' =>
          have ih := polyDivRemXPowSubZ_spec_aux S hS c n' (polyAddZ (p.take S) (polyScaleZ c (p.drop S))) (by omega)
          dsimp only at ih ⊢
          rcases ih with ⟨ih_eq, ih_len, ih_trim⟩
          refine ⟨?_, ih_len, ih_trim⟩
          have h1 : polyAddZ (polyMulZ (polyAddZ (p.drop S) (polyDivRemXPowSubZ S hS c (polyAddZ (p.take S) (polyScaleZ c (p.drop S)))).1) (polyXPowSubZ S c))
                      (polyDivRemXPowSubZ S hS c (polyAddZ (p.take S) (polyScaleZ c (p.drop S)))).2 =
                    polyAddZ (polyMulZ (p.drop S) (polyXPowSubZ S c))
                      (polyAddZ (polyMulZ (polyDivRemXPowSubZ S hS c (polyAddZ (p.take S) (polyScaleZ c (p.drop S)))).1 (polyXPowSubZ S c))
                        (polyDivRemXPowSubZ S hS c (polyAddZ (p.take S) (polyScaleZ c (p.drop S)))).2) := by
            rw [polyMulZ_add_left, polyAddZ_assoc]
          rw [h1, ih_eq]
          rw [← polyTrim_polyAddZ]
          apply (polyTrim_eq_iff _ _).mpr; intro i
          rw [polyCoeff_polyAddZ, polyCoeff_mul_polyXPowSubZ (p.drop S) (_hS := hS) c i,
              polyCoeff_polyTrim, polyCoeff_polyAddZ, polyCoeff_polyScaleZ]
          have hsplit := polyCoeff_take_drop_split S p i
          rw [polyCoeff_polyAddZ, polyCoeff_mul_polyMonomialZ_one] at hsplit
          omega

private theorem polyDivRemXPowSubZ_spec (S : Nat) (hS : 1 ≤ S) (c : Int) (p : IntPoly) :
    let qr := polyDivRemXPowSubZ S hS c p
    polyAddZ (polyMulZ qr.1 (polyXPowSubZ S c)) qr.2 = polyTrim p ∧
    qr.2.length ≤ S ∧
    polyTrim qr.2 = qr.2 :=
  polyDivRemXPowSubZ_spec_aux S hS c p.length p (Nat.le_refl _)

private theorem polyDivRemXPowSubZ_unique (S : Nat) (hS : 1 ≤ S) (c : Int)
    {q₁ r₁ q₂ r₂ : IntPoly} (hr₁ : r₁.length ≤ S) (hr₂ : r₂.length ≤ S)
    (heq : polyAddZ (polyMulZ q₁ (polyXPowSubZ S c)) r₁ =
           polyAddZ (polyMulZ q₂ (polyXPowSubZ S c)) r₂) :
    polyTrim q₁ = polyTrim q₂ ∧ polyTrim r₁ = polyTrim r₂ := by
  let d := polySubZ q₁ q₂
  let s := polySubZ r₂ r₁
  have hds : polyMulZ d (polyXPowSubZ S c) = s := by
    change polyMulZ d (polyXPowSubZ S c) = polySubZ r₂ r₁
    rw [← polyTrim_polyMulZ, ← polyTrim_polySubZ r₂ r₁]
    apply (polyTrim_eq_iff _ _).mpr; intro i
    have hi := congrArg (fun p => polyCoeff p i) heq
    simp only [polyCoeff_polyAddZ] at hi
    dsimp only [d, s]
    rw [polyMulZ_sub_left, polyCoeff_polySubZ, polyCoeff_polySubZ]
    omega
  have hd_nil : polyTrim d = [] := by
    by_cases hne : polyTrim d = []
    · exact hne
    · exfalso
      let m := (polyTrim d).length - 1
      have hpos : 0 < (polyTrim d).length := by
        cases htd : polyTrim d with
        | nil => exact absurd htd hne
        | cons _ _ => simp
      have hm_ne : polyCoeff d m ≠ 0 := polyTrim_last_ne_zero d hne
      have hm_ge : ∀ j : Nat, m < j → polyCoeff d j = 0 := by
        intro j hj
        rw [← polyCoeff_polyTrim d j]
        exact polyCoeff_eq_zero_of_length_le (polyTrim d) j (by omega)
      have hcoeff_lhs : polyCoeff (polyMulZ d (polyXPowSubZ S c)) (m + S) = polyCoeff d m := by
        rw [polyCoeff_mul_polyXPowSubZ d (_hS := hS) c (m + S)]
        have hgeS : ¬ (m + S < S) := by omega
        have hsub : m + S - S = m := by omega
        have h0 : polyCoeff d (m + S) = 0 := hm_ge (m + S) (by omega)
        rw [if_neg hgeS, hsub, h0]
        omega
      have hcoeff_rhs : polyCoeff s (m + S) = 0 := by
        dsimp only [s]
        rw [polyCoeff_polySubZ, polyCoeff_eq_zero_of_length_le r₂ (m + S) (by omega),
            polyCoeff_eq_zero_of_length_le r₁ (m + S) (by omega)]
        omega
      rw [hds] at hcoeff_lhs
      exact hm_ne (hcoeff_lhs.symm.trans hcoeff_rhs)
  have hq_eq : polyTrim q₁ = polyTrim q₂ := by
    apply (polyTrim_eq_iff _ _).mpr; intro i
    have h0 := (polyTrim_eq_nil_iff d).mp hd_nil i
    dsimp only [d] at h0
    rw [polyCoeff_polySubZ] at h0
    omega
  have hs_nil : polyTrim s = [] := by
    rw [← hds]
    apply (polyTrim_eq_nil_iff _).mpr; intro i
    rw [← polyMulZ_trim_left, hd_nil, polyMulZ_zero_left, polyCoeff_nil]
  have hr_eq : polyTrim r₁ = polyTrim r₂ := by
    apply (polyTrim_eq_iff _ _).mpr; intro i
    have h0 := (polyTrim_eq_nil_iff s).mp hs_nil i
    dsimp only [s] at h0
    rw [polyCoeff_polySubZ] at h0
    omega
  exact ⟨hq_eq, hr_eq⟩

/-! ## Part 2: Embedding `blockPolyQ` / `polyQ` into `ℤ[U]` & Theorem B1.1 -/

/-- Single-block univariate polynomial `∑_{j=0}^{r-1} U^{S*(r - j) + k*j}` in `ℤ[U]`. -/
def blockPolyQZ (k S : Nat) : Nat → IntPoly
  | 0 => []
  | r + 1 => polyAddZ (polyMonomialZ (S * (r + 1)) 1) (polyMulZ (polyMonomialZ k 1) (blockPolyQZ k S r))

/-- Shifted univariate block-list polynomial in `ℤ[U]`. -/
def polyQAuxZ (k S : Nat) : List Block → IntPoly
  | [] => []
  | b :: bs =>
      polyAddZ
        (polyMulZ (polyMonomialZ (k * sumR bs) 1) (blockPolyQZ k S b.r))
        (polyMulZ (polyMonomialZ (S * (b.r + b.e)) 1) (polyQAuxZ k S bs))

/-- Canonical `ℤ[U]` polynomial `Q_{bs}(U)` for block list `bs`. -/
def polyQZ (bs : List Block) : IntPoly :=
  polyQAuxZ (sumRE bs) (sumR bs) bs

private theorem polyTrim_blockPolyQZ (k S : Nat) :
    ∀ r : Nat, polyTrim (blockPolyQZ k S r) = blockPolyQZ k S r
  | 0 => rfl
  | _ + 1 => polyTrim_idem _

private theorem polyTrim_polyQAuxZ (k S : Nat) :
    ∀ bs : List Block, polyTrim (polyQAuxZ k S bs) = polyQAuxZ k S bs
  | [] => rfl
  | _ :: _ => polyTrim_idem _

private theorem polyTrim_polyQZ (bs : List Block) :
    polyTrim (polyQZ bs) = polyQZ bs :=
  polyTrim_polyQAuxZ (sumRE bs) (sumR bs) bs

private theorem intPolyEvalZ_blockPolyQZ (k S : Nat) :
    ∀ r U : Nat, intPolyEvalZ (blockPolyQZ k S r) (U : Int) = (blockPolyQ k S r U : Int)
  | 0, _ => rfl
  | r + 1, U => by
      simp only [blockPolyQZ, blockPolyQ, intPolyEvalZ_polyAddZ, intPolyEvalZ_polyMulZ,
        intPolyEvalZ_polyMonomialZ, Int.one_mul, intPolyEvalZ_blockPolyQZ k S r U]
      push_cast
      rfl

private theorem intPolyEvalZ_polyQAuxZ (k S : Nat) :
    ∀ (bs : List Block) (U : Nat),
      intPolyEvalZ (polyQAuxZ k S bs) (U : Int) = (polyQAux k S bs U : Int)
  | [], _ => rfl
  | b :: bs, U => by
      simp only [polyQAuxZ, polyQAux, intPolyEvalZ_polyAddZ, intPolyEvalZ_polyMulZ,
        intPolyEvalZ_polyMonomialZ, Int.one_mul, intPolyEvalZ_blockPolyQZ,
        intPolyEvalZ_polyQAuxZ k S bs U]
      push_cast
      rfl

private theorem intPolyEvalZ_polyQZ (bs : List Block) (U : Nat) :
    intPolyEvalZ (polyQZ bs) (U : Int) = (polyQ bs U : Int) :=
  intPolyEvalZ_polyQAuxZ (sumRE bs) (sumR bs) bs U

private theorem allNonnegZ_blockPolyQZ (k S : Nat) :
    ∀ r : Nat, AllNonnegZ (blockPolyQZ k S r)
  | 0 => by simp [blockPolyQZ, AllNonnegZ]
  | r + 1 =>
      allNonnegZ_polyAddZ (allNonnegZ_polyMonomialZ _ (by decide : (0 : Int) ≤ 1))
        (allNonnegZ_polyMulZ (allNonnegZ_polyMonomialZ _ (by decide : (0 : Int) ≤ 1))
          (allNonnegZ_blockPolyQZ k S r))

private theorem allNonnegZ_polyQAuxZ (k S : Nat) :
    ∀ bs : List Block, AllNonnegZ (polyQAuxZ k S bs)
  | [] => by simp [polyQAuxZ, AllNonnegZ]
  | b :: bs =>
      allNonnegZ_polyAddZ
        (allNonnegZ_polyMulZ (allNonnegZ_polyMonomialZ _ (by decide : (0 : Int) ≤ 1))
          (allNonnegZ_blockPolyQZ k S b.r))
        (allNonnegZ_polyMulZ (allNonnegZ_polyMonomialZ _ (by decide : (0 : Int) ≤ 1))
          (allNonnegZ_polyQAuxZ k S bs))

private theorem allNonnegZ_polyQZ (bs : List Block) :
    AllNonnegZ (polyQZ bs) :=
  allNonnegZ_polyQAuxZ (sumRE bs) (sumR bs) bs

private theorem polyCoeff_mul_monomial_left_zero {d : Nat} (hd : 1 ≤ d) (p : IntPoly) :
    polyCoeff (polyMulZ (polyMonomialZ d 1) p) 0 = 0 := by
  rw [polyMulZ_comm, polyCoeff_mul_polyMonomialZ_one]
  simp [show (0 : Nat) < d by omega]

private theorem polyCoeff_blockPolyQZ_zero {k S : Nat} (hk : 1 ≤ k) (hS : 1 ≤ S) :
    ∀ r : Nat, polyCoeff (blockPolyQZ k S r) 0 = 0
  | 0 => rfl
  | r + 1 => by
      simp only [blockPolyQZ, polyCoeff_polyAddZ, polyCoeff_polyMonomialZ]
      have hne : (0 : Nat) ≠ S * (r + 1) := by
        have hpos : 1 ≤ S * (r + 1) := Nat.mul_pos hS (Nat.succ_pos r)
        omega
      rw [if_neg hne, polyCoeff_mul_monomial_left_zero hk]
      rfl

private theorem polyCoeff_polyQAuxZ_zero {k S : Nat} (hk : 1 ≤ k) (hS : 1 ≤ S) :
    ∀ bs : List Block, (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e) → polyCoeff (polyQAuxZ k S bs) 0 = 0
  | [], _ => rfl
  | b :: bs, hall => by
      have hrest : ∀ x ∈ bs, 1 ≤ x.r ∧ 1 ≤ x.e := fun x hx => hall x (List.mem_cons_of_mem _ hx)
      simp only [polyQAuxZ, polyCoeff_polyAddZ]
      have h1 : polyCoeff (polyMulZ (polyMonomialZ (k * sumR bs) 1) (blockPolyQZ k S b.r)) 0 = 0 := by
        cases h0 : k * sumR bs with
        | zero =>
          change polyCoeff (polyMulZ [1] (blockPolyQZ k S b.r)) 0 = 0
          rw [polyMulZ_one_left, polyCoeff_polyTrim, polyCoeff_blockPolyQZ_zero hk hS b.r]
        | succ m => exact polyCoeff_mul_monomial_left_zero (by omega) _
      have h2 : polyCoeff (polyMulZ (polyMonomialZ (S * (b.r + b.e)) 1) (polyQAuxZ k S bs)) 0 = 0 := by
        have hb := hall b (List.mem_cons_self _ _)
        have hpos : 1 ≤ S * (b.r + b.e) := Nat.mul_pos hS (by omega)
        exact polyCoeff_mul_monomial_left_zero hpos _
      rw [h1, h2]
      rfl

private theorem sumR_pos_of_mem {b0 : Block} {rest : List Block}
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) : 1 ≤ sumR (b0 :: rest) := by
  have hb0 := hall b0 (List.mem_cons_self _ _)
  change 1 ≤ b0.r + sumR rest
  omega

private theorem sumRE_pos_of_mem {b0 : Block} {rest : List Block}
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) : 1 ≤ sumRE (b0 :: rest) := by
  have hb0 := hall b0 (List.mem_cons_self _ _)
  change 1 ≤ (b0.r + b0.e) + sumRE rest
  omega

private theorem polyQZ_ne_nil (b0 : Block) (rest : List Block)
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) :
    polyQZ (b0 :: rest) ≠ [] := by
  intro hnil
  have hev := intPolyEvalZ_polyQZ (b0 :: rest) 1
  rw [hnil] at hev
  change (0 : Int) = (polyQ (b0 :: rest) 1 : Int) at hev
  have hb0 := hall b0 (List.mem_cons_self _ _)
  have hq_pos : 1 ≤ polyQ (b0 :: rest) 1 := by
    have hbr : b0.r = (b0.r - 1) + 1 := by omega
    have hbp : 1 ≤ blockPolyQ (sumRE (b0 :: rest)) (sumR (b0 :: rest)) b0.r 1 := by
      rw [hbr]
      simp only [blockPolyQ, Nat.one_pow, Nat.one_mul]
      omega
    change 1 ≤ 1 ^ (sumRE (b0 :: rest) * sumR rest) * blockPolyQ (sumRE (b0 :: rest)) (sumR (b0 :: rest)) b0.r 1 +
      1 ^ (sumR (b0 :: rest) * (b0.r + b0.e)) * polyQAux (sumRE (b0 :: rest)) (sumR (b0 :: rest)) rest 1
    simp only [Nat.one_pow, Nat.one_mul]
    omega
  omega

private theorem pow2_le_pow3_int : ∀ r : Nat, (2 ^ r : Int) ≤ (3 ^ r : Int)
  | 0 => by decide
  | r + 1 => by
      have ih := pow2_le_pow3_int r
      have h2 : (0 : Int) ≤ 2 ^ r := by
        induction r with
        | zero => decide
        | succ r' ih' => rw [Int.pow_succ]; omega
      rw [Int.pow_succ, Int.pow_succ]
      omega

private theorem pow2_lt_pow3_int {r : Nat} (hr : 1 ≤ r) : (2 ^ r : Int) < (3 ^ r : Int) := by
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero => decide
    | succ r'' =>
      have hih := ih (by omega)
      have h2 : (0 : Int) < 2 ^ (r'' + 1) := by
        clear hih hr
        induction (r'' + 1) with
        | zero => decide
        | succ n ihn => rw [Int.pow_succ]; omega
      rw [Int.pow_succ, Int.pow_succ]
      omega

private theorem blockPolyQZ_diff_ideal (k S : Nat) (hk : 1 ≤ k) (hS : 1 ≤ S) :
    ∀ r : Nat, ∃ A B : IntPoly,
      AllNonnegZ A ∧
      (2 ≤ r → 2 ≤ polyCoeff A 0) ∧
      polyAddZ (polyMulZ A (polyXPowSubZ k 3)) (polyMulZ B (polyXPowSubZ S 2)) =
        polySubZ (blockPolyQZ k S r) [2 * ((3 ^ r : Int) - (2 ^ r : Int))]
  | 0 => by
      refine ⟨[], [], by simp [AllNonnegZ], fun h => by omega, ?_⟩
      simp [blockPolyQZ, polyMulZ_zero_left, polyAddZ_zero_left, polySubZ]
      rfl
  | r + 1 => by
      obtain ⟨Ar, Br, hAr_nn, _, hAr_eq⟩ := blockPolyQZ_diff_ideal k S hk hS r
      let d : Int := 2 * ((3 ^ r : Int) - (2 ^ r : Int))
      have hd_nn : 0 ≤ d := by
        have := pow2_le_pow3_int r
        dsimp only [d]; omega
      let A' := polyAddZ (polyMulZ (polyMonomialZ k 1) Ar) [d]
      let B' := polyAddZ (powDiffQuotZ (polyMonomialZ S 1) 2 (r + 1)) (polyMulZ (polyMonomialZ k 1) Br)
      refine ⟨A', B', ?_, ?_, ?_⟩
      · exact allNonnegZ_polyAddZ
          (allNonnegZ_polyMulZ (allNonnegZ_polyMonomialZ k (by decide : (0 : Int) ≤ 1)) hAr_nn)
          (by intro x hx; rcases List.mem_singleton.mp hx with rfl; exact hd_nn)
      · intro hr2
        dsimp only [A']
        rw [polyCoeff_polyAddZ, polyCoeff_mul_monomial_left_zero hk, Int.zero_add, polyCoeff_cons_zero]
        have hlt := pow2_lt_pow3_int (by omega : 1 ≤ r)
        dsimp only [d]
        omega
      · have hpowS := powDiffQuotZ_mul_sub (polyMonomialZ S 1) 2 (r + 1)
        change polyMulZ (powDiffQuotZ (polyMonomialZ S 1) 2 (r + 1)) (polyXPowSubZ S 2) =
          polySubZ (polyPowZ (polyMonomialZ S 1) (r + 1)) [2 ^ (r + 1)] at hpowS
        rw [polyPowZ_monomial] at hpowS
        dsimp only [A', B']
        rw [polyMulZ_add_left, polyMulZ_add_left, polyMulZ_assoc, polyMulZ_assoc,
            hpowS]
        have hrearr :
            polyAddZ
              (polyAddZ (polyMulZ (polyMonomialZ k 1) (polyMulZ Ar (polyXPowSubZ k 3)))
                        (polyMulZ [d] (polyXPowSubZ k 3)))
              (polyAddZ (polySubZ (polyMonomialZ (S * (r + 1)) 1) [2 ^ (r + 1)])
                        (polyMulZ (polyMonomialZ k 1) (polyMulZ Br (polyXPowSubZ S 2)))) =
            polyAddZ
              (polyMulZ (polyMonomialZ k 1)
                (polyAddZ (polyMulZ Ar (polyXPowSubZ k 3)) (polyMulZ Br (polyXPowSubZ S 2))))
              (polyAddZ (polyMulZ [d] (polyXPowSubZ k 3))
                        (polySubZ (polyMonomialZ (S * (r + 1)) 1) [2 ^ (r + 1)])) := by
          rw [polyMulZ_add_right]
          apply polyEq_of_coeff (polyTrim_polyAddZ _ _) (polyTrim_polyAddZ _ _)
          intro i
          simp only [polyCoeff_polyAddZ]
          omega
        rw [hrearr, hAr_eq]
        have hd_mul : polyMulZ [d] (polyXPowSubZ k 3) =
            polySubZ (polyMulZ (polyMonomialZ k 1) [d]) [3 * d] := by
          rw [polyXPowSubZ, polyMulZ_sub_right, polyMulZ_comm [d] (polyMonomialZ k 1)]
          apply polyEq_of_coeff (polyTrim_polySubZ _ _) (polyTrim_polySubZ _ _)
          intro i
          simp only [polyCoeff_polySubZ, ← polyScaleZ_eq_mul_singleton, polyCoeff_polyScaleZ]
          cases i with
          | zero => simp [polyCoeff]; omega
          | succ i' => simp [polyCoeff]
        rw [polyMulZ_sub_right, hd_mul]
        apply polyEq_of_coeff (polyTrim_polyAddZ _ _) (polyTrim_polySubZ _ _)
        intro i
        rw [blockPolyQZ]
        simp only [polyCoeff_polySubZ, polyCoeff_polyAddZ]
        have hmul_d : polyCoeff (polyMulZ (polyMonomialZ k 1) [2 * ((3 ^ r : Int) - (2 ^ r : Int))]) i =
            polyCoeff (polyMulZ (polyMonomialZ k 1) [d]) i := rfl
        have hp3 : (3 ^ (r + 1) : Int) = 3 * (3 ^ r : Int) := by rw [Int.pow_succ]; omega
        have hp2 : (2 ^ (r + 1) : Int) = 2 * (2 ^ r : Int) := by rw [Int.pow_succ]; omega
        cases i with
        | zero =>
          simp only [polyCoeff_cons_zero]
          dsimp only [d] at hmul_d ⊢
          omega
        | succ i' =>
          simp only [polyCoeff_cons_succ, polyCoeff_nil]
          omega

private theorem polyCoeff_powDiffQuotZ_monomial_zero {k : Nat} (hk : 1 ≤ k) (c : Int) :
    ∀ m : Nat, 1 ≤ m → polyCoeff (powDiffQuotZ (polyMonomialZ k 1) c m) 0 = c ^ (m - 1)
  | 0, hm => by omega
  | m + 1, _ => by
      simp only [powDiffQuotZ, polyCoeff_polyAddZ, polyCoeff_mul_monomial_left_zero hk, Int.add_zero]
      rw [polyCoeff_polyScaleZ, polyCoeff_cons_zero, Int.mul_one, Nat.add_sub_cancel]

private theorem polyQAuxZ_diff_ideal (k S : Nat) (hk : 1 ≤ k) (hS : 1 ≤ S) :
    ∀ bs : List Block, (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e) →
      ∃ A B : IntPoly,
        AllNonnegZ A ∧
        (2 ≤ sumR bs → 2 ≤ polyCoeff A 0) ∧
        polyAddZ (polyMulZ A (polyXPowSubZ k 3)) (polyMulZ B (polyXPowSubZ S 2)) =
          polySubZ (polyQAuxZ k S bs) [2 * (waveSum bs : Int)]
  | [], _ => by
      refine ⟨[], [], by simp [AllNonnegZ], fun h => by simp [sumR] at h, ?_⟩
      simp [polyQAuxZ, waveSum, polyMulZ_zero_left, polyAddZ_zero_left, polySubZ]
      rfl
  | b :: rest, hall => by
      have hb := hall b (List.mem_cons_self _ _)
      have hrest : ∀ x ∈ rest, 1 ≤ x.r ∧ 1 ≤ x.e := fun x hx => hall x (List.mem_cons_of_mem _ hx)
      obtain ⟨Ab, Bb, hAb_nn, hAb_c0, hAb_eq⟩ := blockPolyQZ_diff_ideal k S hk hS b.r
      obtain ⟨Ar, Br, hAr_nn, _, hAr_eq⟩ := polyQAuxZ_diff_ideal k S hk hS rest hrest
      let m1 := sumR rest
      let m2 := b.r + b.e
      let dr : Int := 2 * ((3 ^ b.r : Int) - (2 ^ b.r : Int))
      let dw : Int := 2 * (waveSum rest : Int)
      have hdr_nn : 0 ≤ dr := by have := pow2_le_pow3_int b.r; dsimp only [dr]; omega
      let Q1 := powDiffQuotZ (polyMonomialZ k 1) 3 m1
      let Q2 := powDiffQuotZ (polyMonomialZ S 1) 2 m2
      let A := polyAddZ (polyMulZ (polyMonomialZ (k * m1) 1) Ab)
                  (polyAddZ (polyScaleZ dr Q1) (polyMulZ (polyMonomialZ (S * m2) 1) Ar))
      let B := polyAddZ (polyMulZ (polyMonomialZ (k * m1) 1) Bb)
                  (polyAddZ (polyScaleZ dw Q2) (polyMulZ (polyMonomialZ (S * m2) 1) Br))
      refine ⟨A, B, ?_, ?_, ?_⟩
      · apply allNonnegZ_polyAddZ
        · exact allNonnegZ_polyMulZ (allNonnegZ_polyMonomialZ _ (by decide : (0 : Int) ≤ 1)) hAb_nn
        · apply allNonnegZ_polyAddZ
          · exact allNonnegZ_polyScaleZ hdr_nn
              (allNonnegZ_powDiffQuotZ (allNonnegZ_polyMonomialZ _ (by decide : (0 : Int) ≤ 1))
                (by decide : (0 : Int) ≤ 3) m1)
          · exact allNonnegZ_polyMulZ (allNonnegZ_polyMonomialZ _ (by decide : (0 : Int) ≤ 1)) hAr_nn
      · intro hS2
        have h1_nn : 0 ≤ polyCoeff (polyMulZ (polyMonomialZ (k * m1) 1) Ab) 0 :=
          (allNonnegZ_iff_coeff _).mp
            (allNonnegZ_polyMulZ (allNonnegZ_polyMonomialZ _ (by decide : (0 : Int) ≤ 1)) hAb_nn) 0
        have h2_nn : 0 ≤ polyCoeff (polyScaleZ dr Q1) 0 :=
          (allNonnegZ_iff_coeff _).mp
            (allNonnegZ_polyScaleZ hdr_nn
              (allNonnegZ_powDiffQuotZ (allNonnegZ_polyMonomialZ _ (by decide : (0 : Int) ≤ 1))
                (by decide : (0 : Int) ≤ 3) m1)) 0
        have h3_nn : 0 ≤ polyCoeff (polyMulZ (polyMonomialZ (S * m2) 1) Ar) 0 :=
          (allNonnegZ_iff_coeff _).mp
            (allNonnegZ_polyMulZ (allNonnegZ_polyMonomialZ _ (by decide : (0 : Int) ≤ 1)) hAr_nn) 0
        dsimp only [A]
        rw [polyCoeff_polyAddZ, polyCoeff_polyAddZ]
        cases rest with
        | nil =>
          have hm1 : m1 = 0 := rfl
          have hbr2 : 2 ≤ b.r := by
            have : sumR [b] = b.r + 0 := rfl
            omega
          have hc0 := hAb_c0 hbr2
          have hterm1 : polyCoeff (polyMulZ (polyMonomialZ (k * m1) 1) Ab) 0 = polyCoeff Ab 0 := by
            rw [hm1, Nat.mul_zero]
            change polyCoeff (polyMulZ [1] Ab) 0 = polyCoeff Ab 0
            rw [polyMulZ_one_left, polyCoeff_polyTrim]
          omega
        | cons b1 rest' =>
          have hm1_pos : 1 ≤ m1 := by
            have hb1 := hrest b1 (List.mem_cons_self _ _)
            dsimp only [m1]
            change 1 ≤ b1.r + sumR rest'
            omega
          have hq1_c0 : polyCoeff Q1 0 = (3 : Int) ^ (m1 - 1) :=
            polyCoeff_powDiffQuotZ_monomial_zero hk 3 m1 hm1_pos
          have h3pow_ge1 : (1 : Int) ≤ (3 : Int) ^ (m1 - 1) := by
            clear hAb_eq hAr_eq
            induction (m1 - 1) with
            | zero => decide
            | succ t iht => rw [Int.pow_succ]; omega
          have hdr_ge2 : 2 ≤ dr := by
            have hlt := pow2_lt_pow3_int hb.1
            dsimp only [dr]; omega
          have hterm2 : 2 ≤ polyCoeff (polyScaleZ dr Q1) 0 := by
            rw [polyCoeff_polyScaleZ, hq1_c0]
            have hmul := Int.mul_le_mul_of_nonneg_left h3pow_ge1 hdr_nn
            omega
          omega
      · have hpowK := powDiffQuotZ_mul_sub (polyMonomialZ k 1) 3 m1
        have hpowS := powDiffQuotZ_mul_sub (polyMonomialZ S 1) 2 m2
        change polyMulZ Q1 (polyXPowSubZ k 3) = polySubZ (polyPowZ (polyMonomialZ k 1) m1) [3 ^ m1] at hpowK
        change polyMulZ Q2 (polyXPowSubZ S 2) = polySubZ (polyPowZ (polyMonomialZ S 1) m2) [2 ^ m2] at hpowS
        rw [polyPowZ_monomial] at hpowK hpowS
        dsimp only [A, B]
        simp only [polyMulZ_add_left, polyMulZ_scale_left, polyMulZ_assoc]
        rw [hpowK, hpowS]
        have hrearr :
            polyAddZ
              (polyAddZ (polyMulZ (polyMonomialZ (k * m1) 1) (polyMulZ Ab (polyXPowSubZ k 3)))
                (polyAddZ (polyScaleZ dr (polySubZ (polyMonomialZ (k * m1) 1) [3 ^ m1]))
                  (polyMulZ (polyMonomialZ (S * m2) 1) (polyMulZ Ar (polyXPowSubZ k 3)))))
              (polyAddZ (polyMulZ (polyMonomialZ (k * m1) 1) (polyMulZ Bb (polyXPowSubZ S 2)))
                (polyAddZ (polyScaleZ dw (polySubZ (polyMonomialZ (S * m2) 1) [2 ^ m2]))
                  (polyMulZ (polyMonomialZ (S * m2) 1) (polyMulZ Br (polyXPowSubZ S 2))))) =
            polyAddZ
              (polyAddZ
                (polyMulZ (polyMonomialZ (k * m1) 1)
                  (polyAddZ (polyMulZ Ab (polyXPowSubZ k 3)) (polyMulZ Bb (polyXPowSubZ S 2))))
                (polyScaleZ dr (polySubZ (polyMonomialZ (k * m1) 1) [3 ^ m1])))
              (polyAddZ
                (polyMulZ (polyMonomialZ (S * m2) 1)
                  (polyAddZ (polyMulZ Ar (polyXPowSubZ k 3)) (polyMulZ Br (polyXPowSubZ S 2))))
                (polyScaleZ dw (polySubZ (polyMonomialZ (S * m2) 1) [2 ^ m2]))) := by
          rw [polyMulZ_add_right, polyMulZ_add_right]
          apply polyEq_of_coeff (polyTrim_polyAddZ _ _) (polyTrim_polyAddZ _ _)
          intro i
          simp only [polyCoeff_polyAddZ]
          omega
        rw [hrearr, hAb_eq, hAr_eq]
        have hcancel : ∀ (X : IntPoly) (P : IntPoly) (d c : Int),
            polyAddZ (polyMulZ X (polySubZ P [d])) (polyScaleZ d (polySubZ X [c])) =
              polySubZ (polyMulZ X P) [d * c] := by
          intro X P d c
          rw [polyMulZ_sub_right, polyScaleZ_eq_mul_singleton, polyMulZ_sub_right]
          have hxc : polyMulZ X [d] = polyMulZ [d] X := polyMulZ_comm X [d]
          have hdc : polyMulZ [d] [c] = polyTrim [d * c] := by
            rw [← polyTrim_polyMulZ]
            apply (polyTrim_eq_iff _ _).mpr; intro i
            rw [← polyScaleZ_eq_mul_singleton, polyCoeff_polyScaleZ]
            cases i with
            | zero => simp [polyCoeff]
            | succ i' => simp [polyCoeff]
          have hsub_trim : ∀ u v : IntPoly, polySubZ u (polyTrim v) = polySubZ u v := by
            intro u v
            apply polyEq_of_coeff (polyTrim_polySubZ _ _) (polyTrim_polySubZ _ _)
            intro i
            simp only [polyCoeff_polySubZ, polyCoeff_polyTrim]
          rw [hxc, hdc, hsub_trim]
          apply polyEq_of_coeff (polyTrim_polyAddZ _ _) (polyTrim_polySubZ _ _)
          intro i
          simp only [polyCoeff_polySubZ, polyCoeff_polyAddZ]
          omega
        rw [hcancel (polyMonomialZ (k * m1) 1) (blockPolyQZ k S b.r) dr ((3 : Int) ^ m1),
            hcancel (polyMonomialZ (S * m2) 1) (polyQAuxZ k S rest) dw ((2 : Int) ^ m2)]
        apply polyEq_of_coeff (polyTrim_polyAddZ _ _) (polyTrim_polySubZ _ _)
        intro i
        rw [polyQAuxZ, waveSum]
        simp only [polyCoeff_polySubZ, polyCoeff_polyAddZ]
        have h2le3b : 2 ^ b.r ≤ 3 ^ b.r := Nat.pow_le_pow_left (by decide) b.r
        have hofNat_pow : ∀ a n : Nat, ((a ^ n : Nat) : Int) = (a : Int) ^ n := by
          intro a n
          induction n with
          | zero => rfl
          | succ n ihn => rw [Nat.pow_succ, Int.pow_succ, Int.ofNat_mul, ihn]
        have h3eq : ((3 : Nat) : Int) = 3 := rfl
        have h2eq : ((2 : Nat) : Int) = 2 := rfl
        have hwave_eq : dr * (3 : Int) ^ m1 + dw * (2 : Int) ^ m2 =
            2 * ((3 ^ sumR rest * (3 ^ b.r - 2 ^ b.r) + 2 ^ (b.r + b.e) * waveSum rest : Nat) : Int) := by
          dsimp only [dr, dw, m1, m2]
          rw [Int.ofNat_add, Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_sub h2le3b,
              hofNat_pow, hofNat_pow, hofNat_pow, hofNat_pow, h3eq, h2eq]
          rw [Int.mul_add]
          have h1 : 2 * ((3 : Int) ^ b.r - (2 : Int) ^ b.r) * (3 : Int) ^ sumR rest =
              2 * ((3 : Int) ^ sumR rest * ((3 : Int) ^ b.r - (2 : Int) ^ b.r)) := by ac_rfl
          have h2 : 2 * (waveSum rest : Int) * (2 : Int) ^ (b.r + b.e) =
              2 * ((2 : Int) ^ (b.r + b.e) * (waveSum rest : Int)) := by ac_rfl
          rw [h1, h2]
        cases i with
        | zero =>
          simp only [polyCoeff_cons_zero]
          rw [← hwave_eq]
          dsimp only [m1, m2]
          omega
        | succ i' =>
          simp only [polyCoeff_cons_succ, polyCoeff_nil]
          dsimp only [m1, m2]
          omega

/-- **Theorem B1.1**: Unconditional `ℤ[U]` ideal identity for `polyQZ bs - [2 * waveSum bs]`
    and the resultant norm identity `AD * (U^k - 3) - BD * (U^S - 2) = [2^k - 3^S]`. -/
theorem polyQZ_diff_waveSum_and_D_in_ideal
    (b0 : Block) (rest : List Block)
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) :
    let bs := b0 :: rest
    let k := sumRE bs
    let S := sumR bs
    let fK := polyXPowSubZ k 3
    let fS := polyXPowSubZ S 2
    (∃ Ap B0 : IntPoly,
      AllNonnegZ Ap ∧
      (2 ≤ S → 2 ≤ polyCoeff Ap 0) ∧
      polyAddZ (polyMulZ Ap fK) (polyMulZ B0 fS) =
        polySubZ (polyQZ bs) [2 * (waveSum bs : Int)]) ∧
    polySubZ (polyMulZ (powDiffQuotZ (polyMonomialZ k 1) 3 S) fK)
             (polyMulZ (powDiffQuotZ (polyMonomialZ S 1) 2 k) fS) =
      polyTrim [(2 ^ k : Int) - (3 ^ S : Int)] := by
  intro bs k S fK fS
  refine ⟨?_, powDiffQuotZ_monomial_resultant k S⟩
  exact polyQAuxZ_diff_ideal k S (sumRE_pos_of_mem hall) (sumR_pos_of_mem hall) bs hall

/-! ## Part 3: Exact Three-Way Ideal Membership Equivalence (Theorem B1.2) -/

private theorem divRem_of_eq {S : Nat} (hS : 1 ≤ S) (c : Int) {p q r : IntPoly}
    (hr : r.length ≤ S) (heq : polyAddZ (polyMulZ q (polyXPowSubZ S c)) r = polyTrim p) :
    (polyDivRemXPowSubZ S hS c p).2 = polyTrim r := by
  have hspec := polyDivRemXPowSubZ_spec S hS c p
  have huniq := polyDivRemXPowSubZ_unique S hS c hspec.2.1 hr (hspec.1.trans heq.symm)
  rw [← hspec.2.2, huniq.2]

private theorem divRem_add {S : Nat} (hS : 1 ≤ S) (c : Int) (p₁ p₂ : IntPoly) :
    (polyDivRemXPowSubZ S hS c (polyAddZ p₁ p₂)).2 =
      polyAddZ (polyDivRemXPowSubZ S hS c p₁).2 (polyDivRemXPowSubZ S hS c p₂).2 := by
  have hs1 := polyDivRemXPowSubZ_spec S hS c p₁
  have hs2 := polyDivRemXPowSubZ_spec S hS c p₂
  let r := polyAddZ (polyDivRemXPowSubZ S hS c p₁).2 (polyDivRemXPowSubZ S hS c p₂).2
  have hr_len : r.length ≤ S := by
    have hle := polyAddZ_length_le (polyDivRemXPowSubZ S hS c p₁).2 (polyDivRemXPowSubZ S hS c p₂).2
    have h1 := hs1.2.1
    have h2 := hs2.2.1
    dsimp only [r]
    omega
  have heq : polyAddZ
      (polyMulZ (polyAddZ (polyDivRemXPowSubZ S hS c p₁).1 (polyDivRemXPowSubZ S hS c p₂).1)
        (polyXPowSubZ S c)) r = polyTrim (polyAddZ p₁ p₂) := by
    rw [polyMulZ_add_left, polyTrim_polyAddZ]
    apply polyEq_of_coeff (polyTrim_polyAddZ _ _) (polyTrim_polyAddZ _ _)
    intro i
    have h1 := congrArg (fun x => polyCoeff x i) hs1.1
    have h2 := congrArg (fun x => polyCoeff x i) hs2.1
    dsimp only at h1 h2
    simp only [polyCoeff_polyAddZ, polyCoeff_polyTrim] at h1 h2 ⊢
    dsimp only [r]
    rw [polyCoeff_polyAddZ]
    omega
  have hres := divRem_of_eq hS c hr_len heq
  rw [polyTrim_polyAddZ] at hres
  exact hres

private theorem divRem_scale {S : Nat} (hS : 1 ≤ S) (c a : Int) (p : IntPoly) :
    (polyDivRemXPowSubZ S hS c (polyScaleZ a p)).2 =
      polyScaleZ a (polyDivRemXPowSubZ S hS c p).2 := by
  have hs := polyDivRemXPowSubZ_spec S hS c p
  let r := polyScaleZ a (polyDivRemXPowSubZ S hS c p).2
  have hr_len : r.length ≤ S :=
    Nat.le_trans (polyScaleZ_length_le a _) hs.2.1
  have heq : polyAddZ
      (polyMulZ (polyScaleZ a (polyDivRemXPowSubZ S hS c p).1) (polyXPowSubZ S c)) r =
        polyTrim (polyScaleZ a p) := by
    rw [polyMulZ_scale_left, ← polyScaleZ_add, hs.1, polyTrim_polyScaleZ,
        polyScaleZ_eq_mul_singleton, polyMulZ_trim_right, ← polyScaleZ_eq_mul_singleton]
  have hres := divRem_of_eq hS c hr_len heq
  rw [polyTrim_polyScaleZ] at hres
  exact hres

private theorem divRem_rem_eq_self {S : Nat} (hS : 1 ≤ S) (c : Int) {r : IntPoly}
    (hr : r.length ≤ S) :
    (polyDivRemXPowSubZ S hS c r).2 = polyTrim r := by
  unfold polyDivRemXPowSubZ
  rw [dif_pos hr]

private theorem divRem_mul_self {S : Nat} (hS : 1 ≤ S) (c : Int) (q : IntPoly) :
    (polyDivRemXPowSubZ S hS c (polyMulZ q (polyXPowSubZ S c))).2 = [] :=
  divRem_of_eq hS c (p := polyMulZ q (polyXPowSubZ S c)) (q := q) (r := [])
    (by simp) (by rw [polyAddZ_zero_right, polyTrim_polyMulZ])

private theorem divRem_zero_of_scale_zero {S : Nat} (hS : 1 ≤ S) (c : Int) {a : Int} (ha : a ≠ 0)
    {p : IntPoly} (hzero : (polyDivRemXPowSubZ S hS c (polyScaleZ a p)).2 = []) :
    (polyDivRemXPowSubZ S hS c p).2 = [] := by
  rw [divRem_scale] at hzero
  have hspec := polyDivRemXPowSubZ_spec S hS c p
  rw [← hspec.2.2]
  apply (polyTrim_eq_nil_iff _).mpr; intro i
  have hi := congrArg (fun x => polyCoeff x i) hzero
  dsimp only at hi
  rw [polyCoeff_polyScaleZ, polyCoeff_nil] at hi
  rcases Int.mul_eq_zero.mp hi with ha0 | hr0
  · exact absurd ha0 ha
  · exact hr0

private theorem int_pow2_eq : ∀ k : Nat, ((2 ^ k : Nat) : Int) = (2 : Int) ^ k
  | 0 => rfl
  | k + 1 => by
      rw [Nat.pow_succ, Int.pow_succ, Int.ofNat_mul, int_pow2_eq k]
      rfl

private theorem int_pow3_eq : ∀ S : Nat, ((3 ^ S : Nat) : Int) = (3 : Int) ^ S
  | 0 => rfl
  | S + 1 => by
      rw [Nat.pow_succ, Int.pow_succ, Int.ofNat_mul, int_pow3_eq S]
      rfl

private theorem d_signed_ne_zero {k S : Nat} (hk : 1 ≤ k) (_hS : 1 ≤ S) :
    (2 ^ k : Int) - (3 ^ S : Int) ≠ 0 := by
  intro heq
  rw [← int_pow2_eq k, ← int_pow3_eq S] at heq
  have hnat : (2 ^ k : Nat) = 3 ^ S := by omega
  have hk' : k = (k - 1) + 1 := by omega
  have h2even : (2 ^ k) % 2 = 0 := by rw [hk', Nat.pow_succ]; omega
  have h3odd : (3 ^ S) % 2 = 1 := by
    clear hk _hS heq hnat hk' h2even
    induction S with
    | zero => decide
    | succ s ih => rw [Nat.pow_succ]; omega
  rw [hnat] at h2even
  omega

private theorem dvd_natAbsDiff_int_iff (a b : Nat) (x : Int) :
    (natAbsDiff a b : Int) ∣ x ↔ ((a : Int) - (b : Int)) ∣ x := by
  unfold natAbsDiff
  split
  · next hle =>
    have heq : ((b - a : Nat) : Int) = - ((a : Int) - (b : Int)) := by omega
    rw [heq]
    exact Int.neg_dvd
  · next hgt =>
    have heq : ((a - b : Nat) : Int) = (a : Int) - (b : Int) := by omega
    rw [heq]

private theorem pigeonhole_nat_s4 (M : Nat) :
    ∀ f : Nat → Nat, (∀ i, i ≤ M → f i < M) →
      ∃ i j, i < j ∧ j ≤ M ∧ f i = f j := by
  induction M with
  | zero =>
    intro f hf
    have := hf 0 (Nat.le_refl 0)
    omega
  | succ M ih =>
    intro f hf
    by_cases hhit : ∃ a, a ≤ M + 1 ∧ f a = M
    · rcases hhit with ⟨a, ha_le, hfa⟩
      by_cases hhit2 : ∃ b, b ≤ M + 1 ∧ b ≠ a ∧ f b = M
      · rcases hhit2 with ⟨b, hb_le, hne, hfb⟩
        by_cases hlt : a < b
        · exact ⟨a, b, hlt, hb_le, by rw [hfa, hfb]⟩
        · exact ⟨b, a, by omega, ha_le, by rw [hfb, hfa]⟩
      · let g : Nat → Nat := fun i => if i < a then f i else f (i + 1)
        have hg : ∀ i, i ≤ M → g i < M := by
          intro i hi
          dsimp only [g]
          by_cases hia : i < a
          · simp only [hia, ite_true]
            have hlt := hf i (by omega)
            have hne : f i ≠ M := fun heq => hhit2 ⟨i, by omega, by omega, heq⟩
            omega
          · simp only [hia, ite_false]
            have hlt := hf (i + 1) (by omega)
            have hne : f (i + 1) ≠ M := fun heq => hhit2 ⟨i + 1, by omega, by omega, heq⟩
            omega
        obtain ⟨i, j, hij, hj_le, hgeq⟩ := ih g hg
        let pi := if i < a then i else i + 1
        let pj := if j < a then j else j + 1
        refine ⟨pi, pj, ?_, ?_, ?_⟩
        · simp only [pi, pj]
          split <;> split <;> omega
        · simp only [pj]
          split <;> omega
        · simp only [pi, pj]
          by_cases hia : i < a <;> by_cases hja : j < a <;>
            simp [g, hia, hja] at hgeq ⊢ <;> exact hgeq
    · have hf' : ∀ i, i ≤ M → f i < M := by
        intro i hi
        have hlt := hf i (by omega)
        have hne : f i ≠ M := fun heq => hhit ⟨i, by omega, heq⟩
        omega
      obtain ⟨i, j, hij, hj_le, heq⟩ := ih f hf'
      exact ⟨i, j, hij, by omega, heq⟩

private theorem dvd_sub_of_mod_eq_s4 {x y D : Nat} (hD : 0 < D) (hle : y ≤ x)
    (hmod : x % D = y % D) : D ∣ x - y := by
  have hx := Nat.div_add_mod x D
  have hy := Nat.div_add_mod y D
  have hq : y / D ≤ x / D := by
    rcases Nat.lt_or_ge (x / D) (y / D) with hbad | hok
    · exfalso
      have h1 : x / D + 1 ≤ y / D := hbad
      have h2 := Nat.mul_le_mul_left D h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      have hx_mod := Nat.mod_lt x hD
      omega
    · exact hok
  refine ⟨x / D - y / D, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem coprime_pow_right_s4 {x y : Nat}
    (hcop : ∀ d, d ∣ x → d ∣ y → d = 1) :
    ∀ n d, d ∣ x → d ∣ y ^ n → d = 1 := by
  intro n
  induction n with
  | zero =>
    intro d _ hd1
    have hle : d ≤ 1 := Nat.le_of_dvd (by decide) hd1
    rcases hd1 with ⟨q, hq⟩
    cases d with
    | zero => simp at hq
    | succ d' => omega
  | succ n ih =>
    intro d hdx hdp
    rw [Nat.pow_succ] at hdp
    have hcop_dy : ∀ t, t ∣ d → t ∣ y → t = 1 := fun t htd hty =>
      hcop t (Nat.dvd_trans htd hdx) hty
    have hdn : d ∣ y ^ n := by
      rw [Nat.mul_comm] at hdp
      exact euclid_coprime_dvd hcop_dy hdp
    exact ih d hdx hdn

private theorem odd_coprime_two_s4 {D : Nat} (hodd : D % 2 = 1) :
    ∀ d : Nat, d ∣ D → d ∣ 2 → d = 1 := by
  intro d hdD hd2
  have hd_odd : d % 2 = 1 := by
    rcases hdD with ⟨q, hq⟩
    have hm := Nat.mul_mod d q 2
    rw [← hq, hodd] at hm
    by_cases h0 : d % 2 = 0
    · rw [h0] at hm; simp at hm
    · omega
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd2
  rcases hd2 with ⟨q, hq⟩
  cases d with
  | zero => simp at hq
  | succ d' => omega

private theorem pow_mod_congr_s4 {a b D : Nat} (h : a % D = b % D) :
    ∀ n : Nat, (a ^ n) % D = (b ^ n) % D := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, Nat.mul_mod (b ^ n) b D, ih, h]

private theorem add_mod_congr_s4 {a₁ a₂ b₁ b₂ D : Nat} (ha : a₁ % D = a₂ % D) (hb : b₁ % D = b₂ % D) :
    (a₁ + b₁) % D = (a₂ + b₂) % D := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

private theorem mod_eq_cancel_coprime_s4 {M x y D : Nat} (hD : 1 ≤ D)
    (hcop : ∀ d, d ∣ D → d ∣ M → d = 1)
    (h : (M * x) % D = (M * y) % D) :
    x % D = y % D := by
  let rx := x % D
  let ry := y % D
  have hrx_lt : rx < D := Nat.mod_lt _ (by omega)
  have hry_lt : ry < D := Nat.mod_lt _ (by omega)
  have hmod : (M * rx) % D = (M * ry) % D := by
    dsimp only [rx, ry]
    rw [Nat.mul_mod M (x % D) D, Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod M (y % D) D, Nat.mod_mod, ← Nat.mul_mod]
    exact h
  have hdvd_diff : ∀ a b : Nat, a ≤ b → b < D → (M * a) % D = (M * b) % D → a = b := by
    intro a b hab hbD heq
    by_cases hlt : a < b
    · exfalso
      have hdvd : D ∣ M * (b - a) := by
        rw [Nat.mul_sub_left_distrib]
        exact dvd_sub_of_mod_eq_s4 (by omega) (Nat.mul_le_mul_left M hab) heq.symm
      have hdvd_ba : D ∣ b - a := euclid_coprime_dvd hcop hdvd
      have hle_ba := Nat.le_of_dvd (by omega) hdvd_ba
      omega
    · omega
  by_cases hle : rx ≤ ry
  · exact hdvd_diff rx ry hle hry_lt hmod
  · exact (hdvd_diff ry rx (by omega) hrx_lt hmod.symm).symm

private theorem bezout_of_gcd_eq_one_s4 {k S : Nat} (hk : 1 ≤ k) (hS : 1 ≤ S)
    (hgcd : Nat.gcd k S = 1) :
    ∃ a b : Nat, a * k = b * S + 1 := by
  by_cases hS1 : S = 1
  · subst hS1
    exact ⟨1, k - 1, by omega⟩
  · have hS2 : 2 ≤ S := by omega
    have hcop : ∀ d : Nat, d ∣ S → d ∣ k → d = 1 := by
      intro d hdS hdk
      have hdg := Nat.dvd_gcd hdk hdS
      rw [hgcd] at hdg
      have hle : d ≤ 1 := Nat.le_of_dvd (by decide) hdg
      rcases hdg with ⟨q, hq⟩
      cases d with
      | zero => simp at hq
      | succ _ => omega
    let f : Nat → Nat := fun t => if t = S then 1 else (t * k) % S
    have hf : ∀ t : Nat, t ≤ S → f t < S := by
      intro t _
      dsimp only [f]
      split
      · omega
      · exact Nat.mod_lt _ (by omega)
    obtain ⟨i, j, hij, hjS, hfeq⟩ := pigeonhole_nat_s4 S f hf
    by_cases hj_lt : j < S
    · exfalso
      have hi_ne : i ≠ S := by omega
      have hj_ne : j ≠ S := by omega
      dsimp only [f] at hfeq
      rw [if_neg hi_ne, if_neg hj_ne] at hfeq
      have hle_ij : i * k ≤ j * k := Nat.mul_le_mul_right k (by omega)
      have hdvd_diff : S ∣ (j - i) * k := by
        rw [Nat.mul_sub_right_distrib]
        exact dvd_sub_of_mod_eq_s4 (by omega) hle_ij hfeq.symm
      have hdvd_ji : S ∣ j - i := by
        rw [Nat.mul_comm] at hdvd_diff
        exact euclid_coprime_dvd hcop hdvd_diff
      have hle_ji := Nat.le_of_dvd (by omega) hdvd_ji
      omega
    · have hj_eq : j = S := by omega
      have hi_ne : i ≠ S := by omega
      dsimp only [f] at hfeq
      rw [if_neg hi_ne, if_pos hj_eq] at hfeq
      refine ⟨i, i * k / S, ?_⟩
      have hdiv := Nat.div_add_mod (i * k) S
      rw [hfeq, Nat.mul_comm S (i * k / S)] at hdiv
      exact hdiv.symm

private theorem blockPolyQ_mod_equiv_s4 {k S D U : Nat} (_hD : 1 ≤ D)
    (hUS : (U ^ S) % D = 2 % D) (hUk : (U ^ k) % D = 3 % D) :
    ∀ r : Nat, blockPolyQ k S r U % D = (2 * (3 ^ r - 2 ^ r)) % D := by
  intro r
  induction r with
  | zero => simp [blockPolyQ]
  | succ r ih =>
    simp only [blockPolyQ]
    have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
    have hterm1 : (U ^ (S * (r + 1))) % D = (2 ^ (r + 1)) % D := by
      rw [Nat.pow_mul]; exact pow_mod_congr_s4 hUS (r + 1)
    have hterm2 : (U ^ k * blockPolyQ k S r U) % D = (3 * (2 * (3 ^ r - 2 ^ r))) % D := by
      rw [Nat.mul_mod, hUk, ih, ← Nat.mul_mod]
    rw [add_mod_congr_s4 hterm1 hterm2]
    congr 1
    rw [Nat.pow_succ 2 r, Nat.pow_succ 3 r, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    have hmul : 3 * (2 * 2 ^ r) ≤ 3 * (2 * 3 ^ r) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 2 h2le3)
    omega

private theorem polyQAux_mod_equiv_s4 {k S D U : Nat} (hD : 1 ≤ D)
    (hUS : (U ^ S) % D = 2 % D) (hUk : (U ^ k) % D = 3 % D) :
    ∀ bs : List Block, polyQAux k S bs U % D = (2 * waveSum bs) % D := by
  intro bs
  induction bs with
  | nil => simp [polyQAux, waveSum]
  | cons blk rest ih =>
    simp only [polyQAux, waveSum]
    have h1a : (U ^ (k * sumR rest)) % D = (3 ^ sumR rest) % D := by
      rw [Nat.pow_mul]; exact pow_mod_congr_s4 hUk (sumR rest)
    have h1b : blockPolyQ k S blk.r U % D = (2 * (3 ^ blk.r - 2 ^ blk.r)) % D :=
      blockPolyQ_mod_equiv_s4 hD hUS hUk blk.r
    have h1 : (U ^ (k * sumR rest) * blockPolyQ k S blk.r U) % D =
        (3 ^ sumR rest * (2 * (3 ^ blk.r - 2 ^ blk.r))) % D := by
      rw [Nat.mul_mod, h1a, h1b, ← Nat.mul_mod]
    have h2a : (U ^ (S * (blk.r + blk.e))) % D = (2 ^ (blk.r + blk.e)) % D := by
      rw [Nat.pow_mul]; exact pow_mod_congr_s4 hUS (blk.r + blk.e)
    have h2 : (U ^ (S * (blk.r + blk.e)) * polyQAux k S rest U) % D =
        (2 ^ (blk.r + blk.e) * (2 * waveSum rest)) % D := by
      rw [Nat.mul_mod, h2a, ih, ← Nat.mul_mod]
    rw [add_mod_congr_s4 h1 h2]
    congr 1
    rw [Nat.mul_add]
    ac_rfl

private theorem exists_root_mod_D_abs {k S : Nat} (hk : 1 ≤ k) (hS : 1 ≤ S)
    (hcop : Nat.gcd k S = 1) (hD_gt1 : 1 < natAbsDiff (2 ^ k) (3 ^ S)) :
    let D := natAbsDiff (2 ^ k) (3 ^ S)
    ∃ U₀ : Nat,
      (U₀ ^ S) % D = 2 % D ∧
      (U₀ ^ k) % D = 3 % D ∧
      D % 2 = 1 := by
  intro D
  have hD_odd : D % 2 = 1 := by
    have h2e : 2 ^ k % 2 = 0 := by
      have hk' : k = (k - 1) + 1 := by omega
      rw [hk', Nat.pow_succ]; omega
    have h3o : 3 ^ S % 2 = 1 := by
      clear hk hS hcop hD_gt1 h2e
      induction S with
      | zero => decide
      | succ s ih => rw [Nat.pow_succ]; omega
    dsimp only [D, natAbsDiff]
    split <;> omega
  have h2k_mod_3S : (2 ^ k) % D = (3 ^ S) % D := by
    dsimp only [D, natAbsDiff]
    split
    · next hle =>
      have hsplit : 3 ^ S = (3 ^ S - 2 ^ k) + 2 ^ k := by omega
      have hmod_self : (3 ^ S - 2 ^ k) % (3 ^ S - 2 ^ k) = 0 := Nat.mod_self _
      have hm : (3 ^ S) % (3 ^ S - 2 ^ k) = (2 ^ k) % (3 ^ S - 2 ^ k) := by
        calc (3 ^ S) % (3 ^ S - 2 ^ k)
            = ((3 ^ S - 2 ^ k) + 2 ^ k) % (3 ^ S - 2 ^ k) := by rw [← hsplit]
          _ = ((3 ^ S - 2 ^ k) % (3 ^ S - 2 ^ k) + 2 ^ k % (3 ^ S - 2 ^ k)) % (3 ^ S - 2 ^ k) := Nat.add_mod _ _ _
          _ = (0 + 2 ^ k % (3 ^ S - 2 ^ k)) % (3 ^ S - 2 ^ k) := by rw [hmod_self]
          _ = 2 ^ k % (3 ^ S - 2 ^ k) := by rw [Nat.zero_add, Nat.mod_mod]
      exact hm.symm
    · next _ =>
      have hsplit : 2 ^ k = (2 ^ k - 3 ^ S) + 3 ^ S := by omega
      have hmod_self : (2 ^ k - 3 ^ S) % (2 ^ k - 3 ^ S) = 0 := Nat.mod_self _
      calc (2 ^ k) % (2 ^ k - 3 ^ S)
          = ((2 ^ k - 3 ^ S) + 3 ^ S) % (2 ^ k - 3 ^ S) := by rw [← hsplit]
        _ = ((2 ^ k - 3 ^ S) % (2 ^ k - 3 ^ S) + 3 ^ S % (2 ^ k - 3 ^ S)) % (2 ^ k - 3 ^ S) := Nat.add_mod _ _ _
        _ = (0 + 3 ^ S % (2 ^ k - 3 ^ S)) % (2 ^ k - 3 ^ S) := by rw [hmod_self]
        _ = 3 ^ S % (2 ^ k - 3 ^ S) := by rw [Nat.zero_add, Nat.mod_mod]
  obtain ⟨a, b, hbez⟩ := bezout_of_gcd_eq_one_s4 hk hS hcop
  have hcop2D : ∀ d, d ∣ D → d ∣ 2 ^ b → d = 1 :=
    coprime_pow_right_s4 (odd_coprime_two_s4 hD_odd) b
  let f : Nat → Nat := fun t => ((2 ^ b) ^ t) % D
  have hD_pos : 0 < D := by omega
  have hf : ∀ t, t ≤ D → f t < D := fun _ _ => Nat.mod_lt _ hD_pos
  obtain ⟨i, j, hij, _, hfeq⟩ := pigeonhole_nat_s4 D f hf
  have hpow_dvd : D ∣ (2 ^ b) ^ i * ((2 ^ b) ^ (j - i) - 1) := by
    have h2b_pos : 0 < 2 ^ b := Nat.pow_pos (by decide)
    have hle_ij : (2 ^ b) ^ i ≤ (2 ^ b) ^ j := Nat.pow_le_pow_right h2b_pos (by omega)
    have hsub : (2 ^ b) ^ j - (2 ^ b) ^ i = (2 ^ b) ^ i * ((2 ^ b) ^ (j - i) - 1) := by
      have hij_eq : i + (j - i) = j := by omega
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add, hij_eq]
    rw [← hsub]
    exact dvd_sub_of_mod_eq_s4 hD_pos hle_ij hfeq.symm
  have hcop2bi : ∀ d, d ∣ D → d ∣ (2 ^ b) ^ i → d = 1 :=
    coprime_pow_right_s4 hcop2D i
  have hinv_dvd : D ∣ (2 ^ b) ^ (j - i) - 1 := euclid_coprime_dvd hcop2bi hpow_dvd
  have h2bmul : (2 ^ b * (2 ^ b) ^ (j - i - 1)) % D = 1 % D := by
    have h1 : 2 ^ b * (2 ^ b) ^ (j - i - 1) = (2 ^ b) ^ (j - i) := by
      have hji : j - i = (j - i - 1) + 1 := by omega
      conv => rhs; rw [hji, Nat.pow_succ]
      rw [Nat.mul_comm]
    rw [h1]
    rcases hinv_dvd with ⟨q, hq⟩
    have hp_pos : 1 ≤ (2 ^ b) ^ (j - i) := Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))
    have hsub : (2 ^ b) ^ (j - i) = D * q + 1 := by omega
    rw [hsub, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  let U₀ := ((2 ^ b) ^ (j - i - 1) * 3 ^ a) % D
  have hU₀_eq : (2 ^ b * U₀) % D = (3 ^ a) % D := by
    dsimp only [U₀]
    rw [Nat.mul_mod (2 ^ b) (((2 ^ b) ^ (j - i - 1) * 3 ^ a) % D) D,
        Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (2 ^ b * (2 ^ b) ^ (j - i - 1)) (3 ^ a) D,
        h2bmul, ← Nat.mul_mod, Nat.one_mul]
  have hUS : (U₀ ^ S) % D = 2 % D := by
    have hcop_bS : ∀ d, d ∣ D → d ∣ 2 ^ (b * S) → d = 1 :=
      coprime_pow_right_s4 (odd_coprime_two_s4 hD_odd) (b * S)
    apply mod_eq_cancel_coprime_s4 (by omega) hcop_bS
    have hp := pow_mod_congr_s4 hU₀_eq S
    rw [Nat.mul_pow, ← Nat.pow_mul 2 b S, ← Nat.pow_mul 3 a S] at hp
    have h3aS : (3 ^ (a * S)) % D = (2 ^ (b * S) * 2) % D := by
      have hpow_3 : (3 ^ (a * S)) % D = (2 ^ (a * k)) % D := by
        rw [Nat.mul_comm a S, Nat.pow_mul 3 S a, Nat.mul_comm a k, Nat.pow_mul 2 k a]
        exact (pow_mod_congr_s4 h2k_mod_3S a).symm
      have hpow_2 : 2 ^ (a * k) = 2 ^ (b * S) * 2 := by rw [hbez, Nat.pow_succ]
      rw [hpow_3, hpow_2]
    exact hp.trans h3aS
  have hUk : (U₀ ^ k) % D = 3 % D := by
    have hcop_bk : ∀ d, d ∣ D → d ∣ 2 ^ (b * k) → d = 1 :=
      coprime_pow_right_s4 (odd_coprime_two_s4 hD_odd) (b * k)
    apply mod_eq_cancel_coprime_s4 (by omega) hcop_bk
    have hp := pow_mod_congr_s4 hU₀_eq k
    rw [Nat.mul_pow, ← Nat.pow_mul 2 b k, ← Nat.pow_mul 3 a k] at hp
    have h3ak : (3 ^ (a * k)) % D = (2 ^ (b * k) * 3) % D := by
      have h1 : 3 ^ (a * k) = 3 ^ (b * S) * 3 := by rw [hbez, Nat.pow_succ]
      have h2 : (3 ^ (b * S)) % D = (2 ^ (b * k)) % D := by
        rw [Nat.mul_comm b S, Nat.pow_mul 3 S b, Nat.mul_comm b k, Nat.pow_mul 2 k b]
        exact (pow_mod_congr_s4 h2k_mod_3S b).symm
      rw [h1]
      rw [Nat.mul_mod, h2, ← Nat.mul_mod]
    exact hp.trans h3ak
  exact ⟨U₀, hUS, hUk, hD_odd⟩

private theorem int_dvd_sub_of_nat_mod_eq {x y D : Nat} (_hD : 1 ≤ D) (hmod : x % D = y % D) :
    (D : Int) ∣ (x : Int) - (y : Int) := by
  have hx : (x : Int) = (D : Int) * ((x / D : Nat) : Int) + ((x % D : Nat) : Int) := by
    rw [← Int.ofNat_mul, ← Int.ofNat_add, Nat.div_add_mod]
  have hy : (y : Int) = (D : Int) * ((y / D : Nat) : Int) + ((y % D : Nat) : Int) := by
    rw [← Int.ofNat_mul, ← Int.ofNat_add, Nat.div_add_mod]
  refine ⟨((x / D : Nat) : Int) - ((y / D : Nat) : Int), ?_⟩
  rw [hx, hy, hmod, Int.mul_sub]
  omega

private theorem int_ofNat_pow_s4 (a : Nat) : ∀ n : Nat, ((a ^ n : Nat) : Int) = (a : Int) ^ n
  | 0 => rfl
  | n + 1 => by rw [Nat.pow_succ, Int.pow_succ, Int.ofNat_mul, int_ofNat_pow_s4 a n]

private theorem AD_mul_fK_eq (k S : Nat) :
    polyMulZ (powDiffQuotZ (polyMonomialZ k 1) 3 S) (polyXPowSubZ k 3) =
      polyAddZ (polyMulZ (powDiffQuotZ (polyMonomialZ S 1) 2 k) (polyXPowSubZ S 2))
        (polyTrim [(2 ^ k : Int) - (3 ^ S : Int)]) := by
  have hres := powDiffQuotZ_monomial_resultant k S
  rw [← polyTrim_polyMulZ, ← polyTrim_polyAddZ]
  apply (polyTrim_eq_iff _ _).mpr; intro i
  have hi := congrArg (fun p => polyCoeff p i) hres
  dsimp only at hi
  rw [polyCoeff_polySubZ, polyCoeff_polyTrim] at hi
  rw [polyCoeff_polyAddZ, polyCoeff_polyTrim]
  omega

private theorem ideal_witness_P_bs_eq {k S : Nat} (hS : 1 ≤ S)
    {Q A B : IntPoly}
    (hwit : polyAddZ (polyMulZ A (polyXPowSubZ k 3)) (polyMulZ B (polyXPowSubZ S 2)) = polyTrim Q) :
    let AD := powDiffQuotZ (polyMonomialZ k 1) 3 S
    let P := (polyDivRemXPowSubZ S hS 2 (polyMulZ AD Q)).2
    let bar_A := (polyDivRemXPowSubZ S hS 2 A).2
    polyScaleZ ((2 ^ k : Int) - (3 ^ S : Int)) bar_A = P := by
  intro AD P bar_A
  let fS := polyXPowSubZ S 2
  let BD := powDiffQuotZ (polyMonomialZ S 1) 2 k
  let D_signed : Int := (2 ^ k : Int) - (3 ^ S : Int)
  have hAD_fK := AD_mul_fK_eq k S
  have hsA := polyDivRemXPowSubZ_spec S hS 2 A
  let qA := (polyDivRemXPowSubZ S hS 2 A).1
  have hA_split : polyTrim A = polyAddZ (polyMulZ qA fS) bar_A := hsA.1.symm
  have hAD_Q : polyMulZ AD Q =
      polyAddZ
        (polyMulZ (polyAddZ (polyMulZ A BD) (polyAddZ (polyMulZ B AD) (polyScaleZ D_signed qA))) fS)
        (polyScaleZ D_signed bar_A) := by
    rw [← polyMulZ_trim_right AD Q, ← hwit, polyMulZ_add_right]
    have h1 : polyMulZ AD (polyMulZ A (polyXPowSubZ k 3)) =
        polyMulZ A (polyMulZ AD (polyXPowSubZ k 3)) := by
      rw [← polyMulZ_assoc, polyMulZ_comm AD A, polyMulZ_assoc]
    rw [h1, hAD_fK, polyMulZ_add_right, ← polyMulZ_assoc, polyMulZ_trim_right A [D_signed]]
    have hAd : polyMulZ A [D_signed] = polyScaleZ D_signed A := by
      rw [polyMulZ_comm, ← polyScaleZ_eq_mul_singleton]
    have hsc_trim : polyScaleZ D_signed A = polyScaleZ D_signed (polyTrim A) := by
      rw [polyScaleZ_eq_mul_singleton, polyScaleZ_eq_mul_singleton, polyMulZ_trim_right]
    rw [hAd, hsc_trim, hA_split, polyScaleZ_add, ← polyMulZ_scale_left, polyMulZ_add_left,
        polyMulZ_add_left, ← polyMulZ_assoc AD B fS, polyMulZ_comm AD B]
    apply polyEq_of_coeff (polyTrim_polyAddZ _ _) (polyTrim_polyAddZ _ _)
    intro i
    simp only [polyCoeff_polyAddZ]
    dsimp only [BD, fS]
    omega
  have hbar_len : (polyScaleZ D_signed bar_A).length ≤ S :=
    Nat.le_trans (polyScaleZ_length_le _ _) hsA.2.1
  have hP := divRem_of_eq hS 2 hbar_len (hAD_Q.symm.trans (polyTrim_polyMulZ _ _).symm)
  rw [polyTrim_polyScaleZ] at hP
  exact hP.symm

/-- **Theorem B1.2**: Exact three-way equivalence characterizing `D_abs ∣ waveSum bs` via
    `ℤ[U]` ideal membership and `S`-coordinate remainder divisibility. -/
theorem ideal_membership_waveSum_iff
    (b0 : Block) (rest : List Block)
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e)
    (hcop : Nat.gcd (sumRE (b0 :: rest)) (sumR (b0 :: rest)) = 1) :
    let bs := b0 :: rest
    let k := sumRE bs
    let S := sumR bs
    let hS : 1 ≤ S := sumR_pos_of_mem hall
    let D_abs := natAbsDiff (2 ^ k) (3 ^ S)
    let fK := polyXPowSubZ k 3
    let fS := polyXPowSubZ S 2
    let AD := powDiffQuotZ (polyMonomialZ k 1) 3 S
    let P_bs := (polyDivRemXPowSubZ S hS 2 (polyMulZ AD (polyQZ bs))).2
    (D_abs ∣ waveSum bs ↔ InIdeal2Z fK fS (polyQZ bs)) ∧
    (InIdeal2Z fK fS (polyQZ bs) ↔ ∀ i : Nat, i < S → (D_abs : Int) ∣ polyCoeff P_bs i) := by
  intro bs k S hS D_abs fK fS AD P_bs
  have hk_pos : 1 ≤ k := sumRE_pos_of_mem hall
  let D_signed : Int := (2 ^ k : Int) - (3 ^ S : Int)
  have hD_ne : D_signed ≠ 0 := d_signed_ne_zero hk_pos hS
  have h12 : D_abs ∣ waveSum bs → InIdeal2Z fK fS (polyQZ bs) := by
    intro hdvd
    have hD_dvd_W : D_signed ∣ (waveSum bs : Int) := by
      dsimp only [D_signed]
      rw [← int_pow2_eq k, ← int_pow3_eq S]
      exact (dvd_natAbsDiff_int_iff (2 ^ k) (3 ^ S) (waveSum bs : Int)).mp (Int.ofNat_dvd.mpr hdvd)
    rcases hD_dvd_W with ⟨q, hq⟩
    have hb1 := polyQZ_diff_waveSum_and_D_in_ideal b0 rest hall
    rcases hb1.1 with ⟨Ap, B0, _, _, hdiff⟩
    have hres := hb1.2
    let BD := powDiffQuotZ (polyMonomialZ S 1) 2 k
    let A := polyAddZ Ap (polyScaleZ (2 * q) AD)
    let B := polySubZ B0 (polyScaleZ (2 * q) BD)
    refine ⟨A, B, ?_⟩
    rw [polyTrim_polyQZ]
    have h2q : polyScaleZ (2 * q) (polyTrim [D_signed]) = polyTrim [2 * (waveSum bs : Int)] := by
      rw [polyScaleZ_eq_mul_singleton, polyMulZ_trim_right, ← polyScaleZ_eq_mul_singleton]
      rw [← polyTrim_polyScaleZ]
      apply (polyTrim_eq_iff _ _).mpr; intro i
      rw [polyCoeff_polyScaleZ]
      cases i with
      | zero =>
        simp only [polyCoeff_cons_zero]
        rw [hq]
        have hcomm : 2 * (D_signed * q) = 2 * q * D_signed := by ac_rfl
        rw [hcomm]
      | succ i' => simp only [polyCoeff_cons_succ, polyCoeff_nil]; omega
    have hres_scaled : polySubZ (polyMulZ (polyScaleZ (2 * q) AD) fK) (polyMulZ (polyScaleZ (2 * q) BD) fS) =
        polyTrim [2 * (waveSum bs : Int)] := by
      rw [polyMulZ_scale_left, polyMulZ_scale_left, polyScaleZ_eq_mul_singleton,
          polyScaleZ_eq_mul_singleton]
      have hsc_sub : polySubZ (polyMulZ [2 * q] (polyMulZ AD fK)) (polyMulZ [2 * q] (polyMulZ BD fS)) =
          polyScaleZ (2 * q) (polySubZ (polyMulZ AD fK) (polyMulZ BD fS)) := by
        rw [← polyMulZ_sub_right, ← polyScaleZ_eq_mul_singleton]
      rw [hsc_sub, hres, h2q]
    dsimp only [A, B]
    rw [polyMulZ_add_left, polyMulZ_sub_left]
    apply polyEq_of_coeff (polyTrim_polyAddZ _ _) (polyTrim_polyQZ _)
    intro i
    have hdi := congrArg (fun p => polyCoeff p i) hdiff
    have hri := congrArg (fun p => polyCoeff p i) hres_scaled
    dsimp only [fK, fS, k, S] at hdi hri ⊢
    dsimp only [bs] at hdi hri ⊢
    rw [polyCoeff_polySubZ, polyCoeff_polyAddZ] at hdi
    rw [polyCoeff_polySubZ, polyCoeff_polyTrim] at hri
    rw [polyCoeff_polyAddZ, polyCoeff_polyAddZ, polyCoeff_polySubZ]
    omega
  have h23 : InIdeal2Z fK fS (polyQZ bs) → ∀ i : Nat, i < S → (D_abs : Int) ∣ polyCoeff P_bs i := by
    intro ⟨A, B, hwit⟩ i _
    have hP_eq := ideal_witness_P_bs_eq hS hwit
    dsimp only at hP_eq
    change polyScaleZ D_signed (polyDivRemXPowSubZ S hS 2 A).2 = P_bs at hP_eq
    rw [← hP_eq, polyCoeff_polyScaleZ]
    dsimp only [D_signed]
    rw [← int_pow2_eq k, ← int_pow3_eq S]
    exact (dvd_natAbsDiff_int_iff (2 ^ k) (3 ^ S) _).mpr ⟨polyCoeff (polyDivRemXPowSubZ S hS 2 A).2 i, rfl⟩
  have h32 : (∀ i : Nat, i < S → (D_abs : Int) ∣ polyCoeff P_bs i) → InIdeal2Z fK fS (polyQZ bs) := by
    intro hdiv
    have hP_spec := polyDivRemXPowSubZ_spec S hS 2 (polyMulZ AD (polyQZ bs))
    have hdiv_signed : ∀ i : Nat, D_signed ∣ polyCoeff P_bs i := by
      intro i
      by_cases hi : i < S
      · dsimp only [D_signed]
        rw [← int_pow2_eq k, ← int_pow3_eq S]
        exact (dvd_natAbsDiff_int_iff (2 ^ k) (3 ^ S) _).mp (hdiv i hi)
      · have hlen := hP_spec.2.1
        change P_bs.length ≤ S at hlen
        rw [polyCoeff_eq_zero_of_length_le P_bs i (by omega)]
        exact ⟨0, by omega⟩
    let bar_A : IntPoly := polyTrim (P_bs.map (· / D_signed))
    have hscale_barA : polyScaleZ D_signed bar_A = P_bs := by
      have hpt := hP_spec.2.2
      change polyTrim P_bs = P_bs at hpt
      rw [← hpt, ← polyTrim_polyScaleZ]
      apply (polyTrim_eq_iff _ _).mpr; intro i
      rw [polyCoeff_polyScaleZ, polyCoeff_polyTrim]
      have hmap : polyCoeff (P_bs.map (· / D_signed)) i = polyCoeff P_bs i / D_signed := by
        clear hdiv hdiv_signed hP_spec hpt
        induction P_bs generalizing i with
        | nil => simp [polyCoeff, Int.zero_ediv]
        | cons x xs ih =>
          cases i with
          | zero => simp [polyCoeff]
          | succ i' =>
            simp only [List.map_cons]
            rw [polyCoeff_cons_succ, polyCoeff_cons_succ]
            exact ih i'
      rw [hmap]
      rcases hdiv_signed i with ⟨q, hq⟩
      rw [hq, Int.mul_ediv_cancel_left _ hD_ne]
    let Rem := polySubZ (polyQZ bs) (polyMulZ bar_A fK)
    have hAD_Rem_zero : (polyDivRemXPowSubZ S hS 2 (polyMulZ AD Rem)).2 = [] := by
      let BD := powDiffQuotZ (polyMonomialZ S 1) 2 k
      have hAD_fK := AD_mul_fK_eq k S
      have hsplit : polyMulZ AD Rem =
          polyAddZ
            (polyAddZ (polyMulZ AD (polyQZ bs)) (polyNegZ P_bs))
            (polyMulZ (polyNegZ (polyMulZ bar_A BD)) fS) := by
        dsimp only [Rem]
        rw [polyMulZ_sub_right, ← polyMulZ_assoc, polyMulZ_comm AD bar_A, polyMulZ_assoc]
        change polySubZ (polyMulZ AD (polyQZ bs))
          (polyMulZ bar_A (polyMulZ AD fK)) = _
        rw [hAD_fK, polyMulZ_add_right, ← polyMulZ_assoc, polyMulZ_trim_right bar_A [D_signed],
            polyMulZ_comm bar_A [D_signed], ← polyScaleZ_eq_mul_singleton, hscale_barA,
            polyMulZ_neg_left, polyMulZ_assoc bar_A BD fS]
        apply polyEq_of_coeff (polyTrim_polySubZ _ _) (polyTrim_polyAddZ _ _)
        intro i
        simp only [polyCoeff_polySubZ, polyCoeff_polyAddZ, polyCoeff_polyNegZ]
        omega
      rw [hsplit, divRem_add]
      have h1 : (polyDivRemXPowSubZ S hS 2 (polyAddZ (polyMulZ AD (polyQZ bs)) (polyNegZ P_bs))).2 = [] := by
        rw [divRem_add]
        have hP_neg : (polyDivRemXPowSubZ S hS 2 (polyNegZ P_bs)).2 = polyNegZ P_bs := by
          have hlen_p := hP_spec.2.1
          change P_bs.length ≤ S at hlen_p
          have hlen : (polyNegZ P_bs).length ≤ S :=
            Nat.le_trans (polyTrim_length_le _) (by simpa using hlen_p)
          rw [divRem_rem_eq_self hS 2 hlen, polyTrim_polyNegZ]
        change (polyDivRemXPowSubZ S hS 2 (polyNegZ P_bs)).2 = polyNegZ P_bs at hP_neg
        change polyAddZ P_bs (polyDivRemXPowSubZ S hS 2 (polyNegZ P_bs)).2 = []
        rw [hP_neg, polyAddZ_neg_cancel]
      have h2 : (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyNegZ (polyMulZ bar_A BD)) fS)).2 = [] :=
        divRem_mul_self hS 2 (polyNegZ (polyMulZ bar_A BD))
      rw [h1, h2]; rfl
    have hD_Rem_zero : (polyDivRemXPowSubZ S hS 2 (polyScaleZ D_signed Rem)).2 = [] := by
      let BD := powDiffQuotZ (polyMonomialZ S 1) 2 k
      have hAD_fK := AD_mul_fK_eq k S
      have hD_eq : polyScaleZ D_signed Rem =
          polySubZ (polyMulZ fK (polyMulZ AD Rem)) (polyMulZ (polyMulZ BD Rem) fS) := by
        rw [← polyMulZ_assoc, polyMulZ_comm fK AD]
        have h1 : polyMulZ (polyMulZ AD fK) Rem =
            polyAddZ (polyMulZ (polyMulZ BD Rem) fS) (polyScaleZ D_signed Rem) := by
          change polyMulZ (polyMulZ (powDiffQuotZ (polyMonomialZ k 1) 3 S) (polyXPowSubZ k 3)) Rem = _
          rw [hAD_fK, polyMulZ_add_left, polyMulZ_trim_left [D_signed] Rem,
              ← polyScaleZ_eq_mul_singleton, polyMulZ_assoc, polyMulZ_comm fS Rem, ← polyMulZ_assoc]
        rw [← polyTrim_polyScaleZ, ← polyTrim_polySubZ]
        apply (polyTrim_eq_iff _ _).mpr; intro i
        have h1i := congrArg (fun p => polyCoeff p i) h1
        dsimp only at h1i
        rw [polyCoeff_polyAddZ] at h1i
        simp only [polyCoeff_polySubZ, polyCoeff_polyScaleZ, polyCoeff_polyTrim]
        rw [polyCoeff_polyScaleZ] at h1i
        omega
      rw [hD_eq, polySubZ_eq_add_neg, divRem_add]
      have hsp := polyDivRemXPowSubZ_spec S hS 2 (polyMulZ AD Rem)
      have hq_eq : polyMulZ AD Rem = polyMulZ (polyDivRemXPowSubZ S hS 2 (polyMulZ AD Rem)).1 fS := by
        have hsp1 := hsp.1
        change polyAddZ (polyMulZ (polyDivRemXPowSubZ S hS 2 (polyMulZ AD Rem)).1 fS)
          (polyDivRemXPowSubZ S hS 2 (polyMulZ AD Rem)).2 = polyTrim (polyMulZ AD Rem) at hsp1
        rw [hAD_Rem_zero, polyAddZ_zero_right, polyTrim_polyMulZ, polyTrim_polyMulZ] at hsp1
        exact hsp1.symm
      have hterm1 : (polyDivRemXPowSubZ S hS 2 (polyMulZ fK (polyMulZ AD Rem))).2 = [] := by
        rw [hq_eq, ← polyMulZ_assoc]
        exact divRem_mul_self hS 2 (polyMulZ fK (polyDivRemXPowSubZ S hS 2 (polyMulZ AD Rem)).1)
      have hterm2 : (polyDivRemXPowSubZ S hS 2 (polyNegZ (polyMulZ (polyMulZ BD Rem) fS))).2 = [] := by
        rw [← polyMulZ_neg_left]
        exact divRem_mul_self hS 2 (polyNegZ (polyMulZ BD Rem))
      rw [hterm1, hterm2]; rfl
    have hRem_zero := divRem_zero_of_scale_zero hS 2 hD_ne hD_Rem_zero
    have hRem_spec := polyDivRemXPowSubZ_spec S hS 2 Rem
    have hRem1 := hRem_spec.1
    change polyAddZ (polyMulZ (polyDivRemXPowSubZ S hS 2 Rem).1 fS)
      (polyDivRemXPowSubZ S hS 2 Rem).2 = polyTrim Rem at hRem1
    rw [hRem_zero, polyAddZ_zero_right, polyTrim_polyMulZ, polyTrim_polySubZ] at hRem1
    refine ⟨bar_A, (polyDivRemXPowSubZ S hS 2 Rem).1, ?_⟩
    rw [polyTrim_polyQZ]
    apply polyEq_of_coeff (polyTrim_polyAddZ _ _) (polyTrim_polyQZ _)
    intro i
    have hi := congrArg (fun p => polyCoeff p i) hRem1
    change polyCoeff (polyMulZ (polyDivRemXPowSubZ S hS 2 Rem).1 fS) i =
      polyCoeff (polySubZ (polyQZ bs) (polyMulZ bar_A fK)) i at hi
    rw [polyCoeff_polySubZ] at hi
    rw [polyCoeff_polyAddZ]
    omega
  have h21 : InIdeal2Z fK fS (polyQZ bs) → D_abs ∣ waveSum bs := by
    intro ⟨A, B, hwit⟩
    by_cases hD1 : D_abs = 1
    · rw [hD1]; exact Nat.one_dvd _
    · have hD_gt1 : 1 < D_abs := by
        have hne_pow : 2 ^ k ≠ 3 ^ S := by
          intro heq
          apply d_signed_ne_zero hk_pos hS
          rw [← int_pow2_eq k, ← int_pow3_eq S, heq]
          omega
        have hne0 : D_abs ≠ 0 := by
          dsimp only [D_abs, natAbsDiff]
          split <;> omega
        omega
      obtain ⟨U₀, hUS, hUk, hD_odd⟩ := exists_root_mod_D_abs hk_pos hS hcop hD_gt1
      have hD_pos : 1 ≤ D_abs := by omega
      have hdiv_fK : (D_abs : Int) ∣ intPolyEvalZ fK (U₀ : Int) := by
        dsimp only [fK]
        rw [intPolyEvalZ_polyXPowSubZ, ← int_ofNat_pow_s4]
        exact int_dvd_sub_of_nat_mod_eq hD_pos hUk
      have hdiv_fS : (D_abs : Int) ∣ intPolyEvalZ fS (U₀ : Int) := by
        dsimp only [fS]
        rw [intPolyEvalZ_polyXPowSubZ, ← int_ofNat_pow_s4]
        exact int_dvd_sub_of_nat_mod_eq hD_pos hUS
      have hev := congrArg (fun p => intPolyEvalZ p (U₀ : Int)) hwit
      dsimp only at hev
      rw [intPolyEvalZ_polyAddZ, intPolyEvalZ_polyMulZ, intPolyEvalZ_polyMulZ,
          intPolyEvalZ_polyTrim, intPolyEvalZ_polyQZ] at hev
      have hD_dvd_Q : (D_abs : Int) ∣ (polyQ bs U₀ : Int) := by
        rw [← hev]
        exact Int.dvd_add (Int.dvd_trans hdiv_fK (Int.dvd_mul_left _ _))
          (Int.dvd_trans hdiv_fS (Int.dvd_mul_left _ _))
      have hD_dvd_Q_nat : D_abs ∣ polyQ bs U₀ := Int.ofNat_dvd.mp hD_dvd_Q
      have hQ_mod : polyQ bs U₀ % D_abs = (2 * waveSum bs) % D_abs :=
        polyQAux_mod_equiv_s4 hD_pos hUS hUk bs
      have hmod0 : (2 * waveSum bs) % D_abs = 0 := by
        rw [← hQ_mod]
        exact Nat.mod_eq_zero_of_dvd hD_dvd_Q_nat
      exact euclid_coprime_dvd (odd_coprime_two_s4 hD_odd) (Nat.dvd_of_mod_eq_zero hmod0)
  exact ⟨⟨h12, h21⟩, ⟨h23, h32⟩⟩

/-! ## Part 4: Canonical Quotient Rigidity & `3n+1` vs `3n-1` Comparison (Theorem B1.3) -/

private theorem divRem_mul_left {S : Nat} (hS : 1 ≤ S) (c : Int) (p q : IntPoly) :
    (polyDivRemXPowSubZ S hS c (polyMulZ p q)).2 =
      (polyDivRemXPowSubZ S hS c (polyMulZ (polyDivRemXPowSubZ S hS c p).2 q)).2 := by
  have hsp := polyDivRemXPowSubZ_spec S hS c p
  have hrq := polyDivRemXPowSubZ_spec S hS c (polyMulZ (polyDivRemXPowSubZ S hS c p).2 q)
  have heq : polyAddZ
      (polyMulZ (polyAddZ (polyMulZ (polyDivRemXPowSubZ S hS c p).1 q)
        (polyDivRemXPowSubZ S hS c (polyMulZ (polyDivRemXPowSubZ S hS c p).2 q)).1)
        (polyXPowSubZ S c))
      (polyDivRemXPowSubZ S hS c (polyMulZ (polyDivRemXPowSubZ S hS c p).2 q)).2 =
      polyTrim (polyMulZ p q) := by
    rw [polyMulZ_add_left, polyAddZ_assoc, hrq.1, polyTrim_polyMulZ, polyMulZ_assoc,
        polyMulZ_comm q (polyXPowSubZ S c), ← polyMulZ_assoc, ← polyMulZ_add_left, hsp.1,
        polyMulZ_trim_left, polyTrim_polyMulZ]
  have hres := divRem_of_eq hS c hrq.2.1 heq
  rw [hrq.2.2] at hres
  exact hres

private theorem divRem_mul_right {S : Nat} (hS : 1 ≤ S) (c : Int) (p q : IntPoly) :
    (polyDivRemXPowSubZ S hS c (polyMulZ p q)).2 =
      (polyDivRemXPowSubZ S hS c (polyMulZ p (polyDivRemXPowSubZ S hS c q).2)).2 := by
  rw [polyMulZ_comm p q, polyMulZ_comm p _, divRem_mul_left hS c q p, polyMulZ_comm]

private theorem allNonnegZ_take : ∀ (n : Nat) (p : IntPoly), AllNonnegZ p → AllNonnegZ (p.take n)
  | 0, _, _ => by simp [AllNonnegZ]
  | _ + 1, [], _ => by simp [AllNonnegZ]
  | n + 1, a :: p', hp => by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hp _ (List.mem_cons_self _ _)
      · exact allNonnegZ_take n p' (fun y hy => hp y (List.mem_cons_of_mem _ hy)) x hx'

private theorem allNonnegZ_drop : ∀ (n : Nat) (p : IntPoly), AllNonnegZ p → AllNonnegZ (p.drop n)
  | 0, _, hp => hp
  | _ + 1, [], _ => by simp [AllNonnegZ]
  | n + 1, _ :: p', hp => allNonnegZ_drop n p' (fun y hy => hp y (List.mem_cons_of_mem _ hy))

private theorem allNonnegZ_divRem_aux (S : Nat) (hS : 1 ≤ S) {c : Int} (hc : 0 ≤ c) :
    ∀ (n : Nat) (p : IntPoly), p.length ≤ n → AllNonnegZ p →
      AllNonnegZ (polyDivRemXPowSubZ S hS c p).2
  | n, p, hlen_n, hp => by
      unfold polyDivRemXPowSubZ
      by_cases hlen : p.length ≤ S
      · rw [dif_pos hlen]
        exact allNonnegZ_polyTrim hp
      · rw [dif_neg hlen]
        have hdec : (polyAddZ (p.take S) (polyScaleZ c (p.drop S))).length < p.length :=
          div_step_len hS c hlen
        cases n with
        | zero => omega
        | succ n' =>
          have hnext_nn : AllNonnegZ (polyAddZ (p.take S) (polyScaleZ c (p.drop S))) :=
            allNonnegZ_polyAddZ (allNonnegZ_take S p hp) (allNonnegZ_polyScaleZ hc (allNonnegZ_drop S p hp))
          exact allNonnegZ_divRem_aux S hS hc n' _ (by omega) hnext_nn

private theorem allNonnegZ_divRem (S : Nat) (hS : 1 ≤ S) {c : Int} (hc : 0 ≤ c) (p : IntPoly)
    (hp : AllNonnegZ p) : AllNonnegZ (polyDivRemXPowSubZ S hS c p).2 :=
  allNonnegZ_divRem_aux S hS hc p.length p (Nat.le_refl _) hp

private theorem divRem_nonneg_coeff_le_aux (S : Nat) (hS : 1 ≤ S) {c : Int} (hc : 0 ≤ c) :
    ∀ (n : Nat) (p : IntPoly), p.length ≤ n → AllNonnegZ p →
      ∀ i : Nat, i < S → polyCoeff p i ≤ polyCoeff (polyDivRemXPowSubZ S hS c p).2 i
  | n, p, hlen_n, hp, i, hi => by
      unfold polyDivRemXPowSubZ
      by_cases hlen : p.length ≤ S
      · rw [dif_pos hlen, polyCoeff_polyTrim]
        exact Int.le_refl _
      · rw [dif_neg hlen]
        have hdec : (polyAddZ (p.take S) (polyScaleZ c (p.drop S))).length < p.length :=
          div_step_len hS c hlen
        cases n with
        | zero => omega
        | succ n' =>
          have hnext_nn : AllNonnegZ (polyAddZ (p.take S) (polyScaleZ c (p.drop S))) :=
            allNonnegZ_polyAddZ (allNonnegZ_take S p hp) (allNonnegZ_polyScaleZ hc (allNonnegZ_drop S p hp))
          have ih := divRem_nonneg_coeff_le_aux S hS hc n' _ (by omega) hnext_nn i hi
          have hstep : polyCoeff p i ≤ polyCoeff (polyAddZ (p.take S) (polyScaleZ c (p.drop S))) i := by
            rw [polyCoeff_polyAddZ, polyCoeff_take S p i hi, polyCoeff_polyScaleZ]
            have hdrop_nn : 0 ≤ polyCoeff (p.drop S) i := (allNonnegZ_iff_coeff _).mp (allNonnegZ_drop S p hp) i
            have hmul_nn : 0 ≤ c * polyCoeff (p.drop S) i := Int.mul_nonneg hc hdrop_nn
            omega
          exact Int.le_trans hstep ih

private theorem divRem_nonneg_coeff_le (S : Nat) (hS : 1 ≤ S) {c : Int} (hc : 0 ≤ c)
    {p : IntPoly} (hp : AllNonnegZ p) {i : Nat} (hi : i < S) :
    polyCoeff p i ≤ polyCoeff (polyDivRemXPowSubZ S hS c p).2 i :=
  divRem_nonneg_coeff_le_aux S hS hc p.length p (Nat.le_refl _) hp i hi

private theorem divRem_monomial_coeff_pos (S : Nat) (hS : 1 ≤ S) {c : Int} (hc : 1 ≤ c) :
    ∀ (d : Nat) (p : IntPoly), AllNonnegZ p → 0 < polyCoeff p d →
      0 < polyCoeff (polyDivRemXPowSubZ S hS c p).2 (d % S) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro p hp hpd
    by_cases hdS : d < S
    · rw [Nat.mod_eq_of_lt hdS]
      exact Int.lt_of_lt_of_le hpd (divRem_nonneg_coeff_le S hS (by omega) hp hdS)
    · have hlen_gt : ¬ p.length ≤ S := by
        intro hle
        have h0 := polyCoeff_eq_zero_of_length_le p d (by omega)
        omega
      let next := polyAddZ (p.take S) (polyScaleZ c (p.drop S))
      have hrem_eq : (polyDivRemXPowSubZ S hS c p).2 = (polyDivRemXPowSubZ S hS c next).2 := by
        conv => lhs; unfold polyDivRemXPowSubZ; rw [dif_neg hlen_gt]
      have hnext_nn : AllNonnegZ next :=
        allNonnegZ_polyAddZ (allNonnegZ_take S p hp) (allNonnegZ_polyScaleZ (by omega) (allNonnegZ_drop S p hp))
      have hnext_pos : 0 < polyCoeff next (d - S) := by
        dsimp only [next]
        rw [polyCoeff_polyAddZ, polyCoeff_polyScaleZ, polyCoeff_drop S p d (by omega)]
        have hlo_nn : 0 ≤ polyCoeff (p.take S) (d - S) :=
          (allNonnegZ_iff_coeff _).mp (allNonnegZ_take S p hp) (d - S)
        have hmul_pos : 0 < c * polyCoeff p d := by
          have := Int.mul_le_mul_of_nonneg_right hc (by omega : 0 ≤ polyCoeff p d)
          omega
        omega
      have hmod_eq : (d - S) % S = d % S := by
        have hsplit : d = (d - S) + S := by omega
        conv => rhs; rw [hsplit, Nat.add_mod_right]
      rw [hrem_eq, ← hmod_eq]
      exact ih (d - S) (by omega) next hnext_nn hnext_pos

private theorem divRem_nonempty_pos {S : Nat} (hS : 1 ≤ S) {c : Int} (hc : 1 ≤ c)
    {p : IntPoly} (hp : AllNonnegZ p) (hne : polyTrim p ≠ []) :
    ∃ i : Nat, i < S ∧ 0 < polyCoeff (polyDivRemXPowSubZ S hS c p).2 i := by
  have hpos : ∃ d : Nat, 0 < polyCoeff p d := by
    let m := (polyTrim p).length - 1
    have hm_ne : polyCoeff p m ≠ 0 := polyTrim_last_ne_zero p hne
    have hm_nn : 0 ≤ polyCoeff p m := (allNonnegZ_iff_coeff _).mp hp m
    exact ⟨m, by omega⟩
  rcases hpos with ⟨d, hd⟩
  exact ⟨d % S, Nat.mod_lt d hS, divRem_monomial_coeff_pos S hS hc d p hp hd⟩

private theorem powDiffQuotZ_monomial_coeff_pos (k : Nat) :
    ∀ m j : Nat, j < m →
      0 < polyCoeff (powDiffQuotZ (polyMonomialZ k 1) 3 m) (k * j)
  | 0, _, hj => by omega
  | m + 1, 0, _ => by
      simp only [Nat.mul_zero, powDiffQuotZ, polyCoeff_polyAddZ, polyCoeff_polyScaleZ,
        polyCoeff_cons_zero, Int.mul_one]
      have h3pos : (0 : Int) < (3 : Int) ^ m := by
        clear k
        induction m with
        | zero => decide
        | succ m' ih => rw [Int.pow_succ]; omega
      have hnn : 0 ≤ polyCoeff (polyMulZ (polyMonomialZ k 1) (powDiffQuotZ (polyMonomialZ k 1) 3 m)) 0 :=
        (allNonnegZ_iff_coeff _).mp
          (allNonnegZ_polyMulZ (allNonnegZ_polyMonomialZ k (by decide : (0 : Int) ≤ 1))
            (allNonnegZ_powDiffQuotZ (allNonnegZ_polyMonomialZ k (by decide : (0 : Int) ≤ 1))
              (by decide : (0 : Int) ≤ 3) m)) 0
      omega
  | m + 1, j + 1, hj => by
      have ih := powDiffQuotZ_monomial_coeff_pos k m j (by omega)
      simp only [powDiffQuotZ, polyCoeff_polyAddZ]
      have hterm1_nn : 0 ≤ polyCoeff (polyScaleZ ((3 : Int) ^ m) [1]) (k * (j + 1)) :=
        (allNonnegZ_iff_coeff _).mp
          (allNonnegZ_polyScaleZ (int_pow_nonneg (by decide : (0 : Int) ≤ 3) m)
            (allNonnegZ_polyMonomialZ 0 (by decide : (0 : Int) ≤ 1))) (k * (j + 1))
      have hmul : polyCoeff (polyMulZ (polyMonomialZ k 1) (powDiffQuotZ (polyMonomialZ k 1) 3 m)) (k * (j + 1)) =
          polyCoeff (powDiffQuotZ (polyMonomialZ k 1) 3 m) (k * j) := by
        rw [polyMulZ_comm, polyCoeff_mul_polyMonomialZ_one]
        have hk_eq : k * (j + 1) = k * j + k := by rw [Nat.mul_add, Nat.mul_one]
        rw [hk_eq]
        have hnot : ¬ (k * j + k < k) := by omega
        rw [if_neg hnot, show k * j + k - k = k * j by omega]
      rw [hmul]
      omega

private theorem polyCoeff_polyMulRaw_ge_mul {p q : IntPoly} (hp : AllNonnegZ p) (hq : AllNonnegZ q) :
    ∀ a b : Nat, polyCoeff p a * polyCoeff q b ≤ polyCoeff (polyMulRaw p q) (a + b)
  | a, b => by
      induction p generalizing a with
      | nil => simp [polyCoeff, polyMulRaw]
      | cons x p' ih =>
        have hx_nn : 0 ≤ x := hp x (List.mem_cons_self _ _)
        have hp' : ∀ i, 0 ≤ polyCoeff p' i := fun i => (allNonnegZ_iff_coeff _).mp hp (i + 1)
        have hq_nn : ∀ i, 0 ≤ polyCoeff q i := (allNonnegZ_iff_coeff _).mp hq
        cases a with
        | zero =>
          rw [Nat.zero_add, polyCoeff_cons_zero]
          cases b with
          | zero =>
            rw [(polyCoeff_polyMulRaw_cons x p' q).1]
            exact Int.le_refl _
          | succ b' =>
            rw [(polyCoeff_polyMulRaw_cons x p' q).2 b']
            have hnn : 0 ≤ polyCoeff (polyMulRaw p' q) b' :=
              (allNonnegZ_iff_coeff _).mp (allNonnegZ_polyMulRaw ((allNonnegZ_iff_coeff _).mpr hp') hq) b'
            omega
        | succ a' =>
          rw [polyCoeff_cons_succ, show a' + 1 + b = (a' + b) + 1 by omega,
              (polyCoeff_polyMulRaw_cons x p' q).2 (a' + b)]
          have ih' := ih ((allNonnegZ_iff_coeff _).mpr hp') a'
          have hnn : 0 ≤ x * polyCoeff q (a' + b + 1) := Int.mul_nonneg hx_nn (hq_nn (a' + b + 1))
          omega

private theorem polyCoeff_polyMulZ_ge_mul {p q : IntPoly} (hp : AllNonnegZ p) (hq : AllNonnegZ q)
    (a b : Nat) : polyCoeff p a * polyCoeff q b ≤ polyCoeff (polyMulZ p q) (a + b) := by
  rw [polyMulZ, polyCoeff_polyTrim]
  exact polyCoeff_polyMulRaw_ge_mul hp hq a b

private theorem P_bs_all_pos (b0 : Block) (rest : List Block)
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e)
    (hcop : Nat.gcd (sumRE (b0 :: rest)) (sumR (b0 :: rest)) = 1) :
    let bs := b0 :: rest
    let k := sumRE bs
    let S := sumR bs
    let hS : 1 ≤ S := sumR_pos_of_mem hall
    let AD := powDiffQuotZ (polyMonomialZ k 1) 3 S
    let P_bs := (polyDivRemXPowSubZ S hS 2 (polyMulZ AD (polyQZ bs))).2
    ∀ i : Nat, i < S → (0 : Int) < polyCoeff P_bs i := by
  intro bs k S hS AD P_bs i hi
  have hk_pos : 1 ≤ k := sumRE_pos_of_mem hall
  let bar_AD := (polyDivRemXPowSubZ S hS 2 AD).2
  let R_bs := (polyDivRemXPowSubZ S hS 2 (polyQZ bs)).2
  have hP_eq : P_bs = (polyDivRemXPowSubZ S hS 2 (polyMulZ bar_AD R_bs)).2 := by
    dsimp only [P_bs, bar_AD, R_bs]
    rw [divRem_mul_left hS 2 AD (polyQZ bs), divRem_mul_right hS 2 _ (polyQZ bs)]
  have hAD_nn : AllNonnegZ AD :=
    allNonnegZ_powDiffQuotZ (allNonnegZ_polyMonomialZ k (by decide : (0 : Int) ≤ 1))
      (by decide : (0 : Int) ≤ 3) S
  have hbarAD_nn : AllNonnegZ bar_AD := allNonnegZ_divRem S hS (by decide : (0 : Int) ≤ 2) AD hAD_nn
  have hR_nn : AllNonnegZ R_bs := allNonnegZ_divRem S hS (by decide : (0 : Int) ≤ 2) (polyQZ bs) (allNonnegZ_polyQZ bs)
  have hbarAD_pos : ∀ u : Nat, u < S → 0 < polyCoeff bar_AD u := by
    intro u hu
    obtain ⟨a, b, hbez⟩ := bezout_of_gcd_eq_one_s4 hk_pos hS hcop
    let j := (a * u) % S
    have hj_lt : j < S := Nat.mod_lt _ hS
    have hkj_mod : (k * j) % S = u := by
      dsimp only [j]
      rw [Nat.mul_mod k (a * u % S) S, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_comm k a, hbez, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm b S u,
          Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hu]
    rw [← hkj_mod]
    exact divRem_monomial_coeff_pos S hS (by decide : (1 : Int) ≤ 2) (k * j) AD hAD_nn
      (powDiffQuotZ_monomial_coeff_pos k S j hj_lt)
  have hQ_trim_ne : polyTrim (polyQZ bs) ≠ [] := by
    rw [polyTrim_polyQZ]
    exact polyQZ_ne_nil b0 rest hall
  obtain ⟨i₀, hi₀_lt, hi₀_pos⟩ := divRem_nonempty_pos hS (by decide : (1 : Int) ≤ 2) (allNonnegZ_polyQZ bs) hQ_trim_ne
  change 0 < polyCoeff R_bs i₀ at hi₀_pos
  have hf_nn : AllNonnegZ (polyMulZ bar_AD R_bs) := allNonnegZ_polyMulZ hbarAD_nn hR_nn
  rw [hP_eq]
  by_cases hle : i₀ ≤ i
  · have hmul_pos : 0 < polyCoeff bar_AD (i - i₀) * polyCoeff R_bs i₀ :=
      Int.mul_pos (hbarAD_pos (i - i₀) (by omega)) hi₀_pos
    have hf_pos : 0 < polyCoeff (polyMulZ bar_AD R_bs) i := by
      have hge := polyCoeff_polyMulZ_ge_mul hbarAD_nn hR_nn (i - i₀) i₀
      rw [show i - i₀ + i₀ = i by omega] at hge
      omega
    exact Int.lt_of_lt_of_le hf_pos (divRem_nonneg_coeff_le S hS (by decide : (0 : Int) ≤ 2) hf_nn hi)
  · have hlt : i < i₀ := by omega
    let u := i + S - i₀
    have hu_lt : u < S := by omega
    have hmul_pos : 0 < polyCoeff bar_AD u * polyCoeff R_bs i₀ :=
      Int.mul_pos (hbarAD_pos u hu_lt) hi₀_pos
    have hf_pos : 0 < polyCoeff (polyMulZ bar_AD R_bs) (i + S) := by
      have hge := polyCoeff_polyMulZ_ge_mul hbarAD_nn hR_nn u i₀
      rw [show u + i₀ = i + S by dsimp only [u]; omega] at hge
      omega
    have hmod_i : (i + S) % S = i := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [← hmod_i]
    exact divRem_monomial_coeff_pos S hS (by decide : (1 : Int) ≤ 2) (i + S) (polyMulZ bar_AD R_bs) hf_nn hf_pos

private theorem intPolyEvalZ_pos_of_nonneg_c0_pos :
    ∀ (p : IntPoly) (x : Int), 0 < x → (∀ i : Nat, 0 ≤ polyCoeff p i) → 0 < polyCoeff p 0 →
      0 < intPolyEvalZ p x
  | [], _, _, _, hc0 => by simp [polyCoeff] at hc0
  | c :: cs, x, hx, hnn, hc0 => by
      have hcs_nn : 0 ≤ intPolyEvalZ cs x := by
        have hcs_coeff : ∀ i, 0 ≤ polyCoeff cs i := fun i => hnn (i + 1)
        clear hc0 hnn c
        induction cs with
        | nil => simp [intPolyEvalZ]
        | cons d ds ih =>
          have hd : 0 ≤ d := hcs_coeff 0
          have hds := ih (fun i => hcs_coeff (i + 1))
          simp only [intPolyEvalZ]
          have hmul : 0 ≤ x * intPolyEvalZ ds x := Int.mul_nonneg (by omega) hds
          omega
      simp only [intPolyEvalZ]
      have hc_pos : 0 < c := by simpa [polyCoeff] using hc0
      have hmul : 0 ≤ x * intPolyEvalZ cs x := Int.mul_nonneg (by omega) hcs_nn
      omega

private theorem intPolyEvalZ_neg_of_nonpos_c0_neg (p : IntPoly) (x : Int) (hx : 0 < x)
    (hnp : ∀ i : Nat, polyCoeff p i ≤ 0) (hc0 : polyCoeff p 0 < 0) :
    intPolyEvalZ p x < 0 := by
  have hpos := intPolyEvalZ_pos_of_nonneg_c0_pos (polyNegZ p) x hx
    (fun i => by rw [polyCoeff_polyNegZ]; have := hnp i; omega)
    (by rw [polyCoeff_polyNegZ]; omega)
  rw [intPolyEvalZ_polyNegZ] at hpos
  omega

/-- **Theorem B1.3**: Canonical quotient rigidity and `3n+1` vs `3n-1` sign dichotomy on `bar_A` and `bar_B(0)`. -/
theorem canonical_quotient_rigidity_3n1_vs_3nm1
    (b0 : Block) (rest : List Block)
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e)
    (hcop : Nat.gcd (sumRE (b0 :: rest)) (sumR (b0 :: rest)) = 1)
    {A B : IntPoly}
    (hwit : polyAddZ (polyMulZ A (polyXPowSubZ (sumRE (b0 :: rest)) 3))
                     (polyMulZ B (polyXPowSubZ (sumR (b0 :: rest)) 2)) = polyQZ (b0 :: rest)) :
    let bs := b0 :: rest
    let k := sumRE bs
    let S := sumR bs
    let hS : 1 ≤ S := sumR_pos_of_mem hall
    let fK := polyXPowSubZ k 3
    let fS := polyXPowSubZ S 2
    let AD := powDiffQuotZ (polyMonomialZ k 1) 3 S
    let P_bs := (polyDivRemXPowSubZ S hS 2 (polyMulZ AD (polyQZ bs))).2
    let qrA := polyDivRemXPowSubZ S hS 2 A
    let bar_A := qrA.2
    let bar_B := polyAddZ B (polyMulZ qrA.1 fK)
    (2 * polyCoeff B 0 = -3 * polyCoeff A 0) ∧
    (polyAddZ (polyMulZ bar_A fK) (polyMulZ bar_B fS) = polyQZ bs) ∧
    (polyScaleZ ((2 ^ k : Int) - (3 ^ S : Int)) bar_A = P_bs) ∧
    (∀ i : Nat, i < S → (0 : Int) < polyCoeff P_bs i) ∧
    (3 ^ S < 2 ^ k →
      (∀ i : Nat, i < S → (0 : Int) < polyCoeff bar_A i) ∧
      polyCoeff bar_B 0 < 0 ∧
      (∀ x : Int, 0 < x → 0 < intPolyEvalZ bar_A x)) ∧
    (2 ^ k < 3 ^ S →
      (∀ i : Nat, i < S → polyCoeff bar_A i < 0) ∧
      0 < polyCoeff bar_B 0 ∧
      (∀ x : Int, 0 < x → intPolyEvalZ bar_A x < 0)) := by
  intro bs k S hS fK fS AD P_bs qrA bar_A bar_B
  have hk_pos : 1 ≤ k := sumRE_pos_of_mem hall
  have hconst_rel : ∀ A' B' : IntPoly,
      polyAddZ (polyMulZ A' fK) (polyMulZ B' fS) = polyQZ bs →
      2 * polyCoeff B' 0 = -3 * polyCoeff A' 0 := by
    intro A' B' hAB
    have hc0 := congrArg (fun p => polyCoeff p 0) hAB
    dsimp only [fK, fS, polyQZ] at hc0
    rw [polyCoeff_polyAddZ, polyCoeff_mul_polyXPowSubZ A' (_hS := hk_pos) 3 0,
        polyCoeff_mul_polyXPowSubZ B' (_hS := hS) 2 0,
        polyCoeff_polyQAuxZ_zero hk_pos hS bs hall] at hc0
    simp only [show (0 : Nat) < k by omega, show (0 : Nat) < S by omega, ite_true] at hc0
    omega
  have hAB0 : 2 * polyCoeff B 0 = -3 * polyCoeff A 0 := hconst_rel A B hwit
  have hbar_wit : polyAddZ (polyMulZ bar_A fK) (polyMulZ bar_B fS) = polyQZ bs := by
    have hsA := polyDivRemXPowSubZ_spec S hS 2 A
    dsimp only [bar_B]
    rw [polyMulZ_add_left, polyMulZ_assoc, polyMulZ_comm fK fS, ← polyMulZ_assoc qrA.1 fS fK]
    have hre : polyAddZ (polyMulZ bar_A fK) (polyAddZ (polyMulZ B fS) (polyMulZ (polyMulZ qrA.1 fS) fK)) =
        polyAddZ (polyMulZ (polyAddZ (polyMulZ qrA.1 fS) bar_A) fK) (polyMulZ B fS) := by
      rw [polyMulZ_add_left]
      apply polyEq_of_coeff (polyTrim_polyAddZ _ _) (polyTrim_polyAddZ _ _)
      intro i
      simp only [polyCoeff_polyAddZ]
      omega
    rw [hre]
    change polyAddZ (polyMulZ (polyAddZ (polyMulZ qrA.1 fS) bar_A) fK) (polyMulZ B fS) = polyQZ bs
    have hsA1 : polyAddZ (polyMulZ qrA.1 fS) bar_A = polyTrim A := hsA.1
    rw [hsA1, polyMulZ_trim_left]
    exact hwit
  have hbar_AB0 : 2 * polyCoeff bar_B 0 = -3 * polyCoeff bar_A 0 :=
    hconst_rel bar_A bar_B hbar_wit
  have hP_eq : polyScaleZ ((2 ^ k : Int) - (3 ^ S : Int)) bar_A = P_bs :=
    ideal_witness_P_bs_eq hS (hwit.trans (polyTrim_polyQZ bs).symm)
  have hP_pos : ∀ i : Nat, i < S → (0 : Int) < polyCoeff P_bs i :=
    P_bs_all_pos b0 rest hall hcop
  have hbarA_len : bar_A.length ≤ S := (polyDivRemXPowSubZ_spec S hS 2 A).2.1
  refine ⟨hAB0, hbar_wit, hP_eq, hP_pos, ?_, ?_⟩
  · intro hlt
    have hD_pos : (0 : Int) < (2 ^ k : Int) - (3 ^ S : Int) := by
      rw [← int_pow2_eq k, ← int_pow3_eq S]; omega
    have hbarA_pos : ∀ i : Nat, i < S → (0 : Int) < polyCoeff bar_A i := by
      intro i hi
      have hPi := hP_pos i hi
      rw [← hP_eq, polyCoeff_polyScaleZ] at hPi
      rcases Int.lt_trichotomy (polyCoeff bar_A i) 0 with hneg | hzero | hpos
      · have hbad : ((2 ^ k : Int) - (3 ^ S : Int)) * polyCoeff bar_A i < 0 :=
          Int.mul_neg_of_pos_of_neg hD_pos hneg
        omega
      · rw [hzero, Int.mul_zero] at hPi; omega
      · exact hpos
    have hbarB_neg : polyCoeff bar_B 0 < 0 := by
      have hc0 := hbarA_pos 0 hS
      omega
    have hev_pos : ∀ x : Int, 0 < x → 0 < intPolyEvalZ bar_A x := by
      intro x hx
      apply intPolyEvalZ_pos_of_nonneg_c0_pos bar_A x hx _ (hbarA_pos 0 hS)
      intro i
      by_cases hi : i < S
      · exact Int.le_of_lt (hbarA_pos i hi)
      · rw [polyCoeff_eq_zero_of_length_le bar_A i (by omega)]
        exact Int.le_refl 0
    exact ⟨hbarA_pos, hbarB_neg, hev_pos⟩
  · intro hlt
    have hD_neg : (2 ^ k : Int) - (3 ^ S : Int) < 0 := by
      rw [← int_pow2_eq k, ← int_pow3_eq S]; omega
    have hbarA_neg : ∀ i : Nat, i < S → polyCoeff bar_A i < 0 := by
      intro i hi
      have hPi := hP_pos i hi
      rw [← hP_eq, polyCoeff_polyScaleZ] at hPi
      rcases Int.lt_trichotomy (polyCoeff bar_A i) 0 with hneg | hzero | hpos
      · exact hneg
      · rw [hzero, Int.mul_zero] at hPi; omega
      · have hbad : ((2 ^ k : Int) - (3 ^ S : Int)) * polyCoeff bar_A i < 0 :=
          Int.mul_neg_of_neg_of_pos hD_neg hpos
        omega
    have hbarB_pos : 0 < polyCoeff bar_B 0 := by
      have hc0 := hbarA_neg 0 hS
      omega
    have hev_neg : ∀ x : Int, 0 < x → intPolyEvalZ bar_A x < 0 := by
      intro x hx
      apply intPolyEvalZ_neg_of_nonpos_c0_neg bar_A x hx _ (hbarA_neg 0 hS)
      intro i
      by_cases hi : i < S
      · exact Int.le_of_lt (hbarA_neg i hi)
      · rw [polyCoeff_eq_zero_of_length_le bar_A i (by omega)]
        exact Int.le_refl 0
    exact ⟨hbarA_neg, hbarB_pos, hev_neg⟩

/-! ## Part 5: Pure-`Nat` Real-Embedding Sign Rigidity (Theorem B1.4) -/

/-- Auxiliary partial sum for `evalHomNat`. -/
def evalHomNatAux (p : IntPoly) (deg a b : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => evalHomNatAux p deg a b i + (polyCoeff p i).toNat * a ^ i * b ^ (deg - i)

/-- Homogeneous `Nat` evaluation `∑_{i=0}^{deg} (polyCoeff p i).toNat * a^i * b^(deg - i)`. -/
def evalHomNat (p : IntPoly) (deg a b : Nat) : Nat :=
  evalHomNatAux p deg a b (deg + 1)

private theorem int_toNat_add_of_nonneg {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y).toNat = x.toNat + y.toNat := by
  omega

private theorem int_toNat_mul_of_nonneg (c : Nat) {x : Int} (hx : 0 ≤ x) :
    ((c : Int) * x).toNat = c * x.toNat := by
  have hx' : x = (x.toNat : Int) := by omega
  conv => lhs; rw [hx', ← Int.ofNat_mul]
  rfl

private theorem evalHomNatAux_add (p q : IntPoly) (hp : AllNonnegZ p) (hq : AllNonnegZ q)
    (deg a b : Nat) : ∀ n : Nat,
      evalHomNatAux (polyAddZ p q) deg a b n =
        evalHomNatAux p deg a b n + evalHomNatAux q deg a b n
  | 0 => rfl
  | i + 1 => by
      simp only [evalHomNatAux, polyCoeff_polyAddZ]
      rw [evalHomNatAux_add p q hp hq deg a b i,
          int_toNat_add_of_nonneg ((allNonnegZ_iff_coeff _).mp hp i) ((allNonnegZ_iff_coeff _).mp hq i),
          Nat.add_mul, Nat.add_mul]
      omega

private theorem evalHomNat_add {p q : IntPoly} (hp : AllNonnegZ p) (hq : AllNonnegZ q)
    (deg a b : Nat) :
    evalHomNat (polyAddZ p q) deg a b = evalHomNat p deg a b + evalHomNat q deg a b :=
  evalHomNatAux_add p q hp hq deg a b (deg + 1)

private theorem evalHomNatAux_scale (c : Nat) {p : IntPoly} (hp : AllNonnegZ p)
    (deg a b : Nat) : ∀ n : Nat,
      evalHomNatAux (polyScaleZ (c : Int) p) deg a b n = c * evalHomNatAux p deg a b n
  | 0 => by simp [evalHomNatAux]
  | i + 1 => by
      simp only [evalHomNatAux, polyCoeff_polyScaleZ]
      rw [evalHomNatAux_scale c hp deg a b i,
          int_toNat_mul_of_nonneg c ((allNonnegZ_iff_coeff _).mp hp i), Nat.mul_add]
      ac_rfl

private theorem evalHomNat_scale (c : Nat) {p : IntPoly} (hp : AllNonnegZ p) (deg a b : Nat) :
    evalHomNat (polyScaleZ (c : Int) p) deg a b = c * evalHomNat p deg a b :=
  evalHomNatAux_scale c hp deg a b (deg + 1)

private theorem evalHomNatAux_zero_lt {p : IntPoly} (m deg a b : Nat)
    (hzero : ∀ i : Nat, i < m → polyCoeff p i = 0) :
    ∀ n : Nat, n ≤ m → evalHomNatAux p deg a b n = 0
  | 0, _ => rfl
  | i + 1, hi => by
      simp only [evalHomNatAux, evalHomNatAux_zero_lt m deg a b hzero i (by omega),
        hzero i (by omega)]
      simp

private theorem evalHomNatAux_monomial_mul (m d a b : Nat) (p : IntPoly) :
    ∀ n : Nat, n ≤ d + 1 →
      evalHomNatAux (polyMulZ (polyMonomialZ m 1) p) (m + d) a b (m + n) =
        a ^ m * evalHomNatAux p d a b n
  | 0, _ => by
      rw [Nat.add_zero]
      simp only [evalHomNatAux, Nat.mul_zero]
      apply evalHomNatAux_zero_lt m (m + d) a b _ m (Nat.le_refl m)
      intro i hi
      rw [polyMulZ_comm, polyCoeff_mul_polyMonomialZ_one, if_pos hi]
  | n + 1, hn => by
      rw [show m + (n + 1) = (m + n) + 1 by omega]
      simp only [evalHomNatAux]
      rw [evalHomNatAux_monomial_mul m d a b p n (by omega), Nat.mul_add]
      congr 1
      rw [polyMulZ_comm, polyCoeff_mul_polyMonomialZ_one]
      have hnot : ¬ (m + n < m) := by omega
      rw [if_neg hnot, show m + n - m = n by omega, show m + d - (m + n) = d - n by omega,
          Nat.pow_add]
      ac_rfl

private theorem evalHomNat_monomial_mul (m d a b : Nat) (p : IntPoly) :
    evalHomNat (polyMulZ (polyMonomialZ m 1) p) (m + d) a b = a ^ m * evalHomNat p d a b :=
  evalHomNatAux_monomial_mul m d a b p (d + 1) (Nat.le_refl _)

private theorem evalHomNatAux_lift_prefix {p : IntPoly} (d D a b : Nat) (hdD : d ≤ D) :
    ∀ n : Nat, n ≤ d + 1 →
      evalHomNatAux p D a b n = b ^ (D - d) * evalHomNatAux p d a b n
  | 0, _ => by simp [evalHomNatAux]
  | n + 1, hn => by
      simp only [evalHomNatAux]
      rw [evalHomNatAux_lift_prefix d D a b hdD n (by omega), Nat.mul_add]
      congr 1
      have hsub : D - n = (D - d) + (d - n) := by omega
      rw [hsub, Nat.pow_add]
      ac_rfl

private theorem evalHomNatAux_lift_tail {p : IntPoly} (d D a b : Nat) (hlen : p.length ≤ d + 1) :
    ∀ n : Nat, d + 1 ≤ n →
      evalHomNatAux p D a b n = evalHomNatAux p D a b (d + 1)
  | 0, hn => by omega
  | n + 1, hn => by
      by_cases heq : d + 1 = n + 1
      · rw [heq]
      · conv => lhs; simp only [evalHomNatAux]
        rw [evalHomNatAux_lift_tail d D a b hlen n (by omega),
            polyCoeff_eq_zero_of_length_le p n (by omega)]
        simp only [Int.toNat_zero, Nat.zero_mul, Nat.add_zero]

private theorem evalHomNat_lift {p : IntPoly} {d D : Nat} (hlen : p.length ≤ d + 1) (hdD : d ≤ D)
    (a b : Nat) :
    evalHomNat p D a b = b ^ (D - d) * evalHomNat p d a b := by
  dsimp only [evalHomNat]
  rw [evalHomNatAux_lift_tail d D a b hlen (D + 1) (by omega),
      evalHomNatAux_lift_prefix d D a b hdD (d + 1) (Nat.le_refl _)]

private theorem evalHomNat_polyTrim (p : IntPoly) (deg a b : Nat) :
    evalHomNat (polyTrim p) deg a b = evalHomNat p deg a b := by
  dsimp only [evalHomNat]
  induction (deg + 1) with
  | zero => rfl
  | succ n ih => simp only [evalHomNatAux, polyCoeff_polyTrim, ih]

private theorem evalHomNat_mono_ratio (p : IntPoly) (deg a₁ b₁ a₂ b₂ : Nat)
    (hcross : a₁ * b₂ ≤ a₂ * b₁) :
    evalHomNat p deg a₁ b₁ * b₂ ^ deg ≤ evalHomNat p deg a₂ b₂ * b₁ ^ deg := by
  dsimp only [evalHomNat]
  have aux : ∀ n : Nat, n ≤ deg + 1 →
      evalHomNatAux p deg a₁ b₁ n * b₂ ^ deg ≤ evalHomNatAux p deg a₂ b₂ n * b₁ ^ deg := by
    intro n
    induction n with
    | zero => intro _; simp [evalHomNatAux]
    | succ i ih =>
      intro hi
      simp only [evalHomNatAux, Nat.add_mul]
      have ih' := ih (by omega)
      have hideg : i + (deg - i) = deg := by omega
      have hL : (polyCoeff p i).toNat * a₁ ^ i * b₁ ^ (deg - i) * b₂ ^ deg =
          (polyCoeff p i).toNat * (a₁ * b₂) ^ i * (b₁ * b₂) ^ (deg - i) := by
        calc (polyCoeff p i).toNat * a₁ ^ i * b₁ ^ (deg - i) * b₂ ^ deg
            = (polyCoeff p i).toNat * a₁ ^ i * b₁ ^ (deg - i) * (b₂ ^ i * b₂ ^ (deg - i)) := by
                rw [← Nat.pow_add, hideg]
          _ = (polyCoeff p i).toNat * (a₁ ^ i * b₂ ^ i) * (b₁ ^ (deg - i) * b₂ ^ (deg - i)) := by ac_rfl
          _ = (polyCoeff p i).toNat * (a₁ * b₂) ^ i * (b₁ * b₂) ^ (deg - i) := by
                rw [Nat.mul_pow, Nat.mul_pow]
      have hR : (polyCoeff p i).toNat * a₂ ^ i * b₂ ^ (deg - i) * b₁ ^ deg =
          (polyCoeff p i).toNat * (a₂ * b₁) ^ i * (b₁ * b₂) ^ (deg - i) := by
        calc (polyCoeff p i).toNat * a₂ ^ i * b₂ ^ (deg - i) * b₁ ^ deg
            = (polyCoeff p i).toNat * a₂ ^ i * b₂ ^ (deg - i) * (b₁ ^ i * b₁ ^ (deg - i)) := by
                rw [← Nat.pow_add, hideg]
          _ = (polyCoeff p i).toNat * (a₂ ^ i * b₁ ^ i) * (b₁ ^ (deg - i) * b₂ ^ (deg - i)) := by ac_rfl
          _ = (polyCoeff p i).toNat * (a₂ * b₁) ^ i * (b₁ * b₂) ^ (deg - i) := by
                rw [Nat.mul_pow, Nat.mul_pow]
      have hpow : (a₁ * b₂) ^ i ≤ (a₂ * b₁) ^ i := Nat.pow_le_pow_left hcross i
      have hterm : (polyCoeff p i).toNat * (a₁ * b₂) ^ i * (b₁ * b₂) ^ (deg - i) ≤
          (polyCoeff p i).toNat * (a₂ * b₁) ^ i * (b₁ * b₂) ^ (deg - i) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      rw [hL, hR]
      omega
  exact aux (deg + 1) (Nat.le_refl _)

private theorem evalHomNat_divRem_mono_aux (S : Nat) (hS : 1 ≤ S) (D a b : Nat) (hSD : S ≤ D) :
    ∀ (n : Nat) (p : IntPoly), p.length ≤ n → p.length ≤ D + 1 → AllNonnegZ p →
      (a ^ S ≤ 2 * b ^ S → evalHomNat p D a b ≤ evalHomNat (polyDivRemXPowSubZ S hS 2 p).2 D a b) ∧
      (2 * b ^ S ≤ a ^ S → evalHomNat (polyDivRemXPowSubZ S hS 2 p).2 D a b ≤ evalHomNat p D a b)
  | n, p, hlen_n, hlen_D, hp => by
      unfold polyDivRemXPowSubZ
      by_cases hlen : p.length ≤ S
      · rw [dif_pos hlen, evalHomNat_polyTrim]
        exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
      · rw [dif_neg hlen]
        have hdec : (polyAddZ (p.take S) (polyScaleZ 2 (p.drop S))).length < p.length :=
          div_step_len hS 2 hlen
        cases n with
        | zero => omega
        | succ n' =>
          let lo := p.take S
          let hi := p.drop S
          let next := polyAddZ lo (polyScaleZ 2 hi)
          have hlo_nn : AllNonnegZ lo := allNonnegZ_take S p hp
          have hhi_nn : AllNonnegZ hi := allNonnegZ_drop S p hp
          have hnext_nn : AllNonnegZ next :=
            allNonnegZ_polyAddZ hlo_nn (allNonnegZ_polyScaleZ (by decide : (0 : Int) ≤ 2) hhi_nn)
          have hlo_len : lo.length ≤ S := by dsimp only [lo]; rw [List.length_take]; exact Nat.min_le_left _ _
          have hhi_len : hi.length ≤ (D - S) + 1 := by
            dsimp only [hi]; rw [List.length_drop]; omega
          have hnext_len : next.length ≤ D + 1 := by
            have h1 := polyAddZ_length_le lo (polyScaleZ 2 hi)
            have h2 := polyScaleZ_length_le 2 hi
            have hmax : max lo.length (polyScaleZ 2 hi).length ≤ D + 1 :=
              Nat.max_le.mpr ⟨by omega, by omega⟩
            dsimp only [next]
            omega
          have hp_eq : polyTrim p = polyAddZ lo (polyMulZ (polyMonomialZ S 1) hi) := by
            apply polyEq_of_coeff (polyTrim_idem _) (polyTrim_polyAddZ _ _)
            intro i
            rw [polyCoeff_polyTrim, polyMulZ_comm (polyMonomialZ S 1) hi]
            exact (polyCoeff_take_drop_split S p i).symm
          have hp_eval : evalHomNat p D a b =
              evalHomNat lo D a b + a ^ S * evalHomNat hi (D - S) a b := by
            rw [← evalHomNat_polyTrim p D a b, hp_eq,
                evalHomNat_add hlo_nn (allNonnegZ_polyMulZ (allNonnegZ_polyMonomialZ S (by decide : (0 : Int) ≤ 1)) hhi_nn)]
            have hDsplit : D = S + (D - S) := by omega
            conv => lhs; rhs; rw [hDsplit]
            rw [evalHomNat_monomial_mul S (D - S) a b hi]
          have hnext_eval : evalHomNat next D a b =
              evalHomNat lo D a b + 2 * b ^ S * evalHomNat hi (D - S) a b := by
            dsimp only [next]
            change evalHomNat (polyAddZ lo (polyScaleZ ((2 : Nat) : Int) hi)) D a b =
              evalHomNat lo D a b + 2 * b ^ S * evalHomNat hi (D - S) a b
            rw [evalHomNat_add hlo_nn (allNonnegZ_polyScaleZ (Int.ofNat_nonneg 2) hhi_nn),
                evalHomNat_scale 2 hhi_nn, evalHomNat_lift hhi_len (by omega : D - S ≤ D) a b,
                show D - (D - S) = S by omega, Nat.mul_assoc]
          have hnext_lt : next.length < p.length := by
            dsimp only [next]
            exact hdec
          have ih := evalHomNat_divRem_mono_aux S hS D a b hSD n' next (by omega) hnext_len hnext_nn
          constructor
          · intro hle
            have hstep : evalHomNat p D a b ≤ evalHomNat next D a b := by
              rw [hp_eval, hnext_eval]
              have := Nat.mul_le_mul_right (evalHomNat hi (D - S) a b) hle
              omega
            exact Nat.le_trans hstep (ih.1 hle)
          · intro hge
            have hstep : evalHomNat next D a b ≤ evalHomNat p D a b := by
              rw [hp_eval, hnext_eval]
              have := Nat.mul_le_mul_right (evalHomNat hi (D - S) a b) hge
              omega
            exact Nat.le_trans (ih.2 hge) hstep

private theorem evalHomNat_divRem_mono {S D a b : Nat} (hS : 1 ≤ S) (hSD : S ≤ D)
    {p : IntPoly} (hp : AllNonnegZ p) (hlen : p.length ≤ D + 1) :
    (a ^ S ≤ 2 * b ^ S → evalHomNat p D a b ≤ evalHomNat (polyDivRemXPowSubZ S hS 2 p).2 D a b) ∧
    (2 * b ^ S ≤ a ^ S → evalHomNat (polyDivRemXPowSubZ S hS 2 p).2 D a b ≤ evalHomNat p D a b) :=
  evalHomNat_divRem_mono_aux S hS D a b hSD p.length p (Nat.le_refl _) hlen hp

private def blockPolyQSemi (k : Nat) : Nat → IntPoly
  | 0 => []
  | r + 1 => polyAddZ [(2 ^ (r + 1) : Int)] (polyMulZ (polyMonomialZ k 1) (blockPolyQSemi k r))

private def polyQAuxSemi (k : Nat) : List Block → IntPoly
  | [] => []
  | b :: bs =>
      polyAddZ
        (polyMulZ (polyMonomialZ (k * sumR bs) 1) (blockPolyQSemi k b.r))
        (polyScaleZ (2 ^ (b.r + b.e) : Nat) (polyQAuxSemi k bs))

private theorem allNonnegZ_singleton {c : Int} (hc : 0 ≤ c) : AllNonnegZ [c] := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hc
  · simp at hx'

private theorem allNonnegZ_blockPolyQSemi (k : Nat) :
    ∀ r : Nat, AllNonnegZ (blockPolyQSemi k r)
  | 0 => by simp [blockPolyQSemi, AllNonnegZ]
  | r + 1 =>
      allNonnegZ_polyAddZ
        (allNonnegZ_singleton (int_pow_nonneg (by decide : (0 : Int) ≤ 2) (r + 1)))
        (allNonnegZ_polyMulZ (allNonnegZ_polyMonomialZ k (by decide : (0 : Int) ≤ 1))
          (allNonnegZ_blockPolyQSemi k r))

private theorem allNonnegZ_polyQAuxSemi (k : Nat) :
    ∀ bs : List Block, AllNonnegZ (polyQAuxSemi k bs)
  | [] => by simp [polyQAuxSemi, AllNonnegZ]
  | b :: bs =>
      allNonnegZ_polyAddZ
        (allNonnegZ_polyMulZ (allNonnegZ_polyMonomialZ (k * sumR bs) (by decide : (0 : Int) ≤ 1))
          (allNonnegZ_blockPolyQSemi k b.r))
        (allNonnegZ_polyScaleZ (Int.ofNat_nonneg (2 ^ (b.r + b.e)))
          (allNonnegZ_polyQAuxSemi k bs))

private theorem polyMonomialZ_length_le (d : Nat) (c : Int) :
    (polyMonomialZ d c).length ≤ d + 1 := by
  dsimp only [polyMonomialZ]
  split
  · simp
  · simp

private theorem polyMulZ_monomial_one_length_le (m : Nat) (p : IntPoly) :
    (polyMulZ (polyMonomialZ m 1) p).length ≤ m + p.length := by
  by_cases hne : polyTrim (polyMulZ (polyMonomialZ m 1) p) = []
  · rw [← polyTrim_polyMulZ, hne]; simp
  · have hlast := polyTrim_last_ne_zero (polyMulZ (polyMonomialZ m 1) p) hne
    have hcomm : polyMulZ (polyMonomialZ m 1) p = polyMulZ p (polyMonomialZ m 1) := polyMulZ_comm _ _
    rw [hcomm]
    rw [polyTrim_polyMulZ, hcomm, polyCoeff_mul_polyMonomialZ_one] at hlast
    by_cases hlt : (polyMulZ p (polyMonomialZ m 1)).length - 1 < m
    · rw [if_pos hlt] at hlast; exact absurd rfl hlast
    · rw [if_neg hlt] at hlast
      by_cases hge : m + p.length ≤ (polyMulZ p (polyMonomialZ m 1)).length - 1
      · have h0 := polyCoeff_eq_zero_of_length_le p ((polyMulZ p (polyMonomialZ m 1)).length - 1 - m) (by omega)
        exact absurd h0 hlast
      · omega

private theorem blockPolyQSemi_length_le (k : Nat) :
    ∀ r : Nat, (blockPolyQSemi k r).length ≤ k * r + 1
  | 0 => by simp [blockPolyQSemi]
  | r + 1 => by
      simp only [blockPolyQSemi]
      have h1 := polyAddZ_length_le [(2 ^ (r + 1) : Int)]
        (polyMulZ (polyMonomialZ k 1) (blockPolyQSemi k r))
      have h2 := polyMulZ_monomial_one_length_le k (blockPolyQSemi k r)
      have ih := blockPolyQSemi_length_le k r
      have hmul : k * (r + 1) = k * r + k := by rw [Nat.mul_add, Nat.mul_one]
      rw [hmul]
      have hmax : max ([(2 ^ (r + 1) : Int)] : IntPoly).length
          (polyMulZ (polyMonomialZ k 1) (blockPolyQSemi k r)).length ≤ k * r + k + 1 :=
        Nat.max_le.mpr ⟨by simp, by omega⟩
      omega

private theorem polyQAuxSemi_length_le (k : Nat) :
    ∀ bs : List Block, (polyQAuxSemi k bs).length ≤ k * sumR bs + 1
  | [] => by simp [polyQAuxSemi]
  | b :: bs => by
      simp only [polyQAuxSemi]
      have h1 := polyAddZ_length_le
        (polyMulZ (polyMonomialZ (k * sumR bs) 1) (blockPolyQSemi k b.r))
        (polyScaleZ (2 ^ (b.r + b.e) : Nat) (polyQAuxSemi k bs))
      have h2 := polyMulZ_monomial_one_length_le (k * sumR bs) (blockPolyQSemi k b.r)
      have h4 := blockPolyQSemi_length_le k b.r
      have h5 := polyScaleZ_length_le ((2 ^ (b.r + b.e) : Nat) : Int) (polyQAuxSemi k bs)
      have ih := polyQAuxSemi_length_le k bs
      have hsr : sumR (b :: bs) = b.r + sumR bs := rfl
      have hkm : k * (b.r + sumR bs) = k * b.r + k * sumR bs := Nat.mul_add k b.r (sumR bs)
      rw [hsr, hkm]
      have hmax : max (polyMulZ (polyMonomialZ (k * sumR bs) 1) (blockPolyQSemi k b.r)).length
          (polyScaleZ (2 ^ (b.r + b.e) : Nat) (polyQAuxSemi k bs)).length ≤ k * b.r + k * sumR bs + 1 :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      omega

private theorem divRem_monomial_pow_S {S : Nat} (hS : 1 ≤ S) :
    ∀ m : Nat, (polyDivRemXPowSubZ S hS 2 (polyMonomialZ (S * m) 1)).2 =
      polyTrim [(2 ^ m : Int)]
  | 0 => by
      rw [Nat.mul_zero]
      change (polyDivRemXPowSubZ S hS 2 [1]).2 = polyTrim [1]
      exact divRem_rem_eq_self hS 2 (by simp [hS])
  | m + 1 => by
      have hpow : polyMonomialZ (S * (m + 1)) 1 =
          polyAddZ (polyMulZ (polyMonomialZ (S * m) 1) (polyXPowSubZ S 2))
            (polyScaleZ 2 (polyMonomialZ (S * m) 1)) := by
        rw [polyXPowSubZ, polyMulZ_sub_right, polyMulZ_monomial_add,
            polyMulZ_comm (polyMonomialZ (S * m) 1) [2], ← polyScaleZ_eq_mul_singleton]
        apply polyEq_of_coeff (polyTrim_polyMonomialZ _ _) (polyTrim_polyAddZ _ _)
        intro i
        rw [polyCoeff_polyAddZ, polyCoeff_polySubZ, show S * m + S = S * (m + 1) by rw [Nat.mul_add, Nat.mul_one]]
        omega
      rw [hpow, divRem_add, divRem_mul_self hS 2 _, polyAddZ_zero_left, divRem_scale,
          divRem_monomial_pow_S hS m, polyTrim_polyScaleZ]
      rw [polyScaleZ_eq_mul_singleton, polyMulZ_trim_right, ← polyScaleZ_eq_mul_singleton]
      apply polyEq_of_coeff (polyTrim_polyScaleZ _ _) (polyTrim_idem _)
      intro i
      rw [polyCoeff_polyScaleZ, polyCoeff_polyTrim]
      cases i with
      | zero => simp [polyCoeff, Int.pow_succ, Int.mul_comm]
      | succ i' => simp [polyCoeff]

private theorem divRem_blockPolyQZ_eq_semi (k S : Nat) (hS : 1 ≤ S) :
    ∀ r : Nat,
      (polyDivRemXPowSubZ S hS 2 (blockPolyQZ k S r)).2 =
        (polyDivRemXPowSubZ S hS 2 (blockPolyQSemi k r)).2
  | 0 => rfl
  | r + 1 => by
      simp only [blockPolyQZ, blockPolyQSemi]
      rw [divRem_add, divRem_add]
      congr 1
      · rw [divRem_monomial_pow_S hS (r + 1)]
        have hlen : ([(2 ^ (r + 1) : Int)] : IntPoly).length ≤ S := by simp; omega
        rw [divRem_rem_eq_self hS 2 hlen]
      · rw [divRem_mul_right hS 2 (polyMonomialZ k 1) (blockPolyQZ k S r),
            divRem_mul_right hS 2 (polyMonomialZ k 1) (blockPolyQSemi k r),
            divRem_blockPolyQZ_eq_semi k S hS r]

private theorem divRem_polyQAuxZ_eq_semi (k S : Nat) (hS : 1 ≤ S) :
    ∀ bs : List Block,
      (polyDivRemXPowSubZ S hS 2 (polyQAuxZ k S bs)).2 =
        (polyDivRemXPowSubZ S hS 2 (polyQAuxSemi k bs)).2
  | [] => rfl
  | b :: bs => by
      simp only [polyQAuxZ, polyQAuxSemi]
      rw [divRem_add, divRem_add]
      congr 1
      · rw [divRem_mul_right hS 2 _ (blockPolyQZ k S b.r),
            divRem_mul_right hS 2 _ (blockPolyQSemi k b.r),
            divRem_blockPolyQZ_eq_semi k S hS b.r]
      · rw [divRem_mul_left hS 2 (polyMonomialZ (S * (b.r + b.e)) 1) (polyQAuxZ k S bs),
            divRem_monomial_pow_S hS (b.r + b.e),
            polyMulZ_trim_left, ← polyScaleZ_eq_mul_singleton, divRem_scale,
            divRem_scale, divRem_polyQAuxZ_eq_semi k S hS bs]
        have hpow : ((2 ^ (b.r + b.e) : Nat) : Int) = (2 : Int) ^ (b.r + b.e) := int_pow2_eq _
        rw [hpow]

private theorem blockPolyQSemi_eval_bounds (k a b : Nat) (hb : 1 ≤ b) :
    ∀ r : Nat,
      (3 * b ^ k ≤ a ^ k →
        2 * (3 ^ r - 2 ^ r) * b ^ (k * r) ≤ evalHomNat (blockPolyQSemi k r) (k * r) a b) ∧
      (3 * b ^ k < a ^ k → 2 ≤ r →
        2 * (3 ^ r - 2 ^ r) * b ^ (k * r) < evalHomNat (blockPolyQSemi k r) (k * r) a b) ∧
      (a ^ k ≤ 3 * b ^ k →
        evalHomNat (blockPolyQSemi k r) (k * r) a b ≤ 2 * (3 ^ r - 2 ^ r) * b ^ (k * r)) ∧
      (a ^ k < 3 * b ^ k → 2 ≤ r →
        evalHomNat (blockPolyQSemi k r) (k * r) a b < 2 * (3 ^ r - 2 ^ r) * b ^ (k * r))
  | 0 => by
      simp [blockPolyQSemi, evalHomNat, evalHomNatAux, polyCoeff]
  | r + 1 => by
      have ih := blockPolyQSemi_eval_bounds k a b hb r
      have hlen1 : ([(2 ^ (r + 1) : Int)] : IntPoly).length ≤ 0 + 1 := by simp
      have hev_step : evalHomNat (blockPolyQSemi k (r + 1)) (k * (r + 1)) a b =
          2 ^ (r + 1) * b ^ (k * (r + 1)) + a ^ k * evalHomNat (blockPolyQSemi k r) (k * r) a b := by
        simp only [blockPolyQSemi]
        rw [evalHomNat_add
          (allNonnegZ_singleton (int_pow_nonneg (by decide : (0 : Int) ≤ 2) (r + 1)))
          (allNonnegZ_polyMulZ (allNonnegZ_polyMonomialZ k (by decide : (0 : Int) ≤ 1))
            (allNonnegZ_blockPolyQSemi k r)),
            evalHomNat_lift hlen1 (Nat.zero_le _) a b, Nat.sub_zero]
        have hmon : evalHomNat [(2 ^ (r + 1) : Int)] 0 a b = 2 ^ (r + 1) := by
          simp only [evalHomNat, evalHomNatAux, polyCoeff_cons_zero, Nat.pow_zero,
            Nat.sub_self, Nat.mul_one, Nat.zero_add]
          rw [← int_pow2_eq (r + 1)]
          rfl
        rw [hmon, show k * (r + 1) = k + k * r by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm],
            evalHomNat_monomial_mul k (k * r) a b (blockPolyQSemi k r)]
        rw [show k + k * r = k * (r + 1) by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm],
            Nat.mul_comm (b ^ (k * (r + 1))) (2 ^ (r + 1))]
      have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
      have hwave : 2 * (3 ^ (r + 1) - 2 ^ (r + 1)) * b ^ (k * (r + 1)) =
          2 ^ (r + 1) * b ^ (k * (r + 1)) + 3 * b ^ k * (2 * (3 ^ r - 2 ^ r) * b ^ (k * r)) := by
        have hkr : k * (r + 1) = k + k * r := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        rw [hkr, Nat.pow_add b k (k * r), Nat.pow_succ 2 r, Nat.pow_succ 3 r]
        have hsub : 2 * (3 ^ r * 3 - 2 ^ r * 2) = 2 ^ r * 2 + 3 * (2 * (3 ^ r - 2 ^ r)) := by omega
        calc 2 * (3 ^ r * 3 - 2 ^ r * 2) * (b ^ k * b ^ (k * r))
            = (2 ^ r * 2 + 3 * (2 * (3 ^ r - 2 ^ r))) * (b ^ k * b ^ (k * r)) := by rw [hsub]
          _ = 2 ^ r * 2 * (b ^ k * b ^ (k * r)) + 3 * b ^ k * (2 * (3 ^ r - 2 ^ r) * b ^ (k * r)) := by
                rw [Nat.add_mul]; ac_rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hge
        rw [hev_step, hwave]
        have h1 := Nat.mul_le_mul_left (a ^ k) (ih.1 hge)
        have h2 := Nat.mul_le_mul_right (2 * (3 ^ r - 2 ^ r) * b ^ (k * r)) hge
        omega
      · intro hlt hr2
        rw [hev_step, hwave]
        have hr1 : 1 ≤ r := by omega
        have h2lt3 : 2 ^ r < 3 ^ r := pow_lt_pow_left_r2' (by decide) r hr1
        have hbk_pos : 0 < b ^ (k * r) := Nat.pow_pos hb
        have hterm_pos : 0 < 2 * (3 ^ r - 2 ^ r) * b ^ (k * r) :=
          Nat.mul_pos (by omega) hbk_pos
        have h1 : 3 * b ^ k * (2 * (3 ^ r - 2 ^ r) * b ^ (k * r)) <
            a ^ k * (2 * (3 ^ r - 2 ^ r) * b ^ (k * r)) :=
          Nat.mul_lt_mul_of_pos_right hlt hterm_pos
        have h2 : a ^ k * (2 * (3 ^ r - 2 ^ r) * b ^ (k * r)) ≤
            a ^ k * evalHomNat (blockPolyQSemi k r) (k * r) a b :=
          Nat.mul_le_mul_left (a ^ k) (ih.1 (Nat.le_of_lt hlt))
        omega
      · intro hle
        rw [hev_step, hwave]
        have h1 := Nat.mul_le_mul_left (a ^ k) (ih.2.2.1 hle)
        have h2 := Nat.mul_le_mul_right (2 * (3 ^ r - 2 ^ r) * b ^ (k * r)) hle
        omega
      · intro hlt hr2
        rw [hev_step, hwave]
        have hr1 : 1 ≤ r := by omega
        have h2lt3 : 2 ^ r < 3 ^ r := pow_lt_pow_left_r2' (by decide) r hr1
        have hbk_pos : 0 < b ^ (k * r) := Nat.pow_pos hb
        have hterm_pos : 0 < 2 * (3 ^ r - 2 ^ r) * b ^ (k * r) :=
          Nat.mul_pos (by omega) hbk_pos
        have h1 : a ^ k * evalHomNat (blockPolyQSemi k r) (k * r) a b ≤
            a ^ k * (2 * (3 ^ r - 2 ^ r) * b ^ (k * r)) :=
          Nat.mul_le_mul_left (a ^ k) (ih.2.2.1 (Nat.le_of_lt hlt))
        have h2 : a ^ k * (2 * (3 ^ r - 2 ^ r) * b ^ (k * r)) <
            3 * b ^ k * (2 * (3 ^ r - 2 ^ r) * b ^ (k * r)) :=
          Nat.mul_lt_mul_of_pos_right hlt hterm_pos
        omega
where
  pow_lt_pow_left_r2' {x y : Nat} (hxy : x < y) : ∀ n : Nat, 1 ≤ n → x ^ n < y ^ n
    | 0, hn => by omega
    | 1, _ => by simpa using hxy
    | n + 2, _ => by
        have ih := pow_lt_pow_left_r2' hxy (n + 1) (by omega)
        rw [Nat.pow_succ x (n + 1), Nat.pow_succ y (n + 1)]
        have hpos : 0 < y ^ (n + 1) := Nat.pow_pos (by omega)
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right x (Nat.le_of_lt ih))
          (Nat.mul_lt_mul_of_pos_left hxy hpos)

private theorem nat_pow_lt_pow_left {x y : Nat} (hxy : x < y) : ∀ n : Nat, 1 ≤ n → x ^ n < y ^ n
  | 0, hn => by omega
  | 1, _ => by simpa using hxy
  | n + 2, _ => by
      have ih := nat_pow_lt_pow_left hxy (n + 1) (by omega)
      rw [Nat.pow_succ x (n + 1), Nat.pow_succ y (n + 1)]
      have hpos : 0 < y ^ (n + 1) := Nat.pow_pos (by omega)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right x (Nat.le_of_lt ih))
        (Nat.mul_lt_mul_of_pos_left hxy hpos)

private theorem polyQAuxSemi_eval_bounds (k a b : Nat) (hb : 1 ≤ b) :
    ∀ bs : List Block, (∀ blk ∈ bs, 1 ≤ blk.r ∧ 1 ≤ blk.e) →
      (3 * b ^ k ≤ a ^ k →
        2 * waveSum bs * b ^ (k * sumR bs) ≤ evalHomNat (polyQAuxSemi k bs) (k * sumR bs) a b) ∧
      (3 * b ^ k < a ^ k → 2 ≤ sumR bs →
        2 * waveSum bs * b ^ (k * sumR bs) < evalHomNat (polyQAuxSemi k bs) (k * sumR bs) a b) ∧
      (a ^ k ≤ 3 * b ^ k →
        evalHomNat (polyQAuxSemi k bs) (k * sumR bs) a b ≤ 2 * waveSum bs * b ^ (k * sumR bs)) ∧
      (a ^ k < 3 * b ^ k → 2 ≤ sumR bs →
        evalHomNat (polyQAuxSemi k bs) (k * sumR bs) a b < 2 * waveSum bs * b ^ (k * sumR bs))
  | [], _ => by
      have hsr : sumR [] = 0 := rfl
      simp [polyQAuxSemi, waveSum, hsr, evalHomNat, evalHomNatAux, polyCoeff_nil]
  | blk :: rest, hall => by
      have hblk := hall blk (List.mem_cons_self _ _)
      have hrest : ∀ x ∈ rest, 1 ≤ x.r ∧ 1 ≤ x.e := fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have ih := polyQAuxSemi_eval_bounds k a b hb rest hrest
      have hbl := blockPolyQSemi_eval_bounds k a b hb blk.r
      let m1 := sumR rest
      let m2 := blk.r + blk.e
      have hsr : sumR (blk :: rest) = blk.r + m1 := rfl
      have hkm : k * sumR (blk :: rest) = k * m1 + k * blk.r := by
        rw [hsr, Nat.mul_add, Nat.add_comm]
      have hlen_rest : (polyQAuxSemi k rest).length ≤ k * m1 + 1 := polyQAuxSemi_length_le k rest
      have hev_step : evalHomNat (polyQAuxSemi k (blk :: rest)) (k * sumR (blk :: rest)) a b =
          a ^ (k * m1) * evalHomNat (blockPolyQSemi k blk.r) (k * blk.r) a b +
          2 ^ m2 * b ^ (k * blk.r) * evalHomNat (polyQAuxSemi k rest) (k * m1) a b := by
        simp only [polyQAuxSemi]
        rw [evalHomNat_add
          (allNonnegZ_polyMulZ (allNonnegZ_polyMonomialZ (k * m1) (by decide : (0 : Int) ≤ 1))
            (allNonnegZ_blockPolyQSemi k blk.r))
          (allNonnegZ_polyScaleZ (Int.ofNat_nonneg (2 ^ m2))
            (allNonnegZ_polyQAuxSemi k rest))]
        rw [hkm, evalHomNat_monomial_mul (k * m1) (k * blk.r) a b (blockPolyQSemi k blk.r),
            evalHomNat_scale (2 ^ m2) (allNonnegZ_polyQAuxSemi k rest),
            evalHomNat_lift hlen_rest (Nat.le_add_right (k * m1) (k * blk.r)) a b,
            show k * m1 + k * blk.r - k * m1 = k * blk.r by omega,
            Nat.mul_assoc]
      have hwave_step : 2 * waveSum (blk :: rest) * b ^ (k * sumR (blk :: rest)) =
          (3 * b ^ k) ^ m1 * (2 * (3 ^ blk.r - 2 ^ blk.r) * b ^ (k * blk.r)) +
          2 ^ m2 * b ^ (k * blk.r) * (2 * waveSum rest * b ^ (k * m1)) := by
        rw [waveSum, hkm, Nat.pow_add b (k * m1) (k * blk.r), Nat.mul_pow 3 (b ^ k) m1,
            ← Nat.pow_mul b k m1]
        dsimp only [m1, m2]
        rw [Nat.mul_add 2, Nat.add_mul]
        congr 1 <;> ac_rfl
      have hpow_le_ge : ∀ x y m : Nat, x ≤ y → x ^ m ≤ y ^ m := fun _ _ m h => Nat.pow_le_pow_left h m
      have hpow_lt_gt : ∀ x y m : Nat, 1 ≤ m → x < y → x ^ m < y ^ m := by
        intro x y m hm hxy
        induction m with
        | zero => omega
        | succ m' ihm =>
          cases m' with
          | zero => simpa using hxy
          | succ m'' =>
            have h1 := ihm (by omega)
            rw [Nat.pow_succ x (m'' + 1), Nat.pow_succ y (m'' + 1)]
            have hy_pos : 0 < y ^ (m'' + 1) := Nat.pow_pos (by omega)
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right x (Nat.le_of_lt h1))
              (Nat.mul_lt_mul_of_pos_left hxy hy_pos)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hge
        rw [hev_step, hwave_step]
        have ha : (3 * b ^ k) ^ m1 ≤ (a ^ k) ^ m1 := hpow_le_ge _ _ m1 hge
        rw [← Nat.pow_mul a k m1] at ha
        have h1 : (3 * b ^ k) ^ m1 * (2 * (3 ^ blk.r - 2 ^ blk.r) * b ^ (k * blk.r)) ≤
            a ^ (k * m1) * evalHomNat (blockPolyQSemi k blk.r) (k * blk.r) a b :=
          Nat.mul_le_mul ha (hbl.1 hge)
        have h2 : 2 ^ m2 * b ^ (k * blk.r) * (2 * waveSum rest * b ^ (k * m1)) ≤
            2 ^ m2 * b ^ (k * blk.r) * evalHomNat (polyQAuxSemi k rest) (k * m1) a b :=
          Nat.mul_le_mul_left _ (ih.1 hge)
        omega
      · intro hlt hS2
        rw [hev_step, hwave_step]
        have ha : (3 * b ^ k) ^ m1 ≤ (a ^ k) ^ m1 := hpow_le_ge _ _ m1 (Nat.le_of_lt hlt)
        rw [← Nat.pow_mul a k m1] at ha
        have h2 : 2 ^ m2 * b ^ (k * blk.r) * (2 * waveSum rest * b ^ (k * m1)) ≤
            2 ^ m2 * b ^ (k * blk.r) * evalHomNat (polyQAuxSemi k rest) (k * m1) a b :=
          Nat.mul_le_mul_left _ (ih.1 (Nat.le_of_lt hlt))
        cases rest with
        | nil =>
          have hbr2 : 2 ≤ blk.r := by
            have : sumR [blk] = blk.r + 0 := rfl
            omega
          have hstrict := hbl.2.1 hlt hbr2
          have hm1 : m1 = 0 := rfl
          have hw_nil : waveSum [] = 0 := rfl
          have hev_nil : evalHomNat (polyQAuxSemi k []) 0 a b = 0 := by
            simp [polyQAuxSemi, evalHomNat, evalHomNatAux, polyCoeff_nil]
          simp only [hm1, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, hw_nil, hev_nil, Nat.mul_zero]
          omega
        | cons b1 rest' =>
          have hb1 := hrest b1 (List.mem_cons_self _ _)
          have hm1_pos : 1 ≤ m1 := by
            dsimp only [m1]
            change 1 ≤ b1.r + sumR rest'
            omega
          have ha_lt : (3 * b ^ k) ^ m1 < a ^ (k * m1) := by
            rw [Nat.pow_mul a k m1]
            exact hpow_lt_gt _ _ m1 hm1_pos hlt
          have h2lt3 : 2 ^ blk.r < 3 ^ blk.r := hpow_lt_gt 2 3 blk.r hblk.1 (by decide)
          have hw_pos : 0 < 2 * (3 ^ blk.r - 2 ^ blk.r) * b ^ (k * blk.r) :=
            Nat.mul_pos (by omega) (Nat.pow_pos hb)
          have h1_lt : (3 * b ^ k) ^ m1 * (2 * (3 ^ blk.r - 2 ^ blk.r) * b ^ (k * blk.r)) <
              a ^ (k * m1) * evalHomNat (blockPolyQSemi k blk.r) (k * blk.r) a b :=
            Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha_lt hw_pos)
              (Nat.mul_le_mul_left _ (hbl.1 (Nat.le_of_lt hlt)))
          omega
      · intro hle
        rw [hev_step, hwave_step]
        have ha : (a ^ k) ^ m1 ≤ (3 * b ^ k) ^ m1 := hpow_le_ge _ _ m1 hle
        rw [← Nat.pow_mul a k m1] at ha
        have h1 : a ^ (k * m1) * evalHomNat (blockPolyQSemi k blk.r) (k * blk.r) a b ≤
            (3 * b ^ k) ^ m1 * (2 * (3 ^ blk.r - 2 ^ blk.r) * b ^ (k * blk.r)) :=
          Nat.mul_le_mul ha (hbl.2.2.1 hle)
        have h2 : 2 ^ m2 * b ^ (k * blk.r) * evalHomNat (polyQAuxSemi k rest) (k * m1) a b ≤
            2 ^ m2 * b ^ (k * blk.r) * (2 * waveSum rest * b ^ (k * m1)) :=
          Nat.mul_le_mul_left _ (ih.2.2.1 hle)
        omega
      · intro hlt hS2
        rw [hev_step, hwave_step]
        have ha : (a ^ k) ^ m1 ≤ (3 * b ^ k) ^ m1 := hpow_le_ge _ _ m1 (Nat.le_of_lt hlt)
        rw [← Nat.pow_mul a k m1] at ha
        have h2 : 2 ^ m2 * b ^ (k * blk.r) * evalHomNat (polyQAuxSemi k rest) (k * m1) a b ≤
            2 ^ m2 * b ^ (k * blk.r) * (2 * waveSum rest * b ^ (k * m1)) :=
          Nat.mul_le_mul_left _ (ih.2.2.1 (Nat.le_of_lt hlt))
        cases rest with
        | nil =>
          have hbr2 : 2 ≤ blk.r := by
            have : sumR [blk] = blk.r + 0 := rfl
            omega
          have hstrict := hbl.2.2.2 hlt hbr2
          have hm1 : m1 = 0 := rfl
          have hw_nil : waveSum [] = 0 := rfl
          have hev_nil : evalHomNat (polyQAuxSemi k []) 0 a b = 0 := by
            simp [polyQAuxSemi, evalHomNat, evalHomNatAux, polyCoeff_nil]
          simp only [hm1, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, hw_nil, hev_nil, Nat.mul_zero]
          omega
        | cons b1 rest' =>
          have hb1 := hrest b1 (List.mem_cons_self _ _)
          have hm1_pos : 1 ≤ m1 := by
            dsimp only [m1]
            change 1 ≤ b1.r + sumR rest'
            omega
          have ha_lt : a ^ (k * m1) < (3 * b ^ k) ^ m1 := by
            rw [Nat.pow_mul a k m1]
            exact hpow_lt_gt _ _ m1 hm1_pos hlt
          have h2lt3 : 2 ^ blk.r < 3 ^ blk.r := hpow_lt_gt 2 3 blk.r hblk.1 (by decide)
          have hw_pos : 0 < 2 * (3 ^ blk.r - 2 ^ blk.r) * b ^ (k * blk.r) :=
            Nat.mul_pos (by omega) (Nat.pow_pos hb)
          have h1_lt : a ^ (k * m1) * evalHomNat (blockPolyQSemi k blk.r) (k * blk.r) a b <
              (3 * b ^ k) ^ m1 * (2 * (3 ^ blk.r - 2 ^ blk.r) * b ^ (k * blk.r)) :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (hbl.2.2.1 (Nat.le_of_lt hlt)))
              (Nat.mul_lt_mul_of_pos_right ha_lt hw_pos)
          omega

private theorem bernoulli_step_nat (d : Nat) :
    ∀ N p : Nat, 1 ≤ p → 2 * d * N ≤ p → (p + d) ^ N * p ≤ (p + 2 * d * N) * p ^ N
  | 0, p, _, _ => by simp
  | N + 1, p, hp, hbound => by
      have hbound' : 2 * d * N ≤ p := by
        have : 2 * d * N ≤ 2 * d * (N + 1) := Nat.mul_le_mul_left _ (Nat.le_succ N)
        omega
      have ih := bernoulli_step_nat d N p hp hbound'
      rw [Nat.pow_succ (p + d) N, Nat.mul_comm ((p + d) ^ N) (p + d),
          Nat.mul_assoc (p + d) ((p + d) ^ N) p]
      have h1 : (p + d) * ((p + d) ^ N * p) ≤ (p + d) * ((p + 2 * d * N) * p ^ N) :=
        Nat.mul_le_mul_left (p + d) ih
      have h2 : (p + d) * (p + 2 * d * N) ≤ (p + 2 * d * (N + 1)) * p := by
        have hdp : 2 * d * d * N ≤ d * p := by
          have := Nat.mul_le_mul_left d hbound'
          have hcomm : 2 * d * d * N = d * (2 * d * N) := by ac_rfl
          rw [hcomm]
          exact this
        have hexp1 : (p + d) * (p + 2 * d * N) = p * p + (2 * d * N + d) * p + 2 * d * d * N := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
          have ha : d * (2 * d * N) = 2 * d * d * N := by ac_rfl
          have hb : p * (2 * d * N) + d * p = (2 * d * N + d) * p := by
            rw [Nat.add_mul]; ac_rfl
          omega
        have hexp2 : (p + 2 * d * (N + 1)) * p = p * p + (2 * d * N + 2 * d) * p := by
          rw [Nat.add_mul, Nat.mul_add (2 * d) N 1, Nat.mul_one, Nat.add_mul]
        rw [hexp1, hexp2]
        have hdp2 : (2 * d * N + d) * p + d * p = (2 * d * N + 2 * d) * p := by
          rw [← Nat.add_mul]
          congr 1
          omega
        omega
      have h3 : (p + d) * ((p + 2 * d * N) * p ^ N) ≤ (p + 2 * d * (N + 1)) * p ^ (N + 1) := by
        rw [Nat.pow_succ p N]
        calc (p + d) * ((p + 2 * d * N) * p ^ N)
            = ((p + d) * (p + 2 * d * N)) * p ^ N := by ac_rfl
          _ ≤ ((p + 2 * d * (N + 1)) * p) * p ^ N := Nat.mul_le_mul_right (p ^ N) h2
          _ = (p + 2 * d * (N + 1)) * (p ^ N * p) := by ac_rfl
      exact Nat.le_trans h1 h3

private theorem exists_pow_root_bracket (S M : Nat) (hS : 1 ≤ S) (hM : 1 ≤ M) :
    ∃ p : Nat, 1 ≤ p ∧ p ^ S ≤ M ∧ M < (p + 1) ^ S := by
  have hM_lt : M < (M + 1) ^ S := by
    have h1 : M + 1 ≤ (M + 1) ^ S := by
      have hpow1 : (M + 1) ^ 1 ≤ (M + 1) ^ S := Nat.pow_le_pow_right (by omega) hS
      simpa using hpow1
    omega
  have aux : ∀ r : Nat, M < (r + 1) ^ S → ∃ p : Nat, p ≤ r ∧ p ^ S ≤ M ∧ M < (p + 1) ^ S := by
    intro r
    induction r with
    | zero =>
      intro hr
      refine ⟨0, Nat.le_refl 0, ?_, hr⟩
      have hS' : S = (S - 1) + 1 := by omega
      rw [hS', Nat.pow_succ]; simp
    | succ r' ih =>
      intro hr
      by_cases hle : (r' + 1) ^ S ≤ M
      · exact ⟨r' + 1, Nat.le_refl _, hle, hr⟩
      · obtain ⟨p, hpr, hp1, hp2⟩ := ih (by omega)
        exact ⟨p, Nat.le_trans hpr (Nat.le_succ r'), hp1, hp2⟩
  obtain ⟨p, _, hp1, hp2⟩ := aux M hM_lt
  have hp_pos : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with h0 | hp_pos
    · subst h0
      simp only [Nat.zero_add, Nat.one_pow] at hp2
      omega
    · exact hp_pos
  exact ⟨p, hp_pos, hp1, hp2⟩

private theorem exists_sandwich_3n1 {k S : Nat} (hk : 1 ≤ k) (hS : 2 ≤ S) (hlt : 3 ^ S < 2 ^ k) :
    ∃ a b : Nat, 1 ≤ b ∧ a ^ S ≤ 2 * b ^ S ∧ 3 * b ^ k < a ^ k := by
  let q₀ := 4 * S * k * 3 ^ S + 1
  have hq₀_pos : 1 ≤ q₀ := by dsimp only [q₀]; omega
  have h2q₀_pos : 1 ≤ 2 * q₀ ^ S := by have := Nat.pow_pos hq₀_pos (n := S); omega
  obtain ⟨p₀, hp₀_pos, hp₀_le, hp₀_gt⟩ := exists_pow_root_bracket S (2 * q₀ ^ S) (by omega) h2q₀_pos
  have hq₀_le_p₀ : q₀ ≤ p₀ := by
    rcases Nat.lt_or_ge p₀ q₀ with hlt_pq | hle_pq
    · have h1 : p₀ + 1 ≤ q₀ := hlt_pq
      have h2 : (p₀ + 1) ^ S ≤ q₀ ^ S := Nat.pow_le_pow_left h1 S
      have h3 : q₀ ^ S ≤ 2 * q₀ ^ S := by omega
      omega
    · exact hle_pq
  have h4Sk_le_p₀ : 4 * S * k ≤ p₀ := by
    have h3S_pos : 1 ≤ 3 ^ S := Nat.pow_pos (by decide)
    have h1 : 4 * S * k ≤ 4 * S * k * 3 ^ S := Nat.le_mul_of_pos_right _ h3S_pos
    dsimp only [q₀] at hq₀_le_p₀
    omega
  have h2S_le_p₀ : 2 * 1 * S ≤ p₀ := by
    have h1 : 2 * S ≤ 4 * S * k := by
      calc 2 * S = 2 * S * 1 := by simp
        _ ≤ 2 * S * k := Nat.mul_le_mul_left (2 * S) hk
        _ ≤ 4 * S * k := Nat.mul_le_mul_right k (by omega)
    omega
  have hb1 : 2 * q₀ ^ S * p₀ < (p₀ + 2 * S) * p₀ ^ S := by
    have hmul := Nat.mul_lt_mul_of_pos_right hp₀_gt hp₀_pos
    have hbern := bernoulli_step_nat 1 S p₀ hp₀_pos h2S_le_p₀
    simp only [Nat.mul_one] at hbern
    exact Nat.lt_of_lt_of_le hmul hbern
  have hpowk : (2 * q₀ ^ S * p₀) ^ k < ((p₀ + 2 * S) * p₀ ^ S) ^ k :=
    nat_pow_lt_pow_left hb1 k hk
  have h2d_bound : 2 * (2 * S) * k ≤ p₀ := by
    rw [show 2 * (2 * S) = 4 * S by omega]
    exact h4Sk_le_p₀
  have hbern_k := bernoulli_step_nat (2 * S) k p₀ hp₀_pos h2d_bound
  have hrhs_bound : ((p₀ + 2 * S) * p₀ ^ S) ^ k * p₀ ≤
      (p₀ + 4 * S * k) * p₀ ^ k * (p₀ ^ k) ^ S := by
    rw [Nat.mul_pow, ← Nat.pow_mul p₀ S k, Nat.mul_comm S k, Nat.pow_mul p₀ k S]
    have hrearr : (p₀ + 2 * S) ^ k * (p₀ ^ k) ^ S * p₀ = ((p₀ + 2 * S) ^ k * p₀) * (p₀ ^ k) ^ S := by ac_rfl
    rw [hrearr]
    have hmul := Nat.mul_le_mul_right ((p₀ ^ k) ^ S) hbern_k
    have h4eq : 2 * (2 * S) * k = 4 * S * k := by ac_rfl
    rw [h4eq] at hmul
    exact hmul
  have hlhs_bound : 2 ^ k * (q₀ ^ k) ^ S * p₀ ^ k * p₀ = (2 * q₀ ^ S * p₀) ^ k * p₀ := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul q₀ S k, Nat.mul_comm S k, Nat.pow_mul q₀ k S]
  have hmain : (3 ^ S + 1) * (q₀ ^ k) ^ S * p₀ ^ k * p₀ <
      (p₀ + 4 * S * k) * p₀ ^ k * (p₀ ^ k) ^ S := by
    have hstep1 : (3 ^ S + 1) * ((q₀ ^ k) ^ S * p₀ ^ k * p₀) ≤
        2 ^ k * ((q₀ ^ k) ^ S * p₀ ^ k * p₀) :=
      Nat.mul_le_mul_right _ hlt
    have hstep2 : (2 * q₀ ^ S * p₀) ^ k * p₀ < ((p₀ + 2 * S) * p₀ ^ S) ^ k * p₀ :=
      Nat.mul_lt_mul_of_pos_right hpowk hp₀_pos
    calc (3 ^ S + 1) * (q₀ ^ k) ^ S * p₀ ^ k * p₀
        = (3 ^ S + 1) * ((q₀ ^ k) ^ S * p₀ ^ k * p₀) := by ac_rfl
      _ ≤ 2 ^ k * ((q₀ ^ k) ^ S * p₀ ^ k * p₀) := hstep1
      _ = (2 * q₀ ^ S * p₀) ^ k * p₀ := by rw [← hlhs_bound]; ac_rfl
      _ < ((p₀ + 2 * S) * p₀ ^ S) ^ k * p₀ := hstep2
      _ ≤ (p₀ + 4 * S * k) * p₀ ^ k * (p₀ ^ k) ^ S := hrhs_bound
  refine ⟨p₀, q₀, hq₀_pos, hp₀_le, ?_⟩
  rcases Nat.lt_or_ge (3 * q₀ ^ k) (p₀ ^ k) with hlt_pk | hle_pk
  · exact hlt_pk
  · have hpk_le : p₀ ^ k ≤ 3 * q₀ ^ k := hle_pk
    have hpks_le : (p₀ ^ k) ^ S ≤ (3 * q₀ ^ k) ^ S := Nat.pow_le_pow_left hpk_le S
    rw [Nat.mul_pow 3 (q₀ ^ k) S] at hpks_le
    have hupper : (p₀ + 4 * S * k) * p₀ ^ k * (p₀ ^ k) ^ S ≤
        (p₀ + 4 * S * k) * 3 ^ S * (q₀ ^ k) ^ S * p₀ ^ k := by
      have hm := Nat.mul_le_mul_left ((p₀ + 4 * S * k) * p₀ ^ k) hpks_le
      calc (p₀ + 4 * S * k) * p₀ ^ k * (p₀ ^ k) ^ S
          ≤ (p₀ + 4 * S * k) * p₀ ^ k * (3 ^ S * (q₀ ^ k) ^ S) := hm
        _ = (p₀ + 4 * S * k) * 3 ^ S * (q₀ ^ k) ^ S * p₀ ^ k := by ac_rfl
    have hlt_both : (3 ^ S + 1) * p₀ * ((q₀ ^ k) ^ S * p₀ ^ k) <
        ((p₀ + 4 * S * k) * 3 ^ S) * ((q₀ ^ k) ^ S * p₀ ^ k) := by
      have hlt' := Nat.lt_of_lt_of_le hmain hupper
      calc (3 ^ S + 1) * p₀ * ((q₀ ^ k) ^ S * p₀ ^ k)
          = (3 ^ S + 1) * (q₀ ^ k) ^ S * p₀ ^ k * p₀ := by ac_rfl
        _ < (p₀ + 4 * S * k) * 3 ^ S * (q₀ ^ k) ^ S * p₀ ^ k := hlt'
        _ = ((p₀ + 4 * S * k) * 3 ^ S) * ((q₀ ^ k) ^ S * p₀ ^ k) := by ac_rfl
    have hcancel := Nat.lt_of_mul_lt_mul_right hlt_both
    have hexp1 : (3 ^ S + 1) * p₀ = 3 ^ S * p₀ + p₀ := by rw [Nat.add_mul, Nat.one_mul]
    have hexp2 : (p₀ + 4 * S * k) * 3 ^ S = 3 ^ S * p₀ + 4 * S * k * 3 ^ S := by
      rw [Nat.add_mul]; ac_rfl
    rw [hexp1, hexp2] at hcancel
    dsimp only [q₀] at hq₀_le_p₀
    omega

private theorem exists_sandwich_3nm1 {k S : Nat} (_hk : 1 ≤ k) (hS : 2 ≤ S) (hlt : 2 ^ k < 3 ^ S) :
    ∃ a b : Nat, 1 ≤ b ∧ 2 * b ^ S ≤ a ^ S ∧ a ^ k < 3 * b ^ k := by
  let q₀ := 4 * S * k * 2 ^ k + 1
  have hq₀_pos : 1 ≤ q₀ := by dsimp only [q₀]; omega
  have h2q₀_pos : 1 ≤ 2 * q₀ ^ S := by have := Nat.pow_pos hq₀_pos (n := S); omega
  obtain ⟨p₀, hp₀_pos, hp₀_le, hp₀_gt⟩ := exists_pow_root_bracket S (2 * q₀ ^ S) (by omega) h2q₀_pos
  let a₀ := p₀ + 1
  have hq₀_le_p₀ : q₀ ≤ p₀ := by
    rcases Nat.lt_or_ge p₀ q₀ with hlt_pq | hle_pq
    · have h1 : p₀ + 1 ≤ q₀ := hlt_pq
      have h2 : (p₀ + 1) ^ S ≤ q₀ ^ S := Nat.pow_le_pow_left h1 S
      have h3 : q₀ ^ S ≤ 2 * q₀ ^ S := by omega
      omega
    · exact hle_pq
  have h4Sk_le_p₀ : 4 * S * k ≤ p₀ := by
    have h2k_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
    have h1 : 4 * S * k ≤ 4 * S * k * 2 ^ k := Nat.le_mul_of_pos_right _ h2k_pos
    dsimp only [q₀] at hq₀_le_p₀
    omega
  have h2k_le_p₀ : 2 * 1 * k ≤ p₀ := by
    have h1 : 2 * k ≤ 4 * S * k := Nat.mul_le_mul_right k (by omega)
    omega
  have hbern_k := bernoulli_step_nat 1 k p₀ hp₀_pos h2k_le_p₀
  simp only [Nat.mul_one] at hbern_k
  have haS_step : (a₀ ^ k * p₀) ^ S ≤ ((p₀ + 2 * k) * p₀ ^ k) ^ S :=
    Nat.pow_le_pow_left hbern_k S
  have h2d_bound : 2 * (2 * k) * S ≤ p₀ := by
    calc 2 * (2 * k) * S = 4 * S * k := by rw [show 2 * (2 * k) = 4 * k by omega]; ac_rfl
      _ ≤ p₀ := h4Sk_le_p₀
  have hbern_S := bernoulli_step_nat (2 * k) S p₀ hp₀_pos h2d_bound
  have hS_pow_le : (p₀ ^ S) ^ k ≤ (2 * q₀ ^ S) ^ k := Nat.pow_le_pow_left hp₀_le k
  have hrhs_bound : ((p₀ + 2 * k) * p₀ ^ k) ^ S * p₀ ≤
      (p₀ + 4 * k * S) * 2 ^ k * (q₀ ^ k) ^ S * p₀ ^ S := by
    rw [Nat.mul_pow, ← Nat.pow_mul p₀ k S, Nat.mul_comm k S, Nat.pow_mul p₀ S k]
    have hrearr : (p₀ + 2 * k) ^ S * (p₀ ^ S) ^ k * p₀ = ((p₀ + 2 * k) ^ S * p₀) * (p₀ ^ S) ^ k := by ac_rfl
    rw [hrearr]
    have h1 : ((p₀ + 2 * k) ^ S * p₀) * (p₀ ^ S) ^ k ≤ ((p₀ + 2 * (2 * k) * S) * p₀ ^ S) * (2 * q₀ ^ S) ^ k :=
      Nat.mul_le_mul hbern_S hS_pow_le
    rw [Nat.mul_pow 2 (q₀ ^ S) k, ← Nat.pow_mul q₀ S k, Nat.mul_comm S k, Nat.pow_mul q₀ k S] at h1
    have h4eq : 2 * (2 * k) * S = 4 * k * S := by ac_rfl
    rw [h4eq] at h1
    calc (p₀ + 2 * k) ^ S * p₀ * (p₀ ^ S) ^ k
        ≤ (p₀ + 4 * k * S) * p₀ ^ S * (2 ^ k * (q₀ ^ k) ^ S) := h1
      _ = (p₀ + 4 * k * S) * 2 ^ k * (q₀ ^ k) ^ S * p₀ ^ S := by ac_rfl
  have hlhs_eq : (a₀ ^ k) ^ S * p₀ ^ S * p₀ = (a₀ ^ k * p₀) ^ S * p₀ := by
    rw [Nat.mul_pow]
  have hmain : (a₀ ^ k) ^ S * p₀ ^ S * p₀ ≤ (p₀ + 4 * k * S) * 2 ^ k * (q₀ ^ k) ^ S * p₀ ^ S := by
    have h1 := Nat.mul_le_mul_right p₀ haS_step
    rw [hlhs_eq]
    exact Nat.le_trans h1 hrhs_bound
  refine ⟨a₀, q₀, hq₀_pos, Nat.le_of_lt hp₀_gt, ?_⟩
  rcases Nat.lt_or_ge (a₀ ^ k) (3 * q₀ ^ k) with hlt_ak | hle_ak
  · exact hlt_ak
  · have h3q_le : 3 * q₀ ^ k ≤ a₀ ^ k := hle_ak
    have h3qs_le : 3 ^ S * (q₀ ^ k) ^ S ≤ (a₀ ^ k) ^ S := by
      rw [← Nat.mul_pow 3 (q₀ ^ k) S]
      exact Nat.pow_le_pow_left h3q_le S
    have h2k1_le : 2 ^ k + 1 ≤ 3 ^ S := hlt
    have hlower : (2 ^ k + 1) * p₀ * ((q₀ ^ k) ^ S * p₀ ^ S) ≤ (a₀ ^ k) ^ S * p₀ ^ S * p₀ := by
      have h1 : (2 ^ k + 1) * (q₀ ^ k) ^ S ≤ 3 ^ S * (q₀ ^ k) ^ S := Nat.mul_le_mul_right _ h2k1_le
      have h2 : (2 ^ k + 1) * (q₀ ^ k) ^ S ≤ (a₀ ^ k) ^ S := Nat.le_trans h1 h3qs_le
      have h3 := Nat.mul_le_mul_right (p₀ ^ S * p₀) h2
      calc (2 ^ k + 1) * p₀ * ((q₀ ^ k) ^ S * p₀ ^ S)
          = (2 ^ k + 1) * (q₀ ^ k) ^ S * (p₀ ^ S * p₀) := by ac_rfl
        _ ≤ (a₀ ^ k) ^ S * (p₀ ^ S * p₀) := h3
        _ = (a₀ ^ k) ^ S * p₀ ^ S * p₀ := by ac_rfl
    have hcomb : (2 ^ k + 1) * p₀ * ((q₀ ^ k) ^ S * p₀ ^ S) ≤
        ((p₀ + 4 * k * S) * 2 ^ k) * ((q₀ ^ k) ^ S * p₀ ^ S) := by
      have h4 := Nat.le_trans hlower hmain
      calc (2 ^ k + 1) * p₀ * ((q₀ ^ k) ^ S * p₀ ^ S)
          ≤ (p₀ + 4 * k * S) * 2 ^ k * (q₀ ^ k) ^ S * p₀ ^ S := h4
        _ = ((p₀ + 4 * k * S) * 2 ^ k) * ((q₀ ^ k) ^ S * p₀ ^ S) := by ac_rfl
    have hpos_cancel : 0 < (q₀ ^ k) ^ S * p₀ ^ S :=
      Nat.mul_pos (Nat.pow_pos (Nat.pow_pos hq₀_pos)) (Nat.pow_pos hp₀_pos)
    have hcancel : (2 ^ k + 1) * p₀ ≤ (p₀ + 4 * k * S) * 2 ^ k := by
      rcases Nat.lt_or_ge ((p₀ + 4 * k * S) * 2 ^ k) ((2 ^ k + 1) * p₀) with hlt_bad | hle_ok
      · have hbad := Nat.mul_lt_mul_of_pos_right hlt_bad hpos_cancel
        omega
      · exact hle_ok
    have hexp1 : (2 ^ k + 1) * p₀ = 2 ^ k * p₀ + p₀ := by rw [Nat.add_mul, Nat.one_mul]
    have hexp2 : (p₀ + 4 * k * S) * 2 ^ k = 2 ^ k * p₀ + 4 * S * k * 2 ^ k := by
      rw [Nat.add_mul]; ac_rfl
    rw [hexp1, hexp2] at hcancel
    dsimp only [q₀] at hq₀_le_p₀
    omega

private theorem pow_le_cancel {x y S : Nat} (hS : 1 ≤ S) (h : x ^ S ≤ y ^ S) : x ≤ y := by
  rcases Nat.lt_or_ge y x with hlt | hle
  · have hpow : y ^ S < x ^ S := by
      clear h
      induction S with
      | zero => omega
      | succ s ih =>
        cases s with
        | zero => simpa using hlt
        | succ s' =>
          have ih' := ih (by omega)
          rw [Nat.pow_succ y (s' + 1), Nat.pow_succ x (s' + 1)]
          have hxpos : 0 < x ^ (s' + 1) := Nat.pow_pos (by omega)
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right y (Nat.le_of_lt ih'))
            (Nat.mul_lt_mul_of_pos_left hlt hxpos)
    omega
  · exact hle

private theorem sumR_le_sumRE : ∀ bs : List Block, sumR bs ≤ sumRE bs
  | [] => Nat.le_refl 0
  | b :: bs => by
      have ih := sumR_le_sumRE bs
      simp only [sumR, sumRE]
      omega

/-- **Theorem B1.4**: Pure-`Nat` real-embedding sign rigidity separating `S = 1` equality from
    `2 ≤ S` strict `>` (`3n+1`) vs `<` (`3n-1`). -/
theorem real_embedding_eval_rigidity_3n1_vs_3nm1
    (b0 : Block) (rest : List Block)
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) :
    let bs := b0 :: rest
    let k := sumRE bs
    let S := sumR bs
    let hS : 1 ≤ S := sumR_pos_of_mem hall
    let R_bs := (polyDivRemXPowSubZ S hS 2 (polyQZ bs)).2
    (S = 1 → 3 ^ S < 2 ^ k ∧ R_bs = [2] ∧ waveSum bs = 1) ∧
    (2 ≤ S → 3 ^ S < 2 ^ k →
      (∀ a b : Nat, 1 ≤ b → 2 * b ^ S ≤ a ^ S →
        2 * waveSum bs * b ^ (S - 1) < evalHomNat R_bs (S - 1) a b) ∧
      (∃ a b : Nat, 1 ≤ b ∧ a ^ S ≤ 2 * b ^ S ∧
        2 * waveSum bs * b ^ (S - 1) < evalHomNat R_bs (S - 1) a b)) ∧
    (2 ≤ S → 2 ^ k < 3 ^ S →
      (∀ a b : Nat, 1 ≤ b → a ^ S ≤ 2 * b ^ S →
        evalHomNat R_bs (S - 1) a b < 2 * waveSum bs * b ^ (S - 1)) ∧
      (∃ a b : Nat, 1 ≤ b ∧ 2 * b ^ S ≤ a ^ S ∧
        evalHomNat R_bs (S - 1) a b < 2 * waveSum bs * b ^ (S - 1))) := by
  intro bs k S hS R_bs
  have hb0 := hall b0 (List.mem_cons_self _ _)
  have hk_pos : 1 ≤ k := sumRE_pos_of_mem hall
  have hS_le_k : S ≤ k := sumR_le_sumRE bs
  have hR_semi : R_bs = (polyDivRemXPowSubZ S hS 2 (polyQAuxSemi k bs)).2 :=
    divRem_polyQAuxZ_eq_semi k S hS bs
  have hR_len : R_bs.length ≤ S := (polyDivRemXPowSubZ_spec S hS 2 (polyQZ bs)).2.1
  let D_semi := k * S
  have hSD : S ≤ D_semi := Nat.le_mul_of_pos_left S hk_pos
  have hsemi_nn : AllNonnegZ (polyQAuxSemi k bs) := allNonnegZ_polyQAuxSemi k bs
  have hsemi_len : (polyQAuxSemi k bs).length ≤ D_semi + 1 := polyQAuxSemi_length_le k bs
  have hR_lift : ∀ a b : Nat, evalHomNat R_bs D_semi a b =
      b ^ (D_semi - (S - 1)) * evalHomNat R_bs (S - 1) a b := by
    intro a b
    exact evalHomNat_lift (d := S - 1) (D := D_semi) (by omega) (by omega) a b
  refine ⟨?_, ?_, ?_⟩
  · intro hS1
    have hrest_nil : rest = [] := by
      cases rest with
      | nil => rfl
      | cons b1 rest' =>
        have hb1 := hall b1 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
        have hsum : S = b0.r + (b1.r + sumR rest') := rfl
        omega
    subst hrest_nil
    have hbr1 : b0.r = 1 := by
      have hsum : S = b0.r + 0 := rfl
      omega
    have hk2 : 2 ≤ k := by
      have hsum : k = (b0.r + b0.e) + 0 := rfl
      omega
    have hpow : 3 ^ S < 2 ^ k := by
      rw [hS1, Nat.pow_one]
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
      omega
    have hw1 : waveSum [b0] = 1 := by
      simp [waveSum, sumR, hbr1]
    have hQ1 : polyQZ [b0] = [0, 1] := by
      have hS_one : sumR [b0] = 1 := by simp [sumR, hbr1]
      dsimp only [polyQZ]
      rw [hS_one]
      simp only [polyQAuxZ, sumR, Nat.mul_zero]
      rw [hbr1]
      simp only [blockPolyQZ, polyMulZ_zero_right, polyAddZ_zero_right]
      have h0 : polyMonomialZ 0 (1 : Int) = [1] := rfl
      rw [h0, polyMulZ_one_left, polyTrim_polyMonomialZ]
      decide
    have hR2 : R_bs = [2] := by
      dsimp only [R_bs, bs]
      rw [hQ1]
      have hlen_gt : ¬ ([0, 1] : IntPoly).length ≤ S := by simp [hS1]
      unfold polyDivRemXPowSubZ
      rw [dif_neg hlen_gt]
      dsimp only
      have htake : ([0, 1] : IntPoly).take S = [0] := by simp [hS1]
      have hdrop : ([0, 1] : IntPoly).drop S = [1] := by simp [hS1]
      have hnext : polyAddZ (([0, 1] : IntPoly).take S) (polyScaleZ 2 (([0, 1] : IntPoly).drop S)) = [2] := by
        rw [htake, hdrop]; decide
      rw [hnext]
      unfold polyDivRemXPowSubZ
      rw [dif_pos (by simp [hS1])]
      rfl
    exact ⟨hpow, hR2, hw1⟩
  · intro hS2 hlt
    obtain ⟨p₀, q₀, hq₀_pos, hp₀_le, hp₀_k⟩ := exists_sandwich_3n1 hk_pos hS2 hlt
    have hsand_eval : 2 * waveSum bs * q₀ ^ (S - 1) < evalHomNat R_bs (S - 1) p₀ q₀ := by
      have hsemi := (polyQAuxSemi_eval_bounds k p₀ q₀ hq₀_pos bs hall).2.1 hp₀_k hS2
      have hmono := (evalHomNat_divRem_mono (a := p₀) (b := q₀) hS hSD hsemi_nn hsemi_len).1 hp₀_le
      rw [← hR_semi] at hmono
      rw [hR_lift p₀ q₀] at hmono
      have hq_split : q₀ ^ D_semi = q₀ ^ (D_semi - (S - 1)) * q₀ ^ (S - 1) := by
        rw [← Nat.pow_add, show D_semi - (S - 1) + (S - 1) = D_semi by omega]
      have hlt_lifted : q₀ ^ (D_semi - (S - 1)) * (2 * waveSum bs * q₀ ^ (S - 1)) <
          q₀ ^ (D_semi - (S - 1)) * evalHomNat R_bs (S - 1) p₀ q₀ := by
        calc q₀ ^ (D_semi - (S - 1)) * (2 * waveSum bs * q₀ ^ (S - 1))
            = 2 * waveSum bs * (q₀ ^ (D_semi - (S - 1)) * q₀ ^ (S - 1)) := by ac_rfl
          _ = 2 * waveSum bs * q₀ ^ D_semi := by rw [← hq_split]
          _ < evalHomNat (polyQAuxSemi k bs) D_semi p₀ q₀ := hsemi
          _ ≤ q₀ ^ (D_semi - (S - 1)) * evalHomNat R_bs (S - 1) p₀ q₀ := hmono
      exact Nat.lt_of_mul_lt_mul_left hlt_lifted
    refine ⟨?_, ⟨p₀, q₀, hq₀_pos, hp₀_le, hsand_eval⟩⟩
    intro a b hb hle
    have hpowS : (p₀ * b) ^ S ≤ (q₀ * a) ^ S := by
      rw [Nat.mul_pow, Nat.mul_pow]
      have h1 : p₀ ^ S * b ^ S ≤ 2 * q₀ ^ S * b ^ S := Nat.mul_le_mul_right (b ^ S) hp₀_le
      have h2 : 2 * q₀ ^ S * b ^ S ≤ q₀ ^ S * a ^ S := by
        have := Nat.mul_le_mul_left (q₀ ^ S) hle
        calc 2 * q₀ ^ S * b ^ S = q₀ ^ S * (2 * b ^ S) := by ac_rfl
          _ ≤ q₀ ^ S * a ^ S := this
      exact Nat.le_trans h1 h2
    have hcross : p₀ * b ≤ a * q₀ := by rw [Nat.mul_comm a q₀]; exact pow_le_cancel hS hpowS
    have hmono := evalHomNat_mono_ratio R_bs (S - 1) p₀ q₀ a b hcross
    have hq_pow_pos : 0 < q₀ ^ (S - 1) := Nat.pow_pos hq₀_pos
    have hlt_prod : 2 * waveSum bs * b ^ (S - 1) * q₀ ^ (S - 1) <
        evalHomNat R_bs (S - 1) a b * q₀ ^ (S - 1) := by
      have h1 : 2 * waveSum bs * q₀ ^ (S - 1) * b ^ (S - 1) <
          evalHomNat R_bs (S - 1) p₀ q₀ * b ^ (S - 1) :=
        Nat.mul_lt_mul_of_pos_right hsand_eval (Nat.pow_pos hb)
      calc 2 * waveSum bs * b ^ (S - 1) * q₀ ^ (S - 1)
          = 2 * waveSum bs * q₀ ^ (S - 1) * b ^ (S - 1) := by ac_rfl
        _ < evalHomNat R_bs (S - 1) p₀ q₀ * b ^ (S - 1) := h1
        _ ≤ evalHomNat R_bs (S - 1) a b * q₀ ^ (S - 1) := hmono
    exact Nat.lt_of_mul_lt_mul_right hlt_prod
  · intro hS2 hlt
    obtain ⟨p₀, q₀, hq₀_pos, hp₀_ge, hp₀_k⟩ := exists_sandwich_3nm1 hk_pos hS2 hlt
    have hsand_eval : evalHomNat R_bs (S - 1) p₀ q₀ < 2 * waveSum bs * q₀ ^ (S - 1) := by
      have hsemi := (polyQAuxSemi_eval_bounds k p₀ q₀ hq₀_pos bs hall).2.2.2 hp₀_k hS2
      have hmono := (evalHomNat_divRem_mono (a := p₀) (b := q₀) hS hSD hsemi_nn hsemi_len).2 hp₀_ge
      rw [← hR_semi] at hmono
      rw [hR_lift p₀ q₀] at hmono
      have hq_split : q₀ ^ D_semi = q₀ ^ (D_semi - (S - 1)) * q₀ ^ (S - 1) := by
        rw [← Nat.pow_add, show D_semi - (S - 1) + (S - 1) = D_semi by omega]
      have hlt_lifted : q₀ ^ (D_semi - (S - 1)) * evalHomNat R_bs (S - 1) p₀ q₀ <
          q₀ ^ (D_semi - (S - 1)) * (2 * waveSum bs * q₀ ^ (S - 1)) := by
        calc q₀ ^ (D_semi - (S - 1)) * evalHomNat R_bs (S - 1) p₀ q₀
            ≤ evalHomNat (polyQAuxSemi k bs) D_semi p₀ q₀ := hmono
          _ < 2 * waveSum bs * q₀ ^ D_semi := hsemi
          _ = 2 * waveSum bs * (q₀ ^ (D_semi - (S - 1)) * q₀ ^ (S - 1)) := by rw [hq_split]
          _ = q₀ ^ (D_semi - (S - 1)) * (2 * waveSum bs * q₀ ^ (S - 1)) := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_left hlt_lifted
    refine ⟨?_, ⟨p₀, q₀, hq₀_pos, hp₀_ge, hsand_eval⟩⟩
    intro a b hb hle
    have hpowS : (a * q₀) ^ S ≤ (b * p₀) ^ S := by
      rw [Nat.mul_pow, Nat.mul_pow]
      have h1 : a ^ S * q₀ ^ S ≤ 2 * b ^ S * q₀ ^ S := Nat.mul_le_mul_right (q₀ ^ S) hle
      have h2 : 2 * b ^ S * q₀ ^ S ≤ b ^ S * p₀ ^ S := by
        have := Nat.mul_le_mul_left (b ^ S) hp₀_ge
        calc 2 * b ^ S * q₀ ^ S = b ^ S * (2 * q₀ ^ S) := by ac_rfl
          _ ≤ b ^ S * p₀ ^ S := this
      exact Nat.le_trans h1 h2
    have hcross : a * q₀ ≤ p₀ * b := by rw [Nat.mul_comm p₀ b]; exact pow_le_cancel hS hpowS
    have hmono := evalHomNat_mono_ratio R_bs (S - 1) a b p₀ q₀ hcross
    have hlt_prod : evalHomNat R_bs (S - 1) a b * q₀ ^ (S - 1) <
        2 * waveSum bs * b ^ (S - 1) * q₀ ^ (S - 1) := by
      have h1 : evalHomNat R_bs (S - 1) p₀ q₀ * b ^ (S - 1) <
          2 * waveSum bs * q₀ ^ (S - 1) * b ^ (S - 1) :=
        Nat.mul_lt_mul_of_pos_right hsand_eval (Nat.pow_pos hb)
      calc evalHomNat R_bs (S - 1) a b * q₀ ^ (S - 1)
          ≤ evalHomNat R_bs (S - 1) p₀ q₀ * b ^ (S - 1) := hmono
        _ < 2 * waveSum bs * q₀ ^ (S - 1) * b ^ (S - 1) := h1
        _ = 2 * waveSum bs * b ^ (S - 1) * q₀ ^ (S - 1) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_right hlt_prod

/-! ## Part 6: Live Witnesses & No-Go #1 / #2 Separation (Theorem B1.5) -/

/-- **Theorem B1.5**: Live witnesses (`3n+1` `n=1`, `3n-1` `n=5` and `n=17`),
    explicit non-divisible block obstruction (`k=5, S=3, D=5, W=29`), and separation
    from Module 55 & Module 63 scalar `W = D * n` No-Go witnesses. -/
theorem s4_b1_live_witnesses_and_nogo_separation
    {A C₁ K d e : Nat}
    (hlog : Log23IrrationalityMeasure A C₁)
    (hK : 1 ≤ K) (hd : 1 ≤ d) (he : 1 ≤ e) (M : Nat) :
    let bs1 : List Block := [{ r := 1, e := 1, u := 1 }]
    let bs5 : List Block := [{ r := 2, e := 1, u := 1 }]
    let bs17 : List Block := [{ r := 4, e := 1, u := 1 }, { r := 3, e := 3, u := 5 }]
    let bsBad : List Block := [{ r := 1, e := 1, u := 1 }, { r := 2, e := 1, u := 1 }]
    (InIdeal2Z (polyXPowSubZ 2 3) (polyXPowSubZ 1 2) (polyQZ bs1) ∧
      polyAddZ (polyMulZ [2] (polyXPowSubZ 2 3)) (polyMulZ [-3, -2] (polyXPowSubZ 1 2)) =
        polyQZ bs1) ∧
    (iterTMinus 3 5 = 5 ∧ waveSum bs5 = 5 ∧
      InIdeal2Z (polyXPowSubZ 3 3) (polyXPowSubZ 2 2) (polyQZ bs5) ∧
      ∃ barA5 barB5 : IntPoly,
        polyAddZ (polyMulZ barA5 (polyXPowSubZ 3 3)) (polyMulZ barB5 (polyXPowSubZ 2 2)) = polyQZ bs5 ∧
        (∀ i : Nat, i < 2 → polyCoeff barA5 i < 0) ∧
        0 < polyCoeff barB5 0) ∧
    (iterTMinus 11 17 = 17 ∧ sumRE bs17 = 11 ∧ sumR bs17 = 7 ∧
      natAbsDiff (2 ^ 11) (3 ^ 7) = 139 ∧ waveSum bs17 = 139 * 17 ∧
      InIdeal2Z (polyXPowSubZ 11 3) (polyXPowSubZ 7 2) (polyQZ bs17) ∧
      ∃ barA17 barB17 : IntPoly,
        polyAddZ (polyMulZ barA17 (polyXPowSubZ 11 3)) (polyMulZ barB17 (polyXPowSubZ 7 2)) = polyQZ bs17 ∧
        (∀ i : Nat, i < 7 → polyCoeff barA17 i < 0) ∧
        0 < polyCoeff barB17 0) ∧
    (sumRE bsBad = 5 ∧ sumR bsBad = 3 ∧ 3 ^ 3 < 2 ^ 5 ∧ Nat.gcd 5 3 = 1 ∧
      1 < 2 ^ 5 - 3 ^ 3 ∧ waveSum bsBad = 29 ∧ ¬ (5 ∣ waveSum bsBad) ∧
      ¬ InIdeal2Z (polyXPowSubZ 5 3) (polyXPowSubZ 3 2) (polyQZ bsBad) ∧
      ¬ (∀ i : Nat, i < 3 → (5 : Int) ∣ polyCoeff
          (polyDivRemXPowSubZ 3 (by decide) 2
            (polyMulZ (powDiffQuotZ (polyMonomialZ 5 1) 3 3) (polyQZ bsBad))).2 i)) ∧
    (∃ k S m xmin : Nat,
      M ≤ xmin ∧ 9 ≤ xmin ∧ m = xmin ∧ m ≤ S ∧ 2 ≤ k ∧
      Nat.gcd k S = 1 ∧ 3 ^ S < 2 ^ k ∧
      2 ^ k * xmin ^ m < 3 ^ S * (xmin + 1) ^ m ∧
      2 ^ (9 * k) * (2 * xmin - 5) < 3 ^ (9 * S) * (2 * xmin + 6 * S - 5) ∧
      3 ^ S ≤ C₁ * k ^ A * (2 ^ k - 3 ^ S)) ∧
    (∃ k S m n D W : Nat,
      M ≤ n ∧ 27 ≤ n ∧ n % 4 = 3 ∧ n % 3 = 1 ∧
      m = S ∧ 1 ≤ m ∧ m ≤ S ∧ 2 ≤ k ∧ Nat.gcd k S = 1 ∧ 3 ^ S < 2 ^ k ∧
      D = 2 ^ k - 3 ^ S ∧ W = D * n ∧ W % 2 = 1 ∧ W % 3 ≠ 0 ∧
      2 ^ k * n ^ m < 3 ^ S * (n + 1) ^ m ∧
      2 ^ (9 * k) * (2 * n - 5) < 3 ^ (9 * S) * (2 * n + 6 * S - 5) ∧
      3 ^ S ≤ C₁ * k ^ A * D ∧
      n ^ 2 < D ∧ n ^ 5 < D ^ 2 ∧ n ^ 100 < D ^ 37 ∧
      3 ^ S - 2 ^ S ≤ W ∧ W ≤ 2 ^ (k - S) * (3 ^ S - 2 ^ S) ∧
      2 ^ (k * d) ≤ K ^ d * (6 * D) ^ (d + e)) := by
  intro bs1 bs5 bs17 bsBad
  have hwit1 : polyAddZ (polyMulZ [2] (polyXPowSubZ 2 3)) (polyMulZ [-3, -2] (polyXPowSubZ 1 2)) =
      polyQZ bs1 := by
    decide
  have h1 : InIdeal2Z (polyXPowSubZ 2 3) (polyXPowSubZ 1 2) (polyQZ bs1) ∧
      polyAddZ (polyMulZ [2] (polyXPowSubZ 2 3)) (polyMulZ [-3, -2] (polyXPowSubZ 1 2)) = polyQZ bs1 := by
    refine ⟨⟨[2], [-3, -2], ?_⟩, hwit1⟩
    rw [hwit1, polyTrim_polyQZ]
  have hall5 : ∀ b ∈ bs5, 1 ≤ b.r ∧ 1 ≤ b.e := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨by decide, by decide⟩
    · simp at hb'
  have hiff5 := ideal_membership_waveSum_iff { r := 2, e := 1, u := 1 } [] hall5 (by decide)
  have hdvd5 : natAbsDiff (2 ^ 3) (3 ^ 2) ∣ waveSum bs5 := by decide
  have hin5 : InIdeal2Z (polyXPowSubZ 3 3) (polyXPowSubZ 2 2) (polyQZ bs5) :=
    hiff5.1.mp hdvd5
  have h5_part : iterTMinus 3 5 = 5 ∧ waveSum bs5 = 5 ∧
      InIdeal2Z (polyXPowSubZ 3 3) (polyXPowSubZ 2 2) (polyQZ bs5) ∧
      ∃ barA5 barB5 : IntPoly,
        polyAddZ (polyMulZ barA5 (polyXPowSubZ 3 3)) (polyMulZ barB5 (polyXPowSubZ 2 2)) = polyQZ bs5 ∧
        (∀ i : Nat, i < 2 → polyCoeff barA5 i < 0) ∧
        0 < polyCoeff barB5 0 := by
    have hin5_copy := hin5
    obtain ⟨A5, B5, hAB5⟩ := hin5_copy
    rw [polyTrim_polyQZ] at hAB5
    have hrig5 := canonical_quotient_rigidity_3n1_vs_3nm1 { r := 2, e := 1, u := 1 } [] hall5 (by decide) hAB5
    have hlt5 : 2 ^ 3 < 3 ^ 2 := by decide
    have hsign5 := hrig5.2.2.2.2.2 hlt5
    refine ⟨TMinus_cycle_5, by decide, hin5, _, _, hrig5.2.1, hsign5.1, hsign5.2.1⟩
  have hall17 : ∀ b ∈ bs17, 1 ≤ b.r ∧ 1 ≤ b.e := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨by decide, by decide⟩
    · rcases List.mem_cons.mp hb' with rfl | hb''
      · exact ⟨by decide, by decide⟩
      · simp at hb''
  have hiff17 := ideal_membership_waveSum_iff
    { r := 4, e := 1, u := 1 } [{ r := 3, e := 3, u := 5 }] hall17 (by decide)
  have hdvd17 : natAbsDiff (2 ^ 11) (3 ^ 7) ∣ waveSum bs17 := by decide
  have hin17 : InIdeal2Z (polyXPowSubZ 11 3) (polyXPowSubZ 7 2) (polyQZ bs17) :=
    hiff17.1.mp hdvd17
  have h17_part : iterTMinus 11 17 = 17 ∧ sumRE bs17 = 11 ∧ sumR bs17 = 7 ∧
      natAbsDiff (2 ^ 11) (3 ^ 7) = 139 ∧ waveSum bs17 = 139 * 17 ∧
      InIdeal2Z (polyXPowSubZ 11 3) (polyXPowSubZ 7 2) (polyQZ bs17) ∧
      ∃ barA17 barB17 : IntPoly,
        polyAddZ (polyMulZ barA17 (polyXPowSubZ 11 3)) (polyMulZ barB17 (polyXPowSubZ 7 2)) = polyQZ bs17 ∧
        (∀ i : Nat, i < 7 → polyCoeff barA17 i < 0) ∧
        0 < polyCoeff barB17 0 := by
    have hin17_copy := hin17
    obtain ⟨A17, B17, hAB17⟩ := hin17_copy
    rw [polyTrim_polyQZ] at hAB17
    have hrig17 := canonical_quotient_rigidity_3n1_vs_3nm1
      { r := 4, e := 1, u := 1 } [{ r := 3, e := 3, u := 5 }] hall17 (by decide) hAB17
    have hlt17 : 2 ^ 11 < 3 ^ 7 := by decide
    have hsign17 := hrig17.2.2.2.2.2 hlt17
    refine ⟨TMinus_cycle_17, rfl, rfl, by decide, by decide, hin17, _, _, hrig17.2.1, hsign17.1, hsign17.2.1⟩
  have hallBad : ∀ b ∈ bsBad, 1 ≤ b.r ∧ 1 ≤ b.e := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨by decide, by decide⟩
    · rcases List.mem_cons.mp hb' with rfl | hb''
      · exact ⟨by decide, by decide⟩
      · simp at hb''
  have hiffBad := ideal_membership_waveSum_iff
    { r := 1, e := 1, u := 1 } [{ r := 2, e := 1, u := 1 }] hallBad (by decide)
  have hnotdvd : ¬ (5 ∣ waveSum bsBad) := by decide
  have hnotIdeal : ¬ InIdeal2Z (polyXPowSubZ 5 3) (polyXPowSubZ 3 2) (polyQZ bsBad) := by
    intro hin
    have h5eq : natAbsDiff (2 ^ 5) (3 ^ 3) = 5 := by decide
    have hdvd := hiffBad.1.mpr hin
    change natAbsDiff (2 ^ 5) (3 ^ 3) ∣ waveSum bsBad at hdvd
    rw [h5eq] at hdvd
    exact hnotdvd hdvd
  have hnotP : ¬ (∀ i : Nat, i < 3 → (5 : Int) ∣ polyCoeff
      (polyDivRemXPowSubZ 3 (by decide) 2
        (polyMulZ (powDiffQuotZ (polyMonomialZ 5 1) 3 3) (polyQZ bsBad))).2 i) := by
    intro hP
    have h5eq : ((natAbsDiff (2 ^ 5) (3 ^ 3) : Nat) : Int) = 5 := by decide
    have hin := hiffBad.2.mpr (fun i hi => by
      have h5 := hP i hi
      rw [← h5eq] at h5
      exact h5)
    exact hnotIdeal hin
  have hbad_part : sumRE bsBad = 5 ∧ sumR bsBad = 3 ∧ 3 ^ 3 < 2 ^ 5 ∧ Nat.gcd 5 3 = 1 ∧
      1 < 2 ^ 5 - 3 ^ 3 ∧ waveSum bsBad = 29 ∧ ¬ (5 ∣ waveSum bsBad) ∧
      ¬ InIdeal2Z (polyXPowSubZ 5 3) (polyXPowSubZ 3 2) (polyQZ bsBad) ∧
      ¬ (∀ i : Nat, i < 3 → (5 : Int) ∣ polyCoeff
          (polyDivRemXPowSubZ 3 (by decide) 2
            (polyMulZ (powDiffQuotZ (polyMonomialZ 5 1) 3 3) (polyQZ bsBad))).2 i) :=
    ⟨rfl, rfl, by decide, by decide, by decide, by decide, hnotdvd, hnotIdeal, hnotP⟩
  exact ⟨h1, h5_part, h17_part, hbad_part,
    farey_upper_convergent_unclosability_witness hlog M,
    abc_on_3S_plus_D_unclosability_witness hlog hK hd he M⟩

end CollatzResearch
