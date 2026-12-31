import CollatzResearch.RadicalIdealAndSignRigidity
import CollatzResearch.FullOrbitBitPackAndLatticeLift
import CollatzResearch.CycleValleyStratificationAndSharpZeroRhinForcing
import CollatzResearch.BlockCircuitExact

/-!
# Stage 5 Track S5-B1: Canonical Quotient Rotation Algebra & Squarefree `rad(D) = D` Locks

Pure `Init` Lean 4.14.0 formalization (zero Mathlib, zero `sorryAx`, zero custom axioms,
zero `native_decide`, zero large-range enumeration) of:
1. **`S5-B1a.1` (`polyQZ_rotateOne_exact_and_quotient_rotation`, `polyQZ_rotateBlocks_exact`)**:
   Exact monomial-multiplier rotation identities in `ℤ[U]` and `ℤ[U]/(U^S - 2)` for `Q_{bs}(U)`,
   `P_{bs}(U)`, and the canonical quotient `bar_A(U)`:
   `U^{S(r_0 + e_0)} Q_{rotateOne bs}(U) = U^{k r_0} Q_{bs}(U)` and exact `S`-coordinate cyclic
   permutation with `2^q` / `2^{q+1}` scaling.
2. **`S5-B1a.2` (`polyQZ_powU_S2_dvd_and_mod2_mod3_eval_pm1`)**:
   Exact `U^{S^2} ∣ Q_{bs}(U)` divisibility, `2^S ∣ P_{bs}[i]` and `2^S ∣ bar_A[i]` (mod-2
   vanishing), exact mod-3 reduction `P_{bs} ≡ U^{k(S-1)} Q_{bs} (mod 3, U^S - 2)` with
   `3 ∤ P_{bs}[i]` and `3 ∤ bar_A[i]` for `gcd(k, S) = 1`, and exact evaluations at `U = ±1`.
3. **`S5-B1b.1` (`canonical_quotient_never_constant_and_mod_exclusion`)**:
   Unconditional non-constancy of `P_{bs}` and `bar_A` for all `2 ≤ S`, `gcd(k, S) = 1`
   (both `3n+1` and `3n-1` signs), plus `2^S` and mod-3 exclusions.
4. **`S5-B1b.2` (`IsSquarefreeNat`, `radD_squarefree_lattice_power_lift_and_subchain_exclusion`)**:
   Coupling M67 (`bar_A`), M68 (`winLen37 k`, `orbitLinComb`), and M48 (Valley-LTE) under
   squarefree `rad(D) = D`: nilpotent-free power lattice lock `D ∣ L^p → L = 0`, short
   sub-chain `W(sub)` non-divisibility, repeated `(r, e)` sub-chain and approximate low-period
   block-chain exclusion, and Valley-LTE run-cap lock.
-/

namespace CollatzResearch

/-! ## Helper Definitions (`S5-B1a` & `S5-B1b`) -/

/-- Prefix sum of `r` over the first `j` rotated blocks (analog of `rotSumRE`). -/
def rotSumR : Nat → List Block → Nat
  | 0, _ => 0
  | j + 1, bs => rotSumR j bs + ((rotateBlocks j bs).headD { r := 0, e := 0, u := 0 }).r

/-- Prefix sum of `e` before block index `j`. -/
def prefixSumE : Nat → List Block → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | j + 1, b :: bs => b.e + prefixSumE j bs

/-- Prefix sum of `r + e` over the first `j` rotated blocks. -/
def rotSumRE_s5b1 : Nat → List Block → Nat
  | 0, _ => 0
  | j + 1, bs =>
      let hd := (rotateBlocks j bs).headD { r := 0, e := 0, u := 0 }
      rotSumRE_s5b1 j bs + (hd.r + hd.e)

/-- Pure-`Init` squarefree predicate (`rad(D) = D`). -/
def IsSquarefreeNat (D : Nat) : Prop :=
  1 ≤ D ∧ ∀ p : Nat, IsPrimeNat p → ¬ (p * p ∣ D)

/-! ## Private `IntPoly` Algebraic Infrastructure -/

private theorem polyCoeff_nil_s5 (i : Nat) : polyCoeff [] i = 0 := by simp [polyCoeff]

private theorem polyCoeff_cons_zero_s5 (c : Int) (cs : IntPoly) :
    polyCoeff (c :: cs) 0 = c := by simp [polyCoeff]

private theorem polyCoeff_cons_succ_s5 (c : Int) (cs : IntPoly) (i : Nat) :
    polyCoeff (c :: cs) (i + 1) = polyCoeff cs i := by simp [polyCoeff]

private theorem polyCoeff_eq_zero_of_length_le_s5 :
    ∀ (p : IntPoly) (i : Nat), p.length ≤ i → polyCoeff p i = 0
  | [], _, _ => by simp [polyCoeff]
  | _ :: _, 0, h => by simp at h
  | _ :: cs, i + 1, h => by
      simp only [List.length_cons] at h
      rw [polyCoeff_cons_succ_s5]
      exact polyCoeff_eq_zero_of_length_le_s5 cs i (by omega)

private theorem polyCoeff_polyTrim_s5 :
    ∀ (p : IntPoly) (i : Nat), polyCoeff (polyTrim p) i = polyCoeff p i
  | [], _ => rfl
  | c :: cs, i => by
      dsimp only [polyTrim]
      by_cases h : (polyTrim cs).isEmpty && c == 0
      · rw [if_pos h]
        have hnil : polyTrim cs = [] := by
          cases ht : polyTrim cs <;> simp [ht] at h; rfl
        have hc : c = 0 := by
          cases ht : polyTrim cs <;> simp [ht] at h; exact h
        cases i with
        | zero => rw [polyCoeff_nil_s5, polyCoeff_cons_zero_s5, hc]
        | succ i' =>
          rw [polyCoeff_nil_s5, polyCoeff_cons_succ_s5, ← polyCoeff_polyTrim_s5 cs i', hnil,
              polyCoeff_nil_s5]
      · rw [if_neg h]
        cases i with
        | zero => rw [polyCoeff_cons_zero_s5, polyCoeff_cons_zero_s5]
        | succ i' => rw [polyCoeff_cons_succ_s5, polyCoeff_cons_succ_s5, polyCoeff_polyTrim_s5]

private theorem polyTrim_length_le_s5 : ∀ (p : IntPoly), (polyTrim p).length ≤ p.length
  | [] => by simp [polyTrim]
  | c :: cs => by
      dsimp only [polyTrim]
      split
      · simp
      · simp only [List.length_cons]
        have ih := polyTrim_length_le_s5 cs
        omega

private theorem polyTrim_idem_s5 : ∀ (p : IntPoly), polyTrim (polyTrim p) = polyTrim p
  | [] => rfl
  | c :: cs => by
      dsimp only [polyTrim]
      by_cases h : (polyTrim cs).isEmpty && c == 0
      · rw [if_pos h]; rfl
      · rw [if_neg h]
        dsimp only [polyTrim]
        rw [polyTrim_idem_s5 cs, if_neg h]

private theorem polyTrim_eq_iff_s5 :
    ∀ (p q : IntPoly), polyTrim p = polyTrim q ↔ ∀ i : Nat, polyCoeff p i = polyCoeff q i := by
  intro p q
  constructor
  · intro heq i
    rw [← polyCoeff_polyTrim_s5 p i, ← polyCoeff_polyTrim_s5 q i, heq]
  · intro hcoeff
    have haux : ∀ (n : Nat) (a b : IntPoly), a.length + b.length ≤ n →
        (∀ i : Nat, polyCoeff a i = polyCoeff b i) → polyTrim a = polyTrim b := by
      intro n
      induction n with
      | zero =>
        intro a b hlen _
        have ha : a = [] := by cases a with | nil => rfl | cons _ _ => simp at hlen
        have hb : b = [] := by cases b with | nil => rfl | cons _ _ => simp at hlen
        rw [ha, hb]
      | succ n ih =>
        intro a b hlen hc
        cases a with
        | nil =>
          cases b with
          | nil => rfl
          | cons d ds =>
            have hd0 : d = 0 := by simpa [polyCoeff] using (hc 0).symm
            have hds : ∀ i, polyCoeff [] i = polyCoeff ds i := fun i => by
              simpa [polyCoeff_cons_succ_s5] using hc (i + 1)
            have htrim : polyTrim ds = [] := (ih [] ds (by simp at hlen ⊢; omega) hds).symm
            simp only [polyTrim, htrim, List.isEmpty_nil, hd0, beq_self_eq_true, Bool.and_self,
              ite_true]
        | cons c cs =>
          cases b with
          | nil =>
            have hc0 : c = 0 := by simpa [polyCoeff] using hc 0
            have hcs : ∀ i, polyCoeff cs i = polyCoeff [] i := fun i => by
              simpa [polyCoeff_cons_succ_s5] using hc (i + 1)
            have htrim : polyTrim cs = [] := ih cs [] (by simp at hlen ⊢; omega) hcs
            simp only [polyTrim, htrim, List.isEmpty_nil, hc0, beq_self_eq_true, Bool.and_self,
              ite_true]
          | cons d ds =>
            have hcd : c = d := by simpa [polyCoeff] using hc 0
            have htail : polyTrim cs = polyTrim ds :=
              ih cs ds (by simp at hlen; omega) (fun i => by
                simpa [polyCoeff_cons_succ_s5] using hc (i + 1))
            simp only [polyTrim, hcd, htail]
    exact haux (p.length + q.length) p q (Nat.le_refl _) hcoeff

private theorem polyEq_of_coeff_s5 {p q : IntPoly} (hp : polyTrim p = p) (hq : polyTrim q = q)
    (h : ∀ i : Nat, polyCoeff p i = polyCoeff q i) : p = q := by
  rw [← hp, ← hq]
  exact (polyTrim_eq_iff_s5 p q).mpr h

private theorem polyCoeff_polyAddZ_s5 :
    ∀ (p q : IntPoly) (i : Nat), polyCoeff (polyAddZ p q) i = polyCoeff p i + polyCoeff q i
  | [], q, i => by
      have h : polyAddZ [] q = polyTrim q := by cases q <;> rfl
      rw [h, polyCoeff_polyTrim_s5, polyCoeff_nil_s5, Int.zero_add]
  | x :: xs, [], i => by
      have h : polyAddZ (x :: xs) [] = polyTrim (x :: xs) := rfl
      rw [h, polyCoeff_polyTrim_s5, polyCoeff_nil_s5, Int.add_zero]
  | x :: xs, y :: ys, 0 => by
      have hstep : ∃ tail : IntPoly,
          polyAddZ (x :: xs) (y :: ys) = polyTrim ((x + y) :: tail) ∧
          polyTrim tail = polyAddZ xs ys := ⟨_, rfl, rfl⟩
      rcases hstep with ⟨tail, h1, _⟩
      rw [h1, polyCoeff_polyTrim_s5, polyCoeff_cons_zero_s5, polyCoeff_cons_zero_s5,
          polyCoeff_cons_zero_s5]
  | x :: xs, y :: ys, i + 1 => by
      have hstep : ∃ tail : IntPoly,
          polyAddZ (x :: xs) (y :: ys) = polyTrim ((x + y) :: tail) ∧
          polyTrim tail = polyAddZ xs ys := ⟨_, rfl, rfl⟩
      rcases hstep with ⟨tail, h1, h2⟩
      rw [h1, polyCoeff_polyTrim_s5, polyCoeff_cons_succ_s5, ← polyCoeff_polyTrim_s5 tail i,
          h2, polyCoeff_polyAddZ_s5 xs ys i, polyCoeff_cons_succ_s5, polyCoeff_cons_succ_s5]

private theorem polyCoeff_map_neg_s5 :
    ∀ (p : IntPoly) (i : Nat), polyCoeff (p.map (- ·)) i = - polyCoeff p i
  | [], _ => by simp [polyCoeff]
  | c :: cs, 0 => by simp [polyCoeff]
  | c :: cs, i + 1 => by
      simp only [List.map_cons]
      rw [polyCoeff_cons_succ_s5, polyCoeff_cons_succ_s5]
      exact polyCoeff_map_neg_s5 cs i

private theorem polyCoeff_map_mul_s5 (a : Int) :
    ∀ (p : IntPoly) (i : Nat), polyCoeff (p.map (a * ·)) i = a * polyCoeff p i
  | [], _ => by simp [polyCoeff]
  | c :: cs, 0 => by simp [polyCoeff]
  | c :: cs, i + 1 => by
      simp only [List.map_cons]
      rw [polyCoeff_cons_succ_s5, polyCoeff_cons_succ_s5]
      exact polyCoeff_map_mul_s5 a cs i

private theorem polyCoeff_polyNegZ_s5 (p : IntPoly) (i : Nat) :
    polyCoeff (polyNegZ p) i = - polyCoeff p i := by
  rw [polyNegZ, polyCoeff_polyTrim_s5, polyCoeff_map_neg_s5]

private theorem polyCoeff_polySubZ_s5 (p q : IntPoly) (i : Nat) :
    polyCoeff (polySubZ p q) i = polyCoeff p i - polyCoeff q i := by
  rw [polySubZ, polyCoeff_polyAddZ_s5, polyCoeff_polyNegZ_s5, Int.sub_eq_add_neg]

private theorem polyCoeff_polyScaleZ_s5 (c : Int) (p : IntPoly) (i : Nat) :
    polyCoeff (polyScaleZ c p) i = c * polyCoeff p i := by
  dsimp only [polyScaleZ]
  by_cases hc : c == 0
  · rw [if_pos hc]
    have hc0 : c = 0 := beq_iff_eq.mp hc
    simp [hc0, polyCoeff]
  · rw [if_neg hc, polyCoeff_polyTrim_s5, polyCoeff_map_mul_s5]

private theorem polyTrim_polyAddZ_s5 (p q : IntPoly) :
    polyTrim (polyAddZ p q) = polyAddZ p q := polyTrim_idem_s5 _

private theorem polyTrim_polySubZ_s5 (p q : IntPoly) :
    polyTrim (polySubZ p q) = polySubZ p q := polyTrim_idem_s5 _

private theorem polyTrim_polyNegZ_s5 (p : IntPoly) :
    polyTrim (polyNegZ p) = polyNegZ p := polyTrim_idem_s5 _

private theorem polyTrim_polyScaleZ_s5 (c : Int) (p : IntPoly) :
    polyTrim (polyScaleZ c p) = polyScaleZ c p := by
  dsimp only [polyScaleZ]
  split
  · rfl
  · exact polyTrim_idem_s5 _

private theorem polyScaleZ_comp_s5 (a b : Int) (p : IntPoly) :
    polyScaleZ a (polyScaleZ b p) = polyScaleZ (a * b) p := by
  apply polyEq_of_coeff_s5 (polyTrim_polyScaleZ_s5 _ _) (polyTrim_polyScaleZ_s5 _ _)
  intro i
  simp only [polyCoeff_polyScaleZ_s5]
  ac_rfl

private theorem polyTrim_polyMulZ_s5 (p q : IntPoly) :
    polyTrim (polyMulZ p q) = polyMulZ p q := polyTrim_idem_s5 _

private theorem polyCoeff_polyMulZ_nil_left (q : IntPoly) (i : Nat) :
    polyCoeff (polyMulZ [] q) i = 0 := rfl

private theorem polyCoeff_polyMulZ_cons (a : Int) (p q : IntPoly) :
    (polyCoeff (polyMulZ (a :: p) q) 0 = a * polyCoeff q 0) ∧
    (∀ i : Nat, polyCoeff (polyMulZ (a :: p) q) (i + 1) =
      a * polyCoeff q (i + 1) + polyCoeff (polyMulZ p q) i) := by
  have hstep : ∃ v : IntPoly,
      polyMulZ (a :: p) q = polyAddZ (q.map (a * ·)) (0 :: v) ∧
      polyTrim v = polyMulZ p q := ⟨_, rfl, rfl⟩
  rcases hstep with ⟨v, hm, hv⟩
  constructor
  · rw [hm, polyCoeff_polyAddZ_s5, polyCoeff_map_mul_s5, polyCoeff_cons_zero_s5, Int.add_zero]
  · intro i
    rw [hm, polyCoeff_polyAddZ_s5, polyCoeff_map_mul_s5, polyCoeff_cons_succ_s5,
        ← polyCoeff_polyTrim_s5 v i, hv]

private theorem polyCoeff_polyMulZ_nil_right :
    ∀ (p : IntPoly) (i : Nat), polyCoeff (polyMulZ p []) i = 0
  | [], _ => rfl
  | a :: p, 0 => by rw [(polyCoeff_polyMulZ_cons a p []).1, polyCoeff_nil_s5, Int.mul_zero]
  | a :: p, i + 1 => by
      rw [(polyCoeff_polyMulZ_cons a p []).2 i, polyCoeff_nil_s5, Int.mul_zero, Int.zero_add]
      exact polyCoeff_polyMulZ_nil_right p i

private theorem polyCoeff_polyMulZ_add_left :
    ∀ (p1 p2 q : IntPoly) (i : Nat),
      polyCoeff (polyMulZ (polyAddZ p1 p2) q) i =
        polyCoeff (polyMulZ p1 q) i + polyCoeff (polyMulZ p2 q) i := by
  intro p1 p2 q i
  have htrim : ∀ (a b : IntPoly) (j : Nat),
      polyCoeff (polyMulZ (polyTrim a) b) j = polyCoeff (polyMulZ a b) j := by
    intro a
    induction a with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro b j
      dsimp only [polyTrim]
      by_cases h : (polyTrim xs).isEmpty && x == 0
      · rw [if_pos h]
        have hnil : polyTrim xs = [] := by cases ht : polyTrim xs <;> simp [ht] at h; rfl
        have hx : x = 0 := by cases ht : polyTrim xs <;> simp [ht] at h; exact h
        have ih0 : ∀ k, polyCoeff (polyMulZ xs b) k = 0 := fun k => by
          rw [← ih b k, hnil, polyCoeff_polyMulZ_nil_left]
        cases j with
        | zero => rw [polyCoeff_polyMulZ_nil_left, (polyCoeff_polyMulZ_cons x xs b).1, hx, Int.zero_mul]
        | succ j' => rw [polyCoeff_polyMulZ_nil_left, (polyCoeff_polyMulZ_cons x xs b).2 j', hx, ih0 j']; omega
      · rw [if_neg h]
        cases j with
        | zero => rw [(polyCoeff_polyMulZ_cons x (polyTrim xs) b).1, (polyCoeff_polyMulZ_cons x xs b).1]
        | succ j' =>
          rw [(polyCoeff_polyMulZ_cons x (polyTrim xs) b).2 j', (polyCoeff_polyMulZ_cons x xs b).2 j', ih b j']
  -- Now prove by induction on n = p1.length + p2.length + i? Actually induction on i generalizing p1 p2!
  have haux : ∀ (n : Nat) (a b : IntPoly) (j : Nat), a.length + b.length ≤ n →
      polyCoeff (polyMulZ (polyAddZ a b) q) j =
        polyCoeff (polyMulZ a q) j + polyCoeff (polyMulZ b q) j := by
    intro n
    induction n with
    | zero =>
      intro a b j hlen
      have ha : a = [] := by cases a with | nil => rfl | cons _ _ => simp at hlen
      have hb : b = [] := by cases b with | nil => rfl | cons _ _ => simp at hlen
      rw [ha, hb]; rfl
    | succ n ih =>
      intro a b j hlen
      cases a with
      | nil =>
        have h0 : polyAddZ [] b = polyTrim b := by cases b <;> rfl
        rw [h0, htrim b q j, polyCoeff_polyMulZ_nil_left, Int.zero_add]
      | cons x xs =>
        cases b with
        | nil =>
          have h0 : polyAddZ (x :: xs) [] = polyTrim (x :: xs) := rfl
          rw [h0, htrim (x :: xs) q j, polyCoeff_polyMulZ_nil_left, Int.add_zero]
        | cons y ys =>
          have hcons_eq : ∀ k : Nat, polyCoeff (polyAddZ (x :: xs) (y :: ys)) k =
              polyCoeff ((x + y) :: polyAddZ xs ys) k := by
            intro k
            rw [polyCoeff_polyAddZ_s5]
            cases k with
            | zero => simp [polyCoeff_cons_zero_s5]
            | succ k' => simp [polyCoeff_cons_succ_s5, polyCoeff_polyAddZ_s5]
          have htrim_eq : polyTrim (polyAddZ (x :: xs) (y :: ys)) = polyTrim ((x + y) :: polyAddZ xs ys) :=
            (polyTrim_eq_iff_s5 _ _).mpr hcons_eq
          have hmul_eq : polyCoeff (polyMulZ (polyAddZ (x :: xs) (y :: ys)) q) j =
              polyCoeff (polyMulZ ((x + y) :: polyAddZ xs ys) q) j := by
            rw [← htrim _ q j, htrim_eq, htrim _ q j]
          rw [hmul_eq]
          cases j with
          | zero =>
            rw [(polyCoeff_polyMulZ_cons (x + y) (polyAddZ xs ys) q).1,
                (polyCoeff_polyMulZ_cons x xs q).1, (polyCoeff_polyMulZ_cons y ys q).1, Int.add_mul]
          | succ j' =>
            rw [(polyCoeff_polyMulZ_cons (x + y) (polyAddZ xs ys) q).2 j',
                (polyCoeff_polyMulZ_cons x xs q).2 j', (polyCoeff_polyMulZ_cons y ys q).2 j',
                ih xs ys j' (by simp at hlen; omega), Int.add_mul]
            omega
  exact haux (p1.length + p2.length) p1 p2 i (Nat.le_refl _)

private theorem polyCoeff_polyMulZ_trim_left :
    ∀ (p q : IntPoly) (i : Nat), polyCoeff (polyMulZ (polyTrim p) q) i = polyCoeff (polyMulZ p q) i := by
  intro p
  induction p with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro q i
    dsimp only [polyTrim]
    by_cases h : (polyTrim xs).isEmpty && x == 0
    · rw [if_pos h]
      have hnil : polyTrim xs = [] := by cases ht : polyTrim xs <;> simp [ht] at h; rfl
      have hx : x = 0 := by cases ht : polyTrim xs <;> simp [ht] at h; exact h
      have ih0 : ∀ k, polyCoeff (polyMulZ xs q) k = 0 := fun k => by
        rw [← ih q k, hnil, polyCoeff_polyMulZ_nil_left]
      cases i with
      | zero => rw [polyCoeff_polyMulZ_nil_left, (polyCoeff_polyMulZ_cons x xs q).1, hx, Int.zero_mul]
      | succ i' => rw [polyCoeff_polyMulZ_nil_left, (polyCoeff_polyMulZ_cons x xs q).2 i', hx, ih0 i']; omega
    · rw [if_neg h]
      cases i with
      | zero => rw [(polyCoeff_polyMulZ_cons x (polyTrim xs) q).1, (polyCoeff_polyMulZ_cons x xs q).1]
      | succ i' => rw [(polyCoeff_polyMulZ_cons x (polyTrim xs) q).2 i', (polyCoeff_polyMulZ_cons x xs q).2 i', ih q i']

private theorem polyCoeff_polyMulZ_trim_right :
    ∀ (p q : IntPoly) (i : Nat), polyCoeff (polyMulZ p (polyTrim q)) i = polyCoeff (polyMulZ p q) i
  | [], _, _ => rfl
  | a :: p, q, 0 => by
      rw [(polyCoeff_polyMulZ_cons a p (polyTrim q)).1, (polyCoeff_polyMulZ_cons a p q).1,
          polyCoeff_polyTrim_s5]
  | a :: p, q, i + 1 => by
      rw [(polyCoeff_polyMulZ_cons a p (polyTrim q)).2 i, (polyCoeff_polyMulZ_cons a p q).2 i,
          polyCoeff_polyTrim_s5, polyCoeff_polyMulZ_trim_right p q i]

private theorem polyCoeff_polyMulZ_scale_left (c : Int) :
    ∀ (p q : IntPoly) (i : Nat),
      polyCoeff (polyMulZ (polyScaleZ c p) q) i = c * polyCoeff (polyMulZ p q) i := by
  intro p q i
  dsimp only [polyScaleZ]
  by_cases hc : c == 0
  · rw [if_pos hc]
    have hc0 : c = 0 := beq_iff_eq.mp hc
    rw [hc0, Int.zero_mul, polyCoeff_polyMulZ_nil_left]
  · rw [if_neg hc, polyCoeff_polyMulZ_trim_left]
    induction p generalizing i with
    | nil => simp [polyCoeff_polyMulZ_nil_left]
    | cons a p' ih =>
      simp only [List.map_cons]
      cases i with
      | zero =>
        rw [(polyCoeff_polyMulZ_cons (c * a) (p'.map (c * ·)) q).1,
            (polyCoeff_polyMulZ_cons a p' q).1, Int.mul_assoc]
      | succ i' =>
        rw [(polyCoeff_polyMulZ_cons (c * a) (p'.map (c * ·)) q).2 i',
            (polyCoeff_polyMulZ_cons a p' q).2 i', ih i', Int.mul_add, Int.mul_assoc]

private theorem polyCoeff_polyMulZ_shift_right :
    ∀ (p q : IntPoly) (i : Nat),
      (polyCoeff (polyMulZ p (0 :: q)) 0 = 0) ∧
      (polyCoeff (polyMulZ p (0 :: q)) (i + 1) = polyCoeff (polyMulZ p q) i)
  | [], _, _ => ⟨rfl, rfl⟩
  | a :: p, q, i => by
      constructor
      · rw [(polyCoeff_polyMulZ_cons a p (0 :: q)).1, polyCoeff_cons_zero_s5, Int.mul_zero]
      · rw [(polyCoeff_polyMulZ_cons a p (0 :: q)).2 i, polyCoeff_cons_succ_s5]
        cases i with
        | zero =>
          rw [(polyCoeff_polyMulZ_shift_right p q 0).1, (polyCoeff_polyMulZ_cons a p q).1, Int.add_zero]
        | succ j =>
          rw [(polyCoeff_polyMulZ_shift_right p q j).2, (polyCoeff_polyMulZ_cons a p q).2 j]

private theorem polyCoeff_polyMulZ_comm :
    ∀ (p q : IntPoly) (i : Nat), polyCoeff (polyMulZ p q) i = polyCoeff (polyMulZ q p) i
  | [], q, i => by rw [polyCoeff_polyMulZ_nil_left, polyCoeff_polyMulZ_nil_right]
  | a :: p, [], i => by rw [polyCoeff_polyMulZ_nil_right, polyCoeff_polyMulZ_nil_left]
  | a :: p, b :: q, 0 => by
      rw [(polyCoeff_polyMulZ_cons a p (b :: q)).1, (polyCoeff_polyMulZ_cons b q (a :: p)).1,
          polyCoeff_cons_zero_s5, polyCoeff_cons_zero_s5, Int.mul_comm]
  | a :: p, b :: q, i + 1 => by
      rw [(polyCoeff_polyMulZ_cons a p (b :: q)).2 i, (polyCoeff_polyMulZ_cons b q (a :: p)).2 i,
          polyCoeff_cons_succ_s5, polyCoeff_cons_succ_s5, polyCoeff_polyMulZ_comm p (b :: q) i,
          polyCoeff_polyMulZ_comm q (a :: p) i]
      cases i with
      | zero =>
        rw [(polyCoeff_polyMulZ_cons b q p).1, (polyCoeff_polyMulZ_cons a p q).1]
        omega
      | succ j =>
        rw [(polyCoeff_polyMulZ_cons b q p).2 j, (polyCoeff_polyMulZ_cons a p q).2 j,
            polyCoeff_polyMulZ_comm q p j]
        omega

private theorem polyCoeff_polyMulZ_assoc :
    ∀ (p q r : IntPoly) (i : Nat),
      polyCoeff (polyMulZ (polyMulZ p q) r) i = polyCoeff (polyMulZ p (polyMulZ q r)) i := by
  intro p
  induction p with
  | nil => intro _ _ _; rfl
  | cons a p' ih =>
    intro q r i
    have hmul_eq : ∀ j : Nat, polyCoeff (polyMulZ (a :: p') q) j =
        polyCoeff (polyAddZ (polyScaleZ a q) (0 :: polyMulZ p' q)) j := by
      intro j
      cases j with
      | zero =>
        rw [(polyCoeff_polyMulZ_cons a p' q).1, polyCoeff_polyAddZ_s5, polyCoeff_polyScaleZ_s5,
            polyCoeff_cons_zero_s5, Int.add_zero]
      | succ j' =>
        rw [(polyCoeff_polyMulZ_cons a p' q).2 j', polyCoeff_polyAddZ_s5, polyCoeff_polyScaleZ_s5,
            polyCoeff_cons_succ_s5]
    have htrim_eq : polyMulZ (a :: p') q = polyAddZ (polyScaleZ a q) (0 :: polyMulZ p' q) :=
      polyEq_of_coeff_s5 (polyTrim_polyMulZ_s5 _ _) (polyTrim_polyAddZ_s5 _ _) hmul_eq
    rw [htrim_eq, polyCoeff_polyMulZ_add_left, polyCoeff_polyMulZ_scale_left]
    have h0_cons : polyCoeff (polyMulZ (0 :: polyMulZ p' q) r) i =
        if i = 0 then 0 else polyCoeff (polyMulZ (polyMulZ p' q) r) (i - 1) := by
      cases i with
      | zero => simp [(polyCoeff_polyMulZ_cons 0 (polyMulZ p' q) r).1]
      | succ i' => simp [(polyCoeff_polyMulZ_cons 0 (polyMulZ p' q) r).2 i']
    rw [h0_cons]
    cases i with
    | zero =>
      rw [(polyCoeff_polyMulZ_cons a p' (polyMulZ q r)).1]
      simp only [ite_true, Int.add_zero]
    | succ i' =>
      rw [(polyCoeff_polyMulZ_cons a p' (polyMulZ q r)).2 i']
      simp only [show ¬ (i' + 1 = 0) by omega, ite_false, Nat.add_sub_cancel, ih q r i']

private theorem polyMulZ_comm_s5 (p q : IntPoly) : polyMulZ p q = polyMulZ q p :=
  polyEq_of_coeff_s5 (polyTrim_polyMulZ_s5 _ _) (polyTrim_polyMulZ_s5 _ _)
    (polyCoeff_polyMulZ_comm p q)

private theorem polyMulZ_assoc_s5 (p q r : IntPoly) :
    polyMulZ (polyMulZ p q) r = polyMulZ p (polyMulZ q r) :=
  polyEq_of_coeff_s5 (polyTrim_polyMulZ_s5 _ _) (polyTrim_polyMulZ_s5 _ _)
    (polyCoeff_polyMulZ_assoc p q r)

private theorem polyMulZ_add_left_s5 (p1 p2 q : IntPoly) :
    polyMulZ (polyAddZ p1 p2) q = polyAddZ (polyMulZ p1 q) (polyMulZ p2 q) :=
  polyEq_of_coeff_s5 (polyTrim_polyMulZ_s5 _ _) (polyTrim_polyAddZ_s5 _ _) fun i => by
    rw [polyCoeff_polyMulZ_add_left, polyCoeff_polyAddZ_s5]

private theorem polyMulZ_add_right_s5 (p q1 q2 : IntPoly) :
    polyMulZ p (polyAddZ q1 q2) = polyAddZ (polyMulZ p q1) (polyMulZ p q2) := by
  rw [polyMulZ_comm_s5, polyMulZ_add_left_s5, polyMulZ_comm_s5 q1 p, polyMulZ_comm_s5 q2 p]

private theorem polyMulZ_sub_left_s5 (p1 p2 q : IntPoly) :
    polyMulZ (polySubZ p1 p2) q = polySubZ (polyMulZ p1 q) (polyMulZ p2 q) :=
  polyEq_of_coeff_s5 (polyTrim_polyMulZ_s5 _ _) (polyTrim_polySubZ_s5 _ _) fun i => by
    rw [polySubZ, polyCoeff_polyMulZ_add_left, polyCoeff_polySubZ_s5]
    have hneg : polyCoeff (polyMulZ (polyNegZ p2) q) i = - polyCoeff (polyMulZ p2 q) i := by
      have hnegeq : polyNegZ p2 = polyScaleZ (-1) p2 :=
        polyEq_of_coeff_s5 (polyTrim_polyNegZ_s5 _) (polyTrim_polyScaleZ_s5 _ _) fun j => by
          rw [polyCoeff_polyNegZ_s5, polyCoeff_polyScaleZ_s5]; omega
      rw [hnegeq, polyCoeff_polyMulZ_scale_left]; omega
    rw [hneg]; omega

private theorem polyMulZ_sub_right_s5 (p q1 q2 : IntPoly) :
    polyMulZ p (polySubZ q1 q2) = polySubZ (polyMulZ p q1) (polyMulZ p q2) := by
  rw [polyMulZ_comm_s5, polyMulZ_sub_left_s5, polyMulZ_comm_s5 q1 p, polyMulZ_comm_s5 q2 p]

private theorem polyMulZ_scale_left_s5 (c : Int) (p q : IntPoly) :
    polyMulZ (polyScaleZ c p) q = polyScaleZ c (polyMulZ p q) :=
  polyEq_of_coeff_s5 (polyTrim_polyMulZ_s5 _ _) (polyTrim_polyScaleZ_s5 _ _) fun i => by
    rw [polyCoeff_polyMulZ_scale_left, polyCoeff_polyScaleZ_s5]

private theorem polyMulZ_scale_right_s5 (c : Int) (p q : IntPoly) :
    polyMulZ p (polyScaleZ c q) = polyScaleZ c (polyMulZ p q) := by
  rw [polyMulZ_comm_s5, polyMulZ_scale_left_s5, polyMulZ_comm_s5]

private theorem polyMulZ_zero_left_s5 (q : IntPoly) : polyMulZ [] q = [] := rfl

private theorem polyMulZ_one_left_s5 (q : IntPoly) : polyMulZ [1] q = polyTrim q :=
  polyEq_of_coeff_s5 (polyTrim_polyMulZ_s5 _ _) (polyTrim_idem_s5 _) fun i => by
    cases i with
    | zero => rw [(polyCoeff_polyMulZ_cons 1 [] q).1, polyCoeff_polyTrim_s5, Int.one_mul]
    | succ i' =>
      rw [(polyCoeff_polyMulZ_cons 1 [] q).2 i', polyCoeff_polyMulZ_nil_left, polyCoeff_polyTrim_s5,
          Int.one_mul, Int.add_zero]

private theorem polyAddZ_assoc_s5 (p q r : IntPoly) :
    polyAddZ (polyAddZ p q) r = polyAddZ p (polyAddZ q r) :=
  polyEq_of_coeff_s5 (polyTrim_polyAddZ_s5 _ _) (polyTrim_polyAddZ_s5 _ _) fun i => by
    simp only [polyCoeff_polyAddZ_s5]; omega

private theorem polyAddZ_comm_s5 (p q : IntPoly) : polyAddZ p q = polyAddZ q p :=
  polyEq_of_coeff_s5 (polyTrim_polyAddZ_s5 _ _) (polyTrim_polyAddZ_s5 _ _) fun i => by
    simp only [polyCoeff_polyAddZ_s5]; omega

private theorem polyAddZ_zero_left_s5 (p : IntPoly) : polyAddZ [] p = polyTrim p := by
  cases p <;> rfl

private theorem polyAddZ_zero_right_s5 (p : IntPoly) : polyAddZ p [] = polyTrim p := by
  rw [polyAddZ_comm_s5]; exact polyAddZ_zero_left_s5 p

private theorem polyCoeff_polyMonomialZ_s5 (deg : Nat) (c : Int) (i : Nat) :
    polyCoeff (polyMonomialZ deg c) i = if i = deg then c else 0 := by
  dsimp only [polyMonomialZ]
  by_cases hc : c == 0
  · rw [if_pos hc]
    have hc0 : c = 0 := beq_iff_eq.mp hc
    simp [hc0, polyCoeff_nil_s5]
  · rw [if_neg hc]
    induction deg generalizing i with
    | zero =>
      cases i with
      | zero => simp [polyCoeff]
      | succ i' => simp [polyCoeff]
    | succ deg ih =>
      simp only [List.replicate_succ, List.cons_append]
      cases i with
      | zero => simp [polyCoeff]
      | succ i' =>
        rw [polyCoeff_cons_succ_s5, ih i']
        by_cases h : i' = deg
        · subst h; simp
        · have hne : i' + 1 ≠ deg + 1 := by omega
          simp [h, hne]

private theorem polyCoeff_mul_polyMonomialZ_one_s5 :
    ∀ (p : IntPoly) (d i : Nat),
      polyCoeff (polyMulZ p (polyMonomialZ d 1)) i = if i < d then 0 else polyCoeff p (i - d)
  | p, 0, i => by
      have h1 : polyMonomialZ 0 1 = [1] := rfl
      rw [h1, polyMulZ_comm_s5, polyMulZ_one_left_s5, polyCoeff_polyTrim_s5]
      simp
  | p, d + 1, i => by
      have hmon : polyMonomialZ (d + 1) 1 = 0 :: polyMonomialZ d 1 := by
        simp [polyMonomialZ, List.replicate_succ]
      rw [hmon]
      cases i with
      | zero =>
        rw [(polyCoeff_polyMulZ_shift_right p (polyMonomialZ d 1) 0).1]
        simp
      | succ i' =>
        rw [(polyCoeff_polyMulZ_shift_right p (polyMonomialZ d 1) i').2,
            polyCoeff_mul_polyMonomialZ_one_s5 p d i']
        by_cases h : i' < d
        · have h1 : i' + 1 < d + 1 := by omega
          rw [if_pos h, if_pos h1]
        · have h1 : ¬ (i' + 1 < d + 1) := by omega
          rw [if_neg h, if_neg h1, Nat.succ_sub_succ_eq_sub]

private theorem polyMulZ_monomial_one_add_s5 (a b : Nat) :
    polyMulZ (polyMonomialZ a 1) (polyMonomialZ b 1) = polyMonomialZ (a + b) 1 := by
  have htrim : polyTrim (polyMonomialZ (a + b) 1) = polyMonomialZ (a + b) 1 := by
    dsimp only [polyMonomialZ]
    rw [if_neg (by decide)]
    induction (a + b) with
    | zero => rfl
    | succ d ih =>
      simp only [List.replicate_succ, List.cons_append] at ih ⊢
      dsimp only [polyTrim]
      rw [ih]
      have hne : ¬ ((List.replicate d (0 : Int) ++ [1]).isEmpty && (0 : Int) == 0) := by
        cases List.replicate d (0 : Int) <;> simp
      rw [if_neg hne]
  apply polyEq_of_coeff_s5 (polyTrim_polyMulZ_s5 _ _) htrim
  intro i
  rw [polyCoeff_mul_polyMonomialZ_one_s5, polyCoeff_polyMonomialZ_s5, polyCoeff_polyMonomialZ_s5]
  by_cases hi : i < b
  · have hne : i ≠ a + b := by omega
    rw [if_pos hi, if_neg hne]
  · rw [if_neg hi]
    by_cases heq : i - b = a
    · have ha : i = a + b := by omega
      rw [if_pos heq, if_pos ha]
    · have hne : i ≠ a + b := by omega
      rw [if_neg heq, if_neg hne]

private theorem polyCoeff_mul_polyXPowSubZ_s5 (p : IntPoly) {S : Nat} (_hS : 1 ≤ S) (c : Int) (i : Nat) :
    polyCoeff (polyMulZ p (polyXPowSubZ S c)) i =
      (if i < S then 0 else polyCoeff p (i - S)) - c * polyCoeff p i := by
  rw [polyXPowSubZ, polyMulZ_sub_right_s5, polyCoeff_polySubZ_s5, polyCoeff_mul_polyMonomialZ_one_s5]
  have hpc : polyCoeff (polyMulZ p [c]) i = c * polyCoeff p i := by
    rw [polyMulZ_comm_s5]
    cases i with
    | zero => rw [(polyCoeff_polyMulZ_cons c [] p).1]
    | succ i' => rw [(polyCoeff_polyMulZ_cons c [] p).2 i', polyCoeff_polyMulZ_nil_left, Int.add_zero]
  rw [hpc]

private theorem polyCoeff_take_s5 :
    ∀ (S : Nat) (p : IntPoly) (i : Nat), i < S → polyCoeff (p.take S) i = polyCoeff p i
  | 0, _, _, hi => by omega
  | _ + 1, [], _, _ => by simp [polyCoeff]
  | _ + 1, _ :: _, 0, _ => by simp [List.take, polyCoeff]
  | S' + 1, _ :: p', i' + 1, hi => by
      simp only [List.take]
      rw [polyCoeff_cons_succ_s5, polyCoeff_cons_succ_s5]
      exact polyCoeff_take_s5 S' p' i' (by omega)

private theorem polyCoeff_drop_s5 :
    ∀ (S : Nat) (p : IntPoly) (i : Nat), S ≤ i → polyCoeff (p.drop S) (i - S) = polyCoeff p i
  | 0, _, _, _ => by simp
  | _ + 1, [], _, _ => by simp [polyCoeff]
  | _ + 1, _ :: _, 0, hi => by omega
  | S' + 1, _ :: p', i' + 1, hi => by
      simp only [List.drop, Nat.succ_sub_succ_eq_sub]
      rw [polyCoeff_cons_succ_s5]
      exact polyCoeff_drop_s5 S' p' i' (by omega)

private theorem polyDivRemXPowSubZ_spec_aux_s5 (S : Nat) (hS : 1 ≤ S) (c : Int) :
    ∀ (n : Nat) (p : IntPoly), p.length ≤ n →
      let qr := polyDivRemXPowSubZ S hS c p
      polyAddZ (polyMulZ qr.1 (polyXPowSubZ S c)) qr.2 = polyTrim p ∧
      qr.2.length ≤ S ∧
      polyTrim qr.2 = qr.2
  | n, p, hlen_n => by
      unfold polyDivRemXPowSubZ
      by_cases hlen : p.length ≤ S
      · rw [dif_pos hlen]
        refine ⟨?_, ?_, polyTrim_idem_s5 p⟩
        · rw [polyMulZ_zero_left_s5, polyAddZ_zero_left_s5, polyTrim_idem_s5]
        · exact Nat.le_trans (polyTrim_length_le_s5 p) hlen
      · rw [dif_neg hlen]
        have h1_len : (polyAddZ (p.take S) (polyScaleZ c (p.drop S))).length ≤
            max (p.take S).length (polyScaleZ c (p.drop S)).length := by
          have hraw : ∀ a b : IntPoly, (polyAddZ a b).length ≤ max a.length b.length := by
            intro a b
            have hle : (polyAddZ a b).length ≤ max a.length b.length := by
              -- bound via coefficient vanishing above max a.length b.length
              have hvan : ∀ i, max a.length b.length ≤ i → polyCoeff (polyAddZ a b) i = 0 := by
                intro i hi
                rw [polyCoeff_polyAddZ_s5,
                    polyCoeff_eq_zero_of_length_le_s5 a i (by omega),
                    polyCoeff_eq_zero_of_length_le_s5 b i (by omega)]
                rfl
              let z := polyAddZ a b
              have hz_trim : polyTrim z = z := polyTrim_polyAddZ_s5 a b
              have haux : ∀ w : IntPoly, polyTrim w = w → ∀ m, (∀ i, m ≤ i → polyCoeff w i = 0) → w.length ≤ m := by
                intro w
                induction w with
                | nil => intro _ _ _; simp
                | cons x xs ihw =>
                  intro hwt m hm
                  cases m with
                  | zero =>
                    have hx0 := hm 0 (Nat.le_refl 0)
                    simp [polyCoeff] at hx0
                    have hxs0 : ∀ i, 0 ≤ i → polyCoeff xs i = 0 := fun i _ => by
                      simpa [polyCoeff_cons_succ_s5] using hm (i + 1) (by omega)
                    have hxs_trim : polyTrim xs = xs := by
                      dsimp only [polyTrim] at hwt
                      split at hwt
                      · contradiction
                      · injection hwt with _ htl
                    have hxs_len := ihw hxs_trim 0 hxs0
                    have hxs_nil : xs = [] := by cases xs with | nil => rfl | cons _ _ => simp at hxs_len
                    subst hxs_nil; subst hx0
                    simp [polyTrim] at hwt
                  | succ m' =>
                    have hxs_trim : polyTrim xs = xs := by
                      dsimp only [polyTrim] at hwt
                      split at hwt
                      · contradiction
                      · injection hwt with _ htl
                    have hxs0 : ∀ i, m' ≤ i → polyCoeff xs i = 0 := fun i hi => by
                      simpa [polyCoeff_cons_succ_s5] using hm (i + 1) (by omega)
                    have hxs_len := ihw hxs_trim m' hxs0
                    simp; omega
              exact haux z hz_trim (max a.length b.length) hvan
            exact hle
          exact hraw _ _
        have h2_len : (p.take S).length ≤ S := by rw [List.length_take]; exact Nat.min_le_left _ _
        have h3_len : (polyScaleZ c (p.drop S)).length ≤ (p.drop S).length := by
          dsimp only [polyScaleZ]
          split
          · simp
          · exact Nat.le_trans (polyTrim_length_le_s5 _) (by simp)
        have h4_len : (p.drop S).length = p.length - S := List.length_drop S p
        have hdec : (polyAddZ (p.take S) (polyScaleZ c (p.drop S))).length < p.length := by omega
        cases n with
        | zero => omega
        | succ n' =>
          have ih := polyDivRemXPowSubZ_spec_aux_s5 S hS c n'
            (polyAddZ (p.take S) (polyScaleZ c (p.drop S))) (by omega)
          dsimp only at ih ⊢
          rcases ih with ⟨ih_eq, ih_len, ih_trim⟩
          refine ⟨?_, ih_len, ih_trim⟩
          rw [polyMulZ_add_left_s5, polyAddZ_assoc_s5, ih_eq]
          apply polyEq_of_coeff_s5 (polyTrim_polyAddZ_s5 _ _) (polyTrim_idem_s5 _)
          intro i
          rw [polyCoeff_polyAddZ_s5, polyCoeff_mul_polyXPowSubZ_s5 (p.drop S) hS c i,
              polyCoeff_polyTrim_s5, polyCoeff_polyTrim_s5, polyCoeff_polyAddZ_s5,
              polyCoeff_polyScaleZ_s5]
          by_cases hi : i < S
          · rw [if_pos hi, polyCoeff_take_s5 S p i hi]
            have hdrop_eq : polyCoeff (p.drop S) i = polyCoeff (p.drop S) i := rfl
            omega
          · have hlo : (p.take S).length ≤ i := by rw [List.length_take]; exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
            rw [if_neg hi, polyCoeff_eq_zero_of_length_le_s5 (p.take S) i hlo,
                polyCoeff_drop_s5 S p i (by omega)]
            omega

private theorem polyDivRemXPowSubZ_spec_s5 (S : Nat) (hS : 1 ≤ S) (c : Int) (p : IntPoly) :
    let qr := polyDivRemXPowSubZ S hS c p
    polyAddZ (polyMulZ qr.1 (polyXPowSubZ S c)) qr.2 = polyTrim p ∧
    qr.2.length ≤ S ∧
    polyTrim qr.2 = qr.2 :=
  polyDivRemXPowSubZ_spec_aux_s5 S hS c p.length p (Nat.le_refl _)

private theorem polyDivRemXPowSubZ_unique_s5 (S : Nat) (hS : 1 ≤ S) (c : Int)
    {q₁ r₁ q₂ r₂ : IntPoly} (hr₁ : r₁.length ≤ S) (hr₂ : r₂.length ≤ S)
    (heq : polyAddZ (polyMulZ q₁ (polyXPowSubZ S c)) r₁ =
           polyAddZ (polyMulZ q₂ (polyXPowSubZ S c)) r₂) :
    polyTrim q₁ = polyTrim q₂ ∧ polyTrim r₁ = polyTrim r₂ := by
  let d := polySubZ q₁ q₂
  let s := polySubZ r₂ r₁
  have hds : polyMulZ d (polyXPowSubZ S c) = s := by
    apply polyEq_of_coeff_s5 (polyTrim_polyMulZ_s5 _ _) (polyTrim_polySubZ_s5 _ _)
    intro i
    have hi := congrArg (fun p => polyCoeff p i) heq
    simp only [polyCoeff_polyAddZ_s5] at hi
    dsimp only [d, s]
    rw [polyMulZ_sub_left_s5, polyCoeff_polySubZ_s5, polyCoeff_polySubZ_s5]
    omega
  have hd_nil : polyTrim d = [] := by
    by_cases hne : polyTrim d = []
    · exact hne
    · exfalso
      have hlast : ∀ w : IntPoly, polyTrim w = w → w ≠ [] → polyCoeff w (w.length - 1) ≠ 0 := by
        intro w
        induction w with
        | nil => intro _ h; exact absurd rfl h
        | cons x xs ihw =>
          intro hwt _
          cases xs with
          | nil =>
            simp only [List.length_cons, List.length_nil, Nat.add_zero, Nat.sub_self,
              polyCoeff_cons_zero_s5]
            intro hx0; subst hx0; simp [polyTrim] at hwt
          | cons y ys =>
            have hxs_trim : polyTrim (y :: ys) = y :: ys := by
              dsimp only [polyTrim] at hwt
              by_cases h1 : (polyTrim ys).isEmpty && y == 0
              · rw [if_pos h1] at hwt; split at hwt <;> cases hwt
              · rw [if_neg h1] at hwt; injection hwt with _ htl; dsimp only [polyTrim]; rw [if_neg h1]; exact htl
            have hlen : ((x :: y :: ys).length - 1) = ((y :: ys).length - 1) + 1 := by simp
            rw [hlen, polyCoeff_cons_succ_s5]
            exact ihw hxs_trim (by simp)
      have hd_trim : polyTrim d = d := polyTrim_polySubZ_s5 q₁ q₂
      let m := d.length - 1
      have hpos : 0 < d.length := by
        cases hd : d with
        | nil => rw [hd] at hd_trim hne; exact absurd hd_trim hne
        | cons _ _ => simp
      have hm_ne : polyCoeff d m ≠ 0 := hlast d hd_trim (by rw [← hd_trim]; exact hne)
      have hm_ge : ∀ j : Nat, m < j → polyCoeff d j = 0 := fun j hj =>
        polyCoeff_eq_zero_of_length_le_s5 d j (by omega)
      have hcoeff_lhs : polyCoeff (polyMulZ d (polyXPowSubZ S c)) (m + S) = polyCoeff d m := by
        rw [polyCoeff_mul_polyXPowSubZ_s5 d hS c (m + S)]
        have hgeS : ¬ (m + S < S) := by omega
        have h0 : polyCoeff d (m + S) = 0 := hm_ge (m + S) (by omega)
        rw [if_neg hgeS, show m + S - S = m by omega, h0]
        omega
      have hcoeff_rhs : polyCoeff s (m + S) = 0 := by
        dsimp only [s]
        rw [polyCoeff_polySubZ_s5, polyCoeff_eq_zero_of_length_le_s5 r₂ (m + S) (by omega),
            polyCoeff_eq_zero_of_length_le_s5 r₁ (m + S) (by omega)]
        omega
      rw [hds] at hcoeff_lhs
      exact hm_ne (hcoeff_lhs.symm.trans hcoeff_rhs)
  have hq_eq : polyTrim q₁ = polyTrim q₂ := by
    apply (polyTrim_eq_iff_s5 _ _).mpr; intro i
    have h0 : polyCoeff d i = 0 := by
      rw [← polyCoeff_polyTrim_s5 d i, hd_nil, polyCoeff_nil_s5]
    dsimp only [d] at h0
    rw [polyCoeff_polySubZ_s5] at h0
    omega
  have hs_nil : polyTrim s = [] := by
    rw [← hds]
    change polyTrim (polyMulZ d (polyXPowSubZ S c)) = polyTrim []
    apply (polyTrim_eq_iff_s5 _ _).mpr; intro i
    rw [← polyCoeff_polyMulZ_trim_left, hd_nil, polyCoeff_polyMulZ_nil_left, polyCoeff_nil_s5]
  have hr_eq : polyTrim r₁ = polyTrim r₂ := by
    apply (polyTrim_eq_iff_s5 _ _).mpr; intro i
    have h0 : polyCoeff s i = 0 := by
      rw [← polyCoeff_polyTrim_s5 s i, hs_nil, polyCoeff_nil_s5]
    dsimp only [s] at h0
    rw [polyCoeff_polySubZ_s5] at h0
    omega
  exact ⟨hq_eq, hr_eq⟩

private theorem divRem_of_eq_s5 {S : Nat} (hS : 1 ≤ S) (c : Int) {p q r : IntPoly}
    (hr : r.length ≤ S) (heq : polyAddZ (polyMulZ q (polyXPowSubZ S c)) r = polyTrim p) :
    (polyDivRemXPowSubZ S hS c p).2 = polyTrim r := by
  have hsp := polyDivRemXPowSubZ_spec_s5 S hS c p
  have heq' : polyAddZ (polyMulZ (polyDivRemXPowSubZ S hS c p).1 (polyXPowSubZ S c))
      (polyDivRemXPowSubZ S hS c p).2 =
      polyAddZ (polyMulZ q (polyXPowSubZ S c)) r := hsp.1.trans heq.symm
  have hu := polyDivRemXPowSubZ_unique_s5 S hS c hsp.2.1 hr heq'
  rw [← hsp.2.2]
  exact hu.2

private theorem divRem_add_s5 {S : Nat} (hS : 1 ≤ S) (c : Int) (p q : IntPoly) :
    (polyDivRemXPowSubZ S hS c (polyAddZ p q)).2 =
      polyAddZ (polyDivRemXPowSubZ S hS c p).2 (polyDivRemXPowSubZ S hS c q).2 := by
  have hp := polyDivRemXPowSubZ_spec_s5 S hS c p
  have hq := polyDivRemXPowSubZ_spec_s5 S hS c q
  have hr_len : (polyAddZ (polyDivRemXPowSubZ S hS c p).2 (polyDivRemXPowSubZ S hS c q).2).length ≤ S := by
    have hp2 := hp.2.1
    have hq2 := hq.2.1
    have hvan : ∀ i, S ≤ i → polyCoeff (polyAddZ (polyDivRemXPowSubZ S hS c p).2 (polyDivRemXPowSubZ S hS c q).2) i = 0 := by
      intro i hi
      rw [polyCoeff_polyAddZ_s5, polyCoeff_eq_zero_of_length_le_s5 _ i (by omega),
          polyCoeff_eq_zero_of_length_le_s5 _ i (by omega)]
      rfl
    clear hp hq
    let z := polyAddZ (polyDivRemXPowSubZ S hS c p).2 (polyDivRemXPowSubZ S hS c q).2
    have hzt : polyTrim z = z := polyTrim_polyAddZ_s5 _ _
    have haux : ∀ (w : IntPoly) (m : Nat), 1 ≤ m → polyTrim w = w → (∀ i, m ≤ i → polyCoeff w i = 0) → w.length ≤ m := by
      intro w
      induction w with
      | nil => intro _ _ _ _; simp
      | cons x xs ihw =>
        intro m hmpos hwt hm
        cases m with
        | zero => omega
        | succ m' =>
          have hxs_trim : polyTrim xs = xs := by
            dsimp only [polyTrim] at hwt
            by_cases h1 : (polyTrim xs).isEmpty && x == 0
            · rw [if_pos h1] at hwt; cases hwt
            · rw [if_neg h1] at hwt; injection hwt
          have hxs0 : ∀ i, m' ≤ i → polyCoeff xs i = 0 := fun i hi => by
            simpa [polyCoeff_cons_succ_s5] using hm (i + 1) (by omega)
          cases m' with
          | zero =>
            cases xs with
            | nil => simp
            | cons y ys =>
              exfalso
              have hlen_aux : ∀ u : IntPoly, polyTrim u = u → (∀ i, 0 ≤ i → polyCoeff u i = 0) → u = [] := by
                intro u; induction u with
                | nil => intro _ _; rfl
                | cons a as iha =>
                  intro hut hu0
                  have ha0 : a = 0 := by simpa [polyCoeff] using hu0 0 (Nat.le_refl 0)
                  have has_trim : polyTrim as = as := by
                    dsimp only [polyTrim] at hut
                    by_cases h1 : (polyTrim as).isEmpty && a == 0
                    · rw [if_pos h1] at hut; cases hut
                    · rw [if_neg h1] at hut; injection hut
                  have has0 : ∀ i, 0 ≤ i → polyCoeff as i = 0 := fun i _ => by
                    simpa [polyCoeff_cons_succ_s5] using hu0 (i + 1) (Nat.zero_le _)
                  have hnil := iha has_trim has0
                  subst hnil; subst ha0; simp [polyTrim] at hut
              have hnil := hlen_aux (y :: ys) hxs_trim hxs0
              simp at hnil
          | succ m'' =>
            have hle := ihw (m'' + 1) (by omega) hxs_trim hxs0
            simp; omega
    exact haux z S hS hzt hvan
  have heq : polyAddZ
      (polyMulZ (polyAddZ (polyDivRemXPowSubZ S hS c p).1 (polyDivRemXPowSubZ S hS c q).1) (polyXPowSubZ S c))
      (polyAddZ (polyDivRemXPowSubZ S hS c p).2 (polyDivRemXPowSubZ S hS c q).2) =
      polyTrim (polyAddZ p q) := by
    rw [polyMulZ_add_left_s5, polyTrim_polyAddZ_s5]
    apply polyEq_of_coeff_s5 (polyTrim_polyAddZ_s5 _ _) (polyTrim_polyAddZ_s5 _ _)
    intro i
    have hpi := congrArg (fun x => polyCoeff x i) hp.1
    have hqi := congrArg (fun x => polyCoeff x i) hq.1
    simp only [polyCoeff_polyAddZ_s5, polyCoeff_polyTrim_s5] at hpi hqi ⊢
    omega
  rw [divRem_of_eq_s5 hS c hr_len heq, polyTrim_polyAddZ_s5]

private theorem polyScaleZ_length_le_s5 (c : Int) (p : IntPoly) :
    (polyScaleZ c p).length ≤ p.length := by
  dsimp only [polyScaleZ]
  by_cases hc : c == 0
  · rw [if_pos hc]; simp
  · rw [if_neg hc]; exact Nat.le_trans (polyTrim_length_le_s5 _) (by simp)

private theorem divRem_scale_s5 {S : Nat} (hS : 1 ≤ S) (c a : Int) (p : IntPoly) :
    (polyDivRemXPowSubZ S hS c (polyScaleZ a p)).2 =
      polyScaleZ a (polyDivRemXPowSubZ S hS c p).2 := by
  have hp := polyDivRemXPowSubZ_spec_s5 S hS c p
  have hr_len : (polyScaleZ a (polyDivRemXPowSubZ S hS c p).2).length ≤ S :=
    Nat.le_trans (polyScaleZ_length_le_s5 a _) hp.2.1
  have heq : polyAddZ (polyMulZ (polyScaleZ a (polyDivRemXPowSubZ S hS c p).1) (polyXPowSubZ S c))
      (polyScaleZ a (polyDivRemXPowSubZ S hS c p).2) = polyTrim (polyScaleZ a p) := by
    rw [polyMulZ_scale_left_s5, polyTrim_polyScaleZ_s5]
    apply polyEq_of_coeff_s5 (polyTrim_polyAddZ_s5 _ _) (polyTrim_polyScaleZ_s5 _ _)
    intro i
    have hpi := congrArg (fun x => polyCoeff x i) hp.1
    simp only [polyCoeff_polyAddZ_s5, polyCoeff_polyScaleZ_s5, polyCoeff_polyTrim_s5] at hpi ⊢
    rw [← Int.mul_add, hpi]
  rw [divRem_of_eq_s5 hS c hr_len heq, polyTrim_polyScaleZ_s5]

private theorem divRem_mul_left_s5 {S : Nat} (hS : 1 ≤ S) (c : Int) (p q : IntPoly) :
    (polyDivRemXPowSubZ S hS c (polyMulZ p q)).2 =
      (polyDivRemXPowSubZ S hS c (polyMulZ (polyDivRemXPowSubZ S hS c p).2 q)).2 := by
  have hsp := polyDivRemXPowSubZ_spec_s5 S hS c p
  have hrq := polyDivRemXPowSubZ_spec_s5 S hS c (polyMulZ (polyDivRemXPowSubZ S hS c p).2 q)
  have heq : polyAddZ
      (polyMulZ (polyAddZ (polyMulZ (polyDivRemXPowSubZ S hS c p).1 q)
        (polyDivRemXPowSubZ S hS c (polyMulZ (polyDivRemXPowSubZ S hS c p).2 q)).1)
        (polyXPowSubZ S c))
      (polyDivRemXPowSubZ S hS c (polyMulZ (polyDivRemXPowSubZ S hS c p).2 q)).2 =
      polyTrim (polyMulZ p q) := by
    rw [polyMulZ_add_left_s5, polyAddZ_assoc_s5, hrq.1, polyTrim_polyMulZ_s5, polyMulZ_assoc_s5,
        polyMulZ_comm_s5 q (polyXPowSubZ S c), ← polyMulZ_assoc_s5, ← polyMulZ_add_left_s5, hsp.1,
        polyMulZ_comm_s5 (polyTrim p) q,
        polyEq_of_coeff_s5 (polyTrim_polyMulZ_s5 _ _) (polyTrim_polyMulZ_s5 _ _) (polyCoeff_polyMulZ_trim_right q p),
        polyMulZ_comm_s5 q p, polyTrim_polyMulZ_s5]
  have hres := divRem_of_eq_s5 hS c hrq.2.1 heq
  rw [hrq.2.2] at hres
  exact hres

private theorem divRem_mul_right_s5 {S : Nat} (hS : 1 ≤ S) (c : Int) (p q : IntPoly) :
    (polyDivRemXPowSubZ S hS c (polyMulZ p q)).2 =
      (polyDivRemXPowSubZ S hS c (polyMulZ p (polyDivRemXPowSubZ S hS c q).2)).2 := by
  rw [polyMulZ_comm_s5 p q, polyMulZ_comm_s5 p _, divRem_mul_left_s5 hS c q p, polyMulZ_comm_s5]

private theorem divRem_rem_eq_self_s5 {S : Nat} (hS : 1 ≤ S) (c : Int) {r : IntPoly} (hr : r.length ≤ S) :
    (polyDivRemXPowSubZ S hS c r).2 = polyTrim r := by
  unfold polyDivRemXPowSubZ; rw [dif_pos hr]

private theorem sumR_pos_of_mem {b0 : Block} {rest : List Block}
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) : 1 ≤ sumR (b0 :: rest) := by
  have hb0 := hall b0 (List.mem_cons_self _ _)
  change 1 ≤ b0.r + sumR rest
  omega

private theorem sumRE_pos_of_mem_s5 {b0 : Block} {rest : List Block}
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) : 1 ≤ sumRE (b0 :: rest) := by
  have hb0 := hall b0 (List.mem_cons_self _ _)
  change 1 ≤ (b0.r + b0.e) + sumRE rest
  omega

private theorem sumR_le_sumRE_s5 (bs : List Block) : sumR bs ≤ sumRE bs := by
  induction bs with
  | nil => simp [sumR, sumRE]
  | cons b rest ih => simp only [sumR, sumRE]; omega

private theorem sumR_lt_sumRE_of_mem_s5 {b0 : Block} {rest : List Block}
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) : sumR (b0 :: rest) < sumRE (b0 :: rest) := by
  have hb0 := hall b0 (List.mem_cons_self _ _)
  have hle := sumR_le_sumRE_s5 rest
  change b0.r + sumR rest < (b0.r + b0.e) + sumRE rest
  omega

private theorem d_signed_ne_zero_s5 {k S : Nat} (_hk : 1 ≤ k) (_hS : 1 ≤ S) :
    ((2 ^ k : Int) - (3 ^ S : Int)) ≠ 0 := by
  intro heq
  have hpow_cast : ∀ (a n : Nat), ((a ^ n : Nat) : Int) = (a : Int) ^ n := fun a n => by
    induction n with
    | zero => rfl
    | succ m ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
  have hsub : ((2 ^ k : Nat) : Int) = ((3 ^ S : Nat) : Int) := by
    rw [hpow_cast, hpow_cast]; change (2 ^ k : Int) = (3 ^ S : Int); omega
  have hnat : (2 ^ k : Nat) = (3 ^ S : Nat) := Int.ofNat.inj hsub
  have h3dvd : 3 ∣ 3 ^ S := by
    have : S = (S - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 3 _
  rw [← hnat] at h3dvd
  have h2n3 : ∀ m : Nat, 2 ^ m % 3 ≠ 0 := fun m => by
    induction m with | zero => decide | succ m ih => rw [Nat.pow_succ]; omega
  have := h2n3 k
  omega

/-! ## Part 1 (`S5-B1a.1`): Exact Monomial-Multiplier Rotation Identity -/

private theorem polyMulZ_zero_right_s5 (p : IntPoly) : polyMulZ p [] = [] := by
  rw [polyMulZ_comm_s5]; rfl

private theorem polyTrim_blockPolyQZ_s5 (k S : Nat) :
    ∀ r : Nat, polyTrim (blockPolyQZ k S r) = blockPolyQZ k S r
  | 0 => rfl
  | _ + 1 => polyTrim_polyAddZ_s5 _ _

private theorem polyTrim_polyQAuxZ_s5 (k S : Nat) :
    ∀ bs : List Block, polyTrim (polyQAuxZ k S bs) = polyQAuxZ k S bs
  | [] => rfl
  | _ :: _ => polyTrim_polyAddZ_s5 _ _

private theorem polyTrim_polyQZ_s5 (bs : List Block) :
    polyTrim (polyQZ bs) = polyQZ bs :=
  polyTrim_polyQAuxZ_s5 (sumRE bs) (sumR bs) bs

private theorem polyTrim_polyMonomialZ_one_s5 (d : Nat) :
    polyTrim (polyMonomialZ d 1) = polyMonomialZ d 1 := by
  dsimp only [polyMonomialZ]
  rw [if_neg (by decide)]
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [List.replicate_succ, List.cons_append] at ih ⊢
    dsimp only [polyTrim]; rw [ih]
    have hne : ¬ ((List.replicate d (0 : Int) ++ [1]).isEmpty && (0 : Int) == 0) := by
      cases List.replicate d (0 : Int) <;> simp
    rw [if_neg hne]

private theorem pow2_int_add_s5 (a b : Nat) :
    (2 : Int) ^ (a + b) = (2 : Int) ^ a * (2 : Int) ^ b := by
  induction b with
  | zero => simp [Int.pow_zero]
  | succ b ih => rw [← Nat.add_assoc, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem neg1_pow_s5 (n : Nat) :
    (-1 : Int) ^ n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ, ih]
    by_cases hn : n % 2 = 0
    · have hn1 : (n + 1) % 2 ≠ 0 := by omega
      rw [if_pos hn, if_neg hn1]; decide
    · have hn1 : (n + 1) % 2 = 0 := by omega
      rw [if_neg hn, if_pos hn1]; decide

private theorem rotateBlocks_succ_right_s5 (n : Nat) (bs : List Block) :
    rotateBlocks (n + 1) bs = rotateOne (rotateBlocks n bs) := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => exact ih (rotateOne bs)

private theorem rotateOne_length_s5 (bs : List Block) :
    (rotateOne bs).length = bs.length := by
  cases bs with
  | nil => rfl
  | cons b rest => simp [rotateOne]

private theorem rotateBlocks_length_s5 (n : Nat) (bs : List Block) :
    (rotateBlocks n bs).length = bs.length := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => exact (ih (rotateOne bs)).trans (rotateOne_length_s5 bs)

private theorem mem_rotateOne_iff_s5 (x : Block) (bs : List Block) :
    x ∈ rotateOne bs ↔ x ∈ bs := by
  cases bs with
  | nil => simp [rotateOne]
  | cons b rest =>
    change x ∈ rest ++ [b] ↔ x ∈ b :: rest
    rw [List.mem_append, List.mem_singleton, List.mem_cons]
    constructor
    · rintro (h | rfl)
      · exact Or.inr h
      · exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr rfl
      · exact Or.inl h

private theorem mem_rotateBlocks_iff_s5 (x : Block) (n : Nat) (bs : List Block) :
    x ∈ rotateBlocks n bs ↔ x ∈ bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => exact (ih (rotateOne bs)).trans (mem_rotateOne_iff_s5 x bs)

private theorem sumR_append_s5 (xs ys : List Block) :
    sumR (xs ++ ys) = sumR xs + sumR ys := by
  induction xs with
  | nil => simp [sumR]
  | cons b rest ih =>
    change b.r + sumR (rest ++ ys) = (b.r + sumR rest) + sumR ys
    rw [ih]; omega

private theorem sumRE_append_s5 (xs ys : List Block) :
    sumRE (xs ++ ys) = sumRE xs + sumRE ys := by
  induction xs with
  | nil => simp [sumRE]
  | cons b rest ih =>
    change (b.r + b.e) + sumRE (rest ++ ys) = ((b.r + b.e) + sumRE rest) + sumRE ys
    rw [ih]; omega

private theorem polyQAuxZ_append_singleton (k S : Nat) (b0 : Block) :
    ∀ rest : List Block,
      polyQAuxZ k S (rest ++ [b0]) =
        polyAddZ
          (polyMulZ (polyMonomialZ (k * b0.r) 1) (polyQAuxZ k S rest))
          (polyMulZ (polyMonomialZ (S * sumRE rest) 1) (blockPolyQZ k S b0.r))
  | [] => by
      simp only [List.nil_append, polyQAuxZ, sumR, sumRE, Nat.mul_zero]
      have h1 : polyMonomialZ 0 1 = [1] := rfl
      rw [h1, polyMulZ_zero_right_s5, polyMulZ_zero_right_s5, polyAddZ_zero_right_s5,
          polyAddZ_zero_left_s5, polyMulZ_one_left_s5]
  | b :: rest => by
      have ih := polyQAuxZ_append_singleton k S b0 rest
      change polyAddZ (polyMulZ (polyMonomialZ (k * sumR (rest ++ [b0])) 1) (blockPolyQZ k S b.r))
          (polyMulZ (polyMonomialZ (S * (b.r + b.e)) 1) (polyQAuxZ k S (rest ++ [b0]))) =
        polyAddZ (polyMulZ (polyMonomialZ (k * b0.r) 1)
            (polyAddZ (polyMulZ (polyMonomialZ (k * sumR rest) 1) (blockPolyQZ k S b.r))
              (polyMulZ (polyMonomialZ (S * (b.r + b.e)) 1) (polyQAuxZ k S rest))))
          (polyMulZ (polyMonomialZ (S * ((b.r + b.e) + sumRE rest)) 1) (blockPolyQZ k S b0.r))
      rw [ih, sumR_append_s5]
      have hs0 : sumR [b0] = b0.r := by simp [sumR]
      rw [hs0, Nat.mul_add, Nat.add_comm (k * sumR rest) (k * b0.r),
          ← polyMulZ_monomial_one_add_s5 (k * b0.r) (k * sumR rest),
          polyMulZ_assoc_s5 (polyMonomialZ (k * b0.r) 1) (polyMonomialZ (k * sumR rest) 1),
          polyMulZ_add_right_s5 (polyMonomialZ (S * (b.r + b.e)) 1),
          ← polyMulZ_assoc_s5 (polyMonomialZ (S * (b.r + b.e)) 1) (polyMonomialZ (k * b0.r) 1),
          polyMulZ_monomial_one_add_s5,
          Nat.add_comm (S * (b.r + b.e)) (k * b0.r),
          ← polyMulZ_monomial_one_add_s5 (k * b0.r) (S * (b.r + b.e)),
          polyMulZ_assoc_s5 (polyMonomialZ (k * b0.r) 1) (polyMonomialZ (S * (b.r + b.e)) 1),
          ← polyMulZ_assoc_s5 (polyMonomialZ (S * (b.r + b.e)) 1) (polyMonomialZ (S * sumRE rest) 1),
          polyMulZ_monomial_one_add_s5, ← Nat.mul_add,
          polyMulZ_add_right_s5 (polyMonomialZ (k * b0.r) 1),
          polyAddZ_assoc_s5]

private theorem polyQZ_rotateOne_eq_s5 (b0 : Block) (rest : List Block) :
    let bs := b0 :: rest
    let bs1 := rotateOne bs
    let k := sumRE bs
    let S := sumR bs
    polyMulZ (polyMonomialZ (S * (b0.r + b0.e)) 1) (polyQZ bs1) =
      polyMulZ (polyMonomialZ (k * b0.r) 1) (polyQZ bs) := by
  intro bs bs1 k S
  have hrot : bs1 = rest ++ [b0] := rfl
  have hSR : sumR bs1 = S := sumR_rotateOne bs
  have hSRE : sumRE bs1 = k := sumRE_rotateOne bs
  have hq1 : polyQZ bs1 = polyQAuxZ k S (rest ++ [b0]) := by
    dsimp only [polyQZ]
    rw [hSR, hSRE, hrot]
  rw [hq1, polyQAuxZ_append_singleton k S b0 rest]
  have hq0 : polyQZ bs = polyQAuxZ k S (b0 :: rest) := rfl
  rw [hq0]
  simp only [polyQAuxZ]
  rw [polyMulZ_add_right_s5, polyMulZ_add_right_s5]
  rw [← polyMulZ_assoc_s5 (polyMonomialZ (S * (b0.r + b0.e)) 1) (polyMonomialZ (k * b0.r) 1),
      polyMulZ_monomial_one_add_s5,
      Nat.add_comm (S * (b0.r + b0.e)) (k * b0.r),
      ← polyMulZ_monomial_one_add_s5 (k * b0.r) (S * (b0.r + b0.e)),
      polyMulZ_assoc_s5 (polyMonomialZ (k * b0.r) 1) (polyMonomialZ (S * (b0.r + b0.e)) 1)]
  rw [← polyMulZ_assoc_s5 (polyMonomialZ (S * (b0.r + b0.e)) 1) (polyMonomialZ (S * sumRE rest) 1),
      polyMulZ_monomial_one_add_s5, ← Nat.mul_add]
  have hk_eq : (b0.r + b0.e) + sumRE rest = k := rfl
  rw [hk_eq]
  rw [← polyMulZ_assoc_s5 (polyMonomialZ (k * b0.r) 1) (polyMonomialZ (k * sumR rest) 1),
      polyMulZ_monomial_one_add_s5, ← Nat.mul_add]
  have hS_eq : b0.r + sumR rest = S := rfl
  rw [hS_eq, Nat.mul_comm S k]
  exact polyAddZ_comm_s5 _ _

private theorem polyCoeff_take_ge_s5 :
    ∀ (d : Nat) (p : IntPoly) (i : Nat), d ≤ i → polyCoeff (p.take d) i = 0
  | 0, _, _, _ => by simp [polyCoeff]
  | _ + 1, [], _, _ => by simp [polyCoeff]
  | _ + 1, _ :: _, 0, hi => by omega
  | d' + 1, _ :: p', i' + 1, hi => by
      simp only [List.take]
      rw [polyCoeff_cons_succ_s5]
      exact polyCoeff_take_ge_s5 d' p' i' (by omega)

private theorem polyLength_le_of_vanish_s5 :
    ∀ (S : Nat) (p : IntPoly), polyTrim p = p → (∀ i : Nat, S ≤ i → polyCoeff p i = 0) → p.length ≤ S
  | _, [], _, _ => by simp
  | S, c :: cs, htrim, hvan => by
      have hne : cs ≠ [] → polyTrim cs = cs := by
        intro _
        dsimp only [polyTrim] at htrim
        split at htrim
        · contradiction
        · injection htrim
      cases S with
      | zero =>
        exfalso
        have h0 := hvan 0 (Nat.zero_le 0)
        rw [polyCoeff_cons_zero_s5] at h0
        subst h0
        cases cs with
        | nil => simp [polyTrim] at htrim
        | cons y ys =>
          have hcs_trim : polyTrim (y :: ys) = y :: ys := hne (by simp)
          have hcs_van : ∀ i : Nat, 0 ≤ i → polyCoeff (y :: ys) i = 0 := fun i _ => by
            have := hvan (i + 1) (Nat.zero_le _)
            rwa [polyCoeff_cons_succ_s5] at this
          have hlen := polyLength_le_of_vanish_s5 0 (y :: ys) hcs_trim hcs_van
          simp at hlen
      | succ S' =>
        cases cs with
        | nil => simp
        | cons y ys =>
          have hcs_trim : polyTrim (y :: ys) = y :: ys := hne (by simp)
          have hcs_van : ∀ i : Nat, S' ≤ i → polyCoeff (y :: ys) i = 0 := fun i hi => by
            have := hvan (i + 1) (by omega)
            rwa [polyCoeff_cons_succ_s5] at this
          have hlen := polyLength_le_of_vanish_s5 S' (y :: ys) hcs_trim hcs_van
          exact Nat.succ_le_succ hlen

private theorem divRem_polyTrim_s5 {S : Nat} (hS : 1 ≤ S) (c : Int) (p : IntPoly) :
    (polyDivRemXPowSubZ S hS c (polyTrim p)).2 = (polyDivRemXPowSubZ S hS c p).2 := by
  have hp := polyDivRemXPowSubZ_spec_s5 S hS c p
  have heq : polyAddZ (polyMulZ (polyDivRemXPowSubZ S hS c p).1 (polyXPowSubZ S c))
      (polyDivRemXPowSubZ S hS c p).2 = polyTrim (polyTrim p) := by
    rw [polyTrim_idem_s5]; exact hp.1
  have h := divRem_of_eq_s5 hS c hp.2.1 heq
  rw [hp.2.2] at h; exact h

private theorem divRem_mul_polyMonomialZ_S_s5 (S : Nat) (hS : 1 ≤ S) (c : Int) (p : IntPoly) :
    (polyDivRemXPowSubZ S hS c (polyMulZ (polyMonomialZ S 1) p)).2 =
      (polyDivRemXPowSubZ S hS c (polyScaleZ c p)).2 := by
  have hsp := polyDivRemXPowSubZ_spec_s5 S hS c (polyScaleZ c p)
  have heq : polyAddZ (polyMulZ (polyAddZ p (polyDivRemXPowSubZ S hS c (polyScaleZ c p)).1) (polyXPowSubZ S c))
      (polyDivRemXPowSubZ S hS c (polyScaleZ c p)).2 =
      polyTrim (polyMulZ (polyMonomialZ S 1) p) := by
    rw [polyMulZ_add_left_s5, polyAddZ_assoc_s5, hsp.1, polyTrim_polyScaleZ_s5]
    apply polyEq_of_coeff_s5 (polyTrim_polyAddZ_s5 _ _) (polyTrim_idem_s5 _)
    intro i
    rw [polyCoeff_polyAddZ_s5, polyCoeff_mul_polyXPowSubZ_s5 p hS c i, polyCoeff_polyScaleZ_s5,
        polyCoeff_polyTrim_s5, polyMulZ_comm_s5, polyCoeff_mul_polyMonomialZ_one_s5]
    omega
  have hres := divRem_of_eq_s5 hS c hsp.2.1 heq
  rw [hsp.2.2] at hres
  exact hres

private theorem divRem_mul_polyMonomialZ_mul_S_s5 (S : Nat) (hS : 1 ≤ S) (c : Int) :
    ∀ (m : Nat) (p : IntPoly),
      (polyDivRemXPowSubZ S hS c (polyMulZ (polyMonomialZ (S * m) 1) p)).2 =
        (polyDivRemXPowSubZ S hS c (polyScaleZ (c ^ m) p)).2
  | 0, p => by
      simp only [Nat.mul_zero, Int.pow_zero]
      have h1 : polyMonomialZ 0 1 = [1] := rfl
      rw [h1, polyMulZ_one_left_s5]
      have hsc : polyScaleZ 1 p = polyTrim p := by
        apply polyEq_of_coeff_s5 (polyTrim_polyScaleZ_s5 _ _) (polyTrim_idem_s5 _)
        intro i; rw [polyCoeff_polyScaleZ_s5, polyCoeff_polyTrim_s5, Int.one_mul]
      rw [hsc, divRem_polyTrim_s5]
  | m + 1, p => by
      have ih := divRem_mul_polyMonomialZ_mul_S_s5 S hS c m p
      have hmul : S * (m + 1) = S + S * m := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hmul, ← polyMulZ_monomial_one_add_s5 S (S * m), polyMulZ_assoc_s5,
          divRem_mul_polyMonomialZ_S_s5 S hS c,
          divRem_scale_s5, ih, ← divRem_scale_s5, polyScaleZ_comp_s5]
      have hp : c ^ (m + 1) = c ^ m * c := Int.pow_succ c m
      rw [hp, Int.mul_comm c (c ^ m)]

private theorem divRem_mul_polyMonomialZ_lt_S_s5 (S : Nat) (hS : 1 ≤ S) (rho : Nat) (hrho : rho < S)
    (P : IntPoly) (hP : P.length ≤ S) (i : Nat) (hi : i < S) :
    polyCoeff (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyMonomialZ rho 1) P)).2 i =
      if rho ≤ i then polyCoeff P (i - rho) else 2 * polyCoeff P (i + S - rho) := by
  let lo := P.take (S - rho)
  let hi_p := P.drop (S - rho)
  let R := polyAddZ (polyMulZ (polyMonomialZ rho 1) lo) (polyScaleZ 2 hi_p)
  have hR_van : ∀ j : Nat, S ≤ j → polyCoeff R j = 0 := by
    intro j hj
    dsimp only [R]
    rw [polyCoeff_polyAddZ_s5, polyMulZ_comm_s5, polyCoeff_mul_polyMonomialZ_one_s5,
        polyCoeff_polyScaleZ_s5]
    have hj_nlt : ¬ (j < rho) := by omega
    rw [if_neg hj_nlt]
    have hlo0 : polyCoeff lo (j - rho) = 0 := polyCoeff_take_ge_s5 (S - rho) P (j - rho) (by omega)
    have hhi0 : polyCoeff hi_p j = 0 := by
      dsimp only [hi_p]
      have := polyCoeff_drop_s5 (S - rho) P (j + (S - rho)) (by omega)
      rw [show j + (S - rho) - (S - rho) = j by omega] at this
      rw [this]
      exact polyCoeff_eq_zero_of_length_le_s5 P (j + (S - rho)) (by omega)
    rw [hlo0, hhi0]; omega
  have hR_len : R.length ≤ S := polyLength_le_of_vanish_s5 S R (polyTrim_polyAddZ_s5 _ _) hR_van
  have heq : polyAddZ (polyMulZ hi_p (polyXPowSubZ S 2)) R =
      polyTrim (polyMulZ (polyMonomialZ rho 1) P) := by
    apply polyEq_of_coeff_s5 (polyTrim_polyAddZ_s5 _ _) (polyTrim_idem_s5 _)
    intro j
    dsimp only [R]
    rw [polyCoeff_polyAddZ_s5, polyCoeff_mul_polyXPowSubZ_s5 hi_p hS 2 j,
        polyCoeff_polyAddZ_s5, polyMulZ_comm_s5, polyCoeff_mul_polyMonomialZ_one_s5,
        polyCoeff_polyScaleZ_s5, polyCoeff_polyTrim_s5, polyMulZ_comm_s5,
        polyCoeff_mul_polyMonomialZ_one_s5]
    by_cases hjS : j < S
    · rw [if_pos hjS]
      by_cases hjr : j < rho
      · rw [if_pos hjr, if_pos hjr]; omega
      · rw [if_neg hjr, if_neg hjr]
        have hlo : polyCoeff lo (j - rho) = polyCoeff P (j - rho) :=
          polyCoeff_take_s5 (S - rho) P (j - rho) (by omega)
        rw [hlo]; omega
    · have hj_nr : ¬ (j < rho) := by omega
      rw [if_neg hjS, if_neg hj_nr]
      have hhi_j : polyCoeff hi_p j = 0 := by
        dsimp only [hi_p]
        have := polyCoeff_drop_s5 (S - rho) P (j + (S - rho)) (by omega)
        rw [show j + (S - rho) - (S - rho) = j by omega] at this
        rw [this]
        exact polyCoeff_eq_zero_of_length_le_s5 P (j + (S - rho)) (by omega)
      have hhi_sub : polyCoeff hi_p (j - S) = polyCoeff P (j - rho) := by
        dsimp only [hi_p]
        have := polyCoeff_drop_s5 (S - rho) P (j - rho) (by omega)
        rw [show j - rho - (S - rho) = j - S by omega] at this
        exact this
      have hlo0 : polyCoeff lo (j - rho) = 0 :=
        polyCoeff_take_ge_s5 (S - rho) P (j - rho) (by omega)
      rw [hhi_j, hhi_sub, hlo0]; omega
  have hrem := divRem_of_eq_s5 hS 2 hR_len heq
  rw [hrem, polyCoeff_polyTrim_s5]
  dsimp only [R]
  rw [polyCoeff_polyAddZ_s5, polyMulZ_comm_s5, polyCoeff_mul_polyMonomialZ_one_s5,
      polyCoeff_polyScaleZ_s5]
  have hhi_i : polyCoeff hi_p i = polyCoeff P (i + S - rho) := by
    dsimp only [hi_p]
    have := polyCoeff_drop_s5 (S - rho) P (i + S - rho) (by omega)
    rw [show i + S - rho - (S - rho) = i by omega] at this
    exact this
  by_cases hri : rho ≤ i
  · have hnlt : ¬ (i < rho) := by omega
    rw [if_pos hri, if_neg hnlt, polyCoeff_take_s5 (S - rho) P (i - rho) (by omega), hhi_i]
    have hP0 : polyCoeff P (i + S - rho) = 0 :=
      polyCoeff_eq_zero_of_length_le_s5 P (i + S - rho) (by omega)
    rw [hP0]; omega
  · have hlt : i < rho := by omega
    rw [if_neg hri, if_pos hlt, hhi_i]; omega

private theorem divRem_mul_polyMonomialZ_coeff_s5 (S : Nat) (hS : 1 ≤ S) (d : Nat)
    (P : IntPoly) (hP : P.length ≤ S) (i : Nat) (hi : i < S) :
    polyCoeff (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyMonomialZ d 1) P)).2 i =
      if d % S ≤ i then (2 : Int) ^ (d / S) * polyCoeff P (i - d % S)
      else (2 : Int) ^ (d / S + 1) * polyCoeff P (i + S - d % S) := by
  have hd_eq : S * (d / S) + d % S = d := Nat.div_add_mod d S
  have hmod_lt : d % S < S := Nat.mod_lt d hS
  rw [← hd_eq, ← polyMulZ_monomial_one_add_s5 (S * (d / S)) (d % S), polyMulZ_assoc_s5,
      divRem_mul_polyMonomialZ_mul_S_s5 S hS 2 (d / S),
      divRem_scale_s5, polyCoeff_polyScaleZ_s5,
      divRem_mul_polyMonomialZ_lt_S_s5 S hS (d % S) hmod_lt P hP i hi]
  simp only [Nat.mul_add_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_add,
      Nat.mod_eq_of_lt hmod_lt, Nat.mul_add_div hS, Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
  by_cases hle : d % S ≤ i
  · rw [if_pos hle, if_pos hle]
  · rw [if_neg hle, if_neg hle, Int.pow_succ, Int.mul_assoc]

private def polyPowZ_s5_aux : IntPoly → Nat → IntPoly
  | _, 0 => [1]
  | X, m + 1 => polyMulZ X (polyPowZ_s5_aux X m)

private theorem polyPowZ_s5_monomial (d : Nat) :
    ∀ m : Nat, polyPowZ_s5_aux (polyMonomialZ d 1) m = polyMonomialZ (d * m) 1
  | 0 => rfl
  | m + 1 => by
      simp only [polyPowZ_s5_aux]
      rw [polyPowZ_s5_monomial d m, polyMulZ_monomial_one_add_s5,
          show d + d * m = d * (m + 1) by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]]

private theorem powDiffQuotZ_mul_sub_proof_s5 (X : IntPoly) (c : Int) :
    ∀ m : Nat,
      polyMulZ (powDiffQuotZ X c m) (polySubZ X [c]) =
        polySubZ (polyPowZ_s5_aux X m) [c ^ m]
  | 0 => by
      simp only [powDiffQuotZ, polyPowZ_s5_aux, polyMulZ_zero_left_s5, Int.pow_zero]
      apply polyEq_of_coeff_s5 rfl (polyTrim_polySubZ_s5 _ _)
      intro i; rw [polyCoeff_polySubZ_s5, polyCoeff_nil_s5]; omega
  | m + 1 => by
      simp only [powDiffQuotZ, polyPowZ_s5_aux]
      rw [polyMulZ_add_left_s5, polyMulZ_scale_left_s5, polyMulZ_one_left_s5,
          polyMulZ_assoc_s5, powDiffQuotZ_mul_sub_proof_s5 X c m,
          polyMulZ_sub_right_s5]
      apply polyEq_of_coeff_s5 (polyTrim_polyAddZ_s5 _ _) (polyTrim_polySubZ_s5 _ _)
      intro i
      rw [polyCoeff_polyAddZ_s5, polyCoeff_polyScaleZ_s5, polyCoeff_polySubZ_s5,
          polyCoeff_polyTrim_s5, polyCoeff_polySubZ_s5, polyCoeff_polySubZ_s5]
      have hmul_sing : ∀ (p : IntPoly) (a : Int) (j : Nat), polyCoeff (polyMulZ p [a]) j = a * polyCoeff p j := by
        intro p a j
        rw [polyMulZ_comm_s5]
        cases j with
        | zero => rw [(polyCoeff_polyMulZ_cons a [] p).1]
        | succ j' => rw [(polyCoeff_polyMulZ_cons a [] p).2 j', polyCoeff_polyMulZ_nil_left, Int.add_zero]
      rw [hmul_sing X (c ^ m) i]
      cases i with
      | zero =>
        simp only [polyCoeff_cons_zero_s5, Int.pow_succ, Int.mul_sub]
        omega
      | succ _ =>
        simp only [polyCoeff_cons_succ_s5, polyCoeff_nil_s5, Int.sub_zero]
        omega

private theorem canonical_P_eq_scale_barA_s5 {k S : Nat} (hS : 1 ≤ S)
    {A B Q : IntPoly}
    (hAB : polyAddZ (polyMulZ A (polyXPowSubZ k 3)) (polyMulZ B (polyXPowSubZ S 2)) = Q) :
    let AD := powDiffQuotZ (polyMonomialZ k 1) 3 S
    (polyDivRemXPowSubZ S hS 2 (polyMulZ AD Q)).2 =
      polyScaleZ ((2 ^ k : Int) - (3 ^ S : Int)) (polyDivRemXPowSubZ S hS 2 A).2 := by
  intro AD
  let Q2 := powDiffQuotZ (polyMonomialZ S 1) 2 k
  let D_signed : Int := (2 ^ k : Int) - (3 ^ S : Int)
  have hAD_mul : polyMulZ AD (polyXPowSubZ k 3) =
      polySubZ (polyMonomialZ (k * S) 1) [3 ^ S] := by
    have h := powDiffQuotZ_mul_sub_proof_s5 (polyMonomialZ k 1) 3 S
    rw [polyPowZ_s5_monomial] at h
    exact h
  have hQ2_mul : polyMulZ Q2 (polyXPowSubZ S 2) =
      polySubZ (polyMonomialZ (S * k) 1) [2 ^ k] := by
    have h := powDiffQuotZ_mul_sub_proof_s5 (polyMonomialZ S 1) 2 k
    rw [polyPowZ_s5_monomial] at h
    exact h
  have hAD_decomp : polyMulZ AD (polyXPowSubZ k 3) =
      polyAddZ (polyMulZ Q2 (polyXPowSubZ S 2)) [D_signed] := by
    rw [hAD_mul, hQ2_mul, Nat.mul_comm S k]
    apply polyEq_of_coeff_s5 (polyTrim_polySubZ_s5 _ _) (polyTrim_polyAddZ_s5 _ _)
    intro i
    rw [polyCoeff_polySubZ_s5, polyCoeff_polyAddZ_s5, polyCoeff_polySubZ_s5]
    cases i with
    | zero => simp only [polyCoeff_cons_zero_s5]; dsimp only [D_signed]; omega
    | succ _ => simp only [polyCoeff_cons_succ_s5, polyCoeff_nil_s5]; omega
  have hA_sp := polyDivRemXPowSubZ_spec_s5 S hS 2 A
  let qA := (polyDivRemXPowSubZ S hS 2 A).1
  let barA := (polyDivRemXPowSubZ S hS 2 A).2
  have hbarA_scale_len : (polyScaleZ D_signed barA).length ≤ S :=
    Nat.le_trans (polyScaleZ_length_le_s5 D_signed barA) hA_sp.2.1
  have hQ_mul : polyAddZ
      (polyMulZ (polyAddZ (polyMulZ A Q2) (polyAddZ (polyMulZ AD B) (polyScaleZ D_signed qA)))
        (polyXPowSubZ S 2))
      (polyScaleZ D_signed barA) =
      polyTrim (polyMulZ AD Q) := by
    rw [← hAB, polyMulZ_add_right_s5, polyMulZ_add_left_s5, polyMulZ_add_left_s5]
    apply polyEq_of_coeff_s5 (polyTrim_polyAddZ_s5 _ _) (polyTrim_idem_s5 _)
    intro i
    have hA_eq_i := congrArg (fun p => polyCoeff p i) hA_sp.1
    rw [polyCoeff_polyTrim_s5, polyCoeff_polyAddZ_s5, polyCoeff_polyScaleZ_s5] at *
    have h_m1 : polyCoeff (polyMulZ A (polyMulZ AD (polyXPowSubZ k 3))) i =
        polyCoeff (polyMulZ (polyMulZ A Q2) (polyXPowSubZ S 2)) i +
          D_signed * polyCoeff A i := by
      rw [hAD_decomp, polyMulZ_add_right_s5, polyCoeff_polyAddZ_s5, polyMulZ_assoc_s5]
      have hsc : polyCoeff (polyMulZ A [D_signed]) i = D_signed * polyCoeff A i := by
        rw [polyMulZ_comm_s5]
        cases i with
        | zero => rw [(polyCoeff_polyMulZ_cons D_signed [] A).1]
        | succ i' => rw [(polyCoeff_polyMulZ_cons D_signed [] A).2 i', polyCoeff_polyMulZ_nil_left, Int.add_zero]
      rw [hsc]
    have h_m2 : polyCoeff (polyMulZ AD (polyMulZ A (polyXPowSubZ k 3))) i =
        polyCoeff (polyMulZ A (polyMulZ AD (polyXPowSubZ k 3))) i := by
      rw [← polyMulZ_assoc_s5, polyMulZ_comm_s5 AD A, polyMulZ_assoc_s5]
    have h_m3 : polyCoeff (polyMulZ AD (polyMulZ B (polyXPowSubZ S 2))) i =
        polyCoeff (polyMulZ (polyMulZ AD B) (polyXPowSubZ S 2)) i := by
      rw [polyMulZ_assoc_s5]
    have h_sc_q : polyMulZ (polyScaleZ D_signed qA) (polyXPowSubZ S 2) =
        polyScaleZ D_signed (polyMulZ qA (polyXPowSubZ S 2)) :=
      polyMulZ_scale_left_s5 _ _ _
    simp only [polyCoeff_polyAddZ_s5, polyCoeff_polyScaleZ_s5, polyCoeff_polyTrim_s5]
    have h_dist : D_signed * polyCoeff (polyMulZ qA (polyXPowSubZ S 2)) i +
        D_signed * polyCoeff barA i = D_signed * polyCoeff A i := by
      dsimp only [qA, barA] at hA_eq_i ⊢
      rw [polyCoeff_polyAddZ_s5, polyCoeff_polyTrim_s5] at hA_eq_i
      rw [← Int.mul_add, hA_eq_i]
    rw [h_m2, h_m1, h_m3, h_sc_q, polyCoeff_polyScaleZ_s5]
    omega
  rw [divRem_of_eq_s5 hS 2 hbarA_scale_len hQ_mul, polyTrim_polyScaleZ_s5]

/-- **`S5-B1a.1` (`polyQZ_rotateOne_exact_and_quotient_rotation`)**:
    Exact 1-step cyclic block-rotation identity in `ℤ[U]` and `ℤ[U]/(U^S - 2)` for `Q_{bs}(U)`,
    `P_{bs}(U)`, and canonical quotient `bar_A(U)`. -/
theorem polyQZ_rotateOne_exact_and_quotient_rotation
    (b0 : Block) (rest : List Block)
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) :
    let bs := b0 :: rest
    let bs1 := rotateOne bs
    let k := sumRE bs
    let S := sumR bs
    let hS : 1 ≤ S := sumR_pos_of_mem hall
    let AD := powDiffQuotZ (polyMonomialZ k 1) 3 S
    let P_bs := (polyDivRemXPowSubZ S hS 2 (polyMulZ AD (polyQZ bs))).2
    let P_bs1 := (polyDivRemXPowSubZ S hS 2 (polyMulZ AD (polyQZ bs1))).2
    let q := (k * b0.r) / S
    let rho := (k * b0.r) % S
    (polyMulZ (polyMonomialZ (S * (b0.r + b0.e)) 1) (polyQZ bs1) =
      polyMulZ (polyMonomialZ (k * b0.r) 1) (polyQZ bs)) ∧
    ((polyDivRemXPowSubZ S hS 2 (polyScaleZ ((2 : Int) ^ (b0.r + b0.e)) P_bs1)).2 =
      (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyMonomialZ (k * b0.r) 1) P_bs)).2) ∧
    (∀ i : Nat, i < S →
      ((2 : Int) ^ (b0.r + b0.e)) * polyCoeff P_bs1 i =
        if rho ≤ i then (2 : Int) ^ q * polyCoeff P_bs (i - rho)
        else (2 : Int) ^ (q + 1) * polyCoeff P_bs (i + S - rho)) ∧
    (Nat.gcd k S = 1 →
      ∀ {A B A1 B1 : IntPoly},
        polyAddZ (polyMulZ A (polyXPowSubZ k 3)) (polyMulZ B (polyXPowSubZ S 2)) = polyQZ bs →
        polyAddZ (polyMulZ A1 (polyXPowSubZ k 3)) (polyMulZ B1 (polyXPowSubZ S 2)) = polyQZ bs1 →
        let barA := (polyDivRemXPowSubZ S hS 2 A).2
        let barA1 := (polyDivRemXPowSubZ S hS 2 A1).2
        ∀ i : Nat, i < S →
          ((2 : Int) ^ (b0.r + b0.e)) * polyCoeff barA1 i =
            if rho ≤ i then (2 : Int) ^ q * polyCoeff barA (i - rho)
            else (2 : Int) ^ (q + 1) * polyCoeff barA (i + S - rho)) := by
  intro bs bs1 k S hS AD P_bs P_bs1 q rho
  have h1 : polyMulZ (polyMonomialZ (S * (b0.r + b0.e)) 1) (polyQZ bs1) =
      polyMulZ (polyMonomialZ (k * b0.r) 1) (polyQZ bs) :=
    polyQZ_rotateOne_eq_s5 b0 rest
  have hSR : sumR bs1 = S := sumR_rotateOne bs
  have hSRE : sumRE bs1 = k := sumRE_rotateOne bs
  have h2 : (polyDivRemXPowSubZ S hS 2 (polyScaleZ ((2 : Int) ^ (b0.r + b0.e)) P_bs1)).2 =
      (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyMonomialZ (k * b0.r) 1) P_bs)).2 := by
    have hmul_AD : polyMulZ (polyMonomialZ (S * (b0.r + b0.e)) 1) (polyMulZ AD (polyQZ bs1)) =
        polyMulZ (polyMonomialZ (k * b0.r) 1) (polyMulZ AD (polyQZ bs)) := by
      rw [← polyMulZ_assoc_s5, polyMulZ_comm_s5 (polyMonomialZ (S * (b0.r + b0.e)) 1) AD,
          polyMulZ_assoc_s5, h1, ← polyMulZ_assoc_s5, polyMulZ_comm_s5 AD (polyMonomialZ (k * b0.r) 1),
          polyMulZ_assoc_s5]
    have hrem := congrArg (fun p => (polyDivRemXPowSubZ S hS 2 p).2) hmul_AD
    dsimp only at hrem
    rw [divRem_mul_polyMonomialZ_mul_S_s5 S hS 2 (b0.r + b0.e),
        divRem_scale_s5, divRem_mul_right_s5 hS 2 (polyMonomialZ (k * b0.r) 1) (polyMulZ AD (polyQZ bs))] at hrem
    have hP1_len : P_bs1.length ≤ S := (polyDivRemXPowSubZ_spec_s5 S hS 2 (polyMulZ AD (polyQZ bs1))).2.1
    have hP1_sc_len : (polyScaleZ ((2 : Int) ^ (b0.r + b0.e)) P_bs1).length ≤ S :=
      Nat.le_trans (polyScaleZ_length_le_s5 _ P_bs1) hP1_len
    rw [divRem_rem_eq_self_s5 hS 2 hP1_sc_len, polyTrim_polyScaleZ_s5]
    exact hrem
  have hP_len : P_bs.length ≤ S := (polyDivRemXPowSubZ_spec_s5 S hS 2 (polyMulZ AD (polyQZ bs))).2.1
  have hP1_len : P_bs1.length ≤ S := (polyDivRemXPowSubZ_spec_s5 S hS 2 (polyMulZ AD (polyQZ bs1))).2.1
  have hP1_sc_len : (polyScaleZ ((2 : Int) ^ (b0.r + b0.e)) P_bs1).length ≤ S :=
    Nat.le_trans (polyScaleZ_length_le_s5 _ P_bs1) hP1_len
  have h3 : ∀ i : Nat, i < S →
      ((2 : Int) ^ (b0.r + b0.e)) * polyCoeff P_bs1 i =
        if rho ≤ i then (2 : Int) ^ q * polyCoeff P_bs (i - rho)
        else (2 : Int) ^ (q + 1) * polyCoeff P_bs (i + S - rho) := by
    intro i hi
    have hi_eq := congrArg (fun p => polyCoeff p i) h2
    dsimp only at hi_eq
    rw [divRem_rem_eq_self_s5 hS 2 hP1_sc_len, polyCoeff_polyTrim_s5, polyCoeff_polyScaleZ_s5,
        divRem_mul_polyMonomialZ_coeff_s5 S hS (k * b0.r) P_bs hP_len i hi] at hi_eq
    exact hi_eq
  refine ⟨h1, h2, h3, ?_⟩
  intro _ A B A1 B1 hAB hA1B1 barA barA1 i hi
  have hP_eq : P_bs = polyScaleZ ((2 ^ k : Int) - (3 ^ S : Int)) barA :=
    canonical_P_eq_scale_barA_s5 hS hAB
  have hP1_eq : P_bs1 = polyScaleZ ((2 ^ k : Int) - (3 ^ S : Int)) barA1 :=
    canonical_P_eq_scale_barA_s5 hS hA1B1
  have h3i := h3 i hi
  rw [hP_eq, hP1_eq, polyCoeff_polyScaleZ_s5, polyCoeff_polyScaleZ_s5, polyCoeff_polyScaleZ_s5] at h3i
  have hk_pos : 1 ≤ k := sumRE_pos_of_mem_s5 hall
  have hD_ne : ((2 ^ k : Int) - (3 ^ S : Int)) ≠ 0 := d_signed_ne_zero_s5 hk_pos hS
  by_cases hri : rho ≤ i
  · rw [if_pos hri] at h3i ⊢
    have hfac : ((2 ^ k : Int) - (3 ^ S : Int)) * (((2 : Int) ^ (b0.r + b0.e)) * polyCoeff barA1 i) =
        ((2 ^ k : Int) - (3 ^ S : Int)) * ((2 : Int) ^ q * polyCoeff barA (i - rho)) := by
      calc ((2 ^ k : Int) - (3 ^ S : Int)) * (((2 : Int) ^ (b0.r + b0.e)) * polyCoeff barA1 i)
          = (2 : Int) ^ (b0.r + b0.e) * (((2 ^ k : Int) - (3 ^ S : Int)) * polyCoeff barA1 i) := by
            rw [Int.mul_left_comm]
        _ = (2 : Int) ^ q * (((2 ^ k : Int) - (3 ^ S : Int)) * polyCoeff barA (i - rho)) := h3i
        _ = ((2 ^ k : Int) - (3 ^ S : Int)) * ((2 : Int) ^ q * polyCoeff barA (i - rho)) := by
            rw [Int.mul_left_comm]
    exact Int.eq_of_mul_eq_mul_left hD_ne hfac
  · rw [if_neg hri] at h3i ⊢
    have hfac : ((2 ^ k : Int) - (3 ^ S : Int)) * (((2 : Int) ^ (b0.r + b0.e)) * polyCoeff barA1 i) =
        ((2 ^ k : Int) - (3 ^ S : Int)) * ((2 : Int) ^ (q + 1) * polyCoeff barA (i + S - rho)) := by
      calc ((2 ^ k : Int) - (3 ^ S : Int)) * (((2 : Int) ^ (b0.r + b0.e)) * polyCoeff barA1 i)
          = (2 : Int) ^ (b0.r + b0.e) * (((2 ^ k : Int) - (3 ^ S : Int)) * polyCoeff barA1 i) := by
            rw [Int.mul_left_comm]
        _ = (2 : Int) ^ (q + 1) * (((2 ^ k : Int) - (3 ^ S : Int)) * polyCoeff barA (i + S - rho)) := h3i
        _ = ((2 ^ k : Int) - (3 ^ S : Int)) * ((2 : Int) ^ (q + 1) * polyCoeff barA (i + S - rho)) := by
            rw [Int.mul_left_comm]
    exact Int.eq_of_mul_eq_mul_left hD_ne hfac

/-- **`S5-B1a.1` (`polyQZ_rotateBlocks_exact`)**:
    Iterated `j`-step block-rotation identity in `ℤ[U]` and `ℤ[U]/(U^S - 2)`. -/
theorem polyQZ_rotateBlocks_exact
    (b0 : Block) (rest : List Block) (j : Nat)
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) :
    let bs := b0 :: rest
    let bsj := rotateBlocks j bs
    let k := sumRE bs
    let S := sumR bs
    let hS : 1 ≤ S := sumR_pos_of_mem hall
    let AD := powDiffQuotZ (polyMonomialZ k 1) 3 S
    let P_bs := (polyDivRemXPowSubZ S hS 2 (polyMulZ AD (polyQZ bs))).2
    let P_bsj := (polyDivRemXPowSubZ S hS 2 (polyMulZ AD (polyQZ bsj))).2
    let q := (k * rotSumR j bs) / S
    let rho := (k * rotSumR j bs) % S
    (polyMulZ (polyMonomialZ (S * rotSumRE_s5b1 j bs) 1) (polyQZ bsj) =
      polyMulZ (polyMonomialZ (k * rotSumR j bs) 1) (polyQZ bs)) ∧
    ((polyDivRemXPowSubZ S hS 2 (polyScaleZ ((2 : Int) ^ rotSumRE_s5b1 j bs) P_bsj)).2 =
      (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyMonomialZ (k * rotSumR j bs) 1) P_bs)).2) ∧
    (∀ i : Nat, i < S →
      ((2 : Int) ^ rotSumRE_s5b1 j bs) * polyCoeff P_bsj i =
        if rho ≤ i then (2 : Int) ^ q * polyCoeff P_bs (i - rho)
        else (2 : Int) ^ (q + 1) * polyCoeff P_bs (i + S - rho)) ∧
    (Nat.gcd k S = 1 →
      ∀ {A B Aj Bj : IntPoly},
        polyAddZ (polyMulZ A (polyXPowSubZ k 3)) (polyMulZ B (polyXPowSubZ S 2)) = polyQZ bs →
        polyAddZ (polyMulZ Aj (polyXPowSubZ k 3)) (polyMulZ Bj (polyXPowSubZ S 2)) = polyQZ bsj →
        let barA := (polyDivRemXPowSubZ S hS 2 A).2
        let barAj := (polyDivRemXPowSubZ S hS 2 Aj).2
        ∀ i : Nat, i < S →
          ((2 : Int) ^ rotSumRE_s5b1 j bs) * polyCoeff barAj i =
            if rho ≤ i then (2 : Int) ^ q * polyCoeff barA (i - rho)
            else (2 : Int) ^ (q + 1) * polyCoeff barA (i + S - rho)) := by
  intro bs bsj k S hS AD P_bs P_bsj q rho
  have hrot_eq : ∀ j' : Nat,
      polyMulZ (polyMonomialZ (S * rotSumRE_s5b1 j' bs) 1) (polyQZ (rotateBlocks j' bs)) =
        polyMulZ (polyMonomialZ (k * rotSumR j' bs) 1) (polyQZ bs) := by
    intro j'
    induction j' with
    | zero =>
      simp only [rotSumRE_s5b1, rotSumR, Nat.mul_zero, rotateBlocks]
    | succ j' ih =>
      have hsucc : rotateBlocks (j' + 1) bs = rotateOne (rotateBlocks j' bs) :=
        rotateBlocks_succ_right_s5 j' bs
      cases hcur : rotateBlocks j' bs with
      | nil =>
        have hlen := rotateBlocks_length_s5 j' bs
        rw [hcur] at hlen
        cases hlen
      | cons c0 crest =>
        have hSR_c : sumR (c0 :: crest) = S := by rw [← hcur]; exact sumR_rotateBlocks j' bs
        have hSRE_c : sumRE (c0 :: crest) = k := by rw [← hcur]; exact sumRE_rotateBlocks j' bs
        have hall_c : ∀ b ∈ c0 :: crest, 1 ≤ b.r ∧ 1 ≤ b.e := by
          intro b hb; rw [← hcur, mem_rotateBlocks_iff_s5] at hb; exact hall b hb
        have hstep := (polyQZ_rotateOne_exact_and_quotient_rotation c0 crest hall_c).1
        rw [hSR_c, hSRE_c, ← hcur, ← hsucc] at hstep
        have hhd_re : (rotateBlocks j' bs).headD { r := 0, e := 0, u := 0 } = c0 := by
          rw [hcur]; rfl
        have hre_succ : S * rotSumRE_s5b1 (j' + 1) bs =
            S * rotSumRE_s5b1 j' bs + S * (c0.r + c0.e) := by
          simp only [rotSumRE_s5b1, hhd_re, Nat.mul_add]
        have hr_succ : k * rotSumR (j' + 1) bs = k * rotSumR j' bs + k * c0.r := by
          simp only [rotSumR, hhd_re, Nat.mul_add]
        rw [hre_succ, hr_succ, ← polyMulZ_monomial_one_add_s5 (S * rotSumRE_s5b1 j' bs),
            ← polyMulZ_monomial_one_add_s5 (k * rotSumR j' bs),
            polyMulZ_assoc_s5 (polyMonomialZ (S * rotSumRE_s5b1 j' bs) 1), hstep,
            ← polyMulZ_assoc_s5, polyMulZ_comm_s5 (polyMonomialZ (S * rotSumRE_s5b1 j' bs) 1),
            polyMulZ_assoc_s5, ih, ← polyMulZ_assoc_s5,
            polyMulZ_comm_s5 (polyMonomialZ (k * c0.r) 1) (polyMonomialZ (k * rotSumR j' bs) 1)]
  have h1 := hrot_eq j
  have h2 : (polyDivRemXPowSubZ S hS 2 (polyScaleZ ((2 : Int) ^ rotSumRE_s5b1 j bs) P_bsj)).2 =
      (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyMonomialZ (k * rotSumR j bs) 1) P_bs)).2 := by
    have hmul_AD : polyMulZ (polyMonomialZ (S * rotSumRE_s5b1 j bs) 1) (polyMulZ AD (polyQZ bsj)) =
        polyMulZ (polyMonomialZ (k * rotSumR j bs) 1) (polyMulZ AD (polyQZ bs)) := by
      rw [← polyMulZ_assoc_s5, polyMulZ_comm_s5 (polyMonomialZ (S * rotSumRE_s5b1 j bs) 1) AD,
          polyMulZ_assoc_s5, h1, ← polyMulZ_assoc_s5, polyMulZ_comm_s5 AD (polyMonomialZ (k * rotSumR j bs) 1),
          polyMulZ_assoc_s5]
    have hrem := congrArg (fun p => (polyDivRemXPowSubZ S hS 2 p).2) hmul_AD
    dsimp only at hrem
    rw [divRem_mul_polyMonomialZ_mul_S_s5 S hS 2 (rotSumRE_s5b1 j bs),
        divRem_scale_s5, divRem_mul_right_s5 hS 2 (polyMonomialZ (k * rotSumR j bs) 1) (polyMulZ AD (polyQZ bs))] at hrem
    have hPj_len : P_bsj.length ≤ S := (polyDivRemXPowSubZ_spec_s5 S hS 2 (polyMulZ AD (polyQZ bsj))).2.1
    have hPj_sc_len : (polyScaleZ ((2 : Int) ^ rotSumRE_s5b1 j bs) P_bsj).length ≤ S :=
      Nat.le_trans (polyScaleZ_length_le_s5 _ P_bsj) hPj_len
    rw [divRem_rem_eq_self_s5 hS 2 hPj_sc_len, polyTrim_polyScaleZ_s5]
    exact hrem
  have hP_len : P_bs.length ≤ S := (polyDivRemXPowSubZ_spec_s5 S hS 2 (polyMulZ AD (polyQZ bs))).2.1
  have hPj_len : P_bsj.length ≤ S := (polyDivRemXPowSubZ_spec_s5 S hS 2 (polyMulZ AD (polyQZ bsj))).2.1
  have hPj_sc_len : (polyScaleZ ((2 : Int) ^ rotSumRE_s5b1 j bs) P_bsj).length ≤ S :=
    Nat.le_trans (polyScaleZ_length_le_s5 _ P_bsj) hPj_len
  have h3 : ∀ i : Nat, i < S →
      ((2 : Int) ^ rotSumRE_s5b1 j bs) * polyCoeff P_bsj i =
        if rho ≤ i then (2 : Int) ^ q * polyCoeff P_bs (i - rho)
        else (2 : Int) ^ (q + 1) * polyCoeff P_bs (i + S - rho) := by
    intro i hi
    have hi_eq := congrArg (fun p => polyCoeff p i) h2
    dsimp only at hi_eq
    rw [divRem_rem_eq_self_s5 hS 2 hPj_sc_len, polyCoeff_polyTrim_s5, polyCoeff_polyScaleZ_s5,
        divRem_mul_polyMonomialZ_coeff_s5 S hS (k * rotSumR j bs) P_bs hP_len i hi] at hi_eq
    exact hi_eq
  refine ⟨h1, h2, h3, ?_⟩
  intro _ A B Aj Bj hAB hAjBj barA barAj i hi
  have hP_eq : P_bs = polyScaleZ ((2 ^ k : Int) - (3 ^ S : Int)) barA :=
    canonical_P_eq_scale_barA_s5 hS hAB
  have hPj_eq : P_bsj = polyScaleZ ((2 ^ k : Int) - (3 ^ S : Int)) barAj :=
    canonical_P_eq_scale_barA_s5 hS hAjBj
  have h3i := h3 i hi
  rw [hP_eq, hPj_eq, polyCoeff_polyScaleZ_s5, polyCoeff_polyScaleZ_s5, polyCoeff_polyScaleZ_s5] at h3i
  have hk_pos : 1 ≤ k := sumRE_pos_of_mem_s5 hall
  have hD_ne : ((2 ^ k : Int) - (3 ^ S : Int)) ≠ 0 := d_signed_ne_zero_s5 hk_pos hS
  by_cases hri : rho ≤ i
  · rw [if_pos hri] at h3i ⊢
    have hfac : ((2 ^ k : Int) - (3 ^ S : Int)) * (((2 : Int) ^ rotSumRE_s5b1 j bs) * polyCoeff barAj i) =
        ((2 ^ k : Int) - (3 ^ S : Int)) * ((2 : Int) ^ q * polyCoeff barA (i - rho)) := by
      calc ((2 ^ k : Int) - (3 ^ S : Int)) * (((2 : Int) ^ rotSumRE_s5b1 j bs) * polyCoeff barAj i)
          = (2 : Int) ^ rotSumRE_s5b1 j bs * (((2 ^ k : Int) - (3 ^ S : Int)) * polyCoeff barAj i) := by
            rw [Int.mul_left_comm]
        _ = (2 : Int) ^ q * (((2 ^ k : Int) - (3 ^ S : Int)) * polyCoeff barA (i - rho)) := h3i
        _ = ((2 ^ k : Int) - (3 ^ S : Int)) * ((2 : Int) ^ q * polyCoeff barA (i - rho)) := by
            rw [Int.mul_left_comm]
    exact Int.eq_of_mul_eq_mul_left hD_ne hfac
  · rw [if_neg hri] at h3i ⊢
    have hfac : ((2 ^ k : Int) - (3 ^ S : Int)) * (((2 : Int) ^ rotSumRE_s5b1 j bs) * polyCoeff barAj i) =
        ((2 ^ k : Int) - (3 ^ S : Int)) * ((2 : Int) ^ (q + 1) * polyCoeff barA (i + S - rho)) := by
      calc ((2 ^ k : Int) - (3 ^ S : Int)) * (((2 : Int) ^ rotSumRE_s5b1 j bs) * polyCoeff barAj i)
          = (2 : Int) ^ rotSumRE_s5b1 j bs * (((2 ^ k : Int) - (3 ^ S : Int)) * polyCoeff barAj i) := by
            rw [Int.mul_left_comm]
        _ = (2 : Int) ^ (q + 1) * (((2 ^ k : Int) - (3 ^ S : Int)) * polyCoeff barA (i + S - rho)) := h3i
        _ = ((2 ^ k : Int) - (3 ^ S : Int)) * ((2 : Int) ^ (q + 1) * polyCoeff barA (i + S - rho)) := by
            rw [Int.mul_left_comm]
    exact Int.eq_of_mul_eq_mul_left hD_ne hfac

/-! ## Part 2 (`S5-B1a.2`): `U^{S^2}` Divisibility, `2^S` & Mod-3 Reduction, `U = ±1` Evaluations -/

private theorem polyCoeff_blockPolyQZ_lt_s5 {k S : Nat} (hSk : S ≤ k) :
    ∀ (r i : Nat), i < S * r → polyCoeff (blockPolyQZ k S r) i = 0
  | 0, i, hi => by simp at hi
  | r + 1, i, hi => by
      simp only [blockPolyQZ, polyCoeff_polyAddZ_s5, polyCoeff_polyMonomialZ_s5,
          polyMulZ_comm_s5 (polyMonomialZ k 1), polyCoeff_mul_polyMonomialZ_one_s5]
      have hmul : S * (r + 1) = S * r + S := by rw [Nat.mul_add, Nat.mul_one]
      have hne : i ≠ S * (r + 1) := by omega
      rw [if_neg hne]
      by_cases hik : i < k
      · rw [if_pos hik]; omega
      · rw [if_neg hik]
        have hsub_lt : i - k < S * r := by omega
        rw [polyCoeff_blockPolyQZ_lt_s5 hSk r (i - k) hsub_lt]; omega

private theorem polyCoeff_polyQAuxZ_lt_s5 {k S : Nat} (hSk : S ≤ k) :
    ∀ (bs : List Block) (i : Nat), i < S * sumR bs → polyCoeff (polyQAuxZ k S bs) i = 0
  | [], i, hi => by simp [sumR] at hi
  | b :: rest, i, hi => by
      simp only [polyQAuxZ, polyCoeff_polyAddZ_s5,
          polyMulZ_comm_s5 (polyMonomialZ (k * sumR rest) 1),
          polyMulZ_comm_s5 (polyMonomialZ (S * (b.r + b.e)) 1),
          polyCoeff_mul_polyMonomialZ_one_s5]
      have hSR_eq : sumR (b :: rest) = b.r + sumR rest := rfl
      rw [hSR_eq, Nat.mul_add] at hi
      have h1 : (if i < k * sumR rest then 0 else polyCoeff (blockPolyQZ k S b.r) (i - k * sumR rest)) = 0 := by
        by_cases hlt : i < k * sumR rest
        · rw [if_pos hlt]
        · rw [if_neg hlt]
          have hS_le : S * sumR rest ≤ k * sumR rest := Nat.mul_le_mul_right _ hSk
          exact polyCoeff_blockPolyQZ_lt_s5 hSk b.r (i - k * sumR rest) (by omega)
      have h2 : (if i < S * (b.r + b.e) then 0 else polyCoeff (polyQAuxZ k S rest) (i - S * (b.r + b.e))) = 0 := by
        by_cases hlt : i < S * (b.r + b.e)
        · rw [if_pos hlt]
        · rw [if_neg hlt]
          have hre_le : S * b.r ≤ S * (b.r + b.e) := Nat.mul_le_mul_left S (by omega)
          exact polyCoeff_polyQAuxZ_lt_s5 hSk rest (i - S * (b.r + b.e)) (by omega)
      rw [h1, h2]; omega

private theorem polyTrim_eq_shift_drop_s5 (d : Nat) (p : IntPoly)
    (hvan : ∀ i : Nat, i < d → polyCoeff p i = 0) :
    polyTrim p = polyMulZ (polyMonomialZ d 1) (p.drop d) := by
  apply polyEq_of_coeff_s5 (polyTrim_idem_s5 p) (polyTrim_polyMulZ_s5 _ _)
  intro i
  rw [polyCoeff_polyTrim_s5, polyMulZ_comm_s5, polyCoeff_mul_polyMonomialZ_one_s5]
  by_cases hi : i < d
  · rw [if_pos hi, hvan i hi]
  · rw [if_neg hi, polyCoeff_drop_s5 d p i (by omega)]

private theorem powDiffQuotZ_mod3_decomp_s5 (k : Nat) :
    ∀ m : Nat, 1 ≤ m →
      ∃ R : IntPoly,
        powDiffQuotZ (polyMonomialZ k 1) 3 m =
          polyAddZ (polyMonomialZ (k * (m - 1)) 1) (polyScaleZ 3 R)
  | 0, hm => by omega
  | 1, _ => by
      refine ⟨[], ?_⟩
      simp only [powDiffQuotZ, Int.pow_zero, Nat.sub_self, Nat.mul_zero]
      have h0 : polyScaleZ 3 [] = [] := rfl
      have h1 : polyScaleZ 1 (polyMonomialZ 0 1) = polyMonomialZ 0 1 := rfl
      rw [polyMulZ_zero_right_s5, polyAddZ_zero_right_s5, h0, polyAddZ_zero_right_s5]
      rfl
  | m + 2, _ => by
      obtain ⟨Rm, hRm⟩ := powDiffQuotZ_mod3_decomp_s5 k (m + 1) (by omega)
      refine ⟨polyAddZ (polyScaleZ ((3 : Int) ^ m) [1]) (polyMulZ (polyMonomialZ k 1) Rm), ?_⟩
      change polyAddZ (polyScaleZ ((3 : Int) ^ (m + 1)) (polyMonomialZ 0 1))
          (polyMulZ (polyMonomialZ k 1) (powDiffQuotZ (polyMonomialZ k 1) 3 (m + 1))) = _
      rw [hRm, polyMulZ_add_right_s5, polyMulZ_monomial_one_add_s5, polyMulZ_scale_right_s5]
      have hpow : (3 : Int) ^ (m + 1) = 3 * (3 : Int) ^ m := by
        rw [Int.pow_succ, Int.mul_comm]
      have hsc_one : polyScaleZ ((3 : Int) ^ (m + 1)) (polyMonomialZ 0 1) =
          polyScaleZ 3 (polyScaleZ ((3 : Int) ^ m) [1]) := by
        rw [polyScaleZ_comp_s5, hpow]; rfl
      rw [hsc_one, show k + k * (m + 1 - 1) = k * (m + 2 - 1) by
        rw [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_comm]]
      apply polyEq_of_coeff_s5 (polyTrim_polyAddZ_s5 _ _) (polyTrim_polyAddZ_s5 _ _)
      intro i
      simp only [polyCoeff_polyAddZ_s5, polyCoeff_polyScaleZ_s5]
      omega

private theorem gcd_bezout_s5 :
    ∀ b a : Nat, ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int)
  | 0, a => ⟨1, 0, by simp [Nat.gcd_zero_right]⟩
  | b + 1, a => by
      have hlt : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
      obtain ⟨x', y', hxy⟩ := gcd_bezout_s5 (a % (b + 1)) (b + 1)
      have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) :=
        (Nat.gcd_comm a (b + 1)).trans ((Nat.gcd_rec (b + 1) a).trans (Nat.gcd_comm _ _))
      refine ⟨y', x' - ((a / (b + 1) : Nat) : Int) * y', ?_⟩
      have hdiv := Nat.div_add_mod a (b + 1)
      rw [hgcd, ← hxy]
      have h1 : (a : Int) * y' + ((b + 1 : Nat) : Int) * (x' - ((a / (b + 1) : Nat) : Int) * y') =
          ((b + 1 : Nat) : Int) * x' + ((a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int)) * y' := by
        rw [Int.mul_sub, Int.sub_mul, Int.mul_comm (a : Int) y',
            Int.mul_comm ((b + 1 : Nat) : Int) x', Int.mul_assoc]
        omega
      rw [h1]
      have hrem : (a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) = ((a % (b + 1) : Nat) : Int) := by
        omega
      rw [hrem]
termination_by b _ => b

private theorem mod_mul_inj_of_coprime_s5 {k S : Nat} (hS : 1 ≤ S) (hcop : Nat.gcd k S = 1) :
    ∀ a b : Nat, a < S → b < S → (k * a) % S = (k * b) % S → a = b := by
  have hbez : ∀ u v : Nat, 1 ≤ v → Nat.gcd u v = 1 → ∀ z : Nat, v ∣ u * z → v ∣ z := by
    intro u v hvpos hg z hv
    obtain ⟨x, y, hxy⟩ := gcd_bezout_s5 v u
    rw [hg] at hxy
    have hxy1 : (u : Int) * x + (v : Int) * y = 1 := hxy
    have hz : (v : Int) ∣ (z : Int) := by
      rcases hv with ⟨q, hq⟩
      have h1 : (v : Int) ∣ ((u : Int) * (z : Int)) * x := ⟨(q : Int) * x, by
        have hq' : (u : Int) * (z : Int) = (v : Int) * (q : Int) := by omega
        rw [hq']; ac_rfl⟩
      have h2 : (v : Int) ∣ (v : Int) * ((z : Int) * y) := ⟨_, rfl⟩
      have hsum := Int.dvd_add h1 h2
      have heq : (z : Int) = ((u : Int) * (z : Int)) * x + (v : Int) * ((z : Int) * y) := by
        calc (z : Int) = (z : Int) * 1 := (Int.mul_one _).symm
          _ = (z : Int) * ((u : Int) * x + (v : Int) * y) := by rw [hxy1]
          _ = ((u : Int) * (z : Int)) * x + (v : Int) * ((z : Int) * y) := by
              rw [Int.mul_add]; ac_rfl
      rwa [← heq] at hsum
    rcases hz with ⟨q, hq⟩
    refine ⟨q.natAbs, ?_⟩
    have hnn : 0 ≤ q := Classical.byContradiction fun hneg => by
      have hv0 : (0 : Int) ≤ v := by omega
      have hv1 : (1 : Int) ≤ v := by omega
      have hq1 : q ≤ -1 := by omega
      have hle : (v : Int) * q ≤ (v : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hq1 hv0
      have hle2 : (v : Int) * (-1) = - (v : Int) := by omega
      omega
    have hq_eq : (q.natAbs : Int) = q := Int.natAbs_of_nonneg hnn
    exact Int.ofNat.inj (by simpa [hq_eq] using hq)
  intro a b ha hb hmod
  by_cases hab : a ≤ b
  · have hsub_dvd : S ∣ k * (b - a) := by
      rw [Nat.mul_sub_left_distrib]
      have hb_eq := Nat.div_add_mod (k * b) S
      have ha_eq := Nat.div_add_mod (k * a) S
      refine ⟨k * b / S - k * a / S, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    rcases hbez k S hS hcop (b - a) hsub_dvd with ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q' =>
      have hge : S ≤ S * (q' + 1) := Nat.le_mul_of_pos_right S (by omega)
      omega
  · have hsub_dvd : S ∣ k * (a - b) := by
      rw [Nat.mul_sub_left_distrib]
      have ha_eq := Nat.div_add_mod (k * a) S
      have hb_eq := Nat.div_add_mod (k * b) S
      refine ⟨k * a / S - k * b / S, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    rcases hbez k S hS hcop (a - b) hsub_dvd with ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q' =>
      have hge : S ≤ S * (q' + 1) := Nat.le_mul_of_pos_right S (by omega)
      omega

private theorem bezout_mod_surj_s5 {k S : Nat} (hS : 1 ≤ S) (hcop : Nat.gcd k S = 1) :
    ∀ i : Nat, i < S → ∃ t : Nat, t < S ∧ (k * t) % S = i := by
  intro i hi
  obtain ⟨a, b, hab⟩ := gcd_bezout_s5 S k
  rw [hcop] at hab
  let tInt := ((a * (i : Int)) % (S : Int) + (S : Int)) % (S : Int)
  have ht_ge : 0 ≤ tInt := Int.emod_nonneg _ (by omega)
  have ht_lt : tInt < (S : Int) := Int.emod_lt_of_pos _ (by omega)
  refine ⟨tInt.natAbs, by omega, ?_⟩
  have hk_t_eq : ((k * tInt.natAbs : Nat) : Int) % (S : Int) = (i : Int) := by
    have ht_val : (tInt.natAbs : Int) = tInt := Int.natAbs_of_nonneg ht_ge
    rw [Int.natCast_mul, ht_val]
    have ht_mod : tInt % (S : Int) = (a * (i : Int)) % (S : Int) := by
      dsimp only [tInt]
      have hemm : ∀ z : Int, (z % (S : Int)) % (S : Int) = z % (S : Int) :=
        fun z => Int.emod_emod_of_dvd z (Int.dvd_refl _)
      rw [hemm, Int.add_emod, Int.emod_self, Int.add_zero, hemm, hemm]
    have hmod1 : (k : Int) * tInt % (S : Int) = ((k : Int) * (a * (i : Int))) % (S : Int) := by
      rw [Int.mul_emod, ht_mod, ← Int.mul_emod]
    rw [hmod1]
    have hka : (k : Int) * a = 1 - (S : Int) * b := by omega
    rw [← Int.mul_assoc, hka, Int.sub_mul, Int.one_mul, Int.sub_eq_add_neg, Int.add_emod]
    have hS0 : (-((S : Int) * b * (i : Int))) % (S : Int) = 0 := by
      have hdvd : (S : Int) ∣ -((S : Int) * b * (i : Int)) :=
        ⟨-(b * (i : Int)), by rw [Int.mul_neg]; ac_rfl⟩
      exact Int.emod_eq_zero_of_dvd hdvd
    rw [hS0, Int.add_zero, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  omega

private theorem add_mod_cancel_left_s5 {C A B S : Nat} (hC : C < S) (hA : A < S) (hB : B < S)
    (h : (C + A) % S = (C + B) % S) : A = B := by
  by_cases h1 : C + A < S <;> by_cases h2 : C + B < S
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · have h2s : (C + B) % S = C + B - S := by
      have hsub : C + B = S + (C + B - S) := by omega
      calc (C + B) % S = (S + (C + B - S)) % S := congrArg (· % S) hsub
        _ = (C + B - S) % S := Nat.add_mod_left _ _
        _ = C + B - S := Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_of_lt h1, h2s] at h; omega
  · have h1s : (C + A) % S = C + A - S := by
      have hsub : C + A = S + (C + A - S) := by omega
      calc (C + A) % S = (S + (C + A - S)) % S := congrArg (· % S) hsub
        _ = (C + A - S) % S := Nat.add_mod_left _ _
        _ = C + A - S := Nat.mod_eq_of_lt (by omega)
    rw [h1s, Nat.mod_eq_of_lt h2] at h; omega
  · have h1s : (C + A) % S = C + A - S := by
      have hsub : C + A = S + (C + A - S) := by omega
      calc (C + A) % S = (S + (C + A - S)) % S := congrArg (· % S) hsub
        _ = (C + A - S) % S := Nat.add_mod_left _ _
        _ = C + A - S := Nat.mod_eq_of_lt (by omega)
    have h2s : (C + B) % S = C + B - S := by
      have hsub : C + B = S + (C + B - S) := by omega
      calc (C + B) % S = (S + (C + B - S)) % S := congrArg (· % S) hsub
        _ = (C + B - S) % S := Nat.add_mod_left _ _
        _ = C + B - S := Nat.mod_eq_of_lt (by omega)
    rw [h1s, h2s] at h; omega

private theorem rem_blockPolyQZ_isPow2_s5 {k S : Nat} (hS : 1 ≤ S) (hcop : Nat.gcd k S = 1) :
    ∀ (r : Nat), r ≤ S → ∀ i : Nat, i < S →
      ((∃ u : Nat, u < r ∧ (k * u) % S = i) →
        ∃ e : Nat, polyCoeff (polyDivRemXPowSubZ S hS 2 (blockPolyQZ k S r)).2 i = (2 : Int) ^ e) ∧
      ((¬ ∃ u : Nat, u < r ∧ (k * u) % S = i) →
        polyCoeff (polyDivRemXPowSubZ S hS 2 (blockPolyQZ k S r)).2 i = 0)
  | 0, _, i, _ => by
      constructor
      · rintro ⟨_, hu, _⟩; omega
      · intro _; rw [divRem_rem_eq_self_s5 hS 2 (by show ([] : IntPoly).length ≤ S; simp)]; rfl
  | r + 1, hrS, i, hi => by
      have ih := rem_blockPolyQZ_isPow2_s5 hS hcop r (by omega)
      simp only [blockPolyQZ]
      rw [divRem_add_s5]
      have hterm1 : (polyDivRemXPowSubZ S hS 2 (polyMonomialZ (S * (r + 1)) 1)).2 =
          polyScaleZ ((2 : Int) ^ (r + 1)) [1] := by
        have h1 : polyMonomialZ (S * (r + 1)) 1 = polyMulZ (polyMonomialZ (S * (r + 1)) 1) [1] := by
          rw [polyMulZ_comm_s5, polyMulZ_one_left_s5, polyTrim_polyMonomialZ_one_s5]
        rw [h1, divRem_mul_polyMonomialZ_mul_S_s5 S hS 2 (r + 1),
            divRem_scale_s5, divRem_rem_eq_self_s5 hS 2 (by show ([1] : IntPoly).length ≤ S; simp; omega)]
        rfl
      let Rr := (polyDivRemXPowSubZ S hS 2 (blockPolyQZ k S r)).2
      have hRr_len : Rr.length ≤ S :=
        (polyDivRemXPowSubZ_spec_s5 S hS 2 (blockPolyQZ k S r)).2.1
      have hterm2 : (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyMonomialZ k 1) (blockPolyQZ k S r))).2 =
          (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyMonomialZ k 1) Rr)).2 :=
        divRem_mul_right_s5 hS 2 (polyMonomialZ k 1) (blockPolyQZ k S r)
      rw [hterm1, hterm2, polyCoeff_polyAddZ_s5, polyCoeff_polyScaleZ_s5,
          divRem_mul_polyMonomialZ_coeff_s5 S hS k Rr hRr_len i hi]
      let j := if k % S ≤ i then i - k % S else i + S - k % S
      have hj_lt : j < S := by
        have hmod := Nat.mod_lt k hS
        dsimp only [j]; split <;> omega
      have hjk_mod : (k + j) % S = i := by
        have hmod := Nat.mod_lt k hS
        dsimp only [j]
        split
        · next hle =>
          have hk_eq := Nat.div_add_mod k S
          have h1 : S * (k / S) + k % S + (i - k % S) = S * (k / S) + i := by omega
          calc (k + (i - k % S)) % S
              = (S * (k / S) + k % S + (i - k % S)) % S := by rw [hk_eq]
            _ = (S * (k / S) + i) % S := by rw [h1]
            _ = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
        · next hnle =>
          have hk_eq := Nat.div_add_mod k S
          have h1 : S * (k / S) + k % S + (i + S - k % S) = S * (k / S + 1) + i := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          calc (k + (i + S - k % S)) % S
              = (S * (k / S) + k % S + (i + S - k % S)) % S := by rw [hk_eq]
            _ = (S * (k / S + 1) + i) % S := by rw [h1]
            _ = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      have ih_j := ih j hj_lt
      have hshift_u : ∀ u' : Nat, u' < r → ((k * u') % S = j ↔ (k * (u' + 1)) % S = i) := by
        intro u' _
        constructor
        · intro h
          have hku : (k * (u' + 1)) % S = (k * u' + k) % S := by
            rw [Nat.mul_add, Nat.mul_one]
          calc (k * (u' + 1)) % S
              = (k * u' + k) % S := hku
            _ = ((k * u') % S + k % S) % S := Nat.add_mod _ _ _
            _ = (j + k % S) % S := by rw [h]
            _ = (j % S + k % S) % S := by rw [Nat.mod_eq_of_lt hj_lt]
            _ = (j + k) % S := (Nat.add_mod j k S).symm
            _ = i := by rw [Nat.add_comm j k, hjk_mod]
        · intro h
          have h1 : (k * (u' + 1)) % S = (k + (k * u') % S) % S := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (k * u') k, Nat.add_mod]
            simp
          have h2 : (k + (k * u') % S) % S = (k + j) % S := h1.symm.trans (h.trans hjk_mod.symm)
          have hk_lt : k % S < S := Nat.mod_lt k hS
          have hu_lt : (k * u') % S < S := Nat.mod_lt _ hS
          have hd : (k % S + (k * u') % S) % S = (k % S + j) % S := by
            calc (k % S + (k * u') % S) % S
                = (k % S + ((k * u') % S) % S) % S := by rw [Nat.mod_mod]
              _ = (k + (k * u') % S) % S := (Nat.add_mod k ((k * u') % S) S).symm
              _ = (k + j) % S := h2
              _ = (k % S + j % S) % S := Nat.add_mod k j S
              _ = (k % S + j) % S := by rw [Nat.mod_eq_of_lt hj_lt]
          exact add_mod_cancel_left_s5 hk_lt hu_lt hj_lt hd
      by_cases hi0 : i = 0
      · subst hi0
        have hnone : ¬ ∃ u' : Nat, u' < r ∧ (k * u') % S = j := by
          rintro ⟨u', hu', hmu'⟩
          have hku := (hshift_u u' hu').mp hmu'
          have h0 : (k * 0) % S = 0 := by simp
          have heq := mod_mul_inj_of_coprime_s5 hS hcop 0 (u' + 1) (by omega) (by omega) (h0.trans hku.symm)
          omega
        have hRr0 := ih_j.2 hnone
        have h_term2_0 : (if k % S ≤ 0 then (2 : Int) ^ (k / S) * polyCoeff Rr (0 - k % S)
            else (2 : Int) ^ (k / S + 1) * polyCoeff Rr (0 + S - k % S)) = 0 := by
          by_cases hk0 : k % S ≤ 0
          · have hjeq : j = 0 - k % S := by dsimp only [j]; rw [if_pos hk0]
            rw [if_pos hk0, ← hjeq, hRr0, Int.mul_zero]
          · have hjeq : j = 0 + S - k % S := by dsimp only [j]; rw [if_neg hk0]
            rw [if_neg hk0, ← hjeq, hRr0, Int.mul_zero]
        rw [h_term2_0, polyCoeff_cons_zero_s5, Int.mul_one, Int.add_zero]
        exact ⟨fun _ => ⟨r + 1, rfl⟩, fun hnot => False.elim (hnot ⟨0, by omega, by simp⟩)⟩
      · have hc0 : polyCoeff [1] i = 0 := by
          cases i with | zero => contradiction | succ _ => simp [polyCoeff]
        rw [hc0, Int.mul_zero, Int.zero_add]
        constructor
        · rintro ⟨u, hu, hmu⟩
          cases u with
          | zero => simp at hmu; exact absurd hmu.symm hi0
          | succ u' =>
            have hj_hit : ∃ x : Nat, x < r ∧ (k * x) % S = j :=
              ⟨u', by omega, (hshift_u u' (by omega)).mpr hmu⟩
            obtain ⟨e, he⟩ := ih_j.1 hj_hit
            by_cases hk_le : k % S ≤ i
            · have hjeq : j = i - k % S := by dsimp only [j]; rw [if_pos hk_le]
              rw [if_pos hk_le, ← hjeq, he, ← pow2_int_add_s5]
              exact ⟨k / S + e, rfl⟩
            · have hjeq : j = i + S - k % S := by dsimp only [j]; rw [if_neg hk_le]
              rw [if_neg hk_le, ← hjeq, he, ← pow2_int_add_s5]
              exact ⟨k / S + 1 + e, rfl⟩
        · intro hnot
          have hnone : ¬ ∃ u' : Nat, u' < r ∧ (k * u') % S = j := by
            rintro ⟨u', hu', hmu'⟩
            exact hnot ⟨u' + 1, by omega, (hshift_u u' hu').mp hmu'⟩
          have hRr0 := ih_j.2 hnone
          by_cases hk_le : k % S ≤ i
          · have hjeq : j = i - k % S := by dsimp only [j]; rw [if_pos hk_le]
            rw [if_pos hk_le, ← hjeq, hRr0, Int.mul_zero]
          · have hjeq : j = i + S - k % S := by dsimp only [j]; rw [if_neg hk_le]
            rw [if_neg hk_le, ← hjeq, hRr0, Int.mul_zero]

private theorem rem_polyQAuxZ_isPow2_s5 {k S : Nat} (hS : 1 ≤ S) (hcop : Nat.gcd k S = 1) :
    ∀ (bs : List Block), (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e) → sumR bs ≤ S →
      ∀ i : Nat, i < S →
        ((∃ t : Nat, t < sumR bs ∧ (k * t) % S = i) →
          ∃ e : Nat, polyCoeff (polyDivRemXPowSubZ S hS 2 (polyQAuxZ k S bs)).2 i = (2 : Int) ^ e) ∧
        ((¬ ∃ t : Nat, t < sumR bs ∧ (k * t) % S = i) →
          polyCoeff (polyDivRemXPowSubZ S hS 2 (polyQAuxZ k S bs)).2 i = 0)
  | [], _, _, _, _ => by
      constructor
      · rintro ⟨_, ht, _⟩; simp [sumR] at ht
      · intro _; rw [divRem_rem_eq_self_s5 hS 2 (by show ([] : IntPoly).length ≤ S; simp)]; rfl
  | b :: rest, hall, hsum, i, hi => by
      have hb := hall b (List.mem_cons_self _ _)
      have hrest : ∀ x ∈ rest, 1 ≤ x.r ∧ 1 ≤ x.e := fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hSR_eq : sumR (b :: rest) = b.r + sumR rest := rfl
      have ih_rest := rem_polyQAuxZ_isPow2_s5 hS hcop rest hrest (by rw [hSR_eq] at hsum; omega)
      have hb_pow2 := rem_blockPolyQZ_isPow2_s5 hS hcop b.r (by rw [hSR_eq] at hsum; omega)
      simp only [polyQAuxZ]
      rw [divRem_add_s5,
          divRem_mul_right_s5 hS 2 (polyMonomialZ (k * sumR rest) 1) (blockPolyQZ k S b.r),
          divRem_mul_polyMonomialZ_mul_S_s5 S hS 2 (b.r + b.e),
          divRem_scale_s5]
      let Rb := (polyDivRemXPowSubZ S hS 2 (blockPolyQZ k S b.r)).2
      let Rrest := (polyDivRemXPowSubZ S hS 2 (polyQAuxZ k S rest)).2
      have hRb_len : Rb.length ≤ S := (polyDivRemXPowSubZ_spec_s5 S hS 2 (blockPolyQZ k S b.r)).2.1
      rw [polyCoeff_polyAddZ_s5, polyCoeff_polyScaleZ_s5,
          divRem_mul_polyMonomialZ_coeff_s5 S hS (k * sumR rest) Rb hRb_len i hi]
      let d := k * sumR rest
      let j := if d % S ≤ i then i - d % S else i + S - d % S
      have hj_lt : j < S := by
        have hmod := Nat.mod_lt d hS
        dsimp only [j]; split <;> omega
      have hdj_mod : (d + j) % S = i := by
        have hmod := Nat.mod_lt d hS
        dsimp only [j]
        split
        · have hd_eq := Nat.div_add_mod d S
          have h1 : S * (d / S) + d % S + (i - d % S) = S * (d / S) + i := by omega
          calc (d + (i - d % S)) % S
              = (S * (d / S) + d % S + (i - d % S)) % S := by rw [hd_eq]
            _ = (S * (d / S) + i) % S := by rw [h1]
            _ = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
        · have hd_eq := Nat.div_add_mod d S
          have h1 : S * (d / S) + d % S + (i + S - d % S) = S * (d / S + 1) + i := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          calc (d + (i + S - d % S)) % S
              = (S * (d / S) + d % S + (i + S - d % S)) % S := by rw [hd_eq]
            _ = (S * (d / S + 1) + i) % S := by rw [h1]
            _ = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      have hshift_u : ∀ u : Nat, u < b.r → ((k * u) % S = j ↔ (k * (sumR rest + u)) % S = i) := by
        intro u _
        constructor
        · intro h
          have h1 : k * (sumR rest + u) = d + k * u := by dsimp only [d]; rw [Nat.mul_add]
          calc (k * (sumR rest + u)) % S
              = (d + k * u) % S := by rw [h1]
            _ = (d % S + (k * u) % S) % S := Nat.add_mod d (k * u) S
            _ = (d % S + j) % S := by rw [h]
            _ = (d % S + j % S) % S := by rw [Nat.mod_eq_of_lt hj_lt]
            _ = (d + j) % S := (Nat.add_mod d j S).symm
            _ = i := hdj_mod
        · intro h
          have h1 : k * (sumR rest + u) = d + k * u := by dsimp only [d]; rw [Nat.mul_add]
          rw [h1, Nat.add_mod] at h
          have h2 : (d % S + (k * u) % S) % S = (d % S + j) % S := by
            calc (d % S + (k * u) % S) % S
                = i := h
              _ = (d + j) % S := hdj_mod.symm
              _ = (d % S + j % S) % S := Nat.add_mod d j S
              _ = (d % S + j) % S := by rw [Nat.mod_eq_of_lt hj_lt]
          have hd_lt : d % S < S := Nat.mod_lt d hS
          have hu_lt : (k * u) % S < S := Nat.mod_lt _ hS
          exact add_mod_cancel_left_s5 hd_lt hu_lt hj_lt h2
      have hdisj : ¬ ((∃ u : Nat, u < b.r ∧ (k * u) % S = j) ∧
            (∃ t : Nat, t < sumR rest ∧ (k * t) % S = i)) := by
        rintro ⟨⟨u, hu, hmu⟩, ⟨t, ht, hmt⟩⟩
        have hku := (hshift_u u hu).mp hmu
        have heq := mod_mul_inj_of_coprime_s5 hS hcop t (sumR rest + u)
          (by rw [hSR_eq] at hsum; omega) (by rw [hSR_eq] at hsum; omega) (hmt.trans hku.symm)
        omega
      constructor
      · rintro ⟨t, ht, hmt⟩
        by_cases hlt_rest : t < sumR rest
        · have hnone_u : ¬ ∃ u : Nat, u < b.r ∧ (k * u) % S = j := by
            intro hu
            exact hdisj ⟨hu, ⟨t, hlt_rest, hmt⟩⟩
          have hRb0 := (hb_pow2 j hj_lt).2 hnone_u
          have h_term1_0 : (if d % S ≤ i then (2 : Int) ^ (d / S) * polyCoeff Rb (i - d % S)
              else (2 : Int) ^ (d / S + 1) * polyCoeff Rb (i + S - d % S)) = 0 := by
            by_cases hd_le : d % S ≤ i
            · have hjeq : j = i - d % S := by dsimp only [j]; rw [if_pos hd_le]
              rw [if_pos hd_le, ← hjeq, hRb0, Int.mul_zero]
            · have hjeq : j = i + S - d % S := by dsimp only [j]; rw [if_neg hd_le]
              rw [if_neg hd_le, ← hjeq, hRb0, Int.mul_zero]
          obtain ⟨e, he⟩ := (ih_rest i hi).1 ⟨t, hlt_rest, hmt⟩
          rw [h_term1_0, Int.zero_add, he, ← pow2_int_add_s5]
          exact ⟨b.r + b.e + e, rfl⟩
        · have hnone_t : ¬ ∃ t' : Nat, t' < sumR rest ∧ (k * t') % S = i := by
            rintro ⟨t', ht', hmt'⟩
            have heq := mod_mul_inj_of_coprime_s5 hS hcop t t'
              (by rw [hSR_eq] at hsum; omega) (by rw [hSR_eq] at hsum; omega) (hmt.trans hmt'.symm)
            omega
          have hRrest0 := (ih_rest i hi).2 hnone_t
          have h_u : ∃ u : Nat, u < b.r ∧ (k * u) % S = j := by
            refine ⟨t - sumR rest, by rw [hSR_eq] at ht; omega, ?_⟩
            rw [hshift_u _ (by rw [hSR_eq] at ht; omega), show sumR rest + (t - sumR rest) = t by omega]
            exact hmt
          obtain ⟨e, he⟩ := (hb_pow2 j hj_lt).1 h_u
          rw [hRrest0, Int.mul_zero, Int.add_zero]
          by_cases hd_le : d % S ≤ i
          · have hjeq : j = i - d % S := by dsimp only [j]; rw [if_pos hd_le]
            rw [if_pos hd_le, ← hjeq, he, ← pow2_int_add_s5]
            exact ⟨d / S + e, rfl⟩
          · have hjeq : j = i + S - d % S := by dsimp only [j]; rw [if_neg hd_le]
            rw [if_neg hd_le, ← hjeq, he, ← pow2_int_add_s5]
            exact ⟨d / S + 1 + e, rfl⟩
      · intro hnot
        have hnone_u : ¬ ∃ u : Nat, u < b.r ∧ (k * u) % S = j := by
          rintro ⟨u, hu, hmu⟩
          exact hnot ⟨sumR rest + u, by rw [hSR_eq]; omega, (hshift_u u hu).mp hmu⟩
        have hnone_t : ¬ ∃ t : Nat, t < sumR rest ∧ (k * t) % S = i := by
          rintro ⟨t, ht, hmt⟩
          exact hnot ⟨t, by rw [hSR_eq]; omega, hmt⟩
        have hRb0 := (hb_pow2 j hj_lt).2 hnone_u
        have hRrest0 := (ih_rest i hi).2 hnone_t
        have h_term1_0 : (if d % S ≤ i then (2 : Int) ^ (d / S) * polyCoeff Rb (i - d % S)
            else (2 : Int) ^ (d / S + 1) * polyCoeff Rb (i + S - d % S)) = 0 := by
          by_cases hd_le : d % S ≤ i
          · have hjeq : j = i - d % S := by dsimp only [j]; rw [if_pos hd_le]
            rw [if_pos hd_le, ← hjeq, hRb0, Int.mul_zero]
          · have hjeq : j = i + S - d % S := by dsimp only [j]; rw [if_neg hd_le]
            rw [if_neg hd_le, ← hjeq, hRb0, Int.mul_zero]
        rw [h_term1_0, hRrest0, Int.mul_zero, Int.add_zero]

private theorem pow2_not_dvd3_int_s5 : ∀ e : Nat, ((2 : Int) ^ e) % 3 ≠ 0
  | 0 => by decide
  | e + 1 => by
      have ih := pow2_not_dvd3_int_s5 e
      rw [Int.pow_succ]
      omega

private theorem pow2_coprime_d_signed_s5 {k S : Nat} (hk : 1 ≤ k) (_hS : 1 ≤ S) :
    ∀ e : Nat, ∀ x : Int, ((2 : Int) ^ e) ∣ ((2 ^ k : Int) - (3 ^ S : Int)) * x →
      ((2 : Int) ^ e) ∣ x := by
  have hD_odd : ((2 ^ k : Int) - (3 ^ S : Int)) % 2 ≠ 0 := by
    have h2e : (2 ^ k : Int) % 2 = 0 := by
      rw [show k = (k - 1) + 1 by omega, Int.pow_succ]
      exact Int.emod_eq_zero_of_dvd ⟨(2 : Int) ^ (k - 1), by rw [Int.mul_comm]⟩
    have h3o : ∀ m : Nat, (3 ^ m : Int) % 2 = 1 := fun m => by
      induction m with | zero => decide | succ m ih => rw [Int.pow_succ]; omega
    have h3 := h3o S
    omega
  intro e
  induction e with
  | zero => intro x _; exact Int.one_dvd x
  | succ e ih =>
    intro x hdvd
    rw [Int.pow_succ] at hdvd
    have h2 : (2 : Int) ∣ ((2 ^ k : Int) - (3 ^ S : Int)) * x :=
      Int.dvd_trans ⟨(2 : Int) ^ e, by rw [Int.mul_comm]⟩ hdvd
    have hx2 : (2 : Int) ∣ x := by
      rcases h2 with ⟨q, hq⟩
      have hD_m1 : (2 : Int) ∣ (((2 ^ k : Int) - (3 ^ S : Int)) - 1) := by
        have hnn : 0 ≤ ((2 ^ k : Int) - (3 ^ S : Int)) % 2 := Int.emod_nonneg _ (by decide)
        have hlt2 : ((2 ^ k : Int) - (3 ^ S : Int)) % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
        have hm1 : ((2 ^ k : Int) - (3 ^ S : Int)) % 2 = 1 := by omega
        exact Int.dvd_of_emod_eq_zero (by omega)
      rcases hD_m1 with ⟨t, ht⟩
      have hD_eq : ((2 ^ k : Int) - (3 ^ S : Int)) - 2 * t = 1 := by omega
      have h1 : ((2 ^ k : Int) - (3 ^ S : Int)) * x - (2 * t) * x = x := by
        calc ((2 ^ k : Int) - (3 ^ S : Int)) * x - (2 * t) * x
            = (((2 ^ k : Int) - (3 ^ S : Int)) - 2 * t) * x := (Int.sub_mul _ _ _).symm
          _ = 1 * x := by rw [hD_eq]
          _ = x := Int.one_mul x
      refine ⟨q - t * x, Eq.symm (by
        calc 2 * (q - t * x)
            = 2 * q - 2 * (t * x) := Int.mul_sub 2 q (t * x)
          _ = ((2 ^ k : Int) - (3 ^ S : Int)) * x - (2 * t) * x := by rw [hq, Int.mul_assoc]
          _ = x := h1)⟩
    rcases hx2 with ⟨x', hx'⟩
    rw [hx'] at hdvd
    have hsub : ((2 : Int) ^ e) ∣ ((2 ^ k : Int) - (3 ^ S : Int)) * x' := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hfac : (2 : Int) * (((2 ^ k : Int) - (3 ^ S : Int)) * x') = (2 : Int) * ((2 : Int) ^ e * q) := by
        calc (2 : Int) * (((2 ^ k : Int) - (3 ^ S : Int)) * x')
            = ((2 ^ k : Int) - (3 ^ S : Int)) * (2 * x') := by ac_rfl
          _ = ((2 : Int) ^ e * 2) * q := hq
          _ = (2 : Int) * ((2 : Int) ^ e * q) := by ac_rfl
      exact Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) hfac
    rcases ih x' hsub with ⟨t, ht⟩
    rw [hx', ht, Int.pow_succ]
    exact ⟨t, by ac_rfl⟩

private theorem d_signed_not_dvd3_s5 {k S : Nat} (hS : 1 ≤ S) :
    ((2 ^ k : Int) - (3 ^ S : Int)) % 3 ≠ 0 := by
  have h3d : (3 ^ S : Int) % 3 = 0 := by
    rw [show S = (S - 1) + 1 by omega, Int.pow_succ]
    exact Int.emod_eq_zero_of_dvd ⟨(3 : Int) ^ (S - 1), by omega⟩
  have h2n : ((2 ^ k : Int)) % 3 ≠ 0 := pow2_not_dvd3_int_s5 k
  omega

private theorem intPolyEvalZ_polyTrim_s5 :
    ∀ (p : IntPoly) (x : Int), intPolyEvalZ (polyTrim p) x = intPolyEvalZ p x
  | [], _ => rfl
  | c :: cs, x => by
      dsimp only [polyTrim]
      by_cases h : (polyTrim cs).isEmpty && c == 0
      · rw [if_pos h]
        have hnil : polyTrim cs = [] := by cases ht : polyTrim cs <;> simp [ht] at h; rfl
        have hc : c = 0 := by cases ht : polyTrim cs <;> simp [ht] at h; exact h
        have hcs : intPolyEvalZ cs x = 0 := by
          rw [← intPolyEvalZ_polyTrim_s5 cs x, hnil]; rfl
        simp [intPolyEvalZ, hc, hcs]
      · rw [if_neg h]
        simp only [intPolyEvalZ]
        rw [intPolyEvalZ_polyTrim_s5 cs x]

private theorem intPolyEvalZ_polyAddZ_s5 (p q : IntPoly) (x : Int) :
    intPolyEvalZ (polyAddZ p q) x = intPolyEvalZ p x + intPolyEvalZ q x := by
  have haux : ∀ (n : Nat) (a b : IntPoly), a.length + b.length ≤ n →
      intPolyEvalZ (polyAddZ a b) x = intPolyEvalZ a x + intPolyEvalZ b x := by
    intro n
    induction n with
    | zero =>
      intro a b hlen
      have ha : a = [] := by cases a with | nil => rfl | cons _ _ => simp at hlen
      have hb : b = [] := by cases b with | nil => rfl | cons _ _ => simp at hlen
      rw [ha, hb]; rfl
    | succ n ih =>
      intro a b hlen
      cases a with
      | nil =>
        rw [polyAddZ_zero_left_s5, intPolyEvalZ_polyTrim_s5]
        simp [intPolyEvalZ]
      | cons c cs =>
        cases b with
        | nil =>
          rw [polyAddZ_zero_right_s5, intPolyEvalZ_polyTrim_s5]
          simp [intPolyEvalZ]
        | cons d ds =>
          have htrim_eq : polyAddZ (c :: cs) (d :: ds) = polyTrim ((c + d) :: polyAddZ cs ds) := by
            rw [← polyTrim_polyAddZ_s5]
            apply (polyTrim_eq_iff_s5 _ _).mpr
            intro i
            cases i with
            | zero => simp [polyCoeff_polyAddZ_s5, polyCoeff_cons_zero_s5]
            | succ i' => simp [polyCoeff_polyAddZ_s5, polyCoeff_cons_succ_s5]
          rw [htrim_eq, intPolyEvalZ_polyTrim_s5]
          simp only [intPolyEvalZ]
          rw [ih cs ds (by simp at hlen; omega), Int.mul_add]
          omega
  exact haux (p.length + q.length) p q (Nat.le_refl _)

private theorem intPolyEvalZ_map_neg_s5 :
    ∀ (p : IntPoly) (x : Int), intPolyEvalZ (p.map (- ·)) x = - intPolyEvalZ p x
  | [], _ => rfl
  | _ :: cs, x => by
      simp only [List.map_cons, intPolyEvalZ]
      rw [intPolyEvalZ_map_neg_s5 cs x, Int.mul_neg]
      omega

private theorem intPolyEvalZ_polyNegZ_s5 (p : IntPoly) (x : Int) :
    intPolyEvalZ (polyNegZ p) x = - intPolyEvalZ p x := by
  rw [polyNegZ, intPolyEvalZ_polyTrim_s5, intPolyEvalZ_map_neg_s5]

private theorem intPolyEvalZ_polySubZ_s5 (p q : IntPoly) (x : Int) :
    intPolyEvalZ (polySubZ p q) x = intPolyEvalZ p x - intPolyEvalZ q x := by
  rw [polySubZ, intPolyEvalZ_polyAddZ_s5, intPolyEvalZ_polyNegZ_s5, Int.sub_eq_add_neg]

private theorem intPolyEvalZ_map_mul_s5 (c : Int) :
    ∀ (p : IntPoly) (x : Int), intPolyEvalZ (p.map (c * ·)) x = c * intPolyEvalZ p x
  | [], _ => by simp [intPolyEvalZ]
  | _ :: p, x => by
      simp only [List.map_cons, intPolyEvalZ]
      rw [intPolyEvalZ_map_mul_s5 c p x, Int.mul_add, Int.mul_left_comm x c (intPolyEvalZ p x)]

private theorem intPolyEvalZ_polyScaleZ_s5 (c : Int) (p : IntPoly) (x : Int) :
    intPolyEvalZ (polyScaleZ c p) x = c * intPolyEvalZ p x := by
  dsimp only [polyScaleZ]
  by_cases hc : c == 0
  · rw [if_pos hc]
    have hc0 : c = 0 := beq_iff_eq.mp hc
    simp [hc0, intPolyEvalZ]
  · rw [if_neg hc, intPolyEvalZ_polyTrim_s5, intPolyEvalZ_map_mul_s5]

private theorem intPolyEvalZ_polyMulZ_s5 :
    ∀ (p q : IntPoly) (x : Int), intPolyEvalZ (polyMulZ p q) x = intPolyEvalZ p x * intPolyEvalZ q x
  | [], _, _ => by simp [polyMulZ_zero_left_s5, intPolyEvalZ]
  | a :: p', q, x => by
      have hmul_eq : polyMulZ (a :: p') q = polyAddZ (polyScaleZ a q) (0 :: polyMulZ p' q) := by
        apply polyEq_of_coeff_s5 (polyTrim_polyMulZ_s5 _ _) (polyTrim_polyAddZ_s5 _ _)
        intro j
        cases j with
        | zero =>
          rw [(polyCoeff_polyMulZ_cons a p' q).1, polyCoeff_polyAddZ_s5, polyCoeff_polyScaleZ_s5,
              polyCoeff_cons_zero_s5, Int.add_zero]
        | succ j' =>
          rw [(polyCoeff_polyMulZ_cons a p' q).2 j', polyCoeff_polyAddZ_s5, polyCoeff_polyScaleZ_s5,
              polyCoeff_cons_succ_s5]
      rw [hmul_eq, intPolyEvalZ_polyAddZ_s5, intPolyEvalZ_polyScaleZ_s5]
      simp only [intPolyEvalZ]
      rw [intPolyEvalZ_polyMulZ_s5 p' q x, Int.zero_add, Int.add_mul, Int.mul_assoc]

private theorem intPolyEvalZ_polyMonomialZ_s5 (d : Nat) (c x : Int) :
    intPolyEvalZ (polyMonomialZ d c) x = c * x ^ d := by
  dsimp only [polyMonomialZ]
  by_cases hc : c == 0
  · rw [if_pos hc]
    have hc0 : c = 0 := beq_iff_eq.mp hc
    simp [hc0, intPolyEvalZ]
  · rw [if_neg hc]
    induction d with
    | zero => simp [intPolyEvalZ, Int.pow_zero]
    | succ d ih =>
      simp only [List.replicate_succ, List.cons_append, intPolyEvalZ]
      change 0 + x * intPolyEvalZ (List.replicate d 0 ++ [c]) x = c * x ^ (d + 1)
      rw [ih, Int.zero_add, Int.pow_succ]
      rw [Int.mul_left_comm x c (x ^ d), Int.mul_comm (x ^ d) x]

private theorem intPolyEvalZ_polyXPowSubZ_s5 (n : Nat) (c x : Int) :
    intPolyEvalZ (polyXPowSubZ n c) x = x ^ n - c := by
  rw [polyXPowSubZ, intPolyEvalZ_polySubZ_s5, intPolyEvalZ_polyMonomialZ_s5, Int.one_mul]
  simp [intPolyEvalZ]

private theorem one_pow_int_s5 : ∀ n : Nat, (1 : Int) ^ n = 1
  | 0 => rfl
  | n + 1 => by rw [Int.pow_succ, one_pow_int_s5 n]; rfl

private theorem intPolyEvalZ_blockPolyQZ_one_s5 (k S : Nat) :
    ∀ r : Nat, intPolyEvalZ (blockPolyQZ k S r) 1 = (r : Int)
  | 0 => rfl
  | r + 1 => by
      simp only [blockPolyQZ, intPolyEvalZ_polyAddZ_s5, intPolyEvalZ_polyMulZ_s5,
          intPolyEvalZ_polyMonomialZ_s5, one_pow_int_s5, Int.one_mul,
          intPolyEvalZ_blockPolyQZ_one_s5 k S r]
      omega

private theorem intPolyEvalZ_polyQAuxZ_one_s5 (k S : Nat) :
    ∀ bs : List Block, intPolyEvalZ (polyQAuxZ k S bs) 1 = (sumR bs : Int)
  | [] => rfl
  | b :: rest => by
      simp only [polyQAuxZ, intPolyEvalZ_polyAddZ_s5, intPolyEvalZ_polyMulZ_s5,
          intPolyEvalZ_polyMonomialZ_s5, one_pow_int_s5, Int.one_mul,
          intPolyEvalZ_blockPolyQZ_one_s5, intPolyEvalZ_polyQAuxZ_one_s5 k S rest]
      change (b.r : Int) + (sumR rest : Int) = ((b.r + sumR rest : Nat) : Int)
      omega

private theorem intPolyEvalZ_blockPolyQZ_neg1_s5 {k S : Nat} (hk : k % 2 = 1) (hS : S % 2 = 0) :
    ∀ r : Nat, intPolyEvalZ (blockPolyQZ k S r) (-1) = if r % 2 = 0 then 0 else 1
  | 0 => rfl
  | r + 1 => by
      simp only [blockPolyQZ, intPolyEvalZ_polyAddZ_s5, intPolyEvalZ_polyMulZ_s5,
          intPolyEvalZ_polyMonomialZ_s5, intPolyEvalZ_blockPolyQZ_neg1_s5 hk hS r]
      have hpS : (-1 : Int) ^ (S * (r + 1)) = 1 := by
        rw [neg1_pow_s5, show (S * (r + 1)) % 2 = 0 by rw [Nat.mul_mod, hS]; simp]
        rfl
      have hpk : (-1 : Int) ^ k = -1 := by
        rw [neg1_pow_s5, if_neg (by omega)]
      rw [hpS, hpk]
      by_cases hr : r % 2 = 0
      · have hr1 : (r + 1) % 2 ≠ 0 := by omega
        rw [if_pos hr, if_neg hr1]; omega
      · have hr1 : (r + 1) % 2 = 0 := by omega
        rw [if_neg hr, if_pos hr1]; omega

private theorem intPolyEvalZ_polyQAuxZ_neg1_s5 {k S : Nat} (hk : k % 2 = 1) (hS : S % 2 = 0) :
    ∀ bs : List Block,
      intPolyEvalZ (polyQAuxZ k S bs) (-1) = if sumR bs % 2 = 0 then 0 else 1
  | [] => rfl
  | b :: rest => by
      simp only [polyQAuxZ, intPolyEvalZ_polyAddZ_s5, intPolyEvalZ_polyMulZ_s5,
          intPolyEvalZ_polyMonomialZ_s5,
          intPolyEvalZ_blockPolyQZ_neg1_s5 hk hS b.r,
          intPolyEvalZ_polyQAuxZ_neg1_s5 hk hS rest]
      have hpS : (-1 : Int) ^ (S * (b.r + b.e)) = 1 := by
        rw [neg1_pow_s5, show (S * (b.r + b.e)) % 2 = 0 by rw [Nat.mul_mod, hS]; simp]
        rfl
      have hpkr : (-1 : Int) ^ (k * sumR rest) = if sumR rest % 2 = 0 then 1 else -1 := by
        rw [neg1_pow_s5]
        by_cases hr : sumR rest % 2 = 0
        · have hev : (k * sumR rest) % 2 = 0 := by rw [Nat.mul_mod, hr]; simp
          rw [if_pos hev, if_pos hr]
        · have hodd : (k * sumR rest) % 2 ≠ 0 := by rw [Nat.mul_mod, hk]; omega
          rw [if_neg hodd, if_neg hr]
      rw [hpS, hpkr]
      simp only [Int.one_mul]
      change (if sumR rest % 2 = 0 then (1 : Int) else -1) * (if b.r % 2 = 0 then 0 else 1) +
          (if sumR rest % 2 = 0 then 0 else 1) =
        if (b.r + sumR rest) % 2 = 0 then 0 else 1
      by_cases hbr : b.r % 2 = 0 <;> by_cases hsr : sumR rest % 2 = 0
      · simp [hbr, hsr, show (b.r + sumR rest) % 2 = 0 by omega]
      · simp [hbr, hsr, show (b.r + sumR rest) % 2 ≠ 0 by omega]
      · simp [hbr, hsr, show (b.r + sumR rest) % 2 ≠ 0 by omega]
      · simp [hbr, hsr, show (b.r + sumR rest) % 2 = 0 by omega]

/-- **`S5-B1a.2` (`polyQZ_powU_S2_dvd_and_mod2_mod3_eval_pm1`)**:
    Exact `U^{S^2} ∣ Q_{bs}(U)`, `2^S ∣ P_{bs}[i]` & `2^S ∣ bar_A[i]`, mod-3 equivalence
    with cyclic non-vanishing for `gcd(k, S) = 1`, and exact `U = ±1` evaluations. -/
theorem polyQZ_powU_S2_dvd_and_mod2_mod3_eval_pm1
    (b0 : Block) (rest : List Block)
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e) :
    let bs := b0 :: rest
    let k := sumRE bs
    let S := sumR bs
    let hS : 1 ≤ S := sumR_pos_of_mem hall
    let AD := powDiffQuotZ (polyMonomialZ k 1) 3 S
    let P_bs := (polyDivRemXPowSubZ S hS 2 (polyMulZ AD (polyQZ bs))).2
    (∀ i : Nat, i < S * S → polyCoeff (polyQZ bs) i = 0) ∧
    (∀ i : Nat, i < S → ((2 : Int) ^ S) ∣ polyCoeff P_bs i) ∧
    (∀ i : Nat, i < S →
      (polyCoeff P_bs i -
        polyCoeff (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyMonomialZ (k * (S - 1)) 1) (polyQZ bs))).2 i) % 3 = 0) ∧
    (Nat.gcd k S = 1 → ∀ i : Nat, i < S → polyCoeff P_bs i % 3 ≠ 0) ∧
    (Nat.gcd k S = 1 → ∀ {A B : IntPoly},
      polyAddZ (polyMulZ A (polyXPowSubZ k 3)) (polyMulZ B (polyXPowSubZ S 2)) = polyQZ bs →
      let barA := (polyDivRemXPowSubZ S hS 2 A).2
      let barB := polyAddZ B (polyMulZ (polyDivRemXPowSubZ S hS 2 A).1 (polyXPowSubZ k 3))
      (∀ i : Nat, i < S → ((2 : Int) ^ S) ∣ polyCoeff barA i ∧ polyCoeff barA i % 3 ≠ 0) ∧
      (intPolyEvalZ (polyQZ bs) 1 = (S : Int) ∧
       -2 * intPolyEvalZ barA 1 - intPolyEvalZ barB 1 = (S : Int)) ∧
      (((-1 : Int) ^ k - 3) * intPolyEvalZ barA (-1) + ((-1 : Int) ^ S - 2) * intPolyEvalZ barB (-1) =
        intPolyEvalZ (polyQZ bs) (-1)) ∧
      (S % 2 = 0 → intPolyEvalZ (polyQZ bs) (-1) = 0 ∧
        intPolyEvalZ barB (-1) = -4 * intPolyEvalZ barA (-1))) := by
  intro bs k S hS AD P_bs
  have hSk : S ≤ k := sumR_le_sumRE_s5 bs
  have hk_pos : 1 ≤ k := sumRE_pos_of_mem_s5 hall
  have hvan : ∀ i : Nat, i < S * S → polyCoeff (polyQZ bs) i = 0 :=
    fun i hi => polyCoeff_polyQAuxZ_lt_s5 hSk bs i hi
  have hpow2 : ∀ i : Nat, i < S → ((2 : Int) ^ S) ∣ polyCoeff P_bs i := by
    intro i _
    have hshift : polyTrim (polyQZ bs) = polyMulZ (polyMonomialZ (S * S) 1) ((polyQZ bs).drop (S * S)) :=
      polyTrim_eq_shift_drop_s5 (S * S) (polyQZ bs) hvan
    have hP_eq : P_bs = polyScaleZ ((2 : Int) ^ S)
        (polyDivRemXPowSubZ S hS 2 (polyMulZ AD ((polyQZ bs).drop (S * S)))).2 := by
      dsimp only [P_bs]
      rw [divRem_mul_right_s5 hS 2 AD (polyQZ bs),
          ← divRem_polyTrim_s5 hS 2 (polyQZ bs), hshift,
          ← divRem_mul_right_s5 hS 2 AD _,
          ← polyMulZ_assoc_s5, polyMulZ_comm_s5 AD (polyMonomialZ (S * S) 1), polyMulZ_assoc_s5,
          divRem_mul_polyMonomialZ_mul_S_s5 S hS 2 S, divRem_scale_s5]
    rw [hP_eq, polyCoeff_polyScaleZ_s5]
    exact ⟨_, rfl⟩
  have hmod3_diff : ∀ i : Nat, i < S →
      (polyCoeff P_bs i -
        polyCoeff (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyMonomialZ (k * (S - 1)) 1) (polyQZ bs))).2 i) % 3 = 0 := by
    intro i _
    obtain ⟨R, hR⟩ := powDiffQuotZ_mod3_decomp_s5 k S hS
    have hAD_eq : polyMulZ AD (polyQZ bs) =
        polyAddZ (polyMulZ (polyMonomialZ (k * (S - 1)) 1) (polyQZ bs))
          (polyScaleZ 3 (polyMulZ R (polyQZ bs))) := by
      dsimp only [AD]
      rw [hR, polyMulZ_add_left_s5, polyMulZ_scale_left_s5]
    have hrem_eq : P_bs = polyAddZ
        (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyMonomialZ (k * (S - 1)) 1) (polyQZ bs))).2
        (polyScaleZ 3 (polyDivRemXPowSubZ S hS 2 (polyMulZ R (polyQZ bs))).2) := by
      dsimp only [P_bs]
      rw [hAD_eq, divRem_add_s5, divRem_scale_s5]
    have hi_eq := congrArg (fun p => polyCoeff p i) hrem_eq
    dsimp only at hi_eq
    rw [polyCoeff_polyAddZ_s5, polyCoeff_polyScaleZ_s5] at hi_eq
    omega
  have hmod3_nz : Nat.gcd k S = 1 → ∀ i : Nat, i < S → polyCoeff P_bs i % 3 ≠ 0 := by
    intro hcop i hi
    let R_bs := (polyDivRemXPowSubZ S hS 2 (polyQZ bs)).2
    have hR_len : R_bs.length ≤ S := (polyDivRemXPowSubZ_spec_s5 S hS 2 (polyQZ bs)).2.1
    have hR_pow2 : ∀ j : Nat, j < S → ∃ e : Nat, polyCoeff R_bs j = (2 : Int) ^ e := by
      intro j hj
      obtain ⟨t, ht, hmt⟩ := bezout_mod_surj_s5 hS hcop j hj
      exact (rem_polyQAuxZ_isPow2_s5 hS hcop bs hall (Nat.le_refl S) j hj).1 ⟨t, ht, hmt⟩
    have hrot_coeff : ∃ e : Nat,
        polyCoeff (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyMonomialZ (k * (S - 1)) 1) (polyQZ bs))).2 i =
          (2 : Int) ^ e := by
      rw [divRem_mul_right_s5 hS 2 (polyMonomialZ (k * (S - 1)) 1) (polyQZ bs),
          divRem_mul_polyMonomialZ_coeff_s5 S hS (k * (S - 1)) R_bs hR_len i hi]
      by_cases hle : (k * (S - 1)) % S ≤ i
      · rw [if_pos hle]
        have hj_lt : i - (k * (S - 1)) % S < S := by omega
        obtain ⟨e, he⟩ := hR_pow2 _ hj_lt
        rw [he, ← pow2_int_add_s5]; exact ⟨_, rfl⟩
      · rw [if_neg hle]
        have hmod := Nat.mod_lt (k * (S - 1)) hS
        have hj_lt : i + S - (k * (S - 1)) % S < S := by omega
        obtain ⟨e, he⟩ := hR_pow2 _ hj_lt
        rw [he, ← pow2_int_add_s5]; exact ⟨_, rfl⟩
    obtain ⟨e, he⟩ := hrot_coeff
    have hd := hmod3_diff i hi
    rw [he] at hd
    have h2n := pow2_not_dvd3_int_s5 e
    omega
  refine ⟨hvan, hpow2, hmod3_diff, hmod3_nz, ?_⟩
  intro hcop A B hAB barA barB
  have hP_eq : P_bs = polyScaleZ ((2 ^ k : Int) - (3 ^ S : Int)) barA :=
    canonical_P_eq_scale_barA_s5 hS hAB
  have hA_sp := polyDivRemXPowSubZ_spec_s5 S hS 2 A
  have hbar_rel : polyAddZ (polyMulZ barA (polyXPowSubZ k 3)) (polyMulZ barB (polyXPowSubZ S 2)) =
      polyQZ bs := by
    dsimp only [barB, barA]
    rw [polyMulZ_add_left_s5,
        polyMulZ_assoc_s5, polyMulZ_comm_s5 (polyXPowSubZ k 3) (polyXPowSubZ S 2),
        ← polyMulZ_assoc_s5,
        polyAddZ_comm_s5 (polyMulZ B (polyXPowSubZ S 2)) _,
        ← polyAddZ_assoc_s5, ← polyMulZ_add_left_s5,
        polyAddZ_comm_s5 (polyDivRemXPowSubZ S hS 2 A).2 _,
        hA_sp.1,
        polyEq_of_coeff_s5 (polyTrim_polyMulZ_s5 _ _) (polyTrim_polyMulZ_s5 _ _)
          (polyCoeff_polyMulZ_trim_left A (polyXPowSubZ k 3)),
        hAB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have h2i := hpow2 i hi
    have h3i := hmod3_nz hcop i hi
    rw [hP_eq, polyCoeff_polyScaleZ_s5] at h2i h3i
    refine ⟨pow2_coprime_d_signed_s5 hk_pos hS S _ h2i, ?_⟩
    intro hdiv3
    have hmul3 : (((2 ^ k : Int) - (3 ^ S : Int)) * polyCoeff barA i) % 3 = 0 := by
      rw [Int.mul_emod, hdiv3, Int.mul_zero]; rfl
    exact h3i hmul3
  · have hQ1 : intPolyEvalZ (polyQZ bs) 1 = (S : Int) := intPolyEvalZ_polyQAuxZ_one_s5 k S bs
    have hev1 := congrArg (fun p => intPolyEvalZ p 1) hbar_rel
    dsimp only at hev1
    rw [intPolyEvalZ_polyAddZ_s5, intPolyEvalZ_polyMulZ_s5, intPolyEvalZ_polyMulZ_s5,
        intPolyEvalZ_polyXPowSubZ_s5, intPolyEvalZ_polyXPowSubZ_s5,
        one_pow_int_s5, one_pow_int_s5, hQ1] at hev1
    refine ⟨hQ1, ?_⟩
    omega
  · have hev_m1 := congrArg (fun p => intPolyEvalZ p (-1)) hbar_rel
    dsimp only at hev_m1
    rw [intPolyEvalZ_polyAddZ_s5, intPolyEvalZ_polyMulZ_s5, intPolyEvalZ_polyMulZ_s5,
        intPolyEvalZ_polyXPowSubZ_s5, intPolyEvalZ_polyXPowSubZ_s5] at hev_m1
    rw [← hev_m1]; ac_rfl
  · intro hS_even
    have hk_odd : k % 2 = 1 := Classical.byContradiction fun hne => by
      have hk_even : k % 2 = 0 := by omega
      have h2g : 2 ∣ Nat.gcd k S :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hk_even) (Nat.dvd_of_mod_eq_zero hS_even)
      rw [hcop] at h2g
      have : 2 ≤ 1 := Nat.le_of_dvd (by decide) h2g
      omega
    have hQm1 : intPolyEvalZ (polyQZ bs) (-1) = 0 := by
      dsimp only [polyQZ]
      rw [intPolyEvalZ_polyQAuxZ_neg1_s5 hk_odd hS_even bs]
      change (if S % 2 = 0 then (0 : Int) else 1) = 0
      rw [if_pos hS_even]
    have hev_m1 := congrArg (fun p => intPolyEvalZ p (-1)) hbar_rel
    dsimp only at hev_m1
    rw [intPolyEvalZ_polyAddZ_s5, intPolyEvalZ_polyMulZ_s5, intPolyEvalZ_polyMulZ_s5,
        intPolyEvalZ_polyXPowSubZ_s5, intPolyEvalZ_polyXPowSubZ_s5, hQm1] at hev_m1
    have hpS : (-1 : Int) ^ S = 1 := by rw [neg1_pow_s5, if_pos hS_even]
    have hpk : (-1 : Int) ^ k = -1 := by rw [neg1_pow_s5, if_neg (by omega)]
    rw [hpS, hpk] at hev_m1
    refine ⟨hQm1, ?_⟩
    omega

/-! ## Part 3 (`S5-B1b.1`): Canonical Quotient Unconditional Non-Constancy & Mod Exclusions -/

private theorem pow2_mul_odd_unique_nat_s5 :
    ∀ a₁ u₁ a₂ u₂ : Nat, u₁ % 2 = 1 → u₂ % 2 = 1 →
      2 ^ a₁ * u₁ = 2 ^ a₂ * u₂ → a₁ = a₂ ∧ u₁ = u₂
  | 0, u₁, 0, u₂, _, _, heq => ⟨rfl, by simpa using heq⟩
  | 0, u₁, a₂ + 1, u₂, hu₁, _, heq => by
      exfalso
      have hpar : (2 ^ (a₂ + 1) * u₂) % 2 = 0 := by
        have hmul : 2 ^ (a₂ + 1) * u₂ = 2 * (2 ^ a₂ * u₂) := by rw [Nat.pow_succ]; ac_rfl
        rw [hmul]; omega
      simp at heq; omega
  | a₁ + 1, u₁, 0, u₂, _, hu₂, heq => by
      exfalso
      have hpar : (2 ^ (a₁ + 1) * u₁) % 2 = 0 := by
        have hmul : 2 ^ (a₁ + 1) * u₁ = 2 * (2 ^ a₁ * u₁) := by rw [Nat.pow_succ]; ac_rfl
        rw [hmul]; omega
      simp at heq; omega
  | a₁ + 1, u₁, a₂ + 1, u₂, hu₁, hu₂, heq => by
      have heq' : 2 * (2 ^ a₁ * u₁) = 2 * (2 ^ a₂ * u₂) := by
        calc 2 * (2 ^ a₁ * u₁) = (2 ^ a₁ * 2) * u₁ := by ac_rfl
          _ = 2 ^ (a₁ + 1) * u₁ := by rw [← Nat.pow_succ]
          _ = 2 ^ (a₂ + 1) * u₂ := heq
          _ = (2 ^ a₂ * 2) * u₂ := by rw [Nat.pow_succ]
          _ = 2 * (2 ^ a₂ * u₂) := by ac_rfl
      have hred := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) heq'
      obtain ⟨ha, hu⟩ := pow2_mul_odd_unique_nat_s5 a₁ u₁ a₂ u₂ hu₁ hu₂ hred
      exact ⟨congrArg Nat.succ ha, hu⟩

private theorem divRem_sub_s5 {S : Nat} (hS : 1 ≤ S) (c : Int) (p q : IntPoly) :
    (polyDivRemXPowSubZ S hS c (polySubZ p q)).2 =
      polySubZ (polyDivRemXPowSubZ S hS c p).2 (polyDivRemXPowSubZ S hS c q).2 := by
  have hsub : polySubZ p q = polyAddZ p (polyScaleZ (-1) q) := by
    apply polyEq_of_coeff_s5 (polyTrim_polySubZ_s5 _ _) (polyTrim_polyAddZ_s5 _ _)
    intro i; rw [polyCoeff_polySubZ_s5, polyCoeff_polyAddZ_s5, polyCoeff_polyScaleZ_s5]; omega
  have hsub2 : ∀ a b : IntPoly, polySubZ a b = polyAddZ a (polyScaleZ (-1) b) := fun a b => by
    apply polyEq_of_coeff_s5 (polyTrim_polySubZ_s5 _ _) (polyTrim_polyAddZ_s5 _ _)
    intro i; rw [polyCoeff_polySubZ_s5, polyCoeff_polyAddZ_s5, polyCoeff_polyScaleZ_s5]; omega
  rw [hsub, divRem_add_s5, divRem_scale_s5, ← hsub2]

private theorem mul_fK_P_bs_eq_scale_R_bs_s5 {k S : Nat} (hS : 1 ≤ S) (Q : IntPoly) :
    let AD := powDiffQuotZ (polyMonomialZ k 1) 3 S
    let P := (polyDivRemXPowSubZ S hS 2 (polyMulZ AD Q)).2
    let R := (polyDivRemXPowSubZ S hS 2 Q).2
    (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyXPowSubZ k 3) P)).2 =
      polyScaleZ ((2 ^ k : Int) - (3 ^ S : Int)) R := by
  intro AD P R
  let Q2 := powDiffQuotZ (polyMonomialZ S 1) 2 k
  let D_signed : Int := (2 ^ k : Int) - (3 ^ S : Int)
  have hAD_mul : polyMulZ AD (polyXPowSubZ k 3) =
      polySubZ (polyMonomialZ (k * S) 1) [3 ^ S] := by
    have h := powDiffQuotZ_mul_sub_proof_s5 (polyMonomialZ k 1) 3 S
    rw [polyPowZ_s5_monomial] at h; exact h
  have hQ2_mul : polyMulZ Q2 (polyXPowSubZ S 2) =
      polySubZ (polyMonomialZ (S * k) 1) [2 ^ k] := by
    have h := powDiffQuotZ_mul_sub_proof_s5 (polyMonomialZ S 1) 2 k
    rw [polyPowZ_s5_monomial] at h; exact h
  have hAD_decomp : polyMulZ (polyXPowSubZ k 3) AD =
      polyAddZ (polyMulZ Q2 (polyXPowSubZ S 2)) [D_signed] := by
    rw [polyMulZ_comm_s5, hAD_mul, hQ2_mul, Nat.mul_comm S k]
    apply polyEq_of_coeff_s5 (polyTrim_polySubZ_s5 _ _) (polyTrim_polyAddZ_s5 _ _)
    intro i
    rw [polyCoeff_polySubZ_s5, polyCoeff_polyAddZ_s5, polyCoeff_polySubZ_s5]
    cases i with
    | zero => simp only [polyCoeff_cons_zero_s5]; dsimp only [D_signed]; omega
    | succ _ => simp only [polyCoeff_cons_succ_s5, polyCoeff_nil_s5]; omega
  have hmul_eq : polyMulZ (polyXPowSubZ k 3) (polyMulZ AD Q) =
      polyAddZ (polyMulZ (polyMulZ Q2 Q) (polyXPowSubZ S 2)) (polyScaleZ D_signed Q) := by
    rw [← polyMulZ_assoc_s5, hAD_decomp, polyMulZ_add_left_s5, polyMulZ_assoc_s5,
        polyMulZ_comm_s5 (polyXPowSubZ S 2) Q, ← polyMulZ_assoc_s5]
    congr 1
    apply polyEq_of_coeff_s5 (polyTrim_polyMulZ_s5 _ _) (polyTrim_polyScaleZ_s5 _ _)
    intro i
    rw [polyCoeff_polyScaleZ_s5]
    cases i with
    | zero => rw [(polyCoeff_polyMulZ_cons D_signed [] Q).1]
    | succ i' => rw [(polyCoeff_polyMulZ_cons D_signed [] Q).2 i', polyCoeff_polyMulZ_nil_left, Int.add_zero]
  have hzero_rem : (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyMulZ Q2 Q) (polyXPowSubZ S 2))).2 = [] := by
    have heq : polyAddZ (polyMulZ (polyMulZ Q2 Q) (polyXPowSubZ S 2)) [] =
        polyTrim (polyMulZ (polyMulZ Q2 Q) (polyXPowSubZ S 2)) := by
      rw [polyAddZ_zero_right_s5]
    rw [divRem_of_eq_s5 hS 2 (by show ([] : IntPoly).length ≤ S; simp) heq]; rfl
  dsimp only [P]
  rw [← divRem_mul_right_s5 hS 2 (polyXPowSubZ k 3) (polyMulZ AD Q), hmul_eq, divRem_add_s5,
      hzero_rem, polyAddZ_zero_left_s5, divRem_scale_s5, polyTrim_polyScaleZ_s5]

/-- **`S5-B1b.1` (`canonical_quotient_never_constant_and_mod_exclusion`)**:
    For all `2 ≤ S` and `gcd(k, S) = 1` (covering both `3n+1` and `3n-1` signs), neither
    `P_{bs}(U)` nor the canonical quotient `bar_A(U)` can be constant on `0 ≤ i < S`, and
    `2^S ∣ bar_A[i]` with `3 ∤ bar_A[i]` for every coordinate `i < S`. -/
theorem canonical_quotient_never_constant_and_mod_exclusion
    (b0 : Block) (rest : List Block)
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e)
    (hS2 : 2 ≤ sumR (b0 :: rest))
    (hcop : Nat.gcd (sumRE (b0 :: rest)) (sumR (b0 :: rest)) = 1) :
    let bs := b0 :: rest
    let k := sumRE bs
    let S := sumR bs
    let hS : 1 ≤ S := sumR_pos_of_mem hall
    let AD := powDiffQuotZ (polyMonomialZ k 1) 3 S
    let P_bs := (polyDivRemXPowSubZ S hS 2 (polyMulZ AD (polyQZ bs))).2
    (¬ ∃ c : Int, ∀ i : Nat, i < S → polyCoeff P_bs i = c) ∧
    (∀ {A B : IntPoly},
      polyAddZ (polyMulZ A (polyXPowSubZ k 3)) (polyMulZ B (polyXPowSubZ S 2)) = polyQZ bs →
      let barA := (polyDivRemXPowSubZ S hS 2 A).2
      (¬ ∃ c : Int, ∀ i : Nat, i < S → polyCoeff barA i = c) ∧
      (∀ i : Nat, i < S → ((2 : Int) ^ S) ∣ polyCoeff barA i ∧ polyCoeff barA i % 3 ≠ 0)) := by
  intro bs k S hS AD P_bs
  have hpart2 := polyQZ_powU_S2_dvd_and_mod2_mod3_eval_pm1 b0 rest hall
  have hmod3_nz := hpart2.2.2.2.1 hcop
  have hnot_const_P : ¬ ∃ c : Int, ∀ i : Nat, i < S → polyCoeff P_bs i = c := by
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      have h0 := hmod3_nz 0 (by omega)
      rw [hc 0 (by omega)] at h0
      intro hceq0; subst hceq0; exact h0 rfl
    have hP_len : P_bs.length ≤ S :=
      (polyDivRemXPowSubZ_spec_s5 S hS 2 (polyMulZ AD (polyQZ bs))).2.1
    have h3P_len : (polyScaleZ 3 P_bs).length ≤ S :=
      Nat.le_trans (polyScaleZ_length_le_s5 3 P_bs) hP_len
    have hrel := @mul_fK_P_bs_eq_scale_R_bs_s5 k S hS (polyQZ bs)
    change (polyDivRemXPowSubZ S hS 2 (polyMulZ (polyXPowSubZ k 3) P_bs)).2 =
        polyScaleZ ((2 ^ k : Int) - (3 ^ S : Int)) (polyDivRemXPowSubZ S hS 2 (polyQZ bs)).2 at hrel
    have hxp_sub : polyMulZ (polyXPowSubZ k 3) P_bs =
        polySubZ (polyMulZ (polyMonomialZ k 1) P_bs) (polyScaleZ 3 P_bs) := by
      rw [polyXPowSubZ, polyMulZ_sub_left_s5]
      congr 1
      apply polyEq_of_coeff_s5 (polyTrim_polyMulZ_s5 _ _) (polyTrim_polyScaleZ_s5 _ _)
      intro i; rw [polyCoeff_polyScaleZ_s5]
      cases i with
      | zero => rw [(polyCoeff_polyMulZ_cons 3 [] P_bs).1]
      | succ i' => rw [(polyCoeff_polyMulZ_cons 3 [] P_bs).2 i', polyCoeff_polyMulZ_nil_left, Int.add_zero]
    rw [hxp_sub, divRem_sub_s5, divRem_rem_eq_self_s5 hS 2 h3P_len, polyTrim_polyScaleZ_s5] at hrel
    let q_k := k / S
    let r_k := k % S
    have hrk_lt : r_k < S := Nat.mod_lt k hS
    have hrk_pos : 1 ≤ r_k := Classical.byContradiction fun h0 => by
      have hrk0 : r_k = 0 := Nat.eq_zero_of_not_pos h0
      have hSk : S ∣ k := Nat.dvd_of_mod_eq_zero hrk0
      have hSg : S ∣ Nat.gcd k S := Nat.dvd_gcd hSk (Nat.dvd_refl S)
      rw [hcop] at hSg
      have hS1 : S ≤ 1 := Nat.le_of_dvd (by decide) hSg
      have hS2' : 2 ≤ S := hS2
      omega
    have hqk_pos : 1 ≤ q_k := Classical.byContradiction fun hq0 => by
      have hSk : S ≤ k := sumR_le_sumRE_s5 bs
      have hdiv := Nat.div_add_mod k S
      have hq0' : q_k = 0 := Nat.eq_zero_of_not_pos hq0
      dsimp only [q_k, r_k] at hdiv hq0'
      rw [hq0', Nat.mul_zero, Nat.zero_add] at hdiv
      omega
    let R_bs := (polyDivRemXPowSubZ S hS 2 (polyQZ bs)).2
    have hR0 : ∃ e0 : Nat, polyCoeff R_bs 0 = (2 : Int) ^ e0 := by
      obtain ⟨t, ht, hmt⟩ := bezout_mod_surj_s5 hS hcop 0 (by omega)
      exact (rem_polyQAuxZ_isPow2_s5 hS hcop bs hall (Nat.le_refl S) 0 (by omega)).1 ⟨t, ht, hmt⟩
    have hR1 : ∃ e1 : Nat, polyCoeff R_bs (S - 1) = (2 : Int) ^ e1 := by
      obtain ⟨t, ht, hmt⟩ := bezout_mod_surj_s5 hS hcop (S - 1) (by omega)
      exact (rem_polyQAuxZ_isPow2_s5 hS hcop bs hall (Nat.le_refl S) (S - 1) (by omega)).1 ⟨t, ht, hmt⟩
    obtain ⟨e0, he0⟩ := hR0
    obtain ⟨e1, he1⟩ := hR1
    have hrel0 := congrArg (fun p => polyCoeff p 0) hrel
    have hrel1 := congrArg (fun p => polyCoeff p (S - 1)) hrel
    dsimp only at hrel0 hrel1
    rw [polyCoeff_polySubZ_s5, polyCoeff_polyScaleZ_s5, polyCoeff_polyScaleZ_s5,
        divRem_mul_polyMonomialZ_coeff_s5 S hS k P_bs hP_len 0 (by omega)] at hrel0
    rw [polyCoeff_polySubZ_s5, polyCoeff_polyScaleZ_s5, polyCoeff_polyScaleZ_s5,
        divRem_mul_polyMonomialZ_coeff_s5 S hS k P_bs hP_len (S - 1) (by omega)] at hrel1
    have hnle0 : ¬ (k % S ≤ 0) := by change ¬ (r_k ≤ 0); omega
    have hle1 : k % S ≤ S - 1 := by change r_k ≤ S - 1; omega
    rw [if_neg hnle0, hc (0 + S - k % S) (by omega), hc 0 (by omega), he0] at hrel0
    rw [if_pos hle1, hc (S - 1 - k % S) (by omega), hc (S - 1) (by omega), he1] at hrel1
    let D_signed : Int := (2 ^ k : Int) - (3 ^ S : Int)
    have hcross : ((2 : Int) ^ (q_k + 1) - 3) * (2 : Int) ^ e1 * c =
        ((2 : Int) ^ q_k - 3) * (2 : Int) ^ e0 * c := by
      have hl : ((2 : Int) ^ (q_k + 1) - 3) * (2 : Int) ^ e1 * c =
          (((2 : Int) ^ (q_k + 1) * c - 3 * c)) * (2 : Int) ^ e1 := by
        rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]; congr 1 <;> ac_rfl
      have hr : (((2 : Int) ^ q_k * c - 3 * c)) * (2 : Int) ^ e0 =
          ((2 : Int) ^ q_k - 3) * (2 : Int) ^ e0 * c := by
        rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]; congr 1 <;> ac_rfl
      calc ((2 : Int) ^ (q_k + 1) - 3) * (2 : Int) ^ e1 * c
          = (((2 : Int) ^ (q_k + 1) * c - 3 * c)) * (2 : Int) ^ e1 := hl
        _ = (D_signed * (2 : Int) ^ e0) * (2 : Int) ^ e1 := by rw [hrel0]
        _ = (D_signed * (2 : Int) ^ e1) * (2 : Int) ^ e0 := by ac_rfl
        _ = (((2 : Int) ^ q_k * c - 3 * c)) * (2 : Int) ^ e0 := by rw [← hrel1]
        _ = ((2 : Int) ^ q_k - 3) * (2 : Int) ^ e0 * c := hr
    have hpow_eq : ((2 : Int) ^ (q_k + 1) - 3) * (2 : Int) ^ e1 =
        ((2 : Int) ^ q_k - 3) * (2 : Int) ^ e0 :=
      Int.eq_of_mul_eq_mul_right hc0 hcross
    rcases Nat.lt_or_ge q_k 2 with hq1 | hq2
    · have hq_eq1 : q_k = 1 := by omega
      rw [hq_eq1] at hpow_eq
      have h2_pos : ∀ m : Nat, (1 : Int) ≤ (2 : Int) ^ m := fun m => by
        induction m with | zero => decide | succ m ihm => rw [Int.pow_succ]; omega
      have ha := h2_pos e1
      have hb := h2_pos e0
      change (4 - 3) * (2 : Int) ^ e1 = (2 - 3) * (2 : Int) ^ e0 at hpow_eq
      omega
    · have h2qk_ge4 : 4 ≤ 2 ^ q_k := by
        have : 2 ^ 2 ≤ 2 ^ q_k := Nat.pow_le_pow_right (by decide) hq2
        simpa using this
      have h2qk1_ge8 : 8 ≤ 2 ^ (q_k + 1) := by
        rw [Nat.pow_succ]; omega
      have h2even : ∀ m : Nat, 1 ≤ m → 2 ^ m % 2 = 0 := fun m hm => by
        rw [show m = (m - 1) + 1 by omega, Nat.pow_succ]; omega
      let u₁ := 2 ^ (q_k + 1) - 3
      let u₂ := 2 ^ q_k - 3
      have hu₁_odd : u₁ % 2 = 1 := by
        have := h2even (q_k + 1) (by omega); dsimp only [u₁]; omega
      have hu₂_odd : u₂ % 2 = 1 := by
        have := h2even q_k (by omega); dsimp only [u₂]; omega
      have h2_cast : ∀ n : Nat, ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := fun n => by
        induction n with
        | zero => rfl
        | succ m ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]; rfl
      have hnat_eq : ((2 ^ e1 * u₁ : Nat) : Int) = ((2 ^ e0 * u₂ : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul, h2_cast e1, h2_cast e0]
        have hu1_c : (u₁ : Int) = (2 : Int) ^ (q_k + 1) - 3 := by
          have h2a := h2_cast (q_k + 1)
          dsimp only [u₁]
          omega
        have hu2_c : (u₂ : Int) = (2 : Int) ^ q_k - 3 := by
          have h2b := h2_cast q_k
          dsimp only [u₂]
          omega
        rw [hu1_c, hu2_c]
        calc (2 : Int) ^ e1 * ((2 : Int) ^ (q_k + 1) - 3)
            = ((2 : Int) ^ (q_k + 1) - 3) * (2 : Int) ^ e1 := Int.mul_comm _ _
          _ = ((2 : Int) ^ q_k - 3) * (2 : Int) ^ e0 := hpow_eq
          _ = (2 : Int) ^ e0 * ((2 : Int) ^ q_k - 3) := Int.mul_comm _ _
      have hu_eq := (pow2_mul_odd_unique_nat_s5 e1 u₁ e0 u₂ hu₁_odd hu₂_odd (Int.ofNat.inj hnat_eq)).2
      dsimp only [u₁, u₂] at hu_eq
      rw [Nat.pow_succ] at hu_eq
      omega
  refine ⟨hnot_const_P, ?_⟩
  intro A B hAB barA
  refine ⟨?_, (hpart2.2.2.2.2 hcop hAB).1⟩
  rintro ⟨c, hc⟩
  apply hnot_const_P
  refine ⟨((2 ^ k : Int) - (3 ^ S : Int)) * c, ?_⟩
  intro i hi
  have hP_eq : P_bs = polyScaleZ ((2 ^ k : Int) - (3 ^ S : Int)) barA :=
    canonical_P_eq_scale_barA_s5 hS hAB
  rw [hP_eq, polyCoeff_polyScaleZ_s5, hc i hi]

/-! ## Part 4 (`S5-B1b.2`): Squarefree `rad(D) = D` Power-Lattice Lift & Subchain/Valley Locks -/

private theorem exists_prime_dvd_s5 :
    ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrimeNat p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hp : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hnot
        apply hp
        intro d hd
        apply Classical.byContradiction
        intro hne
        apply hnot
        exact ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hd_pos : 1 ≤ d := by
        cases d with
        | zero => rcases hd with ⟨q, hq⟩; rw [Nat.zero_mul] at hq; omega
        | succ _ => omega
      have hd_lt : d < n := by
        have hle := Nat.le_of_dvd (by omega) hd
        omega
      obtain ⟨p, hp_prime, hpd⟩ := ih d hd_lt (by omega)
      exact ⟨p, hp_prime, Nat.dvd_trans hpd hd⟩

private theorem euclid_coprime_dvd_nat_s5 {u v z : Nat} (hv : 1 ≤ v) (hg : Nat.gcd u v = 1)
    (hdvd : v ∣ u * z) : v ∣ z := by
  obtain ⟨x, y, hxy⟩ := gcd_bezout_s5 v u
  rw [hg] at hxy
  have hz : (v : Int) ∣ (z : Int) := by
    rcases hdvd with ⟨q, hq⟩
    have h1 : (v : Int) ∣ ((u : Int) * (z : Int)) * x := ⟨(q : Int) * x, by
      have hq' : (u : Int) * (z : Int) = (v : Int) * (q : Int) := by omega
      rw [hq']; ac_rfl⟩
    have h2 : (v : Int) ∣ (v : Int) * ((z : Int) * y) := ⟨_, rfl⟩
    have hsum := Int.dvd_add h1 h2
    have heq : (z : Int) = ((u : Int) * (z : Int)) * x + (v : Int) * ((z : Int) * y) := by
      calc (z : Int) = (z : Int) * 1 := (Int.mul_one _).symm
        _ = (z : Int) * ((u : Int) * x + (v : Int) * y) := by rw [show (u : Int) * x + (v : Int) * y = 1 from hxy]
        _ = ((u : Int) * (z : Int)) * x + (v : Int) * ((z : Int) * y) := by
            rw [Int.mul_add]; ac_rfl
    rwa [← heq] at hsum
  rcases hz with ⟨q, hq⟩
  refine ⟨q.natAbs, ?_⟩
  have hnn : 0 ≤ q := Classical.byContradiction fun hneg => by
    have hv0 : (0 : Int) ≤ v := by omega
    have hv1 : (1 : Int) ≤ v := by omega
    have hq1 : q ≤ -1 := by omega
    have hle : (v : Int) * q ≤ (v : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hq1 hv0
    have hle2 : (v : Int) * (-1) = -(v : Int) := by omega
    omega
  have hq_eq : (q.natAbs : Int) = q := Int.natAbs_of_nonneg hnn
  exact Int.ofNat.inj (by simpa [hq_eq] using hq)

private theorem prime_dvd_mul_nat_s5 {p x y : Nat} (hp : IsPrimeNat p) (h : p ∣ x * y) :
    p ∣ x ∨ p ∣ y := by
  by_cases hpx : p ∣ x
  · exact Or.inl hpx
  · right
    have hg : Nat.gcd x p = 1 := by
      rcases hp.2 (Nat.gcd x p) (Nat.gcd_dvd_right x p) with h1 | hp_eq
      · exact h1
      · exfalso; exact hpx (hp_eq ▸ Nat.gcd_dvd_left x p)
    exact euclid_coprime_dvd_nat_s5 (by have := hp.1; omega) hg h

private theorem prime_dvd_pow_nat_s5 {p : Nat} (hp : IsPrimeNat p) :
    ∀ (t m : Nat), p ∣ m ^ t → p ∣ m
  | 0, _, h => by
      exfalso
      rw [Nat.pow_zero] at h
      have := Nat.le_of_dvd (by decide) h
      have := hp.1
      omega
  | t + 1, m, h => by
      rw [Nat.pow_succ, Nat.mul_comm] at h
      rcases prime_dvd_mul_nat_s5 hp h with hpm | hpt
      · exact hpm
      · exact prime_dvd_pow_nat_s5 hp t m hpt

private theorem int_dvd_iff_natAbs_dvd_s5 (d : Nat) (a : Int) :
    (d : Int) ∣ a ↔ d ∣ a.natAbs := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q.natAbs, ?_⟩
    have h := congrArg Int.natAbs hq
    have hdn : (d : Int).natAbs = d := rfl
    rw [Int.natAbs_mul, hdn] at h
    exact h
  · rintro ⟨q, hq⟩
    rcases Int.natAbs_eq a with ha | ha
    · refine ⟨(q : Int), ?_⟩
      rw [ha, hq, Int.natCast_mul]
    · refine ⟨-(q : Int), ?_⟩
      have ha' : a = -((a.natAbs : Nat) : Int) := ha
      rw [ha', hq, Int.natCast_mul, Int.mul_neg]

private theorem squarefree_coprime_mul_dvd_int_s5 {p D' : Nat} (_hp : 1 ≤ p) (hD' : 1 ≤ D')
    (hcop : Nat.gcd p D' = 1) {a : Int} (h1 : (p : Int) ∣ a) (h2 : (D' : Int) ∣ a) :
    ((p * D' : Nat) : Int) ∣ a := by
  rw [int_dvd_iff_natAbs_dvd_s5] at h1 h2 ⊢
  rcases h1 with ⟨q, hq⟩
  have hD'_dvd_q : D' ∣ q := euclid_coprime_dvd_nat_s5 hD' hcop (hq ▸ h2)
  rcases hD'_dvd_q with ⟨t, rfl⟩
  exact ⟨t, by rw [hq]; ac_rfl⟩

/-- **`S5-B1b.2` Helper (`squarefree_dvd_pow_imp_dvd`)**:
    For any squarefree `D` (`IsSquarefreeNat D`) and any `t ≥ 1`, `(D : Int) ∣ a ^ t → (D : Int) ∣ a`. -/
theorem squarefree_dvd_pow_imp_dvd (D : Nat) (hsq : IsSquarefreeNat D) :
    ∀ (t : Nat) (a : Int), 1 ≤ t → (D : Int) ∣ a ^ t → (D : Int) ∣ a := by
  induction D using Nat.strongRecOn with
  | _ D ih =>
    intro t a ht hdvd
    rcases Nat.lt_or_ge D 2 with hD1 | hD2
    · have hD_eq : D = 1 := by have := hsq.1; omega
      subst hD_eq; exact Int.one_dvd a
    · obtain ⟨p, hp, hpD⟩ := exists_prime_dvd_s5 D hD2
      rcases hpD with ⟨D', hDeq⟩
      have hD'_pos : 1 ≤ D' := by
        cases D' with
        | zero => rw [Nat.mul_zero] at hDeq; omega
        | succ _ => omega
      have hD'_lt : D' < D := by
        have hp2 : 2 ≤ p := hp.1
        calc D' = 1 * D' := (Nat.one_mul _).symm
          _ < p * D' := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = D := hDeq.symm
      have hp_ndvd_D' : ¬ (p ∣ D') := by
        intro ⟨q, hq⟩
        apply hsq.2 p hp
        exact ⟨q, by rw [hDeq, hq]; ac_rfl⟩
      have hcop : Nat.gcd p D' = 1 := by
        rcases hp.2 (Nat.gcd p D') (Nat.gcd_dvd_left p D') with h1 | hpeq
        · exact h1
        · exfalso; exact hp_ndvd_D' (hpeq ▸ Nat.gcd_dvd_right p D')
      have hsq' : IsSquarefreeNat D' := by
        refine ⟨hD'_pos, fun q hq hqq => hsq.2 q hq ?_⟩
        exact Nat.dvd_trans hqq ⟨p, by rw [hDeq]; ac_rfl⟩
      have hp_a : (p : Int) ∣ a := by
        have hp_at : (p : Int) ∣ a ^ t := Int.dvd_trans ⟨(D' : Int), by rw [hDeq, Int.natCast_mul]⟩ hdvd
        have hnatAbs_pow : ∀ (x : Int) (m : Nat), (x ^ m).natAbs = x.natAbs ^ m := fun x m => by
          induction m with
          | zero => rfl
          | succ m ih => rw [Int.pow_succ, Int.natAbs_mul, Nat.pow_succ, ih]
        rw [int_dvd_iff_natAbs_dvd_s5, hnatAbs_pow] at hp_at
        rw [int_dvd_iff_natAbs_dvd_s5]
        exact prime_dvd_pow_nat_s5 hp t a.natAbs hp_at
      have hD'_a : (D' : Int) ∣ a := by
        have hD'_at : (D' : Int) ∣ a ^ t :=
          Int.dvd_trans ⟨(p : Int), by rw [hDeq, Int.natCast_mul, Int.mul_comm]⟩ hdvd
        exact ih D' hD'_lt hsq' t a ht hD'_at
      rw [hDeq]
      exact squarefree_coprime_mul_dvd_int_s5 (by have := hp.1; omega) hD'_pos hcop hp_a hD'_a

private theorem blockX_pos_s5 {b : Block} (hr : 1 ≤ b.r) (hu : 1 ≤ b.u) : 1 ≤ blockX b := by
  have h2r : 2 ≤ 2 ^ b.r := by
    have : 2 ^ 1 ≤ 2 ^ b.r := Nat.pow_le_pow_right (by decide) hr
    simpa using this
  have hmul : 2 ≤ 2 ^ b.r * b.u := Nat.le_trans h2r (Nat.le_mul_of_pos_right _ hu)
  dsimp only [blockX]; omega

private theorem validChain_rotateOne_s5 {b0 : Block} {rest : List Block}
    (hcyc : ValidChain (b0 :: rest) b0.r b0.u) :
    match rotateOne (b0 :: rest) with
    | [] => True
    | c0 :: _ => ValidChain (rotateOne (b0 :: rest)) c0.r c0.u := by
  cases rest with
  | nil =>
    simpa [rotateOne] using hcyc
  | cons b1 rs =>
    dsimp only [rotateOne]
    have hcons : (b1 :: rs) ++ [b0] = b1 :: (rs ++ [b0]) := rfl
    rw [hcons]
    rcases hcyc with ⟨hb0e, hb0tr, hrest⟩
    have haux : ∀ (xs : List Block) (c0 : Block),
        ValidChain (c0 :: xs) b0.r b0.u →
          ValidChain (c0 :: (xs ++ [b0])) b1.r b1.u := by
      intro xs
      induction xs with
      | nil =>
        intro c0 hc
        rcases hc with ⟨hc_e, hc_tr⟩
        exact ⟨hc_e, hc_tr, hb0e, hb0tr⟩
      | cons x1 xrest ih =>
        intro c0 hc
        rcases hc with ⟨hc_e, hc_tr, htail⟩
        exact ⟨hc_e, hc_tr, ih x1 htail⟩
    exact haux rs b1 hrest

private theorem validChain_rotateBlocks_s5 (b0 : Block) (rest : List Block)
    (hcyc : ValidChain (b0 :: rest) b0.r b0.u) :
    ∀ j : Nat, match rotateBlocks j (b0 :: rest) with
      | [] => True
      | c0 :: _ => ValidChain (rotateBlocks j (b0 :: rest)) c0.r c0.u := by
  intro j
  induction j generalizing b0 rest with
  | zero => exact hcyc
  | succ j ih =>
    change match rotateBlocks j (rotateOne (b0 :: rest)) with
      | [] => True
      | c0 :: _ => ValidChain (rotateBlocks j (rotateOne (b0 :: rest))) c0.r c0.u
    have hrot := validChain_rotateOne_s5 hcyc
    cases h1 : rotateOne (b0 :: rest) with
    | nil =>
      have hlen := rotateOne_length_s5 (b0 :: rest)
      rw [h1] at hlen; simp at hlen
    | cons c0 crest =>
      rw [h1] at hrot
      exact ih c0 crest hrot

private theorem T_even_s5 (m : Nat) : T (2 * m) = m := by
  unfold T
  have h : (2 * m) % 2 = 0 := by omega
  simp [h]

private theorem iterT_add_s5 : ∀ a b x : Nat, iterT (a + b) x = iterT b (iterT a x)
  | 0, b, x => by simp [iterT]
  | a + 1, b, x => by
      rw [Nat.succ_add, iterT, iterT]
      exact iterT_add_s5 a b (T x)

private theorem iterT_succ_right_s5 (j x : Nat) : iterT (j + 1) x = T (iterT j x) := by
  rw [iterT_add_s5 j 1 x]; rfl

private theorem iterT_odd_run_step_s5 (r u : Nat) (hu : 1 ≤ u) :
    ∀ j : Nat, j ≤ r → iterT j (2 ^ r * u - 1) = 2 ^ (r - j) * 3 ^ j * u - 1
  | 0, _ => by simp [iterT]
  | j + 1, hj => by
      have ih := iterT_odd_run_step_s5 r u hu j (Nat.le_of_succ_le hj)
      rw [iterT_succ_right_s5, ih]
      let k := r - (j + 1)
      have hrj : r - j = k + 1 := by omega
      rw [hrj, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ k * 3 ^ j * u := by
        have h2 : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
        have h3 : 1 ≤ 3 ^ j := Nat.pow_pos (by decide)
        have h23 : 1 ≤ 2 ^ k * 3 ^ j := Nat.mul_pos h2 h3
        exact Nat.mul_pos h23 hu
      let m := 2 ^ k * 3 ^ j * u - 1
      have hm : 2 * m + 1 = (2 ^ k * 2) * 3 ^ j * u - 1 := by
        dsimp only [m]
        have hmul : 2 ^ k * 2 * 3 ^ j * u = 2 * (2 ^ k * 3 ^ j * u) := by ac_rfl
        rw [hmul]; omega
      rw [← hm, T_odd m]
      dsimp only [m]
      have hmul3 : 2 ^ k * 3 ^ (j + 1) * u = 3 * (2 ^ k * 3 ^ j * u) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [hmul3]; omega

private theorem iterT_even_run_step_s5 (e z : Nat) :
    ∀ j : Nat, j ≤ e → iterT j (2 ^ e * z) = 2 ^ (e - j) * z
  | 0, _ => by simp [iterT]
  | j + 1, hj => by
      have ih := iterT_even_run_step_s5 e z j (Nat.le_of_succ_le hj)
      rw [iterT_succ_right_s5, ih]
      let k := e - (j + 1)
      have hej : e - j = k + 1 := by omega
      rw [hej, Nat.pow_succ]
      have hmul : 2 ^ k * 2 * z = 2 * (2 ^ k * z) := by ac_rfl
      rw [hmul, T_even_s5]

private theorem iterT_block_odd_end_eq_s5 {b : Block} {r' u' : Nat}
    (hu : 1 ≤ b.u) (hu' : 1 ≤ u')
    (htr : 2 ^ (b.e + r') * u' + 1 = 3 ^ b.r * b.u + 2 ^ b.e) :
    iterT b.r (blockX b) = 2 ^ b.e * (2 ^ r' * u' - 1) := by
  have hodd := iterT_odd_run_step_s5 b.r b.u hu b.r (Nat.le_refl _)
  simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at hodd
  dsimp only [blockX]
  rw [hodd]
  have hpos' : 1 ≤ 2 ^ r' * u' := Nat.mul_pos (Nat.pow_pos (by decide)) hu'
  have h2e : 1 ≤ 2 ^ b.e := Nat.pow_pos (by decide)
  have h3r : 1 ≤ 3 ^ b.r * b.u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have hexp : 2 ^ (b.e + r') * u' = 2 ^ b.e * (2 ^ r' * u') := by
    rw [Nat.pow_add]; ac_rfl
  have hdist : 2 ^ b.e * (2 ^ r' * u' - 1) + 2 ^ b.e = 2 ^ b.e * (2 ^ r' * u') := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have : 2 ^ b.e ≤ 2 ^ b.e * (2 ^ r' * u') := Nat.le_mul_of_pos_right _ hpos'
    omega
  omega

private theorem block_step_iterT_s5 {b b' : Block} (hu : 1 ≤ b.u) (hu' : 1 ≤ b'.u)
    (htr : 2 ^ (b.e + b'.r) * b'.u + 1 = 3 ^ b.r * b.u + 2 ^ b.e) :
    iterT (b.r + b.e) (blockX b) = blockX b' := by
  rw [iterT_add_s5, iterT_block_odd_end_eq_s5 hu hu' htr,
      iterT_even_run_step_s5 b.e (2 ^ b'.r * b'.u - 1) b.e (Nat.le_refl _)]
  simp [blockX]

private theorem rotSumRE_blockX_s5 (b0 : Block) (rest : List Block)
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: rest) b0.r b0.u) :
    ∀ j : Nat,
      match rotateBlocks j (b0 :: rest) with
      | [] => True
      | c0 :: _ => iterT (rotSumRE_s5b1 j (b0 :: rest)) (blockX b0) = blockX c0 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have hsucc : rotateBlocks (j + 1) (b0 :: rest) = rotateOne (rotateBlocks j (b0 :: rest)) :=
      rotateBlocks_succ_right_s5 j (b0 :: rest)
    rw [hsucc]
    have hvc := validChain_rotateBlocks_s5 b0 rest hcyc j
    cases hcur : rotateBlocks j (b0 :: rest) with
    | nil =>
      have hlen := rotateBlocks_length_s5 j (b0 :: rest)
      rw [hcur] at hlen; simp at hlen
    | cons c0 crest =>
      rw [hcur] at hvc ih
      have hhd : (rotateBlocks j (b0 :: rest)).headD { r := 0, e := 0, u := 0 } = c0 := by
        rw [hcur]; rfl
      have hre : rotSumRE_s5b1 (j + 1) (b0 :: rest) =
          rotSumRE_s5b1 j (b0 :: rest) + (c0.r + c0.e) := by
        simp only [rotSumRE_s5b1, hhd]
      rw [hre, iterT_add_s5, ih]
      have hc0_mem := (mem_rotateBlocks_iff_s5 c0 j (b0 :: rest)).mp (hcur ▸ List.mem_cons_self _ _)
      have hc0 := hall c0 hc0_mem
      cases crest with
      | nil =>
        rcases hvc with ⟨_, hc0tr⟩
        dsimp only [rotateOne]
        exact block_step_iterT_s5 hc0.2.2 hc0.2.2 hc0tr
      | cons c1 crest' =>
        rcases hvc with ⟨_, hc0tr, _⟩
        have hc1_mem := (mem_rotateBlocks_iff_s5 c1 j (b0 :: rest)).mp
          (hcur ▸ List.mem_cons_of_mem _ (List.mem_cons_self _ _))
        have hc1 := hall c1 hc1_mem
        dsimp only [rotateOne]
        have hcons : (c1 :: crest') ++ [c0] = c1 :: (crest' ++ [c0]) := rfl
        rw [hcons]
        exact block_step_iterT_s5 hc0.2.2 hc1.2.2 hc0tr

private theorem pow2_le_pow3_nat_s5 : ∀ r : Nat, 2 ^ r ≤ 3 ^ r
  | 0 => by decide
  | r + 1 => by
      have ih := pow2_le_pow3_nat_s5 r
      have h2 : 0 ≤ 2 ^ r := Nat.zero_le _
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.le_trans (Nat.mul_le_mul_right 2 ih) (Nat.mul_le_mul_left (3 ^ r) (by decide : 2 ≤ 3))

private theorem pow2_lt_pow3_of_pos_s5 : ∀ r : Nat, 1 ≤ r → 2 ^ r < 3 ^ r
  | 0, hr => by omega
  | 1, _ => by decide
  | r + 2, _ => by
      have ih := pow2_lt_pow3_of_pos_s5 (r + 1) (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : 2 ^ (r + 1) * 2 < 3 ^ (r + 1) * 2 :=
        Nat.mul_lt_mul_of_pos_right ih (by decide)
      have h3p : 0 < 3 ^ (r + 1) := Nat.pow_pos (by decide)
      have h2 : 3 ^ (r + 1) * 2 < 3 ^ (r + 1) * 3 :=
        Nat.mul_lt_mul_of_pos_left (by decide) h3p
      exact Nat.lt_trans h1 h2

private theorem waveSum_pos_s5 :
    ∀ bs : List Block, bs ≠ [] → (∀ b ∈ bs, 1 ≤ b.r ∧ 1 ≤ b.e) → 1 ≤ waveSum bs
  | [], hne, _ => absurd rfl hne
  | b :: rest, _, hall => by
      have hb := hall b (List.mem_cons_self _ _)
      have h2lt3 : 2 ^ b.r < 3 ^ b.r := pow2_lt_pow3_of_pos_s5 b.r hb.1
      have hdiff : 1 ≤ 3 ^ b.r - 2 ^ b.r := by omega
      have h3pos : 1 ≤ 3 ^ sumR rest := Nat.pow_pos (by decide)
      have hterm : 1 ≤ 3 ^ sumR rest * (3 ^ b.r - 2 ^ b.r) := by
        calc 1 = 1 * 1 := (Nat.one_mul 1).symm
          _ ≤ 3 ^ sumR rest * (3 ^ b.r - 2 ^ b.r) := Nat.mul_le_mul h3pos hdiff
      dsimp only [waveSum]
      exact Nat.le_trans hterm (Nat.le_add_right _ _)

private theorem block_parity_prefix_s5 {b : Block} {r' u' : Nat}
    (hu : 1 ≤ b.u) (hu' : 1 ≤ u')
    (htr : 2 ^ (b.e + r') * u' + 1 = 3 ^ b.r * b.u + 2 ^ b.e) :
    (∀ d : Nat, d < b.r → parity d (blockX b) = 1) ∧
    (∀ d : Nat, d < b.e → parity (b.r + d) (blockX b) = 0) := by
  constructor
  · intro d hd
    dsimp only [parity, blockX]
    rw [iterT_odd_run_step_s5 b.r b.u hu d (Nat.le_of_lt hd)]
    have hpos : 1 ≤ 2 ^ (b.r - d - 1) * 3 ^ d * b.u :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) hu
    have hpow : b.r - d = (b.r - d - 1) + 1 := by omega
    rw [hpow, Nat.pow_succ]
    have hmul : 2 ^ (b.r - d - 1) * 2 * 3 ^ d * b.u = 2 * (2 ^ (b.r - d - 1) * 3 ^ d * b.u) := by
      ac_rfl
    rw [hmul]; omega
  · intro d hd
    dsimp only [parity]
    rw [iterT_add_s5, iterT_block_odd_end_eq_s5 hu hu' htr,
        iterT_even_run_step_s5 b.e (2 ^ r' * u' - 1) d (Nat.le_of_lt hd)]
    have hpow : b.e - d = (b.e - d - 1) + 1 := by omega
    rw [hpow, Nat.pow_succ]
    have hmul : 2 ^ (b.e - d - 1) * 2 * (2 ^ r' * u' - 1) =
        2 * (2 ^ (b.e - d - 1) * (2 ^ r' * u' - 1)) := by ac_rfl
    rw [hmul]; omega

private theorem block_runs_lt_cap_s5 {b : Block} {r' u' L : Nat}
    (_hr : 1 ≤ b.r) (hu : 1 ≤ b.u) (hr' : 1 ≤ r') (hu' : 1 ≤ u') (hL : 1 ≤ L)
    (htr : 2 ^ (b.e + r') * u' + 1 = 3 ^ b.r * b.u + 2 ^ b.e)
    (hlt : ∀ t : Nat, iterT t (blockX b) < 2 ^ L) :
    b.r < L ∧ b.e < L := by
  constructor
  · apply Classical.byContradiction; intro hge
    have hLr : L ≤ b.r := by omega
    have hrun := iterT_odd_run_step_s5 b.r b.u hu L hLr
    have hltL := hlt L
    dsimp only [blockX] at hltL
    rw [hrun] at hltL
    have h2 : 1 ≤ 2 ^ (b.r - L) := Nat.pow_pos (by decide)
    have h3 : 1 ≤ 3 ^ L := Nat.pow_pos (by decide)
    have h3le : 3 ^ L ≤ 2 ^ (b.r - L) * 3 ^ L := Nat.le_mul_of_pos_left (3 ^ L) h2
    have h3le' : 3 ^ L ≤ 2 ^ (b.r - L) * 3 ^ L * b.u :=
      Nat.le_trans h3le (Nat.le_mul_of_pos_right _ hu)
    have h2lt3 := pow2_lt_pow3_of_pos_s5 L hL
    omega
  · apply Classical.byContradiction; intro hge
    have hLe : L ≤ b.e := by omega
    have hlt_r := hlt b.r
    rw [iterT_block_odd_end_eq_s5 hu hu' htr] at hlt_r
    have h2r' : 2 ≤ 2 ^ r' := by
      have : 2 ^ 1 ≤ 2 ^ r' := Nat.pow_le_pow_right (by decide) hr'
      simpa using this
    have hpos_x' : 1 ≤ 2 ^ r' * u' - 1 := by
      have : 2 ≤ 2 ^ r' * u' := Nat.le_trans h2r' (Nat.le_mul_of_pos_right _ hu')
      omega
    have hpow_le : 2 ^ L ≤ 2 ^ b.e := Nat.pow_le_pow_right (by decide) hLe
    have hmul_le : 2 ^ b.e ≤ 2 ^ b.e * (2 ^ r' * u' - 1) :=
      Nat.le_mul_of_pos_right _ hpos_x'
    omega

private theorem validChain_single_cramer_waveSum_s5 (c0 : Block) (r_end u_end : Nat)
    (hu0 : 1 ≤ c0.u) (hu_end : 1 ≤ u_end)
    (htr : 2 ^ (c0.e + r_end) * u_end + 1 = 3 ^ c0.r * c0.u + 2 ^ c0.e) :
    2 ^ (c0.r + c0.e) * (2 ^ r_end * u_end - 1) =
      3 ^ c0.r * blockX c0 + (3 ^ c0.r - 2 ^ c0.r) := by
  have hx0 : blockX c0 + 1 = 2 ^ c0.r * c0.u := by
    dsimp only [blockX]
    have hpos0 : 1 ≤ 2 ^ c0.r * c0.u := Nat.mul_pos (Nat.pow_pos (by decide)) hu0
    omega
  have hx1 : (2 ^ r_end * u_end - 1) + 1 = 2 ^ r_end * u_end := by
    have hpos1 : 1 ≤ 2 ^ r_end * u_end := Nat.mul_pos (Nat.pow_pos (by decide)) hu_end
    omega
  have hmul_tr : 2 ^ (c0.r + c0.e) * (2 ^ r_end * u_end) + 2 ^ c0.r =
      3 ^ c0.r * (2 ^ c0.r * c0.u) + 2 ^ (c0.r + c0.e) := by
    have hl : 2 ^ (c0.r + c0.e) * (2 ^ r_end * u_end) + 2 ^ c0.r =
        2 ^ c0.r * (2 ^ (c0.e + r_end) * u_end + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.pow_add]; ac_rfl
    have hr_eq : 3 ^ c0.r * (2 ^ c0.r * c0.u) + 2 ^ (c0.r + c0.e) =
        2 ^ c0.r * (3 ^ c0.r * c0.u + 2 ^ c0.e) := by
      rw [Nat.mul_add, Nat.pow_add]; ac_rfl
    rw [hl, hr_eq, htr]
  have h2le3 : 2 ^ c0.r ≤ 3 ^ c0.r := pow2_le_pow3_nat_s5 c0.r
  have hl_exp : 2 ^ (c0.r + c0.e) * (2 ^ r_end * u_end) =
      2 ^ (c0.r + c0.e) * (2 ^ r_end * u_end - 1) + 2 ^ (c0.r + c0.e) := by
    calc 2 ^ (c0.r + c0.e) * (2 ^ r_end * u_end)
        = 2 ^ (c0.r + c0.e) * ((2 ^ r_end * u_end - 1) + 1) := by rw [hx1]
      _ = 2 ^ (c0.r + c0.e) * (2 ^ r_end * u_end - 1) + 2 ^ (c0.r + c0.e) := by
          rw [Nat.mul_add, Nat.mul_one]
  have hr_exp : 3 ^ c0.r * (2 ^ c0.r * c0.u) = 3 ^ c0.r * blockX c0 + 3 ^ c0.r := by
    calc 3 ^ c0.r * (2 ^ c0.r * c0.u)
        = 3 ^ c0.r * (blockX c0 + 1) := by rw [hx0]
      _ = 3 ^ c0.r * blockX c0 + 3 ^ c0.r := by rw [Nat.mul_add, Nat.mul_one]
  rw [hl_exp, hr_exp] at hmul_tr
  omega

private theorem validChain_subchain_cramer_waveSum_s5 :
    ∀ (ptail : List Block) (c0 : Block) (r_end u_end : Nat),
      1 ≤ c0.r → 1 ≤ c0.e → 1 ≤ c0.u →
      (∀ b ∈ ptail, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      1 ≤ r_end → 1 ≤ u_end →
      ValidChain (c0 :: ptail) r_end u_end →
      2 ^ sumRE (c0 :: ptail) * iterT (sumRE (c0 :: ptail)) (blockX c0) =
        3 ^ sumR (c0 :: ptail) * blockX c0 + waveSum (c0 :: ptail)
  | [], c0, r_end, u_end, _hr0, _he0, hu0, _, _hr_end, hu_end, hvc => by
      rcases hvc with ⟨_, htr⟩
      have hstep : iterT (c0.r + c0.e) (blockX c0) = 2 ^ r_end * u_end - 1 := by
        rw [iterT_add_s5, iterT_block_odd_end_eq_s5 hu0 hu_end htr,
            iterT_even_run_step_s5 c0.e (2 ^ r_end * u_end - 1) c0.e (Nat.le_refl _)]
        simp
      have hre : sumRE [c0] = c0.r + c0.e := by simp [sumRE]
      have hr : sumR [c0] = c0.r := by simp [sumR]
      have hw : waveSum [c0] = 3 ^ c0.r - 2 ^ c0.r := by simp [waveSum, sumR]
      rw [hre, hr, hw, hstep]
      exact validChain_single_cramer_waveSum_s5 c0 r_end u_end hu0 hu_end htr
  | c1 :: rest, c0, r_end, u_end, _hr0, _he0, hu0, hrest, hr_end, hu_end, hvc => by
      rcases hvc with ⟨_, hc0tr, htail⟩
      have hc1 := hrest c1 (List.mem_cons_self _ _)
      have hrest' : ∀ b ∈ rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u :=
        fun b hb => hrest b (List.mem_cons_of_mem _ hb)
      have hhead : 2 ^ (c0.r + c0.e) * blockX c1 =
          3 ^ c0.r * blockX c0 + (3 ^ c0.r - 2 ^ c0.r) := by
        simpa [blockX] using validChain_single_cramer_waveSum_s5 c0 c1.r c1.u hu0 hc1.2.2 hc0tr
      have hhead_step : iterT (c0.r + c0.e) (blockX c0) = blockX c1 :=
        block_step_iterT_s5 hu0 hc1.2.2 hc0tr
      have hih := validChain_subchain_cramer_waveSum_s5 rest c1 r_end u_end
        hc1.1 hc1.2.1 hc1.2.2 hrest' hr_end hu_end htail
      have hre_cons : sumRE (c0 :: c1 :: rest) = (c0.r + c0.e) + sumRE (c1 :: rest) := rfl
      have hr_cons : sumR (c0 :: c1 :: rest) = c0.r + sumR (c1 :: rest) := rfl
      have hw_cons : waveSum (c0 :: c1 :: rest) =
          3 ^ sumR (c1 :: rest) * (3 ^ c0.r - 2 ^ c0.r) +
          2 ^ (c0.r + c0.e) * waveSum (c1 :: rest) := rfl
      rw [hre_cons, hr_cons, hw_cons, iterT_add_s5, hhead_step,
          Nat.pow_add 2 (c0.r + c0.e) (sumRE (c1 :: rest)),
          Nat.pow_add 3 c0.r (sumR (c1 :: rest))]
      calc (2 ^ (c0.r + c0.e) * 2 ^ sumRE (c1 :: rest)) *
              iterT (sumRE (c1 :: rest)) (blockX c1)
          = 2 ^ (c0.r + c0.e) *
              (2 ^ sumRE (c1 :: rest) * iterT (sumRE (c1 :: rest)) (blockX c1)) := by ac_rfl
        _ = 2 ^ (c0.r + c0.e) *
              (3 ^ sumR (c1 :: rest) * blockX c1 + waveSum (c1 :: rest)) := by rw [hih]
        _ = 3 ^ sumR (c1 :: rest) * (2 ^ (c0.r + c0.e) * blockX c1) +
              2 ^ (c0.r + c0.e) * waveSum (c1 :: rest) := by
            rw [Nat.mul_add]
            have : 2 ^ (c0.r + c0.e) * (3 ^ sumR (c1 :: rest) * blockX c1) =
                3 ^ sumR (c1 :: rest) * (2 ^ (c0.r + c0.e) * blockX c1) := by ac_rfl
            rw [this]
        _ = 3 ^ sumR (c1 :: rest) * (3 ^ c0.r * blockX c0 + (3 ^ c0.r - 2 ^ c0.r)) +
              2 ^ (c0.r + c0.e) * waveSum (c1 :: rest) := by rw [hhead]
        _ = (3 ^ c0.r * 3 ^ sumR (c1 :: rest)) * blockX c0 +
              (3 ^ sumR (c1 :: rest) * (3 ^ c0.r - 2 ^ c0.r) +
                2 ^ (c0.r + c0.e) * waveSum (c1 :: rest)) := by
            rw [Nat.mul_add, Nat.add_assoc]
            have : 3 ^ sumR (c1 :: rest) * (3 ^ c0.r * blockX c0) =
                (3 ^ c0.r * 3 ^ sumR (c1 :: rest)) * blockX c0 := by ac_rfl
            rw [this]

private theorem rotSumRE_succ_cons_s5 (j : Nat) (b : Block) (xs : List Block) :
    rotSumRE_s5b1 (j + 1) (b :: xs) = (b.r + b.e) + rotSumRE_s5b1 j (xs ++ [b]) := by
  induction j with
  | zero =>
    simp only [rotSumRE_s5b1, rotateBlocks, List.headD]
    omega
  | succ j ih =>
    have hsucc : rotateBlocks (j + 1) (b :: xs) = rotateBlocks j (xs ++ [b]) := rfl
    change rotSumRE_s5b1 (j + 1) (b :: xs) +
        (((rotateBlocks (j + 1) (b :: xs)).headD { r := 0, e := 0, u := 0 }).r +
         ((rotateBlocks (j + 1) (b :: xs)).headD { r := 0, e := 0, u := 0 }).e) =
      (b.r + b.e) + (rotSumRE_s5b1 j (xs ++ [b]) +
        (((rotateBlocks j (xs ++ [b])).headD { r := 0, e := 0, u := 0 }).r +
         ((rotateBlocks j (xs ++ [b])).headD { r := 0, e := 0, u := 0 }).e))
    rw [ih, hsucc]
    omega

private theorem take_append_of_le_s5 {α : Type} :
    ∀ (j : Nat) (xs ys : List α), j ≤ xs.length → (xs ++ ys).take j = xs.take j
  | 0, _, _, _ => by simp
  | _ + 1, [], _, h => by simp at h
  | j + 1, x :: xs, ys, h => by
      simp only [List.length_cons] at h
      simp only [List.cons_append, List.take_succ_cons]
      rw [take_append_of_le_s5 j xs ys (by omega)]

private theorem rotSumRE_eq_sumRE_take_s5 :
    ∀ (j : Nat) (bs : List Block), j ≤ bs.length → rotSumRE_s5b1 j bs = sumRE (bs.take j)
  | 0, _, _ => by simp [rotSumRE_s5b1, sumRE]
  | _ + 1, [], h => by simp at h
  | j + 1, b :: xs, h => by
      simp only [List.length_cons] at h
      have hlen : j ≤ (xs ++ [b]).length := by simp; omega
      rw [rotSumRE_succ_cons_s5, rotSumRE_eq_sumRE_take_s5 j (xs ++ [b]) hlen,
          take_append_of_le_s5 j xs [b] (by omega)]
      simp [sumRE]

private theorem rotSumRE_strict_mono_lt_k_s5 {b0 : Block} {rest : List Block}
    (hall : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) :
    ∀ {j₁ j₂ : Nat}, j₁ < j₂ → j₂ < (b0 :: rest).length →
      rotSumRE_s5b1 j₁ (b0 :: rest) < rotSumRE_s5b1 j₂ (b0 :: rest) ∧
      rotSumRE_s5b1 j₂ (b0 :: rest) < sumRE (b0 :: rest) := by
  have hstep : ∀ j : Nat, j < (b0 :: rest).length →
      rotSumRE_s5b1 j (b0 :: rest) < rotSumRE_s5b1 (j + 1) (b0 :: rest) := by
    intro j hj
    cases hcur : rotateBlocks j (b0 :: rest) with
    | nil =>
      have hlen := rotateBlocks_length_s5 j (b0 :: rest)
      rw [hcur] at hlen
      simp only [List.length_nil, List.length_cons] at hlen
      omega
    | cons hd tl =>
      have hhd_mem := (mem_rotateBlocks_iff_s5 hd j (b0 :: rest)).mp
        (hcur ▸ List.mem_cons_self _ _)
      have hhd := hall hd hhd_mem
      have hhd_eq : (rotateBlocks j (b0 :: rest)).headD { r := 0, e := 0, u := 0 } = hd := by
        rw [hcur]; rfl
      dsimp only [rotSumRE_s5b1]
      rw [hhd_eq]
      omega
  have hmono : ∀ a b : Nat, a < b → b ≤ (b0 :: rest).length →
      rotSumRE_s5b1 a (b0 :: rest) < rotSumRE_s5b1 b (b0 :: rest) := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
      · exact Nat.lt_trans (ih hlt (by omega)) (hstep b (by omega))
      · exact hstep a (by omega)
  intro j₁ j₂ h12 h2len
  have hlt12 := hmono j₁ j₂ h12 (Nat.le_of_lt h2len)
  have hlt2n := hmono j₂ (b0 :: rest).length h2len (Nat.le_refl _)
  have hfull : rotSumRE_s5b1 (b0 :: rest).length (b0 :: rest) = sumRE (b0 :: rest) := by
    rw [rotSumRE_eq_sumRE_take_s5 _ _ (Nat.le_refl _), List.take_length]
  rw [hfull] at hlt2n
  exact ⟨hlt12, hlt2n⟩

private theorem parity_validChain_prefix_eq_s5 :
    ∀ (sub₁ sub₂ : List Block) (t₁ t₂ n r₁ u₁ r₂ u₂ : Nat),
      (∀ b ∈ sub₁, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      (∀ b ∈ sub₂, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u) →
      1 ≤ r₁ → 1 ≤ u₁ → 1 ≤ r₂ → 1 ≤ u₂ →
      ValidChain sub₁ r₁ u₁ → ValidChain sub₂ r₂ u₂ →
      (sub₁ = [] ∨ ∃ c₁ ∈ sub₁, iterT t₁ n = blockX c₁ ∧ sub₁.head? = some c₁) →
      (sub₂ = [] ∨ ∃ c₂ ∈ sub₂, iterT t₂ n = blockX c₂ ∧ sub₂.head? = some c₂) →
      sub₁.map (fun b => (b.r, b.e)) = sub₂.map (fun b => (b.r, b.e)) →
      ∀ d : Nat, d < sumRE sub₁ → parity (t₁ + d) n = parity (t₂ + d) n
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, d, hd => by
      simp [sumRE] at hd
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmap, _, _ => by
      simp at hmap
  | b₁ :: rest₁, b₂ :: rest₂, t₁, t₂, n, r₁, u₁, r₂, u₂,
      hpos₁, hpos₂, hr₁, hu₁, hr₂, hu₂, hvc₁, hvc₂, hst₁, hst₂, hmap, d, hd => by
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmap
      rcases hmap with ⟨⟨hreq, heeq⟩, hmap_rest⟩
      have hb₁ := hpos₁ b₁ (List.mem_cons_self _ _)
      have hb₂ := hpos₂ b₂ (List.mem_cons_self _ _)
      have ht₁ : iterT t₁ n = blockX b₁ := by
        rcases hst₁ with hnil | ⟨c₁, _, hxt, hhd⟩
        · simp at hnil
        · simp at hhd; rw [← hhd] at hxt; exact hxt
      have ht₂ : iterT t₂ n = blockX b₂ := by
        rcases hst₂ with hnil | ⟨c₂, _, hxt, hhd⟩
        · simp at hnil
        · simp at hhd; rw [← hhd] at hxt; exact hxt
      have hd' : d < (b₁.r + b₁.e) + sumRE rest₁ := hd
      rcases Nat.lt_or_ge d b₁.r with hdr | hdr_ge
      · have hp1 : parity (t₁ + d) n = parity d (blockX b₁) := by
          dsimp only [parity]; rw [iterT_add_s5, ht₁]
        have hp2 : parity (t₂ + d) n = parity d (blockX b₂) := by
          dsimp only [parity]; rw [iterT_add_s5, ht₂]
        have h1 : parity d (blockX b₁) = 1 := by
          cases rest₁ with
          | nil =>
            rcases hvc₁ with ⟨_, htr₁⟩
            exact (block_parity_prefix_s5 hb₁.2.2 hu₁ htr₁).1 d hdr
          | cons b₁' _ =>
            rcases hvc₁ with ⟨_, htr₁, _⟩
            have hb₁' := hpos₁ b₁' (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
            exact (block_parity_prefix_s5 hb₁.2.2 hb₁'.2.2 htr₁).1 d hdr
        have h2 : parity d (blockX b₂) = 1 := by
          have hdr2 : d < b₂.r := by omega
          cases rest₂ with
          | nil =>
            rcases hvc₂ with ⟨_, htr₂⟩
            exact (block_parity_prefix_s5 hb₂.2.2 hu₂ htr₂).1 d hdr2
          | cons b₂' _ =>
            rcases hvc₂ with ⟨_, htr₂, _⟩
            have hb₂' := hpos₂ b₂' (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
            exact (block_parity_prefix_s5 hb₂.2.2 hb₂'.2.2 htr₂).1 d hdr2
        rw [hp1, hp2, h1, h2]
      · rcases Nat.lt_or_ge d (b₁.r + b₁.e) with hde | hde_ge
        · have hde' : d - b₁.r < b₁.e := by omega
          have hd_eq₁ : t₁ + d = t₁ + (b₁.r + (d - b₁.r)) := by omega
          have hd_eq₂ : t₂ + d = t₂ + (b₂.r + (d - b₂.r)) := by omega
          have hp1 : parity (t₁ + d) n = parity (b₁.r + (d - b₁.r)) (blockX b₁) := by
            dsimp only [parity]; rw [hd_eq₁, iterT_add_s5, ht₁]
          have hp2 : parity (t₂ + d) n = parity (b₂.r + (d - b₂.r)) (blockX b₂) := by
            dsimp only [parity]; rw [hd_eq₂, iterT_add_s5, ht₂]
          have h1 : parity (b₁.r + (d - b₁.r)) (blockX b₁) = 0 := by
            cases rest₁ with
            | nil =>
              rcases hvc₁ with ⟨_, htr₁⟩
              exact (block_parity_prefix_s5 hb₁.2.2 hu₁ htr₁).2 (d - b₁.r) hde'
            | cons b₁' _ =>
              rcases hvc₁ with ⟨_, htr₁, _⟩
              have hb₁' := hpos₁ b₁' (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
              exact (block_parity_prefix_s5 hb₁.2.2 hb₁'.2.2 htr₁).2 (d - b₁.r) hde'
          have h2 : parity (b₂.r + (d - b₂.r)) (blockX b₂) = 0 := by
            have hde2' : d - b₂.r < b₂.e := by omega
            cases rest₂ with
            | nil =>
              rcases hvc₂ with ⟨_, htr₂⟩
              exact (block_parity_prefix_s5 hb₂.2.2 hu₂ htr₂).2 (d - b₂.r) hde2'
            | cons b₂' _ =>
              rcases hvc₂ with ⟨_, htr₂, _⟩
              have hb₂' := hpos₂ b₂' (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
              exact (block_parity_prefix_s5 hb₂.2.2 hb₂'.2.2 htr₂).2 (d - b₂.r) hde2'
          rw [hp1, hp2, h1, h2]
        · cases rest₁ with
          | nil =>
            simp [sumRE] at hd'; omega
          | cons b₁' tl₁ =>
            cases rest₂ with
            | nil => simp at hmap_rest
            | cons b₂' tl₂ =>
              rcases hvc₁ with ⟨_, htr₁, hvc₁'⟩
              rcases hvc₂ with ⟨_, htr₂, hvc₂'⟩
              have hb₁' := hpos₁ b₁' (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
              have hb₂' := hpos₂ b₂' (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
              have ht₁' : iterT (t₁ + (b₁.r + b₁.e)) n = blockX b₁' := by
                rw [iterT_add_s5, ht₁]
                exact block_step_iterT_s5 hb₁.2.2 hb₁'.2.2 htr₁
              have ht₂' : iterT (t₂ + (b₂.r + b₂.e)) n = blockX b₂' := by
                rw [iterT_add_s5, ht₂]
                exact block_step_iterT_s5 hb₂.2.2 hb₂'.2.2 htr₂
              have hrest1 : ∀ b ∈ b₁' :: tl₁, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u :=
                fun b hb => hpos₁ b (List.mem_cons_of_mem _ hb)
              have hrest2 : ∀ b ∈ b₂' :: tl₂, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u :=
                fun b hb => hpos₂ b (List.mem_cons_of_mem _ hb)
              have hd_sub : d - (b₁.r + b₁.e) < sumRE (b₁' :: tl₁) := by omega
              have hih := parity_validChain_prefix_eq_s5 (b₁' :: tl₁) (b₂' :: tl₂)
                (t₁ + (b₁.r + b₁.e)) (t₂ + (b₂.r + b₂.e)) n r₁ u₁ r₂ u₂
                hrest1 hrest2 hr₁ hu₁ hr₂ hu₂ hvc₁' hvc₂'
                (Or.inr ⟨b₁', List.mem_cons_self _ _, ht₁', rfl⟩)
                (Or.inr ⟨b₂', List.mem_cons_self _ _, ht₂', rfl⟩)
                hmap_rest (d - (b₁.r + b₁.e)) hd_sub
              have heq1 : t₁ + d = (t₁ + (b₁.r + b₁.e)) + (d - (b₁.r + b₁.e)) := by omega
              have heq2 : t₂ + d = (t₂ + (b₂.r + b₂.e)) + (d - (b₁.r + b₁.e)) := by omega
              rw [heq1, heq2]
              exact hih

private theorem parity_eq_imp_bitPack_eq_s5 :
    ∀ (L t₁ t₂ n : Nat),
      (∀ d : Nat, d < L → parity (t₁ + d) n = parity (t₂ + d) n) →
      bitPack L t₁ n = bitPack L t₂ n
  | 0, _, _, _, _ => rfl
  | L + 1, t₁, t₂, n, h => by
      dsimp only [bitPack]
      have h0 := h 0 (Nat.zero_lt_succ L)
      simp only [Nat.add_zero] at h0
      have htail : ∀ d : Nat, d < L → parity ((t₁ + 1) + d) n = parity ((t₂ + 1) + d) n := by
        intro d hd
        have := h (d + 1) (Nat.succ_lt_succ hd)
        have ha1 : t₁ + 1 + d = t₁ + (d + 1) := by omega
        have ha2 : t₂ + 1 + d = t₂ + (d + 1) := by omega
        rw [ha1, ha2]
        exact this
      rw [h0, parity_eq_imp_bitPack_eq_s5 L (t₁ + 1) (t₂ + 1) n htail]

private theorem drop_append_of_le_s5 {α : Type} :
    ∀ (j : Nat) (xs ys : List α), j ≤ xs.length → (xs ++ ys).drop j = xs.drop j ++ ys
  | 0, _, _, _ => by simp
  | _ + 1, [], _, h => by simp at h
  | j + 1, _ :: xs, ys, h => by
      simp only [List.length_cons] at h
      simp only [List.cons_append, List.drop_succ_cons]
      exact drop_append_of_le_s5 j xs ys (by omega)

private theorem rotateBlocks_eq_drop_append_take_s5 :
    ∀ (j : Nat) (xs : List Block), j ≤ xs.length → rotateBlocks j xs = xs.drop j ++ xs.take j
  | 0, xs, _ => by simp [rotateBlocks]
  | j + 1, [], h => by simp at h
  | j + 1, x :: xs, h => by
      simp only [List.length_cons] at h
      have hj : j ≤ (xs ++ [x]).length := by simp; omega
      change rotateBlocks j (xs ++ [x]) = xs.drop j ++ (x :: xs.take j)
      rw [rotateBlocks_eq_drop_append_take_s5 j (xs ++ [x]) hj,
          drop_append_of_le_s5 j xs [x] (by omega),
          take_append_of_le_s5 j xs [x] (by omega),
          List.append_assoc]
      rfl

private theorem mem_split_s5 {α : Type} :
    ∀ {xs : List α} {b : α}, b ∈ xs → ∃ pre post, xs = pre ++ b :: post
  | [], _, h => by simp at h
  | x :: xs, b, h => by
      rcases List.mem_cons.mp h with rfl | hxs
      · exact ⟨[], xs, rfl⟩
      · obtain ⟨pre, post, rfl⟩ := mem_split_s5 hxs
        exact ⟨x :: pre, post, rfl⟩

private theorem exists_rotateBlocks_head_s5 (xs : List Block) (b : Block) (hb : b ∈ xs) :
    ∃ j : Nat, j < xs.length ∧ ∃ tail, rotateBlocks j xs = b :: tail := by
  obtain ⟨pre, post, rfl⟩ := mem_split_s5 hb
  refine ⟨pre.length, by simp, post ++ pre, ?_⟩
  have hle : pre.length ≤ (pre ++ b :: post).length := by simp
  rw [rotateBlocks_eq_drop_append_take_s5 pre.length (pre ++ b :: post) hle,
      drop_append_of_le_s5 pre.length pre (b :: post) (Nat.le_refl _),
      List.drop_length, List.nil_append,
      take_append_of_le_s5 pre.length pre (b :: post) (Nat.le_refl _),
      List.take_length]
  rfl

private theorem lt_winLen37_imp_mul100_lt_s5 (a k : Nat) (h : a < winLen37 k) :
    100 * a < 37 * k := by
  dsimp only [winLen37] at h
  have hdiv := Nat.div_add_mod (37 * k + 99) 100
  have hmod := Nat.mod_lt (37 * k + 99) (by decide : 0 < 100)
  omega

/-- **`S5-B1b.2` (`radD_squarefree_lattice_power_lift_and_subchain_exclusion`)**:
    Under squarefree `rad(D) = D` (`IsSquarefreeNat D`), couples M67 (`bar_A` / block rotations),
    M68 (`winLen37 k`, `orbitLinComb`), and M48 (Valley-LTE) to establish:
    1. **Squarefree Power-Lattice Lock**: For any `p_exp ≥ 1`, `(D : Int) ∣ (orbitLinComb n terms) ^ p_exp`
       with `(coeffL1Norm terms) ^ 100 ≤ D ^ 63` forces `orbitLinComb n terms = 0`.
    2. **Short Sub-Chain `waveSum` Power Lock**: No non-empty proper sub-chain `sub` with
       `(2 ^ sumRE sub + 3 ^ sumR sub) ^ 100 ≤ D ^ 63` can satisfy `D ∣ (waveSum sub) ^ p_exp` (`p_exp ≥ 1`).
    3. **Run-Length Cap, Repeated `(r, e)` Sub-Chain Exclusion, and Low-Period Exclusion**:
       Every block has `b.r < L ∧ b.e < L` (and `100 * b.r < 37 * k ∧ 100 * b.e < 37 * k`),
       repeated `(r, e)` sub-chains at distinct block offsets `j₁ < j₂` have `sumRE sub₁ < L`
       (and `100 * sumRE sub₁ < 37 * k`), and non-multiple shifts `p` (`¬ k ∣ p`) agree for
       `< L + p` steps.
    4. **Valley-LTE Run-Cap Lock**: `3 ^ w ∣ b_out.u` forces `2 * 3 ^ (w - 1) ≤ b_in.e < L`,
       and odd `b_in.e` with `2 ≤ b_in.r` forbids `3 ∣ b_out.u`. -/
theorem radD_squarefree_lattice_power_lift_and_subchain_exclusion
    (b0 : Block) (rest : List Block)
    (hpos : ∀ b ∈ b0 :: rest, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u)
    (hcyc : ValidChain (b0 :: rest) b0.r b0.u)
    (hsim : ∀ i j, i < j → j < sumRE (b0 :: rest) →
      iterT i (blockX b0) ≠ iterT j (blockX b0))
    (hbound : ∀ t : Nat,
      (iterT t (blockX b0)) ^ 100 < (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest)) ^ 37)
    (hsq : IsSquarefreeNat (2 ^ sumRE (b0 :: rest) - 3 ^ sumR (b0 :: rest))) :
    let n := blockX b0
    let k := sumRE (b0 :: rest)
    let S := sumR (b0 :: rest)
    let D := 2 ^ k - 3 ^ S
    let L := winLen37 k
    (∀ (terms : List (Int × Nat)), (coeffL1Norm terms) ^ 100 ≤ D ^ 63 →
      ∀ p_exp : Nat, 1 ≤ p_exp → ((D : Int) ∣ (orbitLinComb n terms) ^ p_exp) →
      orbitLinComb n terms = 0) ∧
    (∀ (j : Nat) (sub tail : List Block),
      rotateBlocks j (b0 :: rest) = sub ++ tail →
      1 ≤ sub.length → 1 ≤ tail.length →
      (2 ^ sumRE sub + 3 ^ sumR sub) ^ 100 ≤ D ^ 63 →
      ¬ (D ∣ waveSum sub) ∧ ∀ p_exp : Nat, 1 ≤ p_exp → ¬ (D ∣ (waveSum sub) ^ p_exp)) ∧
    ((∀ b ∈ b0 :: rest, b.r < L ∧ b.e < L ∧ 100 * b.r < 37 * k ∧ 100 * b.e < 37 * k) ∧
     (∀ (j₁ j₂ : Nat) (sub₁ tail₁ sub₂ tail₂ : List Block),
       j₁ < j₂ → j₂ < (b0 :: rest).length →
       rotateBlocks j₁ (b0 :: rest) = sub₁ ++ tail₁ →
       rotateBlocks j₂ (b0 :: rest) = sub₂ ++ tail₂ →
       sub₁.map (fun b => (b.r, b.e)) = sub₂.map (fun b => (b.r, b.e)) →
       sumRE sub₁ < L ∧ 100 * sumRE sub₁ < 37 * k) ∧
     (∀ i p m : Nat, ¬ (k ∣ p) →
       (∀ d : Nat, d + p < m → parity (i + d) n = parity (i + d + p) n) →
       m < L + p)) ∧
    (∀ (b_in b_out : Block),
      b_in ∈ b0 :: rest → b_out ∈ b0 :: rest →
      2 ^ (b_in.e + b_out.r) * b_out.u + 1 = 3 ^ b_in.r * b_in.u + 2 ^ b_in.e →
      ∀ w : Nat, 1 ≤ w → w ≤ b_in.r →
        (3 ^ w ∣ b_out.u → 2 * 3 ^ (w - 1) ≤ b_in.e ∧ b_in.e < L) ∧
        (2 ≤ b_in.r → b_in.e % 2 = 1 → ¬ (3 ∣ b_out.u))) := by
  intro n k S D L
  have hb0 := hpos b0 (List.mem_cons_self _ _)
  have hn_pos : 1 ≤ n := blockX_pos_s5 hb0.1 hb0.2.2
  have hk_pos : 1 ≤ k := by
    change 1 ≤ (b0.r + b0.e) + sumRE rest
    omega
  have hS_pos : 1 ≤ S := by
    change 1 ≤ b0.r + sumR rest
    omega
  have hcyc_odd := validChain_iterT_and_oddCount rest b0 b0.r b0.u hcyc hpos hb0.1 hb0.2.2
  have hcyc_iter : iterT k n = n := by
    dsimp only [n, k, blockX]
    exact hcyc_odd.1
  have hodd_eq : oddCount k n = S := hcyc_odd.2
  have hC_pos : 3 ^ oddCount k n < 2 ^ k := by
    rw [hodd_eq]
    exact (m_block_cramer_master b0 rest hcyc).2
  have hbound_odd : ∀ t : Nat, (iterT t n) ^ 100 < (2 ^ k - 3 ^ oddCount k n) ^ 37 := by
    rw [hodd_eq]; exact hbound
  have hL_ge : 37 * k ≤ 100 * L := by
    dsimp only [L, winLen37]
    have hdiv := Nat.div_add_mod (37 * k + 99) 100
    have hmod := Nat.mod_lt (37 * k + 99) (by decide : 0 < 100)
    omega
  have hL_pos : 1 ≤ L := by omega
  have hlt_pow2 : ∀ t : Nat, iterT t n < 2 ^ L :=
    orbit_pow100_lt_D_pow37_imp_lt_pow2 hcyc_iter (by rw [hodd_eq]; exact hS_pos) hbound_odd hL_ge
  have hpack_iff : ∀ i j : Nat, bitPack L i n = bitPack L j n ↔ i % k = j % k :=
    (cycle_bitPack_uniqueness_and_nonprimitive_iff hk_pos hcyc_iter hlt_pow2).2 hsim
  have hquad_lin := cycle_quad_and_lattice_lift_of_pow100_lt_D37 hcyc_iter (by rw [hodd_eq]; exact hS_pos) hbound_odd
  have hlin_lift : ∀ terms : List (Int × Nat), (coeffL1Norm terms) ^ 100 ≤ D ^ 63 →
      ((D : Int) ∣ orbitLinComb n terms → orbitLinComb n terms = 0) := by
    intro terms hnorm hdvd
    have hnorm' : (coeffL1Norm terms) ^ 100 ≤ (2 ^ k - 3 ^ oddCount k n) ^ 63 := by
      rw [hodd_eq]; exact hnorm
    have hres := (hquad_lin.2.2.2.2.1 terms hnorm').2.2.2
    have hdvd' : ((2 ^ k - 3 ^ oddCount k n : Nat) : Int) ∣ orbitLinComb n terms := by
      rw [hodd_eq]; exact hdvd
    exact (hres hdvd').1
  have hpart1 : ∀ (terms : List (Int × Nat)), (coeffL1Norm terms) ^ 100 ≤ D ^ 63 →
      ∀ p_exp : Nat, 1 ≤ p_exp → ((D : Int) ∣ (orbitLinComb n terms) ^ p_exp) →
      orbitLinComb n terms = 0 := by
    intro terms hnorm p_exp hp hdvd
    exact hlin_lift terms hnorm (squarefree_dvd_pow_imp_dvd D hsq p_exp (orbitLinComb n terms) hp hdvd)
  have hpart2 : ∀ (j : Nat) (sub tail : List Block),
      rotateBlocks j (b0 :: rest) = sub ++ tail →
      1 ≤ sub.length → 1 ≤ tail.length →
      (2 ^ sumRE sub + 3 ^ sumR sub) ^ 100 ≤ D ^ 63 →
      ¬ (D ∣ waveSum sub) ∧ ∀ p_exp : Nat, 1 ≤ p_exp → ¬ (D ∣ (waveSum sub) ^ p_exp) := by
    intro j sub tail hsplit hsub_len htail_len hnorm
    have hpow_core : ∀ p_exp : Nat, 1 ≤ p_exp → ¬ (D ∣ (waveSum sub) ^ p_exp) := by
      intro p_exp hp hdvd
      cases sub with
      | nil => simp at hsub_len
      | cons c0 ptail =>
        cases tail with
        | nil => simp at htail_len
        | cons c1 stail =>
          have hvc_rot := validChain_rotateBlocks_s5 b0 rest hcyc j
          have hrot_eq : rotateBlocks j (b0 :: rest) = c0 :: (ptail ++ (c1 :: stail)) := by
            rw [hsplit]; rfl
          rw [hrot_eq] at hvc_rot
          have hvc_sub : ValidChain (c0 :: ptail) c1.r c1.u :=
            (validChain_append_split ptail c0 c1 stail c0.r c0.u hvc_rot).1
          have hmem_sub : ∀ b ∈ c0 :: ptail, b ∈ b0 :: rest := by
            intro b hb
            exact (mem_rotateBlocks_iff_s5 b j (b0 :: rest)).mp
              (hsplit ▸ List.mem_append_left (c1 :: stail) hb)
          have hpos_sub : ∀ b ∈ c0 :: ptail, 1 ≤ b.r ∧ 1 ≤ b.e ∧ 1 ≤ b.u :=
            fun b hb => hpos b (hmem_sub b hb)
          have hc0 := hpos_sub c0 (List.mem_cons_self _ _)
          have hc1_mem : c1 ∈ b0 :: rest :=
            (mem_rotateBlocks_iff_s5 c1 j (b0 :: rest)).mp
              (hsplit ▸ List.mem_append_right (c0 :: ptail) (List.mem_cons_self _ _))
          have hc1 := hpos c1 hc1_mem
          have hcramer := validChain_subchain_cramer_waveSum_s5 ptail c0 c1.r c1.u
            hc0.1 hc0.2.1 hc0.2.2 (fun b hb => hpos_sub b (List.mem_cons_of_mem _ hb))
            hc1.1 hc1.2.2 hvc_sub
          have hrotX := rotSumRE_blockX_s5 b0 rest hpos hcyc j
          rw [hrot_eq] at hrotX
          let t0 := rotSumRE_s5b1 j (b0 :: rest)
          have ht0_eq : iterT t0 n = blockX c0 := hrotX
          have ht1_eq : iterT (t0 + sumRE (c0 :: ptail)) n = iterT (sumRE (c0 :: ptail)) (blockX c0) := by
            rw [iterT_add_s5, ht0_eq]
          let terms : List (Int × Nat) :=
            [(((2 ^ sumRE (c0 :: ptail) : Nat) : Int), t0 + sumRE (c0 :: ptail)),
             (-((3 ^ sumR (c0 :: ptail) : Nat) : Int), t0)]
          have hcomb : orbitLinComb n terms = ((waveSum (c0 :: ptail) : Nat) : Int) := by
            dsimp only [terms, orbitLinComb]
            rw [ht1_eq, ht0_eq, Int.add_zero, Int.neg_mul]
            have hzc : ((2 ^ sumRE (c0 :: ptail) * iterT (sumRE (c0 :: ptail)) (blockX c0) : Nat) : Int) =
                ((3 ^ sumR (c0 :: ptail) * blockX c0 + waveSum (c0 :: ptail) : Nat) : Int) :=
              congrArg Nat.cast hcramer
            rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul] at hzc
            omega
          have hnorm_terms : (coeffL1Norm terms) ^ 100 ≤ D ^ 63 := by
            have hL1 : coeffL1Norm terms = 2 ^ sumRE (c0 :: ptail) + 3 ^ sumR (c0 :: ptail) := by
              dsimp only [terms, coeffL1Norm]
              have ha1 : (((2 ^ sumRE (c0 :: ptail) : Nat) : Int)).natAbs = 2 ^ sumRE (c0 :: ptail) := rfl
              have ha2 : (-((3 ^ sumR (c0 :: ptail) : Nat) : Int)).natAbs = 3 ^ sumR (c0 :: ptail) := by
                rw [Int.natAbs_neg]; rfl
              rw [ha1, ha2, Nat.add_zero]
            rw [hL1]; exact hnorm
          have hdvd_int : (D : Int) ∣ (orbitLinComb n terms) ^ p_exp := by
            rw [hcomb]
            rcases hdvd with ⟨q, hq⟩
            refine ⟨(q : Int), ?_⟩
            have hq' : ((waveSum (c0 :: ptail) ^ p_exp : Nat) : Int) = ((D * q : Nat) : Int) :=
              congrArg Nat.cast hq
            have hpow_c : ∀ a m : Nat, ((a ^ m : Nat) : Int) = (a : Int) ^ m := fun a m => by
              induction m with
              | zero => rfl
              | succ m ih => rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
            rw [hpow_c, Int.natCast_mul] at hq'
            exact hq'
          have hzero := hpart1 terms hnorm_terms p_exp hp hdvd_int
          rw [hcomb] at hzero
          have hw_zero : waveSum (c0 :: ptail) = 0 := Int.ofNat.inj hzero
          have hw_pos := waveSum_pos_s5 (c0 :: ptail) (by simp)
            (fun b hb => ⟨(hpos_sub b hb).1, (hpos_sub b hb).2.1⟩)
          omega
    exact ⟨fun hd1 => hpow_core 1 (Nat.le_refl 1) (by simpa using hd1), hpow_core⟩
  have hsingle : ∀ b ∈ b0 :: rest, b.r < L ∧ b.e < L ∧ 100 * b.r < 37 * k ∧ 100 * b.e < 37 * k := by
    intro b hb
    have hbi := hpos b hb
    rcases exists_rotateBlocks_head_s5 (b0 :: rest) b hb with ⟨j, _, tail, hrot⟩
    have hvc_j := validChain_rotateBlocks_s5 b0 rest hcyc j
    rw [hrot] at hvc_j
    have hrotX := rotSumRE_blockX_s5 b0 rest hpos hcyc j
    rw [hrot] at hrotX
    have hlt_b : ∀ t : Nat, iterT t (blockX b) < 2 ^ L := by
      intro t
      rw [← hrotX, ← iterT_add_s5]
      exact hlt_pow2 _
    have hruns : b.r < L ∧ b.e < L := by
      cases tail with
      | nil =>
        rcases hvc_j with ⟨_, htr⟩
        exact block_runs_lt_cap_s5 hbi.1 hbi.2.2 hbi.1 hbi.2.2 hL_pos htr hlt_b
      | cons bnext _ =>
        rcases hvc_j with ⟨_, htr, _⟩
        have hbnext_mem := (mem_rotateBlocks_iff_s5 bnext j (b0 :: rest)).mp
          (hrot ▸ List.mem_cons_of_mem _ (List.mem_cons_self _ _))
        have hbnext := hpos bnext hbnext_mem
        exact block_runs_lt_cap_s5 hbi.1 hbi.2.2 hbnext.1 hbnext.2.2 hL_pos htr hlt_b
    exact ⟨hruns.1, hruns.2, lt_winLen37_imp_mul100_lt_s5 b.r k hruns.1,
           lt_winLen37_imp_mul100_lt_s5 b.e k hruns.2⟩
  have hrep : ∀ (j₁ j₂ : Nat) (sub₁ tail₁ sub₂ tail₂ : List Block),
      j₁ < j₂ → j₂ < (b0 :: rest).length →
      rotateBlocks j₁ (b0 :: rest) = sub₁ ++ tail₁ →
      rotateBlocks j₂ (b0 :: rest) = sub₂ ++ tail₂ →
      sub₁.map (fun b => (b.r, b.e)) = sub₂.map (fun b => (b.r, b.e)) →
      sumRE sub₁ < L ∧ 100 * sumRE sub₁ < 37 * k := by
    intro j₁ j₂ sub₁ tail₁ sub₂ tail₂ hj12 hj2 hsp1 hsp2 hmap
    have hlt_sum : sumRE sub₁ < L := by
      apply Classical.byContradiction; intro hge
      have hLle : L ≤ sumRE sub₁ := by omega
      cases sub₁ with
      | nil =>
        simp [sumRE] at hLle; omega
      | cons c₁ ptail₁ =>
        cases sub₂ with
        | nil => simp at hmap
        | cons c₂ ptail₂ =>
          have hvc1_rot := validChain_rotateBlocks_s5 b0 rest hcyc j₁
          have hvc2_rot := validChain_rotateBlocks_s5 b0 rest hcyc j₂
          have hrot1_eq : rotateBlocks j₁ (b0 :: rest) = c₁ :: (ptail₁ ++ tail₁) := by
            rw [hsp1]; rfl
          have hrot2_eq : rotateBlocks j₂ (b0 :: rest) = c₂ :: (ptail₂ ++ tail₂) := by
            rw [hsp2]; rfl
          rw [hrot1_eq] at hvc1_rot
          rw [hrot2_eq] at hvc2_rot
          have hrotX1 := rotSumRE_blockX_s5 b0 rest hpos hcyc j₁
          have hrotX2 := rotSumRE_blockX_s5 b0 rest hpos hcyc j₂
          rw [hrot1_eq] at hrotX1
          rw [hrot2_eq] at hrotX2
          have hmem1 : ∀ b ∈ c₁ :: ptail₁, b ∈ b0 :: rest := fun b hb =>
            (mem_rotateBlocks_iff_s5 b j₁ (b0 :: rest)).mp
              (hsp1 ▸ List.mem_append_left tail₁ hb)
          have hmem2 : ∀ b ∈ c₂ :: ptail₂, b ∈ b0 :: rest := fun b hb =>
            (mem_rotateBlocks_iff_s5 b j₂ (b0 :: rest)).mp
              (hsp2 ▸ List.mem_append_left tail₂ hb)
          have hsub1_vc : ∃ r₁ u₁, 1 ≤ r₁ ∧ 1 ≤ u₁ ∧ ValidChain (c₁ :: ptail₁) r₁ u₁ := by
            cases tail₁ with
            | nil =>
              have hvc1' : ValidChain (c₁ :: ptail₁) c₁.r c₁.u := by
                simpa using hvc1_rot
              have hc1 := hpos c₁ (hmem1 c₁ (List.mem_cons_self _ _))
              exact ⟨c₁.r, c₁.u, hc1.1, hc1.2.2, hvc1'⟩
            | cons d₁ dl₁ =>
              have hd1_mem : d₁ ∈ b0 :: rest :=
                (mem_rotateBlocks_iff_s5 d₁ j₁ (b0 :: rest)).mp
                  (hsp1 ▸ List.mem_append_right (c₁ :: ptail₁) (List.mem_cons_self _ _))
              have hd1 := hpos d₁ hd1_mem
              exact ⟨d₁.r, d₁.u, hd1.1, hd1.2.2,
                (validChain_append_split ptail₁ c₁ d₁ dl₁ c₁.r c₁.u hvc1_rot).1⟩
          have hsub2_vc : ∃ r₂ u₂, 1 ≤ r₂ ∧ 1 ≤ u₂ ∧ ValidChain (c₂ :: ptail₂) r₂ u₂ := by
            cases tail₂ with
            | nil =>
              have hvc2' : ValidChain (c₂ :: ptail₂) c₂.r c₂.u := by
                simpa using hvc2_rot
              have hc2 := hpos c₂ (hmem2 c₂ (List.mem_cons_self _ _))
              exact ⟨c₂.r, c₂.u, hc2.1, hc2.2.2, hvc2'⟩
            | cons d₂ dl₂ =>
              have hd2_mem : d₂ ∈ b0 :: rest :=
                (mem_rotateBlocks_iff_s5 d₂ j₂ (b0 :: rest)).mp
                  (hsp2 ▸ List.mem_append_right (c₂ :: ptail₂) (List.mem_cons_self _ _))
              have hd2 := hpos d₂ hd2_mem
              exact ⟨d₂.r, d₂.u, hd2.1, hd2.2.2,
                (validChain_append_split ptail₂ c₂ d₂ dl₂ c₂.r c₂.u hvc2_rot).1⟩
          rcases hsub1_vc with ⟨r₁, u₁, hr₁, hu₁, hvc1⟩
          rcases hsub2_vc with ⟨r₂, u₂, hr₂, hu₂, hvc2⟩
          let t₁ := rotSumRE_s5b1 j₁ (b0 :: rest)
          let t₂ := rotSumRE_s5b1 j₂ (b0 :: rest)
          have hpar_sub := parity_validChain_prefix_eq_s5 (c₁ :: ptail₁) (c₂ :: ptail₂)
            t₁ t₂ n r₁ u₁ r₂ u₂
            (fun b hb => hpos b (hmem1 b hb)) (fun b hb => hpos b (hmem2 b hb))
            hr₁ hu₁ hr₂ hu₂ hvc1 hvc2
            (Or.inr ⟨c₁, List.mem_cons_self _ _, hrotX1, rfl⟩)
            (Or.inr ⟨c₂, List.mem_cons_self _ _, hrotX2, rfl⟩)
            hmap
          have hparL : ∀ d : Nat, d < L → parity (t₁ + d) n = parity (t₂ + d) n :=
            fun d hd => hpar_sub d (Nat.lt_of_lt_of_le hd hLle)
          have hbp := parity_eq_imp_bitPack_eq_s5 L t₁ t₂ n hparL
          have hmod : t₁ % k = t₂ % k := (hpack_iff t₁ t₂).mp hbp
          have hmono := rotSumRE_strict_mono_lt_k_s5 hpos hj12 hj2
          have hm1 : t₁ % k = t₁ := Nat.mod_eq_of_lt (Nat.lt_trans hmono.1 hmono.2)
          have hm2 : t₂ % k = t₂ := Nat.mod_eq_of_lt hmono.2
          rw [hm1, hm2] at hmod
          exact Nat.ne_of_lt hmono.1 hmod
    exact ⟨hlt_sum, lt_winLen37_imp_mul100_lt_s5 (sumRE sub₁) k hlt_sum⟩
  have hper : ∀ i p m : Nat, ¬ (k ∣ p) →
      (∀ d : Nat, d + p < m → parity (i + d) n = parity (i + d + p) n) →
      m < L + p := by
    intro i p m hndvd hpar
    apply Classical.byContradiction; intro hge
    have hle : L + p ≤ m := by omega
    have hparL : ∀ d : Nat, d < L → parity (i + d) n = parity ((i + p) + d) n := by
      intro d hd
      have h1 := hpar d (by omega)
      have ha : i + d + p = (i + p) + d := by omega
      rwa [ha] at h1
    have hbp : bitPack L i n = bitPack L (i + p) n :=
      parity_eq_imp_bitPack_eq_s5 L i (i + p) n hparL
    have hmod : i % k = (i + p) % k := (hpack_iff i (i + p)).mp hbp
    have hdiv1 := Nat.div_add_mod i k
    have hdiv2 := Nat.div_add_mod (i + p) k
    have hq_le : i / k ≤ (i + p) / k := by
      apply Classical.byContradiction; intro hgt
      have h1 : (i + p) / k + 1 ≤ i / k := by omega
      have h2 : k * ((i + p) / k + 1) ≤ k * (i / k) := Nat.mul_le_mul_left k h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    have hdvd : k ∣ p := by
      refine ⟨(i + p) / k - i / k, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    exact hndvd hdvd
  have hvalley : ∀ (b_in b_out : Block),
      b_in ∈ b0 :: rest → b_out ∈ b0 :: rest →
      2 ^ (b_in.e + b_out.r) * b_out.u + 1 = 3 ^ b_in.r * b_in.u + 2 ^ b_in.e →
      ∀ w : Nat, 1 ≤ w → w ≤ b_in.r →
        (3 ^ w ∣ b_out.u → 2 * 3 ^ (w - 1) ≤ b_in.e ∧ b_in.e < L) ∧
        (2 ≤ b_in.r → b_in.e % 2 = 1 → ¬ (3 ∣ b_out.u)) := by
    intro b_in b_out hbin hbout htr w hw hwr
    have hbin_pos := hpos b_in hbin
    have hbin_cap := hsingle b_in hbin
    constructor
    · intro h3w
      have hdvd2 := (block_transition_pow3_iff_lte hbin_pos.2.1 hw hwr htr).mp h3w
      exact ⟨Nat.le_of_dvd hbin_pos.2.1 hdvd2, hbin_cap.2.1⟩
    · intro hr2 hodd h3u
      have hdvd2 := (block_transition_pow3_iff_lte hbin_pos.2.1 (by decide : 1 ≤ 1)
        (by omega : 1 ≤ b_in.r) htr).mp (by simpa using h3u)
      rcases hdvd2 with ⟨q, hq⟩
      simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hq
      omega
  exact ⟨hpart1, hpart2, ⟨hsingle, hrep, hper⟩, hvalley⟩

end CollatzResearch
