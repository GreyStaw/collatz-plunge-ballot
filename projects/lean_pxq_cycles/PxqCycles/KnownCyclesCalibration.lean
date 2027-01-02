/-
  PxqCycles.KnownCyclesCalibration
  ================================
  Zero-Mathlib, pure-`Init` (zero `sorry`, zero `native_decide`, zero custom axioms)
  formal verification of real known positive-integer cycles across generalized `px + q`
  and `(a, b, d)` dynamical systems:

    1. `3x + 1`: trivial `1`-cycle (`N=2, r=1, D=1`, Christoffel)
    2. `5x + 1`: `1`-cycle (`N=5, r=2, D=7`), nontrivial **`13`-cycle** (`N=7, r=3, D=3`),
       and nontrivial **`17`-cycle** (`N=7, r=3, D=3`)
    3. `7x + 1`: `1`-cycle (`N=3, r=1, D=1`, unique Nagell–Catalan solution `2^3 - 7^1 = 1`)
    4. `3x - 1` (signed negative control): `1`-cycle, **`5`-cycle** (`N=3, r=2, D⁻=1`, Christoffel),
       and **`17`-cycle** (`N=11, r=7, D⁻=139` prime)
    5. `5x - 1` (signed negative control): `1`-cycle (`N=2, r=1, D⁻=1`)
    6. `3x + 5` (offset `d = 5 ≡ 5 mod 8`): `1`-cycle, `19`-cycle, **`23`-cycle** (nontrivial
       Christoffel cycle with `d = 5` absorbing `D = 2^5 - 3^3 = 5`), and **`187`-cycle**
       (`N=27, r=17, D = 5 * 71 * 14303`, `71 ≡ 7 mod 8`)
    7. `3x + 7` (offset `d = 7 ≡ 7 mod 8`): **`5`-cycle** (`N=4, r=2, D=7` absorbed by `d=7`)
-/
import PxqCycles.Core
import PxqCycles.QuadraticReciprocityMorphic
import PxqCycles.GeneralizedCDEAndS4

namespace PxqCycles

/-! ============================================================================
    SECTION 1: Constructive Finite-Orbit Verification Harness
    ============================================================================ -/

/-- Periodic function defined from a nonempty orbit list `L` (`x i = L[i % L.length]!`). -/
def orbitFn (L : List Nat) (i : Nat) : Nat :=
  L.getD (i % L.length) 0

/-- Parity word associated with an orbit list `L` (`true` iff entry is odd). -/
def parityWordOf (L : List Nat) : List Bool :=
  L.map (fun v => decide (v % 2 = 1))

private def checkAbOrbit (a b d : Nat) (L : List Nat) : Bool :=
  let N := L.length
  decide (1 ≤ N) &&
  (List.range N).all (fun i =>
    let xi := L.getD i 0
    let xnext := L.getD ((i + 1) % N) 0
    let bi := decide (xi % 2 = 1)
    decide (1 ≤ xi) &&
    decide (if bi then a * xnext = b * xi + d else a * xnext = xi))

private def checkNegAbOrbit (a b d : Nat) (L : List Nat) : Bool :=
  let N := L.length
  decide (1 ≤ N) &&
  (List.range N).all (fun i =>
    let xi := L.getD i 0
    let xnext := L.getD ((i + 1) % N) 0
    let bi := decide (xi % 2 = 1)
    decide (1 ≤ xi) &&
    decide (if bi then a * xnext + d = b * xi else a * xnext = xi))

private def checkOrbitPrimitive (L : List Nat) : Bool :=
  let N := L.length
  (List.range N).all (fun i =>
    (List.range N).all (fun j =>
      if i < j then decide (L.getD i 0 ≠ L.getD j 0) else true))

private theorem list_all_range_spec (N : Nat) (P : Nat → Bool)
    (h : (List.range N).all P = true) (i : Nat) (hi : i < N) : P i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

private theorem isAbCycle_of_check (a b d : Nat) (L : List Nat)
    (h : checkAbOrbit a b d L = true) :
    IsAbCycle a b d L.length (parityWordOf L) (orbitFn L) := by
  unfold checkAbOrbit at h
  rw [Bool.and_eq_true] at h
  have hN : 1 ≤ L.length := of_decide_eq_true h.1
  have hall := list_all_range_spec L.length _ h.2
  refine ⟨by simp [parityWordOf], hN, ?_, ?_, ?_⟩
  · intro t; unfold orbitFn; rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  · intro t
    have hi := hall (t % L.length) (Nat.mod_lt t (by omega))
    rw [Bool.and_eq_true] at hi
    exact of_decide_eq_true hi.1
  · intro t
    dsimp only
    let i := t % L.length
    have hi : i < L.length := Nat.mod_lt t (by omega)
    have hstep := hall i hi
    rw [Bool.and_eq_true] at hstep
    have hdec := of_decide_eq_true hstep.2
    have hnext_mod : (t + 1) % L.length = (i + 1) % L.length := by
      dsimp [i]; rw [Nat.add_mod t 1, Nat.add_mod (t % L.length) 1, Nat.mod_mod]
    have hget : (parityWordOf L)[i]'(by simp [parityWordOf]; exact hi) = decide (L.getD i 0 % 2 = 1) := by
      simp only [parityWordOf, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    unfold orbitFn
    rw [hnext_mod, hget]
    exact hdec

private theorem isNegAbCycle_of_check (a b d : Nat) (L : List Nat)
    (h : checkNegAbOrbit a b d L = true) :
    IsNegAbCycle a b d L.length (parityWordOf L) (orbitFn L) := by
  unfold checkNegAbOrbit at h
  rw [Bool.and_eq_true] at h
  have hN : 1 ≤ L.length := of_decide_eq_true h.1
  have hall := list_all_range_spec L.length _ h.2
  refine ⟨by simp [parityWordOf], hN, ?_, ?_, ?_⟩
  · intro t; unfold orbitFn; rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  · intro t
    have hi := hall (t % L.length) (Nat.mod_lt t (by omega))
    rw [Bool.and_eq_true] at hi
    exact of_decide_eq_true hi.1
  · intro t
    dsimp only
    let i := t % L.length
    have hi : i < L.length := Nat.mod_lt t (by omega)
    have hstep := hall i hi
    rw [Bool.and_eq_true] at hstep
    have hdec := of_decide_eq_true hstep.2
    have hnext_mod : (t + 1) % L.length = (i + 1) % L.length := by
      dsimp [i]; rw [Nat.add_mod t 1, Nat.add_mod (t % L.length) 1, Nat.mod_mod]
    have hget : (parityWordOf L)[i]'(by simp [parityWordOf]; exact hi) = decide (L.getD i 0 % 2 = 1) := by
      simp only [parityWordOf, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    unfold orbitFn
    rw [hnext_mod, hget]
    exact hdec

private theorem primitive_of_check (L : List Nat) (h : checkOrbitPrimitive L = true) :
    ∀ i j, i < j → j < L.length → orbitFn L i ≠ orbitFn L j := by
  intro i j hij hj
  have h1 := list_all_range_spec L.length _ h i (by omega)
  have h2 := list_all_range_spec L.length _ h1 j hj
  simp only [hij, ↓reduceIte] at h2
  have hne := of_decide_eq_true h2
  unfold orbitFn
  rw [Nat.mod_eq_of_lt (by omega : i < L.length), Nat.mod_eq_of_lt hj]
  exact hne

private def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => if 2 ≤ d then decide (p % d ≠ 0) else true)

private theorem isPrime_of_bool (p : Nat) (h : isPrimeBool p = true) : IsPrime p := by
  unfold isPrimeBool at h
  rw [Bool.and_eq_true] at h
  have hp2 : 2 ≤ p := of_decide_eq_true h.1
  refine ⟨hp2, fun d hd => ?_⟩
  by_cases hd0 : d = 0
  · subst hd0; rcases hd with ⟨k, hk⟩; simp at hk; omega
  · by_cases hd1 : d = 1
    · left; exact hd1
    · by_cases hdp : d = p
      · right; exact hdp
      · exfalso
        have hd_lt : d < p := by
          rcases hd with ⟨k, hk⟩
          cases k with
          | zero => simp at hk; omega
          | succ k =>
            cases k with
            | zero => simp at hk; omega
            | succ k' =>
              have h2d : d * 2 ≤ d * (k' + 1 + 1) := Nat.mul_le_mul_left d (by omega)
              omega
        have hall := list_all_range_spec p _ h.2 d hd_lt
        simp only [show 2 ≤ d by omega, ↓reduceIte] at hall
        have hne := of_decide_eq_true hall
        exact hne (Nat.mod_eq_zero_of_dvd hd)

private theorem inHammingBall_of_check (h N r : Nat) (W : List Bool)
    (hlen : W.length = N) (hones : ones W = r)
    (hex : (List.range N).any (fun s => decide (hammingDist W (rotL s (dStar N r)) ≤ h)) = true) :
    InHammingBall h N r W := by
  rw [List.any_eq_true] at hex
  rcases hex with ⟨s, hs, hval⟩
  exact ⟨hlen, hones, s, List.mem_range.mp hs, of_decide_eq_true hval⟩

private theorem not_inHammingBall_of_check (h N r : Nat) (W : List Bool)
    (hall : (List.range N).all (fun s => decide (h < hammingDist W (rotL s (dStar N r)))) = true) :
    ¬ InHammingBall h N r W := by
  intro ⟨_, _, s, hs, hle⟩
  have hlt := of_decide_eq_true (list_all_range_spec N _ hall s hs)
  omega

private theorem deltaCyc_le_of_pair (N r : Nat) (W : List Bool) (s1 s2 : Nat)
    (hs1 : s1 < N) (hs2 : s2 < N) :
    deltaCyc N r W ≤ l1DistNat (oneIndices (rotL s1 W)) (oneIndices (rotL s2 (dStar N r))) := by
  have hfold_min_le_init : ∀ {α : Type} (xs : List α) (g : α → Nat) (init : Nat),
      xs.foldl (fun acc x => Nat.min acc (g x)) init ≤ init := by
    intro α xs g; induction xs with
    | nil => intro init; exact Nat.le_refl init
    | cons a rest ih => intro init; simp only [List.foldl_cons]; exact Nat.le_trans (ih _) (Nat.min_le_left _ _)
  have hfold_min_le_mem : ∀ {α : Type} (xs : List α) (g : α → Nat) (init : Nat) (x : α),
      x ∈ xs → xs.foldl (fun acc y => Nat.min acc (g y)) init ≤ g x := by
    intro α xs g; induction xs with
    | nil => intro _ _ h; cases h
    | cons a rest ih =>
      intro init x hx; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (hfold_min_le_init rest g _) (Nat.min_le_right _ _)
      · exact ih _ x hmem
  have houter_le_init : ∀ (xs ys : List (List Nat)) (init : Nat),
      xs.foldl (fun acc is1 => ys.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc) init ≤ init := by
    intro xs ys; induction xs with
    | nil => intro init; exact Nat.le_refl init
    | cons a rest ih => intro init; simp only [List.foldl_cons]; exact Nat.le_trans (ih _) (hfold_min_le_init ys _ init)
  have houter_le_mem : ∀ (xs ys : List (List Nat)) (init : Nat) (x y : List Nat),
      x ∈ xs → y ∈ ys →
      xs.foldl (fun acc is1 => ys.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc) init ≤ l1DistNat x y := by
    intro xs ys; induction xs with
    | nil => intro _ _ _ h; cases h
    | cons a rest ih =>
      intro init x y hx hy; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (houter_le_init rest ys _) (hfold_min_le_mem ys (l1DistNat x) init y hy)
      · exact ih _ x y hmem hy
  unfold deltaCyc
  exact houter_le_mem _ _ (N * r) (oneIndices (rotL s1 W)) (oneIndices (rotL s2 (dStar N r)))
    (List.mem_map.mpr ⟨s1, List.mem_range.mpr hs1, rfl⟩)
    (List.mem_map.mpr ⟨s2, List.mem_range.mpr hs2, rfl⟩)

private theorem le_deltaCyc_of_all (N r k : Nat) (W : List Bool) (hk : k ≤ N * r)
    (hall : (List.range N).all (fun s1 =>
      (List.range N).all (fun s2 =>
        decide (k ≤ l1DistNat (oneIndices (rotL s1 W)) (oneIndices (rotL s2 (dStar N r)))))) = true) :
    k ≤ deltaCyc N r W := by
  have hinner : ∀ (ys : List (List Nat)) (is1 : List Nat) (acc : Nat),
      k ≤ acc → (∀ is2 ∈ ys, k ≤ l1DistNat is1 is2) →
      k ≤ ys.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc := by
    intro ys is1; induction ys with
    | nil => intro acc h _; exact h
    | cons y rest ih =>
      intro acc h hall_y; simp only [List.foldl_cons]
      have hy := hall_y y (List.mem_cons_self _ _)
      have hmin : k ≤ Nat.min acc (l1DistNat is1 y) := by
        change k ≤ if acc ≤ l1DistNat is1 y then acc else l1DistNat is1 y
        split <;> omega
      exact ih _ hmin (fun z hz => hall_y z (List.mem_cons_of_mem _ hz))
  have houter : ∀ (xs ys : List (List Nat)) (acc : Nat),
      k ≤ acc → (∀ is1 ∈ xs, ∀ is2 ∈ ys, k ≤ l1DistNat is1 is2) →
      k ≤ xs.foldl (fun acc1 is1 => ys.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc1) acc := by
    intro xs ys; induction xs with
    | nil => intro acc h _; exact h
    | cons x rest ih =>
      intro acc h hall_xy; simp only [List.foldl_cons]
      exact ih _ (hinner ys x acc h (hall_xy x (List.mem_cons_self _ _)))
        (fun a ha b hb => hall_xy a (List.mem_cons_of_mem _ ha) b hb)
  unfold deltaCyc
  apply houter _ _ (N * r) hk
  intro is1 his1 is2 his2
  rcases List.mem_map.mp his1 with ⟨s1, hs1, rfl⟩
  rcases List.mem_map.mp his2 with ⟨s2, hs2, rfl⟩
  have h1 := list_all_range_spec N _ hall s1 (List.mem_range.mp hs1)
  have h2 := list_all_range_spec N _ h1 s2 (List.mem_range.mp hs2)
  exact of_decide_eq_true h2

private theorem deficitMinus_eq_of_cert (W : List Bool) (k s0 i0 : Nat)
    (hN : 1 ≤ W.length) (hs0 : s0 < W.length) (hi0 : i0 ≤ W.length)
    (hlb : W.length * (ones ((rotL s0 W).take i0) + (k - 1)) < i0 * ones W)
    (hk1 : 1 ≤ k)
    (hub : (List.range W.length).all (fun s =>
      (List.range (W.length + 1)).all (fun i =>
        decide (i * ones W ≤ W.length * (ones ((rotL s W).take i) + k)))) = true) :
    deficitMinus W = k := by
  have hle : deficitMinus W ≤ k := by
    apply deficitMinus_le_of_spec W hN k
    intro s hs i hi
    have h1 := list_all_range_spec W.length _ hub s hs
    have h2 := list_all_range_spec (W.length + 1) _ h1 i (by omega)
    exact of_decide_eq_true h2
  have hge : k ≤ deficitMinus W := by
    have hsp := deficitMinus_spec W hN s0 hs0 i0 hi0
    by_cases hlt : deficitMinus W < k
    · exfalso
      have h1 : ones ((rotL s0 W).take i0) + deficitMinus W ≤ ones ((rotL s0 W).take i0) + (k - 1) := by omega
      have h2 := Nat.mul_le_mul_left W.length h1
      omega
    · omega
  omega

private theorem deltaCyc_le_of_any (N r k : Nat) (W : List Bool)
    (hex : (List.range N).any (fun s1 => (List.range N).any (fun s2 =>
        decide (l1DistNat (oneIndices (rotL s1 W)) (oneIndices (rotL s2 (dStar N r))) ≤ k))) = true) :
    deltaCyc N r W ≤ k := by
  rw [List.any_eq_true] at hex; rcases hex with ⟨s1, hs1, h2⟩
  rw [List.any_eq_true] at h2; rcases h2 with ⟨s2, hs2, hval⟩
  exact Nat.le_trans (deltaCyc_le_of_pair N r W s1 s2 (List.mem_range.mp hs1) (List.mem_range.mp hs2))
    (of_decide_eq_true hval)

/-! ============================================================================
    SECTION 2: Concrete Known-Cycle Definitions
    ============================================================================ -/

def orb_3x1_1   : List Nat := [1, 2]
def orb_5x1_1   : List Nat := [1, 3, 8, 4, 2]
def orb_5x1_13  : List Nat := [13, 33, 83, 208, 104, 52, 26]
def orb_5x1_17  : List Nat := [17, 43, 108, 54, 27, 68, 34]
def orb_7x1_1   : List Nat := [1, 4, 2]
def orb_3xm1_1  : List Nat := [1]
def orb_3xm1_5  : List Nat := [5, 7, 10]
def orb_3xm1_17 : List Nat := [17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34]
def orb_5xm1_1  : List Nat := [1, 2]
def orb_3x5_1   : List Nat := [1, 4, 2]
def orb_3x5_19  : List Nat := [19, 31, 49, 76, 38]
def orb_3x5_23  : List Nat := [23, 37, 58, 29, 46]
def orb_3x5_187 : List Nat :=
  [187, 283, 427, 643, 967, 1453, 2182, 1091, 1639, 2461, 3694, 1847, 2773, 4162,
   2081, 3124, 1562, 781, 1174, 587, 883, 1327, 1993, 2992, 1496, 748, 374]
def orb_3x7_5   : List Nat := [5, 11, 20, 10]

/-! ============================================================================
    SECTION 3: Formal Calibration Theorems for Each Known Cycle
    ============================================================================ -/

/-- Calibration 1: `3x + 1` trivial `1`-cycle (`N = 2, r = 1, D = 1`, Christoffel, `L_full = 1`). -/
theorem calib_3x1_1 :
    IsAbCycle 2 3 1 2 (parityWordOf orb_3x1_1) (orbitFn orb_3x1_1) ∧
    (∀ i j, i < j → j < 2 → orbitFn orb_3x1_1 i ≠ orbitFn orb_3x1_1 j) ∧
    ones (parityWordOf orb_3x1_1) = 1 ∧
    parityWordOf orb_3x1_1 = dStar 2 1 ∧
    (2 ^ 2 - 3 ^ 1) * 1 = wordCAb 2 3 (parityWordOf orb_3x1_1) ∧
    deficitMinus (parityWordOf orb_3x1_1) = 1 ∧
    deltaCyc 2 1 (parityWordOf orb_3x1_1) = 0 ∧
    InHammingBall 0 2 1 (parityWordOf orb_3x1_1) ∧
    cycComplexity (parityWordOf orb_3x1_1) 0 = 1 ∧
    cycComplexity (parityWordOf orb_3x1_1) 1 = 2 := by
  refine ⟨isAbCycle_of_check 2 3 1 orb_3x1_1 (by decide), primitive_of_check orb_3x1_1 (by decide),
    by decide, by decide, by decide, by decide, by decide,
    inHammingBall_of_check 0 2 1 _ (by decide) (by decide) (by decide),
    by decide, by decide⟩

/-- Calibration 2A: `5x + 1` `1`-cycle (`N = 5, r = 2, D = 7`, prime `7 ≡ 3 mod 4`). -/
theorem calib_5x1_1 :
    IsAbCycle 2 5 1 5 (parityWordOf orb_5x1_1) (orbitFn orb_5x1_1) ∧
    (∀ i j, i < j → j < 5 → orbitFn orb_5x1_1 i ≠ orbitFn orb_5x1_1 j) ∧
    ones (parityWordOf orb_5x1_1) = 2 ∧
    (2 ^ 5 - 5 ^ 2) * 1 = wordCAb 2 5 (parityWordOf orb_5x1_1) ∧
    IsPrime 7 ∧ 7 ∣ (2 ^ 5 - 5 ^ 2) ∧ 7 % 4 = 3 ∧
    deficitMinus (parityWordOf orb_5x1_1) = 2 ∧
    deltaCyc 5 2 (parityWordOf orb_5x1_1) = 1 ∧
    InHammingBall 2 5 2 (parityWordOf orb_5x1_1) ∧
    cycComplexity (parityWordOf orb_5x1_1) 2 = 4 ∧
    cycComplexity (parityWordOf orb_5x1_1) 3 = 5 ∧
    commutatorGammaAb 2 5 [true, true] [false, false, false] = -49 ∧
    ¬ InHammingBall 1 5 2 (parityWordOf orb_5x1_1) := by
  refine ⟨isAbCycle_of_check 2 5 1 orb_5x1_1 (by decide), primitive_of_check orb_5x1_1 (by decide),
    by decide, by decide, isPrime_of_bool 7 (by decide), ⟨1, rfl⟩, by decide,
    by decide, by decide,
    inHammingBall_of_check 2 5 2 _ (by decide) (by decide) (by decide),
    by decide, by decide, by decide,
    not_inHammingBall_of_check 1 5 2 _ (by decide)⟩

/-- Calibration 2B (Anti-Vacuity Check): `5x + 1` nontrivial `13`-cycle
    (`13 → 33 → 83 → 208 → 104 → 52 → 26 → 13`, `N = 7, r = 3, D = 3, W = 1110000`). -/
theorem calib_5x1_13 :
    IsAbCycle 2 5 1 7 (parityWordOf orb_5x1_13) (orbitFn orb_5x1_13) ∧
    (∀ i j, i < j → j < 7 → orbitFn orb_5x1_13 i ≠ orbitFn orb_5x1_13 j) ∧
    ones (parityWordOf orb_5x1_13) = 3 ∧
    2 ^ 7 - 5 ^ 3 = 3 ∧
    (2 ^ 7 - 5 ^ 3) * 13 = wordCAb 2 5 (parityWordOf orb_5x1_13) ∧
    IsPrime 3 ∧ 3 % 4 = 3 ∧
    deficitMinus (parityWordOf orb_5x1_13) = 2 ∧
    deltaCyc 7 3 (parityWordOf orb_5x1_13) = 2 ∧
    InHammingBall 2 7 3 (parityWordOf orb_5x1_13) ∧
    cycComplexity (parityWordOf orb_5x1_13) 3 = 6 ∧
    cycComplexity (parityWordOf orb_5x1_13) 4 = 7 ∧
    wordCAb 2 5 (rotL 3 (parityWordOf orb_5x1_13)) = 624 ∧
    624 ≤ 3 * 2 ^ 6 * 5 ^ 2 ∧
    commutatorGammaAb 2 5 [true, true, true] [false, false, false, false] = -585 ∧
    3 ∣ (commutatorGammaAb 2 5 [true, true, true] [false, false, false, false]).natAbs ∧
    ¬ InHammingBall 1 7 3 (parityWordOf orb_5x1_13) := by
  have hdm : deficitMinus (parityWordOf orb_5x1_13) = 2 :=
    deficitMinus_eq_of_cert (parityWordOf orb_5x1_13) 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdc_eq : deltaCyc 7 3 (parityWordOf orb_5x1_13) = 2 := by
    have hle : deltaCyc 7 3 (parityWordOf orb_5x1_13) ≤ 2 := deltaCyc_le_of_any 7 3 2 _ (by decide)
    have hge : 2 ≤ deltaCyc 7 3 (parityWordOf orb_5x1_13) :=
      le_deltaCyc_of_all 7 3 2 (parityWordOf orb_5x1_13) (by decide) (by decide)
    omega
  refine ⟨isAbCycle_of_check 2 5 1 orb_5x1_13 (by decide), primitive_of_check orb_5x1_13 (by decide),
    by decide, by decide, by decide, isPrime_of_bool 3 (by decide), by decide,
    hdm, hdc_eq,
    inHammingBall_of_check 2 7 3 _ (by decide) (by decide) (by decide),
    by decide, by decide, by decide, by decide, by decide, by decide,
    not_inHammingBall_of_check 1 7 3 _ (by decide)⟩

/-- Calibration 2C (Anti-Vacuity Check): `5x + 1` nontrivial `17`-cycle
    (`17 → 43 → 108 → 54 → 27 → 68 → 34 → 17`, `N = 7, r = 3, D = 3, W = 1100100`). -/
theorem calib_5x1_17 :
    IsAbCycle 2 5 1 7 (parityWordOf orb_5x1_17) (orbitFn orb_5x1_17) ∧
    (∀ i j, i < j → j < 7 → orbitFn orb_5x1_17 i ≠ orbitFn orb_5x1_17 j) ∧
    ones (parityWordOf orb_5x1_17) = 3 ∧
    (2 ^ 7 - 5 ^ 3) * 17 = wordCAb 2 5 (parityWordOf orb_5x1_17) ∧
    deficitMinus (parityWordOf orb_5x1_17) = 2 ∧
    deltaCyc 7 3 (parityWordOf orb_5x1_17) = 1 ∧
    InHammingBall 2 7 3 (parityWordOf orb_5x1_17) ∧
    cycComplexity (parityWordOf orb_5x1_17) 4 = 6 ∧
    cycComplexity (parityWordOf orb_5x1_17) 5 = 7 ∧
    wordCAb 2 5 (rotL 2 (parityWordOf orb_5x1_17)) = 324 ∧
    324 ≤ 3 * 2 ^ 6 * 5 ^ 2 ∧
    commutatorGammaAb 2 5 [true, true, false, false] [true, false, false] = -30 ∧
    3 ∣ (commutatorGammaAb 2 5 [true, true, false, false] [true, false, false]).natAbs ∧
    ¬ InHammingBall 1 7 3 (parityWordOf orb_5x1_17) := by
  have hdm : deficitMinus (parityWordOf orb_5x1_17) = 2 :=
    deficitMinus_eq_of_cert (parityWordOf orb_5x1_17) 2 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdc_eq : deltaCyc 7 3 (parityWordOf orb_5x1_17) = 1 := by
    have hle : deltaCyc 7 3 (parityWordOf orb_5x1_17) ≤ 1 := deltaCyc_le_of_any 7 3 1 _ (by decide)
    have hge : 1 ≤ deltaCyc 7 3 (parityWordOf orb_5x1_17) := by
      have hsq := deficitMinus_sq_le_two_deltaCyc (parityWordOf orb_5x1_17) (by decide) (by decide)
      have hlen : (parityWordOf orb_5x1_17).length = 7 := rfl
      have hones : ones (parityWordOf orb_5x1_17) = 3 := rfl
      rw [hdm, hlen, hones] at hsq; omega
    omega
  refine ⟨isAbCycle_of_check 2 5 1 orb_5x1_17 (by decide), primitive_of_check orb_5x1_17 (by decide),
    by decide, by decide, hdm, hdc_eq,
    inHammingBall_of_check 2 7 3 _ (by decide) (by decide) (by decide),
    by decide, by decide, by decide, by decide, by decide, by decide,
    not_inHammingBall_of_check 1 7 3 _ (by decide)⟩

/-- Calibration 3: `7x + 1` `1`-cycle (`1 → 4 → 2 → 1`, `N = 3, r = 1, D = 1`, Christoffel, `L_full = 2`). -/
theorem calib_7x1_1 :
    IsAbCycle 2 7 1 3 (parityWordOf orb_7x1_1) (orbitFn orb_7x1_1) ∧
    (∀ i j, i < j → j < 3 → orbitFn orb_7x1_1 i ≠ orbitFn orb_7x1_1 j) ∧
    ones (parityWordOf orb_7x1_1) = 1 ∧
    parityWordOf orb_7x1_1 = dStar 3 1 ∧
    2 ^ 3 - 7 ^ 1 = 1 ∧
    (2 ^ 3 - 7 ^ 1) * 1 = wordCAb 2 7 (parityWordOf orb_7x1_1) ∧
    deficitMinus (parityWordOf orb_7x1_1) = 1 ∧
    deltaCyc 3 1 (parityWordOf orb_7x1_1) = 0 ∧
    cycComplexity (parityWordOf orb_7x1_1) 1 = 2 ∧
    cycComplexity (parityWordOf orb_7x1_1) 2 = 3 ∧
    InHammingBall 0 3 1 (parityWordOf orb_7x1_1) := by
  refine ⟨isAbCycle_of_check 2 7 1 orb_7x1_1 (by decide), primitive_of_check orb_7x1_1 (by decide),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    inHammingBall_of_check 0 3 1 _ (by decide) (by decide) (by decide)⟩

/-- Calibration 4A: `3x - 1` (signed negative control) `1`-cycle (`L_full = 1`) and `5`-cycle (`L_full = 2`). -/
theorem calib_3xm1_1_and_5 :
    IsNegAbCycle 2 3 1 1 (parityWordOf orb_3xm1_1) (orbitFn orb_3xm1_1) ∧
    IsNegAbCycle 2 3 1 3 (parityWordOf orb_3xm1_5) (orbitFn orb_3xm1_5) ∧
    (∀ i j, i < j → j < 3 → orbitFn orb_3xm1_5 i ≠ orbitFn orb_3xm1_5 j) ∧
    ones (parityWordOf orb_3xm1_5) = 2 ∧
    parityWordOf orb_3xm1_5 = dStar 3 2 ∧
    3 ^ 2 - 2 ^ 3 = 1 ∧
    (3 ^ 2 - 2 ^ 3) * 5 = wordCAb 2 3 (parityWordOf orb_3xm1_5) ∧
    deficitMinus (parityWordOf orb_3xm1_5) = 1 ∧
    deltaCyc 3 2 (parityWordOf orb_3xm1_5) = 0 ∧
    InHammingBall 0 3 2 (parityWordOf orb_3xm1_5) ∧
    cycComplexity (parityWordOf orb_3xm1_1) 1 = 1 ∧
    cycComplexity (parityWordOf orb_3xm1_5) 1 = 2 ∧
    cycComplexity (parityWordOf orb_3xm1_5) 2 = 3 ∧
    InHammingBall 0 1 1 (parityWordOf orb_3xm1_1) ∧
    deficitMinus (parityWordOf orb_3xm1_1) = 0 ∧
    deltaCyc 1 1 (parityWordOf orb_3xm1_1) = 0 := by
  refine ⟨isNegAbCycle_of_check 2 3 1 orb_3xm1_1 (by decide),
    isNegAbCycle_of_check 2 3 1 orb_3xm1_5 (by decide),
    primitive_of_check orb_3xm1_5 (by decide), by decide, by decide, by decide, by decide,
    by decide, by decide,
    inHammingBall_of_check 0 3 2 _ (by decide) (by decide) (by decide),
    by decide, by decide, by decide,
    inHammingBall_of_check 0 1 1 _ (by decide) (by decide) (by decide),
    by decide, by decide⟩

/-- Calibration 4B: `3x - 1` (signed negative control) **`17`-cycle**
    (`N = 11, r = 7, D⁻ = 3^7 - 2^11 = 139` prime, `W = 11110111000`).
    Certifies `Δ⁻ = 2, δ_cyc = 3, d_H = 4` (exact), `cycComplexity W 4 = 9 < 11, cycComplexity W 5 = 11`. -/
theorem calib_3xm1_17 :
    IsNegAbCycle 2 3 1 11 (parityWordOf orb_3xm1_17) (orbitFn orb_3xm1_17) ∧
    (∀ i j, i < j → j < 11 → orbitFn orb_3xm1_17 i ≠ orbitFn orb_3xm1_17 j) ∧
    ones (parityWordOf orb_3xm1_17) = 7 ∧
    3 ^ 7 - 2 ^ 11 = 139 ∧
    IsPrime 139 ∧
    (3 ^ 7 - 2 ^ 11) * 17 = wordCAb 2 3 (parityWordOf orb_3xm1_17) ∧
    deficitMinus (parityWordOf orb_3xm1_17) = 2 ∧
    deltaCyc 11 7 (parityWordOf orb_3xm1_17) = 3 ∧
    InHammingBall 4 11 7 (parityWordOf orb_3xm1_17) ∧
    cycComplexity (parityWordOf orb_3xm1_17) 4 = 9 ∧
    cycComplexity (parityWordOf orb_3xm1_17) 5 = 11 ∧
    ¬ InHammingBall 3 11 7 (parityWordOf orb_3xm1_17) := by
  have hdm : deficitMinus (parityWordOf orb_3xm1_17) = 2 :=
    deficitMinus_eq_of_cert (parityWordOf orb_3xm1_17) 2 8 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdc_eq : deltaCyc 11 7 (parityWordOf orb_3xm1_17) = 3 := by
    have hle : deltaCyc 11 7 (parityWordOf orb_3xm1_17) ≤ 3 := deltaCyc_le_of_any 11 7 3 _ (by decide)
    have hge : 3 ≤ deltaCyc 11 7 (parityWordOf orb_3xm1_17) :=
      le_deltaCyc_of_all 11 7 3 (parityWordOf orb_3xm1_17) (by decide) (by decide)
    omega
  refine ⟨isNegAbCycle_of_check 2 3 1 orb_3xm1_17 (by decide),
    primitive_of_check orb_3xm1_17 (by decide),
    by decide, by decide, isPrime_of_bool 139 (by decide), by decide,
    hdm, hdc_eq,
    inHammingBall_of_check 4 11 7 _ (by decide) (by decide) (by decide),
    by decide, by decide,
    not_inHammingBall_of_check 3 11 7 _ (by decide)⟩

/-- Calibration 4C: `5x - 1` signed negative control `1`-cycle (`N = 2, r = 1, 5^1 - 2^2 = 1, L_full = 1`). -/
theorem calib_5xm1_1 :
    IsNegAbCycle 2 5 1 2 (parityWordOf orb_5xm1_1) (orbitFn orb_5xm1_1) ∧
    (5 ^ 1 - 2 ^ 2) * 1 = wordCAb 2 5 (parityWordOf orb_5xm1_1) ∧
    deficitMinus (parityWordOf orb_5xm1_1) = 1 ∧
    deltaCyc 2 1 (parityWordOf orb_5xm1_1) = 0 ∧
    cycComplexity (parityWordOf orb_5xm1_1) 0 = 1 ∧
    cycComplexity (parityWordOf orb_5xm1_1) 1 = 2 ∧
    InHammingBall 0 2 1 (parityWordOf orb_5xm1_1) := by
  exact ⟨isNegAbCycle_of_check 2 5 1 orb_5xm1_1 (by decide), by decide, by decide, by decide, by decide, by decide,
    inHammingBall_of_check 0 2 1 _ (by decide) (by decide) (by decide)⟩

/-- Calibration 5A: `3x + 5` (`d = 5 ≡ 5 mod 8`) small cycles, including the `19`-cycle (`L_full = 3`, `d_H = 2` exact)
    and the nontrivial Christoffel `23`-cycle (`W = dStar 5 3 = 11010`, `L_full = 4`, `d_H = 0`). -/
theorem calib_3x5_small :
    IsAbCycle 2 3 5 3 (parityWordOf orb_3x5_1) (orbitFn orb_3x5_1) ∧
    IsAbCycle 2 3 5 5 (parityWordOf orb_3x5_19) (orbitFn orb_3x5_19) ∧
    IsAbCycle 2 3 5 5 (parityWordOf orb_3x5_23) (orbitFn orb_3x5_23) ∧
    (∀ i j, i < j → j < 5 → orbitFn orb_3x5_23 i ≠ orbitFn orb_3x5_23 j) ∧
    ones (parityWordOf orb_3x5_23) = 3 ∧
    parityWordOf orb_3x5_23 = dStar 5 3 ∧
    2 ^ 5 - 3 ^ 3 = 5 ∧
    (2 ^ 5 - 3 ^ 3) * 23 = 5 * wordCAb 2 3 (parityWordOf orb_3x5_23) ∧
    deficitMinus (parityWordOf orb_3x5_23) = 1 ∧
    deltaCyc 5 3 (parityWordOf orb_3x5_23) = 0 ∧
    deficitMinus (parityWordOf orb_3x5_19) = 2 ∧
    deltaCyc 5 3 (parityWordOf orb_3x5_19) = 1 ∧
    cycComplexity (parityWordOf orb_3x5_19) 2 = 4 ∧
    cycComplexity (parityWordOf orb_3x5_19) 3 = 5 ∧
    cycComplexity (parityWordOf orb_3x5_23) 3 = 4 ∧
    cycComplexity (parityWordOf orb_3x5_23) 4 = 5 ∧
    InHammingBall 2 5 3 (parityWordOf orb_3x5_19) ∧
    ¬ InHammingBall 1 5 3 (parityWordOf orb_3x5_19) ∧
    InHammingBall 0 5 3 (parityWordOf orb_3x5_23) := by
  refine ⟨isAbCycle_of_check 2 3 5 orb_3x5_1 (by decide),
    isAbCycle_of_check 2 3 5 orb_3x5_19 (by decide),
    isAbCycle_of_check 2 3 5 orb_3x5_23 (by decide),
    primitive_of_check orb_3x5_23 (by decide),
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    inHammingBall_of_check 2 5 3 _ (by decide) (by decide) (by decide),
    not_inHammingBall_of_check 1 5 3 _ (by decide),
    inHammingBall_of_check 0 5 3 _ (by decide) (by decide) (by decide)⟩

/-- Calibration 5B: `3x + 5` large nontrivial **`187`-cycle** (`N = 27, r = 17, max = 4162`,
    `D = 2^27 - 3^17 = 5 * 71 * 14303`, prime `71 ≡ 7 mod 8` dividing `D / gcd(D, 5)`, `d_H = 8` exact). -/
theorem calib_3x5_187 :
    IsAbCycle 2 3 5 27 (parityWordOf orb_3x5_187) (orbitFn orb_3x5_187) ∧
    (∀ i j, i < j → j < 27 → orbitFn orb_3x5_187 i ≠ orbitFn orb_3x5_187 j) ∧
    ones (parityWordOf orb_3x5_187) = 17 ∧
    2 ^ 27 - 3 ^ 17 = 5 * 71 * 14303 ∧
    IsPrime 71 ∧ 71 % 8 = 7 ∧
    (2 ^ 27 - 3 ^ 17) * 187 = 5 * wordCAb 2 3 (parityWordOf orb_3x5_187) ∧
    deficitMinus (parityWordOf orb_3x5_187) = 3 ∧
    InHammingBall 8 27 17 (parityWordOf orb_3x5_187) ∧
    deltaCyc 27 17 (parityWordOf orb_3x5_187) ≤ 13 ∧
    cycComplexity (parityWordOf orb_3x5_187) 6 < 27 ∧
    cycComplexity (parityWordOf orb_3x5_187) 7 = 27 ∧
    ¬ InHammingBall 7 27 17 (parityWordOf orb_3x5_187) := by
  have hdm : deficitMinus (parityWordOf orb_3x5_187) = 3 :=
    deficitMinus_eq_of_cert (parityWordOf orb_3x5_187) 3 23 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdc_le : deltaCyc 27 17 (parityWordOf orb_3x5_187) ≤ 13 := deltaCyc_le_of_any 27 17 13 _ (by decide)
  refine ⟨isAbCycle_of_check 2 3 5 orb_3x5_187 (by decide),
    primitive_of_check orb_3x5_187 (by decide),
    by decide, by decide, isPrime_of_bool 71 (by decide), by decide, by decide,
    hdm,
    inHammingBall_of_check 8 27 17 _ (by decide) (by decide) (by decide),
    hdc_le, by decide, by decide,
    not_inHammingBall_of_check 7 27 17 _ (by decide)⟩

/-- Calibration 6: `3x + 7` (`d = 7 ≡ 7 mod 8`) `5`-cycle (`D = 7` absorbed by `d = 7`, `L_full = 2`, `d_H = 2` exact). -/
theorem calib_3x7_5 :
    IsAbCycle 2 3 7 4 (parityWordOf orb_3x7_5) (orbitFn orb_3x7_5) ∧
    (∀ i j, i < j → j < 4 → orbitFn orb_3x7_5 i ≠ orbitFn orb_3x7_5 j) ∧
    ones (parityWordOf orb_3x7_5) = 2 ∧
    2 ^ 4 - 3 ^ 2 = 7 ∧
    (2 ^ 4 - 3 ^ 2) * 5 = 7 * wordCAb 2 3 (parityWordOf orb_3x7_5) ∧
    IsPrime 7 ∧ 7 % 8 = 7 ∧
    deficitMinus (parityWordOf orb_3x7_5) = 1 ∧
    deltaCyc 4 2 (parityWordOf orb_3x7_5) = 1 ∧
    InHammingBall 2 4 2 (parityWordOf orb_3x7_5) ∧
    cycComplexity (parityWordOf orb_3x7_5) 1 = 2 ∧
    cycComplexity (parityWordOf orb_3x7_5) 2 = 4 ∧
    ¬ InHammingBall 1 4 2 (parityWordOf orb_3x7_5) := by
  refine ⟨isAbCycle_of_check 2 3 7 orb_3x7_5 (by decide), primitive_of_check orb_3x7_5 (by decide),
    by decide, by decide, by decide, isPrime_of_bool 7 (by decide), by decide,
    by decide, by decide,
    inHammingBall_of_check 2 4 2 _ (by decide) (by decide) (by decide),
    by decide, by decide,
    not_inHammingBall_of_check 1 4 2 _ (by decide)⟩

/-- **Unified Known-Cycle Calibration Suite (13 Orbits)**: bundles all 13 verified positive and signed
    cycle calibrations tabulated in Table 1 (`3x+1`, `5x+1`, `7x+1`, `3x-1`, `5x-1`, `3x+5`, `3x+7`),
    including exact `cycComplexity` (`L_full`) verification for every row. -/
theorem known_cycles_calibration_suite :
    (IsAbCycle 2 3 1 2 (parityWordOf orb_3x1_1) (orbitFn orb_3x1_1) ∧
      cycComplexity (parityWordOf orb_3x1_1) 0 = 1 ∧ cycComplexity (parityWordOf orb_3x1_1) 1 = 2) ∧
    (IsAbCycle 2 5 1 5 (parityWordOf orb_5x1_1) (orbitFn orb_5x1_1) ∧
      cycComplexity (parityWordOf orb_5x1_1) 2 = 4 ∧ cycComplexity (parityWordOf orb_5x1_1) 3 = 5) ∧
    (IsAbCycle 2 5 1 7 (parityWordOf orb_5x1_13) (orbitFn orb_5x1_13) ∧
      deficitMinus (parityWordOf orb_5x1_13) = 2 ∧ deltaCyc 7 3 (parityWordOf orb_5x1_13) = 2 ∧
      cycComplexity (parityWordOf orb_5x1_13) 3 = 6 ∧ cycComplexity (parityWordOf orb_5x1_13) 4 = 7 ∧
      commutatorGammaAb 2 5 [true, true, true] [false, false, false, false] = -585) ∧
    (IsAbCycle 2 5 1 7 (parityWordOf orb_5x1_17) (orbitFn orb_5x1_17) ∧
      deficitMinus (parityWordOf orb_5x1_17) = 2 ∧ deltaCyc 7 3 (parityWordOf orb_5x1_17) = 1 ∧
      cycComplexity (parityWordOf orb_5x1_17) 4 = 6 ∧ cycComplexity (parityWordOf orb_5x1_17) 5 = 7 ∧
      commutatorGammaAb 2 5 [true, true, false, false] [true, false, false] = -30) ∧
    (IsAbCycle 2 7 1 3 (parityWordOf orb_7x1_1) (orbitFn orb_7x1_1) ∧
      parityWordOf orb_7x1_1 = dStar 3 1 ∧
      cycComplexity (parityWordOf orb_7x1_1) 1 = 2 ∧ cycComplexity (parityWordOf orb_7x1_1) 2 = 3) ∧
    (IsNegAbCycle 2 3 1 1 (parityWordOf orb_3xm1_1) (orbitFn orb_3xm1_1) ∧
      deficitMinus (parityWordOf orb_3xm1_1) = 0 ∧ deltaCyc 1 1 (parityWordOf orb_3xm1_1) = 0 ∧
      cycComplexity (parityWordOf orb_3xm1_1) 1 = 1) ∧
    (IsNegAbCycle 2 3 1 3 (parityWordOf orb_3xm1_5) (orbitFn orb_3xm1_5) ∧
      parityWordOf orb_3xm1_5 = dStar 3 2 ∧
      cycComplexity (parityWordOf orb_3xm1_5) 1 = 2 ∧ cycComplexity (parityWordOf orb_3xm1_5) 2 = 3) ∧
    (IsNegAbCycle 2 3 1 11 (parityWordOf orb_3xm1_17) (orbitFn orb_3xm1_17) ∧
      deficitMinus (parityWordOf orb_3xm1_17) = 2 ∧ deltaCyc 11 7 (parityWordOf orb_3xm1_17) = 3 ∧
      cycComplexity (parityWordOf orb_3xm1_17) 4 = 9 ∧ cycComplexity (parityWordOf orb_3xm1_17) 5 = 11) ∧
    (IsNegAbCycle 2 5 1 2 (parityWordOf orb_5xm1_1) (orbitFn orb_5xm1_1) ∧
      cycComplexity (parityWordOf orb_5xm1_1) 0 = 1 ∧ cycComplexity (parityWordOf orb_5xm1_1) 1 = 2) ∧
    (IsAbCycle 2 3 5 5 (parityWordOf orb_3x5_19) (orbitFn orb_3x5_19) ∧
      deficitMinus (parityWordOf orb_3x5_19) = 2 ∧ deltaCyc 5 3 (parityWordOf orb_3x5_19) = 1 ∧
      cycComplexity (parityWordOf orb_3x5_19) 2 = 4 ∧ cycComplexity (parityWordOf orb_3x5_19) 3 = 5) ∧
    (IsAbCycle 2 3 5 5 (parityWordOf orb_3x5_23) (orbitFn orb_3x5_23) ∧
      parityWordOf orb_3x5_23 = dStar 5 3 ∧
      cycComplexity (parityWordOf orb_3x5_23) 3 = 4 ∧ cycComplexity (parityWordOf orb_3x5_23) 4 = 5) ∧
    (IsAbCycle 2 3 5 27 (parityWordOf orb_3x5_187) (orbitFn orb_3x5_187) ∧
      deficitMinus (parityWordOf orb_3x5_187) = 3 ∧
      cycComplexity (parityWordOf orb_3x5_187) 6 < 27 ∧ cycComplexity (parityWordOf orb_3x5_187) 7 = 27) ∧
    (IsAbCycle 2 3 7 4 (parityWordOf orb_3x7_5) (orbitFn orb_3x7_5) ∧
      cycComplexity (parityWordOf orb_3x7_5) 1 = 2 ∧ cycComplexity (parityWordOf orb_3x7_5) 2 = 4) :=
  ⟨⟨calib_3x1_1.1, calib_3x1_1.2.2.2.2.2.2.2.2.1, calib_3x1_1.2.2.2.2.2.2.2.2.2⟩,
   ⟨calib_5x1_1.1, calib_5x1_1.2.2.2.2.2.2.2.2.2.2.1, calib_5x1_1.2.2.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨calib_5x1_13.1, calib_5x1_13.2.2.2.2.2.2.2.1, calib_5x1_13.2.2.2.2.2.2.2.2.1,
    calib_5x1_13.2.2.2.2.2.2.2.2.2.2.1, calib_5x1_13.2.2.2.2.2.2.2.2.2.2.2.1,
    calib_5x1_13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨calib_5x1_17.1, calib_5x1_17.2.2.2.2.1, calib_5x1_17.2.2.2.2.2.1,
    calib_5x1_17.2.2.2.2.2.2.2.1, calib_5x1_17.2.2.2.2.2.2.2.2.1,
    calib_5x1_17.2.2.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨calib_7x1_1.1, calib_7x1_1.2.2.2.1, calib_7x1_1.2.2.2.2.2.2.2.2.1, calib_7x1_1.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨calib_3xm1_1_and_5.1, calib_3xm1_1_and_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    calib_3xm1_1_and_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, calib_3xm1_1_and_5.2.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨calib_3xm1_1_and_5.2.1, calib_3xm1_1_and_5.2.2.2.2.1,
    calib_3xm1_1_and_5.2.2.2.2.2.2.2.2.2.2.2.1, calib_3xm1_1_and_5.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨calib_3xm1_17.1, calib_3xm1_17.2.2.2.2.2.2.1, calib_3xm1_17.2.2.2.2.2.2.2.1,
    calib_3xm1_17.2.2.2.2.2.2.2.2.2.1, calib_3xm1_17.2.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨calib_5xm1_1.1, calib_5xm1_1.2.2.2.2.1, calib_5xm1_1.2.2.2.2.2.1⟩,
   ⟨calib_3x5_small.2.1, calib_3x5_small.2.2.2.2.2.2.2.2.2.2.1, calib_3x5_small.2.2.2.2.2.2.2.2.2.2.2.1,
    calib_3x5_small.2.2.2.2.2.2.2.2.2.2.2.2.1, calib_3x5_small.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨calib_3x5_small.2.2.1, calib_3x5_small.2.2.2.2.2.1,
    calib_3x5_small.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, calib_3x5_small.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨calib_3x5_187.1, calib_3x5_187.2.2.2.2.2.2.2.1,
    calib_3x5_187.2.2.2.2.2.2.2.2.2.2.1, calib_3x5_187.2.2.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨calib_3x7_5.1, calib_3x7_5.2.2.2.2.2.2.2.2.2.2.1, calib_3x7_5.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩

end PxqCycles
