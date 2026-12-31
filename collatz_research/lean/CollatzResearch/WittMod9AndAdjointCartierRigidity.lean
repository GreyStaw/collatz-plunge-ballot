import CollatzResearch.Core
import CollatzResearch.DualCharSeries
import CollatzResearch.BlockCircuitExact
import CollatzResearch.ConstantRPullbackTowerAndDivergentTail
import CollatzResearch.StewartSparsityRepulsionAndOrbitMinimumInEK

/-!
# Round 2 Draft 2 (Route A2): Witt Mod-9 Euler-Operator Lifting & Adjoint Cartier `L_+` Rigidity

Pure `Init` Lean 4 formalization (zero Mathlib, zero `sorryAx`, zero custom axioms,
zero `native_decide`, zero enumeration) of:
1. **Theorem 2A**:
   - `FPSZ.char0Eq_iff_coupled`: Char-0 lifting `z (G(z^3) - G(z^6)) = (Π_{2 mod 3} G)(z^2)`
     is equivalent to the coupled Collatz invariance equations.
   - `FPS9.naive_cubic_fails_on_const`: The naive mod-3 cubic expression
     `(G(z) - G(z^2))^3 + z^3 G''(z^2)` evaluated on `G_1(z) = ∑_{n ≥ 1} z^n` mod 9
     is `3 ≠ 0` at every degree `6*t + 3` (in particular at `z^3` and `z^9`).
   - `FPS9.wittMod9Eq_iff_coupled`: The Witt mod-9 equation
     `ψ_3(G(z) - G(z^2)) - D_9(G)(z) ≡ 0 (mod 9)` with Euler-Teichmüller differential lift
     `D_9(G)(z) = ∑_{n ≥ 2} (7 n^2 (n - 1)^2 mod 9) g_n z^{2n - 1}` is equivalent
     to the coupled Collatz invariance equations.
2. **Theorem 2B**:
   - `LPlus`: Finite-support adjoint Cartier operator.
   - `LPlus_finite_support_C3_zero`: Any finite-support fixed point of `LPlus` with `a 0 = 0`
     satisfies `∀ m, a (3 * m) = 0`.
   - `LPlus_nonzero_idempotent_rigidity`: Any nonzero idempotent finite-support fixed point
     of `LPlus` with `a 0 = a 1 = a 2 = 0` has minimum support element `x₀` satisfying
     `27 ≤ x₀`, `x₀ % 4 = 3`, `5 ≤ hammingWeight x₀`, and `∀ m, a (3 * m) = 0`.
-/

namespace CollatzResearch

/-- Formal power series over `ℤ`. -/
abbrev FPSZ := Nat → Int

namespace FPSZ

def sub (f g : FPSZ) : FPSZ := fun d => f d - g d

def dil2 (g : FPSZ) : FPSZ := fun d =>
  if d % 2 = 0 then g (d / 2) else 0

def dil3 (g : FPSZ) : FPSZ := fun d =>
  if d % 3 = 0 then g (d / 3) else 0

def shiftZ (g : FPSZ) : FPSZ := fun d =>
  if d = 0 then 0 else g (d - 1)

def proj2mod3 (g : FPSZ) : FPSZ := fun d =>
  if d % 3 = 2 then g d else 0

/-- Char-0 Collatz series equation: `z * (G(z^3) - G(z^6)) = (Π_{2 mod 3} G)(z^2)`. -/
def Char0CollatzEq (a : FPSZ) : Prop :=
  ∀ d : Nat, shiftZ (sub (dil3 a) (dil2 (dil3 a))) d = dil2 (proj2mod3 a) d

/-- Theorem 2A(1): Char-0 lifting equivalence. -/
theorem char0Eq_iff_coupled (a : FPSZ) (ha0 : a 0 = 0) :
    Char0CollatzEq a ↔
      (∀ m : Nat, 1 ≤ m → a (2 * m) = a m) ∧
      (∀ m : Nat, a (2 * m + 1) = a (3 * m + 2)) := by
  constructor
  · intro heq
    constructor
    · intro m hm
      have h := heq (6 * m + 1)
      simp only [shiftZ, sub, dil3, dil2, proj2mod3] at h
      have a1 : 6 * m + 1 ≠ 0 := by omega
      have a2 : (6 * m + 1 - 1) % 3 = 0 := by omega
      have a3 : (6 * m + 1 - 1) / 3 = 2 * m := by omega
      have a4 : (6 * m + 1 - 1) % 2 = 0 := by omega
      have a5 : (6 * m + 1 - 1) / 2 % 3 = 0 := by omega
      have a6 : (6 * m + 1 - 1) / 2 / 3 = m := by omega
      have a7 : (6 * m + 1) % 2 ≠ 0 := by omega
      simp only [a1, a2, a3, a4, a5, a6, a7, ite_true, ite_false] at h
      omega
    · intro m
      have h := heq (6 * m + 4)
      simp only [shiftZ, sub, dil3, dil2, proj2mod3] at h
      have a1 : 6 * m + 4 ≠ 0 := by omega
      have a2 : (6 * m + 4 - 1) % 3 = 0 := by omega
      have a3 : (6 * m + 4 - 1) / 3 = 2 * m + 1 := by omega
      have a4 : (6 * m + 4 - 1) % 2 ≠ 0 := by omega
      have a5 : (6 * m + 4) % 2 = 0 := by omega
      have a6 : (6 * m + 4) / 2 = 3 * m + 2 := by omega
      have a7 : (3 * m + 2) % 3 = 2 := by omega
      simp only [a1, a2, a3, a4, a5, a6, a7, ite_true, ite_false] at h
      omega
  · rintro ⟨heven, hodd⟩ d
    simp only [shiftZ, sub, dil3, dil2, proj2mod3]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · simp only [hd0, ite_false]
      have hrem : d % 6 = 0 ∨ d % 6 = 1 ∨ d % 6 = 2 ∨ d % 6 = 3 ∨ d % 6 = 4 ∨ d % 6 = 5 := by omega
      rcases hrem with h0 | h1 | h2 | h3 | h4 | h5
      · have a1 : (d - 1) % 3 ≠ 0 := by omega
        have a2 : (d - 1) % 2 ≠ 0 := by omega
        have a3 : d % 2 = 0 := by omega
        have a4 : (d / 2) % 3 ≠ 2 := by omega
        simp [a1, a2, a3, a4]
      · let m := d / 6
        by_cases hm0 : m = 0
        · have hd1 : d = 1 := by omega
          subst hd1
          simp [ha0]
        · have a1 : (d - 1) % 3 = 0 := by omega
          have a2 : (d - 1) / 3 = 2 * m := by omega
          have a3 : (d - 1) % 2 = 0 := by omega
          have a4 : (d - 1) / 2 % 3 = 0 := by omega
          have a5 : (d - 1) / 2 / 3 = m := by omega
          have a6 : d % 2 ≠ 0 := by omega
          simp only [a1, a2, a3, a4, a5, a6, ite_true, ite_false]
          have hm := heven m (by omega)
          omega
      · have a1 : (d - 1) % 3 ≠ 0 := by omega
        have a2 : (d - 1) % 2 ≠ 0 := by omega
        have a3 : d % 2 = 0 := by omega
        have a4 : (d / 2) % 3 ≠ 2 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d - 1) % 3 ≠ 0 := by omega
        have a2 : (d - 1) % 2 = 0 := by omega
        have a3 : (d - 1) / 2 % 3 ≠ 0 := by omega
        have a4 : d % 2 ≠ 0 := by omega
        simp [a1, a2, a3, a4]
      · let m := d / 6
        have a1 : (d - 1) % 3 = 0 := by omega
        have a2 : (d - 1) / 3 = 2 * m + 1 := by omega
        have a3 : (d - 1) % 2 ≠ 0 := by omega
        have a4 : d % 2 = 0 := by omega
        have a5 : d / 2 = 3 * m + 2 := by omega
        have a6 : (3 * m + 2) % 3 = 2 := by omega
        simp only [a1, a2, a3, a4, a5, a6, ite_true, ite_false]
        have hm := hodd m
        omega
      · have a1 : (d - 1) % 3 ≠ 0 := by omega
        have a2 : (d - 1) % 2 = 0 := by omega
        have a3 : (d - 1) / 2 % 3 ≠ 0 := by omega
        have a4 : d % 2 ≠ 0 := by omega
        simp [a1, a2, a3, a4]

end FPSZ

/-- Formal power series over `ℤ/9ℤ`. -/
abbrev FPS9 := Nat → Fin 9

namespace FPS9

def add (f g : FPS9) : FPS9 := fun d => f d + g d
def sub (f g : FPS9) : FPS9 := fun d => f d - g d

def dil2 (g : FPS9) : FPS9 := fun d =>
  if d % 2 = 0 then g (d / 2) else 0

def dil3 (g : FPS9) : FPS9 := fun d =>
  if d % 3 = 0 then g (d / 3) else 0

/-- Partial sum `∑_{i=0}^{k-1} f i` in `Fin 9`. -/
def sumFin9 : Nat → (Nat → Fin 9) → Fin 9
  | 0, _ => 0
  | k + 1, f => sumFin9 k f + f k

/-- Cauchy product in `(ℤ/9ℤ)[[z]]`. -/
def mul (f g : FPS9) : FPS9 := fun d =>
  sumFin9 (d + 1) (fun i => f i * g (d - i))

/-- Naive mod-9 lift of `z^3 G''(z^2)`. -/
def z3_deriv2_dil2 (g : FPS9) : FPS9 := fun d =>
  if d ≥ 3 ∧ d % 2 = 1 then
    let n := (d + 1) / 2
    Fin.ofNat' 9 (n * (n - 1)) * g n
  else
    0

/-- Naive mod-9 cubic evaluation `(G(z) - G(z^2))^3 + z^3 G''(z^2)`. -/
def naiveCubicEval (g : FPS9) : FPS9 :=
  let h := sub g (dil2 g)
  add (mul h (mul h h)) (z3_deriv2_dil2 g)

private theorem sumFin9_congr (k : Nat) (f₁ f₂ : Nat → Fin 9)
    (hf : ∀ i : Nat, i < k → f₁ i = f₂ i) :
    sumFin9 k f₁ = sumFin9 k f₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin9]
    rw [ih (fun i hi => hf i (by omega)), hf k (by omega)]

private theorem sumFin9_zero (k : Nat) : sumFin9 k (fun _ => (0 : Fin 9)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumFin9, ih]

private theorem sumFin9_shift1 (k : Nat) (f : Nat → Fin 9) :
    sumFin9 (k + 1) f = f 0 + sumFin9 k (fun i => f (i + 1)) := by
  induction k with
  | zero => simp [sumFin9]
  | succ k ih =>
    change sumFin9 (k + 1) f + f (k + 1) = f 0 + (sumFin9 k (fun i => f (i + 1)) + f (k + 1))
    rw [ih]
    generalize f 0 = a; generalize sumFin9 k (fun i => f (i + 1)) = b; generalize f (k + 1) = c
    revert a b c; decide

private theorem sumFin9_shift2 (k : Nat) (f : Nat → Fin 9) :
    sumFin9 (k + 2) f = f 0 + f 1 + sumFin9 k (fun i => f (i + 2)) := by
  rw [sumFin9_shift1 (k + 1) f, sumFin9_shift1 k (fun i => f (i + 1))]
  generalize f 0 = a; generalize f 1 = b; generalize sumFin9 k (fun i => f (i + 2)) = c
  revert a b c; decide

private theorem fin9_ofNat'_add (a b : Nat) :
    Fin.ofNat' 9 a + Fin.ofNat' 9 b = Fin.ofNat' 9 (a + b) := by
  apply Fin.ext
  change (a % 9 + b % 9) % 9 = (a + b) % 9
  omega

private theorem fin9_ofNat'_one : Fin.ofNat' 9 1 = (1 : Fin 9) := rfl

private theorem fin9_zero_mul' (x : Fin 9) : (0 : Fin 9) * x = 0 := by
  revert x; decide

private theorem odd_indicator_sub_const :
    let g₁ : FPS9 := fun n => if n = 0 then 0 else 1
    ∀ d : Nat, sub g₁ (dil2 g₁) d = if d % 2 = 1 then 1 else 0 := by
  intro g₁ d
  simp only [sub, dil2, g₁]
  by_cases hd0 : d = 0
  · subst hd0; decide
  · by_cases hpar : d % 2 = 0
    · have hd2 : d / 2 ≠ 0 := by omega
      simp [hd0, hpar, hd2]
    · have hpar1 : d % 2 = 1 := by omega
      simp [hd0, hpar, hpar1]

private theorem odd_indicator_sq (h : FPS9)
    (hh : ∀ d : Nat, h d = if d % 2 = 1 then 1 else 0) :
    (∀ d : Nat, d % 2 = 1 → mul h h d = 0) ∧
    (mul h h 0 = 0) ∧
    (∀ k : Nat, mul h h (2 * k + 2) = Fin.ofNat' 9 (k + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd_odd
    unfold mul
    rw [← sumFin9_zero (d + 1)]
    apply sumFin9_congr
    intro i hi
    rw [hh i, hh (d - i)]
    by_cases hi_odd : i % 2 = 1
    · have hdi : (d - i) % 2 ≠ 1 := by omega
      simp [hi_odd, hdi]
    · simp only [hi_odd, ite_false]
      exact fin9_zero_mul' _
  · change (0 : Fin 9) + h 0 * h (0 - 0) = 0
    rw [hh 0]
    decide
  · intro k
    induction k with
    | zero =>
      change ((0 : Fin 9) + h 0 * h (2 - 0) + h 1 * h (2 - 1)) + h 2 * h (2 - 2) = Fin.ofNat' 9 1
      rw [hh 0, hh 1, hh 2]
      decide
    | succ k ih =>
      unfold mul
      have hsplit : 2 * (k + 1) + 2 + 1 = (2 * k + 2 + 1) + 2 := by omega
      rw [hsplit]
      have hsum : sumFin9 ((2 * k + 2 + 1) + 2) (fun i => h i * h (2 * (k + 1) + 2 - i)) =
          sumFin9 (2 * k + 2 + 1) (fun i => h i * h (2 * k + 2 - i)) + (1 : Fin 9) := by
        have hstep : sumFin9 ((2 * k + 2 + 1) + 2) (fun i => h i * h (2 * (k + 1) + 2 - i)) =
            sumFin9 (2 * k + 2 + 1) (fun i => h i * h (2 * (k + 1) + 2 - i)) +
              h (2 * k + 2 + 1) * h (2 * (k + 1) + 2 - (2 * k + 2 + 1)) +
              h (2 * k + 2 + 2) * h (2 * (k + 1) + 2 - (2 * k + 2 + 2)) := rfl
        rw [hstep]
        have hcon : sumFin9 (2 * k + 2 + 1) (fun i => h i * h (2 * (k + 1) + 2 - i)) =
            sumFin9 (2 * k + 2 + 1) (fun i => h i * h (2 * k + 2 - i)) := by
          apply sumFin9_congr
          intro i hi
          rw [hh i, hh (2 * (k + 1) + 2 - i), hh (2 * k + 2 - i)]
          by_cases hi_odd : i % 2 = 1
          · have ha : (2 * (k + 1) + 2 - i) % 2 = 1 := by omega
            have hb : (2 * k + 2 - i) % 2 = 1 := by omega
            simp [hi_odd, ha, hb]
          · simp only [hi_odd, ite_false]
            rw [fin9_zero_mul', fin9_zero_mul']
        rw [hcon]
        have ht1 : h (2 * k + 2 + 1) = 1 := by
          rw [hh]; simp [show (2 * k + 2 + 1) % 2 = 1 by omega]
        have ht2_idx : 2 * (k + 1) + 2 - (2 * k + 2 + 1) = 1 := by omega
        have ht2 : h (2 * (k + 1) + 2 - (2 * k + 2 + 1)) = 1 := by
          rw [ht2_idx, hh]; decide
        have ht3 : h (2 * k + 2 + 2) = 0 := by
          rw [hh]; simp [show (2 * k + 2 + 2) % 2 ≠ 1 by omega]
        rw [ht1, ht2, ht3, fin9_zero_mul']
        generalize sumFin9 (2 * k + 2 + 1) (fun i => h i * h (2 * k + 2 - i)) = x
        revert x; decide
      rw [hsum]
      change mul h h (2 * k + 2) + 1 = Fin.ofNat' 9 (k + 1 + 1)
      rw [ih, ← fin9_ofNat'_one, fin9_ofNat'_add]

private def triNat : Nat → Nat
  | 0 => 0
  | n + 1 => triNat n + n

private theorem triNat_mod3_3t_add2 (t : Nat) : triNat (3 * t + 2) % 3 = 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h1 : 3 * (t + 1) + 2 = (3 * t + 2) + 3 := by omega
    rw [h1]
    change (triNat (3 * t + 2) + (3 * t + 2) + (3 * t + 3) + (3 * t + 4)) % 3 = 1
    omega

private theorem odd_indicator_cube (h : FPS9)
    (hh : ∀ d : Nat, h d = if d % 2 = 1 then 1 else 0) :
    ∀ j : Nat, mul h (mul h h) (2 * j + 3) = Fin.ofNat' 9 (triNat (j + 2)) := by
  have hsq := odd_indicator_sq h hh
  intro j
  induction j with
  | zero =>
    change sumFin9 (2 + 2) (fun i => h i * mul h h (3 - i)) = Fin.ofNat' 9 (triNat 2)
    rw [sumFin9_shift2 2]
    have h0 : h 0 = 0 := by rw [hh]; decide
    have h1 : h 1 = 1 := by rw [hh]; decide
    have hs2 : mul h h (3 - 1) = 1 := hsq.2.2 0
    have htail : sumFin9 2 (fun i => h (i + 2) * mul h h (3 - (i + 2))) = 0 := by
      change ((0 : Fin 9) + h 2 * mul h h (3 - 2)) + h 3 * mul h h (3 - 3) = 0
      have h2 : h 2 = 0 := by rw [hh]; decide
      have h3 : h 3 = 1 := by rw [hh]; decide
      have hs0 : mul h h (3 - 3) = 0 := hsq.2.1
      rw [h2, h3, hs0, fin9_zero_mul']
      decide
    rw [h0, h1, hs2, htail, fin9_zero_mul']
    decide
  | succ j ih =>
    change sumFin9 ((2 * j + 3 + 1) + 2) (fun i => h i * mul h h (2 * (j + 1) + 3 - i)) =
      Fin.ofNat' 9 (triNat (j + 1 + 2))
    rw [sumFin9_shift2]
    have h0 : h 0 = 0 := by rw [hh]; decide
    have h1 : h 1 = 1 := by rw [hh]; decide
    have hs2_idx : 2 * (j + 1) + 3 - 1 = 2 * (j + 1) + 2 := by omega
    have hs2 : mul h h (2 * (j + 1) + 3 - 1) = Fin.ofNat' 9 (j + 2) := by
      rw [hs2_idx]
      exact hsq.2.2 (j + 1)
    have hcon : sumFin9 (2 * j + 3 + 1) (fun i => h (i + 2) * mul h h (2 * (j + 1) + 3 - (i + 2))) =
        sumFin9 (2 * j + 3 + 1) (fun i => h i * mul h h (2 * j + 3 - i)) := by
      apply sumFin9_congr
      intro i _
      have hi2 : h (i + 2) = h i := by
        rw [hh (i + 2), hh i]
        have hm : (i + 2) % 2 = i % 2 := by omega
        rw [hm]
      have heq : 2 * (j + 1) + 3 - (i + 2) = 2 * j + 3 - i := by omega
      rw [hi2, heq]
    rw [h0, h1, hs2, hcon]
    change 0 * mul h h (2 * (j + 1) + 3) + 1 * Fin.ofNat' 9 (j + 2) + mul h (mul h h) (2 * j + 3) =
      Fin.ofNat' 9 (triNat (j + 1 + 2))
    rw [ih, fin9_zero_mul']
    have hone : (1 : Fin 9) * Fin.ofNat' 9 (j + 2) = Fin.ofNat' 9 (j + 2) := by
      generalize Fin.ofNat' 9 (j + 2) = x; revert x; decide
    have h0add : (0 : Fin 9) + Fin.ofNat' 9 (j + 2) = Fin.ofNat' 9 (j + 2) := by
      generalize Fin.ofNat' 9 (j + 2) = x; revert x; decide
    rw [hone, h0add, fin9_ofNat'_add]
    have htri : triNat (j + 1 + 2) = (j + 2) + triNat (j + 2) := by
      change triNat (j + 3) = (j + 2) + triNat (j + 2)
      simp only [triNat]
      omega
    rw [htri]

/-- Theorem 2A(2): Naive mod-9 cubic lift fails on `G_1(z) = ∑_{n ≥ 1} z^n` at every `6*t + 3`
    (in particular at `z^3` and `z^9`), giving `3 ≠ 0`. -/
theorem naive_cubic_fails_on_const :
    ∀ t : Nat, naiveCubicEval (fun n => if n = 0 then 0 else 1) (6 * t + 3) = 3 := by
  intro t
  let g₁ : FPS9 := fun n => if n = 0 then 0 else 1
  have hcube := odd_indicator_cube (sub g₁ (dil2 g₁)) odd_indicator_sub_const (3 * t)
  have hd_eq : 2 * (3 * t) + 3 = 6 * t + 3 := by omega
  rw [hd_eq] at hcube
  unfold naiveCubicEval add
  rw [hcube]
  have hderiv : z3_deriv2_dil2 g₁ (6 * t + 3) = Fin.ofNat' 9 ((3 * t + 2) * (3 * t + 1)) := by
    unfold z3_deriv2_dil2
    have hc : 6 * t + 3 ≥ 3 ∧ (6 * t + 3) % 2 = 1 := by omega
    have hdiv : (6 * t + 3 + 1) / 2 = 3 * t + 2 := by omega
    have hg : g₁ (3 * t + 2) = 1 := by simp [g₁]
    simp only [hc, hdiv, hg, ite_true, show 3 * t + 2 - 1 = 3 * t + 1 by omega]
    generalize Fin.ofNat' 9 ((3 * t + 2) * (3 * t + 1)) = x; revert x; decide
  rw [hderiv, fin9_ofNat'_add]
  have htri_2 : ∀ m : Nat, 2 * triNat (m + 1) = m * (m + 1) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have h1 : triNat (m + 1 + 1) = triNat (m + 1) + (m + 1) := rfl
      rw [h1, Nat.mul_add, ih]
      have hl : m * (m + 1) + 2 * (m + 1) = (m + 2) * (m + 1) := by
        rw [Nat.add_mul]
      have hr : (m + 1) * (m + 1 + 1) = (m + 1) * (m + 2) := rfl
      rw [hl, hr, Nat.mul_comm]
  have hprod_eq : (3 * t + 2) * (3 * t + 1) = 2 * triNat (3 * t + 2) := by
    have h := htri_2 (3 * t + 1)
    have h1 : 3 * t + 1 + 1 = 3 * t + 2 := by omega
    rw [h1, Nat.mul_comm (3 * t + 1) (3 * t + 2)] at h
    exact h.symm
  rw [hprod_eq]
  apply Fin.ext
  change (triNat (3 * t + 2) + 2 * triNat (3 * t + 2)) % 9 = 3
  have h3 : triNat (3 * t + 2) + 2 * triNat (3 * t + 2) = 3 * triNat (3 * t + 2) := by omega
  rw [h3]
  have hmod := triNat_mod3_3t_add2 t
  omega

/-- Euler-Teichmüller differential lift `D_9(G)(z) = 7 z⁻¹ ((Θ(Θ-1))² G)(z²)`. -/
def eulerD9 (g : FPS9) : FPS9 := fun d =>
  if d ≥ 3 ∧ d % 2 = 1 then
    let n := (d + 1) / 2
    Fin.ofNat' 9 (7 * n ^ 2 * (n - 1) ^ 2) * g n
  else
    0

/-- Witt mod-9 equation `ψ_3(G(z) - G(z^2)) - D_9(G)(z) ≡ 0 (mod 9)`. -/
def WittMod9Eq (g : FPS9) : Prop :=
  ∀ d : Nat, sub (dil3 (sub g (dil2 g))) (eulerD9 g) d = 0

private theorem fin9_coeff_3m2 (m : Nat) :
    Fin.ofNat' 9 (7 * (3 * m + 2) ^ 2 * (3 * m + 1) ^ 2) = (1 : Fin 9) := by
  apply Fin.ext
  change (7 * (3 * m + 2) ^ 2 * (3 * m + 1) ^ 2) % 9 = 1
  have h1 : (3 * m + 2) * (3 * m + 1) = 9 * (m * m + m) + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
    have h9 : 3 * (m * (3 * m)) = 9 * (m * m) := by ac_rfl
    rw [h9]
    omega
  have h2 : (3 * m + 2) ^ 2 * (3 * m + 1) ^ 2 = (9 * (m * m + m) + 2) ^ 2 := by
    rw [← Nat.mul_pow, h1]
  have h3 : (9 * (m * m + m) + 2) ^ 2 =
      9 * (9 * (m * m + m) ^ 2 + 4 * (m * m + m)) + 4 := by
    generalize m * m + m = K
    rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have ha : 9 * K * (9 * K) = 9 * (9 * (K * K)) := by ac_rfl
    have hb : 9 * K * 2 + 2 * (9 * K) = 9 * (4 * K) := by
      have x1 : 9 * K * 2 = 9 * (2 * K) := by ac_rfl
      have x2 : 2 * (9 * K) = 9 * (2 * K) := by ac_rfl
      rw [x1, x2, ← Nat.mul_add]
      congr 1; omega
    rw [ha]
    omega
  rw [Nat.mul_assoc, h2, h3]
  omega

private theorem fin9_coeff_ne2 (n : Nat) (h : n % 3 ≠ 2) :
    Fin.ofNat' 9 (7 * n ^ 2 * (n - 1) ^ 2) = (0 : Fin 9) := by
  apply Fin.ext
  change (7 * n ^ 2 * (n - 1) ^ 2) % 9 = 0
  have hc : n % 3 = 0 ∨ n % 3 = 1 := by omega
  rcases hc with h0 | h1
  · have hq : ∃ q : Nat, n = 3 * q := ⟨n / 3, by omega⟩
    rcases hq with ⟨q, rfl⟩
    have hmul : 7 * (3 * q) ^ 2 * (3 * q - 1) ^ 2 = 9 * (7 * q ^ 2 * (3 * q - 1) ^ 2) := by
      rw [Nat.mul_pow, show (3 : Nat) ^ 2 = 9 by decide]; ac_rfl
    rw [hmul]; omega
  · have hq : ∃ q : Nat, n = 3 * q + 1 := ⟨n / 3, by omega⟩
    rcases hq with ⟨q, rfl⟩
    have hsub : 3 * q + 1 - 1 = 3 * q := by omega
    have hmul : 7 * (3 * q + 1) ^ 2 * (3 * q) ^ 2 = 9 * (7 * (3 * q + 1) ^ 2 * q ^ 2) := by
      rw [Nat.mul_pow, show (3 : Nat) ^ 2 = 9 by decide]; ac_rfl
    rw [hsub, hmul]; omega

private theorem fin9_sub_zero_eq (x y : Fin 9) : x - y - 0 = 0 → x = y := by
  revert x y; decide

private theorem fin9_sub_one_mul_eq (x y : Fin 9) : x - 0 - 1 * y = 0 → x = y := by
  revert x y; decide

private theorem fin9_sub_self_zero (x : Fin 9) : x - x - 0 = 0 := by
  revert x; decide

private theorem fin9_sub_zero_one_self (x : Fin 9) : x - 0 - 1 * x = 0 := by
  revert x; decide

private theorem fin9_zero_mul (x : Fin 9) : (0 : Fin 9) * x = 0 := by
  revert x; decide

/-- Theorem 2A(3): Witt mod-9 Euler-operator lifting equivalence. -/
theorem wittMod9Eq_iff_coupled (g : FPS9) (hg0 : g 0 = 0) :
    WittMod9Eq g ↔
      (∀ m : Nat, 1 ≤ m → g (2 * m) = g m) ∧
      (∀ m : Nat, g (2 * m + 1) = g (3 * m + 2)) := by
  constructor
  · intro heq
    constructor
    · intro m hm
      have h := heq (6 * m)
      simp only [sub, dil3, dil2, eulerD9] at h
      have a1 : (6 * m) % 3 = 0 := by omega
      have a2 : (6 * m) / 3 = 2 * m := by omega
      have a3 : (2 * m) % 2 = 0 := by omega
      have a4 : (2 * m) / 2 = m := by omega
      have a5 : ¬ (6 * m ≥ 3 ∧ (6 * m) % 2 = 1) := by omega
      simp only [a1, a2, a3, a4, a5, ite_true, ite_false] at h
      exact fin9_sub_zero_eq _ _ h
    · intro m
      have h := heq (6 * m + 3)
      simp only [sub, dil3, dil2, eulerD9] at h
      have a1 : (6 * m + 3) % 3 = 0 := by omega
      have a2 : (6 * m + 3) / 3 = 2 * m + 1 := by omega
      have a3 : (2 * m + 1) % 2 ≠ 0 := by omega
      have a4 : 6 * m + 3 ≥ 3 ∧ (6 * m + 3) % 2 = 1 := by omega
      have a5 : (6 * m + 3 + 1) / 2 = 3 * m + 2 := by omega
      simp only [a1, a2, a3, a4, a5, ite_true, ite_false, show 3 * m + 2 - 1 = 3 * m + 1 by omega] at h
      rw [fin9_coeff_3m2 m] at h
      exact fin9_sub_one_mul_eq _ _ h
  · rintro ⟨heven, hodd⟩ d
    simp only [sub, dil3, dil2, eulerD9]
    have hrem : d % 6 = 0 ∨ d % 6 = 1 ∨ d % 6 = 2 ∨ d % 6 = 3 ∨ d % 6 = 4 ∨ d % 6 = 5 := by omega
    rcases hrem with h0 | h1 | h2 | h3 | h4 | h5
    · let m := d / 6
      have a1 : d % 3 = 0 := by omega
      have a2 : d / 3 = 2 * m := by omega
      have a3 : (2 * m) % 2 = 0 := by omega
      have a4 : (2 * m) / 2 = m := by omega
      have a5 : ¬ (d ≥ 3 ∧ d % 2 = 1) := by omega
      simp only [a1, a2, a3, a4, a5, ite_true, ite_false]
      by_cases hm0 : m = 0
      · rw [hm0]; simp [hg0]
      · rw [heven m (by omega)]
        exact fin9_sub_self_zero (g m)
    · have a1 : d % 3 ≠ 0 := by omega
      simp only [a1, ite_false]
      by_cases hge : d ≥ 3 ∧ d % 2 = 1
      · simp only [hge, ite_true]
        have hne2 : ((d + 1) / 2) % 3 ≠ 2 := by omega
        rw [fin9_coeff_ne2 _ hne2, fin9_zero_mul]
        decide
      · simp [hge]
    · have a1 : d % 3 ≠ 0 := by omega
      have a2 : ¬ (d ≥ 3 ∧ d % 2 = 1) := by omega
      simp [a1, a2]
    · let m := d / 6
      have a1 : d % 3 = 0 := by omega
      have a2 : d / 3 = 2 * m + 1 := by omega
      have a3 : (2 * m + 1) % 2 ≠ 0 := by omega
      have a4 : d ≥ 3 ∧ d % 2 = 1 := by omega
      have a5 : (d + 1) / 2 = 3 * m + 2 := by omega
      simp only [a1, a2, a3, a4, a5, ite_true, ite_false, show 3 * m + 2 - 1 = 3 * m + 1 by omega]
      rw [fin9_coeff_3m2 m, hodd m]
      exact fin9_sub_zero_one_self (g (3 * m + 2))
    · have a1 : d % 3 ≠ 0 := by omega
      have a2 : ¬ (d ≥ 3 ∧ d % 2 = 1) := by omega
      simp [a1, a2]
    · have a1 : d % 3 ≠ 0 := by omega
      simp only [a1, ite_false]
      by_cases hge : d ≥ 3 ∧ d % 2 = 1
      · simp only [hge, ite_true]
        have hne2 : ((d + 1) / 2) % 3 ≠ 2 := by omega
        rw [fin9_coeff_ne2 _ hne2, fin9_zero_mul]
        decide
      · simp [hge]

end FPS9

/-! ## Theorem 2B: Adjoint Cartier `L_+` Finite-Support Rigidity -/

/-- Adjoint Cartier transfer operator `L_+` on sequences `Nat → Nat`. -/
def LPlus (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | y + 1 =>
    let y1 := y + 1
    a (2 * y1) + (if y1 % 3 = 2 then a (2 * (y1 / 3) + 1) else 0)

private theorem pow2_gt_self_c3 (t : Nat) : t < 2 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hp : 1 ≤ 2 ^ t := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega

/-- Theorem 2B(1): Unconditional `C_3`-annihilation for finite-support fixed points of `LPlus`. -/
theorem LPlus_finite_support_C3_zero (a : Nat → Nat)
    (ha0 : a 0 = 0) (hsupp : ∃ N : Nat, ∀ n : Nat, N < n → a n = 0)
    (hfix : ∀ y : Nat, LPlus a y = a y) :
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
        have hmod3 : y % 3 ≠ 2 := by
          have hy3 : y = 3 * (2 ^ t * m) := by dsimp only [y]; ac_rfl
          rw [hy3]
          omega
        have hL_eval : LPlus a y = a (2 * y) := by
          conv => lhs; rw [hy_eq]
          simp only [LPlus]
          rw [← hy_eq, if_neg hmod3, Nat.add_zero]
        rw [hL_eval] at hL
        have h2y : 2 ^ (t + 1) * (3 * m) = 2 * y := by
          dsimp only [y]; rw [Nat.pow_succ]; ac_rfl
        rw [h2y, hL]
    rw [hshift (N + 1)]
    apply hN
    have hlt := pow2_gt_self_c3 (N + 1)
    have hmul : 2 ^ (N + 1) ≤ 2 ^ (N + 1) * (3 * m) := Nat.le_mul_of_pos_right _ (by omega)
    omega

private theorem min_pos_witness_idem (a : Nat → Nat)
    (hidem : ∀ n : Nat, a n = 0 ∨ a n = 1) :
    ∀ n₀ : Nat, 1 ≤ n₀ → a n₀ = 1 →
      ∃ x₀ : Nat, 1 ≤ x₀ ∧ a x₀ = 1 ∧ (∀ j : Nat, 1 ≤ j → j < x₀ → a j = 0) := by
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

private theorem LPlus_forward_idem (a : Nat → Nat)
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
      rw [← hTx_eq, h2T, hax]
      omega
    · have hodd : x % 2 = 1 := by omega
      let m := x / 2
      have hx_val : x = 2 * m + 1 := by omega
      have hTx_val : T x = 3 * m + 2 := by unfold T; simp [hev]; omega
      have hmod3 : T x % 3 = 2 := by omega
      have hdiv3 : 2 * (T x / 3) + 1 = x := by omega
      conv => rhs; rw [hTx_eq]
      simp only [LPlus]
      rw [← hTx_eq, if_pos hmod3, hdiv3, hax]
      omega
  rcases hidem (T x) with h0 | h1
  · omega
  · exact h1

/-- Theorem 2B(2): Nonzero idempotent finite-support rigidity of `LPlus`. -/
theorem LPlus_nonzero_idempotent_rigidity (a : Nat → Nat)
    (ha0 : a 0 = 0) (ha1 : a 1 = 0) (ha2 : a 2 = 0)
    (hidem : ∀ n : Nat, a n = 0 ∨ a n = 1)
    (hsupp : ∃ N : Nat, ∀ n : Nat, N < n → a n = 0)
    (hfix : ∀ y : Nat, LPlus a y = a y)
    (hnz : ∃ n₀ : Nat, 1 ≤ n₀ ∧ a n₀ = 1) :
    ∃ x₀ : Nat,
      a x₀ = 1 ∧ (∀ j : Nat, 1 ≤ j → j < x₀ → a j = 0) ∧
      27 ≤ x₀ ∧ x₀ % 4 = 3 ∧ 5 ≤ hammingWeight x₀ ∧ (∀ m : Nat, a (3 * m) = 0) := by
  rcases hnz with ⟨n₀, hn₀, han₀⟩
  obtain ⟨x₀, hx₀_pos, hax₀, hx₀_min⟩ := min_pos_witness_idem a hidem n₀ hn₀ han₀
  have hx₀_ge3 : 3 ≤ x₀ := by
    by_cases h1 : x₀ = 1
    · subst h1; omega
    · by_cases h2 : x₀ = 2
      · subst h2; omega
      · omega
  -- Forward invariance
  have hfwd : ∀ t : Nat, 1 ≤ iterT t x₀ ∧ a (iterT t x₀) = 1 := by
    intro t
    induction t with
    | zero => exact ⟨hx₀_pos, hax₀⟩
    | succ t ih =>
      rw [iterT_succ_right]
      exact ⟨T_pos ih.1, LPlus_forward_idem a hidem hfix (iterT t x₀) ih.1 ih.2⟩
  have hmin_orb : ∀ t : Nat, x₀ ≤ iterT t x₀ := by
    intro t
    by_cases hlt : iterT t x₀ < x₀
    · exfalso
      have h0 := hx₀_min (iterT t x₀) (hfwd t).1 hlt
      have h1 := (hfwd t).2
      omega
    · omega
  have horb : IsOrbitMinimum x₀ := ⟨by omega, hmin_orb⟩
  have hhw := orbit_minimum_hammingWeight_ge_five horb
  have hmod := orbit_min_ge_two_mod32_and_ge27 (by omega : 2 ≤ x₀) hmin_orb
  have hmod4 : x₀ % 4 = 3 := by
    rcases hmod.1 with h7 | h15 | h27 | h31 <;> omega
  have hC3 := LPlus_finite_support_C3_zero a ha0 hsupp hfix
  exact ⟨x₀, hax₀, hx₀_min, hmod.2.2.2, hmod4, hhw.1, hC3⟩

end CollatzResearch
