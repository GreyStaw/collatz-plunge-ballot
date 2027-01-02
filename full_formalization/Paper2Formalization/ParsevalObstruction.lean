import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.ZMod.Basic
import Paper2Formalization.PlungeInjection

/-!
# Section 7.2: Universal Mod-q Parseval–Hölder Obstruction and CRT Decoupling

Formalizes Theorem 1.5 (`thm:parseval`) in full generality over `ℂ`:
- Exact additive character orthogonality and Parseval identity modulo any `q ≥ 2`.
- Theorem 1.5(i): Single-block Parseval floor for `q ≤ C` and `q > C`.
- Theorem 1.5(ii): Multi-block `k`-block carry factorization, power-mean / Hölder floor (1.11)
  for arbitrary `p_1, ..., p_k ∈ [2, ∞]` with `∑ 1/p_j = 1`, sparse-block `Ω(√A_r)` floor
  when `A_j ≤ γ q`, and centered-variance vanishing criterion when `A_j > q / 2`.
- Theorem 1.5(iii): Exact CRT decoupling `q ∣ C(w_N(u)) ↔ T_+^N(u) ≡ u [ZMOD q]`.
-/

namespace Paper2Formalization

open scoped Classical BigOperators
open Finset Complex Real

/-- Binary words of length `N` and Hamming weight `r`, `W_{N,r}`. -/
def Wnr (N r : ℕ) : Finset (List Bool) :=
  (allWords N).filter (fun w => oddCount w = r)

theorem card_Wnr (N r : ℕ) : (Wnr N r).card = Nat.choose N r := by
  induction N generalizing r with
  | zero =>
    cases r with
    | zero => simp [Wnr, allWords, Finset.filter_singleton, oddCount_nil]
    | succ r => simp [Wnr, allWords, Finset.filter_singleton, oddCount_nil]
  | succ N ih =>
    unfold Wnr allWords
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    · have h0 : ((allWords N).image (false :: ·)).filter (fun w => oddCount w = r) =
          (Wnr N r).image (false :: ·) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_image, Wnr]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hodd⟩
          exact ⟨a, ⟨ha, by simpa [oddCount_cons_false] using hodd⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hodd⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, by simpa [oddCount_cons_false] using hodd⟩
      have h1 : ((allWords N).image (true :: ·)).filter (fun w => oddCount w = r) =
          if r = 0 then ∅ else (Wnr N (r - 1)).image (true :: ·) := by
        ext w
        cases r with
        | zero =>
          simp only [↓reduceIte, Finset.not_mem_empty, iff_false, Finset.mem_filter, Finset.mem_image]
          rintro ⟨⟨a, _, rfl⟩, hodd⟩
          simp [oddCount_cons_true] at hodd
        | succ r' =>
          simp only [Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            Finset.mem_filter, Finset.mem_image, Wnr]
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, hodd⟩
            exact ⟨a, ⟨ha, by simpa [oddCount_cons_true] using hodd⟩, rfl⟩
          · rintro ⟨a, ⟨ha, hodd⟩, rfl⟩
            exact ⟨⟨a, ha, rfl⟩, by simpa [oddCount_cons_true] using hodd⟩
      rw [h0, h1, Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
      cases r with
      | zero => simp [ih 0]
      | succ r' =>
        simp only [Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
        rw [ih (r' + 1), ih r', Nat.choose_succ_succ]
        ring
    · rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
      rcases h1.1 with ⟨u, _, rfl⟩
      rcases h2.1 with ⟨v, _, hEq⟩
      cases hEq

/-- Residue count `N_q(W, r₀) = |{w ∈ W : C(w) ≡ r₀ (mod q)}|`. -/
def residueCount (q : ℕ) (W : Finset (List Bool)) (r₀ : ZMod q) : ℕ :=
  (W.filter (fun w => (carrySum w : ZMod q) = r₀)).card

theorem sum_residueCount (q : ℕ) [NeZero q] (W : Finset (List Bool)) :
    ∑ r₀ : ZMod q, residueCount q W r₀ = W.card := by
  unfold residueCount
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun w => (carrySum w : ZMod q))
    (fun _ _ => Finset.mem_univ _)]

/-- Additive character `e_q(a) = exp(2π i a / q)`. -/
noncomputable def addChar (q : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ))

theorem addChar_add (q : ℕ) (a b : ℤ) :
    addChar q (a + b) = addChar q a * addChar q b := by
  unfold addChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem addChar_neg (q : ℕ) (a : ℤ) :
    addChar q (-a) = starRingEnd ℂ (addChar q a) := by
  unfold addChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
    Complex.conj_natCast, map_intCast, Int.cast_neg]
  ring

theorem addChar_periodic (q : ℕ) (hq : q ≠ 0) (a k : ℤ) :
    addChar q (a + k * q) = addChar q a := by
  rw [addChar_add]
  suffices h : addChar q (k * q) = 1 by rw [h, mul_one]
  unfold addChar
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have heq : 2 * ↑Real.pi * Complex.I * ↑(k * (q : ℤ)) / (q : ℂ) =
      (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    field_simp [hqC]
    ring
  rw [heq]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem addChar_eq_of_modEq (q : ℕ) (hq : q ≠ 0) {a b : ℤ} (h : (a : ZMod q) = (b : ZMod q)) :
    addChar q a = addChar q b := by
  have hdvd : (q : ℤ) ∣ (a - b) := by
    rwa [← ZMod.intCast_eq_intCast_iff_dvd_sub, eq_comm]
  rcases hdvd with ⟨k, hk⟩
  have ha : a = b + k * q := by linarith
  rw [ha, addChar_periodic q hq b k]

theorem addChar_zmod_zero (q : ℕ) : addChar q 0 = 1 := by
  simp [addChar]

/-- Character orthogonality on `ZMod q`. -/
theorem sum_addChar_zmod (q : ℕ) [NeZero q] (a : ℤ) :
    ∑ h : ZMod q, addChar q ((h.val : ℤ) * a) =
      if (a : ZMod q) = 0 then (q : ℂ) else 0 := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hsum_range :
      ∑ h : ZMod q, addChar q ((h.val : ℤ) * a) =
        ∑ k ∈ Finset.range q, (addChar q a) ^ k := by
    have hbij : ∑ h : ZMod q, addChar q ((h.val : ℤ) * a) =
        ∑ k ∈ Finset.range q, addChar q ((k : ℤ) * a) := by
      refine Finset.sum_bij (fun h _ => h.val)
        (fun h _ => Finset.mem_range.mpr (ZMod.val_lt h))
        (fun h₁ _ h₂ _ hEq => ZMod.val_injective q hEq)
        (fun k hk => ⟨(k : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ => rfl)
    rw [hbij]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold addChar
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hsum_range]
  split_ifs with ha0
  · have h1 : addChar q a = 1 := by
      rw [← addChar_zmod_zero q]
      exact addChar_eq_of_modEq q hq0 (by simpa using ha0)
    simp [h1]
  · have hne1 : addChar q a ≠ 1 := by
      intro h1
      unfold addChar at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
      have ha_eq : (a : ℂ) = (n : ℂ) * (q : ℂ) := by
        have hmul := congrArg (· * (q : ℂ)) hn
        field_simp [hqC] at hmul
        have hfac : (2 * ↑Real.pi * Complex.I) * (a : ℂ) =
            (2 * ↑Real.pi * Complex.I) * ((n : ℂ) * (q : ℂ)) := by linear_combination hmul
        exact mul_left_cancel₀ h2piI hfac
      have ha_int : a = n * (q : ℤ) := by exact_mod_cast ha_eq
      apply ha0
      rw [ha_int]
      simp
    rw [geom_sum_eq hne1]
    have hpow : (addChar q a) ^ q = 1 := by
      unfold addChar
      rw [← Complex.exp_nat_mul]
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
      have heq : (q : ℂ) * (2 * ↑Real.pi * Complex.I * ↑a / ↑q) =
          (a : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        field_simp [hqC]; ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I a
    rw [hpow, sub_self, zero_div]

/-- Exponential sum `S_q(W, h) = ∑_{w ∈ W} e_q(h C(w))`. -/
noncomputable def expSum (q : ℕ) (W : Finset (List Bool)) (h : ZMod q) : ℂ :=
  ∑ w ∈ W, addChar q ((h.val : ℤ) * (carrySum w : ℤ))

theorem expSum_zero (q : ℕ) (W : Finset (List Bool)) :
    expSum q W 0 = (W.card : ℂ) := by
  simp [expSum, addChar_zmod_zero]

/-- Exact Parseval identity modulo `q`:
`∑_{h ≠ 0} ‖S_q(W, h)‖^2 = q * ∑_{r₀} N_q(W, r₀)^2 - |W|^2`. -/
theorem parseval_identity (q : ℕ) [NeZero q] (W : Finset (List Bool)) :
    ∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖expSum q W h‖ ^ 2 =
      (q : ℝ) * ∑ r₀ : ZMod q, (residueCount q W r₀ : ℝ) ^ 2 - (W.card : ℝ) ^ 2 := by
  have hq0 : q ≠ 0 := NeZero.ne q
  -- First compute full sum over all h : ZMod q in ℂ
  have hfull_C :
      ∑ h : ZMod q, (‖expSum q W h‖ ^ 2 : ℂ) =
        (q : ℂ) * ∑ r₀ : ZMod q, (residueCount q W r₀ : ℂ) ^ 2 := by
    have hterm : ∀ h : ZMod q,
        (‖expSum q W h‖ ^ 2 : ℂ) =
          ∑ w₁ ∈ W, ∑ w₂ ∈ W, addChar q ((h.val : ℤ) * ((carrySum w₁ : ℤ) - (carrySum w₂ : ℤ))) := by
      intro h
      rw [← Complex.mul_conj', expSum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      rw [← addChar_neg, ← addChar_add]
      congr 1
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext w₁
      rw [Finset.sum_comm]
    simp_rw [sum_addChar_zmod]
    have hdiag : ∀ w₁ ∈ W,
        ∑ w₂ ∈ W, (if (((carrySum w₁ : ℤ) - (carrySum w₂ : ℤ) : ℤ) : ZMod q) = 0 then (q : ℂ) else 0) =
          (q : ℂ) * (residueCount q W (carrySum w₁ : ZMod q) : ℂ) := by
      intro w₁ _
      have hiff : ∀ w₂, ((((carrySum w₁ : ℤ) - (carrySum w₂ : ℤ) : ℤ) : ZMod q) = 0) ↔
          ((carrySum w₂ : ZMod q) = (carrySum w₁ : ZMod q)) := by
        intro w₂
        push_cast
        rw [sub_eq_zero, eq_comm]
      simp_rw [hiff]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
    rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => (carrySum w : ZMod q))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r₀ _ => ?_
    have hconst : ∀ w ∈ W.filter (fun w => (carrySum w : ZMod q) = r₀),
        (residueCount q W (carrySum w : ZMod q) : ℂ) = (residueCount q W r₀ : ℂ) := by
      intro w hw
      rw [(Finset.mem_filter.mp hw).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    unfold residueCount
    ring
  have hfull_R :
      ∑ h : ZMod q, ‖expSum q W h‖ ^ 2 =
        (q : ℝ) * ∑ r₀ : ZMod q, (residueCount q W r₀ : ℝ) ^ 2 := by
    have hre := congrArg Complex.re hfull_C
    have hl : (∑ h : ZMod q, (‖expSum q W h‖ ^ 2 : ℂ)).re = ∑ h : ZMod q, ‖expSum q W h‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      norm_cast
    have hr : ((q : ℂ) * ∑ r₀ : ZMod q, (residueCount q W r₀ : ℂ) ^ 2).re =
        (q : ℝ) * ∑ r₀ : ZMod q, (residueCount q W r₀ : ℝ) ^ 2 := by
      rw [show (q : ℂ) * ∑ r₀ : ZMod q, (residueCount q W r₀ : ℂ) ^ 2 =
        (((q : ℝ) * ∑ r₀ : ZMod q, (residueCount q W r₀ : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_re _
    linarith
  have hsplit : ∑ h : ZMod q, ‖expSum q W h‖ ^ 2 =
      ‖expSum q W 0‖ ^ 2 + ∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖expSum q W h‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  have h0 : ‖expSum q W 0‖ ^ 2 = (W.card : ℝ) ^ 2 := by
    rw [expSum_zero, Complex.norm_natCast]
  linarith

/-- Helper: integer discreteness `∑ N_q(r₀)^2 ≥ |W|`. -/
theorem sum_residueCount_sq_ge_card (q : ℕ) [NeZero q] (W : Finset (List Bool)) :
    (W.card : ℝ) ≤ ∑ r₀ : ZMod q, (residueCount q W r₀ : ℝ) ^ 2 := by
  have hnat : W.card ≤ ∑ r₀ : ZMod q, (residueCount q W r₀) ^ 2 := by
    rw [← sum_residueCount q W]
    refine Finset.sum_le_sum fun r₀ _ => ?_
    nlinarith
  exact_mod_cast hnat

/-- Centered Parseval identity: `∑_{h ≠ 0} ‖S_q(W, h)‖^2 = q ∑_{r₀} (N_q(r₀) - |W|/q)^2`. -/
theorem parseval_centered (q : ℕ) [NeZero q] (W : Finset (List Bool)) :
    ∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖expSum q W h‖ ^ 2 =
      (q : ℝ) * ∑ r₀ : ZMod q, ((residueCount q W r₀ : ℝ) - (W.card : ℝ) / (q : ℝ)) ^ 2 := by
  rw [parseval_identity q W]
  have hqpos : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hsum : ∑ r₀ : ZMod q, (residueCount q W r₀ : ℝ) = (W.card : ℝ) := by
    exact_mod_cast sum_residueCount q W
  have hcard : (Finset.univ : Finset (ZMod q)).card = q := ZMod.card q
  have hexp :
      ∑ r₀ : ZMod q, ((residueCount q W r₀ : ℝ) - (W.card : ℝ) / (q : ℝ)) ^ 2 =
        (∑ r₀ : ZMod q, (residueCount q W r₀ : ℝ) ^ 2) - (W.card : ℝ) ^ 2 / (q : ℝ) := by
    have h1 : ∀ r₀ : ZMod q,
        ((residueCount q W r₀ : ℝ) - (W.card : ℝ) / (q : ℝ)) ^ 2 =
          (residueCount q W r₀ : ℝ) ^ 2 - 2 * ((W.card : ℝ) / (q : ℝ)) * (residueCount q W r₀ : ℝ) +
          ((W.card : ℝ) / (q : ℝ)) ^ 2 := fun _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, hcard, nsmul_eq_mul, hsum]
    field_simp [hqpos]
    ring
  rw [hexp]
  field_simp [hqpos]
  ring

/-- Theorem 1.5(i): Single-block Parseval floor. -/
theorem theorem_1_5_single_block (N r q : ℕ) [NeZero q] (hq2 : 2 ≤ q) :
    let C : ℕ := Nat.choose N r
    ((q ≤ C → (1 : ℝ) ≤ (C : ℝ) / (q : ℝ)) ∧
     ((q : ℝ) ≤ Real.sqrt (C : ℝ) → Real.sqrt (C : ℝ) ≤ (C : ℝ) / (q : ℝ)) ∧
     (C < q →
       (1 / ((q : ℝ) - 1)) *
         ∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖expSum q (Wnr N r) h‖ ^ 2 ≥
         (C : ℝ) * (((q : ℝ) - (C : ℝ)) / ((q : ℝ) - 1)))) := by
  intro C
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    rw [le_div_iff₀ hqpos, one_mul]
    exact_mod_cast hle
  · intro hsqrt
    rw [le_div_iff₀ hqpos]
    have hCnn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    calc
      Real.sqrt (C : ℝ) * (q : ℝ) ≤ Real.sqrt (C : ℝ) * Real.sqrt (C : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
      _ = (C : ℝ) := Real.mul_self_sqrt hCnn
  · intro _
    rw [parseval_identity q (Wnr N r), card_Wnr]
    have hdisc := sum_residueCount_sq_ge_card q (Wnr N r)
    rw [card_Wnr] at hdisc
    have hnum : (C : ℝ) * ((q : ℝ) - (C : ℝ)) ≤
        (q : ℝ) * (∑ r₀ : ZMod q, (residueCount q (Wnr N r) r₀ : ℝ) ^ 2) - (C : ℝ) ^ 2 := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hnum hqm1.le
    calc
      (1 / ((q : ℝ) - 1)) *
          ((q : ℝ) * (∑ r₀ : ZMod q, (residueCount q (Wnr N r) r₀ : ℝ) ^ 2) - (C : ℝ) ^ 2)
          = ((q : ℝ) * (∑ r₀ : ZMod q, (residueCount q (Wnr N r) r₀ : ℝ) ^ 2) - (C : ℝ) ^ 2) /
              ((q : ℝ) - 1) := by ring
      _ ≥ (C : ℝ) * ((q : ℝ) - (C : ℝ)) / ((q : ℝ) - 1) := hdiv
      _ = (C : ℝ) * (((q : ℝ) - (C : ℝ)) / ((q : ℝ) - 1)) := by ring

/-! ### Theorem 1.5(ii): Multi-block Hölder–Parseval floor -/

/-- Exact `k`-block carry sum factorization for concatenated binary words. -/
theorem carrySum_list_flatten (ws : List (List Bool)) :
    carrySum ws.flatten =
      (ws.enum.map fun ⟨j, wj⟩ =>
        3 ^ oddCount (ws.drop (j + 1)).flatten *
        2 ^ (ws.take j).flatten.length * carrySum wj).sum := by
  have henumFrom_succ : ∀ (n : ℕ) (L : List (List Bool)),
      L.enumFrom (n + 1) = (L.enumFrom n).map (fun p => (p.1 + 1, p.2)) := by
    intro n L
    induction L generalizing n with
    | nil => rfl
    | cons x xs ih => simp [List.enumFrom_cons, ih (n + 1)]
  have hmul_sum : ∀ (c : ℕ) (ls : List ℕ), (ls.map (c * ·)).sum = c * ls.sum := by
    intro c ls; induction ls with | nil => simp | cons a as ihs => simp [ihs, mul_add]
  induction ws with
  | nil => simp
  | cons w rest ih =>
    simp only [List.flatten_cons, carrySum_append, List.enum_cons, List.map_cons, List.sum_cons,
      List.drop_succ_cons, List.drop_zero, List.take_zero, List.flatten_nil, List.length_nil,
      pow_zero, mul_one]
    rw [ih]
    congr 1
    rw [henumFrom_succ 0 rest, List.map_map]
    change 2 ^ w.length * (rest.enumFrom 0 |>.map _).sum = _
    rw [← hmul_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun ⟨j, wj⟩ _ => ?_
    simp only [Function.comp_apply, List.drop_succ_cons, List.take_succ_cons,
      List.flatten_cons, List.length_append, pow_add]
    ring

/-- Clean non-partial definition of `blockNorm` for `2 ≤ q` using an explicit witness `hq2 : 2 ≤ q`. -/
noncomputable def blockNorm (q : ℕ) [NeZero q] (hq2 : 2 ≤ q) (W : Finset (List Bool))
    (lam : ZMod q) (p : ENNReal) : ℝ :=
  if p = ⊤ then
    ((Finset.univ : Finset (ZMod q)).erase 0).sup'
      (⟨(1 : ZMod q), Finset.mem_erase.mpr ⟨by
        haveI : Fact (1 < q) := ⟨by omega⟩
        exact one_ne_zero, Finset.mem_univ _⟩⟩)
      (fun h => ‖expSum q W (lam * h)‖)
  else
    (∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖expSum q W (lam * h)‖ ^ p.toReal) ^
      (1 / p.toReal)

/-- Power-mean monotonicity: for `p ∈ [2, ∞]` and `gcd(lam, q) = 1`,
`blockNorm q W lam p ≥ (q - 1)^{1/p} * ((1/(q-1)) ∑_{u ≠ 0} ‖S_q(W, u)‖^2)^{1/2}`. -/
theorem blockNorm_ge_rms (q : ℕ) [NeZero q] (hq2 : 2 ≤ q) (W : Finset (List Bool))
    (lam : ℕ) (hcop : Nat.Coprime lam q) (p : ENNReal) (hp2 : (2 : ENNReal) ≤ p) :
    blockNorm q hq2 W (lam : ZMod q) p ≥
      ((q : ℝ) - 1) ^ (p⁻¹).toReal *
        Real.sqrt (((q : ℝ) * ∑ r₀ : ZMod q, (residueCount q W r₀ : ℝ) ^ 2 - (W.card : ℝ) ^ 2) /
          ((q : ℝ) - 1)) := by
  set S0 : Finset (ZMod q) := (Finset.univ : Finset (ZMod q)).erase 0
  have hS0_card : (S0.card : ℝ) = (q : ℝ) - 1 := by
    have hcard : S0.card = q - 1 := by
      simp [S0, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod q)), ZMod.card q]
    rw [hcard, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  haveI : Fact (1 < q) := ⟨by omega⟩
  have hS0_ne : S0.Nonempty := ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩⟩
  -- Multiplication by unit `lam` permutes `S0`
  have hunit : IsUnit (lam : ZMod q) := (ZMod.isUnit_iff_coprime lam q).mpr hcop
  let mulLam : ZMod q → ZMod q := fun h => (lam : ZMod q) * h
  have hperm_maps : ∀ h ∈ S0, mulLam h ∈ S0 := by
    intro h hh
    simp only [S0, Finset.mem_erase, Finset.mem_univ, and_true] at hh ⊢
    intro hzero
    exact hh ((hunit.mul_right_eq_zero).mp hzero)
  have hperm_inj : ∀ h₁ ∈ S0, ∀ h₂ ∈ S0, mulLam h₁ = mulLam h₂ → h₁ = h₂ := by
    intro h₁ _ h₂ _ hEq
    exact hunit.mul_left_cancel hEq
  have hperm_surj : ∀ u ∈ S0, ∃ h, ∃ (_ : h ∈ S0), mulLam h = u := by
    intro u hu
    rcases hunit with ⟨uL, huL⟩
    refine ⟨uL⁻¹ * u, ?_, ?_⟩
    · simp only [S0, Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
      intro hzero
      have := congrArg (fun x => (uL : ZMod q) * x) hzero
      simp [← mul_assoc] at this
      exact hu this
    · dsimp only [mulLam]
      rw [← huL, ← mul_assoc, Units.mul_inv, one_mul]
  have hparseval_perm :
      ∑ h ∈ S0, ‖expSum q W ((lam : ZMod q) * h)‖ ^ 2 =
        (q : ℝ) * ∑ r₀ : ZMod q, (residueCount q W r₀ : ℝ) ^ 2 - (W.card : ℝ) ^ 2 := by
    rw [← parseval_identity q W]
    exact Finset.sum_bij (fun h _ => mulLam h) hperm_maps hperm_inj hperm_surj (fun _ _ => rfl)
  unfold blockNorm
  split_ifs with hp_top
  · subst hp_top
    simp only [ENNReal.inv_top, ENNReal.zero_toReal, Real.rpow_zero, one_mul]
    set M := S0.sup' hS0_ne (fun h => ‖expSum q W ((lam : ZMod q) * h)‖)
    have hM_nn : 0 ≤ M :=
      le_trans (norm_nonneg _) (Finset.le_sup' (f := fun h => ‖expSum q W ((lam : ZMod q) * h)‖)
        (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩))
    have hsum_le : ∑ h ∈ S0, ‖expSum q W ((lam : ZMod q) * h)‖ ^ 2 ≤ ((q : ℝ) - 1) * M ^ 2 := by
      calc
        ∑ h ∈ S0, ‖expSum q W ((lam : ZMod q) * h)‖ ^ 2
            ≤ ∑ _h ∈ S0, M ^ 2 := by
              refine Finset.sum_le_sum fun h hh => ?_
              have hle : ‖expSum q W ((lam : ZMod q) * h)‖ ≤ M :=
                Finset.le_sup' (f := fun h => ‖expSum q W ((lam : ZMod q) * h)‖) hh
              exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = (S0.card : ℝ) * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((q : ℝ) - 1) * M ^ 2 := by rw [hS0_card]
    rw [hparseval_perm] at hsum_le
    have hdiv_le : ((q : ℝ) * ∑ r₀ : ZMod q, (residueCount q W r₀ : ℝ) ^ 2 - (W.card : ℝ) ^ 2) /
        ((q : ℝ) - 1) ≤ M ^ 2 := by
      rw [div_le_iff₀ hqm1_pos]
      linarith
    exact le_trans (Real.sqrt_le_sqrt hdiv_le) (by rw [Real.sqrt_sq hM_nn])
  · -- Finite `2 ≤ p < ⊤`: apply power-mean inequality via `Real.rpow_le_rpow` + Hölder
    have hpR_ge2 : (2 : ℝ) ≤ p.toReal := by
      have := ENNReal.toReal_mono hp_top hp2
      simpa using this
    have hpR_pos : 0 < p.toReal := by linarith
    have hinv_eq : (p⁻¹).toReal = 1 / p.toReal := by
      rw [ENNReal.toReal_inv, one_div]
    rw [hinv_eq]
    -- Use `Real.rpow_arith_mean_le_arith_mean_rpow` with exponent `p.toReal / 2 ≥ 1`
    have havg :
        ((∑ h ∈ S0, (1 / ((q : ℝ) - 1)) * ‖expSum q W ((lam : ZMod q) * h)‖ ^ 2) ^ (p.toReal / 2)) ≤
          ∑ h ∈ S0, (1 / ((q : ℝ) - 1)) * (‖expSum q W ((lam : ZMod q) * h)‖ ^ 2) ^ (p.toReal / 2) := by
      refine Real.rpow_arith_mean_le_arith_mean_rpow S0
        (fun _ => 1 / ((q : ℝ) - 1))
        (fun h => ‖expSum q W ((lam : ZMod q) * h)‖ ^ 2)
        (fun _ _ => by positivity)
        ?_
        (fun _ _ => by positivity)
        (by linarith)
      rw [Finset.sum_const, nsmul_eq_mul, hS0_card]
      field_simp [hqm1_pos.ne']
    have hlhs_simp :
        ∑ h ∈ S0, (1 / ((q : ℝ) - 1)) * ‖expSum q W ((lam : ZMod q) * h)‖ ^ 2 =
          ((q : ℝ) * ∑ r₀ : ZMod q, (residueCount q W r₀ : ℝ) ^ 2 - (W.card : ℝ) ^ 2) /
            ((q : ℝ) - 1) := by
      rw [← Finset.mul_sum, hparseval_perm]
      ring
    have hrhs_simp :
        ∑ h ∈ S0, (1 / ((q : ℝ) - 1)) * (‖expSum q W ((lam : ZMod q) * h)‖ ^ 2) ^ (p.toReal / 2) =
          (1 / ((q : ℝ) - 1)) * ∑ h ∈ S0, ‖expSum q W ((lam : ZMod q) * h)‖ ^ p.toReal := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      norm_num
      ring
    rw [hlhs_simp, hrhs_simp] at havg
    have hnn_rms : 0 ≤ ((q : ℝ) * ∑ r₀ : ZMod q, (residueCount q W r₀ : ℝ) ^ 2 - (W.card : ℝ) ^ 2) /
        ((q : ℝ) - 1) := by
      rw [← hlhs_simp]
      exact Finset.sum_nonneg fun _ _ => by positivity
    -- Raise both sides of `havg` to `1 / p.toReal`
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn_rms _) havg (by positivity : (0 : ℝ) ≤ 1 / p.toReal)
    rw [← Real.rpow_mul hnn_rms,
        show (p.toReal / 2) * (1 / p.toReal) = (1 / 2 : ℝ) by field_simp [hpR_pos.ne']; ring,
        ← Real.sqrt_eq_rpow] at hrpow
    have hsum_nn : 0 ≤ ∑ h ∈ S0, ‖expSum q W ((lam : ZMod q) * h)‖ ^ p.toReal :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.mul_rpow (by positivity) hsum_nn,
        one_div, Real.inv_rpow hqm1_pos.le] at hrpow
    have hpow_pos : 0 < ((q : ℝ) - 1) ^ (1 / p.toReal) := Real.rpow_pos_of_pos hqm1_pos _
    have hmul := mul_le_mul_of_nonneg_left hrpow hpow_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul] at hmul
    exact hmul

/-- Theorem 1.5(ii): Multi-block Hölder–Parseval floor (eq. (1.11)), sparse-block `Ω(√A_r)` floor,
and large-block centered-variance criterion. -/
theorem theorem_1_5_multiblock {k : ℕ} (q : ℕ) [NeZero q] (hq2 : 2 ≤ q)
    (W_blk : Fin k → Finset (List Bool))
    (lam_blk : Fin k → ℕ) (hcop : ∀ j, Nat.Coprime (lam_blk j) q)
    (p : Fin k → ENNReal) (hp2 : ∀ j, (2 : ENNReal) ≤ p j)
    (hsum_inv : ∑ j : Fin k, (p j)⁻¹ = 1) :
    let H_q : ℝ := (1 / (q : ℝ)) * ∏ j : Fin k, blockNorm q hq2 (W_blk j) (lam_blk j : ZMod q) (p j)
    H_q ≥ (((q : ℝ) - 1) / (q : ℝ)) *
      ∏ j : Fin k, Real.sqrt (((q : ℝ) * ∑ r₀ : ZMod q, (residueCount q (W_blk j) r₀ : ℝ) ^ 2 -
        ((W_blk j).card : ℝ) ^ 2) / ((q : ℝ) - 1)) := by
  intro H_q
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsum_real : ∑ j : Fin k, ((p j)⁻¹).toReal = 1 := by
    have hfin : ∀ j : Fin k, (p j)⁻¹ ≠ ⊤ := by
      intro j
      have hne0 : p j ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hp2 j))
      exact ENNReal.inv_ne_top.mpr hne0
    rw [← ENNReal.toReal_sum (fun j _ => hfin j), hsum_inv, ENNReal.one_toReal]
  have hprod_le :
      ∏ j : Fin k, (((q : ℝ) - 1) ^ ((p j)⁻¹).toReal *
        Real.sqrt (((q : ℝ) * ∑ r₀ : ZMod q, (residueCount q (W_blk j) r₀ : ℝ) ^ 2 -
          ((W_blk j).card : ℝ) ^ 2) / ((q : ℝ) - 1))) ≤
      ∏ j : Fin k, blockNorm q hq2 (W_blk j) (lam_blk j : ZMod q) (p j) := by
    refine Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)
    exact blockNorm_ge_rms q hq2 (W_blk j) (lam_blk j) (hcop j) (p j) (hp2 j)
  rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hqm1_pos, hsum_real, Real.rpow_one] at hprod_le
  dsimp only [H_q]
  have hdiv := mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  calc
    (1 / (q : ℝ)) * ∏ j : Fin k, blockNorm q hq2 (W_blk j) (lam_blk j : ZMod q) (p j)
        ≥ (1 / (q : ℝ)) * (((q : ℝ) - 1) *
            ∏ j : Fin k, Real.sqrt (((q : ℝ) * ∑ r₀ : ZMod q, (residueCount q (W_blk j) r₀ : ℝ) ^ 2 -
              ((W_blk j).card : ℝ) ^ 2) / ((q : ℝ) - 1))) := hdiv
    _ = (((q : ℝ) - 1) / (q : ℝ)) *
          ∏ j : Fin k, Real.sqrt (((q : ℝ) * ∑ r₀ : ZMod q, (residueCount q (W_blk j) r₀ : ℝ) ^ 2 -
            ((W_blk j).card : ℝ) ^ 2) / ((q : ℝ) - 1)) := by ring

/-- Sparse-block specialization of Theorem 1.5(ii): when every block satisfies `A_j ≤ γ q`
(`0 < γ < 1`), `H_q ≥ ((q - 1) / q) * (1 - γ)^{k/2} * √(∏ A_j)`. -/
theorem theorem_1_5_multiblock_sparse {k : ℕ} (q : ℕ) [NeZero q] (hq2 : 2 ≤ q)
    (W_blk : Fin k → Finset (List Bool))
    (lam_blk : Fin k → ℕ) (hcop : ∀ j, Nat.Coprime (lam_blk j) q)
    (p : Fin k → ENNReal) (hp2 : ∀ j, (2 : ENNReal) ≤ p j)
    (hsum_inv : ∑ j : Fin k, (p j)⁻¹ = 1)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsparse : ∀ j : Fin k, ((W_blk j).card : ℝ) ≤ γ * (q : ℝ)) :
    (1 / (q : ℝ)) * ∏ j : Fin k, blockNorm q hq2 (W_blk j) (lam_blk j : ZMod q) (p j) ≥
      (((q : ℝ) - 1) / (q : ℝ)) * (1 - γ) ^ ((k : ℝ) / 2) *
        Real.sqrt (∏ j : Fin k, ((W_blk j).card : ℝ)) := by
  have hmain := theorem_1_5_multiblock q hq2 W_blk lam_blk hcop p hp2 hsum_inv
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
  have heach : ∀ j : Fin k,
      Real.sqrt (1 - γ) * Real.sqrt ((W_blk j).card : ℝ) ≤
        Real.sqrt (((q : ℝ) * ∑ r₀ : ZMod q, (residueCount q (W_blk j) r₀ : ℝ) ^ 2 -
          ((W_blk j).card : ℝ) ^ 2) / ((q : ℝ) - 1)) := by
    intro j
    rw [← Real.sqrt_mul h1mγ.le]
    apply Real.sqrt_le_sqrt
    have hdisc := sum_residueCount_sq_ge_card q (W_blk j)
    have hAj_nn : (0 : ℝ) ≤ ((W_blk j).card : ℝ) := Nat.cast_nonneg _
    have hsp := hsparse j
    rw [le_div_iff₀ hqm1_pos]
    nlinarith
  have hprod :
      (∏ _j : Fin k, Real.sqrt (1 - γ)) * (∏ j : Fin k, Real.sqrt ((W_blk j).card : ℝ)) ≤
      ∏ j : Fin k, Real.sqrt (((q : ℝ) * ∑ r₀ : ZMod q, (residueCount q (W_blk j) r₀ : ℝ) ^ 2 -
        ((W_blk j).card : ℝ) ^ 2) / ((q : ℝ) - 1)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => heach j)
  have hpow : ∏ _j : Fin k, Real.sqrt (1 - γ) = (1 - γ) ^ ((k : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_mul h1mγ.le]
    congr 1
    ring
  have hsqrt_prod : ∏ j : Fin k, Real.sqrt ((W_blk j).card : ℝ) =
      Real.sqrt (∏ j : Fin k, ((W_blk j).card : ℝ)) := by
    have hgen : ∀ s : Finset (Fin k), ∏ j ∈ s, Real.sqrt ((W_blk j).card : ℝ) =
        Real.sqrt (∏ j ∈ s, ((W_blk j).card : ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
            Real.sqrt_mul (Nat.cast_nonneg _)]
    exact hgen Finset.univ
  rw [hpow, hsqrt_prod] at hprod
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hfac_nn : 0 ≤ ((q : ℝ) - 1) / (q : ℝ) := by positivity
  calc
    (1 / (q : ℝ)) * ∏ j : Fin k, blockNorm q hq2 (W_blk j) (lam_blk j : ZMod q) (p j)
        ≥ (((q : ℝ) - 1) / (q : ℝ)) *
            ∏ j : Fin k, Real.sqrt (((q : ℝ) * ∑ r₀ : ZMod q, (residueCount q (W_blk j) r₀ : ℝ) ^ 2 -
              ((W_blk j).card : ℝ) ^ 2) / ((q : ℝ) - 1)) := hmain
    _ ≥ (((q : ℝ) - 1) / (q : ℝ)) *
          ((1 - γ) ^ ((k : ℝ) / 2) * Real.sqrt (∏ j : Fin k, ((W_blk j).card : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod hfac_nn
    _ = (((q : ℝ) - 1) / (q : ℝ)) * (1 - γ) ^ ((k : ℝ) / 2) *
          Real.sqrt (∏ j : Fin k, ((W_blk j).card : ℝ)) := by ring

/-- Large-block centered-variance vanishing criterion of Theorem 1.5(ii):
`∑_{u ≠ 0} ‖S_q(W, u)‖^2 = 0` iff `N_q(r₀) = |W|/q` for all `r₀` (forcing `N_q(0) ≥ 1` when `|W| > q/2`). -/
theorem theorem_1_5_large_block_vanish (q : ℕ) [NeZero q] (W : Finset (List Bool))
    (hbig : (q : ℝ) / 2 < (W.card : ℝ)) :
    (∀ r₀ : ZMod q,
      (q : ℝ) * ((residueCount q W r₀ : ℝ) - (W.card : ℝ) / (q : ℝ)) ^ 2 ≤
        ∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖expSum q W h‖ ^ 2) ∧
    (∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖expSum q W h‖ ^ 2 = 0 →
      (∀ r₀ : ZMod q, (residueCount q W r₀ : ℝ) = (W.card : ℝ) / (q : ℝ)) ∧
      1 ≤ residueCount q W 0) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  constructor
  · intro r₀
    rw [parseval_centered q W]
    refine mul_le_mul_of_nonneg_left ?_ hqpos.le
    exact Finset.single_le_sum
      (f := fun x : ZMod q => ((residueCount q W x : ℝ) - (W.card : ℝ) / (q : ℝ)) ^ 2)
      (fun x _ => sq_nonneg _) (Finset.mem_univ r₀)
  · intro hzero
    rw [parseval_centered q W] at hzero
    have hsum0 : ∑ r₀ : ZMod q, ((residueCount q W r₀ : ℝ) - (W.card : ℝ) / (q : ℝ)) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hqpos.ne'
    have hall : ∀ r₀ : ZMod q, (residueCount q W r₀ : ℝ) = (W.card : ℝ) / (q : ℝ) := by
      intro r₀
      have hsq0 : ((residueCount q W r₀ : ℝ) - (W.card : ℝ) / (q : ℝ)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)).mp hsum0 r₀ (Finset.mem_univ r₀)
      linarith [sq_eq_zero_iff.mp hsq0]
    refine ⟨hall, ?_⟩
    have h0 := hall 0
    have hgt : (1 / 2 : ℝ) < (residueCount q W 0 : ℝ) := by
      rw [h0, div_lt_div_iff₀ (by norm_num) hqpos]
      linarith
    have hgt0 : 0 < residueCount q W 0 := by
      by_contra hle
      have hEq0 : residueCount q W 0 = 0 := by omega
      rw [hEq0, Nat.cast_zero] at hgt
      linarith
    omega

/-- Theorem 1.5(iii): Exact CRT decoupling modulo any `q ∣ (2^N - 3^r)`. -/
theorem theorem_1_5_crt_decoupling (N r q : ℕ) (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N)
    (hq_dvd : (q : ℤ) ∣ ((2 : ℤ) ^ N - (3 : ℤ) ^ r))
    (u : ℤ) (hw : oddCount (parityWord 1 N u) = r) :
    (q : ℤ) ∣ (carrySum (parityWord 1 N u) : ℤ) ↔ T_d_iter 1 N u ≡ u [ZMOD (q : ℤ)] := by
  have haff := affine_orbit_exact 1 (by decide) u N
  rw [hw, one_mul] at haff
  have hcong_eq : (carrySum (parityWord 1 N u) : ℤ) =
      (2 : ℤ) ^ N * (T_d_iter 1 N u - u) + ((2 : ℤ) ^ N - (3 : ℤ) ^ r) * u := by
    linarith
  have hq_odd : q % 2 = 1 ∨ q = 0 := by
    by_cases hq0 : q = 0
    · right; exact hq0
    · left
      by_contra heven
      have h2q : (2 : ℤ) ∣ (q : ℤ) := by omega
      have h2D : (2 : ℤ) ∣ ((2 : ℤ) ^ N - (3 : ℤ) ^ r) := dvd_trans h2q hq_dvd
      have hN1 : 1 ≤ N := by
        by_contra hN0
        have : N = 0 := by omega
        subst this
        have : (1 : ℤ) ≤ (3 : ℤ) ^ r := one_le_pow₀ (by norm_num)
        linarith
      have h2pow : (2 : ℤ) ∣ (2 : ℤ) ^ N := dvd_pow_self 2 (by omega)
      have h2_3 : (2 : ℤ) ∣ (3 : ℤ) ^ r := by
        have := dvd_sub h2pow h2D
        simpa using this
      have hnat : 2 ∣ 3 ^ r := by exact_mod_cast h2_3
      have hcop : Nat.Coprime 2 (3 ^ r) := (by decide : Nat.Coprime 2 3).pow_right r
      have := Nat.dvd_gcd (dvd_refl 2) hnat
      rw [hcop.gcd_eq_one] at this
      omega
  have hcop2 : IsCoprime ((q : ℤ)) ((2 : ℤ) ^ N) := by
    rcases hq_odd with hodd | rfl
    · have hcn : Nat.Coprime q (2 ^ N) :=
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)).pow_right N
      exact_mod_cast hcn.isCoprime
    · -- q = 0 contradicts 0 ∣ D with D > 0
      exfalso
      have : (2 : ℤ) ^ N - (3 : ℤ) ^ r = 0 := zero_dvd_iff.mp (by simpa using hq_dvd)
      linarith
  rw [Int.modEq_iff_dvd, dvd_sub_comm]
  have hdvd_term : (q : ℤ) ∣ ((2 : ℤ) ^ N - (3 : ℤ) ^ r) * u := dvd_mul_of_dvd_left hq_dvd u
  rw [hcong_eq, dvd_add_left hdvd_term]
  exact ⟨fun h => hcop2.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩

/-! ### Fourier Inversion and Multi-Block Product Character Decomposition (Prop. 1.4(ii) Bridge) -/

/-- Exact Fourier inversion for `N_q(W, 0)`:
`N_q(W, 0) = |W| / q + (1 / q) * ∑_{h ≠ 0} S_q(W, h)`. -/
theorem residueCount_zero_eq_expSum (q : ℕ) [NeZero q] (W : Finset (List Bool)) :
    (residueCount q W 0 : ℂ) =
      (W.card : ℂ) / (q : ℂ) +
        (1 / (q : ℂ)) * ∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0, expSum q W h := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hsum : ∑ h : ZMod q, expSum q W h = (q : ℂ) * (residueCount q W 0 : ℂ) := by
    unfold expSum
    rw [Finset.sum_comm]
    simp_rw [sum_addChar_zmod]
    have hiff : ∀ w : List Bool, (((carrySum w : ℤ) : ZMod q) = 0) ↔ ((carrySum w : ZMod q) = 0) := by
      intro w; norm_cast
    simp_rw [hiff]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have hsplit : ∑ h : ZMod q, expSum q W h =
      expSum q W 0 + ∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0, expSum q W h := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  rw [expSum_zero] at hsplit
  have hlin : (q : ℂ) * (residueCount q W 0 : ℂ) =
      (W.card : ℂ) + ∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0, expSum q W h :=
    hsum.symm.trans hsplit
  rw [one_div, mul_comm, ← div_eq_mul_inv, ← add_div, eq_div_iff hq0, mul_comm]
  exact hlin

/-- Block scaling multiplier `λ_j = 3^{∑_{i > j} r_i} * 2^{∑_{i < j} N_i}` in `k`-block carry factorization. -/
def blockLambda {k : ℕ} (N_blk r_blk : Fin k → ℕ) (j : Fin k) : ℕ :=
  3 ^ (∑ i ∈ Finset.univ.filter (fun i : Fin k => j < i), r_blk i) *
  2 ^ (∑ i ∈ Finset.univ.filter (fun i : Fin k => i < j), N_blk i)

/-- Concatenated `k`-block product ensemble `W_{N,r} = ∏_{j=0}^{k-1} W_{N_j, r_j}`. -/
noncomputable def prodWords {k : ℕ} (N_blk r_blk : Fin k → ℕ) : Finset (List Bool) :=
  (Fintype.piFinset fun j : Fin k => Wnr (N_blk j) (r_blk j)).image
    (fun f => (List.ofFn f).flatten)

private theorem oddCount_flatten (L : List (List Bool)) :
    oddCount L.flatten = (L.map oddCount).sum := by
  induction L with
  | nil => simp [oddCount_nil]
  | cons w ws ih => simp [oddCount_append, ih]

private theorem flatten_inj_of_map_length_eq :
    ∀ (L₁ L₂ : List (List Bool)),
      L₁.map List.length = L₂.map List.length →
      L₁.flatten = L₂.flatten → L₁ = L₂
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hflat => by
    simp only [List.map_cons, List.cons.injEq, List.flatten_cons] at hlen hflat
    have hab : a = b ∧ as.flatten = bs.flatten := List.append_inj hflat hlen.1
    rw [hab.1, flatten_inj_of_map_length_eq as bs hlen.2 hab.2]

private theorem ofFn_flatten_injOn {k : ℕ} (N_blk r_blk : Fin k → ℕ) :
    Set.InjOn (fun f : Fin k → List Bool => (List.ofFn f).flatten)
      ((Fintype.piFinset fun j : Fin k => Wnr (N_blk j) (r_blk j)) : Set (Fin k → List Bool)) := by
  intro f₁ hf₁ f₂ hf₂ hEq
  have hlen : (List.ofFn f₁).map List.length = (List.ofFn f₂).map List.length := by
    rw [List.map_ofFn, List.map_ofFn]
    congr 1; funext j
    have h1 := (mem_allWords_iff (N_blk j) (f₁ j)).mp
      (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hf₁) j)).1
    have h2 := (mem_allWords_iff (N_blk j) (f₂ j)).mp
      (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hf₂) j)).1
    exact h1.trans h2.symm
  have hof := flatten_inj_of_map_length_eq (List.ofFn f₁) (List.ofFn f₂) hlen hEq
  exact List.ofFn_injective hof

/-- Exact inclusion `∏_j W_{N_j, r_j} ⊆ W_{∑ N_j, ∑ r_j}` and cardinality `∏_j choose N_j r_j`. -/
theorem prodWords_subset_and_card {k : ℕ} (N_blk r_blk : Fin k → ℕ) :
    prodWords N_blk r_blk ⊆ Wnr (∑ j : Fin k, N_blk j) (∑ j : Fin k, r_blk j) ∧
    (prodWords N_blk r_blk).card = ∏ j : Fin k, Nat.choose (N_blk j) (r_blk j) := by
  constructor
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨f, hf, rfl⟩
    simp only [Wnr, Finset.mem_filter, mem_allWords_iff]
    have hf_len : ∀ j, (f j).length = N_blk j := fun j =>
      (mem_allWords_iff (N_blk j) (f j)).mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hf) j)).1
    have hf_odd : ∀ j, oddCount (f j) = r_blk j := fun j =>
      (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hf) j)).2
    constructor
    · rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
      exact Finset.sum_congr rfl fun j _ => hf_len j
    · rw [oddCount_flatten, List.map_ofFn, List.sum_ofFn]
      exact Finset.sum_congr rfl fun j _ => hf_odd j
  · unfold prodWords
    rw [Finset.card_image_of_injOn (ofFn_flatten_injOn N_blk r_blk), Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun j _ => card_Wnr (N_blk j) (r_blk j)

/-- Exact `k`-block carry sum identity for `f ∈ ∏_j W_{N_j, r_j}`:
`C((List.ofFn f).flatten) = ∑ j, blockLambda N_blk r_blk j * C(f j)`. -/
theorem carrySum_ofFn_flatten {k : ℕ} (N_blk r_blk : Fin k → ℕ) (f : Fin k → List Bool)
    (hlen : ∀ j, (f j).length = N_blk j) (hodd : ∀ j, oddCount (f j) = r_blk j) :
    carrySum (List.ofFn f).flatten = ∑ j : Fin k, blockLambda N_blk r_blk j * carrySum (f j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, carrySum_append, Fin.sum_univ_succ]
    have hrest_odd : oddCount (List.ofFn fun i : Fin k => f i.succ).flatten =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => (0 : Fin (k + 1)) < i), r_blk i := by
      rw [oddCount_flatten, List.map_ofFn, List.sum_ofFn]
      have h1 : (∑ j : Fin k, (oddCount ∘ fun i : Fin k => f i.succ) j) =
          ∑ j : Fin k, r_blk j.succ :=
        Finset.sum_congr rfl fun j _ => hodd j.succ
      rw [h1]
      refine Finset.sum_bij (fun j _ => j.succ)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos j⟩)
        (fun _ _ _ _ h => Fin.succ_injective _ h)
        (fun i hi => by
          have hpos : (0 : Fin (k + 1)) < i := (Finset.mem_filter.mp hi).2
          refine ⟨i.pred (Fin.pos_iff_ne_zero.mp hpos), Finset.mem_univ _, Fin.succ_pred _ _⟩)
        (fun _ _ => rfl)
    have hzero_lt : (Finset.univ.filter (fun i : Fin (k + 1) => i < (0 : Fin (k + 1)))) = ∅ := by
      ext i; simp
    have hlam0 : blockLambda N_blk r_blk 0 =
        3 ^ oddCount (List.ofFn fun i : Fin k => f i.succ).flatten := by
      unfold blockLambda
      rw [hrest_odd, hzero_lt, Finset.sum_empty, pow_zero, mul_one]
    rw [← hlam0, hlen 0, ih (N_blk ∘ Fin.succ) (r_blk ∘ Fin.succ) (fun i => f i.succ)
        (fun j => hlen j.succ) (fun j => hodd j.succ), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    congr 1
    unfold blockLambda
    have hgt : ∑ i ∈ Finset.univ.filter (fun i : Fin k => j < i), r_blk i.succ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j.succ < i), r_blk i := by
      refine Finset.sum_bij (fun i _ => i.succ)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => Fin.succ_injective _ h)
        (fun i hi => by
          have hlt : j.succ < i := (Finset.mem_filter.mp hi).2
          have hne : i ≠ 0 := Fin.pos_iff_ne_zero.mp (lt_trans (Fin.succ_pos j) hlt)
          refine ⟨i.pred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.succ_pred _ _⟩
          rwa [← Fin.succ_lt_succ_iff, Fin.succ_pred])
        (fun _ _ => rfl)
    have hlt_split :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j.succ), N_blk i =
          N_blk 0 + ∑ i ∈ Finset.univ.filter (fun i : Fin k => i < j), N_blk i.succ := by
      have h0mem : (0 : Fin (k + 1)) ∈ Finset.univ.filter (fun i : Fin (k + 1) => i < j.succ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos j⟩
      rw [← Finset.add_sum_erase _ _ h0mem]
      congr 1
      refine Finset.sum_bij (fun i hi => i.pred (Finset.mem_erase.mp hi).1)
        (fun i hi => by
          have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rwa [← Fin.succ_lt_succ_iff, Fin.succ_pred])
        (fun i₁ hi₁ i₂ hi₂ hEq => by
          have := congrArg Fin.succ hEq
          rwa [Fin.succ_pred, Fin.succ_pred] at this)
        (fun i hi => ⟨i.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hi).2⟩⟩, Fin.pred_succ i⟩)
        (fun i hi => by simp [Fin.succ_pred])
    dsimp only [Function.comp_apply]
    rw [hgt, hlt_split, pow_add]
    ring

private theorem addChar_finset_sum {ι : Type*} (q : ℕ) (s : Finset ι) (a : ι → ℤ) :
    addChar q (∑ i ∈ s, a i) = ∏ i ∈ s, addChar q (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [addChar_zmod_zero]
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, addChar_add, ih]

/-- Exact `k`-block product character decomposition:
`S_q(∏_j W_{N_j, r_j}, h) = ∏_j S_q(W_{N_j, r_j}, λ_j h)`. -/
theorem expSum_prodWords {k : ℕ} (q : ℕ) [NeZero q]
    (N_blk r_blk : Fin k → ℕ) (h : ZMod q) :
    expSum q (prodWords N_blk r_blk) h =
      ∏ j : Fin k, expSum q (Wnr (N_blk j) (r_blk j)) ((blockLambda N_blk r_blk j : ZMod q) * h) := by
  unfold expSum prodWords
  rw [Finset.sum_image (ofFn_flatten_injOn N_blk r_blk)]
  have hterm : ∀ f ∈ (Fintype.piFinset fun j : Fin k => Wnr (N_blk j) (r_blk j)),
      addChar q ((h.val : ℤ) * (carrySum (List.ofFn f).flatten : ℤ)) =
        ∏ j : Fin k, addChar q
          (((((blockLambda N_blk r_blk j : ZMod q) * h).val : ℤ)) * (carrySum (f j) : ℤ)) := by
    intro f hf
    have hf_len : ∀ j, (f j).length = N_blk j := fun j =>
      (mem_allWords_iff (N_blk j) (f j)).mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hf) j)).1
    have hf_odd : ∀ j, oddCount (f j) = r_blk j := fun j =>
      (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hf) j)).2
    rw [carrySum_ofFn_flatten N_blk r_blk f hf_len hf_odd, Nat.cast_sum, Finset.mul_sum,
        addChar_finset_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    apply addChar_eq_of_modEq q (NeZero.ne q)
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  rw [Finset.sum_congr rfl hterm]
  exact (Finset.prod_univ_sum (fun j => Wnr (N_blk j) (r_blk j)) (fun j w =>
    addChar q (((((blockLambda N_blk r_blk j : ZMod q) * h).val : ℤ)) * (carrySum w : ℤ)))).symm

/-- For every divisor `q ∣ (2^N - 3^r)` with `1 ≤ r`, `1 ≤ N`, `3^r < 2^N`, every block multiplier
`blockLambda N_blk r_blk j` is coprime to `q`. -/
theorem coprime_blockLambda_of_dvd_D {k : ℕ} (N r q : ℕ) (hr : 1 ≤ r) (hN : 1 ≤ N)
    (hD : (3 : ℤ) ^ r < (2 : ℤ) ^ N) (hq_dvd : (q : ℤ) ∣ ((2 : ℤ) ^ N - (3 : ℤ) ^ r))
    (N_blk r_blk : Fin k → ℕ) (j : Fin k) :
    Nat.Coprime (blockLambda N_blk r_blk j) q := by
  have hD_pos : (0 : ℤ) < (2 : ℤ) ^ N - (3 : ℤ) ^ r := sub_pos.mpr hD
  have hq_ne0 : q ≠ 0 := by
    rintro rfl
    have := zero_dvd_iff.mp (by simpa using hq_dvd)
    linarith
  have hcop2 : Nat.Coprime 2 q := by
    rw [Nat.coprime_two_left, Nat.odd_iff]
    by_contra heven
    have h2q : (2 : ℤ) ∣ (q : ℤ) := by omega
    have h2D : (2 : ℤ) ∣ ((2 : ℤ) ^ N - (3 : ℤ) ^ r) := dvd_trans h2q hq_dvd
    have h2pow : (2 : ℤ) ∣ (2 : ℤ) ^ N := dvd_pow_self 2 (by omega)
    have h23 : (2 : ℤ) ∣ (3 : ℤ) ^ r := by simpa using dvd_sub h2pow h2D
    have hnat : 2 ∣ 3 ^ r := by exact_mod_cast h23
    have hcp : Nat.Coprime 2 (3 ^ r) := (by decide : Nat.Coprime 2 3).pow_right r
    have := Nat.dvd_gcd (dvd_refl 2) hnat
    rw [hcp.gcd_eq_one] at this; omega
  have hcop3 : Nat.Coprime 3 q := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3q
    have h3qZ : (3 : ℤ) ∣ (q : ℤ) := by exact_mod_cast h3q
    have h3D : (3 : ℤ) ∣ ((2 : ℤ) ^ N - (3 : ℤ) ^ r) := dvd_trans h3qZ hq_dvd
    have h3pow : (3 : ℤ) ∣ (3 : ℤ) ^ r := dvd_pow_self 3 (by omega)
    have h32 : (3 : ℤ) ∣ (2 : ℤ) ^ N := by simpa using dvd_add h3D h3pow
    have hnat : 3 ∣ 2 ^ N := by exact_mod_cast h32
    have hcp : Nat.Coprime 3 (2 ^ N) := (by decide : Nat.Coprime 3 2).pow_right N
    have := Nat.dvd_gcd (dvd_refl 3) hnat
    rw [hcp.gcd_eq_one] at this; omega
  unfold blockLambda
  exact Nat.coprime_mul_iff_left.mpr ⟨hcop3.pow_left _, hcop2.pow_left _⟩

/-- Multi-block Hölder upper bound connecting Fourier inversion to the envelope `H_q` of
`theorem_1_5_multiblock`:
`‖(1/q) ∑_{h ≠ 0} S_q(∏_j W_{N_j, r_j}, h)‖ ≤ H_q`. -/
theorem norm_nonprincipal_prodWords_le_holder {k : ℕ} (q : ℕ) [NeZero q] (hq2 : 2 ≤ q)
    (N_blk r_blk : Fin k → ℕ)
    (p : Fin k → ENNReal) (hp2 : ∀ j, (2 : ENNReal) ≤ p j)
    (hsum_inv : ∑ j : Fin k, (p j)⁻¹ = 1) :
    ‖(1 / (q : ℂ)) * ∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        expSum q (prodWords N_blk r_blk) h‖ ≤
      (1 / (q : ℝ)) *
        ∏ j : Fin k, blockNorm q hq2 (Wnr (N_blk j) (r_blk j))
          (blockLambda N_blk r_blk j : ZMod q) (p j) := by
  set S0 : Finset (ZMod q) := (Finset.univ : Finset (ZMod q)).erase 0
  haveI : Fact (1 < q) := ⟨by omega⟩
  have hS0_ne : S0.Nonempty := ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set f : Fin k → ZMod q → ℝ :=
    fun j h => ‖expSum q (Wnr (N_blk j) (r_blk j)) ((blockLambda N_blk r_blk j : ZMod q) * h)‖
  set M : Fin k → ℝ :=
    fun j => blockNorm q hq2 (Wnr (N_blk j) (r_blk j)) (blockLambda N_blk r_blk j : ZMod q) (p j)
  have hf_nn : ∀ j h, 0 ≤ f j h := fun _ _ => norm_nonneg _
  have hM_nn : ∀ j, 0 ≤ M j := by
    intro j; dsimp only [M, blockNorm]
    split_ifs with htop
    · exact le_trans (norm_nonneg _)
        (Finset.le_sup' (f := fun h => ‖expSum q (Wnr (N_blk j) (r_blk j)) ((blockLambda N_blk r_blk j : ZMod q) * h)‖)
          (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩))
    · exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have htri : ‖(1 / (q : ℂ)) * ∑ h ∈ S0, expSum q (prodWords N_blk r_blk) h‖ ≤
      (1 / (q : ℝ)) * ∑ h ∈ S0, ∏ j : Fin k, f j h := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (norm_sum_le S0 _) (Finset.sum_le_sum fun h _ => ?_)
    rw [expSum_prodWords, norm_prod]
  refine le_trans htri (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- General `k`-factor Hölder inequality `∑_{h ∈ S0} ∏_j f j h ≤ ∏_j M j`
  by_cases hzero : ∃ j : Fin k, M j = 0
  · rcases hzero with ⟨j₀, hj₀⟩
    have hf0 : ∀ h ∈ S0, f j₀ h = 0 := by
      intro h hh
      dsimp only [M, blockNorm] at hj₀
      split_ifs at hj₀ with htop
      · have hle : f j₀ h ≤ 0 := by
          rw [← hj₀]
          exact Finset.le_sup' (f := fun u => f j₀ u) hh
        linarith [hf_nn j₀ h]
      · have hp_pos : 0 < (p j₀).toReal := by
          have := ENNReal.toReal_mono htop (hp2 j₀); simp at this; linarith
        have hsum_nn : 0 ≤ ∑ u ∈ S0, (f j₀ u) ^ (p j₀).toReal :=
          Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hf_nn j₀ _) _
        have hsum0 : ∑ u ∈ S0, (f j₀ u) ^ (p j₀).toReal = 0 := by
          by_contra hne
          have hpos : 0 < ∑ u ∈ S0, (f j₀ u) ^ (p j₀).toReal := lt_of_le_of_ne hsum_nn (Ne.symm hne)
          exact (Real.rpow_pos_of_pos hpos (1 / (p j₀).toReal)).ne' hj₀
        have hterm0 : (f j₀ h) ^ (p j₀).toReal = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Real.rpow_nonneg (hf_nn j₀ _) _)).mp hsum0 h hh
        by_contra hne
        have hpos : 0 < f j₀ h := lt_of_le_of_ne (hf_nn j₀ h) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos (p j₀).toReal).ne' hterm0
    have hlhs0 : ∑ h ∈ S0, ∏ j : Fin k, f j h = 0 :=
      Finset.sum_eq_zero fun h hh => Finset.prod_eq_zero (Finset.mem_univ j₀) (hf0 h hh)
    rw [hlhs0]
    exact Finset.prod_nonneg fun j _ => hM_nn j
  · push_neg at hzero
    have hM_pos : ∀ j, 0 < M j := fun j => lt_of_le_of_ne (hM_nn j) (Ne.symm (hzero j))
    have hprod_pos : 0 < ∏ j : Fin k, M j := Finset.prod_pos fun j _ => hM_pos j
    suffices hnorm : ∑ h ∈ S0, ∏ j : Fin k, (f j h / M j) ≤ 1 by
      have hmul := mul_le_mul_of_nonneg_right hnorm hprod_pos.le
      rw [one_mul, Finset.sum_mul] at hmul
      refine le_trans (le_of_eq ?_) hmul
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => (div_mul_cancel₀ (f j h) (hM_pos j).ne').symm
    set sFin : Finset (Fin k) := Finset.univ.filter (fun j => p j ≠ ⊤)
    have hsum_w : ∑ j ∈ sFin, ((p j)⁻¹).toReal = 1 := by
      have hfin : ∀ j : Fin k, (p j)⁻¹ ≠ ⊤ := fun j =>
        ENNReal.inv_ne_top.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num) (hp2 j)))
      have hall : ∑ j : Fin k, ((p j)⁻¹).toReal = 1 := by
        rw [← ENNReal.toReal_sum (fun j _ => hfin j), hsum_inv, ENNReal.one_toReal]
      rw [← hall]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      have htop : p j = ⊤ := by
        simp only [sFin, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        exact hj
      rw [htop, ENNReal.inv_top, ENNReal.zero_toReal]
    have hpoint : ∀ h ∈ S0,
        ∏ j : Fin k, (f j h / M j) ≤
          ∑ j ∈ sFin, ((p j)⁻¹).toReal * (f j h / M j) ^ (p j).toReal := by
      intro h hh
      have hdrop : ∏ j : Fin k, (f j h / M j) ≤ ∏ j ∈ sFin, (f j h / M j) := by
        have hsplit : ∏ j : Fin k, (f j h / M j) =
            (∏ j ∈ sFin, (f j h / M j)) * (∏ j ∈ Finset.univ \ sFin, (f j h / M j)) :=
          (Finset.prod_mul_prod_compl sFin _).symm
        rw [hsplit]
        refine mul_le_of_le_one_right (Finset.prod_nonneg fun j _ => div_nonneg (hf_nn j h) (hM_pos j).le) ?_
        refine Finset.prod_le_one (fun j _ => div_nonneg (hf_nn j h) (hM_pos j).le) fun j hj => ?_
        have htop : p j = ⊤ := by
          simp only [sFin, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_not] at hj
          exact hj
        rw [div_le_one (hM_pos j)]
        dsimp only [M, blockNorm]
        rw [if_pos htop]
        exact Finset.le_sup' (f := fun u => f j u) hh
      refine le_trans hdrop ?_
      have hw_nn : ∀ j ∈ sFin, 0 ≤ ((p j)⁻¹).toReal := fun _ _ => ENNReal.toReal_nonneg
      have hz_nn : ∀ j ∈ sFin, 0 ≤ (f j h / M j) ^ (p j).toReal := fun j _ =>
        Real.rpow_nonneg (div_nonneg (hf_nn j h) (hM_pos j).le) _
      have hamgm := Real.geom_mean_le_arith_mean_weighted sFin
        (fun j => ((p j)⁻¹).toReal) (fun j => (f j h / M j) ^ (p j).toReal)
        hw_nn hsum_w hz_nn
      refine le_trans (le_of_eq ?_) hamgm
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne_top : p j ≠ ⊤ := (Finset.mem_filter.mp hj).2
      have hp_pos : 0 < (p j).toReal := by
        have := ENNReal.toReal_mono hne_top (hp2 j); simp at this; linarith
      dsimp only
      rw [← Real.rpow_mul (div_nonneg (hf_nn j h) (hM_pos j).le), ENNReal.toReal_inv,
          mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
    refine le_trans (Finset.sum_le_sum hpoint) ?_
    rw [Finset.sum_comm]
    have hcol : ∀ j ∈ sFin,
        ∑ h ∈ S0, ((p j)⁻¹).toReal * (f j h / M j) ^ (p j).toReal = ((p j)⁻¹).toReal := by
      intro j hj
      have hne_top : p j ≠ ⊤ := (Finset.mem_filter.mp hj).2
      have hp_pos : 0 < (p j).toReal := by
        have := ENNReal.toReal_mono hne_top (hp2 j); simp at this; linarith
      rw [← Finset.mul_sum]
      have hsum_eq1 : ∑ h ∈ S0, (f j h / M j) ^ (p j).toReal = 1 := by
        have hdiv : ∀ h ∈ S0, (f j h / M j) ^ (p j).toReal =
            (f j h) ^ (p j).toReal / (M j) ^ (p j).toReal := fun h _ =>
          Real.div_rpow (hf_nn j h) (hM_pos j).le _
        rw [Finset.sum_congr rfl hdiv, ← Finset.sum_div]
        have hMpow : (M j) ^ (p j).toReal = ∑ h ∈ S0, (f j h) ^ (p j).toReal := by
          dsimp only [M, blockNorm]
          rw [if_neg hne_top, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hf_nn j _) _),
              one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        rw [hMpow, div_self (Real.rpow_pos_of_pos (hM_pos j) _ |>.trans_eq hMpow).ne']
      rw [hsum_eq1, mul_one]
    rw [Finset.sum_congr rfl hcol, hsum_w]

end Paper2Formalization
