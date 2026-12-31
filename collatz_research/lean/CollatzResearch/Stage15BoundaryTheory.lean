import CollatzResearch.Core
import CollatzResearch.SRSCore
import CollatzResearch.MatrixInterpretation
import CollatzResearch.CollatzSRS
import CollatzResearch.Stage12Certificates
import CollatzResearch.Stage13Visitation
import CollatzResearch.Stage13HumanProofs
import CollatzResearch.Stage13Certificates
import CollatzResearch.Stage14RationalCycles
import CollatzResearch.Stage14LeftFiniteness
import CollatzResearch.Stage14Obstructions

/-!
# Stage 15 Track B: Boundary Theory, Shadowing, Necessary Conditions & `No-Go #11a–c` (`Stage15BoundaryTheory.lean`)

Pure-`Init` Lean `v4.14.0` formalization (zero `Mathlib`, zero `sorry`, zero `admit`,
zero custom `axiom`, zero `native_decide`, zero `decide +kernel`, zero `Lean.*`).

## Contents
1. **Finite Approximants**:
   - `approxNeg1 k` (`◁ t^k ▷`, `Val = 2^(k+1) - 1`)
   - `approxNegCycle x₀ K L` (`◁ t^K natToBinBits(2^L - |x₀|) ▷`, `Val = 2^(K+1+L) + x₀`,
     covering `-5, -7, -10` at `L = 4`)
   - `approxOneFifth K` (`◁ (f f t t)^K f t ▷`, `5 * Val = 3 * 2^(4K+3) + 1`).
2. **Shadowing Lemmas (`≥ c · k` steps before `◁`-forced divergence)**:
   - `neg1_arithmetic_shadowing`
   - `neg1_srs_shadowing_T_noB` (`k` `DT` + `k(k-1)/2` `A` = `k(k+1)/2` steps, forcing `B_rules`)
   - `neg1_srs_shadowing_TOdd8_no1` (`k - 2` `DT` + `(k-2)(k-3)/2` `A` = `(k-2)(k-1)/2` steps)
   - `negCycle_shadowing` (general `x₀ < 0` for `K + 1` steps).
3. **Necessary Conditions**:
   - `weight_growth_quadratic_of_strict_T` (`Ω(k^2)` under strict `T_rules`)
   - `weight_growth_linear_of_rel_DT` (`Ω(k)` under `DT` strict over `A`)
   - `nat_cert_growth_necessary_of_neg1` (`head! ≥ k` and `¬ ShiftInvariantBlock cert [.t]`)
   - `lmark_payment_lower_bound_of_approx` & `b_rule_payment_required_in_rel_B`
   - `sector_lambda_branching_count` & `sector_lambda_branching_requirement`.
4. **`No-Go #11a–#11c` (`[THEOREM / LEAN]`)**:
   - `nogo11a_no_arctic_full` (`T_rules`, `TOdd8_no1_rules`, `S_without_0_rules`, `CEven8_no0_rules`)
   - `nogo11b_no_1d_nat_full_T` (no 1D extended `NatRuleCert` strictly orients `T_rules`)
   - `nogo11c_no_position_periodic_b_weak` (pure `Fin p` cyclic-shift interpretations without `◁`-reset).
-/

namespace CollatzResearch

/-! ## Section 1: Finite Approximants -/

/-- Finite binary approximant to `-1` of length `k + 2`: `◁ t^k ▷`, with `Val = 2^(k+1) - 1`. -/
def approxNeg1 (k : Nat) : List Sym :=
  [.lmark] ++ List.replicate k .t ++ [.rmark]

/-- Finite two's-complement approximant to `x₀ < 0` (`|x₀| < 2^L`):
    `◁ t^K natToBinBits L (2^L - |x₀|) ▷`, with `Val = 2^(K + 1 + L) + x₀`. -/
def approxNegCycle (x0 : Int) (K L : Nat) : List Sym :=
  [.lmark] ++ List.replicate K .t ++ natToBinBits L (2 ^ L - Int.toNat (-x0)) ++ [.rmark]

/-- Finite binary approximant to `1/5`: `◁ (f f t t)^K f t ▷`,
    with `Val = (3 * 2^(4K+3) + 1) / 5`. -/
def approxOneFifth (K : Nat) : List Sym :=
  [.lmark] ++ repeatBlock [.f, .f, .t, .t] K ++ [.f, .t, .rmark]

private theorem replicate_t_no_delims (k : Nat) :
    ∀ σ ∈ List.replicate k Sym.t, σ ≠ .lmark ∧ σ ≠ .rmark := by
  intro σ hσ
  have heq : σ = .t := List.eq_of_mem_replicate hσ
  subst heq
  exact ⟨by decide, by decide⟩

theorem canonical_approxNeg1 (k : Nat) : Canonical (approxNeg1 k) := by
  refine ⟨List.replicate k .t, replicate_t_no_delims k, ?_⟩
  simp [approxNeg1]

private theorem evalFrom_replicate_t_b (K : Nat) :
    evalFrom (List.replicate K .t) 1 = 2 ^ (K + 1) - 1 := by
  induction K with
  | zero => decide
  | succ K ih =>
    have hrep : List.replicate (K + 1) Sym.t = List.replicate K Sym.t ++ [.t] := by
      clear ih
      induction K with
      | zero => rfl
      | succ m ihm =>
        change Sym.t :: List.replicate (m + 1) Sym.t = (Sym.t :: List.replicate m Sym.t) ++ [.t]
        rw [ihm]
        rfl
    rw [hrep, evalFrom_append, ih]
    simp only [evalFrom, List.foldl_cons, List.foldl_nil, evalSym]
    have hpow : 1 ≤ 2 ^ (K + 1) := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

theorem val_approxNeg1 (k : Nat) : Val (approxNeg1 k) = 2 ^ (k + 1) - 1 := by
  simp only [approxNeg1, Val, List.append_assoc, evalFrom_append]
  have h1 : evalFrom [.lmark] 1 = 1 := rfl
  rw [h1, evalFrom_replicate_t_b k]
  rfl

theorem canonical_val_approxNegCycle {x0 : Int} {K L : Nat}
    (hx0 : x0 < 0) (hL : Int.toNat (-x0) < 2 ^ L) :
    Canonical (approxNegCycle x0 K L) ∧
    ((Val (approxNegCycle x0 K L) : Nat) : Int) = ((2 ^ (K + 1 + L) : Nat) : Int) + x0 := by
  simpa [approxNegCycle] using val_negPrefix (x0 := x0) (K := K) (L := L) hx0 hL

theorem approxNeg5_eq (K : Nat) :
    approxNegCycle (-5) K 4 = [.lmark] ++ List.replicate K .t ++ [.t, .f, .t, .t, .rmark] := by
  simp [approxNegCycle, natToBinBits]

theorem approxNeg7_eq (K : Nat) :
    approxNegCycle (-7) K 4 = [.lmark] ++ List.replicate K .t ++ [.t, .f, .f, .t, .rmark] := by
  simp [approxNegCycle, natToBinBits]

theorem approxNeg10_eq (K : Nat) :
    approxNegCycle (-10) K 4 = [.lmark] ++ List.replicate K .t ++ [.f, .t, .t, .f, .rmark] := by
  simp [approxNegCycle, natToBinBits]

theorem val_approxNeg5 (K : Nat) :
    ((Val (approxNegCycle (-5) K 4) : Nat) : Int) = ((2 ^ (K + 5) : Nat) : Int) - 5 := by
  have h := (canonical_val_approxNegCycle (x0 := -5) (K := K) (L := 4) (by decide) (by decide)).2
  simpa using h

theorem val_approxNeg7 (K : Nat) :
    ((Val (approxNegCycle (-7) K 4) : Nat) : Int) = ((2 ^ (K + 5) : Nat) : Int) - 7 := by
  have h := (canonical_val_approxNegCycle (x0 := -7) (K := K) (L := 4) (by decide) (by decide)).2
  simpa using h

theorem val_approxNeg10 (K : Nat) :
    ((Val (approxNegCycle (-10) K 4) : Nat) : Int) = ((2 ^ (K + 5) : Nat) : Int) - 10 := by
  have h := (canonical_val_approxNegCycle (x0 := -10) (K := K) (L := 4) (by decide) (by decide)).2
  simpa using h

private theorem repeatBlock_oneFifth_no_delims (K : Nat) :
    ∀ σ ∈ repeatBlock ([Sym.f, Sym.f, Sym.t, Sym.t] : List Sym) K, σ ≠ .lmark ∧ σ ≠ .rmark := by
  induction K with
  | zero => intro σ h; cases h
  | succ K ih =>
    intro σ h
    simp only [repeatBlock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h1 | h'
    · rcases h1 with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · exact ih σ h'

theorem canonical_approxOneFifth (K : Nat) : Canonical (approxOneFifth K) := by
  refine ⟨repeatBlock [.f, .f, .t, .t] K ++ [.f, .t], ?_, ?_⟩
  · intro σ hσ
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with h1 | (rfl | rfl)
    · exact repeatBlock_oneFifth_no_delims K σ h1
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  · simp [approxOneFifth, List.append_assoc]

theorem val_approxOneFifth_mul_five (K : Nat) :
    5 * Val (approxOneFifth K) = 3 * 2 ^ (4 * K + 3) + 1 := by
  have hblk : ∀ K : Nat, 5 * evalFrom (repeatBlock [.f, .f, .t, .t] K) 1 = 3 * 2 ^ (4 * K + 1) - 1 := by
    intro K
    induction K with
    | zero => decide
    | succ K ih =>
      rw [repeatBlock_succ_right, evalFrom_append]
      have hstep : evalFrom [.f, .f, .t, .t] (evalFrom (repeatBlock [.f, .f, .t, .t] K) 1) =
          16 * evalFrom (repeatBlock [.f, .f, .t, .t] K) 1 + 3 := by
        simp [evalFrom, evalSym]
        omega
      rw [hstep]
      have hpow : 2 ^ (4 * (K + 1) + 1) = 16 * 2 ^ (4 * K + 1) := by
        have heq : 4 * (K + 1) + 1 = 4 + (4 * K + 1) := by omega
        have h24 : (2 : Nat) ^ 4 = 16 := rfl
        rw [heq, Nat.pow_add, h24]
      have hpos : 1 ≤ 3 * 2 ^ (4 * K + 1) := by
        have := Nat.pow_pos (by decide : 0 < 2) (n := 4 * K + 1)
        omega
      rw [hpow]
      omega
  have hval : Val (approxOneFifth K) = 4 * evalFrom (repeatBlock [.f, .f, .t, .t] K) 1 + 1 := by
    simp only [approxOneFifth, Val, List.append_assoc, evalFrom_append]
    have h1 : evalFrom [.lmark] 1 = 1 := rfl
    rw [h1]
    simp [evalFrom, evalSym]
    omega
  rw [hval]
  have hpow3 : 2 ^ (4 * K + 3) = 4 * 2 ^ (4 * K + 1) := by
    have heq : 4 * K + 3 = 2 + (4 * K + 1) := by omega
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [heq, Nat.pow_add, h22]
  have hk := hblk K
  have hpos : 1 ≤ 3 * 2 ^ (4 * K + 1) := by
    have := Nat.pow_pos (by decide : 0 < 2) (n := 4 * K + 1)
    omega
  rw [hpow3]
  omega

theorem val_approxOneFifth (K : Nat) :
    Val (approxOneFifth K) = (3 * 2 ^ (4 * K + 3) + 1) / 5 := by
  have h := val_approxOneFifth_mul_five K
  omega

/-! ## Section 2: Shadowing Lemmas (`≥ c · k` steps) -/

/-- **Arithmetic shadowing of `-1`**:
    `approxNeg1 k` (`Val = 2^(k+1) - 1`) shadows `-1` for `k + 1` steps (`m ≤ k` odd,
    `iterT m = 2^(k+1-m) * 3^m - 1`), exiting at `m = k + 1` to `3^(k+1) - 1` (even). -/
theorem neg1_arithmetic_shadowing (k m : Nat) (hm : m ≤ k + 1) :
    iterT m (Val (approxNeg1 k)) = 2 ^ (k + 1 - m) * 3 ^ m - 1 ∧
    (m ≤ k → iterT m (Val (approxNeg1 k)) % 2 = 1) ∧
    (m = k + 1 → iterT m (Val (approxNeg1 k)) = 3 ^ (k + 1) - 1 ∧
      iterT m (Val (approxNeg1 k)) % 2 = 0) := by
  have hpow3_odd : ∀ s : Nat, 3 ^ s % 2 = 1 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have hexact : ∀ t : Nat, t ≤ k + 1 →
      iterT t (Val (approxNeg1 k)) = 2 ^ (k + 1 - t) * 3 ^ t - 1 := by
    intro t ht
    induction t with
    | zero =>
      simp [iterT, val_approxNeg1]
    | succ t ih =>
      have ht_le : t ≤ k := by omega
      have hprev := ih (Nat.le_of_lt ht)
      rw [iterT_succ_right, hprev]
      have hexp : k + 1 - t = (k + 1 - (t + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
      let u := 2 ^ (k + 1 - (t + 1)) * 3 ^ t
      have hu : 1 ≤ u := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      have hdecomp : 2 * (2 ^ (k + 1 - (t + 1)) * 3 ^ t) - 1 = 2 * (u - 1) + 1 := by
        change 2 * u - 1 = 2 * (u - 1) + 1
        omega
      rw [hdecomp, T_odd]
      have hu3 : 3 ^ (t + 1) = 3 ^ t * 3 := Nat.pow_succ _ _
      have hu_eq : 2 ^ (k + 1 - (t + 1)) * 3 ^ (t + 1) = 3 * u := by
        dsimp [u]
        rw [hu3, ← Nat.mul_assoc, Nat.mul_comm _ 3]
      rw [hu_eq]
      omega
  have hm_eq := hexact m hm
  refine ⟨hm_eq, ?_, ?_⟩
  · intro hmk
    rw [hm_eq]
    have hexp : 1 ≤ k + 1 - m := by omega
    have hexp' : k + 1 - m = (k - m) + 1 := by omega
    rw [hexp', Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    have hpos : 1 ≤ 2 ^ (k - m) * 3 ^ m :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    omega
  · intro hmk1
    subst hmk1
    have hm_eq' : iterT (k + 1) (Val (approxNeg1 k)) = 3 ^ (k + 1) - 1 := by
      simpa [Nat.sub_self] using hm_eq
    refine ⟨hm_eq', ?_⟩
    rw [hm_eq']
    have h3 : 3 ^ (k + 1) % 2 = 1 := hpow3_odd (k + 1)
    have hpos : 1 ≤ 3 ^ (k + 1) := Nat.pow_pos (by decide)
    omega

private theorem replicate_succ_r {α : Type} (a : α) (n : Nat) :
    List.replicate (n + 1) a = List.replicate n a ++ [a] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change a :: List.replicate (k + 1) a = (a :: List.replicate k a) ++ [a]
    rw [ih]
    rfl

private theorem stepsCount_mono {α : Type} {R1 R2 R1' R2' : SRS α}
    (h1 : ∀ r ∈ R1, r ∈ R1') (h2 : ∀ r ∈ R2, r ∈ R2')
    {c : Nat} {s t : List α} (h : StepsCount R1 R2 c s t) :
    StepsCount R1' R2' c s t := by
  induction h with
  | refl s => exact StepsCount.refl s
  | step_weak _ hs ih => exact StepsCount.step_weak ih (hs.mono h2)
  | step_strict _ hs hdt ih => exact StepsCount.step_strict ih (hs.mono h2) (hdt.mono h1)

private theorem stepsCount_trans {α : Type} {R1 R2 : SRS α} {c1 c2 : Nat} {s t u : List α}
    (h1 : StepsCount R1 R2 c1 s t) (h2 : StepsCount R1 R2 c2 t u) :
    StepsCount R1 R2 (c1 + c2) s u := by
  revert h1
  induction h2 with
  | refl => intro h1; simpa using h1
  | step_weak _ hs ih => intro h1; exact StepsCount.step_weak (ih h1) hs
  | step_strict _ hs hdt ih => intro h1; exact StepsCount.step_strict (ih h1) hs hdt

private theorem stepsCount_context {α : Type} {R1 R2 : SRS α} (p q : List α)
    {c : Nat} {s t : List α} (h : StepsCount R1 R2 c s t) :
    StepsCount R1 R2 c (p ++ s ++ q) (p ++ t ++ q) := by
  induction h with
  | refl => exact StepsCount.refl _
  | step_weak _ hs ih => exact StepsCount.step_weak ih (hs.context p q)
  | step_strict _ hs hdt ih => exact StepsCount.step_strict ih (hs.context p q) (hdt.context p q)

private theorem stepsCount_push_t_d2Rep {R : SRS Sym}
    (hsw : { lhs := [.t, .d2], rhs := [.d2, .t] } ∈ R) (n : Nat) :
    StepsCount R R n ([.t] ++ List.replicate n .d2) (List.replicate n .d2 ++ [.t]) := by
  induction n with
  | zero => exact StepsCount.refl _
  | succ k ih =>
    have s1 : Step R ([.t, .d2] ++ List.replicate k .d2) ([.d2, .t] ++ List.replicate k .d2) :=
      Step.mk [] (List.replicate k Sym.d2) ({ lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] } : Rule Sym) hsw
    have ih' := stepsCount_context [.d2] [] ih
    have hs1 : StepsCount R R 1 ([.t] ++ List.replicate (k + 1) .d2)
        ([.d2] ++ ([.t] ++ List.replicate k .d2)) := by
      simpa [List.replicate_succ, List.append_assoc] using
        StepsCount.step_strict (StepsCount.refl _) s1 s1
    have hcomb := stepsCount_trans hs1 (by simpa [List.append_assoc] using ih')
    simpa [Nat.add_comm, List.replicate_succ, List.append_assoc] using hcomb

private theorem stepsCount_push_t_d2Rep_weak {R_strict R : SRS Sym}
    (hsw : { lhs := [.t, .d2], rhs := [.d2, .t] } ∈ R) (n : Nat) :
    StepsCount R_strict R 0 ([.t] ++ List.replicate n .d2) (List.replicate n .d2 ++ [.t]) := by
  induction n with
  | zero => exact StepsCount.refl _
  | succ k ih =>
    have s1 : Step R ([.t, .d2] ++ List.replicate k .d2) ([.d2, .t] ++ List.replicate k .d2) :=
      Step.mk [] (List.replicate k Sym.d2) ({ lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] } : Rule Sym) hsw
    have ih' := stepsCount_context [.d2] [] ih
    have hs1 : StepsCount R_strict R 0 ([.t] ++ List.replicate (k + 1) .d2)
        ([.d2] ++ ([.t] ++ List.replicate k .d2)) := by
      simpa [List.replicate_succ, List.append_assoc] using
        StepsCount.step_weak (StepsCount.refl _) s1
    have hcomb := stepsCount_trans hs1 (by simpa [List.append_assoc] using ih')
    simpa [List.replicate_succ, List.append_assoc] using hcomb

private theorem no_step_d2_only {R : SRS Sym}
    (hn : ∀ r ∈ R, .f ∈ r.lhs ∨ .t ∈ r.lhs)
    (k : Nat) (r : Rule Sym) (hr : r ∈ R) (u : List Sym) :
    ¬ Step [r] ([.lmark] ++ List.replicate k .d2 ++ [.rmark]) u := by
  intro hst
  obtain ⟨p, q, r', hr', hs_eq, _⟩ := step_iff.mp hst
  simp only [List.mem_singleton] at hr'
  subst hr'
  have hft : .f ∈ p ++ r'.lhs ++ q ∨ .t ∈ p ++ r'.lhs ++ q := by
    rcases hn r' hr with hf | ht
    · exact Or.inl (by simp [hf])
    · exact Or.inr (by simp [ht])
  rw [← hs_eq] at hft
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hft
  rcases hft with ((h | h) | h) | ((h | h) | h)
  · cases h
  · have := List.eq_of_mem_replicate h; cases this
  · cases h
  · cases h
  · have := List.eq_of_mem_replicate h; cases this
  · cases h

private theorem tri_succ (m : Nat) :
    m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 2) / 2 := by
  have h1 : m * (m + 1) % 2 = 0 := by
    by_cases hm : m % 2 = 0
    · simp [Nat.mul_mod, hm]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp [Nat.mul_mod, hm1]
  have h2 : (m + 1) * (m + 2) % 2 = 0 := by
    by_cases hm : m % 2 = 0
    · have hm2 : (m + 2) % 2 = 0 := by omega
      simp [Nat.mul_mod, hm2]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp [Nat.mul_mod, hm1]
  have hmul : m * (m + 1) + 2 * (m + 1) = (m + 1) * (m + 2) := by
    rw [Nat.mul_comm m (m + 1)]
    have : (m + 1) * m + 2 * (m + 1) = (m + 1) * (m + 2) := by
      rw [Nat.mul_comm 2 (m + 1), ← Nat.mul_add]
    exact this
  omega

/-- Generic quadratic shadowing on `approxNeg1 k` in any `R` containing `t > -> d2 >` and `t d2 -> d2 t`:
    executes `k*(k+1)/2` total steps (`k` `DT`-steps + `k*(k-1)/2` `A`-steps) to `◁ d2^k ▷`. -/
theorem neg1_srs_exact_steps_generic (R : SRS Sym)
    (hdt : { lhs := [.t, .rmark], rhs := [.d2, .rmark] } ∈ R)
    (hsw : { lhs := [.t, .d2], rhs := [.d2, .t] } ∈ R) (k : Nat) :
    StepsCount R R (k * (k + 1) / 2) (approxNeg1 k)
      ([.lmark] ++ List.replicate k .d2 ++ [.rmark]) := by
  have hloop : ∀ m, m ≤ k →
      StepsCount R R (m * (m + 1) / 2) (approxNeg1 k)
        ([.lmark] ++ List.replicate (k - m) .t ++ List.replicate m .d2 ++ [.rmark]) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_div, Nat.sub_zero, List.replicate_zero, List.append_nil]
      exact StepsCount.refl _
    | succ m ih =>
      have hm_le : m ≤ k := by omega
      have ih' := ih hm_le
      have hkm : k - m = (k - (m + 1)) + 1 := by omega
      have hpush : StepsCount R R m
          ([.lmark] ++ List.replicate (k - m) .t ++ List.replicate m .d2 ++ [.rmark])
          ([.lmark] ++ List.replicate (k - (m + 1)) .t ++ List.replicate m .d2 ++ [.t, .rmark]) := by
        have h1 : ([Sym.lmark] ++ List.replicate (k - m) Sym.t ++ List.replicate m Sym.d2 ++ [Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t) ++ ([Sym.t] ++ List.replicate m Sym.d2) ++ [Sym.rmark] := by
          rw [hkm, replicate_succ_r]
          simp [List.append_assoc]
        have h2 : ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t ++ List.replicate m Sym.d2 ++ [Sym.t, Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t) ++ (List.replicate m Sym.d2 ++ [Sym.t]) ++ [Sym.rmark] := by
          simp [List.append_assoc]
        rw [h1, h2]
        exact stepsCount_context ([.lmark] ++ List.replicate (k - (m + 1)) .t) [.rmark]
          (stepsCount_push_t_d2Rep hsw m)
      have hdt_step : Step R
          ([.lmark] ++ List.replicate (k - (m + 1)) .t ++ List.replicate m .d2 ++ [.t, .rmark])
          ([.lmark] ++ List.replicate (k - (m + 1)) .t ++ List.replicate (m + 1) .d2 ++ [.rmark]) := by
        have h1 : ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t ++ List.replicate m Sym.d2 ++ [Sym.t, Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t ++ List.replicate m Sym.d2) ++ [Sym.t, Sym.rmark] ++ [] := by
          simp [List.append_assoc]
        have h2 : ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t ++ List.replicate (m + 1) Sym.d2 ++ [Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t ++ List.replicate m Sym.d2) ++ [Sym.d2, Sym.rmark] ++ [] := by
          rw [replicate_succ_r]
          simp [List.append_assoc]
        rw [h1, h2]
        exact Step.mk ([.lmark] ++ List.replicate (k - (m + 1)) .t ++ List.replicate m .d2) []
          { lhs := [.t, .rmark], rhs := [.d2, .rmark] } hdt
      have hcomb := stepsCount_trans ih' (StepsCount.step_strict hpush hdt_step hdt_step)
      have hcnt : m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 1 + 1) / 2 := tri_succ m
      rwa [hcnt] at hcomb
  simpa using hloop k (Nat.le_refl k)

/-- **SRS shadowing of `-1` in `T_rules \ B_rules`** (`k` `DT`-steps, `k*(k-1)/2` `A`-steps,
    `k*(k+1)/2` total steps, zero `B`-steps, halting at `◁ d2^k ▷` where `B_rules` is forced). -/
theorem neg1_srs_shadowing_T_noB (k : Nat) :
    StepsCount (dtPart (srsDiff T_rules B_rules)) (srsDiff T_rules B_rules) k
      (approxNeg1 k) ([.lmark] ++ List.replicate k .d2 ++ [.rmark]) ∧
    (∀ r ∈ srsDiff T_rules B_rules, ∀ u,
      ¬ Step [r] ([.lmark] ++ List.replicate k .d2 ++ [.rmark]) u) := by
  let R := srsDiff T_rules B_rules
  let dtR := dtPart R
  have hdt : { lhs := [.t, .rmark], rhs := [.d2, .rmark] } ∈ R := by decide
  have hdt_dt : { lhs := [.t, .rmark], rhs := [.d2, .rmark] } ∈ dtR := by decide
  have hsw : { lhs := [.t, .d2], rhs := [.d2, .t] } ∈ R := by decide
  have hloop : ∀ m, m ≤ k →
      StepsCount dtR R m (approxNeg1 k)
        ([.lmark] ++ List.replicate (k - m) .t ++ List.replicate m .d2 ++ [.rmark]) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.sub_zero, List.replicate_zero, List.append_nil]
      exact StepsCount.refl _
    | succ m ih =>
      have ih' := ih (by omega)
      have hkm : k - m = (k - (m + 1)) + 1 := by omega
      have hpush : StepsCount dtR R 0
          ([.lmark] ++ List.replicate (k - m) .t ++ List.replicate m .d2 ++ [.rmark])
          ([.lmark] ++ List.replicate (k - (m + 1)) .t ++ List.replicate m .d2 ++ [.t, .rmark]) := by
        have h1 : ([Sym.lmark] ++ List.replicate (k - m) Sym.t ++ List.replicate m Sym.d2 ++ [Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t) ++ ([Sym.t] ++ List.replicate m Sym.d2) ++ [Sym.rmark] := by
          rw [hkm, replicate_succ_r]
          simp [List.append_assoc]
        have h2 : ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t ++ List.replicate m Sym.d2 ++ [Sym.t, Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t) ++ (List.replicate m Sym.d2 ++ [Sym.t]) ++ [Sym.rmark] := by
          simp [List.append_assoc]
        rw [h1, h2]
        exact stepsCount_context ([.lmark] ++ List.replicate (k - (m + 1)) .t) [.rmark]
          (stepsCount_push_t_d2Rep_weak hsw m)
      have hdt_step : Step R
          ([.lmark] ++ List.replicate (k - (m + 1)) .t ++ List.replicate m .d2 ++ [.t, .rmark])
          ([.lmark] ++ List.replicate (k - (m + 1)) .t ++ List.replicate (m + 1) .d2 ++ [.rmark]) := by
        have h1 : ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t ++ List.replicate m Sym.d2 ++ [Sym.t, Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t ++ List.replicate m Sym.d2) ++ [Sym.t, Sym.rmark] ++ [] := by
          simp [List.append_assoc]
        have h2 : ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t ++ List.replicate (m + 1) Sym.d2 ++ [Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t ++ List.replicate m Sym.d2) ++ [Sym.d2, Sym.rmark] ++ [] := by
          rw [replicate_succ_r]
          simp [List.append_assoc]
        rw [h1, h2]
        exact Step.mk ([.lmark] ++ List.replicate (k - (m + 1)) .t ++ List.replicate m .d2) []
          { lhs := [.t, .rmark], rhs := [.d2, .rmark] } hdt
      have hdt_strict : Step dtR
          ([.lmark] ++ List.replicate (k - (m + 1)) .t ++ List.replicate m .d2 ++ [.t, .rmark])
          ([.lmark] ++ List.replicate (k - (m + 1)) .t ++ List.replicate (m + 1) .d2 ++ [.rmark]) := by
        have h1 : ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t ++ List.replicate m Sym.d2 ++ [Sym.t, Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t ++ List.replicate m Sym.d2) ++ [Sym.t, Sym.rmark] ++ [] := by
          simp [List.append_assoc]
        have h2 : ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t ++ List.replicate (m + 1) Sym.d2 ++ [Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - (m + 1)) Sym.t ++ List.replicate m Sym.d2) ++ [Sym.d2, Sym.rmark] ++ [] := by
          rw [replicate_succ_r]
          simp [List.append_assoc]
        rw [h1, h2]
        exact Step.mk ([.lmark] ++ List.replicate (k - (m + 1)) .t ++ List.replicate m .d2) []
          { lhs := [.t, .rmark], rhs := [.d2, .rmark] } hdt_dt
      have hstep1 := StepsCount.step_strict hpush hdt_step hdt_strict
      have hcomb := stepsCount_trans ih' hstep1
      simpa using hcomb
  refine ⟨by simpa using hloop k (Nat.le_refl k), no_step_d2_only (by decide) k⟩

theorem neg1_srs_exact_steps_T_noB (k : Nat) :
    StepsCount (srsDiff T_rules B_rules) (srsDiff T_rules B_rules) (k * (k + 1) / 2)
      (approxNeg1 k) ([.lmark] ++ List.replicate k .d2 ++ [.rmark]) :=
  neg1_srs_exact_steps_generic (srsDiff T_rules B_rules) (by decide) (by decide) k

private theorem todd8_no1_rule_cases (r : Rule Sym) (hr : r ∈ srsDiff TOdd8_no1_rules B_rules) :
    r = { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] } ∨
    r = { lhs := [.t, .d0], rhs := [.d1, .t] } ∨
    r = { lhs := [.t, .d1], rhs := [.d2, .f] } ∨
    r = { lhs := [.t, .d2], rhs := [.d2, .t] } ∨
    .f ∈ r.lhs := by
  revert r hr
  decide

private theorem no_step_todd8_no1_end {k : Nat} :
    ∀ r ∈ srsDiff TOdd8_no1_rules B_rules, ∀ u,
      ¬ Step [r] ([.lmark] ++ List.replicate k .d2 ++ [.t, .t, .rmark]) u := by
  intro r hr u hst
  obtain ⟨p, q, r', hr', hs_eq, _⟩ := step_iff.mp hst
  simp only [List.mem_singleton] at hr'
  subst hr'
  have hmem : r' ∈ srsDiff TOdd8_no1_rules B_rules := hr
  have hf_or := todd8_no1_rule_cases r' hr
  rcases hf_or with rfl | rfl | rfl | rfl | hf
  · have hlen := congrArg List.length hs_eq
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at hlen
    have hq_nil : q = [] := by
      cases q with
      | nil => rfl
      | cons a q' =>
        exfalso
        have hidx := congrArg (fun l => l[p.length + 3]?) hs_eq
        dsimp only at hidx
        have hl : (p ++ [Sym.t, Sym.t, Sym.t, Sym.rmark] ++ (a :: q'))[p.length + 3]? = some Sym.rmark := by
          rw [List.append_assoc, List.getElem?_append_right (by omega)]
          have : p.length + 3 - p.length = 3 := by omega
          rw [this, List.getElem?_append_left (by simp)]
          rfl
        rw [hl] at hidx
        have hlt_last : p.length + 3 < ([Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at hlen ⊢
          omega
        have hnot_rm : ([Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark])[p.length + 3]? ≠ some Sym.rmark := by
          have heq_l : [Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark] =
              ([Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t]) ++ [Sym.rmark] := by
            simp [List.append_assoc]
          rw [heq_l, List.getElem?_append_left hlt_last, List.getElem?_eq_getElem hlt_last]
          intro heq_opt
          have hmem_elem : ([Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t])[p.length + 3] ∈
              [Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t] := List.getElem_mem hlt_last
          injection heq_opt with hrm_eq
          rw [hrm_eq] at hmem_elem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem_elem
          rcases hmem_elem with (h | h) | (h | h)
          · cases h
          · have := List.eq_of_mem_replicate h; cases this
          · cases h
          · cases h
        exact hnot_rm hidx
    subst hq_nil
    simp only [List.append_nil] at hs_eq
    have hidx2 : ([Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark])[k]? =
        (p ++ [Sym.t, Sym.t, Sym.t, Sym.rmark])[k]? := congrArg (fun l => l[k]?) hs_eq
    have hp_len : p.length = k := by
      have hlen' := congrArg List.length hs_eq
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at hlen'
      omega
    have hrhs_t : (p ++ [Sym.t, Sym.t, Sym.t, Sym.rmark])[k]? = some Sym.t := by
      rw [List.getElem?_append_right (by omega), hp_len, Nat.sub_self]
      rfl
    have hlhs_nt : ([Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark])[k]? ≠ some Sym.t := by
      cases k with
      | zero => simp
      | succ k' =>
        have h1 : ([Sym.lmark] ++ List.replicate (k' + 1) Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark])[k' + 1]? = some Sym.d2 := by
          have hpre : [Sym.lmark] ++ List.replicate (k' + 1) Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark] =
              ([Sym.lmark] ++ List.replicate k' Sym.d2) ++ [Sym.d2, Sym.t, Sym.t, Sym.rmark] := by
            rw [replicate_succ_r]; simp [List.append_assoc]
          rw [hpre, List.getElem?_append_right (by simp)]
          simp
        rw [h1]
        intro h; cases h
    exact hlhs_nt (hidx2.trans hrhs_t)
  · have hmem_d0 : Sym.d0 ∈ [Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark] := by
      rw [hs_eq]; simp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem_d0
    rcases hmem_d0 with (h | h) | (h | h | h)
    · cases h
    · have := List.eq_of_mem_replicate h; cases this
    · cases h
    · cases h
    · cases h
  · have hmem_d1 : Sym.d1 ∈ [Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark] := by
      rw [hs_eq]; simp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem_d1
    rcases hmem_d1 with (h | h) | (h | h | h)
    · cases h
    · have := List.eq_of_mem_replicate h; cases this
    · cases h
    · cases h
    · cases h
  · -- `t d2`: every `.d2` is strictly left of `[.t, .t, .rmark]`!
    have hidx_t : ([Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark])[p.length]? = some Sym.t := by
      rw [hs_eq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hidx_d2 : ([Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark])[p.length + 1]? = some Sym.d2 := by
      rw [hs_eq, List.append_assoc, List.getElem?_append_right (Nat.le_succ _)]
      have : p.length + 1 - p.length = 1 := by omega
      rw [this, List.getElem?_append_left (by simp)]
      rfl
    have hpos_t : k + 1 ≤ p.length := by
      by_cases hlt : p.length < k + 1
      · exfalso
        cases hp0 : p.length with
        | zero =>
          rw [hp0] at hidx_t
          simp at hidx_t
        | succ m =>
          have hm_lt : m < k := by omega
          have hget : ([Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark])[m + 1]? = some Sym.d2 := by
            have heq : [Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark] =
                Sym.lmark :: (List.replicate k Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark]) := by
              simp [List.append_assoc]
            rw [heq, List.getElem?_cons_succ, List.getElem?_append_left (by simp; exact hm_lt),
              List.getElem?_eq_getElem (by simp; exact hm_lt)]
            simp [List.getElem_replicate]
          rw [hp0, hget] at hidx_t
          cases hidx_t
      · omega
    have hnot_d2 : ([Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark])[p.length + 1]? ≠ some Sym.d2 := by
      have heq : [Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark] =
          ([Sym.lmark] ++ List.replicate k Sym.d2) ++ [Sym.t, Sym.t, Sym.rmark] := by simp [List.append_assoc]
      rw [heq, List.getElem?_append_right (by simp; omega)]
      have hlen_p : p.length - k = 1 ∨ p.length - k = 2 ∨ 3 ≤ p.length - k := by omega
      rcases hlen_p with h1 | h2 | h3
      · have : p.length + 1 - (k + 1) = 1 := by omega
        simp [this]
      · have : p.length + 1 - (k + 1) = 2 := by omega
        simp [this]
      · have : 3 ≤ p.length + 1 - (k + 1) := by omega
        rw [List.getElem?_eq_none (by simp; omega)]
        intro h; cases h
    exact hnot_d2 hidx_d2
  · have hmem_f : Sym.f ∈ [Sym.lmark] ++ List.replicate k Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark] := by
      rw [hs_eq]; simp [hf]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem_f
    rcases hmem_f with (h | h) | (h | h | h)
    · cases h
    · have := List.eq_of_mem_replicate h; cases this
    · cases h
    · cases h
    · cases h

/-- **SRS shadowing of `-1` in `TOdd8_no1_rules \ B_rules`**:
    for `k ≥ 3`, `approxNeg1 k` executes `k - 2` `DT`-steps (`(k-2)*(k-1)/2` total steps)
    before hitting `◁ d2^(k-2) t t ▷`, where `B_rules` is required. -/
theorem neg1_srs_shadowing_TOdd8_no1 (k : Nat) (hk : 3 ≤ k) :
    StepsCount (dtPart (srsDiff TOdd8_no1_rules B_rules)) (srsDiff TOdd8_no1_rules B_rules)
      (k - 2) (approxNeg1 k) ([.lmark] ++ List.replicate (k - 2) .d2 ++ [.t, .t, .rmark]) ∧
    StepsCount (srsDiff TOdd8_no1_rules B_rules) (srsDiff TOdd8_no1_rules B_rules)
      ((k - 2) * (k - 1) / 2) (approxNeg1 k)
      ([.lmark] ++ List.replicate (k - 2) .d2 ++ [.t, .t, .rmark]) ∧
    (∀ r ∈ srsDiff TOdd8_no1_rules B_rules, ∀ u,
      ¬ Step [r] ([.lmark] ++ List.replicate (k - 2) .d2 ++ [.t, .t, .rmark]) u) := by
  let R := srsDiff TOdd8_no1_rules B_rules
  let dtR := dtPart R
  have hdt : { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] } ∈ R := by decide
  have hdt_dt : { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] } ∈ dtR := by decide
  have hsw : { lhs := [.t, .d2], rhs := [.d2, .t] } ∈ R := by decide
  have hloop1 : ∀ m, m ≤ k - 2 →
      StepsCount dtR R m (approxNeg1 k)
        ([.lmark] ++ List.replicate (k - 2 - m) .t ++ List.replicate m .d2 ++ [.t, .t, .rmark]) := by
    intro m hm
    induction m with
    | zero =>
      have hk2 : List.replicate (k - 2) Sym.t ++ [.t, .t, .rmark] = List.replicate k .t ++ [.rmark] := by
        have hk_eq : k = (k - 2) + 2 := by omega
        have hrep : ∀ n : Nat, List.replicate (n + 2) Sym.t = List.replicate n Sym.t ++ [.t, .t] := by
          intro n
          rw [replicate_succ_r, replicate_succ_r, List.append_assoc]
          rfl
        have hrep_k : List.replicate k Sym.t = List.replicate (k - 2) Sym.t ++ [.t, .t] := by
          calc List.replicate k Sym.t
              = List.replicate (k - 2 + 2) Sym.t := congrArg (fun x => List.replicate x Sym.t) hk_eq
            _ = List.replicate (k - 2) Sym.t ++ [.t, .t] := hrep (k - 2)
        rw [hrep_k, List.append_assoc]
        rfl
      simp only [Nat.sub_zero, List.replicate_zero, List.append_nil, List.append_assoc]
      rw [hk2]
      exact StepsCount.refl _
    | succ m ih =>
      have ih' := ih (by omega)
      have hkm : k - 2 - m = (k - 2 - (m + 1)) + 1 := by omega
      have hpush : StepsCount dtR R 0
          ([.lmark] ++ List.replicate (k - 2 - m) .t ++ List.replicate m .d2 ++ [.t, .t, .rmark])
          ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t ++ List.replicate m .d2 ++ [.t, .t, .t, .rmark]) := by
        have h1 : ([Sym.lmark] ++ List.replicate (k - 2 - m) Sym.t ++ List.replicate m Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t) ++ ([Sym.t] ++ List.replicate m Sym.d2) ++ [Sym.t, Sym.t, Sym.rmark] := by
          rw [hkm, replicate_succ_r]
          simp [List.append_assoc]
        have h2 : ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t ++ List.replicate m Sym.d2 ++ [Sym.t, Sym.t, Sym.t, Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t) ++ (List.replicate m Sym.d2 ++ [Sym.t]) ++ [Sym.t, Sym.t, Sym.rmark] := by
          simp [List.append_assoc]
        rw [h1, h2]
        exact stepsCount_context ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t) [.t, .t, .rmark]
          (stepsCount_push_t_d2Rep_weak hsw m)
      have hdt_step : Step R
          ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t ++ List.replicate m .d2 ++ [.t, .t, .t, .rmark])
          ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t ++ List.replicate (m + 1) .d2 ++ [.t, .t, .rmark]) := by
        have h1 : ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t ++ List.replicate m Sym.d2 ++ [Sym.t, Sym.t, Sym.t, Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t ++ List.replicate m Sym.d2) ++ [Sym.t, Sym.t, Sym.t, Sym.rmark] ++ [] := by
          simp [List.append_assoc]
        have h2 : ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t ++ List.replicate (m + 1) Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t ++ List.replicate m Sym.d2) ++ [Sym.d2, Sym.t, Sym.t, Sym.rmark] ++ [] := by
          rw [replicate_succ_r]
          simp [List.append_assoc]
        rw [h1, h2]
        exact Step.mk ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t ++ List.replicate m .d2) []
          { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] } hdt
      have hdt_strict : Step dtR
          ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t ++ List.replicate m .d2 ++ [.t, .t, .t, .rmark])
          ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t ++ List.replicate (m + 1) .d2 ++ [.t, .t, .rmark]) := by
        have h1 : ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t ++ List.replicate m Sym.d2 ++ [Sym.t, Sym.t, Sym.t, Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t ++ List.replicate m Sym.d2) ++ [Sym.t, Sym.t, Sym.t, Sym.rmark] ++ [] := by
          simp [List.append_assoc]
        have h2 : ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t ++ List.replicate (m + 1) Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t ++ List.replicate m Sym.d2) ++ [Sym.d2, Sym.t, Sym.t, Sym.rmark] ++ [] := by
          rw [replicate_succ_r]
          simp [List.append_assoc]
        rw [h1, h2]
        exact Step.mk ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t ++ List.replicate m .d2) []
          { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] } hdt_dt
      exact stepsCount_trans ih' (StepsCount.step_strict hpush hdt_step hdt_strict)
  have hloop2 : ∀ m, m ≤ k - 2 →
      StepsCount R R (m * (m + 1) / 2) (approxNeg1 k)
        ([.lmark] ++ List.replicate (k - 2 - m) .t ++ List.replicate m .d2 ++ [.t, .t, .rmark]) := by
    intro m hm
    induction m with
    | zero =>
      have hk2 : List.replicate (k - 2) Sym.t ++ [.t, .t, .rmark] = List.replicate k .t ++ [.rmark] := by
        have hk_eq : k = (k - 2) + 2 := by omega
        have hrep : ∀ n : Nat, List.replicate (n + 2) Sym.t = List.replicate n Sym.t ++ [.t, .t] := by
          intro n
          rw [replicate_succ_r, replicate_succ_r, List.append_assoc]
          rfl
        have hrep_k : List.replicate k Sym.t = List.replicate (k - 2) Sym.t ++ [.t, .t] := by
          calc List.replicate k Sym.t
              = List.replicate (k - 2 + 2) Sym.t := congrArg (fun x => List.replicate x Sym.t) hk_eq
            _ = List.replicate (k - 2) Sym.t ++ [.t, .t] := hrep (k - 2)
        rw [hrep_k, List.append_assoc]
        rfl
      simp only [Nat.zero_mul, Nat.zero_div, Nat.sub_zero, List.replicate_zero, List.append_nil, List.append_assoc]
      rw [hk2]
      exact StepsCount.refl _
    | succ m ih =>
      have ih' := ih (by omega)
      have hkm : k - 2 - m = (k - 2 - (m + 1)) + 1 := by omega
      have hpush : StepsCount R R m
          ([.lmark] ++ List.replicate (k - 2 - m) .t ++ List.replicate m .d2 ++ [.t, .t, .rmark])
          ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t ++ List.replicate m .d2 ++ [.t, .t, .t, .rmark]) := by
        have h1 : ([Sym.lmark] ++ List.replicate (k - 2 - m) Sym.t ++ List.replicate m Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t) ++ ([Sym.t] ++ List.replicate m Sym.d2) ++ [Sym.t, Sym.t, Sym.rmark] := by
          rw [hkm, replicate_succ_r]
          simp [List.append_assoc]
        have h2 : ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t ++ List.replicate m Sym.d2 ++ [Sym.t, Sym.t, Sym.t, Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t) ++ (List.replicate m Sym.d2 ++ [Sym.t]) ++ [Sym.t, Sym.t, Sym.rmark] := by
          simp [List.append_assoc]
        rw [h1, h2]
        exact stepsCount_context ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t) [.t, .t, .rmark]
          (stepsCount_push_t_d2Rep hsw m)
      have hdt_step : Step R
          ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t ++ List.replicate m .d2 ++ [.t, .t, .t, .rmark])
          ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t ++ List.replicate (m + 1) .d2 ++ [.t, .t, .rmark]) := by
        have h1 : ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t ++ List.replicate m Sym.d2 ++ [Sym.t, Sym.t, Sym.t, Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t ++ List.replicate m Sym.d2) ++ [Sym.t, Sym.t, Sym.t, Sym.rmark] ++ [] := by
          simp [List.append_assoc]
        have h2 : ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t ++ List.replicate (m + 1) Sym.d2 ++ [Sym.t, Sym.t, Sym.rmark]) =
            ([Sym.lmark] ++ List.replicate (k - 2 - (m + 1)) Sym.t ++ List.replicate m Sym.d2) ++ [Sym.d2, Sym.t, Sym.t, Sym.rmark] ++ [] := by
          rw [replicate_succ_r]
          simp [List.append_assoc]
        rw [h1, h2]
        exact Step.mk ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t ++ List.replicate m .d2) []
          { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] } hdt
      have hcomb := stepsCount_trans ih' (StepsCount.step_strict hpush hdt_step hdt_step)
      have hcnt : m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 1 + 1) / 2 := tri_succ m
      rwa [hcnt] at hcomb
  refine ⟨by simpa using hloop1 (k - 2) (Nat.le_refl _), ?_, no_step_todd8_no1_end⟩
  have h2 := hloop2 (k - 2) (Nat.le_refl _)
  have hsub : k - 2 + 1 = k - 1 := by omega
  simpa [hsub] using h2

/-- **General negative-cycle shadowing (`negCycle_shadowing`)**:
    For any `x₀ < 0` with `iterTInt p x₀ = x₀` (`p ≥ 1`) and `|x₀| < 2^L`,
    `approxNegCycle x₀ K L` shadows `iterTInt m x₀` modulo `2^L` (and parity-wise)
    for `K + 1 ≥ 1 · K` steps (`m ≤ K + 1`). -/
theorem negCycle_shadowing {x0 : Int} {p K L : Nat}
    (hx0 : x0 < 0) (hp : 0 < p) (hcyc : iterTInt p x0 = x0)
    (hL : Int.toNat (-x0) < 2 ^ L) (m : Nat) (hm : m ≤ K + 1) :
    ((iterT m (Val (approxNegCycle x0 K L)) : Nat) : Int) % ((2 ^ L : Nat) : Int) =
      (iterTInt m x0) % ((2 ^ L : Nat) : Int) ∧
    (iterT m (Val (approxNegCycle x0 K L))) % 2 = intParity (iterTInt m x0) ∧
    ((iterT m (Val (approxNegCycle x0 K L)) : Nat) : Int) % ((2 ^ L : Nat) : Int) =
      (iterTInt (m % p) x0) % ((2 ^ L : Nat) : Int) := by
  have hv := (canonical_val_approxNegCycle (K := K) (L := L) hx0 hL).2
  have hn : ((Val (approxNegCycle x0 K L) : Nat) : Int) =
      ((2 ^ (K + 1 + L) * 1 : Nat) : Int) + x0 := by
    simpa [Nat.mul_one] using hv
  have hiter := iterT_negPrefix (N := K + 1 + L) (k := m) (q := 1) (by omega) hn
  have hL_le : L ≤ K + 1 + L - m := by omega
  have hexp : K + 1 + L - m = (K + 1 - m) + L := by omega
  rw [hexp, Nat.pow_add, Nat.mul_one] at hiter
  have hdvd : ((2 ^ L : Nat) : Int) ∣
      ((2 ^ (K + 1 - m) * 2 ^ L * 3 ^ oddCountInt m x0 : Nat) : Int) := by
    refine ⟨((2 ^ (K + 1 - m) * 3 ^ oddCountInt m x0 : Nat) : Int), ?_⟩
    rw [← Int.ofNat_mul]
    congr 1
    rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hmodL : ((iterT m (Val (approxNegCycle x0 K L)) : Nat) : Int) % ((2 ^ L : Nat) : Int) =
      (iterTInt m x0) % ((2 ^ L : Nat) : Int) := by
    rw [hiter, Int.add_emod]
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Int.mul_comm ((2 ^ L : Nat) : Int) q, Int.mul_emod_left, Int.zero_add, Int.emod_emod]
  have hLpos : 1 ≤ L := by
    cases L with
    | zero => simp at hL; omega
    | succ _ => omega
  have hL_eq : L = (L - 1) + 1 := by omega
  have hL1 : 2 ^ L = 2 * 2 ^ (L - 1) := by
    calc 2 ^ L = 2 ^ ((L - 1) + 1) := congrArg (2 ^ ·) hL_eq
      _ = 2 ^ (L - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (L - 1) := Nat.mul_comm _ _
  have h2dvd : (2 : Int) ∣ ((2 ^ L : Nat) : Int) := by
    refine ⟨((2 ^ (L - 1) : Nat) : Int), ?_⟩
    rw [hL1, Int.ofNat_mul]
    rfl
  have hmod2 : (iterT m (Val (approxNegCycle x0 K L))) % 2 = intParity (iterTInt m x0) := by
    have h1 := Int.emod_emod_of_dvd ((iterT m (Val (approxNegCycle x0 K L)) : Nat) : Int) h2dvd
    have h2 := Int.emod_emod_of_dvd (iterTInt m x0) h2dvd
    rw [hmodL] at h1
    have h3 : ((iterT m (Val (approxNegCycle x0 K L)) : Nat) : Int) % 2 = (iterTInt m x0) % 2 :=
      h1.symm.trans h2
    unfold intParity
    by_cases hpz : iterTInt m x0 % 2 = 0
    · simp only [hpz, ↓reduceIte]; omega
    · simp only [hpz, ↓reduceIte]; omega
  refine ⟨hmodL, hmod2, ?_⟩
  rw [hmodL, iterTInt_mod_period hp hcyc m]

/-! ## Section 3: Necessary Conditions (`Ω(k^2)`, `Ω(k)`, `◁`-Payment, `λ > 1` Branching) -/

private theorem weight_drop_of_stepsCount {α : Type} {R1 R2 : SRS α}
    (W : List α → Nat)
    (h1 : ∀ {s t}, Step R1 s t → W t < W s)
    (h2 : ∀ {s t}, Step R2 s t → W t ≤ W s)
    {count : Nat} {s0 s1 : List α} (h : StepsCount R1 R2 count s0 s1) :
    count + W s1 ≤ W s0 := by
  induction h with
  | refl => simp
  | step_weak _ hs ih =>
    have hle := h2 hs
    omega
  | step_strict _ _ hdt ih =>
    have hlt := h1 hdt
    omega

/-- **Quadratic weight lower bound (`Ω(k^2)`)** under strict `T_rules`:
    any `W : List Sym → Nat` strictly decreasing on every `Step T_rules` must satisfy
    `k * (k + 1) / 2 ≤ W (approxNeg1 k)` for all `k`. -/
theorem weight_growth_quadratic_of_strict_T (W : List Sym → Nat)
    (hstrict : ∀ {s t}, Step T_rules s t → W t < W s) (k : Nat) :
    k * (k + 1) / 2 ≤ W (approxNeg1 k) := by
  have hsteps := neg1_srs_exact_steps_T_noB k
  have hsub : ∀ r ∈ srsDiff T_rules B_rules, r ∈ T_rules := srsDiff_sub T_rules B_rules
  have hdrop := weight_drop_of_stepsCount W
    (fun h => hstrict (h.mono hsub))
    (fun h => Nat.le_of_lt (hstrict (h.mono hsub)))
    hsteps
  omega

/-- **Linear weight lower bound (`Ω(k)`)** under relative `DT / A`:
    any `W : List Sym → Nat` strictly decreasing on `dtPart (T_rules \ B_rules)` and
    weakly non-increasing on `A_rules` must satisfy `k ≤ W (approxNeg1 k)` for all `k`. -/
theorem weight_growth_linear_of_rel_DT (W : List Sym → Nat)
    (hdt : ∀ {s t}, Step (dtPart (srsDiff T_rules B_rules)) s t → W t < W s)
    (hA : ∀ {s t}, Step A_rules s t → W t ≤ W s) (k : Nat) :
    k ≤ W (approxNeg1 k) := by
  have hsteps := (neg1_srs_shadowing_T_noB k).1
  have hcov : ∀ r ∈ srsDiff T_rules B_rules,
      r ∈ dtPart (srsDiff T_rules B_rules) ∨ r ∈ A_rules := by decide
  have hweak : ∀ {s t}, Step (srsDiff T_rules B_rules) s t → W t ≤ W s := by
    intro s t hst
    obtain ⟨p, q, r, hr, rfl, rfl⟩ := step_iff.mp hst
    rcases hcov r hr with hr1 | hr2
    · exact Nat.le_of_lt (hdt (Step.mk p q r hr1))
    · exact hA (Step.mk p q r hr2)
  have hdrop := weight_drop_of_stepsCount W hdt hweak hsteps
  omega

/-- **Linear `NatRuleCert` growth & non-shift-invariance on `approxNeg1 k`**:
    any `NatRuleCert` certifying `RelSN R1 R2` with `dtPart (T \ B) ⊆ R1` and
    `A_rules ⊆ R1 ∪ R2` satisfies `k ≤ head!(eval approxNeg1 k)` for all `k` and
    cannot satisfy `ShiftInvariantBlock cert [.t]`. -/
theorem nat_cert_growth_necessary_of_neg1 (cert : NatRuleCert Sym) (R1 R2 : SRS Sym)
    (hchk : checkNatRel cert allSyms R1 R2 = true)
    (hdt : ∀ r ∈ dtPart (srsDiff T_rules B_rules), r ∈ R1)
    (hA : ∀ r ∈ A_rules, r ∈ R1 ∨ r ∈ R2) :
    (∀ k : Nat, k ≤ (evalNatStr cert (approxNeg1 k) (zeroVec cert.dim)).head!) ∧
    ¬ ShiftInvariantBlock cert [.t] := by
  have hcov : ∀ r ∈ srsDiff T_rules B_rules, r ∈ R1 ∨ r ∈ R2 := by
    intro r hr
    have hsplit : ∀ r ∈ srsDiff T_rules B_rules,
        r ∈ dtPart (srsDiff T_rules B_rules) ∨ r ∈ A_rules := by decide
    rcases hsplit r hr with h1 | h2
    · exact Or.inl (hdt r h1)
    · exact hA r h2
  have hgrow : ∀ k : Nat, k ≤ (evalNatStr cert (approxNeg1 k) (zeroVec cert.dim)).head! := by
    intro k
    have hsteps := (neg1_srs_shadowing_T_noB k).1
    have hsteps' : StepsCount R1 (srsDiff T_rules B_rules) k (approxNeg1 k)
        ([.lmark] ++ List.replicate k .d2 ++ [.rmark]) :=
      stepsCount_mono hdt (fun _ h => h) hsteps
    have hbound := nat_rel_stepsCount_bound cert allSyms R1 R2 (srsDiff T_rules B_rules)
      allSyms_complete hchk hcov hsteps'
    omega
  refine ⟨hgrow, ?_⟩
  intro hinv
  have hmono : natExtendedMonotone cert allSyms = true := by
    unfold checkNatRel at hchk
    simp only [Bool.and_eq_true] at hchk
    exact hchk.1.1
  let C := (evalNatStr cert ([.lmark] ++ negOnePeriodic.tail) (zeroVec cert.dim)).head!
  have hbd := shiftInvariantBlock_bounded cert negOnePeriodic hmono hinv (C + 1)
  have hfp : finitePrefix negOnePeriodic (C + 1) = approxNeg1 (C + 1) := by
    have hrep : repeatBlock ([Sym.t] : List Sym) (C + 1) = List.replicate (C + 1) Sym.t := by
      clear hbd hgrow
      induction (C + 1) with
      | zero => rfl
      | succ n ih => simp [repeatBlock, List.replicate_succ, ih]
    simp [finitePrefix, negOnePeriodic, approxNeg1, hrep]
  rw [hfp] at hbd
  have hgk := hgrow (C + 1)
  omega

/-- Number of ternary symbols (`d0, d1, d2`) in a string `s`. -/
def ternaryCount (s : List Sym) : Nat :=
  (s.filter (fun σ => σ == .d0 || σ == .d1 || σ == .d2)).length

private theorem ternaryCount_append (p q : List Sym) :
    ternaryCount (p ++ q) = ternaryCount p + ternaryCount q := by
  simp only [ternaryCount, List.filter_append, List.length_append]

theorem ternaryCount_step_A {s t : List Sym} (h : Step A_rules s t) :
    ternaryCount t = ternaryCount s := by
  obtain ⟨p, q, r, hr, rfl, rfl⟩ := step_iff.mp h
  simp only [ternaryCount_append]
  have hrule : ternaryCount r.rhs = ternaryCount r.lhs := by
    simp only [A_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  omega

theorem ternaryCount_step_B {s t : List Sym} (h : Step B_rules s t) :
    ternaryCount t + 1 = ternaryCount s := by
  obtain ⟨p, q, r, hr, rfl, rfl⟩ := step_iff.mp h
  simp only [ternaryCount_append]
  have hrule : ternaryCount r.rhs + 1 = ternaryCount r.lhs := by
    simp only [B_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  omega

/-- Derivation counting `R1` steps strictly (`+1`) and ONLY `R2` steps weakly (`+0`).
    Unlike `StepsCount`, weak steps cannot bypass `R1` when `R1 ⊆ R2`. -/
inductive StepsStrictCount {α : Type} (R1 R2 : SRS α) : Nat → List α → List α → Prop
  | refl (s : List α) : StepsStrictCount R1 R2 0 s s
  | step_weak {c : Nat} {s t u : List α} :
      StepsStrictCount R1 R2 c s t → Step R2 t u → StepsStrictCount R1 R2 c s u
  | step_strict {c : Nat} {s t u : List α} :
      StepsStrictCount R1 R2 c s t → Step R1 t u → StepsStrictCount R1 R2 (c + 1) s u

theorem StepsStrictCount.toStepsCount {α : Type} {R1 R2 R2' : SRS α}
    (h1 : ∀ r ∈ R1, r ∈ R2') (h2 : ∀ r ∈ R2, r ∈ R2')
    {c : Nat} {s t : List α} (h : StepsStrictCount R1 R2 c s t) :
    StepsCount R1 R2' c s t := by
  induction h with
  | refl => exact StepsCount.refl _
  | step_weak _ hs ih => exact StepsCount.step_weak ih (hs.mono h2)
  | step_strict _ hs ih => exact StepsCount.step_strict ih (hs.mono h1) hs

private theorem stepsStrictCount_trans {α : Type} {R1 R2 : SRS α} {c1 c2 : Nat} {s t u : List α}
    (h1 : StepsStrictCount R1 R2 c1 s t) (h2 : StepsStrictCount R1 R2 c2 t u) :
    StepsStrictCount R1 R2 (c1 + c2) s u := by
  revert h1
  induction h2 with
  | refl => intro h1; simpa using h1
  | step_weak _ hs ih => intro h1; exact StepsStrictCount.step_weak (ih h1) hs
  | step_strict _ hs ih => intro h1; exact StepsStrictCount.step_strict (ih h1) hs

private theorem weight_drop_of_stepsStrictCount {α : Type} {R1 R2 : SRS α}
    (W : List α → Nat)
    (h1 : ∀ {s t}, Step R1 s t → W t < W s)
    (h2 : ∀ {s t}, Step R2 s t → W t ≤ W s)
    {count : Nat} {s0 s1 : List α} (h : StepsStrictCount R1 R2 count s0 s1) :
    count + W s1 ≤ W s0 := by
  induction h with
  | refl => simp
  | step_weak _ hs ih =>
    have hle := h2 hs
    omega
  | step_strict _ hdt ih =>
    have hlt := h1 hdt
    omega

theorem b_steps_ge_ternaryCount_diff {count : Nat} {s t : List Sym}
    (h : StepsStrictCount B_rules A_rules count s t) :
    ternaryCount s ≤ ternaryCount t + count := by
  induction h with
  | refl => omega
  | @step_weak K u v w _ huv ih =>
    have := ternaryCount_step_A huv
    omega
  | @step_strict K u v w _ hB ih =>
    have := ternaryCount_step_B hB
    omega

private theorem val_d2_rep (k : Nat) :
    Val ([.lmark] ++ List.replicate k .d2 ++ [.rmark]) = 2 * 3 ^ k - 1 := by
  have hgen : ∀ k : Nat, evalFrom (List.replicate k .d2) 1 = 2 * 3 ^ k - 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [replicate_succ_r, evalFrom_append, ih]
      simp only [evalFrom, List.foldl_cons, List.foldl_nil, evalSym]
      have hpos : 1 ≤ 3 ^ k := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
  simp only [Val, List.append_assoc, evalFrom_append]
  have h1 : evalFrom [.lmark] 1 = 1 := rfl
  rw [h1, hgen k]
  rfl

private def IsBinSym (σ : Sym) : Bool :=
  σ == .f || σ == .t

private def IsTernSym (σ : Sym) : Bool :=
  σ == .d0 || σ == .d1 || σ == .d2

private theorem push_tern_left_across_bin (bin : List Sym) (hbin : ∀ σ ∈ bin, IsBinSym σ = true)
    (d : Sym) (hd : IsTernSym d = true) :
    ∃ (d' : Sym) (bin' : List Sym),
      IsTernSym d' = true ∧ (∀ σ ∈ bin', IsBinSym σ = true) ∧
      Steps A_rules (bin ++ [d]) ([d'] ++ bin') := by
  have hrev : ∀ rev : List Sym, (∀ σ ∈ rev, IsBinSym σ = true) → ∀ d : Sym, IsTernSym d = true →
      ∃ (d' : Sym) (bin' : List Sym),
        IsTernSym d' = true ∧ (∀ σ ∈ bin', IsBinSym σ = true) ∧
        Steps A_rules (rev.reverse ++ [d]) ([d'] ++ bin') := by
    intro rev
    induction rev with
    | nil =>
      intro _ d_0 hd_0
      exact ⟨d_0, [], hd_0, (fun _ h => False.elim (List.not_mem_nil _ h)), Steps.refl _⟩
    | cons b pre ih =>
      intro hcons d_0 hd_0
      have hb : IsBinSym b = true := hcons b (by simp)
      have hpre : ∀ σ ∈ pre, IsBinSym σ = true := fun σ hσ => hcons σ (by simp [hσ])
      have hswap : ∃ d_1 b1 : Sym, IsTernSym d_1 = true ∧ IsBinSym b1 = true ∧
          { lhs := [b, d_0], rhs := [d_1, b1] } ∈ A_rules := by
        cases b <;> cases d_0 <;> simp [IsBinSym, IsTernSym] at hb hd_0
        · exact ⟨.d0, .f, rfl, rfl, by decide⟩
        · exact ⟨.d0, .t, rfl, rfl, by decide⟩
        · exact ⟨.d1, .f, rfl, rfl, by decide⟩
        · exact ⟨.d1, .t, rfl, rfl, by decide⟩
        · exact ⟨.d2, .f, rfl, rfl, by decide⟩
        · exact ⟨.d2, .t, rfl, rfl, by decide⟩
      rcases hswap with ⟨d_1, b1, hd_1, hb1, hmem⟩
      have s1 : Step A_rules ((pre.reverse ++ [b]) ++ [d_0]) (pre.reverse ++ [d_1] ++ [b1]) := by
        have h1 : (pre.reverse ++ [b]) ++ [d_0] = pre.reverse ++ [b, d_0] ++ [] := by simp [List.append_assoc]
        have h2 : pre.reverse ++ [d_1] ++ [b1] = pre.reverse ++ [d_1, b1] ++ [] := by simp [List.append_assoc]
        rw [h1, h2]
        exact Step.mk pre.reverse [] { lhs := [b, d_0], rhs := [d_1, b1] } hmem
      obtain ⟨d', bin', hd', hbin', hsteps⟩ := ih hpre d_1 hd_1
      have hsteps' := hsteps.append_right [b1]
      refine ⟨d', bin' ++ [b1], hd', ?_, ?_⟩
      · intro σ hσ
        simp only [List.mem_append, List.mem_singleton] at hσ
        rcases hσ with h | rfl
        · exact hbin' σ h
        · exact hb1
      · simp only [List.reverse_cons]
        simpa [List.append_assoc] using Steps.head s1 hsteps'
  have hmem_rev : ∀ l : List Sym, ∀ σ ∈ l.reverse, σ ∈ l := by
    intro l σ hσ
    induction l with
    | nil => cases hσ
    | cons a as iha =>
      simp only [List.reverse_cons, List.mem_append, List.mem_singleton] at hσ
      rcases hσ with h1 | rfl
      · exact List.mem_cons_of_mem _ (iha h1)
      · exact List.mem_cons_self _ _
  have hres := hrev bin.reverse (fun σ hσ => hbin σ (hmem_rev bin σ hσ)) d hd
  simpa [List.reverse_reverse] using hres

private theorem split_first_ternary (mid : List Sym)
    (hmid : ∀ σ ∈ mid, σ ≠ .lmark ∧ σ ≠ .rmark) :
    ternaryCount mid = 0 ∨
    ∃ (bin suf : List Sym) (d : Sym),
      (∀ σ ∈ bin, IsBinSym σ = true) ∧
      IsTernSym d = true ∧
      mid = bin ++ [d] ++ suf := by
  induction mid with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    have ha := hmid a (by simp)
    have hrest : ∀ σ ∈ rest, σ ≠ .lmark ∧ σ ≠ .rmark := fun σ hσ => hmid σ (by simp [hσ])
    by_cases htern : IsTernSym a = true
    · exact Or.inr ⟨[], rest, a, (fun _ h => False.elim (List.not_mem_nil _ h)), htern, rfl⟩
    · have ha_bin : IsBinSym a = true := by
        cases a <;> simp_all [IsTernSym, IsBinSym]
      rcases ih hrest with hzero | ⟨bin, suf, d, hbin, hd, rfl⟩
      · left
        have ha_filt : (a == .d0 || a == .d1 || a == .d2) = false := by
          cases a <;> simp_all [IsTernSym]
        simp only [ternaryCount, List.filter_cons, ha_filt, hzero] at hzero ⊢
        exact hzero
      · refine Or.inr ⟨a :: bin, suf, d, ?_, hd, by simp [List.append_assoc]⟩
        intro σ hσ
        simp only [List.mem_cons] at hσ
        rcases hσ with rfl | h'
        · exact ha_bin
        · exact hbin σ h'

private theorem val_steps_X_pub {s t : List Sym} (h : Steps X_rules s t) : Val t = Val s := by
  induction h with
  | refl => rfl
  | tail _ hst ih => rw [val_step_X hst, ih]

private theorem ternaryCount_steps_A {s t : List Sym} (h : Steps A_rules s t) :
    ternaryCount t = ternaryCount s := by
  induction h with
  | refl => rfl
  | tail _ hst ih => rw [ternaryCount_step_A hst, ih]

private theorem stepsStrictCount_of_steps_A {s t : List Sym} (h : Steps A_rules s t) :
    StepsStrictCount B_rules A_rules 0 s t := by
  induction h with
  | refl => exact StepsStrictCount.refl _
  | tail _ hst ih => exact StepsStrictCount.step_weak ih hst

/-- Every canonical string `s` normalizes via `X_rules` in exactly `ternaryCount s` `B_rules`
    steps (plus `A_rules` steps) to a binary canonical string `s'` (`ternaryCount s' = 0`). -/
theorem exists_x_norm_to_binary :
    ∀ n : Nat, ∀ s : List Sym, Canonical s → ternaryCount s = n →
      ∃ s' : List Sym, Canonical s' ∧ ternaryCount s' = 0 ∧ Val s' = Val s ∧
        StepsStrictCount B_rules A_rules n s s' := by
  intro n
  induction n with
  | zero =>
    intro s hc hzero
    exact ⟨s, hc, hzero, rfl, StepsStrictCount.refl s⟩
  | succ n ih =>
    intro s hc hcount
    rcases hc with ⟨mid, hmid, rfl⟩
    have htern_mid : ternaryCount mid = n + 1 := by
      have hlm : ternaryCount [Sym.lmark] = 0 := rfl
      have hrm : ternaryCount [Sym.rmark] = 0 := rfl
      have hsplit : Sym.lmark :: mid ++ [Sym.rmark] = [Sym.lmark] ++ mid ++ [Sym.rmark] := rfl
      have h1 : ternaryCount (.lmark :: mid ++ [.rmark]) = ternaryCount mid := by
        rw [hsplit, ternaryCount_append, ternaryCount_append, hlm, hrm]
        omega
      omega
    rcases split_first_ternary mid hmid with h0 | ⟨bin, suf, d, hbin, hd, rfl⟩
    · omega
    · obtain ⟨d', bin', hd', _, hpush⟩ := push_tern_left_across_bin bin hbin d hd
      have hpush_full : Steps A_rules (.lmark :: (bin ++ [d] ++ suf) ++ [.rmark])
          (.lmark :: ([d'] ++ bin' ++ suf) ++ [.rmark]) := by
        have h1 : Sym.lmark :: (bin ++ [d] ++ suf) ++ [Sym.rmark] =
            [Sym.lmark] ++ (bin ++ [d]) ++ (suf ++ [Sym.rmark]) := by simp [List.append_assoc]
        have h2 : Sym.lmark :: ([d'] ++ bin' ++ suf) ++ [Sym.rmark] =
            [Sym.lmark] ++ ([d'] ++ bin') ++ (suf ++ [Sym.rmark]) := by simp [List.append_assoc]
        rw [h1, h2]
        exact hpush.context [.lmark] (suf ++ [.rmark])
      have hb_ex : ∃ pre : List Sym, { lhs := [.lmark, d'], rhs := .lmark :: pre } ∈ B_rules := by
        cases d' <;> simp [IsTernSym] at hd'
        · exact ⟨[.t], by decide⟩
        · exact ⟨[.f, .f], by decide⟩
        · exact ⟨[.f, .t], by decide⟩
      rcases hb_ex with ⟨pre, hrB⟩
      have hB_step : Step B_rules (.lmark :: ([d'] ++ bin' ++ suf) ++ [.rmark])
          (.lmark :: (pre ++ bin' ++ suf) ++ [.rmark]) := by
        have h1 : Sym.lmark :: ([d'] ++ bin' ++ suf) ++ [Sym.rmark] =
            [] ++ [Sym.lmark, d'] ++ (bin' ++ suf ++ [Sym.rmark]) := by simp [List.append_assoc]
        have h2 : Sym.lmark :: (pre ++ bin' ++ suf) ++ [Sym.rmark] =
            [] ++ (Sym.lmark :: pre) ++ (bin' ++ suf ++ [Sym.rmark]) := by simp [List.append_assoc]
        rw [h1, h2]
        exact Step.mk [] (bin' ++ suf ++ [.rmark]) { lhs := [.lmark, d'], rhs := .lmark :: pre } hrB
      have hB_X : Step X_rules (.lmark :: ([d'] ++ bin' ++ suf) ++ [.rmark])
          (.lmark :: (pre ++ bin' ++ suf) ++ [.rmark]) :=
        hB_step.mono (fun _ hr => List.mem_append_right A_rules hr)
      have hc0 : Canonical (.lmark :: (bin ++ [d] ++ suf) ++ [.rmark]) := ⟨bin ++ [d] ++ suf, hmid, rfl⟩
      have hX_steps : Steps X_rules (.lmark :: (bin ++ [d] ++ suf) ++ [.rmark])
          (.lmark :: (pre ++ bin' ++ suf) ++ [.rmark]) :=
        Steps.tail (hpush_full.mono (fun _ hr => List.mem_append_left B_rules hr)) hB_X
      have hc1 : Canonical (.lmark :: (pre ++ bin' ++ suf) ++ [.rmark]) :=
        canonical_steps_X hc0 hX_steps
      have hv1 : Val (.lmark :: (pre ++ bin' ++ suf) ++ [.rmark]) =
          Val (.lmark :: (bin ++ [d] ++ suf) ++ [.rmark]) :=
        val_steps_X_pub hX_steps
      have hsc_push : StepsStrictCount B_rules A_rules 0
          (.lmark :: (bin ++ [d] ++ suf) ++ [.rmark])
          (.lmark :: ([d'] ++ bin' ++ suf) ++ [.rmark]) :=
        stepsStrictCount_of_steps_A hpush_full
      have hsc_1 : StepsStrictCount B_rules A_rules 1
          (.lmark :: (bin ++ [d] ++ suf) ++ [.rmark])
          (.lmark :: (pre ++ bin' ++ suf) ++ [.rmark]) :=
        StepsStrictCount.step_strict hsc_push hB_step
      have htc_mid : ternaryCount (.lmark :: ([d'] ++ bin' ++ suf) ++ [.rmark]) = n + 1 :=
        (ternaryCount_steps_A hpush_full).trans hcount
      have htc_next : ternaryCount (.lmark :: (pre ++ bin' ++ suf) ++ [.rmark]) = n := by
        have := ternaryCount_step_B hB_step
        omega
      obtain ⟨s', hc', h0', hv', hsc_rest⟩ := ih _ hc1 htc_next
      refine ⟨s', hc', h0', hv'.trans hv1, ?_⟩
      simpa [Nat.add_comm] using stepsStrictCount_trans hsc_1 hsc_rest

private theorem weight_le_of_steps {α : Type} {R : SRS α} (W : List α → Nat)
    (hR : ∀ {s t}, Step R s t → W t ≤ W s) {s t : List α} (h : Steps R s t) :
    W t ≤ W s := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hst ih => exact Nat.le_trans (hR hst) ih

/-- **`◁`-payment lower bound on approximants (`lmark_payment_lower_bound_of_approx`)**:
    for any ranking function `W : List Sym → Nat` proving `RelSN B_rules (DT_rules ++ A_rules)`,
    any normalization of `s1` (`DT ∪ A`-reachable from `s0`) to binary (`ternaryCount s2 = 0`)
    requires `≥ ternaryCount s1` strict `B_rules` drops, forcing `ternaryCount s1 ≤ W s1 ≤ W s0`. -/
theorem lmark_payment_lower_bound_of_approx (W : List Sym → Nat)
    (hB : ∀ {s t}, Step B_rules s t → W t < W s)
    (hDA : ∀ {s t}, Step (DT_rules ++ A_rules) s t → W t ≤ W s)
    {s0 s1 s2 : List Sym} {count : Nat}
    (hreach : Steps (DT_rules ++ A_rules) s0 s1)
    (hnorm : StepsStrictCount B_rules A_rules count s1 s2)
    (hbin : ternaryCount s2 = 0) :
    ternaryCount s1 ≤ count ∧
    ternaryCount s1 + W s2 ≤ W s1 ∧
    W s1 ≤ W s0 := by
  have hcnt := b_steps_ge_ternaryCount_diff hnorm
  rw [hbin, Nat.zero_add] at hcnt
  have hA_weak : ∀ {a b}, Step A_rules a b → W b ≤ W a := fun hab =>
    hDA (hab.mono (fun _ hr => List.mem_append_right DT_rules hr))
  have hdrop := weight_drop_of_stepsStrictCount W hB hA_weak hnorm
  have hle_DA := weight_le_of_steps W hDA hreach
  exact ⟨hcnt, by omega, hle_DA⟩

private theorem steps_of_stepsCount {α : Type} {R1 R2 R : SRS α} (h2 : ∀ r ∈ R2, r ∈ R)
    {c : Nat} {s t : List α} (h : StepsCount R1 R2 c s t) : Steps R s t := by
  induction h with
  | refl => exact Steps.refl _
  | step_weak _ hs ih => exact Steps.tail ih (hs.mono h2)
  | step_strict _ hs _ ih => exact Steps.tail ih (hs.mono h2)

/-- **`B_rules` payment theorem (`b_rule_payment_required_in_rel_B`)**:
    Along `approxNeg1 k` (`Val = 2^(k+1) - 1`) `→*` `◁ d2^k ▷` (`Val = 2·3^k - 1`, `0` `B`-steps)
    in `DT_rules ++ A_rules`, normalizing `◁ d2^k ▷` to binary executes `≥ k` `B_rules` steps,
    forcing `k ≤ W (◁ d2^k ▷) ≤ W (approxNeg1 k)` for every `W` orienting `RelSN B (DT ∪ A)`. -/
theorem b_rule_payment_required_in_rel_B (W : List Sym → Nat)
    (hB : ∀ {s t}, Step B_rules s t → W t < W s)
    (hDA : ∀ {s t}, Step (DT_rules ++ A_rules) s t → W t ≤ W s)
    (k : Nat) :
    let s0 := approxNeg1 k
    let s1 := [.lmark] ++ List.replicate k .d2 ++ [.rmark]
    Val s0 = 2 ^ (k + 1) - 1 ∧
    Val s1 = 2 * 3 ^ k - 1 ∧
    Steps (DT_rules ++ A_rules) s0 s1 ∧
    (∃ s2 : List Sym, Canonical s2 ∧ ternaryCount s2 = 0 ∧ Val s2 = Val s1 ∧
      StepsStrictCount B_rules A_rules k s1 s2 ∧ StepsCount B_rules X_rules k s1 s2) ∧
    (∀ count s2, StepsStrictCount B_rules A_rules count s1 s2 → ternaryCount s2 = 0 → k ≤ count) ∧
    k ≤ W s1 ∧ W s1 ≤ W s0 := by
  intro s0 s1
  have hsub : ∀ r ∈ srsDiff T_rules B_rules, r ∈ DT_rules ++ A_rules := by decide
  have hsteps_DA : Steps (DT_rules ++ A_rules) s0 s1 :=
    steps_of_stepsCount hsub (neg1_srs_exact_steps_T_noB k)
  have hc1 : Canonical s1 := by
    refine ⟨List.replicate k .d2, fun σ hσ => ?_, by simp [s1]⟩
    have := List.eq_of_mem_replicate hσ
    subst this
    exact ⟨by decide, by decide⟩
  have htern1 : ternaryCount s1 = k := by
    simp only [s1, ternaryCount, List.cons_append, List.filter_cons, List.filter_append]
    have hfilt : (List.replicate k Sym.d2).filter (fun σ => σ == .d0 || σ == .d1 || σ == .d2) =
        List.replicate k Sym.d2 := by
      clear hsteps_DA hc1
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, List.filter_cons, ih]
    simp [hfilt]
  obtain ⟨s2, hc2, h02, hv2, hnorm2⟩ := exists_x_norm_to_binary k s1 hc1 htern1
  have hnorm2_sc : StepsCount B_rules X_rules k s1 s2 :=
    hnorm2.toStepsCount (fun _ hr => List.mem_append_right A_rules hr)
      (fun _ hr => List.mem_append_left B_rules hr)
  have hpay := lmark_payment_lower_bound_of_approx W hB hDA hsteps_DA hnorm2 h02
  refine ⟨val_approxNeg1 k, val_d2_rep k, hsteps_DA,
    ⟨s2, hc2, h02, hv2, hnorm2, hnorm2_sc⟩, ?_, ?_, hpay.2.2⟩
  · intro count s2' hnorm' hbin'
    have hcnt := b_steps_ge_ternaryCount_diff hnorm'
    omega
  · omega

/-- Valid walk inside a residue sector `inS` along `succs`. -/
def WalkInSector (succs : Nat → List Nat) (inS : Nat → Bool) : List Nat → Prop
  | [] => False
  | [u] => inS u = true
  | u :: v :: rest => inS u = true ∧ v ∈ succs u ∧ WalkInSector succs inS (v :: rest)

private theorem walkInSector_append {succs : Nat → List Nat} {inS : Nat → Bool}
    {w1 w2 : List Nat} {u : Nat}
    (hw1 : WalkInSector succs inS (w1 ++ [u]))
    (hw2 : WalkInSector succs inS (u :: w2)) :
    WalkInSector succs inS (w1 ++ u :: w2) := by
  induction w1 with
  | nil => exact hw2
  | cons a rest ih =>
    cases rest with
    | nil =>
      change WalkInSector succs inS [a, u] at hw1
      change WalkInSector succs inS (a :: u :: w2)
      exact ⟨hw1.1, hw1.2.1, hw2⟩
    | cons b bs =>
      simp only [List.cons_append] at hw1 ⊢
      exact ⟨hw1.1, hw1.2.1, ih hw1.2.2⟩

private def concatClosedWalks (w0 w1 : List Nat) : List Bool → List Nat
  | [] => []
  | b :: bs => (if b then w1 else w0) ++ concatClosedWalks w0 w1 bs

private theorem concatClosedWalks_length (w0 w1 : List Nat) (L : Nat)
    (hw0 : w0.length = L) (hw1 : w1.length = L) (bs : List Bool) :
    (concatClosedWalks w0 w1 bs).length = bs.length * L := by
  induction bs with
  | nil => simp [concatClosedWalks]
  | cons b bs ih =>
    simp only [concatClosedWalks, List.length_append, List.length_cons, ih, Nat.succ_mul]
    cases b <;> simp [hw0, hw1, Nat.add_comm]

private theorem concatClosedWalks_inj (w0 w1 : List Nat) (L : Nat)
    (hw0 : w0.length = L) (hw1 : w1.length = L) (hne : w0 ≠ w1) :
    ∀ bs1 bs2 : List Bool, bs1.length = bs2.length →
      concatClosedWalks w0 w1 bs1 = concatClosedWalks w0 w1 bs2 → bs1 = bs2 := by
  intro bs1
  induction bs1 with
  | nil =>
    intro bs2 hlen _
    cases bs2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b1 bs1 ih =>
    intro bs2 hlen heq
    cases bs2 with
    | nil => simp at hlen
    | cons b2 bs2 =>
      simp only [concatClosedWalks] at heq
      have hlen_prefix : (if b1 then w1 else w0).length = (if b2 then w1 else w0).length := by
        cases b1 <;> cases b2 <;> simp [hw0, hw1]
      have htake := congrArg (List.take (if b1 then w1 else w0).length) heq
      rw [List.take_left' rfl, hlen_prefix, List.take_left' rfl] at htake
      have hb : b1 = b2 := by
        cases b1 <;> cases b2 <;> simp at htake
        · rfl
        · exact False.elim (hne htake)
        · exact False.elim (hne htake.symm)
        · rfl
      subst hb
      have htail := List.append_cancel_left heq
      congr 1
      exact ih bs2 (by simp at hlen; omega) htail

private theorem walkInSector_last {succs : Nat → List Nat} {inS : Nat → Bool}
    (w : List Nat) (u : Nat) (hw : WalkInSector succs inS (w ++ [u])) :
    inS u = true := by
  induction w with
  | nil => exact hw
  | cons a rest ih =>
    cases rest with
    | nil => exact ih hw.2.2
    | cons b bs => exact ih hw.2.2

private theorem concatClosedWalks_head (u0 : Nat) (w0 w1 : List Nat)
    (hw0_head : w0.head? = some u0) (hw1_head : w1.head? = some u0) (bs : List Bool) :
    ∃ rest, concatClosedWalks w0 w1 bs ++ [u0] = u0 :: rest := by
  cases bs with
  | nil => exact ⟨[], rfl⟩
  | cons b bs =>
    cases b with
    | false =>
      cases w0 with
      | nil => simp at hw0_head
      | cons a as =>
        simp only [List.head?_cons] at hw0_head
        injection hw0_head with ha
        rcases ha with rfl
        exact ⟨as ++ concatClosedWalks (a :: as) w1 bs ++ [a], by simp [concatClosedWalks, List.append_assoc]⟩
    | true =>
      cases w1 with
      | nil => simp at hw1_head
      | cons a as =>
        simp only [List.head?_cons] at hw1_head
        injection hw1_head with ha
        rcases ha with rfl
        exact ⟨as ++ concatClosedWalks w0 (a :: as) bs ++ [a], by simp [concatClosedWalks, List.append_assoc]⟩

private theorem walkInSector_concat {succs : Nat → List Nat} {inS : Nat → Bool}
    (u0 : Nat) (w0 w1 : List Nat)
    (hw0_head : w0.head? = some u0) (hw1_head : w1.head? = some u0)
    (hw0 : WalkInSector succs inS (w0 ++ [u0]))
    (hw1 : WalkInSector succs inS (w1 ++ [u0]))
    (bs : List Bool) :
    WalkInSector succs inS (concatClosedWalks w0 w1 bs ++ [u0]) := by
  induction bs with
  | nil =>
    simp only [concatClosedWalks, List.nil_append]
    exact walkInSector_last w0 u0 hw0
  | cons b bs ih =>
    simp only [concatClosedWalks, List.append_assoc]
    obtain ⟨rest, hrest⟩ := concatClosedWalks_head u0 w0 w1 hw0_head hw1_head bs
    rw [hrest]
    rw [hrest] at ih
    cases b with
    | false => exact walkInSector_append hw0 ih
    | true => exact walkInSector_append hw1 ih

private theorem nodup_filter_pub {α : Type} (p : α → Bool) {xs : List α} (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases hp : p x
    · exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

private theorem nodup_append_pub {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hd : ∀ x ∈ l1, ∀ y ∈ l2, x ≠ y) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons a as ih =>
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h1.2 (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩
    rcases List.mem_append.mp hm with hm1 | hm2
    · exact h1.1 hm1
    · exact hd a (List.mem_cons_self _ _) a hm2 rfl

private theorem nodup_map_of_inj_on {α β : Type} (f : α → β) {xs : List α} (h : xs.Nodup)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    have heq := hinj y (List.mem_cons_of_mem _ hy) a (List.mem_cons_self _ _) hfy
    subst heq
    exact h.1 hy

private theorem pigeonhole_fin {α : Type} {k : Nat} (f : α → Fin k) (xs : List α)
    (hnodup : xs.Nodup) (hlt : k < xs.length) :
    ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ f x = f y := by
  have hnat : ∀ (m : Nat) (g : α → Nat) (xs : List α),
      xs.Nodup → (∀ x ∈ xs, g x < m) → m < xs.length →
      ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ g x = g y := by
    intro m
    induction m with
    | zero =>
      intro g xs _ hlt_g hlen
      cases xs with
      | nil => simp at hlen
      | cons x _ => exact False.elim (Nat.not_lt_zero _ (hlt_g x (by simp)))
    | succ m ih =>
      intro g xs hnd hlt_g hlen
      let xs_m := xs.filter (fun x => decide (g x = m))
      let xs_rest := xs.filter (fun x => !decide (g x = m))
      by_cases hge2 : 2 ≤ xs_m.length
      · cases hm_eq : xs_m with
        | nil => rw [hm_eq] at hge2; simp at hge2
        | cons x rest =>
          cases rest with
          | nil => rw [hm_eq] at hge2; simp at hge2
          | cons y _ =>
            have hx_m : x ∈ xs_m := by rw [hm_eq]; simp
            have hy_m : y ∈ xs_m := by rw [hm_eq]; simp
            have hx_xs : x ∈ xs := (List.mem_filter.mp hx_m).1
            have hy_xs : y ∈ xs := (List.mem_filter.mp hy_m).1
            have hgx : g x = m := of_decide_eq_true (List.mem_filter.mp hx_m).2
            have hgy : g y = m := of_decide_eq_true (List.mem_filter.mp hy_m).2
            have hnd_m : xs_m.Nodup := nodup_filter_pub _ hnd
            rw [hm_eq, List.nodup_cons] at hnd_m
            have hne : x ≠ y := fun h => hnd_m.1 (h ▸ by simp)
            exact ⟨x, hx_xs, y, hy_xs, hne, hgx.trans hgy.symm⟩
      · have hle1 : xs_m.length ≤ 1 := by omega
        have hsum : xs_m.length + xs_rest.length = xs.length := by
          clear hge2 hle1 hnd hlt_g hlen ih
          induction xs with
          | nil => simp [xs_m, xs_rest]
          | cons z zs ihz =>
            simp only [xs_m, xs_rest, List.filter_cons]
            by_cases hz : g z = m
            · simp [hz]; omega
            · simp [hz]; omega
        have hlt_rest : m < xs_rest.length := by omega
        have hnd_rest : xs_rest.Nodup := nodup_filter_pub _ hnd
        have hlt_g_rest : ∀ x ∈ xs_rest, g x < m := by
          intro x hx
          have hx_f := List.mem_filter.mp hx
          have hxm := hlt_g x hx_f.1
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hx_f
          omega
        obtain ⟨x, hx, y, hy, hne, heqg⟩ := ih g xs_rest hnd_rest hlt_g_rest hlt_rest
        exact ⟨x, (List.mem_filter.mp hx).1, y, (List.mem_filter.mp hy).1, hne, heqg⟩
  obtain ⟨x, hx, y, hy, hne, hval⟩ :=
    hnat k (fun x => (f x).val) xs hnodup (fun x _ => (f x).isLt) hlt
  exact ⟨x, hx, y, hy, hne, Fin.ext hval⟩

private def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allBoolLists m).map (false :: ·) ++ (allBoolLists m).map (true :: ·)

private theorem allBoolLists_length (m : Nat) : (allBoolLists m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [allBoolLists, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

private theorem allBoolLists_mem_length (m : Nat) :
    ∀ bs ∈ allBoolLists m, bs.length = m := by
  induction m with
  | zero =>
    intro bs hbs
    simp only [allBoolLists, List.mem_singleton] at hbs
    subst hbs; rfl
  | succ m ih =>
    intro bs hbs
    simp only [allBoolLists, List.mem_append, List.mem_map] at hbs
    rcases hbs with ⟨bs', hbs', rfl⟩ | ⟨bs', hbs', rfl⟩ <;> simp [ih bs' hbs']

private theorem allBoolLists_nodup (m : Nat) : (allBoolLists m).Nodup := by
  induction m with
  | zero => simp [allBoolLists]
  | succ m ih =>
    simp only [allBoolLists]
    refine nodup_append_pub ?_ ?_ ?_
    · exact nodup_map_of_inj_on (false :: ·) ih (fun _ _ _ _ h => by injection h)
    · exact nodup_map_of_inj_on (true :: ·) ih (fun _ _ _ _ h => by injection h)
    · intro a ha b hb heq
      simp only [List.mem_map] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, rfl⟩
      cases heq

/-- **Exponential sector branching (`sector_lambda_branching_count`)**:
    Two distinct equal-length closed walks `w0 ≠ w1` (`|w0| = |w1| = L ≥ 1`) at `u0` in sector
    `inS` generate `2 ^ m` distinct valid walks of length `m * L + 1` (`m * L` transitions),
    and force state collisions in every finite automaton `Fin k` once `k < 2 ^ m`. -/
theorem sector_lambda_branching_count (succs : Nat → List Nat) (inS : Nat → Bool)
    (u0 : Nat) (w0 w1 : List Nat) (L : Nat) (_hL : 0 < L)
    (hw0_len : w0.length = L) (hw1_len : w1.length = L) (hne : w0 ≠ w1)
    (hw0_head : w0.head? = some u0) (hw1_head : w1.head? = some u0)
    (hw0 : WalkInSector succs inS (w0 ++ [u0]))
    (hw1 : WalkInSector succs inS (w1 ++ [u0]))
    (m : Nat) :
    (∃ walks : List (List Nat),
      walks.length = 2 ^ m ∧ walks.Nodup ∧
      ∀ w ∈ walks, w.length = m * L + 1 ∧ WalkInSector succs inS w) ∧
    (∀ (k : Nat), k < 2 ^ m → ∀ (act : Sym → Fin k → Fin k) (symMap : Nat → Sym)
      (q0 : Fin k),
      ∃ p1 p2 : List Nat,
        p1.length = m * L + 1 ∧ p2.length = m * L + 1 ∧
        WalkInSector succs inS p1 ∧ WalkInSector succs inS p2 ∧
        p1 ≠ p2 ∧ evalState act (p1.map symMap) q0 = evalState act (p2.map symMap) q0) := by
  let enc : List Bool → List Nat := fun bs => concatClosedWalks w0 w1 bs ++ [u0]
  have henc_inj : ∀ bs1 bs2, bs1.length = m → bs2.length = m → enc bs1 = enc bs2 → bs1 = bs2 := by
    intro bs1 bs2 hb1 hb2 heq
    have hfront := List.append_cancel_right heq
    exact concatClosedWalks_inj w0 w1 L hw0_len hw1_len hne bs1 bs2 (hb1.trans hb2.symm) hfront
  let walks := (allBoolLists m).map enc
  have hnodup_w : walks.Nodup :=
    nodup_map_of_inj_on enc (allBoolLists_nodup m) (fun bs1 hb1 bs2 hb2 heq =>
      henc_inj bs1 bs2 (allBoolLists_mem_length m bs1 hb1)
        (allBoolLists_mem_length m bs2 hb2) heq)
  refine ⟨⟨walks, by simp [walks, allBoolLists_length], hnodup_w, fun w hw => ?_⟩, ?_⟩
  · simp only [walks, List.mem_map] at hw
    obtain ⟨bs, hbs, rfl⟩ := hw
    refine ⟨?_, walkInSector_concat u0 w0 w1 hw0_head hw1_head hw0 hw1 bs⟩
    simp only [enc, List.length_append, List.length_cons, List.length_nil]
    rw [concatClosedWalks_length w0 w1 L hw0_len hw1_len bs, allBoolLists_mem_length m bs hbs]
  · intro k hk act symMap q0
    obtain ⟨p1, hp1, p2, hp2, hpne, hfeq⟩ :=
      pigeonhole_fin (fun w => evalState act (w.map symMap) q0) walks hnodup_w
        (by simpa [walks, allBoolLists_length] using hk)
    simp only [walks, List.mem_map] at hp1 hp2
    obtain ⟨bs1, hbs1, rfl⟩ := hp1
    obtain ⟨bs2, hbs2, rfl⟩ := hp2
    have hl1 : (enc bs1).length = m * L + 1 := by
      simp [enc, concatClosedWalks_length w0 w1 L hw0_len hw1_len bs1,
        allBoolLists_mem_length m bs1 hbs1]
    have hl2 : (enc bs2).length = m * L + 1 := by
      simp [enc, concatClosedWalks_length w0 w1 L hw0_len hw1_len bs2,
        allBoolLists_mem_length m bs2 hbs2]
    exact ⟨enc bs1, enc bs2, hl1, hl2,
      walkInSector_concat u0 w0 w1 hw0_head hw1_head hw0 hw1 bs1,
      walkInSector_concat u0 w0 w1 hw0_head hw1_head hw0 hw1 bs2,
      hpne, hfeq⟩

private def avoid3Mod8 (r : Nat) : Bool := decide (r % 8 = 3)

/-- **`λ > 1` sector branching dependence (`sector_lambda_branching_requirement`)**:
    1. On `TOdd8_no3` (`avoid3Mod8`), the sector `{0, 1, 2, 4, 5}` admits two distinct
       equal-length closed walks (`[0, 0, 0, 0]` and `[0, 4, 2, 5]`) of length `L = 4` at `0`
       avoiding `3 mod 8`, generating `2 ^ m` distinct valid `4*m`-step trajectories (`λ > 1`)
       and forcing state collisions in every `Fin k` automaton (`k < 2 ^ m`).
    2. Positive contrast: `SN TOdd8_no3_rules` holds (`sn_TOdd8_no3`), showing `λ > 1` alone
       does not prevent termination when `-1` (`7 mod 8`) is isolated.
    3. Coupling necessity: any `NatRuleCert` orienting `dtPart (T \ B)` strictly over `A_rules`
       cannot be shift-invariant on `[.t]` (`¬ ShiftInvariantBlock cert [.t]`) and must grow
       at least linearly (`k ≤ head!(eval approxNeg1 k)`). -/
theorem sector_lambda_branching_requirement :
    (∀ m : Nat,
      (∃ walks : List (List Nat),
        walks.length = 2 ^ m ∧ walks.Nodup ∧
        ∀ w ∈ walks, w.length = m * 4 + 1 ∧
          WalkInSector (tModSuccs 4) (fun r => !avoid3Mod8 r) w) ∧
      (∀ (k : Nat), k < 2 ^ m → ∀ (act : Sym → Fin k → Fin k) (symMap : Nat → Sym)
        (q0 : Fin k),
        ∃ p1 p2 : List Nat,
          p1.length = m * 4 + 1 ∧ p2.length = m * 4 + 1 ∧
          WalkInSector (tModSuccs 4) (fun r => !avoid3Mod8 r) p1 ∧
          WalkInSector (tModSuccs 4) (fun r => !avoid3Mod8 r) p2 ∧
          p1 ≠ p2 ∧ evalState act (p1.map symMap) q0 = evalState act (p2.map symMap) q0)) ∧
    SN TOdd8_no3_rules ∧
    (∀ (cert : NatRuleCert Sym) (R1 R2 : SRS Sym),
      checkNatRel cert allSyms R1 R2 = true →
      (∀ r ∈ dtPart (srsDiff T_rules B_rules), r ∈ R1) →
      (∀ r ∈ A_rules, r ∈ R1 ∨ r ∈ R2) →
      (∀ k : Nat, k ≤ (evalNatStr cert (approxNeg1 k) (zeroVec cert.dim)).head!) ∧
      ¬ ShiftInvariantBlock cert [.t]) := by
  have hw0 : WalkInSector (tModSuccs 4) (fun r => !avoid3Mod8 r) ([0, 0, 0, 0] ++ [0]) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, (by decide : (!avoid3Mod8 0 = true))⟩
  have hw1 : WalkInSector (tModSuccs 4) (fun r => !avoid3Mod8 r) ([0, 4, 2, 5] ++ [0]) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, (by decide : (!avoid3Mod8 0 = true))⟩
  refine ⟨fun m => sector_lambda_branching_count (tModSuccs 4) (fun r => !avoid3Mod8 r)
      0 [0, 0, 0, 0] [0, 4, 2, 5] 4 (by decide) rfl rfl (by decide) rfl rfl hw0 hw1 m,
    sn_TOdd8_no3,
    fun cert R1 R2 hchk hdt hA => nat_cert_growth_necessary_of_neg1 cert R1 R2 hchk hdt hA⟩

/-! ## Section 4: `No-Go #11a–#11c` (`[THEOREM / LEAN]`) -/

private theorem stepsCount_to_seq {α : Type} {R1 R2 : SRS α} {c : Nat} {s t : List α}
    (h : StepsCount R1 R2 c s t) :
    ∃ (L : Nat) (f : Nat → List α), c ≤ L ∧ f 0 = s ∧ f L = t ∧
      ∀ i, i < L → Step R2 (f i) (f (i + 1)) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ => _, Nat.le_refl 0, rfl, rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | @step_weak K u v w _ hvw ih =>
    obtain ⟨L, f, hcL, hf0, hfL, hfstep⟩ := ih
    refine ⟨L + 1, fun i => if i ≤ L then f i else w, by omega, by simp [hf0],
      by simp [Nat.not_succ_le_self], fun i hi => ?_⟩
    by_cases hlt : i < L
    · have hi1 : i ≤ L := Nat.le_of_lt hlt
      have hi2 : i + 1 ≤ L := hlt
      simp only [hi1, hi2, ↓reduceIte]
      exact hfstep i hlt
    · have hieq : i = L := by omega
      subst hieq
      simp only [Nat.le_refl, Nat.not_succ_le_self, ↓reduceIte, hfL]
      exact hvw
  | @step_strict K u v w _ hvw _ ih =>
    obtain ⟨L, f, hcL, hf0, hfL, hfstep⟩ := ih
    refine ⟨L + 1, fun i => if i ≤ L then f i else w, by omega, by simp [hf0],
      by simp [Nat.not_succ_le_self], fun i hi => ?_⟩
    by_cases hlt : i < L
    · have hi1 : i ≤ L := Nat.le_of_lt hlt
      have hi2 : i + 1 ≤ L := hlt
      simp only [hi1, hi2, ↓reduceIte]
      exact hfstep i hlt
    · have hieq : i = L := by omega
      subst hieq
      simp only [Nat.le_refl, Nat.not_succ_le_self, ↓reduceIte, hfL]
      exact hvw

private theorem nogo11a_arith_gap (C offset : Nat) :
    C * ((2 * C + 2 * offset + 6) + 2) <
      ((2 * C + 2 * offset + 6) - offset) * ((2 * C + 2 * offset + 6) - offset + 1) / 2 := by
  let k := 2 * C + 2 * offset + 6
  let m := k - offset
  have hm_eq : m = 2 * C + offset + 6 := by dsimp [m, k]; omega
  have hk_eq : k + 2 = m + (offset + 2) := by dsimp [m, k]; omega
  have hmul_le : 2 * C * (offset + 2) ≤ m * (offset + 6) := by
    apply Nat.mul_le_mul <;> omega
  have hm_sq : m * (m + 1) = m * m + m := by rw [Nat.mul_add, Nat.mul_one]
  have hm_decomp : m * m = (2 * C) * m + (offset + 6) * m := by
    calc m * m = (2 * C + (offset + 6)) * m := congrArg (· * m) (by dsimp [m, k]; omega)
      _ = (2 * C) * m + (offset + 6) * m := Nat.add_mul _ _ _
  have h1 : 2 * C * (k + 2) + 2 ≤ m * (m + 1) := by
    rw [hk_eq, Nat.mul_add, hm_sq, hm_decomp]
    have hcomm : (offset + 6) * m = m * (offset + 6) := Nat.mul_comm _ _
    rw [hcomm]
    omega
  have hdiv : ∀ a b : Nat, 2 * a + 2 ≤ b → a < b / 2 := fun a b h => by omega
  exact hdiv (C * (k + 2)) (m * (m + 1)) (by simpa [Nat.mul_assoc] using h1)

private theorem nogo11a_of_quad_derivation (R : SRS Sym) (offset : Nat)
    (hderiv : ∀ k : Nat, offset ≤ k →
      ∃ L : Nat, (k - offset) * (k - offset + 1) / 2 ≤ L ∧
        ∃ f : Nat → List Sym, f 0 = approxNeg1 k ∧
          ∀ i, i < L → Step R (f i) (f (i + 1)))
    (cert : ArcticRuleCert Sym) (hchk : checkArcticFull cert allSyms R = true) :
    False := by
  obtain ⟨C, _, hbound⟩ := arctic_full_linear_derivational_bound cert allSyms R allSyms_complete hchk
  let k := 2 * C + 2 * offset + 6
  have hk : offset ≤ k := by dsimp [k]; omega
  obtain ⟨L, hL_ge, f, hf0, hfstep⟩ := hderiv k hk
  have hlen : (approxNeg1 k).length = k + 2 := by simp [approxNeg1]
  have hL_le := hbound (approxNeg1 k) L f hf0 hfstep
  rw [hlen] at hL_le
  have hgap := nogo11a_arith_gap C offset
  change C * (k + 2) < (k - offset) * (k - offset + 1) / 2 at hgap
  omega

/-- **`No-Go #11a` (`T_rules`)**:
    No full extended `ArcticRuleCert` of ANY dimension `d ≥ 1` (regardless of `◁` vector)
    can certify `T_rules`. -/
theorem nogo11a_no_arctic_full_T (cert : ArcticRuleCert Sym) :
    checkArcticFull cert allSyms T_rules = false := by
  cases hchk : checkArcticFull cert allSyms T_rules
  · rfl
  · exfalso
    refine nogo11a_of_quad_derivation T_rules 0 (fun k _ => ?_) cert hchk
    have hsc := stepsCount_mono (fun _ h => srsDiff_sub T_rules B_rules _ h)
      (fun _ h => srsDiff_sub T_rules B_rules _ h) (neg1_srs_exact_steps_T_noB k)
    obtain ⟨L, f, hge, hf0, _, hfstep⟩ := stepsCount_to_seq hsc
    exact ⟨L, by simpa using hge, f, hf0, hfstep⟩

/-- **`No-Go #11a` (`TOdd8_no1_rules`)**:
    No full extended `ArcticRuleCert` of ANY dimension `d ≥ 1` can certify `TOdd8_no1_rules`. -/
theorem nogo11a_no_arctic_full_TOdd8_no1 (cert : ArcticRuleCert Sym) :
    checkArcticFull cert allSyms TOdd8_no1_rules = false := by
  cases hchk : checkArcticFull cert allSyms TOdd8_no1_rules
  · rfl
  · exfalso
    refine nogo11a_of_quad_derivation TOdd8_no1_rules 3 (fun k hk => ?_) cert hchk
    have hsc := stepsCount_mono (fun _ h => srsDiff_sub TOdd8_no1_rules B_rules _ h)
      (fun _ h => srsDiff_sub TOdd8_no1_rules B_rules _ h) (neg1_srs_shadowing_TOdd8_no1 k hk).2.1
    obtain ⟨L, f, hge, hf0, _, hfstep⟩ := stepsCount_to_seq hsc
    have hmul_le : (k - 3) * (k - 3 + 1) ≤ (k - 2) * (k - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hquad_le : (k - 3) * (k - 3 + 1) / 2 ≤ (k - 2) * (k - 1) / 2 := by omega
    exact ⟨L, Nat.le_trans hquad_le hge, f, hf0, hfstep⟩

/-- **`No-Go #11a` (`S_without_0_rules`)**:
    No full extended `ArcticRuleCert` of ANY dimension `d ≥ 1` can certify `S_without_0_rules`. -/
theorem nogo11a_no_arctic_full_S_without_0 (cert : ArcticRuleCert Sym) :
    checkArcticFull cert allSyms S_without_0_rules = false := by
  cases hchk : checkArcticFull cert allSyms S_without_0_rules
  · rfl
  · exfalso
    refine nogo11a_of_quad_derivation S_without_0_rules 0 (fun k _ => ?_) cert hchk
    have hsc := neg1_srs_exact_steps_generic S_without_0_rules (by decide) (by decide) k
    obtain ⟨L, f, hge, hf0, _, hfstep⟩ := stepsCount_to_seq hsc
    exact ⟨L, by simpa using hge, f, hf0, hfstep⟩

private theorem ceven8_no0_quad_steps (k : Nat) (hk : 2 ≤ k) :
    ∃ L : Nat, (k - 2) * (k - 1) / 2 ≤ L ∧
      StepsCount CEven8_no0_rules CEven8_no0_rules L (approxNeg1 k)
        ([.lmark] ++ List.replicate (k - 2) .d2 ++ [.t, .t, .rmark]) := by
  let R := CEven8_no0_rules
  have hr1 : { lhs := [.t, .rmark], rhs := [.d2, .f, .rmark] } ∈ R := by decide
  have hr2 : { lhs := [.t, .d2], rhs := [.d2, .t] } ∈ R := by decide
  have hr3 : { lhs := [.t, .t, .f, .rmark], rhs := [.t, .t, .rmark] } ∈ R := by decide
  have hloop : ∀ m, m ≤ k - 2 →
      StepsCount R R (m * (m + 1) / 2) (approxNeg1 k)
        ([.lmark] ++ List.replicate (k - 2 - m) .t ++ List.replicate m .d2 ++ [.t, .t, .rmark]) := by
    intro m hm
    induction m with
    | zero =>
      have hk2 : List.replicate (k - 2) Sym.t ++ [.t, .t, .rmark] = List.replicate k .t ++ [.rmark] := by
        have hk_eq : k = (k - 2) + 2 := by omega
        have hrep : ∀ n : Nat, List.replicate (n + 2) Sym.t = List.replicate n Sym.t ++ [.t, .t] := by
          intro n
          rw [replicate_succ_r, replicate_succ_r, List.append_assoc]
          rfl
        have hrep_k : List.replicate k Sym.t = List.replicate (k - 2) Sym.t ++ [.t, .t] := by
          calc List.replicate k Sym.t
              = List.replicate (k - 2 + 2) Sym.t := congrArg (fun x => List.replicate x Sym.t) hk_eq
            _ = List.replicate (k - 2) Sym.t ++ [.t, .t] := hrep (k - 2)
        rw [hrep_k, List.append_assoc]
        rfl
      simp only [Nat.zero_mul, Nat.zero_div, Nat.sub_zero, List.replicate_zero, List.append_nil, List.append_assoc]
      rw [hk2]
      exact StepsCount.refl _
    | succ m ih =>
      have ih' := ih (by omega)
      have hkm : k - 2 - m = (k - 2 - (m + 1)) + 1 := by omega
      let sA : List Sym := [.lmark] ++ List.replicate (k - 2 - m) .t ++ List.replicate m .d2 ++ [.t, .t, .rmark]
      let sB : List Sym := [.lmark] ++ List.replicate (k - 2 - m) .t ++ List.replicate m .d2 ++ [.t, .d2, .f, .rmark]
      let sC : List Sym := [.lmark] ++ List.replicate (k - 2 - m) .t ++ List.replicate (m + 1) .d2 ++ [.t, .f, .rmark]
      let sD : List Sym := [.lmark] ++ List.replicate (k - 2 - (m + 1)) .t ++ List.replicate (m + 1) .d2 ++ [.t, .t, .f, .rmark]
      let sE : List Sym := [.lmark] ++ List.replicate (k - 2 - (m + 1)) .t ++ List.replicate (m + 1) .d2 ++ [.t, .t, .rmark]
      have st1 : Step R sA sB := by
        have h1 : sA = ([.lmark] ++ List.replicate (k - 2 - m) .t ++ List.replicate m .d2 ++ [.t]) ++
            [.t, .rmark] ++ [] := by simp [sA, List.append_assoc]
        have h2 : sB = ([.lmark] ++ List.replicate (k - 2 - m) .t ++ List.replicate m .d2 ++ [.t]) ++
            [.d2, .f, .rmark] ++ [] := by simp [sB, List.append_assoc]
        rw [h1, h2]
        exact Step.mk _ [] _ hr1
      have st2 : Step R sB sC := by
        have h1 : sB = ([.lmark] ++ List.replicate (k - 2 - m) .t ++ List.replicate m .d2) ++
            [.t, .d2] ++ [.f, .rmark] := by simp [sB, List.append_assoc]
        have h2 : sC = ([.lmark] ++ List.replicate (k - 2 - m) .t ++ List.replicate m .d2) ++
            [.d2, .t] ++ [.f, .rmark] := by
          simp only [sC, replicate_succ_r, List.append_assoc]
          rfl
        rw [h1, h2]
        exact Step.mk _ [.f, .rmark] _ hr2
      have st3 : StepsCount R R (m + 1) sC sD := by
        have h1 : sC = ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t) ++
            ([.t] ++ List.replicate (m + 1) .d2) ++ [.t, .f, .rmark] := by
          simp only [sC, hkm, replicate_succ_r, List.append_assoc]
        have h2 : sD = ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t) ++
            (List.replicate (m + 1) .d2 ++ [.t]) ++ [.t, .f, .rmark] := by
          simp [sD, List.append_assoc]
        rw [h1, h2]
        exact stepsCount_context ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t) [.t, .f, .rmark]
          (stepsCount_push_t_d2Rep hr2 (m + 1))
      have st4 : Step R sD sE := by
        have h1 : sD = ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t ++ List.replicate (m + 1) .d2) ++
            [.t, .t, .f, .rmark] ++ [] := by simp [sD, List.append_assoc]
        have h2 : sE = ([.lmark] ++ List.replicate (k - 2 - (m + 1)) .t ++ List.replicate (m + 1) .d2) ++
            [.t, .t, .rmark] ++ [] := by simp [sE, List.append_assoc]
        rw [h1, h2]
        exact Step.mk _ [] _ hr3
      have hround' : StepsCount R R (m + 1) sA sE := by
        have hs1 : StepsCount R R 0 sA sB := StepsCount.step_weak (StepsCount.refl sA) st1
        have hs2 : StepsCount R R 0 sA sC := StepsCount.step_weak hs1 st2
        have hs3 := stepsCount_trans hs2 st3
        simpa [Nat.zero_add] using StepsCount.step_weak hs3 st4
      have hcomb' := stepsCount_trans ih' hround'
      have hcnt' : m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 1 + 1) / 2 := tri_succ m
      rwa [hcnt'] at hcomb'
  have hfin := hloop (k - 2) (Nat.le_refl _)
  have hsub : k - 2 + 1 = k - 1 := by omega
  rw [hsub] at hfin
  exact ⟨(k - 2) * (k - 1) / 2, Nat.le_refl _, by simpa using hfin⟩

/-- **`No-Go #11a` (`CEven8_no0_rules`)**:
    No full extended `ArcticRuleCert` of ANY dimension `d ≥ 1` can certify `CEven8_no0_rules`. -/
theorem nogo11a_no_arctic_full_CEven8_no0 (cert : ArcticRuleCert Sym) :
    checkArcticFull cert allSyms CEven8_no0_rules = false := by
  cases hchk : checkArcticFull cert allSyms CEven8_no0_rules
  · rfl
  · exfalso
    refine nogo11a_of_quad_derivation CEven8_no0_rules 2 (fun k hk => ?_) cert hchk
    obtain ⟨L, hge, hsc⟩ := ceven8_no0_quad_steps k hk
    obtain ⟨L', f, hge', hf0, _, hfstep⟩ := stepsCount_to_seq hsc
    have hsub : k - 1 = k - 2 + 1 := by omega
    rw [hsub] at hge
    exact ⟨L', Nat.le_trans hge hge', f, hf0, hfstep⟩

/-- **Unified `No-Go #11a` (`[THEOREM / LEAN]`)**:
    No full extended `ArcticRuleCert` of any dimension `d ≥ 1` (regardless of `◁` matrix/vector)
    can certify `T_rules`, `TOdd8_no1_rules`, `S_without_0_rules`, or `CEven8_no0_rules`. -/
theorem nogo11a_no_arctic_full (cert : ArcticRuleCert Sym) :
    checkArcticFull cert allSyms T_rules = false ∧
    checkArcticFull cert allSyms TOdd8_no1_rules = false ∧
    checkArcticFull cert allSyms S_without_0_rules = false ∧
    checkArcticFull cert allSyms CEven8_no0_rules = false :=
  ⟨nogo11a_no_arctic_full_T cert,
   nogo11a_no_arctic_full_TOdd8_no1 cert,
   nogo11a_no_arctic_full_S_without_0 cert,
   nogo11a_no_arctic_full_CEven8_no0 cert⟩

private theorem nat_1d_unpack_b {cert : NatRuleCert Sym}
    (hmono : natExtendedMonotone cert allSyms = true) (hdim : cert.dim = 1) (σ : Sym) :
    ∃ a b : Nat, 1 ≤ a ∧ cert.interp σ = ([[a]], [b]) := by
  unfold natExtendedMonotone at hmono
  simp only [Bool.and_eq_true, List.all_eq_true] at hmono
  have hσ := hmono.2 σ (allSyms_complete σ)
  rcases hpair : cert.interp σ with ⟨m, v⟩
  have hσ' : checkShapeNat cert.dim m v = true ∧ natTopLeftGeOne m = true := by
    simpa [hpair] using hσ
  simp only [checkShapeNat, hdim, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hσ'
  obtain ⟨⟨⟨hm1, hm_rows⟩, hv1⟩, htl⟩ := hσ'
  cases m with
  | nil => simp at hm1
  | cons row rows =>
    cases rows with
    | cons _ _ => simp at hm1
    | nil =>
      have hrow1 : row.length = 1 := hm_rows row (by simp)
      cases row with
      | nil => simp at hrow1
      | cons a as =>
        cases as with
        | cons _ _ => simp at hrow1
        | nil =>
          cases v with
          | nil => simp at hv1
          | cons b bs =>
            cases bs with
            | cons _ _ => simp at hv1
            | nil =>
              simp [natTopLeftGeOne] at htl
              exact ⟨a, b, htl, rfl⟩

/-- **`No-Go #11b` (`[THEOREM / LEAN]`) — 1D Extended `NatRuleCert` Impossibility**:
    No 1-dimensional extended `NatRuleCert` (`cert.dim = 1`, `a_σ ≥ 1`, even with `B_rules`
    strict!) can strictly orient both `{t ▷ → d2 ▷}` and `{◁ d2 → ◁ f t}`. -/
theorem nogo11b_no_1d_nat_strict_T_rules (cert : NatRuleCert Sym)
    (hmono : natExtendedMonotone cert allSyms = true) (hdim : cert.dim = 1) :
    checkNatRuleStrict cert { lhs := [.t, .rmark], rhs := [.d2, .rmark] } = false ∨
    checkNatRuleStrict cert { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } = false := by
  by_cases h1 : checkNatRuleStrict cert { lhs := [.t, .rmark], rhs := [.d2, .rmark] } = false
  · exact Or.inl h1
  · right
    cases h2 : checkNatRuleStrict cert { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] }
    · rfl
    · exfalso
      have h1_true : checkNatRuleStrict cert { lhs := [.t, .rmark], rhs := [.d2, .rmark] } = true := by
        cases hdt : checkNatRuleStrict cert { lhs := [.t, .rmark], rhs := [.d2, .rmark] }
        · exact False.elim (h1 hdt)
        · rfl
      obtain ⟨al, bl, hal, hl⟩ := nat_1d_unpack_b hmono hdim .lmark
      obtain ⟨af, bf, haf, hf⟩ := nat_1d_unpack_b hmono hdim .f
      obtain ⟨at_, bt, hat, ht⟩ := nat_1d_unpack_b hmono hdim .t
      obtain ⟨ad, bd, had, hd⟩ := nat_1d_unpack_b hmono hdim .d2
      obtain ⟨ar, br, har, hr⟩ := nat_1d_unpack_b hmono hdim .rmark
      unfold checkNatRuleStrict at h1_true h2
      simp only [evalNatAffine, composeNatAffine, hdim, matMul, rowMatMul, vecAdd, scaleVec,
        matVecMul, dotProd, zeroVec, hl, hf, ht, hd, hr, Nat.add_zero, Nat.mul_zero,
        natMatLe, natVecStrictGt, natVecLe, Bool.and_eq_true, decide_eq_true_eq] at h1_true h2
      have hmat_dt : ad * ar ≤ at_ * ar := h1_true.1.1.1
      have had_le_at : ad ≤ at_ :=
        Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using hmat_dt) har
      have hmat_b : al * (af * at_) ≤ al * ad := by simpa [Nat.mul_assoc] using h2.1.1.1
      have haf_at_le_ad : af * at_ ≤ ad := Nat.le_of_mul_le_mul_left hmat_b hal
      have hat_le_faf : at_ ≤ af * at_ := by
        have := Nat.mul_le_mul_right at_ haf
        simpa [Nat.one_mul] using this
      have had_eq_at : ad = at_ := by omega
      have hvec_dt : ad * br + bd < at_ * br + bt := h1_true.2.1
      rw [had_eq_at] at hvec_dt
      have hbd_lt_bt : bd < bt := by omega
      have hvec_b : al * (af * bt + bf) + bl < al * bd + bl := h2.2.1
      have hvec_b1 : al * (af * bt + bf) < al * bd := by omega
      have hvec_b2 : af * bt + bf < bd := by
        by_cases hle : bd ≤ af * bt + bf
        · have hmul := Nat.mul_le_mul_left al hle
          omega
        · omega
      have hbt_le_fbf : bt ≤ af * bt + bf := by
        have := Nat.mul_le_mul_right bt haf
        omega
      omega

/-- **`No-Go #11b` (`T_rules` & `S_without_0_rules` full certificate impossibility in 1D)**:
    No 1-dimensional extended `NatRuleCert` strictly orients `T_rules` or `S_without_0_rules`,
    even when `B_rules` is strictly oriented. -/
theorem nogo11b_no_1d_nat_full_T (cert : NatRuleCert Sym) (hdim : cert.dim = 1) :
    checkNatFull cert allSyms T_rules = false ∧
    checkNatFull cert allSyms S_without_0_rules = false := by
  have hgen : ∀ R : SRS Sym,
      { lhs := [.t, .rmark], rhs := [.d2, .rmark] } ∈ R →
      { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } ∈ R →
      checkNatFull cert allSyms R = false := by
    intro R hr1 hr2
    cases hchk : checkNatFull cert allSyms R
    · rfl
    · exfalso
      unfold checkNatFull checkNatRel at hchk
      simp only [Bool.and_eq_true, List.all_eq_true] at hchk
      rcases nogo11b_no_1d_nat_strict_T_rules cert hchk.1.1 hdim with hfa | hfb
      · have := hchk.1.2 _ hr1; rw [hfa] at this; cases this
      · have := hchk.1.2 _ hr2; rw [hfb] at this; cases this
  exact ⟨hgen T_rules (by decide) (by decide),
         hgen S_without_0_rules (by decide) (by decide)⟩

/-- Pure cyclic position-periodic automaton `pos mod p` (`q ↦ (q + 1) mod p`)
    without `◁`-anchored non-periodic reset. -/
def posPeriodicAct (p : Nat) (hp : 0 < p) : Sym → Fin p → Fin p :=
  fun _ q => ⟨(q.val + 1) % p, Nat.mod_lt _ hp⟩

/-- For `p ≥ 2`, `posPeriodicAct p hp` cannot satisfy `checkSemanticModel` on any SRS
    containing length-changing rule `f > -> >` (`T_rules`, `TOdd8_no1_rules`, `TOdd8_no1_7_rules`). -/
theorem posPeriodicAct_not_semanticModel (p : Nat) (hp : 2 ≤ p) (R : SRS Sym)
    (hr : { lhs := [.f, .rmark], rhs := [.rmark] } ∈ R) :
    checkSemanticModel (posPeriodicAct p (by omega)) (finList p) R = false := by
  cases hchk : checkSemanticModel (posPeriodicAct p (by omega)) (finList p) R
  · rfl
  · exfalso
    unfold checkSemanticModel at hchk
    simp only [List.all_eq_true, decide_eq_true_eq] at hchk
    let q0 : Fin p := ⟨0, by omega⟩
    have heq := hchk _ hr q0 (mem_finList p q0)
    have hval := congrArg Fin.val heq
    simp only [evalState, List.foldl_cons, List.foldl_nil, posPeriodicAct, q0] at hval
    have h1 : (0 + 1) % p = 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (1 + 1) % p = 2 % p := by rfl
    rw [h1] at hval
    have hne : (2 : Nat) % p ≠ 1 := by
      cases hp2 : p with
      | zero => omega
      | succ p' =>
        cases p' with
        | zero => omega
        | succ p'' =>
          cases p'' with
          | zero => decide
          | succ m =>
            have hlt : 2 < m + 3 := by omega
            rw [Nat.mod_eq_of_lt hlt]
            omega
    exact hne hval

private theorem evalState_posPeriodic_eq_of_len {p : Nat} (hp : 0 < p)
    {u v : List Sym} (hlen : u.length = v.length) (q : Fin p) :
    evalState (posPeriodicAct p hp) u q = evalState (posPeriodicAct p hp) v q := by
  induction u generalizing v q with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      simp only [evalState, List.foldl_cons]
      have hact : posPeriodicAct p hp a q = posPeriodicAct p hp b q := rfl
      rw [hact]
      exact ih (by simp at hlen; omega) (posPeriodicAct p hp b q)

private theorem evalState_posPeriodic_add (p : Nat) (hp : 0 < p) (s : List Sym) (q : Fin p) :
    (evalState (posPeriodicAct p hp) s q).val = (q.val + s.length) % p := by
  induction s generalizing q with
  | nil => simp [evalState, Nat.mod_eq_of_lt q.isLt]
  | cons a rest ih =>
    change (evalState (posPeriodicAct p hp) rest (posPeriodicAct p hp a q)).val =
      (q.val + (rest.length + 1)) % p
    rw [ih (posPeriodicAct p hp a q)]
    simp only [posPeriodicAct]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 rest.length]

private theorem evalState_posPeriodic_dvd {p : Nat} (hp : 0 < p) {s : List Sym}
    (hdvd : p ∣ s.length) (q : Fin p) :
    evalState (posPeriodicAct p hp) s q = q := by
  apply Fin.ext
  rw [evalState_posPeriodic_add p hp s q]
  rcases hdvd with ⟨k, hk⟩
  rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.isLt]

private theorem labelStr_posPeriodic_repeatBlock {p : Nat} (hp : 0 < p) {w : List Sym}
    (hdvd : p ∣ w.length) (q : Fin p) (N : Nat) :
    labelStr (posPeriodicAct p hp) q (repeatBlock w N) =
      repeatBlock (labelStr (posPeriodicAct p hp) q w) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [repeatBlock]
    rw [labelStr_append, evalState_posPeriodic_dvd hp hdvd q, ih]

private def NoLmarkRule (r : Rule Sym) : Bool :=
  decide (.lmark ∉ r.lhs) && decide (.lmark ∉ r.rhs)

private def CanonicalPreservingSRS (R : SRS Sym) : Bool :=
  R.all (fun r =>
    !r.lhs.isEmpty &&
    NoLmarkRule r &&
    if hasRmark r then
      decide (r.lhs.getLast? = some .rmark) &&
      decide (r.rhs.getLast? = some .rmark) &&
      r.lhs.dropLast.all (fun σ => decide (σ ≠ .lmark && σ ≠ .rmark)) &&
      r.rhs.dropLast.all (fun σ => decide (σ ≠ .lmark && σ ≠ .rmark))
    else
      decide (r.lhs.length = r.rhs.length) &&
      r.lhs.all (fun σ => decide (σ ≠ .lmark && σ ≠ .rmark)) &&
      r.rhs.all (fun σ => decide (σ ≠ .lmark && σ ≠ .rmark)))

private theorem eq_dropLast_append_of_getLast {α : Type} {l : List α} {x : α}
    (h : l.getLast? = some x) : l = l.dropLast ++ [x] := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.getLast?] at h
      injection h with hax
      subst hax
      rfl
    | cons b bs =>
      have h' : (b :: bs).getLast? = some x := by simpa [List.getLast?] using h
      have ih' := ih h'
      change a :: (b :: bs) = (a :: (b :: bs).dropLast) ++ [x]
      rw [List.cons_append, ← ih']

private theorem getLast?_append_of_ne_nil {α : Type} (l1 l2 : List α) (hne : l2 ≠ []) :
    (l1 ++ l2).getLast? = l2.getLast? := by
  induction l1 with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil =>
      cases l2 with
      | nil => exact False.elim (hne rfl)
      | cons b bs => rfl
    | cons c cs =>
      change ((c :: cs) ++ l2).getLast? = l2.getLast?
      exact ih

private theorem getLast_mem_of_getLast?_some {α : Type} {l : List α} {x : α}
    (h : l.getLast? = some x) : x ∈ l := by
  have heq := eq_dropLast_append_of_getLast h
  rw [heq]
  simp

private theorem canonical_step_of_preserving {R : SRS Sym} (hpres : CanonicalPreservingSRS R = true)
    {s t : List Sym} (hc : Canonical s) (hstep : Step R s t) :
    Canonical t ∧
    ∀ p q r, r ∈ R → s = p ++ r.lhs ++ q → hasRmark r = true → q = [] := by
  obtain ⟨mid, hmid, hs_eq⟩ := hc
  unfold CanonicalPreservingSRS at hpres
  simp only [List.all_eq_true] at hpres
  have hrmark_q : ∀ p q r, r ∈ R → s = p ++ r.lhs ++ q → hasRmark r = true → q = [] := by
    intro p q r hr hmatch hrm
    have hpr := hpres r hr
    simp only [Bool.and_eq_true, hrm, ↓reduceIte, decide_eq_true_eq] at hpr
    have hlast : r.lhs.getLast? = some .rmark := hpr.2.1.1.1
    have hdl : r.lhs = r.lhs.dropLast ++ [.rmark] := eq_dropLast_append_of_getLast hlast
    cases q with
    | nil => rfl
    | cons a q' =>
      exfalso
      have h_eq : Sym.lmark :: mid ++ [Sym.rmark] = p ++ (r.lhs.dropLast ++ [Sym.rmark]) ++ (a :: q') := by
        rw [← hdl, ← hmatch, hs_eq]
      have hlen := congrArg List.length h_eq
      have hidx : (Sym.lmark :: mid ++ [Sym.rmark])[p.length + r.lhs.dropLast.length]? = some .rmark := by
        rw [h_eq, List.getElem?_append_left (by simp)]
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      have hlt_end : p.length + r.lhs.dropLast.length < (Sym.lmark :: mid).length := by
        simp only [List.length_cons, List.length_append] at hlen ⊢
        omega
      have hget : (Sym.lmark :: mid ++ [Sym.rmark])[p.length + r.lhs.dropLast.length]? =
          (Sym.lmark :: mid)[p.length + r.lhs.dropLast.length]? := by
        have : Sym.lmark :: mid ++ [Sym.rmark] = (Sym.lmark :: mid) ++ [Sym.rmark] := rfl
        rw [this, List.getElem?_append_left hlt_end]
      rw [hget, List.getElem?_eq_getElem hlt_end] at hidx
      have hmem : Sym.rmark ∈ Sym.lmark :: mid := by
        have := List.getElem_mem hlt_end
        injection hidx with heq'
        rwa [heq'] at this
      simp only [List.mem_cons] at hmem
      rcases hmem with hlm | hrm'
      · cases hlm
      · exact (hmid .rmark hrm').2 rfl
  refine ⟨?_, hrmark_q⟩
  obtain ⟨p, q, r, hr, hmatch, ht_eq⟩ := step_iff.mp hstep
  have hpr := hpres r hr
  simp only [Bool.and_eq_true, Bool.not_eq_true', NoLmarkRule, decide_eq_true_eq] at hpr
  have hne_lhs : r.lhs ≠ [] := by
    intro hnil
    have hem := hpr.1.1
    simp [hnil] at hem
  have hl_no_l : .lmark ∉ r.lhs := hpr.1.2.1
  have hp_ne_nil : p ≠ [] := by
    intro hp0
    subst hp0
    simp only [List.nil_append] at hmatch
    have h_eq : Sym.lmark :: mid ++ [Sym.rmark] = r.lhs ++ q := hs_eq.symm.trans hmatch
    cases hl : r.lhs with
    | nil => exact hne_lhs hl
    | cons a rest =>
      rw [hl] at h_eq
      simp only [List.cons_append] at h_eq
      injection h_eq with ha _
      apply hl_no_l
      rw [hl, ha]
      simp
  obtain ⟨p', hp'⟩ : ∃ p', p = .lmark :: p' := by
    cases p with
    | nil => exact False.elim (hp_ne_nil rfl)
    | cons x p' =>
      have h_eq : Sym.lmark :: mid ++ [Sym.rmark] = (x :: p') ++ r.lhs ++ q := hs_eq.symm.trans hmatch
      simp only [List.cons_append] at h_eq
      injection h_eq with hx _
      exact ⟨p', by rw [hx]⟩
  subst hp'
  by_cases hrm : hasRmark r = true
  · have hq0 : q = [] := hrmark_q (.lmark :: p') q r hr hmatch hrm
    subst hq0
    have hpr_rm := hpr.2
    simp only [hrm, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hpr_rm
    have hl_last : r.lhs.getLast? = some .rmark := hpr_rm.1.1.1
    have hr_last : r.rhs.getLast? = some .rmark := hpr_rm.1.1.2
    have hl_dl : r.lhs = r.lhs.dropLast ++ [.rmark] := eq_dropLast_append_of_getLast hl_last
    have hr_dl : r.rhs = r.rhs.dropLast ++ [.rmark] := eq_dropLast_append_of_getLast hr_last
    have h_eq : (Sym.lmark :: mid) ++ [Sym.rmark] =
        (Sym.lmark :: (p' ++ r.lhs.dropLast)) ++ [Sym.rmark] := by
      have := hs_eq.symm.trans hmatch
      rw [hl_dl] at this
      simpa [List.append_assoc] using this
    have hfront : Sym.lmark :: mid = Sym.lmark :: (p' ++ r.lhs.dropLast) :=
      List.append_cancel_right h_eq
    have hmid_eq : mid = p' ++ r.lhs.dropLast := by injection hfront
    have hp'_no : ∀ σ ∈ p', σ ≠ .lmark ∧ σ ≠ .rmark := fun σ hσ =>
      hmid σ (by rw [hmid_eq]; simp [hσ])
    have hr_no : ∀ σ ∈ r.rhs.dropLast, σ ≠ .lmark ∧ σ ≠ .rmark := fun σ hσ =>
      hpr_rm.2 σ hσ
    have ht' : t = .lmark :: (p' ++ r.rhs.dropLast) ++ [.rmark] := by
      rw [ht_eq, hr_dl]
      simp [List.append_assoc]
    refine ⟨p' ++ r.rhs.dropLast, ?_, ht'⟩
    intro σ hσ
    rcases List.mem_append.mp hσ with h1 | h2
    · exact hp'_no σ h1
    · exact hr_no σ h2
  · have hrm_f : hasRmark r = false := Bool.eq_false_iff.mpr hrm
    have hpr_nr := hpr.2
    simp only [hrm_f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hpr_nr
    have hq_ne : q ≠ [] := by
      intro hq0
      subst hq0
      have h_eq : (Sym.lmark :: mid) ++ [Sym.rmark] = (Sym.lmark :: p') ++ r.lhs := by
        simpa [List.append_assoc] using hs_eq.symm.trans hmatch
      have hgl := congrArg List.getLast? h_eq
      rw [getLast?_append_of_ne_nil (Sym.lmark :: mid) [Sym.rmark] (by simp),
        getLast?_append_of_ne_nil (Sym.lmark :: p') r.lhs hne_lhs] at hgl
      have hrm_mem : .rmark ∈ r.lhs := getLast_mem_of_getLast?_some hgl.symm
      exact (hpr_nr.1.2 .rmark hrm_mem).2 rfl
    have hq_dl : q = q.dropLast ++ [.rmark] := by
      have hgl := congrArg List.getLast? (hs_eq.symm.trans hmatch)
      have hgl_mid : (Sym.lmark :: mid ++ [Sym.rmark]).getLast? = some .rmark := by
        have : Sym.lmark :: mid ++ [Sym.rmark] = (Sym.lmark :: mid) ++ [.rmark] := rfl
        rw [this, getLast?_append_of_ne_nil (Sym.lmark :: mid) [Sym.rmark] (by simp)]
        rfl
      rw [hgl_mid] at hgl
      rw [getLast?_append_of_ne_nil (Sym.lmark :: p' ++ r.lhs) q hq_ne] at hgl
      exact eq_dropLast_append_of_getLast hgl.symm
    have h_eq : (Sym.lmark :: mid) ++ [Sym.rmark] =
        (Sym.lmark :: (p' ++ r.lhs ++ q.dropLast)) ++ [Sym.rmark] := by
      have this2 : Sym.lmark :: mid ++ [Sym.rmark] =
          Sym.lmark :: p' ++ r.lhs ++ (q.dropLast ++ [Sym.rmark]) := by
        rw [← hq_dl]
        exact hs_eq.symm.trans hmatch
      simpa [List.append_assoc] using this2
    have hfront : Sym.lmark :: mid = Sym.lmark :: (p' ++ r.lhs ++ q.dropLast) :=
      List.append_cancel_right h_eq
    have hmid_eq : mid = p' ++ r.lhs ++ q.dropLast := by injection hfront
    have hp'_no : ∀ σ ∈ p', σ ≠ .lmark ∧ σ ≠ .rmark := fun σ hσ =>
      hmid σ (by rw [hmid_eq]; simp [hσ])
    have hq'_no : ∀ σ ∈ q.dropLast, σ ≠ .lmark ∧ σ ≠ .rmark := fun σ hσ =>
      hmid σ (by rw [hmid_eq]; simp [hσ])
    have hr_no : ∀ σ ∈ r.rhs, σ ≠ .lmark ∧ σ ≠ .rmark := fun σ hσ =>
      hpr_nr.2 σ hσ
    have ht' : t = .lmark :: (p' ++ r.rhs ++ q.dropLast) ++ [.rmark] := by
      rw [ht_eq, hq_dl]
      simp [List.append_assoc]
    refine ⟨p' ++ r.rhs ++ q.dropLast, ?_, ht'⟩
    intro σ hσ
    simp only [List.mem_append] at hσ
    rcases hσ with (h1 | h2) | h3
    · exact hp'_no σ h1
    · exact hr_no σ h2
    · exact hq'_no σ h3

private theorem stepsCount_lift_posPeriodic {p : Nat} (hp : 0 < p) {R' : SRS Sym}
    (hpres : CanonicalPreservingSRS R' = true) (q0 : Fin p)
    {count : Nat} {s0 s1 : List Sym} (hc0 : Canonical s0)
    (hsteps : StepsCount (dtPart R') R' count s0 s1) :
    Canonical s1 ∧
    StepsCount (labelSRS (posPeriodicAct p hp) (finList p) (dtPart R'))
      (labelSRS (posPeriodicAct p hp) (finList p) R') count
      (labelStr (posPeriodicAct p hp) q0 s0) (labelStr (posPeriodicAct p hp) q0 s1) := by
  let act := posPeriodicAct p hp
  have hstep_lift : ∀ {u v}, Canonical u → Step R' u v →
      Canonical v ∧
      Step (labelSRS act (finList p) R') (labelStr act q0 u) (labelStr act q0 v) := by
    intro u v hcu huv
    obtain ⟨hcv, hq0⟩ := canonical_step_of_preserving hpres hcu huv
    refine ⟨hcv, ?_⟩
    obtain ⟨pw, qw, r, hr, hu_eq, hv_eq⟩ := step_iff.mp huv
    let q1 := evalState act pw q0
    have hmem : { lhs := labelStr act q1 r.lhs, rhs := labelStr act q1 r.rhs } ∈
        labelSRS act (finList p) R' := by
      simp only [labelSRS, List.mem_flatMap, List.mem_map]
      exact ⟨r, hr, q1, mem_finList p q1, rfl⟩
    by_cases hrm : hasRmark r = true
    · have hqw : qw = [] := hq0 pw qw r hr hu_eq hrm
      subst hqw
      rw [hu_eq, hv_eq, List.append_nil, List.append_nil, labelStr_append, labelStr_append]
      simpa using Step.mk (labelStr act q0 pw) []
        { lhs := labelStr act q1 r.lhs, rhs := labelStr act q1 r.rhs } hmem
    · have hrm_f : hasRmark r = false := Bool.eq_false_iff.mpr hrm
      have hpres' := hpres
      unfold CanonicalPreservingSRS at hpres'
      simp only [List.all_eq_true] at hpres'
      have hpr := hpres' r hr
      simp only [Bool.and_eq_true, hrm_f, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hpr
      have hlen : r.lhs.length = r.rhs.length := hpr.2.1.1
      have hq_eq : evalState act r.lhs q1 = evalState act r.rhs q1 :=
        evalState_posPeriodic_eq_of_len hp hlen q1
      rw [hu_eq, hv_eq, List.append_assoc, List.append_assoc, labelStr_append, labelStr_append,
        labelStr_append, labelStr_append, ← List.append_assoc, ← List.append_assoc]
      change Step (labelSRS act (finList p) R')
        (labelStr act q0 pw ++ labelStr act q1 r.lhs ++ labelStr act (evalState act r.lhs q1) qw)
        (labelStr act q0 pw ++ labelStr act q1 r.rhs ++ labelStr act (evalState act r.rhs q1) qw)
      rw [hq_eq]
      exact Step.mk (labelStr act q0 pw) (labelStr act (evalState act r.rhs q1) qw)
        { lhs := labelStr act q1 r.lhs, rhs := labelStr act q1 r.rhs } hmem
  have hdt_lift : ∀ {u v}, Canonical u → Step (dtPart R') u v →
      Step (labelSRS act (finList p) (dtPart R')) (labelStr act q0 u) (labelStr act q0 v) := by
    intro u v hcu huv
    obtain ⟨pw, qw, r, hr, hu_eq, hv_eq⟩ := step_iff.mp huv
    have hrR : r ∈ R' := dtPart_sub R' r hr
    have hrm : hasRmark r = true := (List.mem_filter.mp hr).2
    have hcu' : Canonical (pw ++ r.lhs ++ qw) := by rwa [← hu_eq]
    have hqw : qw = [] := (canonical_step_of_preserving hpres hcu' (Step.mk pw qw r hrR)).2
      pw qw r hrR rfl hrm
    subst hqw
    let q1 := evalState act pw q0
    have hmem : { lhs := labelStr act q1 r.lhs, rhs := labelStr act q1 r.rhs } ∈
        labelSRS act (finList p) (dtPart R') := by
      simp only [labelSRS, List.mem_flatMap, List.mem_map]
      exact ⟨r, hr, q1, mem_finList p q1, rfl⟩
    rw [hu_eq, hv_eq, List.append_nil, List.append_nil, labelStr_append, labelStr_append]
    simpa using Step.mk (labelStr act q0 pw) []
      { lhs := labelStr act q1 r.lhs, rhs := labelStr act q1 r.rhs } hmem
  have hmain : ∀ {c s t}, StepsCount (dtPart R') R' c s t → Canonical s →
      Canonical t ∧
      StepsCount (labelSRS act (finList p) (dtPart R'))
        (labelSRS act (finList p) R') c
        (labelStr act q0 s) (labelStr act q0 t) := by
    intro c s t hst
    induction hst with
    | refl => intro hc; exact ⟨hc, StepsCount.refl _⟩
    | @step_weak K u v w _ huv ih =>
      intro hc
      obtain ⟨hcv, hsc⟩ := ih hc
      obtain ⟨hcw, hst'⟩ := hstep_lift hcv huv
      exact ⟨hcw, StepsCount.step_weak hsc hst'⟩
    | @step_strict K u v w _ huv hdt ih =>
      intro hc
      obtain ⟨hcv, hsc⟩ := ih hc
      obtain ⟨hcw, hst'⟩ := hstep_lift hcv huv
      exact ⟨hcw, StepsCount.step_strict hsc hst' (hdt_lift hcv hdt)⟩
  exact hmain hsteps hc0

private theorem stepsCount_insert_after_lmark {R1 R2 : SRS Sym}
    (h1sub : ∀ r ∈ R1, r ∈ R2)
    (hno : ∀ r ∈ R2, r.lhs ≠ [] ∧ .lmark ∉ r.lhs)
    (extra : List Sym) {count : Nat} {u v : List Sym}
    (h : StepsCount R1 R2 count (.lmark :: u) v) :
    ∃ v', v = .lmark :: v' ∧
      StepsCount R1 R2 count (.lmark :: (extra ++ u)) (.lmark :: (extra ++ v')) := by
  have hstep_l : ∀ {a b : List Sym} (R : SRS Sym),
      (∀ r ∈ R, r.lhs ≠ [] ∧ .lmark ∉ r.lhs) → Step R (.lmark :: a) b →
      ∃ b', b = .lmark :: b' ∧ Step R a b' := by
    intro a b R hnl hst
    obtain ⟨pw, qw, r, hr, ha_eq, hb_eq⟩ := step_iff.mp hst
    cases pw with
    | nil =>
      exfalso
      simp only [List.nil_append] at ha_eq
      cases hl : r.lhs with
      | nil => exact (hnl r hr).1 hl
      | cons x xs =>
        rw [hl] at ha_eq
        injection ha_eq with hx _
        exact (hnl r hr).2 (by rw [hl, hx]; simp)
    | cons x pw' =>
      simp only [List.cons_append] at ha_eq hb_eq
      injection ha_eq with hx ha'
      subst hx
      exact ⟨pw' ++ r.rhs ++ qw, hb_eq, by rw [ha']; exact Step.mk pw' qw r hr⟩
  have hgen : ∀ {c s t}, StepsCount R1 R2 c s t → ∀ u', s = .lmark :: u' →
      ∃ v', t = .lmark :: v' ∧
        StepsCount R1 R2 c (.lmark :: (extra ++ u')) (.lmark :: (extra ++ v')) := by
    intro c s t hst
    induction hst with
    | refl =>
      intro u' hu'
      subst hu'
      exact ⟨u', rfl, StepsCount.refl _⟩
    | @step_weak K a b w _ hbw ih =>
      intro u' ha'
      obtain ⟨b', rfl, hsc⟩ := ih u' ha'
      obtain ⟨w', rfl, hst'⟩ := hstep_l R2 hno hbw
      have htw2 : Step R2 (.lmark :: (extra ++ b')) (.lmark :: (extra ++ w')) := by
        simpa [List.append_assoc] using (hst'.context extra []).context [.lmark] []
      exact ⟨w', rfl, StepsCount.step_weak hsc htw2⟩
    | @step_strict K a b w _ hbw hdt ih =>
      intro u' ha'
      obtain ⟨b', rfl, hsc⟩ := ih u' ha'
      obtain ⟨w', rfl, hst'⟩ := hstep_l R2 hno hbw
      obtain ⟨w'', hw'', hdt'⟩ := hstep_l R1 (fun r hr => hno r (h1sub r hr)) hdt
      have heq_w : w' = w'' := by
        injection hw'' with _ htl
      rw [← heq_w] at hdt'
      have htw2 : Step R2 (.lmark :: (extra ++ b')) (.lmark :: (extra ++ w')) := by
        simpa [List.append_assoc] using (hst'.context extra []).context [.lmark] []
      have hdt2 : Step R1 (.lmark :: (extra ++ b')) (.lmark :: (extra ++ w')) := by
        simpa [List.append_assoc] using (hdt'.context extra []).context [.lmark] []
      exact ⟨w', rfl, StepsCount.step_strict hsc htw2 hdt2⟩
  exact hgen h u rfl

private theorem repeatBlock_add {α : Type} (b : List α) (m n : Nat) :
    repeatBlock b (m + n) = repeatBlock b m ++ repeatBlock b n := by
  induction m with
  | zero => simp [repeatBlock]
  | succ m ih =>
    simp only [Nat.succ_add, repeatBlock, ih, List.append_assoc]

private theorem repeatBlock_mul_assoc {α : Type} (b : List α) (m n : Nat) :
    repeatBlock b (m * n) = repeatBlock (repeatBlock b n) m := by
  induction m with
  | zero => simp [repeatBlock]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm, repeatBlock_add, ih, repeatBlock]

/-- All symbols in `Sym × Fin p`. -/
def periodicSyms (p : Nat) : List (Sym × Fin p) :=
  allSyms.flatMap (fun s => (finList p).map (fun q => (s, q)))

theorem periodicSyms_complete (p : Nat) (σ : Sym × Fin p) : σ ∈ periodicSyms p := by
  rcases σ with ⟨s, q⟩
  simp only [periodicSyms, List.mem_flatMap, List.mem_map]
  exact ⟨s, allSyms_complete s, q, mem_finList p q, rfl⟩

/-- Generic shift-invariance condition for a block over alphabet `α` with anchor `lmark`. -/
def ShiftInvariantBlockGen {α : Type} (lmark : α) (cert : NatRuleCert α) (block : List α) : Prop :=
  checkNatRuleWeak cert { lhs := [], rhs := block } = true ∨
  checkNatRuleWeak cert { lhs := [lmark], rhs := [lmark] ++ block } = true

/-- **`No-Go #11c` (`[THEOREM / LEAN]` — Pure Position-Periodic `B`-Weak Impossibility)**:
    For any period `p ≥ 1`, any `R` with a periodic left-infinite `DT`-productive derivation
    from `per` (`per.block ≠ []`, `CanonicalPreservingSRS (srsDiff R B_rules) = true`, and
    `Canonical ([.lmark] ++ per.tail)`), NO `B_rules`-weak `NatRuleCert (Sym × Fin p)` under
    the pure cyclic `(pos mod p)` shift `posPeriodicAct p hp` (without `◁`-anchored non-periodic
    reset) whose `block^{lcm(p, |block|)}` superblock `B_p` satisfies `ShiftInvariantBlockGen`
    at `q₁ = ⟨1 % p, _⟩` can orient `dtPart (R \ B_rules)` strictly over `R \ B_rules`. -/
theorem nogo11c_pos_periodic_of_leftInf (p : Nat) (hp : 0 < p)
    (R : SRS Sym) (per : PeriodicLeftInf Sym)
    (hblock : per.block ≠ [])
    (hcblock : ∀ σ ∈ per.block, σ ≠ .lmark ∧ σ ≠ .rmark)
    (fb : Sym)
    (hpres : CanonicalPreservingSRS (srsDiff R B_rules) = true)
    (hctail : Canonical ([.lmark] ++ per.tail))
    (hinf : LeftInfInfinitelyManyDTAt (srsDiff R B_rules) (per.toConfigWith fb))
    (cert : NatRuleCert (Sym × Fin p)) (R1 R2 : SRS (Sym × Fin p))
    (hchk : checkNatRel cert (periodicSyms p) R1 R2 = true)
    (hdt_strict : ∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (dtPart (srsDiff R B_rules)), r ∈ R1)
    (hcov : ∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (srsDiff R B_rules), r ∈ R1 ∨ r ∈ R2)
    (hinv : ShiftInvariantBlockGen (.lmark, ⟨0, hp⟩) cert
      (labelStr (posPeriodicAct p hp) ⟨1 % p, Nat.mod_lt 1 hp⟩
        (repeatBlock per.block (Nat.lcm p per.block.length / per.block.length)))) :
    False := by
  let act := posPeriodicAct p hp
  let q0 : Fin p := ⟨0, hp⟩
  let q1 : Fin p := act .lmark q0
  have hq1_eq : q1 = ⟨1 % p, Nat.mod_lt 1 hp⟩ := rfl
  let rep := Nat.lcm p per.block.length / per.block.length
  let B_p := repeatBlock per.block rep
  have hblen : 0 < per.block.length := List.length_pos.mpr hblock
  have hdvd_bl : per.block.length ∣ Nat.lcm p per.block.length := Nat.dvd_lcm_right p per.block.length
  have hdvd_p : p ∣ Nat.lcm p per.block.length := Nat.dvd_lcm_left p per.block.length
  have hlcm_pos : 0 < Nat.lcm p per.block.length := by
    unfold Nat.lcm
    have hgd : Nat.gcd p per.block.length ∣ per.block.length := Nat.gcd_dvd_right p per.block.length
    have hgle : Nat.gcd p per.block.length ≤ per.block.length := Nat.le_of_dvd hblen hgd
    have hgpos : 0 < Nat.gcd p per.block.length := by
      rcases hgd with ⟨k, hk⟩
      cases hg : Nat.gcd p per.block.length with
      | zero => rw [hg, Nat.zero_mul] at hk; omega
      | succ _ => omega
    have hmul : Nat.gcd p per.block.length ≤ p * per.block.length :=
      Nat.le_trans hgle (Nat.le_mul_of_pos_left _ hp)
    cases hdiv0 : p * per.block.length / Nat.gcd p per.block.length with
    | succ _ => exact Nat.succ_pos _
    | zero =>
      exfalso
      have hdam := Nat.div_add_mod (p * per.block.length) (Nat.gcd p per.block.length)
      have hmlt := Nat.mod_lt (p * per.block.length) hgpos
      rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdam
      rw [hdam] at hmlt
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hmlt hmul))
  have hrep_pos : 0 < rep := by
    obtain ⟨m, hm⟩ := hdvd_bl
    have hm_pos : 0 < m := by
      cases m with
      | zero => simp at hm; omega
      | succ _ => omega
    have hdiv : rep = m := by
      dsimp [rep]
      rw [hm, Nat.mul_comm, Nat.mul_div_cancel _ hblen]
    rw [hdiv]
    exact hm_pos
  have hBp_len : B_p.length = Nat.lcm p per.block.length := by
    have hlen_rep : ∀ n, (repeatBlock per.block n).length = n * per.block.length := by
      intro n
      induction n with
      | zero => simp [repeatBlock]
      | succ n ih => simp [repeatBlock, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
    dsimp [B_p]
    rw [hlen_rep]
    exact Nat.div_mul_cancel hdvd_bl
  have hdvd_Bp : p ∣ B_p.length := by rw [hBp_len]; exact hdvd_p
  let tail_lab := labelStr act q1 per.tail
  let block_lab := labelStr act q1 B_p
  let C := (evalNatStr cert ([(.lmark, q0)] ++ tail_lab) (zeroVec cert.dim)).head!
  obtain ⟨N0, u0, count0, hK, hsteps0⟩ := finitePrefix_sim_of_leftInf hblock fb hinf (C + 1)
  let N := N0 + 1
  let M_p := N * rep
  have hN_ge : N0 ≤ M_p := by
    have h1 : N0 ≤ N := by dsimp [N]; omega
    have h2 : N ≤ N * rep := Nat.le_mul_of_pos_right N hrep_pos
    omega
  let extra := repeatBlock per.block (M_p - N0)
  have hno_lmark : ∀ r ∈ srsDiff R B_rules, r.lhs ≠ [] ∧ .lmark ∉ r.lhs := by
    intro r hr
    have hp' := hpres
    unfold CanonicalPreservingSRS at hp'
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', NoLmarkRule,
      decide_eq_true_eq] at hp'
    have hpr := hp' r hr
    exact ⟨fun h => by simp [h] at hpr, hpr.1.2.1⟩
  have hfp_eq : finitePrefix per N0 = .lmark :: (repeatBlock per.block N0 ++ per.tail) := by
    simp [finitePrefix]
  rw [hfp_eq] at hsteps0
  obtain ⟨v', rfl, hsteps_ext⟩ := stepsCount_insert_after_lmark
    (fun r hr => dtPart_sub (srsDiff R B_rules) r hr) hno_lmark extra hsteps0
  have hfp_Mp : finitePrefix per M_p = .lmark :: (extra ++ (repeatBlock per.block N0 ++ per.tail)) := by
    have heq_add : M_p = (M_p - N0) + N0 := by omega
    simp only [finitePrefix, extra]
    rw [heq_add, repeatBlock_add]
    simp [List.append_assoc]
  rw [← hfp_Mp] at hsteps_ext
  have hc_Mp : Canonical (finitePrefix per M_p) := by
    rcases hctail with ⟨tmid, htmid, ht_eq⟩
    have htail_eq : per.tail = tmid ++ [.rmark] := by
      injection ht_eq
    have hrep_no : ∀ m σ, σ ∈ repeatBlock per.block m → σ ≠ .lmark ∧ σ ≠ .rmark := by
      intro m σ hσ
      induction m with
      | zero => cases hσ
      | succ m ihm =>
        simp only [repeatBlock, List.mem_append] at hσ
        rcases hσ with h1 | h2
        · exact hcblock σ h1
        · exact ihm h2
    refine ⟨repeatBlock per.block M_p ++ tmid, ?_, ?_⟩
    · intro σ hσ
      rcases List.mem_append.mp hσ with h1 | h2
      · exact hrep_no M_p σ h1
      · exact htmid σ h2
    · simp [finitePrefix, htail_eq, List.append_assoc]
  obtain ⟨_, hsteps_lab⟩ := stepsCount_lift_posPeriodic hp hpres q0 hc_Mp hsteps_ext
  let labR1 := labelSRS act (finList p) (dtPart (srsDiff R B_rules))
  let labR2 := labelSRS act (finList p) (srsDiff R B_rules)
  have hsteps_R1 : StepsCount R1 labR2 count0
      (labelStr act q0 (finitePrefix per M_p)) (labelStr act q0 (.lmark :: (extra ++ v'))) :=
    stepsCount_mono hdt_strict (fun _ h => h) hsteps_lab
  have hfp_Mp_lab : labelStr act q0 (finitePrefix per M_p) =
      [(.lmark, q0)] ++ repeatBlock block_lab N ++ tail_lab := by
    have h1 : finitePrefix per M_p = [.lmark] ++ (repeatBlock B_p N ++ per.tail) := by
      simp only [finitePrefix, M_p, repeatBlock_mul_assoc, B_p, List.append_assoc]
    rw [h1, labelStr_append]
    have hq1_eval : evalState act [.lmark] q0 = q1 := rfl
    rw [hq1_eval, labelStr_append, evalState_posPeriodic_dvd hp (by
      clear hsteps_R1 hsteps_lab hsteps_ext
      induction N with
      | zero => simp [repeatBlock]; exact Nat.dvd_zero p
      | succ n ih =>
        simp only [repeatBlock, List.length_append]
        exact Nat.dvd_add hdvd_Bp ih) q1, labelStr_posPeriodic_repeatBlock hp hdvd_Bp q1 N]
    rfl
  rw [hfp_Mp_lab] at hsteps_R1
  -- Build the weak back-derivation `[(.lmark, q0)] ++ tail_lab ->* [(.lmark, q0)] ++ repeatBlock block_lab N ++ tail_lab`
  let r_back : Rule (Sym × Fin p) :=
    if checkNatRuleWeak cert { lhs := [], rhs := block_lab } then
      { lhs := [], rhs := block_lab }
    else
      { lhs := [(.lmark, q0)], rhs := [(.lmark, q0)] ++ block_lab }
  have hr_back_weak : checkNatRuleWeak cert r_back = true := by
    dsimp [r_back]
    split
    · assumption
    · rename_i hnot
      rcases hinv with h0 | hl
      · dsimp [block_lab, B_p, rep, q1, act] at hnot
        exact False.elim (hnot h0)
      · exact by simpa [block_lab, B_p, rep, q0, q1] using hl
  have hstep_back_once : ∀ suf : List (Sym × Fin p),
      Step [r_back] ([(.lmark, q0)] ++ suf) ([(.lmark, q0)] ++ block_lab ++ suf) := by
    intro suf
    dsimp [r_back]
    split
    · simpa [List.append_assoc] using Step.mk [(.lmark, q0)] suf { lhs := [], rhs := block_lab } (by simp)
    · simpa [List.append_assoc] using Step.mk [] suf { lhs := [(.lmark, q0)], rhs := [(.lmark, q0)] ++ block_lab } (by simp)
  have hsteps_back_N : ∀ m : Nat,
      StepsCount R1 (r_back :: R2) 0 ([(.lmark, q0)] ++ tail_lab)
        ([(.lmark, q0)] ++ repeatBlock block_lab m ++ tail_lab) := by
    intro m
    induction m with
    | zero => simp [repeatBlock]; exact StepsCount.refl _
    | succ m ih =>
      have hst := hstep_back_once (repeatBlock block_lab m ++ tail_lab)
      have hst' : Step (r_back :: R2) ([(.lmark, q0)] ++ repeatBlock block_lab m ++ tail_lab)
          ([(.lmark, q0)] ++ block_lab ++ (repeatBlock block_lab m ++ tail_lab)) := by
        simpa [List.append_assoc] using hst.mono (fun _ hr => by simp at hr; subst hr; simp)
      have hcomb := StepsCount.step_weak ih hst'
      simpa [repeatBlock, List.append_assoc] using hcomb
  have hR_all_cov : ∀ r ∈ (r_back :: R2) ++ labR2, r ∈ R1 ∨ r ∈ (r_back :: R2) := by
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact Or.inr h1
    · rcases hcov r h2 with hr1 | hr2
      · exact Or.inl hr1
      · exact Or.inr (List.mem_cons_of_mem _ hr2)
  have hsteps_total : StepsCount R1 ((r_back :: R2) ++ labR2) count0
      ([(.lmark, q0)] ++ tail_lab) (labelStr act q0 (.lmark :: (extra ++ v'))) := by
    simpa [Nat.zero_add] using stepsCount_trans
      (stepsCount_mono (fun _ h => h) (fun _ hr => List.mem_append_left labR2 hr) (hsteps_back_N N))
      (stepsCount_mono (fun _ h => h) (fun _ hr => List.mem_append_right (r_back :: R2) hr) hsteps_R1)
  have hchk' : checkNatRel cert (periodicSyms p) R1 (r_back :: R2) = true := by
    unfold checkNatRel at hchk ⊢
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons] at hchk ⊢
    refine ⟨⟨hchk.1.1, hchk.1.2⟩, fun r hr => ?_⟩
    rcases hr with rfl | hr2
    · exact hr_back_weak
    · exact hchk.2 r hr2
  have hbound := nat_rel_stepsCount_bound cert (periodicSyms p) R1 (r_back :: R2)
    ((r_back :: R2) ++ labR2) (periodicSyms_complete p) hchk' hR_all_cov hsteps_total
  change count0 + (evalNatStr cert (labelStr act q0 (.lmark :: (extra ++ v'))) (zeroVec cert.dim)).head! ≤ C at hbound
  omega

/-- **`No-Go #11c` (`[THEOREM / LEAN]` — Unified Position-Periodic Impossibility)**:
    Pure cyclic `(pos mod p)` interpretations (`posPeriodicAct p hp`, without `◁`-anchored
    non-periodic reset) fail:
    1. For `p ≥ 2`, `posPeriodicAct p hp` is not even a valid `SemanticModel` on `T_rules`,
       `TOdd8_no1_rules`, or `TOdd8_no1_7_rules` (`checkSemanticModel = false`);
    2. For ANY `p ≥ 1`, any `B_rules`-weak `NatRuleCert (Sym × Fin p)` over `posPeriodicAct p hp`
       that is shift-invariant on `block^{lcm(p, |block|)}` (`block = [.t]` for `-1` on `T_rules`
       and `TOdd8_no1_rules`; `block = [.f, .f, .t, .t]` for `1/5` on `T_rules` and
       `TOdd8_no1_7_rules`) cannot certify relative termination of `DT` over `A`. -/
theorem nogo11c_no_position_periodic_b_weak (p : Nat) (hp : 0 < p) :
    (2 ≤ p →
      checkSemanticModel (posPeriodicAct p hp) (finList p) T_rules = false ∧
      checkSemanticModel (posPeriodicAct p hp) (finList p) TOdd8_no1_rules = false ∧
      checkSemanticModel (posPeriodicAct p hp) (finList p) TOdd8_no1_7_rules = false) ∧
    (∀ (cert : NatRuleCert (Sym × Fin p)) (R1 R2 : SRS (Sym × Fin p)),
      checkNatRel cert (periodicSyms p) R1 R2 = true →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (dtPart (srsDiff T_rules B_rules)), r ∈ R1) →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (srsDiff T_rules B_rules), r ∈ R1 ∨ r ∈ R2) →
      ShiftInvariantBlockGen (.lmark, ⟨0, hp⟩) cert
        (labelStr (posPeriodicAct p hp) ⟨1 % p, Nat.mod_lt 1 hp⟩
          (repeatBlock negOnePeriodic.block (Nat.lcm p negOnePeriodic.block.length / negOnePeriodic.block.length))) →
      False) ∧
    (∀ (cert : NatRuleCert (Sym × Fin p)) (R1 R2 : SRS (Sym × Fin p)),
      checkNatRel cert (periodicSyms p) R1 R2 = true →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (dtPart (srsDiff T_rules B_rules)), r ∈ R1) →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (srsDiff T_rules B_rules), r ∈ R1 ∨ r ∈ R2) →
      ShiftInvariantBlockGen (.lmark, ⟨0, hp⟩) cert
        (labelStr (posPeriodicAct p hp) ⟨1 % p, Nat.mod_lt 1 hp⟩
          (repeatBlock oneFifthPeriodic.block (Nat.lcm p oneFifthPeriodic.block.length / oneFifthPeriodic.block.length))) →
      False) ∧
    (∀ (cert : NatRuleCert (Sym × Fin p)) (R1 R2 : SRS (Sym × Fin p)),
      checkNatRel cert (periodicSyms p) R1 R2 = true →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (dtPart (srsDiff TOdd8_no1_rules B_rules)), r ∈ R1) →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (srsDiff TOdd8_no1_rules B_rules), r ∈ R1 ∨ r ∈ R2) →
      ShiftInvariantBlockGen (.lmark, ⟨0, hp⟩) cert
        (labelStr (posPeriodicAct p hp) ⟨1 % p, Nat.mod_lt 1 hp⟩
          (repeatBlock negOnePeriodic.block (Nat.lcm p negOnePeriodic.block.length / negOnePeriodic.block.length))) →
      False) ∧
    (∀ (cert : NatRuleCert (Sym × Fin p)) (R1 R2 : SRS (Sym × Fin p)),
      checkNatRel cert (periodicSyms p) R1 R2 = true →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (dtPart (srsDiff TOdd8_no1_7_rules B_rules)), r ∈ R1) →
      (∀ r ∈ labelSRS (posPeriodicAct p hp) (finList p) (srsDiff TOdd8_no1_7_rules B_rules), r ∈ R1 ∨ r ∈ R2) →
      ShiftInvariantBlockGen (.lmark, ⟨0, hp⟩) cert
        (labelStr (posPeriodicAct p hp) ⟨1 % p, Nat.mod_lt 1 hp⟩
          (repeatBlock oneFifthPeriodic.block (Nat.lcm p oneFifthPeriodic.block.length / oneFifthPeriodic.block.length))) →
      False) := by
  have hneg1_blk : ∀ σ ∈ negOnePeriodic.block, σ ≠ .lmark ∧ σ ≠ .rmark := by
    intro σ hσ; simp [negOnePeriodic] at hσ; subst hσ; exact ⟨by decide, by decide⟩
  have h15_blk : ∀ σ ∈ oneFifthPeriodic.block, σ ≠ .lmark ∧ σ ≠ .rmark := by
    intro σ hσ
    simp only [oneFifthPeriodic, List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hneg1_tail : Canonical ([.lmark] ++ negOnePeriodic.tail) :=
    ⟨[], fun _ h => False.elim (List.not_mem_nil _ h), by simp [negOnePeriodic]⟩
  have h15_tail : Canonical ([.lmark] ++ oneFifthPeriodic.tail) := by
    refine ⟨[.f, .t], fun σ hσ => ?_, by simp [oneFifthPeriodic]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl <;> exact ⟨by decide, by decide⟩
  refine ⟨fun hp2 => ⟨posPeriodicAct_not_semanticModel p hp2 T_rules (by decide),
      posPeriodicAct_not_semanticModel p hp2 TOdd8_no1_rules (by decide),
      posPeriodicAct_not_semanticModel p hp2 TOdd8_no1_7_rules (by decide)⟩,
    fun cert R1 R2 hchk hdt hcov hinv =>
      nogo11c_pos_periodic_of_leftInf p hp T_rules negOnePeriodic (by decide) hneg1_blk .f
        (by decide) hneg1_tail negOne_leftInf_T cert R1 R2 hchk hdt hcov hinv,
    fun cert R1 R2 hchk hdt hcov hinv =>
      nogo11c_pos_periodic_of_leftInf p hp T_rules oneFifthPeriodic (by decide) h15_blk .f
        (by decide) h15_tail oneFifth_leftInf_T cert R1 R2 hchk hdt hcov hinv,
    fun cert R1 R2 hchk hdt hcov hinv =>
      nogo11c_pos_periodic_of_leftInf p hp TOdd8_no1_rules negOnePeriodic (by decide) hneg1_blk .f
        (by decide) hneg1_tail negOne_leftInf_TOdd8_no1 cert R1 R2 hchk hdt hcov hinv,
    fun cert R1 R2 hchk hdt hcov hinv =>
      nogo11c_pos_periodic_of_leftInf p hp TOdd8_no1_7_rules oneFifthPeriodic (by decide) h15_blk .f
        (by decide) h15_tail oneFifth_leftInf_TOdd8_no1_7 cert R1 R2 hchk hdt hcov hinv⟩

end CollatzResearch




