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

/-!
# Stage 14 Track E: Obstruction Theory & Negative-Integer Cycle Impossibility (`Stage14Obstructions.lean`)

Pure-`Init` Lean `v4.14.0` formalization (zero `Mathlib`, zero `sorry`, zero `admit`,
zero custom `axiom`, zero `native_decide`, zero `Lean.*`).

## Contents:
1. **Structural Impossibility on `TInt` Cycles (`§3.4`)**:
   - `trajectory_identity_int`: exact orbit identity `2^k * iterTInt k z = 3^S * z + C` (`C ≥ 0`).
   - `neg_cycle_pow3_gt_pow2`: any negative-integer periodic orbit (`x₀ < 0`, `p ≥ 1`,
     `iterTInt p x₀ = x₀`) satisfies `2 ^ p < 3 ^ S`.
   - `neg_cycle_two_mul_oddCount_gt`: `p < 2 * S` (hence `p / 2 < S`).
   - `neg_cycle_exists_three_mod_four`: by cyclic pigeonhole on `p` steps, there exists `i < p`
     with two consecutive odd steps `iterTInt i x₀` and `TInt (iterTInt i x₀)`, forcing
     `iterTInt i x₀ % 4 = 3`.
2. **Consequence 1 — `checkNo3Mod4Rank` & `ValidStrictModRank` Impossibility**:
   - `mem_tModSuccs_TInt`, `no_checkNo3Mod4Rank_of_neg_cycle`, `no_validStrictModRank_of_neg_cycle`.
3. **Consequence 2 — Connection to `VT(X)` / `labelledT` / `TMinus` & Concrete Target Instantiations**:
   - `tInt_cycle_lifts_mod`, `neg_cycle_labelledDT_rules_in_complement`,
     `not_vt_int_of_neg_cycle`, `not_sn_labelledT_stream_of_neg1`,
     `not_sn_labelledT_stream_of_neg5`, `not_sn_TMinus_lab_diff_of_neg5`.
   - Concrete instantiations for `-1` (`7 mod 8`) and `{-5, -7, -10}` (`{3, 1, 6} mod 8`)
     blocking `TOdd8_no1`, `TOdd8_no5`, `TOdd8_no7`, `TOdd8_no5_7`, `S_without_0`, `S_without_1`
     (and `CEven8_no0`).
4. **Consequence 3 — `B_rules`-Weak / Shift-Invariant Matrix Interpretation Impossibility (`No-Go #10` Integer Side)**:
   - `no_shift_inv_nat_cert_of_neg1` & `no_shift_inv_arctic_cert_of_neg1` (all `dim ≥ 1`).
   - `no_1d_b_weak_nat_cert_of_neg1` (all `1D` `B_rules`-weak `NatRuleCert`s).
   - `no_shift_inv_nat_cert_of_neg_cycle` (general `TInt` negative-integer cycle simulation).
5. **Phase 2 Synthesis — Unified `No-Go #9` (`O1.3` Integrality) + `No-Go #10` (`O2.2` `3n-1` Cycles)**:
   - `tInt_neg_cycle_to_HasCycleAvoid`, `not_vt_q2_of_neg_cycle`, `nogo9_of_neg_cycle`.
   - `nogo9_o1_3_integrality_separation`: unifying `1/5` (`X_stage13_M8`, `X_todd8_no1_7`) vs
     negative-integer cycles (`-1`, `{-5, -7, -10}`) and `ℤ_(6)` rigidity (`mod3_rigidity_counterexample`).
   - `nogo10_open_targets_synthesis` & `o1_3_o2_2_unified_obstruction_theorem`: combining
     `Stage14RationalCycles` + `Stage14LeftFiniteness` + `Stage14Obstructions`.
-/

namespace CollatzResearch

/-! ## Section 1: `TInt` Negative-Integer Cycle Structural Theorems -/

/-- `k`-fold iteration of `TInt` (`Stage13HumanProofs.lean:891`). -/
def iterTInt : Nat → Int → Int
  | 0, z => z
  | k + 1, z => iterTInt k (TInt z)

theorem iterTInt_succ_right (k : Nat) (z : Int) :
    iterTInt (k + 1) z = TInt (iterTInt k z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => simpa [iterTInt] using ih (TInt z)

theorem iterTInt_add (a b : Nat) (z : Int) :
    iterTInt (a + b) z = iterTInt b (iterTInt a z) := by
  induction a generalizing z with
  | zero => simp [iterTInt]
  | succ a ih => rw [Nat.succ_add, iterTInt, iterTInt, ih]

theorem iterTInt_mod_period {p : Nat} (_hp : 0 < p) {z : Int} (hcyc : iterTInt p z = z)
    (k : Nat) : iterTInt k z = iterTInt (k % p) z := by
  have hmul : ∀ q r : Nat, iterTInt (p * q + r) z = iterTInt r z := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have heq : p * (q + 1) + r = p + (p * q + r) := by
        rw [Nat.mul_succ]; omega
      rw [heq, iterTInt_add, hcyc, ih]
  have hdiv : p * (k / p) + k % p = k := Nat.div_add_mod k p
  have heq := hmul (k / p) (k % p)
  rw [hdiv] at heq
  exact heq

theorem tInt_neg_of_neg {z : Int} (hz : z < 0) : TInt z < 0 := by
  unfold TInt
  split <;> omega

theorem iterTInt_neg_of_neg (k : Nat) {z : Int} (hz : z < 0) : iterTInt k z < 0 := by
  induction k generalizing z with
  | zero => exact hz
  | succ k ih => exact ih (tInt_neg_of_neg hz)

/-- Binary parity bit `0` or `1` of an integer `z` (`0` iff `2 ∣ z`). -/
def intParity (z : Int) : Nat :=
  if z % 2 = 0 then 0 else 1

/-- Number of odd `TInt` steps in `0 .. k-1` starting from `z`. -/
def oddCountInt : Nat → Int → Nat
  | 0, _ => 0
  | k + 1, z => oddCountInt k z + intParity (iterTInt k z)

/-- Nonnegative integer correction sum `C_k(z) ≥ 0` in `2^k * TInt^k(z) = 3^S * z + C_k(z)`. -/
def corrInt : Nat → Int → Nat
  | 0, _ => 0
  | k + 1, z =>
    if intParity (iterTInt k z) = 0 then corrInt k z
    else 3 * corrInt k z + 2 ^ k

theorem intParity_le_one (z : Int) : intParity z ≤ 1 := by
  unfold intParity
  split <;> omega

theorem tInt_step_identity (z : Int) :
    2 * TInt z = ((3 ^ intParity z : Nat) : Int) * z + ((intParity z : Nat) : Int) := by
  unfold TInt intParity
  by_cases h : z % 2 = 0
  · simp only [h, ↓reduceIte, Nat.pow_zero]
    omega
  · simp only [h, ↓reduceIte, Nat.pow_one]
    omega

/-- Exact integer orbit identity: `2^k * TInt^k(z) = 3^(oddCountInt k z) * z + corrInt k z`. -/
theorem trajectory_identity_int (k : Nat) (z : Int) :
    ((2 ^ k : Nat) : Int) * iterTInt k z =
      ((3 ^ oddCountInt k z : Nat) : Int) * z + ((corrInt k z : Nat) : Int) := by
  induction k with
  | zero => simp [iterTInt, oddCountInt, corrInt]
  | succ k ih =>
    rw [iterTInt_succ_right]
    have hstep := tInt_step_identity (iterTInt k z)
    have hpow2 : ((2 ^ (k + 1) : Nat) : Int) * TInt (iterTInt k z) =
        ((2 ^ k : Nat) : Int) * (2 * TInt (iterTInt k z)) := by
      rw [Nat.pow_succ, Int.ofNat_mul, Int.mul_assoc]
      simp [Int.mul_comm]
    rw [hpow2, hstep]
    unfold oddCountInt corrInt
    by_cases hp : intParity (iterTInt k z) = 0
    · simp only [hp, Nat.add_zero, ↓reduceIte, Nat.pow_zero]
      change ((2 ^ k : Nat) : Int) * (1 * iterTInt k z + 0) =
        ((3 ^ oddCountInt k z : Nat) : Int) * z + ((corrInt k z : Nat) : Int)
      rw [Int.one_mul, Int.add_zero]
      exact ih
    · have hp1 : intParity (iterTInt k z) = 1 := by
        have := intParity_le_one (iterTInt k z)
        omega
      simp only [hp1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.pow_one]
      have h3_eq : ((3 : Nat) : Int) = 3 := rfl
      have h1_eq : ((1 : Nat) : Int) = 1 := rfl
      have hmul : ((2 ^ k : Nat) : Int) * (((3 : Nat) : Int) * iterTInt k z + ((1 : Nat) : Int)) =
          3 * (((2 ^ k : Nat) : Int) * iterTInt k z) + ((2 ^ k : Nat) : Int) := by
        rw [h3_eq, h1_eq, Int.mul_add, Int.mul_one, ← Int.mul_assoc,
          Int.mul_comm ((2 ^ k : Nat) : Int) 3, Int.mul_assoc]
      rw [hmul, ih, Nat.pow_succ, Int.ofNat_mul, Int.ofNat_add, Int.ofNat_mul]
      rw [Int.mul_add, Int.add_assoc, ← Int.mul_assoc 3 _ z,
        Int.mul_comm (3 : Int) ((3 ^ oddCountInt k z : Nat) : Int)]
      rfl

private theorem two_pow_ne_three_pow {p : Nat} (hp : 0 < p) (S : Nat) : 2 ^ p ≠ 3 ^ S := by
  intro heq
  have h2_even : (2 ^ p) % 2 = 0 := by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have h3_odd : (3 ^ S) % 2 = 1 := by
    clear heq
    induction S with
    | zero => rfl
    | succ S ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  rw [heq] at h2_even
  omega

/-- **Negative-Cycle Expansion Law (`3^S > 2^p`)**:
    Any periodic negative-integer `TInt` orbit (`x₀ < 0`, `p ≥ 1`, `iterTInt p x₀ = x₀`)
    satisfies `2 ^ p < 3 ^ oddCountInt p x₀`. -/
theorem neg_cycle_pow3_gt_pow2 {x0 : Int} {p : Nat}
    (hx0 : x0 < 0) (hp : 0 < p) (hcyc : iterTInt p x0 = x0) :
    2 ^ p < 3 ^ oddCountInt p x0 := by
  have hid := trajectory_identity_int p x0
  rw [hcyc] at hid
  have hne : 2 ^ p ≠ 3 ^ oddCountInt p x0 := two_pow_ne_three_pow hp (oddCountInt p x0)
  by_cases hlt : 3 ^ oddCountInt p x0 < 2 ^ p
  · exfalso
    have hpos : (0 : Int) < ((2 ^ p : Nat) : Int) - ((3 ^ oddCountInt p x0 : Nat) : Int) := by
      omega
    have hneg_prod : (((2 ^ p : Nat) : Int) - ((3 ^ oddCountInt p x0 : Nat) : Int)) * x0 < 0 :=
      Int.mul_neg_of_pos_of_neg hpos hx0
    rw [Int.sub_mul] at hneg_prod
    omega
  · omega

private theorem pow3_lt_pow4 {S : Nat} (hS : 0 < S) : 3 ^ S < 2 ^ (2 * S) := by
  have hlt4 : 3 ^ S < 4 ^ S := by
    induction S with
    | zero => omega
    | succ S ih =>
      cases S with
      | zero => decide
      | succ S' =>
        have hih := ih (Nat.zero_lt_succ S')
        rw [Nat.pow_succ, Nat.pow_succ]
        have h1 : 3 ^ (S' + 1) * 3 < 4 ^ (S' + 1) * 3 := Nat.mul_lt_mul_of_pos_right hih (by decide)
        have hpos4 : 0 < 4 ^ (S' + 1) := Nat.pow_pos (by decide)
        omega
  have h4 : 2 ^ (2 * S) = 4 ^ S := by
    rw [Nat.pow_mul]
  rw [h4]
  exact hlt4

private theorem pow2_lt_iff {a b : Nat} : 2 ^ a < 2 ^ b → a < b := by
  intro hlt
  by_cases h : a < b
  · exact h
  · exfalso
    have hle : b ≤ a := by omega
    have hpow : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hle
    omega

/-- **Strict Majority of Odd Steps (`p < 2 * S` and `p / 2 < S`)**:
    Every negative-integer `TInt`-cycle of period `p ≥ 1` has strictly more than `p / 2` odd steps. -/
theorem neg_cycle_two_mul_oddCount_gt {x0 : Int} {p : Nat}
    (hx0 : x0 < 0) (hp : 0 < p) (hcyc : iterTInt p x0 = x0) :
    p < 2 * oddCountInt p x0 ∧ p / 2 < oddCountInt p x0 := by
  have hgt := neg_cycle_pow3_gt_pow2 hx0 hp hcyc
  have hSpos : 0 < oddCountInt p x0 := by
    by_cases h0 : oddCountInt p x0 = 0
    · rw [h0, Nat.pow_zero] at hgt
      have h2ge : 2 ≤ 2 ^ p := by
        obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
        rw [Nat.pow_succ]
        have : 1 ≤ 2 ^ p' := Nat.pow_pos (by decide)
        omega
      omega
    · omega
  have hlt4 := pow3_lt_pow4 hSpos
  have hlt2 : p < 2 * oddCountInt p x0 := pow2_lt_iff (Nat.lt_trans hgt hlt4)
  exact ⟨hlt2, by omega⟩

private def sumPrefix (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumPrefix f n + f n

private theorem sumPrefix_add_le {f g : Nat → Nat} {n : Nat}
    (hle : ∀ i, i < n → f i ≤ g i) : sumPrefix f n ≤ sumPrefix g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumPrefix]
    exact Nat.add_le_add (ih (fun i hi => hle i (Nat.lt_trans hi (Nat.lt_succ_self n))))
      (hle n (Nat.lt_succ_self n))

private theorem sumPrefix_const_one (n : Nat) : sumPrefix (fun _ => 1) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumPrefix, ih]

private theorem sumPrefix_add (f g : Nat → Nat) (n : Nat) :
    sumPrefix (fun i => f i + g i) n = sumPrefix f n + sumPrefix g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumPrefix, ih]
    omega

private theorem sumPrefix_shift_mod {p : Nat} (hp : 0 < p) (f : Nat → Nat) :
    sumPrefix (fun i => f ((i + 1) % p)) p = sumPrefix f p := by
  cases p with
  | zero => omega
  | succ p' =>
    cases p' with
    | zero => simp [sumPrefix]
    | succ p'' =>
      let m := p'' + 2
      have hlow : ∀ k, k ≤ m - 1 →
          sumPrefix (fun i => f ((i + 1) % m)) k = sumPrefix (fun i => f (i + 1)) k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [sumPrefix]
          have hmod : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt (by omega)
          rw [ih (by omega), hmod]
      have hshift : ∀ k, sumPrefix (fun i => f (i + 1)) k + f 0 = f k + sumPrefix f k := by
        intro k
        induction k with
        | zero => simp [sumPrefix]
        | succ k ih =>
          simp only [sumPrefix]
          omega
      have hm_eq : m - 1 + 1 = m := by omega
      change sumPrefix (fun i => f ((i + 1) % m)) m = sumPrefix f m
      have hlhs : sumPrefix (fun i => f ((i + 1) % m)) m =
          sumPrefix (fun i => f ((i + 1) % m)) (m - 1) + f (((m - 1) + 1) % m) := by
        have hstep : ∀ k, sumPrefix (fun i => f ((i + 1) % m)) (k + 1) =
            sumPrefix (fun i => f ((i + 1) % m)) k + f ((k + 1) % m) := fun _ => rfl
        have h1 := hstep (m - 1)
        rwa [hm_eq] at h1
      have hrhs : sumPrefix f m = sumPrefix f (m - 1) + f (m - 1) := by
        have hstep : ∀ k, sumPrefix f (k + 1) = sumPrefix f k + f k := fun _ => rfl
        have h1 := hstep (m - 1)
        rwa [hm_eq] at h1
      rw [hlhs, hrhs, hlow (m - 1) (Nat.le_refl _)]
      have hm_mod : ((m - 1) + 1) % m = 0 := by
        rw [hm_eq]
        exact Nat.mod_self m
      rw [hm_mod, Nat.add_comm (sumPrefix f (m - 1))]
      exact hshift (m - 1)

private theorem sumPrefix_oddCountInt (k : Nat) (z : Int) :
    sumPrefix (fun i => intParity (iterTInt i z)) k = oddCountInt k z := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumPrefix, oddCountInt, ih]

/-- **Consecutive-Odd-Steps Pigeonhole Theorem**:
    Every negative-integer `TInt`-cycle (`x₀ < 0`, `p ≥ 1`, `iterTInt p x₀ = x₀`)
    contains some index `i < p` where both `iterTInt i x₀` and `TInt (iterTInt i x₀)` are odd. -/
theorem neg_cycle_exists_consecutive_odd {x0 : Int} {p : Nat}
    (hx0 : x0 < 0) (hp : 0 < p) (hcyc : iterTInt p x0 = x0) :
    ∃ i : Nat, i < p ∧ intParity (iterTInt i x0) = 1 ∧ intParity (TInt (iterTInt i x0)) = 1 := by
  have hm := (neg_cycle_two_mul_oddCount_gt hx0 hp hcyc).1
  apply Classical.byContradiction
  intro hnone
  let b : Nat → Nat := fun i => intParity (iterTInt i x0)
  have hnext : ∀ i, i < p → b ((i + 1) % p) = intParity (TInt (iterTInt i x0)) := by
    intro i hi
    dsimp [b]
    rw [← iterTInt_succ_right]
    by_cases hlast : i + 1 < p
    · rw [Nat.mod_eq_of_lt hlast]
    · have heq : i + 1 = p := by omega
      rw [heq, Nat.mod_self, hcyc]
      rfl
  have hle1 : ∀ i, i < p → b i + b ((i + 1) % p) ≤ 1 := by
    intro i hi
    have hb1 : b i ≤ 1 := intParity_le_one _
    have hb2 : b ((i + 1) % p) ≤ 1 := intParity_le_one _
    by_cases hbi : b i = 1
    · by_cases hbn : b ((i + 1) % p) = 1
      · exfalso
        apply hnone
        refine ⟨i, hi, hbi, ?_⟩
        rw [← hnext i hi]
        exact hbn
      · omega
    · omega
  have hsum_le : sumPrefix (fun i => b i + b ((i + 1) % p)) p ≤ p := by
    calc sumPrefix (fun i => b i + b ((i + 1) % p)) p
        ≤ sumPrefix (fun _ => 1) p := sumPrefix_add_le hle1
      _ = p := sumPrefix_const_one p
  have hsum_eq : sumPrefix (fun i => b i + b ((i + 1) % p)) p = 2 * oddCountInt p x0 := by
    rw [sumPrefix_add, sumPrefix_shift_mod hp b, sumPrefix_oddCountInt]
    omega
  omega

/-- **Negative-Cycle `3 (mod 4)` Forcing Theorem**:
    Every negative-integer `TInt`-cycle (`x₀ < 0`, `p ≥ 1`, `iterTInt p x₀ = x₀`)
    visits some integer `x_i = iterTInt i x₀` (`i < p`) with `x_i % 4 = 3`. -/
theorem neg_cycle_exists_three_mod_four {x0 : Int} {p : Nat}
    (hx0 : x0 < 0) (hp : 0 < p) (hcyc : iterTInt p x0 = x0) :
    ∃ i : Nat, i < p ∧ iterTInt i x0 % 4 = 3 ∧
      intParity (iterTInt i x0) = 1 ∧ intParity (TInt (iterTInt i x0)) = 1 := by
  obtain ⟨i, hi, ho1, ho2⟩ := neg_cycle_exists_consecutive_odd hx0 hp hcyc
  refine ⟨i, hi, ?_, ho1, ho2⟩
  let z := iterTInt i x0
  change intParity z = 1 at ho1
  change intParity (TInt z) = 1 at ho2
  unfold intParity at ho1 ho2
  unfold TInt at ho2
  have hz_odd : z % 2 ≠ 0 := by
    intro h; simp [h] at ho1
  simp only [hz_odd, ↓reduceIte] at ho2
  have hTz_odd : ((3 * z + 1) / 2) % 2 ≠ 0 := by
    intro h; simp [h] at ho2
  omega

theorem neg1_cycle : (-1 : Int) < 0 ∧ 0 < 1 ∧ iterTInt 1 (-1) = -1 := by
  decide

theorem neg5_cycle : (-5 : Int) < 0 ∧ 0 < 3 ∧ iterTInt 3 (-5) = -5 := by
  decide

/-! ## Section 2: Consequence 1 — `checkNo3Mod4Rank` & `ValidStrictModRank` Impossibility -/

/-- Canonical residue in `{0, ..., m - 1}` of an integer `z` modulo `m > 0`. -/
def intModNat (z : Int) (m : Nat) : Nat :=
  Int.toNat (z % (m : Int))

theorem intModNat_lt (z : Int) {m : Nat} (hm : 0 < m) : intModNat z m < m := by
  unfold intModNat
  have hpos : (0 : Int) < (m : Int) := by omega
  have h1 : 0 ≤ z % (m : Int) := Int.emod_nonneg z (by omega)
  have h2 : z % (m : Int) < (m : Int) := Int.emod_lt_of_pos z hpos
  omega

theorem intModNat_ofNat_eq (z : Int) {m : Nat} (hm : 0 < m) :
    (intModNat z m : Int) = z % (m : Int) := by
  unfold intModNat
  have h1 : 0 ≤ z % (m : Int) := Int.emod_nonneg z (by omega)
  omega

theorem intModNat_mod_two (z : Int) {M : Nat} (hM : 0 < M) :
    intModNat z (2 * M) % 2 = intParity z := by
  have h2M : 0 < 2 * M := by omega
  have hof := intModNat_ofNat_eq z h2M
  have hdvd : (2 : Int) ∣ ((2 * M : Nat) : Int) := ⟨(M : Int), by omega⟩
  have hmod2 : (z % ((2 * M : Nat) : Int)) % 2 = z % 2 := Int.emod_emod_of_dvd z hdvd
  unfold intParity
  by_cases h : z % 2 = 0
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]; omega

theorem intModNat_mod_four (z : Int) {M : Nat} (hM : 0 < M) (hMeven : M % 2 = 0) :
    ((intModNat z (2 * M) % 4 : Nat) : Int) = z % 4 := by
  have h2M : 0 < 2 * M := by omega
  have hof := intModNat_ofNat_eq z h2M
  have hdvd : (4 : Int) ∣ ((2 * M : Nat) : Int) := ⟨((M / 2 : Nat) : Int), by omega⟩
  have hmod4 : (z % ((2 * M : Nat) : Int)) % 4 = z % 4 := Int.emod_emod_of_dvd z hdvd
  omega

private theorem int_mod_add_mul_mod_nonneg {a : Int} {b m : Nat} (_hm : 0 < m) :
    Int.toNat ((a * (m : Int) + (b : Int)) % (m : Int)) = b % m := by
  have h1 : (a * (m : Int) + (b : Int)) % (m : Int) = (b : Int) % (m : Int) := by
    rw [Int.add_emod, Int.mul_emod_left, Int.zero_add, Int.emod_emod]
  rw [h1]
  omega

/-- Every `TInt` step projects to an edge of `tModSuccs M` modulo `2 * M`. -/
theorem mem_tModSuccs_TInt {M : Nat} (hM : 0 < M) (z : Int) :
    intModNat (TInt z) (2 * M) ∈ tModSuccs M (intModNat z (2 * M)) := by
  have h2M : 0 < 2 * M := by omega
  let q : Int := z / ((2 * M : Nat) : Int)
  let r : Nat := intModNat z (2 * M)
  have hr_eq : (r : Int) = z % ((2 * M : Nat) : Int) := intModNat_ofNat_eq z h2M
  have hz : z = ((2 * M : Nat) : Int) * q + (r : Int) := by
    rw [hr_eq]
    exact (Int.ediv_add_emod z ((2 * M : Nat) : Int)).symm
  change intModNat (TInt z) (2 * M) ∈ tModSuccs M r
  by_cases hpar : z % 2 = 0
  · have hr_par : r % 2 = 0 := by
      have := intModNat_mod_two z hM
      change r % 2 = intParity z at this
      unfold intParity at this
      simp only [hpar, ↓reduceIte] at this
      exact this
    have hz_even : z = 2 * ((M : Int) * q + ((r / 2 : Nat) : Int)) := by
      rw [hz, Int.mul_add, ← Int.mul_assoc]
      have h2M_eq : ((2 * M : Nat) : Int) = 2 * (M : Int) := by omega
      rw [h2M_eq, Int.mul_assoc 2 (M : Int) q]
      have hr2 : (r : Int) = 2 * ((r / 2 : Nat) : Int) := by omega
      rw [hr2]
    have hTz : TInt z = (M : Int) * q + ((r / 2 : Nat) : Int) := by
      unfold TInt
      simp only [hpar, ↓reduceIte]
      rw [hz_even, Int.mul_ediv_cancel_left _ (by decide)]
    unfold tModSuccs
    simp only [hr_par, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hq2 : q % 2 = 0
    · left
      let k : Int := q / 2
      have hqk : q = 2 * k := by omega
      have hTz' : TInt z = k * ((2 * M : Nat) : Int) + ((r / 2 : Nat) : Int) := by
        rw [hTz, hqk]
        have h2M_eq : ((2 * M : Nat) : Int) = 2 * (M : Int) := by omega
        rw [h2M_eq, Int.mul_comm (M : Int) (2 * k), Int.mul_assoc 2 k (M : Int),
          Int.mul_comm 2 (k * (M : Int)), Int.mul_assoc k (M : Int) 2,
          Int.mul_comm (M : Int) 2]
      unfold intModNat
      rw [hTz']
      exact int_mod_add_mul_mod_nonneg h2M
    · right
      let k : Int := q / 2
      have hqk : q = 2 * k + 1 := by omega
      have hTz' : TInt z = k * ((2 * M : Nat) : Int) + ((r / 2 + M : Nat) : Int) := by
        rw [hTz, hqk, Int.mul_add, Int.mul_one]
        have h2M_eq : ((2 * M : Nat) : Int) = 2 * (M : Int) := by omega
        have hadd : ((r / 2 + M : Nat) : Int) = ((r / 2 : Nat) : Int) + (M : Int) := by omega
        rw [h2M_eq, hadd]
        have hcalc : (M : Int) * (2 * k) = k * (2 * (M : Int)) := by
          rw [Int.mul_comm (M : Int) (2 * k), Int.mul_assoc 2 k (M : Int),
            Int.mul_comm 2 (k * (M : Int)), Int.mul_assoc k (M : Int) 2,
            Int.mul_comm (M : Int) 2]
        rw [hcalc]
        omega
      unfold intModNat
      rw [hTz']
      exact int_mod_add_mul_mod_nonneg h2M
  · have hr_par : r % 2 = 1 := by
      have := intModNat_mod_two z hM
      change r % 2 = intParity z at this
      unfold intParity at this
      simp only [hpar, ↓reduceIte] at this
      exact this
    have hr_ne0 : r % 2 ≠ 0 := by omega
    have h3z1 : 3 * z + 1 = 2 * (3 * (M : Int) * q + (((3 * r + 1) / 2 : Nat) : Int)) := by
      have h3r : ((3 * r + 1 : Nat) : Int) = 2 * (((3 * r + 1) / 2 : Nat) : Int) := by omega
      have h2M_eq : ((2 * M : Nat) : Int) = 2 * (M : Int) := by omega
      have h3r' : 3 * (r : Int) + 1 = ((3 * r + 1 : Nat) : Int) := by omega
      rw [hz, Int.mul_add, h2M_eq, Int.add_assoc, h3r', h3r, Int.mul_add]
      have hsw : 3 * (2 * (M : Int) * q) = 2 * (3 * (M : Int) * q) := by ac_rfl
      rw [hsw]
    have hTz : TInt z = 3 * (M : Int) * q + (((3 * r + 1) / 2 : Nat) : Int) := by
      unfold TInt
      simp only [hpar, ↓reduceIte]
      rw [h3z1, Int.mul_ediv_cancel_left _ (by decide)]
    unfold tModSuccs
    simp only [hr_ne0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hq2 : q % 2 = 0
    · left
      let k : Int := q / 2
      have hqk : q = 2 * k := by omega
      have hTz' : TInt z = (3 * k) * ((2 * M : Nat) : Int) + (((3 * r + 1) / 2 : Nat) : Int) := by
        rw [hTz, hqk]
        have h2M_eq : ((2 * M : Nat) : Int) = 2 * (M : Int) := by omega
        rw [h2M_eq]
        have hcalc : 3 * (M : Int) * (2 * k) = (3 * k) * (2 * (M : Int)) := by ac_rfl
        rw [hcalc]
      unfold intModNat
      rw [hTz']
      exact int_mod_add_mul_mod_nonneg h2M
    · right
      let k : Int := q / 2
      have hqk : q = 2 * k + 1 := by omega
      have hTz' : TInt z = (3 * k + 1) * ((2 * M : Nat) : Int) + (((3 * r + 1) / 2 + M : Nat) : Int) := by
        rw [hTz, hqk]
        have h2M_eq : ((2 * M : Nat) : Int) = 2 * (M : Int) := by omega
        have hadd : (((3 * r + 1) / 2 + M : Nat) : Int) =
            (((3 * r + 1) / 2 : Nat) : Int) + (M : Int) := by omega
        rw [h2M_eq, hadd]
        have h1 : 3 * (M : Int) * (2 * k) = (3 * k) * (2 * (M : Int)) := by ac_rfl
        rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.one_mul, h1]
        omega
      unfold intModNat
      rw [hTz']
      exact int_mod_add_mul_mod_nonneg h2M

private theorem checkNo3Mod4Rank_spec' (M : Nat) (_hM : 0 < M)
    (avoid : Nat → Bool) (rank : Nat → Nat)
    (hchk : checkNo3Mod4Rank M avoid rank = true)
    {r s : Nat} (hr : r < 2 * M) (har : avoid r = false)
    (hs : s ∈ tModSuccs M r) (has : avoid s = false) :
    rank s ≤ rank r ∧ (r % 2 = 1 → rank s = rank r → r % 4 = 1) := by
  unfold checkNo3Mod4Rank at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk r (List.mem_range.mpr hr)
  simp only [har, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
  have h2 := h1 s hs
  simp only [has, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at h2
  refine ⟨h2.1, fun hro hreq => ?_⟩
  rcases h2.2 with (h | h) | h
  · exact absurd hro h
  · exact absurd hreq h
  · exact h

/-- **Consequence 1a (`no_checkNo3Mod4Rank_of_neg_cycle`)**:
    No `checkNo3Mod4Rank` certificate can exist for any avoidance predicate `avoid`
    (with `M > 0`, `M % 2 = 0`) that is avoided by a `TInt` negative-integer cycle! -/
theorem no_checkNo3Mod4Rank_of_neg_cycle (M : Nat) (hM : 0 < M) (hMeven : M % 2 = 0)
    (avoid : Nat → Bool) (rank : Nat → Nat)
    {x0 : Int} {p : Nat} (hx0 : x0 < 0) (hp : 0 < p) (hcyc : iterTInt p x0 = x0)
    (hav : ∀ i : Nat, i < p → avoid (intModNat (iterTInt i x0) (2 * M)) = false) :
    checkNo3Mod4Rank M avoid rank = false := by
  cases hchk : checkNo3Mod4Rank M avoid rank
  · rfl
  · exfalso
    have h2M : 0 < 2 * M := by omega
    have hav_all : ∀ k : Nat, avoid (intModNat (iterTInt k x0) (2 * M)) = false := by
      intro k
      rw [iterTInt_mod_period hp hcyc k]
      exact hav (k % p) (Nat.mod_lt k hp)
    let R : Nat → Nat := fun k => rank (intModNat (iterTInt k x0) (2 * M))
    have hstep_le : ∀ k : Nat, R (k + 1) ≤ R k := by
      intro k
      dsimp [R]
      rw [iterTInt_succ_right]
      exact (checkNo3Mod4Rank_spec' M hM avoid rank hchk
        (intModNat_lt _ h2M) (hav_all k)
        (mem_tModSuccs_TInt hM (iterTInt k x0))
        (by rw [← iterTInt_succ_right]; exact hav_all (k + 1))).1
    have hmon : ∀ a b : Nat, a ≤ b → R b ≤ R a := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih => exact Nat.le_trans (hstep_le (a + d)) (ih (Nat.le_add_right a d))
    have hRp : R p = R 0 := by simp [R, hcyc, iterTInt]
    have hconst : ∀ i : Nat, i < p → R (i + 1) = R i := by
      intro i hi
      have h1 : R p ≤ R (i + 1) := hmon (i + 1) p hi
      have h2 : R (i + 1) ≤ R i := hstep_le i
      have h3 : R i ≤ R 0 := hmon 0 i (Nat.zero_le i)
      omega
    obtain ⟨i, hi, hm4, ho1, _⟩ := neg_cycle_exists_three_mod_four hx0 hp hcyc
    have hsuc : intModNat (iterTInt (i + 1) x0) (2 * M) ∈
        tModSuccs M (intModNat (iterTInt i x0) (2 * M)) := by
      rw [iterTInt_succ_right]
      exact mem_tModSuccs_TInt hM (iterTInt i x0)
    have hspec := checkNo3Mod4Rank_spec' M hM avoid rank hchk
      (intModNat_lt (iterTInt i x0) h2M) (hav_all i) hsuc (hav_all (i + 1))
    have hr_odd : intModNat (iterTInt i x0) (2 * M) % 2 = 1 := by
      rw [intModNat_mod_two _ hM]; exact ho1
    have hr_eq : rank (intModNat (iterTInt (i + 1) x0) (2 * M)) =
        rank (intModNat (iterTInt i x0) (2 * M)) := hconst i hi
    have hr_mod4_1 : intModNat (iterTInt i x0) (2 * M) % 4 = 1 := hspec.2 hr_odd hr_eq
    have hr_mod4_3 := intModNat_mod_four (iterTInt i x0) hM hMeven
    omega

/-- **Consequence 1b (`no_validStrictModRank_of_neg_cycle`)**:
    No `ValidStrictModRank` table (`Stage14RationalCycles.ValidStrictModRank`) can exist for any `avoid` avoided by a `TInt` negative cycle. -/
theorem no_validStrictModRank_of_neg_cycle (M : Nat) (hM : 0 < M)
    (avoid : Nat → Bool) (rank : Nat → Nat)
    {x0 : Int} {p : Nat} (_hx0 : x0 < 0) (hp : 0 < p) (hcyc : iterTInt p x0 = x0)
    (hav : ∀ i : Nat, i < p → avoid (intModNat (iterTInt i x0) (2 * M)) = false) :
    ¬ ValidStrictModRank M avoid rank := by
  intro hval
  have h2M : 0 < 2 * M := by omega
  have hav_all : ∀ k : Nat, avoid (intModNat (iterTInt k x0) (2 * M)) = false := by
    intro k
    rw [iterTInt_mod_period hp hcyc k]
    exact hav (k % p) (Nat.mod_lt k hp)
  let R : Nat → Nat := fun k => rank (intModNat (iterTInt k x0) (2 * M))
  have hstep_lt : ∀ k : Nat, R (k + 1) < R k := by
    intro k
    dsimp [R]
    rw [iterTInt_succ_right]
    exact hval _ (intModNat_lt _ h2M) (hav_all k) _
      (mem_tModSuccs_TInt hM (iterTInt k x0))
      (by rw [← iterTInt_succ_right]; exact hav_all (k + 1))
  have hlt_mon : ∀ k : Nat, 0 < k → R k < R 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact hstep_lt 0
      | succ k' => exact Nat.lt_trans (hstep_lt (k' + 1)) (ih (Nat.zero_lt_succ k'))
  have hlt_p := hlt_mon p hp
  have hRp : R p = R 0 := by simp [R, hcyc, iterTInt]
  omega

/-! ## Section 3: Consequence 2 — `VT(X)` / `labelledT` / `TMinus` & Concrete Target Instantiations -/

/-- **Lifting of a `TInt` Negative-Integer Cycle to `tModSuccs M`**:
    Every `TInt` negative-integer cycle avoiding `resPred` modulo `2 * M` yields a closed
    periodic walk in `tModSuccs M` avoiding `resPred`. -/
theorem tInt_cycle_lifts_mod (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    {x0 : Int} {p : Nat} (hp : 0 < p) (hcyc : iterTInt p x0 = x0)
    (hav : ∀ i : Nat, i < p → resPred (intModNat (iterTInt i x0) (2 * M)) = false) :
    let r := fun i => intModNat (iterTInt i x0) (2 * M)
    (∀ i : Nat, r i < 2 * M ∧ resPred (r i) = false) ∧
    (∀ i : Nat, r ((i + 1) % p) ∈ tModSuccs M (r i)) ∧
    r p = r 0 := by
  have h2M : 0 < 2 * M := by omega
  dsimp only
  refine ⟨fun i => ⟨intModNat_lt _ h2M, ?_⟩, fun i => ?_, by simp [hcyc, iterTInt]⟩
  · rw [iterTInt_mod_period hp hcyc i]
    exact hav (i % p) (Nat.mod_lt i hp)
  · rw [← iterTInt_mod_period hp hcyc (i + 1), iterTInt_succ_right]
    exact mem_tModSuccs_TInt hM (iterTInt i x0)

/-- The active `DT` rule of `labelledT M hM` at an integer state `z` modulo `2 * M`. -/
def activeLabelledDTRule (M : Nat) (hM : 0 < M) (z : Int) : Rule (Sym × Fin M) :=
  let r := intModNat z (2 * M)
  let q : Fin M := ⟨r / 2, by have := intModNat_lt z (by omega : 0 < 2 * M); omega⟩
  if r % 2 = 0 then
    { lhs := [(.f, q), (.rmark, ⟨(2 * q.val) % M, Nat.mod_lt _ hM⟩)]
    , rhs := [(.rmark, q)] }
  else
    { lhs := [(.t, q), (.rmark, ⟨(2 * q.val + 1) % M, Nat.mod_lt _ hM⟩)]
    , rhs := [(.d2, q), (.rmark, ⟨(3 * q.val + 2) % M, Nat.mod_lt _ hM⟩)] }

/-- **Connection to `labelledT` (`neg_cycle_labelledDT_rules_in_complement`)**:
    For every `i`, the active `DT` rule of `labelledT M hM` at `iterTInt i x0` belongs to
    `labelledComplement (labelledT M hM) (dtRulesForResidues M hM resPred)` whenever
    `resPred` is avoided by the `TInt` cycle modulo `2 * M`. -/
theorem neg_cycle_labelledDT_rules_in_complement (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    {x0 : Int} {p : Nat} (hp : 0 < p) (hcyc : iterTInt p x0 = x0)
    (hav : ∀ i : Nat, i < p → resPred (intModNat (iterTInt i x0) (2 * M)) = false) :
    ∀ i : Nat,
      activeLabelledDTRule M hM (iterTInt i x0) ∈
        labelledComplement (labelledT M hM) (dtRulesForResidues M hM resPred) := by
  intro i
  have h2M : 0 < 2 * M := by omega
  have hres_false : resPred (intModNat (iterTInt i x0) (2 * M)) = false := by
    rw [iterTInt_mod_period hp hcyc i]
    exact hav (i % p) (Nat.mod_lt i hp)
  let r := intModNat (iterTInt i x0) (2 * M)
  have hr_lt : r < 2 * M := intModNat_lt _ h2M
  let q : Fin M := ⟨r / 2, by omega⟩
  have hT : activeLabelledDTRule M hM (iterTInt i x0) ∈ labelledT M hM := by
    unfold activeLabelledDTRule
    dsimp only [r, q]
    by_cases hpar : r % 2 = 0
    · simp only [hpar, ↓reduceIte]
      rw [labelledT_split M hM]
      refine List.mem_append_left _ ?_
      simp only [labelledDT, labelSRS, DT_rules, List.mem_flatMap, List.mem_map]
      exact ⟨{ lhs := [.f, .rmark], rhs := [.rmark] }, by decide, q, mem_finList M q, rfl⟩
    · simp only [hpar, ↓reduceIte]
      rw [labelledT_split M hM]
      refine List.mem_append_left _ ?_
      simp only [labelledDT, labelSRS, DT_rules, List.mem_flatMap, List.mem_map]
      exact ⟨{ lhs := [.t, .rmark], rhs := [.d2, .rmark] }, by decide, q, mem_finList M q, rfl⟩
  have hnotX : activeLabelledDTRule M hM (iterTInt i x0) ∉ dtRulesForResidues M hM resPred := by
    intro hmem
    obtain ⟨q', ⟨hp', hreq⟩ | ⟨hp', hreq⟩⟩ := (mem_dtRulesForResidues_iff M hM resPred _).mp hmem
    · unfold activeLabelledDTRule at hreq
      by_cases hpar : r % 2 = 0
      · simp only [hpar, ↓reduceIte, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
        have hqeq : q'.val = r / 2 := congrArg Fin.val hreq.1.1.2.symm
        have hr_eq : 2 * q'.val = r := by omega
        rw [hr_eq, hres_false] at hp'
        cases hp'
      · simp only [hpar, ↓reduceIte, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
        cases hreq.1.1.1
    · unfold activeLabelledDTRule at hreq
      by_cases hpar : r % 2 = 0
      · simp only [hpar, ↓reduceIte, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
        cases hreq.1.1.1
      · simp only [hpar, ↓reduceIte, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
        have hqeq : q'.val = r / 2 := congrArg Fin.val hreq.1.1.2.symm
        have hr_eq : 2 * q'.val + 1 = r := by omega
        rw [hr_eq, hres_false] at hp'
        cases hp'
  exact List.mem_filter.mpr ⟨hT, by simp [hnotX]⟩

/-- Integer-level visitation predicate `VT_Int(M, resPred)`: every nonzero integer avoiding
    `resPred` modulo `2 * M` eventually reaches `1` under `iterTInt`. -/
def VT_Int (M : Nat) (resPred : Nat → Bool) : Prop :=
  ∀ z : Int, z ≠ 0 →
    (∃ K : Nat, ∀ k : Nat, K ≤ k → iterTInt k z ≠ 1 →
      resPred (intModNat (iterTInt k z) (2 * M)) = false) →
    ∃ k : Nat, iterTInt k z = 1

/-- **Consequence 2a (`not_vt_int_of_neg_cycle`)**:
    Any `TInt` negative-integer cycle avoiding `resPred` modulo `2 * M` refutes `VT_Int M resPred`. -/
theorem not_vt_int_of_neg_cycle (M : Nat) (_hM : 0 < M) (resPred : Nat → Bool)
    {x0 : Int} {p : Nat} (hx0 : x0 < 0) (hp : 0 < p) (hcyc : iterTInt p x0 = x0)
    (hav : ∀ i : Nat, i < p → resPred (intModNat (iterTInt i x0) (2 * M)) = false) :
    ¬ VT_Int M resPred := by
  intro hvt
  have hne0 : x0 ≠ 0 := by omega
  have hnever1 : ∀ k : Nat, iterTInt k x0 ≠ 1 := by
    intro k hk
    have hneg := iterTInt_neg_of_neg k hx0
    omega
  have hno : ∃ K : Nat, ∀ k : Nat, K ≤ k → iterTInt k x0 ≠ 1 →
      resPred (intModNat (iterTInt k x0) (2 * M)) = false := by
    refine ⟨0, fun k _ _ => ?_⟩
    rw [iterTInt_mod_period hp hcyc k]
    exact hav (k % p) (Nat.mod_lt k hp)
  obtain ⟨k, hk⟩ := hvt x0 hne0 hno
  exact hnever1 k hk

/-- Periodic left-infinite stream configuration `leftRepeat^∞ ++ tail` over alphabet `α`. -/
structure PeriodicStreamConfig (α : Type) where
  leftRepeat : α
  tail : List α

/-- Rewriting on `PeriodicStreamConfig α`: either a local step inside `tail`, or a boundary
    step consuming one `leftRepeat` from the infinite left prefix `leftRepeat^∞`. -/
inductive StreamStep {α : Type} (R : SRS α) :
    PeriodicStreamConfig α → PeriodicStreamConfig α → Prop where
  | local_mk (lr : α) (p q : List α) (r : Rule α) (hr : r ∈ R) :
      StreamStep R ⟨lr, p ++ r.lhs ++ q⟩ ⟨lr, p ++ r.rhs ++ q⟩
  | pull_mk (lr : α) (rest q : List α) (r : Rule α) (hr : r ∈ R) (hlhs : r.lhs = lr :: rest) :
      StreamStep R ⟨lr, rest ++ q⟩ ⟨lr, r.rhs ++ q⟩

/-- Reflexive-transitive closure of `StreamStep R`. -/
inductive StreamSteps {α : Type} (R : SRS α) :
    PeriodicStreamConfig α → PeriodicStreamConfig α → Prop where
  | refl (a : PeriodicStreamConfig α) : StreamSteps R a a
  | tail {a b c : PeriodicStreamConfig α} :
      StreamSteps R a b → StreamStep R b c → StreamSteps R a c

/-- Transitive closure of `StreamStep R` (≥ 1 step). -/
inductive StreamStepsPlus {α : Type} (R : SRS α) :
    PeriodicStreamConfig α → PeriodicStreamConfig α → Prop where
  | single {a b : PeriodicStreamConfig α} : StreamStep R a b → StreamStepsPlus R a b
  | tail {a b c : PeriodicStreamConfig α} :
      StreamStepsPlus R a b → StreamStep R b c → StreamStepsPlus R a c

/-- Well-foundedness of `StreamStep R` on periodic left-infinite streams. -/
def StreamSN {α : Type} (R : SRS α) : Prop :=
  ∀ c : PeriodicStreamConfig α, ¬ ∃ f : Nat → PeriodicStreamConfig α,
    f 0 = c ∧ ∀ i, StreamStep R (f i) (f (i + 1))

private theorem streamSteps_trans {α : Type} {R : SRS α} {a b c : PeriodicStreamConfig α}
    (h1 : StreamSteps R a b) (h2 : StreamSteps R b c) : StreamSteps R a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact StreamSteps.tail ih hs

private theorem streamStepsPlus_trans {α : Type} {R : SRS α} {a b c : PeriodicStreamConfig α}
    (h1 : StreamStepsPlus R a b) (h2 : StreamStepsPlus R b c) : StreamStepsPlus R a c := by
  induction h2 with
  | single hs => exact StreamStepsPlus.tail h1 hs
  | tail _ hs ih => exact StreamStepsPlus.tail ih hs

private theorem streamSteps_to_plus_of_step {α : Type} {R : SRS α}
    {a b c : PeriodicStreamConfig α} (h1 : StreamSteps R a b) (h2 : StreamStep R b c) :
    StreamStepsPlus R a c := by
  induction h1 generalizing c with
  | refl => exact StreamStepsPlus.single h2
  | tail _ hs1 ih => exact StreamStepsPlus.tail (ih hs1) h2

private theorem streamSteps_trans_plus {α : Type} {R : SRS α} {a b c : PeriodicStreamConfig α}
    (h1 : StreamSteps R a b) (h2 : StreamStepsPlus R b c) : StreamStepsPlus R a c := by
  induction h2 with
  | single hs => exact streamSteps_to_plus_of_step h1 hs
  | tail _ hs ih => exact StreamStepsPlus.tail ih hs

private theorem streamStepsPlus_trans_steps {α : Type} {R : SRS α} {a b c : PeriodicStreamConfig α}
    (h1 : StreamStepsPlus R a b) (h2 : StreamSteps R b c) : StreamStepsPlus R a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact StreamStepsPlus.tail ih hs

private theorem streamSteps_of_steps {α : Type} {R : SRS α} (lr : α) {s t : List α}
    (h : Steps R s t) : StreamSteps R ⟨lr, s⟩ ⟨lr, t⟩ := by
  induction h with
  | refl => exact StreamSteps.refl _
  | tail _ hs ih =>
    cases hs with
    | mk p q r hr => exact StreamSteps.tail ih (StreamStep.local_mk lr p q r hr)

private theorem replicate_succ_eq_append {α : Type} (k : Nat) (x : α) :
    List.replicate (k + 1) x = List.replicate k x ++ [x] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change x :: List.replicate (k + 1) x = (x :: List.replicate k x) ++ [x]
    rw [ih]
    rfl

private theorem streamStepsPlus_to_seq {α : Type} {R : SRS α} {a b : PeriodicStreamConfig α}
    (h : StreamStepsPlus R a b) :
    ∃ (len : Nat) (seq : Nat → PeriodicStreamConfig α),
      0 < len ∧ seq 0 = a ∧ seq len = b ∧ ∀ j, j < len → StreamStep R (seq j) (seq (j + 1)) := by
  induction h with
  | single hs =>
    rename_i y
    refine ⟨1, fun j => if j = 0 then a else y, by decide, rfl, by simp, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hs
  | tail _ hs ih =>
    rename_i x _
    obtain ⟨n, seq, hn, h0, hlast, hsteps⟩ := ih
    let seq' : Nat → PeriodicStreamConfig α := fun j => if j ≤ n then seq j else x
    refine ⟨n + 1, seq', by omega, by simp [seq', h0], by simp [seq', Nat.not_succ_le_self], ?_⟩
    intro j hj
    by_cases hlt : j < n
    · have hj1 : j ≤ n := by omega
      have hj2 : j + 1 ≤ n := hlt
      simp only [seq', hj1, hj2, ↓reduceIte]
      exact hsteps j hlt
    · have hjn : j = n := by omega
      subst hjn
      simp only [seq', Nat.le_refl, Nat.not_succ_le_self, ↓reduceIte, hlast]
      exact hs

private structure StreamBlock {α : Type} (R : SRS α) (c : Nat → PeriodicStreamConfig α) (k : Nat) where
  len : Nat
  seq : Nat → PeriodicStreamConfig α
  hlen : 0 < len
  h0 : seq 0 = c k
  hlast : seq len = c (k + 1)
  hsteps : ∀ j, j < len → StreamStep R (seq j) (seq (j + 1))

private def flattenStream {α : Type} {R : SRS α} {c : Nat → PeriodicStreamConfig α}
    (mk : ∀ k, StreamBlock R c k) : Nat → Nat × Nat
  | 0 => (0, 0)
  | i + 1 =>
    let (k, j) := flattenStream mk i
    if j + 1 < (mk k).len then (k, j + 1) else (k + 1, 0)

private def flattenStreamCfg {α : Type} {R : SRS α} {c : Nat → PeriodicStreamConfig α}
    (mk : ∀ k, StreamBlock R c k) (i : Nat) : PeriodicStreamConfig α :=
  let p := flattenStream mk i
  (mk p.1).seq p.2

private theorem flattenStream_lt {α : Type} {R : SRS α} {c : Nat → PeriodicStreamConfig α}
    (mk : ∀ k, StreamBlock R c k) (i : Nat) :
    (flattenStream mk i).2 < (mk (flattenStream mk i).1).len := by
  induction i with
  | zero => exact (mk 0).hlen
  | succ i _ih =>
    by_cases hlt : (flattenStream mk i).2 + 1 < (mk (flattenStream mk i).1).len
    · have hnext : flattenStream mk (i + 1) = ((flattenStream mk i).1, (flattenStream mk i).2 + 1) := by
        simp only [flattenStream, hlt, ↓reduceIte]
      rw [hnext]
      exact hlt
    · have hnext : flattenStream mk (i + 1) = ((flattenStream mk i).1 + 1, 0) := by
        simp only [flattenStream, hlt, ↓reduceIte]
      rw [hnext]
      exact (mk _).hlen

private theorem flattenStreamCfg_step {α : Type} {R : SRS α} {c : Nat → PeriodicStreamConfig α}
    (mk : ∀ k, StreamBlock R c k) (i : Nat) :
    StreamStep R (flattenStreamCfg mk i) (flattenStreamCfg mk (i + 1)) := by
  unfold flattenStreamCfg
  have hbi := flattenStream_lt mk i
  by_cases hlt : (flattenStream mk i).2 + 1 < (mk (flattenStream mk i).1).len
  · have hnext : flattenStream mk (i + 1) = ((flattenStream mk i).1, (flattenStream mk i).2 + 1) := by
      simp only [flattenStream, hlt, ↓reduceIte]
    rw [hnext]
    exact (mk (flattenStream mk i).1).hsteps (flattenStream mk i).2 hbi
  · have hnext : flattenStream mk (i + 1) = ((flattenStream mk i).1 + 1, 0) := by
      simp only [flattenStream, hlt, ↓reduceIte]
    rw [hnext]
    have hpeq : (flattenStream mk i).2 + 1 = (mk (flattenStream mk i).1).len := by omega
    have hstep_end := (mk (flattenStream mk i).1).hsteps (flattenStream mk i).2 hbi
    rw [hpeq, (mk (flattenStream mk i).1).hlast, ← (mk ((flattenStream mk i).1 + 1)).h0] at hstep_end
    exact hstep_end

private theorem not_streamSN_of_chain {α : Type} {R : SRS α}
    (c : Nat → PeriodicStreamConfig α)
    (hstep : ∀ k, StreamStepsPlus R (c k) (c (k + 1))) :
    ¬ StreamSN R := by
  intro hsn
  classical
  let mk : ∀ k, StreamBlock R c k := fun k =>
    let hex := streamStepsPlus_to_seq (hstep k)
    let len := Classical.choose hex
    let hex1 := Classical.choose_spec hex
    let seq := Classical.choose hex1
    let hsp := Classical.choose_spec hex1
    ⟨len, seq, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
  apply hsn (c 0)
  exact ⟨flattenStreamCfg mk, (mk 0).h0, flattenStreamCfg_step mk⟩

theorem collatzModAct_neg1_fixed (M : Nat) (hM : 0 < M) :
    let q1 : Fin M := ⟨M - 1, by omega⟩
    collatzModAct M hM .t q1 = q1 ∧
    collatzModAct M hM .d2 q1 = q1 ∧
    collatzModAct M hM .rmark q1 = ⟨0, hM⟩ := by
  dsimp only
  refine ⟨Fin.ext ?_, Fin.ext ?_, rfl⟩
  · change (2 * (M - 1) + 1) % M = M - 1
    have hcalc : 2 * (M - 1) + 1 = M + (M - 1) := by omega
    rw [hcalc, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  · change (3 * (M - 1) + 2) % M = M - 1
    have hcalc : 3 * (M - 1) + 2 = 2 * M + (M - 1) := by omega
    rw [hcalc, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod,
      Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

private theorem mem_labelledT_dt {M : Nat} (hM : 0 < M) (resPred : Nat → Bool)
    (r0 : Rule Sym) (hr0 : r0 ∈ DT_rules) (q : Fin M)
    (hnotX : { lhs := labelStr (collatzModAct M hM) q r0.lhs,
               rhs := labelStr (collatzModAct M hM) q r0.rhs } ∉ dtRulesForResidues M hM resPred) :
    { lhs := labelStr (collatzModAct M hM) q r0.lhs,
      rhs := labelStr (collatzModAct M hM) q r0.rhs } ∈
      labelledComplement (labelledT M hM) (dtRulesForResidues M hM resPred) := by
  have hT : { lhs := labelStr (collatzModAct M hM) q r0.lhs,
              rhs := labelStr (collatzModAct M hM) q r0.rhs } ∈ labelledT M hM := by
    rw [labelledT_split M hM]
    refine List.mem_append_left _ ?_
    simp only [labelledDT, labelSRS, List.mem_flatMap, List.mem_map]
    exact ⟨r0, hr0, q, mem_finList M q, rfl⟩
  exact List.mem_filter.mpr ⟨hT, by simp [hnotX]⟩

private theorem mem_labelledT_A {M : Nat} (hM : 0 < M) (resPred : Nat → Bool)
    (r0 : Rule Sym) (hr0 : r0 ∈ A_rules) (q : Fin M) :
    { lhs := labelStr (collatzModAct M hM) q r0.lhs,
      rhs := labelStr (collatzModAct M hM) q r0.rhs } ∈
      labelledComplement (labelledT M hM) (dtRulesForResidues M hM resPred) := by
  have hrX : r0 ∈ X_rules := List.mem_append_left B_rules hr0
  have hT : { lhs := labelStr (collatzModAct M hM) q r0.lhs,
              rhs := labelStr (collatzModAct M hM) q r0.rhs } ∈ labelledT M hM := by
    rw [labelledT_split M hM]
    refine List.mem_append_right _ ?_
    simp only [labelledX, labelSRS, List.mem_flatMap, List.mem_map]
    exact ⟨r0, hrX, q, mem_finList M q, rfl⟩
  have hnotX : { lhs := labelStr (collatzModAct M hM) q r0.lhs,
                 rhs := labelStr (collatzModAct M hM) q r0.rhs } ∉ dtRulesForResidues M hM resPred := by
    intro hmem
    obtain ⟨q', ⟨_, hreq⟩ | ⟨_, hreq⟩⟩ := (mem_dtRulesForResidues_iff M hM resPred _).mp hmem <;>
    · simp only [A_rules, List.mem_cons, List.not_mem_nil, or_false] at hr0
      rcases hr0 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [labelStr] at hreq
  exact List.mem_filter.mpr ⟨hT, by simp [hnotX]⟩

private theorem streamStepsPlus_pull_t_across_d2_succ {α : Type} {R : SRS α} (t d : α)
    (hr : { lhs := [t, d], rhs := [d, t] } ∈ R)
    (k : Nat) (suf : List α) :
    StreamStepsPlus R
      ⟨t, List.replicate (k + 1) d ++ suf⟩
      ⟨t, List.replicate (k + 1) d ++ [t] ++ suf⟩ := by
  have hp : StreamStep R
      ⟨t, List.replicate (k + 1) d ++ suf⟩
      ⟨t, [d, t] ++ (List.replicate k d ++ suf)⟩ := by
    simpa [List.replicate_succ, List.append_assoc] using
      StreamStep.pull_mk (R := R) t [d] (List.replicate k d ++ suf)
        { lhs := [t, d], rhs := [d, t] } hr rfl
  have hmove : ∀ a b : Nat,
      StreamSteps R
        ⟨t, List.replicate a d ++ [t] ++ List.replicate b d ++ suf⟩
        ⟨t, List.replicate (a + b) d ++ [t] ++ suf⟩ := by
    intro a b
    induction b generalizing a with
    | zero =>
      simp only [List.replicate_zero, List.append_nil, Nat.add_zero]
      exact StreamSteps.refl _
    | succ b ih =>
      have h1 : StreamStep R
          ⟨t, List.replicate a d ++ [t] ++ List.replicate (b + 1) d ++ suf⟩
          ⟨t, List.replicate (a + 1) d ++ [t] ++ List.replicate b d ++ suf⟩ := by
        have hs : StreamStep R
            ⟨t, List.replicate a d ++ [t, d] ++ (List.replicate b d ++ suf)⟩
            ⟨t, List.replicate a d ++ [d, t] ++ (List.replicate b d ++ suf)⟩ :=
          StreamStep.local_mk t (List.replicate a d) (List.replicate b d ++ suf)
            { lhs := [t, d], rhs := [d, t] } hr
        have hrepl : List.replicate a d ++ [d, t] = List.replicate (a + 1) d ++ [t] := by
          clear ih hs
          induction a with
          | zero => rfl
          | succ a iha => simp [List.replicate_succ, iha]
        simpa [List.replicate_succ, List.append_assoc, hrepl] using hs
      have h2 := ih (a + 1)
      rw [show a + 1 + b = a + (b + 1) by omega] at h2
      exact streamSteps_trans (StreamSteps.tail (StreamSteps.refl _) h1) h2
  have hmv := hmove 1 k
  simp only [List.replicate_one, List.singleton_append] at hmv
  rw [show 1 + k = k + 1 by omega] at hmv
  exact streamStepsPlus_trans_steps (StreamStepsPlus.single hp) (by simpa [List.append_assoc] using hmv)

/-- **Consequence 2b (`not_sn_labelledT_stream_of_neg1`)**:
    `-1` (`(.t, q_neg1)^∞ (.rmark, q_neg1)`) lifts modulo `2 * M` to an infinite periodic stream
    derivation in `labelledComplement (labelledT M hM) (dtRulesForResidues M hM resPred)`
    whenever `resPred (2 * M - 1) = false` (`-1` avoids `resPred`). -/
theorem not_sn_labelledT_stream_of_neg1 (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (hav : resPred (2 * M - 1) = false) :
    ¬ StreamSN (labelledComplement (labelledT M hM) (dtRulesForResidues M hM resPred)) := by
  let q1 : Fin M := ⟨M - 1, by omega⟩
  let R := labelledComplement (labelledT M hM) (dtRulesForResidues M hM resPred)
  let r_dt : Rule (Sym × Fin M) :=
    { lhs := [(.t, q1), (.rmark, q1)], rhs := [(.d2, q1), (.rmark, q1)] }
  let r_sw : Rule (Sym × Fin M) :=
    { lhs := [(.t, q1), (.d2, q1)], rhs := [(.d2, q1), (.t, q1)] }
  have hfix := collatzModAct_neg1_fixed M hM
  have hr_dt_mem : r_dt ∈ R := by
    have hnotX : r_dt ∉ dtRulesForResidues M hM resPred := by
      intro hX
      obtain ⟨q', ⟨_, hreq⟩ | ⟨hp', hreq⟩⟩ := (mem_dtRulesForResidues_iff M hM resPred r_dt).mp hX
      · simp [r_dt] at hreq
      · simp only [r_dt, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
        have hqeq : q' = q1 := hreq.1.1.2.symm
        subst hqeq
        have hval : 2 * q1.val + 1 = 2 * M - 1 := by dsimp [q1]; omega
        rw [hval, hav] at hp'
        cases hp'
    have hr_dt_eq : r_dt =
        { lhs := labelStr (collatzModAct M hM) q1 [.t, .rmark]
        , rhs := labelStr (collatzModAct M hM) q1 [.d2, .rmark] } := by
      simp [r_dt, labelStr, hfix.1, hfix.2.1]
    rw [hr_dt_eq]
    exact mem_labelledT_dt hM resPred { lhs := [.t, .rmark], rhs := [.d2, .rmark] }
      (by decide) q1 (hr_dt_eq ▸ hnotX)
  have hr_sw_mem : r_sw ∈ R := by
    have hr_sw_eq : r_sw =
        { lhs := labelStr (collatzModAct M hM) q1 [.t, .d2]
        , rhs := labelStr (collatzModAct M hM) q1 [.d2, .t] } := by
      simp [r_sw, labelStr, hfix.1, hfix.2.1]
    rw [hr_sw_eq]
    exact mem_labelledT_A hM resPred { lhs := [.t, .d2], rhs := [.d2, .t] } (by decide) q1
  let c : Nat → PeriodicStreamConfig (Sym × Fin M) :=
    fun k => ⟨(.t, q1), List.replicate k (.d2, q1) ++ [(.rmark, q1)]⟩
  apply not_streamSN_of_chain c
  intro k
  cases k with
  | zero =>
    exact StreamStepsPlus.single
      (StreamStep.pull_mk (.t, q1) [(.rmark, q1)] [] r_dt hr_dt_mem rfl)
  | succ k' =>
    have h1 := streamStepsPlus_pull_t_across_d2_succ (R := R) (.t, q1) (.d2, q1) hr_sw_mem k'
      [(.rmark, q1)]
    have h2 : StreamStep R
        ⟨(.t, q1), List.replicate (k' + 1) (.d2, q1) ++ [(.t, q1), (.rmark, q1)]⟩
        ⟨(.t, q1), List.replicate (k' + 1) (.d2, q1) ++ [(.d2, q1), (.rmark, q1)]⟩ := by
      simpa [List.append_assoc] using
        StreamStep.local_mk (.t, q1) (List.replicate (k' + 1) (.d2, q1)) [] r_dt hr_dt_mem
    have hrep : (List.replicate (k' + 1) (Sym.d2, q1) ++ [(Sym.d2, q1), (Sym.rmark, q1)] : List (Sym × Fin M)) =
        List.replicate (k' + 2) (Sym.d2, q1) ++ [(Sym.rmark, q1)] := by
      have hs : [(Sym.d2, q1), (Sym.rmark, q1)] = [(Sym.d2, q1)] ++ [(Sym.rmark, q1)] := rfl
      rw [hs, ← List.append_assoc, ← replicate_succ_eq_append]
    rw [hrep] at h2
    have h2' : StreamStep R
        ⟨(.t, q1), List.replicate (k' + 1) (.d2, q1) ++ [(.t, q1)] ++ [(.rmark, q1)]⟩
        (c (k' + 1 + 1)) := by
      simpa [c, List.append_assoc] using h2
    exact StreamStepsPlus.tail h1 h2'

private def evalSymInt : Sym → Int → Int
  | .f, x => 2 * x
  | .t, x => 2 * x + 1
  | .d0, x => 3 * x
  | .d1, x => 3 * x + 1
  | .d2, x => 3 * x + 2
  | .lmark, _ => 1
  | .rmark, x => x

private def evalFromInt (s : List Sym) (x : Int) : Int :=
  s.foldl (fun acc σ => evalSymInt σ acc) x

private theorem evalState_collatzModAct_int {M : Nat} (hM : 0 < M)
    (u : List Sym) (hu_l : .lmark ∉ u) (hu_r : .rmark ∉ u) (z : Int) :
    evalState (collatzModAct M hM) u ⟨intModNat z M, intModNat_lt z hM⟩ =
      ⟨intModNat (evalFromInt u z) M, intModNat_lt _ hM⟩ := by
  induction u generalizing z with
  | nil => rfl
  | cons σ rest ih =>
    have hl' : .lmark ∉ rest := fun h => hu_l (List.mem_cons_of_mem σ h)
    have hr' : .rmark ∉ rest := fun h => hu_r (List.mem_cons_of_mem σ h)
    simp only [evalState, List.foldl_cons, evalFromInt]
    have hact : collatzModAct M hM σ ⟨intModNat z M, intModNat_lt z hM⟩ =
        ⟨intModNat (evalSymInt σ z) M, intModNat_lt _ hM⟩ := by
      have hlin : ∀ a b : Int,
          intModNat (a * (intModNat z M : Int) + b) M = intModNat (a * z + b) M := by
        intro a b
        have hz : (intModNat z M : Int) = z % (M : Int) := intModNat_ofNat_eq z hM
        rw [hz]
        unfold intModNat
        have heq : (a * (z % (M : Int)) + b) % (M : Int) = (a * z + b) % (M : Int) := by
          rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
        rw [heq]
      have hnat : ∀ (c d : Nat),
          intModNat ((c : Int) * (intModNat z M : Int) + (d : Int)) M = (c * intModNat z M + d) % M := by
        intro c d
        have h1 : (c : Int) * (intModNat z M : Int) + (d : Int) = ((c * intModNat z M + d : Nat) : Int) := by
          rw [Int.ofNat_add, Int.ofNat_mul]
        rw [h1]
        let x := c * intModNat z M + d
        have hdiv : x = M * (x / M) + x % M := (Nat.div_add_mod x M).symm
        have hx_int : (x : Int) = ((x / M : Nat) : Int) * (M : Int) + ((x % M : Nat) : Int) := by
          have htmp : ((M * (x / M) + x % M : Nat) : Int) =
              ((x / M : Nat) : Int) * (M : Int) + ((x % M : Nat) : Int) := by
            rw [Int.ofNat_add, Int.ofNat_mul, Int.mul_comm (M : Int)]
          rw [← hdiv] at htmp
          exact htmp
        change intModNat (x : Int) M = x % M
        unfold intModNat
        rw [hx_int]
        have hmod := int_mod_add_mul_mod_nonneg (a := (x / M : Nat)) (b := x % M) hM
        rw [Nat.mod_mod] at hmod
        exact hmod
      cases σ with
      | f =>
        apply Fin.ext
        change (2 * intModNat z M) % M = intModNat (2 * z) M
        have hL := hlin 2 0
        have hN := hnat 2 0
        simpa [evalSymInt] using hN.symm.trans hL
      | t =>
        apply Fin.ext
        change (2 * intModNat z M + 1) % M = intModNat (2 * z + 1) M
        have hL := hlin 2 1
        have hN := hnat 2 1
        simpa [evalSymInt] using hN.symm.trans hL
      | d0 =>
        apply Fin.ext
        change (3 * intModNat z M) % M = intModNat (3 * z) M
        have hL := hlin 3 0
        have hN := hnat 3 0
        simpa [evalSymInt] using hN.symm.trans hL
      | d1 =>
        apply Fin.ext
        change (3 * intModNat z M + 1) % M = intModNat (3 * z + 1) M
        have hL := hlin 3 1
        have hN := hnat 3 1
        simpa [evalSymInt] using hN.symm.trans hL
      | d2 =>
        apply Fin.ext
        change (3 * intModNat z M + 2) % M = intModNat (3 * z + 2) M
        have hL := hlin 3 2
        have hN := hnat 3 2
        simpa [evalSymInt] using hN.symm.trans hL
      | lmark => exact False.elim (hu_l (by simp))
      | rmark => exact False.elim (hu_r (by simp))
    rw [hact]
    exact ih hl' hr' (evalSymInt σ z)

private theorem two_mul_intModNat_add_bit {M : Nat} (hM : 0 < M) (z : Int) (b : Nat) (hb : b < 2) :
    2 * intModNat z M + b = intModNat (2 * z + (b : Int)) (2 * M) := by
  have h2M : 0 < 2 * M := by omega
  have hz : (intModNat z M : Int) = z % (M : Int) := intModNat_ofNat_eq z hM
  have hq : z = (M : Int) * (z / (M : Int)) + z % (M : Int) :=
    (Int.ediv_add_emod z (M : Int)).symm
  have h2z : 2 * z + (b : Int) =
      (z / (M : Int)) * ((2 * M : Nat) : Int) + ((2 * intModNat z M + b : Nat) : Int) := by
    have h2M_eq : ((2 * M : Nat) : Int) = 2 * (M : Int) := by omega
    have hadd : ((2 * intModNat z M + b : Nat) : Int) = 2 * (intModNat z M : Int) + (b : Int) := by omega
    have h2z_lhs : 2 * z + (b : Int) = 2 * ((M : Int) * (z / (M : Int)) + z % (M : Int)) + (b : Int) := by
      rw [← hq]
    rw [h2M_eq, hadd, hz, h2z_lhs]
    rw [Int.mul_add, ← Int.mul_assoc 2 (M : Int), Int.mul_comm (z / (M : Int)) (2 * (M : Int)),
      Int.mul_assoc 2 (M : Int) (z / (M : Int)), Int.add_assoc]
  unfold intModNat
  rw [h2z]
  have hmod := int_mod_add_mul_mod_nonneg (a := z / (M : Int)) (b := 2 * intModNat z M + b) h2M
  have hlt : 2 * intModNat z M + b < 2 * M := by
    have := intModNat_lt z hM
    omega
  rw [Nat.mod_eq_of_lt hlt] at hmod
  exact hmod.symm

private theorem labelStr_cons_t_neg1 (M : Nat) (hM : 0 < M) (s : List Sym) :
    labelStr (collatzModAct M hM) ⟨M - 1, by omega⟩ (.t :: s) =
      (.t, ⟨M - 1, by omega⟩) :: labelStr (collatzModAct M hM) ⟨M - 1, by omega⟩ s := by
  simp [labelStr, (collatzModAct_neg1_fixed M hM).1]

private theorem labelStr_cons_d2_neg1 (M : Nat) (hM : 0 < M) (s : List Sym) :
    labelStr (collatzModAct M hM) ⟨M - 1, by omega⟩ (.d2 :: s) =
      (.d2, ⟨M - 1, by omega⟩) :: labelStr (collatzModAct M hM) ⟨M - 1, by omega⟩ s := by
  simp [labelStr, (collatzModAct_neg1_fixed M hM).2.1]

private theorem labelStr_replicate_d2_neg1 (M : Nat) (hM : 0 < M) (k : Nat) (s : List Sym) :
    labelStr (collatzModAct M hM) ⟨M - 1, by omega⟩ (List.replicate k .d2 ++ s) =
      List.replicate k (.d2, ⟨M - 1, by omega⟩) ++
        labelStr (collatzModAct M hM) ⟨M - 1, by omega⟩ s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, labelStr_cons_d2_neg1, ih]

private theorem steps_A_lift_complement (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (q0 : Fin M) {s t : List Sym} (h : Steps A_rules s t) :
    Steps (labelledComplement (labelledT M hM) (dtRulesForResidues M hM resPred))
      (labelStr (collatzModAct M hM) q0 s) (labelStr (collatzModAct M hM) q0 t) := by
  have hchk := collatzModModel_sound_T M hM
  unfold checkSemanticModel at hchk
  simp only [List.all_eq_true, decide_eq_true_eq] at hchk
  have hmod : ∀ r ∈ A_rules, ∀ q : Fin M,
      evalState (collatzModAct M hM) r.lhs q = evalState (collatzModAct M hM) r.rhs q :=
    fun r hr q => hchk r (List.mem_append_right DT_rules (List.mem_append_left B_rules hr)) q
      (mem_finList M q)
  induction h with
  | refl => exact Steps.refl _
  | @tail u v _ hstep ih =>
    have hlab : Step (labelSRS (collatzModAct M hM) (finList M) A_rules)
        (labelStr (collatzModAct M hM) q0 u) (labelStr (collatzModAct M hM) q0 v) :=
      step_labelStr_pub (collatzModAct M hM) (finList M) A_rules (mem_finList M) hmod q0 hstep
    have hlab' : Step (labelledComplement (labelledT M hM) (dtRulesForResidues M hM resPred))
        (labelStr (collatzModAct M hM) q0 u) (labelStr (collatzModAct M hM) q0 v) := by
      refine hlab.mono ?_
      intro r hr
      simp only [labelSRS, List.mem_flatMap, List.mem_map] at hr
      obtain ⟨r0, hr0, q, _, rfl⟩ := hr
      exact mem_labelledT_A hM resPred r0 hr0 q
    exact Steps.tail ih hlab'

private theorem evalState_d2_rep_neg1 (M : Nat) (hM : 0 < M) (k : Nat) :
    evalState (collatzModAct M hM) (List.replicate k .d2) ⟨M - 1, by omega⟩ =
      ⟨M - 1, by omega⟩ := by
  have hd2 := (collatzModAct_neg1_fixed M hM).2.1
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, evalState, List.foldl_cons]
    change evalState (collatzModAct M hM) (List.replicate k .d2)
      (collatzModAct M hM .d2 ⟨M - 1, by omega⟩) = ⟨M - 1, by omega⟩
    rw [hd2, ih]

private theorem streamStep_pull_A {M : Nat} (hM : 0 < M) (resPred : Nat → Bool)
    (r0 : Rule Sym) (hr0 : r0 ∈ A_rules) (rest : List Sym) (hlhs : r0.lhs = .t :: rest)
    (suf : List Sym) :
    StreamStep (labelledComplement (labelledT M hM) (dtRulesForResidues M hM resPred))
      ⟨(.t, ⟨M - 1, by omega⟩), labelStr (collatzModAct M hM) ⟨M - 1, by omega⟩ (rest ++ suf)⟩
      ⟨(.t, ⟨M - 1, by omega⟩), labelStr (collatzModAct M hM) ⟨M - 1, by omega⟩ (r0.rhs ++ suf)⟩ := by
  let q1 : Fin M := ⟨M - 1, by omega⟩
  let act := collatzModAct M hM
  have hfix := (collatzModAct_neg1_fixed M hM).1
  have hchk := collatzModModel_sound_T M hM
  unfold checkSemanticModel at hchk
  simp only [List.all_eq_true, decide_eq_true_eq] at hchk
  have hmod : evalState act r0.lhs q1 = evalState act r0.rhs q1 :=
    hchk r0 (List.mem_append_right DT_rules (List.mem_append_left B_rules hr0)) q1 (mem_finList M q1)
  have hmemR := mem_labelledT_A hM resPred r0 hr0 q1
  have hsplit_lhs : labelStr act q1 (r0.lhs ++ suf) =
      (.t, q1) :: labelStr act q1 rest ++ labelStr act (evalState act r0.lhs q1) suf := by
    rw [labelStr_append, hlhs, labelStr]
    simp only [act, hfix, List.cons_append]
  have hsplit_lhs' : labelStr act q1 (r0.lhs ++ suf) =
      (.t, q1) :: labelStr act q1 (rest ++ suf) := by
    rw [hlhs, List.cons_append, labelStr_cons_t_neg1 M hM (rest ++ suf)]
  have hrest_eq : labelStr act q1 (rest ++ suf) =
      labelStr act q1 rest ++ labelStr act (evalState act r0.lhs q1) suf := by
    have h0 := hsplit_lhs'.symm.trans hsplit_lhs
    injection h0
  have hrhs_eq : labelStr act q1 (r0.rhs ++ suf) =
      labelStr act q1 r0.rhs ++ labelStr act (evalState act r0.lhs q1) suf := by
    rw [labelStr_append, hmod]
  have hlhs_lab : labelStr act q1 r0.lhs = (.t, q1) :: labelStr act q1 rest := by
    rw [hlhs, labelStr_cons_t_neg1 M hM rest]
  rw [hrest_eq, hrhs_eq]
  exact StreamStep.pull_mk (.t, q1) (labelStr act q1 rest)
    (labelStr act (evalState act r0.lhs q1) suf)
    { lhs := labelStr act q1 r0.lhs, rhs := labelStr act q1 r0.rhs } hmemR hlhs_lab

/-- **Consequence 2c (`not_sn_labelledT_stream_of_neg5`)**:
    The `{-5, -7, -10}` cycle lifts modulo `2 * M` to an infinite periodic stream derivation in
    `labelledComplement (labelledT M hM) (dtRulesForResidues M hM resPred)` whenever `resPred`
    is `false` on `{intModNat (-5) (2*M), intModNat (-7) (2*M), intModNat (-10) (2*M)}`. -/
theorem not_sn_labelledT_stream_of_neg5 (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (hav5 : resPred (intModNat (-5) (2 * M)) = false)
    (hav7 : resPred (intModNat (-7) (2 * M)) = false)
    (hav10 : resPred (intModNat (-10) (2 * M)) = false) :
    ¬ StreamSN (labelledComplement (labelledT M hM) (dtRulesForResidues M hM resPred)) := by
  let q1 : Fin M := ⟨M - 1, by omega⟩
  let act := collatzModAct M hM
  let R := labelledComplement (labelledT M hM) (dtRulesForResidues M hM resPred)
  have hfix := collatzModAct_neg1_fixed M hM
  have hr_sw_mem : { lhs := [(.t, q1), (.d2, q1)], rhs := [(.d2, q1), (.t, q1)] } ∈ R := by
    have heq : ({ lhs := [(.t, q1), (.d2, q1)], rhs := [(.d2, q1), (.t, q1)] } : Rule _) =
        { lhs := labelStr act q1 [.t, .d2], rhs := labelStr act q1 [.d2, .t] } := by
      simp [labelStr, act, hfix.1, hfix.2.1]
    rw [heq]
    exact mem_labelledT_A hM resPred { lhs := [.t, .d2], rhs := [.d2, .t] } (by decide) q1
  have hq1_neg1 : q1 = ⟨intModNat (-1) M, intModNat_lt (-1) hM⟩ := by
    apply Fin.ext
    change M - 1 = intModNat (-1) M
    unfold intModNat
    have hmod : (-1 : Int) % (M : Int) = (M : Int) - 1 := by
      have : (-1 : Int) = (-1 : Int) * (M : Int) + ((M : Int) - 1) := by omega
      rw [this, Int.add_emod, Int.mul_emod_left, Int.zero_add, Int.emod_emod]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; omega
  have hdt_step : ∀ (p : List Sym) (r0 : Rule Sym) (hr0 : r0 ∈ DT_rules) (z : Int),
      resPred (intModNat z (2 * M)) = false →
      (r0 = { lhs := [.f, .rmark], rhs := [.rmark] } ∧
        2 * (evalState act p q1).val = intModNat z (2 * M)) ∨
      (r0 = { lhs := [.t, .rmark], rhs := [.d2, .rmark] } ∧
        2 * (evalState act p q1).val + 1 = intModNat z (2 * M)) →
      Step R (labelStr act q1 (p ++ r0.lhs)) (labelStr act q1 (p ++ r0.rhs)) := by
    intro p r0 hr0 z hz hmatch
    let qp := evalState act p q1
    have hnotX : { lhs := labelStr act qp r0.lhs, rhs := labelStr act qp r0.rhs } ∉
        dtRulesForResidues M hM resPred := by
      intro hmem
      obtain ⟨q', ⟨hp', hreq⟩ | ⟨hp', hreq⟩⟩ := (mem_dtRulesForResidues_iff M hM resPred _).mp hmem
      · rcases hmatch with ⟨rfl, hm⟩ | ⟨rfl, _⟩
        · simp only [labelStr, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
          have hq' : q' = qp := hreq.1.1.2.symm
          subst hq'
          rw [hm, hz] at hp'; cases hp'
        · simp [labelStr] at hreq
      · rcases hmatch with ⟨rfl, _⟩ | ⟨rfl, hm⟩
        · simp [labelStr] at hreq
        · simp only [labelStr, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
          have hq' : q' = qp := hreq.1.1.2.symm
          subst hq'
          rw [hm, hz] at hp'; cases hp'
    have hmemR := mem_labelledT_dt hM resPred r0 hr0 qp hnotX
    have hchk := collatzModModel_sound_T M hM
    unfold checkSemanticModel at hchk
    simp only [List.all_eq_true, decide_eq_true_eq] at hchk
    have hmod : evalState act r0.lhs qp = evalState act r0.rhs qp :=
      hchk r0 (List.mem_append_left X_rules hr0) qp (mem_finList M qp)
    rw [labelStr_append, labelStr_append]
    change Step R (labelStr act q1 p ++ labelStr act qp r0.lhs)
      (labelStr act q1 p ++ labelStr act qp r0.rhs)
    have haux : Step R (labelStr act q1 p ++ labelStr act qp r0.lhs ++ [])
        (labelStr act q1 p ++ labelStr act qp r0.rhs ++ []) :=
      Step.mk (labelStr act q1 p) []
        { lhs := labelStr act qp r0.lhs, rhs := labelStr act qp r0.rhs } hmemR
    simpa [List.append_nil] using haux
  have hmod_eval : ∀ (k : Nat) (w : List Sym),
      .lmark ∉ w → .rmark ∉ w →
      (evalState act (List.replicate k .d2 ++ w) q1).val =
        intModNat (evalFromInt w (-1)) M := by
    intro k w hl hr
    rw [evalState_append]
    have hd2 : evalState act (List.replicate k .d2) q1 = q1 := evalState_d2_rep_neg1 M hM k
    rw [hd2, hq1_neg1]
    change (evalState (collatzModAct M hM) w ⟨intModNat (-1) M, intModNat_lt (-1) hM⟩).val =
      intModNat (evalFromInt w (-1)) M
    rw [evalState_collatzModAct_int hM w hl hr (-1)]
  have hpull_A_across : ∀ (k : Nat) (r0 : Rule Sym) (hr0 : r0 ∈ A_rules)
      (rest : List Sym) (hlhs : r0.lhs = .t :: rest) (suf : List Sym),
      StreamStepsPlus R
        ⟨(.t, q1), labelStr act q1 (List.replicate k .d2 ++ rest ++ suf)⟩
        ⟨(.t, q1), labelStr act q1 (List.replicate k .d2 ++ r0.rhs ++ suf)⟩ := by
    intro k r0 hr0 rest hlhs suf
    cases k with
    | zero =>
      simpa using StreamStepsPlus.single (streamStep_pull_A hM resPred r0 hr0 rest hlhs suf)
    | succ k' =>
      have hp := streamStepsPlus_pull_t_across_d2_succ (R := R) (.t, q1) (.d2, q1) hr_sw_mem k'
        (labelStr act q1 (rest ++ suf))
      have hp' : StreamStepsPlus R
          ⟨(.t, q1), labelStr act q1 (List.replicate (k' + 1) .d2 ++ rest ++ suf)⟩
          ⟨(.t, q1), labelStr act q1 (List.replicate (k' + 1) .d2 ++ (.t :: rest ++ suf))⟩ := by
        have h1 : labelStr act q1 (List.replicate (k' + 1) .d2 ++ rest ++ suf) =
            List.replicate (k' + 1) (.d2, q1) ++ labelStr act q1 (rest ++ suf) := by
          rw [List.append_assoc]
          exact labelStr_replicate_d2_neg1 M hM (k' + 1) (rest ++ suf)
        have h2 : labelStr act q1 (List.replicate (k' + 1) .d2 ++ (.t :: rest ++ suf)) =
            List.replicate (k' + 1) (.d2, q1) ++ [(.t, q1)] ++ labelStr act q1 (rest ++ suf) := by
          have hcons : (.t :: rest) ++ suf = .t :: (rest ++ suf) := rfl
          rw [hcons, labelStr_replicate_d2_neg1 M hM (k' + 1) (.t :: (rest ++ suf)),
            List.append_assoc, labelStr_cons_t_neg1 M hM (rest ++ suf)]
          rfl
        rw [h1, h2]
        exact hp
      have ha : Step A_rules
          (List.replicate (k' + 1) .d2 ++ (.t :: rest ++ suf))
          (List.replicate (k' + 1) .d2 ++ r0.rhs ++ suf) := by
        have hlhs' : .t :: rest ++ suf = r0.lhs ++ suf := by rw [hlhs]
        rw [hlhs', List.append_assoc (List.replicate (k' + 1) .d2) r0.rhs suf]
        simpa [List.append_assoc] using Step.mk (List.replicate (k' + 1) .d2) suf r0 hr0
      have ha_lab := steps_A_lift_complement M hM resPred q1 ha.toSteps
      exact streamStepsPlus_trans_steps hp' (streamSteps_of_steps (.t, q1) ha_lab)
  let c : Nat → PeriodicStreamConfig (Sym × Fin M) :=
    fun k => ⟨(.t, q1), labelStr act q1 (List.replicate (2 * k) .d2 ++ [.f, .t, .t, .rmark])⟩
  apply not_streamSN_of_chain c
  intro k
  have h_dt1 : Step R
      (labelStr act q1 (List.replicate (2 * k) .d2 ++ [.f, .t, .t, .rmark]))
      (labelStr act q1 (List.replicate (2 * k) .d2 ++ [.f, .t, .d2, .rmark])) := by
    have h1 := hdt_step (List.replicate (2 * k) .d2 ++ [.f, .t])
      { lhs := [.t, .rmark], rhs := [.d2, .rmark] } (by decide) (-5) hav5
      (Or.inr ⟨rfl, by
        rw [hmod_eval (2 * k) [.f, .t] (by decide) (by decide)]
        exact two_mul_intModNat_add_bit hM (-3) 1 (by decide)⟩)
    simpa [List.append_assoc] using h1
  have h_a1 : Steps A_rules
      (List.replicate (2 * k) .d2 ++ [.f, .t, .d2, .rmark])
      (List.replicate (2 * k) .d2 ++ [.d1, .f, .t, .rmark]) := by
    have s1 : Step A_rules
        (List.replicate (2 * k) .d2 ++ [.f, .t, .d2, .rmark])
        (List.replicate (2 * k) .d2 ++ [.f, .d2, .t, .rmark]) := by
      have s1' : Step A_rules
          ((List.replicate (2 * k) Sym.d2 ++ [Sym.f]) ++ [Sym.t, Sym.d2] ++ [Sym.rmark])
          ((List.replicate (2 * k) Sym.d2 ++ [Sym.f]) ++ [Sym.d2, Sym.t] ++ [Sym.rmark]) :=
        Step.mk (List.replicate (2 * k) Sym.d2 ++ [Sym.f]) [Sym.rmark]
          ({ lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] } : Rule Sym) (by decide)
      simpa [List.append_assoc] using s1'
    have s2 : Step A_rules
        (List.replicate (2 * k) .d2 ++ [.f, .d2, .t, .rmark])
        (List.replicate (2 * k) .d2 ++ [.d1, .f, .t, .rmark]) := by
      have s2' : Step A_rules
          (List.replicate (2 * k) Sym.d2 ++ [Sym.f, Sym.d2] ++ [Sym.t, Sym.rmark])
          (List.replicate (2 * k) Sym.d2 ++ [Sym.d1, Sym.f] ++ [Sym.t, Sym.rmark]) :=
        Step.mk (List.replicate (2 * k) Sym.d2) [Sym.t, Sym.rmark]
          ({ lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] } : Rule Sym) (by decide)
      simpa [List.append_assoc] using s2'
    exact (s1.toSteps).tail s2
  have h_pull1 := hpull_A_across (2 * k)
    { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) [.d1] rfl [.f, .t, .rmark]
  have hrep1 : (List.replicate (2 * k) Sym.d2 ++ [Sym.d2, Sym.f] ++ [Sym.f, Sym.t, Sym.rmark] : List Sym) =
      List.replicate (2 * k + 1) Sym.d2 ++ [Sym.f, Sym.f, Sym.t, Sym.rmark] := by
    have hs : [Sym.d2, Sym.f] = [Sym.d2] ++ [Sym.f] := rfl
    rw [hs, ← List.append_assoc (List.replicate (2 * k) Sym.d2) [Sym.d2] [Sym.f],
      ← replicate_succ_eq_append]
    simp [List.append_assoc]
  have h_dt2 : Step R
      (labelStr act q1 (List.replicate (2 * k + 1) .d2 ++ [.f, .f, .t, .rmark]))
      (labelStr act q1 (List.replicate (2 * k + 1) .d2 ++ [.f, .f, .d2, .rmark])) := by
    have h1 := hdt_step (List.replicate (2 * k + 1) .d2 ++ [.f, .f])
      { lhs := [.t, .rmark], rhs := [.d2, .rmark] } (by decide) (-7) hav7
      (Or.inr ⟨rfl, by
        rw [hmod_eval (2 * k + 1) [.f, .f] (by decide) (by decide)]
        exact two_mul_intModNat_add_bit hM (-4) 1 (by decide)⟩)
    simpa [List.append_assoc] using h1
  have h_a2 : Steps A_rules
      (List.replicate (2 * k + 1) .d2 ++ [.f, .f, .d2, .rmark])
      (List.replicate (2 * k + 1) .d2 ++ [.d0, .t, .f, .rmark]) := by
    have s1 : Step A_rules
        (List.replicate (2 * k + 1) .d2 ++ [.f, .f, .d2, .rmark])
        (List.replicate (2 * k + 1) .d2 ++ [.f, .d1, .f, .rmark]) := by
      have s1' : Step A_rules
          ((List.replicate (2 * k + 1) Sym.d2 ++ [Sym.f]) ++ [Sym.f, Sym.d2] ++ [Sym.rmark])
          ((List.replicate (2 * k + 1) Sym.d2 ++ [Sym.f]) ++ [Sym.d1, Sym.f] ++ [Sym.rmark]) :=
        Step.mk (List.replicate (2 * k + 1) Sym.d2 ++ [Sym.f]) [Sym.rmark]
          ({ lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] } : Rule Sym) (by decide)
      simpa [List.append_assoc] using s1'
    have s2 : Step A_rules
        (List.replicate (2 * k + 1) .d2 ++ [.f, .d1, .f, .rmark])
        (List.replicate (2 * k + 1) .d2 ++ [.d0, .t, .f, .rmark]) := by
      have s2' : Step A_rules
          (List.replicate (2 * k + 1) Sym.d2 ++ [Sym.f, Sym.d1] ++ [Sym.f, Sym.rmark])
          (List.replicate (2 * k + 1) Sym.d2 ++ [Sym.d0, Sym.t] ++ [Sym.f, Sym.rmark]) :=
        Step.mk (List.replicate (2 * k + 1) Sym.d2) [Sym.f, Sym.rmark]
          ({ lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] } : Rule Sym) (by decide)
      simpa [List.append_assoc] using s2'
    exact (s1.toSteps).tail s2
  have h_dt3 : Step R
      (labelStr act q1 (List.replicate (2 * k + 1) .d2 ++ [.d0, .t, .f, .rmark]))
      (labelStr act q1 (List.replicate (2 * k + 1) .d2 ++ [.d0, .t, .rmark])) := by
    have h1 := hdt_step (List.replicate (2 * k + 1) .d2 ++ [.d0, .t])
      { lhs := [.f, .rmark], rhs := [.rmark] } (by decide) (-10) hav10
      (Or.inl ⟨rfl, by
        rw [hmod_eval (2 * k + 1) [.d0, .t] (by decide) (by decide)]
        exact two_mul_intModNat_add_bit hM (-5) 0 (by decide)⟩)
    simpa [List.append_assoc] using h1
  have h_pull2 := hpull_A_across (2 * k + 1)
    { lhs := [.t, .d0], rhs := [.d1, .t] } (by decide) [.d0] rfl [.t, .rmark]
  have h_pull3 := hpull_A_across (2 * k + 1)
    { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) [.d1] rfl [.t, .t, .rmark]
  have hrep2 : (List.replicate (2 * k + 1) Sym.d2 ++ [Sym.d2, Sym.f] ++ [Sym.t, Sym.t, Sym.rmark] : List Sym) =
      List.replicate (2 * (k + 1)) Sym.d2 ++ [Sym.f, Sym.t, Sym.t, Sym.rmark] := by
    have hlen : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hs : [Sym.d2, Sym.f] = [Sym.d2] ++ [Sym.f] := rfl
    rw [hlen, hs, ← List.append_assoc (List.replicate (2 * k + 1) Sym.d2) [Sym.d2] [Sym.f],
      ← replicate_succ_eq_append]
    simp [List.append_assoc]
  have st1 : StreamSteps R (c k)
      ⟨(.t, q1), labelStr act q1 (List.replicate (2 * k) .d2 ++ [.d1] ++ [.f, .t, .rmark])⟩ := by
    simpa [c, List.append_assoc] using
      streamSteps_of_steps (.t, q1)
        (Steps.trans h_dt1.toSteps (steps_A_lift_complement M hM resPred q1 h_a1))
  have st2 : StreamStepsPlus R (c k)
      ⟨(.t, q1), labelStr act q1 (List.replicate (2 * k + 1) .d2 ++ [.f, .f, .t, .rmark])⟩ := by
    have h_pull1' : StreamStepsPlus R
        ⟨(.t, q1), labelStr act q1 (List.replicate (2 * k) .d2 ++ [.d1] ++ [.f, .t, .rmark])⟩
        ⟨(.t, q1), labelStr act q1 (List.replicate (2 * k + 1) .d2 ++ [.f, .f, .t, .rmark])⟩ := by
      simpa [hrep1] using h_pull1
    exact streamSteps_trans_plus st1 h_pull1'
  have st3 : StreamStepsPlus R (c k)
      ⟨(.t, q1), labelStr act q1 (List.replicate (2 * k + 1) .d2 ++ [.d0] ++ [.t, .rmark])⟩ := by
    have s_a2 := steps_A_lift_complement M hM resPred q1 h_a2
    have s23 : StreamSteps R
        ⟨(.t, q1), labelStr act q1 (List.replicate (2 * k + 1) .d2 ++ [.f, .f, .t, .rmark])⟩
        ⟨(.t, q1), labelStr act q1 (List.replicate (2 * k + 1) .d2 ++ [.d0] ++ [.t, .rmark])⟩ := by
      simpa [List.append_assoc] using
        streamSteps_of_steps (.t, q1) (((h_dt2.toSteps).trans s_a2).tail h_dt3)
    exact streamStepsPlus_trans_steps st2 s23
  have st4 : StreamStepsPlus R (c k)
      ⟨(.t, q1), labelStr act q1 (List.replicate (2 * k + 1) .d2 ++ [.d1] ++ [.t, .t, .rmark])⟩ :=
    streamStepsPlus_trans st3 (by simpa [List.append_assoc] using h_pull2)
  have st5 : StreamStepsPlus R (c k) (c (k + 1)) := by
    have h_pull3' : StreamStepsPlus R
        ⟨(.t, q1), labelStr act q1 (List.replicate (2 * k + 1) .d2 ++ [.d1] ++ [.t, .t, .rmark])⟩
        (c (k + 1)) := by
      simpa [c, hrep2, List.append_assoc] using h_pull3
    exact streamStepsPlus_trans st4 h_pull3'
  exact st5

/-- Bridge between `TInt` on `z < 0` and `TMinusNat` on `Int.toNat (-z) ≥ 1`. -/
theorem tMinusNat_neg_eq {z : Int} (hz : z < 0) :
    Int.toNat (-(TInt z)) = TMinusNat (Int.toNat (-z)) := by
  unfold TInt TMinusNat
  by_cases hpar : z % 2 = 0
  · simp only [hpar, ↓reduceIte]
    have hpar_nat : Int.toNat (-z) % 2 = 0 := by omega
    simp only [hpar_nat, ↓reduceIte]
    omega
  · simp only [hpar, ↓reduceIte]
    have hpar_nat : Int.toNat (-z) % 2 ≠ 0 := by omega
    simp only [hpar_nat, ↓reduceIte]
    omega

/-- **Consequence 2d (`not_sn_TMinus_lab_diff_of_neg5`)**:
    `{-5, -7, -10}` induces `¬ SN` on `TMinus_SRS` labelled mod `2 * M` whenever `resPred`
    avoids `{5, 7, 10} mod (2 * M)`. -/
theorem not_sn_TMinus_lab_diff_of_neg5 (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (hav5 : resPred (5 % (2 * M)) = false)
    (hav7 : resPred (7 % (2 * M)) = false)
    (hav10 : resPred (10 % (2 * M)) = false) :
    ¬ SN (labelledComplement (labelSRS (collatzModAct M hM) (finList M) TMinus_SRS)
      (X_minus M hM resPred)) := by
  apply not_sn_TMinus_lab_diff_5 M hM resPred
  intro n hn
  simp only [tminus5Residues, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl <;> assumption

/-! ### Concrete Target Definitions & Instantiations (`-1` and `{-5, -7, -10}`) -/

def TOdd8_no5_rules : SRS Sym :=
  TOdd8_rules.filter (fun r => !decide (r = { lhs := [.t, .f, .t, .rmark], rhs := [.d2, .f, .f, .rmark] }))

def TOdd8_no7_rules : SRS Sym :=
  TOdd8_rules.filter (fun r => !decide (r = { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] }))

def TOdd8_no5_7_rules : SRS Sym :=
  TOdd8_rules.filter (fun r =>
    !decide (r = { lhs := [.t, .f, .t, .rmark], rhs := [.d2, .f, .f, .rmark] }) &&
    !decide (r = { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] }))

def CEven8_no0_rules : SRS Sym :=
  CEven8_rules.filter (fun r => !decide (r = { lhs := [.f, .f, .f, .rmark], rhs := [.f, .f, .rmark] }))

def S_without_0_rules : SRS Sym :=
  S_rules.filter (fun r => !decide (r = { lhs := [.f, .f, .rmark], rhs := [.d0, .rmark] }))

def S_without_1_rules : SRS Sym :=
  S_rules.filter (fun r => !decide (r = { lhs := [.t, .f, .rmark], rhs := [.rmark] }))

def avoid1Mod8 (r : Nat) : Bool := decide (r % 8 = 1)
def avoid5Mod8 (r : Nat) : Bool := decide (r % 8 = 5)
def avoid7Mod8 (r : Nat) : Bool := decide (r % 8 = 7)
def avoid57Mod8 (r : Nat) : Bool := decide (r % 8 = 5 || r % 8 = 7)
def avoid0Mod8 (r : Nat) : Bool := decide (r % 8 = 0)

theorem neg1_blocks_open_targets :
    -- `TOdd8_no1` & `S_without_0`: blocked by `-1` (`7 mod 8`)
    (∀ rank, checkNo3Mod4Rank 4 avoid1Mod8 rank = false) ∧
    (∀ rank, ¬ ValidStrictModRank 4 avoid1Mod8 rank) ∧
    (¬ VT_Int 4 avoid1Mod8) ∧
    (¬ StreamSN (labelledComplement (labelledT 4 (by decide)) (dtRulesForResidues 4 (by decide) avoid1Mod8))) ∧
    -- `TOdd8_no5` & `S_without_1`: blocked by `-1` (`7 mod 8`)
    (∀ rank, checkNo3Mod4Rank 4 avoid5Mod8 rank = false) ∧
    (∀ rank, ¬ ValidStrictModRank 4 avoid5Mod8 rank) ∧
    (¬ VT_Int 4 avoid5Mod8) ∧
    (¬ StreamSN (labelledComplement (labelledT 4 (by decide)) (dtRulesForResidues 4 (by decide) avoid5Mod8))) ∧
    -- `CEven8_no0`: blocked by `-1` (`7 mod 8`)
    (∀ rank, checkNo3Mod4Rank 4 avoid0Mod8 rank = false) ∧
    (∀ rank, ¬ ValidStrictModRank 4 avoid0Mod8 rank) ∧
    (¬ VT_Int 4 avoid0Mod8) ∧
    (¬ StreamSN (labelledComplement (labelledT 4 (by decide)) (dtRulesForResidues 4 (by decide) avoid0Mod8))) := by
  have h1 : ∀ i : Nat, i < 1 → avoid1Mod8 (intModNat (iterTInt i (-1)) 8) = false := by
    intro i hi; have : i = 0 := by omega
    subst this; decide
  have h5 : ∀ i : Nat, i < 1 → avoid5Mod8 (intModNat (iterTInt i (-1)) 8) = false := by
    intro i hi; have : i = 0 := by omega
    subst this; decide
  have h0 : ∀ i : Nat, i < 1 → avoid0Mod8 (intModNat (iterTInt i (-1)) 8) = false := by
    intro i hi; have : i = 0 := by omega
    subst this; decide
  refine ⟨fun rk => no_checkNo3Mod4Rank_of_neg_cycle 4 (by decide) (by decide) avoid1Mod8 rk
      neg1_cycle.1 neg1_cycle.2.1 neg1_cycle.2.2 h1,
    fun rk => no_validStrictModRank_of_neg_cycle 4 (by decide) avoid1Mod8 rk
      neg1_cycle.1 neg1_cycle.2.1 neg1_cycle.2.2 h1,
    not_vt_int_of_neg_cycle 4 (by decide) avoid1Mod8
      neg1_cycle.1 neg1_cycle.2.1 neg1_cycle.2.2 h1,
    not_sn_labelledT_stream_of_neg1 4 (by decide) avoid1Mod8 (by decide),
    fun rk => no_checkNo3Mod4Rank_of_neg_cycle 4 (by decide) (by decide) avoid5Mod8 rk
      neg1_cycle.1 neg1_cycle.2.1 neg1_cycle.2.2 h5,
    fun rk => no_validStrictModRank_of_neg_cycle 4 (by decide) avoid5Mod8 rk
      neg1_cycle.1 neg1_cycle.2.1 neg1_cycle.2.2 h5,
    not_vt_int_of_neg_cycle 4 (by decide) avoid5Mod8
      neg1_cycle.1 neg1_cycle.2.1 neg1_cycle.2.2 h5,
    not_sn_labelledT_stream_of_neg1 4 (by decide) avoid5Mod8 (by decide),
    fun rk => no_checkNo3Mod4Rank_of_neg_cycle 4 (by decide) (by decide) avoid0Mod8 rk
      neg1_cycle.1 neg1_cycle.2.1 neg1_cycle.2.2 h0,
    fun rk => no_validStrictModRank_of_neg_cycle 4 (by decide) avoid0Mod8 rk
      neg1_cycle.1 neg1_cycle.2.1 neg1_cycle.2.2 h0,
    not_vt_int_of_neg_cycle 4 (by decide) avoid0Mod8
      neg1_cycle.1 neg1_cycle.2.1 neg1_cycle.2.2 h0,
    not_sn_labelledT_stream_of_neg1 4 (by decide) avoid0Mod8 (by decide)⟩

theorem neg5_blocks_open_targets :
    -- `TOdd8_no5` & `S_without_1`: blocked by `{-5, -7, -10}` (`{3, 1, 6} mod 8`)
    (∀ rank, checkNo3Mod4Rank 4 avoid5Mod8 rank = false) ∧
    (¬ VT_Int 4 avoid5Mod8) ∧
    (¬ StreamSN (labelledComplement (labelledT 4 (by decide)) (dtRulesForResidues 4 (by decide) avoid5Mod8))) ∧
    -- `TOdd8_no7`: blocked by `{-5, -7, -10}`
    (∀ rank, checkNo3Mod4Rank 4 avoid7Mod8 rank = false) ∧
    (∀ rank, ¬ ValidStrictModRank 4 avoid7Mod8 rank) ∧
    (¬ VT_Int 4 avoid7Mod8) ∧
    (¬ StreamSN (labelledComplement (labelledT 4 (by decide)) (dtRulesForResidues 4 (by decide) avoid7Mod8))) ∧
    -- `TOdd8_no5_7`: blocked by `{-5, -7, -10}`
    (∀ rank, checkNo3Mod4Rank 4 avoid57Mod8 rank = false) ∧
    (∀ rank, ¬ ValidStrictModRank 4 avoid57Mod8 rank) ∧
    (¬ VT_Int 4 avoid57Mod8) ∧
    (¬ StreamSN (labelledComplement (labelledT 4 (by decide)) (dtRulesForResidues 4 (by decide) avoid57Mod8))) ∧
    -- `CEven8_no0`: blocked by `{-5, -7, -10}`
    (∀ rank, checkNo3Mod4Rank 4 avoid0Mod8 rank = false) ∧
    (¬ StreamSN (labelledComplement (labelledT 4 (by decide)) (dtRulesForResidues 4 (by decide) avoid0Mod8))) := by
  have h5 : ∀ i : Nat, i < 3 → avoid5Mod8 (intModNat (iterTInt i (-5)) 8) = false := by
    intro i hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  have h7 : ∀ i : Nat, i < 3 → avoid7Mod8 (intModNat (iterTInt i (-5)) 8) = false := by
    intro i hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  have h57 : ∀ i : Nat, i < 3 → avoid57Mod8 (intModNat (iterTInt i (-5)) 8) = false := by
    intro i hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  have h0 : ∀ i : Nat, i < 3 → avoid0Mod8 (intModNat (iterTInt i (-5)) 8) = false := by
    intro i hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  refine ⟨fun rk => no_checkNo3Mod4Rank_of_neg_cycle 4 (by decide) (by decide) avoid5Mod8 rk
      neg5_cycle.1 neg5_cycle.2.1 neg5_cycle.2.2 h5,
    not_vt_int_of_neg_cycle 4 (by decide) avoid5Mod8
      neg5_cycle.1 neg5_cycle.2.1 neg5_cycle.2.2 h5,
    not_sn_labelledT_stream_of_neg5 4 (by decide) avoid5Mod8 (by decide) (by decide) (by decide),
    fun rk => no_checkNo3Mod4Rank_of_neg_cycle 4 (by decide) (by decide) avoid7Mod8 rk
      neg5_cycle.1 neg5_cycle.2.1 neg5_cycle.2.2 h7,
    fun rk => no_validStrictModRank_of_neg_cycle 4 (by decide) avoid7Mod8 rk
      neg5_cycle.1 neg5_cycle.2.1 neg5_cycle.2.2 h7,
    not_vt_int_of_neg_cycle 4 (by decide) avoid7Mod8
      neg5_cycle.1 neg5_cycle.2.1 neg5_cycle.2.2 h7,
    not_sn_labelledT_stream_of_neg5 4 (by decide) avoid7Mod8 (by decide) (by decide) (by decide),
    fun rk => no_checkNo3Mod4Rank_of_neg_cycle 4 (by decide) (by decide) avoid57Mod8 rk
      neg5_cycle.1 neg5_cycle.2.1 neg5_cycle.2.2 h57,
    fun rk => no_validStrictModRank_of_neg_cycle 4 (by decide) avoid57Mod8 rk
      neg5_cycle.1 neg5_cycle.2.1 neg5_cycle.2.2 h57,
    not_vt_int_of_neg_cycle 4 (by decide) avoid57Mod8
      neg5_cycle.1 neg5_cycle.2.1 neg5_cycle.2.2 h57,
    not_sn_labelledT_stream_of_neg5 4 (by decide) avoid57Mod8 (by decide) (by decide) (by decide),
    fun rk => no_checkNo3Mod4Rank_of_neg_cycle 4 (by decide) (by decide) avoid0Mod8 rk
      neg5_cycle.1 neg5_cycle.2.1 neg5_cycle.2.2 h0,
    not_sn_labelledT_stream_of_neg5 4 (by decide) avoid0Mod8 (by decide) (by decide) (by decide)⟩

/-! ## Section 4: Consequence 3 — `B_rules`-Weak / Shift-Invariant Matrix Impossibility (`No-Go #10` Integer Side) -/

theorem neg1_prefix_steps_T :
    StepsPlus T_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] := by
  have s1 : Step T_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .t, .t, .d2, .rmark] :=
    Step.mk [Sym.lmark, Sym.t, Sym.t] ([] : List Sym)
      ({ lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] } : Rule Sym) (by decide)
  have s2 : Step T_rules [.lmark, .t, .t, .d2, .rmark] [.lmark, .t, .d2, .t, .rmark] :=
    Step.mk [Sym.lmark, Sym.t] [Sym.rmark]
      ({ lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] } : Rule Sym) (by decide)
  have s3 : Step T_rules [.lmark, .t, .d2, .t, .rmark] [.lmark, .d2, .t, .t, .rmark] :=
    Step.mk [Sym.lmark] [Sym.t, Sym.rmark]
      ({ lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] } : Rule Sym) (by decide)
  have s4 : Step T_rules [.lmark, .d2, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] :=
    Step.mk ([] : List Sym) [Sym.t, Sym.t, Sym.rmark]
      ({ lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] } : Rule Sym) (by decide)
  exact (((StepsPlus.single s1).tail s2).tail s3).tail s4

theorem neg1_prefix_steps_TOdd8 :
    StepsPlus TOdd8_no1_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] ∧
    StepsPlus TOdd8_no5_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] := by
  have hstep : ∀ R : SRS Sym,
      { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] } ∈ R →
      { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } ∈ R →
      StepsPlus R [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] := by
    intro R hdt hb
    have s1 : Step R [.lmark, .t, .t, .t, .rmark] [.lmark, .d2, .t, .t, .rmark] :=
      Step.mk [Sym.lmark] ([] : List Sym)
        ({ lhs := [Sym.t, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.t, Sym.t, Sym.rmark] } : Rule Sym) hdt
    have s2 : Step R [.lmark, .d2, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] :=
      Step.mk ([] : List Sym) [Sym.t, Sym.t, Sym.rmark]
        ({ lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] } : Rule Sym) hb
    exact (StepsPlus.single s1).tail s2
  exact ⟨hstep TOdd8_no1_rules (by decide) (by decide),
    hstep TOdd8_no5_rules (by decide) (by decide)⟩

theorem neg1_prefix_steps_S :
    StepsPlus S_without_0_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] ∧
    StepsPlus S_without_1_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] := by
  have hstep : ∀ R : SRS Sym,
      { lhs := [.t, .rmark], rhs := [.d2, .rmark] } ∈ R →
      { lhs := [.t, .d2], rhs := [.d2, .t] } ∈ R →
      { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } ∈ R →
      StepsPlus R [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] := by
    intro R hdt ha hb
    have s1 : Step R [.lmark, .t, .t, .t, .rmark] [.lmark, .t, .t, .d2, .rmark] :=
      Step.mk [Sym.lmark, Sym.t, Sym.t] ([] : List Sym)
        ({ lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] } : Rule Sym) hdt
    have s2 : Step R [.lmark, .t, .t, .d2, .rmark] [.lmark, .t, .d2, .t, .rmark] :=
      Step.mk [Sym.lmark, Sym.t] [Sym.rmark]
        ({ lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] } : Rule Sym) ha
    have s3 : Step R [.lmark, .t, .d2, .t, .rmark] [.lmark, .d2, .t, .t, .rmark] :=
      Step.mk [Sym.lmark] [Sym.t, Sym.rmark]
        ({ lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] } : Rule Sym) ha
    have s4 : Step R [.lmark, .d2, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] :=
      Step.mk ([] : List Sym) [Sym.t, Sym.t, Sym.rmark]
        ({ lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] } : Rule Sym) hb
    exact (((StepsPlus.single s1).tail s2).tail s3).tail s4
  exact ⟨hstep S_without_0_rules (by decide) (by decide) (by decide),
    hstep S_without_1_rules (by decide) (by decide) (by decide)⟩

theorem neg1_prefix_steps_CEven8 :
    StepsPlus CEven8_no0_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] := by
  have s1 : Step CEven8_no0_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .t, .t, .d2, .f, .rmark] :=
    Step.mk [Sym.lmark, Sym.t, Sym.t] ([] : List Sym)
      ({ lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.rmark] } : Rule Sym) (by decide)
  have s2 : Step CEven8_no0_rules [.lmark, .t, .t, .d2, .f, .rmark] [.lmark, .t, .d2, .t, .f, .rmark] :=
    Step.mk [Sym.lmark, Sym.t] [Sym.f, Sym.rmark]
      ({ lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] } : Rule Sym) (by decide)
  have s3 : Step CEven8_no0_rules [.lmark, .t, .d2, .t, .f, .rmark] [.lmark, .d2, .t, .t, .f, .rmark] :=
    Step.mk [Sym.lmark] [Sym.t, Sym.f, Sym.rmark]
      ({ lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] } : Rule Sym) (by decide)
  have s4 : Step CEven8_no0_rules [.lmark, .d2, .t, .t, .f, .rmark] [.lmark, .f, .t, .t, .t, .f, .rmark] :=
    Step.mk ([] : List Sym) [Sym.t, Sym.t, Sym.f, Sym.rmark]
      ({ lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] } : Rule Sym) (by decide)
  have s5 : Step CEven8_no0_rules [.lmark, .f, .t, .t, .t, .f, .rmark] [.lmark, .f, .t, .t, .t, .rmark] :=
    Step.mk [Sym.lmark, Sym.f, Sym.t] ([] : List Sym)
      ({ lhs := [Sym.t, Sym.t, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.t, Sym.rmark] } : Rule Sym) (by decide)
  exact ((((StepsPlus.single s1).tail s2).tail s3).tail s4).tail s5

/-- Explicit relative-rewriting path witnessing an `R1`-strict loop when closed by a back-edge. -/
inductive RelPath {α : Type} (R1 R2 : SRS α) : List α → List α → Prop where
  | refl (s : List α) : RelPath R1 R2 s s
  | tail1 {a b c : List α} : RelPath R1 R2 a b → Step R1 b c → RelPath R1 R2 a c
  | tail2 {a b c : List α} : RelPath R1 R2 a b → Step R2 b c → RelPath R1 R2 a c

private theorem relPath_lift_R2 {α : Type} {R1 R2 R2' : SRS α}
    (hsub : ∀ r ∈ R2, r ∈ R2') {a b : List α} (h : RelPath R1 R2 a b) :
    RelPath R1 R2' a b := by
  induction h with
  | refl => exact RelPath.refl _
  | tail1 _ hs ih => exact RelPath.tail1 ih hs
  | tail2 _ hs ih => exact RelPath.tail2 ih (hs.mono hsub)

private theorem relPath_to_seq {α : Type} {R1 R2 : SRS α} {x y : List α}
    (hr : RelPath R1 R2 x y) :
    ∃ (n : Nat) (seq : Nat → List α), seq 0 = x ∧ seq n = y ∧
      ∀ j, j < n → Step R1 (seq j) (seq (j + 1)) ∨ Step R2 (seq j) (seq (j + 1)) := by
  induction hr with
  | refl => exact ⟨0, fun _ => x, rfl, rfl, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | tail1 _ hs ih =>
    rename_i u _
    obtain ⟨n, seq, h0, hlast, hst⟩ := ih
    refine ⟨n + 1, fun j => if j ≤ n then seq j else u,
      by simp [h0], by simp [Nat.not_succ_le_self], fun j hj => ?_⟩
    by_cases hlt : j < n
    · have hj1 : j ≤ n := by omega
      have hj2 : j + 1 ≤ n := hlt
      simp only [hj1, hj2, ↓reduceIte]
      exact hst j hlt
    · have hjn : j = n := by omega
      subst hjn
      simp only [Nat.le_refl, Nat.not_succ_le_self, ↓reduceIte, hlast]
      exact Or.inl hs
  | tail2 _ hs ih =>
    rename_i u _
    obtain ⟨n, seq, h0, hlast, hst⟩ := ih
    refine ⟨n + 1, fun j => if j ≤ n then seq j else u,
      by simp [h0], by simp [Nat.not_succ_le_self], fun j hj => ?_⟩
    by_cases hlt : j < n
    · have hj1 : j ≤ n := by omega
      have hj2 : j + 1 ≤ n := hlt
      simp only [hj1, hj2, ↓reduceIte]
      exact hst j hlt
    · have hjn : j = n := by omega
      subst hjn
      simp only [Nat.le_refl, Nat.not_succ_le_self, ↓reduceIte, hlast]
      exact Or.inr hs

private theorem mod_succ_of_lt {i len : Nat} (hlt : i % len + 1 < len) :
    (i + 1) % len = i % len + 1 := by
  have hdiv : len * (i / len) + i % len = i := Nat.div_add_mod i len
  have h1 : i + 1 = (i % len + 1) + len * (i / len) := by omega
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem mod_succ_of_last {i len : Nat} (_hlen : 0 < len) (hlast : i % len + 1 = len) :
    (i + 1) % len = 0 := by
  have hdiv : len * (i / len) + i % len = i := Nat.div_add_mod i len
  have h1 : i + 1 = len * (i / len + 1) := by rw [Nat.mul_succ]; omega
  rw [h1, Nat.mul_mod_right]

private theorem not_relSN_of_relPath_loop {α : Type} {R1 R2 : SRS α}
    {s0 a b : List α} (h1 : RelPath R1 R2 s0 a) (hmid : Step R1 a b) (h2 : RelPath R1 R2 b s0) :
    ¬ RelSN R1 R2 := by
  intro hrel
  obtain ⟨n1, sq1, h10, h1last, h1st⟩ := relPath_to_seq h1
  obtain ⟨n2, sq2, h20, h2last, h2st⟩ := relPath_to_seq h2
  let len := n1 + 1 + n2
  let sq : Nat → List α := fun j => if j ≤ n1 then sq1 j else sq2 (j - (n1 + 1))
  have hlen : 0 < len := by omega
  have hsq0 : sq 0 = s0 := by simp [sq, h10]
  have hsq_last : sq len = s0 := by
    have hgt : ¬ (len ≤ n1) := by dsimp [len]; omega
    have hsub : len - (n1 + 1) = n2 := by dsimp [len]; omega
    simp only [sq, hgt, ↓reduceIte, hsub, h2last]
  have hsq_step : ∀ j, j < len →
      Step R1 (sq j) (sq (j + 1)) ∨ Step R2 (sq j) (sq (j + 1)) := by
    intro j hj
    by_cases hj1 : j < n1
    · have hle1 : j ≤ n1 := by omega
      have hle2 : j + 1 ≤ n1 := hj1
      simp only [sq, hle1, hle2, ↓reduceIte]
      exact h1st j hj1
    · by_cases hjeq : j = n1
      · subst hjeq
        have hgt : ¬ (j + 1 ≤ j) := by omega
        have hsub : j + 1 - (j + 1) = 0 := by omega
        simp only [sq, Nat.le_refl, hgt, ↓reduceIte, hsub, h1last, h20]
        exact Or.inl hmid
      · have hj2 : j - (n1 + 1) < n2 := by dsimp [len] at hj; omega
        have hn1 : ¬ (j ≤ n1) := by omega
        have hn2 : ¬ (j + 1 ≤ n1) := by omega
        have hsub : j + 1 - (n1 + 1) = (j - (n1 + 1)) + 1 := by omega
        simp only [sq, hn1, hn2, ↓reduceIte, hsub]
        exact h2st (j - (n1 + 1)) hj2
  let f : Nat → List α := fun i => sq (i % len)
  apply hrel f
  · intro i
    dsimp [f]
    have hlt := Nat.mod_lt i hlen
    by_cases hwrap : i % len + 1 < len
    · rw [mod_succ_of_lt hwrap]
      exact hsq_step (i % len) hlt
    · have hlast : i % len + 1 = len := by omega
      rw [mod_succ_of_last hlen hlast]
      have hst := hsq_step (i % len) hlt
      rw [hlast, hsq_last, ← hsq0] at hst
      exact hst
  · intro k
    refine ⟨k * len + n1, ?_, ?_⟩
    · have : k ≤ k * len := Nat.le_mul_of_pos_right k hlen
      omega
    · dsimp [f]
      have hmod1 : (k * len + n1) % len = n1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (k * len + n1 + 1) % len = (n1 + 1) % len := by
        rw [Nat.add_assoc, Nat.add_comm (k * len), Nat.mul_comm, Nat.add_mul_mod_self_left]
      rw [hmod1]
      by_cases hn2 : n2 = 0
      · have hlen1 : len = n1 + 1 := by dsimp [len]; omega
        rw [hmod2, hlen1, Nat.mod_self]
        change Step R1 (sq n1) (sq 0)
        rw [hsq0]
        have hsqn1 : sq n1 = a := by simp [sq, Nat.le_refl, h1last]
        have hb : b = s0 := by
          have h2' : sq2 0 = sq2 n2 := by rw [hn2]
          exact h20.symm.trans (h2'.trans h2last)
        rw [hsqn1, ← hb]
        exact hmid
      · have hlt' : n1 + 1 < len := by dsimp [len]; omega
        rw [hmod2, Nat.mod_eq_of_lt hlt']
        change Step R1 (sq n1) (sq (n1 + 1))
        have hsqn1 : sq n1 = a := by simp [sq, Nat.le_refl, h1last]
        have hsqn2 : sq (n1 + 1) = b := by
          have hgt' : ¬ (n1 + 1 ≤ n1) := by omega
          have hsub' : n1 + 1 - (n1 + 1) = 0 := by omega
          simp [sq, hgt', hsub', h20]
        rw [hsqn1, hsqn2]
        exact hmid

/-- **Consequence 3a (`no_shift_inv_nat_cert_of_neg1`)**:
    For ANY dimension `d ≥ 1`, no `NatRuleCert` whose `.lmark` boundary is shift-invariant
    (`checkNatRuleWeak cert { lhs := [.lmark, .f], rhs := [.lmark] } = true`) can certify
    `RelSN R1 R2` whenever `R1 ++ R2` executes the `-1` prefix-lifting derivation
    `[.lmark, .t, .t, .t, .rmark] →+ [.lmark, .f, .t, .t, .t, .rmark]` using at least one `R1` rule! -/
theorem no_shift_inv_nat_cert_of_neg1 (cert : NatRuleCert Sym) (R1 R2 : SRS Sym)
    (hchk : checkNatRel cert allSyms R1 R2 = true)
    (hshift : checkNatRuleWeak cert { lhs := [.lmark, .f], rhs := [.lmark] } = true)
    {a b : List Sym}
    (h1 : RelPath R1 R2 [.lmark, .t, .t, .t, .rmark] a)
    (hmid : Step R1 a b)
    (h2 : RelPath R1 R2 b [.lmark, .f, .t, .t, .t, .rmark]) :
    False := by
  let r_back : Rule Sym := { lhs := [.lmark, .f], rhs := [.lmark] }
  have hchk' : checkNatRel cert allSyms R1 (r_back :: R2) = true := by
    unfold checkNatRel at hchk ⊢
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons] at hchk ⊢
    refine ⟨⟨hchk.1.1, hchk.1.2⟩, fun r hr => ?_⟩
    rcases hr with rfl | hr2
    · exact hshift
    · exact hchk.2 r hr2
  have hrel : RelSN R1 (r_back :: R2) :=
    natural_matrix_rel_sound cert allSyms R1 (r_back :: R2) allSyms_complete hchk'
  have hback : Step (r_back :: R2) [.lmark, .f, .t, .t, .t, .rmark] [.lmark, .t, .t, .t, .rmark] :=
    Step.mk [] [.t, .t, .t, .rmark] r_back (by simp)
  have hsub : ∀ r ∈ R2, r ∈ r_back :: R2 := fun _ h => List.mem_cons_of_mem _ h
  exact not_relSN_of_relPath_loop
    (relPath_lift_R2 hsub h1) hmid
    (RelPath.tail2 (relPath_lift_R2 hsub h2) hback) hrel

/-- **Consequence 3b (`no_shift_inv_arctic_cert_of_neg1`)**:
    Exact analogue for `ArcticRuleCert Sym` across all dimensions `d ≥ 1`. -/
theorem no_shift_inv_arctic_cert_of_neg1 (cert : ArcticRuleCert Sym) (R1 R2 : SRS Sym)
    (hchk : checkArcticRel cert allSyms R1 R2 = true)
    (hshift : checkArcticRuleWeak cert { lhs := [.lmark, .f], rhs := [.lmark] } = true)
    {a b : List Sym}
    (h1 : RelPath R1 R2 [.lmark, .t, .t, .t, .rmark] a)
    (hmid : Step R1 a b)
    (h2 : RelPath R1 R2 b [.lmark, .f, .t, .t, .t, .rmark]) :
    False := by
  let r_back : Rule Sym := { lhs := [.lmark, .f], rhs := [.lmark] }
  have hchk' : checkArcticRel cert allSyms R1 (r_back :: R2) = true := by
    unfold checkArcticRel at hchk ⊢
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons] at hchk ⊢
    refine ⟨⟨hchk.1.1, hchk.1.2⟩, fun r hr => ?_⟩
    rcases hr with rfl | hr2
    · exact hshift
    · exact hchk.2 r hr2
  have hrel : RelSN R1 (r_back :: R2) :=
    arctic_matrix_rel_sound cert allSyms R1 (r_back :: R2) allSyms_complete hchk'
  have hback : Step (r_back :: R2) [.lmark, .f, .t, .t, .t, .rmark] [.lmark, .t, .t, .t, .rmark] :=
    Step.mk [] [.t, .t, .t, .rmark] r_back (by simp)
  have hsub : ∀ r ∈ R2, r ∈ r_back :: R2 := fun _ h => List.mem_cons_of_mem _ h
  exact not_relSN_of_relPath_loop
    (relPath_lift_R2 hsub h1) hmid
    (RelPath.tail2 (relPath_lift_R2 hsub h2) hback) hrel

private theorem nat_1d_unpack {cert : NatRuleCert Sym}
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

/-- **Consequence 3c (`no_1d_b_weak_nat_cert_of_neg1`)**:
    No `1D` `NatRuleCert` with `B_rules` weak (`lmark d2 ≥ lmark f t`) can strictly orient
    either `t ▷ → d2 ▷` or `t t t ▷ → d2 t t ▷` (hence `checkNatRel cert allSyms R1 B_rules = false`
    for `T_rules`, `TOdd8_no1`, `TOdd8_no5`, `S_without_0`, `S_without_1`). -/
theorem no_1d_b_weak_nat_cert_of_neg1 (cert : NatRuleCert Sym)
    (hmono : natExtendedMonotone cert allSyms = true) (hdim : cert.dim = 1)
    (hb : checkNatRuleWeak cert { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } = true) :
    checkNatRuleStrict cert { lhs := [.t, .rmark], rhs := [.d2, .rmark] } = false ∧
    checkNatRuleStrict cert { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] } = false := by
  obtain ⟨al, bl, hal, hl⟩ := nat_1d_unpack hmono hdim .lmark
  obtain ⟨af, bf, haf, hf⟩ := nat_1d_unpack hmono hdim .f
  obtain ⟨at_, bt, hat, ht⟩ := nat_1d_unpack hmono hdim .t
  obtain ⟨ad, bd, had, hd⟩ := nat_1d_unpack hmono hdim .d2
  obtain ⟨ar, br, har, hr⟩ := nat_1d_unpack hmono hdim .rmark
  unfold checkNatRuleWeak at hb
  simp only [evalNatAffine, composeNatAffine, hdim, matMul, rowMatMul, vecAdd, scaleVec,
    matVecMul, dotProd, zeroVec, hl, hf, ht, hd, Nat.add_zero, Nat.mul_zero,
    natMatLe, natVecLe, Bool.and_eq_true, decide_eq_true_eq] at hb
  have h1 : al * (af * at_) ≤ al * ad := by simpa [Nat.mul_assoc] using hb.1.1.1
  have hmat_b : af * at_ ≤ ad := Nat.le_of_mul_le_mul_left h1 hal
  have h2 : al * (af * bt + bf) + bl ≤ al * bd + bl := hb.2.1
  have h3 : al * (af * bt + bf) ≤ al * bd := by omega
  have hvec_b : af * bt + bf ≤ bd := Nat.le_of_mul_le_mul_left h3 hal
  have hat_le_ad : at_ ≤ ad := by
    have hmul : 1 * at_ ≤ af * at_ := Nat.mul_le_mul_right at_ haf
    omega
  have hbt_le_bd : bt ≤ bd := by
    have hmul : 1 * bt ≤ af * bt := Nat.mul_le_mul_right bt haf
    omega
  constructor
  · cases hstr : checkNatRuleStrict cert { lhs := [.t, .rmark], rhs := [.d2, .rmark] }
    · rfl
    · exfalso
      unfold checkNatRuleStrict at hstr
      simp only [evalNatAffine, composeNatAffine, hdim, matMul, rowMatMul, vecAdd, scaleVec,
        matVecMul, dotProd, zeroVec, ht, hd, hr, Nat.add_zero, Nat.mul_zero,
        natMatLe, natVecStrictGt, natVecLe, Bool.and_eq_true, decide_eq_true_eq] at hstr
      have hm : ar * ad ≤ ar * at_ := by simpa [Nat.mul_comm] using hstr.1.1.1
      have h_ad_le : ad ≤ at_ := Nat.le_of_mul_le_mul_left hm har
      have had_eq : ad = at_ := by omega
      have hv : ad * br + bd < at_ * br + bt := hstr.2.1
      rw [had_eq] at hv
      omega
  · cases hstr : checkNatRuleStrict cert { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] }
    · rfl
    · exfalso
      unfold checkNatRuleStrict at hstr
      simp only [evalNatAffine, composeNatAffine, hdim, matMul, rowMatMul, vecAdd, scaleVec,
        matVecMul, dotProd, zeroVec, ht, hd, hr, Nat.add_zero, Nat.mul_zero,
        natMatLe, natVecStrictGt, natVecLe, Bool.and_eq_true, decide_eq_true_eq] at hstr
      have hm : (at_ * (at_ * ar)) * ad ≤ (at_ * (at_ * ar)) * at_ := by
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hstr.1.1.1
      have hpos : 0 < at_ * (at_ * ar) :=
        Nat.mul_pos hat (Nat.mul_pos hat har)
      have h_ad_le : ad ≤ at_ := Nat.le_of_mul_le_mul_left hm hpos
      have had_eq : ad = at_ := by omega
      have hv : ad * (at_ * (at_ * br + bt) + bt) + bd <
          at_ * (at_ * (at_ * br + bt) + bt) + bt := hstr.2.1
      rw [had_eq] at hv
      omega

/-- Encode `u < 2^L` into an `L`-bit MSB-first binary list over `{.f, .t}` (`evalFrom = 2^L*x + u`). -/
def natToBinBits : Nat → Nat → List Sym
  | 0, _ => []
  | L + 1, u => natToBinBits L (u / 2) ++ [if u % 2 = 0 then .f else .t]

theorem natToBinBits_length (L u : Nat) : (natToBinBits L u).length = L := by
  induction L generalizing u with
  | zero => rfl
  | succ L ih => simp [natToBinBits, ih]

theorem natToBinBits_is_bin (L u : Nat) :
    ∀ σ ∈ natToBinBits L u, σ = .f ∨ σ = .t := by
  induction L generalizing u with
  | zero => intro σ h; cases h
  | succ L ih =>
    intro σ h
    simp only [natToBinBits, List.mem_append, List.mem_singleton] at h
    rcases h with h1 | rfl
    · exact ih (u / 2) σ h1
    · split <;> simp

theorem evalFrom_natToBinBits (L u x : Nat) (hu : u < 2 ^ L) :
    evalFrom (natToBinBits L u) x = 2 ^ L * x + u := by
  induction L generalizing u with
  | zero =>
    have hu0 : u = 0 := by simp at hu; omega
    subst hu0
    simp [natToBinBits, evalFrom]
  | succ L ih =>
    have hu' : u / 2 < 2 ^ L := by rw [Nat.pow_succ] at hu; omega
    simp only [natToBinBits, evalFrom_append, ih (u / 2) hu']
    have hpow_mul : 2 * (2 ^ L * x) = 2 ^ (L + 1) * x := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ L)]
    by_cases hpar : u % 2 = 0
    · simp only [hpar, ↓reduceIte, evalFrom, List.foldl_cons, List.foldl_nil, evalSym]
      omega
    · simp only [hpar, ↓reduceIte, evalFrom, List.foldl_cons, List.foldl_nil, evalSym]
      omega

private theorem evalFrom_replicate_t (K : Nat) :
    evalFrom (List.replicate K .t) 1 = 2 ^ (K + 1) - 1 := by
  induction K with
  | zero => decide
  | succ K ih =>
    have hrep : List.replicate (K + 1) Sym.t = List.replicate K Sym.t ++ [Sym.t] :=
      replicate_succ_eq_append K Sym.t
    rw [hrep, evalFrom_append, ih]
    simp only [evalFrom, List.foldl_cons, List.foldl_nil, evalSym]
    have hpow : 1 ≤ 2 ^ (K + 1) := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

/-- Value of the finite two's-complement prefix `[.lmark] ++ .t^K ++ natToBinBits L (2^L - |x₀|) ++ [.rmark]`:
    equals `2^(K + 1 + L) + x₀` in `Int`. -/
theorem val_negPrefix {x0 : Int} {K L : Nat} (hx0 : x0 < 0) (hL : Int.toNat (-x0) < 2 ^ L) :
    let u := 2 ^ L - Int.toNat (-x0)
    let s := [.lmark] ++ List.replicate K .t ++ natToBinBits L u ++ [.rmark]
    Canonical s ∧
    ((Val s : Nat) : Int) = ((2 ^ (K + 1 + L) : Nat) : Int) + x0 := by
  intro u s
  have hc : Canonical s := by
    refine ⟨List.replicate K .t ++ natToBinBits L u, fun σ hσ => ?_, ?_⟩
    · simp only [List.mem_append] at hσ
      rcases hσ with h1 | h2
      · have : σ = .t := List.eq_of_mem_replicate h1
        subst this; exact ⟨by decide, by decide⟩
      · rcases natToBinBits_is_bin L u σ h2 with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · simp [s, List.append_assoc]
  have hu_lt : u < 2 ^ L := by dsimp [u]; omega
  have hv : Val s = 2 ^ L * (2 ^ (K + 1) - 1) + u := by
    dsimp [s, Val]
    have hpre : evalFrom ([.lmark] ++ List.replicate K .t) 1 = 2 ^ (K + 1) - 1 := by
      simp only [evalFrom, List.foldl_cons, evalSym]
      exact evalFrom_replicate_t K
    have hs_eq : (Sym.lmark :: (List.replicate K Sym.t ++ natToBinBits L u ++ [Sym.rmark])) =
        ([Sym.lmark] ++ List.replicate K Sym.t) ++ natToBinBits L u ++ [Sym.rmark] := by
      simp [List.append_assoc]
    rw [hs_eq, evalFrom_append, evalFrom_append, hpre, evalFrom_natToBinBits L u (2 ^ (K + 1) - 1) hu_lt]
    rfl
  refine ⟨hc, ?_⟩
  rw [hv]
  have hpow_mul : 2 ^ L * 2 ^ (K + 1) = 2 ^ (K + 1 + L) := by
    rw [← Nat.pow_add, Nat.add_comm]
  have hdist : 2 ^ L * (2 ^ (K + 1) - 1) = 2 ^ (K + 1 + L) - 2 ^ L := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, hpow_mul]
  rw [hdist]
  have hle : 2 ^ L ≤ 2 ^ (K + 1 + L) := Nat.pow_le_pow_right (by decide) (by omega)
  dsimp [u]
  omega

/-- Exact compressed Collatz dynamics on `2^N * q + z` (`k ≤ N`):
    `iterT k n = 2^(N - k) * (3^S * q) + iterTInt k z`. -/
theorem iterT_negPrefix {N k q n : Nat} {z : Int} (hk : k ≤ N)
    (hn : (n : Int) = ((2 ^ N * q : Nat) : Int) + z) :
    ((iterT k n : Nat) : Int) = ((2 ^ (N - k) * (3 ^ oddCountInt k z * q) : Nat) : Int) + iterTInt k z := by
  induction k generalizing n with
  | zero =>
    simpa [iterT, iterTInt, oddCountInt] using hn
  | succ k ih =>
    have hkn : k ≤ N := by omega
    have hprev := ih hkn hn
    have hNk : 1 ≤ N - k := by omega
    have hN_eq : N - k = (N - (k + 1)) + 1 := by omega
    have hpow : 2 ^ (N - k) = 2 * 2 ^ (N - (k + 1)) := by
      rw [hN_eq, Nat.pow_succ, Nat.mul_comm]
    rw [iterT_succ_right, iterTInt_succ_right]
    have hstep_n := step_identity (iterT k n)
    have hstep_z := tInt_step_identity (iterTInt k z)
    have hpar_eq : iterT k n % 2 = intParity (iterTInt k z) := by
      have h2m : 2 ∣ 2 ^ (N - k) * (3 ^ oddCountInt k z * q) := by
        rw [hpow, Nat.mul_assoc]; exact Nat.dvd_mul_right 2 _
      rcases h2m with ⟨t, ht⟩
      rw [ht] at hprev
      have ht_int : ((2 * t : Nat) : Int) = 2 * (t : Int) := by omega
      rw [ht_int] at hprev
      unfold intParity
      by_cases hp : iterTInt k z % 2 = 0
      · simp only [hp, ↓reduceIte]; omega
      · simp only [hp, ↓reduceIte]; omega
    have hid_int : 2 * ((T (iterT k n) : Nat) : Int) =
        ((3 ^ intParity (iterTInt k z) : Nat) : Int) * ((iterT k n : Nat) : Int) +
        ((intParity (iterTInt k z) : Nat) : Int) := by
      rw [← hpar_eq]
      have h1 : ((2 * T (iterT k n) : Nat) : Int) =
          ((3 ^ (iterT k n % 2) * iterT k n + iterT k n % 2 : Nat) : Int) := by
        rw [hstep_n]
      rw [Int.ofNat_add, Int.ofNat_mul] at h1
      omega
    rw [hprev, Int.mul_add] at hid_int
    have hrhs_z : ((3 ^ intParity (iterTInt k z) : Nat) : Int) * iterTInt k z +
        ((intParity (iterTInt k z) : Nat) : Int) = 2 * TInt (iterTInt k z) := hstep_z.symm
    have hlhs_pow : ((3 ^ intParity (iterTInt k z) : Nat) : Int) *
        ((2 ^ (N - k) * (3 ^ oddCountInt k z * q) : Nat) : Int) =
        2 * ((2 ^ (N - (k + 1)) * (3 ^ oddCountInt (k + 1) z * q) : Nat) : Int) := by
      have hnat_eq : 3 ^ intParity (iterTInt k z) * (2 ^ (N - k) * (3 ^ oddCountInt k z * q)) =
          2 * (2 ^ (N - (k + 1)) * (3 ^ oddCountInt (k + 1) z * q)) := by
        have hodd : oddCountInt (k + 1) z = intParity (iterTInt k z) + oddCountInt k z := by
          change oddCountInt k z + intParity (iterTInt k z) = _; omega
        rw [hpow, hodd, Nat.pow_add]
        ac_rfl
      rw [← Int.ofNat_mul, hnat_eq, Int.ofNat_mul]
      rfl
    rw [Int.add_assoc, hrhs_z, hlhs_pow, ← Int.mul_add] at hid_int
    omega

/-- **Consequence 3d (`no_shift_inv_nat_cert_of_neg_cycle`)**:
    For ANY `TInt` negative-integer cycle `x₀ < 0` (`p ≥ 1`, `iterTInt p x₀ = x₀`), the
    finite two's-complement prefix `s₀ = [.lmark] ++ .t^p ++ natToBinBits L (2^L - |x₀|) ++ [.rmark]`
    executes `p` `T_rules`-rounds to a canonical string `s_p` with strictly larger `Val` (`Val s₀ < Val s_p`).
    Consequently, no `NatRuleCert` certifying `RelSN R1 R2` (`R1 ++ R2 ⊆ T_rules`, using at least
    one `R1`-step in `s₀ →+ s_p`) can have `head!` non-decreasing from `s₀` to `s_p`. -/
theorem no_shift_inv_nat_cert_of_neg_cycle (cert : NatRuleCert Sym) (R1 R2 : SRS Sym)
    (hchk : checkNatRel cert allSyms R1 R2 = true)
    {x0 : Int} {p L : Nat} (hx0 : x0 < 0) (hp : 0 < p) (hcyc : iterTInt p x0 = x0)
    (hL : Int.toNat (-x0) < 2 ^ L) :
    let u := 2 ^ L - Int.toNat (-x0)
    let s0 := [.lmark] ++ List.replicate p .t ++ natToBinBits L u ++ [.rmark]
    ∃ sp : List Sym, StepsPlus T_rules s0 sp ∧ Canonical sp ∧ Val s0 < Val sp ∧
      ∀ a b : List Sym,
        RelPath R1 R2 s0 a → Step R1 a b → RelPath R1 R2 b sp →
        checkNatRuleWeak cert { lhs := sp, rhs := s0 } = false := by
  intro u s0
  obtain ⟨hc0, hv0⟩ := val_negPrefix (K := p) hx0 hL
  change Canonical s0 at hc0
  change ((Val s0 : Nat) : Int) = ((2 ^ (p + 1 + L) : Nat) : Int) + x0 at hv0
  have hn0 : ((Val s0 : Nat) : Int) = ((2 ^ (p + 1 + L) * 1 : Nat) : Int) + x0 := by
    simpa [Nat.mul_one] using hv0
  have hTp := iterT_negPrefix (N := p + 1 + L) (k := p) (q := 1) (by omega) hn0
  rw [hcyc] at hTp
  have hsub : (p + 1 + L) - p = 1 + L := by omega
  rw [hsub, Nat.mul_one] at hTp
  have hpow_gt := neg_cycle_pow3_gt_pow2 hx0 hp hcyc
  have hval_lt : Val s0 < iterT p (Val s0) := by
    have hpow_mul : 2 ^ (1 + L) * 2 ^ p = 2 ^ (p + 1 + L) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hmul_lt : 2 ^ (1 + L) * 2 ^ p < 2 ^ (1 + L) * 3 ^ oddCountInt p x0 :=
      Nat.mul_lt_mul_of_pos_left hpow_gt (Nat.pow_pos (by decide))
    rw [hpow_mul] at hmul_lt
    omega
  have hsim : ∀ k : Nat, k ≤ p →
      ∃ sk : List Sym, Steps T_rules s0 sk ∧ Canonical sk ∧ Val sk = iterT k (Val s0) := by
    intro k hk
    induction k with
    | zero => exact ⟨s0, Steps.refl s0, hc0, rfl⟩
    | succ k ih =>
      obtain ⟨sk, hsteps, hck, hvk⟩ := ih (by omega)
      have hgt1 : 1 < Val sk := by
        rw [hvk]
        by_cases hgt : 1 < iterT k (Val s0)
        · exact hgt
        · exfalso
          have hpos_sk := val_canonical_pos hck
          have h1 : iterT k (Val s0) = 1 := by omega
          have hp_k : iterT p (Val s0) = iterT (p - k) 1 := by
            have hpk : p = k + (p - k) := by omega
            have hadd : ∀ a b n, iterT (a + b) n = iterT b (iterT a n) := by
              intro a
              induction a with
              | zero => intro b n; simp [iterT]
              | succ a iha => intro b n; rw [Nat.succ_add, iterT, iterT, iha]
            have hp_split : iterT p (Val s0) = iterT (k + (p - k)) (Val s0) := congrArg (fun m => iterT m (Val s0)) hpk
            rw [hp_split, hadd, h1]
          have h12 : ∀ m : Nat, iterT m 1 ≤ 2 := by
            intro m
            induction m with
            | zero => decide
            | succ m ihm =>
              rw [iterT_succ_right]
              have hposm : 1 ≤ iterT m 1 := iterT_pos m (by decide)
              have : iterT m 1 = 1 ∨ iterT m 1 = 2 := by omega
              rcases this with h | h <;> rw [h] <;> decide
          have hle2 : iterT p (Val s0) ≤ 2 := by rw [hp_k]; exact h12 (p - k)
          have hpow4 : 4 * 2 ^ L ≤ 2 ^ (p + 1 + L) := by
            have h1' : p + 1 + L = (p - 1) + (2 + L) := by omega
            rw [h1', Nat.pow_add]
            have hp1 : 1 ≤ 2 ^ (p - 1) := Nat.pow_pos (by decide)
            have h2L' : 2 ^ (2 + L) = 4 * 2 ^ L := by
              rw [Nat.pow_add]
            rw [h2L']
            exact Nat.le_mul_of_pos_left (4 * 2 ^ L) hp1
          have hs0_gt2 : 2 < Val s0 := by omega
          omega
      obtain ⟨sk1, hplus, hck1, hvk1⟩ := exists_step_of_gt_one hck hgt1
      exact ⟨sk1, Steps.trans hsteps hplus.toSteps, hck1, by rw [hvk1, hvk, iterT_succ_right]⟩
  obtain ⟨sp, hsteps, hcp, hvp⟩ := hsim p (Nat.le_refl p)
  have hplus : StepsPlus T_rules s0 sp := by
    have hne : s0 ≠ sp := fun heq => by
      have hv := congrArg Val heq
      omega
    cases hsteps with
    | refl => exact False.elim (hne rfl)
    | tail h1 hs => exact Steps.tail_to_stepsPlus h1 hs
  refine ⟨sp, hplus, hcp, by rw [hvp]; exact hval_lt, ?_⟩
  intro a b h1 hmid h2
  cases hback : checkNatRuleWeak cert { lhs := sp, rhs := s0 }
  · rfl
  · exfalso
    let r_back : Rule Sym := { lhs := sp, rhs := s0 }
    have hchk' : checkNatRel cert allSyms R1 (r_back :: R2) = true := by
      unfold checkNatRel at hchk ⊢
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons] at hchk ⊢
      refine ⟨⟨hchk.1.1, hchk.1.2⟩, fun r hr => ?_⟩
      rcases hr with rfl | hr2
      · exact hback
      · exact hchk.2 r hr2
    have hrel : RelSN R1 (r_back :: R2) :=
      natural_matrix_rel_sound cert allSyms R1 (r_back :: R2) allSyms_complete hchk'
    have hback_step : Step (r_back :: R2) sp s0 := by
      simpa using Step.mk ([] : List Sym) ([] : List Sym) r_back (by simp)
    have hsub : ∀ r ∈ R2, r ∈ r_back :: R2 := fun _ h => List.mem_cons_of_mem _ h
    exact not_relSN_of_relPath_loop
      (relPath_lift_R2 hsub h1) hmid
      (RelPath.tail2 (relPath_lift_R2 hsub h2) hback_step) hrel

/-! ## Section 5: Unified `No-Go #9` (`O1.3`) + `No-Go #10` (`O2.2`) Synthesis -/

/-- Canonical embedding of `ℤ` into `ℚ ∩ ℤ_(2)` (`OddDenRat`). -/
def intToOddDenRat (z : Int) : OddDenRat := ⟨z, 1, rfl⟩

theorem tq2_intToOddDenRat (z : Int) :
    TQ2 (intToOddDenRat z) = intToOddDenRat (TInt z) := by
  unfold TQ2 TInt intToOddDenRat
  split <;> rfl

theorem iterTQ2_intToOddDenRat (k : Nat) (z : Int) :
    iterTQ2 k (intToOddDenRat z) = intToOddDenRat (iterTInt k z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => simpa [iterTQ2, iterTInt, tq2_intToOddDenRat] using ih (TInt z)

theorem q2Residue_intToOddDenRat {m : Nat} (hm : 0 < m) (z : Int) :
    q2Residue m (intToOddDenRat z) = intModNat z m := by
  have hgcd : Nat.gcd (intToOddDenRat z).q m = 1 := Nat.gcd_one_left m
  have hr : intModNat z m < m := intModNat_lt z hm
  refine ((q2ModEq_iff_q2Residue hm hgcd hr).mp ?_)
  unfold q2ModEq intToOddDenRat
  have hz : (intModNat z m : Int) = z % (m : Int) := intModNat_ofNat_eq z hm
  change (z - (intModNat z m : Int) * (1 : Int)) % (m : Int) = 0
  rw [Int.mul_one, hz, Int.sub_emod, Int.emod_emod, Int.sub_self, Int.zero_emod]

/-- Any periodic `TInt` orbit avoiding `avoid` mod `2 * M` yields an explicit
    `HasCycleAvoid M avoid` cycle list. -/
theorem tInt_neg_cycle_to_HasCycleAvoid (M : Nat) (hM : 0 < M) (avoid : Nat → Bool)
    {x0 : Int} {p : Nat} (_hx0 : x0 < 0) (hp : 0 < p) (hcyc : iterTInt p x0 = x0)
    (hav : ∀ i : Nat, i < p → avoid (intModNat (iterTInt i x0) (2 * M)) = false) :
    HasCycleAvoid M avoid := by
  have h2M : 0 < 2 * M := by omega
  let c : List Nat := (List.range p).map (fun i => intModNat (iterTInt i x0) (2 * M))
  have hlen : c.length = p := by simp [c]
  have hc_pos : 0 < c.length := by rw [hlen]; exact hp
  refine ⟨c, hc_pos, ?_, ?_⟩
  · intro r hr
    simp only [c, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    exact ⟨intModNat_lt _ h2M, hav i hi⟩
  · intro i hi
    have hip : i < p := by rw [← hlen]; exact hi
    have hnxt_p : (i + 1) % c.length < p := by
      rw [hlen]; exact Nat.mod_lt (i + 1) hp
    have hci : c[i]'hi = intModNat (iterTInt i x0) (2 * M) := by
      simp [c, List.getElem_map, List.getElem_range]
    have hcnxt : c[(i + 1) % c.length]'(Nat.mod_lt _ hc_pos) =
        intModNat (iterTInt ((i + 1) % p) x0) (2 * M) := by
      simp [c, hlen, List.getElem_map, List.getElem_range]
    rw [hci, hcnxt, ← iterTInt_mod_period hp hcyc (i + 1), iterTInt_succ_right]
    exact mem_tModSuccs_TInt hM (iterTInt i x0)

/-- Any `TInt` negative-integer cycle avoiding `avoid` mod `2 * M` directly refutes
    `VT_Q2 M avoid` for ALL `M > 0` (witnessed by `intToOddDenRat x0`). -/
theorem not_vt_q2_of_neg_cycle (M : Nat) (hM : 0 < M) (avoid : Nat → Bool)
    {x0 : Int} {p : Nat} (_hx0 : x0 < 0) (hp : 0 < p) (hcyc : iterTInt p x0 = x0)
    (hav : ∀ i : Nat, i < p → avoid (intModNat (iterTInt i x0) (2 * M)) = false) :
    ¬ VT_Q2 M avoid := by
  intro hvt
  have h2M : 0 < 2 * M := by omega
  obtain ⟨k, hk⟩ := hvt (intToOddDenRat x0)
  rw [iterTQ2_intToOddDenRat, q2Residue_intToOddDenRat h2M, iterTInt_mod_period hp hcyc k] at hk
  have hf := hav (k % p) (Nat.mod_lt k hp)
  rw [hk] at hf
  cases hf

/-- **Unified `No-Go #9` (`O2.2` negative-integer side)**:
    Every `TInt` negative-integer cycle avoiding `avoid` mod `2 * M` (`M > 0`, `M % 2 = 0`)
    simultaneously refutes `VT_Int`, `VT_Q2`, `ValidStrictModRank`, `checkNo3Mod4Rank`, and
    every `SemanticModDAGCert M avoid` containing the cycle residue `intModNat x0 (2 * M)`. -/
theorem nogo9_of_neg_cycle (M : Nat) (hM : 0 < M) (hMeven : M % 2 = 0)
    (avoid : Nat → Bool) {x0 : Int} {p : Nat}
    (hx0 : x0 < 0) (hp : 0 < p) (hcyc : iterTInt p x0 = x0)
    (hav : ∀ i : Nat, i < p → avoid (intModNat (iterTInt i x0) (2 * M)) = false) :
    HasCycleAvoid M avoid ∧
    ¬ VT_Int M avoid ∧
    ¬ VT_Q2 M avoid ∧
    (∀ rank : Nat → Nat, ¬ ValidStrictModRank M avoid rank ∧ checkNo3Mod4Rank M avoid rank = false) ∧
    (∀ cert : SemanticModDAGCert M avoid, ∀ q ∈ cert.states,
      cert.proj q = intModNat x0 (2 * M) → False) := by
  have hhas := tInt_neg_cycle_to_HasCycleAvoid M hM avoid hx0 hp hcyc hav
  have hvt_int := not_vt_int_of_neg_cycle M hM avoid hx0 hp hcyc hav
  have hvt_q2 := not_vt_q2_of_neg_cycle M hM avoid hx0 hp hcyc hav
  have hdag := nogo9_rank_dag_impossibility M avoid hhas
  refine ⟨hhas, hvt_int, hvt_q2, fun rank => ⟨(hdag.1 rank).1,
    no_checkNo3Mod4Rank_of_neg_cycle M hM hMeven avoid rank hx0 hp hcyc hav⟩,
    fun cert q hq hproj => ?_⟩
  have h2M : 0 < 2 * M := by omega
  let c : List Nat := (List.range p).map (fun i => intModNat (iterTInt i x0) (2 * M))
  have hlen : c.length = p := by simp [c]
  have hc_pos : 0 < c.length := by rw [hlen]; exact hp
  have hc_mem : ∀ r ∈ c, r < 2 * M ∧ avoid r = false := by
    intro r hr
    simp only [c, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    exact ⟨intModNat_lt _ h2M, hav i hi⟩
  have hc_step : ∀ i (hi : i < c.length),
      c[(i + 1) % c.length]'(Nat.mod_lt _ hc_pos) ∈ tModSuccs M (c[i]'hi) := by
    intro i hi
    have hip : i < p := by rw [← hlen]; exact hi
    have hnxt_p : (i + 1) % c.length < p := by rw [hlen]; exact Nat.mod_lt (i + 1) hp
    have hci : c[i]'hi = intModNat (iterTInt i x0) (2 * M) := by
      simp [c, List.getElem_map, List.getElem_range]
    have hcnxt : c[(i + 1) % c.length]'(Nat.mod_lt _ hc_pos) =
        intModNat (iterTInt ((i + 1) % p) x0) (2 * M) := by
      simp [c, hlen, List.getElem_map, List.getElem_range]
    rw [hci, hcnxt, ← iterTInt_mod_period hp hcyc (i + 1), iterTInt_succ_right]
    exact mem_tModSuccs_TInt hM (iterTInt i x0)
  have hc0 : c[0]'hc_pos = cert.proj q := by
    rw [hproj]
    simp [c, List.getElem_map, List.getElem_range, iterTInt]
  have hX0 : avoid (cert.proj q) = false := by
    rw [hproj]
    simpa [iterTInt] using hav 0 hp
  exact hdag.2 cert q hq hX0 ⟨c, hc_pos, hc_mem, hc_step, hc0⟩

/-- **Unified `No-Go #9` (`O1.3` Integrality Separation)**:
    Demonstrates the exact separation between:
    1. `X_stage13_M8` (`Stage 13` `M = 8`): `checkNo3Mod4Rank` succeeds on `ℕ⁺` via Archimedean
       `T^2 n < n` descent, yet `1/5 ∈ ℚ ∩ ℤ_(2)` (`oneFifth`) yields `HasCycleAvoid 8 X_stage13_M8`,
       refuting `VT_Q2`, `ValidStrictModRank`, and `SemanticModDAGCert`.
    2. `X_todd8_no1_7` (`TOdd8_no1_7`): `1/5` similarly blocks `VT_Q2`, `ValidStrictModRank`,
       and `SemanticModDAGCert` at `13`, even though `TOdd8_no1_7` eliminates `-1` (`7 mod 8`)
       and `-7` (`1 mod 8`).
    3. `ℤ_(6)` rigidity (`M = 2^a * 3^b`): extending the modulus by powers of `3` produces
       spurious all-even `tModSuccs`-cycles (`mod3_rigidity_counterexample`,
       `pow2_pow3_cycle_realization_dichotomy`) without resolving `1/5`.
    4. Negative-integer cycles (`-1` and `{-5, -7, -10}`): block `avoid1Mod8`, `avoid5Mod8`,
       `avoid7Mod8`, `avoid57Mod8`, and `avoid0Mod8` across BOTH `ℕ⁺`-modular (`checkNo3Mod4Rank`)
       and `ℚ ∩ ℤ_(2)` / `SemanticModDAGCert` / `StreamSN` frameworks. -/
theorem nogo9_o1_3_integrality_separation :
    -- (1) Stage 13 M=8: checkNo3Mod4Rank passes, yet 1/5 blocks VT_Q2 / ValidStrictModRank
    (checkNo3Mod4Rank 8 X_stage13_M8 rank_stage13_M8 = true ∧
      HasCycleAvoid 8 X_stage13_M8 ∧
      ¬ VT_Q2 8 X_stage13_M8 ∧
      (∀ rank : Nat → Nat, ¬ ValidStrictModRank 8 X_stage13_M8 rank)) ∧
    -- (2) TOdd8_no1_7: 1/5 blocks VT_Q2 / ValidStrictModRank / SemanticModDAGCert
    (HasCycleAvoid 8 X_todd8_no1_7 ∧
      ¬ VT_Q2 8 X_todd8_no1_7 ∧
      (∀ rank : Nat → Nat, ¬ ValidStrictModRank 8 X_todd8_no1_7 rank) ∧
      (∀ cert : SemanticModDAGCert 8 X_todd8_no1_7, ∀ q ∈ cert.states, cert.proj q = 13 → False)) ∧
    -- (3) Z_(6) rigidity at M=3 and M=12
    ((4 ∈ tModSuccs 3 2 ∧ 2 ∈ tModSuccs 3 4 ∧ 2 < 6 ∧ 4 < 6) ∧
      (16 ∈ tModSuccs 12 8 ∧ 8 ∈ tModSuccs 12 16 ∧ 8 < 24 ∧ 16 < 24) ∧
      (∀ x : OddDenRat, Nat.gcd x.q 3 = 1 → ∀ k : Nat, 0 < k →
        iterTQ2 k x = x → (∀ i, i < k → q2Even (iterTQ2 i x) = true) →
        ¬ q2ModEq 6 x 2 ∧ ¬ q2ModEq 24 x 8)) ∧
    -- (4) Negative-integer -1 (7 mod 8) & {-5,-7,-10} ({3,1,6} mod 8) block all 5 open targets
    ((HasCycleAvoid 4 avoid1Mod8 ∧ ¬ VT_Int 4 avoid1Mod8 ∧ ¬ VT_Q2 4 avoid1Mod8 ∧
        ∀ rank, checkNo3Mod4Rank 4 avoid1Mod8 rank = false) ∧
     (HasCycleAvoid 4 avoid57Mod8 ∧ ¬ VT_Int 4 avoid57Mod8 ∧ ¬ VT_Q2 4 avoid57Mod8 ∧
        ∀ rank, checkNo3Mod4Rank 4 avoid57Mod8 rank = false) ∧
     (HasCycleAvoid 4 avoid0Mod8 ∧ ¬ VT_Int 4 avoid0Mod8 ∧ ¬ VT_Q2 4 avoid0Mod8 ∧
        ∀ rank, checkNo3Mod4Rank 4 avoid0Mod8 rank = false)) := by
  have h1 := one_fifth_avoids_stage13_M8
  have h2 := one_fifth_avoids_todd8_no1_7
  have h_av1 : ∀ i : Nat, i < 1 → avoid1Mod8 (intModNat (iterTInt i (-1)) 8) = false := by
    intro i hi; rcases (by omega : i = 0) with rfl; decide
  have h_av57 : ∀ i : Nat, i < 3 → avoid57Mod8 (intModNat (iterTInt i (-5)) 8) = false := by
    intro i hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  have h_av0 : ∀ i : Nat, i < 1 → avoid0Mod8 (intModNat (iterTInt i (-1)) 8) = false := by
    intro i hi; rcases (by omega : i = 0) with rfl; decide
  have n1 := nogo9_of_neg_cycle 4 (by decide) (by decide) avoid1Mod8
    neg1_cycle.1 neg1_cycle.2.1 neg1_cycle.2.2 h_av1
  have n57 := nogo9_of_neg_cycle 4 (by decide) (by decide) avoid57Mod8
    neg5_cycle.1 neg5_cycle.2.1 neg5_cycle.2.2 h_av57
  have n0 := nogo9_of_neg_cycle 4 (by decide) (by decide) avoid0Mod8
    neg1_cycle.1 neg1_cycle.2.1 neg1_cycle.2.2 h_av0
  refine ⟨⟨h1.2.2.1, hasCycleAvoid_stage13_M8, h1.2.1, h1.2.2.2⟩,
    ⟨hasCycleAvoid_todd8_no1_7, h2.2.1, h2.2.2.1, h2.2.2.2⟩,
    mod3_rigidity_counterexample,
    ⟨⟨n1.1, n1.2.1, n1.2.2.1, fun rk => (n1.2.2.2.1 rk).2⟩,
     ⟨n57.1, n57.2.1, n57.2.2.1, fun rk => (n57.2.2.2.1 rk).2⟩,
     ⟨n0.1, n0.2.1, n0.2.2.1, fun rk => (n0.2.2.2.1 rk).2⟩⟩⟩

/-- **Unified `No-Go #10` Open-Targets Synthesis (`Stage14LeftFiniteness` + `Stage14Obstructions`)**:
    Combines left-infinite non-termination (`LeftInfSN`), `B_rules`-weak shift-invariant matrix
    impossibility across all dimensions (`NatRuleCert`, `ArcticRuleCert`, `BWeakShiftInvariantCert`,
    1D `NatRuleCert`s), labelled periodic stream non-termination (`StreamSN`), and `TMinus_SRS`
    for `T_rules`, `TOdd8_no1_rules`, `TOdd8_no1_7_rules`, `TOdd8_no5_rules`, `S_without_0_rules`,
    `S_without_1_rules`, and `CEven8_no0_rules`. -/
theorem nogo10_open_targets_synthesis :
    -- (1) T_rules: blocked by BOTH -1 (O2.2) and 1/5 (O1.3)
    ((LeftInfInfinitelyManyDTAt (srsDiff T_rules B_rules) negOnePeriodic.toConfig ∧
      LeftInfInfinitelyManyDTAt (srsDiff T_rules B_rules) oneFifthPeriodic.toConfig ∧
      ¬ LeftInfSN T_rules) ∧
     (∀ cert : NatRuleCert Sym, ∀ R1 R2 : SRS Sym,
        BWeakShiftInvariantCert cert R1 R2 oneFifthPeriodic.block →
        (∀ r ∈ dtPart (srsDiff T_rules B_rules), r ∈ R1) →
        (∀ r ∈ srsDiff T_rules B_rules, r ∈ R1 ∨ r ∈ R2) → False) ∧
     (∀ cert : NatRuleCert Sym, ∀ R1 R2 a b,
        checkNatRel cert allSyms R1 R2 = true →
        checkNatRuleWeak cert { lhs := [.lmark, .f], rhs := [.lmark] } = true →
        RelPath R1 R2 [.lmark, .t, .t, .t, .rmark] a →
        Step R1 a b →
        RelPath R1 R2 b [.lmark, .f, .t, .t, .t, .rmark] → False) ∧
     StepsPlus T_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark]) ∧
    -- (2) TOdd8_no1_rules: blocked by -1 (O2.2)
    ((LeftInfInfinitelyManyDTAt (srsDiff TOdd8_no1_rules B_rules) negOnePeriodic.toConfig ∧
      ¬ LeftInfSN TOdd8_no1_rules) ∧
     (∀ cert : NatRuleCert Sym, ∀ R1 R2 : SRS Sym,
        BWeakShiftInvariantCert cert R1 R2 negOnePeriodic.block →
        (∀ r ∈ dtPart (srsDiff TOdd8_no1_rules B_rules), r ∈ R1) →
        (∀ r ∈ srsDiff TOdd8_no1_rules B_rules, r ∈ R1 ∨ r ∈ R2) → False) ∧
     StepsPlus TOdd8_no1_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] ∧
     ¬ StreamSN (labelledComplement (labelledT 4 (by decide)) (dtRulesForResidues 4 (by decide) avoid1Mod8))) ∧
    -- (3) TOdd8_no1_7_rules: blocked by 1/5 (O1.3) even though -1 and -7 are removed
    ((LeftInfInfinitelyManyDTAt (srsDiff TOdd8_no1_7_rules B_rules) oneFifthPeriodic.toConfig ∧
      ¬ LeftInfSN TOdd8_no1_7_rules) ∧
     (∀ cert : NatRuleCert Sym, ∀ R1 R2 : SRS Sym,
        BWeakShiftInvariantCert cert R1 R2 oneFifthPeriodic.block →
        (∀ r ∈ dtPart (srsDiff TOdd8_no1_7_rules B_rules), r ∈ R1) →
        (∀ r ∈ srsDiff TOdd8_no1_7_rules B_rules, r ∈ R1 ∨ r ∈ R2) → False) ∧
     (∀ cert : NatRuleCert Sym, cert.dim = 1 →
        (∀ σ : Sym, (cert.interp σ).1 = [[1]]) →
        (∀ σ : Sym, (cert.interp σ).2.length = 1) →
        checkNatRuleWeak cert { lhs := [.lmark, .d0], rhs := [.lmark, .t] } = true →
        checkNatRuleWeak cert { lhs := [.f, .d2], rhs := [.d1, .f] } = true →
        checkNatRuleWeak cert { lhs := [.f, .d1], rhs := [.d0, .t] } = true →
        checkNatRuleStrict cert { lhs := [.t, .f, .t, .rmark], rhs := [.d2, .f, .f, .rmark] } = true → False)) ∧
    -- (4) Concrete prefix-lifting & labelled-stream blocks on TOdd8_no5, S_without_{0,1}, CEven8_no0, TMinus
    (StepsPlus TOdd8_no5_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] ∧
     StepsPlus S_without_0_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] ∧
     StepsPlus S_without_1_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] ∧
     StepsPlus CEven8_no0_rules [.lmark, .t, .t, .t, .rmark] [.lmark, .f, .t, .t, .t, .rmark] ∧
     ¬ StreamSN (labelledComplement (labelledT 4 (by decide)) (dtRulesForResidues 4 (by decide) avoid57Mod8)) ∧
     ¬ SN (labelledComplement (labelSRS (collatzModAct 4 (by decide)) (finList 4) TMinus_SRS)
       (X_minus 4 (by decide) avoid1Mod8))) := by
  refine ⟨⟨⟨negOne_leftInf_T, oneFifth_leftInf_T, not_leftInfSN_T_negOne⟩,
      fun cert R1 R2 hcert hdt hcov => no_shift_invariant_nat_cert_T cert R1 R2 hcert hdt hcov,
      fun cert R1 R2 a b hchk hsh h1 hm h2 => no_shift_inv_nat_cert_of_neg1 cert R1 R2 hchk hsh h1 hm h2,
      neg1_prefix_steps_T⟩,
    ⟨⟨negOne_leftInf_TOdd8_no1, not_leftInfSN_TOdd8_no1⟩,
      fun cert R1 R2 hcert hdt hcov => no_shift_invariant_nat_cert_TOdd8_no1 cert R1 R2 hcert hdt hcov,
      neg1_prefix_steps_TOdd8.1,
      not_sn_labelledT_stream_of_neg1 4 (by decide) avoid1Mod8 (by decide)⟩,
    ⟨⟨oneFifth_leftInf_TOdd8_no1_7, not_leftInfSN_TOdd8_no1_7⟩,
      fun cert R1 R2 hcert hdt hcov => no_shift_invariant_nat_cert_TOdd8_no1_7 cert R1 R2 hcert hdt hcov,
      fun cert hdim hmat hvec hB0 hA2 hA1 hDT =>
        no_additive_1d_bweak_cert_TOdd8_no1_7 cert hdim hmat hvec hB0 hA2 hA1 hDT⟩,
    ⟨neg1_prefix_steps_TOdd8.2, neg1_prefix_steps_S.1, neg1_prefix_steps_S.2,
      neg1_prefix_steps_CEven8,
      not_sn_labelledT_stream_of_neg5 4 (by decide) avoid57Mod8 (by decide) (by decide) (by decide),
      not_sn_TMinus_lab_diff_of_neg5 4 (by decide) avoid1Mod8 (by decide) (by decide) (by decide)⟩⟩

/-- **Master `O1.3` vs `O2.2` Obstruction Theorem (`No-Go #9 + No-Go #10`)**:
    Packages the complete dual obstruction across all 3 frameworks:
    - **Modular / Semantic Side (`No-Go #9`)**: without Archimedean `ℕ⁺` integrality (`O1.3`),
      both `1/5` (`X_stage13_M8`, `X_todd8_no1_7`) and negative-integer cycles (`-1`, `{-5,-7,-10}`)
      block `VT_Q2`, `ValidStrictModRank`, and `SemanticModDAGCert`; `ℤ_(6)` rigidity (`M = 2^a 3^b`)
      does not cure `O1.3`.
    - **SRS / Termination Side (`No-Go #10`)**: without strict `B_rules` (or `◁`/`▷` boundary
      control), `LeftInfSN`, `StreamSN`, and shift-invariant finite matrix certificates fail on
      `T_rules`, `TOdd8_no1_rules`, `TOdd8_no1_7_rules`, and all `-1`/`-5`-reachable targets,
      matching the exact boundary where `CollatzResearch` proves `sn_T_minus_B` (strict `B_rules`)
      and `Stage13` `checkNo3Mod4Rank` (Archimedean `ℕ⁺` descent). -/
theorem o1_3_o2_2_unified_obstruction_theorem :
    -- No-Go #9 summary
    ((checkNo3Mod4Rank 8 X_stage13_M8 rank_stage13_M8 = true ∧ ¬ VT_Q2 8 X_stage13_M8) ∧
     (¬ VT_Q2 8 X_todd8_no1_7 ∧ ∀ rank, ¬ ValidStrictModRank 8 X_todd8_no1_7 rank) ∧
     (¬ VT_Q2 4 avoid1Mod8 ∧ ∀ rank, checkNo3Mod4Rank 4 avoid1Mod8 rank = false) ∧
     (¬ VT_Q2 4 avoid57Mod8 ∧ ∀ rank, checkNo3Mod4Rank 4 avoid57Mod8 rank = false)) ∧
    -- No-Go #10 summary
    ((¬ LeftInfSN T_rules ∧ ¬ LeftInfSN TOdd8_no1_rules ∧ ¬ LeftInfSN TOdd8_no1_7_rules) ∧
     (∀ cert : ArcticRuleCert Sym, ∀ R1 R2 a b,
        checkArcticRel cert allSyms R1 R2 = true →
        checkArcticRuleWeak cert { lhs := [.lmark, .f], rhs := [.lmark] } = true →
        RelPath R1 R2 [.lmark, .t, .t, .t, .rmark] a →
        Step R1 a b →
        RelPath R1 R2 b [.lmark, .f, .t, .t, .t, .rmark] → False) ∧
     (∀ cert : NatRuleCert Sym, natExtendedMonotone cert allSyms = true → cert.dim = 1 →
        checkNatRuleWeak cert { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } = true →
        checkNatRuleStrict cert { lhs := [.t, .rmark], rhs := [.d2, .rmark] } = false ∧
        checkNatRuleStrict cert { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] } = false)) ∧
    -- Positive contrast from CollatzSRS: removing B_rules restores SN
    SN (T_rules.filter (fun r => !decide (r ∈ B_rules))) := by
  have n9 := nogo9_o1_3_integrality_separation
  have n10 := nogo10_open_targets_synthesis
  refine ⟨⟨⟨n9.1.1, n9.1.2.2.1⟩, ⟨n9.2.1.2.1, n9.2.1.2.2.1⟩,
      ⟨n9.2.2.2.1.2.2.1, n9.2.2.2.1.2.2.2⟩, ⟨n9.2.2.2.2.1.2.2.1, n9.2.2.2.2.1.2.2.2⟩⟩,
    ⟨⟨n10.1.1.2.2, n10.2.1.1.2, n10.2.2.1.1.2⟩,
      fun cert R1 R2 a b hc hs h1 hm h2 => no_shift_inv_arctic_cert_of_neg1 cert R1 R2 hc hs h1 hm h2,
      fun cert hm hd hb => no_1d_b_weak_nat_cert_of_neg1 cert hm hd hb⟩,
    sn_T_minus_B⟩

end CollatzResearch
