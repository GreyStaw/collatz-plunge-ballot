import CollatzResearch.Core
import CollatzResearch.SRSCore
import CollatzResearch.MatrixInterpretation
import CollatzResearch.CollatzSRS
import CollatzResearch.Stage12Certificates
import CollatzResearch.Stage13Visitation
import CollatzResearch.Stage13HumanProofs

/-!
# Stage 14 — Track A: Rational-Cycle Realization & `No-Go #9` (`Stage14RationalCycles.lean`)

Pure `Init` Lean `v4.14.0` formalization (zero Mathlib, zero `sorry`, zero `admit`, zero custom
`axiom`, zero `native_decide`, zero `Lean.*`) of:
1. **Exact `ℚ ∩ ℤ_(2)` Arithmetic (`OddDenRat`, `TQ2`, `iterTQ2`, `q2Even`, `q2ModEq`, `q2Residue`)**
   and the Terras-type periodic-point closed form `periodicPoint w hw`.
2. **A1 (`rational_cycle_realization_pow2`)**:
   Exact correspondence between `tModSuccs M` on `Fin (2 * M)` and `labelledDT M hM` residue
   pairs `(σ, q)`, and realization of every non-empty directed cycle in `tModSuccs (2 ^ a)` by
   `periodicPoint (cycle.map parity) hw : OddDenRat`.
3. **A2 (`No-Go #9`)**:
   - `vt_q2_iff_no_cycle_pow2`: for `M = 2 ^ a`, `VT_Q2 M X ↔ ¬ HasCycleAvoid M X`.
   - `not_hasCycleAvoid_iff_validStrictModRank` and `vt_q2_iff_validStrictModRank_pow2`:
     `VT_Q2 M X ↔ ∃ rank, ValidStrictModRank M X rank`.
   - Connection to `checkNo3Mod4Rank` (`Stage13HumanProofs.lean`): `one_fifth_avoids_stage13_M8`
     (`1/5` avoids `X_stage13_M8 = {6, 12, 14, 15}` while `checkNo3Mod4Rank 8 ...` holds on `ℕ⁺`)
     and `one_fifth_avoids_todd8_no1_7`, plus `nogo9_rank_dag_impossibility` for mod-`2M` strict
     ranks and semantic-mod-`2M` DAG certificates without positivity (`ℕ⁺` / `.lmark`).
4. **A3 (`M = 2 ^ a * 3 ^ b`)**:
   - `mod3_rigidity_counterexample`: `[2, 4]` at `M = 3`, `[8, 16]` at `M = 12`, and the general
     all-even nonzero cycle family (`mod3_spurious_even_cycle_exists`) in `tModSuccs (2 ^ a * 3 ^ b)`
     that no `OddDenRat` with `Nat.gcd x.q 3 = 1` can realize (since every all-even periodic
     `OddDenRat` orbit has `x.p = 0`).
   - `rational_cycle_realization_pow2_pow3_of_odd_step`: every cycle in `tModSuccs (2 ^ a * 3 ^ b)`
     with at least one odd residue (`S ≥ 1`) satisfies `Nat.gcd x₀.q (2 * M) = 1` (`x₀ ∈ ℤ_(6)`)
     and is realized mod `2 * M` by `periodicPoint w hw`.
-/

namespace CollatzResearch

/-! ## Section 1: Exact `ℚ ∩ ℤ_(2)` (`OddDenRat`), Residues, and Periodic-Point Formula -/

/-- Exact representation of `x = p / q ∈ ℚ ∩ ℤ_(2)` (`q` odd, `q ≥ 1`). -/
structure OddDenRat where
  p : Int
  q : Nat
  hq : q % 2 = 1
  deriving DecidableEq, Repr

theorem OddDenRat.q_pos (x : OddDenRat) : 0 < x.q := by
  have h := x.hq
  omega

/-- Equality of rational values represented by `OddDenRat`. -/
def OddDenRat.equiv (x y : OddDenRat) : Prop :=
  x.p * (y.q : Int) = y.p * (x.q : Int)

theorem OddDenRat.equiv_refl (x : OddDenRat) : OddDenRat.equiv x x := rfl

theorem OddDenRat.equiv_symm {x y : OddDenRat} (h : OddDenRat.equiv x y) :
    OddDenRat.equiv y x := h.symm

theorem OddDenRat.equiv_trans {x y z : OddDenRat}
    (hxy : OddDenRat.equiv x y) (hyz : OddDenRat.equiv y z) :
    OddDenRat.equiv x z := by
  unfold OddDenRat.equiv at *
  have hy_pos : (y.q : Int) ≠ 0 := by
    have := y.q_pos
    omega
  have h1 : (x.p * (z.q : Int)) * (y.q : Int) = (z.p * (x.q : Int)) * (y.q : Int) := by
    calc (x.p * (z.q : Int)) * (y.q : Int)
        = (x.p * (y.q : Int)) * (z.q : Int) := by ac_rfl
      _ = (y.p * (x.q : Int)) * (z.q : Int) := by rw [hxy]
      _ = (y.p * (z.q : Int)) * (x.q : Int) := by ac_rfl
      _ = (z.p * (y.q : Int)) * (x.q : Int) := by rw [hyz]
      _ = (z.p * (x.q : Int)) * (y.q : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hy_pos h1

/-- Parity predicate on `ℚ ∩ ℤ_(2)`: `true` iff `p` is even (since `q` is odd). -/
def q2Even (x : OddDenRat) : Bool := decide (x.p % 2 = 0)

/-- Exact compressed Collatz map on `ℚ ∩ ℤ_(2)`. -/
def TQ2 (x : OddDenRat) : OddDenRat :=
  if x.p % 2 = 0 then
    ⟨x.p / 2, x.q, x.hq⟩
  else
    ⟨(3 * x.p + (x.q : Int)) / 2, x.q, x.hq⟩

/-- `k`-fold iteration of `TQ2`. -/
def iterTQ2 : Nat → OddDenRat → OddDenRat
  | 0, x => x
  | k + 1, x => iterTQ2 k (TQ2 x)

theorem tq2_den_eq (x : OddDenRat) : (TQ2 x).q = x.q := by
  unfold TQ2
  split <;> rfl

theorem iterTQ2_den_eq (k : Nat) (x : OddDenRat) : (iterTQ2 k x).q = x.q := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simpa [iterTQ2, tq2_den_eq] using ih (TQ2 x)

theorem iterTQ2_succ_right (k : Nat) (x : OddDenRat) :
    iterTQ2 (k + 1) x = TQ2 (iterTQ2 k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simpa [iterTQ2] using ih (TQ2 x)

theorem iterTQ2_add (a b : Nat) (x : OddDenRat) :
    iterTQ2 (a + b) x = iterTQ2 b (iterTQ2 a x) := by
  induction a generalizing x with
  | zero => simp [iterTQ2]
  | succ a ih =>
    rw [Nat.succ_add, iterTQ2, iterTQ2, ih]

theorem iterTQ2_mod_period {k : Nat} (_hk : 0 < k) {x : OddDenRat}
    (hper : iterTQ2 k x = x) (m : Nat) :
    iterTQ2 m x = iterTQ2 (m % k) x := by
  have hmul : ∀ q : Nat, iterTQ2 (q * k) x = x := by
    intro q
    induction q with
    | zero => simp [iterTQ2]
    | succ q ih =>
      rw [Nat.succ_mul, iterTQ2_add, ih, hper]
  have hdiv : m / k * k + m % k = m := by
    simpa [Nat.mul_comm] using Nat.div_add_mod m k
  calc iterTQ2 m x
      = iterTQ2 (m / k * k + m % k) x := by rw [hdiv]
    _ = iterTQ2 (m % k) (iterTQ2 (m / k * k) x) := iterTQ2_add _ _ _
    _ = iterTQ2 (m % k) x := by rw [hmul]

/-- Single-step algebraic identity for `TQ2`:
    `2 * (TQ2 x).p = 3^(parity) * x.p + parity * x.q`. -/
theorem tq2_step_identity (x : OddDenRat) :
    2 * (TQ2 x).p =
      3 ^ (if x.p % 2 = 0 then 0 else 1) * x.p +
      (if x.p % 2 = 0 then 0 else (x.q : Int)) := by
  have hq := x.hq
  unfold TQ2
  by_cases h : x.p % 2 = 0
  · simp [h]
    omega
  · simp [h]
    omega

theorem tq2_step_identity_even {x : OddDenRat} (he : x.p % 2 = 0) :
    2 * (TQ2 x).p = x.p := by
  have h := tq2_step_identity x
  simpa [he] using h

theorem tq2_step_identity_odd {x : OddDenRat} (ho : x.p % 2 ≠ 0) :
    2 * (TQ2 x).p = 3 * x.p + (x.q : Int) := by
  have h := tq2_step_identity x
  simpa [ho] using h

/-- Congruence `x ≡ r (mod m)` for `x : OddDenRat` (`x.p ≡ r * x.q (mod m)`). -/
def q2ModEq (m : Nat) (x : OddDenRat) (r : Nat) : Prop :=
  (x.p - (r : Int) * (x.q : Int)) % (m : Int) = 0

/-- Extended Euclidean Bezout coefficients for `a, b : Nat`. -/
def extGcd (a b : Nat) : Int × Int :=
  match b with
  | 0 => (1, 0)
  | b' + 1 =>
    let res := extGcd (b' + 1) (a % (b' + 1))
    (res.2, res.1 - ((a / (b' + 1) : Nat) : Int) * res.2)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b')

private theorem int_add_emod_self (a m : Int) : (a + m) % m = a % m := by
  rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]

private theorem int_natCast_emod (a b : Nat) : ((a % b : Nat) : Int) = (a : Int) % (b : Int) := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    have hdiv : a = b * (a / b) + a % b := by
      simpa [Nat.mul_comm] using (Nat.div_add_mod a b).symm
    have hlt : (a % b : Int) < (b : Int) := by
      have := Nat.mod_lt a hb_pos; omega
    have hnn : (0 : Int) ≤ (a % b : Int) := by omega
    calc ((a % b : Nat) : Int) = ((a % b : Nat) : Int) % (b : Int) :=
          (Int.emod_eq_of_lt hnn hlt).symm
      _ = ((b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int)) % (b : Int) := by
          rw [Int.add_emod, Int.mul_emod_right, Int.zero_add, Int.emod_emod]
      _ = (a : Int) % (b : Int) := by
          have : (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) = (a : Int) := by omega
          rw [this]

private theorem int_dvd_mul_of_dvd_left {a b : Int} (c : Int) (h : a ∣ b) : a ∣ b * c := by
  rcases h with ⟨k, hk⟩
  exact ⟨k * c, by rw [hk, Int.mul_assoc]⟩

private theorem int_dvd_mul_of_dvd_right {a b : Int} (c : Int) (h : a ∣ b) : a ∣ c * b := by
  rcases h with ⟨k, hk⟩
  exact ⟨c * k, by rw [hk]; ac_rfl⟩

theorem extGcd_bezout : ∀ b a : Nat,
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a
    by_cases hb : b = 0
    · subst hb
      simp [extGcd, Nat.gcd_zero_right]
    · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
      have hmod_lt : a % b < b := Nat.mod_lt a hb_pos
      have ih' := ih (a % b) hmod_lt b
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) :=
        (Nat.gcd_comm a b).trans (Nat.gcd_rec b a |>.trans (Nat.gcd_comm _ _))
      have hdiv : a % b + b * (a / b) = a := Nat.mod_add_div a b
      have hdivZ : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
        omega
      have hex : extGcd a b = ((extGcd b (a % b)).2,
          (extGcd b (a % b)).1 - ((a / b : Nat) : Int) * (extGcd b (a % b)).2) := by
        cases hbc : b with
        | zero => exact False.elim (hb hbc)
        | succ b' => rw [extGcd]
      rw [hex, hgcd]
      dsimp only
      calc (a : Int) * (extGcd b (a % b)).2 +
            (b : Int) * ((extGcd b (a % b)).1 - ((a / b : Nat) : Int) * (extGcd b (a % b)).2)
          = (b : Int) * (extGcd b (a % b)).1 +
              ((a : Int) - (b : Int) * ((a / b : Nat) : Int)) * (extGcd b (a % b)).2 := by
            rw [Int.mul_sub]
            have h1 : (a : Int) * (extGcd b (a % b)).2 +
                ((b : Int) * (extGcd b (a % b)).1 -
                  (b : Int) * (((a / b : Nat) : Int) * (extGcd b (a % b)).2)) =
                (b : Int) * (extGcd b (a % b)).1 +
                  ((a : Int) * (extGcd b (a % b)).2 -
                    ((b : Int) * ((a / b : Nat) : Int)) * (extGcd b (a % b)).2) := by
              have ha1 : (b : Int) * (((a / b : Nat) : Int) * (extGcd b (a % b)).2) =
                  ((b : Int) * ((a / b : Nat) : Int)) * (extGcd b (a % b)).2 := by ac_rfl
              rw [ha1]; omega
            rw [h1, ← Int.sub_mul]
        _ = (b : Int) * (extGcd b (a % b)).1 + ((a % b : Nat) : Int) * (extGcd b (a % b)).2 := by
            rw [hdivZ]
        _ = (Nat.gcd b (a % b) : Int) := ih'

/-- Kernel-computable modular inverse of `q` modulo `m`. -/
def modInv (q m : Nat) : Nat :=
  ((List.range m).find? (fun r => (q * r) % m == 1 % m)).getD 0

theorem modInv_spec {q m : Nat} (hm : 0 < m) (hgcd : Nat.gcd q m = 1) :
    modInv q m < m ∧ (q * modInv q m) % m = 1 % m := by
  have hbez := extGcd_bezout m q
  rw [hgcd] at hbez
  let r0 : Nat := (((extGcd q m).1 % (m : Int) + (m : Int)) % (m : Int)).toNat
  have hr0_int_mod : ((extGcd q m).1 % (m : Int) + (m : Int)) % (m : Int) =
      (extGcd q m).1 % (m : Int) := by
    rw [int_add_emod_self, Int.emod_emod]
  have hmZ : (0 : Int) < (m : Int) := by omega
  have hr0_nn : 0 ≤ (extGcd q m).1 % (m : Int) := Int.emod_nonneg _ (by omega)
  have hr0_lt_Z : (extGcd q m).1 % (m : Int) < (m : Int) := Int.emod_lt_of_pos _ hmZ
  have hr0_lt : r0 < m := by
    dsimp [r0]; rw [hr0_int_mod]; omega
  have hr0_int : (r0 : Int) = (extGcd q m).1 % (m : Int) := by
    dsimp [r0]; rw [hr0_int_mod]; omega
  have hr0_eq : (q * r0) % m = 1 % m := by
    have hcong : ((q : Int) * (r0 : Int)) % (m : Int) = (1 : Int) % (m : Int) := by
      rw [hr0_int, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have hsub : (q : Int) * (extGcd q m).1 = 1 - (m : Int) * (extGcd q m).2 := by omega
      rw [hsub, Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod]
    rw [← Int.natCast_mul, ← int_natCast_emod (q * r0) m] at hcong
    have h1 : (1 : Int) % (m : Int) = ((1 % m : Nat) : Int) := by
      rw [int_natCast_emod 1 m, Int.natCast_one]
    rw [h1] at hcong
    exact Int.ofNat.inj hcong
  have hfind_ne : (List.range m).find? (fun r => (q * r) % m == 1 % m) ≠ none := by
    intro hnone
    have hmem : r0 ∈ List.range m := List.mem_range.mpr hr0_lt
    have hfalse := List.find?_eq_none.mp hnone r0 hmem
    simp [hr0_eq] at hfalse
  cases hfind : (List.range m).find? (fun r => (q * r) % m == 1 % m) with
  | none => exact False.elim (hfind_ne hfind)
  | some r =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [List.mem_range, beq_iff_eq] at hmem hpred
    unfold modInv
    rw [hfind]
    exact ⟨hmem, hpred⟩

/-- Canonical residue in `{0, ..., m - 1}` of `x : OddDenRat` modulo `m` (when `gcd(x.q, m) = 1`). -/
def q2Residue (m : Nat) (x : OddDenRat) : Nat :=
  if m = 0 then 0
  else
    let pMod : Nat := ((x.p % (m : Int) + (m : Int)) % (m : Int)).toNat
    (pMod * modInv x.q m) % m

theorem q2Residue_lt {m : Nat} (hm : 0 < m) (x : OddDenRat) : q2Residue m x < m := by
  unfold q2Residue
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  exact Nat.mod_lt _ hm

private theorem int_emod_eq_iff_sub_emod_zero {a b m : Int} (_hm : 0 < m) :
    (a - b) % m = 0 ↔ a % m = b % m := by
  constructor
  · intro h
    have hsub := Int.emod_add_ediv (a - b) m
    rw [h, Int.zero_add] at hsub
    have ha : a = b + m * ((a - b) / m) := by omega
    rw [ha, Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]
  · intro h
    rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]

theorem q2ModEq_q2Residue {m : Nat} (hm : 0 < m) {x : OddDenRat}
    (hgcd : Nat.gcd x.q m = 1) :
    q2ModEq m x (q2Residue m x) := by
  unfold q2ModEq q2Residue
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  have hmZ : (0 : Int) < (m : Int) := by omega
  let pMod : Nat := ((x.p % (m : Int) + (m : Int)) % (m : Int)).toNat
  have hpMod : (pMod : Int) = x.p % (m : Int) := by
    have h1 : (x.p % (m : Int) + (m : Int)) % (m : Int) = x.p % (m : Int) := by
      rw [int_add_emod_self, Int.emod_emod]
    have hnn : 0 ≤ x.p % (m : Int) := Int.emod_nonneg _ (by omega)
    dsimp [pMod]; rw [h1]; omega
  obtain ⟨_, hinv⟩ := modInv_spec hm hgcd
  have hinvZ : ((x.q : Int) * (modInv x.q m : Int)) % (m : Int) = (1 : Int) % (m : Int) := by
    rw [← Int.natCast_mul, ← int_natCast_emod, hinv, int_natCast_emod, Int.natCast_one]
  rw [int_emod_eq_iff_sub_emod_zero hmZ]
  have hrhs : (((pMod * modInv x.q m) % m : Nat) : Int) * (x.q : Int) % (m : Int) =
      ((pMod : Int) * ((x.q : Int) * (modInv x.q m : Int))) % (m : Int) := by
    rw [int_natCast_emod, Int.natCast_mul, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    congr 1
    ac_rfl
  rw [hrhs, Int.mul_emod, hinvZ, ← Int.mul_emod, Int.mul_one, hpMod, Int.emod_emod]

theorem q2ModEq_iff_q2Residue {m : Nat} (hm : 0 < m) {x : OddDenRat}
    (hgcd : Nat.gcd x.q m = 1) {r : Nat} (hr : r < m) :
    q2ModEq m x r ↔ q2Residue m x = r := by
  constructor
  · intro hmod
    have h1 := q2ModEq_q2Residue hm hgcd
    unfold q2ModEq at hmod h1
    have hmZ : (0 : Int) < (m : Int) := by omega
    rw [int_emod_eq_iff_sub_emod_zero hmZ] at hmod h1
    have hcong : ((q2Residue m x : Int) * (x.q : Int)) % (m : Int) =
        ((r : Int) * (x.q : Int)) % (m : Int) := h1.symm.trans hmod
    obtain ⟨_, hinv⟩ := modInv_spec hm hgcd
    have hinvZ : ((x.q : Int) * (modInv x.q m : Int)) % (m : Int) = (1 : Int) % (m : Int) := by
      rw [← Int.natCast_mul, ← int_natCast_emod, hinv, int_natCast_emod, Int.natCast_one]
    have hm1 : ∀ u : Nat, u < m →
        (((u : Int) * (x.q : Int)) * (modInv x.q m : Int)) % (m : Int) = (u : Int) := by
      intro u hu
      rw [Int.mul_assoc, Int.mul_emod, hinvZ, ← Int.mul_emod, Int.mul_one]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hq_lt := q2Residue_lt hm x
    have hmul := congrArg (fun z => (z * (modInv x.q m : Int)) % (m : Int)) hcong
    dsimp only at hmul
    have hl : (((q2Residue m x : Int) * (x.q : Int)) % (m : Int) * (modInv x.q m : Int)) % (m : Int) =
        (((q2Residue m x : Int) * (x.q : Int)) * (modInv x.q m : Int)) % (m : Int) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have hr' : (((r : Int) * (x.q : Int)) % (m : Int) * (modInv x.q m : Int)) % (m : Int) =
        (((r : Int) * (x.q : Int)) * (modInv x.q m : Int)) % (m : Int) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [hl, hr', hm1 (q2Residue m x) hq_lt, hm1 r hr] at hmul
    omega
  · intro hreq
    rw [← hreq]
    exact q2ModEq_q2Residue hm hgcd

theorem q2ModEq_even {m : Nat} (hm_even : 2 ∣ m) {x : OddDenRat} {r : Nat}
    (hmod : q2ModEq m x r) : q2Even x = decide (r % 2 = 0) := by
  unfold q2ModEq at hmod
  rcases hm_even with ⟨t, rfl⟩
  have hm2 : (x.p - (r : Int) * (x.q : Int)) % 2 = 0 := by
    by_cases ht : t = 0
    · subst ht; simp at hmod; rw [hmod]; rfl
    · have hdiv : ((2 * t : Nat) : Int) ∣ (x.p - (r : Int) * (x.q : Int)) := by
        have hrem := Int.emod_add_ediv (x.p - (r : Int) * (x.q : Int)) ((2 * t : Nat) : Int)
        rw [hmod, Int.zero_add] at hrem
        exact ⟨(x.p - (r : Int) * (x.q : Int)) / ((2 * t : Nat) : Int), hrem.symm⟩
      rcases hdiv with ⟨u, hu⟩
      have hu2 : x.p - (r : Int) * (x.q : Int) = 2 * ((t : Int) * u) := by
        rw [hu, Int.natCast_mul]; ac_rfl
      rw [hu2, Int.mul_emod_right]
  have hq := x.hq
  have hq2 : (x.q : Int) % 2 = 1 := by omega
  have hr_mod : (x.p - (r : Int) * (x.q : Int)) % 2 = (x.p - (r : Int)) % 2 := by
    rw [Int.sub_emod, Int.mul_emod, hq2, Int.mul_one, Int.emod_emod, ← Int.sub_emod]
  rw [hr_mod] at hm2
  unfold q2Even
  by_cases hr : r % 2 = 0
  · simp [hr]; omega
  · have hod : r % 2 = 1 := by omega
    simp [hr]; omega

/-! ### Pure-`Init` GCD / Coprimality Helpers via `extGcd_bezout` -/

theorem gcd_eq_one_of_bezout {a b : Nat} {u v : Int}
    (h : (a : Int) * u + (b : Int) * v = 1) : Nat.gcd a b = 1 := by
  have hd1 : ((Nat.gcd a b : Nat) : Int) ∣ (a : Int) := by
    rcases Nat.gcd_dvd_left a b with ⟨k, hk⟩
    exact ⟨(k : Int), by omega⟩
  have hd2 : ((Nat.gcd a b : Nat) : Int) ∣ (b : Int) := by
    rcases Nat.gcd_dvd_right a b with ⟨k, hk⟩
    exact ⟨(k : Int), by omega⟩
  have hd : ((Nat.gcd a b : Nat) : Int) ∣ 1 := by
    rw [← h]
    exact Int.dvd_add (int_dvd_mul_of_dvd_left u hd1) (int_dvd_mul_of_dvd_left v hd2)
  rcases hd with ⟨w, hw⟩
  have hpos : 0 < Nat.gcd a b := by
    by_cases h0 : Nat.gcd a b = 0
    · rw [h0] at hw; omega
    · exact Nat.pos_of_ne_zero h0
  cases w with
  | ofNat n =>
    have hn : Nat.gcd a b * n = 1 := by
      have hcast : ((Nat.gcd a b * n : Nat) : Int) = ((1 : Nat) : Int) := by
        rw [Int.natCast_mul]; exact hw.symm
      exact Int.ofNat.inj hcast
    cases n with
    | zero => simp at hn
    | succ n' =>
      cases hgp : Nat.gcd a b with
      | zero => rw [hgp] at hn; simp at hn
      | succ g' =>
        rw [hgp] at hn
        have hle1 : g' + 1 ≤ (g' + 1) * (n' + 1) :=
          Nat.le_mul_of_pos_right (g' + 1) (Nat.succ_pos n')
        omega
  | negSucc n =>
    exfalso
    have hneg : ((Nat.gcd a b : Nat) : Int) * Int.negSucc n < 0 :=
      Int.mul_neg_of_pos_of_neg (by omega) (Int.negSucc_lt_zero n)
    omega

theorem gcd_mul_right_eq_one {a b c : Nat}
    (ha : Nat.gcd a c = 1) (hb : Nat.gcd b c = 1) : Nat.gcd (a * b) c = 1 := by
  have hba := extGcd_bezout c a
  have hbb := extGcd_bezout c b
  rw [ha] at hba
  rw [hb] at hbb
  let u1 := (extGcd a c).1; let v1 := (extGcd a c).2
  let u2 := (extGcd b c).1; let v2 := (extGcd b c).2
  have h1 : (a : Int) * u1 + (c : Int) * v1 = 1 := hba
  have h2 : (b : Int) * u2 + (c : Int) * v2 = 1 := hbb
  have hmul : ((a * b : Nat) : Int) * (u1 * u2) +
      (c : Int) * ((a : Int) * u1 * v2 + v1 * ((b : Int) * u2 + (c : Int) * v2)) = 1 := by
    have hprod : ((a : Int) * u1 + (c : Int) * v1) * ((b : Int) * u2 + (c : Int) * v2) = 1 := by
      rw [h1, h2, Int.mul_one]
    rw [← hprod, Int.natCast_mul]
    calc (a : Int) * (b : Int) * (u1 * u2) +
          (c : Int) * ((a : Int) * u1 * v2 + v1 * ((b : Int) * u2 + (c : Int) * v2))
        = (a : Int) * u1 * ((b : Int) * u2) + (a : Int) * u1 * ((c : Int) * v2) +
          ((c : Int) * v1 * ((b : Int) * u2) + (c : Int) * v1 * ((c : Int) * v2)) := by
            rw [Int.mul_add (c : Int), Int.mul_add v1, Int.mul_add (c : Int)]
            have ha1 : (a : Int) * (b : Int) * (u1 * u2) = (a : Int) * u1 * ((b : Int) * u2) := by ac_rfl
            have ha2 : (c : Int) * ((a : Int) * u1 * v2) = (a : Int) * u1 * ((c : Int) * v2) := by ac_rfl
            have ha3 : (c : Int) * (v1 * ((b : Int) * u2)) = (c : Int) * v1 * ((b : Int) * u2) := by ac_rfl
            have ha4 : (c : Int) * (v1 * ((c : Int) * v2)) = (c : Int) * v1 * ((c : Int) * v2) := by ac_rfl
            rw [ha1, ha2, ha3, ha4]
            omega
      _ = ((a : Int) * u1 + (c : Int) * v1) * ((b : Int) * u2 + (c : Int) * v2) := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add]
  exact gcd_eq_one_of_bezout hmul

theorem gcd_pow_left_eq_one {a c : Nat} (k : Nat) (ha : Nat.gcd a c = 1) :
    Nat.gcd (a ^ k) c = 1 := by
  induction k with
  | zero => simp [Nat.gcd_one_left]
  | succ k ih =>
    rw [Nat.pow_succ]
    exact gcd_mul_right_eq_one ih ha

theorem gcd_pow_right_eq_one {a c : Nat} (k : Nat) (ha : Nat.gcd a c = 1) :
    Nat.gcd a (c ^ k) = 1 := by
  rw [Nat.gcd_comm] at ha ⊢
  exact gcd_pow_left_eq_one k ha

theorem gcd_dvd_right_of_eq_one {a b c : Nat} (hgcd : Nat.gcd a b = 1) (hdvd : b ∣ a * c) :
    b ∣ c := by
  rcases hdvd with ⟨k, hk⟩
  have hbez := extGcd_bezout b a
  rw [hgcd] at hbez
  have hkZ : (b : Int) * (k : Int) = (a : Int) * (c : Int) := by
    rw [← Int.natCast_mul, ← hk, Int.natCast_mul]
  have ht1 : (b : Int) * (k : Int) * (extGcd a b).1 = (a : Int) * (c : Int) * (extGcd a b).1 := by
    rw [hkZ]
  have hZ : (b : Int) * ((extGcd a b).2 * (c : Int) + (extGcd a b).1 * (k : Int)) = (c : Int) := by
    calc (b : Int) * ((extGcd a b).2 * (c : Int) + (extGcd a b).1 * (k : Int))
        = (b : Int) * (extGcd a b).2 * (c : Int) + ((b : Int) * (k : Int)) * (extGcd a b).1 := by
          rw [Int.mul_add]
          congr 1
          · exact (Int.mul_assoc _ _ _).symm
          · calc (b : Int) * ((extGcd a b).1 * (k : Int))
                = (b : Int) * ((k : Int) * (extGcd a b).1) := by rw [Int.mul_comm (extGcd a b).1 (k : Int)]
              _ = ((b : Int) * (k : Int)) * (extGcd a b).1 := (Int.mul_assoc _ _ _).symm
      _ = (b : Int) * (extGcd a b).2 * (c : Int) + ((a : Int) * (c : Int)) * (extGcd a b).1 := by
          rw [ht1]
      _ = ((a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2) * (c : Int) := by
          rw [Int.add_mul, Int.add_comm]
          congr 1
          calc ((a : Int) * (c : Int)) * (extGcd a b).1
              = (a : Int) * ((c : Int) * (extGcd a b).1) := Int.mul_assoc _ _ _
            _ = (a : Int) * ((extGcd a b).1 * (c : Int)) := by rw [Int.mul_comm (c : Int) (extGcd a b).1]
            _ = ((a : Int) * (extGcd a b).1) * (c : Int) := (Int.mul_assoc _ _ _).symm
      _ = (c : Int) := by rw [hbez, Int.natCast_one, Int.one_mul]
  generalize hw_def : (extGcd a b).2 * (c : Int) + (extGcd a b).1 * (k : Int) = w at hZ
  cases w with
  | ofNat n =>
    have hnat : b * n = c := by
      have hcast : ((b * n : Nat) : Int) = (c : Int) := by
        rw [Int.natCast_mul]; exact hZ
      exact Int.ofNat.inj hcast
    exact ⟨n, hnat.symm⟩
  | negSucc n =>
    cases hb : b with
    | zero =>
      rw [hb] at hZ
      have hc0 : c = 0 := by omega
      subst hc0; exact ⟨0, by simp⟩
    | succ b' =>
      exfalso
      rw [hb] at hZ
      have hneg : ((b' + 1 : Nat) : Int) * Int.negSucc n < 0 :=
        Int.mul_neg_of_pos_of_neg (by omega) (Int.negSucc_lt_zero n)
      omega

theorem gcd_odd_two {q : Nat} (hq : q % 2 = 1) : Nat.gcd q 2 = 1 := by
  have hd := Nat.gcd_dvd_right q 2
  have hl := Nat.gcd_dvd_left q 2
  have hle : Nat.gcd q 2 ≤ 2 := Nat.le_of_dvd (by decide) hd
  rcases hd with ⟨t, ht⟩
  rcases hl with ⟨u, hu⟩
  have hpos : 0 < Nat.gcd q 2 := by
    by_cases h0 : Nat.gcd q 2 = 0
    · rw [h0] at ht; simp at ht
    · exact Nat.pos_of_ne_zero h0
  have hcases : Nat.gcd q 2 = 1 ∨ Nat.gcd q 2 = 2 := by omega
  rcases hcases with h1 | h2
  · exact h1
  · exfalso; rw [h2] at hu; omega

theorem gcd_not_three {q : Nat} (hq : q % 3 ≠ 0) : Nat.gcd q 3 = 1 := by
  have hd := Nat.gcd_dvd_right q 3
  have hl := Nat.gcd_dvd_left q 3
  have hle : Nat.gcd q 3 ≤ 3 := Nat.le_of_dvd (by decide) hd
  rcases hd with ⟨t, ht⟩
  rcases hl with ⟨u, hu⟩
  have hpos : 0 < Nat.gcd q 3 := by
    by_cases h0 : Nat.gcd q 3 = 0
    · rw [h0] at ht; simp at ht
    · exact Nat.pos_of_ne_zero h0
  have hcases : Nat.gcd q 3 = 1 ∨ Nat.gcd q 3 = 2 ∨ Nat.gcd q 3 = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · exact h1
  · exfalso; rw [h2] at ht; omega
  · exfalso; rw [h3] at hu; omega

theorem gcd_odd_pow2 (q a : Nat) (hq : q % 2 = 1) : Nat.gcd q (2 ^ a) = 1 :=
  gcd_pow_right_eq_one a (gcd_odd_two hq)

theorem pow3_ne_pow2 {S k : Nat} (hk : 1 ≤ k) : 3 ^ S ≠ 2 ^ k := by
  intro heq
  cases S with
  | zero =>
    have h1 : 1 < 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    simp at heq
    omega
  | succ S' =>
    have h3 : (3 ^ (S' + 1)) % 3 = 0 := by
      rw [Nat.pow_succ]
      omega
    have h2_ndvd : ∀ a : Nat, (2 ^ a) % 3 ≠ 0 := by
      intro a
      induction a with
      | zero => decide
      | succ a ih =>
        rw [Nat.pow_succ]
        omega
    have h2 := h2_ndvd k
    rw [← heq] at h2
    exact h2 h3

/-- Number of `true` (odd) entries in the first `i` positions of `w : List Bool`. -/
def oddCountPrefix (w : List Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => oddCountPrefix w i + if w.getD i false then 1 else 0

/-- Total number of `true` (odd) entries in `w : List Bool`. -/
def oddCountWord (w : List Bool) : Nat :=
  oddCountPrefix w w.length

/-- Correction term `C_i(w)` for the first `i` entries of `w : List Bool`. -/
def corrPrefix (w : List Bool) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    if w.getD i false then 3 * corrPrefix w i + 2 ^ i
    else corrPrefix w i

/-- Total correction term `C_{|w|}(w)` for `w : List Bool`. -/
def corrWord (w : List Bool) : Nat :=
  corrPrefix w w.length

private theorem getD_append_left {α : Type} (u v : List α) (i : Nat) (d : α) (hi : i < u.length) :
    (u ++ v).getD i d = u.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} (u v : List α) (j : Nat) (d : α) :
    (u ++ v).getD (u.length + j) d = v.getD j d := by
  simp [List.getD, List.getElem?_append_right (Nat.le_add_right u.length j), Nat.add_sub_cancel_left]

private theorem oddCountPrefix_append_left (u v : List Bool) (i : Nat) (hi : i ≤ u.length) :
    oddCountPrefix (u ++ v) i = oddCountPrefix u i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < u.length := by omega
    simp only [oddCountPrefix, ih (Nat.le_of_lt hi'), getD_append_left u v i false hi']

private theorem corrPrefix_append_left (u v : List Bool) (i : Nat) (hi : i ≤ u.length) :
    corrPrefix (u ++ v) i = corrPrefix u i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < u.length := by omega
    simp only [corrPrefix, ih (Nat.le_of_lt hi'), getD_append_left u v i false hi']

private theorem oddCountPrefix_add (u v : List Bool) (j : Nat) (hj : j ≤ v.length) :
    oddCountPrefix (u ++ v) (u.length + j) = oddCountWord u + oddCountPrefix v j := by
  induction j with
  | zero =>
    simp [oddCountPrefix, oddCountWord, oddCountPrefix_append_left u v u.length (Nat.le_refl _)]
  | succ j ih =>
    have hj' : j < v.length := by omega
    have h1 : u.length + (j + 1) = (u.length + j) + 1 := by omega
    rw [h1]
    simp only [oddCountPrefix, ih (Nat.le_of_lt hj'), getD_append_right u v j false]
    omega

theorem oddCountWord_append (u v : List Bool) :
    oddCountWord (u ++ v) = oddCountWord u + oddCountWord v := by
  unfold oddCountWord
  rw [List.length_append]
  exact oddCountPrefix_add u v v.length (Nat.le_refl _)

private theorem corrPrefix_add (u v : List Bool) (j : Nat) (hj : j ≤ v.length) :
    corrPrefix (u ++ v) (u.length + j) =
      3 ^ oddCountPrefix v j * corrWord u + 2 ^ u.length * corrPrefix v j := by
  induction j with
  | zero =>
    simp [oddCountPrefix, corrPrefix, corrWord, corrPrefix_append_left u v u.length (Nat.le_refl _)]
  | succ j ih =>
    have hj' : j < v.length := by omega
    have h1 : u.length + (j + 1) = (u.length + j) + 1 := by omega
    rw [h1]
    simp only [corrPrefix, oddCountPrefix, ih (Nat.le_of_lt hj'), getD_append_right u v j false]
    cases hv : v.getD j false <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · simp
    · have hpow3 : 3 ^ (oddCountPrefix v j + 1) = 3 * 3 ^ oddCountPrefix v j := by
        rw [Nat.pow_succ]; ac_rfl
      rw [hpow3, Nat.pow_add]
      calc 3 * (3 ^ oddCountPrefix v j * corrWord u + 2 ^ u.length * corrPrefix v j) +
            2 ^ u.length * 2 ^ j
          = (3 * 3 ^ oddCountPrefix v j) * corrWord u +
            2 ^ u.length * (3 * corrPrefix v j + 2 ^ j) := by
              rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc]
              congr 1
              · ac_rfl
              · rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ u.length), Nat.mul_assoc]

theorem corrWord_append (u v : List Bool) :
    corrWord (u ++ v) = 3 ^ oddCountWord v * corrWord u + 2 ^ u.length * corrWord v := by
  unfold corrWord oddCountWord
  rw [List.length_append]
  exact corrPrefix_add u v v.length (Nat.le_refl _)

theorem oddCountWord_cons (b : Bool) (rest : List Bool) :
    oddCountWord (b :: rest) = (if b then 1 else 0) + oddCountWord rest := by
  have h : b :: rest = [b] ++ rest := rfl
  rw [h, oddCountWord_append]
  congr 1
  unfold oddCountWord oddCountPrefix
  cases b <;> rfl

theorem corrWord_cons_parity (b : Bool) (rest : List Bool) :
    corrWord (b :: rest) % 2 = if b then 1 else 0 := by
  have h : b :: rest = [b] ++ rest := rfl
  rw [h, corrWord_append]
  have hcb : corrWord [b] = if b then 1 else 0 := by
    unfold corrWord corrPrefix
    cases b <;> rfl
  have hlen : ([b] : List Bool).length = 1 := rfl
  rw [hcb, hlen, Nat.pow_one]
  have hpow3_odd : (3 ^ oddCountWord rest) % 2 = 1 := by
    induction oddCountWord rest with
    | zero => decide
    | succ s ih => rw [Nat.pow_succ]; omega
  cases b with
  | false => simp
  | true => simp only [↓reduceIte, Nat.mul_one]; omega

private theorem pow3_ne_pow2_diff_odd {S k : Nat} (hk : 1 ≤ k) :
    (if 3 ^ S < 2 ^ k then 2 ^ k - 3 ^ S else 3 ^ S - 2 ^ k) % 2 = 1 := by
  have h2_even : (2 ^ k) % 2 = 0 := by
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hk1, Nat.pow_succ]
    omega
  have h3_odd : (3 ^ S) % 2 = 1 := by
    induction S with
    | zero => decide
    | succ s ih => rw [Nat.pow_succ]; omega
  split <;> omega

/-- Exact Terras periodic point `x₀ = ± C / (2^k - 3^S) ∈ ℚ ∩ ℤ_(2)` for a non-empty parity word `w`. -/
def periodicPoint (w : List Bool) (hw : 0 < w.length) : OddDenRat where
  p :=
    let k := w.length
    let S := oddCountWord w
    let C := corrWord w
    if 3 ^ S < 2 ^ k then (C : Int) else -((C : Int))
  q :=
    let k := w.length
    let S := oddCountWord w
    if 3 ^ S < 2 ^ k then 2 ^ k - 3 ^ S else 3 ^ S - 2 ^ k
  hq := pow3_ne_pow2_diff_odd hw

theorem periodicPoint_equation (w : List Bool) (hw : 0 < w.length) :
    ((2 ^ w.length : Nat) : Int) * (periodicPoint w hw).p =
      ((3 ^ oddCountWord w : Nat) : Int) * (periodicPoint w hw).p +
        ((corrWord w : Nat) : Int) * ((periodicPoint w hw).q : Int) := by
  have hne : 3 ^ oddCountWord w ≠ 2 ^ w.length := pow3_ne_pow2 hw
  dsimp [periodicPoint]
  by_cases hlt : 3 ^ oddCountWord w < 2 ^ w.length
  · simp only [hlt, ↓reduceIte]
    have hsub : ((2 ^ w.length - 3 ^ oddCountWord w : Nat) : Int) =
        ((2 ^ w.length : Nat) : Int) - ((3 ^ oddCountWord w : Nat) : Int) := by omega
    rw [hsub, Int.mul_sub]
    have hc1 : ((3 ^ oddCountWord w : Nat) : Int) * ((corrWord w : Nat) : Int) =
        ((corrWord w : Nat) : Int) * ((3 ^ oddCountWord w : Nat) : Int) := Int.mul_comm _ _
    have hc2 : ((corrWord w : Nat) : Int) * ((2 ^ w.length : Nat) : Int) =
        ((2 ^ w.length : Nat) : Int) * ((corrWord w : Nat) : Int) := Int.mul_comm _ _
    rw [hc1, hc2]
    omega
  · have hgt : 2 ^ w.length < 3 ^ oddCountWord w := by omega
    simp only [hlt, ↓reduceIte]
    have hsub : ((3 ^ oddCountWord w - 2 ^ w.length : Nat) : Int) =
        ((3 ^ oddCountWord w : Nat) : Int) - ((2 ^ w.length : Nat) : Int) := by omega
    rw [hsub, Int.mul_neg, Int.mul_neg, Int.mul_sub]
    have hc1 : ((corrWord w : Nat) : Int) * ((3 ^ oddCountWord w : Nat) : Int) =
        ((3 ^ oddCountWord w : Nat) : Int) * ((corrWord w : Nat) : Int) := Int.mul_comm _ _
    have hc2 : ((corrWord w : Nat) : Int) * ((2 ^ w.length : Nat) : Int) =
        ((2 ^ w.length : Nat) : Int) * ((corrWord w : Nat) : Int) := Int.mul_comm _ _
    rw [hc1, hc2]
    omega

private theorem list_drop_cons_get {α : Type} (l : List α) (i : Nat) (hi : i < l.length) :
    l.drop i = l[i]'hi :: l.drop (i + 1) := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => cases hi
    | cons a as => rfl
  | succ i ih =>
    cases l with
    | nil => cases hi
    | cons a as =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih as (Nat.lt_of_succ_lt_succ hi)

private theorem nat_pow_odd {a k : Nat} (ha : a % 2 = 1) : (a ^ k) % 2 = 1 := by
  induction k with
  | zero => simp [Nat.pow_zero]
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, ha]

private theorem iterTQ2_periodicPoint_step_and_parity (w : List Bool) (hw : 0 < w.length) :
    ∀ i : Nat, i ≤ w.length →
      let x₀ := periodicPoint w hw
      let xi := iterTQ2 i x₀
      ((2 ^ i : Nat) : Int) * xi.p =
        ((3 ^ oddCountPrefix w i : Nat) : Int) * x₀.p +
          ((corrPrefix w i : Nat) : Int) * (x₀.q : Int) ∧
      (∀ hi : i < w.length, q2Even xi = !(w[i]'hi)) := by
  let x₀ := periodicPoint w hw
  have heq₀ := periodicPoint_equation w hw
  have hdecomp : ∀ i : Nat, i ≤ w.length →
      let S_rem := oddCountWord (w.drop i)
      let D_rem := corrWord (w.drop i)
      ((3 ^ S_rem : Nat) : Int) *
          (((3 ^ oddCountPrefix w i : Nat) : Int) * x₀.p +
            ((corrPrefix w i : Nat) : Int) * (x₀.q : Int)) =
        ((2 ^ i : Nat) : Int) *
          (((2 ^ (w.length - i) : Nat) : Int) * x₀.p - (D_rem : Int) * (x₀.q : Int)) := by
    intro i hi
    have htake : w.take i ++ w.drop i = w := List.take_append_drop i w
    have hlen_take : (w.take i).length = i := List.length_take_of_le hi
    have hS_take : oddCountWord (w.take i) = oddCountPrefix w i := by
      unfold oddCountWord
      rw [hlen_take]
      have h1 := oddCountPrefix_append_left (w.take i) (w.drop i) i (by rw [hlen_take]; exact Nat.le_refl _)
      rw [htake] at h1
      exact h1.symm
    have hC_take : corrWord (w.take i) = corrPrefix w i := by
      unfold corrWord
      rw [hlen_take]
      have h1 := corrPrefix_append_left (w.take i) (w.drop i) i (by rw [hlen_take]; exact Nat.le_refl _)
      rw [htake] at h1
      exact h1.symm
    have hS_sum : oddCountPrefix w i + oddCountWord (w.drop i) = oddCountWord w := by
      rw [← hS_take, ← oddCountWord_append, htake]
    have hC_sum : corrWord w =
        3 ^ oddCountWord (w.drop i) * corrPrefix w i + 2 ^ i * corrWord (w.drop i) := by
      have hc := corrWord_append (w.take i) (w.drop i)
      rw [htake, hlen_take, hC_take] at hc
      exact hc
    have hpow3 : (3 ^ oddCountWord (w.drop i)) * (3 ^ oddCountPrefix w i) = 3 ^ oddCountWord w := by
      rw [← Nat.pow_add, Nat.add_comm, hS_sum]
    have hpow2 : (2 ^ i) * (2 ^ (w.length - i)) = 2 ^ w.length := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hi]
    have hmul3 : ((3 ^ oddCountWord (w.drop i) : Nat) : Int) *
        ((3 ^ oddCountPrefix w i : Nat) : Int) = ((3 ^ oddCountWord w : Nat) : Int) := by
      rw [← Int.natCast_mul, hpow3]
    have hmul2 : ((2 ^ i : Nat) : Int) * ((2 ^ (w.length - i) : Nat) : Int) =
        ((2 ^ w.length : Nat) : Int) := by
      rw [← Int.natCast_mul, hpow2]
    have hC_sub : ((3 ^ oddCountWord (w.drop i) : Nat) : Int) * ((corrPrefix w i : Nat) : Int) =
        ((corrWord w : Nat) : Int) - ((2 ^ i : Nat) : Int) * ((corrWord (w.drop i) : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_mul]
      have hC_Z : ((corrWord w : Nat) : Int) =
          ((3 ^ oddCountWord (w.drop i) * corrPrefix w i : Nat) : Int) +
            ((2 ^ i * corrWord (w.drop i) : Nat) : Int) := by
        rw [← Int.natCast_add, ← hC_sum]
      omega
    calc ((3 ^ oddCountWord (w.drop i) : Nat) : Int) *
          (((3 ^ oddCountPrefix w i : Nat) : Int) * x₀.p +
            ((corrPrefix w i : Nat) : Int) * (x₀.q : Int))
        = (((3 ^ oddCountWord (w.drop i) : Nat) : Int) * ((3 ^ oddCountPrefix w i : Nat) : Int)) * x₀.p +
            (((3 ^ oddCountWord (w.drop i) : Nat) : Int) * ((corrPrefix w i : Nat) : Int)) * (x₀.q : Int) := by
          rw [Int.mul_add]
          congr 1 <;> ac_rfl
      _ = ((3 ^ oddCountWord w : Nat) : Int) * x₀.p +
            (((corrWord w : Nat) : Int) - ((2 ^ i : Nat) : Int) * ((corrWord (w.drop i) : Nat) : Int)) *
              (x₀.q : Int) := by
          rw [hmul3, hC_sub]
      _ = ((2 ^ w.length : Nat) : Int) * x₀.p -
            (((2 ^ i : Nat) : Int) * ((corrWord (w.drop i) : Nat) : Int)) * (x₀.q : Int) := by
          rw [Int.sub_mul]
          have h0 : ((2 ^ w.length : Nat) : Int) * x₀.p =
              ((3 ^ oddCountWord w : Nat) : Int) * x₀.p + ((corrWord w : Nat) : Int) * (x₀.q : Int) := heq₀
          omega
      _ = ((2 ^ i : Nat) : Int) *
            (((2 ^ (w.length - i) : Nat) : Int) * x₀.p -
              ((corrWord (w.drop i) : Nat) : Int) * (x₀.q : Int)) := by
          rw [Int.mul_sub, ← Int.mul_assoc, hmul2, Int.mul_assoc]
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨by simp [iterTQ2, oddCountPrefix, corrPrefix], fun hi => ?_⟩
    have hdec := hdecomp 0 (Nat.zero_le _)
    have hdrop0 : w.drop 0 = w := List.drop_zero w
    have hodd0 : oddCountPrefix w 0 = 0 := rfl
    have hcorr0 : corrPrefix w 0 = 0 := rfl
    rw [hdrop0, hodd0, hcorr0] at hdec
    simp only [Nat.pow_zero, Int.natCast_one, Int.one_mul, Int.natCast_zero, Int.zero_mul,
      Int.add_zero, Nat.sub_zero] at hdec
    have hdrop_cons : w = w[0]'hi :: w.drop 1 := by
      simpa [List.drop_zero] using list_drop_cons_get w 0 hi
    have hpar_D : corrWord w % 2 = if w[0]'hi then 1 else 0 := by
      have h1 := corrWord_cons_parity (w[0]'hi) (w.drop 1)
      rwa [← hdrop_cons] at h1
    have hpow3_odd : (3 ^ oddCountWord w) % 2 = 1 := nat_pow_odd (by decide)
    have h2_even : (2 ^ w.length) % 2 = 0 := by
      have hk1 : w.length = (w.length - 1) + 1 := by omega
      rw [hk1, Nat.pow_succ]; omega
    have hq_odd := x₀.hq
    have hmod2 := congrArg (· % 2) hdec
    dsimp only at hmod2
    have hx0_mod : x₀.p % 2 = if w[0]'hi then 1 else 0 := by
      have hL : (((3 ^ oddCountWord w : Nat) : Int) * x₀.p) % 2 = x₀.p % 2 := by
        rw [Int.mul_emod, show ((3 ^ oddCountWord w : Nat) : Int) % 2 = 1 by omega, Int.one_mul,
          Int.emod_emod]
      have hR1 : (((2 ^ w.length : Nat) : Int) * x₀.p) % 2 = 0 := by
        rw [Int.mul_emod, show ((2 ^ w.length : Nat) : Int) % 2 = 0 by omega, Int.zero_mul,
          Int.zero_emod]
      have hC_mod : ((corrWord w : Nat) : Int) % (2 : Int) = if w[0]'hi then 1 else 0 := by
        have h1 := (int_natCast_emod (corrWord w) 2).symm
        change ((corrWord w % 2 : Nat) : Int) = ((corrWord w : Nat) : Int) % (2 : Int) at h1
        rw [hpar_D] at h1
        cases hwi : w[0]'hi <;> simp [hwi] at h1 ⊢ <;> exact h1.symm
      have hq_mod : (x₀.q : Int) % (2 : Int) = 1 := by
        have h1 := (int_natCast_emod x₀.q 2).symm
        change ((x₀.q % 2 : Nat) : Int) = (x₀.q : Int) % (2 : Int) at h1
        rw [hq_odd] at h1
        exact h1.symm
      have hBC : (((corrWord w : Nat) : Int) * (x₀.q : Int)) % (2 : Int) = if w[0]'hi then 1 else 0 := by
        rw [Int.mul_emod, hC_mod, hq_mod, Int.mul_one]
        cases hwi : w[0]'hi <;> simp [hwi]
      have hR : (((2 ^ w.length : Nat) : Int) * x₀.p - ((corrWord w : Nat) : Int) * (x₀.q : Int)) % (2 : Int) =
          (if w[0]'hi then 1 else 0 : Int) := by
        rw [Int.sub_emod, hR1, hBC]
        cases hwi : w[0]'hi <;> simp [hwi]
      exact hL.symm.trans (hmod2.trans hR)
    change q2Even x₀ = !(w[0]'hi)
    unfold q2Even
    cases hwi : w[0]'hi
    · simp only [hwi, ↓reduceIte] at hx0_mod
      simp only [Bool.not_false, decide_eq_true_eq]
      exact hx0_mod
    · simp only [hwi, ↓reduceIte] at hx0_mod
      simp only [Bool.not_true, decide_eq_false_iff_not]
      have hx0_mod' : x₀.p % (2 : Int) = 1 := hx0_mod
      rw [hx0_mod']
      decide
  | succ i ih =>
    intro hi_le
    obtain ⟨ih_eq, ih_par⟩ := ih (Nat.le_of_lt hi_le)
    have hi_lt : i < w.length := hi_le
    have ih_pari := ih_par hi_lt
    have hget : w.getD i false = w[i]'hi_lt := by
      simp [List.getD, List.getElem?_eq_getElem hi_lt]
    have hxi1_eq : ((2 ^ (i + 1) : Nat) : Int) * (iterTQ2 (i + 1) x₀).p =
        ((3 ^ oddCountPrefix w (i + 1) : Nat) : Int) * x₀.p +
          ((corrPrefix w (i + 1) : Nat) : Int) * (x₀.q : Int) := by
      rw [iterTQ2_succ_right]
      have hstep := tq2_step_identity (iterTQ2 i x₀)
      have hden : (iterTQ2 i x₀).q = x₀.q := iterTQ2_den_eq i x₀
      rw [hden] at hstep
      have hpow2 : ((2 ^ (i + 1) : Nat) : Int) * (TQ2 (iterTQ2 i x₀)).p =
          ((2 ^ i : Nat) : Int) * (2 * (TQ2 (iterTQ2 i x₀)).p) := by
        calc ((2 ^ (i + 1) : Nat) : Int) * (TQ2 (iterTQ2 i x₀)).p
            = (((2 ^ i : Nat) : Int) * 2) * (TQ2 (iterTQ2 i x₀)).p := by
              rw [Nat.pow_succ, Int.natCast_mul]; rfl
          _ = ((2 ^ i : Nat) : Int) * (2 * (TQ2 (iterTQ2 i x₀)).p) := Int.mul_assoc _ _ _
      rw [hpow2, hstep]
      unfold q2Even at ih_pari
      simp only [oddCountPrefix, corrPrefix, hget]
      cases hwi : w[i]'hi_lt <;> simp only [hwi, Bool.not_true, Bool.not_false,
        decide_eq_false_iff_not, decide_eq_true_eq] at ih_pari
      · simp only [Bool.false_eq_true, ↓reduceIte, ih_pari, Nat.add_zero, Int.pow_zero,
          Int.one_mul, Int.add_zero]
        exact ih_eq
      · simp only [↓reduceIte, ih_pari, Int.pow_succ, Int.pow_zero, Int.one_mul]
        have h3mul : ((2 ^ i : Nat) : Int) * (3 * (iterTQ2 i x₀).p + (x₀.q : Int)) =
            3 * (((2 ^ i : Nat) : Int) * (iterTQ2 i x₀).p) + ((2 ^ i : Nat) : Int) * (x₀.q : Int) := by
          rw [Int.mul_add]
          congr 1
          ac_rfl
        rw [h3mul, ih_eq]
        calc 3 * (((3 ^ oddCountPrefix w i : Nat) : Int) * x₀.p + ((corrPrefix w i : Nat) : Int) * (x₀.q : Int)) +
              ((2 ^ i : Nat) : Int) * (x₀.q : Int)
            = (3 * ((3 ^ oddCountPrefix w i : Nat) : Int)) * x₀.p +
                (3 * ((corrPrefix w i : Nat) : Int) + ((2 ^ i : Nat) : Int)) * (x₀.q : Int) := by
              rw [Int.mul_add, Int.add_mul]
              have h1 : 3 * (((3 ^ oddCountPrefix w i : Nat) : Int) * x₀.p) =
                  (3 * ((3 ^ oddCountPrefix w i : Nat) : Int)) * x₀.p := (Int.mul_assoc _ _ _).symm
              have h2 : 3 * (((corrPrefix w i : Nat) : Int) * (x₀.q : Int)) =
                  (3 * ((corrPrefix w i : Nat) : Int)) * (x₀.q : Int) := (Int.mul_assoc _ _ _).symm
              rw [h1, h2]
              omega
          _ = ((3 ^ (oddCountPrefix w i + 1) : Nat) : Int) * x₀.p +
                ((3 * corrPrefix w i + 2 ^ i : Nat) : Int) * (x₀.q : Int) := by
              rw [Nat.pow_succ, Int.natCast_mul, Int.mul_comm 3 ((3 ^ oddCountPrefix w i : Nat) : Int)]
              rw [Int.natCast_add, Int.natCast_mul]
              rfl
    refine ⟨hxi1_eq, fun hi1_lt => ?_⟩
    have hdec := hdecomp (i + 1) hi_le
    rw [← hxi1_eq] at hdec
    have hpow3_odd : (3 ^ oddCountWord (w.drop (i + 1))) % 2 = 1 := nat_pow_odd (by decide)
    have hdiv_pow2 : (iterTQ2 (i + 1) x₀).p * ((3 ^ oddCountWord (w.drop (i + 1)) : Nat) : Int) =
        ((2 ^ (w.length - (i + 1)) : Nat) : Int) * x₀.p -
          ((corrWord (w.drop (i + 1)) : Nat) : Int) * (x₀.q : Int) := by
      have hpow2_ne0 : ((2 ^ (i + 1) : Nat) : Int) ≠ 0 := by
        have hp : 0 < 2 ^ (i + 1) := Nat.pow_pos (by decide)
        omega
      apply Int.eq_of_mul_eq_mul_left hpow2_ne0
      calc ((2 ^ (i + 1) : Nat) : Int) *
            ((iterTQ2 (i + 1) x₀).p * ((3 ^ oddCountWord (w.drop (i + 1)) : Nat) : Int))
          = ((3 ^ oddCountWord (w.drop (i + 1)) : Nat) : Int) *
              (((2 ^ (i + 1) : Nat) : Int) * (iterTQ2 (i + 1) x₀).p) := by ac_rfl
        _ = ((2 ^ (i + 1) : Nat) : Int) *
              (((2 ^ (w.length - (i + 1)) : Nat) : Int) * x₀.p -
                ((corrWord (w.drop (i + 1)) : Nat) : Int) * (x₀.q : Int)) := hdec
    have hdrop_cons : w.drop (i + 1) = w[i + 1]'hi1_lt :: w.drop (i + 2) :=
      list_drop_cons_get w (i + 1) hi1_lt
    have hpar_D : corrWord (w.drop (i + 1)) % 2 = if w[i + 1]'hi1_lt then 1 else 0 := by
      have h1 := corrWord_cons_parity (w[i + 1]'hi1_lt) (w.drop (i + 2))
      rwa [← hdrop_cons] at h1
    have h2_even : (2 ^ (w.length - (i + 1))) % 2 = 0 := by
      have hk1 : w.length - (i + 1) = (w.length - (i + 1) - 1) + 1 := by omega
      rw [hk1, Nat.pow_succ]; omega
    have hq_odd := x₀.hq
    have hmod2 := congrArg (· % 2) hdiv_pow2
    dsimp only at hmod2
    have hxi1_mod : (iterTQ2 (i + 1) x₀).p % 2 = if w[i + 1]'hi1_lt then 1 else 0 := by
      have hL : ((iterTQ2 (i + 1) x₀).p * ((3 ^ oddCountWord (w.drop (i + 1)) : Nat) : Int)) % 2 =
          (iterTQ2 (i + 1) x₀).p % 2 := by
        rw [Int.mul_emod, show ((3 ^ oddCountWord (w.drop (i + 1)) : Nat) : Int) % 2 = 1 by omega,
          Int.mul_one, Int.emod_emod]
      have hR1 : (((2 ^ (w.length - (i + 1)) : Nat) : Int) * x₀.p) % 2 = 0 := by
        rw [Int.mul_emod, show ((2 ^ (w.length - (i + 1)) : Nat) : Int) % 2 = 0 by omega,
          Int.zero_mul, Int.zero_emod]
      have hC_mod : ((corrWord (w.drop (i + 1)) : Nat) : Int) % (2 : Int) =
          if w[i + 1]'hi1_lt then 1 else 0 := by
        have h1 := (int_natCast_emod (corrWord (w.drop (i + 1))) 2).symm
        change ((corrWord (w.drop (i + 1)) % 2 : Nat) : Int) =
          ((corrWord (w.drop (i + 1)) : Nat) : Int) % (2 : Int) at h1
        rw [hpar_D] at h1
        cases hwi1 : w[i + 1]'hi1_lt <;> simp [hwi1] at h1 ⊢ <;> exact h1.symm
      have hq_mod : (x₀.q : Int) % (2 : Int) = 1 := by
        have h1 := (int_natCast_emod x₀.q 2).symm
        change ((x₀.q % 2 : Nat) : Int) = (x₀.q : Int) % (2 : Int) at h1
        rw [hq_odd] at h1
        exact h1.symm
      have hBC : (((corrWord (w.drop (i + 1)) : Nat) : Int) * (x₀.q : Int)) % (2 : Int) =
          if w[i + 1]'hi1_lt then 1 else 0 := by
        rw [Int.mul_emod, hC_mod, hq_mod, Int.mul_one]
        cases hwi1 : w[i + 1]'hi1_lt <;> simp [hwi1]
      have hR : (((2 ^ (w.length - (i + 1)) : Nat) : Int) * x₀.p -
            ((corrWord (w.drop (i + 1)) : Nat) : Int) * (x₀.q : Int)) % (2 : Int) =
          (if w[i + 1]'hi1_lt then 1 else 0 : Int) := by
        rw [Int.sub_emod, hR1, hBC]
        cases hwi1 : w[i + 1]'hi1_lt <;> simp [hwi1]
      exact hL.symm.trans (hmod2.trans hR)
    unfold q2Even
    cases hwi1 : w[i + 1]'hi1_lt
    · simp only [hwi1, ↓reduceIte] at hxi1_mod
      simp only [Bool.not_false, decide_eq_true_eq]
      exact hxi1_mod
    · simp only [hwi1, ↓reduceIte] at hxi1_mod
      simp only [Bool.not_true, decide_eq_false_iff_not]
      have hxi1_mod' : (iterTQ2 (i + 1) x₀).p % (2 : Int) = 1 := hxi1_mod
      rw [hxi1_mod']
      decide

theorem periodicPoint_periodic (w : List Bool) (hw : 0 < w.length) :
    iterTQ2 w.length (periodicPoint w hw) = periodicPoint w hw := by
  have heq := (iterTQ2_periodicPoint_step_and_parity w hw w.length (Nat.le_refl _)).1
  have heq₀ := periodicPoint_equation w hw
  change ((2 ^ w.length : Nat) : Int) * (iterTQ2 w.length (periodicPoint w hw)).p =
    ((3 ^ oddCountWord w : Nat) : Int) * (periodicPoint w hw).p +
      ((corrWord w : Nat) : Int) * ((periodicPoint w hw).q : Int) at heq
  rw [← heq₀] at heq
  have hpow2_ne0 : ((2 ^ w.length : Nat) : Int) ≠ 0 := by
    have hp : 0 < 2 ^ w.length := Nat.pow_pos (by decide)
    omega
  have hp_eq : (iterTQ2 w.length (periodicPoint w hw)).p = (periodicPoint w hw).p :=
    Int.eq_of_mul_eq_mul_left hpow2_ne0 heq
  have hq_eq : (iterTQ2 w.length (periodicPoint w hw)).q = (periodicPoint w hw).q :=
    iterTQ2_den_eq w.length (periodicPoint w hw)
  cases hres : iterTQ2 w.length (periodicPoint w hw) with
  | mk p q hq =>
    rw [hres] at hp_eq hq_eq
    dsimp only at hp_eq hq_eq
    subst hp_eq hq_eq
    rfl

theorem periodicPoint_parity (w : List Bool) (hw : 0 < w.length) :
    ∀ i (hi : i < w.length), q2Even (iterTQ2 i (periodicPoint w hw)) = !(w[i]'hi) :=
  fun i hi => (iterTQ2_periodicPoint_step_and_parity w hw i (Nat.le_of_lt hi)).2 hi

/-! ## Section 2: `tModSuccs M` ↔ `labelledDT M hM` Correspondence & A1 Realization (`M = 2^a`) -/

/-- Exact `labelledDT M hM` rule triggered at residue `r < 2 * M`. -/
def dtRuleOfResidue (M : Nat) (hM : 0 < M) (r : Nat) (_hr : r < 2 * M) : Rule (Sym × Fin M) :=
  let q : Fin M := ⟨r / 2, by omega⟩
  if r % 2 = 0 then
    { lhs := [(.f, q), (.rmark, ⟨(2 * q.val) % M, Nat.mod_lt _ hM⟩)],
      rhs := [(.rmark, q)] }
  else
    { lhs := [(.t, q), (.rmark, ⟨(2 * q.val + 1) % M, Nat.mod_lt _ hM⟩)],
      rhs := [(.d2, q), (.rmark, ⟨(3 * q.val + 2) % M, Nat.mod_lt _ hM⟩)] }

/-- The `.rmark` label (residue mod `M`) produced on the RHS of `dtRuleOfResidue M hM r`. -/
def dtNextMod (M r : Nat) : Nat :=
  if r % 2 = 0 then (r / 2) % M else (3 * (r / 2) + 2) % M

theorem dtRuleOfResidue_mem_labelledDT (M : Nat) (hM : 0 < M) (r : Nat) (hr : r < 2 * M) :
    dtRuleOfResidue M hM r hr ∈ labelledDT M hM := by
  let q : Fin M := ⟨r / 2, by omega⟩
  unfold dtRuleOfResidue
  by_cases hev : r % 2 = 0
  · simp only [hev, ↓reduceIte]
    simp only [labelledDT, labelSRS, DT_rules, List.mem_flatMap, List.mem_map]
    refine ⟨{ lhs := [.f, .rmark], rhs := [.rmark] }, by decide, q, mem_finList M q, ?_⟩
    simp [labelStr, collatzModAct]
  · simp only [hev, ↓reduceIte]
    simp only [labelledDT, labelSRS, DT_rules, List.mem_flatMap, List.mem_map]
    refine ⟨{ lhs := [.t, .rmark], rhs := [.d2, .rmark] }, by decide, q, mem_finList M q, ?_⟩
    simp [labelStr, collatzModAct]

theorem labelledDT_iff_dtRuleOfResidue (M : Nat) (hM : 0 < M) (rl : Rule (Sym × Fin M)) :
    rl ∈ labelledDT M hM ↔ ∃ r : Nat, ∃ hr : r < 2 * M, rl = dtRuleOfResidue M hM r hr := by
  constructor
  · intro hrl
    simp only [labelledDT, labelSRS, DT_rules, List.mem_flatMap, List.mem_map] at hrl
    obtain ⟨r0, hr0, q, _, rfl⟩ := hrl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr0
    rcases hr0 with rfl | rfl
    · refine ⟨2 * q.val, by omega, ?_⟩
      unfold dtRuleOfResidue
      have hq_ev : (2 * q.val) % 2 = 0 := by omega
      have hq_div : (2 * q.val) / 2 = q.val := by omega
      simp [hq_ev, hq_div, labelStr, collatzModAct]
    · refine ⟨2 * q.val + 1, by omega, ?_⟩
      unfold dtRuleOfResidue
      have hq_od : (2 * q.val + 1) % 2 ≠ 0 := by omega
      have hq_div : (2 * q.val + 1) / 2 = q.val := by omega
      simp [hq_od, hq_div, labelStr, collatzModAct]
  · rintro ⟨r, hr, rfl⟩
    exact dtRuleOfResidue_mem_labelledDT M hM r hr

theorem dtRuleOfResidue_mem_dtRulesForResidues_iff (M : Nat) (hM : 0 < M)
    (X : Nat → Bool) (r : Nat) (hr : r < 2 * M) :
    dtRuleOfResidue M hM r hr ∈ dtRulesForResidues M hM X ↔ X r = true := by
  rw [mem_dtRulesForResidues_iff]
  unfold dtRuleOfResidue
  by_cases hev : r % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hr_eq : 2 * (r / 2) = r := by omega
    constructor
    · rintro ⟨q, ⟨hx, heq⟩ | ⟨_, heq⟩⟩
      · injection heq with hlhs _
        have hq : q.val = r / 2 := by
          have := congrArg (fun l => l[0]?.map Prod.snd) hlhs
          simp at this
          exact Fin.ext_iff.mp this.symm
        rwa [hq, hr_eq] at hx
      · injection heq with hlhs _
        simp at hlhs
    · intro hX
      refine ⟨⟨r / 2, by omega⟩, Or.inl ⟨?_, rfl⟩⟩
      simpa [hr_eq] using hX
  · simp only [hev, ↓reduceIte]
    have hr_eq : 2 * (r / 2) + 1 = r := by omega
    constructor
    · rintro ⟨q, ⟨_, heq⟩ | ⟨hx, heq⟩⟩
      · injection heq with hlhs _
        simp at hlhs
      · injection heq with hlhs _
        have hq : q.val = r / 2 := by
          have := congrArg (fun l => l[0]?.map Prod.snd) hlhs
          simp at this
          exact Fin.ext_iff.mp this.symm
        rwa [hq, hr_eq] at hx
    · intro hX
      refine ⟨⟨r / 2, by omega⟩, Or.inr ⟨?_, rfl⟩⟩
      simpa [hr_eq] using hX

/-- Exact correspondence between `tModSuccs M` on `Fin (2 * M)` and the `.rmark` target label
    of `dtRuleOfResidue M hM r hr` in `labelledDT M hM`. -/
theorem tModSuccs_iff_dtNextMod {M : Nat} (hM : 0 < M) {r r' : Nat} (hr : r < 2 * M) :
    r' ∈ tModSuccs M r ↔ r' < 2 * M ∧ r' % M = dtNextMod M r := by
  unfold tModSuccs dtNextMod
  have h2M : 0 < 2 * M := by omega
  by_cases hev : r % 2 = 0
  · simp only [hev, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    have hlt1 : r / 2 < M := by omega
    have h1 : (r / 2) % (2 * M) = r / 2 := Nat.mod_eq_of_lt (by omega)
    have h2 : (r / 2 + M) % (2 * M) = r / 2 + M := Nat.mod_eq_of_lt (by omega)
    have h3 : (r / 2) % M = r / 2 := Nat.mod_eq_of_lt hlt1
    rw [h1, h2, h3]
    constructor
    · rintro (rfl | rfl) <;> refine ⟨by omega, ?_⟩
      · exact Nat.mod_eq_of_lt hlt1
      · rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt hlt1
    · rintro ⟨hr', hmod⟩
      have hdiv : r' % M + M * (r' / M) = r' := Nat.mod_add_div r' M
      have hq : r' / M = 0 ∨ r' / M = 1 := by
        by_cases h0 : r' / M = 0
        · exact Or.inl h0
        · right
          have h1 : 1 ≤ r' / M := Nat.pos_of_ne_zero h0
          have h2 : M * (r' / M) ≤ r' := by omega
          by_cases h1eq : r' / M = 1
          · exact h1eq
          · exfalso
            have hge2 : 2 ≤ r' / M := by omega
            have hle2 : 2 * M ≤ M * (r' / M) := by
              calc 2 * M ≤ (r' / M) * M := Nat.mul_le_mul_right M hge2
                _ = M * (r' / M) := Nat.mul_comm _ _
            omega
      rcases hq with hq | hq
      · left; rw [hq] at hdiv; simp only [Nat.mul_zero, Nat.add_zero] at hdiv; omega
      · right; rw [hq] at hdiv; simp only [Nat.mul_one] at hdiv; omega
  · simp only [hev, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    have hs_eq : (3 * r + 1) / 2 = 3 * (r / 2) + 2 := by omega
    rw [hs_eq]
    let s := 3 * (r / 2) + 2
    change r' = s % (2 * M) ∨ r' = (s + M) % (2 * M) ↔ r' < 2 * M ∧ r' % M = s % M
    have hs_mod : (s % (2 * M)) % M = s % M := by
      have hdm := (Nat.div_add_mod s (2 * M)).symm
      have hdm' : s = s % (2 * M) + M * (2 * (s / (2 * M))) := by
        calc s = (2 * M) * (s / (2 * M)) + s % (2 * M) := hdm
          _ = s % (2 * M) + (2 * M) * (s / (2 * M)) := Nat.add_comm _ _
          _ = s % (2 * M) + M * (2 * (s / (2 * M))) := by ac_rfl
      have h2 := congrArg (· % M) hdm'
      dsimp only at h2
      rw [Nat.add_mul_mod_self_left] at h2
      exact h2.symm
    have hsM_mod : ((s + M) % (2 * M)) % M = s % M := by
      have hdm := (Nat.div_add_mod (s + M) (2 * M)).symm
      have hdm' : s + M = (s + M) % (2 * M) + M * (2 * ((s + M) / (2 * M))) := by
        calc s + M = (2 * M) * ((s + M) / (2 * M)) + (s + M) % (2 * M) := hdm
          _ = (s + M) % (2 * M) + (2 * M) * ((s + M) / (2 * M)) := Nat.add_comm _ _
          _ = (s + M) % (2 * M) + M * (2 * ((s + M) / (2 * M))) := by ac_rfl
      have h1 : (s + M) % M = ((s + M) % (2 * M)) % M := by
        have h2 := congrArg (· % M) hdm'
        dsimp only at h2
        rw [Nat.add_mul_mod_self_left] at h2
        exact h2
      exact h1.symm.trans (Nat.add_mod_right s M)
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Nat.mod_lt _ h2M, hs_mod⟩
      · exact ⟨Nat.mod_lt _ h2M, hsM_mod⟩
    · rintro ⟨hr', hmod⟩
      have hdiv_s := Nat.div_add_mod (s % (2 * M)) M
      have hlt_s := Nat.mod_lt s h2M
      have hqs : (s % (2 * M)) / M = 0 ∨ (s % (2 * M)) / M = 1 := by
        by_cases h0 : (s % (2 * M)) / M = 0
        · exact Or.inl h0
        · right
          have hge1 : 1 ≤ (s % (2 * M)) / M := Nat.pos_of_ne_zero h0
          by_cases h1eq : (s % (2 * M)) / M = 1
          · exact h1eq
          · exfalso
            have hge2 : 2 ≤ (s % (2 * M)) / M := by omega
            have hle2 : 2 * M ≤ M * ((s % (2 * M)) / M) := by
              calc 2 * M ≤ ((s % (2 * M)) / M) * M := Nat.mul_le_mul_right M hge2
                _ = M * ((s % (2 * M)) / M) := Nat.mul_comm _ _
            omega
      have hs_rem : s % (2 * M) = s % M ∨ s % (2 * M) = s % M + M := by
        rcases hqs with hqs | hqs
        · left; rw [hqs] at hdiv_s; simp only [Nat.mul_zero, Nat.zero_add] at hdiv_s; omega
        · right; rw [hqs] at hdiv_s; simp only [Nat.mul_one] at hdiv_s; omega
      have hsM_rem : (s + M) % (2 * M) = (s % (2 * M) + M) % (2 * M) := by
        have h1 := Nat.add_mod s M (2 * M)
        have h2 := Nat.add_mod (s % (2 * M)) M (2 * M)
        rw [Nat.mod_mod] at h2
        exact h1.trans h2.symm
      have hdiv_r' := Nat.div_add_mod r' M
      have hqr' : r' / M = 0 ∨ r' / M = 1 := by
        by_cases h0 : r' / M = 0
        · exact Or.inl h0
        · right
          have hge1 : 1 ≤ r' / M := Nat.pos_of_ne_zero h0
          by_cases h1eq : r' / M = 1
          · exact h1eq
          · exfalso
            have hge2 : 2 ≤ r' / M := by omega
            have hle2 : 2 * M ≤ M * (r' / M) := by
              calc 2 * M ≤ (r' / M) * M := Nat.mul_le_mul_right M hge2
                _ = M * (r' / M) := Nat.mul_comm _ _
            omega
      have hr'_cases : r' = s % M ∨ r' = s % M + M := by
        rcases hqr' with hqr' | hqr'
        · left; rw [hqr'] at hdiv_r'; simp only [Nat.mul_zero, Nat.zero_add] at hdiv_r'; omega
        · right; rw [hqr'] at hdiv_r'; simp only [Nat.mul_one] at hdiv_r'; omega
      rcases hs_rem with hs0 | hs1
      · rw [hs0] at hsM_rem ⊢
        have hM_lt : (s % M + M) % (2 * M) = s % M + M :=
          Nat.mod_eq_of_lt (by have := Nat.mod_lt s hM; omega)
        rw [hM_lt] at hsM_rem
        rw [hsM_rem]
        exact hr'_cases
      · rw [hs1] at hsM_rem ⊢
        have hM_lt : (s % M + M + M) % (2 * M) = s % M := by
          have : s % M + M + M = s % M + 1 * (2 * M) := by omega
          rw [this, Nat.add_mul_mod_self_right]
          exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt s hM) (by omega))
        rw [hM_lt] at hsM_rem
        rw [hsM_rem]
        exact hr'_cases.symm

theorem tModSuccs_iff_labelledDT {M : Nat} (hM : 0 < M) {r r' : Nat} (hr : r < 2 * M) :
    r' ∈ tModSuccs M r ↔
      r' < 2 * M ∧
        (dtRuleOfResidue M hM r hr).rhs.getLast?.map Prod.snd = some ⟨r' % M, Nat.mod_lt _ hM⟩ := by
  rw [tModSuccs_iff_dtNextMod hM hr]
  unfold dtRuleOfResidue dtNextMod
  by_cases hev : r % 2 = 0
  · have hlt_M : r / 2 < M := by omega
    simp [hev, Fin.ext_iff, eq_comm, Nat.mod_eq_of_lt hlt_M]
  · simp [hev, Fin.ext_iff, eq_comm]

theorem tModSuccs_lt {M : Nat} (hM : 0 < M) {r r' : Nat} (hr' : r' ∈ tModSuccs M r) :
    r' < 2 * M := by
  have h2M : 0 < 2 * M := by omega
  unfold tModSuccs at hr'
  by_cases hev : r % 2 = 0 <;> simp only [hev, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hr' <;>
    rcases hr' with rfl | rfl <;> exact Nat.mod_lt _ h2M

/-- Helper: `r' ∈ tModSuccs M r` implies `2 * r' ≡ 3^(r%2) * r + (r%2) (mod 2 * M)`. -/
theorem tModSuccs_congr {M : Nat} (hM : 0 < M) {r r' : Nat} (hr : r < 2 * M)
    (hr' : r' ∈ tModSuccs M r) :
    (2 * (r' : Int) -
      (((3 ^ (if r % 2 = 0 then 0 else 1) : Nat) : Int) * (r : Int) +
        (if r % 2 = 0 then 0 else 1))) % ((2 * M : Nat) : Int) = 0 := by
  unfold tModSuccs at hr'
  have h2M : (0 : Int) < ((2 * M : Nat) : Int) := by omega
  by_cases hev : r % 2 = 0
  · simp only [hev, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Nat.pow_zero,
      Int.natCast_one, Int.one_mul, Int.add_zero] at hr' ⊢
    rcases hr' with rfl | rfl
    · have hlt : r / 2 < 2 * M := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : 2 * ((r / 2 : Nat) : Int) - (r : Int) = 0 := by omega
      rw [this, Int.zero_emod]
    · have hlt : r / 2 + M < 2 * M := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : 2 * ((r / 2 + M : Nat) : Int) - (r : Int) = ((2 * M : Nat) : Int) := by omega
      rw [this, Int.emod_self]
  · have hod : r % 2 = 1 := by omega
    simp only [hev, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Nat.pow_one] at hr' ⊢
    rcases hr' with rfl | rfl
    · have hmod : ((((3 * r + 1) / 2 % (2 * M) : Nat) : Int)) =
          (((3 * r + 1) / 2 : Nat) : Int) % ((2 * M : Nat) : Int) :=
        int_natCast_emod ((3 * r + 1) / 2) (2 * M)
      have h2eq : 2 * (((3 * r + 1) / 2 : Nat) : Int) = ((3 : Nat) : Int) * (r : Int) + 1 := by
        omega
      rw [Int.sub_emod, Int.mul_emod, hmod, Int.emod_emod, ← Int.mul_emod, h2eq, Int.sub_self,
        Int.zero_emod]
    · have hmod : ((((3 * r + 1) / 2 + M) % (2 * M) : Nat) : Int) =
          ((((3 * r + 1) / 2 : Nat) : Int) + (M : Int)) % ((2 * M : Nat) : Int) := by
        rw [int_natCast_emod, Int.natCast_add]
      have h2eq : 2 * ((((3 * r + 1) / 2 : Nat) : Int) + (M : Int)) =
          (((3 : Nat) : Int) * (r : Int) + 1) + ((2 * M : Nat) : Int) := by
        omega
      rw [Int.sub_emod, Int.mul_emod, hmod, Int.emod_emod, ← Int.mul_emod, h2eq, int_add_emod_self,
        Int.sub_self, Int.zero_emod]

/-- Core Terras modular propagation lemma for ANY `M > 0`:
    along a directed cycle `cycle` in `tModSuccs M`, `x₀ := periodicPoint (cycle.map parity) hw`
    satisfies `2 * Δ_{i+1} ≡ 3^{b_i} * Δ_i (mod 2 * M)`. -/
theorem cycle_pow2_divides_delta (M : Nat) (hM : 0 < M) (cycle : List Nat)
    (hw : 0 < cycle.length)
    (hmem : ∀ r ∈ cycle, r < 2 * M)
    (hstep : ∀ i (hi : i < cycle.length),
      cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) ∈ tModSuccs M (cycle[i]'hi)) :
    let w := cycle.map (fun r => decide (r % 2 = 1))
    let hw' : 0 < w.length := by simpa [w] using hw
    let x₀ := periodicPoint w hw'
    let Δ : Nat → Int := fun i =>
      (iterTQ2 i x₀).p - (cycle[i % cycle.length]'(Nat.mod_lt _ hw) : Int) * (x₀.q : Int)
    (∀ i, (2 : Int) ∣ Δ i) ∧
    (∀ i, ((2 * M : Nat) : Int) ∣
      (2 * Δ (i + 1) -
        ((3 ^ (if (cycle[i % cycle.length]'(Nat.mod_lt _ hw)) % 2 = 0 then 0 else 1) : Nat) : Int) * Δ i)) := by
  intro w hw' x₀ Δ
  have hper_x := periodicPoint_periodic w hw'
  have hlen_w : w.length = cycle.length := List.length_map _ _
  have hx_mod_k : ∀ i, iterTQ2 i x₀ = iterTQ2 (i % cycle.length) x₀ := by
    intro i
    have hper' : iterTQ2 w.length x₀ = x₀ := hper_x
    rw [hlen_w] at hper'
    exact iterTQ2_mod_period hw hper' i
  have hpar_all : ∀ i,
      q2Even (iterTQ2 i x₀) = decide ((cycle[i % cycle.length]'(Nat.mod_lt _ hw)) % 2 = 0) := by
    intro i
    rw [hx_mod_k i]
    have him : i % cycle.length < w.length := by rw [hlen_w]; exact Nat.mod_lt _ hw
    have hp := periodicPoint_parity w hw' (i % cycle.length) him
    have hw_get : w[i % cycle.length]'him =
        decide ((cycle[i % cycle.length]'(Nat.mod_lt _ hw)) % 2 = 1) := by
      simp [w, List.getElem_map]
    rw [hw_get] at hp
    rw [hp]
    cases hrem : (cycle[i % cycle.length]'(Nat.mod_lt _ hw)) % 2 with
    | zero => decide
    | succ k =>
      have hlt : (cycle[i % cycle.length]'(Nat.mod_lt _ hw)) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hk0 : k = 0 := by omega
      subst hk0
      decide
  have hdvd2 : ∀ i, (2 : Int) ∣ Δ i := by
    intro i
    have hp := hpar_all i
    unfold q2Even at hp
    have hq_odd := x₀.hq
    have hxp_mod : (iterTQ2 i x₀).p % 2 =
        ((cycle[i % cycle.length]'(Nat.mod_lt _ hw) % 2 : Nat) : Int) := by
      by_cases hev : (cycle[i % cycle.length]'(Nat.mod_lt _ hw)) % 2 = 0
      · simp only [hev] at hp
        have hp' : (iterTQ2 i x₀).p % 2 = 0 := decide_eq_true_eq.mp hp
        omega
      · have hod : (cycle[i % cycle.length]'(Nat.mod_lt _ hw)) % 2 = 1 := by omega
        simp only [hod] at hp
        have hp' : (iterTQ2 i x₀).p % 2 ≠ 0 := by
          intro h0; simp [h0] at hp
        omega
    have hmod2 : Δ i % 2 = 0 := by
      dsimp [Δ]
      rw [Int.sub_emod, hxp_mod, Int.mul_emod, show (x₀.q : Int) % 2 = 1 by omega, Int.mul_one,
        Int.emod_emod]
      omega
    exact ⟨Δ i / 2, by omega⟩
  refine ⟨hdvd2, fun i => ?_⟩
  let im := i % cycle.length
  have him : im < cycle.length := Nat.mod_lt _ hw
  have hi1_mod : (i + 1) % cycle.length = (im + 1) % cycle.length := by
    rw [Nat.add_mod]; simp [im]
  have hr_lt : cycle[im]'him < 2 * M := hmem _ (List.getElem_mem him)
  have hr_succ : cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) ∈ tModSuccs M (cycle[im]'him) := by
    have hs := hstep im him
    simpa [hi1_mod] using hs
  have hcongr := tModSuccs_congr hM hr_lt hr_succ
  have hstep_x := tq2_step_identity (iterTQ2 i x₀)
  have hden_x : (iterTQ2 i x₀).q = x₀.q := iterTQ2_den_eq i x₀
  rw [hden_x, ← iterTQ2_succ_right] at hstep_x
  have hx_par_iff : ((iterTQ2 i x₀).p % 2 = 0) ↔ (cycle[im]'him) % 2 = 0 := by
    have hp := hpar_all i
    unfold q2Even at hp
    simpa [im] using congrArg (· = true) hp
  have hb_eq : (if (iterTQ2 i x₀).p % 2 = 0 then 0 else 1) =
      (if (cycle[im]'him) % 2 = 0 then 0 else 1) := by
    by_cases h : (cycle[im]'him) % 2 = 0
    · simp [hx_par_iff.mpr h, h]
    · have h' : (iterTQ2 i x₀).p % 2 ≠ 0 := fun hx => h (hx_par_iff.mp hx)
      simp [h, h']
  have hb_eq2 : (if (iterTQ2 i x₀).p % 2 = 0 then (0 : Int) else (x₀.q : Int)) =
      (x₀.q : Int) * (if (cycle[im]'him) % 2 = 0 then 0 else 1) := by
    by_cases h : (cycle[im]'him) % 2 = 0
    · simp [hx_par_iff.mpr h, h]
    · have h' : (iterTQ2 i x₀).p % 2 ≠ 0 := fun hx => h (hx_par_iff.mp hx)
      simp [h, h']
  rw [hb_eq, hb_eq2] at hstep_x
  let b := if (cycle[im]'him) % 2 = 0 then 0 else 1
  have hdiff_eq :
      2 * Δ (i + 1) - ((3 ^ b : Nat) : Int) * Δ i =
        -((x₀.q : Int) * (2 * (cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) : Int) -
          (((3 ^ b : Nat) : Int) * (cycle[im]'him : Int) + (if (cycle[im]'him) % 2 = 0 then 0 else 1)))) := by
    have hc3 : ((3 ^ if (cycle[i % cycle.length]'(Nat.mod_lt _ hw)) % 2 = 0 then 0 else 1 : Nat) : Int) * (iterTQ2 i x₀).p =
        ((3 ^ b : Nat) : Int) * (iterTQ2 i x₀).p := rfl
    have hstep_x' : 2 * (iterTQ2 (i + 1) x₀).p =
        ((3 ^ b : Nat) : Int) * (iterTQ2 i x₀).p + (x₀.q : Int) * (if (cycle[im]'him) % 2 = 0 then 0 else 1) := by
      by_cases hpar : (cycle[im]'him) % 2 = 0 <;> simp [b, hpar] at hstep_x ⊢ <;> exact hstep_x
    dsimp [Δ, im, b]
    rw [Int.mul_sub, Int.mul_sub, hstep_x']
    have hc1 : 2 * ((cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) : Int) * (x₀.q : Int)) =
        (x₀.q : Int) * (2 * (cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) : Int)) := by ac_rfl
    have hc2 : ((3 ^ b : Nat) : Int) * ((cycle[i % cycle.length]'(Nat.mod_lt _ hw) : Int) * (x₀.q : Int)) =
        (x₀.q : Int) * (((3 ^ b : Nat) : Int) * (cycle[i % cycle.length]'(Nat.mod_lt _ hw) : Int)) := by ac_rfl
    rw [hc1, hc2]
    rw [Int.mul_sub, Int.mul_add]
    by_cases hpar : (cycle[im]'him) % 2 = 0
    · simp only [b, hpar, ↓reduceIte, Nat.pow_zero, Int.natCast_one, Int.one_mul, Int.mul_zero,
        Int.add_zero] at hstep_x' ⊢
      have him_eq : cycle[i % cycle.length]'(Nat.mod_lt _ hw) = cycle[im]'him := rfl
      omega
    · simp only [b, hpar, ↓reduceIte, Nat.pow_one, Int.mul_one] at hstep_x' ⊢
      have him_eq : cycle[i % cycle.length]'(Nat.mod_lt _ hw) = cycle[im]'him := rfl
      have hc3 : (3 : Int) * ((iterTQ2 i x₀).p - (cycle[i % cycle.length]'(Nat.mod_lt _ hw) : Int) * (x₀.q : Int)) =
          ((3 : Nat) : Int) * (iterTQ2 i x₀).p - (x₀.q : Int) * (((3 : Nat) : Int) * (cycle[i % cycle.length]'(Nat.mod_lt _ hw) : Int)) := by
        rw [Int.mul_sub]
        congr 1
        have h3c : ((3 : Nat) : Int) = 3 := rfl
        rw [h3c]
        ac_rfl
      omega
  rw [hdiff_eq]
  have hdvd_congr : ((2 * M : Nat) : Int) ∣
      (2 * (cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) : Int) -
        (((3 ^ b : Nat) : Int) * (cycle[im]'him : Int) + (if (cycle[im]'him) % 2 = 0 then 0 else 1))) := by
    have hmod_z : (2 * (cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) : Int) -
        (((3 ^ b : Nat) : Int) * (cycle[im]'him : Int) + (if (cycle[im]'him) % 2 = 0 then 0 else 1))) %
        ((2 * M : Nat) : Int) = 0 := hcongr
    have hrem := Int.emod_add_ediv (2 * (cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) : Int) -
      (((3 ^ b : Nat) : Int) * (cycle[im]'him : Int) + (if (cycle[im]'him) % 2 = 0 then 0 else 1)))
      ((2 * M : Nat) : Int)
    rw [hmod_z, Int.zero_add] at hrem
    exact ⟨_ / ((2 * M : Nat) : Int), hrem.symm⟩
  rcases hdvd_congr with ⟨t, ht⟩
  refine ⟨-((x₀.q : Int) * t), ?_⟩
  calc -((x₀.q : Int) * (2 * (cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) : Int) -
          (((3 ^ b : Nat) : Int) * (cycle[im]'him : Int) +
            if (cycle[im]'him) % 2 = 0 then 0 else 1)))
      = -((x₀.q : Int) * (((2 * M : Nat) : Int) * t)) := by rw [ht]
    _ = -((((2 * M : Nat) : Int) * ((x₀.q : Int) * t))) := by
          rw [Int.mul_comm (x₀.q : Int), Int.mul_assoc, Int.mul_comm t (x₀.q : Int)]
    _ = ((2 * M : Nat) : Int) * -((x₀.q : Int) * t) := Int.neg_mul_eq_mul_neg _ _

private theorem nat_pow2_dvd_mul_odd {a t : Nat} {z : Int} (ht_odd : t % 2 = 1)
    (hdvd : ((2 ^ a : Nat) : Int) ∣ (t : Int) * z) :
    ((2 ^ a : Nat) : Int) ∣ z := by
  induction a generalizing z with
  | zero => simp only [Nat.pow_zero, Int.natCast_one]; exact Int.one_dvd z
  | succ a ih =>
    rcases hdvd with ⟨q, hq⟩
    have h2 : ((2 ^ (a + 1) : Nat) : Int) = 2 * ((2 ^ a : Nat) : Int) := by
      rw [Nat.pow_succ, Int.natCast_mul, Int.mul_comm]; rfl
    rw [h2] at hq
    have hz_even : z % 2 = 0 := by
      have htZ : (t : Int) % 2 = 1 := by omega
      have hmod : ((t : Int) * z) % 2 = 0 := by
        rw [hq, Int.mul_assoc, Int.mul_emod_right]
      rw [Int.mul_emod, htZ] at hmod
      omega
    let z2 := z / 2
    have hz2 : z = 2 * z2 := by omega
    rw [hz2] at hq
    have hq' : (t : Int) * z2 = ((2 ^ a : Nat) : Int) * q := by
      have hmul2 : 2 * ((t : Int) * z2) = 2 * (((2 ^ a : Nat) : Int) * q) := by
        calc 2 * ((t : Int) * z2) = (t : Int) * (2 * z2) := by ac_rfl
          _ = (2 * ((2 ^ a : Nat) : Int)) * q := hq
          _ = 2 * (((2 ^ a : Nat) : Int) * q) := by ac_rfl
      omega
    obtain ⟨u, hu⟩ := ih ⟨q, hq'⟩
    exact ⟨u, by rw [hz2, hu, h2]; ac_rfl⟩

theorem cycle_pow2_dvd_lift (M : Nat) (hM : 0 < M) (cycle : List Nat) (hw : 0 < cycle.length)
    (hmem : ∀ r ∈ cycle, r < 2 * M)
    (hstep : ∀ i (hi : i < cycle.length),
      cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) ∈ tModSuccs M (cycle[i]'hi))
    (t : Nat) (ht_dvd : 2 ^ t ∣ 2 * M) :
    let w := cycle.map (fun r => decide (r % 2 = 1))
    let hw' : 0 < w.length := by simpa [w] using hw
    let x₀ := periodicPoint w hw'
    ∀ i : Nat, ((2 ^ t : Nat) : Int) ∣
      ((iterTQ2 i x₀).p - (cycle[i % cycle.length]'(Nat.mod_lt _ hw) : Int) * (x₀.q : Int)) := by
  intro w hw' x₀
  have hcore := cycle_pow2_divides_delta M hM cycle hw hmem hstep
  dsimp only at hcore
  induction t with
  | zero =>
    intro i
    simp only [Nat.pow_zero, Int.natCast_one]
    exact Int.one_dvd _
  | succ t ih =>
    have ht_dvd_prev : 2 ^ t ∣ 2 * M :=
      Nat.dvd_trans ⟨2, by rw [Nat.pow_succ]⟩ ht_dvd
    have ih' := ih ht_dvd_prev
    intro i
    have hdvd_i1 : ((2 ^ (t + 1) : Nat) : Int) ∣
        2 * ((iterTQ2 (i + 1) x₀).p -
          (cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) : Int) * (x₀.q : Int)) := by
      rcases ih' (i + 1) with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      calc 2 * ((iterTQ2 (i + 1) x₀).p -
            (cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) : Int) * (x₀.q : Int))
          = 2 * (((2 ^ t : Nat) : Int) * q) := by rw [hq]
        _ = (2 * ((2 ^ t : Nat) : Int)) * q := (Int.mul_assoc _ _ _).symm
        _ = (((2 ^ t : Nat) : Int) * 2) * q := by rw [Int.mul_comm 2 ((2 ^ t : Nat) : Int)]
        _ = ((2 ^ (t + 1) : Nat) : Int) * q := by rw [Nat.pow_succ, Int.natCast_mul]; rfl
    have hdvd_2M : ((2 ^ (t + 1) : Nat) : Int) ∣ ((2 * M : Nat) : Int) := by
      rcases ht_dvd with ⟨u, hu⟩
      exact ⟨(u : Int), by rw [hu, Int.natCast_mul]⟩
    have hdvd_diff := Int.dvd_trans hdvd_2M (hcore.2 i)
    have hdvd_3Δ : ((2 ^ (t + 1) : Nat) : Int) ∣
        ((3 ^ (if (cycle[i % cycle.length]'(Nat.mod_lt _ hw)) % 2 = 0 then 0 else 1) : Nat) : Int) *
          ((iterTQ2 i x₀).p -
            (cycle[i % cycle.length]'(Nat.mod_lt _ hw) : Int) * (x₀.q : Int)) := by
      rcases hdvd_i1 with ⟨q1, hq1⟩
      rcases hdvd_diff with ⟨q2, hq2⟩
      refine ⟨q1 - q2, ?_⟩
      change 2 * ((iterTQ2 (i + 1) x₀).p - (cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) : Int) * (x₀.q : Int)) -
        ((3 ^ (if (cycle[i % cycle.length]'(Nat.mod_lt _ hw)) % 2 = 0 then 0 else 1) : Nat) : Int) *
          ((iterTQ2 i x₀).p - (cycle[i % cycle.length]'(Nat.mod_lt _ hw) : Int) * (x₀.q : Int)) =
        ((2 ^ (t + 1) : Nat) : Int) * q2 at hq2
      have hdiff : ((3 ^ (if (cycle[i % cycle.length]'(Nat.mod_lt _ hw)) % 2 = 0 then 0 else 1) : Nat) : Int) *
            ((iterTQ2 i x₀).p - (cycle[i % cycle.length]'(Nat.mod_lt _ hw) : Int) * (x₀.q : Int)) =
          ((2 ^ (t + 1) : Nat) : Int) * q1 - ((2 ^ (t + 1) : Nat) : Int) * q2 := by omega
      rw [hdiff, Int.mul_sub]
    have h3_odd : (3 ^ (if (cycle[i % cycle.length]'(Nat.mod_lt _ hw)) % 2 = 0 then 0 else 1)) % 2 = 1 :=
      nat_pow_odd (by decide)
    exact nat_pow2_dvd_mul_odd h3_odd hdvd_3Δ

/-- **A1 (`rational_cycle_realization_pow2`)**:
    For every `a : Nat` (`M := 2 ^ a`, `2 * M = 2 ^ (a + 1)`) and every non-empty directed cycle
    `cycle` in `tModSuccs M`, `x₀ := periodicPoint (cycle.map parity) hw` realizes `cycle`
    exactly on `ℚ ∩ ℤ_(2)` (`OddDenRat`):
    1. `iterTQ2 cycle.length x₀ = x₀`,
    2. `∀ i < cycle.length, q2ModEq (2 * M) (iterTQ2 i x₀) cycle[i]`,
    3. `∀ i < cycle.length, q2Even (iterTQ2 i x₀) = decide (cycle[i] % 2 = 0)`. -/
theorem rational_cycle_realization_pow2 (a : Nat) (cycle : List Nat) (hw : 0 < cycle.length)
    (hmem : ∀ r ∈ cycle, r < 2 * 2 ^ a)
    (hstep : ∀ i (hi : i < cycle.length),
      cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) ∈ tModSuccs (2 ^ a) (cycle[i]'hi)) :
    let M := 2 ^ a
    let w := cycle.map (fun r => decide (r % 2 = 1))
    let hw' : 0 < w.length := by simpa [w] using hw
    let x₀ := periodicPoint w hw'
    iterTQ2 cycle.length x₀ = x₀ ∧
    (∀ i (hi : i < cycle.length), q2ModEq (2 * M) (iterTQ2 i x₀) (cycle[i]'hi)) ∧
    (∀ i (hi : i < cycle.length), q2Even (iterTQ2 i x₀) = decide ((cycle[i]'hi) % 2 = 0)) := by
  intro M w hw' x₀
  have hlen_w : w.length = cycle.length := List.length_map _ _
  have hM : 0 < M := Nat.pow_pos (by decide)
  have h2M_pow : 2 * M = 2 ^ (a + 1) := by
    dsimp [M]; rw [Nat.pow_succ, Nat.mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · simpa [hlen_w] using periodicPoint_periodic w hw'
  · intro i hi
    have hdvd := cycle_pow2_dvd_lift M hM cycle hw hmem hstep (a + 1)
      (by rw [h2M_pow]; exact Nat.dvd_refl _) i
    rw [← h2M_pow] at hdvd
    unfold q2ModEq
    rw [iterTQ2_den_eq]
    rcases hdvd with ⟨q, hq⟩
    have hmod_i : i % cycle.length = i := Nat.mod_eq_of_lt hi
    simp only [hmod_i] at hq
    rw [hq, Int.mul_emod_right]
  · intro i hi
    have him : i < w.length := by rw [hlen_w]; exact hi
    have hp := periodicPoint_parity w hw' i him
    have hget : w[i]'him = decide ((cycle[i]'hi) % 2 = 1) := by simp [w, List.getElem_map]
    rw [hget] at hp
    rw [hp]
    by_cases hev : (cycle[i]'hi) % 2 = 0
    · simp [hev]
    · have hod : (cycle[i]'hi) % 2 = 1 := by omega
      simp [hod]

/-! ## Section 3: A2 (`No-Go #9`) — `VT_Q2`, Strict Mod Rank, Stage 13 Connection, & Impossibility -/

/-- Existence of a non-empty `X`-avoiding directed cycle in `tModSuccs M`. -/
def HasCycleAvoid (M : Nat) (X : Nat → Bool) : Prop :=
  ∃ c : List Nat, ∃ hc : 0 < c.length,
    (∀ r ∈ c, r < 2 * M ∧ X r = false) ∧
    (∀ i (hi : i < c.length),
      c[(i + 1) % c.length]'(Nat.mod_lt _ hc) ∈ tModSuccs M (c[i]'hi))

/-- 2-adic rational visitation theorem `VT(X)` on `ℚ ∩ ℤ_(2)` (`OddDenRat`) at modulus `2 * M`. -/
def VT_Q2 (M : Nat) (X : Nat → Bool) : Prop :=
  ∀ x : OddDenRat, ∃ k : Nat, X (q2Residue (2 * M) (iterTQ2 k x)) = true

/-- Strict decreasing rank on `X`-avoiding transitions of `tModSuccs M`. -/
def ValidStrictModRank (M : Nat) (X : Nat → Bool) (rank : Nat → Nat) : Prop :=
  ∀ r, r < 2 * M → X r = false →
    ∀ r' ∈ tModSuccs M r, X r' = false → rank r' < rank r

/-- Decidable finite checker for `ValidStrictModRank M X rank`. -/
def checkStrictModRank (M : Nat) (X : Nat → Bool) (rank : Nat → Nat) : Bool :=
  (List.range (2 * M)).all fun r =>
    if X r then true
    else (tModSuccs M r).all fun r' =>
      if X r' then true
      else decide (rank r' < rank r)

theorem checkStrictModRank_spec (M : Nat) (X : Nat → Bool) (rank : Nat → Nat) :
    checkStrictModRank M X rank = true ↔ ValidStrictModRank M X rank := by
  unfold checkStrictModRank ValidStrictModRank
  rw [List.all_eq_true]
  constructor
  · intro h r hr hXr r' hr' hXr'
    have h1 := h r (List.mem_range.mpr hr)
    simp only [hXr, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
    have h2 := h1 r' hr'
    simpa [hXr'] using h2
  · intro h r hr
    have hr_lt := List.mem_range.mp hr
    by_cases hXr : X r = true
    · simp [hXr]
    · have hXrf : X r = false := Bool.eq_false_iff.mpr hXr
      simp only [hXrf, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
      intro r' hr'
      by_cases hXr' : X r' = true
      · simp [hXr']
      · have hXr'f : X r' = false := Bool.eq_false_iff.mpr hXr'
        simpa [hXr'f] using h r hr_lt hXrf r' hr' hXr'f

theorem q2Residue_TQ2_mem_tModSuccs {M : Nat} (hM : 0 < M) {x : OddDenRat}
    (hgcd : Nat.gcd x.q (2 * M) = 1) :
    q2Residue (2 * M) (TQ2 x) ∈ tModSuccs M (q2Residue (2 * M) x) := by
  have h2M : 0 < 2 * M := by omega
  let r := q2Residue (2 * M) x
  let r' := q2Residue (2 * M) (TQ2 x)
  have hr : r < 2 * M := q2Residue_lt h2M x
  have hr' : r' < 2 * M := q2Residue_lt h2M (TQ2 x)
  have hmod_x := q2ModEq_q2Residue h2M hgcd
  have hden : (TQ2 x).q = x.q := tq2_den_eq x
  have hgcd' : Nat.gcd (TQ2 x).q (2 * M) = 1 := hden ▸ hgcd
  have hmod_Tx := q2ModEq_q2Residue h2M hgcd'
  have hev_x : q2Even x = decide (r % 2 = 0) := q2ModEq_even ⟨M, rfl⟩ hmod_x
  unfold q2ModEq at hmod_x hmod_Tx
  rw [hden] at hmod_Tx
  have h2M_Z : (0 : Int) < ((2 * M : Nat) : Int) := by omega
  have hx_cong : x.p % ((2 * M : Nat) : Int) =
      ((r : Int) * (x.q : Int)) % ((2 * M : Nat) : Int) :=
    (int_emod_eq_iff_sub_emod_zero h2M_Z).mp hmod_x
  have hTx_cong : (TQ2 x).p % ((2 * M : Nat) : Int) =
      ((r' : Int) * (x.q : Int)) % ((2 * M : Nat) : Int) :=
    (int_emod_eq_iff_sub_emod_zero h2M_Z).mp hmod_Tx
  have hstep := tq2_step_identity x
  have hb_eq : (if x.p % 2 = 0 then 0 else 1) = (if r % 2 = 0 then 0 else 1) := by
    unfold q2Even at hev_x
    by_cases h : r % 2 = 0
    · have hx0 : x.p % 2 = 0 := by simpa [h] using hev_x
      simp [h, hx0]
    · have hx1 : x.p % 2 ≠ 0 := by simpa [h] using hev_x
      simp [h, hx1]
  have hb_eq2 : (if x.p % 2 = 0 then (0 : Int) else (x.q : Int)) =
      (x.q : Int) * (if r % 2 = 0 then 0 else 1) := by
    unfold q2Even at hev_x
    by_cases h : r % 2 = 0
    · have hx0 : x.p % 2 = 0 := by simpa [h] using hev_x
      simp [h, hx0]
    · have hx1 : x.p % 2 ≠ 0 := by simpa [h] using hev_x
      simp [h, hx1]
  rw [hb_eq, hb_eq2] at hstep
  let b := if r % 2 = 0 then 0 else 1
  have hmul_q : ((2 * (r' : Int) - (((3 ^ b : Nat) : Int) * (r : Int) +
      (if r % 2 = 0 then 0 else 1))) * (x.q : Int)) % ((2 * M : Nat) : Int) = 0 := by
    rw [Int.sub_mul, int_emod_eq_iff_sub_emod_zero h2M_Z]
    have hL : ((2 * (r' : Int)) * (x.q : Int)) % ((2 * M : Nat) : Int) =
        (2 * (TQ2 x).p) % ((2 * M : Nat) : Int) := by
      rw [Int.mul_assoc, Int.mul_emod, ← hTx_cong, ← Int.mul_emod]
    have hR : ((((3 ^ b : Nat) : Int) * (r : Int) + (if r % 2 = 0 then 0 else 1)) * (x.q : Int)) %
          ((2 * M : Nat) : Int) =
        (((3 ^ b : Nat) : Int) * x.p + (x.q : Int) * (if r % 2 = 0 then 0 else 1)) %
          ((2 * M : Nat) : Int) := by
      rw [Int.add_mul, Int.add_emod]
      have h1 : ((((3 ^ b : Nat) : Int) * (r : Int)) * (x.q : Int)) % ((2 * M : Nat) : Int) =
          (((3 ^ b : Nat) : Int) * x.p) % ((2 * M : Nat) : Int) := by
        rw [Int.mul_assoc, Int.mul_emod, ← hx_cong, ← Int.mul_emod]
      have h2 : (if r % 2 = 0 then (0 : Int) else 1) * (x.q : Int) =
          (x.q : Int) * (if r % 2 = 0 then 0 else 1) := Int.mul_comm _ _
      rw [h1, h2, ← Int.add_emod]
    rw [hL, hR]
    have hstep' : 2 * (TQ2 x).p =
        ((3 ^ b : Nat) : Int) * x.p + (x.q : Int) * (if r % 2 = 0 then 0 else 1) := by
      dsimp [b]
      by_cases hpar : r % 2 = 0
      · simp [hpar] at hstep ⊢; exact hstep
      · simp [hpar] at hstep ⊢; exact hstep
    rw [hstep']
  obtain ⟨_, hinv⟩ := modInv_spec h2M hgcd
  have hinvZ : ((x.q : Int) * (modInv x.q (2 * M) : Int)) % ((2 * M : Nat) : Int) =
      (1 : Int) % ((2 * M : Nat) : Int) := by
    rw [← Int.natCast_mul, ← int_natCast_emod, hinv, int_natCast_emod, Int.natCast_one]
  have hcancel : (2 * (r' : Int) - (((3 ^ b : Nat) : Int) * (r : Int) +
      (if r % 2 = 0 then 0 else 1))) % ((2 * M : Nat) : Int) = 0 := by
    let D := 2 * (r' : Int) - (((3 ^ b : Nat) : Int) * (r : Int) + (if r % 2 = 0 then 0 else 1))
    change (D * (x.q : Int)) % ((2 * M : Nat) : Int) = 0 at hmul_q
    have hD1 : (D * ((x.q : Int) * (modInv x.q (2 * M) : Int))) % ((2 * M : Nat) : Int) = 0 := by
      rw [← Int.mul_assoc, Int.mul_emod, hmul_q, Int.zero_mul, Int.zero_emod]
    rw [Int.mul_emod, hinvZ, ← Int.mul_emod] at hD1
    rw [Int.mul_one] at hD1
    exact hD1
  rw [tModSuccs_iff_dtNextMod hM hr]
  refine ⟨hr', ?_⟩
  unfold dtNextMod
  by_cases hev : r % 2 = 0
  · simp only [b, hev, ↓reduceIte] at hcancel ⊢
    have hrem := Int.emod_add_ediv (2 * (r' : Int) - (r : Int)) ((2 * M : Nat) : Int)
    have hcancel' : (2 * (r' : Int) - (r : Int)) % ((2 * M : Nat) : Int) = 0 := by
      simpa using hcancel
    rw [hcancel', Int.zero_add] at hrem
    let t := (2 * (r' : Int) - (r : Int)) / ((2 * M : Nat) : Int)
    have ht : 2 * (r' : Int) - (r : Int) = ((2 * M : Nat) : Int) * t := hrem.symm
    have h2M_Z : ((2 * M : Nat) : Int) = 2 * (M : Int) := by rw [Int.natCast_mul]; rfl
    rw [h2M_Z, Int.mul_assoc] at ht
    have hr_div : (r : Int) = 2 * ((r / 2 : Nat) : Int) := by omega
    have hM_dvd : ((r' : Int) - ((r / 2 : Nat) : Int)) % (M : Int) = 0 := by
      have h1 : (r' : Int) - ((r / 2 : Nat) : Int) = (M : Int) * t := by omega
      rw [h1, Int.mul_emod_right]
    have hmod_eq := (int_emod_eq_iff_sub_emod_zero (by omega : (0 : Int) < (M : Int))).mp hM_dvd
    rw [← int_natCast_emod r' M, ← int_natCast_emod (r / 2) M] at hmod_eq
    exact Int.ofNat.inj hmod_eq
  · have hod : r % 2 = 1 := by omega
    simp only [b, hev, ↓reduceIte] at hcancel ⊢
    have hrem := Int.emod_add_ediv (2 * (r' : Int) - (3 * (r : Int) + 1)) ((2 * M : Nat) : Int)
    have hcancel' : (2 * (r' : Int) - (3 * (r : Int) + 1)) % ((2 * M : Nat) : Int) = 0 := by
      simpa using hcancel
    rw [hcancel', Int.zero_add] at hrem
    let t := (2 * (r' : Int) - (3 * (r : Int) + 1)) / ((2 * M : Nat) : Int)
    have ht : 2 * (r' : Int) - (3 * (r : Int) + 1) = ((2 * M : Nat) : Int) * t := hrem.symm
    have h2M_Z : ((2 * M : Nat) : Int) = 2 * (M : Int) := by rw [Int.natCast_mul]; rfl
    rw [h2M_Z, Int.mul_assoc] at ht
    have hr_div : 3 * (r : Int) + 1 = 2 * ((3 * (r / 2) + 2 : Nat) : Int) := by omega
    have hM_dvd : ((r' : Int) - ((3 * (r / 2) + 2 : Nat) : Int)) % (M : Int) = 0 := by
      have h1 : (r' : Int) - ((3 * (r / 2) + 2 : Nat) : Int) = (M : Int) * t := by omega
      rw [h1, Int.mul_emod_right]
    have hmod_eq := (int_emod_eq_iff_sub_emod_zero (by omega : (0 : Int) < (M : Int))).mp hM_dvd
    rw [← int_natCast_emod r' M, ← int_natCast_emod (3 * (r / 2) + 2) M] at hmod_eq
    exact Int.ofNat.inj hmod_eq

/-- Decidable bounded `X`-avoiding path predicate in `tModSuccs M`. -/
def hasAvoidPath (M : Nat) (X : Nat → Bool) : Nat → Nat → Bool
  | 0, r => decide (r < 2 * M) && !X r
  | k + 1, r =>
    decide (r < 2 * M) && !X r &&
      (tModSuccs M r).any (fun r' => hasAvoidPath M X k r')

/-- Longest-path DAG rank on `tModSuccs M` avoiding `X`. -/
def dagRank (M : Nat) (X : Nat → Bool) (r : Nat) : Nat :=
  ((List.range (2 * M)).filter (fun k => hasAvoidPath M X k r)).length

private theorem hasAvoidPath_to_seq (M : Nat) (X : Nat → Bool) (k r : Nat)
    (h : hasAvoidPath M X k r = true) :
    ∃ seq : Nat → Nat, seq 0 = r ∧
      (∀ i ≤ k, seq i < 2 * M ∧ X (seq i) = false) ∧
      (∀ i < k, seq (i + 1) ∈ tModSuccs M (seq i)) := by
  induction k generalizing r with
  | zero =>
    simp only [hasAvoidPath, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    refine ⟨fun _ => r, rfl, fun i hi => ?_, fun i hi => by omega⟩
    exact h
  | succ k ih =>
    simp only [hasAvoidPath, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.any_eq_true] at h
    obtain ⟨⟨hr, hXr⟩, r', hr'_mem, hr'_path⟩ := h
    obtain ⟨seq', h0', hvalid', hsteps'⟩ := ih r' hr'_path
    refine ⟨fun i => match i with | 0 => r | i + 1 => seq' i, rfl, fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => exact ⟨hr, hXr⟩
      | succ i => exact hvalid' i (by omega)
    · cases i with
      | zero => simpa [h0'] using hr'_mem
      | succ i => exact hsteps' i (by omega)

private theorem seq_pigeonhole (N : Nat) (f : Nat → Nat) (hf : ∀ i ≤ N, f i < N) :
    ∃ i j, i < j ∧ j ≤ N ∧ f i = f j := by
  induction N generalizing f with
  | zero =>
    have := hf 0 (Nat.le_refl 0)
    omega
  | succ N ih =>
    classical
    by_cases hex : ∃ i ≤ N, f i = N
    · obtain ⟨i0, hi0_le, hi0_eq⟩ := hex
      by_cases hex2 : ∃ j ≤ N + 1, j ≠ i0 ∧ f j = N
      · obtain ⟨j0, hj0_le, hj0_ne, hj0_eq⟩ := hex2
        by_cases hlt : i0 < j0
        · exact ⟨i0, j0, hlt, hj0_le, hi0_eq.trans hj0_eq.symm⟩
        · exact ⟨j0, i0, by omega, by omega, hj0_eq.trans hi0_eq.symm⟩
      · have hf' : ∀ i ≤ N, (if i < i0 then f i else f (i + 1)) < N := by
          intro i hi
          by_cases hlt : i < i0
          · simp only [hlt, ↓reduceIte]
            have hlt1 := hf i (by omega)
            have hne : f i ≠ N := fun he => hex2 ⟨i, by omega, by omega, he⟩
            omega
          · simp only [hlt, ↓reduceIte]
            have hlt1 := hf (i + 1) (by omega)
            have hne : f (i + 1) ≠ N := fun he => hex2 ⟨i + 1, by omega, by omega, he⟩
            omega
        obtain ⟨a, b, hab, hb, heq⟩ := ih (fun i => if i < i0 then f i else f (i + 1)) hf'
        by_cases ha : a < i0 <;> by_cases hb' : b < i0
        · exact ⟨a, b, hab, by omega, by simpa [ha, hb'] using heq⟩
        · exact ⟨a, b + 1, by omega, by omega, by simpa [ha, hb'] using heq⟩
        · omega
        · exact ⟨a + 1, b + 1, by omega, by omega, by simpa [ha, hb'] using heq⟩
    · have hf' : ∀ i ≤ N, f i < N := by
        intro i hi
        have h1 := hf i (by omega)
        have hne : f i ≠ N := fun he => hex ⟨i, hi, he⟩
        omega
      obtain ⟨a, b, hab, hb, heq⟩ := ih f hf'
      exact ⟨a, b, hab, by omega, heq⟩

private theorem no_avoidPath_of_no_cycle (M : Nat) (X : Nat → Bool)
    (hno : ¬ HasCycleAvoid M X) (r : Nat) :
    hasAvoidPath M X (2 * M) r = false := by
  cases h : hasAvoidPath M X (2 * M) r
  · rfl
  · exfalso
    obtain ⟨seq, _, hvalid, hsteps⟩ := hasAvoidPath_to_seq M X (2 * M) r h
    obtain ⟨i, j, hij, hj, heq⟩ := seq_pigeonhole (2 * M) seq (fun k hk => (hvalid k hk).1)
    let len := j - i
    have hlen : 0 < len := by omega
    let c := (List.range len).map (fun t => seq (i + t))
    have hc_len : c.length = len := by simp [c]
    have hc_pos : 0 < c.length := by rw [hc_len]; exact hlen
    apply hno
    refine ⟨c, hc_pos, ?_, ?_⟩
    · intro x hx
      simp only [c, List.mem_map, List.mem_range] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact hvalid (i + t) (by omega)
    · intro t ht
      have ht' : t < len := by rwa [hc_len] at ht
      have hget_t : c[t]'ht = seq (i + t) := by simp [c]
      have ht1_lt : (t + 1) % c.length < len := by
        rw [hc_len]; exact Nat.mod_lt _ hlen
      have hget_t1 : c[(t + 1) % c.length]'(Nat.mod_lt _ hc_pos) =
          seq (i + (t + 1) % len) := by
        simp [c, hc_len]
      rw [hget_t, hget_t1]
      by_cases hlast : t + 1 < len
      · rw [Nat.mod_eq_of_lt hlast, show i + (t + 1) = (i + t) + 1 by omega]
        exact hsteps (i + t) (by omega)
      · have ht_eq : t + 1 = len := by omega
        rw [ht_eq, Nat.mod_self, Nat.add_zero]
        have hj_eq : i + t + 1 = j := by omega
        rw [heq, ← hj_eq]
        exact hsteps (i + t) (by omega)

private theorem nodup_list_lt_of_strict_subset {l1 l2 : List Nat}
    (hn1 : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2)
    (extra : Nat) (hex_mem : extra ∈ l2) (hex_not : extra ∉ l1) :
    l1.length < l2.length := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => cases hex_mem
    | cons _ _ => simp
  | cons a l1' ih =>
    have hnodup' := List.nodup_cons.mp hn1
    have ha_mem : a ∈ l2 := hsub a (List.mem_cons_self _ _)
    have ha_ne : a ≠ extra := fun he => hex_not (he ▸ List.mem_cons_self _ _)
    let l2' := l2.erase a
    have hlen_l2_sub := List.length_erase_of_mem ha_mem
    have hpos_l2 : 0 < l2.length := List.length_pos_of_mem ha_mem
    have hlen_l2 : l2'.length + 1 = l2.length := by
      dsimp [l2']; omega
    have hsub' : ∀ x ∈ l1', x ∈ l2' := by
      intro x hx
      have hx2 : x ∈ l2 := hsub x (List.mem_cons_of_mem _ hx)
      have hxa : x ≠ a := fun he => hnodup'.1 (he ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr hx2
    have hex_mem' : extra ∈ l2' := (List.mem_erase_of_ne ha_ne.symm).mpr hex_mem
    have hex_not' : extra ∉ l1' := fun h => hex_not (List.mem_cons_of_mem _ h)
    have hlt := ih hnodup'.2 hsub' hex_mem' hex_not'
    simp only [List.length_cons]
    omega

/-- **A2 Characterization of Finite Strict Mod Rank**:
    `¬ HasCycleAvoid M X ↔ ∃ rank, ValidStrictModRank M X rank`. -/
theorem not_hasCycleAvoid_iff_validStrictModRank (M : Nat) (X : Nat → Bool) :
    ¬ HasCycleAvoid M X ↔ ∃ rank : Nat → Nat, ValidStrictModRank M X rank := by
  constructor
  · intro hno
    refine ⟨dagRank M X, fun r hr hXr r' hr'_mem hXr' => ?_⟩
    unfold dagRank
    let Sr := (List.range (2 * M)).filter (fun k => hasAvoidPath M X k r)
    let Sr' := (List.range (2 * M)).filter (fun k => hasAvoidPath M X k r')
    let Sr'_shift := Sr'.map (· + 1)
    have hnodup_range : (List.range (2 * M)).Nodup := List.nodup_range (2 * M)
    have hnodup_Sr' : Sr'.Nodup := hnodup_range.filter _
    have hnodup_shift : Sr'_shift.Nodup :=
      List.Pairwise.map (· + 1) (fun _ _ h heq => h (Nat.succ.inj heq)) hnodup_Sr'
    have hsub : ∀ x ∈ Sr'_shift, x ∈ Sr := by
      intro x hx
      simp only [Sr'_shift, List.mem_map, Sr', List.mem_filter, List.mem_range] at hx
      obtain ⟨k, ⟨hk_lt, hk_path⟩, rfl⟩ := hx
      have hne_last : k + 1 ≠ 2 * M := by
        intro heq
        have hpath_2M : hasAvoidPath M X (2 * M) r = true := by
          rw [← heq]
          simp only [hasAvoidPath, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            List.any_eq_true]
          exact ⟨⟨hr, hXr⟩, r', hr'_mem, hk_path⟩
        have hfalse := no_avoidPath_of_no_cycle M X hno r
        rw [hfalse] at hpath_2M
        cases hpath_2M
      have hk1_lt : k + 1 < 2 * M := by omega
      have hpath_k1 : hasAvoidPath M X (k + 1) r = true := by
        simp only [hasAvoidPath, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          List.any_eq_true]
        exact ⟨⟨hr, hXr⟩, r', hr'_mem, hk_path⟩
      simp only [Sr, List.mem_filter, List.mem_range]
      exact ⟨hk1_lt, hpath_k1⟩
    have h0_mem : 0 ∈ Sr := by
      simp only [Sr, List.mem_filter, List.mem_range]
      refine ⟨by omega, ?_⟩
      simp [hasAvoidPath, hr, hXr]
    have h0_not : 0 ∉ Sr'_shift := by
      simp only [Sr'_shift, List.mem_map]
      rintro ⟨k, _, hk0⟩
      omega
    have hlt := nodup_list_lt_of_strict_subset hnodup_shift hsub 0 h0_mem h0_not
    change Sr'.length < Sr.length
    rw [← List.length_map (f := (· + 1))]
    exact hlt
  · rintro ⟨rank, hrank⟩ ⟨c, hc_pos, hmem, hstep⟩
    have hdrop : ∀ m : Nat, rank (c[m % c.length]'(Nat.mod_lt _ hc_pos)) ≤
        rank (c[0]'hc_pos) - (if m = 0 then 0 else 1) := by
      intro m
      induction m with
      | zero =>
        have h0 : 0 % c.length = 0 := Nat.zero_mod _
        simp [h0]
      | succ m ih =>
        have hm_lt : m % c.length < c.length := Nat.mod_lt _ hc_pos
        have hm1_lt : (m + 1) % c.length < c.length := Nat.mod_lt _ hc_pos
        have hm1_eq : (m + 1) % c.length = (m % c.length + 1) % c.length := by
          have hd1 := Nat.add_mod m 1 c.length
          have hd2 := Nat.add_mod (m % c.length) 1 c.length
          rw [Nat.mod_mod] at hd2
          exact hd1.trans hd2.symm
        have hst := hstep (m % c.length) hm_lt
        have hst' : c[(m + 1) % c.length]'hm1_lt ∈ tModSuccs M (c[m % c.length]'hm_lt) := by
          have hget_eq : c[(m % c.length + 1) % c.length]'(Nat.mod_lt _ hc_pos) =
              c[(m + 1) % c.length]'hm1_lt := by
            congr 1; exact hm1_eq.symm
          rwa [← hget_eq]
        have hmem1 := hmem _ (List.getElem_mem hm_lt)
        have hmem2 := hmem _ (List.getElem_mem hm1_lt)
        have hdec := hrank _ hmem1.1 hmem1.2 _ hst' hmem2.2
        have hsub_eq : rank (c[0]'hc_pos) - (if m + 1 = 0 then 0 else 1) =
            rank (c[0]'hc_pos) - 1 := by simp
        rw [hsub_eq]
        omega
    have h0_le := hdrop c.length
    have hlen_ne : c.length ≠ 0 := by omega
    simp only [Nat.mod_self, hlen_ne, ↓reduceIte] at h0_le
    have hmem0 := hmem _ (List.getElem_mem hc_pos)
    have hst0 := hstep 0 hc_pos
    have hmem1 := hmem _ (List.getElem_mem (Nat.mod_lt (0 + 1) hc_pos))
    have hpos : 0 < rank (c[0]'hc_pos) := by
      have := hrank _ hmem0.1 hmem0.2 _ hst0 hmem1.2
      omega
    omega

/-- **A2a (`vt_q2_iff_no_cycle_pow2`)**:
    For every `a : Nat` (`M := 2 ^ a`) and predicate `X : Nat → Bool`,
    `VT_Q2 M X ↔ ¬ HasCycleAvoid M X`. -/
theorem vt_q2_iff_no_cycle_pow2 (a : Nat) (X : Nat → Bool) :
    VT_Q2 (2 ^ a) X ↔ ¬ HasCycleAvoid (2 ^ a) X := by
  let M := 2 ^ a
  have hM : 0 < M := Nat.pow_pos (by decide)
  have h2M : 0 < 2 * M := by omega
  have h2M_pow : 2 * M = 2 ^ (a + 1) := by
    dsimp [M]; rw [Nat.pow_succ, Nat.mul_comm]
  constructor
  · intro hvt ⟨c, hc_pos, hmem, hstep⟩
    obtain ⟨hper_x, hmod_x, _⟩ :=
      rational_cycle_realization_pow2 a c hc_pos (fun r hr => (hmem r hr).1) hstep
    let w := c.map (fun r => decide (r % 2 = 1))
    have hw' : 0 < w.length := by simpa [w] using hc_pos
    let x₀ := periodicPoint w hw'
    obtain ⟨k, hk⟩ := hvt x₀
    have hper' : iterTQ2 c.length x₀ = x₀ := hper_x
    have hiter_mod : iterTQ2 k x₀ = iterTQ2 (k % c.length) x₀ :=
      iterTQ2_mod_period hc_pos hper' k
    have hkm : k % c.length < c.length := Nat.mod_lt _ hc_pos
    have hgcd : Nat.gcd (iterTQ2 (k % c.length) x₀).q (2 * M) = 1 := by
      rw [iterTQ2_den_eq, h2M_pow]
      exact gcd_odd_pow2 x₀.q (a + 1) x₀.hq
    have hr_lt : c[k % c.length]'hkm < 2 * M := (hmem _ (List.getElem_mem hkm)).1
    have hres_eq : q2Residue (2 * M) (iterTQ2 k x₀) = c[k % c.length]'hkm := by
      rw [hiter_mod]
      exact (q2ModEq_iff_q2Residue h2M hgcd hr_lt).mp (hmod_x (k % c.length) hkm)
    rw [hres_eq] at hk
    have hfalse := (hmem _ (List.getElem_mem hkm)).2
    rw [hk] at hfalse
    cases hfalse
  · intro hno x
    obtain ⟨rank, hrank⟩ := (not_hasCycleAvoid_iff_validStrictModRank M X).mp hno
    have hdesc : ∀ R : Nat, ∀ y : OddDenRat,
        rank (q2Residue (2 * M) y) ≤ R →
        ∃ k : Nat, X (q2Residue (2 * M) (iterTQ2 k y)) = true := by
      intro R
      induction R with
      | zero =>
        intro y hy
        by_cases hXy : X (q2Residue (2 * M) y) = true
        · exact ⟨0, hXy⟩
        · have hXyf : X (q2Residue (2 * M) y) = false := Bool.eq_false_iff.mpr hXy
          by_cases hXTy : X (q2Residue (2 * M) (TQ2 y)) = true
          · exact ⟨1, hXTy⟩
          · exfalso
            have hXTyf : X (q2Residue (2 * M) (TQ2 y)) = false := Bool.eq_false_iff.mpr hXTy
            have hgcd : Nat.gcd y.q (2 * M) = 1 := by
              rw [h2M_pow]; exact gcd_odd_pow2 y.q (a + 1) y.hq
            have hmem_succ := q2Residue_TQ2_mem_tModSuccs hM hgcd
            have hlt := hrank _ (q2Residue_lt h2M y) hXyf _ hmem_succ hXTyf
            omega
      | succ R ih =>
        intro y hy
        by_cases hXy : X (q2Residue (2 * M) y) = true
        · exact ⟨0, hXy⟩
        · have hXyf : X (q2Residue (2 * M) y) = false := Bool.eq_false_iff.mpr hXy
          by_cases hXTy : X (q2Residue (2 * M) (TQ2 y)) = true
          · exact ⟨1, hXTy⟩
          · have hXTyf : X (q2Residue (2 * M) (TQ2 y)) = false := Bool.eq_false_iff.mpr hXTy
            have hgcd : Nat.gcd y.q (2 * M) = 1 := by
              rw [h2M_pow]; exact gcd_odd_pow2 y.q (a + 1) y.hq
            have hmem_succ := q2Residue_TQ2_mem_tModSuccs hM hgcd
            have hlt := hrank _ (q2Residue_lt h2M y) hXyf _ hmem_succ hXTyf
            obtain ⟨k, hk⟩ := ih (TQ2 y) (by omega)
            exact ⟨k + 1, hk⟩
    exact hdesc (rank (q2Residue (2 * M) x)) x (Nat.le_refl _)

/-- **A2 (`vt_q2_iff_validStrictModRank_pow2`)**:
    For `M = 2 ^ a`, `VT_Q2 M X ↔ ∃ rank, ValidStrictModRank M X rank`. -/
theorem vt_q2_iff_validStrictModRank_pow2 (a : Nat) (X : Nat → Bool) :
    VT_Q2 (2 ^ a) X ↔ ∃ rank : Nat → Nat, ValidStrictModRank (2 ^ a) X rank :=
  (vt_q2_iff_no_cycle_pow2 a X).trans (not_hasCycleAvoid_iff_validStrictModRank (2 ^ a) X)

/-- Semantic-mod-`2M` DAG certificate: any finite-state transition refinement over `Fin (2 * M)`
    that simulates all `X`-avoiding transitions of `tModSuccs M` with a strictly decreasing
    finite-state rank (without Archimedean `ℕ⁺` / `.lmark` positivity). -/
structure SemanticModDAGCert (M : Nat) (X : Nat → Bool) where
  Lab : Type
  states : List Lab
  proj : Lab → Nat
  succ : Lab → List Lab
  rank : Lab → Nat
  proj_lt : ∀ q ∈ states, proj q < 2 * M
  sim : ∀ q ∈ states, X (proj q) = false →
    ∀ r' ∈ tModSuccs M (proj q), X r' = false →
      ∃ q' ∈ succ q, q' ∈ states ∧ proj q' = r'
  strict_rank : ∀ q ∈ states, X (proj q) = false →
    ∀ q' ∈ succ q, q' ∈ states → X (proj q') = false → rank q' < rank q

/-- **`No-Go #9` (`nogo9_rank_dag_impossibility`)**:
    Whenever `HasCycleAvoid M X` holds:
    1. No strict mod-`2M` rank `rank : Nat → Nat` satisfies `ValidStrictModRank M X rank`
       (and `checkStrictModRank M X rank = false`),
    2. No semantic-mod-`2M` DAG certificate `SemanticModDAGCert M X` can exist. -/
theorem nogo9_rank_dag_impossibility (M : Nat) (X : Nat → Bool) (hcyc : HasCycleAvoid M X) :
    (∀ rank : Nat → Nat, ¬ ValidStrictModRank M X rank ∧ checkStrictModRank M X rank = false) ∧
    (∀ cert : SemanticModDAGCert M X, ∀ q ∈ cert.states, X (cert.proj q) = false →
      ¬ (∃ c : List Nat, ∃ hc : 0 < c.length,
        (∀ r ∈ c, r < 2 * M ∧ X r = false) ∧
        (∀ i (hi : i < c.length), c[(i + 1) % c.length]'(Nat.mod_lt _ hc) ∈ tModSuccs M (c[i]'hi)) ∧
        c[0]'hc = cert.proj q)) := by
  refine ⟨fun rank => ?_, fun cert q hq _ ⟨c, hc_pos, hmem, hstep, hproj0⟩ => ?_⟩
  · have hnot : ¬ ValidStrictModRank M X rank := by
      intro hrk
      exact (not_hasCycleAvoid_iff_validStrictModRank M X).mpr ⟨rank, hrk⟩ hcyc
    have hfalse : checkStrictModRank M X rank = false := by
      cases h : checkStrictModRank M X rank
      · rfl
      · exact False.elim (hnot ((checkStrictModRank_spec M X rank).mp h))
    exact ⟨hnot, hfalse⟩
  · have hwalk : ∀ m : Nat, ∃ qm ∈ cert.states,
        cert.proj qm = c[m % c.length]'(Nat.mod_lt _ hc_pos) ∧
        cert.rank qm + m ≤ cert.rank q := by
      intro m
      induction m with
      | zero =>
        refine ⟨q, hq, ?_, by omega⟩
        have h0 : 0 % c.length = 0 := Nat.zero_mod _
        rw [← hproj0]
        congr 1
      | succ m ih =>
        obtain ⟨qm, hqm_mem, hqm_proj, hqm_rk⟩ := ih
        have hm_lt : m % c.length < c.length := Nat.mod_lt _ hc_pos
        have hm1_lt : (m + 1) % c.length < c.length := Nat.mod_lt _ hc_pos
        have hm1_eq : (m + 1) % c.length = (m % c.length + 1) % c.length := by
          have hd1 := Nat.add_mod m 1 c.length
          have hd2 := Nat.add_mod (m % c.length) 1 c.length
          rw [Nat.mod_mod] at hd2
          exact hd1.trans hd2.symm
        have hXqm : X (cert.proj qm) = false := by
          rw [hqm_proj]; exact (hmem _ (List.getElem_mem hm_lt)).2
        have hst0 := hstep (m % c.length) hm_lt
        have hst : c[(m + 1) % c.length]'hm1_lt ∈ tModSuccs M (cert.proj qm) := by
          rw [hqm_proj]
          have hget_eq : c[(m % c.length + 1) % c.length]'(Nat.mod_lt _ hc_pos) =
              c[(m + 1) % c.length]'hm1_lt := by
            congr 1; exact hm1_eq.symm
          rwa [← hget_eq]
        have hXsucc : X (c[(m + 1) % c.length]'hm1_lt) = false :=
          (hmem _ (List.getElem_mem hm1_lt)).2
        obtain ⟨qm', hqm'_succ, hqm'_mem, hqm'_proj⟩ :=
          cert.sim qm hqm_mem hXqm _ hst hXsucc
        have hXqm' : X (cert.proj qm') = false := by rw [hqm'_proj]; exact hXsucc
        have hlt := cert.strict_rank qm hqm_mem hXqm qm' hqm'_succ hqm'_mem hXqm'
        exact ⟨qm', hqm'_mem, hqm'_proj, by omega⟩
    obtain ⟨q_end, _, _, hrk_end⟩ := hwalk (cert.rank q + 1)
    omega

theorem nogo9_no_strict_mod_rank_pow2 (a : Nat) (X : Nat → Bool) (hcyc : HasCycleAvoid (2 ^ a) X) :
    ¬ VT_Q2 (2 ^ a) X ∧ (∀ rank : Nat → Nat, ¬ ValidStrictModRank (2 ^ a) X rank) :=
  ⟨fun hvt => (vt_q2_iff_no_cycle_pow2 a X).mp hvt hcyc,
   fun rank => ((nogo9_rank_dag_impossibility (2 ^ a) X hcyc).1 rank).1⟩

/-! ### Stage 13 Concrete Connection: `1/5`, `X_stage13_M8`, `checkNo3Mod4Rank`, and `TOdd8_no1_7` -/

/-- Stage 13 maximal `M = 8` avoidance set `X_max(8) = {6, 12, 14, 15} (mod 16)`. -/
def X_stage13_M8 (n : Nat) : Bool :=
  let r := n % 16
  r == 6 || r == 12 || r == 14 || r == 15

/-- `TOdd8_no1_7` avoidance set `{1, 7} (mod 8) = {1, 7, 9, 15} (mod 16)`. -/
def X_todd8_no1_7 (n : Nat) : Bool :=
  let r := n % 8
  r == 1 || r == 7

/-- Exact rational `1/5 ∈ ℚ ∩ ℤ_(2)`. -/
def oneFifth : OddDenRat := ⟨1, 5, by decide⟩

theorem oneFifth_periodic : iterTQ2 3 oneFifth = oneFifth := by decide

theorem oneFifth_residues_mod16 :
    q2Residue 16 oneFifth = 13 ∧
    q2Residue 16 (TQ2 oneFifth) = 4 ∧
    q2Residue 16 (iterTQ2 2 oneFifth) = 10 := by decide

/-- Witness rank table passing `checkNo3Mod4Rank 8 X_stage13_M8` (`Stage13HumanProofs.lean:1332`),
    even though `{13, 4, 10}` is an active cycle in `tModSuccs 8` avoiding `X_stage13_M8`. -/
def rank_stage13_M8 (n : Nat) : Nat :=
  let r := n % 16
  if r == 7 then 2
  else if r == 3 || r == 11 then 1
  else 0

theorem stage13_M8_checkNo3Mod4Rank :
    checkNo3Mod4Rank 8 X_stage13_M8 rank_stage13_M8 = true := by decide

theorem cycle_13_4_10_valid :
    4 ∈ tModSuccs 8 13 ∧ 10 ∈ tModSuccs 8 4 ∧ 13 ∈ tModSuccs 8 10 := by decide

private theorem cycle_13_4_10_step :
    ∀ i (hi : i < ([13, 4, 10] : List Nat).length),
      ([13, 4, 10] : List Nat)[(i + 1) % ([13, 4, 10] : List Nat).length]'(Nat.mod_lt _ (by decide)) ∈
        tModSuccs 8 (([13, 4, 10] : List Nat)[i]'hi) := by
  intro i hi
  cases i with
  | zero => exact cycle_13_4_10_valid.1
  | succ i =>
    cases i with
    | zero => exact cycle_13_4_10_valid.2.1
    | succ i =>
      cases i with
      | zero => exact cycle_13_4_10_valid.2.2
      | succ _ => exfalso; simp at hi; omega

theorem hasCycleAvoid_stage13_M8 : HasCycleAvoid 8 X_stage13_M8 := by
  refine ⟨[13, 4, 10], by decide, ?_, cycle_13_4_10_step⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> decide

theorem hasCycleAvoid_todd8_no1_7 : HasCycleAvoid 8 X_todd8_no1_7 := by
  refine ⟨[13, 4, 10], by decide, ?_, cycle_13_4_10_step⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> decide

/-- **`one_fifth_avoids_stage13_M8`**:
    `1/5` avoids `X_stage13_M8 = {6, 12, 14, 15}` forever under `iterTQ2`, proving
    `¬ VT_Q2 8 X_stage13_M8` and `¬ ∃ rank, ValidStrictModRank 8 X_stage13_M8 rank`,
    even though `checkNo3Mod4Rank 8 X_stage13_M8 rank_stage13_M8 = true` and `vt_xmax8_convergent`
    hold on `ℕ⁺` via Archimedean `T^2 n < n` descent. -/
theorem one_fifth_avoids_stage13_M8 :
    (∀ k : Nat, X_stage13_M8 (q2Residue 16 (iterTQ2 k oneFifth)) = false) ∧
    ¬ VT_Q2 8 X_stage13_M8 ∧
    checkNo3Mod4Rank 8 X_stage13_M8 rank_stage13_M8 = true ∧
    (∀ rank : Nat → Nat, ¬ ValidStrictModRank 8 X_stage13_M8 rank) := by
  have hres0 : q2Residue 16 (iterTQ2 0 oneFifth) = 13 := oneFifth_residues_mod16.1
  have hres1 : q2Residue 16 (iterTQ2 1 oneFifth) = 4 := oneFifth_residues_mod16.2.1
  have hres2 : q2Residue 16 (iterTQ2 2 oneFifth) = 10 := oneFifth_residues_mod16.2.2
  have havoid : ∀ k : Nat, X_stage13_M8 (q2Residue 16 (iterTQ2 k oneFifth)) = false := by
    intro k
    rw [iterTQ2_mod_period (by decide : 0 < 3) oneFifth_periodic k]
    have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk with h | h | h <;> rw [h]
    · rw [hres0]; decide
    · rw [hres1]; decide
    · rw [hres2]; decide
  refine ⟨havoid, fun hvt => ?_, stage13_M8_checkNo3Mod4Rank,
    fun rank => ((nogo9_rank_dag_impossibility 8 X_stage13_M8 hasCycleAvoid_stage13_M8).1 rank).1⟩
  obtain ⟨k, hk⟩ := hvt oneFifth
  have hf := havoid k
  rw [hk] at hf
  cases hf

/-- **`No-Go #9` applied to `TOdd8_no1_7`**:
    `1/5` avoids `X_todd8_no1_7 = {1, 7} (mod 8)` forever, so `VT_Q2 8 X_todd8_no1_7` is false,
    no `ValidStrictModRank 8 X_todd8_no1_7 rank` exists, and no `SemanticModDAGCert 8 X_todd8_no1_7`
    can certify `TOdd8_no1_7` without `ℕ⁺` / `.lmark` positivity (whereas `todd8_no1_7_convergent`
    and `sn_TOdd8_no1_7` hold on `ℕ⁺`). -/
theorem one_fifth_avoids_todd8_no1_7 :
    (∀ k : Nat, X_todd8_no1_7 (q2Residue 16 (iterTQ2 k oneFifth)) = false) ∧
    ¬ VT_Q2 8 X_todd8_no1_7 ∧
    (∀ rank : Nat → Nat, ¬ ValidStrictModRank 8 X_todd8_no1_7 rank) ∧
    (∀ cert : SemanticModDAGCert 8 X_todd8_no1_7, ∀ q ∈ cert.states,
      cert.proj q = 13 → False) := by
  have hres0 : q2Residue 16 (iterTQ2 0 oneFifth) = 13 := oneFifth_residues_mod16.1
  have hres1 : q2Residue 16 (iterTQ2 1 oneFifth) = 4 := oneFifth_residues_mod16.2.1
  have hres2 : q2Residue 16 (iterTQ2 2 oneFifth) = 10 := oneFifth_residues_mod16.2.2
  have havoid : ∀ k : Nat, X_todd8_no1_7 (q2Residue 16 (iterTQ2 k oneFifth)) = false := by
    intro k
    rw [iterTQ2_mod_period (by decide : 0 < 3) oneFifth_periodic k]
    have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk with h | h | h <;> rw [h]
    · rw [hres0]; decide
    · rw [hres1]; decide
    · rw [hres2]; decide
  refine ⟨havoid, fun hvt => ?_,
    fun rank => ((nogo9_rank_dag_impossibility 8 X_todd8_no1_7 hasCycleAvoid_todd8_no1_7).1 rank).1,
    fun cert q hq hproj => ?_⟩
  · obtain ⟨k, hk⟩ := hvt oneFifth
    have hf := havoid k
    rw [hk] at hf
    cases hf
  · have hno := (nogo9_rank_dag_impossibility 8 X_todd8_no1_7 hasCycleAvoid_todd8_no1_7).2
      cert q hq (by rw [hproj]; decide)
    apply hno
    refine ⟨[13, 4, 10], by decide, ?_, cycle_13_4_10_step, hproj.symm⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide

/-! ## Section 4: A3 (`M = 2 ^ a * 3 ^ b`) Mod-3 Rigidity & `S ≥ 1` Realization -/

private theorem int_mul_eq_self_zero {a : Nat} {z : Int} (ha : 1 < a)
    (heq : (a : Int) * z = z) : z = 0 := by
  have h0 : ((a - 1 : Nat) : Int) * z = 0 := by
    have hsub : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
    rw [hsub, Int.sub_mul, Int.one_mul]
    omega
  rcases Int.mul_eq_zero.mp h0 with h1 | h2
  · omega
  · exact h2

/-- Every all-even periodic orbit of `TQ2` on `OddDenRat` must satisfy `x.p = 0`. -/
theorem all_even_periodic_oddDenRat_eq_zero {x : OddDenRat} {k : Nat} (hk : 0 < k)
    (hper : iterTQ2 k x = x)
    (heven : ∀ i, i < k → q2Even (iterTQ2 i x) = true) :
    x.p = 0 := by
  have hpow : ∀ m : Nat, m ≤ k →
      ((2 ^ m : Nat) : Int) * (iterTQ2 m x).p = x.p := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [iterTQ2]
    | succ m ih =>
      intro hm
      have ihm := ih (Nat.le_of_lt hm)
      have hm_even : (iterTQ2 m x).p % 2 = 0 := by
        have h := heven m hm
        unfold q2Even at h
        exact decide_eq_true_eq.mp h
      have hstep := tq2_step_identity_even hm_even
      rw [iterTQ2_succ_right, Nat.pow_succ, Int.natCast_mul, Int.mul_assoc]
      have hstep' : ((2 : Nat) : Int) * (TQ2 (iterTQ2 m x)).p = (iterTQ2 m x).p := hstep
      rw [hstep']
      exact ihm
  have hfull := hpow k (Nat.le_refl k)
  rw [hper] at hfull
  have h2k_gt1 : 1 < 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  exact int_mul_eq_self_zero h2k_gt1 hfull

/-- Consequence of mod-3 rigidity: no `OddDenRat` with `Nat.gcd x.q 3 = 1` has an all-even
    periodic orbit visiting a residue `r` with `r % (3 ^ b) ≠ 0` modulo `2 * M` (when `3 ^ b ∣ 2 * M`). -/
theorem all_even_periodic_no_nonzero_mod3pow {M b : Nat} (hb_dvd : 3 ^ b ∣ 2 * M)
    {x : OddDenRat} (hgcd3 : Nat.gcd x.q 3 = 1) {k : Nat} (hk : 0 < k)
    (hper : iterTQ2 k x = x)
    (heven : ∀ i, i < k → q2Even (iterTQ2 i x) = true)
    {r : Nat} (hmod : q2ModEq (2 * M) x r) :
    r % (3 ^ b) = 0 := by
  have hxp0 : x.p = 0 := all_even_periodic_oddDenRat_eq_zero hk hper heven
  unfold q2ModEq at hmod
  rw [hxp0, Int.zero_sub] at hmod
  have h3p : 0 < 3 ^ b := Nat.pow_pos (by decide)
  rcases hb_dvd with ⟨t_M, ht_M⟩
  by_cases ht0 : t_M = 0
  · subst ht0
    simp at ht_M
    rw [ht_M] at hmod
    have hr0 : r = 0 := by
      have hq_pos := x.q_pos
      have hrx : (r : Int) * (x.q : Int) = 0 := by omega
      rcases Int.mul_eq_zero.mp hrx with hrZ | hqZ
      · omega
      · omega
    subst hr0
    simp
  · have h2M_pos : 0 < 2 * M := by
      have : 0 < t_M := Nat.pos_of_ne_zero ht0
      rw [ht_M]
      exact Nat.mul_pos h3p this
    have h2M_Z : ((2 * M : Nat) : Int) ∣ -((r : Int) * (x.q : Int)) := by
      have hrem := Int.emod_add_ediv (-((r : Int) * (x.q : Int))) ((2 * M : Nat) : Int)
      rw [hmod, Int.zero_add] at hrem
      exact ⟨(-((r : Int) * (x.q : Int))) / ((2 * M : Nat) : Int), hrem.symm⟩
    have h3_dvd_2M : ((3 ^ b : Nat) : Int) ∣ ((2 * M : Nat) : Int) :=
      ⟨(t_M : Int), by rw [ht_M, Int.natCast_mul]⟩
    have h3_dvd : ((3 ^ b : Nat) : Int) ∣ (r : Int) * (x.q : Int) := by
      rcases Int.dvd_trans h3_dvd_2M h2M_Z with ⟨t, ht⟩
      refine ⟨-t, ?_⟩
      rw [Int.mul_neg, ← ht]
      omega
    have hgcd3pow : Nat.gcd x.q (3 ^ b) = 1 := gcd_pow_right_eq_one b hgcd3
    have hdvd_nat : 3 ^ b ∣ r * x.q := by
      rcases h3_dvd with ⟨t, ht⟩
      cases ht_case : t with
      | ofNat n =>
        rw [ht_case] at ht
        have hnat : 3 ^ b * n = r * x.q := by
          have hcast : ((3 ^ b * n : Nat) : Int) = ((r * x.q : Nat) : Int) := by
            rw [Int.natCast_mul, Int.natCast_mul]; exact ht.symm
          exact Int.ofNat.inj hcast
        exact ⟨n, hnat.symm⟩
      | negSucc n =>
        exfalso
        rw [ht_case] at ht
        have hneg : ((3 ^ b : Nat) : Int) * Int.negSucc n < 0 :=
          Int.mul_neg_of_pos_of_neg (by omega) (Int.negSucc_lt_zero n)
        have hnonneg : 0 ≤ (r : Int) * (x.q : Int) :=
          Int.mul_nonneg (by omega) (by omega)
        omega
    have hgcd3pow_sym : Nat.gcd (3 ^ b) x.q = 1 := by rwa [Nat.gcd_comm]
    have hdvd_r : 3 ^ b ∣ r := by
      have hmul : 3 ^ b ∣ x.q * r := by rwa [Nat.mul_comm]
      exact gcd_dvd_right_of_eq_one hgcd3pow hmul
    exact Nat.mod_eq_zero_of_dvd hdvd_r

private theorem pow2_mod3_ne_zero (k : Nat) : (2 ^ k) % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem nat_pow3_dvd_mul_two {u : Nat} {z : Int}
    (hdvd : ((3 ^ u : Nat) : Int) ∣ 2 * z) :
    ((3 ^ u : Nat) : Int) ∣ z := by
  induction u generalizing z with
  | zero => simp only [Nat.pow_zero, Int.natCast_one]; exact Int.one_dvd z
  | succ u ih =>
    rcases hdvd with ⟨q, hq⟩
    have h3 : ((3 ^ (u + 1) : Nat) : Int) = 3 * ((3 ^ u : Nat) : Int) := by
      rw [Nat.pow_succ, Int.natCast_mul, Int.mul_comm]; rfl
    rw [h3] at hq
    have hz_mod3 : z % 3 = 0 := by
      have hmod : (2 * z) % 3 = 0 := by
        rw [hq, Int.mul_assoc, Int.mul_emod_right]
      omega
    let z3 := z / 3
    have hz3 : z = 3 * z3 := by omega
    rw [hz3] at hq
    have hq' : 2 * z3 = ((3 ^ u : Nat) : Int) * q := by
      have hmul3 : 3 * (2 * z3) = 3 * (((3 ^ u : Nat) : Int) * q) := by
        calc 3 * (2 * z3) = 2 * (3 * z3) := by ac_rfl
          _ = 3 * ((3 ^ u : Nat) : Int) * q := hq
          _ = 3 * (((3 ^ u : Nat) : Int) * q) := by ac_rfl
      omega
    obtain ⟨w, hw⟩ := ih ⟨q, hq'⟩
    exact ⟨w, by rw [hz3, hw, h3]; ac_rfl⟩

private theorem int_dvd_mul_of_coprime {a b : Nat} (hgcd : Nat.gcd a b = 1) {z : Int}
    (ha : (a : Int) ∣ z) (hb : (b : Int) ∣ z) :
    ((a * b : Nat) : Int) ∣ z := by
  rcases ha with ⟨u, hu⟩
  rcases hb with ⟨v, hv⟩
  have hbez := extGcd_bezout b a
  rw [hgcd] at hbez
  refine ⟨v * (extGcd a b).1 + u * (extGcd a b).2, ?_⟩
  have h1 : z * ((a : Int) * (extGcd a b).1) = ((b : Int) * v) * ((a : Int) * (extGcd a b).1) := by
    rw [hv]
  have h2 : z * ((b : Int) * (extGcd a b).2) = ((a : Int) * u) * ((b : Int) * (extGcd a b).2) := by
    rw [hu]
  calc z = z * ((a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2) := by
          rw [hbez, Int.natCast_one, Int.mul_one]
    _ = z * ((a : Int) * (extGcd a b).1) + z * ((b : Int) * (extGcd a b).2) := by
          rw [Int.mul_add]
    _ = ((b : Int) * v) * ((a : Int) * (extGcd a b).1) +
          ((a : Int) * u) * ((b : Int) * (extGcd a b).2) := by
          rw [h1, h2]
    _ = ((a * b : Nat) : Int) * (v * (extGcd a b).1 + u * (extGcd a b).2) := by
          rw [Int.natCast_mul, Int.mul_add]
          congr 1 <;> ac_rfl

/-- **A3 Counterexample (`mod3_rigidity_counterexample`)**:
    1. At `M = 3` (`2 * M = 6`), `[2, 4]` is a valid directed cycle in `tModSuccs 3` avoiding
       `{0, 1, 3, 5}`, yet no `OddDenRat` with `Nat.gcd x.q 3 = 1` realizes it (every
       all-even periodic `OddDenRat` orbit has `x.p = 0`, forcing `r % 3 = 0`).
    2. At `M = 12` (`2 * M = 24`), `[8, 16]` is a valid directed cycle in `tModSuccs 12`
       avoiding `{0, 1, 3, 5} (mod 6)` and `r % 3 = 0`, yet no `OddDenRat` with `Nat.gcd x.q 3 = 1`
       realizes it. -/
theorem mod3_rigidity_counterexample :
    (4 ∈ tModSuccs 3 2 ∧ 2 ∈ tModSuccs 3 4 ∧ 2 < 6 ∧ 4 < 6) ∧
    (16 ∈ tModSuccs 12 8 ∧ 8 ∈ tModSuccs 12 16 ∧ 8 < 24 ∧ 16 < 24) ∧
    (∀ x : OddDenRat, Nat.gcd x.q 3 = 1 → ∀ k : Nat, 0 < k →
      iterTQ2 k x = x → (∀ i, i < k → q2Even (iterTQ2 i x) = true) →
      ¬ q2ModEq 6 x 2 ∧ ¬ q2ModEq 24 x 8) := by
  refine ⟨by decide, by decide, fun x hgcd3 k hk hper heven => ?_⟩
  constructor
  · intro hmod
    have h := all_even_periodic_no_nonzero_mod3pow (M := 3) (b := 1) (by decide) hgcd3 hk hper heven hmod
    revert h; decide
  · intro hmod
    have h := all_even_periodic_no_nonzero_mod3pow (M := 12) (b := 1) (by decide) hgcd3 hk hper heven hmod
    revert h; decide

private def iterateFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterateFn f k x)

/-- General spurious all-even nonzero cycle family for `M = 2 ^ a * 3 ^ b` (`a ≥ 1, b ≥ 1`):
    `tModSuccs M` always admits a non-empty all-even cycle of residues `r ≢ 0 (mod 3^b)`,
    none of which can be realized by an `OddDenRat` with `Nat.gcd x.q 3 = 1`. -/
theorem mod3_spurious_even_cycle_exists (a b : Nat) (_ha : 1 ≤ a) (hb : 1 ≤ b) :
    let M := 2 ^ a * 3 ^ b
    ∃ c : List Nat, ∃ hc : 0 < c.length,
      (∀ r ∈ c, r < 2 * M ∧ r % 2 = 0 ∧ r % (3 ^ b) ≠ 0) ∧
      (∀ i (hi : i < c.length),
        c[(i + 1) % c.length]'(Nat.mod_lt _ hc) ∈ tModSuccs M (c[i]'hi)) := by
  intro M
  let P := 2 ^ (a + 1)
  have hP_pos : 0 < P := Nat.pow_pos (by decide)
  have h3b_gt1 : 1 < 3 ^ b := by
    have : 3 ^ 1 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hb
    omega
  have h2M_eq : 2 * M = P * 3 ^ b := by
    dsimp [M, P]; rw [Nat.pow_succ]; ac_rfl
  have hP_gcd : Nat.gcd P (3 ^ b) = 1 :=
    gcd_pow_left_eq_one (a + 1) (gcd_pow_right_eq_one b (by decide : Nat.gcd 2 3 = 1))
  let stepFn : Nat → Nat := fun r =>
    if (r / P) % 2 = 0 then r / 2 else (r / 2 + M) % (2 * M)
  have hstep_inv : ∀ r : Nat, r < 2 * M → P ∣ r → r % (3 ^ b) ≠ 0 →
      stepFn r < 2 * M ∧ P ∣ stepFn r ∧ stepFn r % (3 ^ b) ≠ 0 ∧ stepFn r ∈ tModSuccs M r := by
    intro r hr hPr hr3
    have h2_dvd_P : 2 ∣ P := by
      dsimp [P]; rw [Nat.pow_succ]; exact ⟨2 ^ a, by omega⟩
    have hr_even : r % 2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2_dvd_P hPr)
    rcases hPr with ⟨y, hy⟩
    have hy_lt : y < 3 ^ b := by
      rw [hy, h2M_eq] at hr
      exact Nat.lt_of_mul_lt_mul_left hr
    have hr_div_P : r / P = y := by
      rw [hy, Nat.mul_div_cancel_left _ hP_pos]
    have hM_half : M = 2 ^ a * 3 ^ b := rfl
    have hP_half : P = 2 * 2 ^ a := by dsimp [P]; rw [Nat.pow_succ]; ac_rfl
    have hr_half : r / 2 = 2 ^ a * y := by
      rw [hy, hP_half, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    have hy_not3 : y % 3 ^ b ≠ 0 := by
      intro hy0
      apply hr3
      rcases Nat.dvd_of_mod_eq_zero hy0 with ⟨t, ht⟩
      rw [hy, ht, show P * (3 ^ b * t) = (P * t) * 3 ^ b by ac_rfl]
      exact Nat.mul_mod_left _ _
    dsimp [stepFn]
    rw [hr_div_P]
    by_cases hy_even : y % 2 = 0
    · simp only [hy_even, ↓reduceIte]
      have hy2 : y = 2 * (y / 2) := by omega
      have hsucc_eq : r / 2 = P * (y / 2) := by
        calc r / 2 = 2 ^ a * y := hr_half
          _ = 2 ^ a * (2 * (y / 2)) := by rw [← hy2]
          _ = (2 * 2 ^ a) * (y / 2) := by ac_rfl
          _ = P * (y / 2) := by rw [← hP_half]
      refine ⟨by omega, ⟨y / 2, hsucc_eq⟩, ?_, ?_⟩
      · intro h0
        apply hy_not3
        have hd : 3 ^ b ∣ P * (y / 2) := by rw [← hsucc_eq]; exact Nat.dvd_of_mod_eq_zero h0
        have hd_y2 : 3 ^ b ∣ y / 2 := gcd_dvd_right_of_eq_one hP_gcd hd
        rcases hd_y2 with ⟨t, ht⟩
        rw [hy2, ht, show 2 * (3 ^ b * t) = (2 * t) * 3 ^ b by ac_rfl]
        exact Nat.mul_mod_left _ _
      · unfold tModSuccs
        simp only [hr_even, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        left
        exact (Nat.mod_eq_of_lt (by omega)).symm
    · have hy_odd : y % 2 = 1 := by omega
      simp only [hy_even, ↓reduceIte]
      let m2 := y + 3 ^ b
      have h3b_odd : (3 ^ b) % 2 = 1 := nat_pow_odd (by decide)
      have hm2_even : m2 % 2 = 0 := by omega
      have hm2_lt : m2 < 2 * 3 ^ b := by omega
      have hm2_eq : m2 = 2 * (m2 / 2) := by omega
      have hsum_eq : r / 2 + M = P * (m2 / 2) := by
        rw [hr_half, hM_half, hP_half]
        calc 2 ^ a * y + 2 ^ a * 3 ^ b
            = 2 ^ a * m2 := by dsimp [m2]; rw [Nat.mul_add]
          _ = 2 ^ a * (2 * (m2 / 2)) := by rw [← hm2_eq]
          _ = 2 * 2 ^ a * (m2 / 2) := by ac_rfl
      have hlt_2M : r / 2 + M < 2 * M := by
        rw [hsum_eq, h2M_eq]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hP_pos
      have hmod_r : (r / 2 + M) % (2 * M) = r / 2 + M := Nat.mod_eq_of_lt hlt_2M
      rw [hmod_r]
      refine ⟨hlt_2M, ⟨m2 / 2, hsum_eq⟩, ?_, ?_⟩
      · intro h0
        apply hy_not3
        have hd : 3 ^ b ∣ P * (m2 / 2) := by rw [← hsum_eq]; exact Nat.dvd_of_mod_eq_zero h0
        have hd_m2 : 3 ^ b ∣ m2 / 2 := gcd_dvd_right_of_eq_one hP_gcd hd
        have hd_2m2 : 3 ^ b ∣ m2 := Nat.dvd_trans hd_m2 ⟨2, by omega⟩
        have hd_y : 3 ^ b ∣ y := by
          rcases hd_2m2 with ⟨t, ht⟩
          dsimp [m2] at ht
          have hsub : y = 3 ^ b * (t - 1) := by
            have h1 : 1 ≤ t := by
              by_cases h0t : t = 0
              · subst h0t; simp at ht; omega
              · omega
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]
            omega
          exact ⟨t - 1, hsub⟩
        exact Nat.mod_eq_zero_of_dvd hd_y
      · unfold tModSuccs
        simp only [hr_even, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        right
        exact hmod_r.symm
  let seq : Nat → Nat := fun k => iterateFn stepFn k P
  have hseq_inv : ∀ k, seq k < 2 * M ∧ P ∣ seq k ∧ seq k % (3 ^ b) ≠ 0 ∧ seq (k + 1) ∈ tModSuccs M (seq k) := by
    intro k
    induction k with
    | zero =>
      have hP_lt : P < 2 * M := by
        rw [h2M_eq]
        calc P = P * 1 := (Nat.mul_one P).symm
          _ < P * 3 ^ b := Nat.mul_lt_mul_of_pos_left h3b_gt1 hP_pos
      have hP_not3 : P % 3 ^ b ≠ 0 := by
        intro h0
        have hd : 3 ^ b ∣ P := Nat.dvd_of_mod_eq_zero h0
        have h3_dvd_3b : 3 ∣ 3 ^ b := by
          cases hb_eq : b with
          | zero => omega
          | succ b' =>
            rw [Nat.pow_succ, Nat.mul_comm]
            exact ⟨3 ^ b', rfl⟩
        have hd3 : 3 ∣ P := Nat.dvd_trans h3_dvd_3b hd
        exact pow2_mod3_ne_zero (a + 1) (Nat.mod_eq_zero_of_dvd hd3)
      have hs := hstep_inv P hP_lt (Nat.dvd_refl P) hP_not3
      exact ⟨hP_lt, Nat.dvd_refl P, hP_not3, hs.2.2.2⟩
    | succ k ih =>
      have h1 := hstep_inv (seq k) ih.1 ih.2.1 ih.2.2.1
      have h2 := hstep_inv (seq (k + 1)) h1.1 h1.2.1 h1.2.2.1
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h2.2.2.2⟩
  obtain ⟨i, j, hij, _, heq⟩ := seq_pigeonhole (2 * M) seq (fun k _ => (hseq_inv k).1)
  let len := j - i
  have hlen : 0 < len := by omega
  let c := (List.range len).map (fun t => seq (i + t))
  have hc_len : c.length = len := by simp [c]
  have hc_pos : 0 < c.length := by rw [hc_len]; exact hlen
  refine ⟨c, hc_pos, ?_, ?_⟩
  · intro r hr
    simp only [c, List.mem_map, List.mem_range] at hr
    obtain ⟨t, _, rfl⟩ := hr
    have hinv := hseq_inv (i + t)
    have h2_dvd_P : 2 ∣ P := by dsimp [P]; rw [Nat.pow_succ]; exact ⟨2 ^ a, by omega⟩
    exact ⟨hinv.1, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2_dvd_P hinv.2.1), hinv.2.2.1⟩
  · intro t ht
    have ht' : t < len := by rwa [hc_len] at ht
    have hget_t : c[t]'ht = seq (i + t) := by simp [c]
    have hget_t1 : c[(t + 1) % c.length]'(Nat.mod_lt _ hc_pos) =
        seq (i + (t + 1) % len) := by simp [c, hc_len]
    rw [hget_t, hget_t1]
    by_cases hlast : t + 1 < len
    · rw [Nat.mod_eq_of_lt hlast, show i + (t + 1) = (i + t) + 1 by omega]
      exact (hseq_inv (i + t)).2.2.2
    · have ht_eq : t + 1 = len := by omega
      rw [ht_eq, Nat.mod_self, Nat.add_zero, heq, ← show i + t + 1 = j by omega]
      exact (hseq_inv (i + t)).2.2.2

/-- **A3 Positive Extension (`rational_cycle_realization_pow2_pow3_of_odd_step`)**:
    For any `a ≥ 1, b ≥ 1` (`M := 2 ^ a * 3 ^ b`) and any non-empty directed cycle `cycle`
    in `tModSuccs M` containing at least one odd residue (`∃ r ∈ cycle, r % 2 = 1`, i.e. `S ≥ 1`):
    1. `Nat.gcd x₀.q (2 * M) = 1`, so `x₀ := periodicPoint (cycle.map parity) hw` lies in
       `ℤ_(6) ⊆ ℚ ∩ ℤ_(2)` (`2 ∤ x₀.q` and `3 ∤ x₀.q`),
    2. `iterTQ2 cycle.length x₀ = x₀`,
    3. `∀ i < cycle.length, q2ModEq (2 * M) (iterTQ2 i x₀) cycle[i]`,
    4. `∀ i < cycle.length, q2Even (iterTQ2 i x₀) = decide (cycle[i] % 2 = 0)`. -/
theorem rational_cycle_realization_pow2_pow3_of_odd_step
    (a b : Nat) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (cycle : List Nat) (hw : 0 < cycle.length)
    (hmem : ∀ r ∈ cycle, r < 2 * (2 ^ a * 3 ^ b))
    (hstep : ∀ i (hi : i < cycle.length),
      cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) ∈
        tModSuccs (2 ^ a * 3 ^ b) (cycle[i]'hi))
    (hodd_ex : ∃ r ∈ cycle, r % 2 = 1) :
    let M := 2 ^ a * 3 ^ b
    let w := cycle.map (fun r => decide (r % 2 = 1))
    let hw' : 0 < w.length := by simpa [w] using hw
    let x₀ := periodicPoint w hw'
    Nat.gcd x₀.q (2 * M) = 1 ∧
    iterTQ2 cycle.length x₀ = x₀ ∧
    (∀ i (hi : i < cycle.length), q2ModEq (2 * M) (iterTQ2 i x₀) (cycle[i]'hi)) ∧
    (∀ i (hi : i < cycle.length), q2Even (iterTQ2 i x₀) = decide ((cycle[i]'hi) % 2 = 0)) := by
  intro M w hw' x₀
  have hlen_w : w.length = cycle.length := List.length_map _ _
  have hM : 0 < M := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  obtain ⟨r_odd, hr_odd_mem, hr_odd_par⟩ := hodd_ex
  obtain ⟨i_odd, hi_odd, hi_odd_eq⟩ := List.mem_iff_getElem.mp hr_odd_mem
  have hS_pos : 1 ≤ oddCountWord w := by
    have hmem_true : true ∈ w := by
      simp only [w, List.mem_map]
      exact ⟨r_odd, hr_odd_mem, by simp [hr_odd_par]⟩
    have haux : ∀ l : List Bool, true ∈ l → 1 ≤ oddCountWord l := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons b rest ih =>
        rw [oddCountWord_cons]
        simp only [List.mem_cons] at hl
        rcases hl with rfl | hl'
        · simp
        · have := ih hl'; omega
    exact haux w hmem_true
  have hgcd_q : Nat.gcd x₀.q (2 * M) = 1 := by
    have hq_odd := x₀.hq
    have hq_not3 : x₀.q % 3 ≠ 0 := by
      have h3S : (3 ^ oddCountWord w) % 3 = 0 := by
        have hS1 : oddCountWord w = (oddCountWord w - 1) + 1 := by omega
        rw [hS1, Nat.pow_succ]; omega
      have h2k : (2 ^ w.length) % 3 ≠ 0 := pow2_mod3_ne_zero w.length
      dsimp [x₀, periodicPoint]
      by_cases hlt : 3 ^ oddCountWord w < 2 ^ w.length
      · simp only [hlt, ↓reduceIte]
        omega
      · have hgt : 2 ^ w.length < 3 ^ oddCountWord w := by
          have hne := pow3_ne_pow2 hw' (S := oddCountWord w)
          omega
        simp only [hlt, ↓reduceIte]
        omega
    have hcop2 : Nat.gcd x₀.q 2 = 1 := gcd_odd_two hq_odd
    have hcop3 : Nat.gcd x₀.q 3 = 1 := gcd_not_three hq_not3
    have h2M_eq : 2 * M = 2 ^ (a + 1) * 3 ^ b := by
      dsimp [M]; rw [Nat.pow_succ]; ac_rfl
    rw [h2M_eq, Nat.gcd_comm]
    exact gcd_mul_right_eq_one
      (gcd_pow_left_eq_one (a + 1) (by rwa [Nat.gcd_comm]))
      (gcd_pow_left_eq_one b (by rwa [Nat.gcd_comm]))
  have hper_x : iterTQ2 cycle.length x₀ = x₀ := by
    simpa [hlen_w] using periodicPoint_periodic w hw'
  have hpar_x : ∀ i (hi : i < cycle.length),
      q2Even (iterTQ2 i x₀) = decide ((cycle[i]'hi) % 2 = 0) := by
    intro i hi
    have him : i < w.length := by rw [hlen_w]; exact hi
    have hp := periodicPoint_parity w hw' i him
    have hget : w[i]'him = decide ((cycle[i]'hi) % 2 = 1) := by simp [w, List.getElem_map]
    rw [hget] at hp
    rw [hp]
    by_cases hev : (cycle[i]'hi) % 2 = 0
    · simp [hev]
    · have hod : (cycle[i]'hi) % 2 = 1 := by omega
      simp [hod]
  have h2M_pow2 : 2 ^ (a + 1) ∣ 2 * M := by
    refine ⟨3 ^ b, ?_⟩
    dsimp [M]; rw [Nat.pow_succ]; ac_rfl
  have hdvd_pow2 := cycle_pow2_dvd_lift M hM cycle hw hmem hstep (a + 1) h2M_pow2
  have hcore := cycle_pow2_divides_delta M hM cycle hw hmem hstep
  dsimp only at hcore
  let Δ : Nat → Int := fun i =>
    (iterTQ2 i x₀).p - (cycle[i % cycle.length]'(Nat.mod_lt _ hw) : Int) * (x₀.q : Int)
  have hΔ_per : ∀ i, Δ (i % cycle.length) = Δ i := by
    intro i
    dsimp [Δ]
    have hmod_mod : (i % cycle.length) % cycle.length = i % cycle.length := Nat.mod_mod _ _
    simp only [hmod_mod]
    rw [← iterTQ2_mod_period hw hper_x i]
  have hdvd_pow3 : ∀ u : Nat, u ≤ b → ∀ i : Nat, ((3 ^ u : Nat) : Int) ∣ Δ i := by
    intro u
    induction u with
    | zero => intro _ i; simp only [Nat.pow_zero, Int.natCast_one]; exact Int.one_dvd _
    | succ u ih =>
      intro hu
      have ih' := ih (Nat.le_of_lt hu)
      have h3u1_dvd_2M : ((3 ^ (u + 1) : Nat) : Int) ∣ ((2 * M : Nat) : Int) := by
        have h3b_dvd : 3 ^ (u + 1) ∣ 2 * M := by
          have hb1 : 3 ^ (u + 1) ∣ 3 ^ b := Nat.pow_dvd_pow 3 hu
          exact Nat.dvd_trans hb1 ⟨2 ^ (a + 1), by dsimp [M]; rw [Nat.pow_succ]; ac_rfl⟩
        rcases h3b_dvd with ⟨t, ht⟩
        exact ⟨(t : Int), by rw [ht, Int.natCast_mul]⟩
      have hi_odd_mod : i_odd % cycle.length = i_odd := Nat.mod_eq_of_lt hi_odd
      have hstep_odd : ((3 ^ (u + 1) : Nat) : Int) ∣ Δ (i_odd + 1) := by
        have h_eq := hcore.2 i_odd
        have hpar_odd : (cycle[i_odd % cycle.length]'(Nat.mod_lt _ hw)) % 2 ≠ 0 := by
          simp only [hi_odd_mod, hi_odd_eq, hr_odd_par]; decide
        simp only [hpar_odd, ↓reduceIte, Nat.pow_one] at h_eq
        have hdvd_diff : ((3 ^ (u + 1) : Nat) : Int) ∣ 2 * Δ (i_odd + 1) - 3 * Δ i_odd :=
          Int.dvd_trans h3u1_dvd_2M h_eq
        have hdvd_3Δ : ((3 ^ (u + 1) : Nat) : Int) ∣ 3 * Δ i_odd := by
          rcases ih' i_odd with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          calc 3 * Δ i_odd
              = 3 * (((3 ^ u : Nat) : Int) * q) := by rw [hq]
            _ = (3 * ((3 ^ u : Nat) : Int)) * q := (Int.mul_assoc _ _ _).symm
            _ = (((3 ^ u : Nat) : Int) * 3) * q := by rw [Int.mul_comm 3 ((3 ^ u : Nat) : Int)]
            _ = ((3 ^ (u + 1) : Nat) : Int) * q := by rw [Nat.pow_succ, Int.natCast_mul]; rfl
        have hdvd_2Δ : ((3 ^ (u + 1) : Nat) : Int) ∣ 2 * Δ (i_odd + 1) := by
          rcases hdvd_diff with ⟨q1, hq1⟩
          rcases hdvd_3Δ with ⟨q2, hq2⟩
          exact ⟨q1 + q2, by rw [Int.mul_add, ← hq1, ← hq2]; omega⟩
        exact nat_pow3_dvd_mul_two hdvd_2Δ
      have hwalk : ∀ m : Nat, ((3 ^ (u + 1) : Nat) : Int) ∣ Δ (i_odd + 1 + m) := by
        intro m
        induction m with
        | zero => simpa using hstep_odd
        | succ m ihm =>
          have h_eq := hcore.2 (i_odd + 1 + m)
          have hdvd_diff : ((3 ^ (u + 1) : Nat) : Int) ∣
              2 * Δ (i_odd + 1 + m + 1) -
                ((3 ^ (if (cycle[(i_odd + 1 + m) % cycle.length]'(Nat.mod_lt _ hw)) % 2 = 0 then 0 else 1) : Nat) : Int) *
                  Δ (i_odd + 1 + m) :=
            Int.dvd_trans h3u1_dvd_2M h_eq
          have hdvd_mul : ((3 ^ (u + 1) : Nat) : Int) ∣
              ((3 ^ (if (cycle[(i_odd + 1 + m) % cycle.length]'(Nat.mod_lt _ hw)) % 2 = 0 then 0 else 1) : Nat) : Int) *
                Δ (i_odd + 1 + m) :=
            int_dvd_mul_of_dvd_right _ ihm
          have hdvd_2Δ : ((3 ^ (u + 1) : Nat) : Int) ∣ 2 * Δ (i_odd + 1 + m + 1) := by
            rcases hdvd_diff with ⟨q1, hq1⟩
            rcases hdvd_mul with ⟨q2, hq2⟩
            exact ⟨q1 + q2, by rw [Int.mul_add, ← hq1, ← hq2]; omega⟩
          simpa [Nat.add_assoc] using nat_pow3_dvd_mul_two hdvd_2Δ
      intro i
      let m := cycle.length - (i_odd + 1) % cycle.length + i % cycle.length
      have hmod_reach : (i_odd + 1 + m) % cycle.length = i % cycle.length := by
        dsimp [m]
        have hlt1 : (i_odd + 1) % cycle.length < cycle.length := Nat.mod_lt _ hw
        have hlt2 : i % cycle.length < cycle.length := Nat.mod_lt _ hw
        have hsum : (i_odd + 1) % cycle.length + (cycle.length - (i_odd + 1) % cycle.length + i % cycle.length) =
            cycle.length + i % cycle.length := by omega
        calc (i_odd + 1 + (cycle.length - (i_odd + 1) % cycle.length + i % cycle.length)) % cycle.length
            = ((i_odd + 1) % cycle.length + (cycle.length - (i_odd + 1) % cycle.length + i % cycle.length) % cycle.length) % cycle.length :=
              Nat.add_mod _ _ _
          _ = ((i_odd + 1) % cycle.length + (cycle.length - (i_odd + 1) % cycle.length + i % cycle.length)) % cycle.length := by
              have hrev := Nat.add_mod ((i_odd + 1) % cycle.length) (cycle.length - (i_odd + 1) % cycle.length + i % cycle.length) cycle.length
              rw [Nat.mod_mod] at hrev
              exact hrev.symm
          _ = (cycle.length + i % cycle.length) % cycle.length := by rw [hsum]
          _ = i % cycle.length := by rw [Nat.add_mod_left]; exact Nat.mod_mod _ _
      have hw_m := hwalk m
      rw [← hΔ_per (i_odd + 1 + m), hmod_reach, hΔ_per i] at hw_m
      exact hw_m
  refine ⟨hgcd_q, hper_x, fun i hi => ?_, hpar_x⟩
  have h2_dvd := hdvd_pow2 i
  have h3_dvd := hdvd_pow3 b (Nat.le_refl b) i
  have hcop_23 : Nat.gcd (2 ^ (a + 1)) (3 ^ b) = 1 :=
    gcd_pow_left_eq_one (a + 1) (gcd_pow_right_eq_one b (by decide : Nat.gcd 2 3 = 1))
  have h_prod := int_dvd_mul_of_coprime hcop_23 h2_dvd h3_dvd
  have h2M_eq : 2 ^ (a + 1) * 3 ^ b = 2 * M := by
    dsimp [M]; rw [Nat.pow_succ]; ac_rfl
  rw [h2M_eq] at h_prod
  unfold q2ModEq
  rw [iterTQ2_den_eq]
  have him : i % cycle.length = i := Nat.mod_eq_of_lt hi
  rcases h_prod with ⟨q, hq⟩
  change (iterTQ2 i x₀).p - (cycle[i % cycle.length]'(Nat.mod_lt _ hw) : Int) * (x₀.q : Int) =
    ((2 * M : Nat) : Int) * q at hq
  simp only [him] at hq
  rw [hq, Int.mul_emod_right]

/-- **A3 Exact Dichotomy for `M = 2 ^ a * 3 ^ b` (`a ≥ 1, b ≥ 1`)**:
    A non-empty directed cycle `cycle` in `tModSuccs M` is realized mod `2 * M` by an
    `OddDenRat` with `Nat.gcd x.q 3 = 1` iff EITHER `cycle` contains an odd residue (`S ≥ 1`,
    in which case `periodicPoint w hw` realizes it in `ℤ_(6)`), OR every residue in `cycle`
    satisfies `r % (3 ^ b) = 0` (the trivial all-even `0` cycle). -/
theorem pow2_pow3_cycle_realization_dichotomy (a b : Nat) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (cycle : List Nat) (hw : 0 < cycle.length)
    (_hmem : ∀ r ∈ cycle, r < 2 * (2 ^ a * 3 ^ b))
    (_hstep : ∀ i (hi : i < cycle.length),
      cycle[(i + 1) % cycle.length]'(Nat.mod_lt _ hw) ∈
        tModSuccs (2 ^ a * 3 ^ b) (cycle[i]'hi)) :
    (∃ r ∈ cycle, r % 2 = 1) ∨ (∀ r ∈ cycle, r % 2 = 0 ∧ r % (3 ^ b) = 0) ∨
      (∃ r ∈ cycle, r % 2 = 0 ∧ r % (3 ^ b) ≠ 0 ∧
        ∀ x : OddDenRat, Nat.gcd x.q 3 = 1 → ∀ k : Nat, 0 < k →
          iterTQ2 k x = x → (∀ i, i < k → q2Even (iterTQ2 i x) = true) →
          ¬ q2ModEq (2 * (2 ^ a * 3 ^ b)) x r) := by
  by_cases hodd : ∃ r ∈ cycle, r % 2 = 1
  · exact Or.inl hodd
  · right
    have hall_even : ∀ r ∈ cycle, r % 2 = 0 := by
      intro r hr
      by_cases hpar : r % 2 = 0
      · exact hpar
      · exfalso
        have hlt2 := Nat.mod_lt r (by decide : 0 < 2)
        have hod : r % 2 = 1 := by omega
        exact hodd ⟨r, hr, hod⟩
    by_cases hdiv3 : ∀ r ∈ cycle, r % (3 ^ b) = 0
    · exact Or.inl (fun r hr => ⟨hall_even r hr, hdiv3 r hr⟩)
    · right
      have hex_n3 : ∃ r ∈ cycle, r % (3 ^ b) ≠ 0 := by
        by_cases hex : ∃ r ∈ cycle, r % (3 ^ b) ≠ 0
        · exact hex
        · exfalso
          apply hdiv3
          intro r hr
          by_cases h3 : r % (3 ^ b) = 0
          · exact h3
          · exfalso; exact hex ⟨r, hr, h3⟩
      obtain ⟨r, hr, hr3⟩ := hex_n3
      refine ⟨r, hr, hall_even r hr, hr3, fun x hgcd3 k hk hper heven hmod => ?_⟩
      have hb_dvd : 3 ^ b ∣ 2 * (2 ^ a * 3 ^ b) :=
        ⟨2 ^ (a + 1), by rw [Nat.pow_succ]; ac_rfl⟩
      exact hr3 (all_even_periodic_no_nonzero_mod3pow hb_dvd hgcd3 hk hper heven hmod)

end CollatzResearch
