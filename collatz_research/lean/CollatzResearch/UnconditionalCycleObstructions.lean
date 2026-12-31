import CollatzResearch.Core

/-!
# UnconditionalCycleObstructions: Constructive Pure-`Init` Global Collatz Cycle Exclusions

Zero `Mathlib`, zero `sorry`, zero `axiom`, zero `native_decide`, zero `Classical.choice`
(axioms strictly within `{propext, Quot.sound}`).
Zero unproved hypotheses (zero Rhin `Log23IrrationalityMeasure`, zero Barina `< 2^68` / `< 2^71`).

## Main Unconditional Global Theorems (all universal over nontrivial positive cycles `∀ j < N, 2 ≤ iterT j x0`)
1. **Part A (Quadratic-Character & Primitive `a² + 2b²` Rotation-Difference Obstruction)**:
   - `cycle_rot_diff_has_prime_5_or_7_mod8`: Every nonzero difference `|wordC (rotL s₁ W) - wordC (rotL s₂ W)|`
     (and every nonzero integer linear combination of rotated wave sums) has a prime divisor `p ≡ 5, 7 (mod 8)`.
   - `cycle_rot_diff_not_prim_a2_plus_2b2`: Proved via a self-contained constructive proof of
     quadratic reciprocity for `-2` (`prime_dvd_prim_a2_plus_2b2_mod8`), no nonzero rotation difference
     can equal `a² + 2b²` with `Nat.gcd a b = 1`.
2. **Part B (Morphic-Christoffel Commutator Obstruction & Three Infinite Non-Sturmian Families)**:
   - `morphic_christoffel_no_cycle_of_no_prime_5_7_mod8`: Excludes cyclic orbits of `(applyMorph u v (dStar n m))^q`
     for all coprime `1 ≤ m < n`, all `q ≥ 1`, whenever `Γ(u, v) ≠ 0` has no prime factor `≡ 5, 7 (mod 8)`.
   - Unconditional exclusions for three infinite non-Sturmian morphism families (`μ_k`, `ν_k`, `ρ_k`)
     and non-smooth block-exchange morphisms `111/0` (`Γ = -19`) and `11111/0` (`Γ = -211`).
3. **Part C (Herschfeld-Pillai Elementary Modular Elimination & `D ≥ 101`)**:
   - `nontrivial_cycle_denom_ge_101`: Unconditionally proves `2^N - 3^r ≥ 101` for every nontrivial
     positive Collatz cycle using elementary covering congruences (`mod 2^a`, primes `{5, 17, 41, 193, 257}`,
     and difference of squares) without Baker or Rhin.
   - `morphic_christoffel_no_cycle_of_core23_le_100`: Excludes all morphisms with `0 < core23(|Γ(u,v)|) ≤ 100`,
     including `11/0`, `11/01`, `1/000`, `1/0000`, `1/00000`, `101/001`, and `1111/0`.
4. **Part D (Unconditional Positive-Entropy Cyclotomic Block-Perturbation Exclusions)**:
   - `no_cycle_almost_periodic_g_ge_3`: For all `g ≥ 3` and distinct equal-weight `A ≠ B`, excludes
     cyclic orbits of `repeatWord (g - 1) A ++ B`.
   - `no_cycle_half_period_window_perturbation`: For `g = 2` and distinct equal-weight `u ≠ v` with
     `2^(L - w) * 3^w ≤ 2^k₀ + 3^S₀`, excludes cyclic orbits of `(X ++ u ++ Y) ++ (X ++ v ++ Y)`.
5. **Part E (Constructive Metric Separation & Exponential Cardinality)**:
   - Explicit coprime critical-side sequence in Family I with linear Hamming distance `Ω(r)` from
     every rotation of `dStar N r`, plus explicit exponential cardinality `≥ 2^(2t - 1)` for Part D.
-/

namespace CollatzResearch.UnconditionalCycleObstructions

open CollatzResearch

/-! ## Section 1: Constructive Word Operations, Wave Sum & Cycle Bridges -/

/-- Parity word of length `k` starting from `n` under `iterT`. -/
def parityWord (k n : Nat) : List Bool :=
  (List.range k).map (fun j => decide (parity j n = 1))

/-- Number of `true` entries (Hamming weight) in a binary word. -/
def ones : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + ones bs

/-- Collatz wave sum `wordC d = ∑_{i_j} 3^{r-1-j} 2^{i_j}`, matching `correctionTerm`. -/
def wordC : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * wordC bs
  | true :: bs => 3 ^ ones bs + 2 * wordC bs

/-- Left cyclic rotation by `s` positions. -/
def rotL (s : Nat) (d : List Bool) : List Bool :=
  match d with
  | [] => []
  | _ =>
    let k := s % d.length
    d.drop k ++ d.take k

/-- `q`-fold concatenation of a binary word. -/
def repeatWord : Nat → List Bool → List Bool
  | 0, _ => []
  | q + 1, w => w ++ repeatWord q w

/-- Geometric sum `∑_{i=0}^{q-1} a^i * b^{q-1-i}`. -/
def geomSum (a b : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => b ^ q + a * geomSum a b q

/-- Upper Christoffel word `dStar N r` of length `N` and weight `r`. -/
def dStar (N r : Nat) : List Bool :=
  (List.range N).map (fun j => decide ((j * r + N - 1) / N < ((j + 1) * r + N - 1) / N))

/-- Binary word morphism mapping `true ↦ u` and `false ↦ v`. -/
def applyMorph (u v : List Bool) : List Bool → List Bool
  | [] => []
  | true :: ws => u ++ applyMorph u v ws
  | false :: ws => v ++ applyMorph u v ws

/-- Hamming distance between two binary words of equal length. -/
def hammingDist : List Bool → List Bool → Nat
  | [], [] => 0
  | a :: as, b :: bs => (if a == b then 0 else 1) + hammingDist as bs
  | _, _ => 0

/-- Natural absolute difference `|a - b|`. -/
def natAbsDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- Primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Strip all factors of `2` and `3` from a natural number. -/
def strip2 (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 0 then strip2 (n / 2)
  else n
termination_by n
decreasing_by omega

def strip3 (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 3 = 0 then strip3 (n / 3)
  else n
termination_by n
decreasing_by omega

def core23 (n : Nat) : Nat :=
  strip3 (strip2 n)

/-! ### Basic Arithmetic & Word Identities -/

theorem pow3_odd (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

theorem pow2_mod3_ne_zero (k : Nat) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem pow3_mod8_cases (r : Nat) : 3 ^ r % 8 = 1 ∨ 3 ^ r % 8 = 3 := by
  induction r with
  | zero => left; decide
  | succ r ih =>
    rw [Nat.pow_succ]
    rcases ih with h1 | h3
    · right; omega
    · left; omega

theorem pow2_mod8_eq_zero {N : Nat} (hN : 3 ≤ N) : 2 ^ N % 8 = 0 := by
  have hsub : N = (N - 3) + 3 := by omega
  rw [hsub, Nat.pow_add]
  have h8 : 2 ^ 3 = 8 := by decide
  rw [h8]
  exact Nat.mul_mod_left (2 ^ (N - 3)) 8

theorem pow2_sub_pow3_mod8 {N r : Nat} (hN : 3 ≤ N) (h3lt2 : 3 ^ r < 2 ^ N) :
    (2 ^ N - 3 ^ r) % 8 = 5 ∨ (2 ^ N - 3 ^ r) % 8 = 7 := by
  have h2 := pow2_mod8_eq_zero hN
  rcases pow3_mod8_cases r with h1 | h3
  · right; omega
  · left; omega

theorem pow2_sub_pow3_ge_five {N r : Nat} (hN : 3 ≤ N) (h3lt2 : 3 ^ r < 2 ^ N) :
    5 ≤ 2 ^ N - 3 ^ r := by
  rcases pow2_sub_pow3_mod8 hN h3lt2 with h5 | h7 <;> omega

theorem gcd_bezout : ∀ b a : Nat, ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int)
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
    have h2 : (a : Int) - ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) =
        ((a % (b + 1) : Nat) : Int) := by omega
    rw [h1, h2]

theorem dvd_of_gcd_one_mul_left {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) :
    a ∣ c := by
  obtain ⟨x, y, hxy⟩ := gcd_bezout b a
  rw [hcop] at hxy
  rcases hdvd with ⟨k, hk⟩
  have hkI : ((b * c : Nat) : Int) = (a : Int) * (k : Int) := by exact_mod_cast hk
  have hcI : (c : Int) = (a : Int) * ((c : Int) * x + (k : Int) * y) := by
    calc (c : Int) = (c : Int) * ((a : Int) * x + (b : Int) * y) := by rw [hxy]; omega
      _ = (a : Int) * ((c : Int) * x) + ((b * c : Nat) : Int) * y := by
          rw [Int.mul_add]
          have hl : (c : Int) * ((a : Int) * x) = (a : Int) * ((c : Int) * x) := by ac_rfl
          have hr : (c : Int) * ((b : Int) * y) = ((b * c : Nat) : Int) * y := by
            rw [Int.ofNat_mul]; ac_rfl
          rw [hl, hr]
      _ = (a : Int) * ((c : Int) * x) + (a : Int) * (k : Int) * y := by rw [hkI]
      _ = (a : Int) * ((c : Int) * x + (k : Int) * y) := by rw [Int.mul_assoc, ← Int.mul_add]
  have hdI : (a : Int) ∣ (c : Int) := ⟨(c : Int) * x + (k : Int) * y, hcI⟩
  rcases hdI with ⟨q, hq⟩
  refine ⟨q.toNat, ?_⟩
  cases a with
  | zero => simp at hq; omega
  | succ a' =>
    have hq_nn : 0 ≤ q := by
      by_cases hneg : q < 0
      · exfalso
        have hmul : ((a' + 1 : Nat) : Int) * q < 0 :=
          Int.mul_neg_of_pos_of_neg (by omega) hneg
        omega
      · omega
    have hq_eq : (q.toNat : Int) = q := Int.toNat_of_nonneg hq_nn
    have hcast : ((c : Nat) : Int) = (((a' + 1) * q.toNat : Nat) : Int) := by
      push_cast; rw [hq_eq]; exact hq
    exact Int.ofNat.inj hcast

theorem dvd_of_gcd_one_mul_right {a b c : Nat} (hcop : Nat.gcd a c = 1) (hdvd : a ∣ b * c) :
    a ∣ b := by
  rw [Nat.mul_comm] at hdvd
  exact dvd_of_gcd_one_mul_left hcop hdvd

theorem gcd_mul_right_eq_one {a b c : Nat} (hb : Nat.gcd a b = 1) (hc : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  let d := Nat.gcd a (b * c)
  have hda : d ∣ a := Nat.gcd_dvd_left a (b * c)
  have hdbc : d ∣ b * c := Nat.gcd_dvd_right a (b * c)
  have hdb_one : Nat.gcd d b = 1 := by
    have h1 : Nat.gcd d b ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left d b) hda
    have h2 : Nat.gcd d b ∣ b := Nat.gcd_dvd_right d b
    have h3 : Nat.gcd d b ∣ Nat.gcd a b := Nat.dvd_gcd h1 h2
    rw [hb] at h3
    exact Nat.dvd_one.mp h3
  have hdc : d ∣ c := dvd_of_gcd_one_mul_left hdb_one hdbc
  have hd_one : d ∣ Nat.gcd a c := Nat.dvd_gcd hda hdc
  rw [hc] at hd_one
  exact Nat.dvd_one.mp hd_one

theorem gcd_pow_right_eq_one {a b : Nat} (hb : Nat.gcd a b = 1) (k : Nat) :
    Nat.gcd a (b ^ k) = 1 := by
  induction k with
  | zero => simp [Nat.gcd_one_right]
  | succ k ih =>
    rw [Nat.pow_succ]
    exact gcd_mul_right_eq_one ih hb

theorem gcd_odd_two {D : Nat} (hodd : D % 2 = 1) : Nat.gcd D 2 = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec, hodd]
  decide

theorem gcd_not_dvd3_three {D : Nat} (h3 : D % 3 ≠ 0) : Nat.gcd D 3 = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have hcases : D % 3 = 1 ∨ D % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · rw [h1]; decide
  · rw [h2]; decide

theorem coprime_pow2_sub_pow3_two_three {N r : Nat} (hN : 1 ≤ N) (hr : 1 ≤ r) (h3lt2 : 3 ^ r < 2 ^ N) :
    Nat.gcd (2 ^ N - 3 ^ r) 2 = 1 ∧ Nat.gcd (2 ^ N - 3 ^ r) 3 = 1 := by
  have h2even : 2 ^ N % 2 = 0 := by
    have h1 : N = (N - 1) + 1 := by omega
    rw [h1, Nat.pow_succ]; omega
  have h3odd := pow3_odd r
  have hDodd : (2 ^ N - 3 ^ r) % 2 = 1 := by omega
  have h3dvd : 3 ^ r % 3 = 0 := by
    have h1 : r = (r - 1) + 1 := by omega
    rw [h1, Nat.pow_succ]; omega
  have h2n3 := pow2_mod3_ne_zero N
  have hDn3 : (2 ^ N - 3 ^ r) % 3 ≠ 0 := by omega
  exact ⟨gcd_odd_two hDodd, gcd_not_dvd3_three hDn3⟩

theorem strip2_spec (n : Nat) :
    (strip2 n = 0 ↔ n = 0) ∧ (0 < n → strip2 n % 2 = 1) ∧ ∃ a : Nat, n = 2 ^ a * strip2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp [strip2]
    · by_cases hev : n % 2 = 0
      · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have hpos : 0 < n / 2 := by omega
        obtain ⟨h0, hodd, a, ha⟩ := ih (n / 2) hlt
        have heq : strip2 n = strip2 (n / 2) := by
          conv => lhs; unfold strip2
          simp [hn0, hev]
        rw [heq]
        refine ⟨⟨fun hs => by have := h0.mp hs; omega, fun h => False.elim (hn0 h)⟩,
          fun _ => hodd hpos, ⟨a + 1, ?_⟩⟩
        have h2 : n = 2 * (n / 2) := by omega
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc, ← ha, ← h2]
      · have heq : strip2 n = n := by
          conv => lhs; unfold strip2
          simp [hn0, hev]
        rw [heq]
        exact ⟨Iff.rfl, fun _ => by omega, ⟨0, by simp⟩⟩

theorem strip3_spec (n : Nat) :
    (strip3 n = 0 ↔ n = 0) ∧ (0 < n → strip3 n % 3 ≠ 0) ∧ ∃ b : Nat, n = 3 ^ b * strip3 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp [strip3]
    · by_cases hd3 : n % 3 = 0
      · have hlt : n / 3 < n := Nat.div_lt_self (by omega) (by decide)
        have hpos : 0 < n / 3 := by omega
        obtain ⟨h0, hn3, b, hb⟩ := ih (n / 3) hlt
        have heq : strip3 n = strip3 (n / 3) := by
          conv => lhs; unfold strip3
          simp [hn0, hd3]
        rw [heq]
        refine ⟨⟨fun hs => by have := h0.mp hs; omega, fun h => False.elim (hn0 h)⟩,
          fun _ => hn3 hpos, ⟨b + 1, ?_⟩⟩
        have h3 : n = 3 * (n / 3) := by omega
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ b) 3, Nat.mul_assoc, ← hb, ← h3]
      · have heq : strip3 n = n := by
          conv => lhs; unfold strip3
          simp [hn0, hd3]
        rw [heq]
        exact ⟨Iff.rfl, fun _ => hd3, ⟨0, by simp⟩⟩

theorem core23_spec (n : Nat) :
    (core23 n = 0 ↔ n = 0) ∧ ∃ a b : Nat, n = 2 ^ a * 3 ^ b * core23 n := by
  unfold core23
  obtain ⟨h20, _, a, ha⟩ := strip2_spec n
  obtain ⟨h30, _, b, hb⟩ := strip3_spec (strip2 n)
  refine ⟨h30.trans h20, a, b, ?_⟩
  calc n = 2 ^ a * strip2 n := ha
    _ = 2 ^ a * (3 ^ b * strip3 (strip2 n)) := by conv => lhs; rw [hb]
    _ = 2 ^ a * 3 ^ b * strip3 (strip2 n) := by rw [← Nat.mul_assoc]

theorem dvd_core23_of_dvd {D n : Nat}
    (h2 : Nat.gcd D 2 = 1) (h3 : Nat.gcd D 3 = 1) (hdvd : D ∣ n) :
    D ∣ core23 n := by
  obtain ⟨_, a, b, heq⟩ := core23_spec n
  rw [heq] at hdvd
  have h23 : Nat.gcd D (2 ^ a * 3 ^ b) = 1 :=
    gcd_mul_right_eq_one (gcd_pow_right_eq_one h2 a) (gcd_pow_right_eq_one h3 b)
  exact dvd_of_gcd_one_mul_left h23 hdvd

/-! ### Word & Trajectory Identities -/

theorem ones_append (u v : List Bool) : ones (u ++ v) = ones u + ones v := by
  induction u with
  | nil => simp [ones]
  | cons b u ih =>
    cases b <;> simp [ones, ih] <;> omega

theorem ones_le_length (w : List Bool) : ones w ≤ w.length := by
  induction w with
  | nil => simp [ones]
  | cons b w ih =>
    cases b <;> simp [ones] <;> omega

theorem ones_replicate_true (k : Nat) : ones (List.replicate k true) = k := by
  induction k with
  | zero => simp [ones]
  | succ k ih => simp [List.replicate_succ, ones, ih]; omega

theorem ones_replicate_false (k : Nat) : ones (List.replicate k false) = 0 := by
  induction k with
  | zero => simp [ones]
  | succ k ih => simp [List.replicate_succ, ones, ih]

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

theorem wordC_replicate_false (k : Nat) : wordC (List.replicate k false) = 0 := by
  induction k with
  | zero => simp [wordC]
  | succ k ih => simp [List.replicate_succ, wordC, ih]

theorem wordC_replicate_true (k : Nat) : wordC (List.replicate k true) + 2 ^ k = 3 ^ k := by
  induction k with
  | zero => simp [wordC]
  | succ k ih =>
    simp only [List.replicate_succ, wordC, ones_replicate_true]
    rw [Nat.pow_succ 3 k, Nat.pow_succ 2 k]
    omega

theorem wordC_pos_of_ones_pos {w : List Bool} (h : 1 ≤ ones w) : 1 ≤ wordC w := by
  induction w with
  | nil => simp [ones] at h
  | cons b w ih =>
    cases b with
    | false =>
      simp only [ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      have hw := ih h
      simp only [wordC]; omega
    | true =>
      simp only [wordC]
      have h3 : 1 ≤ 3 ^ ones w := Nat.pow_pos (by decide)
      omega

theorem wordC_upper_bound (w : List Bool) :
    wordC w + 2 ^ w.length ≤ 2 ^ (w.length - ones w) * 3 ^ ones w := by
  induction w with
  | nil => simp [wordC, ones]
  | cons b w ih =>
    have hle := ones_le_length w
    cases b with
    | false =>
      simp only [wordC, ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.length_cons]
      have hsub : w.length + 1 - ones w = (w.length - ones w) + 1 := by omega
      rw [hsub, Nat.pow_succ 2 (w.length - ones w), Nat.pow_succ 2 w.length]
      have h2 := Nat.mul_le_mul_left 2 ih
      rw [Nat.mul_add] at h2
      have hR : 2 * (2 ^ (w.length - ones w) * 3 ^ ones w) =
          2 ^ (w.length - ones w) * 2 * 3 ^ ones w := by ac_rfl
      rw [hR] at h2
      have hL : 2 * wordC w + 2 ^ w.length * 2 = 2 * wordC w + 2 * 2 ^ w.length := by ac_rfl
      rw [hL]
      exact h2
    | true =>
      simp only [wordC, ones, ↓reduceIte, List.length_cons]
      have hsub : w.length + 1 - (1 + ones w) = w.length - ones w := by omega
      rw [hsub, Nat.add_comm 1 (ones w), Nat.pow_succ 3 (ones w), Nat.pow_succ 2 w.length]
      have h2 := Nat.mul_le_mul_left 2 ih
      rw [Nat.mul_add] at h2
      have h1_le : 1 ≤ 2 ^ (w.length - ones w) := Nat.pow_pos (by decide)
      have h3_le : 3 ^ ones w ≤ 2 ^ (w.length - ones w) * 3 ^ ones w :=
        Nat.le_mul_of_pos_left _ h1_le
      have htot : 3 ^ ones w + (2 * wordC w + 2 * 2 ^ w.length) ≤
          2 ^ (w.length - ones w) * 3 ^ ones w + 2 * (2 ^ (w.length - ones w) * 3 ^ ones w) :=
        Nat.add_le_add h3_le h2
      have hR : 2 ^ (w.length - ones w) * 3 ^ ones w + 2 * (2 ^ (w.length - ones w) * 3 ^ ones w) =
          2 ^ (w.length - ones w) * (3 ^ ones w * 3) := by
        have h3 : 2 ^ (w.length - ones w) * (3 ^ ones w * 3) =
            3 * (2 ^ (w.length - ones w) * 3 ^ ones w) := by ac_rfl
        rw [h3]; omega
      rw [hR] at htot
      have hL : 3 ^ ones w + 2 * wordC w + 2 ^ w.length * 2 =
          3 ^ ones w + (2 * wordC w + 2 * 2 ^ w.length) := by omega
      rw [hL]
      exact htot

theorem wordC_inj_fixed_weight :
    ∀ u v : List Bool, u.length = v.length → ones u = ones v → wordC u = wordC v → u = v
  | [], [], _, _, _ => rfl
  | a :: u, b :: v, hlen, hones, hC => by
    have hlen' : u.length = v.length := by simp only [List.length_cons] at hlen; omega
    cases a <;> cases b
    · have hones' : ones u = ones v := by
        simp only [ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hones; exact hones
      have hC' : wordC u = wordC v := by simp only [wordC] at hC; omega
      exact congrArg (false :: ·) (wordC_inj_fixed_weight u v hlen' hones' hC')
    · exfalso
      simp only [wordC] at hC
      have hodd := pow3_odd (ones v)
      omega
    · exfalso
      simp only [wordC] at hC
      have hodd := pow3_odd (ones u)
      omega
    · have hones' : ones u = ones v := by
        simp only [ones, ↓reduceIte] at hones; omega
      have hC' : wordC u = wordC v := by
        simp only [wordC, hones'] at hC
        omega
      exact congrArg (true :: ·) (wordC_inj_fixed_weight u v hlen' hones' hC')
  | [], _ :: _, hlen, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _ => by cases hlen

theorem iterT_add (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih =>
    rw [Nat.succ_add, iterT, ih (T n), iterT]

theorem oddCount_add (a b n : Nat) :
    oddCount (a + b) n = oddCount a n + oddCount b (iterT a n) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h, oddCount, oddCount, ih]
    unfold parity
    rw [iterT_add]
    omega

theorem parityWord_length (k n : Nat) : (parityWord k n).length = k := by
  unfold parityWord; simp

theorem parityWord_succ (k n : Nat) :
    parityWord (k + 1) n = parityWord k n ++ [decide (parity k n = 1)] := by
  unfold parityWord
  rw [List.range_succ, List.map_append]
  rfl

theorem ones_parityWord (k n : Nat) : ones (parityWord k n) = oddCount k n := by
  induction k with
  | zero => simp [parityWord, ones, oddCount]
  | succ k ih =>
    rw [parityWord_succ, ones_append, ih, oddCount]
    unfold parity
    by_cases h : iterT k n % 2 = 1
    · simp [ones, h]
    · have h0 : iterT k n % 2 = 0 := by omega
      simp [ones, h, h0]

theorem wordC_parityWord (k n : Nat) : wordC (parityWord k n) = correctionTerm k n := by
  induction k with
  | zero => simp [parityWord, wordC, correctionTerm]
  | succ k ih =>
    rw [parityWord_succ, wordC_append, ih, parityWord_length]
    by_cases h0 : parity k n = 0
    · have hne : parity k n ≠ 1 := by omega
      simp [correctionTerm, h0, hne, ones, wordC]
    · have h1 : parity k n = 1 := by unfold parity at h0 ⊢; omega
      simp [correctionTerm, h0, h1, ones, wordC]

theorem parityWord_add (a b n : Nat) :
    parityWord (a + b) n = parityWord a n ++ parityWord b (iterT a n) := by
  induction b with
  | zero => simp [parityWord]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h, parityWord_succ, parityWord_succ, ih, List.append_assoc]
    congr 2
    unfold parity
    rw [iterT_add]

theorem rotL_length (s : Nat) (d : List Bool) : (rotL s d).length = d.length := by
  cases d with
  | nil => rfl
  | cons b bs =>
    unfold rotL
    simp only [List.length_append, List.length_drop, List.length_take]
    have hlt : s % (b :: bs).length < (b :: bs).length := Nat.mod_lt s (by simp)
    omega

theorem ones_rotL (s : Nat) (d : List Bool) : ones (rotL s d) = ones d := by
  cases d with
  | nil => rfl
  | cons b bs =>
    unfold rotL
    rw [ones_append, Nat.add_comm, ← ones_append, List.take_append_drop]

theorem rotL_zero (d : List Bool) : rotL 0 d = d := by
  cases d with
  | nil => rfl
  | cons b bs => simp [rotL]

theorem rotL_mod (s : Nat) (d : List Bool) : rotL (s % d.length) d = rotL s d := by
  cases d with
  | nil => rfl
  | cons b bs =>
    simp only [rotL, Nat.mod_mod]

theorem getElem_rotL (s : Nat) (l : List Bool) (j : Nat) (hj : j < (rotL s l).length) :
    (rotL s l)[j]'hj = l[(j + s) % l.length]'(Nat.mod_lt _ (by rw [rotL_length] at hj; omega)) := by
  cases l with
  | nil => simp [rotL] at hj
  | cons y ys =>
    have hL : 0 < (y :: ys).length := by simp
    have hk : s % (y :: ys).length < (y :: ys).length := Nat.mod_lt s hL
    have hjL : j < (y :: ys).length := by rw [rotL_length] at hj; exact hj
    simp only [rotL]
    rw [List.getElem_append]
    split
    · rename_i hlt
      rw [List.getElem_drop]
      rw [List.length_drop] at hlt
      have hjk : s % (y :: ys).length + j < (y :: ys).length := by omega
      have hmod : (j + s) % (y :: ys).length = s % (y :: ys).length + j := by
        have h1 : (j + s) % (y :: ys).length = (j + s % (y :: ys).length) % (y :: ys).length := by
          rw [Nat.add_mod j (s % (y :: ys).length), Nat.mod_mod, ← Nat.add_mod]
        rw [h1, Nat.add_comm j (s % (y :: ys).length), Nat.mod_eq_of_lt hjk]
      congr 1; omega
    · rename_i hge
      rw [List.getElem_take]
      rw [List.length_drop] at hge
      have hmod : (j + s) % (y :: ys).length = j - ((y :: ys).length - s % (y :: ys).length) := by
        have h1 : (j + s) % (y :: ys).length = (j + s % (y :: ys).length) % (y :: ys).length := by
          rw [Nat.add_mod j (s % (y :: ys).length), Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        have hsub : j + s % (y :: ys).length =
            (j - ((y :: ys).length - s % (y :: ys).length)) + (y :: ys).length := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      congr 1
      rw [List.length_drop, hmod]

theorem rotL_add (a b : Nat) (d : List Bool) : rotL a (rotL b d) = rotL (b + a) d := by
  cases d with
  | nil => rfl
  | cons x xs =>
    let w := x :: xs
    have hw : 0 < w.length := by simp [w]
    apply List.ext_getElem
    · rw [rotL_length, rotL_length, rotL_length]
    · intro i hi1 hi2
      have h1 := getElem_rotL a (rotL b w) i hi1
      have h2 := getElem_rotL b w ((i + a) % (rotL b w).length) (Nat.mod_lt _ (by rw [rotL_length]; exact hw))
      have h3 := getElem_rotL (b + a) w i hi2
      rw [h1, h2, h3]
      congr 1
      rw [rotL_length]
      have hm1 : ((i + a) % w.length + b) % w.length = ((i + a) + b) % w.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hm1]
      congr 1; omega

theorem iterT_cycle_shift {N x0 : Nat} (hcyc : iterT N x0 = x0) (s : Nat) :
    iterT N (iterT s x0) = iterT s x0 := by
  rw [← iterT_add, Nat.add_comm, iterT_add, hcyc]

theorem parityWord_cycle_rotL {N x0 : Nat} (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (s : Nat) :
    rotL s (parityWord N x0) = parityWord N (iterT s x0) := by
  have hmod : iterT s x0 = iterT (s % N) x0 := by
    have hdiv := Nat.div_add_mod s N
    have hq : ∀ q : Nat, iterT (N * q) x0 = x0 := by
      intro q
      induction q with
      | zero => simp [iterT]
      | succ q ih =>
        rw [Nat.mul_succ, iterT_add, ih, hcyc]
    conv => lhs; rw [← hdiv, iterT_add, hq (s / N)]
  rw [hmod]
  let k := s % N
  have hk : k < N := Nat.mod_lt s (by omega)
  have hN_eq : k + (N - k) = N := by omega
  have hsplit : parityWord N x0 = parityWord k x0 ++ parityWord (N - k) (iterT k x0) := by
    conv => lhs; rw [← hN_eq]
    exact parityWord_add k (N - k) x0
  have hrot : rotL s (parityWord N x0) =
      parityWord (N - k) (iterT k x0) ++ parityWord k x0 := by
    unfold rotL
    cases hpw : parityWord N x0 with
    | nil =>
      have hlen := parityWord_length N x0
      rw [hpw] at hlen; simp at hlen; omega
    | cons _ _ =>
      dsimp only
      rw [← hpw, parityWord_length]
      change (parityWord N x0).drop k ++ (parityWord N x0).take k = _
      rw [hsplit]
      have hlk : (parityWord k x0).length = k := parityWord_length k x0
      rw [List.drop_append_of_le_length (Nat.le_of_eq hlk.symm),
          List.drop_of_length_le (Nat.le_of_eq hlk), List.nil_append,
          List.take_append_of_le_length (Nat.le_of_eq hlk.symm),
          List.take_of_length_le (Nat.le_of_eq hlk)]
  rw [hrot]
  have hcyc_k : iterT (N - k) (iterT k x0) = x0 := by
    rw [← iterT_add, hN_eq, hcyc]
  have hN_eq2 : (N - k) + k = N := by omega
  have hrhs : parityWord N (iterT k x0) = parityWord (N - k) (iterT k x0) ++ parityWord k x0 := by
    calc parityWord N (iterT k x0)
      _ = parityWord ((N - k) + k) (iterT k x0) := by rw [hN_eq2]
      _ = parityWord (N - k) (iterT k x0) ++ parityWord k (iterT (N - k) (iterT k x0)) :=
            parityWord_add (N - k) k (iterT k x0)
      _ = parityWord (N - k) (iterT k x0) ++ parityWord k x0 := by rw [hcyc_k]
  exact hrhs.symm

theorem cycle_rotL_trajectory {N x0 : Nat} (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (s : Nat) :
    let W := parityWord N x0
    let r := oddCount N x0
    2 ^ N * iterT s x0 = 3 ^ r * iterT s x0 + wordC (rotL s W) := by
  intro W r
  have hcycs := iterT_cycle_shift hcyc s
  have hid := trajectory_identity N (iterT s x0)
  rw [hcycs] at hid
  have hrot := parityWord_cycle_rotL hN hcyc s
  have hones : oddCount N (iterT s x0) = r := by
    rw [← ones_parityWord, ← hrot, ones_rotL, ones_parityWord]
  have hC : correctionTerm N (iterT s x0) = wordC (rotL s W) := by
    rw [← wordC_parityWord, ← hrot]
  rw [hones, hC] at hid
  exact hid

/-- Every nontrivial positive Collatz cycle (`∀ j < N, 2 ≤ iterT j x0`) has `3 ≤ N`, `1 ≤ r < N`,
    `3^r < 2^N`, `D = 2^N - 3^r ≥ 5`, `D % 8 ∈ {5, 7}`, and `gcd D 2 = gcd D 3 = 1`. -/
theorem nontrivial_cycle_denom_props {N x0 : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0) :
    let r := oddCount N x0
    let D := 2 ^ N - 3 ^ r
    3 ≤ N ∧ 1 ≤ r ∧ r < N ∧ 3 ^ r < 2 ^ N ∧
    5 ≤ D ∧ (D % 8 = 5 ∨ D % 8 = 7) ∧ Nat.gcd D 2 = 1 ∧ Nat.gcd D 3 = 1 ∧
    (∀ s : Nat, D * iterT s x0 = wordC (rotL s (parityWord N x0))) := by
  intro r D
  have hx0 : 2 ≤ x0 := hmin 0 (by omega)
  have hid := trajectory_identity N x0
  rw [hcyc] at hid
  have hC_eq : correctionTerm N x0 = wordC (parityWord N x0) := (wordC_parityWord N x0).symm
  have hr_ge1 : 1 ≤ r := by
    by_cases hr0 : r = 0
    · exfalso
      have hpw_len := parityWord_length N x0
      have hones0 : ones (parityWord N x0) = 0 := by rw [ones_parityWord]; exact hr0
      have h2N : 2 ≤ 2 ^ N := by
        have h1 : 2 ^ 1 ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hN
        simpa using h1
      have hC0 : wordC (parityWord N x0) = 0 := by
        have hall : ∀ w : List Bool, ones w = 0 → wordC w = 0 := by
          intro w
          induction w with
          | nil => intro _; rfl
          | cons b w ih =>
            cases b with
            | false => intro h; simp [ones] at h; simp [wordC, ih h]
            | true => intro h; simp [ones] at h
        exact hall _ hones0
      dsimp only [r] at hr0
      rw [hr0, Nat.pow_zero, Nat.one_mul, hC_eq, hC0, Nat.add_zero] at hid
      have hmul : 2 * x0 ≤ 2 ^ N * x0 := Nat.mul_le_mul_right x0 h2N
      omega
    · omega
  have hC_pos : 1 ≤ correctionTerm N x0 := by
    rw [hC_eq]
    apply wordC_pos_of_ones_pos
    rw [ones_parityWord]
    exact hr_ge1
  have h3lt2 : 3 ^ r < 2 ^ N := by
    have hlt : 3 ^ r * x0 < 2 ^ N * x0 := by dsimp only [r]; omega
    by_cases hge : 2 ^ N ≤ 3 ^ r
    · exfalso
      have := Nat.mul_le_mul_right x0 hge
      omega
    · omega
  have hr_lt_N : r < N := by
    by_cases hge : N ≤ r
    · exfalso
      have h1 : 2 ^ N ≤ 3 ^ N := Nat.pow_le_pow_left (by decide : 2 ≤ 3) N
      have h2 : 3 ^ N ≤ 3 ^ r := Nat.pow_le_pow_right (by decide : 0 < 3) hge
      omega
    · omega
  have hN_ge3 : 3 ≤ N := by
    by_cases hN2 : N ≤ 2
    · exfalso
      have hNeq : N = 2 := by omega
      have hreq : oddCount N x0 = 1 := by dsimp only [r] at hr_ge1 hr_lt_N; omega
      subst hNeq
      have h2eq : 2 ^ 2 = 4 := by decide
      have h3eq : 3 ^ 1 = 3 := by decide
      have hlen2 : (parityWord 2 x0).length = 2 := parityWord_length 2 x0
      have hones1 : ones (parityWord 2 x0) = 1 := by rw [ones_parityWord]; exact hreq
      match hpw : parityWord 2 x0 with
      | [true, false] =>
        have hC1 : correctionTerm 2 x0 = 1 := by rw [hC_eq, hpw]; decide
        rw [hreq, h2eq, h3eq, hC1] at hid
        omega
      | [false, true] =>
        have hC2 : correctionTerm 2 x0 = 2 := by rw [hC_eq, hpw]; decide
        rw [hreq, h2eq, h3eq, hC2] at hid
        have hx0_2 : x0 = 2 := by omega
        have ht1 : iterT 1 x0 = 1 := by rw [hx0_2]; decide
        have hmin1 := hmin 1 (by decide)
        omega
      | [] => rw [hpw] at hlen2; simp at hlen2
      | [_] => rw [hpw] at hlen2; simp at hlen2
      | [false, false] => rw [hpw] at hones1; simp [ones] at hones1
      | [true, true] => rw [hpw] at hones1; simp [ones] at hones1
      | _ :: _ :: _ :: _ => rw [hpw] at hlen2; simp at hlen2
    · omega
  have hmod8 := pow2_sub_pow3_mod8 hN_ge3 h3lt2
  have hge5 := pow2_sub_pow3_ge_five hN_ge3 h3lt2
  have hcop := coprime_pow2_sub_pow3_two_three (by omega) hr_ge1 h3lt2
  refine ⟨hN_ge3, hr_ge1, hr_lt_N, h3lt2, hge5, hmod8, hcop.1, hcop.2, ?_⟩
  intro s
  have hs := cycle_rotL_trajectory hN hcyc s
  dsimp only at hs
  dsimp only [D, r]
  rw [Nat.mul_sub_right_distrib]
  have hle_s : 3 ^ oddCount N x0 * iterT s x0 ≤ 2 ^ N * iterT s x0 :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt h3lt2)
  omega

/-! ### Geometric Sum & Non-Primitive Period Reduction -/

theorem geomSum_mul_sub (a b q : Nat) (hba : b ≤ a) :
    (a - b) * geomSum a b q = a ^ q - b ^ q := by
  induction q with
  | zero => simp [geomSum]
  | succ q ih =>
    simp only [geomSum, Nat.mul_add]
    have hpow_le : b ^ q ≤ a ^ q := Nat.pow_le_pow_left hba q
    have h2 : (a - b) * (a * geomSum a b q) = a * (a ^ q - b ^ q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (a - b) a, Nat.mul_assoc, ih]
    rw [h2, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib,
        Nat.pow_succ a q, Nat.pow_succ b q]
    have hba_q : b * b ^ q ≤ a * b ^ q := Nat.mul_le_mul_right _ hba
    have ha_ab : a * b ^ q ≤ a * a ^ q := Nat.mul_le_mul_left a hpow_le
    have hc1 : a ^ q * a = a * a ^ q := Nat.mul_comm _ _
    have hc2 : b ^ q * b = b * b ^ q := Nat.mul_comm _ _
    have hc3 : a * b ^ q = b ^ q * a := Nat.mul_comm _ _
    omega

theorem geomSum_pos {a b q : Nat} (_ha : 1 ≤ a) (hb : 1 ≤ b) (hq : 1 ≤ q) :
    1 ≤ geomSum a b q := by
  cases q with
  | zero => omega
  | succ q' =>
    simp only [geomSum]
    have h1 : 1 ≤ b ^ q' := Nat.pow_pos (by omega)
    omega

theorem repeatWord_length (q : Nat) (w : List Bool) :
    (repeatWord q w).length = q * w.length := by
  induction q with
  | zero => simp [repeatWord]
  | succ q ih =>
    simp only [repeatWord, List.length_append, ih, Nat.succ_mul]
    omega

theorem ones_repeatWord (q : Nat) (w : List Bool) :
    ones (repeatWord q w) = q * ones w := by
  induction q with
  | zero => simp [repeatWord, ones]
  | succ q ih =>
    simp only [repeatWord, ones_append, ih, Nat.succ_mul]
    omega

theorem wordC_repeatWord (q : Nat) (w : List Bool) :
    wordC (repeatWord q w) = wordC w * geomSum (2 ^ w.length) (3 ^ ones w) q := by
  induction q with
  | zero => simp [repeatWord, wordC, geomSum]
  | succ q ih =>
    simp only [repeatWord, wordC_append, ones_repeatWord, ih, geomSum, Nat.mul_add]
    rw [Nat.mul_comm q (ones w), Nat.pow_mul, Nat.mul_comm (wordC w) ((3 ^ ones w) ^ q)]
    congr 1
    ac_rfl

theorem rotL_repeatWord (s q : Nat) (w : List Bool) :
    rotL s (repeatWord q w) = repeatWord q (rotL s w) := by
  cases q with
  | zero => simp [repeatWord, rotL]
  | succ q' =>
    cases w with
    | nil =>
      have hnil : ∀ m, repeatWord m [] = [] := by
        intro m; induction m with | zero => rfl | succ m ih => simpa [repeatWord] using ih
      rw [hnil, show rotL s [] = [] from rfl, hnil]
    | cons b bs =>
      let u := b :: bs
      have hu : 0 < u.length := by simp [u]
      have hget_rep : ∀ (m : Nat) (v : List Bool) (hv : 0 < v.length) (i : Nat)
          (hi : i < (repeatWord m v).length),
          (repeatWord m v)[i]'hi = v[i % v.length]'(Nat.mod_lt _ hv) := by
        intro m
        induction m with
        | zero => intro _ _ _ hi; simp [repeatWord] at hi
        | succ m ih =>
          intro v hv i hi
          simp only [repeatWord]
          rw [List.getElem_append]
          split
          · rename_i hlt
            congr 1; exact (Nat.mod_eq_of_lt hlt).symm
          · rename_i hge
            have hi' : i - v.length < (repeatWord m v).length := by
              simp [repeatWord] at hi; omega
            rw [ih v hv (i - v.length) hi']
            congr 1
            have hsub : i = (i - v.length) + v.length := by omega
            conv => rhs; rw [hsub, Nat.add_mod_right]
      apply List.ext_getElem
      · rw [rotL_length, repeatWord_length, repeatWord_length, rotL_length]
      · intro i hi1 hi2
        have h1 := getElem_rotL s (repeatWord (q' + 1) u) i hi1
        have hlen_pos : 0 < (repeatWord (q' + 1) u).length := by
          rw [repeatWord_length]; exact Nat.mul_pos (Nat.succ_pos q') hu
        have h2 := hget_rep (q' + 1) u hu ((i + s) % (repeatWord (q' + 1) u).length)
          (Nat.mod_lt _ hlen_pos)
        have h3 := hget_rep (q' + 1) (rotL s u) (by rw [rotL_length]; exact hu) i hi2
        have h4 := getElem_rotL s u (i % (rotL s u).length) (Nat.mod_lt _ (by rw [rotL_length]; exact hu))
        rw [h1, h2, h3, h4]
        congr 1
        rw [repeatWord_length, rotL_length]
        have hdvd : u.length ∣ (q' + 1) * u.length := Nat.dvd_mul_left u.length (q' + 1)
        rw [Nat.mod_mod_of_dvd _ hdvd]
        rw [Nat.add_mod i s, Nat.add_mod (i % u.length) s, Nat.mod_mod]

/-- Constructive period reduction: if a positive Collatz cycle of length `q * L` has parity word
    equal to `repeatWord q V`, then `x0` already closes a cycle of length `L` with parity word `V`. -/
theorem cycle_repeatWord_reduce {q L x0 : Nat} {V : List Bool}
    (hq : 1 ≤ q) (hL : 1 ≤ L) (hVlen : V.length = L)
    (hcyc : iterT (q * L) x0 = x0)
    (hmin : ∀ j < q * L, 2 ≤ iterT j x0)
    (hpw : parityWord (q * L) x0 = repeatWord q V) :
    iterT L x0 = x0 ∧ parityWord L x0 = V ∧ (∀ j < L, 2 ≤ iterT j x0) := by
  have hL_le : L ≤ q * L := Nat.le_mul_of_pos_left L hq
  have hminL : ∀ j < L, 2 ≤ iterT j x0 := fun j hj => hmin j (Nat.lt_of_lt_of_le hj hL_le)
  have hpwL : parityWord L x0 = V := by
    have hq_eq : q * L = L + (q - 1) * L := by
      cases q with
      | zero => omega
      | succ q' => rw [Nat.succ_mul, Nat.add_comm]; simp
    have hadd := parityWord_add L ((q - 1) * L) x0
    rw [← hq_eq, hpw] at hadd
    have hrep : repeatWord q V = V ++ repeatWord (q - 1) V := by
      cases q with
      | zero => omega
      | succ q' => simp [repeatWord]
    rw [hrep] at hadd
    have htake := congrArg (List.take L) hadd
    have hL1 : List.take L (V ++ repeatWord (q - 1) V) = V := by
      rw [List.take_append_of_le_length (Nat.le_of_eq hVlen.symm), ← hVlen, List.take_length]
    have hL2 : List.take L (parityWord L x0 ++ parityWord ((q - 1) * L) (iterT L x0)) =
        parityWord L x0 := by
      rw [List.take_append_of_le_length (Nat.le_of_eq (parityWord_length L x0).symm)]
      exact List.take_of_length_le (Nat.le_of_eq (parityWord_length L x0))
    rw [hL1, hL2] at htake
    exact htake.symm
  have hN_pos : 1 ≤ q * L := Nat.mul_pos hq hL
  have hprops := nontrivial_cycle_denom_props hN_pos hcyc hmin
  dsimp only at hprops
  have hr_eq : oddCount (q * L) x0 = q * ones V := by
    rw [← ones_parityWord, hpw, ones_repeatWord]
  have h3lt2_q : (3 ^ ones V) ^ q < (2 ^ L) ^ q := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (ones V) q, Nat.mul_comm L q, ← hr_eq]
    exact hprops.2.2.2.1
  have h3lt2_V : 3 ^ ones V < 2 ^ L := by
    by_cases hge : 2 ^ L ≤ 3 ^ ones V
    · exfalso
      have := Nat.pow_le_pow_left hge q
      omega
    · omega
  have hC_rep : correctionTerm (q * L) x0 = wordC V * geomSum (2 ^ L) (3 ^ ones V) q := by
    rw [← wordC_parityWord, hpw, wordC_repeatWord, hVlen]
  have hid_q := trajectory_identity (q * L) x0
  rw [hcyc, hr_eq, hC_rep] at hid_q
  have hpow2 : 2 ^ (q * L) = (2 ^ L) ^ q := by rw [Nat.mul_comm, Nat.pow_mul]
  have hpow3 : 3 ^ (q * ones V) = (3 ^ ones V) ^ q := by rw [Nat.mul_comm, Nat.pow_mul]
  rw [hpow2, hpow3] at hid_q
  have hsub_q : ((2 ^ L) ^ q - (3 ^ ones V) ^ q) * x0 =
      wordC V * geomSum (2 ^ L) (3 ^ ones V) q := by
    rw [Nat.mul_sub_right_distrib]
    omega
  rw [← geomSum_mul_sub (2 ^ L) (3 ^ ones V) q (Nat.le_of_lt h3lt2_V)] at hsub_q
  have hGpos : 0 < geomSum (2 ^ L) (3 ^ ones V) q :=
    geomSum_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) hq
  have hcomm_L : ((2 ^ L - 3 ^ ones V) * geomSum (2 ^ L) (3 ^ ones V) q) * x0 =
      ((2 ^ L - 3 ^ ones V) * x0) * geomSum (2 ^ L) (3 ^ ones V) q := by ac_rfl
  rw [hcomm_L] at hsub_q
  have hD0_eq : (2 ^ L - 3 ^ ones V) * x0 = wordC V :=
    Nat.eq_of_mul_eq_mul_right hGpos hsub_q
  have hid_L := trajectory_identity L x0
  have hS_L : oddCount L x0 = ones V := by rw [← ones_parityWord, hpwL]
  have hC_L : correctionTerm L x0 = wordC V := by rw [← wordC_parityWord, hpwL]
  rw [hS_L, hC_L] at hid_L
  have h2L_eq : 2 ^ L * iterT L x0 = 2 ^ L * x0 := by
    rw [Nat.mul_sub_right_distrib] at hD0_eq
    have hle : 3 ^ ones V * x0 ≤ 2 ^ L * x0 := Nat.mul_le_mul_right x0 (Nat.le_of_lt h3lt2_V)
    omega
  have hcycL : iterT L x0 = x0 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h2L_eq
  exact ⟨hcycL, hpwL, hminL⟩

/-! ## Section 2: Constructive Primality, Quadratic Reciprocity for `-2`, & Part A -/

private def leastDivAux (n d fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 =>
    if d * d > n then n
    else if n % d = 0 then d
    else leastDivAux n (d + 1) fuel'

private theorem leastDivAux_spec (n d fuel : Nat) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hfuel : n ≤ d + fuel) (hno : ∀ k, 2 ≤ k → k < d → ¬ (k ∣ n)) :
    let p := leastDivAux n d fuel
    IsPrime p ∧ p ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [leastDivAux]
    refine ⟨⟨hn, fun k hk => ?_⟩, Nat.dvd_refl n⟩
    by_cases hk0 : k = 0
    · subst hk0; rcases hk with ⟨q, hq⟩; simp at hq; omega
    · by_cases hk1 : k = 1
      · exact Or.inl hk1
      · by_cases hkn : k = n
        · exact Or.inr hkn
        · exfalso
          have hkle : k ≤ n := Nat.le_of_dvd (by omega) hk
          exact hno k (by omega) (by omega) hk
  | succ fuel' ih =>
    simp only [leastDivAux]
    split
    · rename_i hgt
      refine ⟨⟨hn, fun k hk => ?_⟩, Nat.dvd_refl n⟩
      by_cases hk0 : k = 0
      · subst hk0; rcases hk with ⟨q, hq⟩; simp at hq; omega
      · by_cases hk1 : k = 1
        · exact Or.inl hk1
        · by_cases hkn : k = n
          · exact Or.inr hkn
          · exfalso
            rcases hk with ⟨q, hq⟩
            have hq2 : 2 ≤ q := by
              by_cases hq0 : q = 0
              · subst hq0; simp at hq; omega
              · by_cases hq1 : q = 1
                · subst hq1; simp at hq; omega
                · omega
            by_cases hkd : k < d
            · exact hno k (by omega) hkd ⟨q, hq⟩
            · by_cases hqd : q < d
              · exact hno q hq2 hqd ⟨k, by rw [Nat.mul_comm]; exact hq⟩
              · have hmul : d * d ≤ k * q := Nat.mul_le_mul (by omega) (by omega)
                omega
    · rename_i hle
      split
      · rename_i hdvd
        have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
        refine ⟨⟨hd, fun k hk => ?_⟩, hdn⟩
        by_cases hk0 : k = 0
        · subst hk0; rcases hk with ⟨q, hq⟩; simp at hq; omega
        · by_cases hk1 : k = 1
          · exact Or.inl hk1
          · by_cases hkd : k = d
            · exact Or.inr hkd
            · exfalso
              have hkle : k ≤ d := Nat.le_of_dvd (by omega) hk
              exact hno k (by omega) (by omega) (Nat.dvd_trans hk hdn)
      · rename_i hndvd
        apply ih (d + 1) (by omega) (by omega)
        intro k hk2 hklt hkdiv
        by_cases hkeq : k = d
        · subst hkeq
          exact hndvd (Nat.mod_eq_zero_of_dvd hkdiv)
        · exact hno k hk2 (by omega) hkdiv

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p : Nat, IsPrime p ∧ p ∣ n :=
  ⟨leastDivAux n 2 n, leastDivAux_spec n 2 n hn (by decide) (by omega) (fun _ h1 h2 => by omega)⟩

theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd p a = 1 := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | hp_eq
  · exact h1
  · exfalso
    have hpa : p ∣ a := by rw [← hp_eq]; exact Nat.gcd_dvd_right p a
    exact hnd hpa

theorem prime_dvd_mul_iff {p a b : Nat} (hp : IsPrime p) :
    p ∣ a * b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro hab
    by_cases ha : p ∣ a
    · exact Or.inl ha
    · exact Or.inr (dvd_of_gcd_one_mul_left (prime_coprime_of_not_dvd hp ha) hab)
  · rintro (ha | hb)
    · exact Nat.dvd_trans ha (Nat.dvd_mul_right a b)
    · exact Nat.dvd_trans hb (Nat.dvd_mul_left b a)

/-- Every odd integer `D` with `D % 8 = 5 ∨ D % 8 = 7` has a prime divisor `p` with
    `p % 8 = 5 ∨ p % 8 = 7`. (Because `{1, 3} mod 8` is a multiplicative subgroup!) -/
theorem exists_prime_5_or_7_mod8_of_mod8 :
    ∀ D : Nat, (D % 8 = 5 ∨ D % 8 = 7) → ∃ p : Nat, IsPrime p ∧ p ∣ D ∧ (p % 8 = 5 ∨ p % 8 = 7) := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hmod
    have hD2 : 2 ≤ D := by omega
    obtain ⟨p, hp, hpdvd⟩ := exists_prime_dvd hD2
    have hp_odd : p % 2 = 1 := by
      rcases hpdvd with ⟨q, hq⟩
      have hmul := Nat.mul_mod p q 2
      rw [← hq] at hmul
      by_cases hp2 : p % 2 = 0
      · exfalso; rw [hp2, Nat.zero_mul] at hmul; omega
      · omega
    by_cases hp57 : p % 8 = 5 ∨ p % 8 = 7
    · exact ⟨p, hp, hpdvd, hp57⟩
    · have hp13 : p % 8 = 1 ∨ p % 8 = 3 := by omega
      rcases hpdvd with ⟨q, hq⟩
      have hq_lt : q < D := by
        have hp2 := hp.1
        by_cases hq0 : q = 0
        · subst hq0; simp at hq; omega
        · have hmul : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
          omega
      have hq57 : q % 8 = 5 ∨ q % 8 = 7 := by
        have hpm := Nat.mul_mod p q 8
        rw [← hq] at hpm
        rcases hp13 with h1 | h3 <;> rcases hmod with h5 | h7
        · rw [h1, h5] at hpm; left; omega
        · rw [h1, h7] at hpm; right; omega
        · rw [h3, h5] at hpm; right; omega
        · rw [h3, h7] at hpm; left; omega
      obtain ⟨r, hrp, hrdvd, hr57⟩ := ih q hq_lt hq57
      exact ⟨r, hrp, Nat.dvd_trans hrdvd ⟨p, by rw [Nat.mul_comm]; exact hq⟩, hr57⟩

/-! ### Constructive Fermat's Little Theorem via Pascal's Triangle -/

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : ∀ a b, a < b → binom a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
      | succ a iha =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' =>
          simp only [binom, iha b' (by omega), iha (b' + 1) (by omega)]
    simp only [binom, ih, hgt n (n + 1) (by omega), Nat.add_zero]

private theorem mul_binom_succ (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k' => simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      have hone : ∀ m, binom m 1 = m := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => simp [binom, ihm]; omega
      simp [binom, hone]; omega
    | succ k' =>
      conv => lhs; rw [binom]
      rw [Nat.mul_add]
      have h1 := ih k'
      have h2 := ih (k' + 1)
      have hl1 : (k' + 1 + 1) * binom (n + 1) (k' + 1) =
          (k' + 1) * binom (n + 1) (k' + 1) + binom (n + 1) (k' + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hl1, h1, h2]
      have hbin : binom (n + 1) (k' + 1) = binom n k' + binom n (k' + 1) := rfl
      rw [hbin]
      have hr : (n + 1 + 1) * (binom n k' + binom n (k' + 1)) =
          (n + 1) * binom n k' + binom n k' + (n + 1) * binom n (k' + 1) + binom n (k' + 1) := by
        rw [Nat.mul_add (n + 1 + 1), Nat.add_mul (n + 1) 1 (binom n k'),
            Nat.add_mul (n + 1) 1 (binom n (k' + 1)), Nat.one_mul, Nat.one_mul]
        omega
      change (n + 1) * binom n k' + (binom n k' + binom n (k' + 1)) +
          (n + 1) * binom n (k' + 1) = (n + 1 + 1) * (binom n k' + binom n (k' + 1))
      omega

private theorem prime_dvd_binom {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ binom p k := by
  have hp_eq : p = (p - 1) + 1 := by have := hp.1; omega
  have hk_eq : k = (k - 1) + 1 := by omega
  have hmul := mul_binom_succ (p - 1) (k - 1)
  rw [← hp_eq, ← hk_eq] at hmul
  have hdvd : p ∣ k * binom p k := ⟨binom (p - 1) (k - 1), hmul⟩
  have hnd : ¬ (p ∣ k) := fun h => by
    have hle := Nat.le_of_dvd (by omega) h; omega
  exact dvd_of_gcd_one_mul_left (prime_coprime_of_not_dvd hp hnd) hdvd

private def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

private theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumRange (fun i => c * f i) n = c * sumRange f n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Nat.mul_add]

private theorem sumRange_dvd {p : Nat} (f : Nat → Nat) (n : Nat)
    (h : ∀ i < n, p ∣ f i) : p ∣ sumRange f n := by
  induction n with
  | zero => exact Nat.dvd_zero p
  | succ n ih =>
    simp only [sumRange]
    exact Nat.dvd_add (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem binomial_expansion_one (a n : Nat) :
    (a + 1) ^ n = sumRange (fun k => binom n k * a ^ k) (n + 1) := by
  induction n with
  | zero => simp [sumRange, binom]
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm ((a + 1) ^ n) (a + 1), ih, Nat.add_mul, Nat.one_mul,
        ← sumRange_mul_left a]
    have hshift : ∀ m : Nat,
        sumRange (fun k => binom (n + 1) k * a ^ k) (m + 1) =
          1 + sumRange (fun k => binom n k * a ^ (k + 1)) m +
            sumRange (fun k => binom n (k + 1) * a ^ (k + 1)) m := by
      intro m
      induction m with
      | zero => simp [sumRange, binom]
      | succ m ihm =>
        simp only [sumRange, binom, Nat.add_mul] at ihm ⊢
        omega
    have hsplit_right : sumRange (fun k => binom n k * a ^ k) (n + 1) =
        1 + sumRange (fun k => binom n (k + 1) * a ^ (k + 1)) n := by
      have hgen : ∀ m : Nat, sumRange (fun k => binom n k * a ^ k) (m + 1) =
          1 + sumRange (fun k => binom n (k + 1) * a ^ (k + 1)) m := by
        intro m
        induction m with
        | zero => simp [sumRange, binom]
        | succ m ihm =>
          change sumRange (fun k => binom n k * a ^ k) (m + 1) + binom n (m + 1) * a ^ (m + 1) =
            1 + (sumRange (fun k => binom n (k + 1) * a ^ (k + 1)) m + binom n (m + 1) * a ^ (m + 1))
          rw [ihm]; omega
      exact hgen n
    have hmul_a : sumRange (fun k => a * (binom n k * a ^ k)) (n + 1) =
        sumRange (fun k => binom n k * a ^ (k + 1)) (n + 1) := by
      have hcongr : ∀ (f g : Nat → Nat) (m : Nat),
          (∀ i < m, f i = g i) → sumRange f m = sumRange g m := by
        intro f g m hfg
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [sumRange, ihm (fun i hi => hfg i (by omega)), hfg m (by omega)]
      apply hcongr
      intro i _
      rw [Nat.pow_succ]; ac_rfl
    have hlast_zero : binom n (n + 1) = 0 := by
      have hgt : ∀ x y, x < y → binom x y = 0 := by
        intro x
        induction x with
        | zero => intro y hy; cases y with | zero => omega | succ y' => rfl
        | succ x ihx =>
          intro y hy
          cases y with
          | zero => omega
          | succ y' => simp only [binom, ihx y' (by omega), ihx (y' + 1) (by omega)]
      exact hgt n (n + 1) (by omega)
    rw [hshift (n + 1), hmul_a, hsplit_right]
    simp only [sumRange, hlast_zero, Nat.zero_mul, Nat.add_zero]
    omega

theorem fermat_little_mod {p : Nat} (hp : IsPrime p) (a : Nat) :
    a ^ p % p = a % p := by
  induction a with
  | zero =>
    have hp0 : p ≠ 0 := by have := hp.1; omega
    rw [Nat.zero_pow (by omega)]
  | succ a ih =>
    have hexp := binomial_expansion_one a p
    have hsplit : sumRange (fun k => binom p k * a ^ k) (p + 1) =
        1 + sumRange (fun k => binom p (k + 1) * a ^ (k + 1)) (p - 1) + a ^ p := by
      have hpeq : p + 1 = ((p - 1) + 1) + 1 := by have := hp.1; omega
      have hgen : ∀ m : Nat, sumRange (fun k => binom p k * a ^ k) (m + 1) =
          1 + sumRange (fun k => binom p (k + 1) * a ^ (k + 1)) m := by
        intro m
        induction m with
        | zero => simp [sumRange, binom]
        | succ m ihm =>
          change sumRange (fun k => binom p k * a ^ k) (m + 1) + binom p (m + 1) * a ^ (m + 1) =
            1 + (sumRange (fun k => binom p (k + 1) * a ^ (k + 1)) m + binom p (m + 1) * a ^ (m + 1))
          rw [ihm]; omega
      rw [hpeq, sumRange, hgen (p - 1)]
      have hp1 : (p - 1) + 1 = p := by have := hp.1; omega
      rw [hp1, binom_self, Nat.one_mul]
    have hmid_dvd : p ∣ sumRange (fun k => binom p (k + 1) * a ^ (k + 1)) (p - 1) := by
      apply sumRange_dvd
      intro i hi
      exact Nat.dvd_trans (prime_dvd_binom hp (by omega) (by have := hp.1; omega))
        (Nat.dvd_mul_right _ _)
    rcases hmid_dvd with ⟨q, hq⟩
    rw [hexp, hsplit, hq]
    have hmod : (1 + p * q + a ^ p) % p = (a ^ p + 1) % p := by
      have h1 : 1 + p * q + a ^ p = (a ^ p + 1) + p * q := by omega
      rw [h1, Nat.add_mul_mod_self_left]
    rw [hmod, Nat.add_mod, ih, ← Nat.add_mod]

theorem fermat_little_pow_pred {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    a ^ (p - 1) % p = 1 := by
  have hflt := fermat_little_mod hp a
  have hp_eq : p = (p - 1) + 1 := by have := hp.1; omega
  have ha_mod : a ^ p = a ^ (p - 1) * a := by
    conv => lhs; rw [hp_eq, Nat.pow_succ]
  rw [ha_mod] at hflt
  have h1le : 1 ≤ a ^ (p - 1) := by
    by_cases ha0 : a = 0
    · subst ha0; exact False.elim (hnd (Nat.dvd_zero p))
    · exact Nat.pow_pos (by omega)
  have hdvd : p ∣ (a ^ (p - 1) - 1) * a := by
    have heq : (a ^ (p - 1) - 1) * a + a = a ^ (p - 1) * a := by
      rw [Nat.mul_sub_right_distrib, Nat.one_mul]
      have hle : a ≤ a ^ (p - 1) * a := Nat.le_mul_of_pos_left a h1le
      omega
    have hmod_add := Nat.add_mod ((a ^ (p - 1) - 1) * a) a p
    rw [heq, hflt] at hmod_add
    have hp_pos : 0 < p := by have := hp.1; omega
    have hlt1 : ((a ^ (p - 1) - 1) * a) % p < p := Nat.mod_lt _ hp_pos
    have hlt2 : a % p < p := Nat.mod_lt _ hp_pos
    have hmod0 : ((a ^ (p - 1) - 1) * a) % p = 0 := by
      by_cases hsum : ((a ^ (p - 1) - 1) * a) % p + a % p < p
      · rw [Nat.mod_eq_of_lt hsum] at hmod_add; omega
      · have hwrap : (((a ^ (p - 1) - 1) * a) % p + a % p) % p =
            (((a ^ (p - 1) - 1) * a) % p + a % p) - p := by
          have heq' : ((a ^ (p - 1) - 1) * a) % p + a % p =
              ((((a ^ (p - 1) - 1) * a) % p + a % p) - p) + p := by omega
          conv => lhs; rw [heq']
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hwrap] at hmod_add; omega
    exact Nat.dvd_of_mod_eq_zero hmod0
  have hdvd1 : p ∣ a ^ (p - 1) - 1 :=
    dvd_of_gcd_one_mul_right (prime_coprime_of_not_dvd hp hnd) hdvd
  have hpm : (a ^ (p - 1) - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd1
  have hadd1 : (a ^ (p - 1) - 1) + 1 = a ^ (p - 1) := by omega
  have hp2 := hp.1
  rw [← hadd1, Nat.add_mod, hpm, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-! ### Constructive Gauss's Lemma for `2` & Quadratic Reciprocity for `-2` -/

private def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

private theorem prime_not_dvd_fact {p m : Nat} (hp : IsPrime p) (hmp : m < p) :
    ¬ (p ∣ natFact m) := by
  induction m with
  | zero =>
    intro h
    simp only [natFact] at h
    have := Nat.le_of_dvd (by decide) h
    have := hp.1; omega
  | succ m ih =>
    intro hdvd
    simp only [natFact] at hdvd
    rcases (prime_dvd_mul_iff hp).mp hdvd with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos m) h1; omega
    · exact ih (by omega) h2

private def prodEvens : Nat → Nat
  | 0 => 1
  | n + 1 => (2 * (n + 1)) * prodEvens n

private def prodOdds : Nat → Nat
  | 0 => 1
  | n + 1 => (2 * n + 1) * prodOdds n

private theorem prodEvens_eq (n : Nat) : prodEvens n = 2 ^ n * natFact n := by
  induction n with
  | zero => simp [prodEvens, natFact]
  | succ n ih =>
    simp only [prodEvens, natFact, ih, Nat.pow_succ]
    ac_rfl

private theorem prodEvens_mul_prodOdds (m : Nat) :
    prodEvens (m / 2) * prodOdds ((m + 1) / 2) = natFact m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hev : m % 2 = 0
    · have hd1 : (m + 1) / 2 = m / 2 := by omega
      have hd2 : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      have hodd_val : 2 * ((m + 1) / 2) + 1 = m + 1 := by omega
      rw [hd1, hd2, prodOdds, hodd_val, ← Nat.mul_assoc, Nat.mul_comm (prodEvens (m / 2)) (m + 1),
          Nat.mul_assoc, ih, natFact]
    · have hd1 : (m + 1) / 2 = m / 2 + 1 := by omega
      have hd2 : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
      have hev_val : 2 * (m / 2 + 1) = m + 1 := by omega
      rw [hd1, hd2, prodEvens, hev_val, Nat.mul_assoc, ih, natFact]

private def prodTwoRange (a : Nat) : Nat → Nat
  | 0 => 1
  | len + 1 => (2 * (a + len + 1)) * prodTwoRange a len

private theorem prodEvens_split (a b : Nat) :
    prodEvens (a + b) = prodEvens a * prodTwoRange a b := by
  induction b with
  | zero => simp [prodTwoRange]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h, prodEvens, prodTwoRange, ih]
    ac_rfl

private def prodOddRange (p a : Nat) : Nat → Nat
  | 0 => 1
  | len + 1 => (p - 2 * (a + len + 1)) * prodOddRange p a len

private theorem prodTwoRange_congr_prodOddRange (p a len : Nat) (h : 2 * (a + len) ≤ p) :
    (p : Int) ∣ ((prodTwoRange a len : Nat) : Int) -
      (-1 : Int) ^ len * ((prodOddRange p a len : Nat) : Int) := by
  induction len with
  | zero =>
    simp only [prodTwoRange, prodOddRange, Int.pow_zero, Int.one_mul, Int.sub_self]
    exact Int.dvd_zero _
  | succ len ih =>
    have hle : 2 * (a + len + 1) ≤ p := by omega
    have ih' := ih (by omega)
    rcases ih' with ⟨q, hq⟩
    simp only [prodTwoRange, prodOddRange, Int.pow_succ]
    have hsub : ((p - 2 * (a + len + 1) : Nat) : Int) = (p : Int) - ((2 * (a + len + 1) : Nat) : Int) := by
      omega
    rw [Int.ofNat_mul (2 * (a + len + 1)), Int.ofNat_mul (p - 2 * (a + len + 1)), hsub]
    refine ⟨((2 * (a + len + 1) : Nat) : Int) * q +
        (-1 : Int) ^ len * ((prodOddRange p a len : Nat) : Int), ?_⟩
    have h2eq : ((prodTwoRange a len : Nat) : Int) =
        (-1 : Int) ^ len * ((prodOddRange p a len : Nat) : Int) + (p : Int) * q := by omega
    rw [h2eq]
    let X : Int := ((2 * (a + len + 1) : Nat) : Int)
    let S : Int := (-1 : Int) ^ len
    let R : Int := ((prodOddRange p a len : Nat) : Int)
    let P : Int := (p : Int)
    change X * (S * R + P * q) - (S * (-1)) * ((P - X) * R) = P * (X * q + S * R)
    have h1 : X * (S * R + P * q) = X * (S * R) + X * (P * q) := Int.mul_add _ _ _
    have h2 : (S * (-1)) * ((P - X) * R) = -(S * ((P - X) * R)) := by
      rw [Int.mul_neg, Int.mul_one, Int.neg_mul]
    have h3 : (P - X) * R = P * R - X * R := Int.sub_mul P X R
    have h4 : S * (P * R - X * R) = S * (P * R) - S * (X * R) := Int.mul_sub S _ _
    have h5 : X * (S * R) = S * (X * R) := by ac_rfl
    have h6 : X * (P * q) = P * (X * q) := by ac_rfl
    have h7 : S * (P * R) = P * (S * R) := by ac_rfl
    rw [h1, h2, h3, h4, h5, h6, h7, Int.mul_add]
    omega

private theorem prodOddRange_eq_prodOdds (m : Nat) :
    prodOddRange (2 * m + 1) (m / 2) (m - m / 2) = prodOdds ((m + 1) / 2) := by
  have hgen : ∀ k : Nat, k ≤ m - m / 2 →
      prodOddRange (2 * m + 1) (m / 2) k * prodOdds (m - m / 2 - k) = prodOdds (m - m / 2) := by
    intro k
    induction k with
    | zero => intro _; simp [prodOddRange]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hsub1 : m - m / 2 - k = (m - m / 2 - (k + 1)) + 1 := by omega
      have hval : 2 * m + 1 - 2 * (m / 2 + k + 1) = 2 * (m - m / 2 - (k + 1)) + 1 := by omega
      rw [prodOddRange, hval]
      rw [hsub1, prodOdds] at ih'
      rw [← ih']
      ac_rfl
  have htot := hgen (m - m / 2) (Nat.le_refl _)
  rw [Nat.sub_self, prodOdds, Nat.mul_one] at htot
  have hlen : m - m / 2 = (m + 1) / 2 := by omega
  rw [← hlen]
  exact htot

/-- Constructive Gauss's Lemma for `2`: for every odd prime `p = 2*m + 1`,
    `p ∣ 2^m - (-1)^((m+1)/2)` in `Int`. -/
theorem gauss_lemma_two {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    let m := p / 2
    (p : Int) ∣ ((2 ^ m : Nat) : Int) - (-1 : Int) ^ ((m + 1) / 2) := by
  intro m
  have hp_eq : p = 2 * m + 1 := by dsimp [m]; omega
  have hsplit := prodEvens_split (m / 2) (m - m / 2)
  have hm_eq : m / 2 + (m - m / 2) = m := by omega
  rw [hm_eq, prodEvens_eq m] at hsplit
  have hcongr := prodTwoRange_congr_prodOddRange (2 * m + 1) (m / 2) (m - m / 2) (by omega)
  rw [prodOddRange_eq_prodOdds m] at hcongr
  rcases hcongr with ⟨q, hq⟩
  have hmul : ((prodEvens (m / 2) : Nat) : Int) * ((prodTwoRange (m / 2) (m - m / 2) : Nat) : Int) =
      ((2 ^ m : Nat) : Int) * ((natFact m : Nat) : Int) := by
    exact_mod_cast hsplit.symm
  have hfact_eq : ((prodEvens (m / 2) : Nat) : Int) * ((prodOdds ((m + 1) / 2) : Nat) : Int) =
      ((natFact m : Nat) : Int) := by
    exact_mod_cast prodEvens_mul_prodOdds m
  have hu_eq : m - m / 2 = (m + 1) / 2 := by omega
  rw [hu_eq] at hq hmul
  have hdiff : (((2 ^ m : Nat) : Int) - (-1 : Int) ^ ((m + 1) / 2)) * ((natFact m : Nat) : Int) =
      (p : Int) * (((prodEvens (m / 2) : Nat) : Int) * q) := by
    rw [Int.sub_mul, ← hmul, ← hfact_eq, hp_eq]
    have h1 : ((prodEvens (m / 2) : Nat) : Int) *
        (((prodTwoRange (m / 2) ((m + 1) / 2) : Nat) : Int) -
          (-1 : Int) ^ ((m + 1) / 2) * ((prodOdds ((m + 1) / 2) : Nat) : Int)) =
        ((prodEvens (m / 2) : Nat) : Int) * (((2 * m + 1 : Nat) : Int) * q) :=
      congrArg (((prodEvens (m / 2) : Nat) : Int) * ·) hq
    rw [Int.mul_sub] at h1
    have h2 : ((prodEvens (m / 2) : Nat) : Int) *
        ((-1 : Int) ^ ((m + 1) / 2) * ((prodOdds ((m + 1) / 2) : Nat) : Int)) =
        (-1 : Int) ^ ((m + 1) / 2) *
          (((prodEvens (m / 2) : Nat) : Int) * ((prodOdds ((m + 1) / 2) : Nat) : Int)) := by ac_rfl
    have h3 : ((prodEvens (m / 2) : Nat) : Int) * (((2 * m + 1 : Nat) : Int) * q) =
        ((2 * m + 1 : Nat) : Int) * (((prodEvens (m / 2) : Nat) : Int) * q) := by ac_rfl
    rw [h2, h3] at h1
    exact h1
  have hnd : ¬ (p ∣ natFact m) := prime_not_dvd_fact hp (by dsimp [m]; omega)
  have hcop : Nat.gcd p (natFact m) = 1 := prime_coprime_of_not_dvd hp hnd
  obtain ⟨x, y, hxy⟩ := gcd_bezout (natFact m) p
  rw [hcop] at hxy
  let Δ : Int := ((2 ^ m : Nat) : Int) - (-1 : Int) ^ ((m + 1) / 2)
  change (p : Int) ∣ Δ
  refine ⟨Δ * x + ((prodEvens (m / 2) : Nat) : Int) * q * y, ?_⟩
  have h1 : Δ = Δ * ((p : Int) * x + ((natFact m : Nat) : Int) * y) := by rw [hxy]; omega
  rw [Int.mul_add] at h1
  have h2 : Δ * ((p : Int) * x) = (p : Int) * (Δ * x) := by ac_rfl
  have h3 : Δ * (((natFact m : Nat) : Int) * y) = (Δ * ((natFact m : Nat) : Int)) * y := by ac_rfl
  rw [h2, h3, hdiff] at h1
  rw [Int.mul_add]
  have h4 : (p : Int) * (((prodEvens (m / 2) : Nat) : Int) * q) * y =
      (p : Int) * (((prodEvens (m / 2) : Nat) : Int) * q * y) := by ac_rfl
  rw [h4] at h1
  exact h1

private theorem int_ofNat_pow (a k : Nat) : ((a ^ k : Nat) : Int) = (a : Int) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Int.ofNat_mul, ih, Int.pow_succ]

private theorem int_mul_pow (x y : Int) (k : Nat) : (x * y) ^ k = x ^ k * y ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]; ac_rfl

private theorem int_pow_add (x : Int) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => simp [Int.pow_zero, Int.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem nat_mod_sub_one_eq_zero {x p : Nat} (hx : 1 ≤ x) (h : x % p = 1) :
    (x - 1) % p = 0 := by
  have hdiv := Nat.div_add_mod x p
  rw [h] at hdiv
  have hsub : x - 1 = p * (x / p) := by omega
  rw [hsub, Nat.mul_mod_right]

/-- **Constructive Quadratic Reciprocity for `-2`**:
    If an odd prime `p` divides a primitive form `a^2 + 2*b^2` (`Nat.gcd a b = 1`),
    then `p % 8 = 1 ∨ p % 8 = 3`. -/
theorem prime_dvd_prim_a2_plus_2b2_mod8 {p a b : Nat}
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hcop : Nat.gcd a b = 1)
    (hdvd : p ∣ a ^ 2 + 2 * b ^ 2) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  have hp_nd_b : ¬ (p ∣ b) := by
    intro hpb
    have hpb2 : p ∣ 2 * b ^ 2 := by
      rw [Nat.pow_succ, Nat.pow_one]
      exact Nat.dvd_trans hpb (Nat.dvd_trans (Nat.dvd_mul_left b b) (Nat.dvd_mul_left (b * b) 2))
    have hpa2 : p ∣ a ^ 2 := by
      rcases hdvd with ⟨q1, hq1⟩
      rcases hpb2 with ⟨q2, hq2⟩
      refine ⟨q1 - q2, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    rw [Nat.pow_succ, Nat.pow_one] at hpa2
    have hpa : p ∣ a := by rcases (prime_dvd_mul_iff hp).mp hpa2 with h | h <;> exact h
    have hg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    rw [hcop] at hg
    have := Nat.le_of_dvd (by decide) hg
    have := hp.1; omega
  have hp_nd_a : ¬ (p ∣ a) := by
    intro hpa
    have hpa2 : p ∣ a ^ 2 := by
      rw [Nat.pow_succ, Nat.pow_one]
      exact Nat.dvd_trans hpa (Nat.dvd_mul_left a a)
    have hp2b2 : p ∣ 2 * b ^ 2 := by
      rcases hdvd with ⟨q1, hq1⟩
      rcases hpa2 with ⟨q2, hq2⟩
      refine ⟨q1 - q2, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    have hp_nd_2 : ¬ (p ∣ 2) := fun h => by
      have := Nat.le_of_dvd (by decide) h; have := hp.1; omega
    have hpb2 : p ∣ b ^ 2 := by
      rcases (prime_dvd_mul_iff hp).mp hp2b2 with h2 | hb2
      · exact False.elim (hp_nd_2 h2)
      · exact hb2
    rw [Nat.pow_succ, Nat.pow_one] at hpb2
    have hpb : p ∣ b := by rcases (prime_dvd_mul_iff hp).mp hpb2 with h | h <;> exact h
    exact hp_nd_b hpb
  -- By Fermat's Little Theorem: a^(2m) ≡ 1 and b^(2m) ≡ 1 (mod p), while a^2 ≡ (-2) * b^2 (mod p)
  let m := p / 2
  have h2m : 2 * m = p - 1 := by dsimp [m]; omega
  have ha_flt : a ^ (2 * m) % p = 1 := by rw [h2m]; exact fermat_little_pow_pred hp hp_nd_a
  have hb_flt : b ^ (2 * m) % p = 1 := by rw [h2m]; exact fermat_little_pow_pred hp hp_nd_b
  -- Lift `p ∣ a^2 - (-2) * b^2` to `p ∣ (a^2)^m - ((-2)*b^2)^m` in `Int`
  have hpow_congr : ∀ (X Y : Int) (k : Nat), (p : Int) ∣ X - Y → (p : Int) ∣ X ^ k - Y ^ k := by
    intro X Y k hXY
    induction k with
    | zero => simp only [Int.pow_zero, Int.sub_self]; exact Int.dvd_zero _
    | succ k ih =>
      rcases hXY with ⟨q1, hq1⟩
      rcases ih with ⟨q2, hq2⟩
      rw [Int.pow_succ, Int.pow_succ]
      refine ⟨X ^ k * q1 + q2 * Y, ?_⟩
      have h1 : X ^ k * X - Y ^ k * Y = X ^ k * (X - Y) + (X ^ k - Y ^ k) * Y := by
        rw [Int.mul_sub, Int.sub_mul]; omega
      rw [h1, hq1, hq2, Int.mul_add]
      have hL : X ^ k * ((p : Int) * q1) = (p : Int) * (X ^ k * q1) := by ac_rfl
      have hR : (p : Int) * q2 * Y = (p : Int) * (q2 * Y) := by ac_rfl
      rw [hL, hR]
  have hbase : (p : Int) ∣ ((a ^ 2 : Nat) : Int) - (-2 : Int) * ((b ^ 2 : Nat) : Int) := by
    rcases hdvd with ⟨q, hq⟩
    refine ⟨(q : Int), ?_⟩
    have hqI : ((a ^ 2 + 2 * b ^ 2 : Nat) : Int) = (p : Int) * (q : Int) := by
      rw [← Int.ofNat_mul, hq]
    rw [Int.ofNat_add, Int.ofNat_mul] at hqI
    omega
  have hm_congr := hpow_congr ((a ^ 2 : Nat) : Int) ((-2 : Int) * ((b ^ 2 : Nat) : Int)) m hbase
  have ha2m : (((a ^ 2 : Nat) : Int)) ^ m = ((a ^ (2 * m) : Nat) : Int) := by
    rw [← int_ofNat_pow, ← Nat.pow_mul]
  have hb2m : (((-2 : Int) * ((b ^ 2 : Nat) : Int)) ^ m) =
      (-2 : Int) ^ m * ((b ^ (2 * m) : Nat) : Int) := by
    rw [int_mul_pow, ← int_ofNat_pow, ← Nat.pow_mul]
  rw [ha2m, hb2m] at hm_congr
  -- Since a^(2m) ≡ 1 and b^(2m) ≡ 1 (mod p), we get p ∣ 1 - (-2)^m
  have hdvd_a1 : (p : Int) ∣ ((a ^ (2 * m) : Nat) : Int) - 1 := by
    have hpos : 1 ≤ a ^ (2 * m) := by
      by_cases h0 : a = 0
      · subst h0; exact False.elim (hp_nd_a (Nat.dvd_zero p))
      · exact Nat.pow_pos (by omega)
    have hmod0 : (a ^ (2 * m) - 1) % p = 0 := nat_mod_sub_one_eq_zero hpos ha_flt
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod0
    refine ⟨(q : Int), ?_⟩
    have hqI : ((a ^ (2 * m) - 1 : Nat) : Int) = (p : Int) * (q : Int) := by
      rw [← Int.ofNat_mul, hq]
    omega
  have hdvd_b1 : (p : Int) ∣ ((b ^ (2 * m) : Nat) : Int) - 1 := by
    have hpos : 1 ≤ b ^ (2 * m) := by
      by_cases h0 : b = 0
      · subst h0; exact False.elim (hp_nd_b (Nat.dvd_zero p))
      · exact Nat.pow_pos (by omega)
    have hmod0 : (b ^ (2 * m) - 1) % p = 0 := nat_mod_sub_one_eq_zero hpos hb_flt
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod0
    refine ⟨(q : Int), ?_⟩
    have hqI : ((b ^ (2 * m) - 1 : Nat) : Int) = (p : Int) * (q : Int) := by
      rw [← Int.ofNat_mul, hq]
    omega
  have hneg2m_eq1 : (p : Int) ∣ 1 - (-2 : Int) ^ m := by
    rcases hm_congr with ⟨q1, hq1⟩
    rcases hdvd_a1 with ⟨q2, hq2⟩
    rcases hdvd_b1 with ⟨q3, hq3⟩
    refine ⟨q1 - q2 + (-2 : Int) ^ m * q3, ?_⟩
    have h1 : (1 : Int) - (-2 : Int) ^ m =
        (((a ^ (2 * m) : Nat) : Int) - (-2 : Int) ^ m * ((b ^ (2 * m) : Nat) : Int)) -
        (((a ^ (2 * m) : Nat) : Int) - 1) +
        (-2 : Int) ^ m * (((b ^ (2 * m) : Nat) : Int) - 1) := by
      rw [Int.mul_sub, Int.mul_one]; omega
    rw [h1, hq1, hq2, hq3, Int.mul_add, Int.mul_sub]
    have hcomm : (-2 : Int) ^ m * ((p : Int) * q3) = (p : Int) * ((-2 : Int) ^ m * q3) := by ac_rfl
    rw [hcomm]
  -- Combine with Gauss's Lemma for 2: p ∣ 2^m - (-1)^((m+1)/2)
  have hgauss := gauss_lemma_two hp hp_odd
  dsimp only at hgauss
  have hneg2_split : (-2 : Int) ^ m = (-1 : Int) ^ m * ((2 ^ m : Nat) : Int) := by
    have h2 : (-2 : Int) = (-1 : Int) * ((2 : Nat) : Int) := by decide
    rw [h2, int_mul_pow, ← int_ofNat_pow]
  have hsign_dvd : (p : Int) ∣ 1 - (-1 : Int) ^ (m + (m + 1) / 2) := by
    rw [hneg2_split] at hneg2m_eq1
    rcases hneg2m_eq1 with ⟨q1, hq1⟩
    rcases hgauss with ⟨q2, hq2⟩
    refine ⟨q1 + (-1 : Int) ^ m * q2, ?_⟩
    rw [int_pow_add]
    have h1 : (1 : Int) - (-1 : Int) ^ m * (-1 : Int) ^ ((m + 1) / 2) =
        (1 - (-1 : Int) ^ m * ((2 ^ m : Nat) : Int)) +
        (-1 : Int) ^ m * (((2 ^ m : Nat) : Int) - (-1 : Int) ^ ((m + 1) / 2)) := by
      rw [Int.mul_sub]; omega
    rw [h1, hq1, hq2, Int.mul_add]
    have hcomm : (-1 : Int) ^ m * ((p : Int) * q2) = (p : Int) * ((-1 : Int) ^ m * q2) := by ac_rfl
    rw [hcomm]
  -- If p % 8 = 5 or 7, then m + (m+1)/2 is odd, so (-1)^(...) = -1 and p ∣ 2, contradiction!
  by_cases h13 : p % 8 = 1 ∨ p % 8 = 3
  · exact h13
  · exfalso
    have h57 : p % 8 = 5 ∨ p % 8 = 7 := by omega
    have hodd_exp : (m + (m + 1) / 2) % 2 = 1 := by
      dsimp [m]; rcases h57 with h5 | h7 <;> omega
    have hpow_neg1 : ∀ k : Nat, k % 2 = 1 → (-1 : Int) ^ k = -1 := by
      intro k hk
      have hdiv : k = 2 * (k / 2) + 1 := by omega
      have heven : ∀ t : Nat, (-1 : Int) ^ (2 * t) = 1 := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht =>
          have h2t : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
          rw [h2t, Int.pow_succ, Int.pow_succ, iht]; decide
      rw [hdiv, Int.pow_succ, heven (k / 2)]; decide
    rw [hpow_neg1 _ hodd_exp] at hsign_dvd
    have hp2 : (p : Int) ∣ (2 : Int) := by
      rcases hsign_dvd with ⟨q, hq⟩
      exact ⟨q, by omega⟩
    rcases hp2 with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      by_cases hqle : q ≤ 0
      · exfalso
        have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
        have hmul : (p : Int) * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hqle
        omega
      · omega
    have hmul : (p : Int) * 1 ≤ (p : Int) * q :=
      Int.mul_le_mul_of_nonneg_left hq_pos (by omega)
    have hp_ge3 : 3 ≤ p := by have := hp.1; omega
    omega

/-! ### Part A Flagship Theorems: Universal Quadratic-Character Rotation-Difference Obstruction -/

/-- **Theorem A1 (Universal Prime `5, 7 mod 8` Rotation-Difference Obstruction)**:
    For EVERY nontrivial positive Collatz cycle (`∀ j < N, 2 ≤ iterT j x0`) with parity word `W`,
    every nonzero wave-sum difference between two cyclic rotations has a prime divisor `p ≡ 5, 7 (mod 8)`. -/
theorem cycle_rot_diff_has_prime_5_or_7_mod8 {N x0 s₁ s₂ : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hne : wordC (rotL s₁ (parityWord N x0)) ≠ wordC (rotL s₂ (parityWord N x0))) :
    0 < natAbsDiff (wordC (rotL s₁ (parityWord N x0))) (wordC (rotL s₂ (parityWord N x0))) ∧
    ∃ p : Nat, IsPrime p ∧
      p ∣ natAbsDiff (wordC (rotL s₁ (parityWord N x0))) (wordC (rotL s₂ (parityWord N x0))) ∧
      (p % 8 = 5 ∨ p % 8 = 7) := by
  have hpos : 0 < natAbsDiff (wordC (rotL s₁ (parityWord N x0))) (wordC (rotL s₂ (parityWord N x0))) := by
    unfold natAbsDiff; split <;> omega
  have hprops := nontrivial_cycle_denom_props hN hcyc hmin
  dsimp only at hprops
  let D := 2 ^ N - 3 ^ oddCount N x0
  have hs1 : D * iterT s₁ x0 = wordC (rotL s₁ (parityWord N x0)) := hprops.2.2.2.2.2.2.2.2 s₁
  have hs2 : D * iterT s₂ x0 = wordC (rotL s₂ (parityWord N x0)) := hprops.2.2.2.2.2.2.2.2 s₂
  have hD_dvd : D ∣ natAbsDiff (wordC (rotL s₁ (parityWord N x0))) (wordC (rotL s₂ (parityWord N x0))) := by
    unfold natAbsDiff
    rw [← hs1, ← hs2]
    by_cases hle : D * iterT s₁ x0 ≤ D * iterT s₂ x0
    · simp only [hle, ↓reduceIte]
      refine ⟨iterT s₂ x0 - iterT s₁ x0, ?_⟩
      rw [Nat.mul_sub_left_distrib]
    · simp only [hle, ↓reduceIte]
      refine ⟨iterT s₁ x0 - iterT s₂ x0, ?_⟩
      rw [Nat.mul_sub_left_distrib]
  obtain ⟨p, hp, hpdvd, hp57⟩ := exists_prime_5_or_7_mod8_of_mod8 D hprops.2.2.2.2.2.1
  exact ⟨hpos, p, hp, Nat.dvd_trans hpdvd hD_dvd, hp57⟩

/-- **Theorem A2 (Primitive `a² + 2b²` Rotation-Difference Obstruction)**:
    For EVERY nontrivial positive Collatz cycle, no nonzero wave-sum difference between two cyclic
    rotations can equal `2^i * 3^j * (a² + 2b²)` with `Nat.gcd a b = 1` (in particular, never
    a primitive `ℤ[√-2]` norm `a² + 2b²`, and never a `{2, 3}`-smooth integer `2^i * 3^j`). -/
theorem cycle_rot_diff_not_prim_a2_plus_2b2 {N x0 s₁ s₂ i j a b : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ k < N, 2 ≤ iterT k x0)
    (hcop : Nat.gcd a b = 1)
    (hne : wordC (rotL s₁ (parityWord N x0)) ≠ wordC (rotL s₂ (parityWord N x0))) :
    natAbsDiff (wordC (rotL s₁ (parityWord N x0))) (wordC (rotL s₂ (parityWord N x0))) ≠
      2 ^ i * 3 ^ j * (a ^ 2 + 2 * b ^ 2) := by
  intro heq
  obtain ⟨_, p, hp, hpdvd, hp57⟩ := cycle_rot_diff_has_prime_5_or_7_mod8 hN hcyc hmin hne
  rw [heq] at hpdvd
  have hp_odd : p % 2 = 1 := by rcases hp57 with h5 | h7 <;> omega
  have hp_ne2 : ¬ (p ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; have := hp.1; omega
  have hp_ne3 : ¬ (p ∣ 3) := fun h => by
    have hle := Nat.le_of_dvd (by decide) h
    have := hp.1; rcases hp57 with h5 | h7 <;> omega
  have h23 : Nat.gcd p (2 ^ i * 3 ^ j) = 1 :=
    gcd_mul_right_eq_one
      (gcd_pow_right_eq_one (prime_coprime_of_not_dvd hp hp_ne2) i)
      (gcd_pow_right_eq_one (prime_coprime_of_not_dvd hp hp_ne3) j)
  have hpdvd_q : p ∣ a ^ 2 + 2 * b ^ 2 := dvd_of_gcd_one_mul_left h23 hpdvd
  have h13 := prime_dvd_prim_a2_plus_2b2_mod8 hp hp_odd hcop hpdvd_q
  rcases hp57 with h5 | h7 <;> rcases h13 with h1 | h3 <;> omega

/-- Weighted integer linear combination of rotated wave sums `∑ (c, s) ∈ terms, c * wordC (rotL s W)`. -/
def rotLinComb (W : List Bool) : List (Int × Nat) → Int
  | [] => 0
  | (c, s) :: rest => c * (wordC (rotL s W) : Int) + rotLinComb W rest

/-- **Theorem A3 (Universal Linear-Combination Obstruction)**:
    For EVERY nontrivial positive Collatz cycle, every nonzero integer linear combination
    `Δ = ∑ c_i * wordC (rotL s_i W) ≠ 0` has a prime divisor `p ≡ 5, 7 (mod 8)`, and hence
    `|Δ|` can never equal `2^i * 3^j * (a² + 2b²)` with `Nat.gcd a b = 1`. -/
theorem cycle_lincomb_has_prime_5_or_7_mod8 {N x0 : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ k < N, 2 ≤ iterT k x0)
    (terms : List (Int × Nat))
    (hne : rotLinComb (parityWord N x0) terms ≠ 0) :
    0 < (rotLinComb (parityWord N x0) terms).natAbs ∧
    ∃ p : Nat, IsPrime p ∧
      p ∣ (rotLinComb (parityWord N x0) terms).natAbs ∧
      (p % 8 = 5 ∨ p % 8 = 7) := by
  have hpos : 0 < (rotLinComb (parityWord N x0) terms).natAbs := by
    cases h : rotLinComb (parityWord N x0) terms with
    | ofNat n =>
      cases n with
      | zero => exact False.elim (hne h)
      | succ n' => simp [Int.natAbs]
    | negSucc n => simp [Int.natAbs]
  have hprops := nontrivial_cycle_denom_props hN hcyc hmin
  dsimp only at hprops
  let D := 2 ^ N - 3 ^ oddCount N x0
  have hD_dvd_I : ∀ ts : List (Int × Nat), (D : Int) ∣ rotLinComb (parityWord N x0) ts := by
    intro ts
    induction ts with
    | nil => exact Int.dvd_zero _
    | cons hd tl ih =>
      rcases hd with ⟨c, s⟩
      simp only [rotLinComb]
      have hs : D * iterT s x0 = wordC (rotL s (parityWord N x0)) := hprops.2.2.2.2.2.2.2.2 s
      have hsI : ((wordC (rotL s (parityWord N x0)) : Nat) : Int) = (D : Int) * (iterT s x0 : Int) := by
        rw [← Int.ofNat_mul, hs]
      rw [hsI]
      have h1 : (D : Int) ∣ c * ((D : Int) * (iterT s x0 : Int)) :=
        ⟨c * (iterT s x0 : Int), by ac_rfl⟩
      exact Int.dvd_add h1 ih
  have hD_dvd : D ∣ (rotLinComb (parityWord N x0) terms).natAbs := by
    rcases hD_dvd_I terms with ⟨q, hq⟩
    refine ⟨q.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hq
    rw [Int.natAbs_mul, Int.natAbs_ofNat] at h1
    exact h1
  obtain ⟨p, hp, hpdvd, hp57⟩ := exists_prime_5_or_7_mod8_of_mod8 D hprops.2.2.2.2.2.1
  exact ⟨hpos, p, hp, Nat.dvd_trans hpdvd hD_dvd, hp57⟩

/-- **Theorem A4 (Linear-Combination `a² + 2b²` Obstruction)**:
    For EVERY nontrivial positive Collatz cycle, no nonzero integer linear combination of rotated
    wave sums has absolute value `2^i * 3^j * (a² + 2b²)` with `Nat.gcd a b = 1`. -/
theorem cycle_lincomb_not_prim_a2_plus_2b2 {N x0 i j a b : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ k < N, 2 ≤ iterT k x0)
    (hcop : Nat.gcd a b = 1) (terms : List (Int × Nat))
    (hne : rotLinComb (parityWord N x0) terms ≠ 0) :
    (rotLinComb (parityWord N x0) terms).natAbs ≠ 2 ^ i * 3 ^ j * (a ^ 2 + 2 * b ^ 2) := by
  intro heq
  obtain ⟨_, p, hp, hpdvd, hp57⟩ := cycle_lincomb_has_prime_5_or_7_mod8 hN hcyc hmin terms hne
  rw [heq] at hpdvd
  have hp_odd : p % 2 = 1 := by rcases hp57 with h5 | h7 <;> omega
  have hp_ne2 : ¬ (p ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; have := hp.1; omega
  have hp_ne3 : ¬ (p ∣ 3) := fun h => by
    have hle := Nat.le_of_dvd (by decide) h
    have := hp.1; rcases hp57 with h5 | h7 <;> omega
  have h23 : Nat.gcd p (2 ^ i * 3 ^ j) = 1 :=
    gcd_mul_right_eq_one
      (gcd_pow_right_eq_one (prime_coprime_of_not_dvd hp hp_ne2) i)
      (gcd_pow_right_eq_one (prime_coprime_of_not_dvd hp hp_ne3) j)
  have hpdvd_q : p ∣ a ^ 2 + 2 * b ^ 2 := dvd_of_gcd_one_mul_left h23 hpdvd
  have h13 := prime_dvd_prim_a2_plus_2b2_mod8 hp hp_odd hcop hpdvd_q
  rcases hp57 with h5 | h7 <;> rcases h13 with h1 | h3 <;> omega

/-! ## Section 3 (Part B): Christoffel Swap-Pair & Morphic-Christoffel Commutator Obstructions -/

/-! ### Constructive Extended Euclid & Modular Inverse -/

private def extGcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let r := extGcd (b % (a + 1)) (a + 1)
    (r.2 - ((b / (a + 1) : Nat) : Int) * r.1, r.1)
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

private theorem extGcd_spec (a b : Nat) :
    (extGcd a b).1 * (a : Int) + (extGcd a b).2 * (b : Int) = (Nat.gcd a b : Int) := by
  match a with
  | 0 =>
    simp [extGcd]
  | a + 1 =>
    have ih := extGcd_spec (b % (a + 1)) (a + 1)
    have hrec : Nat.gcd (a + 1) b = Nat.gcd (b % (a + 1)) (a + 1) := Nat.gcd_rec (a + 1) b
    have hdivN : (a + 1) * (b / (a + 1)) + b % (a + 1) = b := Nat.div_add_mod b (a + 1)
    have hdivI : (b : Int) = ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) +
        ((b % (a + 1) : Nat) : Int) := by
      have h1 : (((a + 1) * (b / (a + 1)) + b % (a + 1) : Nat) : Int) = (b : Int) := by rw [hdivN]
      rw [Int.ofNat_add, Int.ofNat_mul] at h1; omega
    conv => lhs; unfold extGcd
    dsimp only
    rw [hrec, ← ih, hdivI]
    let x : Int := (extGcd (b % (a + 1)) (a + 1)).1
    let y : Int := (extGcd (b % (a + 1)) (a + 1)).2
    let q : Int := ((b / (a + 1) : Nat) : Int)
    let r : Int := ((b % (a + 1) : Nat) : Int)
    let A : Int := ((a + 1 : Nat) : Int)
    change (y - q * x) * A + x * (A * q + r) = x * r + y * A
    have h1 : (y - q * x) * A = y * A - (q * x) * A := Int.sub_mul y (q * x) A
    have h2 : x * (A * q + r) = x * (A * q) + x * r := Int.mul_add x (A * q) r
    have h3 : (q * x) * A = x * (A * q) := by ac_rfl
    rw [h1, h2, h3]; omega
termination_by a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

theorem exists_mod_inv_of_gcd_one {n m : Nat} (hn : 2 ≤ n) (hcop : Nat.gcd n m = 1) :
    ∃ s : Nat, s < n ∧ (s * m) % n = 1 := by
  have hspec := extGcd_spec m n
  rw [Nat.gcd_comm, hcop] at hspec
  let u := (extGcd m n).1
  let v := (extGcd m n).2
  have hn_pos : (0 : Int) < (n : Int) := by omega
  have hnn : 0 ≤ u % (n : Int) := Int.emod_nonneg u (by omega)
  have hlt : u % (n : Int) < (n : Int) := Int.emod_lt_of_pos u hn_pos
  let s : Nat := (u % (n : Int)).toNat
  have hs_eq : (s : Int) = u % (n : Int) := Int.toNat_of_nonneg hnn
  have hs_lt : s < n := by omega
  have hudiv : (n : Int) * (u / (n : Int)) + (s : Int) = u := by
    rw [hs_eq]; exact Int.ediv_add_emod u (n : Int)
  have hspec' : u * (m : Int) + v * (n : Int) = 1 := hspec
  let k : Int := -((u / (n : Int)) * (m : Int) + v)
  have hsm_I : ((s * m : Nat) : Int) = (n : Int) * k + 1 := by
    rw [Int.ofNat_mul]
    have h1 : u * (m : Int) = ((n : Int) * (u / (n : Int))) * (m : Int) + (s : Int) * (m : Int) := by
      conv => lhs; rw [← hudiv]
      rw [Int.add_mul]
    have h2 : ((n : Int) * (u / (n : Int))) * (m : Int) + v * (n : Int) =
        (n : Int) * ((u / (n : Int)) * (m : Int) + v) := by
      rw [Int.mul_add, Int.mul_assoc, Int.mul_comm v (n : Int)]
    have h3 : (n : Int) * k = -((n : Int) * ((u / (n : Int)) * (m : Int) + v)) := by
      dsimp [k]; rw [Int.mul_neg]
    omega
  have hk_nn : 0 ≤ k := by
    by_cases hneg : k < 0
    · exfalso
      have hk1 : k ≤ -1 := by omega
      have hmul : (n : Int) * k ≤ (n : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left hk1 (by omega)
      omega
    · omega
  have hk_nat : (k.toNat : Int) = k := Int.toNat_of_nonneg hk_nn
  have hsm_N : s * m = 1 + n * k.toNat := by
    have h1 : ((s * m : Nat) : Int) = ((1 + n * k.toNat : Nat) : Int) := by
      rw [Int.ofNat_add, Int.ofNat_mul n k.toNat, hk_nat]; omega
    omega
  refine ⟨s, hs_lt, ?_⟩
  rw [hsm_N, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-! ### Constructive Christoffel Word Properties & Swap-Pair Theorem -/

/-- Lower Christoffel word `dChrLo N r` of length `N` and weight `r`. -/
def dChrLo (N r : Nat) : List Bool :=
  (List.range N).map (fun j => decide ((j * r) / N < ((j + 1) * r) / N))

theorem dStar_length (N r : Nat) : (dStar N r).length = N := by
  simp [dStar]

theorem dChrLo_length (N r : Nat) : (dChrLo N r).length = N := by
  simp [dChrLo]

private theorem div_add_lt_iff {a m n : Nat} (hm : m < n) :
    a / n < (a + m) / n ↔ n ≤ a % n + m := by
  have hn : 0 < n := by omega
  have hdiv := Nat.div_add_mod a n
  have hlt : a % n < n := Nat.mod_lt a hn
  constructor
  · intro h
    by_cases hsum : a % n + m < n
    · exfalso
      have heq : a + m = (a % n + m) + n * (a / n) := by omega
      rw [heq, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hsum] at h
      omega
    · omega
  · intro hge
    have heq : a + m = (a % n + m - n) + n * (a / n + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hrem : (a % n + m - n) / n = 0 := Nat.div_eq_of_lt (by omega)
    rw [heq, Nat.add_mul_div_left _ _ hn, hrem]
    omega

private theorem ceilDiv_eq_div_add_one {a n : Nat} (hn : 1 ≤ n) (hnd : a % n ≠ 0) :
    (a + n - 1) / n = a / n + 1 := by
  have hpos : 0 < n := by omega
  have hdiv := Nat.div_add_mod a n
  have hlt : a % n < n := Nat.mod_lt a hpos
  have heq : a + n - 1 = (a % n - 1) + n * (a / n + 1) := by
    rw [Nat.mul_succ]; omega
  rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem ones_dStar {n m : Nat} (hm : 1 ≤ m) (hmn : m < n) : ones (dStar n m) = m := by
  have hn : 1 ≤ n := by omega
  have hgen : ∀ k : Nat,
      ones ((List.range k).map
        (fun j => decide ((j * m + n - 1) / n < ((j + 1) * m + n - 1) / n))) =
      (k * m + n - 1) / n := by
    intro k
    induction k with
    | zero =>
      simp only [List.range_zero, List.map_nil, ones, Nat.zero_mul, Nat.zero_add]
      exact (Nat.div_eq_of_lt (by omega)).symm
    | succ k ih =>
      rw [List.range_succ, List.map_append, ones_append, ih]
      simp only [List.map_cons, List.map_nil, ones, Nat.add_zero]
      have hstep : ((k + 1) * m + n - 1) = (k * m + n - 1) + m := by
        rw [Nat.succ_mul]; omega
      simp only [hstep]
      have hdiv := Nat.div_add_mod (k * m + n - 1) n
      have hlt := Nat.mod_lt (k * m + n - 1) (by omega : 0 < n)
      by_cases hge : n ≤ (k * m + n - 1) % n + m
      · have hlt_div : (k * m + n - 1) / n < ((k * m + n - 1) + m) / n :=
          (div_add_lt_iff hmn).mpr hge
        have heq1 : ((k * m + n - 1) + m) / n = (k * m + n - 1) / n + 1 := by
          have heq : (k * m + n - 1) + m =
              ((k * m + n - 1) % n + m - n) + n * ((k * m + n - 1) / n + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt (by omega),
              Nat.zero_add]
        simp [heq1]
      · have hnot : ¬ ((k * m + n - 1) / n < ((k * m + n - 1) + m) / n) :=
          fun h => hge ((div_add_lt_iff hmn).mp h)
        have heq0 : ((k * m + n - 1) + m) / n = (k * m + n - 1) / n := by
          have heq : (k * m + n - 1) + m =
              ((k * m + n - 1) % n + m) + n * ((k * m + n - 1) / n) := by omega
          rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt (by omega),
              Nat.zero_add]
        simp [heq0]
  unfold dStar
  rw [hgen n]
  have heq : n * m + n - 1 = (n - 1) + n * m := by omega
  rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem rotL_append_left (A B : List Bool) : rotL A.length (A ++ B) = B ++ A := by
  cases hAB : A ++ B with
  | nil =>
    cases A with
    | nil => cases B <;> simp [rotL] at hAB ⊢
    | cons _ _ => simp at hAB
  | cons x xs =>
    unfold rotL
    dsimp only
    rw [← hAB, List.length_append]
    by_cases hB : B.length = 0
    · have hBn : B = [] := List.eq_nil_of_length_eq_zero hB
      subst hBn
      simp [Nat.mod_self]
    · have hlt : A.length < A.length + B.length := by omega
      rw [Nat.mod_eq_of_lt hlt,
          List.drop_append_of_le_length (Nat.le_refl _),
          List.drop_of_length_le (Nat.le_refl _), List.nil_append,
          List.take_append_of_le_length (Nat.le_refl _),
          List.take_of_length_le (Nat.le_refl _)]

theorem dStar_rotL_eq_dChrLo {n m s : Nat} (hm : 1 ≤ m) (hmn : m < n)
    (hinv : (s * m) % n = 1) :
    rotL s (dStar n m) = dChrLo n m := by
  have hn : 1 ≤ n := by omega
  apply List.ext_getElem
  · rw [rotL_length, dStar_length, dChrLo_length]
  · intro j hj1 hj2
    rw [getElem_rotL]
    have hjn : j < n := by rw [dChrLo_length] at hj2; exact hj2
    have hmod_lt : (j + s) % n < n := Nat.mod_lt _ (by omega)
    simp only [dStar, dChrLo, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    have hstep1 : ((j + s) % n + 1) * m + n - 1 = ((j + s) % n * m + n - 1) + m := by
      rw [Nat.succ_mul]; omega
    have hstep2 : (j + 1) * m = j * m + m := by rw [Nat.succ_mul]
    rw [hstep1, hstep2]
    have hmod_eq : ((j + s) % n * m + n - 1) % n = (j * m) % n := by
      have h1 : ((j + s) % n * m) % n = ((j + s) * m) % n := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have h2 : ((j + s) * m) % n = (j * m + 1) % n := by
        rw [Nat.add_mul, Nat.add_mod, hinv, Nat.add_mod (j * m) 1 n, Nat.mod_eq_of_lt (by omega : 1 < n)]
      have h3 : (j + s) % n * m + n - 1 = (j + s) % n * m + (n - 1) := by omega
      rw [h3, Nat.add_mod, h1, h2, ← Nat.add_mod (j * m + 1) (n - 1) n]
      have h4 : j * m + 1 + (n - 1) = j * m + n := by omega
      rw [h4, Nat.add_mod_right]
    have hiff : ((j + s) % n * m + n - 1) / n < (((j + s) % n * m + n - 1) + m) / n ↔
        (j * m) / n < (j * m + m) / n := by
      rw [div_add_lt_iff hmn, div_add_lt_iff hmn, hmod_eq]
    by_cases h : (j * m) / n < (j * m + m) / n
    · simp only [h, hiff.mpr h, decide_True]
    · have h' : ¬ (((j + s) % n * m + n - 1) / n < (((j + s) % n * m + n - 1) + m) / n) :=
        fun hp => h (hiff.mp hp)
      simp only [h, h', decide_False]

/-- **Constructive Christoffel Swap-Pair Theorem**:
    For every coprime `1 ≤ m < n`, there exists a common prefix `P` and rotations `s₁, s₂`
    such that `rotL s₁ (dStar n m) = P ++ [true, false]` and `rotL s₂ (dStar n m) = P ++ [false, true]`. -/
theorem christoffel_swap_pair {n m : Nat} (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) :
    ∃ (P : List Bool) (s₁ s₂ : Nat),
      rotL s₁ (dStar n m) = P ++ [true, false] ∧
      rotL s₂ (dStar n m) = P ++ [false, true] := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨s, _, hinv⟩ := exists_mod_inv_of_gcd_one hn2 hcop
  have hrot_lo : rotL s (dStar n m) = dChrLo n m := dStar_rotL_eq_dChrLo hm hmn hinv
  let P : List Bool := ((dStar n m).drop 1).take (n - 2)
  have hPlen : P.length = n - 2 := by
    simp only [P, List.length_take, List.length_drop, dStar_length]
    omega
  have hP_get : ∀ (i : Nat) (hi : i < n - 2),
      P[i]'(by rw [hPlen]; exact hi) = (dStar n m)[i + 1]'(by rw [dStar_length]; omega) := by
    intro i hi
    simp only [P, List.getElem_take, List.getElem_drop]
    congr 1; omega
  have hstar_0 : (dStar n m)[0]'(by rw [dStar_length]; omega) = true := by
    simp only [dStar, List.getElem_map, List.getElem_range, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
    have h0 : (n - 1) / n = 0 := Nat.div_eq_of_lt (by omega)
    have h1 : 1 ≤ (m + n - 1) / n := by
      have heq : m + n - 1 = (m - 1) + n * 1 := by omega
      rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt (by omega)]
      omega
    rw [h0]; simp [show 0 < (m + n - 1) / n by omega]
  have hstar_last : (dStar n m)[n - 1]'(by rw [dStar_length]; omega) = false := by
    simp only [dStar, List.getElem_map, List.getElem_range]
    have hn1 : (n - 1) + 1 = n := by omega
    rw [hn1]
    have hR : (n * m + n - 1) / n = m := by
      have heq : n * m + n - 1 = (n - 1) + n * m := by omega
      rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hL : ((n - 1) * m + n - 1) / n = m := by
      have hmul : (n - 1) * m + m = n * m := by
        calc (n - 1) * m + m = (n - 1) * m + 1 * m := by rw [Nat.one_mul]
          _ = ((n - 1) + 1) * m := (Nat.add_mul (n - 1) 1 m).symm
          _ = n * m := by rw [hn1]
      have heq : (n - 1) * m + n - 1 = (n - 1 - m) + n * m := by omega
      rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hL, hR]; simp [Nat.lt_irrefl]
  have hlo_0 : (dChrLo n m)[0]'(by rw [dChrLo_length]; omega) = false := by
    simp only [dChrLo, List.getElem_map, List.getElem_range, Nat.zero_mul, Nat.zero_add,
      Nat.one_mul, Nat.zero_div, Nat.div_eq_of_lt hmn, Nat.lt_irrefl, decide_False]
  have hlo_last : (dChrLo n m)[n - 1]'(by rw [dChrLo_length]; omega) = true := by
    simp only [dChrLo, List.getElem_map, List.getElem_range]
    have hn1 : (n - 1) + 1 = n := by omega
    rw [hn1, Nat.mul_div_right m (by omega : 0 < n)]
    have hL : ((n - 1) * m) / n = m - 1 := by
      have hmul : (n - 1) * m + m = n * m := by
        calc (n - 1) * m + m = (n - 1) * m + 1 * m := by rw [Nat.one_mul]
          _ = ((n - 1) + 1) * m := (Nat.add_mul (n - 1) 1 m).symm
          _ = n * m := by rw [hn1]
      have heq : (n - 1) * m = (n - m) + n * (m - 1) := by
        have hm1 : n * (m - 1) + n = n * m := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hL]; simp [show m - 1 < m by omega]
  have hmid_eq : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < n - 1),
      (dChrLo n m)[k]'(by rw [dChrLo_length]; omega) =
      (dStar n m)[k]'(by rw [dStar_length]; omega) := by
    intro k hk1 hk2
    have hnd1 : (k * m) % n ≠ 0 := by
      intro h0
      have hdvd : n ∣ k * m := Nat.dvd_of_mod_eq_zero h0
      have hnk : n ∣ k := dvd_of_gcd_one_mul_right hcop hdvd
      have hle := Nat.le_of_dvd (by omega) hnk
      omega
    have hnd2 : ((k + 1) * m) % n ≠ 0 := by
      intro h0
      have hdvd : n ∣ (k + 1) * m := Nat.dvd_of_mod_eq_zero h0
      have hnk : n ∣ k + 1 := dvd_of_gcd_one_mul_right hcop hdvd
      have hle := Nat.le_of_dvd (by omega) hnk
      omega
    simp only [dChrLo, dStar, List.getElem_map, List.getElem_range]
    rw [ceilDiv_eq_div_add_one (by omega) hnd1, ceilDiv_eq_div_add_one (by omega) hnd2]
    by_cases h : (k * m) / n < ((k + 1) * m) / n
    · simp [h]
    · have h' : ¬ ((k * m) / n + 1 < ((k + 1) * m) / n + 1) := by omega
      simp [h, h']
  have hstar_decomp : dStar n m = [true] ++ (P ++ [false]) := by
    apply List.ext_getElem
    · simp [dStar_length, hPlen]; omega
    · intro i hi1 hi2
      have hin : i < n := by rw [dStar_length] at hi1; exact hi1
      cases i with
      | zero => exact hstar_0
      | succ j =>
        simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
        rw [List.getElem_append]
        split
        · rename_i hlt
          have hj : j < n - 2 := by rw [hPlen] at hlt; exact hlt
          rw [hP_get j hj]
        · rename_i hge
          have hj : j = n - 2 := by rw [hPlen] at hge; omega
          have hsub : j - P.length = 0 := by rw [hPlen]; omega
          simp only [hsub, List.getElem_cons_zero]
          have hidx : j + 1 = n - 1 := by omega
          simpa [hidx] using hstar_last
  have hlo_decomp : dChrLo n m = [false] ++ (P ++ [true]) := by
    apply List.ext_getElem
    · simp [dChrLo_length, hPlen]; omega
    · intro i hi1 hi2
      have hin : i < n := by rw [dChrLo_length] at hi1; exact hi1
      cases i with
      | zero => exact hlo_0
      | succ j =>
        simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
        rw [List.getElem_append]
        split
        · rename_i hlt
          have hj : j < n - 2 := by rw [hPlen] at hlt; exact hlt
          rw [hP_get j hj]
          exact hmid_eq (j + 1) (by omega) (by omega)
        · rename_i hge
          have hj : j = n - 2 := by rw [hPlen] at hge; omega
          have hsub : j - P.length = 0 := by rw [hPlen]; omega
          simp only [hsub, List.getElem_cons_zero]
          have hidx : j + 1 = n - 1 := by omega
          simpa [hidx] using hlo_last
  refine ⟨P, s + 1, 1, ?_, ?_⟩
  · calc rotL (s + 1) (dStar n m)
      _ = rotL 1 (rotL s (dStar n m)) := (rotL_add 1 s (dStar n m)).symm
      _ = rotL 1 (dChrLo n m) := by rw [hrot_lo]
      _ = rotL ([false].length) ([false] ++ (P ++ [true])) := by rw [hlo_decomp]; rfl
      _ = (P ++ [true]) ++ [false] := rotL_append_left [false] (P ++ [true])
      _ = P ++ [true, false] := by simp [List.append_assoc]
  · calc rotL 1 (dStar n m)
      _ = rotL ([true].length) ([true] ++ (P ++ [false])) := by rw [hstar_decomp]; rfl
      _ = (P ++ [false]) ++ [true] := rotL_append_left [true] (P ++ [false])
      _ = P ++ [false, true] := by simp [List.append_assoc]

/-! ### Morphism Algebra & Commutator Obstruction -/

theorem applyMorph_append (u v w₁ w₂ : List Bool) :
    applyMorph u v (w₁ ++ w₂) = applyMorph u v w₁ ++ applyMorph u v w₂ := by
  induction w₁ with
  | nil => simp [applyMorph]
  | cons b ws ih =>
    cases b <;> simp [applyMorph, ih, List.append_assoc]

theorem applyMorph_length (u v w : List Bool) :
    (applyMorph u v w).length = ones w * u.length + (w.length - ones w) * v.length := by
  induction w with
  | nil => simp [applyMorph, ones]
  | cons b ws ih =>
    have hle := ones_le_length ws
    cases b with
    | true =>
      simp only [applyMorph, List.length_append, ones, ↓reduceIte, List.length_cons, ih]
      have hsub : ws.length + 1 - (1 + ones ws) = ws.length - ones ws := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]; omega
    | false =>
      simp only [applyMorph, List.length_append, ones, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add, List.length_cons, ih]
      have hsub : ws.length + 1 - ones ws = (ws.length - ones ws) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]; omega

theorem ones_applyMorph (u v w : List Bool) :
    ones (applyMorph u v w) = ones w * ones u + (w.length - ones w) * ones v := by
  induction w with
  | nil => simp [applyMorph, ones]
  | cons b ws ih =>
    have hle := ones_le_length ws
    cases b with
    | true =>
      simp only [applyMorph, ones_append, ones, ↓reduceIte, List.length_cons, ih]
      have hsub : ws.length + 1 - (1 + ones ws) = ws.length - ones ws := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]; omega
    | false =>
      simp only [applyMorph, ones_append, ones, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add, List.length_cons, ih]
      have hsub : ws.length + 1 - ones ws = (ws.length - ones ws) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]; omega

theorem applyMorph_rotL_exists (u v : List Bool) (s : Nat) (w : List Bool) :
    ∃ t : Nat, rotL t (applyMorph u v w) = applyMorph u v (rotL s w) := by
  cases w with
  | nil => exact ⟨0, rfl⟩
  | cons b bs =>
    let k := s % (b :: bs).length
    have hW : b :: bs = (b :: bs).take k ++ (b :: bs).drop k := (List.take_append_drop k (b :: bs)).symm
    have hrot : rotL s (b :: bs) = (b :: bs).drop k ++ (b :: bs).take k := rfl
    refine ⟨(applyMorph u v ((b :: bs).take k)).length, ?_⟩
    rw [hrot, applyMorph_append]
    conv => lhs; arg 2; rw [hW, applyMorph_append]
    exact rotL_append_left (applyMorph u v ((b :: bs).take k)) (applyMorph u v ((b :: bs).drop k))

/-- Wave-sum commutator `Γ(u, v) = wordC (u ++ v) - wordC (v ++ u)` of a morphism `true ↦ u, false ↦ v`. -/
def commutatorGamma (u v : List Bool) : Int :=
  (wordC (u ++ v) : Int) - (wordC (v ++ u) : Int)

theorem commutatorGamma_eq (u v : List Bool) :
    commutatorGamma u v =
      (((3 ^ ones v : Nat) : Int) - ((2 ^ v.length : Nat) : Int)) * (wordC u : Int) -
      (((3 ^ ones u : Nat) : Int) - ((2 ^ u.length : Nat) : Int)) * (wordC v : Int) := by
  unfold commutatorGamma
  rw [wordC_append u v, wordC_append v u,
      Int.ofNat_add, Int.ofNat_add, Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_mul,
      Int.sub_mul, Int.sub_mul]
  omega

/-- **Theorem B1 (Morphic-Christoffel Commutator Divisibility Master Theorem)**:
    If a nontrivial positive Collatz cycle has parity word equal to any cyclic rotation of
    `(applyMorph u v (dStar n m))^q` (with `Nat.gcd n m = 1`, `1 ≤ m < n`, `1 ≤ q`),
    then `V := applyMorph u v (dStar n m)` itself closes a nontrivial positive cycle whose
    denominator `D_V = 2^|V| - 3^{ones V}` satisfies `D_V ≥ 5`, `D_V % 8 ∈ {5, 7}`,
    `gcd(D_V, 2) = gcd(D_V, 3) = 1`, `D_V ∣ |Γ(u, v)|`, and `D_V ∣ core23(|Γ(u, v)|)`. -/
theorem morphic_christoffel_commutator_dvd {N x0 n m q s : Nat} {u v : List Bool}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hpw : parityWord N x0 = rotL s (repeatWord q (applyMorph u v (dStar n m)))) :
    let V := applyMorph u v (dStar n m)
    let D := 2 ^ V.length - 3 ^ ones V
    3 ≤ V.length ∧ 1 ≤ ones V ∧ 3 ^ ones V < 2 ^ V.length ∧
      5 ≤ D ∧ (D % 8 = 5 ∨ D % 8 = 7) ∧
      Nat.gcd D 2 = 1 ∧ Nat.gcd D 3 = 1 ∧
      D ∣ (commutatorGamma u v).natAbs ∧
      D ∣ core23 (commutatorGamma u v).natAbs ∧
      (∃ x1 : Nat, iterT V.length x1 = x1 ∧ parityWord V.length x1 = V ∧
        ∀ j < V.length, 2 ≤ iterT j x1) := by
  intro V D
  have hrot_rep : rotL s (repeatWord q V) = repeatWord q (rotL s V) := rotL_repeatWord s q V
  rw [hrot_rep] at hpw
  have hN_eq : N = q * V.length := by
    have hlen := congrArg List.length hpw
    rw [parityWord_length, repeatWord_length, rotL_length] at hlen
    exact hlen
  have hVpos : 1 ≤ V.length := by
    by_cases h0 : V.length = 0
    · rw [h0, Nat.mul_zero] at hN_eq; omega
    · omega
  rw [hN_eq] at hcyc hmin hpw
  have hred := cycle_repeatWord_reduce hq hVpos (rotL_length s V) hcyc hmin hpw
  rcases hred with ⟨hcyc0, hpw0, hmin0⟩
  -- Shift x0 by s' so that parityWord V.length x1 = V
  let s' := (V.length - s % V.length) % V.length
  let x1 := iterT s' x0
  have hcyc1 : iterT V.length x1 = x1 := iterT_cycle_shift hcyc0 s'
  have hmin1 : ∀ j < V.length, 2 ≤ iterT j x1 := by
    intro j _
    have hshift : iterT j x1 = iterT ((s' + j) % V.length) x0 := by
      dsimp [x1]
      rw [← iterT_add]
      have hdiv := Nat.div_add_mod (s' + j) V.length
      have hq' : ∀ t : Nat, iterT (V.length * t) x0 = x0 := by
        intro t
        induction t with
        | zero => simp [iterT]
        | succ t iht => rw [Nat.mul_succ, iterT_add, iht, hcyc0]
      conv => lhs; rw [← hdiv, iterT_add, hq' ((s' + j) / V.length)]
    rw [hshift]
    exact hmin0 _ (Nat.mod_lt _ (by omega))
  have hpw1 : parityWord V.length x1 = V := by
    dsimp [x1]
    rw [← parityWord_cycle_rotL hVpos hcyc0 s', hpw0, rotL_add]
    have hsum_mod : (s + s') % V.length = 0 := by
      dsimp [s']
      have hlt : s % V.length < V.length := Nat.mod_lt s (by omega)
      by_cases h0 : s % V.length = 0
      · rw [Nat.add_mod, h0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.zero_mod]
      · rw [Nat.add_mod, Nat.mod_mod]
        have hlt2 : V.length - s % V.length < V.length := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        have heq : s % V.length + (V.length - s % V.length) = V.length := by omega
        rw [heq, Nat.mod_self]
    rw [← rotL_mod, hsum_mod, rotL_zero]
  -- Extract cycle denominator properties on (V.length, x1)
  have hprops := nontrivial_cycle_denom_props hVpos hcyc1 hmin1
  dsimp only at hprops
  have hones_eq : oddCount V.length x1 = ones V := by rw [← ones_parityWord, hpw1]
  rw [hones_eq] at hprops
  -- Apply Christoffel swap pair and morphism rotation bridge
  obtain ⟨P, s₁, s₂, hs1, hs2⟩ := christoffel_swap_pair hm hmn hcop
  obtain ⟨t₁, ht1⟩ := applyMorph_rotL_exists u v s₁ (dStar n m)
  obtain ⟨t₂, ht2⟩ := applyMorph_rotL_exists u v s₂ (dStar n m)
  rw [hs1, applyMorph_append] at ht1
  rw [hs2, applyMorph_append] at ht2
  let Q := applyMorph u v P
  have htf : applyMorph u v [true, false] = u ++ v := by simp [applyMorph]
  have hft : applyMorph u v [false, true] = v ++ u := by simp [applyMorph]
  rw [htf] at ht1
  rw [hft] at ht2
  -- Compute rotation difference: 2^|Q| * |Γ(u, v)|
  have hc1 : wordC (rotL t₁ V) = 3 ^ (ones u + ones v) * wordC Q + 2 ^ Q.length * wordC (u ++ v) := by
    rw [ht1, wordC_append, ones_append]
  have hc2 : wordC (rotL t₂ V) = 3 ^ (ones u + ones v) * wordC Q + 2 ^ Q.length * wordC (v ++ u) := by
    rw [ht2, wordC_append, ones_append, Nat.add_comm (ones v) (ones u)]
  have hdiff_eq : natAbsDiff (wordC (rotL t₁ V)) (wordC (rotL t₂ V)) =
      2 ^ Q.length * (commutatorGamma u v).natAbs := by
    rw [hc1, hc2]
    unfold natAbsDiff commutatorGamma
    have hnat_int : ∀ a b : Nat, ((a : Int) - (b : Int)).natAbs = if a ≤ b then b - a else a - b := by
      intro a b
      by_cases h : a ≤ b
      · simp only [h, ↓reduceIte]
        have heq : (a : Int) - (b : Int) = -((b - a : Nat) : Int) := by omega
        rw [heq, Int.natAbs_neg, Int.natAbs_ofNat]
      · simp only [h, ↓reduceIte]
        have heq : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
        rw [heq, Int.natAbs_ofNat]
    rw [hnat_int (wordC (u ++ v)) (wordC (v ++ u))]
    have h2pos : 0 < 2 ^ Q.length := Nat.pow_pos (by decide)
    by_cases hle : wordC (u ++ v) ≤ wordC (v ++ u)
    · have hle' : 3 ^ (ones u + ones v) * wordC Q + 2 ^ Q.length * wordC (u ++ v) ≤
          3 ^ (ones u + ones v) * wordC Q + 2 ^ Q.length * wordC (v ++ u) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _
      simp only [hle, hle', ↓reduceIte]
      rw [Nat.mul_sub_left_distrib]; omega
    · have hgt : wordC (v ++ u) < wordC (u ++ v) := by omega
      have hlt' : ¬ (3 ^ (ones u + ones v) * wordC Q + 2 ^ Q.length * wordC (u ++ v) ≤
          3 ^ (ones u + ones v) * wordC Q + 2 ^ Q.length * wordC (v ++ u)) := by
        have hm' := Nat.mul_lt_mul_of_pos_left hgt h2pos
        omega
      simp only [hle, hlt', ↓reduceIte]
      rw [Nat.mul_sub_left_distrib]; omega
  -- D divides both wordC(rotL t₁ V) and wordC(rotL t₂ V), hence their difference
  have hD_dvd_diff : D ∣ natAbsDiff (wordC (rotL t₁ V)) (wordC (rotL t₂ V)) := by
    have h1 : D * iterT t₁ x1 = wordC (rotL t₁ V) := by
      have := hprops.2.2.2.2.2.2.2.2 t₁; rwa [hpw1] at this
    have h2 : D * iterT t₂ x1 = wordC (rotL t₂ V) := by
      have := hprops.2.2.2.2.2.2.2.2 t₂; rwa [hpw1] at this
    unfold natAbsDiff
    rw [← h1, ← h2]
    by_cases hle : D * iterT t₁ x1 ≤ D * iterT t₂ x1
    · simp only [hle, ↓reduceIte]; exact ⟨iterT t₂ x1 - iterT t₁ x1, (Nat.mul_sub_left_distrib _ _ _).symm⟩
    · simp only [hle, ↓reduceIte]; exact ⟨iterT t₁ x1 - iterT t₂ x1, (Nat.mul_sub_left_distrib _ _ _).symm⟩
  rw [hdiff_eq] at hD_dvd_diff
  have hD_gcd2 : Nat.gcd D 2 = 1 := hprops.2.2.2.2.2.2.1
  have hD_gcd3 : Nat.gcd D 3 = 1 := hprops.2.2.2.2.2.2.2.1
  have hD_dvd_gamma : D ∣ (commutatorGamma u v).natAbs :=
    dvd_of_gcd_one_mul_left (gcd_pow_right_eq_one hD_gcd2 Q.length) hD_dvd_diff
  have hD_dvd_core : D ∣ core23 (commutatorGamma u v).natAbs :=
    dvd_core23_of_dvd hD_gcd2 hD_gcd3 hD_dvd_gamma
  exact ⟨hprops.1, hprops.2.1, hprops.2.2.2.1, hprops.2.2.2.2.1, hprops.2.2.2.2.2.1,
    hD_gcd2, hD_gcd3, hD_dvd_gamma, hD_dvd_core, ⟨x1, hcyc1, hpw1, hmin1⟩⟩

/-- **Theorem B2 (Prime `5, 7 mod 8` Morphic-Christoffel Exclusion)**:
    If `Γ(u, v) ≠ 0` and no prime `p ≡ 5, 7 (mod 8)` divides `|Γ(u, v)|`, then NO nontrivial
    positive Collatz cycle can have parity word equal to any cyclic rotation of
    `(applyMorph u v (dStar n m))^q` for any coprime `1 ≤ m < n` and any `q ≥ 1`. -/
theorem morphic_christoffel_no_cycle_of_no_prime_5_7_mod8 {N x0 n m q s : Nat} {u v : List Bool}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hno57 : ∀ p : Nat, IsPrime p → p ∣ (commutatorGamma u v).natAbs → ¬ (p % 8 = 5 ∨ p % 8 = 7)) :
    parityWord N x0 ≠ rotL s (repeatWord q (applyMorph u v (dStar n m))) := by
  intro hpw
  have hres := morphic_christoffel_commutator_dvd hN hcyc hmin hm hmn hcop hq hpw
  dsimp only at hres
  obtain ⟨p, hp, hpdvd, hp57⟩ := exists_prime_5_or_7_mod8_of_mod8 _ hres.2.2.2.2.1
  exact hno57 p hp (Nat.dvd_trans hpdvd hres.2.2.2.2.2.2.2.1) hp57

/-- **Theorem B3 (Primitive `a² + 2b²` Morphic-Christoffel Exclusion)**:
    Whenever `|Γ(u, v)| = 2^i * 3^j * (a² + 2b²)` with `Nat.gcd a b = 1` (in particular, whenever
    `|Γ(u, v)| = 2^i * 3^j` is `{2, 3}`-smooth, or a primitive `ℤ[√-2]` norm), NO nontrivial
    positive Collatz cycle can have parity word equal to any cyclic rotation of
    `(applyMorph u v (dStar n m))^q` for any coprime `1 ≤ m < n` and any `q ≥ 1`. -/
theorem morphic_christoffel_no_cycle_of_prim_a2_plus_2b2 {N x0 n m q s i j a b : Nat}
    {u v : List Bool}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ k < N, 2 ≤ iterT k x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hcopab : Nat.gcd a b = 1)
    (hgamma : (commutatorGamma u v).natAbs = 2 ^ i * 3 ^ j * (a ^ 2 + 2 * b ^ 2)) :
    parityWord N x0 ≠ rotL s (repeatWord q (applyMorph u v (dStar n m))) := by
  apply morphic_christoffel_no_cycle_of_no_prime_5_7_mod8 hN hcyc hmin hm hmn hcop hq
  intro p hp hpdvd hp57
  rw [hgamma] at hpdvd
  have hp_odd : p % 2 = 1 := by rcases hp57 with h5 | h7 <;> omega
  have hp_ne2 : ¬ (p ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; have := hp.1; omega
  have hp_ne3 : ¬ (p ∣ 3) := fun h => by
    have hle := Nat.le_of_dvd (by decide) h
    have := hp.1; rcases hp57 with h5 | h7 <;> omega
  have h23 : Nat.gcd p (2 ^ i * 3 ^ j) = 1 :=
    gcd_mul_right_eq_one
      (gcd_pow_right_eq_one (prime_coprime_of_not_dvd hp hp_ne2) i)
      (gcd_pow_right_eq_one (prime_coprime_of_not_dvd hp hp_ne3) j)
  have hpdvd_q : p ∣ a ^ 2 + 2 * b ^ 2 := dvd_of_gcd_one_mul_left h23 hpdvd
  have h13 := prime_dvd_prim_a2_plus_2b2_mod8 hp hp_odd hcopab hpdvd_q
  rcases hp57 with h5 | h7 <;> rcases h13 with h1 | h3 <;> omega

/-! ### Three Infinite Non-Sturmian Morphism Families & Non-Smooth Block-Exchange Morphisms -/

/-- Family I (`μ_k`, `k ≥ 0`): `u = 1^{k+1} 0`, `v = 0 1^k 0`, with exact commutator `Γ = -3^{2k+1}`. -/
def fam1U (k : Nat) : List Bool := List.replicate (k + 1) true ++ [false]
def fam1V (k : Nat) : List Bool := [false] ++ List.replicate k true ++ [false]

/-- Family II (`ν_k`, `k ≥ 0`): `u = 1^{k+1} 00`, `v = 1^k 00`, with exact commutator `Γ = -2^k * 3^{k+1}`. -/
def fam2U (k : Nat) : List Bool := List.replicate (k + 1) true ++ [false, false]
def fam2V (k : Nat) : List Bool := List.replicate k true ++ [false, false]

/-- Family III (`ρ_k`, `k ≥ 0`): `u = 1^k 0 1`, `v = 1^{k+1} 00`, with exact commutator `Γ = -2^k * 3^{k+2}`. -/
def fam3U (k : Nat) : List Bool := List.replicate k true ++ [false, true]
def fam3V (k : Nat) : List Bool := List.replicate (k + 1) true ++ [false, false]

private theorem wordC_append_false (w : List Bool) : wordC (w ++ [false]) = wordC w := by
  rw [wordC_append]; simp [wordC, ones]

private theorem wordC_replicate_true_int (k : Nat) :
    (wordC (List.replicate k true) : Int) = ((3 ^ k : Nat) : Int) - ((2 ^ k : Nat) : Int) := by
  have h := wordC_replicate_true k
  omega

theorem commutatorGamma_fam1 (k : Nat) :
    commutatorGamma (fam1U k) (fam1V k) = -((3 ^ (2 * k + 1) : Nat) : Int) := by
  rw [commutatorGamma_eq]
  have hlu : (fam1U k).length = k + 2 := by simp [fam1U]
  have hlv : (fam1V k).length = k + 2 := by simp [fam1V]
  have hou : ones (fam1U k) = k + 1 := by simp [fam1U, ones_append, ones_replicate_true, ones]; omega
  have hov : ones (fam1V k) = k := by simp [fam1V, ones_append, ones_replicate_true, ones]
  have hcu : (wordC (fam1U k) : Int) = ((3 ^ (k + 1) : Nat) : Int) - ((2 ^ (k + 1) : Nat) : Int) := by
    unfold fam1U; rw [wordC_append_false, wordC_replicate_true_int]
  have hcv : (wordC (fam1V k) : Int) = 2 * (((3 ^ k : Nat) : Int) - ((2 ^ k : Nat) : Int)) := by
    unfold fam1V
    rw [List.append_assoc, List.cons_append, List.nil_append]
    change ((2 * wordC (List.replicate k true ++ [false]) : Nat) : Int) = _
    rw [wordC_append_false, Int.ofNat_mul, wordC_replicate_true_int]; rfl
  rw [hlu, hlv, hou, hov, hcu, hcv]
  let P3 : Int := ((3 ^ k : Nat) : Int)
  let P2 : Int := ((2 ^ k : Nat) : Int)
  have h3_1 : ((3 ^ (k + 1) : Nat) : Int) = 3 * P3 := by
    rw [Nat.pow_succ, Int.ofNat_mul, Int.mul_comm]; rfl
  have h2_1 : ((2 ^ (k + 1) : Nat) : Int) = 2 * P2 := by
    rw [Nat.pow_succ, Int.ofNat_mul, Int.mul_comm]; rfl
  have h2_2 : ((2 ^ (k + 2) : Nat) : Int) = 4 * P2 := by
    rw [Nat.pow_succ, Nat.pow_succ, Int.ofNat_mul, Int.ofNat_mul]; dsimp [P2]; omega
  have h3_2k1 : ((3 ^ (2 * k + 1) : Nat) : Int) = 3 * (P3 * P3) := by
    have heq : 2 * k + 1 = (k + k) + 1 := by omega
    rw [heq, Nat.pow_succ, Nat.pow_add, Int.ofNat_mul, Int.ofNat_mul]
    dsimp [P3]; ac_rfl
  rw [h3_1, h2_1, h2_2, h3_2k1]
  have hA : (P3 - 4 * P2) * (3 * P3 - 2 * P2) =
      3 * (P3 * P3) - 14 * (P3 * P2) + 8 * (P2 * P2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : P3 * (3 * P3) = 3 * (P3 * P3) := by ac_rfl
    have t2 : P3 * (2 * P2) = 2 * (P3 * P2) := by ac_rfl
    have t3 : (4 * P2) * (3 * P3) = 12 * (P3 * P2) := by
      have : (4 * P2) * (3 * P3) = (4 * 3) * (P3 * P2) := by ac_rfl
      rw [this]; rfl
    have t4 : (4 * P2) * (2 * P2) = 8 * (P2 * P2) := by
      have : (4 * P2) * (2 * P2) = (4 * 2) * (P2 * P2) := by ac_rfl
      rw [this]; rfl
    rw [t1, t2, t3, t4]; omega
  have hB : (3 * P3 - 4 * P2) * (2 * (P3 - P2)) =
      6 * (P3 * P3) - 14 * (P3 * P2) + 8 * (P2 * P2) := by
    rw [Int.mul_sub 2 P3 P2, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : (3 * P3) * (2 * P3) = 6 * (P3 * P3) := by
      have : (3 * P3) * (2 * P3) = (3 * 2) * (P3 * P3) := by ac_rfl
      rw [this]; rfl
    have t2 : (3 * P3) * (2 * P2) = 6 * (P3 * P2) := by
      have : (3 * P3) * (2 * P2) = (3 * 2) * (P3 * P2) := by ac_rfl
      rw [this]; rfl
    have t3 : (4 * P2) * (2 * P3) = 8 * (P3 * P2) := by
      have : (4 * P2) * (2 * P3) = (4 * 2) * (P3 * P2) := by ac_rfl
      rw [this]; rfl
    have t4 : (4 * P2) * (2 * P2) = 8 * (P2 * P2) := by
      have : (4 * P2) * (2 * P2) = (4 * 2) * (P2 * P2) := by ac_rfl
      rw [this]; rfl
    rw [t1, t2, t3, t4]; omega
  rw [hA, hB]; omega

theorem commutatorGamma_fam2 (k : Nat) :
    commutatorGamma (fam2U k) (fam2V k) = -((2 ^ k * 3 ^ (k + 1) : Nat) : Int) := by
  rw [commutatorGamma_eq]
  have hlu : (fam2U k).length = k + 3 := by simp [fam2U]
  have hlv : (fam2V k).length = k + 2 := by simp [fam2V]
  have hou : ones (fam2U k) = k + 1 := by simp [fam2U, ones_append, ones_replicate_true, ones]; omega
  have hov : ones (fam2V k) = k := by simp [fam2V, ones_append, ones_replicate_true, ones]
  have hcu : (wordC (fam2U k) : Int) = ((3 ^ (k + 1) : Nat) : Int) - ((2 ^ (k + 1) : Nat) : Int) := by
    unfold fam2U
    have : List.replicate (k + 1) true ++ [false, false] =
        (List.replicate (k + 1) true ++ [false]) ++ [false] := by simp [List.append_assoc]
    rw [this, wordC_append_false, wordC_append_false, wordC_replicate_true_int]
  have hcv : (wordC (fam2V k) : Int) = ((3 ^ k : Nat) : Int) - ((2 ^ k : Nat) : Int) := by
    unfold fam2V
    have : List.replicate k true ++ [false, false] =
        (List.replicate k true ++ [false]) ++ [false] := by simp [List.append_assoc]
    rw [this, wordC_append_false, wordC_append_false, wordC_replicate_true_int]
  rw [hlu, hlv, hou, hov, hcu, hcv]
  let P3 : Int := ((3 ^ k : Nat) : Int)
  let P2 : Int := ((2 ^ k : Nat) : Int)
  have h3_1 : ((3 ^ (k + 1) : Nat) : Int) = 3 * P3 := by
    rw [Nat.pow_succ, Int.ofNat_mul, Int.mul_comm]; rfl
  have h2_1 : ((2 ^ (k + 1) : Nat) : Int) = 2 * P2 := by
    rw [Nat.pow_succ, Int.ofNat_mul, Int.mul_comm]; rfl
  have h2_2 : ((2 ^ (k + 2) : Nat) : Int) = 4 * P2 := by
    rw [Nat.pow_succ, Nat.pow_succ, Int.ofNat_mul, Int.ofNat_mul]; dsimp [P2]; omega
  have h2_3 : ((2 ^ (k + 3) : Nat) : Int) = 8 * P2 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_mul]
    dsimp [P2]; omega
  have hrhs : ((2 ^ k * 3 ^ (k + 1) : Nat) : Int) = 3 * (P3 * P2) := by
    rw [Int.ofNat_mul, Nat.pow_succ, Int.ofNat_mul]; dsimp [P3, P2]; ac_rfl
  rw [h3_1, h2_1, h2_2, h2_3, hrhs]
  have hA : (P3 - 4 * P2) * (3 * P3 - 2 * P2) =
      3 * (P3 * P3) - 14 * (P3 * P2) + 8 * (P2 * P2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : P3 * (3 * P3) = 3 * (P3 * P3) := by ac_rfl
    have t2 : P3 * (2 * P2) = 2 * (P3 * P2) := by ac_rfl
    have t3 : (4 * P2) * (3 * P3) = 12 * (P3 * P2) := by
      have : (4 * P2) * (3 * P3) = (4 * 3) * (P3 * P2) := by ac_rfl
      rw [this]; rfl
    have t4 : (4 * P2) * (2 * P2) = 8 * (P2 * P2) := by
      have : (4 * P2) * (2 * P2) = (4 * 2) * (P2 * P2) := by ac_rfl
      rw [this]; rfl
    rw [t1, t2, t3, t4]; omega
  have hB : (3 * P3 - 8 * P2) * (P3 - P2) =
      3 * (P3 * P3) - 11 * (P3 * P2) + 8 * (P2 * P2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : (3 * P3) * P3 = 3 * (P3 * P3) := by ac_rfl
    have t2 : (3 * P3) * P2 = 3 * (P3 * P2) := by ac_rfl
    have t3 : (8 * P2) * P3 = 8 * (P3 * P2) := by ac_rfl
    have t4 : (8 * P2) * P2 = 8 * (P2 * P2) := by ac_rfl
    rw [t1, t2, t3, t4]; omega
  rw [hA, hB]; omega

theorem commutatorGamma_fam3 (k : Nat) :
    commutatorGamma (fam3U k) (fam3V k) = -((2 ^ k * 3 ^ (k + 2) : Nat) : Int) := by
  rw [commutatorGamma_eq]
  have hlu : (fam3U k).length = k + 2 := by simp [fam3U]
  have hlv : (fam3V k).length = k + 3 := by simp [fam3V]
  have hou : ones (fam3U k) = k + 1 := by simp [fam3U, ones_append, ones_replicate_true, ones]
  have hov : ones (fam3V k) = k + 1 := by simp [fam3V, ones_append, ones_replicate_true, ones]; omega
  have hcu : (wordC (fam3U k) : Int) = ((3 ^ (k + 1) : Nat) : Int) - ((2 ^ k : Nat) : Int) := by
    unfold fam3U
    rw [wordC_append]
    simp only [ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero,
      List.length_replicate, wordC, Nat.pow_zero, Nat.mul_zero, Nat.pow_one]
    have h1 := wordC_replicate_true k
    have h3 : 3 * 3 ^ k = 3 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hcv : (wordC (fam3V k) : Int) = ((3 ^ (k + 1) : Nat) : Int) - ((2 ^ (k + 1) : Nat) : Int) := by
    unfold fam3V
    have : List.replicate (k + 1) true ++ [false, false] =
        (List.replicate (k + 1) true ++ [false]) ++ [false] := by simp [List.append_assoc]
    rw [this, wordC_append_false, wordC_append_false, wordC_replicate_true_int]
  rw [hlu, hlv, hou, hov, hcu, hcv]
  let Q3 : Int := ((3 ^ (k + 1) : Nat) : Int)
  let P2 : Int := ((2 ^ k : Nat) : Int)
  have h2_1 : ((2 ^ (k + 1) : Nat) : Int) = 2 * P2 := by
    rw [Nat.pow_succ, Int.ofNat_mul, Int.mul_comm]; rfl
  have h2_2 : ((2 ^ (k + 2) : Nat) : Int) = 4 * P2 := by
    rw [Nat.pow_succ, Nat.pow_succ, Int.ofNat_mul, Int.ofNat_mul]; dsimp [P2]; omega
  have h2_3 : ((2 ^ (k + 3) : Nat) : Int) = 8 * P2 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_mul]
    dsimp [P2]; omega
  have hrhs : ((2 ^ k * 3 ^ (k + 2) : Nat) : Int) = 3 * (Q3 * P2) := by
    rw [Int.ofNat_mul, Nat.pow_succ 3 (k + 1), Int.ofNat_mul]; dsimp [Q3, P2]; ac_rfl
  rw [h2_1, h2_2, h2_3, hrhs]
  have hA : (Q3 - 8 * P2) * (Q3 - P2) =
      Q3 * Q3 - 9 * (Q3 * P2) + 8 * (P2 * P2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : (8 * P2) * Q3 = 8 * (Q3 * P2) := by ac_rfl
    have t2 : (8 * P2) * P2 = 8 * (P2 * P2) := by ac_rfl
    rw [t1, t2]; omega
  have hB : (Q3 - 4 * P2) * (Q3 - 2 * P2) =
      Q3 * Q3 - 6 * (Q3 * P2) + 8 * (P2 * P2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : Q3 * (2 * P2) = 2 * (Q3 * P2) := by ac_rfl
    have t2 : (4 * P2) * Q3 = 4 * (Q3 * P2) := by ac_rfl
    have t3 : (4 * P2) * (2 * P2) = 8 * (P2 * P2) := by
      have : (4 * P2) * (2 * P2) = (4 * 2) * (P2 * P2) := by ac_rfl
      rw [this]; rfl
    rw [t1, t2, t3]; omega
  rw [hA, hB]; omega

/-- **Theorem B4 (Family I Unconditional Exclusion, all `k ≥ 0`)**:
    For all `k ≥ 0`, coprime `1 ≤ m < n`, `q ≥ 1`, and `s`, no nontrivial positive Collatz cycle
    can have parity word `rotL s (repeatWord q (applyMorph (1^{k+1} 0) (0 1^k 0) (dStar n m)))`. -/
theorem no_cycle_morphic_fam1 {N x0 k n m q s : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q) :
    parityWord N x0 ≠ rotL s (repeatWord q (applyMorph (fam1U k) (fam1V k) (dStar n m))) := by
  apply morphic_christoffel_no_cycle_of_prim_a2_plus_2b2
    (i := 0) (j := 2 * k + 1) (a := 1) (b := 0) hN hcyc hmin hm hmn hcop hq (by decide)
  rw [commutatorGamma_fam1, Int.natAbs_neg, Int.natAbs_ofNat]; simp

/-- **Theorem B5 (Family II Unconditional Exclusion, all `k ≥ 0`)**:
    For all `k ≥ 0`, coprime `1 ≤ m < n`, `q ≥ 1`, and `s`, no nontrivial positive Collatz cycle
    can have parity word `rotL s (repeatWord q (applyMorph (1^{k+1} 00) (1^k 00) (dStar n m)))`. -/
theorem no_cycle_morphic_fam2 {N x0 k n m q s : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q) :
    parityWord N x0 ≠ rotL s (repeatWord q (applyMorph (fam2U k) (fam2V k) (dStar n m))) := by
  apply morphic_christoffel_no_cycle_of_prim_a2_plus_2b2
    (i := k) (j := k + 1) (a := 1) (b := 0) hN hcyc hmin hm hmn hcop hq (by decide)
  rw [commutatorGamma_fam2, Int.natAbs_neg, Int.natAbs_ofNat]; simp

/-- **Theorem B6 (Family III Unconditional Exclusion, all `k ≥ 0`)**:
    For all `k ≥ 0`, coprime `1 ≤ m < n`, `q ≥ 1`, and `s`, no nontrivial positive Collatz cycle
    can have parity word `rotL s (repeatWord q (applyMorph (1^k 0 1) (1^{k+1} 00) (dStar n m)))`. -/
theorem no_cycle_morphic_fam3 {N x0 k n m q s : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q) :
    parityWord N x0 ≠ rotL s (repeatWord q (applyMorph (fam3U k) (fam3V k) (dStar n m))) := by
  apply morphic_christoffel_no_cycle_of_prim_a2_plus_2b2
    (i := k) (j := k + 2) (a := 1) (b := 0) hN hcyc hmin hm hmn hcop hq (by decide)
  rw [commutatorGamma_fam3, Int.natAbs_neg, Int.natAbs_ofNat]; simp

/-- **Theorem B7 (Non-Smooth Block-Exchange Morphism `111 / 0`, `Γ = -19 = -(1² + 2·3²)`)**:
    Unconditionally excludes all cyclic rotations of `(applyMorph [1,1,1] [0] (dStar n m))^q`. -/
theorem no_cycle_morphic_111_0 {N x0 n m q s : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q) :
    parityWord N x0 ≠
      rotL s (repeatWord q (applyMorph [true, true, true] [false] (dStar n m))) := by
  apply morphic_christoffel_no_cycle_of_prim_a2_plus_2b2
    (i := 0) (j := 0) (a := 1) (b := 3) hN hcyc hmin hm hmn hcop hq (by decide)
  decide

/-- **Theorem B8 (Non-Smooth Block-Exchange Morphism `11111 / 0`, `Γ = -211 = -(7² + 2·9²)`)**:
    Unconditionally excludes all cyclic rotations of `(applyMorph [1,1,1,1,1] [0] (dStar n m))^q`. -/
theorem no_cycle_morphic_11111_0 {N x0 n m q s : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q) :
    parityWord N x0 ≠
      rotL s (repeatWord q (applyMorph [true, true, true, true, true] [false] (dStar n m))) := by
  apply morphic_christoffel_no_cycle_of_prim_a2_plus_2b2
    (i := 0) (j := 0) (a := 7) (b := 9) hN hcyc hmin hm hmn hcop hq (by decide)
  decide

/-- **Known Special Case Recovered (Knight 2023/2026 `1 / 0`, `Γ = -1`)**:
    Note (N2 Novelty Audit): This `u = [true], v = [false]` specialization is a known result
    (Knight 2023/2026; reproved here as a 3-line corollary of Theorem B3, NOT claimed as new). -/
theorem no_cycle_christoffel_knight_reproof {N x0 n m q s : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q) :
    parityWord N x0 ≠ rotL s (repeatWord q (dStar n m)) := by
  have hid : ∀ w : List Bool, applyMorph [true] [false] w = w := by
    intro w; induction w with
    | nil => rfl
    | cons b ws ih => cases b <;> simp [applyMorph, ih]
  rw [← hid (dStar n m)]
  apply morphic_christoffel_no_cycle_of_prim_a2_plus_2b2
    (i := 0) (j := 0) (a := 1) (b := 0) hN hcyc hmin hm hmn hcop hq (by decide)
  decide

/-! ## Section 4 (Part C): Herschfeld-Pillai Elementary Modular Elimination & `D ≥ 101` -/

/-! ### Constructive Modular Exponentiation & Periodicity -/

private def powMod (a : Nat) : Nat → Nat → Nat
  | 0, m => 1 % m
  | e + 1, m => (powMod a e m * a) % m

private theorem powMod_eq (a e m : Nat) : powMod a e m = a ^ e % m := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    simp only [powMod, ih, Nat.pow_succ]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private def powModSq (a m : Nat) : Nat → Nat
  | 0 => a % m
  | e + 1 =>
    let x := powModSq a m e
    (x * x) % m

private theorem powModSq_eq (a m e : Nat) : powModSq a m e = a ^ (2 ^ e) % m := by
  induction e with
  | zero => simp [powModSq]
  | succ e ih =>
    simp only [powModSq, ih]
    rw [Nat.pow_succ 2 e, Nat.mul_two, Nat.pow_add, ← Nat.mul_mod]

private theorem pow_pow_mod_one {a e m : Nat} (h1 : a ^ e % m = 1) (q : Nat) :
    (a ^ e) ^ q % m = 1 % m := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, h1, Nat.mul_one, Nat.mod_mod]

private theorem pow_mod_periodic {a e m : Nat} (h1 : a ^ e % m = 1) (n : Nat) :
    a ^ n % m = a ^ (n % e) % m := by
  have hdiv := Nat.div_add_mod n e
  conv => lhs; rw [← hdiv, Nat.pow_add, Nat.pow_mul]
  rw [Nat.mul_mod, pow_pow_mod_one h1 (n / e), ← Nat.mul_mod, Nat.one_mul]

/-! ### Covering-Congruence Engine (`mod 2^a` + Prime `p`, Log-Depth Tree) -/

private def checkNoPow2Tree (p target : Nat) : Nat → Nat → Bool
  | 0, cur2 => cur2 != target
  | e + 1, cur2 =>
    checkNoPow2Tree p target e cur2 &&
    checkNoPow2Tree p target e ((cur2 * powModSq 2 p e) % p)

private theorem checkNoPow2Tree_sound (p target e start cur2 : Nat)
    (hcur : cur2 = 2 ^ start % p)
    (hok : checkNoPow2Tree p target e cur2 = true) :
    ∀ j < 2 ^ e, 2 ^ (start + j) % p ≠ target := by
  induction e generalizing start cur2 with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [checkNoPow2Tree, bne_iff_ne, ne_eq] at hok
    rw [Nat.add_zero, ← hcur]; exact hok
  | succ e ih =>
    simp only [checkNoPow2Tree, Bool.and_eq_true] at hok
    have hright : (cur2 * powModSq 2 p e) % p = 2 ^ (start + 2 ^ e) % p := by
      rw [hcur, powModSq_eq, ← Nat.mul_mod, ← Nat.pow_add]
    intro j hj
    have hpow : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [Nat.pow_succ, Nat.mul_two]
    by_cases hlt : j < 2 ^ e
    · exact ih start cur2 hcur hok.1 j hlt
    · have hj' : j - 2 ^ e < 2 ^ e := by omega
      have hidx : start + j = (start + 2 ^ e) + (j - 2 ^ e) := by omega
      rw [hidx]
      exact ih (start + 2 ^ e) ((cur2 * powModSq 2 p e) % p) hright hok.2 (j - 2 ^ e) hj'

private def checkHerschfeldTree (d mod2a p e2 : Nat) : Nat → Nat → Nat → Bool
  | 0, cur3a, cur3p =>
    if (cur3a + d) % mod2a == 0 then
      checkNoPow2Tree p ((cur3p + d) % p) e2 (1 % p)
    else true
  | e + 1, cur3a, cur3p =>
    checkHerschfeldTree d mod2a p e2 e cur3a cur3p &&
    checkHerschfeldTree d mod2a p e2 e
      ((cur3a * powModSq 3 mod2a e) % mod2a)
      ((cur3p * powModSq 3 p e) % p)

private theorem checkHerschfeldTree_sound (d mod2a p e2 e start cur3a cur3p : Nat)
    (h3a : cur3a = 3 ^ start % mod2a) (h3p : cur3p = 3 ^ start % p)
    (hok : checkHerschfeldTree d mod2a p e2 e cur3a cur3p = true) :
    ∀ j < 2 ^ e, (3 ^ (start + j) + d) % mod2a = 0 →
      ∀ t < 2 ^ e2, 2 ^ t % p ≠ (3 ^ (start + j) + d) % p := by
  induction e generalizing start cur3a cur3p with
  | zero =>
    intro j hj hmod0 t ht
    have hj0 : j = 0 := by omega
    subst hj0
    rw [Nat.add_zero] at hmod0 ⊢
    simp only [checkHerschfeldTree] at hok
    have hcur0 : (cur3a + d) % mod2a = 0 := by
      rw [h3a, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmod0
    have hbeq : ((cur3a + d) % mod2a == 0) = true := by simp [hcur0]
    simp only [hbeq, ↓reduceIte] at hok
    have hcurp : (cur3p + d) % p = (3 ^ start + d) % p := by
      rw [h3p, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [← hcurp]
    have hres := checkNoPow2Tree_sound p ((cur3p + d) % p) e2 0 (1 % p) (by simp) hok t ht
    simpa using hres
  | succ e ih =>
    simp only [checkHerschfeldTree, Bool.and_eq_true] at hok
    have hnexta : (cur3a * powModSq 3 mod2a e) % mod2a = 3 ^ (start + 2 ^ e) % mod2a := by
      rw [h3a, powModSq_eq, ← Nat.mul_mod, ← Nat.pow_add]
    have hnextp : (cur3p * powModSq 3 p e) % p = 3 ^ (start + 2 ^ e) % p := by
      rw [h3p, powModSq_eq, ← Nat.mul_mod, ← Nat.pow_add]
    intro j hj hmod0 t ht
    have hpow : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [Nat.pow_succ, Nat.mul_two]
    by_cases hlt : j < 2 ^ e
    · exact ih start cur3a cur3p h3a h3p hok.1 j hlt hmod0 t ht
    · have hj' : j - 2 ^ e < 2 ^ e := by omega
      have hidx : start + j = (start + 2 ^ e) + (j - 2 ^ e) := by omega
      rw [hidx] at hmod0 ⊢
      exact ih (start + 2 ^ e)
        ((cur3a * powModSq 3 mod2a e) % mod2a) ((cur3p * powModSq 3 p e) % p)
        hnexta hnextp hok.2 (j - 2 ^ e) hj' hmod0 t ht

private theorem herschfeld_mod2a_prime_elim
    {d a p o2 e2 e3 N r : Nat}
    (ho2 : 1 ≤ o2) (he2 : o2 ≤ 2 ^ e2)
    (h3a : powModSq 3 (2 ^ a) e3 = 1)
    (h3p : powModSq 3 p e3 = 1)
    (h2p : 2 ^ o2 % p = 1)
    (hchk : checkHerschfeldTree d (2 ^ a) p e2 e3 (1 % 2 ^ a) (1 % p) = true)
    (hlt : 3 ^ r < 2 ^ N) (heq : 2 ^ N - 3 ^ r = d) :
    N < a := by
  by_cases hge : a ≤ N
  · exfalso
    have hsum : 2 ^ N = 3 ^ r + d := by omega
    have h2a_dvd : 2 ^ a ∣ 2 ^ N := by
      refine ⟨2 ^ (N - a), ?_⟩
      rw [← Nat.pow_add]; congr 1; omega
    have hmod_a : (3 ^ r + d) % 2 ^ a = 0 := by
      rw [← hsum]; exact Nat.mod_eq_zero_of_dvd h2a_dvd
    rw [powModSq_eq] at h3a h3p
    have hord3_pos : 0 < 2 ^ e3 := Nat.pow_pos (by decide)
    let r0 := r % 2 ^ e3
    have hr0_lt : r0 < 2 ^ e3 := Nat.mod_lt r hord3_pos
    have h3r_a : 3 ^ r % 2 ^ a = 3 ^ r0 % 2 ^ a := pow_mod_periodic h3a r
    have h3r_p : 3 ^ r % p = 3 ^ r0 % p := pow_mod_periodic h3p r
    have hmod_r0_a : (3 ^ r0 + d) % 2 ^ a = 0 := by
      rw [Nat.add_mod, ← h3r_a, ← Nat.add_mod]; exact hmod_a
    have hNmod_lt : N % o2 < 2 ^ e2 := Nat.lt_of_lt_of_le (Nat.mod_lt N (by omega)) he2
    have hne := checkHerschfeldTree_sound d (2 ^ a) p e2 e3 0 (1 % 2 ^ a) (1 % p)
      (by simp) (by simp) hchk r0 hr0_lt (by simpa using hmod_r0_a)
      (N % o2) hNmod_lt
    simp only [Nat.zero_add] at hne
    have h2N_p : 2 ^ (N % o2) % p = (3 ^ r0 + d) % p := by
      rw [← pow_mod_periodic h2p N, hsum, Nat.add_mod, h3r_p, ← Nat.add_mod]
    exact hne h2N_p
  · omega

/-! ### Difference-of-Squares Elimination (`d ∈ {7, 31, 55, 95}`) -/

private theorem diff_of_squares_pow2_pow3_bound {t s d : Nat}
    (hd : d ≤ 100) (hlt : 3 ^ (2 * s) < 2 ^ (2 * t))
    (heq : 2 ^ (2 * t) - 3 ^ (2 * s) = d) :
    t ≤ 4 := by
  have h2sq : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [Nat.two_mul, Nat.pow_add]
  have h3sq : 3 ^ (2 * s) = 3 ^ s * 3 ^ s := by rw [Nat.two_mul, Nat.pow_add]
  have h3lt2 : 3 ^ s < 2 ^ t := by
    by_cases hge : 2 ^ t ≤ 3 ^ s
    · exfalso
      have hmul := Nat.mul_le_mul hge hge
      omega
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
    by_cases ht6 : 6 ≤ t
    · have h2t_ge : 64 ≤ 2 ^ t := by
        calc 64 = 2 ^ 6 := by decide
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht6
      have h3s_le : 3 ^ s ≤ 36 := by omega
      have hprod : 28 * 64 ≤ (2 ^ t - 3 ^ s) * (2 ^ t + 3 ^ s) :=
        Nat.mul_le_mul (by omega) (Nat.le_trans h2t_ge (Nat.le_add_right _ _))
      omega
    · have ht_eq : t = 5 := by omega
      subst ht_eq
      have h2_5 : 2 ^ 5 = 32 := by decide
      rw [h2_5] at h3lt2 hfact
      have hs_le : s ≤ 3 := by
        by_cases hs4 : 4 ≤ s
        · have h81 : 81 ≤ 3 ^ s := by
            calc 81 = 3 ^ 4 := by decide
              _ ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) hs4
          omega
        · omega
      have h3s_le : 3 ^ s ≤ 27 := by
        calc 3 ^ s ≤ 3 ^ 3 := Nat.pow_le_pow_right (by decide) hs_le
          _ = 27 := by decide
      have hprod : 5 * 32 ≤ (32 - 3 ^ s) * (32 + 3 ^ s) :=
        Nat.mul_le_mul (by omega) (Nat.le_add_right 32 (3 ^ s))
      omega
  · omega

private theorem pow3_mod8_eq_one_imp_even {r : Nat} (h : 3 ^ r % 8 = 1) : r % 2 = 0 := by
  have h3_2 : 3 ^ 2 % 8 = 1 := by decide
  have hper := pow_mod_periodic h3_2 r
  rw [h] at hper
  have hlt : r % 2 < 2 := Nat.mod_lt r (by decide)
  by_cases h1 : r % 2 = 1
  · rw [h1] at hper; simp at hper
  · omega

private theorem pow2_mod3_eq_one_imp_even {N : Nat} (h : 2 ^ N % 3 = 1) : N % 2 = 0 := by
  have h2_2 : 2 ^ 2 % 3 = 1 := by decide
  have hper := pow_mod_periodic h2_2 N
  rw [h] at hper
  have hlt : N % 2 < 2 := Nat.mod_lt N (by decide)
  by_cases h1 : N % 2 = 1
  · rw [h1] at hper; simp at hper
  · omega

private theorem herschfeld_diff_sq_mod3 {N r d : Nat}
    (hN3 : 3 ≤ N) (hr : 1 ≤ r) (hd100 : d ≤ 100) (hd8 : d % 8 = 7) (hd3 : d % 3 = 1)
    (hlt : 3 ^ r < 2 ^ N) (heq : 2 ^ N - 3 ^ r = d) :
    N ≤ 8 := by
  have hsum : 2 ^ N = 3 ^ r + d := by omega
  have h8_dvd : 8 ∣ 2 ^ N := by
    refine ⟨2 ^ (N - 3), ?_⟩
    have h8 : 8 = 2 ^ 3 := by decide
    rw [h8, ← Nat.pow_add]; congr 1; omega
  have h3r_mod8 : 3 ^ r % 8 = 1 := by
    have h0 : (3 ^ r + d) % 8 = 0 := by rw [← hsum]; exact Nat.mod_eq_zero_of_dvd h8_dvd
    omega
  have hr_even : r % 2 = 0 := pow3_mod8_eq_one_imp_even h3r_mod8
  have h3_dvd : 3 ∣ 3 ^ r := by
    refine ⟨3 ^ (r - 1), ?_⟩
    conv => lhs; rw [show r = (r - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h2N_mod3 : 2 ^ N % 3 = 1 := by
    have h30 : 3 ^ r % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd
    rw [hsum, Nat.add_mod, h30, Nat.zero_add, Nat.mod_mod, hd3]
  have hN_even : N % 2 = 0 := pow2_mod3_eq_one_imp_even h2N_mod3
  have hr_eq : r = 2 * (r / 2) := by omega
  have hN_eq : N = 2 * (N / 2) := by omega
  rw [hr_eq, hN_eq] at hlt heq
  have ht := diff_of_squares_pow2_pow3_bound hd100 hlt heq
  omega

private theorem herschfeld_diff_sq_d95 {N r : Nat}
    (hN4 : 4 ≤ N) (hlt : 3 ^ r < 2 ^ N) (heq : 2 ^ N - 3 ^ r = 95) :
    N ≤ 8 := by
  have hsum : 2 ^ N = 3 ^ r + 95 := by omega
  have h16_dvd : 16 ∣ 2 ^ N := by
    refine ⟨2 ^ (N - 4), ?_⟩
    have h16 : 16 = 2 ^ 4 := by decide
    rw [h16, ← Nat.pow_add]; congr 1; omega
  have h3r_mod16 : 3 ^ r % 16 = 1 := by
    have h0 : (3 ^ r + 95) % 16 = 0 := by rw [← hsum]; exact Nat.mod_eq_zero_of_dvd h16_dvd
    omega
  have hr_mod4 : r % 4 = 0 := by
    have h3_4 : 3 ^ 4 % 16 = 1 := by decide
    have hper := pow_mod_periodic h3_4 r
    rw [h3r_mod16] at hper
    have hlt4 : r % 4 < 4 := Nat.mod_lt r (by decide)
    by_cases h1 : r % 4 = 1
    · rw [h1] at hper; simp at hper
    · by_cases h2 : r % 4 = 2
      · rw [h2] at hper; simp at hper
      · by_cases h3 : r % 4 = 3
        · rw [h3] at hper; simp at hper
        · omega
  have h3r_mod5 : 3 ^ r % 5 = 1 := by
    have h3_4 : 3 ^ 4 % 5 = 1 := by decide
    rw [pow_mod_periodic h3_4 r, hr_mod4]
  have h2N_mod5 : 2 ^ N % 5 = 1 := by
    rw [hsum, Nat.add_mod, h3r_mod5]
  have hN_mod4 : N % 4 = 0 := by
    have h2_4 : 2 ^ 4 % 5 = 1 := by decide
    have hper := pow_mod_periodic h2_4 N
    rw [h2N_mod5] at hper
    have hlt4 : N % 4 < 4 := Nat.mod_lt N (by decide)
    by_cases h1 : N % 4 = 1
    · rw [h1] at hper; simp at hper
    · by_cases h2 : N % 4 = 2
      · rw [h2] at hper; simp at hper
      · by_cases h3 : N % 4 = 3
        · rw [h3] at hper; simp at hper
        · omega
  have hr_eq : r = 2 * (r / 2) := by omega
  have hN_eq : N = 2 * (N / 2) := by omega
  rw [hr_eq, hN_eq] at hlt heq
  have ht := diff_of_squares_pow2_pow3_bound (by decide : 95 ≤ 100) hlt heq
  omega

/-- **Theorem C0 (Herschfeld-Pillai Modular Bound up to `D ≤ 100`)**:
    For ALL integers `N ≥ 3` and `r ≥ 1` with `3^r < 2^N`, if `2^N - 3^r ≤ 100`, then `N ≤ 8`.
    Proved purely elementarily via covering congruences (`mod 2^a`, `a ≤ 10`, primes
    `{5, 17, 41, 193, 257}`) and difference-of-squares, with zero Baker/Rhin hypotheses. -/
theorem pow2_sub_pow3_le_100_imp_N_le_8 {N r : Nat}
    (hN : 3 ≤ N) (hr : 1 ≤ r) (hlt : 3 ^ r < 2 ^ N) (hle : 2 ^ N - 3 ^ r ≤ 100) :
    N ≤ 8 := by
  -- First eliminate N = 9 directly (2^9 = 512, 3^5 = 243, 3^6 = 729)
  have hne9 : N ≠ 9 := by
    intro h9; subst h9
    by_cases hr6 : 6 ≤ r
    · have h729 : 729 ≤ 3 ^ r := by
        calc 729 = 3 ^ 6 := by decide
          _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr6
      have h512 : 2 ^ 9 = 512 := by decide
      omega
    · have h243 : 3 ^ r ≤ 243 := by
        calc 3 ^ r ≤ 3 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 243 := by decide
      have h512 : 2 ^ 9 = 512 := by decide
      omega
  -- Reduce to the 16 admissible values of d = 2^N - 3^r in [5, 100] with d % 8 ∈ {5, 7} and 3 ∤ d
  generalize hd_eq : 2 ^ N - 3 ^ r = d
  rw [hd_eq] at hle
  have hd_mod8 : d % 8 = 5 ∨ d % 8 = 7 := by
    have h8_dvd : 8 ∣ 2 ^ N := by
      refine ⟨2 ^ (N - 3), ?_⟩
      have h8 : 8 = 2 ^ 3 := by decide
      rw [h8, ← Nat.pow_add]; congr 1; omega
    have h2N8 : 2 ^ N % 8 = 0 := Nat.mod_eq_zero_of_dvd h8_dvd
    have h3_2 : 3 ^ 2 % 8 = 1 := by decide
    have h3r8 : 3 ^ r % 8 = 1 ∨ 3 ^ r % 8 = 3 := by
      rw [pow_mod_periodic h3_2 r]
      have hlt2 : r % 2 < 2 := Nat.mod_lt r (by decide)
      by_cases h0 : r % 2 = 0
      · left; rw [h0]
      · right
        have h1 : r % 2 = 1 := by omega
        rw [h1]
    have hsum : 2 ^ N = 3 ^ r + d := by omega
    have h0 : (3 ^ r + d) % 8 = 0 := by rw [← hsum]; exact h2N8
    rcases h3r8 with h1 | h3
    · right; omega
    · left; omega
  have hd_mod3 : d % 3 ≠ 0 := by
    intro h0
    have h3_dvd : 3 ∣ 3 ^ r := by
      refine ⟨3 ^ (r - 1), ?_⟩
      conv => lhs; rw [show r = (r - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have h2N_dvd3 : 3 ∣ 2 ^ N := by
      have hsum : 2 ^ N = 3 ^ r + d := by omega
      rw [hsum]; exact Nat.dvd_add h3_dvd (Nat.dvd_of_mod_eq_zero h0)
    exact pow2_mod3_ne_zero N (Nat.mod_eq_zero_of_dvd h2N_dvd3)
  have hd_cases : d = 5 ∨ d = 7 ∨ d = 13 ∨ d = 23 ∨ d = 29 ∨ d = 31 ∨ d = 37 ∨ d = 47 ∨
      d = 53 ∨ d = 55 ∨ d = 61 ∨ d = 71 ∨ d = 77 ∨ d = 79 ∨ d = 85 ∨ d = 95 := by
    omega
  rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- d = 5: a = 6, p = 17, o2 = 8, e2 = 3, e3 = 4
    have := herschfeld_mod2a_prime_elim (d := 5) (a := 6) (p := 17) (o2 := 8) (e2 := 3) (e3 := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hlt hd_eq
    omega
  · -- d = 7: difference of squares mod 3
    exact herschfeld_diff_sq_mod3 hN hr (by decide) (by decide) (by decide) hlt hd_eq
  · -- d = 13: a = 10, p = 257, o2 = 16, e2 = 4, e3 = 8
    have := herschfeld_mod2a_prime_elim (d := 13) (a := 10) (p := 257) (o2 := 16) (e2 := 4) (e3 := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hlt hd_eq
    omega
  · -- d = 23: a = 6, p = 17, o2 = 8, e2 = 3, e3 = 4
    have := herschfeld_mod2a_prime_elim (d := 23) (a := 6) (p := 17) (o2 := 8) (e2 := 3) (e3 := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hlt hd_eq
    omega
  · -- d = 29: a = 6, p = 193, o2 = 96, e2 = 7, e3 = 4
    have h2_96 : 2 ^ 96 % 193 = 1 := by
      have h64 : 2 ^ 64 % 193 = powModSq 2 193 6 := (powModSq_eq 2 193 6).symm
      have h32 : 2 ^ 32 % 193 = powModSq 2 193 5 := (powModSq_eq 2 193 5).symm
      have h96 : 2 ^ 96 = 2 ^ 64 * 2 ^ 32 := by rw [← Nat.pow_add]
      rw [h96, Nat.mul_mod, h64, h32]; decide
    have := herschfeld_mod2a_prime_elim (d := 29) (a := 6) (p := 193) (o2 := 96) (e2 := 7) (e3 := 4)
      (by decide) (by decide) (by decide) (by decide) h2_96 (by decide) hlt hd_eq
    omega
  · -- d = 31: difference of squares mod 3
    exact herschfeld_diff_sq_mod3 hN hr (by decide) (by decide) (by decide) hlt hd_eq
  · -- d = 37: a = 10, p = 257, o2 = 16, e2 = 4, e3 = 8
    have := herschfeld_mod2a_prime_elim (d := 37) (a := 10) (p := 257) (o2 := 16) (e2 := 4) (e3 := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hlt hd_eq
    omega
  · -- d = 47: a = 10, p = 257, o2 = 16, e2 = 4, e3 = 8
    have := herschfeld_mod2a_prime_elim (d := 47) (a := 10) (p := 257) (o2 := 16) (e2 := 4) (e3 := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hlt hd_eq
    omega
  · -- d = 53: a = 4, p = 5, o2 = 4, e2 = 2, e3 = 2
    have := herschfeld_mod2a_prime_elim (d := 53) (a := 4) (p := 5) (o2 := 4) (e2 := 2) (e3 := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hlt hd_eq
    omega
  · -- d = 55: difference of squares mod 3
    exact herschfeld_diff_sq_mod3 hN hr (by decide) (by decide) (by decide) hlt hd_eq
  · -- d = 61: a = 10, p = 257, o2 = 16, e2 = 4, e3 = 8
    have := herschfeld_mod2a_prime_elim (d := 61) (a := 10) (p := 257) (o2 := 16) (e2 := 4) (e3 := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hlt hd_eq
    omega
  · -- d = 71: a = 4, p = 5, o2 = 4, e2 = 2, e3 = 2
    have := herschfeld_mod2a_prime_elim (d := 71) (a := 4) (p := 5) (o2 := 4) (e2 := 2) (e3 := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hlt hd_eq
    omega
  · -- d = 77: a = 4, p = 5, o2 = 4, e2 = 2, e3 = 2
    have := herschfeld_mod2a_prime_elim (d := 77) (a := 4) (p := 5) (o2 := 4) (e2 := 2) (e3 := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hlt hd_eq
    omega
  · -- d = 79: a = 4, p = 5, o2 = 4, e2 = 2, e3 = 2
    have := herschfeld_mod2a_prime_elim (d := 79) (a := 4) (p := 5) (o2 := 4) (e2 := 2) (e3 := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hlt hd_eq
    omega
  · -- d = 85: a = 5, p = 41, o2 = 20, e2 = 5, e3 = 3
    have h2_20 : 2 ^ 20 % 41 = 1 := by
      have h16 : 2 ^ 16 % 41 = powModSq 2 41 4 := (powModSq_eq 2 41 4).symm
      have h4 : 2 ^ 4 % 41 = powModSq 2 41 2 := (powModSq_eq 2 41 2).symm
      have h20 : 2 ^ 20 = 2 ^ 16 * 2 ^ 4 := by rw [← Nat.pow_add]
      rw [h20, Nat.mul_mod, h16, h4]; decide
    have := herschfeld_mod2a_prime_elim (d := 85) (a := 5) (p := 41) (o2 := 20) (e2 := 5) (e3 := 3)
      (by decide) (by decide) (by decide) (by decide) h2_20 (by decide) hlt hd_eq
    omega
  · -- d = 95: difference of squares mod 5 (note N = 3 impossible since 2^3 = 8 < 95)
    have hN4 : 4 ≤ N := by
      by_cases h3 : N = 3
      · subst h3
        have h23 : 2 ^ 3 = 8 := by decide
        rw [h23] at hd_eq
        have hle8 : 8 - 3 ^ r ≤ 8 := Nat.sub_le 8 (3 ^ r)
        omega
      · omega
    exact herschfeld_diff_sq_d95 hN4 hlt hd_eq

/-! ### Constructive Finite Check for `3 ≤ N ≤ 8` & Global Bound `D ≥ 101` -/

private def checkNoCycleWord (N : Nat) (w : List Bool) : Bool :=
  let r := ones w
  if r == 0 then true
  else if 2 ^ N ≤ 3 ^ r then true
  else
    let D := 2 ^ N - 3 ^ r
    let C := wordC w
    if C % D != 0 then true
    else
      let x0 := C / D
      !(decide (iterT N x0 = x0) && (List.range N).all (fun j => decide (2 ≤ iterT j x0)))

private def checkAllWordsOfLen (N : Nat) : Nat → List Bool → Bool
  | 0, acc => checkNoCycleWord N acc
  | k + 1, acc =>
    checkAllWordsOfLen N k (acc ++ [false]) && checkAllWordsOfLen N k (acc ++ [true])

private theorem checkAllWordsOfLen_sound (N k : Nat) :
    ∀ (acc w : List Bool), w.length = k →
      checkAllWordsOfLen N k acc = true → checkNoCycleWord N (acc ++ w) = true := by
  induction k with
  | zero =>
    intro acc w hw hok
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hw0
    simpa [checkAllWordsOfLen] using hok
  | succ k ih =>
    intro acc w hw hok
    cases w with
    | nil => cases hw
    | cons b rest =>
      simp only [checkAllWordsOfLen, Bool.and_eq_true] at hok
      have hrest : rest.length = k := by simp at hw; exact hw
      have hassoc : acc ++ (b :: rest) = (acc ++ [b]) ++ rest := by simp [List.append_assoc]
      rw [hassoc]
      cases b with
      | false => exact ih (acc ++ [false]) rest hrest hok.1
      | true => exact ih (acc ++ [true]) rest hrest hok.2

private theorem no_nontrivial_cycle_of_check {N x0 : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hok : checkAllWordsOfLen N N [] = true) : False := by
  have hprops := nontrivial_cycle_denom_props hN hcyc hmin
  dsimp only at hprops
  let W := parityWord N x0
  have hWlen : W.length = N := parityWord_length N x0
  have hchk := checkAllWordsOfLen_sound N N [] W hWlen hok
  simp only [List.nil_append, checkNoCycleWord] at hchk
  have hr_eq : ones W = oddCount N x0 := ones_parityWord N x0
  have hr_ne0 : (ones W == 0) = false := by
    have := hprops.2.1; rw [← hr_eq] at this; simp [show ones W ≠ 0 by omega]
  have hlt : ¬ (2 ^ N ≤ 3 ^ ones W) := by
    have := hprops.2.2.2.1; rw [← hr_eq] at this; omega
  have hD_pos : 0 < 2 ^ N - 3 ^ ones W := by omega
  have hmul : (2 ^ N - 3 ^ ones W) * x0 = wordC W := by
    have h0 := hprops.2.2.2.2.2.2.2.2 0
    simp only [iterT, rotL_zero] at h0
    rwa [← hr_eq] at h0
  have hmod0 : wordC W % (2 ^ N - 3 ^ ones W) = 0 := by
    rw [← hmul, Nat.mul_mod_right]
  have hdiv : wordC W / (2 ^ N - 3 ^ ones W) = x0 := by
    rw [← hmul, Nat.mul_div_cancel_left x0 hD_pos]
  have hall : (List.range N).all (fun j => decide (2 ≤ iterT j x0)) = true := by
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    simp [hmin j hj]
  simp only [hr_ne0, Bool.false_eq_true, ↓reduceIte, hlt, hmod0, bne_self_eq_false,
    hdiv, hcyc, decide_True, hall, Bool.and_self, Bool.not_true] at hchk

theorem no_nontrivial_cycle_N_le_8 {N x0 : Nat}
    (hN3 : 3 ≤ N) (hN8 : N ≤ 8)
    (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0) : False := by
  have hcases : N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_nontrivial_cycle_of_check (by decide) hcyc hmin (by decide)
  · exact no_nontrivial_cycle_of_check (by decide) hcyc hmin (by decide)
  · exact no_nontrivial_cycle_of_check (by decide) hcyc hmin (by decide)
  · exact no_nontrivial_cycle_of_check (by decide) hcyc hmin (by decide)
  · exact no_nontrivial_cycle_of_check (by decide) hcyc hmin (by decide)
  · exact no_nontrivial_cycle_of_check (by decide) hcyc hmin (by decide)

/-- **Theorem C1 (Unconditional Global Cycle Period `N ≥ 9` and Denominator `D ≥ 101`)**:
    EVERY nontrivial positive Collatz cycle (`1 ≤ N`, `iterT N x0 = x0`, `∀ j < N, 2 ≤ iterT j x0`)
    unconditionally satisfies `9 ≤ N` and `101 ≤ 2^N - 3^(oddCount N x0)`.
    Zero unproved hypotheses (no Baker, no Rhin, no Barina). -/
theorem nontrivial_cycle_denom_ge_101 {N x0 : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0) :
    9 ≤ N ∧ 101 ≤ 2 ^ N - 3 ^ oddCount N x0 := by
  have hprops := nontrivial_cycle_denom_props hN hcyc hmin
  dsimp only at hprops
  have hN9 : 9 ≤ N := by
    by_cases hle8 : N ≤ 8
    · exact False.elim (no_nontrivial_cycle_N_le_8 hprops.1 hle8 hcyc hmin)
    · omega
  have hD101 : 101 ≤ 2 ^ N - 3 ^ oddCount N x0 := by
    by_cases hle100 : 2 ^ N - 3 ^ oddCount N x0 ≤ 100
    · have hle8 := pow2_sub_pow3_le_100_imp_N_le_8 hprops.1 hprops.2.1 hprops.2.2.2.1 hle100
      omega
    · omega
  exact ⟨hN9, hD101⟩

/-- **Theorem C2 (Universal `core23 |Γ(u, v)| ≤ 100` Morphic-Christoffel Exclusion)**:
    For EVERY binary morphism `u, v` whose wave-sum commutator satisfies
    `1 ≤ core23 (|Γ(u, v)|) ≤ 100`, NO nontrivial positive Collatz cycle can have parity word
    equal to any cyclic rotation of `(applyMorph u v (dStar n m))^q` for ANY coprime `1 ≤ m < n`
    and ANY `q ≥ 1`. -/
theorem morphic_christoffel_no_cycle_of_core23_le_100 {N x0 n m q s : Nat} {u v : List Bool}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hpos : 1 ≤ core23 (commutatorGamma u v).natAbs)
    (hle : core23 (commutatorGamma u v).natAbs ≤ 100) :
    parityWord N x0 ≠ rotL s (repeatWord q (applyMorph u v (dStar n m))) := by
  intro hpw
  have hres := morphic_christoffel_commutator_dvd hN hcyc hmin hm hmn hcop hq hpw
  dsimp only at hres
  rcases hres.2.2.2.2.2.2.2.2.2 with ⟨x1, hcyc1, hpw1, hmin1⟩
  have hVpos : 1 ≤ (applyMorph u v (dStar n m)).length :=
    Nat.le_trans (by decide : 1 ≤ 3) hres.1
  have hD101 := (nontrivial_cycle_denom_ge_101 hVpos hcyc1 hmin1).2
  have hones_eq : oddCount (applyMorph u v (dStar n m)).length x1 = ones (applyMorph u v (dStar n m)) := by
    rw [← ones_parityWord, hpw1]
  rw [hones_eq] at hD101
  have hle_core := Nat.le_of_dvd hpos hres.2.2.2.2.2.2.2.2.1
  exact absurd (Nat.le_trans hD101 (Nat.le_trans hle_core hle)) (by decide)

/-- **Theorem C2b (Decidable `2^i * 3^j * K` Form with `1 ≤ K ≤ 100`)**:
    Whenever `|Γ(u, v)| = 2^i * 3^j * K` with `1 ≤ K ≤ 100`, NO nontrivial positive Collatz
    cycle can have parity word equal to any cyclic rotation of `(applyMorph u v (dStar n m))^q`. -/
theorem morphic_christoffel_no_cycle_of_23part_le_100 {N x0 n m q s i j K : Nat} {u v : List Bool}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ k < N, 2 ≤ iterT k x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q)
    (hK1 : 1 ≤ K) (hK100 : K ≤ 100)
    (hgamma : (commutatorGamma u v).natAbs = 2 ^ i * 3 ^ j * K) :
    parityWord N x0 ≠ rotL s (repeatWord q (applyMorph u v (dStar n m))) := by
  intro hpw
  have hres := morphic_christoffel_commutator_dvd hN hcyc hmin hm hmn hcop hq hpw
  dsimp only at hres
  rcases hres.2.2.2.2.2.2.2.2.2 with ⟨x1, hcyc1, hpw1, hmin1⟩
  have hVpos : 1 ≤ (applyMorph u v (dStar n m)).length :=
    Nat.le_trans (by decide : 1 ≤ 3) hres.1
  have hD101 := (nontrivial_cycle_denom_ge_101 hVpos hcyc1 hmin1).2
  have hones_eq : oddCount (applyMorph u v (dStar n m)).length x1 = ones (applyMorph u v (dStar n m)) := by
    rw [← ones_parityWord, hpw1]
  rw [hones_eq] at hD101
  have hD_dvd_gamma := hres.2.2.2.2.2.2.2.1
  rw [hgamma] at hD_dvd_gamma
  have h23 : Nat.gcd (2 ^ (applyMorph u v (dStar n m)).length - 3 ^ ones (applyMorph u v (dStar n m)))
      (2 ^ i * 3 ^ j) = 1 :=
    gcd_mul_right_eq_one
      (gcd_pow_right_eq_one hres.2.2.2.2.2.1 i)
      (gcd_pow_right_eq_one hres.2.2.2.2.2.2.1 j)
  have hD_dvd_K := dvd_of_gcd_one_mul_left h23 hD_dvd_gamma
  have hle_K := Nat.le_of_dvd hK1 hD_dvd_K
  exact absurd (Nat.le_trans hD101 (Nat.le_trans hle_K hK100)) (by decide)

/-- **Theorem C3**: Unconditional exclusion of `11 / 0` (`Γ = -5`, `K = 5 ≤ 100`). -/
theorem no_cycle_morphic_11_0 {N x0 n m q s : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q) :
    parityWord N x0 ≠ rotL s (repeatWord q (applyMorph [true, true] [false] (dStar n m))) :=
  morphic_christoffel_no_cycle_of_23part_le_100 (i := 0) (j := 0) (K := 5)
    hN hcyc hmin hm hmn hcop hq (by decide) (by decide) (by decide)

/-- **Theorem C4**: Unconditional exclusion of `11 / 01` (`Γ = -15 = -3·5`, `K = 5 ≤ 100`). -/
theorem no_cycle_morphic_11_01 {N x0 n m q s : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q) :
    parityWord N x0 ≠ rotL s (repeatWord q (applyMorph [true, true] [false, true] (dStar n m))) :=
  morphic_christoffel_no_cycle_of_23part_le_100 (i := 0) (j := 1) (K := 5)
    hN hcyc hmin hm hmn hcop hq (by decide) (by decide) (by decide)

/-- **Theorem C5**: Unconditional exclusion of `1 / 000` (`Γ = -7`, `K = 7 ≤ 100`). -/
theorem no_cycle_morphic_1_000 {N x0 n m q s : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q) :
    parityWord N x0 ≠ rotL s (repeatWord q (applyMorph [true] [false, false, false] (dStar n m))) :=
  morphic_christoffel_no_cycle_of_23part_le_100 (i := 0) (j := 0) (K := 7)
    hN hcyc hmin hm hmn hcop hq (by decide) (by decide) (by decide)

/-- **Theorem C6**: Unconditional exclusion of `1 / 0000` (`Γ = -15 = -3·5`, `K = 5 ≤ 100`). -/
theorem no_cycle_morphic_1_0000 {N x0 n m q s : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q) :
    parityWord N x0 ≠
      rotL s (repeatWord q (applyMorph [true] [false, false, false, false] (dStar n m))) :=
  morphic_christoffel_no_cycle_of_23part_le_100 (i := 0) (j := 1) (K := 5)
    hN hcyc hmin hm hmn hcop hq (by decide) (by decide) (by decide)

/-- **Theorem C7**: Unconditional exclusion of `1 / 00000` (`Γ = -31`, `K = 31 ≤ 100`). -/
theorem no_cycle_morphic_1_00000 {N x0 n m q s : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q) :
    parityWord N x0 ≠
      rotL s (repeatWord q (applyMorph [true] [false, false, false, false, false] (dStar n m))) :=
  morphic_christoffel_no_cycle_of_23part_le_100 (i := 0) (j := 0) (K := 31)
    hN hcyc hmin hm hmn hcop hq (by decide) (by decide) (by decide)

/-- **Theorem C8**: Unconditional exclusion of `101 / 001` (`Γ = -39 = -3·13`, `K = 13 ≤ 100`). -/
theorem no_cycle_morphic_101_001 {N x0 n m q s : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q) :
    parityWord N x0 ≠
      rotL s (repeatWord q (applyMorph [true, false, true] [false, false, true] (dStar n m))) :=
  morphic_christoffel_no_cycle_of_23part_le_100 (i := 0) (j := 1) (K := 13)
    hN hcyc hmin hm hmn hcop hq (by decide) (by decide) (by decide)

/-- **Theorem C9**: Unconditional exclusion of `1111 / 0` (`Γ = -65 = -5·13`, `K = 65 ≤ 100`). -/
theorem no_cycle_morphic_1111_0 {N x0 n m q s : Nat}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hm : 1 ≤ m) (hmn : m < n) (hcop : Nat.gcd n m = 1) (hq : 1 ≤ q) :
    parityWord N x0 ≠
      rotL s (repeatWord q (applyMorph [true, true, true, true] [false] (dStar n m))) :=
  morphic_christoffel_no_cycle_of_23part_le_100 (i := 0) (j := 0) (K := 65)
    hN hcyc hmin hm hmn hcop hq (by decide) (by decide) (by decide)

/-! ## Section 5 (Part D): Unconditional Positive-Entropy Cyclotomic Block-Perturbation Exclusions -/

private theorem cycle_unrotate {N x0 s : Nat} {W0 : List Bool}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hpw : parityWord N x0 = rotL s W0) :
    ∃ x1 : Nat, iterT N x1 = x1 ∧ parityWord N x1 = W0 ∧ ∀ j < N, 2 ≤ iterT j x1 := by
  have hWlen : W0.length = N := by
    have hlen := congrArg List.length hpw
    rw [parityWord_length, rotL_length] at hlen
    exact hlen.symm
  let s' := (N - s % N) % N
  let x1 := iterT s' x0
  have hcyc1 : iterT N x1 = x1 := iterT_cycle_shift hcyc s'
  have hmin1 : ∀ j < N, 2 ≤ iterT j x1 := by
    intro j _
    have hshift : iterT j x1 = iterT ((s' + j) % N) x0 := by
      dsimp [x1]
      rw [← iterT_add]
      have hdiv := Nat.div_add_mod (s' + j) N
      have hq' : ∀ t : Nat, iterT (N * t) x0 = x0 := by
        intro t
        induction t with
        | zero => simp [iterT]
        | succ t iht => rw [Nat.mul_succ, iterT_add, iht, hcyc]
      conv => lhs; rw [← hdiv, iterT_add, hq' ((s' + j) / N)]
    rw [hshift]
    exact hmin _ (Nat.mod_lt _ (by omega))
  have hpw1 : parityWord N x1 = W0 := by
    dsimp [x1]
    rw [← parityWord_cycle_rotL hN hcyc s', hpw, rotL_add]
    have hsum_mod : (s + s') % W0.length = 0 := by
      rw [hWlen]
      dsimp [s']
      have hlt : s % N < N := Nat.mod_lt s (by omega)
      by_cases h0 : s % N = 0
      · rw [Nat.add_mod, h0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.zero_mod]
      · rw [Nat.add_mod, Nat.mod_mod]
        have hlt2 : N - s % N < N := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        have heq : s % N + (N - s % N) = N := by omega
        rw [heq, Nat.mod_self]
    rw [← rotL_mod, hsum_mod, rotL_zero]
  exact ⟨x1, hcyc1, hpw1, hmin1⟩

private theorem geomSum_succ_symm (a b q : Nat) :
    geomSum a b (q + 1) = a ^ q + b * geomSum a b q := by
  induction q with
  | zero => simp [geomSum]
  | succ q ih =>
    calc geomSum a b (q + 2)
      _ = b ^ (q + 1) + a * geomSum a b (q + 1) := rfl
      _ = b ^ (q + 1) + a * (a ^ q + b * geomSum a b q) := by rw [ih]
      _ = a ^ (q + 1) + b * (b ^ q + a * geomSum a b q) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.pow_succ a q, Nat.pow_succ b q]
            have h1 : a * a ^ q = a ^ q * a := Nat.mul_comm _ _
            have h2 : b * b ^ q = b ^ q * b := Nat.mul_comm _ _
            have h3 : a * (b * geomSum a b q) = b * (a * geomSum a b q) := by ac_rfl
            omega
      _ = a ^ (q + 1) + b * geomSum a b (q + 1) := rfl

private theorem gcd_eq_one_of_dvd_left {d D m : Nat} (hd : d ∣ D) (hcop : Nat.gcd D m = 1) :
    Nat.gcd d m = 1 := by
  have hg_dvd_D : Nat.gcd d m ∣ D := Nat.dvd_trans (Nat.gcd_dvd_left d m) hd
  have hg_dvd_m : Nat.gcd d m ∣ m := Nat.gcd_dvd_right d m
  have hg_dvd_1 : Nat.gcd d m ∣ 1 := by
    rw [← hcop]; exact Nat.dvd_gcd hg_dvd_D hg_dvd_m
  exact Nat.eq_one_of_dvd_one hg_dvd_1

private theorem natAbsDiff_lt_of_lt {x y B : Nat} (hx : x < B) (hy : y < B) :
    natAbsDiff x y < B := by
  unfold natAbsDiff
  split <;> omega

private theorem natAbsDiff_pos_of_ne {x y : Nat} (hne : x ≠ y) :
    0 < natAbsDiff x y := by
  unfold natAbsDiff
  split <;> omega

private theorem dvd_of_add_eq_mul_or_sub {G W X Y : Nat}
    (hGW : G ∣ W) (hrel : W = X * G + Y ∨ W + Y = X * G) :
    G ∣ Y := by
  rcases hGW with ⟨q, hq⟩
  rcases hrel with h1 | h2
  · refine ⟨q - X, ?_⟩
    rw [Nat.mul_sub_left_distrib, ← hq]
    have hXG : X * G = G * X := Nat.mul_comm X G
    omega
  · refine ⟨X - q, ?_⟩
    rw [Nat.mul_sub_left_distrib, ← hq]
    have hXG : X * G = G * X := Nat.mul_comm X G
    omega

/-- **Theorem D1 (Unconditional Positive-Entropy Almost-Periodic Block-Perturbation Exclusion, `g ≥ 3`)**:
    For ALL `g ≥ 3` and ALL distinct equal-length, equal-weight blocks `A ≠ B` (`A.length = B.length`,
    `ones A = ones B`), NO nontrivial positive Collatz cycle can have parity word equal to any
    cyclic rotation of `repeatWord (g - 1) A ++ B`.
    Note: At `g = 3`, the excluded family achieves positive topological entropy `(2/3) * H_2(log_3 2) ≈ 0.633`
    across the critical band `3^r < 2^N < 2 * 3^r`, with ZERO Rhin/Baker/Barina hypotheses. -/
theorem no_cycle_almost_periodic_g_ge_3 {N x0 g s : Nat} {A B : List Bool}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hg : 3 ≤ g) (hlen : A.length = B.length) (hones : ones A = ones B) (hne : A ≠ B) :
    parityWord N x0 ≠ rotL s (repeatWord (g - 1) A ++ B) := by
  intro hpw
  obtain ⟨x1, hcyc1, hpw1, hmin1⟩ := cycle_unrotate hN hcyc hmin hpw
  have hprops := nontrivial_cycle_denom_props hN hcyc1 hmin1
  dsimp only at hprops
  let h := g - 1
  have hg_eq : g = h + 1 := by omega
  let k0 := A.length
  let S0 := ones A
  have hN_eq : N = g * k0 := by
    have hl := congrArg List.length hpw1
    rw [parityWord_length, List.length_append, repeatWord_length, ← hlen] at hl
    have hgk : (g - 1) * k0 + k0 = g * k0 := by
      calc (g - 1) * k0 + k0 = (g - 1 + 1) * k0 := (Nat.succ_mul (g - 1) k0).symm
        _ = g * k0 := by congr 1; omega
    dsimp only [k0] at hgk ⊢
    omega
  have hr_eq : oddCount N x1 = g * S0 := by
    rw [← ones_parityWord, hpw1, ones_append, ones_repeatWord, ← hones]
    have hgS : (g - 1) * S0 + S0 = g * S0 := by
      calc (g - 1) * S0 + S0 = (g - 1 + 1) * S0 := (Nat.succ_mul (g - 1) S0).symm
        _ = g * S0 := by congr 1; omega
    dsimp only [S0] at hgS ⊢
    exact hgS
  have h3lt2_g : (3 ^ S0) ^ g < (2 ^ k0) ^ g := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm S0 g, Nat.mul_comm k0 g, ← hN_eq, ← hr_eq]
    exact hprops.2.2.2.1
  have h3lt2_0 : 3 ^ S0 < 2 ^ k0 := by
    by_cases hge : 2 ^ k0 ≤ 3 ^ S0
    · exfalso
      have := Nat.pow_le_pow_left hge g
      omega
    · omega
  let a := 2 ^ k0
  let b := 3 ^ S0
  let G := geomSum a b g
  have hD_fact : 2 ^ N - 3 ^ oddCount N x1 = (a - b) * G := by
    rw [hr_eq, hN_eq, Nat.mul_comm g k0, Nat.mul_comm g S0, Nat.pow_mul, Nat.pow_mul]
    exact (geomSum_mul_sub a b g (Nat.le_of_lt h3lt2_0)).symm
  have hG_dvd_D : G ∣ 2 ^ N - 3 ^ oddCount N x1 := ⟨a - b, by rw [hD_fact, Nat.mul_comm]⟩
  have hW_eq : (2 ^ N - 3 ^ oddCount N x1) * x1 = wordC (repeatWord h A ++ B) := by
    have h0 := hprops.2.2.2.2.2.2.2.2 0
    simp only [iterT, rotL_zero] at h0
    rwa [hpw1] at h0
  have hG_dvd_W : G ∣ wordC (repeatWord h A ++ B) :=
    Nat.dvd_trans hG_dvd_D ⟨x1, hW_eq.symm⟩
  -- Express wordC (A^h ++ B) relative to wordC A * G
  have hC_expand : wordC (repeatWord h A ++ B) =
      wordC A * (b * geomSum a b h) + a ^ h * wordC B := by
    rw [wordC_append, wordC_repeatWord, repeatWord_length, ← hones]
    have hpow : 2 ^ (h * k0) = a ^ h := by
      dsimp [a]; rw [Nat.mul_comm h k0, Nat.pow_mul]
    rw [hpow]
    congr 1; dsimp only [a, b, k0, S0]; ac_rfl
  have hG_symm : G = a ^ h + b * geomSum a b h := by
    dsimp [G]; rw [hg_eq]; exact geomSum_succ_symm a b h
  have hrel :
      wordC (repeatWord h A ++ B) = wordC A * G + a ^ h * natAbsDiff (wordC A) (wordC B) ∨
      wordC (repeatWord h A ++ B) + a ^ h * natAbsDiff (wordC A) (wordC B) = wordC A * G := by
    rw [hC_expand, hG_symm, Nat.mul_add]
    unfold natAbsDiff
    by_cases hle : wordC A ≤ wordC B
    · left
      simp only [hle, ↓reduceIte]
      rw [Nat.mul_sub_left_distrib]
      have hmle : a ^ h * wordC A ≤ a ^ h * wordC B := Nat.mul_le_mul_left _ hle
      have hcomm : wordC A * a ^ h = a ^ h * wordC A := Nat.mul_comm _ _
      omega
    · right
      simp only [hle, ↓reduceIte]
      rw [Nat.mul_sub_left_distrib]
      have hmle : a ^ h * wordC B ≤ a ^ h * wordC A := Nat.mul_le_mul_left _ (by omega)
      have hcomm : wordC A * a ^ h = a ^ h * wordC A := Nat.mul_comm _ _
      omega
  have hG_dvd_prod : G ∣ a ^ h * natAbsDiff (wordC A) (wordC B) :=
    dvd_of_add_eq_mul_or_sub hG_dvd_W hrel
  have hG_gcd2 : Nat.gcd G 2 = 1 :=
    gcd_eq_one_of_dvd_left hG_dvd_D hprops.2.2.2.2.2.2.1
  have hG_gcd_ah : Nat.gcd G (a ^ h) = 1 := by
    dsimp [a]
    rw [← Nat.pow_mul]
    exact gcd_pow_right_eq_one hG_gcd2 (k0 * h)
  have hG_dvd_diff : G ∣ natAbsDiff (wordC A) (wordC B) :=
    dvd_of_gcd_one_mul_left hG_gcd_ah hG_dvd_prod
  -- Strict bounds: 0 < |wordC A - wordC B| < 2^(k0 - S0) * 3^S0 < a^2 ≤ G
  have hdiff_pos : 0 < natAbsDiff (wordC A) (wordC B) :=
    natAbsDiff_pos_of_ne (fun hceq => hne (wordC_inj_fixed_weight A B hlen hones hceq))
  have hCA_lt : wordC A < 2 ^ (k0 - S0) * 3 ^ S0 := by
    have hu := wordC_upper_bound A
    have h2pos : 1 ≤ 2 ^ A.length := Nat.pow_pos (by decide)
    dsimp [k0, S0]; omega
  have hCB_lt : wordC B < 2 ^ (k0 - S0) * 3 ^ S0 := by
    have hu := wordC_upper_bound B
    have h2pos : 1 ≤ 2 ^ B.length := Nat.pow_pos (by decide)
    rw [← hlen, ← hones] at hu
    rw [← hlen] at h2pos
    dsimp [k0, S0]; omega
  have hdiff_lt_bound : natAbsDiff (wordC A) (wordC B) < 2 ^ (k0 - S0) * 3 ^ S0 :=
    natAbsDiff_lt_of_lt hCA_lt hCB_lt
  have hbound_lt_a2 : 2 ^ (k0 - S0) * 3 ^ S0 < a ^ 2 := by
    have hle1 : 2 ^ (k0 - S0) ≤ a := Nat.pow_le_pow_right (by decide) (Nat.sub_le k0 S0)
    have hpos_a : 0 < a := Nat.pow_pos (by decide)
    calc 2 ^ (k0 - S0) * 3 ^ S0
      _ ≤ a * 3 ^ S0 := Nat.mul_le_mul_right _ hle1
      _ < a * a := Nat.mul_lt_mul_of_pos_left h3lt2_0 hpos_a
      _ = a ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
  have ha2_le_G : a ^ 2 ≤ G := by
    have ha_pos : 1 ≤ a := Nat.pow_pos (by decide)
    have ha2_le_ah : a ^ 2 ≤ a ^ h := Nat.pow_le_pow_right ha_pos (by omega)
    rw [hG_symm]; omega
  have hG_le_diff : G ≤ natAbsDiff (wordC A) (wordC B) := Nat.le_of_dvd hdiff_pos hG_dvd_diff
  omega

/-- **Theorem D2 (Unconditional Half-Period Window-Perturbation Exclusion, `g = 2`)**:
    For ALL `X, u, v, Y : List Bool` with `u.length = v.length`, `ones u = ones v`, `u ≠ v`,
    setting `A = X ++ u ++ Y` and `B = X ++ v ++ Y` (length `k0`, weight `S0`), whenever
    `2^(u.length - ones u) * 3^(ones u) ≤ 2^k0 + 3^S0`, NO nontrivial positive Collatz cycle
    can have parity word equal to any cyclic rotation of `A ++ B`. -/
theorem no_cycle_half_period_window_perturbation {N x0 s : Nat} {X u v Y : List Bool}
    (hN : 1 ≤ N) (hcyc : iterT N x0 = x0) (hmin : ∀ j < N, 2 ≤ iterT j x0)
    (hlen : u.length = v.length) (hones : ones u = ones v) (hne : u ≠ v)
    (hwin : 2 ^ (u.length - ones u) * 3 ^ ones u ≤
      2 ^ (X ++ u ++ Y).length + 3 ^ ones (X ++ u ++ Y)) :
    parityWord N x0 ≠ rotL s ((X ++ u ++ Y) ++ (X ++ v ++ Y)) := by
  intro hpw
  let A := X ++ u ++ Y
  let B := X ++ v ++ Y
  obtain ⟨x1, hcyc1, hpw1, hmin1⟩ := cycle_unrotate hN hcyc hmin hpw
  have hprops := nontrivial_cycle_denom_props hN hcyc1 hmin1
  dsimp only at hprops
  have hAB_len : A.length = B.length := by
    simp [A, B, hlen]
  have hAB_ones : ones A = ones B := by
    simp [A, B, ones_append, hones]
  let k0 := A.length
  let S0 := ones A
  have hN_eq : N = 2 * k0 := by
    have hl := congrArg List.length hpw1
    rw [parityWord_length, List.length_append] at hl
    dsimp only [A, B] at hAB_len
    dsimp only [k0, A]
    omega
  have hr_eq : oddCount N x1 = 2 * S0 := by
    rw [← ones_parityWord, hpw1, ones_append]
    dsimp only [A, B] at hAB_ones
    dsimp only [S0, A]
    omega
  have h3lt2_2 : (3 ^ S0) ^ 2 < (2 ^ k0) ^ 2 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm S0 2, Nat.mul_comm k0 2, ← hN_eq, ← hr_eq]
    exact hprops.2.2.2.1
  have h3lt2_0 : 3 ^ S0 < 2 ^ k0 := by
    by_cases hge : 2 ^ k0 ≤ 3 ^ S0
    · exfalso; have := Nat.pow_le_pow_left hge 2; omega
    · omega
  let a := 2 ^ k0
  let b := 3 ^ S0
  let G2 := a + b
  have hD_fact : 2 ^ N - 3 ^ oddCount N x1 = (a - b) * G2 := by
    have hg2 : geomSum a b 2 = G2 := by simp [geomSum, G2]; omega
    rw [hr_eq, hN_eq, Nat.mul_comm 2 k0, Nat.mul_comm 2 S0, Nat.pow_mul, Nat.pow_mul, ← hg2]
    exact (geomSum_mul_sub a b 2 (Nat.le_of_lt h3lt2_0)).symm
  have hG2_dvd_D : G2 ∣ 2 ^ N - 3 ^ oddCount N x1 := ⟨a - b, by rw [hD_fact, Nat.mul_comm]⟩
  have hW_eq : (2 ^ N - 3 ^ oddCount N x1) * x1 = wordC (A ++ B) := by
    have h0 := hprops.2.2.2.2.2.2.2.2 0
    simp only [iterT, rotL_zero] at h0
    rwa [hpw1] at h0
  have hG2_dvd_W : G2 ∣ wordC (A ++ B) :=
    Nat.dvd_trans hG2_dvd_D ⟨x1, hW_eq.symm⟩
  -- Express wordC (A ++ B) relative to wordC A * G2
  have hC_AB : wordC (A ++ B) = b * wordC A + a * wordC B := by
    rw [wordC_append, ← hAB_ones]
  have hrel :
      wordC (A ++ B) = wordC A * G2 + a * natAbsDiff (wordC A) (wordC B) ∨
      wordC (A ++ B) + a * natAbsDiff (wordC A) (wordC B) = wordC A * G2 := by
    rw [hC_AB]; dsimp [G2]; rw [Nat.mul_add]
    unfold natAbsDiff
    by_cases hle : wordC A ≤ wordC B
    · left
      simp only [hle, ↓reduceIte]
      rw [Nat.mul_sub_left_distrib]
      have hmle : a * wordC A ≤ a * wordC B := Nat.mul_le_mul_left _ hle
      have hc1 : wordC A * a = a * wordC A := Nat.mul_comm _ _
      have hc2 : wordC A * b = b * wordC A := Nat.mul_comm _ _
      omega
    · right
      simp only [hle, ↓reduceIte]
      rw [Nat.mul_sub_left_distrib]
      have hmle : a * wordC B ≤ a * wordC A := Nat.mul_le_mul_left _ (by omega)
      have hc1 : wordC A * a = a * wordC A := Nat.mul_comm _ _
      have hc2 : wordC A * b = b * wordC A := Nat.mul_comm _ _
      omega
  have hG2_dvd_prod1 : G2 ∣ a * natAbsDiff (wordC A) (wordC B) :=
    dvd_of_add_eq_mul_or_sub hG2_dvd_W hrel
  have hG2_gcd2 : Nat.gcd G2 2 = 1 :=
    gcd_eq_one_of_dvd_left hG2_dvd_D hprops.2.2.2.2.2.2.1
  have hG2_gcd3 : Nat.gcd G2 3 = 1 :=
    gcd_eq_one_of_dvd_left hG2_dvd_D hprops.2.2.2.2.2.2.2.1
  have hG2_dvd_AB : G2 ∣ natAbsDiff (wordC A) (wordC B) :=
    dvd_of_gcd_one_mul_left (gcd_pow_right_eq_one hG2_gcd2 k0) hG2_dvd_prod1
  -- Compute |wordC A - wordC B| = 2^|X| * 3^(ones Y) * |wordC u - wordC v|
  have hCA_exp : wordC A =
      3 ^ ones Y * (3 ^ ones u * wordC X) + 2 ^ (X.length + u.length) * wordC Y +
      (2 ^ X.length * 3 ^ ones Y) * wordC u := by
    dsimp [A]
    rw [wordC_append (X ++ u) Y, wordC_append X u, List.length_append, Nat.mul_add]
    have hcomm : 3 ^ ones Y * (2 ^ X.length * wordC u) = (2 ^ X.length * 3 ^ ones Y) * wordC u := by
      ac_rfl
    omega
  have hCB_exp : wordC B =
      3 ^ ones Y * (3 ^ ones u * wordC X) + 2 ^ (X.length + u.length) * wordC Y +
      (2 ^ X.length * 3 ^ ones Y) * wordC v := by
    dsimp [B]
    rw [wordC_append (X ++ v) Y, wordC_append X v, List.length_append, ← hlen, ← hones, Nat.mul_add]
    have hcomm : 3 ^ ones Y * (2 ^ X.length * wordC v) = (2 ^ X.length * 3 ^ ones Y) * wordC v := by
      ac_rfl
    omega
  have hdiff_AB : natAbsDiff (wordC A) (wordC B) =
      (2 ^ X.length * 3 ^ ones Y) * natAbsDiff (wordC u) (wordC v) := by
    rw [hCA_exp, hCB_exp]
    let M := 3 ^ ones Y * (3 ^ ones u * wordC X) + 2 ^ (X.length + u.length) * wordC Y
    let K := 2 ^ X.length * 3 ^ ones Y
    have hKpos : 0 < K := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    unfold natAbsDiff
    by_cases hle : wordC u ≤ wordC v
    · have hle' : M + K * wordC u ≤ M + K * wordC v :=
        Nat.add_le_add_left (Nat.mul_le_mul_left K hle) M
      simp only [hle, hle', ↓reduceIte]
      rw [Nat.mul_sub_left_distrib]; omega
    · have hgt : wordC v < wordC u := by omega
      have hlt' : ¬ (M + K * wordC u ≤ M + K * wordC v) := by
        have := Nat.mul_lt_mul_of_pos_left hgt hKpos; omega
      simp only [hle, hlt', ↓reduceIte]
      rw [Nat.mul_sub_left_distrib]; omega
  rw [hdiff_AB] at hG2_dvd_AB
  have hG2_gcdK : Nat.gcd G2 (2 ^ X.length * 3 ^ ones Y) = 1 :=
    gcd_mul_right_eq_one
      (gcd_pow_right_eq_one hG2_gcd2 X.length)
      (gcd_pow_right_eq_one hG2_gcd3 (ones Y))
  have hG2_dvd_uv : G2 ∣ natAbsDiff (wordC u) (wordC v) :=
    dvd_of_gcd_one_mul_left hG2_gcdK hG2_dvd_AB
  -- Strict bounds: 0 < |wordC u - wordC v| < 2^(|u| - ones u) * 3^(ones u) ≤ G2
  have hdiff_pos : 0 < natAbsDiff (wordC u) (wordC v) :=
    natAbsDiff_pos_of_ne (fun hceq => hne (wordC_inj_fixed_weight u v hlen hones hceq))
  have hCu_lt : wordC u < 2 ^ (u.length - ones u) * 3 ^ ones u := by
    have hu := wordC_upper_bound u
    have h2pos : 1 ≤ 2 ^ u.length := Nat.pow_pos (by decide)
    omega
  have hCv_lt : wordC v < 2 ^ (u.length - ones u) * 3 ^ ones u := by
    have hv := wordC_upper_bound v
    have h2pos : 1 ≤ 2 ^ v.length := Nat.pow_pos (by decide)
    rw [← hlen, ← hones] at hv
    rw [← hlen] at h2pos
    omega
  have hdiff_lt : natAbsDiff (wordC u) (wordC v) < 2 ^ (u.length - ones u) * 3 ^ ones u :=
    natAbsDiff_lt_of_lt hCu_lt hCv_lt
  have hG2_le : G2 ≤ natAbsDiff (wordC u) (wordC v) := Nat.le_of_dvd hdiff_pos hG2_dvd_uv
  dsimp only [G2, a, b, k0, S0, A] at hG2_le
  omega

/-! ## Section 6 (Part E): Constructive Coprime Metric Separation & Exponential Cardinality -/

/-! ### Part E1: Linear Hamming Separation of Coprime Family I Words from All Christoffel Rotations -/

/-- No two consecutive `false` bits occur in `w`. -/
def noAdjFalse : List Bool → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (a = true ∨ b = true) ∧ noAdjFalse (b :: rest)

private theorem noAdjFalse_of_getElem (l : List Bool)
    (h : ∀ (i : Nat) (hi : i + 1 < l.length),
      l[i]'(by omega) = true ∨ l[i + 1]'hi = true) :
    noAdjFalse l := by
  induction l with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b tl =>
      refine ⟨h 0 (by simp), ih ?_⟩
      intro i hi
      exact h (i + 1) (by simp at hi ⊢; omega)

private theorem noAdjFalse_tail {b : Bool} {l : List Bool} (h : noAdjFalse (b :: l)) :
    noAdjFalse l := by
  cases l with
  | nil => trivial
  | cons _ _ => exact h.2

/-- Whenever `r < N < 2 * r`, EVERY cyclic rotation of `dStar N r` contains zero adjacent
    `(false, false)` pairs. -/
theorem noAdjFalse_rotL_dStar {N r : Nat} (hr : r < N) (h2r : N < 2 * r) (s : Nat) :
    noAdjFalse (rotL s (dStar N r)) := by
  have hN : 1 ≤ N := by omega
  apply noAdjFalse_of_getElem
  intro i hi
  have hiN : i + 1 < N := by rw [rotL_length, dStar_length] at hi; exact hi
  rw [getElem_rotL, getElem_rotL]
  simp only [dStar, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  have hstep1 : ((i + s) % N + 1) * r + N - 1 = ((i + s) % N * r + N - 1) + r := by
    rw [Nat.succ_mul]; omega
  have hstep2 : ((i + 1 + s) % N + 1) * r + N - 1 = ((i + 1 + s) % N * r + N - 1) + r := by
    rw [Nat.succ_mul]; omega
  rw [hstep1, hstep2]
  let x := ((i + s) % N * r + N - 1) % N
  by_cases hx : N ≤ x + r
  · left
    have hlt := (div_add_lt_iff hr).mpr hx
    simp [hlt]
  · right
    have hx_lt : x + r < N := by omega
    have hnext_mod : ((i + 1 + s) % N * r + N - 1) % N = x + r := by
      have h1 : (i + 1 + s) % N * r % N = ((i + s) % N * r + r) % N := by
        have hadd : i + 1 + s = (i + s) + 1 := by omega
        calc (i + 1 + s) % N * r % N
          _ = ((i + s) + 1) % N * r % N := by rw [hadd]
          _ = (((i + s) + 1) * r) % N := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((i + s) * r + r) % N := by rw [Nat.add_mul, Nat.one_mul]
          _ = ((i + s) * r % N + r % N) % N := Nat.add_mod _ _ _
          _ = ((i + s) % N * r % N + r % N) % N := by
                rw [Nat.mul_mod (i + s) r N, Nat.mul_mod ((i + s) % N) r N, Nat.mod_mod]
          _ = ((i + s) % N * r + r) % N := (Nat.add_mod _ _ _).symm
      have h2 : (i + 1 + s) % N * r + N - 1 = (i + 1 + s) % N * r + (N - 1) := by omega
      have h3 : (i + s) % N * r + N - 1 = (i + s) % N * r + (N - 1) := by omega
      have h4 : (((i + s) % N * r + r) + (N - 1)) % N = (((i + s) % N * r + (N - 1)) + r) % N := by
        congr 1; omega
      calc ((i + 1 + s) % N * r + N - 1) % N
        _ = ((i + 1 + s) % N * r + (N - 1)) % N := by rw [h2]
        _ = (((i + 1 + s) % N * r % N) + (N - 1) % N) % N := Nat.add_mod _ _ _
        _ = ((((i + s) % N * r + r) % N) + (N - 1) % N) % N := by rw [h1]
        _ = (((i + s) % N * r + r) + (N - 1)) % N := (Nat.add_mod _ _ _).symm
        _ = (((i + s) % N * r + (N - 1)) + r) % N := h4
        _ = (x + r) % N := by
          dsimp only [x]
          rw [h3, Nat.add_mod (((i + s) % N * r + (N - 1)) % N) r N, Nat.mod_mod, ← Nat.add_mod]
        _ = x + r := Nat.mod_eq_of_lt hx_lt
    have hge2 : N ≤ ((i + 1 + s) % N * r + N - 1) % N + r := by
      rw [hnext_mod]; omega
    have hlt2 := (div_add_lt_iff hr).mpr hge2
    simp [hlt2]

private theorem hammingDist_morph_fam1_tail_ge_zeros (ws : List Bool) :
    ∀ R : List Bool, R.length = 3 * ws.length + 1 → noAdjFalse R →
      ws.length - ones ws ≤
        hammingDist R (false :: applyMorph (fam1U 1) (fam1V 1) ws) := by
  induction ws with
  | nil => intro R _ _; simp [ones]
  | cons b ws' ih =>
    intro R hRlen hno
    have hle := ones_le_length ws'
    match R with
    | r0 :: r1 :: r2 :: R' =>
      have hR'len : R'.length = 3 * ws'.length + 1 := by simp at hRlen; omega
      have hno1 : noAdjFalse (r1 :: r2 :: R') := noAdjFalse_tail hno
      have hno2 : noAdjFalse (r2 :: R') := noAdjFalse_tail hno1
      have hno' : noAdjFalse R' := noAdjFalse_tail hno2
      have ih' := ih R' hR'len hno'
      cases b with
      | true =>
        have heqW : false :: applyMorph (fam1U 1) (fam1V 1) (true :: ws') =
            false :: true :: true :: (false :: applyMorph (fam1U 1) (fam1V 1) ws') := rfl
        rw [heqW]
        simp only [hammingDist, ones, ↓reduceIte, List.length_cons]
        omega
      | false =>
        have heqW : false :: applyMorph (fam1U 1) (fam1V 1) (false :: ws') =
            false :: false :: true :: (false :: applyMorph (fam1U 1) (fam1V 1) ws') := rfl
        rw [heqW]
        simp only [hammingDist, ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.length_cons]
        have h01 : r0 = true ∨ r1 = true := hno.1
        rcases h01 with rfl | rfl <;> simp <;> omega
    | [] => simp only [List.length_nil] at hRlen; omega
    | [_] => simp only [List.length_cons, List.length_nil] at hRlen; omega
    | [_, _] => simp only [List.length_cons, List.length_nil] at hRlen; omega

/-- Concrete coprime critical-side Family I word (`k ≥ 1`):
    `W_fam1 k = applyMorph [1,1,0] [0,1,0] (dStar (21k + 1) (18k + 1))`,
    having length `N = 63k + 3`, weight `r = 39k + 2`, `gcd(N, r) = 1`, `3^r < 2^N`, `N < 2r`. -/
def fam1CoprimeWord (k : Nat) : List Bool :=
  applyMorph (fam1U 1) (fam1V 1) (dStar (21 * k + 1) (18 * k + 1))

private theorem gcd_21k1_18k1 (k : Nat) : Nat.gcd (21 * k + 1) (18 * k + 1) = 1 := by
  let d := Nat.gcd (21 * k + 1) (18 * k + 1)
  have hd1 : d ∣ 21 * k + 1 := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ 18 * k + 1 := Nat.gcd_dvd_right _ _
  have hd3 : d ∣ 7 * (18 * k + 1) := Nat.dvd_trans hd2 (Nat.dvd_mul_left _ 7)
  have hd4 : d ∣ 6 * (21 * k + 1) := Nat.dvd_trans hd1 (Nat.dvd_mul_left _ 6)
  have h1 : d ∣ 1 := by
    rcases hd3 with ⟨q1, hq1⟩
    rcases hd4 with ⟨q2, hq2⟩
    refine ⟨q1 - q2, ?_⟩
    rw [Nat.mul_sub_left_distrib, ← hq1, ← hq2]; omega
  exact Nat.eq_one_of_dvd_one h1

private theorem gcd_63k3_39k2 (k : Nat) : Nat.gcd (63 * k + 3) (39 * k + 2) = 1 := by
  let d := Nat.gcd (63 * k + 3) (39 * k + 2)
  have hd1 : d ∣ 63 * k + 3 := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ 39 * k + 2 := Nat.gcd_dvd_right _ _
  have hd3 : d ∣ 21 * (39 * k + 2) := Nat.dvd_trans hd2 (Nat.dvd_mul_left _ 21)
  have hd4 : d ∣ 13 * (63 * k + 3) := Nat.dvd_trans hd1 (Nat.dvd_mul_left _ 13)
  have hd_3 : d ∣ 3 := by
    rcases hd3 with ⟨q1, hq1⟩
    rcases hd4 with ⟨q2, hq2⟩
    refine ⟨q1 - q2, ?_⟩
    rw [Nat.mul_sub_left_distrib, ← hq1, ← hq2]; omega
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd_3
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left _ (by omega)
  by_cases h1 : d = 1
  · exact h1
  · exfalso
    have h23 : d = 2 ∨ d = 3 := by omega
    rcases h23 with h2 | h3
    · rw [h2] at hd_3; rcases hd_3 with ⟨q, hq⟩; omega
    · rw [h3] at hd2; rcases hd2 with ⟨q, hq⟩; omega

private theorem pow3_39_lt_pow2_63 : 3 ^ 39 < 2 ^ 63 := by
  have h13 : 3 ^ 13 < 2 ^ 21 := by decide
  have h3_39 : 3 ^ 39 = 3 ^ 13 * 3 ^ 13 * 3 ^ 13 := by
    rw [← Nat.pow_add, ← Nat.pow_add]
  have h2_63 : 2 ^ 63 = 2 ^ 21 * 2 ^ 21 * 2 ^ 21 := by
    rw [← Nat.pow_add, ← Nat.pow_add]
  rw [h3_39, h2_63]
  have hp3 : 0 < 3 ^ 13 := by decide
  have hp2 : 0 < 2 ^ 21 := by decide
  have h26 : 3 ^ 13 * 3 ^ 13 < 2 ^ 21 * 2 ^ 21 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h13 hp3) (Nat.mul_lt_mul_of_pos_left h13 hp2)
  exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h26 hp3)
    (Nat.mul_lt_mul_of_pos_left h13 (Nat.mul_pos hp2 hp2))

private theorem pow3_41_lt_pow2_66 : 3 ^ 41 < 2 ^ 66 := by
  have h13 : 3 ^ 13 * 5 < 2 ^ 21 * 4 := by decide
  have hp3 : 0 < 3 ^ 13 * 5 := by decide
  have hp2 : 0 < 2 ^ 21 * 4 := by decide
  have hsq : (3 ^ 13 * 5) * (3 ^ 13 * 5) < (2 ^ 21 * 4) * (2 ^ 21 * 4) :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h13 hp3) (Nat.mul_lt_mul_of_pos_left h13 hp2)
  have hcube : (3 ^ 13 * 5) * (3 ^ 13 * 5) * (3 ^ 13 * 5) <
      (2 ^ 21 * 4) * (2 ^ 21 * 4) * (2 ^ 21 * 4) :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hsq hp3)
      (Nat.mul_lt_mul_of_pos_left h13 (Nat.mul_pos hp2 hp2))
  have hL : (3 ^ 13 * 5) * (3 ^ 13 * 5) * (3 ^ 13 * 5) = 3 ^ 39 * 125 := by
    have h39 : 3 ^ 39 = 3 ^ 13 * 3 ^ 13 * 3 ^ 13 := by rw [← Nat.pow_add, ← Nat.pow_add]
    have h125 : 5 * 5 * 5 = 125 := by decide
    rw [h39, ← h125]
  have hR : (2 ^ 21 * 4) * (2 ^ 21 * 4) * (2 ^ 21 * 4) = 2 ^ 63 * 64 := by
    have h63 : 2 ^ 63 = 2 ^ 21 * 2 ^ 21 * 2 ^ 21 := by rw [← Nat.pow_add, ← Nat.pow_add]
    have h64 : 4 * 4 * 4 = 64 := by decide
    rw [h63, ← h64]
  rw [hL, hR] at hcube
  have h41 : 3 ^ 41 = 3 ^ 39 * 9 := by
    have h9 : 9 = 3 ^ 2 := by decide
    rw [h9, ← Nat.pow_add]
  have h66 : 2 ^ 66 = 2 ^ 63 * 8 := by
    have h8 : 8 = 2 ^ 3 := by decide
    rw [h8, ← Nat.pow_add]
  have hmul64 : 3 ^ 41 * 64 < 2 ^ 66 * 64 := by
    rw [h41, h66]
    have h1 : 3 ^ 39 * 9 * 64 ≤ 8 * (3 ^ 39 * 125) := by omega
    have h2 : 8 * (3 ^ 39 * 125) < 8 * (2 ^ 63 * 64) := Nat.mul_lt_mul_of_pos_left hcube (by decide)
    have h3 : 8 * (2 ^ 63 * 64) = 2 ^ 63 * 8 * 64 := by ac_rfl
    omega
  omega

private theorem pow3_39k2_lt_pow2_63k3 {k : Nat} (hk : 1 ≤ k) :
    3 ^ (39 * k + 2) < 2 ^ (63 * k + 3) := by
  induction k with
  | zero => omega
  | succ k' ih =>
    by_cases hk0 : k' = 0
    · subst hk0; exact pow3_41_lt_pow2_66
    · have hih := ih (by omega)
      have hstep : 3 ^ 39 < 2 ^ 63 := pow3_39_lt_pow2_63
      have heq3 : 39 * (k' + 1) + 2 = (39 * k' + 2) + 39 := by omega
      have heq2 : 63 * (k' + 1) + 3 = (63 * k' + 3) + 63 := by omega
      rw [heq3, heq2, Nat.pow_add 3 (39 * k' + 2) 39, Nat.pow_add 2 (63 * k' + 3) 63]
      have hpos3 : 0 < 3 ^ 39 := Nat.pow_pos (by decide)
      have hpos2 : 0 < 2 ^ (63 * k' + 3) := Nat.pow_pos (by decide)
      exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hih hpos3)
        (Nat.mul_lt_mul_of_pos_left hstep hpos2)

/-- **Theorem E1 (Coprime Critical-Side Linear Separation & Unconditional Exclusion)**:
    For EVERY `k ≥ 1`, `W := fam1CoprimeWord k` satisfies:
    1. `W.length = 63 * k + 3` and `ones W = 39 * k + 2`,
    2. `Nat.gcd W.length (ones W) = 1` (primitive coprime period/weight),
    3. `3 ^ ones W < 2 ^ W.length ∧ W.length < 2 * ones W` (critical side, strictly outside `N ≥ 2r`),
    4. For EVERY cyclic rotation `s`, `3 * k ≤ hammingDist (rotL s (dStar W.length (ones W))) W`
       (linear Hamming distance `Ω(N)` from EVERY rotation of the Christoffel word),
    5. For EVERY nontrivial positive Collatz cycle and EVERY `q ≥ 1, s`, `parityWord N x0 ≠ rotL s (repeatWord q W)`. -/
theorem fam1_coprime_critical_linear_separation {k : Nat} (hk : 1 ≤ k) :
    let W := fam1CoprimeWord k
    W.length = 63 * k + 3 ∧
    ones W = 39 * k + 2 ∧
    Nat.gcd W.length (ones W) = 1 ∧
    3 ^ ones W < 2 ^ W.length ∧
    W.length < 2 * ones W ∧
    (∀ s : Nat, 3 * k ≤ hammingDist (rotL s (dStar W.length (ones W))) W) ∧
    (∀ (N x0 q s : Nat), 1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) → 1 ≤ q →
      parityWord N x0 ≠ rotL s (repeatWord q W)) := by
  intro W
  have h1 : 1 ≤ 18 * k + 1 := by omega
  have h2 : 18 * k + 1 < 21 * k + 1 := by omega
  have hcop := gcd_21k1_18k1 k
  have hlen_d : (dStar (21 * k + 1) (18 * k + 1)).length = 21 * k + 1 := dStar_length _ _
  have hones_d : ones (dStar (21 * k + 1) (18 * k + 1)) = 18 * k + 1 := ones_dStar h1 h2
  have hWlen : W.length = 63 * k + 3 := by
    dsimp [W, fam1CoprimeWord]
    rw [applyMorph_length, hlen_d, hones_d]
    have hl1 : (fam1U 1).length = 3 := by decide
    have hl2 : (fam1V 1).length = 3 := by decide
    rw [hl1, hl2]; omega
  have hWones : ones W = 39 * k + 2 := by
    dsimp [W, fam1CoprimeWord]
    rw [ones_applyMorph, hlen_d, hones_d]
    have ho1 : ones (fam1U 1) = 2 := by decide
    have ho2 : ones (fam1V 1) = 1 := by decide
    rw [ho1, ho2]; omega
  have hWcop : Nat.gcd W.length (ones W) = 1 := by
    rw [hWlen, hWones]; exact gcd_63k3_39k2 k
  have h3lt2 : 3 ^ ones W < 2 ^ W.length := by
    rw [hWlen, hWones]; exact pow3_39k2_lt_pow2_63k3 hk
  have hlt2r : W.length < 2 * ones W := by rw [hWlen, hWones]; omega
  have hham : ∀ s : Nat, 3 * k ≤ hammingDist (rotL s (dStar W.length (ones W))) W := by
    intro s
    -- Show dStar (21k + 1) (18k + 1) starts with true
    have hd_nonempty : dStar (21 * k + 1) (18 * k + 1) ≠ [] := by
      intro h; rw [h] at hlen_d; simp only [List.length_nil] at hlen_d; omega
    cases hd : dStar (21 * k + 1) (18 * k + 1) with
    | nil => exact False.elim (hd_nonempty hd)
    | cons b0 ws =>
      have hb0 : b0 = true := by
        have h0 : (dStar (21 * k + 1) (18 * k + 1))[0]'(by rw [hlen_d]; omega) = true := by
          simp only [dStar, List.getElem_map, List.getElem_range, Nat.zero_mul, Nat.zero_add,
            Nat.one_mul]
          have hdiv0 : (21 * k + 1 - 1) / (21 * k + 1) = 0 := Nat.div_eq_of_lt (by omega)
          have hdiv1 : 1 ≤ ((18 * k + 1) + (21 * k + 1) - 1) / (21 * k + 1) := by
            have heq : (18 * k + 1) + (21 * k + 1) - 1 = (18 * k) + (21 * k + 1) * 1 := by omega
            rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < 21 * k + 1),
                Nat.div_eq_of_lt (by omega)]
            omega
          rw [hdiv0]; simp [show 0 < ((18 * k + 1) + (21 * k + 1) - 1) / (21 * k + 1) by omega]
        simpa [hd] using h0
      subst hb0
      have hws_len : ws.length = 21 * k := by rw [hd] at hlen_d; simp only [List.length_cons] at hlen_d; omega
      have hws_ones : ones ws = 18 * k := by rw [hd] at hones_d; simp only [ones, ↓reduceIte] at hones_d; omega
      have hW_eq : W = true :: true :: false :: applyMorph (fam1U 1) (fam1V 1) ws := by
        dsimp [W, fam1CoprimeWord]
        rw [hd]; rfl
      have hnoR : noAdjFalse (rotL s (dStar W.length (ones W))) :=
        noAdjFalse_rotL_dStar (by rw [hWlen, hWones]; omega) hlt2r s
      have hRlen : (rotL s (dStar W.length (ones W))).length = 63 * k + 3 := by
        rw [rotL_length, dStar_length, hWlen]
      match hR : rotL s (dStar W.length (ones W)) with
      | r0 :: r1 :: R_tail =>
        rw [hR] at hnoR hRlen
        have hno_tail : noAdjFalse R_tail := noAdjFalse_tail (noAdjFalse_tail hnoR)
        have htail_len : R_tail.length = 3 * ws.length + 1 := by simp only [List.length_cons] at hRlen; omega
        have hge := hammingDist_morph_fam1_tail_ge_zeros ws R_tail htail_len hno_tail
        rw [hW_eq]
        simp only [hammingDist]
        omega
      | [] => rw [hR] at hRlen; simp only [List.length_nil] at hRlen; omega
      | [_] => rw [hR] at hRlen; simp only [List.length_cons, List.length_nil] at hRlen; omega
  have hexcl : ∀ (N x0 q s : Nat), 1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) → 1 ≤ q →
      parityWord N x0 ≠ rotL s (repeatWord q W) := by
    intro N x0 q s hN hcyc hmin hq
    exact no_cycle_morphic_fam1 hN hcyc hmin h1 h2 hcop hq
  exact ⟨hWlen, hWones, hWcop, h3lt2, hlt2r, hham, hexcl⟩

/-! ### Part E2: Explicit Constructive Exponential Family (`≥ 2^(2t - 1)`) Excluded by Part D -/

/-- Two distinct 5-bit blocks of Hamming weight 3 (`B0 ≠ B1`, differing at index 2). -/
def block5A : List Bool := [true, true, true, false, false]
def block5B : List Bool := [true, true, false, true, false]

/-- All `2^t` words of length `5 * t` and weight `3 * t` formed from `{block5A, block5B}`. -/
def block5Words : Nat → List (List Bool)
  | 0 => [[]]
  | t + 1 => (block5Words t).map (block5A ++ ·) ++ (block5Words t).map (block5B ++ ·)

/-- Constructive duplicate-free predicate on lists. -/
def ListNodup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (x ∉ xs) ∧ ListNodup xs

private theorem listNodup_append {α : Type} {l₁ l₂ : List α}
    (h1 : ListNodup l₁) (h2 : ListNodup l₂) (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) :
    ListNodup (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact h2
  | cons a tl ih =>
    refine ⟨?_, ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with htl | hl2
    · exact h1.1 htl
    · exact hdisj a (List.mem_cons_self a tl) hl2

private theorem listNodup_map_inj {α β : Type} {f : α → β}
    (hinj : ∀ x y, f x = f y → x = y) {l : List α} (h : ListNodup l) :
    ListNodup (l.map f) := by
  induction l with
  | nil => trivial
  | cons a tl ih =>
    refine ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    have hab : b = a := hinj b a hfab
    subst hab
    exact h.1 hb

private theorem block5A_ne_block5B_append (u v : List Bool) :
    block5A ++ u ≠ block5B ++ v := by
  intro h
  have h2 := congrArg (fun l => l[2]?) h
  simp [block5A, block5B] at h2

private theorem list_append_left_cancel {α : Type} :
    ∀ (p x y : List α), p ++ x = p ++ y → x = y
  | [], _, _, h => h
  | _ :: ps, x, y, h => list_append_left_cancel ps x y (List.cons.inj h).2

private theorem block5Words_props (t : Nat) :
    (block5Words t).length = 2 ^ t ∧
    ListNodup (block5Words t) ∧
    (∀ w ∈ block5Words t, w.length = 5 * t ∧ ones w = 3 * t) := by
  induction t with
  | zero =>
    refine ⟨rfl, ⟨(fun h => nomatch h), trivial⟩, ?_⟩
    intro w hw
    cases hw with
    | head => exact ⟨rfl, rfl⟩
    | tail _ h => exact nomatch h
  | succ t ih =>
    rcases ih with ⟨hlen, hnodup, hmem⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [block5Words, List.length_append, List.length_map, hlen, Nat.pow_succ, Nat.mul_two]
    · apply listNodup_append
      · exact listNodup_map_inj (fun x y h => list_append_left_cancel block5A x y h) hnodup
      · exact listNodup_map_inj (fun x y h => list_append_left_cancel block5B x y h) hnodup
      · intro x hx1 hx2
        rcases List.mem_map.mp hx1 with ⟨u, _, rfl⟩
        rcases List.mem_map.mp hx2 with ⟨v, _, hv⟩
        exact block5A_ne_block5B_append u v hv.symm
    · intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨u, hu, rfl⟩
        rcases hmem u hu with ⟨hul, huo⟩
        have hlA : block5A.length = 5 := by decide
        have hoA : ones block5A = 3 := by decide
        exact ⟨by rw [List.length_append, hlA, hul, Nat.mul_succ, Nat.add_comm],
          by rw [ones_append, hoA, huo, Nat.mul_succ, Nat.add_comm]⟩
      · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
        rcases hmem u hu with ⟨hul, huo⟩
        have hlB : block5B.length = 5 := by decide
        have hoB : ones block5B = 3 := by decide
        exact ⟨by rw [List.length_append, hlB, hul, Nat.mul_succ, Nat.add_comm],
          by rw [ones_append, hoB, huo, Nat.mul_succ, Nat.add_comm]⟩

/-- Constructive list of distinct words `A ++ A ++ B` with `A, B ∈ block5Words t`, `A ≠ B`. -/
def partDExpFamily (t : Nat) : List (List Bool) :=
  let ws := block5Words t
  (ws.map (fun A => (ws.filter (fun B => decide (B ≠ A))).map (fun B => A ++ A ++ B))).flatten

private theorem list_filter_ne_length {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, ListNodup l → a ∈ l → (l.filter (fun x => decide (x ≠ a))).length + 1 = l.length := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons x xs ih =>
    intro hnd hmem
    by_cases hxa : x = a
    · subst hxa
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_False,
        Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hall : xs.filter (fun y => decide (y ≠ x)) = xs := by
        have hnot : x ∉ xs := hnd.1
        clear ih hnd hmem
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          have hyx : y ≠ x := fun h => hnot (by subst h; exact List.mem_cons_self _ _)
          have hnot' : x ∉ ys := fun h => hnot (List.mem_cons_of_mem _ h)
          have hdec : decide (y ≠ x) = true := by simp [hyx]
          rw [List.filter_cons, hdec, if_pos rfl, ihy hnot']
      rw [hall]
    · have hmem' : a ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | hxs
        · exact False.elim (hxa rfl)
        · exact hxs
      have hne : decide (x ≠ a) = true := by simp [hxa]
      simp only [List.filter_cons, hne, ↓reduceIte, List.length_cons]
      have hih := ih hnd.2 hmem'
      omega

private theorem listNodup_filter {α : Type} (p : α → Bool) :
    ∀ l : List α, ListNodup l → ListNodup (l.filter p) := by
  intro l
  induction l with
  | nil => intro _; trivial
  | cons x xs ih =>
    intro hnd
    simp only [List.filter_cons]
    cases hp : p x
    · exact ih hnd.2
    · refine ⟨?_, ih hnd.2⟩
      intro hmem
      exact hnd.1 (List.mem_filter.mp hmem).1

private theorem list_flatten_length_const {α : Type} (m : Nat) :
    ∀ ls : List (List α), (∀ l ∈ ls, l.length = m) → ls.flatten.length = ls.length * m := by
  intro ls
  induction ls with
  | nil => intro _; simp
  | cons l ls ih =>
    intro h
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      h l (List.mem_cons_self _ _), ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), Nat.succ_mul]
    omega

private theorem listNodup_flatten {α : Type} :
    ∀ ls : List (List α),
      (∀ l ∈ ls, ListNodup l) →
      (∀ (i j : Nat) (hi : i < ls.length) (hj : j < ls.length), i ≠ j →
        ∀ x, x ∈ ls[i]'hi → x ∉ ls[j]'hj) →
      ListNodup ls.flatten := by
  intro ls
  induction ls with
  | nil => intro _ _; trivial
  | cons l rest ih =>
    intro hnd hdisj
    simp only [List.flatten_cons]
    apply listNodup_append
    · exact hnd l (List.mem_cons_self _ _)
    · apply ih (fun x hx => hnd x (List.mem_cons_of_mem _ hx))
      intro i j hi hj hij x hx1 hx2
      exact hdisj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega) x hx1 hx2
    · intro x hxl hxr
      rcases List.mem_flatten.mp hxr with ⟨l', hl'mem, hxl'⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl'mem
      exact hdisj 0 (j + 1) (by simp) (by simp; omega) (by omega) x hxl hxl'

private theorem pow3_9t_lt_pow2_15t {t : Nat} (ht : 1 ≤ t) :
    3 ^ (9 * t) < 2 ^ (15 * t) := by
  have hbase : 3 ^ 9 < 2 ^ 15 := by decide
  rw [Nat.pow_mul, Nat.pow_mul]
  induction t with
  | zero => omega
  | succ t' ih =>
    by_cases ht0 : t' = 0
    · subst ht0; simp [hbase]
    · have hih := ih (by omega)
      rw [Nat.pow_succ (3 ^ 9) t', Nat.pow_succ (2 ^ 15) t']
      have hpos3 : 0 < 3 ^ 9 := Nat.pow_pos (by decide)
      have hpos2 : 0 < (2 ^ 15) ^ t' := Nat.pow_pos (by decide)
      exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hih hpos3)
        (Nat.mul_lt_mul_of_pos_left hbase hpos2)

/-- **Theorem E2 (Constructive Exponential Positive-Entropy Excluded Family in `3^r < 2^N ∧ N < 2r`)**:
    For EVERY `t ≥ 1`, `partDExpFamily t` is a duplicate-free list of `2^t * (2^t - 1) ≥ 2^(2t - 1)`
    distinct binary words `W` such that:
    1. `W.length = 15 * t` and `ones W = 9 * t`,
    2. `3 ^ ones W < 2 ^ W.length` and `W.length < 2 * ones W`,
    3. For EVERY `W ∈ partDExpFamily t`, EVERY rotation `s`, and EVERY nontrivial positive Collatz
       cycle `(N, x0)`, `parityWord N x0 ≠ rotL s W`. -/
theorem partD_g3_exponential_excluded_family {t : Nat} (ht : 1 ≤ t) :
    (partDExpFamily t).length = 2 ^ t * (2 ^ t - 1) ∧
    2 ^ (2 * t - 1) ≤ (partDExpFamily t).length ∧
    ListNodup (partDExpFamily t) ∧
    (∀ W ∈ partDExpFamily t,
      W.length = 15 * t ∧
      ones W = 9 * t ∧
      3 ^ ones W < 2 ^ W.length ∧
      W.length < 2 * ones W ∧
      ∀ (N x0 s : Nat), 1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
        parityWord N x0 ≠ rotL s W) := by
  rcases block5Words_props t with ⟨hlen, hnd, hmem⟩
  let ws := block5Words t
  let row := fun A : List Bool => (ws.filter (fun B => decide (B ≠ A))).map (fun B => A ++ A ++ B)
  have hrow_len : ∀ A ∈ ws, (row A).length = 2 ^ t - 1 := by
    intro A hA
    dsimp [row]
    rw [List.length_map]
    have hf := list_filter_ne_length A ws hnd hA
    dsimp only [ws] at hf ⊢
    rw [hlen] at hf
    rw [← hf, Nat.add_sub_cancel]
  have hfam_len : (partDExpFamily t).length = 2 ^ t * (2 ^ t - 1) := by
    dsimp [partDExpFamily]
    have hconst := list_flatten_length_const (2 ^ t - 1) (ws.map row) (by
      intro l hl
      rcases List.mem_map.mp hl with ⟨A, hA, rfl⟩
      exact hrow_len A hA)
    rw [hconst, List.length_map, hlen]
  have hexp_ge : 2 ^ (2 * t - 1) ≤ (partDExpFamily t).length := by
    rw [hfam_len]
    have h2t_ge : 2 ≤ 2 ^ t := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
    have hhalf : 2 ^ (t - 1) ≤ 2 ^ t - 1 := by
      have h2t : 2 ^ t = 2 * 2 ^ (t - 1) := by
        conv => lhs; rw [show t = (t - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ (t - 1) := Nat.pow_pos (by decide)
      omega
    have hpow : 2 ^ (2 * t - 1) = 2 ^ t * 2 ^ (t - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]
    exact Nat.mul_le_mul_left (2 ^ t) hhalf
  have hfam_nd : ListNodup (partDExpFamily t) := by
    dsimp [partDExpFamily]
    apply listNodup_flatten
    · intro l hl
      rcases List.mem_map.mp hl with ⟨A, _, rfl⟩
      apply listNodup_map_inj (fun x y h => (List.append_right_inj (A ++ A)).mp h)
      exact listNodup_filter _ ws hnd
    · intro i j hi hj hij W hWi hWj
      rw [List.length_map] at hi hj
      rw [List.getElem_map] at hWi hWj
      rcases List.mem_map.mp hWi with ⟨B1, hB1, hW1⟩
      rcases List.mem_map.mp hWj with ⟨B2, hB2, hW2⟩
      have hA1_mem : ws[i]'hi ∈ ws := List.getElem_mem hi
      have hA2_mem : ws[j]'hj ∈ ws := List.getElem_mem hj
      have hA1_len : (ws[i]'hi).length = 5 * t := (hmem _ hA1_mem).1
      have hA2_len : (ws[j]'hj).length = 5 * t := (hmem _ hA2_mem).1
      have heq_cat : (ws[i]'hi) ++ ((ws[i]'hi) ++ B1) = (ws[j]'hj) ++ ((ws[j]'hj) ++ B2) := by
        have h12 : (ws[i]'hi ++ ws[i]'hi) ++ B1 = (ws[j]'hj ++ ws[j]'hj) ++ B2 := hW1.trans hW2.symm
        simpa [List.append_assoc] using h12
      have hAeq : ws[i]'hi = ws[j]'hj := (List.append_inj heq_cat (hA1_len.trans hA2_len.symm)).1
      -- Distinct indices in Nodup list ws cannot have equal elements
      have hnodup_inj : ∀ (l : List (List Bool)), ListNodup l →
          ∀ (p q : Nat) (hp : p < l.length) (hq : q < l.length), l[p]'hp = l[q]'hq → p = q := by
        intro l
        induction l with
        | nil => intro _ _ _ hp; simp at hp
        | cons x xs ihl =>
          intro hnd' p q hp hq hpq
          cases p with
          | zero =>
            cases q with
            | zero => rfl
            | succ q' =>
              exfalso
              have hmemq : xs[q']'(by simp at hq; omega) ∈ xs := List.getElem_mem _
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpq
              rw [← hpq] at hmemq
              exact hnd'.1 hmemq
          | succ p' =>
            cases q with
            | zero =>
              exfalso
              have hmemp : xs[p']'(by simp at hp; omega) ∈ xs := List.getElem_mem _
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpq
              rw [hpq] at hmemp
              exact hnd'.1 hmemp
            | succ q' =>
              simp only [List.getElem_cons_succ] at hpq
              exact congrArg Nat.succ (ihl hnd'.2 p' q' (by simp at hp; omega) (by simp at hq; omega) hpq)
      exact hij (hnodup_inj ws hnd i j hi hj hAeq)
  have hfam_mem : ∀ W ∈ partDExpFamily t,
      W.length = 15 * t ∧
      ones W = 9 * t ∧
      3 ^ ones W < 2 ^ W.length ∧
      W.length < 2 * ones W ∧
      ∀ (N x0 s : Nat), 1 ≤ N → iterT N x0 = x0 → (∀ j < N, 2 ≤ iterT j x0) →
        parityWord N x0 ≠ rotL s W := by
    intro W hW
    dsimp [partDExpFamily] at hW
    rcases List.mem_flatten.mp hW with ⟨l, hl, hWl⟩
    rcases List.mem_map.mp hl with ⟨A, hA, rfl⟩
    rcases List.mem_map.mp hWl with ⟨B, hBfilt, rfl⟩
    rcases List.mem_filter.mp hBfilt with ⟨hB, hBne⟩
    have hAB_ne : A ≠ B := by
      simp only [ne_eq, decide_eq_true_eq] at hBne
      exact fun h => hBne h.symm
    rcases hmem A hA with ⟨hAlen, hAones⟩
    rcases hmem B hB with ⟨hBlen, hBones⟩
    have hWlen : (A ++ A ++ B).length = 15 * t := by
      simp [List.length_append, hAlen, hBlen]; omega
    have hWones : ones (A ++ A ++ B) = 9 * t := by
      simp [ones_append, hAones, hBones]; omega
    refine ⟨hWlen, hWones, ?_, ?_, ?_⟩
    · rw [hWlen, hWones]; exact pow3_9t_lt_pow2_15t ht
    · rw [hWlen, hWones]; omega
    · intro N x0 s hN hcyc hmin
      have hrep2 : A ++ A ++ B = repeatWord (3 - 1) A ++ B := by
        simp [repeatWord]
      rw [hrep2]
      exact no_cycle_almost_periodic_g_ge_3 hN hcyc hmin (by decide : 3 ≤ 3)
        (hAlen.trans hBlen.symm) (hAones.trans hBones.symm) hAB_ne
  exact ⟨hfam_len, hexp_ge, hfam_nd, hfam_mem⟩

end CollatzResearch.UnconditionalCycleObstructions
