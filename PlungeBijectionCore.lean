/-!
# Companion Lean 4 Formalization: Discrete Positive-Integer Cores (`PlungeBijectionCore.lean`)

Pure-`Init` Lean `v4.14.0` formalization accompanying:
  "Sub-Entropic Bounds for Collatz Divergent Orbits and Cycles via
   Single-Shell Plunge Injections and an Elementary Ballot Closure"

- Zero external imports (strictly Lean 4 core `Init`; zero `Mathlib`).
- Zero `sorry`, zero custom axioms, zero `native_decide`.
- Every public theorem is constructive (strictly `[propext, Quot.sound]` or empty).

## Exact Verified Coverage (odd `d >= 1`, `3 nmid d`)
- **Lemma 2.2(i)**: `affine_orbit_exact`.
- **Lemma 2.2(ii) (forward) & progression fiber bound**:
  `parity_word_mod_pow2_injective`, `parity_word_fiber_card_le`.
- **Axioms (A1)-(A2) for divergent orbits and cycle unions**:
  `not_div_three_preserved`, `not_div_three_after_odd`, `cycle_not_div_three`,
  `divergent_orbit_T_d_injective`, `cycle_union_bijective`.
- **Lemma 2.3(i)**: `slope_cone_stopping_time`.
- **Proposition 2.4**: `even_shell_card_le`, `minimal_plunge_lands_in_single_shell`,
  `single_shell_plunge_card_le` (for general `T_d`-injective sets).
- **Discrete geometric-decay strong induction core**:
  `geometric_decay_closure_nat`, `shell_cardinality_geometric_decay`.
- **Theorem 1.4(i)-(ii)**:
  `three_n_plus_D_exact_cycle`, `three_n_plus_D_sharpness`,
  `three_n_plus_D_cycle_unique` (reverse uniqueness),
  `three_n_plus_D_prime_coprime`, `three_n_plus_D_cycle_coprime` (full orbit `∀ t`).
- **Theorem 1.5(iii) (exact CRT decoupling)**:
  `mod_q_fixed_point_iff_carrySum_div`.
-/

namespace PlungeBijectionCore

/-! ## Section 0: Core Definitions & Exact Affine Trajectory Formula -/

/-- Compressed `3n + d` Collatz-type map on `Nat`. -/
def T_d (d x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3 * x + d) / 2

/-- `n`-fold iterate of `T_d d`. -/
def T_d_iter (d : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => T_d d (T_d_iter d n x)

/-- Exact `n`-step parity word (`true` for odd step, `false` for even step). -/
def parityWord (d x : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => (x % 2 == 1) :: parityWord d (T_d d x) n

/-- Number of odd (`true`) steps in a parity word. -/
def oddCount : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + oddCount bs

/-- Exact affine carry sum `C(w)` associated with a parity word `w`. -/
def carrySum : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * carrySum bs
  | true :: bs => 3 ^ (oddCount bs) + 2 * carrySum bs

theorem two_mul_T_d_even (d x : Nat) (hx : x % 2 = 0) :
    2 * T_d d x = x := by
  unfold T_d
  simp [hx]
  omega

theorem two_mul_T_d_odd (d x : Nat) (hd : d % 2 = 1) (hx : x % 2 = 1) :
    2 * T_d d x = 3 * x + d := by
  unfold T_d
  have hne : ¬ (x % 2 = 0) := by omega
  simp [hne]
  omega

theorem T_d_iter_zero (d x : Nat) : T_d_iter d 0 x = x := rfl

theorem T_d_iter_succ (d n x : Nat) :
    T_d_iter d (n + 1) x = T_d d (T_d_iter d n x) := rfl

theorem T_d_iter_succ_left (d n x : Nat) :
    T_d_iter d (n + 1) x = T_d_iter d n (T_d d x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change T_d d (T_d_iter d (k + 1) x) = T_d d (T_d_iter d k (T_d d x))
    rw [ih]

theorem T_d_iter_add (d m n x : Nat) :
    T_d_iter d (m + n) x = T_d_iter d m (T_d_iter d n x) := by
  induction m with
  | zero => simp [T_d_iter]
  | succ k ih =>
    rw [Nat.succ_add, T_d_iter_succ, ih, T_d_iter_succ]

theorem parityWord_length (d x n : Nat) :
    (parityWord d x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    simp [parityWord, ih]

theorem parityWord_take (d x L t : Nat) (ht : t ≤ L) :
    (parityWord d x L).take t = parityWord d x t := by
  induction t generalizing x L with
  | zero => simp [parityWord]
  | succ k ih =>
    cases L with
    | zero => omega
    | succ m =>
      simp [parityWord, ih (T_d d x) m (by omega)]

theorem parityWord_snoc (d x n : Nat) :
    parityWord d x (n + 1) = parityWord d x n ++ [T_d_iter d n x % 2 == 1] := by
  induction n generalizing x with
  | zero => simp [parityWord, T_d_iter]
  | succ k ih =>
    change (x % 2 == 1) :: parityWord d (T_d d x) (k + 1) =
      ((x % 2 == 1) :: parityWord d (T_d d x) k) ++ [T_d_iter d (k + 1) x % 2 == 1]
    rw [ih (T_d d x), List.cons_append, T_d_iter_succ_left]

theorem oddCount_append (u v : List Bool) :
    oddCount (u ++ v) = oddCount u + oddCount v := by
  induction u with
  | nil => simp [oddCount]
  | cons b bs ih =>
    simp [oddCount, ih, Nat.add_assoc]

theorem oddCount_snoc_false (w : List Bool) :
    oddCount (w ++ [false]) = oddCount w := by
  simp [oddCount_append, oddCount]

theorem oddCount_snoc_true (w : List Bool) :
    oddCount (w ++ [true]) = oddCount w + 1 := by
  simp [oddCount_append, oddCount]

theorem oddCount_le_length (w : List Bool) :
    oddCount w ≤ w.length := by
  induction w with
  | nil => simp [oddCount]
  | cons b bs ih =>
    cases b <;> simp [oddCount] <;> omega

theorem carrySum_snoc_false (w : List Bool) :
    carrySum (w ++ [false]) = carrySum w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      simp [carrySum, ih]
    | true =>
      simp [carrySum, ih, oddCount_snoc_false]

theorem carrySum_snoc_true (w : List Bool) :
    carrySum (w ++ [true]) = 3 * carrySum w + 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      change carrySum (false :: (bs ++ [true])) =
        3 * carrySum (false :: bs) + 2 ^ (false :: bs).length
      simp only [carrySum, List.length_cons, Nat.pow_succ]
      rw [ih]
      omega
    | true =>
      change carrySum (true :: (bs ++ [true])) =
        3 * carrySum (true :: bs) + 2 ^ (true :: bs).length
      simp only [carrySum, List.length_cons, Nat.pow_succ]
      rw [oddCount_snoc_true, ih, Nat.pow_succ]
      omega

/-- Exact affine trajectory identity for `T_d` with odd `d`. -/
theorem affine_orbit_exact (d : Nat) (hd : d % 2 = 1) (x t : Nat) :
    2 ^ t * T_d_iter d t x =
      3 ^ (oddCount (parityWord d x t)) * x + d * carrySum (parityWord d x t) := by
  induction t generalizing x with
  | zero =>
    simp [T_d_iter, parityWord, oddCount, carrySum]
  | succ k ih =>
    rw [T_d_iter_succ_left]
    have hstep := ih (T_d d x)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_assoc, hstep]
    by_cases hx : x % 2 = 0
    · have hbit : (x % 2 == 1) = false := by
        simp [hx]
      have h2 := two_mul_T_d_even d x hx
      simp only [parityWord, hbit, oddCount, carrySum, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add]
      calc
        2 * (3 ^ oddCount (parityWord d (T_d d x) k) * T_d d x +
              d * carrySum (parityWord d (T_d d x) k))
          = 3 ^ oddCount (parityWord d (T_d d x) k) * (2 * T_d d x) +
              d * (2 * carrySum (parityWord d (T_d d x) k)) := by
            rw [Nat.mul_add]
            have h1 : 2 * (3 ^ oddCount (parityWord d (T_d d x) k) * T_d d x) =
                3 ^ oddCount (parityWord d (T_d d x) k) * (2 * T_d d x) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]
            have h2' : 2 * (d * carrySum (parityWord d (T_d d x) k)) =
                d * (2 * carrySum (parityWord d (T_d d x) k)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 2 d, Nat.mul_assoc]
            rw [h1, h2']
        _ = 3 ^ oddCount (parityWord d (T_d d x) k) * x +
              d * (2 * carrySum (parityWord d (T_d d x) k)) := by
            rw [h2]
    · have hx1 : x % 2 = 1 := by omega
      have hbit : (x % 2 == 1) = true := by
        simp [hx1]
      have h2 := two_mul_T_d_odd d x hd hx1
      simp only [parityWord, hbit, oddCount, carrySum, ↓reduceIte]
      have hpow3 : 3 ^ (1 + oddCount (parityWord d (T_d d x) k)) =
          3 ^ oddCount (parityWord d (T_d d x) k) * 3 := by
        rw [Nat.add_comm, Nat.pow_succ]
      rw [hpow3]
      calc
        2 * (3 ^ oddCount (parityWord d (T_d d x) k) * T_d d x +
              d * carrySum (parityWord d (T_d d x) k))
          = 3 ^ oddCount (parityWord d (T_d d x) k) * (2 * T_d d x) +
              d * (2 * carrySum (parityWord d (T_d d x) k)) := by
            rw [Nat.mul_add]
            have h1 : 2 * (3 ^ oddCount (parityWord d (T_d d x) k) * T_d d x) =
                3 ^ oddCount (parityWord d (T_d d x) k) * (2 * T_d d x) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]
            have h2' : 2 * (d * carrySum (parityWord d (T_d d x) k)) =
                d * (2 * carrySum (parityWord d (T_d d x) k)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 2 d, Nat.mul_assoc]
            rw [h1, h2']
        _ = 3 ^ oddCount (parityWord d (T_d d x) k) * (3 * x + d) +
              d * (2 * carrySum (parityWord d (T_d d x) k)) := by
            rw [h2]
        _ = 3 ^ oddCount (parityWord d (T_d d x) k) * 3 * x +
              d * (3 ^ oddCount (parityWord d (T_d d x) k) +
                   2 * carrySum (parityWord d (T_d d x) k)) := by
            rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc,
              Nat.mul_comm (3 ^ oddCount (parityWord d (T_d d x) k)) d, Nat.add_assoc]

/-- If `d` is odd and `3 ∤ d`, then `3 ∤ x` is preserved by `T_d d`. -/
theorem not_div_three_preserved (d x : Nat) (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0)
    (hx3 : x % 3 ≠ 0) : (T_d d x) % 3 ≠ 0 := by
  by_cases hx2 : x % 2 = 0
  · have h := two_mul_T_d_even d x hx2
    omega
  · have hx1 : x % 2 = 1 := by omega
    have h := two_mul_T_d_odd d x hd2 hx1
    omega

/-- If `d` is odd and `3 ∤ d`, any odd step exits `3ℤ` unconditionally (even if `3 ∣ x`). -/
theorem not_div_three_after_odd (d x : Nat) (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0)
    (hx1 : x % 2 = 1) : (T_d d x) % 3 ≠ 0 := by
  have h := two_mul_T_d_odd d x hd2 hx1
  omega

/-- Once `3 ∤ x`, every subsequent iterate `T_d_iter d t x` satisfies `3 ∤ T_d_iter d t x`. -/
theorem not_div_three_iter (d x : Nat) (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0)
    (hx3 : x % 3 ≠ 0) (t : Nat) : (T_d_iter d t x) % 3 ≠ 0 := by
  induction t with
  | zero => exact hx3
  | succ k ih =>
    rw [T_d_iter_succ]
    exact not_div_three_preserved d (T_d_iter d k x) hd2 hd3 ih

/-- Helper: a parity word with `oddCount ≥ 1` has an explicit odd step index `j < n`. -/
private theorem exists_odd_step_of_oddCount_pos (d x n : Nat)
    (h : 1 ≤ oddCount (parityWord d x n)) :
    ∃ j, j < n ∧ T_d_iter d j x % 2 = 1 := by
  induction n generalizing x with
  | zero =>
    simp [parityWord, oddCount] at h
  | succ k ih =>
    by_cases hx : x % 2 = 1
    · exact ⟨0, Nat.zero_lt_succ k, by simpa [T_d_iter] using hx⟩
    · have hx0 : x % 2 = 0 := by omega
      have hbit : (x % 2 == 1) = false := by simp [hx0]
      simp only [parityWord, hbit, oddCount, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      obtain ⟨j, hj, hodd⟩ := ih (T_d d x) h
      exact ⟨j + 1, Nat.succ_lt_succ hj, by rwa [T_d_iter_succ_left]⟩

/-- Every state on a periodic cycle with `oddCount ≥ 1` (for odd `d`, `3 ∤ d`) avoids `3ℤ`. -/
theorem cycle_not_div_three (d x N : Nat) (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0)
    (hcyc : T_d_iter d N x = x) (hodd : 1 ≤ oddCount (parityWord d x N)) :
    ∀ t, (T_d_iter d t x) % 3 ≠ 0 := by
  obtain ⟨j, hj, hjodd⟩ := exists_odd_step_of_oddCount_pos d x N hodd
  have h1 : (T_d_iter d (j + 1) x) % 3 ≠ 0 := by
    rw [T_d_iter_succ]
    exact not_div_three_after_odd d (T_d_iter d j x) hd2 hd3 hjodd
  have hN : (T_d_iter d N x) % 3 ≠ 0 := by
    have hsplit : N = (N - (j + 1)) + (j + 1) := by omega
    rw [hsplit, T_d_iter_add]
    exact not_div_three_iter d (T_d_iter d (j + 1) x) hd2 hd3 h1 (N - (j + 1))
  rw [hcyc] at hN
  exact not_div_three_iter d x hd2 hd3 hN


/-! ## Section 1: Block 1 — Lemma 2.3(i) (Slope-Cone Stopping Time) -/

/-- Exact subtraction-free slope-cone predicate for a length-`L` parity word. -/
def InSlopeCone (d L Y_low B : Nat) (w : List Bool) : Prop :=
  ∀ t, 1 ≤ t → t ≤ L →
    3 * B * 3 ^ (oddCount (w.take t)) + d * L * 2 ^ t ≥ 3 * Y_low * 2 ^ t

/-- Helper: right-distributivity of `Nat` subtraction over multiplication. -/
private theorem nat_sub_mul (a b c : Nat) : (a - b) * c = a * c - b * c := by
  rcases Nat.le_total a b with hab | hba
  · have h1 : a - b = 0 := by omega
    have h2 : a * c ≤ b * c := Nat.mul_le_mul_right c hab
    rw [h1, Nat.zero_mul]
    omega
  · have hsum : (a - b) * c + b * c = a * c := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hba]
    omega

/-- Helper: left-distributivity of `Nat` multiplication over subtraction. -/
private theorem nat_mul_sub (a b c : Nat) : a * (b - c) = a * b - a * c := by
  rw [Nat.mul_comm, nat_sub_mul, Nat.mul_comm b a, Nat.mul_comm c a]

/-- Equivalence between `InSlopeCone` and the subtracted slope threshold when `d * L ≤ 3 * Y_low`. -/
theorem inSlopeCone_iff_sub (d L Y_low B : Nat) (w : List Bool)
    (hsub : d * L ≤ 3 * Y_low) :
    InSlopeCone d L Y_low B w ↔
      ∀ t, 1 ≤ t → t ≤ L →
        3 * B * 3 ^ (oddCount (w.take t)) ≥ (3 * Y_low - d * L) * 2 ^ t := by
  constructor
  · intro h t ht1 htL
    have ht := h t ht1 htL
    rw [nat_sub_mul]
    omega
  · intro h t ht1 htL
    have ht := h t ht1 htL
    rw [nat_sub_mul] at ht
    have hle : d * L * 2 ^ t ≤ 3 * Y_low * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) hsub
    omega

/-- Monotonicity of `oddCount (parityWord d y n)` in `n`. -/
private theorem oddCount_parityWord_mono (d y : Nat) :
    ∀ {m n : Nat}, m ≤ n → oddCount (parityWord d y m) ≤ oddCount (parityWord d y n) := by
  intro m n hmn
  induction hmn with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    rw [parityWord_snoc, oddCount_append]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Key inductive bound on the carry sum up to the first cone violation step `τ`:
    if every `j < τ` satisfies `2^j * 3^(S_τ - S_j) ≤ 2^τ`, then `3 * C(τ) ≤ τ * 2^τ`. -/
private theorem three_mul_carrySum_le_of_prefix_bound (d y τ : Nat)
    (hpref : ∀ j, j < τ →
      2 ^ j * 3 ^ (oddCount (parityWord d y τ) - oddCount (parityWord d y j)) ≤ 2 ^ τ) :
    3 * carrySum (parityWord d y τ) ≤ τ * 2 ^ τ := by
  suffices h : ∀ n, n ≤ τ →
      3 * carrySum (parityWord d y n) *
        3 ^ (oddCount (parityWord d y τ) - oddCount (parityWord d y n)) ≤ n * 2 ^ τ by
    have hτ := h τ (Nat.le_refl τ)
    simpa [Nat.sub_self] using hτ
  intro n hn
  induction n with
  | zero =>
    simp [parityWord, carrySum]
  | succ k ih =>
    have hklt : k < τ := by omega
    have hkle : k ≤ τ := by omega
    have hih := ih hkle
    rw [parityWord_snoc]
    by_cases hodd : T_d_iter d k y % 2 = 1
    · have hbit : (T_d_iter d k y % 2 == 1) = true := by simp [hodd]
      rw [hbit, carrySum_snoc_true, oddCount_snoc_true]
      have hSk1 : oddCount (parityWord d y k) + 1 ≤ oddCount (parityWord d y τ) := by
        have hle := oddCount_parityWord_mono d y hn
        rw [parityWord_snoc, hbit, oddCount_snoc_true] at hle
        exact hle
      have hdiff : oddCount (parityWord d y τ) - oddCount (parityWord d y k) =
          (oddCount (parityWord d y τ) - (oddCount (parityWord d y k) + 1)) + 1 := by
        omega
      have hpow3 : 3 ^ (oddCount (parityWord d y τ) - oddCount (parityWord d y k)) =
          3 * 3 ^ (oddCount (parityWord d y τ) - (oddCount (parityWord d y k) + 1)) := by
        rw [hdiff, Nat.pow_succ, Nat.mul_comm]
      have hterm := hpref k hklt
      have halg :
          3 * (3 * carrySum (parityWord d y k) + 2 ^ (parityWord d y k).length) *
            3 ^ (oddCount (parityWord d y τ) - (oddCount (parityWord d y k) + 1))
          = 3 * carrySum (parityWord d y k) *
              3 ^ (oddCount (parityWord d y τ) - oddCount (parityWord d y k)) +
            2 ^ k *
              3 ^ (oddCount (parityWord d y τ) - oddCount (parityWord d y k)) := by
        rw [parityWord_length, hpow3]
        rw [Nat.mul_add, Nat.add_mul]
        have t1 :
            3 * (3 * carrySum (parityWord d y k)) *
              3 ^ (oddCount (parityWord d y τ) - (oddCount (parityWord d y k) + 1))
            = 3 * carrySum (parityWord d y k) *
              (3 * 3 ^ (oddCount (parityWord d y τ) - (oddCount (parityWord d y k) + 1))) := by
          rw [Nat.mul_assoc 3 (3 * carrySum (parityWord d y k)),
            Nat.mul_comm 3 (3 * carrySum (parityWord d y k) *
              3 ^ (oddCount (parityWord d y τ) - (oddCount (parityWord d y k) + 1))),
            Nat.mul_assoc (3 * carrySum (parityWord d y k))
              (3 ^ (oddCount (parityWord d y τ) - (oddCount (parityWord d y k) + 1))) 3,
            Nat.mul_comm
              (3 ^ (oddCount (parityWord d y τ) - (oddCount (parityWord d y k) + 1))) 3]
        have t2 :
            3 * 2 ^ k *
              3 ^ (oddCount (parityWord d y τ) - (oddCount (parityWord d y k) + 1))
            = 2 ^ k *
              (3 * 3 ^ (oddCount (parityWord d y τ) - (oddCount (parityWord d y k) + 1))) := by
          rw [Nat.mul_comm 3 (2 ^ k), Nat.mul_assoc]
        rw [t1, t2]
      rw [halg, Nat.succ_mul k (2 ^ τ)]
      exact Nat.add_le_add hih hterm
    · have heven : T_d_iter d k y % 2 = 0 := by omega
      have hbit : (T_d_iter d k y % 2 == 1) = false := by simp [heven]
      rw [hbit, carrySum_snoc_false, oddCount_snoc_false]
      rw [Nat.succ_mul k (2 ^ τ)]
      exact Nat.le_trans hih (Nat.le_add_right _ _)

/-- Helper: constructive cancellation `a * b < a * c → b ≤ c` (avoids `Classical.choice` in `Init`). -/
private theorem nat_le_of_mul_lt_mul_left {a b c : Nat} (h : a * b < a * c) : b ≤ c := by
  rcases Nat.lt_or_ge c b with hcb | hbc
  · exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left a (Nat.le_of_lt hcb)) h)
  · exact hbc

/-- **Lemma 2.3(i) (`slope_cone_stopping_time`)**:
    For odd `d`, `1 ≤ Y_low ≤ B`, `d * L < 3 * Y_low`, and `y ≤ B`,
    staying `≥ Y_low` throughout `[1, L]` forces `parityWord d y L` into `InSlopeCone d L Y_low B`. -/
theorem slope_cone_stopping_time (d L Y_low B y : Nat)
    (hd : d % 2 = 1)
    (hY1 : 1 ≤ Y_low) (hYB : Y_low ≤ B) (hdL : d * L < 3 * Y_low)
    (hy_hi : y ≤ B)
    (hstay : ∀ t, 1 ≤ t → t ≤ L → Y_low ≤ T_d_iter d t y) :
    InSlopeCone d L Y_low B (parityWord d y L) := by
  -- Prove the cone inequality for all `t ≤ L` by constructive strong induction on `t`.
  suffices hmain : ∀ m, ∀ t, t ≤ m → t ≤ L →
      3 * B * 3 ^ (oddCount (parityWord d y t)) + d * L * 2 ^ t ≥ 3 * Y_low * 2 ^ t by
    intro t ht1 htL
    rw [parityWord_take d y L t htL]
    exact hmain L t htL htL
  intro m
  induction m with
  | zero =>
    intro t ht0 _
    have ht : t = 0 := by omega
    subst ht
    simp [parityWord, oddCount]
    omega
  | succ k ih =>
    intro t htk htL
    rcases Nat.lt_or_eq_of_le htk with hlt | heq
    · exact ih t (by omega) htL
    · subst heq
      -- Now prove for `t = k + 1 ≥ 1` using IH on all `j < k + 1`.
      rcases Nat.lt_or_ge
          (3 * B * 3 ^ (oddCount (parityWord d y (k + 1))) + d * L * 2 ^ (k + 1))
          (3 * Y_low * 2 ^ (k + 1)) with hbad | hgood
      · -- Derive contradiction with `Y_low ≤ T_d_iter d (k + 1) y`.
        exfalso
        let δ : Nat := 3 * Y_low - d * L
        have hbad_δ : 3 * B * 3 ^ (oddCount (parityWord d y (k + 1))) < δ * 2 ^ (k + 1) := by
          have hadd : δ * 2 ^ (k + 1) + d * L * 2 ^ (k + 1) = 3 * Y_low * 2 ^ (k + 1) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hdL)]
          exact Nat.lt_of_add_lt_add_right (hadd.symm ▸ hbad)
        have hpref : ∀ j, j < k + 1 →
            2 ^ j * 3 ^ (oddCount (parityWord d y (k + 1)) - oddCount (parityWord d y j))
              ≤ 2 ^ (k + 1) := by
          intro j hj
          have hj_cone := ih j (by omega) (by omega)
          have hj_δ : δ * 2 ^ j ≤ 3 * B * 3 ^ (oddCount (parityWord d y j)) := by
            have hadd : δ * 2 ^ j + d * L * 2 ^ j = 3 * Y_low * 2 ^ j := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hdL)]
            exact Nat.le_of_add_le_add_right (hadd.symm ▸ hj_cone)
          have hS_le : oddCount (parityWord d y j) ≤ oddCount (parityWord d y (k + 1)) :=
            oddCount_parityWord_mono d y (by omega)
          have hpow_split :
              3 ^ (oddCount (parityWord d y j)) *
                3 ^ (oddCount (parityWord d y (k + 1)) - oddCount (parityWord d y j))
              = 3 ^ (oddCount (parityWord d y (k + 1))) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hS_le]
          have hmul :
              δ * (2 ^ j * 3 ^ (oddCount (parityWord d y (k + 1)) - oddCount (parityWord d y j)))
              < δ * 2 ^ (k + 1) := by
            calc
              δ * (2 ^ j * 3 ^ (oddCount (parityWord d y (k + 1)) - oddCount (parityWord d y j)))
                = (δ * 2 ^ j) *
                    3 ^ (oddCount (parityWord d y (k + 1)) - oddCount (parityWord d y j)) := by
                  rw [Nat.mul_assoc]
              _ ≤ (3 * B * 3 ^ (oddCount (parityWord d y j))) *
                    3 ^ (oddCount (parityWord d y (k + 1)) - oddCount (parityWord d y j)) := by
                  exact Nat.mul_le_mul_right _ hj_δ
              _ = 3 * B * 3 ^ (oddCount (parityWord d y (k + 1))) := by
                  rw [Nat.mul_assoc, hpow_split]
              _ < δ * 2 ^ (k + 1) := hbad_δ
          exact nat_le_of_mul_lt_mul_left hmul
        have hC_le : 3 * carrySum (parityWord d y (k + 1)) ≤ L * 2 ^ (k + 1) :=
          Nat.le_trans
            (three_mul_carrySum_le_of_prefix_bound d y (k + 1) hpref)
            (Nat.mul_le_mul_right (2 ^ (k + 1)) htL)
        have haff := affine_orbit_exact d hd y (k + 1)
        have hstay_k1 : Y_low ≤ T_d_iter d (k + 1) y := hstay (k + 1) (by omega) htL
        have hLHS_ge : 3 * Y_low * 2 ^ (k + 1) ≤ 3 * (2 ^ (k + 1) * T_d_iter d (k + 1) y) := by
          calc
            3 * Y_low * 2 ^ (k + 1)
              = 3 * (2 ^ (k + 1) * Y_low) := by
                rw [Nat.mul_assoc, Nat.mul_comm Y_low (2 ^ (k + 1))]
            _ ≤ 3 * (2 ^ (k + 1) * T_d_iter d (k + 1) y) :=
                Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (2 ^ (k + 1)) hstay_k1)
        have hLHS_le :
            3 * (2 ^ (k + 1) * T_d_iter d (k + 1) y)
            ≤ 3 * B * 3 ^ (oddCount (parityWord d y (k + 1))) + d * L * 2 ^ (k + 1) := by
          rw [haff, Nat.mul_add]
          have ht1 :
              3 * (3 ^ oddCount (parityWord d y (k + 1)) * y)
              ≤ 3 * B * 3 ^ oddCount (parityWord d y (k + 1)) := by
            calc
              3 * (3 ^ oddCount (parityWord d y (k + 1)) * y)
                = 3 * y * 3 ^ oddCount (parityWord d y (k + 1)) := by
                  rw [Nat.mul_comm (3 ^ oddCount (parityWord d y (k + 1))) y, Nat.mul_assoc]
              _ ≤ 3 * B * 3 ^ oddCount (parityWord d y (k + 1)) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hy_hi)
          have ht2 :
              3 * (d * carrySum (parityWord d y (k + 1))) ≤ d * L * 2 ^ (k + 1) := by
            calc
              3 * (d * carrySum (parityWord d y (k + 1)))
                = d * (3 * carrySum (parityWord d y (k + 1))) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm 3 d, Nat.mul_assoc]
              _ ≤ d * (L * 2 ^ (k + 1)) := Nat.mul_le_mul_left d hC_le
              _ = d * L * 2 ^ (k + 1) := by rw [Nat.mul_assoc]
          exact Nat.add_le_add ht1 ht2
        have _ := hY1
        have _ := hYB
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans hLHS_ge hLHS_le) hbad)
      · exact hgood

/-- **Corollary of Lemma 2.3(i) (`min_element_slope_cone`)**:
    If `y ≥ Y_low` is a local trajectory minimum on `[1, L]` (`∀ t ∈ [1, L], T_d_iter d t y ≥ y`),
    then `parityWord d y L` lies inside the tighter cone `InSlopeCone d L Y_low Y_low`. -/
theorem min_element_slope_cone (d L Y_low y : Nat)
    (hd : d % 2 = 1)
    (hY1 : 1 ≤ Y_low) (hdL : d * L < 3 * Y_low) (hy : Y_low ≤ y)
    (hmin : ∀ t, 1 ≤ t → t ≤ L → y ≤ T_d_iter d t y) :
    InSlopeCone d L Y_low Y_low (parityWord d y L) := by
  have hcone_y :=
    slope_cone_stopping_time d L y y y hd (by omega) (Nat.le_refl y) (by omega)
      (Nat.le_refl y) hmin
  have _ := hY1
  intro t ht1 htL
  have ht := hcone_y t ht1 htL
  rcases Nat.lt_or_ge (3 ^ oddCount ((parityWord d y L).take t)) (2 ^ t) with hlt | hge
  · have hdiff :
        3 * Y_low * (2 ^ t - 3 ^ oddCount ((parityWord d y L).take t))
        ≤ 3 * y * (2 ^ t - 3 ^ oddCount ((parityWord d y L).take t)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hy)
    rw [nat_mul_sub, nat_mul_sub] at hdiff
    omega
  · have h1 : 3 * Y_low * 2 ^ t ≤ 3 * Y_low * 3 ^ oddCount ((parityWord d y L).take t) :=
      Nat.mul_le_mul_left (3 * Y_low) hge
    omega


/-! ## Section 2: Block 2 — Single-Shell Minimal Plunge Landing & Strict Injectivity -/

/-- Dyadic shell `I_k = [2^(k-1) * A_1, 2^k * A_1)` (for `k ≥ 1`). -/
def InShell (A_1 k x : Nat) : Prop :=
  2 ^ (k - 1) * A_1 ≤ x ∧ x < 2 ^ k * A_1

/-- An even element of shell `I_k` (`k ≥ 2`) maps strictly into shell `I_{k-1}`. -/
theorem even_step_drops_one_shell (d A_1 k x : Nat)
    (hk : 2 ≤ k) (heven : x % 2 = 0) (hshell : InShell A_1 k x) :
    InShell A_1 (k - 1) (T_d d x) := by
  unfold InShell at hshell ⊢
  have h2 := two_mul_T_d_even d x heven
  have hpow1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    calc
      2 ^ (k - 1) = 2 ^ ((k - 2) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (k - 2) * 2 := Nat.pow_succ 2 (k - 2)
      _ = 2 * 2 ^ (k - 2) := Nat.mul_comm _ 2
  have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    calc
      2 ^ k = 2 ^ ((k - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
      _ = 2 * 2 ^ (k - 1) := Nat.mul_comm _ 2
  have hsub : k - 1 - 1 = k - 2 := by omega
  rw [hsub]
  rw [hpow1, Nat.mul_assoc] at hshell
  rw [hpow2, Nat.mul_assoc] at hshell
  exact ⟨by omega, by omega⟩

/-- An even element of the base shell `I_1` drops strictly below `A_1`. -/
theorem even_step_drops_below_base (d A_1 x : Nat)
    (heven : x % 2 = 0) (hshell : InShell A_1 1 x) :
    T_d d x < A_1 := by
  unfold InShell at hshell
  have h2 := two_mul_T_d_even d x heven
  simp at hshell
  omega

/-- For any `d ≥ 1`, every odd step strictly increases `x`. -/
theorem odd_step_strictly_increases (d x : Nat)
    (hd : 1 ≤ d) (hodd : x % 2 = 1) (hx : 1 ≤ x) :
    x < T_d d x := by
  unfold T_d
  have hne : ¬ (x % 2 = 0) := by omega
  simp [hne]
  have _ := hx
  omega

/-- **Single-Shell Minimal Plunge Landing**:
    At the minimal step `τ ≥ 1` where `T_d_iter d τ y` drops below `2^(k - 1 - s) * A_1`,
    the predecessor `T_d_iter d (τ - 1) y` must be even and `T_d_iter d τ y` lands
    strictly inside the single dyadic shell `I_{k - 1 - s}`. -/
theorem minimal_plunge_lands_in_single_shell (d A_1 k s y τ : Nat)
    (hd : 1 ≤ d) (hA : 1 ≤ A_1) (hk : 2 ≤ k) (hs : s < k - 1)
    (hτ : 1 ≤ τ)
    (hmin : ∀ j, j < τ → 2 ^ (k - 1 - s) * A_1 ≤ T_d_iter d j y)
    (hdrop : T_d_iter d τ y < 2 ^ (k - 1 - s) * A_1) :
    T_d_iter d (τ - 1) y % 2 = 0 ∧ InShell A_1 (k - 1 - s) (T_d_iter d τ y) := by
  have hprev_ge : 2 ^ (k - 1 - s) * A_1 ≤ T_d_iter d (τ - 1) y := hmin (τ - 1) (by omega)
  have hstep : T_d_iter d τ y = T_d d (T_d_iter d (τ - 1) y) := by
    calc
      T_d_iter d τ y = T_d_iter d ((τ - 1) + 1) y :=
        congrArg (fun n => T_d_iter d n y) (by omega)
      _ = T_d d (T_d_iter d (τ - 1) y) := rfl
  have heven : T_d_iter d (τ - 1) y % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (T_d_iter d (τ - 1) y) with h0 | h1
    · exact h0
    · exfalso
      have hpos : 1 ≤ T_d_iter d (τ - 1) y := by omega
      have hinc := odd_step_strictly_increases d (T_d_iter d (τ - 1) y) hd h1 hpos
      rw [← hstep] at hinc
      omega
  refine ⟨heven, ?_⟩
  unfold InShell
  refine ⟨?_, hdrop⟩
  have h2 := two_mul_T_d_even d (T_d_iter d (τ - 1) y) heven
  rw [← hstep] at h2
  have hm : 1 ≤ k - 1 - s := by omega
  have hpow : 2 ^ (k - 1 - s) = 2 * 2 ^ (k - 1 - s - 1) := by
    calc
      2 ^ (k - 1 - s) = 2 ^ ((k - 1 - s - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (k - 1 - s - 1) * 2 := Nat.pow_succ 2 (k - 1 - s - 1)
      _ = 2 * 2 ^ (k - 1 - s - 1) := Nat.mul_comm _ 2
  rw [hpow, Nat.mul_assoc] at hprev_ge
  have _ := hA
  omega

/-- Generic `n`-fold iterate of an arbitrary endomorphism `f : Nat → Nat`. -/
def iterFn (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => f (iterFn f n x)

theorem iterFn_add (f : Nat → Nat) (m n x : Nat) :
    iterFn f (m + n) x = iterFn f m (iterFn f n x) := by
  induction m with
  | zero => simp [iterFn]
  | succ k ih =>
    rw [Nat.succ_add, iterFn, ih, iterFn]

theorem iterFn_T_d_eq (d n x : Nat) :
    iterFn (T_d d) n x = T_d_iter d n x := by
  induction n with
  | zero => rfl
  | succ k ih => simp [iterFn, T_d_iter, ih]

/-- Prefix maximum of `iterFn f · x_0` on `{0, ..., n - 1}`. -/
private def iterPrefixMax (f : Nat → Nat) (x_0 : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (iterPrefixMax f x_0 n) (iterFn f n x_0)

private theorem iterFn_le_prefixMax (f : Nat → Nat) (x_0 n s : Nat) (hs : s < n) :
    iterFn f s x_0 ≤ iterPrefixMax f x_0 n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [iterPrefixMax]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hlt | heq
    · exact Nat.le_trans (ih hlt) (Nat.le_max_left _ _)
    · subst heq
      exact Nat.le_max_right _ _

/-- Any unbounded orbit of any endomorphism `f : Nat → Nat` is strictly injective. -/
theorem unbounded_iter_injective (f : Nat → Nat) (x_0 : Nat)
    (hunb : ∀ M, ∃ t, iterFn f t x_0 > M) :
    ∀ t₁ t₂, iterFn f t₁ x_0 = iterFn f t₂ x_0 → t₁ = t₂ := by
  suffices hlt : ∀ t₁ t₂, t₁ < t₂ → iterFn f t₁ x_0 ≠ iterFn f t₂ x_0 by
    intro t₁ t₂ heq
    rcases Nat.lt_trichotomy t₁ t₂ with h1 | h2 | h3
    · exact False.elim (hlt t₁ t₂ h1 heq)
    · exact h2
    · exact False.elim (hlt t₂ t₁ h3 heq.symm)
  intro t₁ t₂ hlt heq
  -- Every iterate `iterFn f t x_0` equals `iterFn f s x_0` for some `s < t₂`.
  have hbounded : ∀ m, ∀ t, t ≤ m → iterFn f t x_0 ≤ iterPrefixMax f x_0 t₂ := by
    intro m
    induction m with
    | zero =>
      intro t ht0
      have ht : t = 0 := by omega
      subst ht
      exact iterFn_le_prefixMax f x_0 t₂ 0 (by omega)
    | succ k ih =>
      intro t htk
      rcases Nat.lt_or_ge t t₂ with hsmall | hbig
      · exact iterFn_le_prefixMax f x_0 t₂ t hsmall
      · have hstep : iterFn f t x_0 = iterFn f ((t - t₂) + t₁) x_0 := by
          calc
            iterFn f t x_0 = iterFn f ((t - t₂) + t₂) x_0 :=
              congrArg (fun n => iterFn f n x_0) (by omega)
            _ = iterFn f (t - t₂) (iterFn f t₂ x_0) := iterFn_add f (t - t₂) t₂ x_0
            _ = iterFn f (t - t₂) (iterFn f t₁ x_0) := by rw [← heq]
            _ = iterFn f ((t - t₂) + t₁) x_0 := (iterFn_add f (t - t₂) t₁ x_0).symm
        rw [hstep]
        exact ih ((t - t₂) + t₁) (by omega)
  obtain ⟨t, ht⟩ := hunb (iterPrefixMax f x_0 t₂)
  have hle := hbounded t t (Nat.le_refl t)
  omega

/-- **Divergent Orbit Strict Injectivity**:
    Any unbounded `T_d`-orbit is strictly injective on time indices. -/
theorem divergent_orbit_injective (d x_0 : Nat)
    (hunb : ∀ M, ∃ t, T_d_iter d t x_0 > M) :
    ∀ t₁ t₂, T_d_iter d t₁ x_0 = T_d_iter d t₂ x_0 → t₁ = t₂ := by
  have hunb' : ∀ M, ∃ t, iterFn (T_d d) t x_0 > M := by
    intro M
    obtain ⟨t, ht⟩ := hunb M
    exact ⟨t, by rwa [iterFn_T_d_eq]⟩
  intro t₁ t₂ heq
  exact unbounded_iter_injective (T_d d) x_0 hunb' t₁ t₂ (by simpa [iterFn_T_d_eq] using heq)

/-- Consequently, `T_d d` is strictly injective on the entire orbit image of any divergent orbit. -/
theorem divergent_orbit_T_d_injective (d x_0 : Nat)
    (hunb : ∀ M, ∃ t, T_d_iter d t x_0 > M) :
    ∀ x y, (∃ t₁, T_d_iter d t₁ x_0 = x) → (∃ t₂, T_d_iter d t₂ x_0 = y) →
      T_d d x = T_d d y → x = y := by
  intro x y ⟨t₁, hx⟩ ⟨t₂, hy⟩ hTeq
  subst hx
  subst hy
  have heq : T_d_iter d (t₁ + 1) x_0 = T_d_iter d (t₂ + 1) x_0 := by
    simpa [T_d_iter_succ] using hTeq
  have ht : t₁ + 1 = t₂ + 1 := divergent_orbit_injective d x_0 hunb (t₁ + 1) (t₂ + 1) heq
  have ht' : t₁ = t₂ := by omega
  rw [ht']

/-- Helper: periodicity lifts to multiples `k * N`. -/
theorem T_d_iter_mul_period (d N x : Nat) (hper : T_d_iter d N x = x) (k : Nat) :
    T_d_iter d (k * N) x = x := by
  induction k with
  | zero => simp [T_d_iter]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm, T_d_iter_add, ih, hper]

/-- **Cycle-Union Strict Injectivity**:
    On any set `S` of periodic points of `T_d d`, `T_d d` is strictly injective. -/
theorem cycle_union_injective (d : Nat) (S : Nat → Prop)
    (hper : ∀ x, S x → ∃ N, 1 ≤ N ∧ T_d_iter d N x = x) :
    ∀ x y, S x → S y → T_d d x = T_d d y → x = y := by
  intro x y hx hy hTeq
  obtain ⟨N₁, hN₁, hper₁⟩ := hper x hx
  obtain ⟨N₂, hN₂, hper₂⟩ := hper y hy
  have hxP : T_d_iter d (N₁ * N₂) x = x := by
    rw [Nat.mul_comm]
    exact T_d_iter_mul_period d N₁ x hper₁ N₂
  have hyP : T_d_iter d (N₁ * N₂) y = y :=
    T_d_iter_mul_period d N₂ y hper₂ N₁
  have hpos : 1 ≤ N₁ * N₂ := Nat.mul_pos hN₁ hN₂
  have hsplit : N₁ * N₂ = (N₁ * N₂ - 1) + 1 := by omega
  calc
    x = T_d_iter d (N₁ * N₂) x := hxP.symm
    _ = T_d_iter d ((N₁ * N₂ - 1) + 1) x := by rw [← hsplit]
    _ = T_d_iter d (N₁ * N₂ - 1) (T_d d x) := T_d_iter_succ_left d (N₁ * N₂ - 1) x
    _ = T_d_iter d (N₁ * N₂ - 1) (T_d d y) := by rw [hTeq]
    _ = T_d_iter d ((N₁ * N₂ - 1) + 1) y := (T_d_iter_succ_left d (N₁ * N₂ - 1) y).symm
    _ = T_d_iter d (N₁ * N₂) y := by rw [← hsplit]
    _ = y := hyP

/-- Helper: `T_d`-closure extends to all iterates `T_d_iter d t`. -/
theorem closed_iter (d : Nat) (S : Nat → Prop)
    (hclosed : ∀ x, S x → S (T_d d x)) (t x : Nat) (hx : S x) :
    S (T_d_iter d t x) := by
  induction t with
  | zero => exact hx
  | succ k ih => exact hclosed _ ih

/-- On any `T_d`-closed union of periodic orbits, `T_d d` is surjective onto `S`. -/
theorem cycle_union_surjective (d : Nat) (S : Nat → Prop)
    (hclosed : ∀ x, S x → S (T_d d x))
    (hper : ∀ x, S x → ∃ N, 1 ≤ N ∧ T_d_iter d N x = x) :
    ∀ y, S y → ∃ x, S x ∧ T_d d x = y := by
  intro y hy
  obtain ⟨N, hN, hper_y⟩ := hper y hy
  refine ⟨T_d_iter d (N - 1) y, closed_iter d S hclosed (N - 1) y hy, ?_⟩
  have hsplit : N = (N - 1) + 1 := by omega
  rw [← T_d_iter_succ, ← hsplit, hper_y]

/-- **Cycle-Union Bijection**:
    On any `T_d`-closed union of periodic orbits, `T_d d` is a bijection on `S`. -/
theorem cycle_union_bijective (d : Nat) (S : Nat → Prop)
    (hclosed : ∀ x, S x → S (T_d d x))
    (hper : ∀ x, S x → ∃ N, 1 ≤ N ∧ T_d_iter d N x = x) :
    (∀ x, S x → S (T_d d x)) ∧
    (∀ x y, S x → S y → T_d d x = T_d d y → x = y) ∧
    (∀ y, S y → ∃ x, S x ∧ T_d d x = y) :=
  ⟨hclosed, cycle_union_injective d S hper, cycle_union_surjective d S hclosed hper⟩


/-! ## Section 3: Block 3 — Finite-List Single-Shell Plunge-Bijection Recurrence,
    2-Adic Injectivity, and Geometric-Decay Induction -/

/-- Remove the first occurrence of `a` from a `List Nat` (pure-`Init` pigeonhole helper). -/
private def removeFirst (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: removeFirst a xs

private theorem removeFirst_length_of_mem (a : Nat) (l : List Nat) (h : a ∈ l) :
    (removeFirst a l).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [removeFirst]
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte, List.length_cons]
      have hmem : a ∈ xs := by
        cases h with
        | head => exact False.elim (hxa rfl)
        | tail _ hm => exact hm
      have hlen := ih hmem
      omega

private theorem mem_removeFirst_of_ne (a x : Nat) (l : List Nat)
    (hx : x ∈ l) (hne : x ≠ a) : x ∈ removeFirst a l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [removeFirst]
    by_cases hya : y = a
    · simp only [hya, ↓reduceIte]
      cases hx with
      | head => exact False.elim (hne hya)
      | tail _ hm => exact hm
    · simp only [hya, ↓reduceIte]
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (ih hm)

/-- Pure-`Init` finite-list pigeonhole bound for `List.Nodup`. -/
theorem nodup_length_le_of_subset (l₁ l₂ : List Nat)
    (hnodup : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨ha_not_mem, ht_nodup⟩ := hnodup
    have ha_l₂ : a ∈ l₂ := hsub a (List.Mem.head _)
    have hsub' : ∀ x ∈ t, x ∈ removeFirst a l₂ := by
      intro x hxt
      have hne : x ≠ a := fun heq => ha_not_mem (heq ▸ hxt)
      exact mem_removeFirst_of_ne a x l₂ (hsub x (List.Mem.tail _ hxt)) hne
    have hih := ih (removeFirst a l₂) ht_nodup hsub'
    have hlen := removeFirst_length_of_mem a l₂ ha_l₂
    simp only [List.length_cons]
    omega

/-- Image of a `Nodup` list under an injective-on-list function is `Nodup`. -/
theorem nodup_map_of_injOn (f : Nat → Nat) (l : List Nat)
    (hnodup : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨ha_not, ht_nodup⟩ := hnodup
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht_nodup (fun x hx y hy h => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) h)⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hbt, hfb⟩ := hmem
    have hba : b = a := hinj b (List.Mem.tail _ hbt) a (List.Mem.head _) hfb
    exact ha_not (hba ▸ hbt)

/-- Injection cardinality bound on finite `Nodup` lists. -/
theorem card_le_of_injOn_mapsTo (f : Nat → Nat) (l₁ l₂ : List Nat)
    (hnodup : l₁.Nodup)
    (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, f x = f y → x = y)
    (hmaps : ∀ x ∈ l₁, f x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  have hmap_nodup := nodup_map_of_injOn f l₁ hnodup hinj
  have hsub : ∀ z ∈ l₁.map f, z ∈ l₂ := by
    intro z hz
    rw [List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact hmaps x hx
  have hle := nodup_length_le_of_subset (l₁.map f) l₂ hmap_nodup hsub
  simpa [List.length_map] using hle

/-- **Even-Shell Injection Bound (`even_shell_card_le`)**:
    Every even element of shell `I_k` (`k ≥ 2`) maps injectively into shell `I_{k-1}`,
    hence `S_k_even.length ≤ S_prev.length`. -/
theorem even_shell_card_le (d A_1 k : Nat) (hk : 2 ≤ k)
    (S_k_even S_prev : List Nat)
    (hnodup : S_k_even.Nodup)
    (hinj : ∀ x ∈ S_k_even, ∀ y ∈ S_k_even, T_d d x = T_d d y → x = y)
    (heven : ∀ x ∈ S_k_even, x % 2 = 0 ∧ InShell A_1 k x)
    (hmem : ∀ x ∈ S_k_even, InShell A_1 (k - 1) (T_d d x) → T_d d x ∈ S_prev) :
    S_k_even.length ≤ S_prev.length := by
  refine card_le_of_injOn_mapsTo (T_d d) S_k_even S_prev hnodup hinj ?_
  intro x hx
  obtain ⟨hx_even, hx_shell⟩ := heven x hx
  exact hmem x hx (even_step_drops_one_shell d A_1 k x hk hx_even hx_shell)

/-- Helper: filter-partition length identity. -/
private theorem length_filter_add_length_filter_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [List.filter, hp] <;> omega

/-- Helper: `List.filter` preserves `List.Nodup`. -/
private theorem nodup_filter_aux (p : Nat → Bool) (l : List Nat) (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    obtain ⟨ha, ht⟩ := h
    cases hp : p a
    · simp [List.filter, hp, ih ht]
    · simp only [List.filter, hp, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih ht⟩
      intro hmem
      rw [List.mem_filter] at hmem
      exact ha hmem.1

/-- Helper: `T_d` injectivity on a `T_d`-closed domain `U` lifts to `T_d_iter d t`. -/
theorem iter_injective_on_closed (d : Nat) (U : Nat → Prop)
    (hclosed : ∀ x, U x → U (T_d d x))
    (hinj : ∀ x y, U x → U y → T_d d x = T_d d y → x = y) :
    ∀ t x y, U x → U y → T_d_iter d t x = T_d_iter d t y → x = y := by
  intro t
  induction t with
  | zero =>
    intro x y _ _ heq
    exact heq
  | succ k ih =>
    intro x y hx hy heq
    rw [T_d_iter_succ, T_d_iter_succ] at heq
    have hk := hinj (T_d_iter d k x) (T_d_iter d k y)
      (closed_iter d U hclosed k x hx) (closed_iter d U hclosed k y hy) heq
    exact ih x y hx hy hk

/-- Decidable stay-above predicate on `[1, L]`: true iff `∀ t ∈ [1, L], Y_low ≤ T_d_iter d t y`. -/
def staysAboveAux (d Y_low y : Nat) : Nat → Bool
  | 0 => true
  | t + 1 => staysAboveAux d Y_low y t && decide (Y_low ≤ T_d_iter d (t + 1) y)

/-- Boolean test checking whether `T_d_iter d t y ≥ Y_low` for all `1 ≤ t ≤ L`. -/
def staysAbove (d L Y_low y : Nat) : Bool :=
  staysAboveAux d Y_low y L

theorem staysAbove_eq_true_iff (d L Y_low y : Nat) :
    staysAbove d L Y_low y = true ↔ ∀ t, 1 ≤ t → t ≤ L → Y_low ≤ T_d_iter d t y := by
  unfold staysAbove
  induction L with
  | zero =>
    simp [staysAboveAux]
    intro t ht1 ht0
    omega
  | succ k ih =>
    simp only [staysAboveAux, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hk, hk1⟩ t ht1 htk1
      rcases Nat.lt_or_eq_of_le htk1 with hlt | heq
      · exact hk t ht1 (by omega)
      · subst heq; exact hk1
    · intro h
      exact ⟨fun t ht1 htk => h t ht1 (by omega), h (k + 1) (by omega) (Nat.le_refl _)⟩

/-- Constructive finder for the minimal plunge time `τ ∈ [1, L]` where `T_d_iter d τ y < Y_low`
    (returns `L + 1` if no drop occurs on `[1, L]`). -/
def firstPlungeAux (d L Y_low y : Nat) : Nat → Nat → Nat
  | _, 0 => L + 1
  | t, fuel + 1 =>
    if T_d_iter d t y < Y_low then t else firstPlungeAux d L Y_low y (t + 1) fuel

/-- Minimal step `τ ∈ [1, L]` with `T_d_iter d τ y < Y_low` (or `L + 1` if staying above). -/
def firstPlunge (d L Y_low y : Nat) : Nat :=
  firstPlungeAux d L Y_low y 1 L

private theorem firstPlungeAux_spec (d L Y_low y t fuel : Nat)
    (ht1 : 1 ≤ t) (hsum : t + fuel = L + 1)
    (hprev : ∀ j, 1 ≤ j → j < t → Y_low ≤ T_d_iter d j y) :
    (firstPlungeAux d L Y_low y t fuel ≤ L →
      t ≤ firstPlungeAux d L Y_low y t fuel ∧
      T_d_iter d (firstPlungeAux d L Y_low y t fuel) y < Y_low ∧
      ∀ j, 1 ≤ j → j < firstPlungeAux d L Y_low y t fuel → Y_low ≤ T_d_iter d j y) ∧
    (firstPlungeAux d L Y_low y t fuel = L + 1 →
      ∀ j, 1 ≤ j → j ≤ L → Y_low ≤ T_d_iter d j y) ∧
    firstPlungeAux d L Y_low y t fuel ≤ L + 1 := by
  induction fuel generalizing t with
  | zero =>
    simp only [firstPlungeAux]
    refine ⟨fun h => False.elim (Nat.not_succ_le_self L h),
      fun _ j hj1 hjL => hprev j hj1 (by omega), Nat.le_refl _⟩
  | succ f ih =>
    simp only [firstPlungeAux]
    by_cases hdrop : T_d_iter d t y < Y_low
    · simp only [if_pos hdrop]
      refine ⟨fun _ => ⟨Nat.le_refl t, hdrop, hprev⟩,
        fun h => False.elim (Nat.not_lt_of_ge (Nat.le_of_eq h.symm) (by omega : t < L + 1)),
        by omega⟩
    · simp only [if_neg hdrop]
      have hge : Y_low ≤ T_d_iter d t y := by omega
      have hprev' : ∀ j, 1 ≤ j → j < t + 1 → Y_low ≤ T_d_iter d j y := by
        intro j hj1 hjt1
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjt1) with hlt | heq
        · exact hprev j hj1 hlt
        · subst heq; exact hge
      obtain ⟨h1, h2, h3⟩ := ih (t + 1) (by omega) (by omega) hprev'
      refine ⟨fun hle => ?_, h2, h3⟩
      obtain ⟨htle, hlt, hmin⟩ := h1 hle
      exact ⟨by omega, hlt, hmin⟩

theorem firstPlunge_spec_of_not_staysAbove (d L Y_low y : Nat)
    (hnot : staysAbove d L Y_low y = false) :
    1 ≤ firstPlunge d L Y_low y ∧
    firstPlunge d L Y_low y ≤ L ∧
    T_d_iter d (firstPlunge d L Y_low y) y < Y_low ∧
    ∀ j, 1 ≤ j → j < firstPlunge d L Y_low y → Y_low ≤ T_d_iter d j y := by
  unfold firstPlunge
  obtain ⟨h1, h2, h3⟩ := firstPlungeAux_spec d L Y_low y 1 L (Nat.le_refl 1) (by omega)
    (fun j hj1 hjlt => False.elim (Nat.not_lt.2 hj1 hjlt))
  have hne : firstPlungeAux d L Y_low y 1 L ≠ L + 1 := by
    intro heq
    have hall := h2 heq
    have htrue : staysAbove d L Y_low y = true := (staysAbove_eq_true_iff d L Y_low y).2 hall
    rw [hnot] at htrue
    cases htrue
  have hle : firstPlungeAux d L Y_low y 1 L ≤ L := by omega
  obtain ⟨ht1, hdrop, hmin⟩ := h1 hle
  exact ⟨ht1, hle, hdrop, hmin⟩

/-- Direct bridge from Block 3 (`staysAbove`) to Block 1 (`InSlopeCone`):
    every Type-1 staying point with `y ≤ B` satisfies `InSlopeCone d L Y_low B`. -/
theorem staysAbove_implies_inSlopeCone (d L Y_low B y : Nat)
    (hd : d % 2 = 1) (hY1 : 1 ≤ Y_low) (hYB : Y_low ≤ B) (hdL : d * L < 3 * Y_low)
    (hy_hi : y ≤ B)
    (hstay : staysAbove d L Y_low y = true) :
    InSlopeCone d L Y_low B (parityWord d y L) :=
  slope_cone_stopping_time d L Y_low B y hd hY1 hYB hdL hy_hi
    ((staysAbove_eq_true_iff d L Y_low y).1 hstay)

/-- Fiber-sum upper bound on finite lists partitioned by a map `f : Nat → {1, ..., m}`. -/
private theorem length_le_mul_of_fiber_bound (m C : Nat) (f : Nat → Nat) (l : List Nat)
    (hrange : ∀ y ∈ l, 1 ≤ f y ∧ f y ≤ m)
    (hfiber : ∀ τ, 1 ≤ τ → τ ≤ m → (l.filter (fun y => f y == τ)).length ≤ C) :
    l.length ≤ m * C := by
  induction m generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons y ys =>
      have h := hrange y (List.Mem.head _)
      omega
  | succ k ih =>
    let l_eq := l.filter (fun y => f y == k + 1)
    let l_lt := l.filter (fun y => !(f y == k + 1))
    have hsplit : l_eq.length + l_lt.length = l.length :=
      length_filter_add_length_filter_not (fun y => f y == k + 1) l
    have heq_le : l_eq.length ≤ C := hfiber (k + 1) (by omega) (Nat.le_refl _)
    have hrange_lt : ∀ y ∈ l_lt, 1 ≤ f y ∧ f y ≤ k := by
      intro y hy
      rw [List.mem_filter] at hy
      have hr := hrange y hy.1
      have hne : f y ≠ k + 1 := by
        intro h
        simp [h] at hy
      exact ⟨hr.1, by omega⟩
    have hfiber_lt : ∀ τ, 1 ≤ τ → τ ≤ k → (l_lt.filter (fun y => f y == τ)).length ≤ C := by
      intro τ hτ1 hτk
      have hsub_len :
          (l_lt.filter (fun y => f y == τ)).length ≤ (l.filter (fun y => f y == τ)).length := by
        -- Prove for any list `xs`, `((xs.filter q).filter r).length ≤ (xs.filter r).length`.
        have haux : ∀ (xs : List Nat) (q r : Nat → Bool),
            ((xs.filter q).filter r).length ≤ (xs.filter r).length := by
          intro xs q r
          induction xs with
          | nil => simp
          | cons a as ihas =>
            cases hq : q a <;> cases hr : r a <;>
              simp only [List.filter, hq, hr, List.length_cons] <;> omega
        exact haux l (fun y => !(f y == k + 1)) (fun y => f y == τ)
      exact Nat.le_trans hsub_len (hfiber τ hτ1 (by omega))
    have hlt_le : l_lt.length ≤ k * C := ih l_lt hrange_lt hfiber_lt
    rw [Nat.succ_mul]
    omega

/-- **Proposition 2.4 (`single_shell_plunge_card_le`)**:
    On any `T_d`-closed domain `U` where `T_d d` is injective (e.g. a divergent orbit
    or cycle union from Block 2), any `Nodup` list `S_k_odd ⊆ U` above `Y_low = 2^(k-1-s) * A_1`
    splits into Type-1 staying elements (bounded by `stay_bound`) and Type-2 plunging elements
    that land inside the single shell `I_{k-1-s}` at their minimal plunge time `τ ∈ [1, L]`,
    yielding `S_k_odd.length ≤ stay_bound + L * S_target.length`. -/
theorem single_shell_plunge_card_le (d A_1 k s L stay_bound : Nat)
    (hd : 1 ≤ d) (hA : 1 ≤ A_1) (hk : 2 ≤ k) (hs : s < k - 1)
    (U : Nat → Prop)
    (hclosed : ∀ x, U x → U (T_d d x))
    (hinj : ∀ x y, U x → U y → T_d d x = T_d d y → x = y)
    (S_k_odd S_target : List Nat)
    (hnodup : S_k_odd.Nodup)
    (hU : ∀ y ∈ S_k_odd, U y)
    (habove : ∀ y ∈ S_k_odd, 2 ^ (k - 1 - s) * A_1 ≤ y)
    (hstay_card :
      (S_k_odd.filter (staysAbove d L (2 ^ (k - 1 - s) * A_1))).length ≤ stay_bound)
    (htarget : ∀ y ∈ S_k_odd, ∀ t, 1 ≤ t → t ≤ L →
      InShell A_1 (k - 1 - s) (T_d_iter d t y) → T_d_iter d t y ∈ S_target) :
    S_k_odd.length ≤ stay_bound + L * S_target.length := by
  let Y_low := 2 ^ (k - 1 - s) * A_1
  let S_stay := S_k_odd.filter (staysAbove d L Y_low)
  let S_plunge := S_k_odd.filter (fun y => !staysAbove d L Y_low y)
  have hpart : S_stay.length + S_plunge.length = S_k_odd.length :=
    length_filter_add_length_filter_not (staysAbove d L Y_low) S_k_odd
  have hplunge_nodup : S_plunge.Nodup := nodup_filter_aux _ S_k_odd hnodup
  have hrange : ∀ y ∈ S_plunge,
      1 ≤ firstPlunge d L Y_low y ∧ firstPlunge d L Y_low y ≤ L := by
    intro y hy
    rw [List.mem_filter] at hy
    have hfalse : staysAbove d L Y_low y = false := by
      cases hs' : staysAbove d L Y_low y
      · rfl
      · simp [hs'] at hy
    obtain ⟨h1, h2, _, _⟩ := firstPlunge_spec_of_not_staysAbove d L Y_low y hfalse
    exact ⟨h1, h2⟩
  have hfiber : ∀ τ, 1 ≤ τ → τ ≤ L →
      (S_plunge.filter (fun y => firstPlunge d L Y_low y == τ)).length ≤ S_target.length := by
    intro τ hτ1 hτL
    let B_τ := S_plunge.filter (fun y => firstPlunge d L Y_low y == τ)
    have hB_nodup : B_τ.Nodup := nodup_filter_aux _ S_plunge hplunge_nodup
    have hB_inj : ∀ x ∈ B_τ, ∀ y ∈ B_τ, T_d_iter d τ x = T_d_iter d τ y → x = y := by
      intro x hx y hy heq
      rw [List.mem_filter] at hx hy
      have hx_in : x ∈ S_k_odd := (List.mem_filter.1 hx.1).1
      have hy_in : y ∈ S_k_odd := (List.mem_filter.1 hy.1).1
      exact iter_injective_on_closed d U hclosed hinj τ x y (hU x hx_in) (hU y hy_in) heq
    have hB_maps : ∀ y ∈ B_τ, T_d_iter d τ y ∈ S_target := by
      intro y hy
      rw [List.mem_filter] at hy
      have hy_plunge := List.mem_filter.1 hy.1
      have hy_in : y ∈ S_k_odd := hy_plunge.1
      have hfalse : staysAbove d L Y_low y = false := by
        cases hs' : staysAbove d L Y_low y
        · rfl
        · simp [hs'] at hy_plunge
      have hτ_eq : firstPlunge d L Y_low y = τ := by
        simpa [beq_iff_eq] using hy.2
      obtain ⟨_, _, hdrop, hmin_pos⟩ := firstPlunge_spec_of_not_staysAbove d L Y_low y hfalse
      rw [hτ_eq] at hdrop hmin_pos
      have hmin_all : ∀ j, j < τ → Y_low ≤ T_d_iter d j y := by
        intro j hj
        cases j with
        | zero => exact habove y hy_in
        | succ j' => exact hmin_pos (j' + 1) (by omega) hj
      have hland :=
        (minimal_plunge_lands_in_single_shell d A_1 k s y τ hd hA hk hs hτ1 hmin_all hdrop).2
      exact htarget y hy_in τ hτ1 hτL hland
    exact card_le_of_injOn_mapsTo (T_d_iter d τ) B_τ S_target hB_nodup hB_inj hB_maps
  have hplunge_le : S_plunge.length ≤ L * S_target.length :=
    length_le_mul_of_fiber_bound L S_target.length (firstPlunge d L Y_low) S_plunge hrange hfiber
  dsimp only [S_stay, Y_low] at hpart
  omega

/-- Pure-`Init` cancellation of `3` against powers of `2`: `2^m ∣ 3 * z → 2^m ∣ z`. -/
theorem two_pow_dvd_three_mul (m z : Nat) (h : 2 ^ m ∣ 3 * z) : 2 ^ m ∣ z := by
  induction m generalizing z with
  | zero => exact Nat.one_dvd z
  | succ k ih =>
    obtain ⟨q, hq⟩ := h
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc] at hq
    have hz_even : z % 2 = 0 := by omega
    have hz_eq : z = 2 * (z / 2) := by omega
    have hq' : 3 * (z / 2) = 2 ^ k * q := by omega
    obtain ⟨r, hr⟩ := ih (z / 2) ⟨q, hq'⟩
    refine ⟨r, ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, ← hr, ← hz_eq]

/-- Exact coprimality `Nat.gcd 3 (2 ^ m) = 1`. -/
theorem gcd_three_two_pow (m : Nat) : Nat.gcd 3 (2 ^ m) = 1 := by
  have hdvd3 : Nat.gcd 3 (2 ^ m) ∣ 3 := Nat.gcd_dvd_left 3 (2 ^ m)
  have hdvd2 : Nat.gcd 3 (2 ^ m) ∣ 2 ^ m := Nat.gcd_dvd_right 3 (2 ^ m)
  have hle3 : Nat.gcd 3 (2 ^ m) ≤ 3 := Nat.le_of_dvd (by omega) hdvd3
  have hpos : 0 < Nat.gcd 3 (2 ^ m) := Nat.gcd_pos_of_pos_left (2 ^ m) (by omega)
  have hnot3 : ∀ n, ¬ (3 ∣ 2 ^ n) := by
    intro n
    induction n with
    | zero => omega
    | succ k ih =>
      intro ⟨q, hq⟩
      rw [Nat.pow_succ] at hq
      have hmod : (2 ^ k) % 3 = 0 := by omega
      exact ih (Nat.dvd_of_mod_eq_zero hmod)
  have hnot2 : ¬ (2 ∣ 3) := by omega
  rcases Nat.lt_or_eq_of_le hle3 with hlt3 | heq3
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt3) with hlt2 | heq2
    · omega
    · rw [heq2] at hdvd3; exact False.elim (hnot2 hdvd3)
  · rw [heq3] at hdvd2; exact False.elim (hnot3 m hdvd2)

/-- Helper: right-cancellation of addition modulo `M`. -/
private theorem mod_eq_of_add_mod_eq (u v c M : Nat) (hu : u < M) (hv : v < M) (hc : c < M)
    (h : (u + c) % M = (v + c) % M) : u = v := by
  by_cases h1 : u + c < M <;> by_cases h2 : v + c < M
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · have h2' : (v + c) % M = v + c - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt h1, h2'] at h; omega
  · have h1' : (u + c) % M = u + c - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1', Nat.mod_eq_of_lt h2] at h; omega
  · have h1' : (u + c) % M = u + c - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2' : (v + c) % M = v + c - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1', h2'] at h; omega

/-- Helper: monotonicity of `Nat` division in the numerator. -/
private theorem nat_div_le_div {x y d : Nat} (h : x ≤ y) : x / d ≤ y / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hx := Nat.div_add_mod x d
    have hy := Nat.div_add_mod y d
    have hmod : y % d < d := Nat.mod_lt y hd
    rcases Nat.lt_or_ge (y / d) (x / d) with hlt | hge
    · exfalso
      have h1 : d * (y / d + 1) ≤ d * (x / d) := Nat.mul_le_mul_left d hlt
      rw [Nat.mul_succ] at h1
      omega
    · exact hge

/-- **Exact 2-Adic Injectivity (`parity_word_mod_pow2_injective`)**:
    For any odd `d` and horizon `L`, identical `L`-step parity words force `x ≡ y (mod 2^L)`. -/
theorem parity_word_mod_pow2_injective (d : Nat) (hd : d % 2 = 1) (L : Nat) :
    ∀ x y, parityWord d x L = parityWord d y L → x % 2 ^ L = y % 2 ^ L := by
  induction L with
  | zero =>
    intro x y _
    simp [Nat.mod_one]
  | succ k ih =>
    intro x y hword
    simp only [parityWord, List.cons.injEq] at hword
    obtain ⟨hbit, htail⟩ := hword
    have hmod_step := ih (T_d d x) (T_d d y) htail
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hpar : x % 2 = y % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
      simp [hx, hy] at hbit ⊢
    by_cases hx0 : x % 2 = 0
    · have hy0 : y % 2 = 0 := by omega
      have h2x := two_mul_T_d_even d x hx0
      have h2y := two_mul_T_d_even d y hy0
      rw [hpow, ← h2x, ← h2y, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod_step]
    · have hx1 : x % 2 = 1 := by omega
      have hy1 : y % 2 = 1 := by omega
      have h2x := two_mul_T_d_odd d x hd hx1
      have h2y := two_mul_T_d_odd d y hd hy1
      have h3xd : (3 * x + d) % 2 ^ (k + 1) = (3 * y + d) % 2 ^ (k + 1) := by
        rw [hpow, ← h2x, ← h2y, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod_step]
      let M := 2 ^ (k + 1)
      have hM_pos : 0 < M := Nat.pow_pos (by omega)
      have h3x_mod : (3 * (x % M)) % M = (3 * (y % M)) % M := by
        have hx_split : x = M * (x / M) + x % M := (Nat.div_add_mod x M).symm
        have hy_split : y = M * (y / M) + y % M := (Nat.div_add_mod y M).symm
        have hx_m : (3 * x) % M = (3 * (x % M)) % M := by
          calc
            (3 * x) % M = (3 * (M * (x / M) + x % M)) % M := by rw [← hx_split]
            _ = (M * (3 * (x / M)) + 3 * (x % M)) % M := by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 3 M, Nat.mul_assoc]
            _ = (3 * (x % M)) % M := Nat.mul_add_mod M (3 * (x / M)) (3 * (x % M))
        have hy_m : (3 * y) % M = (3 * (y % M)) % M := by
          calc
            (3 * y) % M = (3 * (M * (y / M) + y % M)) % M := by rw [← hy_split]
            _ = (M * (3 * (y / M)) + 3 * (y % M)) % M := by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 3 M, Nat.mul_assoc]
            _ = (3 * (y % M)) % M := Nat.mul_add_mod M (3 * (y / M)) (3 * (y % M))
        have hxd : ((3 * x) % M + d % M) % M = ((3 * y) % M + d % M) % M := by
          rw [← Nat.add_mod, ← Nat.add_mod]
          exact h3xd
        have heq3 : (3 * x) % M = (3 * y) % M :=
          mod_eq_of_add_mod_eq ((3 * x) % M) ((3 * y) % M) (d % M) M
            (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos) hxd
        rw [← hx_m, ← hy_m, heq3]
      have hcancel : ∀ a b, a < M → b < M → (3 * a) % M = (3 * b) % M → a = b := by
        intro a b ha hb hab
        rcases Nat.le_total a b with hle | hle
        · have hdvd : M ∣ 3 * (b - a) := by
            have hsub : 3 * (b - a) = 3 * b - 3 * a := nat_mul_sub 3 b a
            rw [hsub]
            have hq1 : 3 * b = M * (3 * b / M) + (3 * b) % M := (Nat.div_add_mod _ _).symm
            have hq2 : 3 * a = M * (3 * a / M) + (3 * a) % M := (Nat.div_add_mod _ _).symm
            refine ⟨3 * b / M - 3 * a / M, ?_⟩
            rw [nat_mul_sub]
            omega
          have hdvd' : M ∣ (b - a) := two_pow_dvd_three_mul (k + 1) (b - a) hdvd
          have hzero : b - a = 0 := by
            rcases Nat.eq_zero_or_pos (b - a) with hz | hpos
            · exact hz
            · have hle' := Nat.le_of_dvd hpos hdvd'
              omega
          omega
        · have hdvd : M ∣ 3 * (a - b) := by
            have hsub : 3 * (a - b) = 3 * a - 3 * b := nat_mul_sub 3 a b
            rw [hsub]
            have hq1 : 3 * a = M * (3 * a / M) + (3 * a) % M := (Nat.div_add_mod _ _).symm
            have hq2 : 3 * b = M * (3 * b / M) + (3 * b) % M := (Nat.div_add_mod _ _).symm
            refine ⟨3 * a / M - 3 * b / M, ?_⟩
            rw [nat_mul_sub]
            omega
          have hdvd' : M ∣ (a - b) := two_pow_dvd_three_mul (k + 1) (a - b) hdvd
          have hzero : a - b = 0 := by
            rcases Nat.eq_zero_or_pos (a - b) with hz | hpos
            · exact hz
            · have hle' := Nat.le_of_dvd hpos hdvd'
              omega
          omega
      exact hcancel (x % M) (y % M) (Nat.mod_lt x hM_pos) (Nat.mod_lt y hM_pos) h3x_mod

/-- CRT fiber-counting bound: any `Nodup` list of elements in `[a, b)` sharing a fixed
    length-`L` parity word `w` has length at most `(b - a) / 2^L + 1` (in fact `0` if empty). -/
theorem parity_word_fiber_card_le (d L a b : Nat) (hd : d % 2 = 1)
    (w : List Bool) (l : List Nat) (hnodup : l.Nodup)
    (hbounds : ∀ x ∈ l, a ≤ x ∧ x < b)
    (hword : ∀ x ∈ l, parityWord d x L = w) :
    l.length ≤ (b - a) / 2 ^ L + 1 := by
  have hM_pos : 0 < 2 ^ L := Nat.pow_pos (by omega)
  let target := List.range ((b - a) / 2 ^ L + 1)
  have hlen_target : target.length = (b - a) / 2 ^ L + 1 := List.length_range _
  rw [← hlen_target]
  refine card_le_of_injOn_mapsTo (fun x => (x - a) / 2 ^ L) l target hnodup ?_ ?_
  · intro x hx y hy hdiv
    dsimp only at hdiv
    have hwx := hword x hx
    have hwy := hword y hy
    have hmod := parity_word_mod_pow2_injective d hd L x y (hwx.trans hwy.symm)
    have hxa := (hbounds x hx).1
    have hya := (hbounds y hy).1
    have hmod_shift : (x - a) % 2 ^ L = (y - a) % 2 ^ L := by
      have h1 : (x - a) + a = x := Nat.sub_add_cancel hxa
      have h2 : (y - a) + a = y := Nat.sub_add_cancel hya
      have hsum : ((x - a) % 2 ^ L + a % 2 ^ L) % 2 ^ L =
          ((y - a) % 2 ^ L + a % 2 ^ L) % 2 ^ L := by
        rw [← Nat.add_mod, ← Nat.add_mod, h1, h2, hmod]
      exact mod_eq_of_add_mod_eq ((x - a) % 2 ^ L) ((y - a) % 2 ^ L) (a % 2 ^ L) (2 ^ L)
        (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos) hsum
    have hdiff_eq : x - a = y - a := by
      rw [← Nat.div_add_mod (x - a) (2 ^ L), ← Nat.div_add_mod (y - a) (2 ^ L), hdiv, hmod_shift]
    omega
  · intro x hx
    dsimp only
    rw [List.mem_range]
    have ⟨hxa, hxb⟩ := hbounds x hx
    have hle : (x - a) / 2 ^ L ≤ (b - a) / 2 ^ L := nat_div_le_div (by omega)
    omega

/-- **Cleared-Denominator Geometric-Decay Closure (`geometric_decay_closure_nat`)**:
    For any decay weights `W`, shell densities `q`, stay bounds `σ`, lag `s`, horizon `L`,
    and integer contractivity parameters `a + b ≤ den` (`0 < den`, e.g. `52 + 13 = 65 < 100`),
    if `W k * q k ≤ C` holds on the base block `k ≤ s` and every `k ≥ s + 1` obeys the
    single-shell recurrence and weight-ratio bounds, then `W k * q k ≤ C` for ALL `k`. -/
theorem geometric_decay_closure_nat (W q σ : Nat → Nat)
    (s L a b den C : Nat)
    (hden : 0 < den) (hcontract : a + b ≤ den)
    (hbase : ∀ k, k ≤ s → W k * q k ≤ C)
    (hrec : ∀ k, s + 1 ≤ k →
      2 ^ (s + 1) * q k ≤ 2 ^ (s + 1) * σ k + 2 ^ s * q (k - 1) + L * q (k - 1 - s))
    (hW_step : ∀ k, s + 1 ≤ k → den * W k ≤ 2 * a * W (k - 1))
    (hW_plunge : ∀ k, s + 1 ≤ k → den * L * W k ≤ 2 ^ (s + 1) * b * W (k - 1 - s))
    (hstay : ∀ k, s + 1 ≤ k → den * (W k * σ k) ≤ (den - (a + b)) * C) :
    ∀ k, W k * q k ≤ C := by
  suffices hstrong : ∀ m, ∀ k, k ≤ m → W k * q k ≤ C by
    intro k
    exact hstrong k k (Nat.le_refl k)
  intro m
  induction m with
  | zero =>
    intro k hk0
    exact hbase k (by omega)
  | succ n ih =>
    intro k hkn
    rcases Nat.lt_or_ge s k with hgt | hks
    · have hk_ge : s + 1 ≤ k := by omega
      have hih1 : W (k - 1) * q (k - 1) ≤ C := ih (k - 1) (by omega)
      have hih2 : W (k - 1 - s) * q (k - 1 - s) ≤ C := ih (k - 1 - s) (by omega)
      have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hscale_pos : 0 < den * 2 ^ (s + 1) := Nat.mul_pos hden (Nat.pow_pos (by omega))
      have hmul : den * 2 ^ (s + 1) * (W k * q k) ≤ den * 2 ^ (s + 1) * C := by
        have hstep1 :
            den * 2 ^ (s + 1) * (W k * q k)
            ≤ (den * W k) * (2 ^ (s + 1) * σ k + 2 ^ s * q (k - 1) + L * q (k - 1 - s)) := by
          calc
            den * 2 ^ (s + 1) * (W k * q k)
              = (den * W k) * (2 ^ (s + 1) * q k) := by
                rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (s + 1)) (W k * q k),
                  ← Nat.mul_assoc, ← Nat.mul_assoc,
                  Nat.mul_assoc (den * W k) (q k) (2 ^ (s + 1)), Nat.mul_comm (q k)]
            _ ≤ (den * W k) * (2 ^ (s + 1) * σ k + 2 ^ s * q (k - 1) + L * q (k - 1 - s)) :=
                Nat.mul_le_mul_left _ (hrec k hk_ge)
        have hterm1 : (den * W k) * (2 ^ (s + 1) * σ k) ≤ 2 ^ (s + 1) * ((den - (a + b)) * C) := by
          calc
            (den * W k) * (2 ^ (s + 1) * σ k)
              = 2 ^ (s + 1) * (den * (W k * σ k)) := by ac_rfl
            _ ≤ 2 ^ (s + 1) * ((den - (a + b)) * C) := Nat.mul_le_mul_left _ (hstay k hk_ge)
        have hterm2 : (den * W k) * (2 ^ s * q (k - 1)) ≤ 2 ^ (s + 1) * (a * C) := by
          calc
            (den * W k) * (2 ^ s * q (k - 1))
              ≤ (2 * a * W (k - 1)) * (2 ^ s * q (k - 1)) :=
                Nat.mul_le_mul_right _ (hW_step k hk_ge)
            _ = (2 * 2 ^ s) * (a * (W (k - 1) * q (k - 1))) := by ac_rfl
            _ = 2 ^ (s + 1) * (a * (W (k - 1) * q (k - 1))) := by rw [← hpow]
            _ ≤ 2 ^ (s + 1) * (a * C) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left a hih1)
        have hterm3 : (den * W k) * (L * q (k - 1 - s)) ≤ 2 ^ (s + 1) * (b * C) := by
          calc
            (den * W k) * (L * q (k - 1 - s))
              = (den * L * W k) * q (k - 1 - s) := by ac_rfl
            _ ≤ (2 ^ (s + 1) * b * W (k - 1 - s)) * q (k - 1 - s) :=
                Nat.mul_le_mul_right _ (hW_plunge k hk_ge)
            _ = 2 ^ (s + 1) * (b * (W (k - 1 - s) * q (k - 1 - s))) := by ac_rfl
            _ ≤ 2 ^ (s + 1) * (b * C) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left b hih2)
        have hsum :
            2 ^ (s + 1) * ((den - (a + b)) * C) + 2 ^ (s + 1) * (a * C) + 2 ^ (s + 1) * (b * C)
            = den * 2 ^ (s + 1) * C := by
          rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.add_mul, ← Nat.add_mul]
          have hadd : den - (a + b) + a + b = den := by omega
          rw [hadd]
          ac_rfl
        calc
          den * 2 ^ (s + 1) * (W k * q k)
            ≤ (den * W k) * (2 ^ (s + 1) * σ k + 2 ^ s * q (k - 1) + L * q (k - 1 - s)) := hstep1
          _ = (den * W k) * (2 ^ (s + 1) * σ k) + (den * W k) * (2 ^ s * q (k - 1)) +
                (den * W k) * (L * q (k - 1 - s)) := by
              rw [Nat.mul_add, Nat.mul_add]
          _ ≤ 2 ^ (s + 1) * ((den - (a + b)) * C) + 2 ^ (s + 1) * (a * C) +
                2 ^ (s + 1) * (b * C) :=
              Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hterm3
          _ = den * 2 ^ (s + 1) * C := hsum
      exact Nat.le_of_mul_le_mul_left hmul hscale_pos
    · exact hbase k hks

/-- **Exact Rational-Exponential Geometric-Decay Closure (`geometric_decay_exponential_nat`)**:
    Proves exact exponential decay `q k ≤ C * (q_base / p)^k` (cleared as `p^k * q k ≤ C * q_base^k`)
    from just two constant integer contractivity checks:
    `den * p ≤ 2 * a * q_base` and `den * L * p^(s+1) ≤ 2^(s+1) * b * q_base^(s+1)`. -/
theorem geometric_decay_exponential_nat (q σ : Nat → Nat)
    (p q_base s L a b den C : Nat)
    (hden : 0 < den) (hcontract : a + b ≤ den)
    (hbase : ∀ k, k ≤ s → p ^ k * q k ≤ C * q_base ^ k)
    (hrec : ∀ k, s + 1 ≤ k →
      2 ^ (s + 1) * q k ≤ 2 ^ (s + 1) * σ k + 2 ^ s * q (k - 1) + L * q (k - 1 - s))
    (hstep : den * p ≤ 2 * a * q_base)
    (hplunge : den * L * p ^ (s + 1) ≤ 2 ^ (s + 1) * b * q_base ^ (s + 1))
    (hstay : ∀ k, s + 1 ≤ k → den * (p ^ k * σ k) ≤ (den - (a + b)) * (C * q_base ^ k)) :
    ∀ k, p ^ k * q k ≤ C * q_base ^ k := by
  suffices hstrong : ∀ m, ∀ k, k ≤ m → p ^ k * q k ≤ C * q_base ^ k by
    intro k
    exact hstrong k k (Nat.le_refl k)
  intro m
  induction m with
  | zero =>
    intro k hk0
    exact hbase k (by omega)
  | succ n ih =>
    intro k hkn
    rcases Nat.lt_or_ge s k with hgt | hks
    · have hk_ge : s + 1 ≤ k := by omega
      have hih1 : p ^ (k - 1) * q (k - 1) ≤ C * q_base ^ (k - 1) := ih (k - 1) (by omega)
      have hih2 : p ^ (k - 1 - s) * q (k - 1 - s) ≤ C * q_base ^ (k - 1 - s) :=
        ih (k - 1 - s) (by omega)
      have hpow2 : 2 ^ (s + 1) = 2 * 2 ^ s := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hpk1 : p ^ k = p * p ^ (k - 1) := by
        calc
          p ^ k = p ^ ((k - 1) + 1) := congrArg (p ^ ·) (by omega)
          _ = p ^ (k - 1) * p := Nat.pow_succ p (k - 1)
          _ = p * p ^ (k - 1) := Nat.mul_comm _ p
      have hqk1 : q_base ^ k = q_base * q_base ^ (k - 1) := by
        calc
          q_base ^ k = q_base ^ ((k - 1) + 1) := congrArg (q_base ^ ·) (by omega)
          _ = q_base ^ (k - 1) * q_base := Nat.pow_succ q_base (k - 1)
          _ = q_base * q_base ^ (k - 1) := Nat.mul_comm _ q_base
      have hpks : p ^ k = p ^ (s + 1) * p ^ (k - 1 - s) := by
        calc
          p ^ k = p ^ ((s + 1) + (k - 1 - s)) := congrArg (p ^ ·) (by omega)
          _ = p ^ (s + 1) * p ^ (k - 1 - s) := Nat.pow_add p (s + 1) (k - 1 - s)
      have hqks : q_base ^ k = q_base ^ (s + 1) * q_base ^ (k - 1 - s) := by
        calc
          q_base ^ k = q_base ^ ((s + 1) + (k - 1 - s)) := congrArg (q_base ^ ·) (by omega)
          _ = q_base ^ (s + 1) * q_base ^ (k - 1 - s) := Nat.pow_add q_base (s + 1) (k - 1 - s)
      have hscale_pos : 0 < den * 2 ^ (s + 1) := Nat.mul_pos hden (Nat.pow_pos (by omega))
      have hmul :
          den * 2 ^ (s + 1) * (p ^ k * q k) ≤ den * 2 ^ (s + 1) * (C * q_base ^ k) := by
        have hstep1 :
            den * 2 ^ (s + 1) * (p ^ k * q k)
            ≤ (den * p ^ k) * (2 ^ (s + 1) * σ k + 2 ^ s * q (k - 1) + L * q (k - 1 - s)) := by
          calc
            den * 2 ^ (s + 1) * (p ^ k * q k)
              = (den * p ^ k) * (2 ^ (s + 1) * q k) := by
                rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (s + 1)) (p ^ k * q k),
                  ← Nat.mul_assoc, ← Nat.mul_assoc,
                  Nat.mul_assoc (den * p ^ k) (q k) (2 ^ (s + 1)), Nat.mul_comm (q k)]
            _ ≤ (den * p ^ k) * (2 ^ (s + 1) * σ k + 2 ^ s * q (k - 1) + L * q (k - 1 - s)) :=
                Nat.mul_le_mul_left _ (hrec k hk_ge)
        have hterm1 :
            (den * p ^ k) * (2 ^ (s + 1) * σ k)
            ≤ 2 ^ (s + 1) * ((den - (a + b)) * (C * q_base ^ k)) := by
          calc
            (den * p ^ k) * (2 ^ (s + 1) * σ k)
              = 2 ^ (s + 1) * (den * (p ^ k * σ k)) := by ac_rfl
            _ ≤ 2 ^ (s + 1) * ((den - (a + b)) * (C * q_base ^ k)) :=
                Nat.mul_le_mul_left _ (hstay k hk_ge)
        have hterm2 :
            (den * p ^ k) * (2 ^ s * q (k - 1)) ≤ 2 ^ (s + 1) * (a * (C * q_base ^ k)) := by
          calc
            (den * p ^ k) * (2 ^ s * q (k - 1))
              = 2 ^ s * ((den * p) * (p ^ (k - 1) * q (k - 1))) := by rw [hpk1]; ac_rfl
            _ ≤ 2 ^ s * ((2 * a * q_base) * (C * q_base ^ (k - 1))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hstep hih1)
            _ = (2 * 2 ^ s) * (a * (C * (q_base * q_base ^ (k - 1)))) := by ac_rfl
            _ = 2 ^ (s + 1) * (a * (C * q_base ^ k)) := by
                rw [← hpow2, ← hqk1]
        have hterm3 :
            (den * p ^ k) * (L * q (k - 1 - s)) ≤ 2 ^ (s + 1) * (b * (C * q_base ^ k)) := by
          calc
            (den * p ^ k) * (L * q (k - 1 - s))
              = (den * L * p ^ (s + 1)) * (p ^ (k - 1 - s) * q (k - 1 - s)) := by rw [hpks]; ac_rfl
            _ ≤ (2 ^ (s + 1) * b * q_base ^ (s + 1)) * (C * q_base ^ (k - 1 - s)) :=
                Nat.mul_le_mul hplunge hih2
            _ = 2 ^ (s + 1) * (b * (C * (q_base ^ (s + 1) * q_base ^ (k - 1 - s)))) := by ac_rfl
            _ = 2 ^ (s + 1) * (b * (C * q_base ^ k)) := by
                rw [← hqks]
        have hsum :
            2 ^ (s + 1) * ((den - (a + b)) * (C * q_base ^ k)) +
            2 ^ (s + 1) * (a * (C * q_base ^ k)) +
            2 ^ (s + 1) * (b * (C * q_base ^ k))
            = den * 2 ^ (s + 1) * (C * q_base ^ k) := by
          rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.add_mul, ← Nat.add_mul]
          have hadd : den - (a + b) + a + b = den := by omega
          rw [hadd]
          ac_rfl
        calc
          den * 2 ^ (s + 1) * (p ^ k * q k)
            ≤ (den * p ^ k) * (2 ^ (s + 1) * σ k + 2 ^ s * q (k - 1) + L * q (k - 1 - s)) := hstep1
          _ = (den * p ^ k) * (2 ^ (s + 1) * σ k) + (den * p ^ k) * (2 ^ s * q (k - 1)) +
                (den * p ^ k) * (L * q (k - 1 - s)) := by
              rw [Nat.mul_add, Nat.mul_add]
          _ ≤ 2 ^ (s + 1) * ((den - (a + b)) * (C * q_base ^ k)) +
                2 ^ (s + 1) * (a * (C * q_base ^ k)) +
                2 ^ (s + 1) * (b * (C * q_base ^ k)) :=
              Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hterm3
          _ = den * 2 ^ (s + 1) * (C * q_base ^ k) := hsum
      exact Nat.le_of_mul_le_mul_left hmul hscale_pos
    · exact hbase k hks

/-- **Raw Shell-Cardinality Geometric Decay (`shell_cardinality_geometric_decay`)**:
    Directly closes the integer shell cardinality recurrence
    `N k ≤ stay k + N (k - 1) + L * N (k - 1 - s)` from `even_shell_card_le` and
    `single_shell_plunge_card_le`, proving `W k * N k ≤ C * 2^k` for all `k`. -/
theorem shell_cardinality_geometric_decay (W N stay : Nat → Nat)
    (s L a b den C : Nat)
    (hden : 0 < den) (hcontract : a + b ≤ den)
    (hbase : ∀ k, k ≤ s → W k * N k ≤ C * 2 ^ k)
    (hrec : ∀ k, s + 1 ≤ k → N k ≤ stay k + N (k - 1) + L * N (k - 1 - s))
    (hW_step : ∀ k, s + 1 ≤ k → den * W k ≤ 2 * a * W (k - 1))
    (hW_plunge : ∀ k, s + 1 ≤ k → den * L * W k ≤ 2 ^ (s + 1) * b * W (k - 1 - s))
    (hstay : ∀ k, s + 1 ≤ k → den * (W k * stay k) ≤ (den - (a + b)) * (C * 2 ^ k)) :
    ∀ k, W k * N k ≤ C * 2 ^ k := by
  suffices hstrong : ∀ m, ∀ k, k ≤ m → W k * N k ≤ C * 2 ^ k by
    intro k
    exact hstrong k k (Nat.le_refl k)
  intro m
  induction m with
  | zero =>
    intro k hk0
    exact hbase k (by omega)
  | succ n ih =>
    intro k hkn
    rcases Nat.lt_or_ge s k with hgt | hks
    · have hk_ge : s + 1 ≤ k := by omega
      have hih1 : W (k - 1) * N (k - 1) ≤ C * 2 ^ (k - 1) := ih (k - 1) (by omega)
      have hih2 : W (k - 1 - s) * N (k - 1 - s) ≤ C * 2 ^ (k - 1 - s) := ih (k - 1 - s) (by omega)
      have h2k1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        calc
          2 ^ k = 2 ^ ((k - 1) + 1) := congrArg (2 ^ ·) (by omega)
          _ = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
          _ = 2 * 2 ^ (k - 1) := Nat.mul_comm _ 2
      have h2ks : 2 ^ k = 2 ^ (s + 1) * 2 ^ (k - 1 - s) := by
        calc
          2 ^ k = 2 ^ ((s + 1) + (k - 1 - s)) := congrArg (2 ^ ·) (by omega)
          _ = 2 ^ (s + 1) * 2 ^ (k - 1 - s) := Nat.pow_add 2 (s + 1) (k - 1 - s)
      have hmul : den * (W k * N k) ≤ den * (C * 2 ^ k) := by
        have hstep1 : den * (W k * N k) ≤ (den * W k) * (stay k + N (k - 1) + L * N (k - 1 - s)) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_left (den * W k) (hrec k hk_ge)
        have hterm1 : (den * W k) * stay k ≤ (den - (a + b)) * (C * 2 ^ k) := by
          rw [Nat.mul_assoc]
          exact hstay k hk_ge
        have hterm2 : (den * W k) * N (k - 1) ≤ a * (C * 2 ^ k) := by
          calc
            (den * W k) * N (k - 1)
              ≤ (2 * a * W (k - 1)) * N (k - 1) := Nat.mul_le_mul_right _ (hW_step k hk_ge)
            _ = (2 * a) * (W (k - 1) * N (k - 1)) := Nat.mul_assoc (2 * a) _ _
            _ ≤ (2 * a) * (C * 2 ^ (k - 1)) := Nat.mul_le_mul_left _ hih1
            _ = a * (C * (2 * 2 ^ (k - 1))) := by
                rw [Nat.mul_comm 2 a, Nat.mul_assoc a 2,
                  Nat.mul_comm 2 (C * 2 ^ (k - 1)),
                  Nat.mul_assoc C (2 ^ (k - 1)) 2, Nat.mul_comm (2 ^ (k - 1)) 2]
            _ = a * (C * 2 ^ k) := by rw [← h2k1]
        have hterm3 : (den * W k) * (L * N (k - 1 - s)) ≤ b * (C * 2 ^ k) := by
          calc
            (den * W k) * (L * N (k - 1 - s))
              = (den * L * W k) * N (k - 1 - s) := by
                rw [← Nat.mul_assoc, Nat.mul_assoc den (W k) L, Nat.mul_comm (W k) L,
                  ← Nat.mul_assoc den L (W k)]
            _ ≤ (2 ^ (s + 1) * b * W (k - 1 - s)) * N (k - 1 - s) :=
                Nat.mul_le_mul_right _ (hW_plunge k hk_ge)
            _ = (2 ^ (s + 1) * b) * (W (k - 1 - s) * N (k - 1 - s)) := Nat.mul_assoc _ _ _
            _ ≤ (2 ^ (s + 1) * b) * (C * 2 ^ (k - 1 - s)) := Nat.mul_le_mul_left _ hih2
            _ = b * (C * (2 ^ (s + 1) * 2 ^ (k - 1 - s))) := by
                rw [Nat.mul_comm (2 ^ (s + 1)) b, Nat.mul_assoc b (2 ^ (s + 1)),
                  Nat.mul_comm (2 ^ (s + 1)) (C * 2 ^ (k - 1 - s)),
                  Nat.mul_assoc C (2 ^ (k - 1 - s)) (2 ^ (s + 1)),
                  Nat.mul_comm (2 ^ (k - 1 - s)) (2 ^ (s + 1))]
            _ = b * (C * 2 ^ k) := by rw [← h2ks]
        have hsum :
            (den - (a + b)) * (C * 2 ^ k) + a * (C * 2 ^ k) + b * (C * 2 ^ k)
            = den * (C * 2 ^ k) := by
          rw [← Nat.add_mul, ← Nat.add_mul]
          have hadd : den - (a + b) + a + b = den := by omega
          rw [hadd]
        calc
          den * (W k * N k)
            ≤ (den * W k) * (stay k + N (k - 1) + L * N (k - 1 - s)) := hstep1
          _ = (den * W k) * stay k + (den * W k) * N (k - 1) +
                (den * W k) * (L * N (k - 1 - s)) := by
              rw [Nat.mul_add, Nat.mul_add]
          _ ≤ (den - (a + b)) * (C * 2 ^ k) + a * (C * 2 ^ k) + b * (C * 2 ^ k) :=
              Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hterm3
          _ = den * (C * 2 ^ k) := hsum
      exact Nat.le_of_mul_le_mul_left hmul hden
    · exact hbase k hks


/-! ## Section 4: Block 4 — Theorem 1.4 (`3n + D` Sharpness & Prime Coprimality) -/

/-- Helper: if `oddCount w = 0`, then `carrySum w = 0`. -/
theorem carrySum_eq_zero_of_oddCount_zero (w : List Bool) (h : oddCount w = 0) :
    carrySum w = 0 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [oddCount, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      simp [carrySum, ih h]
    | true =>
      simp [oddCount] at h

/-- Helper: `3 ^ n % 2 = 1` for all `n`. -/
private theorem three_pow_mod_two (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Helper: `2 ^ n % 3 ≠ 0` for all `n`. -/
private theorem two_pow_mod_three_ne_zero (n : Nat) : 2 ^ n % 3 ≠ 0 := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Helper: `3 ^ (k + 1) % 3 = 0` for all `k`. -/
private theorem three_pow_succ_mod_three (k : Nat) : 3 ^ (k + 1) % 3 = 0 := by
  rw [Nat.pow_succ]
  omega

/-- **Unconditional 3-Adic Non-Vanishing of `carrySum`**:
    For EVERY parity word `w` with `oddCount w ≥ 1`, `3 ∤ carrySum w`. -/
theorem carrySum_not_div_three (w : List Bool) (hodd : 1 ≤ oddCount w) :
    carrySum w % 3 ≠ 0 := by
  induction w with
  | nil =>
    simp [oddCount] at hodd
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [oddCount, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hodd
      have hih := ih hodd
      simp only [carrySum]
      omega
    | true =>
      simp only [carrySum]
      rcases Nat.eq_zero_or_pos (oddCount bs) with h0 | hpos
      · have hc0 := carrySum_eq_zero_of_oddCount_zero bs h0
        rw [h0, hc0]
        decide
      · have hih := ih hpos
        have h3pow : 3 ^ oddCount bs % 3 = 0 := by
          have heq : oddCount bs = (oddCount bs - 1) + 1 := by omega
          rw [heq]
          exact three_pow_succ_mod_three (oddCount bs - 1)
        omega

/-- For EVERY parity word `w` with `oddCount w ≥ 1`, `carrySum w > 0`. -/
theorem carrySum_pos_of_oddCount_pos (w : List Bool) (hodd : 1 ≤ oddCount w) :
    0 < carrySum w := by
  have hmod := carrySum_not_div_three w hodd
  omega

/-- Single-step rotation law for `carrySum` under `T_d D` with `D = 2^N - 3^r`. -/
private theorem carrySum_step_D (b : Bool) (bs : List Bool)
    (hD : 3 ^ oddCount (b :: bs) < 2 ^ (b :: bs).length) :
    (carrySum (b :: bs) % 2 == 1) = b ∧
    T_d (2 ^ (b :: bs).length - 3 ^ oddCount (b :: bs)) (carrySum (b :: bs)) =
      carrySum (bs ++ [b]) := by
  cases b with
  | false =>
    simp only [carrySum, carrySum_snoc_false]
    have heven : (2 * carrySum bs) % 2 = 0 := by omega
    refine ⟨by simp [heven], ?_⟩
    unfold T_d
    simp only [heven, ↓reduceIte]
    omega
  | true =>
    simp only [carrySum, carrySum_snoc_true, oddCount, List.length_cons, ↓reduceIte] at hD ⊢
    have h3odd : 3 ^ oddCount bs % 2 = 1 := three_pow_mod_two (oddCount bs)
    have hxodd : (3 ^ oddCount bs + 2 * carrySum bs) % 2 = 1 := by omega
    refine ⟨by simp [hxodd], ?_⟩
    unfold T_d
    have hne : ¬ ((3 ^ oddCount bs + 2 * carrySum bs) % 2 = 0) := by omega
    simp only [hne, ↓reduceIte]
    have h3r : 3 ^ (1 + oddCount bs) = 3 * 3 ^ oddCount bs := by
      rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
    have h2N : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [h3r, h2N] at hD ⊢
    omega

/-- Prefix rotation law along `u ++ v` under `T_d D` with `D = 2^(|u++v|) - 3^(oddCount (u++v))`. -/
private theorem carrySum_prefix_orbit_D (u v : List Bool)
    (hD : 3 ^ oddCount (u ++ v) < 2 ^ (u ++ v).length) :
    let D := 2 ^ (u ++ v).length - 3 ^ oddCount (u ++ v)
    parityWord D (carrySum (u ++ v)) u.length = u ∧
    T_d_iter D u.length (carrySum (u ++ v)) = carrySum (v ++ u) := by
  induction u generalizing v with
  | nil =>
    simp [parityWord, T_d_iter]
  | cons b u' ih =>
    intro D
    have hD_cons : 3 ^ oddCount (b :: (u' ++ v)) < 2 ^ (b :: (u' ++ v)).length := by
      simpa [List.cons_append] using hD
    have hstep := carrySum_step_D b (u' ++ v) hD_cons
    have hD_eq :
        2 ^ (b :: (u' ++ v)).length - 3 ^ oddCount (b :: (u' ++ v)) = D := rfl
    have hlen_rot : (u' ++ (v ++ [b])).length = (b :: (u' ++ v)).length := by
      simp [List.length_append]
      omega
    have hodd_rot : oddCount (u' ++ (v ++ [b])) = oddCount (b :: (u' ++ v)) := by
      simp [oddCount_append, oddCount]
      omega
    have hD_rot : 2 ^ (u' ++ (v ++ [b])).length - 3 ^ oddCount (u' ++ (v ++ [b])) = D := by
      rw [hlen_rot, hodd_rot, hD_eq]
    have hD' : 3 ^ oddCount (u' ++ (v ++ [b])) < 2 ^ (u' ++ (v ++ [b])).length := by
      rw [hlen_rot, hodd_rot]
      exact hD_cons
    obtain ⟨hword_ih, hiter_ih⟩ := ih (v ++ [b]) hD'
    have hT : T_d D (carrySum ((b :: u') ++ v)) = carrySum (u' ++ (v ++ [b])) := by
      rw [List.cons_append, ← hD_eq, hstep.2, List.append_assoc]
    have hbit : (carrySum ((b :: u') ++ v) % 2 == 1) = b := by
      simpa [List.cons_append] using hstep.1
    rw [hD_rot] at hword_ih hiter_ih
    constructor
    · simp only [List.length_cons, parityWord, hbit, hT, hword_ih]
    · rw [List.length_cons, T_d_iter_succ_left, hT, hiter_ih, List.append_assoc]
      rfl

/-- **Theorem 1.4 (`three_n_plus_D_exact_cycle`)**:
    For ANY parity word `w` with `3^(oddCount w) < 2^w.length`, setting
    `D = 2^w.length - 3^(oddCount w)` and `x_0 = carrySum w`, the orbit of `x_0` under `T_d D`
    has exact length-`w.length` parity word `w` and closes as an exact cycle `T_d_iter D w.length x_0 = x_0`. -/
theorem three_n_plus_D_exact_cycle (w : List Bool)
    (hD : 3 ^ oddCount w < 2 ^ w.length) :
    let D := 2 ^ w.length - 3 ^ oddCount w
    parityWord D (carrySum w) w.length = w ∧
    T_d_iter D w.length (carrySum w) = carrySum w := by
  have h := carrySum_prefix_orbit_D w [] (by simpa using hD)
  simpa using h

/-- **Bundled Theorem 1.4 (`three_n_plus_D_sharpness`)**:
    Every word `w` with `1 ≤ w.length`, `1 ≤ oddCount w`, and `3^(oddCount w) < 2^w.length`
    realizes an exact positive cycle of `T_d D` with `D` odd, `3 ∤ D`, `0 < carrySum w`,
    `3 ∤ carrySum w`, exact parity word `w`, and exact return `T_d_iter D w.length (carrySum w) = carrySum w`. -/
theorem three_n_plus_D_sharpness (w : List Bool)
    (hlen : 1 ≤ w.length) (hodd : 1 ≤ oddCount w)
    (hD : 3 ^ oddCount w < 2 ^ w.length) :
    let D := 2 ^ w.length - 3 ^ oddCount w
    0 < D ∧ D % 2 = 1 ∧ D % 3 ≠ 0 ∧
    0 < carrySum w ∧ carrySum w % 3 ≠ 0 ∧
    parityWord D (carrySum w) w.length = w ∧
    T_d_iter D w.length (carrySum w) = carrySum w := by
  intro D
  have hD_pos : 0 < D := by omega
  have h2even : 2 ^ w.length % 2 = 0 := by
    have heq : w.length = (w.length - 1) + 1 := by omega
    rw [heq, Nat.pow_succ]
    omega
  have h3odd : 3 ^ oddCount w % 2 = 1 := three_pow_mod_two (oddCount w)
  have hD_odd : D % 2 = 1 := by omega
  have h2not3 : 2 ^ w.length % 3 ≠ 0 := two_pow_mod_three_ne_zero w.length
  have h3div3 : 3 ^ oddCount w % 3 = 0 := by
    have heq : oddCount w = (oddCount w - 1) + 1 := by omega
    rw [heq]
    exact three_pow_succ_mod_three (oddCount w - 1)
  have hD_not3 : D % 3 ≠ 0 := by omega
  obtain ⟨hword, hcyc⟩ := three_n_plus_D_exact_cycle w hD
  exact ⟨hD_pos, hD_odd, hD_not3,
    carrySum_pos_of_oddCount_pos w hodd, carrySum_not_div_three w hodd, hword, hcyc⟩

/-- Pure-`Init` primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ q, q ∣ p → q = 1 ∨ q = p

/-- Decidable-range sufficient condition for `IsPrime p` (pure kernel reduction, zero axioms). -/
theorem isPrime_of_range_check (p : Nat) (hp : 2 ≤ p)
    (hcheck : (List.range p).all (fun q => decide (q < 2) || decide (p % q ≠ 0)) = true) :
    IsPrime p := by
  refine ⟨hp, ?_⟩
  intro q hqp
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · obtain ⟨k, hk⟩ := hqp
      simp at hk
      omega
    · exact hpos
  have hq_le : q ≤ p := Nat.le_of_dvd (by omega) hqp
  rcases Nat.lt_or_eq_of_le hq_le with hq_lt | hq_eq
  · by_cases hq2 : q < 2
    · left; omega
    · exfalso
      have hmem : q ∈ List.range p := List.mem_range.2 hq_lt
      have hall := List.all_eq_true.1 hcheck q hmem
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
      have hmod0 : p % q = 0 := Nat.mod_eq_zero_of_dvd hqp
      rcases hall with hlt2 | hne0
      · exact hq2 hlt2
      · exact hne0 hmod0
  · exact Or.inr hq_eq

/-- If `D` is prime and `¬ (D ∣ x)`, then `Nat.gcd x D = 1`. -/
theorem prime_coprime_of_not_dvd (D x : Nat) (hp : IsPrime D) (hndvd : ¬ (D ∣ x)) :
    Nat.gcd x D = 1 := by
  have hdvdD : Nat.gcd x D ∣ D := Nat.gcd_dvd_right x D
  have hdvdx : Nat.gcd x D ∣ x := Nat.gcd_dvd_left x D
  rcases hp.2 (Nat.gcd x D) hdvdD with h1 | hD
  · exact h1
  · rw [hD] at hdvdx
    exact False.elim (hndvd hdvdx)

/-- **Theorem 1.4(i) Reverse Uniqueness (`three_n_plus_D_cycle_unique`)**:
    Any integer `x₀` closing an `N`-step cycle under `T_D` (where `N ≥ 1`,
    `w := parityWord D x₀ N`, `3^(oddCount w) < 2^N`, and `D = 2^N - 3^(oddCount w)`)
    must satisfy `x₀ = carrySum w`. -/
theorem three_n_plus_D_cycle_unique (D N x₀ : Nat) (hN : 1 ≤ N)
    (hD_eq : D = 2 ^ N - 3 ^ oddCount (parityWord D x₀ N))
    (hD_lt : 3 ^ oddCount (parityWord D x₀ N) < 2 ^ N)
    (hcyc : T_d_iter D N x₀ = x₀) :
    x₀ = carrySum (parityWord D x₀ N) := by
  have hDodd : D % 2 = 1 := by
    have h2 : 2 ^ N % 2 = 0 := by
      have : N = (N - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have h3 : 3 ^ oddCount (parityWord D x₀ N) % 2 = 1 := by
      induction oddCount (parityWord D x₀ N) with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ]; omega
    rw [hD_eq]; omega
  have hDpos : 0 < D := by omega
  have hfund := affine_orbit_exact D hDodd x₀ N
  rw [hcyc] at hfund
  have hsum : D + 3 ^ oddCount (parityWord D x₀ N) = 2 ^ N := by omega
  have hsplit : 2 ^ N * x₀ = D * x₀ + 3 ^ oddCount (parityWord D x₀ N) * x₀ := by
    rw [← hsum, Nat.add_mul]
  have hmul : D * x₀ = D * carrySum (parityWord D x₀ N) := by omega
  exact Nat.eq_of_mul_eq_mul_left hDpos hmul

/-- **Theorem 1.4 Prime Coprimality (`three_n_plus_D_prime_coprime`)**:
    When `D = 2^w.length - 3^(oddCount w)` is prime and `¬ (D ∣ carrySum w)`,
    the constructed cycle seed satisfies `Nat.gcd (carrySum w) D = 1` (primitive `3n + D` cycle). -/
theorem three_n_plus_D_prime_coprime (w : List Bool)
    (hD : 3 ^ oddCount w < 2 ^ w.length)
    (hprime : IsPrime (2 ^ w.length - 3 ^ oddCount w))
    (hndvd : ¬ ((2 ^ w.length - 3 ^ oddCount w) ∣ carrySum w)) :
    Nat.gcd (carrySum w) (2 ^ w.length - 3 ^ oddCount w) = 1 ∧
    parityWord (2 ^ w.length - 3 ^ oddCount w) (carrySum w) w.length = w ∧
    T_d_iter (2 ^ w.length - 3 ^ oddCount w) w.length (carrySum w) = carrySum w := by
  obtain ⟨hword, hcyc⟩ := three_n_plus_D_exact_cycle w hD
  exact ⟨prime_coprime_of_not_dvd _ (carrySum w) hprime hndvd, hword, hcyc⟩

private theorem dvd_of_dvd_three_mul {D x : Nat} (hD3 : D % 3 ≠ 0) (hd : D ∣ 3 * x) :
    D ∣ x := by
  rcases hd with ⟨m, hm⟩
  have hm3 : m % 3 = 0 := by
    have h1 : (D * m) % 3 = 0 := by omega
    rw [Nat.mul_mod] at h1
    have hD_cases : D % 3 = 1 ∨ D % 3 = 2 := by omega
    have hm_cases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hD_cases with hD1 | hD2 <;> rcases hm_cases with hm0 | hm1 | hm2
    · exact hm0
    · rw [hD1, hm1] at h1; omega
    · rw [hD1, hm2] at h1; omega
    · exact hm0
    · rw [hD2, hm1] at h1; omega
    · rw [hD2, hm2] at h1; omega
  refine ⟨m / 3, ?_⟩
  have hm_eq : 3 * (m / 3) = m := by omega
  have h2 : 3 * x = 3 * (D * (m / 3)) := by
    calc 3 * x = D * m := hm
      _ = D * (3 * (m / 3)) := by rw [hm_eq]
      _ = 3 * (D * (m / 3)) := by ac_rfl
  omega

/-- **Theorem 1.4(ii) Full-Orbit Prime Coprimality (`three_n_plus_D_cycle_coprime`)**:
    When `D = 2^w.length - 3^(oddCount w)` is prime and `¬ (D ∣ carrySum w)`,
    EVERY element `T_d_iter D t (carrySum w)` (`∀ t : Nat`) along the constructed
    `3n + D` cycle satisfies `Nat.gcd (T_d_iter D t (carrySum w)) D = 1`. -/
theorem three_n_plus_D_cycle_coprime (w : List Bool)
    (hD : 3 ^ oddCount w < 2 ^ w.length)
    (hprime : IsPrime (2 ^ w.length - 3 ^ oddCount w))
    (hndvd : ¬ ((2 ^ w.length - 3 ^ oddCount w) ∣ carrySum w)) :
    ∀ t : Nat, Nat.gcd (T_d_iter (2 ^ w.length - 3 ^ oddCount w) t (carrySum w))
      (2 ^ w.length - 3 ^ oddCount w) = 1 := by
  let D : Nat := 2 ^ w.length - 3 ^ oddCount w
  have hD_def : D = 2 ^ w.length - 3 ^ oddCount w := rfl
  have hNpos : 1 ≤ w.length := by
    by_cases h0 : w.length = 0
    · exfalso
      have h1 : 1 ≤ 3 ^ oddCount w := by
        induction oddCount w with
        | zero => decide
        | succ k ih => rw [Nat.pow_succ]; omega
      rw [h0] at hD
      simp at hD
      omega
    · omega
  have hoddpos : 1 ≤ oddCount w := by
    by_cases h0 : oddCount w = 0
    · exfalso
      apply hndvd
      rw [carrySum_eq_zero_of_oddCount_zero w h0]
      exact Nat.dvd_zero _
    · omega
  have hDodd : D % 2 = 1 := by
    have h2 : 2 ^ w.length % 2 = 0 := by
      have : w.length = (w.length - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have h3 : 3 ^ oddCount w % 2 = 1 := by
      induction oddCount w with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ]; omega
    rw [hD_def]; omega
  have hD3 : D % 3 ≠ 0 := by
    have h3 : 3 ^ oddCount w % 3 = 0 := by
      have : oddCount w = (oddCount w - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have h2 : 2 ^ w.length % 3 ≠ 0 := by
      induction w.length with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; omega
    rw [hD_def]; omega
  have hnotdvd : ∀ t : Nat, ¬ (D ∣ T_d_iter D t (carrySum w)) := by
    intro t
    induction t with
    | zero => exact hndvd
    | succ k ih =>
      intro hdvd
      let x : Nat := T_d_iter D k (carrySum w)
      have hstep : D ∣ T_d D x := hdvd
      by_cases hx : x % 2 = 0
      · have h2x : 2 * T_d D x = x := two_mul_T_d_even D x hx
        apply ih
        change D ∣ x
        rw [← h2x]
        exact Nat.dvd_trans hstep (Nat.dvd_mul_left _ 2)
      · have hx1 : x % 2 = 1 := by omega
        have h2x : 2 * T_d D x = 3 * x + D := two_mul_T_d_odd D x hDodd hx1
        have h3xD : D ∣ 3 * x + D := by
          rw [← h2x]
          exact Nat.dvd_trans hstep (Nat.dvd_mul_left _ 2)
        have h3x : D ∣ 3 * x := by
          rcases h3xD with ⟨q, hq⟩
          refine ⟨q - 1, ?_⟩
          have hqpos : 1 ≤ q := by
            by_cases hq0 : q = 0
            · subst hq0; have hge2 : 2 ≤ D := hprime.1; omega
            · omega
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          omega
        exact ih (dvd_of_dvd_three_mul hD3 h3x)
  intro t
  exact prime_coprime_of_not_dvd D (T_d_iter D t (carrySum w)) hprime (hnotdvd t)


/-! ## Section 5: Concrete Non-Vacuous Witnesses (All Blocks) -/

/-- Witness 0a (Core `affine_orbit_exact` & `not_div_three_after_odd`):
    Concrete trajectory `d = 1, x = 27, t = 5` and 3-adic exit from `x = 3`. -/
theorem witness_core_affine_and_3adic :
    2 ^ 5 * T_d_iter 1 5 27 =
      3 ^ (oddCount (parityWord 1 27 5)) * 27 + 1 * carrySum (parityWord 1 27 5) ∧
    (T_d 1 3) % 3 ≠ 0 := by
  exact ⟨affine_orbit_exact 1 (by decide) 27 5,
    not_div_three_after_odd 1 3 (by decide) (by decide) (by decide)⟩

/-- Witness 1 (Block 1 — Lemma 2.3(i) `slope_cone_stopping_time` & `min_element_slope_cone`):
    `d = 1, L = 4, Y_low = 10, B = 20, y = 15` (`15 → 23 → 35 → 53 → 80`). -/
theorem witness_block1_slope_cone :
    InSlopeCone 1 4 10 20 (parityWord 1 15 4) ∧
    InSlopeCone 1 4 10 10 (parityWord 1 15 4) := by
  have hmin : ∀ t, 1 ≤ t → t ≤ 4 → 15 ≤ T_d_iter 1 t 15 := by
    intro t ht1 ht4
    have hcases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have hstay : ∀ t, 1 ≤ t → t ≤ 4 → 10 ≤ T_d_iter 1 t 15 := fun t h1 h4 =>
    Nat.le_trans (by decide) (hmin t h1 h4)
  exact ⟨slope_cone_stopping_time 1 4 10 20 15 (by decide) (by decide) (by decide)
      (by decide) (by decide) hstay,
    min_element_slope_cone 1 4 10 15 (by decide) (by decide) (by decide) (by decide) hmin⟩

/-- Witness 2a (Block 2 — `even_step_drops_one_shell`, `minimal_plunge_lands_in_single_shell`,
    and `unbounded_iter_injective`):
    `d = 1, A_1 = 10, k = 4, s = 1, y = 45` (`45 → 68 → 34 ∈ I_2 = [20, 40)`). -/
theorem witness_block2_plunge_and_unbounded :
    InShell 10 2 (T_d 1 42) ∧
    (T_d_iter 1 1 45 % 2 = 0 ∧ InShell 10 2 (T_d_iter 1 2 45)) ∧
    (∀ t₁ t₂, iterFn (fun n => n + 1) t₁ 0 = iterFn (fun n => n + 1) t₂ 0 → t₁ = t₂) := by
  have heven : InShell 10 2 (T_d 1 42) :=
    even_step_drops_one_shell 1 10 3 42 (by decide) (by decide) ⟨by decide, by decide⟩
  have hplunge : T_d_iter 1 1 45 % 2 = 0 ∧ InShell 10 2 (T_d_iter 1 2 45) := by
    have hmin : ∀ j, j < 2 → 2 ^ (4 - 1 - 1) * 10 ≤ T_d_iter 1 j 45 := by
      intro j hj
      have hc : j = 0 ∨ j = 1 := by omega
      rcases hc with rfl | rfl <;> decide
    exact minimal_plunge_lands_in_single_shell 1 10 4 1 45 2
      (by decide) (by decide) (by decide) (by decide) (by decide) hmin (by decide)
  have hunb : ∀ M, ∃ t, iterFn (fun n => n + 1) t 0 > M := by
    have hval : ∀ t, iterFn (fun n => n + 1) t 0 = t := by
      intro t
      induction t with
      | zero => rfl
      | succ k ih => simp [iterFn, ih]
    intro M
    exact ⟨M + 1, by rw [hval]; omega⟩
  exact ⟨heven, hplunge, unbounded_iter_injective (fun n => n + 1) 0 hunb⟩

/-- Witness 4a (Block 4 — Theorem 1.4 `(N, r) = (5, 3), D = 5, x_0 = 19`):
    Exact primitive 5-cycle `19 → 31 → 49 → 76 → 38 → 19` under `3n + 5`. -/
theorem witness_thm14_N5_r3_D5 :
    let w := [true, true, true, false, false]
    let D := 2 ^ w.length - 3 ^ oddCount w
    D = 5 ∧ carrySum w = 19 ∧ IsPrime D ∧
    Nat.gcd (carrySum w) D = 1 ∧
    parityWord D (carrySum w) w.length = w ∧
    T_d_iter D w.length (carrySum w) = carrySum w := by
  let w := [true, true, true, false, false]
  have hD_val : 2 ^ w.length - 3 ^ oddCount w = 5 := by decide
  have hC_val : carrySum w = 19 := by decide
  have hprime5 : IsPrime 5 := isPrime_of_range_check 5 (by decide) (by decide)
  have hprimeD : IsPrime (2 ^ w.length - 3 ^ oddCount w) := by rwa [hD_val]
  have hndvd : ¬ ((2 ^ w.length - 3 ^ oddCount w) ∣ carrySum w) := by
    rw [hD_val, hC_val]
    intro ⟨k, hk⟩
    omega
  obtain ⟨hgcd, hword, hcyc⟩ :=
    three_n_plus_D_prime_coprime w (by decide) hprimeD hndvd
  exact ⟨hD_val, hC_val, hprimeD, hgcd, hword, hcyc⟩

/-- Witness 4b (Block 4 — Theorem 1.4 `(N, r) = (7, 4), D = 47, x_0 = 65`):
    Exact primitive 7-cycle `65 → 121 → 205 → 331 → 520 → 260 → 130 → 65` under `3n + 47`. -/
theorem witness_thm14_N7_r4_D47 :
    let w := [true, true, true, true, false, false, false]
    let D := 2 ^ w.length - 3 ^ oddCount w
    D = 47 ∧ carrySum w = 65 ∧ IsPrime D ∧
    Nat.gcd (carrySum w) D = 1 ∧
    parityWord D (carrySum w) w.length = w ∧
    T_d_iter D w.length (carrySum w) = carrySum w := by
  let w := [true, true, true, true, false, false, false]
  have hD_val : 2 ^ w.length - 3 ^ oddCount w = 47 := by decide
  have hC_val : carrySum w = 65 := by decide
  have hprime47 : IsPrime 47 := isPrime_of_range_check 47 (by decide) (by decide)
  have hprimeD : IsPrime (2 ^ w.length - 3 ^ oddCount w) := by rwa [hD_val]
  have hndvd : ¬ ((2 ^ w.length - 3 ^ oddCount w) ∣ carrySum w) := by
    rw [hD_val, hC_val]
    intro ⟨k, hk⟩
    omega
  obtain ⟨hgcd, hword, hcyc⟩ :=
    three_n_plus_D_prime_coprime w (by decide) hprimeD hndvd
  exact ⟨hD_val, hC_val, hprimeD, hgcd, hword, hcyc⟩

/-- Witness 2b & 3a (Block 2 `cycle_union_bijective` + Block 3 `even_shell_card_le`,
    `single_shell_plunge_card_le`, and `parity_word_mod_pow2_injective`):
    Realized concretely on the `3n + 47` 7-cycle `{65, 121, 205, 331, 520, 260, 130}`
    with base scale `A_1 = 65` (`I_1 = [65,130)`, `I_2 = [130,260)`, `I_3 = [260,520)`, `I_4 = [520,1040)`). -/
theorem witness_block3_plunge_bijection_on_D47_cycle :
    ([260] : List Nat).length ≤ ([130, 205] : List Nat).length ∧
    ([331] : List Nat).length ≤ 0 + 3 * ([130, 205] : List Nat).length ∧
    27 % 2 ^ 4 = 43 % 2 ^ 4 := by
  let cyc : List Nat := [65, 121, 205, 331, 520, 260, 130]
  let U : Nat → Prop := fun x => x ∈ cyc
  have hclosed : ∀ x, U x → U (T_d 47 x) := by
    intro x hx
    simp only [U, cyc, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hper : ∀ x, U x → ∃ N, 1 ≤ N ∧ T_d_iter 47 N x = x := by
    intro x hx
    refine ⟨7, by decide, ?_⟩
    simp only [U, cyc, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hinjU := (cycle_union_bijective 47 U hclosed hper).2.1
  have heven_card : ([260] : List Nat).length ≤ ([130, 205] : List Nat).length := by
    refine even_shell_card_le 47 65 3 (by decide) [260] [130, 205]
      (by decide) ?_ ?_ ?_
    · intro x hx y hy hT
      have hxU : U x := by simp only [List.mem_singleton] at hx; subst hx; decide
      have hyU : U y := by simp only [List.mem_singleton] at hy; subst hy; decide
      exact hinjU x y hxU hyU hT
    · intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨by decide, ⟨by decide, by decide⟩⟩
    · intro x hx _
      simp only [List.mem_singleton] at hx; subst hx
      decide
  have hplunge_card : ([331] : List Nat).length ≤ 0 + 3 * ([130, 205] : List Nat).length := by
    refine single_shell_plunge_card_le 47 65 3 0 3 0
      (by decide) (by decide) (by decide) (by decide) U hclosed hinjU
      [331] [130, 205] (by decide) ?_ ?_ (by decide) ?_
    · intro y hy; simp only [List.mem_singleton] at hy; subst hy; decide
    · intro y hy; simp only [List.mem_singleton] at hy; subst hy; decide
    · intro y hy t ht1 ht3 hshell
      simp only [List.mem_singleton] at hy; subst hy
      have hc : t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases hc with rfl | rfl | rfl
      · exfalso; exact Nat.not_lt.2 (by decide : 2 ^ 2 * 65 ≤ T_d_iter 47 1 331) hshell.2
      · exfalso; exact Nat.not_lt.2 (by decide : 2 ^ 2 * 65 ≤ T_d_iter 47 2 331) hshell.2
      · decide
  have h2adic : 27 % 2 ^ 4 = 43 % 2 ^ 4 :=
    parity_word_mod_pow2_injective 1 (by decide) 4 27 43 (by decide)
  exact ⟨heven_card, hplunge_card, h2adic⟩

/-- Concrete nontrivial density sequence witnessing `geometric_decay_exponential_nat`
    with contractivity `52/100 + 13/100 = 65/100 < 1`, lag `s = 8`, horizon `L = 32`,
    and exact exponential decay rate `(25 / 26)^k`. -/
def witnessStay (k : Nat) : Nat :=
  (35 * 25 ^ k) / 26 ^ k

/-- Structurally recursive history `[q(k), q(k-1), ..., q(0)]` for `witnessDensity`
    so kernel reduction (`decide`) evaluates instantly without `WellFounded.fix`. -/
def witnessHist : Nat → List Nat
  | 0 => [100]
  | n + 1 =>
    let prev := witnessHist n
    let next :=
      if n + 1 ≤ 8 then
        (100 * 25 ^ (n + 1)) / 26 ^ (n + 1)
      else
        witnessStay (n + 1) + (2 ^ 8 * prev.getD 0 0 + 32 * prev.getD 8 0) / 2 ^ 9
    next :: prev

def witnessDensity (k : Nat) : Nat :=
  (witnessHist k).getD 0 0

private theorem witnessHist_getD_add (m j : Nat) :
    (witnessHist (m + j)).getD j 0 = witnessDensity m := by
  induction j with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ]
    change (witnessHist (m + r)).getD r 0 = witnessDensity m
    exact ih

private theorem witnessDensity_succ_gt8 (n : Nat) (h : ¬ (n + 1 ≤ 8)) :
    witnessDensity (n + 1) =
      witnessStay (n + 1) +
        (2 ^ 8 * (witnessHist n).getD 0 0 + 32 * (witnessHist n).getD 8 0) / 2 ^ 9 := by
  change (if n + 1 ≤ 8 then (100 * 25 ^ (n + 1)) / 26 ^ (n + 1)
    else witnessStay (n + 1) +
      (2 ^ 8 * (witnessHist n).getD 0 0 + 32 * (witnessHist n).getD 8 0) / 2 ^ 9) = _
  simp [h]

/-- Witness 3b (Block 3 — `geometric_decay_exponential_nat`):
    Concrete positive sequence (`witnessDensity 0 = 100`, `witnessDensity 9 > 0`) obeying
    the exact Paper 2 recurrence with `a = 52, b = 13, den = 100, s = 8, L = 32, p = 26, q = 25`
    closes with `∀ k, 26^k * witnessDensity k ≤ 100 * 25^k`. -/
theorem witness_block3_geometric_decay :
    witnessDensity 0 = 100 ∧
    0 < witnessDensity 9 ∧
    ∀ k, 26 ^ k * witnessDensity k ≤ 100 * 25 ^ k := by
  have h0 : witnessDensity 0 = 100 := by decide
  have h9 : 0 < witnessDensity 9 := by decide
  have hdecay : ∀ k, 26 ^ k * witnessDensity k ≤ 100 * 25 ^ k := by
    refine geometric_decay_exponential_nat witnessDensity witnessStay
      26 25 8 32 52 13 100 100 (by decide) (by decide) ?_ ?_ (by decide) (by decide) ?_
    · intro k hk
      cases k with
      | zero => decide
      | succ n =>
        have hdef : witnessDensity (n + 1) = (100 * 25 ^ (n + 1)) / 26 ^ (n + 1) := by
          simp [witnessDensity, witnessHist, hk]
        rw [hdef]
        exact Nat.mul_div_le (100 * 25 ^ (n + 1)) (26 ^ (n + 1))
    · intro k hk
      cases k with
      | zero => omega
      | succ n =>
        have hnot : ¬ (n + 1 ≤ 8) := by omega
        have hprev0 : (witnessHist n).getD 0 0 = witnessDensity n := rfl
        have hprev8 : (witnessHist n).getD 8 0 = witnessDensity (n - 8) := by
          have heq : n = (n - 8) + 8 := by omega
          calc
            (witnessHist n).getD 8 0 = (witnessHist ((n - 8) + 8)).getD 8 0 :=
              congrArg (fun m => (witnessHist m).getD 8 0) heq
            _ = witnessDensity (n - 8) := witnessHist_getD_add (n - 8) 8
        have hdef : witnessDensity (n + 1) =
            witnessStay (n + 1) +
              (2 ^ 8 * witnessDensity n + 32 * witnessDensity (n - 8)) / 2 ^ 9 := by
          rw [witnessDensity_succ_gt8 n hnot, hprev0, hprev8]
        rw [hdef, Nat.mul_add]
        have hdiv := Nat.mul_div_le
          (2 ^ 8 * witnessDensity n + 32 * witnessDensity (n - 8)) (2 ^ 9)
        have hsub1 : n + 1 - 1 = n := by omega
        rw [hsub1]
        omega
    · intro k _
      unfold witnessStay
      have hdiv := Nat.mul_div_le (35 * 25 ^ k) (26 ^ k)
      have hmul := Nat.mul_le_mul_left 100 hdiv
      calc
        100 * (26 ^ k * ((35 * 25 ^ k) / 26 ^ k))
          ≤ 100 * (35 * 25 ^ k) := hmul
        _ = (100 - (52 + 13)) * (100 * 25 ^ k) := by
            have h1 : 100 - (52 + 13) = 35 := by decide
            rw [h1, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 100 35]
  exact ⟨h0, h9, hdecay⟩

/-- Strictly growing integer decay weight `W(0) = 25, W(k+1) = floor(26 * W(k) / 25)`
    witnessing `geometric_decay_closure_nat` and `shell_cardinality_geometric_decay`. -/
def witnessWeight : Nat → Nat
  | 0 => 25
  | k + 1 => (26 * witnessWeight k) / 25

private theorem witnessWeight_step (k : Nat) :
    25 * witnessWeight (k + 1) ≤ 26 * witnessWeight k :=
  Nat.mul_div_le (26 * witnessWeight k) 25

private theorem witnessWeight_step_iter (m j : Nat) :
    25 ^ j * witnessWeight (m + j) ≤ 26 ^ j * witnessWeight m := by
  induction j with
  | zero => simp
  | succ r ih =>
    have h1 := witnessWeight_step (m + r)
    calc
      25 ^ (r + 1) * witnessWeight (m + (r + 1))
        = 25 ^ r * (25 * witnessWeight (m + r + 1)) := by
          rw [Nat.pow_succ, Nat.add_succ]
          ac_rfl
      _ ≤ 25 ^ r * (26 * witnessWeight (m + r)) := Nat.mul_le_mul_left _ h1
      _ = 26 * (25 ^ r * witnessWeight (m + r)) := by ac_rfl
      _ ≤ 26 * (26 ^ r * witnessWeight m) := Nat.mul_le_mul_left 26 ih
      _ = 26 ^ (r + 1) * witnessWeight m := by
          rw [Nat.pow_succ]
          ac_rfl

/-- Witness 3c (Block 3 — `geometric_decay_closure_nat`, `shell_cardinality_geometric_decay`,
    `parity_word_fiber_card_le`, and `cycle_not_div_three`):
    Instantiates the arbitrary-weight closure theorems with strictly growing `witnessWeight`,
    sharp CRT fiber equality `|[11, 27, 43]| = 3 ≤ (50 - 10) / 16 + 1`, and 3-adic cycle avoidance. -/
theorem witness_block3_general_weight_and_crt :
    witnessWeight 0 = 25 ∧
    witnessWeight 9 = 34 ∧
    (∀ k, witnessWeight k * (350 / witnessWeight k) ≤ 1000) ∧
    (∀ k, witnessWeight k * ((35 * 2 ^ k) / witnessWeight k) ≤ 100 * 2 ^ k) ∧
    ([11, 27, 43] : List Nat).length ≤ (50 - 10) / 2 ^ 4 + 1 ∧
    (∀ t, (T_d_iter 5 t 19) % 3 ≠ 0) := by
  have hW_step : ∀ k, 9 ≤ k → 100 * witnessWeight k ≤ 2 * 52 * witnessWeight (k - 1) := by
    intro k hk
    have hk1 : k = (k - 1) + 1 := by omega
    have hstep := witnessWeight_step (k - 1)
    rw [← hk1] at hstep
    omega
  have hW_plunge : ∀ k, 9 ≤ k → 100 * 32 * witnessWeight k ≤ 2 ^ 9 * 13 * witnessWeight (k - 9) := by
    intro k hk
    have hiter := witnessWeight_step_iter (k - 9) 9
    have heq : k - 9 + 9 = k := by omega
    rw [heq] at hiter
    have hconst : 100 * 32 * 26 ^ 9 ≤ 2 ^ 9 * 13 * 25 ^ 9 := by decide
    have hpos : 0 < 25 ^ 9 := by decide
    have hmul : 25 ^ 9 * (100 * 32 * witnessWeight k) ≤
        25 ^ 9 * (2 ^ 9 * 13 * witnessWeight (k - 9)) := by
      calc
        25 ^ 9 * (100 * 32 * witnessWeight k)
          = (100 * 32) * (25 ^ 9 * witnessWeight k) := by ac_rfl
        _ ≤ (100 * 32) * (26 ^ 9 * witnessWeight (k - 9)) := Nat.mul_le_mul_left _ hiter
        _ = (100 * 32 * 26 ^ 9) * witnessWeight (k - 9) := by ac_rfl
        _ ≤ (2 ^ 9 * 13 * 25 ^ 9) * witnessWeight (k - 9) := Nat.mul_le_mul_right _ hconst
        _ = 25 ^ 9 * (2 ^ 9 * 13 * witnessWeight (k - 9)) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul hpos
  have hgen : ∀ k, witnessWeight k * (350 / witnessWeight k) ≤ 1000 := by
    refine geometric_decay_closure_nat witnessWeight
      (fun k => 350 / witnessWeight k) (fun k => 350 / witnessWeight k)
      8 32 52 13 100 1000 (by decide) (by decide) ?_ ?_ hW_step hW_plunge ?_
    · intro k _
      exact Nat.le_trans (Nat.mul_div_le 350 (witnessWeight k)) (by decide)
    · intro k _
      omega
    · intro k _
      dsimp only
      have hdiv := Nat.mul_div_le 350 (witnessWeight k)
      have h100 : 100 - (52 + 13) = 35 := by decide
      rw [h100]
      omega
  have hcard : ∀ k, witnessWeight k * ((35 * 2 ^ k) / witnessWeight k) ≤ 100 * 2 ^ k := by
    refine shell_cardinality_geometric_decay witnessWeight
      (fun k => (35 * 2 ^ k) / witnessWeight k) (fun k => (35 * 2 ^ k) / witnessWeight k)
      8 32 52 13 100 100 (by decide) (by decide) ?_ ?_ hW_step hW_plunge ?_
    · intro k _
      dsimp only
      have hdiv := Nat.mul_div_le (35 * 2 ^ k) (witnessWeight k)
      omega
    · intro k _
      omega
    · intro k _
      dsimp only
      have hdiv := Nat.mul_div_le (35 * 2 ^ k) (witnessWeight k)
      have h100 : 100 - (52 + 13) = 35 := by decide
      rw [h100]
      omega
  have hfiber : ([11, 27, 43] : List Nat).length ≤ (50 - 10) / 2 ^ 4 + 1 := by
    refine parity_word_fiber_card_le 1 4 10 50 (by decide) (parityWord 1 11 4) [11, 27, 43]
      (by decide) ?_ ?_
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide
  have hcyc3 : ∀ t, (T_d_iter 5 t 19) % 3 ≠ 0 :=
    cycle_not_div_three 5 19 5 (by decide) (by decide) (by decide) (by decide)
  exact ⟨by decide, by decide, hgen, hcard, hfiber, hcyc3⟩



/-! ## Section 6: Exact CRT Decoupling (Theorem 1.5(iii)) -/

private theorem mod_add_cancel_left (c a b q : Nat)
    (h : (c + a) % q = (c + b) % q) : a % q = b % q := by
  by_cases hq : q = 0
  · subst hq; simpa using h
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have ha := Nat.mod_lt a hqpos
    have hb := Nat.mod_lt b hqpos
    have hc := Nat.mod_lt c hqpos
    have h1 : (c % q + a % q) % q = (c % q + b % q) % q := by
      rw [← Nat.add_mod, ← Nat.add_mod]; exact h
    have heq_lt : ∀ x y : Nat, x < q → y < q →
        (c % q + x) % q = (c % q + y) % q → x = y := by
      intro x y hx hy hxy
      by_cases hx1 : c % q + x < q
      · by_cases hy1 : c % q + y < q
        · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hxy; omega
        · have hy2 : c % q + y - q < q := by omega
          have hmy : (c % q + y) % q = c % q + y - q := by
            conv => lhs; rw [show c % q + y = (c % q + y - q) + q by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt hy2
          rw [Nat.mod_eq_of_lt hx1, hmy] at hxy; omega
      · have hx2 : c % q + x - q < q := by omega
        have hmx : (c % q + x) % q = c % q + x - q := by
          conv => lhs; rw [show c % q + x = (c % q + x - q) + q by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hx2
        by_cases hy1 : c % q + y < q
        · rw [hmx, Nat.mod_eq_of_lt hy1] at hxy; omega
        · have hy2 : c % q + y - q < q := by omega
          have hmy : (c % q + y) % q = c % q + y - q := by
            conv => lhs; rw [show c % q + y = (c % q + y - q) + q by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt hy2
          rw [hmx, hmy] at hxy; omega
    exact heq_lt (a % q) (b % q) ha hb h1

private theorem odd_dvd_of_dvd_two_mul {q z : Nat} (hqodd : q % 2 = 1) (hd : q ∣ 2 * z) :
    q ∣ z := by
  rcases hd with ⟨m, hm⟩
  have hm2 : m % 2 = 0 := by
    have h1 : (q * m) % 2 = 0 := by omega
    rw [Nat.mul_mod, hqodd, Nat.one_mul] at h1
    omega
  refine ⟨m / 2, ?_⟩
  have : 2 * (m / 2) = m := by omega
  have h2 : 2 * z = 2 * (q * (m / 2)) := by
    calc 2 * z = q * m := hm
      _ = q * (2 * (m / 2)) := by rw [this]
      _ = 2 * (q * (m / 2)) := by ac_rfl
  omega

private theorem odd_dvd_of_dvd_pow2_mul {q : Nat} (hqodd : q % 2 = 1) :
    ∀ n z : Nat, q ∣ 2 ^ n * z → q ∣ z
  | 0, z, h => by simpa using h
  | n + 1, z, h => by
    have h1 : q ∣ 2 * (2 ^ n * z) := by
      have : 2 ^ (n + 1) * z = 2 * (2 ^ n * z) := by rw [Nat.pow_succ]; ac_rfl
      rwa [this] at h
    exact odd_dvd_of_dvd_pow2_mul hqodd n z (odd_dvd_of_dvd_two_mul hqodd h1)

private theorem mod_mul_cancel_of_dvd {q c a b : Nat} (hqpos : 1 ≤ q)
    (hcancel : ∀ z : Nat, q ∣ c * z → q ∣ z)
    (hmod : (c * a) % q = (c * b) % q) : a % q = b % q := by
  have hle_case : ∀ x y : Nat, x ≤ y → (c * x) % q = (c * y) % q → x % q = y % q := by
    intro x y hxy hm
    have hdiff : q ∣ c * (y - x) := by
      have hsub : c * (y - x) = c * y - c * x := Nat.mul_sub_left_distrib c y x
      have hcle : c * x ≤ c * y := Nat.mul_le_mul_left c hxy
      have hmod0 : (c * y - c * x) % q = 0 := by
        have hx := Nat.div_add_mod (c * x) q
        have hy := Nat.div_add_mod (c * y) q
        have hqle : c * x / q ≤ c * y / q :=
          Nat.le_of_mul_le_mul_left (by omega : q * (c * x / q) ≤ q * (c * y / q)) (by omega : 0 < q)
        have hmul : c * y - c * x = q * (c * y / q - c * x / q) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hmul, Nat.mul_mod_right]
      rw [hsub]; exact Nat.dvd_of_mod_eq_zero hmod0
    rcases hcancel (y - x) hdiff with ⟨k, hk⟩
    have hy : y = x + q * k := by omega
    rw [hy, Nat.add_mul_mod_self_left]
  by_cases h : a ≤ b
  · exact hle_case a b h hmod
  · exact (hle_case b a (by omega) hmod.symm).symm

/-- **Theorem 1.5(iii) (Exact CRT decoupling)**: For any `N >= 1`, any divisor `q >= 1`
    of `D = 2^N - 3^r > 0` (where `r = oddCount (parityWord 1 u N)`), we have
    `q ∣ carrySum (parityWord 1 u N) ↔ T_d_iter 1 N u % q = u % q`. -/
theorem mod_q_fixed_point_iff_carrySum_div
    {N q u : Nat} (hN : 1 ≤ N) (hqpos : 1 ≤ q)
    (hDpos : 3 ^ oddCount (parityWord 1 u N) < 2 ^ N)
    (hqD : q ∣ 2 ^ N - 3 ^ oddCount (parityWord 1 u N)) :
    q ∣ carrySum (parityWord 1 u N) ↔ T_d_iter 1 N u % q = u % q := by
  have hfund : 2 ^ N * T_d_iter 1 N u =
      3 ^ oddCount (parityWord 1 u N) * u + carrySum (parityWord 1 u N) := by
    have h := affine_orbit_exact 1 (by decide) u N
    simpa [Nat.one_mul] using h
  have hkey : 2 ^ N * T_d_iter 1 N u + (2 ^ N - 3 ^ oddCount (parityWord 1 u N)) * u =
      2 ^ N * u + carrySum (parityWord 1 u N) := by
    have hmul : 2 ^ N * u =
        (2 ^ N - 3 ^ oddCount (parityWord 1 u N)) * u + 3 ^ oddCount (parityWord 1 u N) * u := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hDpos)]
    omega
  have hqodd : q % 2 = 1 := by
    have h2 : 2 ^ N % 2 = 0 := by
      have : N = (N - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have h3 : 3 ^ oddCount (parityWord 1 u N) % 2 = 1 := by
      induction oddCount (parityWord 1 u N) with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ]; omega
    have hDodd : (2 ^ N - 3 ^ oddCount (parityWord 1 u N)) % 2 = 1 := by omega
    rcases hqD with ⟨m, hm⟩
    rw [hm, Nat.mul_mod] at hDodd
    have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases hq2 with h0 | h1
    · rw [h0, Nat.zero_mul] at hDodd; omega
    · exact h1
  have hDu_mod : ((2 ^ N - 3 ^ oddCount (parityWord 1 u N)) * u) % q = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hqD (Nat.dvd_mul_right _ u))
  constructor
  · intro hqC
    have hC_mod : carrySum (parityWord 1 u N) % q = 0 := Nat.mod_eq_zero_of_dvd hqC
    have h2mod : (2 ^ N * T_d_iter 1 N u) % q = (2 ^ N * u) % q := by
      have h1 : (2 ^ N * T_d_iter 1 N u + (2 ^ N - 3 ^ oddCount (parityWord 1 u N)) * u) % q =
          (2 ^ N * u + carrySum (parityWord 1 u N)) % q := congrArg (· % q) hkey
      rw [Nat.add_mod, hDu_mod, Nat.add_zero, Nat.mod_mod,
          Nat.add_mod, hC_mod, Nat.add_zero, Nat.mod_mod] at h1
      exact h1
    exact mod_mul_cancel_of_dvd hqpos (odd_dvd_of_dvd_pow2_mul hqodd N) h2mod
  · intro hxu
    have h2mod : (2 ^ N * T_d_iter 1 N u) % q = (2 ^ N * u) % q := by
      rw [Nat.mul_mod, hxu, ← Nat.mul_mod]
    have h1 : (2 ^ N * u + carrySum (parityWord 1 u N)) % q = (2 ^ N * u + 0) % q := by
      have hstep : (2 ^ N * T_d_iter 1 N u + (2 ^ N - 3 ^ oddCount (parityWord 1 u N)) * u) % q =
          (2 ^ N * u + carrySum (parityWord 1 u N)) % q := congrArg (· % q) hkey
      rw [Nat.add_mod, hDu_mod, Nat.add_zero, Nat.mod_mod, h2mod] at hstep
      simpa using hstep.symm
    have hC0 : carrySum (parityWord 1 u N) % q = 0 := by
      have := mod_add_cancel_left (2 ^ N * u) (carrySum (parityWord 1 u N)) 0 q h1
      simpa using this
    exact Nat.dvd_of_mod_eq_zero hC0

/-! ## Axiom Audit (All Flagship Theorems Strictly Constructive: `[propext, Quot.sound]` or empty) -/
#print axioms affine_orbit_exact
#print axioms cycle_not_div_three
#print axioms slope_cone_stopping_time
#print axioms minimal_plunge_lands_in_single_shell
#print axioms divergent_orbit_T_d_injective
#print axioms cycle_union_bijective
#print axioms even_shell_card_le
#print axioms single_shell_plunge_card_le
#print axioms parity_word_mod_pow2_injective
#print axioms parity_word_fiber_card_le
#print axioms geometric_decay_closure_nat
#print axioms three_n_plus_D_sharpness
#print axioms three_n_plus_D_cycle_unique
#print axioms three_n_plus_D_prime_coprime
#print axioms three_n_plus_D_cycle_coprime
#print axioms mod_q_fixed_point_iff_carrySum_div

end PlungeBijectionCore
