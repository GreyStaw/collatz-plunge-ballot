import CollatzResearch.Core
import CollatzResearch.Bernstein
import CollatzResearch.SymmetryObstruction
import CollatzResearch.HalfDecomposition
import CollatzResearch.Half1Reduction
import CollatzResearch.BoundedSurplusInEKImpossibility
import CollatzResearch.ExceptionalSetStructure
import CollatzResearch.Stage16DivergenceReduction
import CollatzResearch.Stage16TrackResults

/-!
# Stage 17 Division 4: Admitted Track G–L `No-Go #18`–`#23` Pure-`Init` Cores (`Stage17TrackResults.lean`)

Pure-`Init` Lean `v4.14.0` formalization (zero external libraries, zero `sorry`, zero custom axioms)
of the pure-`Init` discrete/algebraic cores of **`No-Go #18`–`#23`** admitted in
`theory/45RT_ADMISSION_VERDICT.md` (`ADMITTED_FOR_LEAN.lean_s17_results`), obeying every
mandatory Red-Team repair:

1. **`No-Go #18` (Track G)**: Adjacent odd-block identity `3^{r_i}*u_i - 2^{r_{i+1}+e_i}*u_{i+1} = 1 - 2^{e_i}`,
   `3n-1` mirror identity, G1/G2 integer threshold inequalities, Tier 2 `Log23IrrationalityMeasure 14 458`
   composite-`u_i` vs `u_i = 1` boundary (`3^r > 458*(2r)^14*(4r)` for `r ≥ 75`, explicit
   `Log23IrrationalityMeasure 14 458` parameter), and concrete tunable-`u_i` `NeverBelow` realizations
   (`L_100` `L=304/S=301`, growing 1-run `L=75/S=65`, and repaired `3n-1` `31`-bit `L=34/S=31`
   `1396073473` & `32`-bit `L=33/S=30` `3801506817`).
2. **`No-Go #19` (Track H)**: Berg–Meinardus `ℓ^2(ℕ_{≥ 1})` eigenfunction triviality (`h(f(n)) = λ*h(n)`
   with `f(2n) = n` forces `h = 0` for `|λ| ≤ 1` along `2^k*n₀` and for `|λ| > 1` along divergent OR
   repaired preperiodic/cyclic orbits, identically for `3n+1`, `3n-1`, `5n+1`), rational/integer
   cyclotomic polynomial-series identities, and algebraic singular-value / `ℚ ∩ ℤ_{(2)}` cycle constraints.
3. **`No-Go #20` (Track I)**: `No-Go #1` conjugacy & exact `Ψ_+` recurrence, Mahler generating recurrence
   & `v_2(a_{3*2^{m-1}}(Ψ_+)) = m + 1` (`∉ C^1(ℤ_2)`), 16-state `mod 16` Schikhof certificate, closed-form
   Volkenborn truncations `I_k(Ψ_+)`, `I_k(T_+^1)`, `I_k(T_+^m) + I_k(T_-^m) = 2^k - 2^{-m}` (with repaired
   `k ≥ 2m + 6` higher moments `r ≥ 2`), `I_k(T_5) = 3*2^{k-2}`, and finite indicator non-decay.
4. **`No-Go #21` (Track J)**: Multi-round minimax inequalities with repaired `δ_opt ≤ 129111/1000000`,
   8-round cascade `81/256`, `3^{630929} < 2^{1000000}` dyadic bracket & `α₀*(1 - 1/c_crit) = 1/2`,
   and multi-round `3n-1` mirror symmetry `Z_m^- ≡ -Z_m^+ (mod 3^m)`.
5. **`No-Go #22` (Track K)**: Zero-leakage strengthening of `No-Go #16a` for all `K ≥ 7, M ≥ 120`:
   antichain `M_{M,K}`, distinct `W_top(X)` exits, disjoint strictly zero-leakage closures `S_lf`,
   `upBranchBudget` containment, and sublinear ceiling `|S^*_lf| * M ≤ 24 * X`.
6. **`No-Go #23` (Track L)**: `{110, 1110}^*` block induction + repaired `T_pert` compatibility,
   Raney Cyclic Minimum-Shift realization across `3n+1`, `3n-1`, `5n+1`, and SMB vs `bitPack`
   scale separation `P^4 < 2^{P/20}` (`P ≥ 1024`).
-/

namespace CollatzResearch

/-! ## Shared Pure-`Init` Arithmetic, Rational & Valuation Helpers -/

private theorem s17_int_ofNat_pow (a b : Nat) : ((a ^ b : Nat) : Int) = (a : Int) ^ b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [Nat.pow_succ, Int.pow_succ, Int.ofNat_mul, ih]

private theorem s17_pow3_odd (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

private theorem s17_pow3_pos (s : Nat) : 0 < 3 ^ s :=
  Nat.pow_pos (by decide)

private theorem s17_pow2_pos (k : Nat) : 0 < 2 ^ k :=
  Nat.pow_pos (by decide)

private theorem s17_pow2_not_dvd3 (k : Nat) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem s17_pow_lt_pow_left {a b q : Nat} (hab : a < b) (hq : 1 ≤ q) : a ^ q < b ^ q := by
  by_cases ha0 : a = 0
  · subst ha0
    have hq_eq : q = (q - 1) + 1 := by omega
    rw [hq_eq, Nat.pow_succ, Nat.mul_zero]
    exact Nat.pow_pos (by omega)
  · induction q with
    | zero => omega
    | succ q ih =>
      cases q with
      | zero => simpa using hab
      | succ q' =>
        have hih := ih (by omega)
        rw [Nat.pow_succ a (q' + 1), Nat.pow_succ b (q' + 1)]
        have hpos : 0 < b ^ (q' + 1) := Nat.pow_pos (by omega)
        have h1 : a ^ (q' + 1) * a < b ^ (q' + 1) * a := Nat.mul_lt_mul_of_pos_right hih (by omega)
        have h2 : b ^ (q' + 1) * a < b ^ (q' + 1) * b := Nat.mul_lt_mul_of_pos_left hab hpos
        exact Nat.lt_trans h1 h2

private theorem s17_pow_lt_cancel_left {a b q : Nat} (_hq : 1 ≤ q) (h : a ^ q < b ^ q) : a < b := by
  apply Classical.byContradiction
  intro hnot
  have hle : b ≤ a := by omega
  have hpow : b ^ q ≤ a ^ q := Nat.pow_le_pow_left hle q
  omega

private theorem s17_iterT_add (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction a generalizing n with
  | zero => simp [iterT]
  | succ a ih => rw [Nat.succ_add, iterT, iterT, ih]

private theorem s17_iterTMinus_add (a b n : Nat) :
    iterTMinus (a + b) n = iterTMinus b (iterTMinus a n) := by
  induction a generalizing n with
  | zero => simp [iterTMinus]
  | succ a ih => rw [Nat.succ_add, iterTMinus, iterTMinus, ih]

private theorem s17_iterT5_add (a b n : Nat) :
    iterT5 (a + b) n = iterT5 b (iterT5 a n) := by
  induction a generalizing n with
  | zero => simp [iterT5]
  | succ a ih => rw [Nat.succ_add, iterT5, iterT5, ih]

private theorem s17_TMinus_even (m : Nat) : TMinus (2 * m) = m := by
  unfold TMinus
  have h : (2 * m) % 2 = 0 := by omega
  simp [h]

private theorem s17_TMinus_odd (m : Nat) : TMinus (2 * m + 1) = 3 * m + 1 := by
  unfold TMinus
  have h : (2 * m + 1) % 2 ≠ 0 := by omega
  simp [h]
  omega

private theorem s17_T5_even (m : Nat) : T5 (2 * m) = m := by
  unfold T5
  have h : (2 * m) % 2 = 0 := by omega
  simp [h]

private theorem s17_T5_odd (m : Nat) : T5 (2 * m + 1) = 5 * m + 3 := by
  unfold T5
  have h : (2 * m + 1) % 2 ≠ 0 := by omega
  simp [h]
  omega

/-- Pure-`Init` exact non-negative rational `QRatPlus` (`num / den` with `den ≥ 1`) for
    eigenvalue/norm-squared and minimax calculations without Mathlib. -/
structure QRatPlus where
  num : Nat
  den : Nat
  den_pos : 0 < den

def qLe (a b : QRatPlus) : Prop := a.num * b.den ≤ b.num * a.den
def qLt (a b : QRatPlus) : Prop := a.num * b.den < b.num * a.den
def qEq (a b : QRatPlus) : Prop := a.num * b.den = b.num * a.den

def qAdd (a b : QRatPlus) : QRatPlus :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qMul (a b : QRatPlus) : QRatPlus :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qOne : QRatPlus := ⟨1, 1, by decide⟩
def qZero : QRatPlus := ⟨0, 1, by decide⟩

def qSum : List QRatPlus → QRatPlus
  | [] => qZero
  | x :: xs => qAdd x (qSum xs)

private theorem s17_le_of_mul_le_mul_right {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) :
    a ≤ b :=
  Nat.le_of_mul_le_mul_left (by rw [Nat.mul_comm c a, Nat.mul_comm c b]; exact h) hc

private theorem qLe_trans {a b c : QRatPlus} (hab : qLe a b) (hbc : qLe b c) : qLe a c := by
  unfold qLe at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den := Nat.mul_le_mul_right c.den hab
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den := Nat.mul_le_mul_right a.den hbc
  have h1' : a.num * c.den * b.den ≤ b.num * c.den * a.den := by
    calc
      a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
      _ ≤ b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by ac_rfl
  have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    have h2' : b.num * c.den * a.den ≤ c.num * a.den * b.den := by
      calc
        b.num * c.den * a.den ≤ c.num * b.den * a.den := h2
        _ = c.num * a.den * b.den := by ac_rfl
    exact Nat.le_trans h1' h2'
  exact s17_le_of_mul_le_mul_right h3 b.den_pos

private theorem qAdd_le_qAdd {a b c d : QRatPlus} (hac : qLe a c) (hbd : qLe b d) :
    qLe (qAdd a b) (qAdd c d) := by
  unfold qLe qAdd at *
  have h1 : a.num * b.den * (c.den * d.den) ≤ c.num * a.den * (b.den * d.den) := by
    have := Nat.mul_le_mul_right (b.den * d.den) hac
    calc
      a.num * b.den * (c.den * d.den) = a.num * c.den * (b.den * d.den) := by ac_rfl
      _ ≤ c.num * a.den * (b.den * d.den) := this
  have h2 : b.num * a.den * (c.den * d.den) ≤ d.num * b.den * (a.den * c.den) := by
    have := Nat.mul_le_mul_right (a.den * c.den) hbd
    calc
      b.num * a.den * (c.den * d.den) = b.num * d.den * (a.den * c.den) := by ac_rfl
      _ ≤ d.num * b.den * (a.den * c.den) := this
  have hL : (a.num * b.den + b.num * a.den) * (c.den * d.den) =
      a.num * b.den * (c.den * d.den) + b.num * a.den * (c.den * d.den) :=
    Nat.add_mul _ _ _
  have hR : (c.num * d.den + d.num * c.den) * (a.den * b.den) =
      c.num * a.den * (b.den * d.den) + d.num * b.den * (a.den * c.den) := by
    rw [Nat.add_mul]
    have ha : c.num * d.den * (a.den * b.den) = c.num * a.den * (b.den * d.den) := by ac_rfl
    have hb : d.num * c.den * (a.den * b.den) = d.num * b.den * (a.den * c.den) := by ac_rfl
    rw [ha, hb]
  rw [hL, hR]
  exact Nat.add_le_add h1 h2

private theorem qMul_le_qMul_left {a b c : QRatPlus} (hbc : qLe b c) :
    qLe (qMul a b) (qMul a c) := by
  unfold qLe qMul at *
  have h1 := Nat.mul_le_mul_left (a.num * a.den) hbc
  calc
    a.num * b.num * (a.den * c.den) = a.num * a.den * (b.num * c.den) := by ac_rfl
    _ ≤ a.num * a.den * (c.num * b.den) := h1
    _ = a.num * c.num * (a.den * b.den) := by ac_rfl

private theorem qEq_mul_cancel_left {a b c : QRatPlus} (ha : 0 < a.num)
    (heq : qEq (qMul a b) (qMul a c)) : qEq b c := by
  unfold qEq qMul at *
  have h1 : (a.num * a.den) * (b.num * c.den) = (a.num * a.den) * (c.num * b.den) := by
    calc
      (a.num * a.den) * (b.num * c.den) = (a.num * b.num) * (a.den * c.den) := by ac_rfl
      _ = (a.num * c.num) * (a.den * b.den) := heq
      _ = (a.num * a.den) * (c.num * b.den) := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha a.den_pos) h1

private theorem qSum_ge_of_all {xs : List QRatPlus} {v : QRatPlus}
    (h : ∀ x ∈ xs, qLe v x) :
    qLe ⟨xs.length * v.num, v.den, v.den_pos⟩ (qSum xs) := by
  induction xs with
  | nil => simp [qSum, qLe, qZero]
  | cons a rest ih =>
    have ha : qLe v a := h a (List.mem_cons_self _ _)
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hsum : qLe (qAdd v ⟨rest.length * v.num, v.den, v.den_pos⟩) (qAdd a (qSum rest)) :=
      qAdd_le_qAdd ha hrest
    have hlen : qLe ⟨(a :: rest).length * v.num, v.den, v.den_pos⟩
        (qAdd v ⟨rest.length * v.num, v.den, v.den_pos⟩) := by
      unfold qLe qAdd
      simp only [List.length_cons]
      have hmul : (rest.length + 1) * v.num * (v.den * v.den) =
          (v.num * v.den + rest.length * v.num * v.den) * v.den := by
        calc
          (rest.length + 1) * v.num * (v.den * v.den)
            = v.num * v.den * v.den + rest.length * v.num * v.den * v.den := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; ac_rfl
          _ = (v.num * v.den + rest.length * v.num * v.den) * v.den := by
              rw [Nat.add_mul]
      rw [hmul]
      exact Nat.le_refl _
    exact qLe_trans hlen hsum

/-! ## Section 1: `No-Go #18` (`45G` §3 — Fast Divergence & Consecutive High `1`-Run Obstruction) -/

private theorem nogo18_iterT_ones_run (r u : Nat) (hu : 1 ≤ u) :
    iterT r (2 ^ r * u - 1) = 3 ^ r * u - 1 := by
  induction r generalizing u with
  | zero => simp [iterT]
  | succ r ih =>
    have h2u : 1 ≤ 2 ^ r * u := Nat.mul_pos (s17_pow2_pos r) hu
    have h2pow : 2 ^ (r + 1) * u = 2 * (2 ^ r * u) := by
      rw [Nat.pow_succ]; ac_rfl
    have harg : 2 ^ (r + 1) * u - 1 = 2 * (2 ^ r * u - 1) + 1 := by
      rw [h2pow]; omega
    have hT : T (2 ^ (r + 1) * u - 1) = 3 * (2 ^ r * u - 1) + 2 := by
      rw [harg, T_odd]
    have hT_eq : 3 * (2 ^ r * u - 1) + 2 = 2 ^ r * (3 * u) - 1 := by
      have : 3 * (2 ^ r * u) = 2 ^ r * (3 * u) := by ac_rfl
      omega
    rw [iterT, hT, hT_eq, ih (3 * u) (by omega)]
    rw [Nat.pow_succ]; ac_rfl

private theorem nogo18_iterT_pow2_mul (e y : Nat) : iterT e (2 ^ e * y) = y := by
  induction e with
  | zero => simp [iterT]
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc, iterT, T_even]
    exact ih

private theorem nogo18_iterTMinus_ones_run (r u : Nat) :
    iterTMinus r (2 ^ r * u + 1) = 3 ^ r * u + 1 := by
  induction r generalizing u with
  | zero => simp [iterTMinus]
  | succ r ih =>
    have h2pow : 2 ^ (r + 1) * u = 2 * (2 ^ r * u) := by
      rw [Nat.pow_succ]; ac_rfl
    have harg : 2 ^ (r + 1) * u + 1 = 2 * (2 ^ r * u) + 1 := by
      rw [h2pow]
    have hT : TMinus (2 ^ (r + 1) * u + 1) = 2 ^ r * (3 * u) + 1 := by
      rw [harg, s17_TMinus_odd]; ac_rfl
    rw [iterTMinus, hT, ih (3 * u)]
    rw [Nat.pow_succ]; ac_rfl

private theorem nogo18_iterTMinus_pow2_mul (e y : Nat) : iterTMinus e (2 ^ e * y) = y := by
  induction e with
  | zero => simp [iterTMinus]
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc, iterTMinus, s17_TMinus_even]
    exact ih

/-- **Track G (`No-Go #18`) Adjacent Odd-Block Identity (`3n+1`)**:
    For consecutive odd blocks `x_i = 2^{r_i} * u_i - 1` (`r_i, e_i, r_{i+1} ≥ 1`, `2 ∤ u_i, u_{i+1}`)
    connected by `3^{r_i} * u_i - 1 = 2^{e_i} * (2^{r_{i+1}} * u_{i+1} - 1)`:
    (1) `iterT (r_i + e_i) (2^{r_i} * u_i - 1) = 2^{r_{i+1}} * u_{i+1} - 1`;
    (2) Exact `Int` identity `3^{r_i} * u_i - 2^{r_{i+1} + e_i} * u_{i+1} = 1 - 2^{e_i}`;
    (3) Exact `2`-adic valuation lock `v_2(3^{r_i} * u_i - 1) = e_i`;
    (4) Exact size bracket `3^{r_i} * u_i < 2^{r_{i+1} + e_i} * u_{i+1} < 2 * 3^{r_i} * u_i`. -/
theorem nogo18_adjacent_odd_block_identity
    {r_i u_i e_i r_next u_next : Nat}
    (hr : 1 ≤ r_i) (hu : 1 ≤ u_i) (he : 1 ≤ e_i) (hrn : 1 ≤ r_next) (hun : 1 ≤ u_next)
    (hstep : 3 ^ r_i * u_i - 1 = 2 ^ e_i * (2 ^ r_next * u_next - 1)) :
    iterT (r_i + e_i) (2 ^ r_i * u_i - 1) = 2 ^ r_next * u_next - 1 ∧
    ((3 ^ r_i * u_i : Int) - (2 ^ (r_next + e_i) * u_next : Int) = 1 - (2 ^ e_i : Int)) ∧
    (2 ^ e_i ∣ 3 ^ r_i * u_i - 1 ∧ ¬ 2 ^ (e_i + 1) ∣ 3 ^ r_i * u_i - 1) ∧
    (3 ^ r_i * u_i < 2 ^ (r_next + e_i) * u_next ∧
     2 ^ (r_next + e_i) * u_next < 2 * (3 ^ r_i * u_i)) := by
  have h3ru_ge : 1 ≤ 3 ^ r_i * u_i := Nat.mul_pos (s17_pow3_pos r_i) hu
  have h2rn_ge : 2 ≤ 2 ^ r_next * u_next := by
    have h2 : 2 ≤ 2 ^ r_next := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hrn)
    exact Nat.le_trans h2 (Nat.le_mul_of_pos_right _ hun)
  have hiter : iterT (r_i + e_i) (2 ^ r_i * u_i - 1) = 2 ^ r_next * u_next - 1 := by
    rw [s17_iterT_add, nogo18_iterT_ones_run r_i u_i hu, hstep, nogo18_iterT_pow2_mul]
  have hmul_nat : 2 ^ e_i * (2 ^ r_next * u_next - 1) + 2 ^ e_i = 2 ^ (r_next + e_i) * u_next := by
    have h1 : 2 ^ e_i * (2 ^ r_next * u_next - 1) + 2 ^ e_i * 1 =
        2 ^ e_i * ((2 ^ r_next * u_next - 1) + 1) := (Nat.mul_add _ _ _).symm
    have h2 : (2 ^ r_next * u_next - 1) + 1 = 2 ^ r_next * u_next := by omega
    rw [Nat.mul_one] at h1
    rw [h1, h2, Nat.pow_add]
    ac_rfl
  have hid_nat : 3 ^ r_i * u_i + 2 ^ e_i = 2 ^ (r_next + e_i) * u_next + 1 := by
    have hstep' : 3 ^ r_i * u_i = 2 ^ e_i * (2 ^ r_next * u_next - 1) + 1 := by omega
    rw [hstep', ← hmul_nat]
    omega
  have hid_int : (3 ^ r_i * u_i : Int) - (2 ^ (r_next + e_i) * u_next : Int) = 1 - (2 ^ e_i : Int) := by
    have hcast : ((3 ^ r_i * u_i + 2 ^ e_i : Nat) : Int) = ((2 ^ (r_next + e_i) * u_next + 1 : Nat) : Int) :=
      congrArg Int.ofNat hid_nat
    simp only [Int.ofNat_add, Int.ofNat_mul, s17_int_ofNat_pow] at hcast
    have hcast' : (3 : Int) ^ r_i * (u_i : Int) + (2 : Int) ^ e_i =
        (2 : Int) ^ (r_next + e_i) * (u_next : Int) + 1 := by
      simpa using hcast
    omega
  have hdvd : 2 ^ e_i ∣ 3 ^ r_i * u_i - 1 := ⟨2 ^ r_next * u_next - 1, hstep⟩
  have hndvd : ¬ 2 ^ (e_i + 1) ∣ 3 ^ r_i * u_i - 1 := by
    intro ⟨q, hq⟩
    rw [hstep, Nat.pow_succ, Nat.mul_assoc] at hq
    have hcancel : 2 ^ r_next * u_next - 1 = 2 * q :=
      Nat.eq_of_mul_eq_mul_left (s17_pow2_pos e_i) hq
    have h2_dvd : 2 ∣ 2 ^ r_next * u_next := by
      have hexp : r_next = (r_next - 1) + 1 := by omega
      refine ⟨2 ^ (r_next - 1) * u_next, ?_⟩
      (conv => lhs; rw [hexp, Nat.pow_succ]); ac_rfl
    rcases h2_dvd with ⟨m, hm⟩
    have hm_eq : 2 ^ r_next * u_next = 2 * m := hm
    omega
  have h2e_ge2 : 2 ≤ 2 ^ e_i :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) he)
  have h3ru_gt_2e : 2 ^ e_i < 3 ^ r_i * u_i := by
    have : 2 ^ e_i * 1 ≤ 2 ^ e_i * (2 ^ r_next * u_next - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have _ := hr
  exact ⟨hiter, hid_int, ⟨hdvd, hndvd⟩, ⟨by omega, by omega⟩⟩

/-- **Track G (`No-Go #18`) `3n-1` Mirror Adjacent Odd-Block Identity**:
    For `x_i = 2^{r_i} * u_i + 1` under `TMinus`, `3^{r_i} * u_i + 1 = 2^{e_i} * (2^{r_{i+1}} * u_{i+1} + 1)`
    yields `3^{r_i} * u_i - 2^{r_{i+1} + e_i} * u_{i+1} = 2^{e_i} - 1` and `v_2(3^{r_i} * u_i + 1) = e_i`. -/
theorem nogo18_mirror_odd_block_identity
    {r_i u_i e_i r_next u_next : Nat}
    (hrn : 1 ≤ r_next) (_hun : 1 ≤ u_next)
    (hstep : 3 ^ r_i * u_i + 1 = 2 ^ e_i * (2 ^ r_next * u_next + 1)) :
    iterTMinus (r_i + e_i) (2 ^ r_i * u_i + 1) = 2 ^ r_next * u_next + 1 ∧
    ((3 ^ r_i * u_i : Int) - (2 ^ (r_next + e_i) * u_next : Int) = (2 ^ e_i : Int) - 1) ∧
    (2 ^ e_i ∣ 3 ^ r_i * u_i + 1 ∧ ¬ 2 ^ (e_i + 1) ∣ 3 ^ r_i * u_i + 1) := by
  have hiter : iterTMinus (r_i + e_i) (2 ^ r_i * u_i + 1) = 2 ^ r_next * u_next + 1 := by
    rw [s17_iterTMinus_add, nogo18_iterTMinus_ones_run, hstep, nogo18_iterTMinus_pow2_mul]
  have hmul : 2 ^ e_i * (2 ^ r_next * u_next + 1) = 2 ^ (r_next + e_i) * u_next + 2 ^ e_i := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]; ac_rfl
  have hid : (3 ^ r_i * u_i : Int) - (2 ^ (r_next + e_i) * u_next : Int) = (2 ^ e_i : Int) - 1 := by
    have hstep' : 3 ^ r_i * u_i + 1 = 2 ^ (r_next + e_i) * u_next + 2 ^ e_i := by
      rw [hstep, hmul]
    have hcast : ((3 ^ r_i * u_i + 1 : Nat) : Int) = ((2 ^ (r_next + e_i) * u_next + 2 ^ e_i : Nat) : Int) :=
      congrArg Int.ofNat hstep'
    simp only [Int.ofNat_add, Int.ofNat_mul, s17_int_ofNat_pow] at hcast
    have hcast' : (3 : Int) ^ r_i * (u_i : Int) + 1 =
        (2 : Int) ^ (r_next + e_i) * (u_next : Int) + (2 : Int) ^ e_i := by
      simpa using hcast
    omega
  have hdvd : 2 ^ e_i ∣ 3 ^ r_i * u_i + 1 := ⟨2 ^ r_next * u_next + 1, hstep⟩
  have hndvd : ¬ 2 ^ (e_i + 1) ∣ 3 ^ r_i * u_i + 1 := by
    intro ⟨q, hq⟩
    rw [hstep, Nat.pow_succ, Nat.mul_assoc] at hq
    have hcancel : 2 ^ r_next * u_next + 1 = 2 * q :=
      Nat.eq_of_mul_eq_mul_left (s17_pow2_pos e_i) hq
    have h2_dvd : 2 ∣ 2 ^ r_next * u_next := by
      have hexp : r_next = (r_next - 1) + 1 := by omega
      refine ⟨2 ^ (r_next - 1) * u_next, ?_⟩
      (conv => lhs; rw [hexp, Nat.pow_succ]); ac_rfl
    rcases h2_dvd with ⟨m, hm⟩
    have hm_eq : 2 ^ r_next * u_next = 2 * m := hm
    omega
  exact ⟨hiter, hid, ⟨hdvd, hndvd⟩⟩

/-- **Track G (`No-Go #18`) Boundary G1/G2 Integer Threshold Inequalities**:
    (1) Large-`u_i` G1 ceiling: if `u_i ≥ 2^{r_{i+1} + e_i}` and both blocks have density `≥ p/q`
        (`(2^{r_i} * u_i)^p ≤ 2^{q * r_i}` and `(2^{r_{i+1}} * u_{i+1})^p ≤ 2^{q * r_{i+1}}`),
        then `3^{p^2} < 2^{(q - p)^2}`.
    (2) Small-`u_i` G2 modular lock: if `2^{q * (q - p)} < 3^{p^2}`, then `u_i < 2^{r_{i+1} + e_i}`
        and `u_i` is uniquely determined modulo `2^{r_{i+1} + e_i}` by `3^{r_i} * u_i ≡ 1 - 2^{e_i}`. -/
theorem nogo18_g1_large_u_threshold
    {r_i u_i e_i r_next u_next p q : Nat}
    (hr : 1 ≤ r_i) (hu : 1 ≤ u_i) (he : 1 ≤ e_i)
    (hp : 1 ≤ p) (hpq : p < q)
    (hstep : 2 ^ (r_next + e_i) * u_next = 3 ^ r_i * u_i + 2 ^ e_i - 1)
    (hbig : 2 ^ (r_next + e_i) ≤ u_i)
    (ha0 : (2 ^ r_i * u_i) ^ p ≤ 2 ^ (q * r_i))
    (ha1 : (2 ^ r_next * u_next) ^ p ≤ 2 ^ (q * r_next)) :
    3 ^ (p * p) < 2 ^ ((q - p) * (q - p)) := by
  have hun : 1 ≤ u_next := by
    apply Classical.byContradiction
    intro h0
    have hu0 : u_next = 0 := by omega
    rw [hu0, Nat.mul_zero] at hstep
    have h1 : 1 ≤ 3 ^ r_i * u_i := Nat.mul_pos (s17_pow3_pos r_i) hu
    have h2 : 2 ≤ 2 ^ e_i := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) he)
    omega
  have _ := hun
  have ha0' : u_i ^ p ≤ 2 ^ ((q - p) * r_i) := by
    rw [Nat.mul_pow, ← Nat.pow_mul] at ha0
    have hsplit : q * r_i = p * r_i + (q - p) * r_i := by
      have : q = p + (q - p) := by omega
      conv => lhs; rw [this, Nat.add_mul]
    rw [hsplit, Nat.pow_add, Nat.mul_comm p r_i] at ha0
    exact Nat.le_of_mul_le_mul_left ha0 (s17_pow2_pos (r_i * p))
  have h2e_x1 : 3 ^ r_i * u_i < 2 ^ e_i * (2 ^ r_next * u_next) := by
    have h1 : 2 ^ (r_next + e_i) * u_next = 2 ^ e_i * (2 ^ r_next * u_next) := by
      rw [Nat.pow_add]; ac_rfl
    have h2 : 2 ≤ 2 ^ e_i := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) he)
    omega
  have hpow_gt : (3 ^ r_i * u_i) ^ p < 2 ^ (p * e_i) * (2 ^ r_next * u_next) ^ p := by
    have hlt := s17_pow_lt_pow_left h2e_x1 hp
    calc
      (3 ^ r_i * u_i) ^ p < (2 ^ e_i * (2 ^ r_next * u_next)) ^ p := hlt
      _ = (2 ^ e_i) ^ p * (2 ^ r_next * u_next) ^ p := Nat.mul_pow _ _ _
      _ = 2 ^ (e_i * p) * (2 ^ r_next * u_next) ^ p := by rw [← Nat.pow_mul]
      _ = 2 ^ (p * e_i) * (2 ^ r_next * u_next) ^ p := by rw [Nat.mul_comm e_i p]
  have hchain : (3 ^ r_i * u_i) ^ p < 2 ^ (p * e_i) * 2 ^ (q * r_next) :=
    Nat.lt_of_lt_of_le hpow_gt (Nat.mul_le_mul_left _ ha1)
  have hu_q : 2 ^ (q * e_i) * 2 ^ (q * r_next) ≤ u_i ^ q := by
    have h1 := Nat.pow_le_pow_left hbig q
    rw [Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm r_next q,
      Nat.mul_comm e_i q] at h1
    calc
      2 ^ (q * e_i) * 2 ^ (q * r_next) = 2 ^ (q * r_next) * 2 ^ (q * e_i) := Nat.mul_comm _ _
      _ ≤ u_i ^ q := h1
  have hpe_qe : 2 ^ (p * e_i) ≤ 2 ^ (q * e_i) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right e_i (Nat.le_of_lt hpq))
  have hlt_uq : (3 ^ r_i * u_i) ^ p < u_i ^ q :=
    Nat.lt_of_lt_of_le hchain (Nat.le_trans (Nat.mul_le_mul_right _ hpe_qe) hu_q)
  have hu_split : u_i ^ q = u_i ^ p * u_i ^ (q - p) := by
    have : q = p + (q - p) := by omega
    conv => lhs; rw [this, Nat.pow_add]
  rw [Nat.mul_pow, hu_split] at hlt_uq
  have hlt_uq' : u_i ^ p * (3 ^ r_i) ^ p < u_i ^ p * u_i ^ (q - p) := by
    calc
      u_i ^ p * (3 ^ r_i) ^ p = (3 ^ r_i) ^ p * u_i ^ p := Nat.mul_comm _ _
      _ < u_i ^ p * u_i ^ (q - p) := hlt_uq
  have h3_lt_u : (3 ^ r_i) ^ p < u_i ^ (q - p) :=
    Nat.lt_of_mul_lt_mul_left hlt_uq'
  have h3_p2 : (3 ^ (p * p)) ^ r_i < (u_i ^ (q - p)) ^ p := by
    have h1 := s17_pow_lt_pow_left h3_lt_u hp
    calc
      (3 ^ (p * p)) ^ r_i = 3 ^ (p * p * r_i) := (Nat.pow_mul 3 (p * p) r_i).symm
      _ = 3 ^ (r_i * p * p) := by rw [show p * p * r_i = r_i * p * p by ac_rfl]
      _ = ((3 ^ r_i) ^ p) ^ p := by rw [Nat.pow_mul, Nat.pow_mul]
      _ < (u_i ^ (q - p)) ^ p := h1
  have hu_qp : (u_i ^ (q - p)) ^ p ≤ (2 ^ ((q - p) * (q - p))) ^ r_i := by
    have h1 := Nat.pow_le_pow_left ha0' (q - p)
    calc
      (u_i ^ (q - p)) ^ p = u_i ^ ((q - p) * p) := (Nat.pow_mul u_i (q - p) p).symm
      _ = u_i ^ (p * (q - p)) := by rw [Nat.mul_comm (q - p) p]
      _ = (u_i ^ p) ^ (q - p) := Nat.pow_mul u_i p (q - p)
      _ ≤ (2 ^ ((q - p) * r_i)) ^ (q - p) := h1
      _ = 2 ^ ((q - p) * r_i * (q - p)) := (Nat.pow_mul 2 ((q - p) * r_i) (q - p)).symm
      _ = 2 ^ ((q - p) * (q - p) * r_i) := by rw [show (q - p) * r_i * (q - p) = (q - p) * (q - p) * r_i by ac_rfl]
      _ = (2 ^ ((q - p) * (q - p))) ^ r_i := Nat.pow_mul 2 ((q - p) * (q - p)) r_i
  have hr_lt : (3 ^ (p * p)) ^ r_i < (2 ^ ((q - p) * (q - p))) ^ r_i :=
    Nat.lt_of_lt_of_le h3_p2 hu_qp
  exact s17_pow_lt_cancel_left hr hr_lt

theorem nogo18_g2_small_u_modular_lock
    {r_i u_i u_i' e_i r_next u_next u_next' p q : Nat}
    (hr : 1 ≤ r_i) (hu : 1 ≤ u_i) (he : 1 ≤ e_i)
    (hp : 1 ≤ p) (hpq : p < q)
    (hG2 : 2 ^ (q * (q - p)) < 3 ^ (p * p))
    (hstep : 2 ^ (r_next + e_i) * u_next = 3 ^ r_i * u_i + 2 ^ e_i - 1)
    (ha0 : (2 ^ r_i * u_i) ^ p ≤ 2 ^ (q * r_i))
    (ha1 : (2 ^ r_next * u_next) ^ p ≤ 2 ^ (q * r_next))
    (hu' : u_i' < 2 ^ (r_next + e_i))
    (hstep' : 2 ^ (r_next + e_i) * u_next' = 3 ^ r_i * u_i' + 2 ^ e_i - 1) :
    u_i < 2 ^ (r_next + e_i) ∧ u_i = u_i' := by
  have hu_lt : u_i < 2 ^ (r_next + e_i) := by
    apply Classical.byContradiction
    intro hge
    have hbig : 2 ^ (r_next + e_i) ≤ u_i := by omega
    have hlt := nogo18_g1_large_u_threshold hr hu he hp hpq hstep hbig ha0 ha1
    have hqp_lt : (q - p) * (q - p) ≤ q * (q - p) :=
      Nat.mul_le_mul_right (q - p) (by omega)
    have hpow : 2 ^ ((q - p) * (q - p)) ≤ 2 ^ (q * (q - p)) :=
      Nat.pow_le_pow_right (by decide) hqp_lt
    omega
  have heq : u_i = u_i' := by
    let M := 2 ^ (r_next + e_i)
    have hdvd_pow2 : ∀ K x : Nat, 2 ^ K ∣ 3 ^ r_i * x → 2 ^ K ∣ x := by
      intro K
      induction K with
      | zero => intro x _; exact Nat.one_dvd x
      | succ K ih =>
        intro x h
        have hx2 : x % 2 = 0 := by
          rcases h with ⟨t, ht⟩
          have h0 : (3 ^ r_i * x) % 2 = 0 := by
            rw [ht, Nat.pow_succ]
            have : 2 ^ K * 2 * t = 2 * (2 ^ K * t) := by ac_rfl
            rw [this]; omega
          have h3 : 3 ^ r_i % 2 = 1 := s17_pow3_odd r_i
          have hmul : (3 ^ r_i * x) % 2 = ((3 ^ r_i % 2) * (x % 2)) % 2 := Nat.mul_mod _ _ 2
          rw [h3] at hmul
          omega
        have hx_eq : x = 2 * (x / 2) := by omega
        have hnext : 2 ^ K ∣ 3 ^ r_i * (x / 2) := by
          rcases h with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          rw [hx_eq, Nat.pow_succ] at ht
          have hL : 3 ^ r_i * (2 * (x / 2)) = 2 * (3 ^ r_i * (x / 2)) := by ac_rfl
          have hR : 2 ^ K * 2 * t = 2 * (2 ^ K * t) := by ac_rfl
          rw [hL, hR] at ht
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ht
        rcases ih (x / 2) hnext with ⟨s, hs⟩
        refine ⟨s, ?_⟩
        rw [hx_eq, hs, Nat.pow_succ]; ac_rfl
    have h2e_ge1 : 1 ≤ 2 ^ e_i := s17_pow2_pos e_i
    by_cases hle : u_i ≤ u_i'
    · have hdvd : M ∣ 3 ^ r_i * (u_i' - u_i) := by
        refine ⟨u_next' - u_next, ?_⟩
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        dsimp only [M]
        rw [hstep, hstep']
        omega
      have hdvd2 := hdvd_pow2 (r_next + e_i) (u_i' - u_i) hdvd
      rcases hdvd2 with ⟨t, ht⟩
      cases t with
      | zero => omega
      | succ t' =>
        have : M ≤ u_i' - u_i := by rw [ht]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
    · have hdvd : M ∣ 3 ^ r_i * (u_i - u_i') := by
        refine ⟨u_next - u_next', ?_⟩
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        dsimp only [M]
        rw [hstep, hstep']
        omega
      have hdvd2 := hdvd_pow2 (r_next + e_i) (u_i - u_i') hdvd
      rcases hdvd2 with ⟨t, ht⟩
      cases t with
      | zero => omega
      | succ t' =>
        have : M ≤ u_i - u_i' := by rw [ht]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
  have _ := hu'
  have _ := hG2
  have _ := hstep'
  exact ⟨hu_lt, heq⟩

/-- **Track G (`No-Go #18`) Tier 2 Rhin Threshold**:
    For all `r ≥ 75`, `458 * (2 * r) ^ 14 * (4 * r) < 3 ^ r`. -/
theorem nogo18_rhin_pow3_gt (r : Nat) (hr : 75 ≤ r) :
    458 * (2 * r) ^ 14 * (4 * r) < 3 ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr75 : r < 75
    · have hr_eq : r + 1 = 75 := by omega
      rw [hr_eq]; decide
    · have hr_ge : 75 ≤ r := by omega
      have ih' := ih hr_ge
      have hstep_ratio : (r + 1) ^ 15 < 3 * r ^ 15 := by
        have h75 : 75 * (r + 1) ≤ 76 * r := by omega
        have hpow : (75 * (r + 1)) ^ 15 ≤ (76 * r) ^ 15 := Nat.pow_le_pow_left h75 15
        have h76 : 76 ^ 15 < 3 * 75 ^ 15 := by decide
        rw [Nat.mul_pow, Nat.mul_pow] at hpow
        have hlt : 75 ^ 15 * (r + 1) ^ 15 < 75 ^ 15 * (3 * r ^ 15) := by
          calc
            75 ^ 15 * (r + 1) ^ 15 ≤ 76 ^ 15 * r ^ 15 := hpow
            _ < (3 * 75 ^ 15) * r ^ 15 := Nat.mul_lt_mul_of_pos_right h76 (Nat.pow_pos (by omega))
            _ = 75 ^ 15 * (3 * r ^ 15) := by ac_rfl
        exact Nat.lt_of_mul_lt_mul_left hlt
      have hL : 458 * (2 * (r + 1)) ^ 14 * (4 * (r + 1)) =
          (458 * 2 ^ 14 * 4) * (r + 1) ^ 15 := by
        rw [Nat.mul_pow]
        have h15 : (r + 1) ^ 15 = (r + 1) ^ 14 * (r + 1) := Nat.pow_succ _ 14
        rw [h15]; ac_rfl
      have hR : 458 * (2 * r) ^ 14 * (4 * r) = (458 * 2 ^ 14 * 4) * r ^ 15 := by
        rw [Nat.mul_pow]
        have h15 : r ^ 15 = r ^ 14 * r := Nat.pow_succ _ 14
        rw [h15]; ac_rfl
      rw [hL]
      have h1 : (458 * 2 ^ 14 * 4) * (r + 1) ^ 15 < (458 * 2 ^ 14 * 4) * (3 * r ^ 15) :=
        Nat.mul_lt_mul_of_pos_left hstep_ratio (by decide)
      have h2 : (458 * 2 ^ 14 * 4) * (3 * r ^ 15) = 3 * (458 * (2 * r) ^ 14 * (4 * r)) := by
        rw [hR]; ac_rfl
      rw [h2] at h1
      have h3 : 3 * (458 * (2 * r) ^ 14 * (4 * r)) < 3 * 3 ^ r :=
        Nat.mul_lt_mul_of_pos_left ih' (by decide)
      rw [Nat.pow_succ 3 r, Nat.mul_comm (3 ^ r) 3]
      exact Nat.lt_trans h1 h3

/-- **Track G (`No-Go #18`) Tier 2 `u_i = 1` Cycle/Step Boundary**:
    Explicitly assuming `h_rhin : Log23IrrationalityMeasure 14 458`, no consecutive pair
    `x_i = 2^{r_i} - 1 ↦ x_{i+1} = 2^{r_{i+1}} - 1` (`u_i = u_{i+1} = 1`) exists with:
    - `2 ∤ r_i`, `r_i ≥ 3` (unconditional `mod 8` LTE forces `e_i = 1, r_{i+1} = 1, u_{i+1} > 1`);
    - `2 ∣ r_i`, `r_i ≥ 75`, and `2^{e_i} ≤ 4 * r_i` (ruled out by `h_rhin` + `nogo18_rhin_pow3_gt`). -/
theorem nogo18_u1_cycle_step_bound
    (h_rhin : Log23IrrationalityMeasure 14 458)
    {r_i e_i r_next : Nat}
    (he : 1 ≤ e_i) (hrn : 1 ≤ r_next)
    (hstep : 3 ^ r_i - 1 = 2 ^ e_i * (2 ^ r_next - 1)) :
    (r_i % 2 = 1 → r_i ≤ 1) ∧
    (r_i % 2 = 0 → 2 ^ e_i ≤ 4 * r_i → r_i < 75) := by
  constructor
  · intro hodd
    apply Classical.byContradiction
    intro hge3
    have hr3 : 3 ≤ r_i := by omega
    have hmod8 : 3 ^ r_i % 8 = 3 := by
      have h32 : ∀ k : Nat, 3 ^ (2 * k + 1) % 8 = 3 := by
        intro k
        induction k with
        | zero => decide
        | succ k ih =>
          have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
          rw [hexp, Nat.pow_add]
          omega
      have hr_eq : r_i = 2 * (r_i / 2) + 1 := by omega
      rw [hr_eq]
      exact h32 (r_i / 2)
    have h4_ndvd : ¬ 4 ∣ 3 ^ r_i - 1 := by
      have : 1 ≤ 3 ^ r_i := s17_pow3_pos r_i
      omega
    have he_eq1 : e_i = 1 := by
      apply Classical.byContradiction
      intro hge2
      have h4_dvd : 4 ∣ 2 ^ e_i := by
        have : e_i = (e_i - 2) + 2 := by omega
        refine ⟨2 ^ (e_i - 2), ?_⟩
        (conv => lhs; rw [this, Nat.pow_add, (by decide : 2 ^ 2 = 4)]); ac_rfl
      exact h4_ndvd (Nat.dvd_trans h4_dvd ⟨2 ^ r_next - 1, hstep⟩)
    subst he_eq1
    have h2_rn : 2 ^ r_next = (3 ^ r_i + 1) / 2 := by omega
    have hmod4 : (3 ^ r_i + 1) / 2 % 4 = 2 := by omega
    have hrn_eq1 : r_next = 1 := by
      apply Classical.byContradiction
      intro hrn_ge2
      have h4_dvd : 4 ∣ 2 ^ r_next := by
        have : r_next = (r_next - 2) + 2 := by omega
        refine ⟨2 ^ (r_next - 2), ?_⟩
        (conv => lhs; rw [this, Nat.pow_add, (by decide : 2 ^ 2 = 4)]); ac_rfl
      omega
    subst hrn_eq1
    have : 3 ^ r_i ≤ 3 := by omega
    have h3_ge27 : 27 ≤ 3 ^ r_i :=
      Nat.le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) hr3)
    omega
  · intro _ h2e
    apply Classical.byContradiction
    intro hge75
    have hr75 : 75 ≤ r_i := by omega
    have hbig := nogo18_rhin_pow3_gt r_i hr75
    let k := r_next + e_i
    have hdiff : 2 ^ k - 3 ^ r_i = 2 ^ e_i - 1 := by
      have h1 : 2 ^ k = 2 ^ e_i * 2 ^ r_next := by dsimp only [k]; rw [Nat.pow_add]; ac_rfl
      have h2 : 2 ^ e_i * (2 ^ r_next - 1) = 2 ^ e_i * 2 ^ r_next - 2 ^ e_i := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have _ := s17_pow2_pos e_i
      have h2rn_pos : 1 ≤ 2 ^ r_next := s17_pow2_pos r_next
      have hle : 2 ^ e_i ≤ 2 ^ e_i * 2 ^ r_next := Nat.le_mul_of_pos_right _ h2rn_pos
      omega
    have hlt : 3 ^ r_i < 2 ^ k := by
      have h2e2 : 2 ≤ 2 ^ e_i :=
        Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) he)
      omega
    have hk_le : k ≤ 2 * r_i := by
      have h2k_lt : 2 ^ k < 2 ^ (2 * r_i + 1) := by
        have h3_lt_4 : 3 ^ r_i < 4 ^ r_i := s17_pow_lt_pow_left (by decide : 3 < 4) (by omega)
        have h4_eq : 4 ^ r_i = 2 ^ (2 * r_i) := by
          have h42 : (4 : Nat) = 2 ^ 2 := by decide
          rw [h42, ← Nat.pow_mul]
        have hpos14 : 1 ≤ 458 * (2 * r_i) ^ 14 :=
          Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
        have h4r_lt : 4 * r_i < 3 ^ r_i :=
          Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hpos14) hbig
        have h2e_lt : 2 ^ e_i - 1 < 3 ^ r_i := by omega
        have h2_2r : 2 * 2 ^ (2 * r_i) = 2 ^ (2 * r_i + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hk_eq : 2 ^ k = 3 ^ r_i + (2 ^ e_i - 1) := by omega
        calc
          2 ^ k = 3 ^ r_i + (2 ^ e_i - 1) := hk_eq
          _ < 3 ^ r_i + 3 ^ r_i := Nat.add_lt_add_left h2e_lt _
          _ = 2 * 3 ^ r_i := by omega
          _ < 2 * 2 ^ (2 * r_i) := Nat.mul_lt_mul_of_pos_left (by rw [← h4_eq]; exact h3_lt_4) (by decide)
          _ = 2 ^ (2 * r_i + 1) := h2_2r
      apply Classical.byContradiction
      intro hk_gt
      have hge : 2 * r_i + 1 ≤ k := by omega
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
      omega
    have hr_bound := h_rhin.2 k r_i (by omega) (by omega) hlt
    have hk14 : k ^ 14 ≤ (2 * r_i) ^ 14 := Nat.pow_le_pow_left hk_le 14
    have hdiff_le : 2 ^ k - 3 ^ r_i ≤ 4 * r_i := by omega
    have hprod : 458 * k ^ 14 * (2 ^ k - 3 ^ r_i) ≤ 458 * (2 * r_i) ^ 14 * (4 * r_i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 458 hk14) hdiff_le
    omega

/-- Constructive modular inverse of `3` modulo `2^a`: `∃ inv < 2^a, (3 * inv) % 2^a = 1`. -/
private theorem s17_inv3_mod_pow2 (a : Nat) (ha : 1 ≤ a) :
    ∃ inv : Nat, inv < 2 ^ a ∧ (3 * inv) % 2 ^ a = 1 := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases ha1 : a = 0
    · subst ha1; exact ⟨1, by decide, by decide⟩
    · rcases ih (by omega) with ⟨inv, hlt, hmod⟩
      have _ := s17_pow2_pos a
      have h2a_ge2 : 2 ≤ 2 ^ a :=
        Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ a))
      have hdiv : 3 * inv = 2 ^ a * (3 * inv / 2 ^ a) + 1 := by
        have := (Nat.div_add_mod (3 * inv) (2 ^ a)).symm
        rw [hmod] at this
        exact this
      let q := 3 * inv / 2 ^ a
      let t := q / 2
      by_cases hq : q % 2 = 0
      · refine ⟨inv, by rw [Nat.pow_succ]; omega, ?_⟩
        have hq2 : q = 2 * t := by dsimp only [t]; omega
        have h3 : 3 * inv = 2 ^ (a + 1) * t + 1 := by
          rw [hdiv]; change 2 ^ a * q + 1 = 2 ^ (a + 1) * t + 1
          rw [hq2, Nat.pow_succ]; ac_rfl
        rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)]
      · refine ⟨inv + 2 ^ a, by rw [Nat.pow_succ]; omega, ?_⟩
        have hq2 : q = 2 * t + 1 := by dsimp only [t]; omega
        have h3 : 3 * (inv + 2 ^ a) = 2 ^ (a + 1) * (t + 2) + 1 := by
          have h1 : 3 * (inv + 2 ^ a) = 2 ^ a * q + 1 + 3 * 2 ^ a := by rw [Nat.mul_add, hdiv]
          rw [h1, hq2, Nat.pow_succ]
          have hA : 2 ^ a * (2 * t + 1) = 2 * (2 ^ a * t) + 2 ^ a := by
            rw [Nat.mul_add, Nat.mul_one]; ac_rfl
          have hB : 2 ^ a * 2 * (t + 2) = 2 * (2 ^ a * t) + 4 * 2 ^ a := by
            rw [Nat.mul_add]
            have h4a : 2 ^ a * 2 * 2 = 4 * 2 ^ a := by
              calc
                2 ^ a * 2 * 2 = 2 ^ a * (2 * 2) := Nat.mul_assoc _ _ _
                _ = 4 * 2 ^ a := Nat.mul_comm _ _
            rw [h4a]; ac_rfl
          rw [hA, hB]
          omega
        rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)]

/-- **Track G (`No-Go #18`) Composite-`u_i` Modular Escape**:
    Unlike `u_i = 1`, for ANY `r ≥ 1` and ANY `a ≥ 1`, there exists an odd `u_i < 2^a` and `u_next ≥ 1`
    solving `3^r * u_i - 1 = 2 * (2^{a-1} * u_next - 1)`, bypassing 2-log `Log23IrrationalityMeasure`. -/
theorem nogo18_composite_u_modular_escape (r a : Nat) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ u_i u_next : Nat, u_i % 2 = 1 ∧ 1 ≤ u_i ∧ u_i < 2 ^ a ∧ 1 ≤ u_next ∧
      3 ^ r * u_i - 1 = 2 * (2 ^ (a - 1) * u_next - 1) := by
  have _ := hr
  obtain ⟨inv3, _, h3inv⟩ := s17_inv3_mod_pow2 a ha
  have h2a_ge2 : 2 ≤ 2 ^ a :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha)
  have hpow_inv : (3 ^ r * inv3 ^ r) % 2 ^ a = 1 := by
    rw [← Nat.mul_pow]
    have hmod : ∀ r' : Nat, (3 * inv3) ^ r' % 2 ^ a = 1 := by
      intro r'
      induction r' with
      | zero => simp [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ a)]
      | succ r' ih =>
        rw [Nat.pow_succ, Nat.mul_mod, ih, h3inv, Nat.one_mul, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ a)]
    simpa using hmod r
  let u_i := (inv3 ^ r * (2 ^ a - 1)) % 2 ^ a
  have hu_lt : u_i < 2 ^ a := Nat.mod_lt _ (s17_pow2_pos a)
  have hmod_neg1 : (3 ^ r * u_i) % 2 ^ a = 2 ^ a - 1 := by
    dsimp only [u_i]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hassoc : 3 ^ r * (inv3 ^ r * (2 ^ a - 1)) = (3 ^ r * inv3 ^ r) * (2 ^ a - 1) := by ac_rfl
    rw [hassoc, Nat.mul_mod, hpow_inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hu_odd : u_i % 2 = 1 := by
    have h2_dvd : 2 ∣ 2 ^ a := by
      have : a = (a - 1) + 1 := by omega
      refine ⟨2 ^ (a - 1), ?_⟩; (conv => lhs; rw [this, Nat.pow_succ]); ac_rfl
    have hmod2 : (3 ^ r * u_i) % 2 = (2 ^ a - 1) % 2 := by
      rw [← Nat.mod_mod_of_dvd (3 ^ r * u_i) h2_dvd, hmod_neg1]
    have h3odd := s17_pow3_odd r
    have hmul2 : (3 ^ r * u_i) % 2 = ((3 ^ r % 2) * (u_i % 2)) % 2 := Nat.mul_mod _ _ 2
    rw [h3odd] at hmul2
    omega
  have hu_pos : 1 ≤ u_i := by omega
  have h2a_split : 2 ^ a = 2 * 2 ^ (a - 1) := by
    have : a = (a - 1) + 1 := by omega
    (conv => lhs; rw [this, Nat.pow_succ]); ac_rfl
  have hdiv_3u : 3 ^ r * u_i = 2 ^ a * (3 ^ r * u_i / 2 ^ a) + (2 ^ a - 1) := by
    have := (Nat.div_add_mod (3 ^ r * u_i) (2 ^ a)).symm
    rw [hmod_neg1] at this
    exact this
  let q := 3 ^ r * u_i / 2 ^ a
  let u_next := q + 1
  refine ⟨u_i, u_next, hu_odd, hu_pos, hu_lt, Nat.succ_le_succ (Nat.zero_le q), ?_⟩
  have hL : 3 ^ r * u_i - 1 = 2 * (2 ^ (a - 1) * (q + 1) - 1) := by
    have h2pos : 1 ≤ 2 ^ (a - 1) := s17_pow2_pos (a - 1)
    have hq_eq : 2 ^ a * q = 2 * (2 ^ (a - 1) * q) := by rw [h2a_split]; ac_rfl
    have hdiv' : 3 ^ r * u_i = 2 * (2 ^ (a - 1) * q) + (2 * 2 ^ (a - 1) - 1) := by
      have ht : 3 ^ r * u_i = 2 ^ a * q + (2 ^ a - 1) := hdiv_3u
      rw [hq_eq, h2a_split] at ht
      exact ht
    let p := 2 ^ (a - 1) * q
    have hdiv'' : 3 ^ r * u_i = 2 * p + (2 * 2 ^ (a - 1) - 1) := hdiv'
    have h1 : 2 ^ (a - 1) * (q + 1) = p + 2 ^ (a - 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have hL' : 3 ^ r * u_i - 1 = 2 * (p + 2 ^ (a - 1) - 1) := by
      rw [hdiv'']
      omega
    rw [h1]
    exact hL'
  exact hL

/-- Helper: `NeverBelow` over a finite horizon `[0..L]` for `T` (`3n+1`) and `TMinus` (`3n-1`). -/
def NeverBelowHorizon (L n : Nat) : Prop :=
  ∀ t : Nat, t ≤ L → n ≤ iterT t n

def NeverBelowMinusHorizon (L n : Nat) : Prop :=
  ∀ t : Nat, t ≤ L → n ≤ iterTMinus t n

private def checkNeverBelowAux (L cur n0 : Nat) : Bool :=
  match L with
  | 0 => decide (n0 ≤ cur)
  | L' + 1 => decide (n0 ≤ cur) && checkNeverBelowAux L' (T cur) n0

private theorem checkNeverBelowAux_spec (L cur n0 : Nat) :
    checkNeverBelowAux L cur n0 = true → ∀ t : Nat, t ≤ L → n0 ≤ iterT t cur := by
  induction L generalizing cur with
  | zero =>
    intro h t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simpa [checkNeverBelowAux, iterT] using h
  | succ L ih =>
    intro h t ht
    simp only [checkNeverBelowAux, Bool.and_eq_true, decide_eq_true_eq] at h
    cases t with
    | zero => simpa [iterT] using h.1
    | succ t' => simpa [iterT] using ih (T cur) h.2 t' (by omega)

private def checkNeverBelowMinusAux (L cur n0 : Nat) : Bool :=
  match L with
  | 0 => decide (n0 ≤ cur)
  | L' + 1 => decide (n0 ≤ cur) && checkNeverBelowMinusAux L' (TMinus cur) n0

private theorem checkNeverBelowMinusAux_spec (L cur n0 : Nat) :
    checkNeverBelowMinusAux L cur n0 = true → ∀ t : Nat, t ≤ L → n0 ≤ iterTMinus t cur := by
  induction L generalizing cur with
  | zero =>
    intro h t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simpa [checkNeverBelowMinusAux, iterTMinus] using h
  | succ L ih =>
    intro h t ht
    simp only [checkNeverBelowMinusAux, Bool.and_eq_true, decide_eq_true_eq] at h
    cases t with
    | zero => simpa [iterTMinus] using h.1
    | succ t' => simpa [iterTMinus] using ih (TMinus cur) h.2 t' (by omega)

private theorem s17_oddCount_add (a b n : Nat) :
    oddCount (a + b) n = oddCount a n + oddCount b (iterT a n) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih]
    simp only [parity, s17_iterT_add]
    omega

private theorem checkNeverBelow_split {a b n : Nat}
    (ha : ∀ t, t ≤ a → n ≤ iterT t n)
    (hb : ∀ t, t ≤ b → n ≤ iterT t (iterT a n)) :
    ∀ t, t ≤ a + b → n ≤ iterT t n := by
  intro t ht
  by_cases hta : t ≤ a
  · exact ha t hta
  · have hsplit : t = a + (t - a) := by omega
    rw [hsplit, s17_iterT_add]
    exact hb (t - a) (by omega)

set_option exponentiation.threshold 512 in
/-- **Track G (`No-Go #18`) Tunable-`u_i` Positive-Entropy `NeverBelow` Realizations (`45G` §3.1 + REPAIRED `3n-1`)**:
    1. `L_100` (`{1^{100}0, 1^{101}0}^*`, `L=304, S=301`, `302`-bit `n₀`);
    2. Growing `1`-run (`r_i = i + 2, e_i = 1`, `L=75, S=65`, `75`-bit `n₀`);
    3. **REPAIRED** `3n-1` `31`-bit realization (`1^{10}0 + 1^{11}0 + 1^{10}0`, `L=34, S=31`, `1396073473`);
    4. **REPAIRED** `3n-1` `32`-bit realization (`(1^{10}0)^3`, `L=33, S=30`, `3801506817`). -/
theorem nogo18_tunable_u_neverBelow_realizations :
    let nL100 := 4735222490770049519422229511914624727313604525825245680692796870961877995414458107422572543
    let nGrow := 19945252182334865891419
    let n31 := 1396073473
    let n32 := 3801506817
    (2 ^ 301 ≤ nL100 ∧ nL100 < 2 ^ 302 ∧ NeverBelowHorizon 304 nL100 ∧ oddCount 304 nL100 = 301) ∧
    (2 ^ 74 ≤ nGrow ∧ nGrow < 2 ^ 75 ∧ NeverBelowHorizon 75 nGrow ∧ oddCount 75 nGrow = 65) ∧
    (2 ^ 30 ≤ n31 ∧ n31 < 2 ^ 31 ∧ NeverBelowMinusHorizon 34 n31 ∧ oddCountMinus 34 n31 = 31) ∧
    (2 ^ 31 ≤ n32 ∧ n32 < 2 ^ 32 ∧ NeverBelowMinusHorizon 33 n32 ∧ oddCountMinus 33 n32 = 30) := by
  intro nL100 nGrow n31 n32
  have hL100_lo : 2 ^ 301 ≤ nL100 := by
    have h150 : (2 : Nat) ^ 150 * 2 ^ 151 ≤ nL100 := by decide
    have h301 : (2 : Nat) ^ 301 = 2 ^ 150 * 2 ^ 151 := Nat.pow_add 2 150 151
    rw [h301]; exact h150
  have hL100_hi : nL100 < 2 ^ 302 := by
    have h151 : nL100 < (2 : Nat) ^ 151 * 2 ^ 151 := by decide
    have h302 : (2 : Nat) ^ 302 = 2 ^ 151 * 2 ^ 151 := Nat.pow_add 2 151 151
    rw [h302]; exact h151
  have hL100_nb : NeverBelowHorizon 304 nL100 := by
    let x1 := iterT 76 nL100
    let x2 := iterT 76 x1
    let x3 := iterT 76 x2
    have hx1 : x1 = iterT 76 nL100 := rfl
    have hx2 : x2 = iterT 152 nL100 := by dsimp only [x2, x1]; rw [← s17_iterT_add]
    have hx3 : x3 = iterT 228 nL100 := by dsimp only [x3]; rw [hx2, ← s17_iterT_add]
    have h0 : ∀ t ≤ 76, nL100 ≤ iterT t nL100 := checkNeverBelowAux_spec 76 nL100 nL100 (by decide)
    have h1 : ∀ t ≤ 76, nL100 ≤ iterT t (iterT 76 nL100) := by
      rw [← hx1]; exact checkNeverBelowAux_spec 76 x1 nL100 (by decide)
    have h2 : ∀ t ≤ 76, nL100 ≤ iterT t (iterT 152 nL100) := by
      rw [← hx2]; exact checkNeverBelowAux_spec 76 x2 nL100 (by decide)
    have h3 : ∀ t ≤ 76, nL100 ≤ iterT t (iterT 228 nL100) := by
      rw [← hx3]; exact checkNeverBelowAux_spec 76 x3 nL100 (by decide)
    have h01 := checkNeverBelow_split h0 h1
    have h012 := checkNeverBelow_split h01 h2
    exact checkNeverBelow_split h012 h3
  have hL100_odd : oddCount 304 nL100 = 301 := by
    let x1 := iterT 76 nL100
    let x2 := iterT 76 x1
    let x3 := iterT 76 x2
    have hx1 : x1 = iterT 76 nL100 := rfl
    have hx2 : x2 = iterT 152 nL100 := by dsimp only [x2, x1]; rw [← s17_iterT_add]
    have hx3 : x3 = iterT 228 nL100 := by dsimp only [x3]; rw [hx2, ← s17_iterT_add]
    have hsplit : (304 : Nat) = 76 + 76 + 76 + 76 := rfl
    rw [hsplit, s17_oddCount_add, s17_oddCount_add, s17_oddCount_add, ← hx1, ← hx2, ← hx3]
    have c0 : oddCount 76 nL100 = 76 := by decide
    have c1 : oddCount 76 x1 = 75 := by decide
    have c2 : oddCount 76 x2 = 75 := by decide
    have c3 : oddCount 76 x3 = 75 := by decide
    rw [c0, c1, c2, c3]
  refine ⟨⟨hL100_lo, hL100_hi, hL100_nb, hL100_odd⟩,
          ⟨by decide, by decide, checkNeverBelowAux_spec 75 _ _ (by decide), by decide⟩,
          ⟨by decide, by decide, checkNeverBelowMinusAux_spec 34 _ _ (by decide), by decide⟩,
          ⟨by decide, by decide, checkNeverBelowMinusAux_spec 33 _ _ (by decide), by decide⟩⟩

/-! ## Section 2: `No-Go #19` (`45H` §§1–3 — Berg–Meinardus `ℓ^2` & Algebraic Core, REPAIRED) -/

private def iterMap (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterMap f k (f n)

private theorem iterMap_succ_right (f : Nat → Nat) (k n : Nat) :
    iterMap f (k + 1) n = f (iterMap f k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simpa [iterMap] using ih (f n)

private theorem iterMap_add (f : Nat → Nat) (a b n : Nat) :
    iterMap f (a + b) n = iterMap f b (iterMap f a n) := by
  induction a generalizing n with
  | zero => simp [iterMap]
  | succ a ih => rw [Nat.succ_add, iterMap, iterMap, ih]

private theorem iterMap_pos {f : Nat → Nat} (hf_pos : ∀ n, 1 ≤ n → 1 ≤ f n)
    (k : Nat) {n : Nat} (hn : 1 ≤ n) : 1 ≤ iterMap f k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (hf_pos n hn)

private theorem iterMap_pow2_mul {f : Nat → Nat} (hf2 : ∀ n, 1 ≤ n → f (2 * n) = n)
    (k : Nat) {n : Nat} (hn : 1 ≤ n) : iterMap f k (2 ^ k * n) = n := by
  induction k with
  | zero => simp [iterMap]
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k * n := Nat.mul_pos (s17_pow2_pos k) hn
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, iterMap, hf2 _ hpos]
    exact ih

private def qPow (a : QRatPlus) : Nat → QRatPlus
  | 0 => qOne
  | k + 1 => qMul a (qPow a k)

private theorem qPow_pos {a : QRatPlus} (ha : 0 < a.num) (k : Nat) : 0 < (qPow a k).num := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ha ih

private theorem qPow_le_one {a : QRatPlus} (ha : qLe a qOne) (k : Nat) :
    qLe (qPow a k) qOne := by
  induction k with
  | zero => simp [qPow, qLe, qOne]
  | succ k ih =>
    rw [qPow]
    exact qLe_trans (qMul_le_qMul_left ih) (by simpa [qMul, qOne] using ha)

private theorem qOne_lt_qPow {a : QRatPlus} (ha : qLt qOne a) {p : Nat} (hp : 1 ≤ p) :
    qLt qOne (qPow a p) := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases hp0 : p = 0
    · subst hp0; simpa [qPow, qMul, qOne, qLt] using ha
    · have ih' := ih (by omega)
      rw [qPow]
      unfold qLt qMul qOne at *
      dsimp only at ha ih' ⊢
      have h1 : 1 * (a.den * (qPow a p).den) < a.num * (qPow a p).num := by
        have : a.den * (qPow a p).den < a.num * (qPow a p).num := by
          have ha'' : a.den < a.num := by omega
          have hp' : (qPow a p).den < (qPow a p).num := by omega
          exact Nat.mul_lt_mul_of_lt_of_lt ha'' hp'
        omega
      simpa using h1

private theorem qOne_le_qPow {a : QRatPlus} (ha : qLt qOne a) (k : Nat) :
    qLe qOne (qPow a k) := by
  cases k with
  | zero => simp [qPow, qLe, qOne]
  | succ k' => exact Nat.le_of_lt (qOne_lt_qPow ha (by omega))

private theorem list_nodup_of_strict_inc {g : Nat → Nat}
    (hinc : ∀ i j, i < j → g i < g j) :
    ∀ K : Nat, ((List.range K).map g).Nodup := by
  intro K
  suffices h : ∀ a b : Nat, ((List.range b).map (fun i => g (a + i))).Nodup ∧
      ∀ z ∈ (List.range b).map (fun i => g (a + i)), g a ≤ z by
    simpa using (h 0 K).1
  intro a b
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    have hmap : ∀ (b' : Nat) (F : Nat → Nat),
        (List.range (b' + 1)).map F = F 0 :: (List.range b').map (fun i => F (i + 1)) := by
      intro b'
      induction b' with
      | zero => intro F; rfl
      | succ b' ihb =>
        intro F
        rw [List.range_succ, List.map_append, ihb F, List.range_succ, List.map_append]
        simp
    rw [hmap b (fun i => g (a + i))]
    have hmap_eq : (List.range b).map (fun x => g (a + (x + 1))) =
        (List.range b).map (fun x => g ((a + 1) + x)) := by
      congr 1; funext x; rw [Nat.add_assoc, Nat.add_comm 1 x]
    rw [hmap_eq]
    obtain ⟨hnd, hge⟩ := ih (a + 1)
    rw [List.Nodup, List.pairwise_cons]
    refine ⟨⟨?_, hnd⟩, fun z hz => ?_⟩
    · intro z hz heq
      have hge1 := hge z hz
      have hlt := hinc a (a + 1) (by omega)
      rw [Nat.add_zero] at heq
      omega
    · rcases List.mem_cons.mp hz with rfl | hrest
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (hinc a (a + 1) (by omega)) (hge z hrest))

/-- **Track H (`No-Go #19`) Repaired Pure-`Init` Berg–Meinardus `ℓ^2(ℕ_{≥ 1})` Eigenfunction Triviality**:
    For ANY map `f : Nat → Nat` with `f (2 * n) = n` and `1 ≤ n → 1 ≤ f n`, any eigenfunction
    magnitude-squared `hSq : Nat → QRatPlus` satisfying `hSq (f n) = lamSq * hSq n` (`lamSq > 0`)
    and `ℓ^2`-summability (`∃ B, ∀ xs, xs.Nodup → (∀ x ∈ xs, 1 ≤ x) → ∑_{x ∈ xs} hSq x ≤ B`)
    MUST vanish identically (`hSq n₀ = 0` for all `n₀ ≥ 1`):
    - If `lamSq ≤ 1`: along the `Nodup` backward dyadic tower `{2^k * n₀ | k ≥ 0}`;
    - If `lamSq > 1`: splitting explicitly into (a) non-repeating/divergent orbits `{f^k(n₀)}`
      AND (b) **repaired preperiodic/cyclic orbits** (`f^{N+p}(n₀) = f^N(n₀)` with `p ≥ 1`). -/
theorem nogo19_berg_meinardus_l2_trivial
    {f : Nat → Nat} (hf_pos : ∀ n, 1 ≤ n → 1 ≤ f n) (hf_even : ∀ n, 1 ≤ n → f (2 * n) = n)
    {hSq : Nat → QRatPlus} {lamSq : QRatPlus} (hlam_pos : 0 < lamSq.num)
    (heig : ∀ n, 1 ≤ n → qEq (hSq (f n)) (qMul lamSq (hSq n)))
    (hl2 : ∃ B : QRatPlus, ∀ xs : List Nat, xs.Nodup → (∀ x ∈ xs, 1 ≤ x) →
      qLe (qSum (xs.map hSq)) B) :
    ∀ n₀ : Nat, 1 ≤ n₀ → (hSq n₀).num = 0 := by
  have heig_iter : ∀ k n : Nat, 1 ≤ n → qEq (hSq (iterMap f k n)) (qMul (qPow lamSq k) (hSq n)) := by
    intro k
    induction k with
    | zero =>
      intro n _
      simp [iterMap, qPow, qEq, qMul, qOne]
    | succ k ih =>
      intro n hn
      rw [iterMap_succ_right, qPow]
      have hpos : 1 ≤ iterMap f k n := iterMap_pos hf_pos k hn
      have h1 := heig (iterMap f k n) hpos
      have h2 := ih n hn
      unfold qEq qMul at *
      -- `hSq (f y) = lamSq * hSq y` and `hSq y = lamSq^k * hSq n`
      have hmul : (hSq (f (iterMap f k n))).num * ((lamSq.den * (qPow lamSq k).den) * (hSq n).den) *
          (hSq (iterMap f k n)).den =
          ((lamSq.num * (qPow lamSq k).num) * (hSq n).num) * (hSq (f (iterMap f k n))).den *
          (hSq (iterMap f k n)).den := by
        calc
          (hSq (f (iterMap f k n))).num * ((lamSq.den * (qPow lamSq k).den) * (hSq n).den) *
              (hSq (iterMap f k n)).den
            = (hSq (f (iterMap f k n))).num * (lamSq.den * (hSq (iterMap f k n)).den) *
                ((qPow lamSq k).den * (hSq n).den) := by ac_rfl
          _ = (lamSq.num * (hSq (iterMap f k n)).num * (hSq (f (iterMap f k n))).den) *
                ((qPow lamSq k).den * (hSq n).den) := by rw [h1]
          _ = lamSq.num * ((hSq (iterMap f k n)).num * ((qPow lamSq k).den * (hSq n).den)) *
                (hSq (f (iterMap f k n))).den := by ac_rfl
          _ = lamSq.num * ((qPow lamSq k).num * (hSq n).num * (hSq (iterMap f k n)).den) *
                (hSq (f (iterMap f k n))).den := by rw [h2]
          _ = ((lamSq.num * (qPow lamSq k).num) * (hSq n).num) * (hSq (f (iterMap f k n))).den *
                (hSq (iterMap f k n)).den := by ac_rfl
      exact s17_le_of_mul_le_mul_right (Nat.le_of_eq hmul) (hSq (iterMap f k n)).den_pos |> fun hle =>
        Nat.le_antisymm hle (s17_le_of_mul_le_mul_right (Nat.le_of_eq hmul.symm) (hSq (iterMap f k n)).den_pos)
  rcases hl2 with ⟨B, hB⟩
  intro n₀ hn₀
  apply Classical.byContradiction
  intro hnz
  have hpos_n0 : 0 < (hSq n₀).num := Nat.pos_of_ne_zero hnz
  by_cases hlam_le : qLe lamSq qOne
  · -- Case `|λ| ≤ 1`: use `xs = [2^0 * n₀, ..., 2^(K-1) * n₀]`
    let K := B.num * (hSq n₀).den + 1
    let g : Nat → Nat := fun k => 2 ^ k * n₀
    have hg_inc : ∀ i j, i < j → g i < g j := by
      intro i j hij
      dsimp only [g]
      have h2lt : 2 ^ i < 2 ^ j := by
        have h1 : 2 ^ i < 2 ^ (i + 1) := by rw [Nat.pow_succ]; have := s17_pow2_pos i; omega
        exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hij)
      exact Nat.mul_lt_mul_of_pos_right h2lt (by omega)
    let xs := (List.range K).map g
    have hnd : xs.Nodup := list_nodup_of_strict_inc hg_inc K
    have hpos_xs : ∀ x ∈ xs, 1 ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
      exact Nat.mul_pos (s17_pow2_pos k) hn₀
    have hbound := hB xs hnd hpos_xs
    have hall : ∀ y ∈ xs.map hSq, qLe (hSq n₀) y := by
      intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
      have hxk : iterMap f k (g k) = n₀ := iterMap_pow2_mul hf_even k hn₀
      have heq := heig_iter k (g k) (Nat.mul_pos (s17_pow2_pos k) hn₀)
      rw [hxk] at heq
      have hq1 : qLe (qMul (qPow lamSq k) (hSq (g k))) (qMul qOne (hSq (g k))) := by
        unfold qLe qMul qOne at *
        have hpow_le := qPow_le_one hlam_le k
        unfold qLe qOne at hpow_le
        have h1 := Nat.mul_le_mul_right ((hSq (g k)).num * (hSq (g k)).den) hpow_le
        calc
          (qPow lamSq k).num * (hSq (g k)).num * (1 * (hSq (g k)).den)
            = (qPow lamSq k).num * 1 * ((hSq (g k)).num * (hSq (g k)).den) := by ac_rfl
          _ ≤ 1 * (qPow lamSq k).den * ((hSq (g k)).num * (hSq (g k)).den) := h1
          _ = 1 * (hSq (g k)).num * ((qPow lamSq k).den * (hSq (g k)).den) := by ac_rfl
      have hle_n0 : qLe (hSq n₀) (qMul (qPow lamSq k) (hSq (g k))) := by
        unfold qLe; unfold qEq at heq; omega
      have hq1' : qLe (qMul qOne (hSq (g k))) (hSq (g k)) := by
        unfold qLe qMul qOne; simp
      exact qLe_trans hle_n0 (qLe_trans hq1 hq1')
    have hsum := qSum_ge_of_all hall
    have hlen : (xs.map hSq).length = K := by simp [xs]
    rw [hlen] at hsum
    have hcontra := qLe_trans hsum hbound
    unfold qLe at hcontra
    have h1 : K ≤ K * (hSq n₀).num := Nat.le_mul_of_pos_right K hpos_n0
    have h2 : K * B.den ≤ (K * (hSq n₀).num) * B.den := Nat.mul_le_mul_right B.den h1
    have h3 : B.num * (hSq n₀).den * 1 ≤ B.num * (hSq n₀).den * B.den :=
      Nat.mul_le_mul_left _ B.den_pos
    have hK_eq : K = B.num * (hSq n₀).den + 1 := rfl
    have h4 : B.num * (hSq n₀).den * B.den < K * B.den := by
      rw [hK_eq, Nat.add_mul, Nat.one_mul]
      have := B.den_pos
      omega
    have h5 : (xs.map hSq).length * (hSq n₀).num * B.den ≤ B.num * (hSq n₀).den := by
      simpa [hlen] using hcontra
    rw [hlen] at h5
    have h6 : (K * (hSq n₀).num) * B.den ≤ B.num * (hSq n₀).den * B.den := by
      calc
        (K * (hSq n₀).num) * B.den ≤ B.num * (hSq n₀).den := h5
        _ = B.num * (hSq n₀).den * 1 := (Nat.mul_one _).symm
        _ ≤ B.num * (hSq n₀).den * B.den := h3
    omega
  · -- Case `|λ| > 1`: split on whether `k ↦ iterMap f k n₀` is injective or preperiodic/cyclic!
    have hlam_gt : qLt qOne lamSq := by
      unfold qLt qOne; unfold qLe qOne at hlam_le; omega
    by_cases hpre : ∃ i j : Nat, i < j ∧ iterMap f i n₀ = iterMap f j n₀
    · -- **Repaired preperiodic / cyclic subcase**: `f^j(n₀) = f^i(n₀)` (`p = j - i ≥ 1`)
      rcases hpre with ⟨i, j, hij, heq_ij⟩
      let p := j - i
      have hp : 1 ≤ p := by omega
      have hj_eq : j = i + p := by omega
      let x := iterMap f i n₀
      have hx_pos : 1 ≤ x := iterMap_pos hf_pos i hn₀
      have hcyc : iterMap f p x = x := by
        dsimp only [x]
        rw [← iterMap_add, ← hj_eq, ← heq_ij]
      have heig_p := heig_iter p x hx_pos
      rw [hcyc] at heig_p
      have hpow_gt : qLt qOne (qPow lamSq p) := qOne_lt_qPow hlam_gt hp
      -- `hSq x = lamSq^p * hSq x` with `lamSq^p > 1` forces `(hSq x).num = 0`:
      have hx0 : (hSq x).num = 0 := by
        unfold qEq qMul at heig_p
        unfold qLt qOne at hpow_gt
        dsimp only at hpow_gt heig_p
        apply Classical.byContradiction
        intro hxz
        have hxp : 0 < (hSq x).num := Nat.pos_of_ne_zero hxz
        have hpow_gt' : (qPow lamSq p).den < (qPow lamSq p).num := by omega
        have hlt1 : (hSq x).num * ((qPow lamSq p).den * (hSq x).den) <
            (hSq x).num * ((qPow lamSq p).num * (hSq x).den) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hpow_gt' (hSq x).den_pos) hxp
        have hR : (hSq x).num * ((qPow lamSq p).num * (hSq x).den) =
            (qPow lamSq p).num * (hSq x).num * (hSq x).den := by ac_rfl
        omega
      have heig_i := heig_iter i n₀ hn₀
      unfold qEq qMul at heig_i
      change (hSq x).num * ((qPow lamSq i).den * (hSq n₀).den) =
        (qPow lamSq i).num * (hSq n₀).num * (hSq x).den at heig_i
      rw [hx0, Nat.zero_mul] at heig_i
      have hpow_pos := qPow_pos hlam_pos i
      have hmul_pos : 0 < (qPow lamSq i).num * (hSq n₀).num * (hSq x).den :=
        Nat.mul_pos (Nat.mul_pos hpow_pos hpos_n0) (hSq x).den_pos
      omega
    · -- Divergent / injective orbit subcase: `∀ i j, i < j → iterMap f i n₀ ≠ iterMap f j n₀`
      let K := B.num * (hSq n₀).den + 1
      let xs := (List.range K).map (fun k => iterMap f k n₀)
      have hnd : xs.Nodup := by
        dsimp only [xs]
        suffices h : ∀ a b : Nat, ((List.range b).map (fun i => iterMap f (a + i) n₀)).Nodup by
          simpa using h 0 K
        intro a b
        induction b generalizing a with
        | zero => simp
        | succ b ih =>
        have hmap : ∀ (b' : Nat) (F : Nat → Nat),
            (List.range (b' + 1)).map F = F 0 :: (List.range b').map (fun i => F (i + 1)) := by
          intro b'
          induction b' with
          | zero => intro F; rfl
          | succ b' ihb =>
            intro F
            rw [List.range_succ, List.map_append, ihb F, List.range_succ, List.map_append]
            simp
        rw [hmap b (fun i => iterMap f (a + i) n₀)]
        have hmap_eq : (List.range b).map (fun x => iterMap f (a + (x + 1)) n₀) =
            (List.range b).map (fun x => iterMap f ((a + 1) + x) n₀) := by
          congr 1; funext x; rw [Nat.add_assoc, Nat.add_comm 1 x]
        rw [hmap_eq]
        rw [List.Nodup, List.pairwise_cons]
        refine ⟨?_, ih (a + 1)⟩
        intro z hz heq
        rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
        rw [Nat.add_zero] at heq
        exact hpre ⟨a, (a + 1) + i, by omega, heq⟩
      have hpos_xs : ∀ x ∈ xs, 1 ≤ x := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
        exact iterMap_pos hf_pos k hn₀
      have hbound := hB xs hnd hpos_xs
      have hall : ∀ y ∈ xs.map hSq, qLe (hSq n₀) y := by
        intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨x, hx, rfl⟩
        rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
        have heq := heig_iter k n₀ hn₀
        have hpow_ge := qOne_le_qPow hlam_gt k
        have hq1 : qLe (qMul qOne (hSq n₀)) (qMul (qPow lamSq k) (hSq n₀)) := by
          unfold qLe qMul qOne at *
          have h1 := Nat.mul_le_mul_right ((hSq n₀).num * (hSq n₀).den) hpow_ge
          calc
            1 * (hSq n₀).num * ((qPow lamSq k).den * (hSq n₀).den)
              = 1 * (qPow lamSq k).den * ((hSq n₀).num * (hSq n₀).den) := by ac_rfl
            _ ≤ (qPow lamSq k).num * 1 * ((hSq n₀).num * (hSq n₀).den) := h1
            _ = (qPow lamSq k).num * (hSq n₀).num * (1 * (hSq n₀).den) := by ac_rfl
        have hq0 : qLe (hSq n₀) (qMul qOne (hSq n₀)) := by
          unfold qLe qMul qOne; simp
        have hle_fk : qLe (qMul (qPow lamSq k) (hSq n₀)) (hSq (iterMap f k n₀)) := by
          unfold qLe; unfold qEq at heq; omega
        exact qLe_trans hq0 (qLe_trans hq1 hle_fk)
      have hsum := qSum_ge_of_all hall
      have hlen : (xs.map hSq).length = K := by simp [xs]
      rw [hlen] at hsum
      have hcontra := qLe_trans hsum hbound
      unfold qLe at hcontra
      have h1 : K ≤ K * (hSq n₀).num := Nat.le_mul_of_pos_right K hpos_n0
      have h2 : K * B.den ≤ (K * (hSq n₀).num) * B.den := Nat.mul_le_mul_right B.den h1
      have h3 : B.num * (hSq n₀).den * 1 ≤ B.num * (hSq n₀).den * B.den :=
        Nat.mul_le_mul_left _ B.den_pos
      have hK_eq : K = B.num * (hSq n₀).den + 1 := rfl
      have h4 : B.num * (hSq n₀).den * B.den < K * B.den := by
        rw [hK_eq, Nat.add_mul, Nat.one_mul]
        have := B.den_pos
        omega
      have h5 : K * (hSq n₀).num * B.den ≤ B.num * (hSq n₀).den := by
        simpa [hlen] using hcontra
      have h6 : (K * (hSq n₀).num) * B.den ≤ B.num * (hSq n₀).den * B.den := by
        calc
          (K * (hSq n₀).num) * B.den ≤ B.num * (hSq n₀).den := h5
          _ = B.num * (hSq n₀).den * 1 := (Nat.mul_one _).symm
          _ ≤ B.num * (hSq n₀).den * B.den := h3
      omega

/-- **Track H (`No-Go #19`) Identical `ℓ^2` Eigenfunction Triviality Across `3n+1`, `3n-1`, and `5n+1`**:
    `T`, `TMinus`, and `T5` all satisfy `f(2n) = n` and `1 ≤ n → 1 ≤ f n`, so Berg–Meinardus
    `ℓ^2` uniqueness holds identically for all three maps regardless of `E_div = ∅`. -/
theorem nogo19_berg_meinardus_triple_maps
    {hSq : Nat → QRatPlus} {lamSq : QRatPlus} (hlam_pos : 0 < lamSq.num)
    (hl2 : ∃ B : QRatPlus, ∀ xs : List Nat, xs.Nodup → (∀ x ∈ xs, 1 ≤ x) →
      qLe (qSum (xs.map hSq)) B) :
    ((∀ n, 1 ≤ n → qEq (hSq (T n)) (qMul lamSq (hSq n))) → ∀ n₀, 1 ≤ n₀ → (hSq n₀).num = 0) ∧
    ((∀ n, 1 ≤ n → qEq (hSq (TMinus n)) (qMul lamSq (hSq n))) → ∀ n₀, 1 ≤ n₀ → (hSq n₀).num = 0) ∧
    ((∀ n, 1 ≤ n → qEq (hSq (T5 n)) (qMul lamSq (hSq n))) → ∀ n₀, 1 ≤ n₀ → (hSq n₀).num = 0) := by
  have hT_pos : ∀ n, 1 ≤ n → 1 ≤ T n := fun _ hn => T_pos hn
  have hTm_pos : ∀ n, 1 ≤ n → 1 ≤ TMinus n := by
    intro n hn; unfold TMinus; split <;> omega
  have hT5_pos : ∀ n, 1 ≤ n → 1 ≤ T5 n := by
    intro n hn; unfold T5; split <;> omega
  refine ⟨fun h => nogo19_berg_meinardus_l2_trivial hT_pos (fun n _ => T_even n) hlam_pos h hl2,
          fun h => nogo19_berg_meinardus_l2_trivial hTm_pos (fun n _ => s17_TMinus_even n) hlam_pos h hl2,
          fun h => nogo19_berg_meinardus_l2_trivial hT5_pos (fun n _ => s17_T5_even n) hlam_pos h hl2⟩

/-- Cyclotomic ring `ℤ[ω]` (`ω^3 = 1, 1 + ω + ω^2 = 0`), represented as `(a, b) ↦ a + b * ω`. -/
private def zOmegaMul (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

private def zOmegaPow (x : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => zOmegaMul x (zOmegaPow x n)

private def zOmegaSum3 (m : Nat) : Int × Int :=
  let w := (0, 1)
  let p1 := zOmegaPow w m
  let p2 := zOmegaPow w (2 * m)
  (1 + p1.1 + p2.1, p1.2 + p2.2)

/-- Cyclotomic ring `ℤ[ζ_5]` (`ζ_5^5 = 1, 1 + ζ_5 + ζ_5^2 + ζ_5^3 + ζ_5^4 = 0`). -/
private def z5Step (k : Nat) : Int × Int × Int × Int :=
  match k % 5 with
  | 0 => (1, 0, 0, 0)
  | 1 => (0, 1, 0, 0)
  | 2 => (0, 0, 1, 0)
  | 3 => (0, 0, 0, 1)
  | _ => (-1, -1, -1, -1)

private def z5Sum5 (m : Nat) : Int × Int × Int × Int :=
  let a := z5Step 0
  let b := z5Step m
  let c := z5Step (2 * m)
  let d := z5Step (3 * m)
  let e := z5Step (4 * m)
  (a.1 + b.1 + c.1 + d.1 + e.1,
   a.2.1 + b.2.1 + c.2.1 + d.2.1 + e.2.1,
   a.2.2.1 + b.2.2.1 + c.2.2.1 + d.2.2.1 + e.2.2.1,
   a.2.2.2 + b.2.2.2 + c.2.2.2 + d.2.2.2 + e.2.2.2)

/-- **Track H (`No-Go #19`) Cyclotomic Berg–Meinardus Series-Filter Identities (`45H` §3.3)**:
    For ALL `m : Nat`:
    - `ℤ[ω]` filter `(1/3) ∑_{j=0}^2 ω^{j(m+1)}` equals `(3, 0)` iff `m % 3 = 2` (`3n+1`: `2k+1 ↦ 3k+2`);
    - `ℤ[ω]` filter `(1/3) ∑_{j=0}^2 ω^{j(m+2)}` equals `(3, 0)` iff `m % 3 = 1` (`3n-1`: `2k+1 ↦ 3k+1`);
    - `ℤ[ζ_5]` filter `(1/5) ∑_{j=0}^4 ζ_5^{j(m+2)}` equals `(5, 0, 0, 0)` iff `m % 5 = 3` (`5n+1`: `2k+1 ↦ 5k+3`). -/
theorem nogo19_cyclotomic_series_filters (m : Nat) :
    (zOmegaSum3 (m + 1) = if m % 3 = 2 then (3, 0) else (0, 0)) ∧
    (zOmegaSum3 (m + 2) = if m % 3 = 1 then (3, 0) else (0, 0)) ∧
    (z5Sum5 (m + 2) = if m % 5 = 3 then (5, 0, 0, 0) else (0, 0, 0, 0)) := by
  have hz3 : ∀ r : Nat, zOmegaPow (0, 1) r =
      match r % 3 with | 0 => (1, 0) | 1 => (0, 1) | _ => (-1, -1) := by
    intro r
    induction r with
    | zero => decide
    | succ r ih =>
      rw [zOmegaPow, ih]
      rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with h | h | h
      · have h1 : (r + 1) % 3 = 1 := by omega
        simp [h, h1, zOmegaMul]
      · have h1 : (r + 1) % 3 = 2 := by omega
        simp [h, h1, zOmegaMul]
      · have h1 : (r + 1) % 3 = 0 := by omega
        simp [h, h1, zOmegaMul]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [zOmegaSum3]
    rw [hz3 (m + 1), hz3 (2 * (m + 1))]
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
    · have h1 : (m + 1) % 3 = 1 := by omega
      have h2 : (2 * (m + 1)) % 3 = 2 := by omega
      simp [h, h1, h2]
    · have h1 : (m + 1) % 3 = 2 := by omega
      have h2 : (2 * (m + 1)) % 3 = 1 := by omega
      simp [h, h1, h2]
    · have h1 : (m + 1) % 3 = 0 := by omega
      have h2 : (2 * (m + 1)) % 3 = 0 := by omega
      simp [h, h1, h2]
  · dsimp only [zOmegaSum3]
    rw [hz3 (m + 2), hz3 (2 * (m + 2))]
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
    · have h1 : (m + 2) % 3 = 2 := by omega
      have h2 : (2 * (m + 2)) % 3 = 1 := by omega
      simp [h, h1, h2]
    · have h1 : (m + 2) % 3 = 0 := by omega
      have h2 : (2 * (m + 2)) % 3 = 0 := by omega
      simp [h, h1, h2]
    · have h1 : (m + 2) % 3 = 1 := by omega
      have h2 : (2 * (m + 2)) % 3 = 2 := by omega
      simp [h, h1, h2]
  · dsimp only [z5Sum5, z5Step]
    rcases (by omega : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4) with
      h | h | h | h | h
    · have h1 : (m + 2) % 5 = 2 := by omega
      have h2 : (2 * (m + 2)) % 5 = 4 := by omega
      have h3 : (3 * (m + 2)) % 5 = 1 := by omega
      have h4 : (4 * (m + 2)) % 5 = 3 := by omega
      simp [h, h1, h2, h3, h4]
    · have h1 : (m + 2) % 5 = 3 := by omega
      have h2 : (2 * (m + 2)) % 5 = 1 := by omega
      have h3 : (3 * (m + 2)) % 5 = 4 := by omega
      have h4 : (4 * (m + 2)) % 5 = 2 := by omega
      simp [h, h1, h2, h3, h4]
    · have h1 : (m + 2) % 5 = 4 := by omega
      have h2 : (2 * (m + 2)) % 5 = 3 := by omega
      have h3 : (3 * (m + 2)) % 5 = 2 := by omega
      have h4 : (4 * (m + 2)) % 5 = 1 := by omega
      simp [h, h1, h2, h3, h4]
    · have h1 : (m + 2) % 5 = 0 := by omega
      have h2 : (2 * (m + 2)) % 5 = 0 := by omega
      have h3 : (3 * (m + 2)) % 5 = 0 := by omega
      have h4 : (4 * (m + 2)) % 5 = 0 := by omega
      simp [h, h1, h2, h3, h4]
    · have h1 : (m + 2) % 5 = 1 := by omega
      have h2 : (2 * (m + 2)) % 5 = 2 := by omega
      have h3 : (3 * (m + 2)) % 5 = 3 := by omega
      have h4 : (4 * (m + 2)) % 5 = 4 := by omega
      simp [h, h1, h2, h3, h4]

/-- **Track H (`No-Go #19`) Algebraic Singular-Value / Interpolant / `ℚ ∩ ℤ_{(2)}` Constraints (`45H` §§1–3)**:
    (1) `ℤ ⊆ CV` for any LSW-type interpolant (`g(n) = TZ n` and `g'(n) = 0` for all `n : Int`),
        and identically for `5n+1` (`T5(2k) = k`);
    (2) Exact `T_-(n) = -T(-n)` conjugacy (`TZ_neg_intertwine` / `iterTZ_neg_intertwine`);
    (3) Non-monotonicity / Rolle value bounds (`f(2k) = k < 3k+2 = f(2k+1) > k+1 = f(2k+2)`),
        giving `3*1+2 = 5` (`< 5063970/10^6`) and `3*20+2 = 62` (`< 62005493/10^6`), plus `T5`
        fixed-point separation (`T5(2k) = k < 2k` for `k ≥ 1`, `T5(2k+1) = 5k+3 > 2k+1`);
    (4) `ℚ ∩ ℤ_{(2)}` cycle separation (`1/5` period `3`, `5/7` period `4`, `1/13` period `4`). -/
theorem nogo19_algebraic_singular_and_rational_cycles :
    (∀ (g g' : Int → Int), (∀ n : Int, g n = TZ n) → (∀ n : Int, g' n = 0) →
      ∀ z : Int, ∃ c : Int, g' c = 0 ∧ g c = z) ∧
    (∀ (k : Nat) (x : Int), iterTZ k (-x) = -iterTZMinus k x) ∧
    (∀ k : Nat, T (2 * k) < T (2 * k + 1) ∧ T (2 * k + 2) < T (2 * k + 1)) ∧
    (∀ k : Nat, (1 ≤ k → T5 (2 * k) < 2 * k) ∧ 2 * k + 1 < T5 (2 * k + 1)) ∧
    (2 ^ 3 * 1 = 3 ^ 1 * 1 + 5 ∧ 2 ^ 4 * 5 = 3 ^ 2 * 5 + 35 ∧ 2 ^ 4 * 1 = 3 ^ 1 * 1 + 13) := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro g g' hg hg' z
    refine ⟨2 * z, hg' (2 * z), ?_⟩
    rw [hg (2 * z)]
    unfold TZ
    have h2 : (2 * z) % 2 = 0 := by omega
    simp [h2]
  · intro k x
    exact iterTZ_neg_intertwine k x
  · intro k
    have h1 : T (2 * k) = k := T_even k
    have h2 : T (2 * k + 1) = 3 * k + 2 := T_odd k
    have h3 : T (2 * k + 2) = k + 1 := by
      have : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [this, T_even]
    omega
  · intro k
    refine ⟨fun hk => ?_, ?_⟩
    · rw [s17_T5_even]; omega
    · rw [s17_T5_odd]; omega

/-! ## Section 3: `No-Go #20` (`45I` §§1–3 — Mahler / van der Put / Volkenborn Obstruction, REPAIRED) -/

/-- Exact `k`-bit Bernstein parity encoding `Φ_+(x, k) = ∑_{j=0}^{k-1} (iterTZ j x % 2) * 2^j`
    and its `3n-1` partner `Φ_-(x, k)` on `ℤ`. -/
def phiPlusPrefix (x : Int) : Nat → Nat
  | 0 => 0
  | k + 1 => phiPlusPrefix x k + (if iterTZ k x % 2 = 0 then 0 else 2 ^ k)

def phiMinusPrefix (x : Int) : Nat → Nat
  | 0 => 0
  | k + 1 => phiMinusPrefix x k + (if iterTZMinus k x % 2 = 0 then 0 else 2 ^ k)

/-- Pure-`Init` binomial coefficient `C(n, k)`. -/
def s17Choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => s17Choose n k + s17Choose n (k + 1)

private theorem s17Choose_zero_right (n : Nat) : s17Choose n 0 = 1 := by
  cases n <;> rfl

private theorem s17Choose_zero_succ (k : Nat) : s17Choose 0 (k + 1) = 0 := rfl

private theorem s17Choose_succ_succ (n k : Nat) :
    s17Choose (n + 1) (k + 1) = s17Choose n k + s17Choose n (k + 1) := rfl

private theorem s17Choose_gt : ∀ {n k : Nat}, n < k → s17Choose n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [s17Choose_succ_succ, s17Choose_gt (n := n) (k := k) (by omega),
      s17Choose_gt (n := n) (k := k + 1) (by omega)]
  | _, 0, h => by omega

private theorem s17Choose_self : ∀ n : Nat, s17Choose n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [s17Choose_succ_succ, s17Choose_self n, s17Choose_gt (n := n) (k := n + 1) (by omega)]

private theorem s17Choose_one_right : ∀ n : Nat, s17Choose n 1 = n
  | 0 => rfl
  | n + 1 => by
    rw [s17Choose_succ_succ, s17Choose_zero_right, s17Choose_one_right n]
    omega

/-- Fuel-based popcount `popcountNat n`. -/
def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n + 1 => popcountAux fuel ((n + 1) / 2) + (n + 1) % 2

def popcountNat (n : Nat) : Nat := popcountAux (n + 1) n

private theorem popcountAux_fuel_eq : ∀ fuel₁ fuel₂ n : Nat,
    n < fuel₁ → n < fuel₂ → popcountAux fuel₁ n = popcountAux fuel₂ n
  | 0, _, _, h1, _ => by omega
  | _, 0, _, _, h2 => by omega
  | _ + 1, _ + 1, 0, _, _ => rfl
  | fuel₁ + 1, fuel₂ + 1, n + 1, h1, h2 => by
    simp only [popcountAux]
    have hk1 : (n + 1) / 2 < fuel₁ := by omega
    have hk2 : (n + 1) / 2 < fuel₂ := by omega
    rw [popcountAux_fuel_eq fuel₁ fuel₂ ((n + 1) / 2) hk1 hk2]

/-- Fuel-based exact finite Bernstein inverse `Ψ_+(b)` numerator, representing `Ψ_+(b) = num / 3^{popcount(b)}`.
    Satisfies `Ψ_+(2k) = 2 Ψ_+(k)` (`psiPlusNum (2k) = 2 * psiPlusNum k`) and
    `Ψ_+(2k+1) = (2 Ψ_+(k) - 1)/3` (`psiPlusNum (2k+1) = 2 * psiPlusNum k - 3^{popcount(k)}`). -/
def psiPlusAux : Nat → Nat → Int
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n + 1 =>
    let k := (n + 1) / 2
    if (n + 1) % 2 = 0 then 2 * psiPlusAux fuel k
    else 2 * psiPlusAux fuel k - (3 : Int) ^ popcountAux fuel k

def psiPlusNum (n : Nat) : Int := psiPlusAux (n + 1) n

private theorem psiPlusAux_fuel_eq : ∀ fuel₁ fuel₂ n : Nat,
    n < fuel₁ → n < fuel₂ → psiPlusAux fuel₁ n = psiPlusAux fuel₂ n
  | 0, _, _, h1, _ => by omega
  | _, 0, _, _, h2 => by omega
  | _ + 1, _ + 1, 0, _, _ => rfl
  | fuel₁ + 1, fuel₂ + 1, n + 1, h1, h2 => by
    simp only [psiPlusAux]
    have hk1 : (n + 1) / 2 < fuel₁ := by omega
    have hk2 : (n + 1) / 2 < fuel₂ := by omega
    rw [psiPlusAux_fuel_eq fuel₁ fuel₂ ((n + 1) / 2) hk1 hk2,
      popcountAux_fuel_eq fuel₁ fuel₂ ((n + 1) / 2) hk1 hk2]

def psiMinusNum (b : Nat) : Int := -psiPlusNum b

/-- **Track I (`No-Go #20`) `No-Go #1` Conjugacy & Exact `Ψ_+` Recurrence (`45I` §1.1–1.2)**:
    (1) `Φ_-(x, k) = Φ_+(-x, k)` for all `x : Int, k : Nat`;
    (2) `Ψ_-(b) = -Ψ_+(b)` for all `b : Nat`;
    (3) `Ψ_+(2k) = 2 * Ψ_+(k)` and `Ψ_+(2k+1) = (2 * Ψ_+(k) - 1)/3` (in cleared-numerator form:
        `psiPlusNum (2k) = 2 * psiPlusNum k` and `psiPlusNum (2k+1) = 2 * psiPlusNum k - 3^{popcountNat k}`,
        with `popcountNat (2k) = popcountNat k` and `popcountNat (2k+1) = popcountNat k + 1`). -/
theorem nogo20_conjugacy_and_psi_recurrence :
    (∀ (x : Int) (k : Nat), phiMinusPrefix x k = phiPlusPrefix (-x) k) ∧
    (∀ b : Nat, psiMinusNum b = -psiPlusNum b) ∧
    (∀ k : Nat, psiPlusNum (2 * k) = 2 * psiPlusNum k ∧
      popcountNat (2 * k) = popcountNat k ∧
      psiPlusNum (2 * k + 1) = 2 * psiPlusNum k - (3 : Int) ^ popcountNat k ∧
      popcountNat (2 * k + 1) = popcountNat k + 1) := by
  refine ⟨?_, fun _ => rfl, ?_⟩
  · intro x k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [phiMinusPrefix, phiPlusPrefix, ih]
      have hneg := iterTZ_neg_intertwine k x
      have hpar : (iterTZ k (-x) % 2 = 0) ↔ (iterTZMinus k x % 2 = 0) := by
        rw [hneg]; omega
      by_cases h : iterTZMinus k x % 2 = 0
      · have h' : iterTZ k (-x) % 2 = 0 := hpar.mpr h
        simp [h, h']
      · have h' : iterTZ k (-x) % 2 ≠ 0 := fun hc => h (hpar.mp hc)
        simp [h, h']
  · intro k
    cases k with
    | zero => decide
    | succ k' =>
      have h2k_pos : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
      have hdiv_e : (2 * (k' + 1)) / 2 = k' + 1 := by omega
      have hmod_e : (2 * (k' + 1)) % 2 = 0 := by omega
      have hdiv_o : (2 * (k' + 1) + 1) / 2 = k' + 1 := by omega
      have hmod_o : (2 * (k' + 1) + 1) % 2 = 1 := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold psiPlusNum
        have hstep : psiPlusAux (2 * (k' + 1) + 1) (2 * (k' + 1)) =
            if (2 * (k' + 1)) % 2 = 0 then
              2 * psiPlusAux (2 * (k' + 1)) ((2 * (k' + 1)) / 2)
            else 2 * psiPlusAux (2 * (k' + 1)) ((2 * (k' + 1)) / 2) -
              (3 : Int) ^ popcountAux (2 * (k' + 1)) ((2 * (k' + 1)) / 2) := by
          conv => lhs; rw [h2k_pos]; dsimp [psiPlusAux]
          rw [← h2k_pos]
        rw [hstep, hdiv_e, hmod_e]
        simp only [↓reduceIte]
        rw [psiPlusAux_fuel_eq (2 * (k' + 1)) (k' + 2) (k' + 1) (by omega) (by omega)]
      · unfold popcountNat
        have hstep : popcountAux (2 * (k' + 1) + 1) (2 * (k' + 1)) =
            popcountAux (2 * (k' + 1)) ((2 * (k' + 1)) / 2) + (2 * (k' + 1)) % 2 := by
          conv => lhs; rw [h2k_pos]; dsimp [popcountAux]
          rw [← h2k_pos]
        rw [hstep, hdiv_e, hmod_e, Nat.add_zero]
        rw [popcountAux_fuel_eq (2 * (k' + 1)) (k' + 2) (k' + 1) (by omega) (by omega)]
      · unfold psiPlusNum popcountNat
        have hstep : psiPlusAux (2 * (k' + 1) + 1 + 1) (2 * (k' + 1) + 1) =
            if (2 * (k' + 1) + 1) % 2 = 0 then
              2 * psiPlusAux (2 * (k' + 1) + 1) ((2 * (k' + 1) + 1) / 2)
            else 2 * psiPlusAux (2 * (k' + 1) + 1) ((2 * (k' + 1) + 1) / 2) -
              (3 : Int) ^ popcountAux (2 * (k' + 1) + 1) ((2 * (k' + 1) + 1) / 2) := rfl
        rw [hstep, hdiv_o, hmod_o]
        have h10 : (1 : Nat) ≠ 0 := by omega
        simp only [h10, ↓reduceIte]
        rw [psiPlusAux_fuel_eq (2 * (k' + 1) + 1) (k' + 2) (k' + 1) (by omega) (by omega),
          popcountAux_fuel_eq (2 * (k' + 1) + 1) (k' + 2) (k' + 1) (by omega) (by omega)]
      · unfold popcountNat
        have hstep : popcountAux (2 * (k' + 1) + 1 + 1) (2 * (k' + 1) + 1) =
            popcountAux (2 * (k' + 1) + 1) ((2 * (k' + 1) + 1) / 2) + (2 * (k' + 1) + 1) % 2 := rfl
        rw [hstep, hdiv_o, hmod_o]
        rw [popcountAux_fuel_eq (2 * (k' + 1) + 1) (k' + 2) (k' + 1) (by omega) (by omega)]

private theorem popcountNat_le_nat (n : Nat) : popcountNat n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => decide
    | succ n' =>
      unfold popcountNat
      simp only [popcountAux]
      rw [popcountAux_fuel_eq (n' + 1) ((n' + 1) / 2 + 1) ((n' + 1) / 2) (by omega) (by omega)]
      have hih : popcountNat ((n' + 1) / 2) ≤ (n' + 1) / 2 := ih ((n' + 1) / 2) (by omega)
      change popcountNat ((n' + 1) / 2) + (n' + 1) % 2 ≤ n' + 1
      omega

private theorem popcountNat_lt_of_ge2 {n : Nat} (hn : 2 ≤ n) : popcountNat n < n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ n' =>
      unfold popcountNat
      simp only [popcountAux]
      rw [popcountAux_fuel_eq (n' + 1) ((n' + 1) / 2 + 1) ((n' + 1) / 2) (by omega) (by omega)]
      change popcountNat ((n' + 1) / 2) + (n' + 1) % 2 < n' + 1
      by_cases hlt : (n' + 1) / 2 < 2
      · have h23 : n' + 1 = 2 ∨ n' + 1 = 3 := by omega
        rcases h23 with h2 | h3
        · have hd : (n' + 1) / 2 = 1 := by omega
          have hm : (n' + 1) % 2 = 0 := by omega
          have hp1 : popcountNat 1 = 1 := by decide
          rw [hd, hm, hp1]; omega
        · have hd : (n' + 1) / 2 = 1 := by omega
          have hm : (n' + 1) % 2 = 1 := by omega
          have hp1 : popcountNat 1 = 1 := by decide
          rw [hd, hm, hp1]; omega
      · have hih := ih ((n' + 1) / 2) (by omega) (by omega)
        omega

/-- Scaled `Int` Mahler coefficient `3^n * a_n(Ψ_+)` directly from binomial differences:
    `mahlerPsiScaled n = ∑_{j=0}^n (-1)^{n-j} * C(n, j) * 3^{n - popcount(j)} * psiPlusNum j`. -/
def mahlerPsiScaled (n : Nat) : Int :=
  (List.range (n + 1)).foldl
    (fun acc j =>
      acc + (-1 : Int) ^ (n - j) * (s17Choose n j : Int) *
        (3 : Int) ^ (n - popcountNat j) * psiPlusNum j)
    0

/-- Exact integer coefficient of `u^{n - 2m}` in `(6 + 8u) * (1 + 2u)^{-m}` (`1 ≤ m ≤ n/2`). -/
def mahlerPsiRecCoeff (n m : Nat) : Int :=
  if m = 0 ∨ n < 2 * m then 0
  else
    let r := n - 2 * m
    if m = 1 then
      if r = 0 then 6 else 2 * (-2 : Int) ^ r
    else
      (-2 : Int) ^ r *
        (2 * (s17Choose (m + r - 1) r : Int) + 4 * (s17Choose (m + r - 2) r : Int))

/-- Fuel-based generating recurrence sequence `A_n = 3^n * a_n(Ψ_+)` on `Int`:
    `A_0 = 0`, `A_1 = -1`, and for `n ≥ 2`,
    `A_n = -6 * A_{n-1} + ∑_{m=1}^{n/2} 3^{n - 1 - m} * mahlerPsiRecCoeff n m * A_m`. -/
def aPsiGenAux : Nat → Nat → Int
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => -1
  | fuel + 1, n + 2 =>
    -6 * aPsiGenAux fuel (n + 1) +
      (List.range (n / 2 + 2)).foldl
        (fun acc m =>
          if m = 0 then acc
          else acc + (3 : Int) ^ (n + 1 - m) * mahlerPsiRecCoeff (n + 2) m * aPsiGenAux fuel m)
        0

def aPsiGen (n : Nat) : Int := aPsiGenAux (n + 1) n

private theorem aPsiGenAux_fuel_eq : ∀ fuel₁ fuel₂ n : Nat,
    n < fuel₁ → n < fuel₂ → aPsiGenAux fuel₁ n = aPsiGenAux fuel₂ n
  | 0, _, _, h1, _ => by omega
  | _, 0, _, _, h2 => by omega
  | _ + 1, _ + 1, 0, _, _ => rfl
  | _ + 1, _ + 1, 1, _, _ => rfl
  | fuel₁ + 1, fuel₂ + 1, n + 2, h1, h2 => by
    simp only [aPsiGenAux]
    have hrec1 : aPsiGenAux fuel₁ (n + 1) = aPsiGenAux fuel₂ (n + 1) :=
      aPsiGenAux_fuel_eq fuel₁ fuel₂ (n + 1) (by omega) (by omega)
    rw [hrec1]
    congr 1
    have hc : ∀ K : Nat, K ≤ n / 2 + 2 →
        (List.range K).foldl (fun acc m => if m = 0 then acc else
          acc + (3 : Int) ^ (n + 1 - m) * mahlerPsiRecCoeff (n + 2) m * aPsiGenAux fuel₁ m) 0 =
        (List.range K).foldl (fun acc m => if m = 0 then acc else
          acc + (3 : Int) ^ (n + 1 - m) * mahlerPsiRecCoeff (n + 2) m * aPsiGenAux fuel₂ m) 0 := by
      intro K hK
      induction K with
      | zero => rfl
      | succ K ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
        simp only [List.foldl_cons, List.foldl_nil]
        split
        · rfl
        · rw [aPsiGenAux_fuel_eq fuel₁ fuel₂ K (by omega) (by omega)]
    exact hc (n / 2 + 2) (Nat.le_refl _)

private theorem aPsiGen_unfold (n : Nat) :
    aPsiGen (n + 2) = -6 * aPsiGen (n + 1) +
      (List.range (n / 2 + 2)).foldl (fun acc m => if m = 0 then acc else
        acc + (3 : Int) ^ (n + 1 - m) * mahlerPsiRecCoeff (n + 2) m * aPsiGen m) 0 := by
  unfold aPsiGen
  have hstep : aPsiGenAux (n + 2 + 1) (n + 2) = -6 * aPsiGenAux (n + 2) (n + 1) +
      (List.range (n / 2 + 2)).foldl (fun acc m => if m = 0 then acc else
        acc + (3 : Int) ^ (n + 1 - m) * mahlerPsiRecCoeff (n + 2) m * aPsiGenAux (n + 2) m) 0 := rfl
  rw [hstep]
  congr 1
  have hc : ∀ K, K ≤ n / 2 + 2 →
      (List.range K).foldl (fun acc m => if m = 0 then acc else
        acc + (3 : Int) ^ (n + 1 - m) * mahlerPsiRecCoeff (n + 2) m * aPsiGenAux (n + 2) m) 0 =
      (List.range K).foldl (fun acc m => if m = 0 then acc else
        acc + (3 : Int) ^ (n + 1 - m) * mahlerPsiRecCoeff (n + 2) m * aPsiGen m) 0 := by
    intro K hK
    induction K with
    | zero => rfl
    | succ K ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      split
      · rfl
      · exact congrArg (fun z => _ + (3 : Int) ^ (n + 1 - K) * mahlerPsiRecCoeff (n + 2) K * z)
          (aPsiGenAux_fuel_eq (n + 2) (K + 1) K (by omega) (by omega))
  exact hc (n / 2 + 2) (Nat.le_refl _)

/-- Formal power series `FPS := Nat → Int` with Cauchy product for proving `mahlerPsiScaled n = aPsiGen n`. -/
private def fpsAdd (f g : Nat → Int) : Nat → Int := fun n => f n + g n
private def fpsSub (f g : Nat → Int) : Nat → Int := fun n => f n - g n
private def fpsSMul (c : Int) (f : Nat → Int) : Nat → Int := fun n => c * f n

private def fpsMul (f g : Nat → Int) : Nat → Int := fun n =>
  (List.range (n + 1)).foldl (fun acc i => acc + f i * g (n - i)) 0

private theorem list_foldl_add_init {α : Type} (l : List α) (f : α → Int) (z : Int) :
    l.foldl (fun acc a => acc + f a) z = z + l.foldl (fun acc a => acc + f a) 0 := by
  induction l generalizing z with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (z + f a), ih (f a)]
    omega

private theorem list_foldl_range_zero_add (n : Nat) (f : Nat → Int) :
    (List.range (n + 1)).foldl (fun acc i => acc + f i) 0 =
      (List.range n).foldl (fun acc i => acc + f i) 0 + f n := by
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem list_foldl_range_shift (n : Nat) (f : Nat → Int) :
    (List.range (n + 1)).foldl (fun acc i => acc + f i) 0 =
      f 0 + (List.range n).foldl (fun acc i => acc + f (i + 1)) 0 := by
  induction n with
  | zero => simp [List.range_succ]
  | succ n ih =>
    rw [list_foldl_range_zero_add, ih, list_foldl_range_zero_add]
    omega

private theorem list_foldl_range_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i = g i) :
    (List.range n).foldl (fun acc i => acc + f i) 0 =
      (List.range n).foldl (fun acc i => acc + g i) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [list_foldl_range_zero_add, list_foldl_range_zero_add, ih (fun i hi => h i (by omega)),
      h n (by omega)]

private theorem list_foldl_range_add (n : Nat) (f g : Nat → Int) :
    (List.range n).foldl (fun acc i => acc + (f i + g i)) 0 =
      (List.range n).foldl (fun acc i => acc + f i) 0 +
      (List.range n).foldl (fun acc i => acc + g i) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [list_foldl_range_zero_add, list_foldl_range_zero_add, list_foldl_range_zero_add, ih]
    omega

private theorem list_foldl_range_smul (n : Nat) (c : Int) (f : Nat → Int) :
    (List.range n).foldl (fun acc i => acc + c * f i) 0 =
      c * (List.range n).foldl (fun acc i => acc + f i) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [list_foldl_range_zero_add, list_foldl_range_zero_add, ih, Int.mul_add]

private theorem list_foldl_range_zero_const (n : Nat) :
    (List.range n).foldl (fun acc _ => acc + (0 : Int)) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [list_foldl_range_zero_add, ih]
    rfl

private theorem list_foldl_range_rev (n : Nat) (f : Nat → Int) :
    (List.range (n + 1)).foldl (fun acc i => acc + f i) 0 =
      (List.range (n + 1)).foldl (fun acc i => acc + f (n - i)) 0 := by
  induction n with
  | zero => simp [List.range_succ]
  | succ n ih =>
    conv => lhs; rw [list_foldl_range_zero_add]
    conv => rhs; rw [list_foldl_range_shift]
    have hcongr : (List.range (n + 1)).foldl (fun acc i => acc + f (n + 1 - (i + 1))) 0 =
        (List.range (n + 1)).foldl (fun acc i => acc + f (n - i)) 0 :=
      list_foldl_range_congr (n + 1) _ _ (fun i _ => by
        have : n + 1 - (i + 1) = n - i := by omega
        rw [this])
    rw [hcongr, ← ih, Nat.sub_zero, Int.add_comm]

private theorem fpsMul_comm (f g : Nat → Int) (n : Nat) :
    fpsMul f g n = fpsMul g f n := by
  unfold fpsMul
  rw [list_foldl_range_rev n (fun i => f i * g (n - i))]
  exact list_foldl_range_congr (n + 1) _ _ (fun i hi => by
    have : n - (n - i) = i := by omega
    rw [this, Int.mul_comm])

private theorem fpsMul_add_right (f g h : Nat → Int) (n : Nat) :
    fpsMul f (fpsAdd g h) n = fpsMul f g n + fpsMul f h n := by
  unfold fpsMul fpsAdd
  have hc : (List.range (n + 1)).foldl (fun acc i => acc + f i * (g (n - i) + h (n - i))) 0 =
      (List.range (n + 1)).foldl (fun acc i => acc + (f i * g (n - i) + f i * h (n - i))) 0 :=
    list_foldl_range_congr (n + 1) _ _ (fun i _ => Int.mul_add _ _ _)
  rw [hc, list_foldl_range_add]

private theorem fpsMul_add_left (f g h : Nat → Int) (n : Nat) :
    fpsMul (fpsAdd f g) h n = fpsMul f h n + fpsMul g h n := by
  rw [fpsMul_comm, fpsMul_add_right, fpsMul_comm h f, fpsMul_comm h g]

private theorem list_foldl_range_swap (n : Nat) (F : Nat → Nat → Int) :
    (List.range (n + 1)).foldl (fun acc i => acc +
      (List.range (n - i + 1)).foldl (fun acc2 j => acc2 + F i j) 0) 0 =
    (List.range (n + 1)).foldl (fun acc s => acc +
      (List.range (s + 1)).foldl (fun acc2 i => acc2 + F i (s - i)) 0) 0 := by
  induction n with
  | zero => simp [List.range_succ]
  | succ n ih =>
    rw [list_foldl_range_zero_add (n + 1) (fun s => (List.range (s + 1)).foldl _ 0)]
    rw [← ih]
    -- Expand `n + 1` on LHS using `i ≤ n` vs `i = n + 1`:
    rw [list_foldl_range_zero_add]
    have hinner : (List.range (n + 1)).foldl (fun acc i => acc +
        (List.range ((n + 1) - i + 1)).foldl (fun acc2 j => acc2 + F i j) 0) 0 =
        (List.range (n + 1)).foldl (fun acc i => acc +
          ((List.range (n - i + 1)).foldl (fun acc2 j => acc2 + F i j) 0 + F i (n + 1 - i))) 0 := by
      apply list_foldl_range_congr (n + 1)
      intro i hi
      have heq : (n + 1) - i = (n - i) + 1 := by omega
      rw [heq, list_foldl_range_zero_add]
    rw [hinner, list_foldl_range_add]
    have hlast : (List.range ((n + 1) - (n + 1) + 1)).foldl (fun acc2 j => acc2 + F (n + 1) j) 0 =
        F (n + 1) 0 := by simp [Nat.sub_self, List.range_succ]
    rw [hlast]
    have hrhs : (List.range (n + 2)).foldl (fun acc i => acc + F i (n + 1 - i)) 0 =
        (List.range (n + 1)).foldl (fun acc i => acc + F i (n + 1 - i)) 0 + F (n + 1) 0 := by
      rw [list_foldl_range_zero_add, Nat.sub_self]
    rw [hrhs]
    omega

private theorem fpsMul_assoc (f g h : Nat → Int) (n : Nat) :
    fpsMul (fpsMul f g) h n = fpsMul f (fpsMul g h) n := by
  have hr : fpsMul f (fpsMul g h) n =
      (List.range (n + 1)).foldl (fun acc i => acc +
        (List.range (n - i + 1)).foldl (fun acc2 j => acc2 + f i * (g j * h (n - i - j))) 0) 0 := by
    unfold fpsMul
    apply list_foldl_range_congr (n + 1)
    intro i _
    exact (list_foldl_range_smul (n - i + 1) (f i) (fun j => g j * h (n - i - j))).symm
  have hl : fpsMul (fpsMul f g) h n =
      (List.range (n + 1)).foldl (fun acc s => acc +
        (List.range (s + 1)).foldl (fun acc2 i => acc2 + f i * g (s - i) * h (n - s)) 0) 0 := by
    unfold fpsMul
    apply list_foldl_range_congr (n + 1)
    intro s _
    have hsm : (List.range (s + 1)).foldl (fun acc i => acc + f i * g (s - i)) 0 * h (n - s) =
        (List.range (s + 1)).foldl (fun acc i => acc + (f i * g (s - i)) * h (n - s)) 0 := by
      rw [Int.mul_comm, ← list_foldl_range_smul]
      exact list_foldl_range_congr (s + 1) _ _ (fun i _ => Int.mul_comm _ _)
    exact hsm
  rw [hr, hl, list_foldl_range_swap]
  apply list_foldl_range_congr (n + 1)
  intro s hs
  apply list_foldl_range_congr (s + 1)
  intro i hi
  have hsub : n - i - (s - i) = n - s := by omega
  rw [hsub, Int.mul_assoc]

private theorem fps_one_mul (f : Nat → Int) (n : Nat) :
    fpsMul (fun k => if k = 0 then 1 else 0) f n = f n := by
  unfold fpsMul
  rw [list_foldl_range_shift]
  have hz : (List.range n).foldl (fun acc i => acc + (if i + 1 = 0 then (1 : Int) else 0) * f (n - (i + 1))) 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [list_foldl_range_zero_add]
      have hz0 : (List.range n).foldl (fun acc i => acc + (if i + 1 = 0 then (1 : Int) else 0) * f (n + 1 - (i + 1))) 0 = 0 := by
        have hcon : (List.range n).foldl (fun acc i => acc + (if i + 1 = 0 then (1 : Int) else 0) * f (n + 1 - (i + 1))) 0 =
            (List.range n).foldl (fun acc _ => acc + (0 : Int)) 0 :=
          list_foldl_range_congr n _ _ (fun i _ => by simp)
        rw [hcon, list_foldl_range_zero_const]
      rw [hz0]; simp
  rw [hz]; simp

private def fpsOnePlusX : Nat → Int
  | 0 => 1
  | 1 => 1
  | _ => 0

private def fpsOnePlus2X : Nat → Int
  | 0 => 1
  | 1 => 2
  | _ => 0

private def fpsInvOnePlusX : Nat → Int := fun n => (-1 : Int) ^ n

private theorem fpsOnePlusX_mul_inv (n : Nat) :
    fpsMul fpsOnePlusX fpsInvOnePlusX n = if n = 0 then 1 else 0 := by
  unfold fpsMul
  cases n with
  | zero => decide
  | succ n =>
    rw [list_foldl_range_shift]
    cases n with
    | zero => decide
    | succ n =>
      rw [list_foldl_range_shift]
      have hrest : (List.range (n + 1)).foldl
          (fun acc i => acc + fpsOnePlusX (i + 1 + 1) * fpsInvOnePlusX (n + 2 - (i + 1 + 1))) 0 = 0 := by
        have hcon : (List.range (n + 1)).foldl
            (fun acc i => acc + fpsOnePlusX (i + 1 + 1) * fpsInvOnePlusX (n + 2 - (i + 1 + 1))) 0 =
            (List.range (n + 1)).foldl (fun acc _ => acc + (0 : Int)) 0 :=
          list_foldl_range_congr (n + 1) _ _ (fun i _ => by simp [fpsOnePlusX])
        rw [hcon, list_foldl_range_zero_const]
      have hsub0 : n + 1 + 1 - 0 = n + 2 := by omega
      have hsub1 : n + 1 + 1 - (0 + 1) = n + 1 := by omega
      have hpow : (-1 : Int) ^ (n + 2) = -((-1 : Int) ^ (n + 1)) := by
        rw [Int.pow_succ]; omega
      rw [hrest, hsub0, hsub1]
      have h0 : fpsOnePlusX 0 = 1 := rfl
      have h1 : fpsOnePlusX (0 + 1) = 1 := rfl
      rw [h0, h1]
      simp only [fpsInvOnePlusX, Int.one_mul, Int.add_zero]
      rw [hpow]
      have hne : n + 1 + 1 ≠ 0 := by omega
      simp [hne]; omega

private def fpsNegBinom (j n : Nat) : Int :=
  if n < j then 0 else (-1 : Int) ^ (n - j) * (s17Choose n j : Int)

private def fpsShift (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => f n

private theorem fpsShift_mul (f g : Nat → Int) (n : Nat) :
    fpsMul (fpsShift f) g n = fpsShift (fpsMul f g) n := by
  cases n with
  | zero => simp [fpsMul, fpsShift, List.range_succ]
  | succ n =>
    unfold fpsMul fpsShift
    rw [list_foldl_range_shift]
    simp only [fpsShift, Int.zero_mul, Int.zero_add]
    exact list_foldl_range_congr (n + 1) _ _ (fun i _ => by
      have : n + 1 - (i + 1) = n - i := by omega
      rw [this])

private theorem fpsOnePlusX_mul_negBinom (j n : Nat) :
    fpsMul fpsOnePlusX (fpsNegBinom (j + 1)) n = fpsShift (fpsNegBinom j) n := by
  cases n with
  | zero => simp [fpsMul, fpsNegBinom, fpsShift, List.range_succ]
  | succ n =>
    unfold fpsMul
    rw [list_foldl_range_shift]
    cases n with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Int.add_zero, fpsOnePlusX, fpsNegBinom, fpsShift]
      cases j with
      | zero => decide
      | succ j' =>
        simp only [List.range_succ, List.range_zero, List.foldl_nil, List.foldl_cons, Int.zero_add]
        have hlt1 : 0 + 1 - 0 < j' + 2 := by omega
        have hlt2 : 0 + 1 - 1 < j' + 2 := by omega
        have hlt3 : 0 < j' + 1 := by omega
        simp [hlt1, hlt2, hlt3]
    | succ n =>
      rw [list_foldl_range_shift]
      have hrest : (List.range (n + 1)).foldl
          (fun acc i => acc + fpsOnePlusX (i + 1 + 1) * fpsNegBinom (j + 1) (n + 2 - (i + 1 + 1))) 0 = 0 := by
        have hcon : (List.range (n + 1)).foldl
            (fun acc i => acc + fpsOnePlusX (i + 1 + 1) * fpsNegBinom (j + 1) (n + 2 - (i + 1 + 1))) 0 =
            (List.range (n + 1)).foldl (fun acc _ => acc + (0 : Int)) 0 :=
          list_foldl_range_congr (n + 1) _ _ (fun i _ => by simp [fpsOnePlusX])
        rw [hcon, list_foldl_range_zero_const]
      rw [hrest, Int.add_zero]
      have hsub0 : n + 1 + 1 - 0 = n + 2 := by omega
      have hsub1 : n + 1 + 1 - (0 + 1) = n + 1 := by omega
      rw [hsub0, hsub1]
      have h0 : fpsOnePlusX 0 = 1 := rfl
      have h1_val : fpsOnePlusX (0 + 1) = 1 := rfl
      rw [h0, h1_val]
      simp only [Int.one_mul, fpsShift, fpsNegBinom]
      by_cases hnj : n + 1 < j
      · have h1 : n + 2 < j + 1 := by omega
        have h2 : n + 1 < j + 1 := by omega
        simp [hnj, h1, h2]
      · by_cases heq : n + 1 = j
        · subst heq
          have h1 : ¬ (n + 2 < n + 2) := by omega
          have h2 : n + 1 < n + 2 := by omega
          simp [h1, h2, s17Choose_self]
        · have hnj' : j ≤ n := by omega
          have h1 : ¬ (n + 2 < j + 1) := by omega
          have h2 : ¬ (n + 1 < j + 1) := by omega
          have h3 : ¬ (n + 1 < j) := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          have hchoose : s17Choose (n + 2) (j + 1) = s17Choose (n + 1) j + s17Choose (n + 1) (j + 1) :=
            s17Choose_succ_succ (n + 1) j
          have hexp1 : n + 2 - (j + 1) = n + 1 - j := by omega
          have hexp2 : n + 1 - (j + 1) + 1 = n + 1 - j := by omega
          have hpows : (-1 : Int) ^ (n + 1 - j) = -((-1 : Int) ^ (n + 1 - (j + 1))) := by
            rw [← hexp2, Int.pow_succ]; omega
          rw [hexp1, hchoose]
          have hcast : ((s17Choose (n + 1) j + s17Choose (n + 1) (j + 1) : Nat) : Int) =
              (s17Choose (n + 1) j : Int) + (s17Choose (n + 1) (j + 1) : Int) := by
            simp [Int.ofNat_add]
          rw [hcast, hpows]
          generalize (-1 : Int) ^ (n + 1 - (j + 1)) = p
          generalize (s17Choose (n + 1) j : Int) = c1
          generalize (s17Choose (n + 1) (j + 1) : Int) = c2
          have h1' : -p * (c1 + c2) = -(p * c1) + -(p * c2) := by
            rw [Int.neg_mul, Int.mul_add]; omega
          have h2' : -p * c1 = -(p * c1) := Int.neg_mul p c1
          rw [h1', h2']
          omega

private def fpsNegBinom2 (m n : Nat) : Int :=
  if m = 0 then (if n = 0 then 1 else 0)
  else (-2 : Int) ^ n * (s17Choose (m + n - 1) n : Int)

private theorem fpsOnePlus2X_mul_negBinom2 (m n : Nat) :
    fpsMul fpsOnePlus2X (fpsNegBinom2 (m + 1)) n = fpsNegBinom2 m n := by
  cases n with
  | zero =>
    simp [fpsMul, fpsOnePlus2X, fpsNegBinom2, List.range_succ, s17Choose_zero_right]
  | succ n =>
    unfold fpsMul
    rw [list_foldl_range_shift]
    cases n with
    | zero =>
      have hr1 : List.range (0 + 1) = [0] := rfl
      rw [hr1]
      simp only [List.foldl_cons, List.foldl_nil, Int.zero_add, fpsOnePlus2X, fpsNegBinom2]
      cases m with
      | zero => decide
      | succ m' =>
        have hne1 : m' + 1 ≠ 0 := by omega
        have hne2 : m' + 1 + 1 ≠ 0 := by omega
        have hs0 : (0 + 1 - 0 : Nat) = 1 := rfl
        have hs1 : (0 + 1 - (0 + 1) : Nat) = 0 := rfl
        have h01 : (0 + 1 : Nat) = 1 := rfl
        have hc1 : m' + 1 + 1 + 1 - 1 = m' + 2 := by omega
        have hc2 : m' + 1 + 1 + 0 - 1 = m' + 1 := by omega
        have hc3 : m' + 1 + 1 - 1 = m' + 1 := by omega
        simp only [hne1, hne2, ↓reduceIte, hs0, hs1, h01, hc1, hc2, hc3,
          s17Choose_one_right, s17Choose_zero_right]
        omega
    | succ n =>
      rw [list_foldl_range_shift]
      have hrest : (List.range (n + 1)).foldl
          (fun acc i => acc + fpsOnePlus2X (i + 1 + 1) * fpsNegBinom2 (m + 1) (n + 2 - (i + 1 + 1))) 0 = 0 := by
        have hcon : (List.range (n + 1)).foldl
            (fun acc i => acc + fpsOnePlus2X (i + 1 + 1) * fpsNegBinom2 (m + 1) (n + 2 - (i + 1 + 1))) 0 =
            (List.range (n + 1)).foldl (fun acc _ => acc + (0 : Int)) 0 :=
          list_foldl_range_congr (n + 1) _ _ (fun i _ => by simp [fpsOnePlus2X])
        rw [hcon, list_foldl_range_zero_const]
      rw [hrest, Int.add_zero]
      have hsub0 : n + 1 + 1 - 0 = n + 2 := by omega
      have hsub1 : n + 1 + 1 - (0 + 1) = n + 1 := by omega
      rw [hsub0, hsub1]
      have h0 : fpsOnePlus2X 0 = 1 := rfl
      have h1 : fpsOnePlus2X (0 + 1) = 2 := rfl
      rw [h0, h1]
      simp only [Int.one_mul, fpsNegBinom2]
      cases m with
      | zero =>
        have hne1 : (1 : Nat) ≠ 0 := by omega
        have hc1 : 1 + (n + 2) - 1 = n + 2 := by omega
        have hc2 : 1 + (n + 1) - 1 = n + 1 := by omega
        simp only [hne1, ↓reduceIte, hc1, hc2, s17Choose_self, Int.ofNat_one, Int.mul_one]
        have hn2 : n + 2 ≠ 0 := by omega
        simp only [hn2, ↓reduceIte]
        rw [Int.pow_succ]
        omega
      | succ m' =>
        have hne1 : m' + 1 ≠ 0 := by omega
        have hne2 : m' + 1 + 1 ≠ 0 := by omega
        simp only [hne1, hne2, ↓reduceIte]
        have hch : s17Choose (m' + 1 + 1 + (n + 2) - 1) (n + 2) =
            s17Choose (m' + 1 + (n + 2) - 1) (n + 2) +
              s17Choose (m' + 1 + 1 + (n + 1) - 1) (n + 1) := by
          have h1' : m' + 1 + 1 + (n + 2) - 1 = (m' + n + 2) + 1 := by omega
          have h2' : m' + 1 + (n + 2) - 1 = m' + n + 2 := by omega
          have h3' : m' + 1 + 1 + (n + 1) - 1 = m' + n + 2 := by omega
          rw [h1', h2', h3', s17Choose_succ_succ, Nat.add_comm]
        have hp : (-2 : Int) ^ (n + 2) = -2 * (-2 : Int) ^ (n + 1) := by
          rw [Int.pow_succ]; omega
        rw [hch, hp]
        have hcast : ((s17Choose (m' + 1 + (n + 2) - 1) (n + 2) +
            s17Choose (m' + 1 + 1 + (n + 1) - 1) (n + 1) : Nat) : Int) =
            (s17Choose (m' + 1 + (n + 2) - 1) (n + 2) : Int) +
              (s17Choose (m' + 1 + 1 + (n + 1) - 1) (n + 1) : Int) := by
          simp [Int.ofNat_add]
        rw [hcast]
        generalize (-2 : Int) ^ (n + 1) = p
        generalize (s17Choose (m' + 1 + (n + 2) - 1) (n + 2) : Int) = c1
        generalize (s17Choose (m' + 1 + 1 + (n + 1) - 1) (n + 1) : Int) = c2
        have hlin : (-2 * p) * (c1 + c2) + 2 * (p * c2) = -2 * p * c1 := by
          have hz : -2 * p * c2 + 2 * (p * c2) = 0 := by
            rw [Int.mul_assoc (-2) p c2, ← Int.add_mul]
            simp
          rw [Int.mul_add (-2 * p) c1 c2]
          omega
        rw [hlin]

private def fpsRowM (m : Nat) : Nat → Int := fun n =>
  (List.range (n + 1)).foldl
    (fun acc j =>
      acc + fpsNegBinom j n *
        ((if j % 2 = 0 then (6 : Int) else 2) * (s17Choose (j / 2) m : Int)))
    0

private def fpsShiftK : Nat → (Nat → Int) → (Nat → Int)
  | 0, f => f
  | k + 1, f => fpsShift (fpsShiftK k f)

private theorem fpsShiftK_spec (k : Nat) (f : Nat → Int) (n : Nat) :
    fpsShiftK k f n = if n < k then 0 else f (n - k) := by
  induction k generalizing n with
  | zero => simp [fpsShiftK]
  | succ k ih =>
    cases n with
    | zero => simp [fpsShiftK, fpsShift]
    | succ n =>
      simp only [fpsShiftK, fpsShift, ih]
      by_cases hnk : n < k
      · have : n + 1 < k + 1 := by omega
        simp [hnk, this]
      · have : ¬ (n + 1 < k + 1) := by omega
        have hsub : n + 1 - (k + 1) = n - k := by omega
        simp [hnk, this, hsub]

private theorem fpsShiftK_mul_left (k : Nat) (f g : Nat → Int) (n : Nat) :
    fpsMul (fpsShiftK k f) g n = fpsShiftK k (fpsMul f g) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [fpsShiftK]
    rw [fpsShift_mul]
    cases n with
    | zero => rfl
    | succ n => exact ih n

private def fpsX2 : Nat → Int
  | 2 => 1
  | _ => 0

private def fps6Plus8X : Nat → Int
  | 0 => 6
  | 1 => 8
  | _ => 0

private theorem fpsOnePlusX_mul_inv_left (f : Nat → Int) (n : Nat) :
    fpsMul fpsInvOnePlusX (fpsMul fpsOnePlusX f) n = f n := by
  have h1 : ∀ k, fpsMul fpsInvOnePlusX (fpsMul fpsOnePlusX f) k =
      fpsMul (fpsMul fpsInvOnePlusX fpsOnePlusX) f k := fun k => (fpsMul_assoc _ _ _ k).symm
  rw [h1]
  have h2 : fpsMul (fpsMul fpsInvOnePlusX fpsOnePlusX) f n =
      fpsMul (fun k => if k = 0 then (1 : Int) else 0) f n := by
    unfold fpsMul
    apply list_foldl_range_congr (n + 1)
    intro i _
    change fpsMul fpsInvOnePlusX fpsOnePlusX i * f (n - i) = (if i = 0 then (1 : Int) else 0) * f (n - i)
    rw [fpsMul_comm, fpsOnePlusX_mul_inv]
  rw [h2, fps_one_mul]

private theorem fpsOnePlus2X_mul_inv_left (f : Nat → Int) (n : Nat) :
    fpsMul (fpsNegBinom2 1) (fpsMul fpsOnePlus2X f) n = f n := by
  have h1 : fpsMul (fpsNegBinom2 1) (fpsMul fpsOnePlus2X f) n =
      fpsMul (fpsMul (fpsNegBinom2 1) fpsOnePlus2X) f n := (fpsMul_assoc _ _ _ n).symm
  rw [h1]
  have h2 : fpsMul (fpsMul (fpsNegBinom2 1) fpsOnePlus2X) f n =
      fpsMul (fun k => if k = 0 then (1 : Int) else 0) f n := by
    unfold fpsMul
    apply list_foldl_range_congr (n + 1)
    intro i _
    change fpsMul (fpsNegBinom2 1) fpsOnePlus2X i * f (n - i) = (if i = 0 then (1 : Int) else 0) * f (n - i)
    rw [fpsMul_comm, fpsOnePlus2X_mul_negBinom2 0 i]
    simp [fpsNegBinom2]
  rw [h2, fps_one_mul]

private theorem fps_cancel_onePlusX {f g : Nat → Int}
    (h : ∀ n, fpsMul fpsOnePlusX f n = fpsMul fpsOnePlusX g n) : ∀ n, f n = g n := by
  intro n
  have hm : fpsMul fpsInvOnePlusX (fpsMul fpsOnePlusX f) n =
      fpsMul fpsInvOnePlusX (fpsMul fpsOnePlusX g) n := by
    unfold fpsMul
    exact list_foldl_range_congr (n + 1) _ _ (fun i _ => by
      change fpsInvOnePlusX i * fpsMul fpsOnePlusX f (n - i) =
        fpsInvOnePlusX i * fpsMul fpsOnePlusX g (n - i)
      rw [h])
  rwa [fpsOnePlusX_mul_inv_left, fpsOnePlusX_mul_inv_left] at hm

private theorem fps_cancel_onePlus2X {f g : Nat → Int}
    (h : ∀ n, fpsMul fpsOnePlus2X f n = fpsMul fpsOnePlus2X g n) : ∀ n, f n = g n := by
  intro n
  have hm : fpsMul (fpsNegBinom2 1) (fpsMul fpsOnePlus2X f) n =
      fpsMul (fpsNegBinom2 1) (fpsMul fpsOnePlus2X g) n := by
    unfold fpsMul
    exact list_foldl_range_congr (n + 1) _ _ (fun i _ => by
      change fpsNegBinom2 1 i * fpsMul fpsOnePlus2X f (n - i) =
        fpsNegBinom2 1 i * fpsMul fpsOnePlus2X g (n - i)
      rw [h])
  rwa [fpsOnePlus2X_mul_inv_left, fpsOnePlus2X_mul_inv_left] at hm

private theorem fpsNegBinom_gt (j n : Nat) (h : n < j) : fpsNegBinom j n = 0 := by
  simp [fpsNegBinom, h]

private theorem fps_sum_finite_mul (f : Nat → Int) (N : Nat) (g : Nat → Nat → Int) (n : Nat) :
    fpsMul f (fun m => (List.range (N + 1)).foldl (fun acc j => acc + g j m) 0) n =
      (List.range (N + 1)).foldl (fun acc j => acc + fpsMul f (g j) n) 0 := by
  induction N with
  | zero =>
    simp [List.range_succ, fpsMul]
  | succ N ih =>
    have hsplit : (fun m => (List.range (N + 2)).foldl (fun acc j => acc + g j m) 0) =
        fpsAdd (fun m => (List.range (N + 1)).foldl (fun acc j => acc + g j m) 0) (g (N + 1)) := by
      funext m
      rw [list_foldl_range_zero_add]
      rfl
    conv => rhs; rw [list_foldl_range_zero_add]
    rw [hsplit, fpsMul_add_right, ih]

private theorem fpsOnePlusX_mul_negBinom0 (n : Nat) :
    fpsMul fpsOnePlusX (fpsNegBinom 0) n = if n = 0 then 1 else 0 := by
  have heq : fpsNegBinom 0 = fpsInvOnePlusX := by
    funext k
    simp [fpsNegBinom, fpsInvOnePlusX, s17Choose_zero_right]
  rw [heq, fpsOnePlusX_mul_inv]

private def fpsSumEvenBinom (m n : Nat) : Int :=
  (List.range (n / 2 + 1)).foldl
    (fun acc k => acc + (s17Choose k m : Int) * fpsNegBinom (2 * k) n) 0

private theorem fpsRowM_eq_fold (m N n : Nat) (hn : n ≤ N) :
    fpsRowM m n =
      (List.range (N + 1)).foldl
        (fun acc j => acc + fpsNegBinom j n *
          ((if j % 2 = 0 then (6 : Int) else 2) * (s17Choose (j / 2) m : Int))) 0 := by
  unfold fpsRowM
  have hsplit : N + 1 = (n + 1) + (N - n) := by omega
  rw [hsplit]
  induction (N - n) with
  | zero => simp
  | succ d ih =>
    have hsp : (n + 1 + (d + 1)) = (n + 1 + d) + 1 := by omega
    conv => rhs; rw [hsp, list_foldl_range_zero_add]
    rw [← ih]
    have hgt : fpsNegBinom (n + 1 + d) n = 0 := fpsNegBinom_gt _ _ (by omega)
    simp [hgt]

private theorem fpsSumEvenBinom_eq_fold (m N n : Nat) (hn : n ≤ 2 * N) :
    fpsSumEvenBinom m n =
      (List.range (N + 1)).foldl
        (fun acc k => acc + (s17Choose k m : Int) * fpsNegBinom (2 * k) n) 0 := by
  unfold fpsSumEvenBinom
  have hsplit : N + 1 = (n / 2 + 1) + (N - n / 2) := by omega
  rw [hsplit]
  induction (N - n / 2) with
  | zero => simp
  | succ d ih =>
    have hsp : (n / 2 + 1 + (d + 1)) = (n / 2 + 1 + d) + 1 := by omega
    conv => rhs; rw [hsp, list_foldl_range_zero_add]
    rw [← ih]
    have hgt : fpsNegBinom (2 * (n / 2 + 1 + d)) n = 0 := fpsNegBinom_gt _ _ (by omega)
    simp [hgt]

private theorem fpsOnePlusX_mul_rowM (m n : Nat) :
    fpsMul fpsOnePlusX (fpsRowM m) n = fpsMul fps6Plus8X (fpsSumEvenBinom m) n := by
  let N := n + 1
  have hrow : ∀ r, r ≤ 2 * N + 1 → fpsRowM m r =
      (List.range (2 * N + 2)).foldl
        (fun acc j => acc + ((if j % 2 = 0 then (6 : Int) else 2) * (s17Choose (j / 2) m : Int)) *
          fpsNegBinom j r) 0 := by
    intro r hr
    rw [fpsRowM_eq_fold m (2 * N + 1) r hr]
    exact list_foldl_range_congr (2 * N + 2) _ _ (fun j _ => by rw [Int.mul_comm])
  have hmulL : fpsMul fpsOnePlusX (fpsRowM m) n =
      fpsMul fpsOnePlusX (fun r => (List.range (2 * N + 2)).foldl
        (fun acc j => acc + ((if j % 2 = 0 then (6 : Int) else 2) * (s17Choose (j / 2) m : Int)) *
          fpsNegBinom j r) 0) n := by
    unfold fpsMul
    apply list_foldl_range_congr (n + 1)
    intro i _
    rw [hrow (n - i) (by omega)]
  rw [hmulL, fps_sum_finite_mul fpsOnePlusX (2 * N + 1)
    (fun j r => ((if j % 2 = 0 then (6 : Int) else 2) * (s17Choose (j / 2) m : Int)) * fpsNegBinom j r) n]
  have hsm_1x : ∀ (c : Int) (g : Nat → Int), fpsMul fpsOnePlusX (fun r => c * g r) n =
      c * fpsMul fpsOnePlusX g n := by
    intro c g; unfold fpsMul
    rw [← list_foldl_range_smul]
    exact list_foldl_range_congr (n + 1) _ _ (fun i _ => by dsimp only; ac_rfl)
  have h68 : ∀ r, fps6Plus8X r = 6 * fpsOnePlusX r + 2 * fpsShift (fun k => if k = 0 then (1 : Int) else 0) r := by
    intro r; rcases r with _ | _ | r <;> rfl
  have hmul68 : ∀ g : Nat → Int, fpsMul fps6Plus8X g n =
      6 * fpsMul fpsOnePlusX g n + 2 * fpsShift g n := by
    intro g
    have heq : fpsMul fps6Plus8X g n =
        fpsMul (fpsAdd (fpsSMul 6 fpsOnePlusX) (fpsSMul 2 (fpsShift (fun k => if k = 0 then (1 : Int) else 0)))) g n := by
      unfold fpsMul; exact list_foldl_range_congr (n + 1) _ _ (fun i _ => by rw [h68 i]; rfl)
    rw [heq, fpsMul_add_left]
    have hA : fpsMul (fpsSMul 6 fpsOnePlusX) g n = 6 * fpsMul fpsOnePlusX g n := by
      unfold fpsMul fpsSMul; rw [← list_foldl_range_smul]
      exact list_foldl_range_congr (n + 1) _ _ (fun i _ => by change 6 * fpsOnePlusX i * g (n - i) = 6 * (fpsOnePlusX i * g (n - i)); ac_rfl)
    have hB : fpsMul (fpsSMul 2 (fpsShift (fun k => if k = 0 then (1 : Int) else 0))) g n =
        2 * fpsShift g n := by
      unfold fpsMul fpsSMul
      have hc : (List.range (n + 1)).foldl (fun acc i => acc + 2 * fpsShift (fun k => if k = 0 then (1 : Int) else 0) i * g (n - i)) 0 =
          (List.range (n + 1)).foldl (fun acc i => acc + 2 * (fpsShift (fun k => if k = 0 then (1 : Int) else 0) i * g (n - i))) 0 :=
        list_foldl_range_congr (n + 1) _ _ (fun i _ => Int.mul_assoc _ _ _)
      rw [hc, list_foldl_range_smul]
      congr 1
      have h1 := fpsShift_mul (fun k => if k = 0 then (1 : Int) else 0) g n
      change fpsMul (fpsShift (fun k => if k = 0 then 1 else 0)) g n = _
      rw [h1]
      cases n with
      | zero => rfl
      | succ n' => simp only [fpsShift, fps_one_mul]
    rw [hA, hB]
  have hpair : ∀ K : Nat,
      (List.range (2 * (K + 1))).foldl (fun acc j => acc +
        fpsMul fpsOnePlusX (fun r => ((if j % 2 = 0 then (6 : Int) else 2) *
          (s17Choose (j / 2) m : Int)) * fpsNegBinom j r) n) 0 =
      (List.range (K + 1)).foldl (fun acc k => acc +
        (s17Choose k m : Int) * fpsMul fps6Plus8X (fpsNegBinom (2 * k)) n) 0 := by
    intro K
    induction K with
    | zero =>
      have hr2 : List.range (2 * (0 + 1)) = [0, 1] := rfl
      have hr1 : List.range (0 + 1) = [0] := rfl
      rw [hr2, hr1]
      simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
      have h0 : (0 : Nat) % 2 = 0 := rfl
      have h1 : (1 : Nat) % 2 = 1 := rfl
      have hd0 : (0 : Nat) / 2 = 0 := rfl
      have hd1 : (1 : Nat) / 2 = 0 := rfl
      have h10 : (1 : Nat) ≠ 0 := by omega
      simp only [h0, h1, hd0, hd1, h10, ↓reduceIte, Int.mul_one]
      have hs0 := hsm_1x (6 * (s17Choose 0 m : Int)) (fpsNegBinom 0)
      have hs1 := hsm_1x (2 * (s17Choose 0 m : Int)) (fpsNegBinom 1)
      change fpsMul fpsOnePlusX (fun r => 6 * ↑(s17Choose 0 m) * fpsNegBinom 0 r) n +
          fpsMul fpsOnePlusX (fun r => 2 * ↑(s17Choose 0 m) * fpsNegBinom 1 r) n = _
      rw [hs0, hs1, fpsOnePlusX_mul_negBinom 0 n, hmul68 (fpsNegBinom 0),
        fpsOnePlusX_mul_negBinom0 n]
      generalize (s17Choose 0 m : Int) = c
      have ha : c * (6 * (if n = 0 then 1 else 0)) = 6 * c * (if n = 0 then 1 else 0) := by ac_rfl
      have hb : c * (2 * fpsShift (fpsNegBinom 0) n) = 2 * c * fpsShift (fpsNegBinom 0) n := by ac_rfl
      rw [Int.mul_add, ha, hb]
    | succ K ih =>
      have h2split : 2 * (K + 1 + 1) = (2 * (K + 1) + 1) + 1 := by omega
      conv => lhs; rw [h2split, list_foldl_range_zero_add, list_foldl_range_zero_add, ih]
      conv => rhs; rw [list_foldl_range_zero_add]
      have hev : (2 * (K + 1)) % 2 = 0 := by omega
      have hod : (2 * (K + 1) + 1) % 2 = 1 := by omega
      have hd1 : (2 * (K + 1)) / 2 = K + 1 := by omega
      have hd2 : (2 * (K + 1) + 1) / 2 = K + 1 := by omega
      have h10 : (1 : Nat) ≠ 0 := by omega
      simp only [hev, hod, hd1, hd2, ↓reduceIte, h10]
      have hs0 := hsm_1x (6 * (s17Choose (K + 1) m : Int)) (fpsNegBinom (2 * (K + 1)))
      have hs1 := hsm_1x (2 * (s17Choose (K + 1) m : Int)) (fpsNegBinom (2 * (K + 1) + 1))
      change _ + fpsMul fpsOnePlusX (fun r => 6 * ↑(s17Choose (K + 1) m) * fpsNegBinom (2 * (K + 1)) r) n +
          fpsMul fpsOnePlusX (fun r => 2 * ↑(s17Choose (K + 1) m) * fpsNegBinom (2 * (K + 1) + 1) r) n = _
      rw [hs0, hs1, fpsOnePlusX_mul_negBinom (2 * (K + 1)) n, hmul68 (fpsNegBinom (2 * (K + 1)))]
      generalize (s17Choose (K + 1) m : Int) = c
      have ha : c * (6 * fpsMul fpsOnePlusX (fpsNegBinom (2 * (K + 1))) n) =
          6 * c * fpsMul fpsOnePlusX (fpsNegBinom (2 * (K + 1))) n := by ac_rfl
      have hb : c * (2 * fpsShift (fpsNegBinom (2 * (K + 1))) n) =
          2 * c * fpsShift (fpsNegBinom (2 * (K + 1))) n := by ac_rfl
      rw [Int.mul_add, ha, hb]
      omega
  have hN : 2 * N + 2 = 2 * (N + 1) := by omega
  rw [hN, hpair N]
  have hsumE : ∀ r, r ≤ n → fpsSumEvenBinom m r =
      (List.range (N + 1)).foldl (fun acc k => acc + (s17Choose k m : Int) * fpsNegBinom (2 * k) r) 0 :=
    fun r hr => fpsSumEvenBinom_eq_fold m N r (by omega)
  have hmulR : fpsMul fps6Plus8X (fpsSumEvenBinom m) n =
      fpsMul fps6Plus8X (fun r => (List.range (N + 1)).foldl
        (fun acc k => acc + (s17Choose k m : Int) * fpsNegBinom (2 * k) r) 0) n := by
    unfold fpsMul
    apply list_foldl_range_congr (n + 1)
    intro i _
    rw [hsumE (n - i) (by omega)]
  rw [hmulR, fps_sum_finite_mul fps6Plus8X N
    (fun k r => (s17Choose k m : Int) * fpsNegBinom (2 * k) r) n]
  apply list_foldl_range_congr (N + 1)
  intro k _
  unfold fpsMul
  rw [← list_foldl_range_smul]
  exact list_foldl_range_congr (n + 1) _ _ (fun i _ => by dsimp only; ac_rfl)

private theorem fpsOnePlus2X_eq : ∀ n, fpsOnePlus2X n = fpsMul fpsOnePlusX fpsOnePlusX n - fpsX2 n := by
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        have hl : fpsOnePlus2X (n + 3) = 0 := rfl
        have hx : fpsX2 (n + 3) = 0 := rfl
        have hm : fpsMul fpsOnePlusX fpsOnePlusX (n + 3) = 0 := by
          unfold fpsMul
          rw [list_foldl_range_shift, list_foldl_range_shift]
          have h0 : fpsOnePlusX 0 = 1 := rfl
          have h1 : fpsOnePlusX (0 + 1) = 1 := rfl
          have ho1 : fpsOnePlusX (n + 3) = 0 := rfl
          have ho2 : fpsOnePlusX (n + 3 - 1) = 0 := by
            have : n + 3 - 1 = n + 2 := by omega
            rw [this]; rfl
          have hr : (List.range (n + 2)).foldl
              (fun acc i => acc + fpsOnePlusX (i + 1 + 1) * fpsOnePlusX (n + 3 - (i + 1 + 1))) 0 = 0 := by
            have hc : (List.range (n + 2)).foldl
                (fun acc i => acc + fpsOnePlusX (i + 1 + 1) * fpsOnePlusX (n + 3 - (i + 1 + 1))) 0 =
                (List.range (n + 2)).foldl (fun acc _ => acc + (0 : Int)) 0 :=
              list_foldl_range_congr (n + 2) _ _ (fun i _ => by simp [fpsOnePlusX])
            rw [hc, list_foldl_range_zero_const]
          have hsub0 : n + 3 - 0 = n + 3 := by omega
          have hsub1 : n + 3 - (0 + 1) = n + 3 - 1 := by omega
          have hadd3 : n + 1 + 1 + 1 = n + 3 := by omega
          rw [hr, h0, h1, hsub0, hsub1, ho1, ho2]
          omega
        change fpsOnePlus2X (n + 3) = fpsMul fpsOnePlusX fpsOnePlusX (n + 3) - fpsX2 (n + 3)
        rw [hl, hx, hm]
        rfl

private theorem fpsOnePlus2X_mul_negBinom_even (k n : Nat) :
    fpsMul fpsOnePlus2X (fpsNegBinom (2 * (k + 1))) n =
      fpsShiftK 2 (fpsNegBinom (2 * k)) n - fpsShiftK 2 (fpsNegBinom (2 * (k + 1))) n := by
  have heq : fpsMul fpsOnePlus2X (fpsNegBinom (2 * (k + 1))) n =
      fpsMul (fpsSub (fpsMul fpsOnePlusX fpsOnePlusX) fpsX2) (fpsNegBinom (2 * (k + 1))) n := by
    unfold fpsMul fpsSub
    exact list_foldl_range_congr (n + 1) _ _ (fun i _ => by rw [fpsOnePlus2X_eq i]; rfl)
  have hsub : ∀ f g h : Nat → Int, fpsMul (fpsSub f g) h n = fpsMul f h n - fpsMul g h n := by
    intro f g h; unfold fpsMul fpsSub
    have hc : (List.range (n + 1)).foldl (fun acc i => acc + (f i - g i) * h (n - i)) 0 =
        (List.range (n + 1)).foldl (fun acc i => acc + (f i * h (n - i) + -(g i * h (n - i)))) 0 :=
      list_foldl_range_congr (n + 1) _ _ (fun i _ => by rw [Int.sub_mul]; omega)
    rw [hc, list_foldl_range_add]
    have hneg : (List.range (n + 1)).foldl (fun acc i => acc + -(g i * h (n - i))) 0 =
        -(List.range (n + 1)).foldl (fun acc i => acc + g i * h (n - i)) 0 := by
      have := list_foldl_range_smul (n + 1) (-1) (fun i => g i * h (n - i))
      have h1 : (List.range (n + 1)).foldl (fun acc i => acc + -(g i * h (n - i))) 0 =
          (List.range (n + 1)).foldl (fun acc i => acc + (-1) * (g i * h (n - i))) 0 :=
        list_foldl_range_congr (n + 1) _ _ (fun i _ => by omega)
      rw [h1, this]; omega
    omega
  rw [heq, hsub]
  have hA : fpsMul (fpsMul fpsOnePlusX fpsOnePlusX) (fpsNegBinom (2 * (k + 1))) n =
      fpsShiftK 2 (fpsNegBinom (2 * k)) n := by
    rw [fpsMul_assoc]
    have hs1 : ∀ r, fpsMul fpsOnePlusX (fpsNegBinom (2 * (k + 1))) r = fpsShift (fpsNegBinom (2 * k + 1)) r :=
      fun r => fpsOnePlusX_mul_negBinom (2 * k + 1) r
    have h1 : fpsMul fpsOnePlusX (fpsMul fpsOnePlusX (fpsNegBinom (2 * (k + 1)))) n =
        fpsMul fpsOnePlusX (fpsShift (fpsNegBinom (2 * k + 1))) n := by
      unfold fpsMul; exact list_foldl_range_congr (n + 1) _ _ (fun i _ => by
        change fpsOnePlusX i * fpsMul fpsOnePlusX (fpsNegBinom (2 * (k + 1))) (n - i) = _
        rw [hs1])
    have hc : fpsMul (fpsNegBinom (2 * k + 1)) fpsOnePlusX =
        fpsMul fpsOnePlusX (fpsNegBinom (2 * k + 1)) := funext (fpsMul_comm _ _)
    rw [h1, fpsMul_comm, fpsShift_mul, hc]
    cases n with
    | zero => rfl
    | succ n' =>
      simp only [fpsShift, fpsShiftK]
      rw [fpsOnePlusX_mul_negBinom (2 * k) n']
      cases n' <;> rfl
  have hB : fpsMul fpsX2 (fpsNegBinom (2 * (k + 1))) n =
      fpsShiftK 2 (fpsNegBinom (2 * (k + 1))) n := by
    have hx2 : fpsX2 = fpsShiftK 2 (fun k => if k = 0 then (1 : Int) else 0) := by
      funext r; rcases r with _ | _ | _ | r <;> rfl
    rw [hx2, fpsShiftK_mul_left]
    cases n with
    | zero => rfl
    | succ n' => cases n' with
      | zero => rfl
      | succ n'' => simp [fpsShiftK, fpsShift, fps_one_mul]
  rw [hA, hB]

private theorem fpsShiftK_add (a b : Nat) (f : Nat → Int) (n : Nat) :
    fpsShiftK a (fpsShiftK b f) n = fpsShiftK (a + b) f n := by
  induction a generalizing n with
  | zero => simp [fpsShiftK]
  | succ a ih =>
    cases n with
    | zero => simp [fpsShiftK, fpsShift, Nat.succ_add]
    | succ n =>
      simp only [fpsShiftK, fpsShift, Nat.succ_add]
      exact ih n

private theorem fpsShiftK_mul_right (k : Nat) (f g : Nat → Int) (n : Nat) :
    fpsMul f (fpsShiftK k g) n = fpsShiftK k (fpsMul f g) n := by
  rw [fpsMul_comm, fpsShiftK_mul_left]
  have hcomm : fpsMul g f = fpsMul f g := funext (fpsMul_comm g f)
  rw [hcomm]

private theorem fpsOnePlus2X_mul_sumEvenBinom_step (m n : Nat) :
    fpsMul fpsOnePlus2X (fpsSumEvenBinom (m + 1)) n = fpsShiftK 2 (fpsSumEvenBinom m) n := by
  let N := n + 1
  have hsumE : ∀ r, r ≤ n → fpsSumEvenBinom (m + 1) r =
      (List.range (N + 1)).foldl (fun acc k => acc + (s17Choose k (m + 1) : Int) * fpsNegBinom (2 * k) r) 0 :=
    fun r hr => fpsSumEvenBinom_eq_fold (m + 1) N r (by omega)
  have hmulL : fpsMul fpsOnePlus2X (fpsSumEvenBinom (m + 1)) n =
      fpsMul fpsOnePlus2X (fun r => (List.range (N + 1)).foldl
        (fun acc k => acc + (s17Choose k (m + 1) : Int) * fpsNegBinom (2 * k) r) 0) n := by
    unfold fpsMul; apply list_foldl_range_congr (n + 1); intro i _
    rw [hsumE (n - i) (by omega)]
  rw [hmulL, fps_sum_finite_mul fpsOnePlus2X N
    (fun k r => (s17Choose k (m + 1) : Int) * fpsNegBinom (2 * k) r) n]
  have htel : ∀ K : Nat,
      (List.range (K + 1)).foldl (fun acc k => acc +
        fpsMul fpsOnePlus2X (fun r => (s17Choose k (m + 1) : Int) * fpsNegBinom (2 * k) r) n) 0 =
      (List.range K).foldl (fun acc k => acc +
        (s17Choose k m : Int) * fpsShiftK 2 (fpsNegBinom (2 * k)) n) 0 -
      (s17Choose K (m + 1) : Int) * fpsShiftK 2 (fpsNegBinom (2 * K)) n := by
    intro K
    induction K with
    | zero =>
      have hr1 : List.range (0 + 1) = [0] := rfl
      rw [hr1]
      simp only [List.foldl_cons, List.foldl_nil, Int.zero_add, s17Choose_zero_succ, Int.ofNat_zero,
        Int.zero_mul, Int.zero_sub]
      unfold fpsMul
      have hc : (List.range (n + 1)).foldl (fun acc i => acc + fpsOnePlus2X i * ((fun _ => (0 : Int)) (n - i))) 0 =
          (List.range (n + 1)).foldl (fun acc _ => acc + (0 : Int)) 0 :=
        list_foldl_range_congr (n + 1) _ _ (fun i _ => by simp)
      rw [hc, list_foldl_range_zero_const]
      rfl
    | succ K ihK =>
      rw [list_foldl_range_zero_add, ihK, list_foldl_range_zero_add]
      have hsm : fpsMul fpsOnePlus2X (fun r => (s17Choose (K + 1) (m + 1) : Int) * fpsNegBinom (2 * (K + 1)) r) n =
          (s17Choose (K + 1) (m + 1) : Int) * fpsMul fpsOnePlus2X (fpsNegBinom (2 * (K + 1))) n := by
        unfold fpsMul; rw [← list_foldl_range_smul]
        exact list_foldl_range_congr (n + 1) _ _ (fun i _ => by dsimp only; ac_rfl)
      rw [hsm, fpsOnePlus2X_mul_negBinom_even K n]
      have hch : s17Choose (K + 1) (m + 1) = s17Choose K m + s17Choose K (m + 1) :=
        s17Choose_succ_succ K m
      have hcast : ((s17Choose K m + s17Choose K (m + 1) : Nat) : Int) =
          (s17Choose K m : Int) + (s17Choose K (m + 1) : Int) := by simp [Int.ofNat_add]
      rw [hch, hcast, Int.mul_sub, Int.add_mul, Int.add_mul]
      omega
  have hN_gt : fpsShiftK 2 (fpsNegBinom (2 * N)) n = 0 := by
    rw [fpsShiftK_spec]
    split
    · rfl
    · exact fpsNegBinom_gt _ _ (by omega)
  rw [htel N, hN_gt, Int.mul_zero, Int.sub_zero]
  rw [fpsShiftK_spec]
  by_cases hn2 : n < 2
  · have h0 : ∀ k, fpsShiftK 2 (fpsNegBinom (2 * k)) n = 0 := fun k => by rw [fpsShiftK_spec]; simp [hn2]
    have hzero : (List.range N).foldl (fun acc k => acc + (s17Choose k m : Int) * 0) 0 = 0 := by
      have hc : (List.range N).foldl (fun acc k => acc + (s17Choose k m : Int) * 0) 0 =
          (List.range N).foldl (fun acc _ => acc + (0 : Int)) 0 :=
        list_foldl_range_congr N _ _ (fun k _ => by simp)
      rw [hc, list_foldl_range_zero_const]
    simp only [hn2, ↓reduceIte]
    rw [list_foldl_range_congr N _ _ (fun k _ => by rw [h0 k]), hzero]
  · simp only [hn2, ↓reduceIte]
    rw [fpsSumEvenBinom_eq_fold m (N - 1) (n - 2) (by omega)]
    have hN_eq : N = (N - 1) + 1 := by omega
    rw [hN_eq]
    apply list_foldl_range_congr ((N - 1) + 1)
    intro k _
    rw [fpsShiftK_spec]
    simp [hn2]

private theorem fpsOnePlus2X_mul_sumEvenBinom :
    ∀ m n : Nat,
      fpsMul fpsOnePlus2X (fpsSumEvenBinom m) n =
        fpsMul fpsOnePlusX (fpsShiftK (2 * m) (fpsNegBinom2 m)) n := by
  intro m
  induction m with
  | zero =>
    intro n
    let N := n + 1
    have hsumE : ∀ r, r ≤ n → fpsSumEvenBinom 0 r =
        (List.range (N + 1)).foldl (fun acc k => acc + (s17Choose k 0 : Int) * fpsNegBinom (2 * k) r) 0 :=
      fun r hr => fpsSumEvenBinom_eq_fold 0 N r (by omega)
    have hmulL : fpsMul fpsOnePlus2X (fpsSumEvenBinom 0) n =
        fpsMul fpsOnePlus2X (fun r => (List.range (N + 1)).foldl
          (fun acc k => acc + fpsNegBinom (2 * k) r) 0) n := by
      unfold fpsMul
      apply list_foldl_range_congr (n + 1)
      intro i _
      rw [hsumE (n - i) (by omega)]
      congr 1
      apply list_foldl_range_congr (N + 1)
      intro k _; simp [s17Choose_zero_right]
    rw [hmulL, fps_sum_finite_mul fpsOnePlus2X N (fun k r => fpsNegBinom (2 * k) r) n]
    have htel : ∀ K : Nat,
        (List.range (K + 1)).foldl (fun acc k => acc + fpsMul fpsOnePlus2X (fpsNegBinom (2 * k)) n) 0 =
          if K = 0 then fpsMul fpsOnePlus2X (fpsNegBinom 0) n
          else fpsMul fpsOnePlus2X (fpsNegBinom 0) n +
            fpsShiftK 2 (fpsNegBinom 0) n - fpsShiftK 2 (fpsNegBinom (2 * K)) n := by
      intro K
      induction K with
      | zero => simp [List.range_succ]
      | succ K ih =>
        rw [list_foldl_range_zero_add, ih, fpsOnePlus2X_mul_negBinom_even K n]
        cases K with
        | zero => simp; omega
        | succ K' =>
          have hne1 : K' + 1 ≠ 0 := by omega
          have hne2 : K' + 1 + 1 ≠ 0 := by omega
          simp only [hne1, hne2, ↓reduceIte]
          omega
    have hN_gt : fpsShiftK 2 (fpsNegBinom (2 * N)) n = 0 := by
      rw [fpsShiftK_spec]
      split
      · rfl
      · exact fpsNegBinom_gt _ _ (by omega)
    rw [htel N, hN_gt]
    have hN0 : N ≠ 0 := by omega
    simp only [hN0, ↓reduceIte, Int.sub_zero]
    have hnb0_2x : fpsMul fpsOnePlus2X (fpsNegBinom 0) n + fpsShiftK 2 (fpsNegBinom 0) n =
        fpsMul (fpsMul fpsOnePlusX fpsOnePlusX) (fpsNegBinom 0) n := by
      have heq : fpsMul fpsOnePlus2X (fpsNegBinom 0) n =
          fpsMul (fpsSub (fpsMul fpsOnePlusX fpsOnePlusX) fpsX2) (fpsNegBinom 0) n := by
        unfold fpsMul fpsSub; exact list_foldl_range_congr (n + 1) _ _ (fun i _ => by rw [fpsOnePlus2X_eq i]; rfl)
      have hsub : fpsMul (fpsSub (fpsMul fpsOnePlusX fpsOnePlusX) fpsX2) (fpsNegBinom 0) n =
          fpsMul (fpsMul fpsOnePlusX fpsOnePlusX) (fpsNegBinom 0) n - fpsMul fpsX2 (fpsNegBinom 0) n := by
        unfold fpsMul fpsSub
        have hc : (List.range (n + 1)).foldl (fun acc i => acc + (fpsMul fpsOnePlusX fpsOnePlusX i - fpsX2 i) *
            fpsNegBinom 0 (n - i)) 0 =
            (List.range (n + 1)).foldl (fun acc i => acc + (fpsMul fpsOnePlusX fpsOnePlusX i * fpsNegBinom 0 (n - i) +
              -(fpsX2 i * fpsNegBinom 0 (n - i)))) 0 :=
          list_foldl_range_congr (n + 1) _ _ (fun i _ => by rw [Int.sub_mul]; omega)
        change (List.range (n + 1)).foldl (fun acc i => acc + (fpsMul fpsOnePlusX fpsOnePlusX i - fpsX2 i) *
            fpsNegBinom 0 (n - i)) 0 =
          (List.range (n + 1)).foldl (fun acc i => acc + fpsMul fpsOnePlusX fpsOnePlusX i * fpsNegBinom 0 (n - i)) 0 -
          (List.range (n + 1)).foldl (fun acc i => acc + fpsX2 i * fpsNegBinom 0 (n - i)) 0
        rw [hc, list_foldl_range_add]
        have hneg : (List.range (n + 1)).foldl (fun acc i => acc + -(fpsX2 i * fpsNegBinom 0 (n - i))) 0 =
            -(List.range (n + 1)).foldl (fun acc i => acc + fpsX2 i * fpsNegBinom 0 (n - i)) 0 := by
          have := list_foldl_range_smul (n + 1) (-1) (fun i => fpsX2 i * fpsNegBinom 0 (n - i))
          have h1 : (List.range (n + 1)).foldl (fun acc i => acc + -(fpsX2 i * fpsNegBinom 0 (n - i))) 0 =
              (List.range (n + 1)).foldl (fun acc i => acc + (-1) * (fpsX2 i * fpsNegBinom 0 (n - i))) 0 :=
            list_foldl_range_congr (n + 1) _ _ (fun i _ => by omega)
          rw [h1, this]; omega
        omega
      have hx2_0 : fpsMul fpsX2 (fpsNegBinom 0) n = fpsShiftK 2 (fpsNegBinom 0) n := by
        have hx2 : fpsX2 = fpsShiftK 2 (fun k => if k = 0 then (1 : Int) else 0) := by
          funext r; rcases r with _ | _ | _ | r <;> rfl
        rw [hx2, fpsShiftK_mul_left]
        cases n with
        | zero => rfl
        | succ n' => cases n' with
          | zero => rfl
          | succ n'' => simp [fpsShiftK, fpsShift, fps_one_mul]
      rw [heq, hsub, hx2_0]
      omega
    rw [hnb0_2x, fpsMul_assoc]
    have h1p : fpsMul fpsOnePlusX (fpsMul fpsOnePlusX (fpsNegBinom 0)) n =
        fpsMul fpsOnePlusX (fun k => if k = 0 then (1 : Int) else 0) n := by
      unfold fpsMul; exact list_foldl_range_congr (n + 1) _ _ (fun i _ => by
        change fpsOnePlusX i * fpsMul fpsOnePlusX (fpsNegBinom 0) (n - i) = _
        rw [fpsOnePlusX_mul_negBinom0])
    rw [h1p]
    have hrhs : fpsMul fpsOnePlusX (fpsShiftK (2 * 0) (fpsNegBinom2 0)) n =
        fpsMul fpsOnePlusX (fun k => if k = 0 then (1 : Int) else 0) n := by
      unfold fpsMul; apply list_foldl_range_congr (n + 1); intro i _
      simp [fpsShiftK, fpsNegBinom2]
    exact hrhs.symm
  | succ m ih =>
    apply fps_cancel_onePlus2X
    intro n
    have hL : fpsMul fpsOnePlus2X (fpsMul fpsOnePlus2X (fpsSumEvenBinom (m + 1))) n =
        fpsShiftK 2 (fpsMul fpsOnePlus2X (fpsSumEvenBinom m)) n := by
      have h1 : fpsMul fpsOnePlus2X (fpsMul fpsOnePlus2X (fpsSumEvenBinom (m + 1))) n =
          fpsMul fpsOnePlus2X (fpsShiftK 2 (fpsSumEvenBinom m)) n := by
        unfold fpsMul; exact list_foldl_range_congr (n + 1) _ _ (fun i _ => by
          change fpsOnePlus2X i * fpsMul fpsOnePlus2X (fpsSumEvenBinom (m + 1)) (n - i) = _
          rw [fpsOnePlus2X_mul_sumEvenBinom_step m (n - i)])
      rw [h1, fpsShiftK_mul_right]
    have hM : fpsShiftK 2 (fpsMul fpsOnePlus2X (fpsSumEvenBinom m)) n =
        fpsMul fpsOnePlusX (fpsShiftK (2 * (m + 1)) (fpsNegBinom2 m)) n := by
      have h1 : fpsShiftK 2 (fpsMul fpsOnePlus2X (fpsSumEvenBinom m)) n =
          fpsShiftK 2 (fpsMul fpsOnePlusX (fpsShiftK (2 * m) (fpsNegBinom2 m))) n := by
        rw [fpsShiftK_spec, fpsShiftK_spec]
        split
        · rfl
        · exact ih (n - 2)
      rw [h1, ← fpsShiftK_mul_right]
      unfold fpsMul
      apply list_foldl_range_congr (n + 1)
      intro i _
      rw [fpsShiftK_add]
      have h2m : 2 + 2 * m = 2 * (m + 1) := by omega
      rw [h2m]
    have hR : fpsMul fpsOnePlus2X (fpsMul fpsOnePlusX (fpsShiftK (2 * (m + 1)) (fpsNegBinom2 (m + 1)))) n =
        fpsMul fpsOnePlusX (fpsShiftK (2 * (m + 1)) (fpsNegBinom2 m)) n := by
      have hcomm : fpsMul fpsOnePlus2X fpsOnePlusX = fpsMul fpsOnePlusX fpsOnePlus2X :=
        funext (fpsMul_comm fpsOnePlus2X fpsOnePlusX)
      have hs2x : fpsMul fpsOnePlus2X (fpsShiftK (2 * (m + 1)) (fpsNegBinom2 (m + 1))) =
          fpsShiftK (2 * (m + 1)) (fpsMul fpsOnePlus2X (fpsNegBinom2 (m + 1))) :=
        funext (fpsShiftK_mul_right (2 * (m + 1)) fpsOnePlus2X (fpsNegBinom2 (m + 1)))
      have hs1x : fpsMul fpsOnePlusX (fpsShiftK (2 * (m + 1)) (fpsNegBinom2 m)) =
          fpsShiftK (2 * (m + 1)) (fpsMul fpsOnePlusX (fpsNegBinom2 m)) :=
        funext (fpsShiftK_mul_right (2 * (m + 1)) fpsOnePlusX (fpsNegBinom2 m))
      rw [← fpsMul_assoc, hcomm, fpsMul_assoc, hs2x, fpsShiftK_mul_right, hs1x]
      rw [fpsShiftK_spec, fpsShiftK_spec]
      split
      · rfl
      · unfold fpsMul; apply list_foldl_range_congr (n - 2 * (m + 1) + 1); intro i _
        congr 1
        exact fpsOnePlus2X_mul_negBinom2 m (n - 2 * (m + 1) - i)
    rw [hL, hM, hR]

/-- Key formal-power-series lemma for `No-Go #20`:
    `(1 + 2u) * ∑_n fpsRowM m n * u^n = (6 + 8u) * u^{2m} * (1 + 2u)^{-m}` for all `m, n : Nat`! -/
private theorem fps_rowM_generating_eq (m n : Nat) :
    fpsMul fpsOnePlus2X (fpsRowM m) n =
      fpsMul fps6Plus8X (fpsShiftK (2 * m) (fpsNegBinom2 m)) n := by
  apply fps_cancel_onePlusX
  intro r
  have hc12 : fpsMul fpsOnePlusX fpsOnePlus2X = fpsMul fpsOnePlus2X fpsOnePlusX :=
    funext (fpsMul_comm fpsOnePlusX fpsOnePlus2X)
  have h1 : fpsMul fpsOnePlusX (fpsMul fpsOnePlus2X (fpsRowM m)) r =
      fpsMul fpsOnePlus2X (fpsMul fpsOnePlusX (fpsRowM m)) r := by
    rw [← fpsMul_assoc, hc12, fpsMul_assoc]
  rw [h1]
  have h2 : fpsMul fpsOnePlus2X (fpsMul fpsOnePlusX (fpsRowM m)) r =
      fpsMul fpsOnePlus2X (fpsMul fps6Plus8X (fpsSumEvenBinom m)) r := by
    unfold fpsMul; exact list_foldl_range_congr (r + 1) _ _ (fun i _ => by
      change fpsOnePlus2X i * fpsMul fpsOnePlusX (fpsRowM m) (r - i) =
        fpsOnePlus2X i * fpsMul fps6Plus8X (fpsSumEvenBinom m) (r - i)
      rw [fpsOnePlusX_mul_rowM m (r - i)])
  have hc26 : fpsMul fpsOnePlus2X fps6Plus8X = fpsMul fps6Plus8X fpsOnePlus2X :=
    funext (fpsMul_comm fpsOnePlus2X fps6Plus8X)
  rw [h2, ← fpsMul_assoc, hc26, fpsMul_assoc]
  have h3 : fpsMul fps6Plus8X (fpsMul fpsOnePlus2X (fpsSumEvenBinom m)) r =
      fpsMul fps6Plus8X (fpsMul fpsOnePlusX (fpsShiftK (2 * m) (fpsNegBinom2 m))) r := by
    unfold fpsMul; exact list_foldl_range_congr (r + 1) _ _ (fun i _ => by
      change fps6Plus8X i * fpsMul fpsOnePlus2X (fpsSumEvenBinom m) (r - i) =
        fps6Plus8X i * fpsMul fpsOnePlusX (fpsShiftK (2 * m) (fpsNegBinom2 m)) (r - i)
      rw [fpsOnePlus2X_mul_sumEvenBinom m (r - i)])
  have hc61 : fpsMul fps6Plus8X fpsOnePlusX = fpsMul fpsOnePlusX fps6Plus8X :=
    funext (fpsMul_comm fps6Plus8X fpsOnePlusX)
  rw [h3, ← fpsMul_assoc, hc61, fpsMul_assoc]

private theorem fps6Plus8X_mul (g : Nat → Int) (n : Nat) :
    fpsMul fps6Plus8X g n = 6 * g n + (if n = 0 then 0 else 8 * g (n - 1)) := by
  cases n with
  | zero =>
    simp [fpsMul, fps6Plus8X, List.range_succ]
  | succ n =>
    unfold fpsMul
    rw [list_foldl_range_shift, list_foldl_range_shift]
    have hrest : (List.range n).foldl
        (fun acc i => acc + fps6Plus8X (i + 1 + 1) * g (n + 1 - (i + 1 + 1))) 0 = 0 := by
      have hc : (List.range n).foldl
          (fun acc i => acc + fps6Plus8X (i + 1 + 1) * g (n + 1 - (i + 1 + 1))) 0 =
          (List.range n).foldl (fun acc _ => acc + (0 : Int)) 0 :=
        list_foldl_range_congr n _ _ (fun i _ => by simp [fps6Plus8X])
      rw [hc, list_foldl_range_zero_const]
    have h0 : fps6Plus8X 0 = 6 := rfl
    have h1 : fps6Plus8X (0 + 1) = 8 := rfl
    have hsub0 : n + 1 - 0 = n + 1 := by omega
    have hsub1 : n + 1 - (0 + 1) = n := by omega
    have hne : n + 1 ≠ 0 := by omega
    rw [hrest, h0, h1, hsub0, hsub1]
    simp [hne]

/-- Direct closed-form equality between `mahlerPsiRecCoeff` and the FPS product
    `(6 + 8u) * u^{2m} * (1 + 2u)^{-m}`! -/
private theorem mahlerPsiRecCoeff_eq_fps (n m : Nat) (hm : 1 ≤ m) :
    mahlerPsiRecCoeff n m =
      fpsMul fps6Plus8X (fpsShiftK (2 * m) (fpsNegBinom2 m)) n := by
  have hm0 : m ≠ 0 := by omega
  by_cases hlt : n < 2 * m
  · simp only [mahlerPsiRecCoeff, hm0, hlt, false_or, or_true, ↓reduceIte]
    rw [fps6Plus8X_mul, fpsShiftK_spec, fpsShiftK_spec]
    have hlt1 : n - 1 < 2 * m := by omega
    simp [hlt, hlt1]
  · have hn_ge : 2 * m ≤ n := by omega
    let r := n - 2 * m
    have hmul_val : fpsMul fps6Plus8X (fpsShiftK (2 * m) (fpsNegBinom2 m)) n =
        6 * fpsNegBinom2 m r + (if r = 0 then 0 else 8 * fpsNegBinom2 m (r - 1)) := by
      rw [fps6Plus8X_mul, fpsShiftK_spec]
      simp only [hlt, ↓reduceIte]
      have hr_eq : n - 2 * m = r := rfl
      rw [hr_eq]
      congr 1
      by_cases hr0 : r = 0
      · have hn_eq : n = 2 * m := by omega
        subst hn_eq
        have hlt1 : 2 * m - 1 < 2 * m := by omega
        split
        · simp [hr0]
        · rw [fpsShiftK_spec]; simp [hr0, hlt1]
      · have hn_pos : n ≠ 0 := by omega
        have hn1_ge : ¬ (n - 1 < 2 * m) := by omega
        have hsub1 : n - 1 - 2 * m = r - 1 := by omega
        simp only [hn_pos, hr0, ↓reduceIte]
        rw [fpsShiftK_spec]
        simp [hn1_ge, hsub1]
    rw [hmul_val]
    simp only [mahlerPsiRecCoeff, hm0, hlt, or_self, ↓reduceIte]
    change (if m = 1 then if r = 0 then 6 else 2 * (-2 : Int) ^ r
        else (-2 : Int) ^ r * (2 * (s17Choose (m + r - 1) r : Int) + 4 * (s17Choose (m + r - 2) r : Int))) =
      6 * fpsNegBinom2 m r + if r = 0 then 0 else 8 * fpsNegBinom2 m (r - 1)
    by_cases hm1 : m = 1
    · subst hm1
      cases r with
      | zero => simp [fpsNegBinom2, s17Choose_zero_right]
      | succ r' =>
        have hne0 : r' + 1 ≠ 0 := by omega
        have h10 : (1 : Nat) ≠ 0 := by omega
        have hc1 : 1 + (r' + 1) - 1 = r' + 1 := by omega
        have hc2 : 1 + r' - 1 = r' := by omega
        simp only [hne0, ↓reduceIte, fpsNegBinom2, h10, Nat.add_sub_cancel_right, hc1, hc2,
          s17Choose_self, Int.ofNat_one, Int.mul_one]
        rw [Int.pow_succ]
        omega
    · have hm2 : 2 ≤ m := by omega
      cases r with
      | zero =>
        simp only [Nat.add_zero, s17Choose_zero_right, Int.ofNat_one, Int.pow_zero, Int.one_mul,
          ↓reduceIte, Int.add_zero, fpsNegBinom2, hm0]
        omega
      | succ r' =>
        have hne0 : r' + 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte, fpsNegBinom2, hm0, Nat.add_sub_cancel_right]
        have hp : (-2 : Int) ^ (r' + 1) = -2 * (-2 : Int) ^ r' := by
          rw [Int.pow_succ]; omega
        have hch : s17Choose (m + (r' + 1) - 1) (r' + 1) =
            s17Choose (m + r' - 1) r' + s17Choose (m + (r' + 1) - 2) (r' + 1) := by
          have h1 : m + (r' + 1) - 1 = (m + r' - 1) + 1 := by omega
          have h2 : m + (r' + 1) - 2 = m + r' - 1 := by omega
          rw [h1, h2, s17Choose_succ_succ]
        have hcast : ((s17Choose (m + r' - 1) r' + s17Choose (m + (r' + 1) - 2) (r' + 1) : Nat) : Int) =
            (s17Choose (m + r' - 1) r' : Int) + (s17Choose (m + (r' + 1) - 2) (r' + 1) : Int) := by
          simp [Int.ofNat_add]
        rw [hch, hcast, hp]
        simp only [hm1, ↓reduceIte]
        generalize (-2 : Int) ^ r' = p
        generalize (s17Choose (m + r' - 1) r' : Int) = c1
        generalize (s17Choose (m + (r' + 1) - 2) (r' + 1) : Int) = c2
        have m2 : ∀ a b x y : Int, (a * x) * (b * y) = (a * b) * (x * y) := fun a b x y => by
          rw [Int.mul_assoc, Int.mul_comm x (b * y), Int.mul_assoc, Int.mul_comm y x, ← Int.mul_assoc]
        have m1 : ∀ a b x y : Int, a * (b * x * y) = (a * b) * (x * y) := fun a b x y => by
          rw [Int.mul_assoc b x y, ← Int.mul_assoc a b (x * y)]
        have hlin : (-2 * p) * (2 * (c1 + c2) + 4 * c2) =
            6 * (-2 * p * (c1 + c2)) + 8 * (p * c1) := by
          rw [Int.mul_add (-2 * p) (2 * (c1 + c2)) (4 * c2), Int.mul_add (2 : Int) c1 c2,
            Int.mul_add (-2 * p) (2 * c1) (2 * c2),
            m2 (-2) 2 p c1, m2 (-2) 2 p c2, m2 (-2) 4 p c2]
          rw [Int.mul_add (-2 * p) c1 c2, Int.mul_add 6 (-2 * p * c1) (-2 * p * c2)]
          rw [m1 6 (-2) p c1, m1 6 (-2) p c2]
          generalize p * c1 = u; generalize p * c2 = v
          omega
        exact hlin

private theorem list_foldl_range_comm (A B : Nat) (F : Nat → Nat → Int) :
    (List.range A).foldl (fun acc i => acc + (List.range B).foldl (fun acc2 j => acc2 + F i j) 0) 0 =
      (List.range B).foldl (fun acc2 j => acc2 + (List.range A).foldl (fun acc i => acc + F i j) 0) 0 := by
  induction A with
  | zero =>
    have hc : (List.range B).foldl (fun acc2 _ => acc2 + (0 : Int)) 0 = 0 := list_foldl_range_zero_const B
    exact hc.symm
  | succ A ih =>
    rw [list_foldl_range_zero_add, ih]
    have hc : (List.range B).foldl (fun acc2 j => acc2 +
        (List.range (A + 1)).foldl (fun acc i => acc + F i j) 0) 0 =
        (List.range B).foldl (fun acc2 j => acc2 +
          ((List.range A).foldl (fun acc i => acc + F i j) 0 + F A j)) 0 :=
      list_foldl_range_congr B _ _ (fun j _ => list_foldl_range_zero_add A (fun i => F i j))
    rw [hc, list_foldl_range_add]

private theorem s17_int_pow_add (x : Int) (a b : Nat) :
    x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => rw [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | succ b ih => rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem s17_nat_one_le_pow (a b : Nat) (ha : 1 ≤ a) : 1 ≤ a ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.pow_succ]
    have hmul : 1 * 1 ≤ a ^ b * a := Nat.mul_le_mul ih ha
    omega

private theorem s17Choose_mul_assoc_le : ∀ (k m i : Nat),
    i ≤ m → m ≤ k →
    s17Choose k m * s17Choose m i = s17Choose k i * s17Choose (k - i) (m - i) := by
  intro k
  induction k with
  | zero =>
    intro m i him hmk
    have : i = 0 := by omega
    have : m = 0 := by omega
    subst_vars; decide
  | succ k ih =>
    intro m i him hmk
    cases i with
    | zero =>
      simp [s17Choose_zero_right]
    | succ i' =>
      cases m with
      | zero => omega
      | succ m' =>
        have hsub1 : k + 1 - (i' + 1) = k - i' := by omega
        have hsub2 : m' + 1 - (i' + 1) = m' - i' := by omega
        rw [hsub1, hsub2, s17Choose_succ_succ k m', s17Choose_succ_succ m' i',
          s17Choose_succ_succ k i']
        by_cases hmk' : m' = k
        · subst hmk'
          rw [s17Choose_self, s17Choose_gt (n := m') (k := m' + 1) (by omega), Nat.add_zero,
            s17Choose_self, Nat.one_mul, Nat.mul_one]
        · have hm_le : m' + 1 ≤ k := by omega
          by_cases him' : i' = m'
          · subst him'
            rw [Nat.sub_self, s17Choose_zero_right, s17Choose_self,
              s17Choose_gt (n := i') (k := i' + 1) (by omega), Nat.add_zero]
          · have hi_le : i' + 1 ≤ m' := by omega
            have ih1 := ih m' i' (by omega) (by omega)
            have ih2 := ih m' (i' + 1) hi_le (by omega)
            have ih4 := ih (m' + 1) (i' + 1) (by omega) hm_le
            have hm_sub2 : m' + 1 - (i' + 1) = m' - (i' + 1) + 1 := by omega
            rw [hm_sub2] at ih4
            have hsub3 : k - i' = (k - (i' + 1)) + 1 := by omega
            have hm_sub : m' - i' = (m' - (i' + 1)) + 1 := by omega
            rw [hsub3, hm_sub, s17Choose_succ_succ (k - (i' + 1)) (m' - (i' + 1))] at ih1
            have hexp2 : (s17Choose k m' + s17Choose k (m' + 1)) * (s17Choose m' i' + s17Choose m' (i' + 1)) =
                s17Choose k m' * s17Choose m' i' + s17Choose k m' * s17Choose m' (i' + 1) +
                s17Choose k (m' + 1) * s17Choose (m' + 1) (i' + 1) := by
              rw [Nat.add_mul, Nat.mul_add (s17Choose k m'), s17Choose_succ_succ m' i']
            rw [hexp2, ih1, ih2, ih4, hsub3, hm_sub, s17Choose_succ_succ (k - (i' + 1)) (m' - (i' + 1))]
            rw [Nat.add_mul, Nat.mul_add (s17Choose k i'), Nat.mul_add (s17Choose k (i' + 1))]
            omega

private theorem s17_alt_choose_sum : ∀ d : Nat,
    (List.range (d + 1)).foldl (fun acc r => acc + (-1 : Int) ^ r * (s17Choose d r : Int)) 0 =
      if d = 0 then 1 else 0 := by
  intro d
  induction d with
  | zero => decide
  | succ d ih =>
    have hne : d + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    rw [list_foldl_range_shift]
    have hlast : (List.range (d + 1)).foldl
        (fun acc r => acc + (-1 : Int) ^ (r + 1) * (s17Choose (d + 1) (r + 1) : Int)) 0 =
        (List.range d).foldl
          (fun acc r => acc + (-1 : Int) ^ (r + 1) * (s17Choose (d + 1) (r + 1) : Int)) 0 +
          (-1 : Int) ^ (d + 1) * (s17Choose (d + 1) (d + 1) : Int) :=
      list_foldl_range_zero_add d _
    have hsplit : (List.range d).foldl
        (fun acc r => acc + (-1 : Int) ^ (r + 1) * (s17Choose (d + 1) (r + 1) : Int)) 0 =
        (List.range d).foldl (fun acc r => acc + (-1 : Int) ^ (r + 1) * (s17Choose d r : Int)) 0 +
        (List.range d).foldl (fun acc r => acc + (-1 : Int) ^ (r + 1) * (s17Choose d (r + 1) : Int)) 0 := by
      have hc : (List.range d).foldl
          (fun acc r => acc + (-1 : Int) ^ (r + 1) * (s17Choose (d + 1) (r + 1) : Int)) 0 =
          (List.range d).foldl
            (fun acc r => acc + ((-1 : Int) ^ (r + 1) * (s17Choose d r : Int) +
              (-1 : Int) ^ (r + 1) * (s17Choose d (r + 1) : Int))) 0 :=
        list_foldl_range_congr d _ _ (fun r _ => by
          rw [s17Choose_succ_succ d r]
          have hcast : ((s17Choose d r + s17Choose d (r + 1) : Nat) : Int) =
              (s17Choose d r : Int) + (s17Choose d (r + 1) : Int) := by simp [Int.ofNat_add]
          rw [hcast, Int.mul_add])
      rw [hc, list_foldl_range_add]
    have hpart1 : (List.range d).foldl (fun acc r => acc + (-1 : Int) ^ (r + 1) * (s17Choose d r : Int)) 0 =
        -((List.range d).foldl (fun acc r => acc + (-1 : Int) ^ r * (s17Choose d r : Int)) 0) := by
      have hc : (List.range d).foldl (fun acc r => acc + (-1 : Int) ^ (r + 1) * (s17Choose d r : Int)) 0 =
          (List.range d).foldl (fun acc r => acc + (-1 : Int) * ((-1 : Int) ^ r * (s17Choose d r : Int))) 0 :=
        list_foldl_range_congr d _ _ (fun r _ => by
          rw [Int.pow_succ, Int.mul_comm ((-1 : Int) ^ r) (-1), Int.mul_assoc])
      rw [hc, list_foldl_range_smul]; omega
    have hpart2 : (-1 : Int) ^ 0 * (s17Choose (d + 1) 0 : Int) +
        (List.range d).foldl (fun acc r => acc + (-1 : Int) ^ (r + 1) * (s17Choose d (r + 1) : Int)) 0 =
        (List.range (d + 1)).foldl (fun acc r => acc + (-1 : Int) ^ r * (s17Choose d r : Int)) 0 := by
      rw [list_foldl_range_shift]
      simp [s17Choose_zero_right]
    have hfull1 : (List.range d).foldl (fun acc r => acc + (-1 : Int) ^ r * (s17Choose d r : Int)) 0 +
        (-1 : Int) ^ d * (s17Choose d d : Int) =
        (List.range (d + 1)).foldl (fun acc r => acc + (-1 : Int) ^ r * (s17Choose d r : Int)) 0 :=
      (list_foldl_range_zero_add d (fun r => (-1 : Int) ^ r * (s17Choose d r : Int))).symm
    rw [hlast, hsplit, hpart1, Int.add_assoc, ← Int.add_assoc _ _ ((-1 : Int) ^ (d + 1) * (s17Choose (d + 1) (d + 1) : Int))]
    have htail : (-1 : Int) ^ (d + 1) * (s17Choose (d + 1) (d + 1) : Int) =
        -((-1 : Int) ^ d * (s17Choose d d : Int)) := by
      rw [s17Choose_self, s17Choose_self, Int.pow_succ]; omega
    have h0' : (-1 : Int) ^ 0 * (s17Choose (d + 1) 0 : Int) +
        (-((List.range d).foldl (fun acc r => acc + (-1 : Int) ^ r * (s17Choose d r : Int)) 0) +
          (List.range d).foldl (fun acc r => acc + (-1 : Int) ^ (r + 1) * (s17Choose d (r + 1) : Int)) 0 +
          (-1 : Int) ^ (d + 1) * (s17Choose (d + 1) (d + 1) : Int)) =
        ((-1 : Int) ^ 0 * (s17Choose (d + 1) 0 : Int) +
          (List.range d).foldl (fun acc r => acc + (-1 : Int) ^ (r + 1) * (s17Choose d (r + 1) : Int)) 0) -
        ((List.range d).foldl (fun acc r => acc + (-1 : Int) ^ r * (s17Choose d r : Int)) 0 +
          (-1 : Int) ^ d * (s17Choose d d : Int)) := by
      rw [htail]; omega
    rw [h0', hpart2, hfull1]
    omega

private theorem newton_binomial_inversion (n k : Nat) (hk : k ≤ n) :
    (List.range (n + 1)).foldl
      (fun acc m => acc + (s17Choose k m : Int) * (3 : Int) ^ (n - m) * mahlerPsiScaled m) 0 =
      (3 : Int) ^ (n - popcountNat k) * psiPlusNum k := by
  have htrunc : (List.range (n + 1)).foldl
      (fun acc m => acc + (s17Choose k m : Int) * (3 : Int) ^ (n - m) * mahlerPsiScaled m) 0 =
      (List.range (k + 1)).foldl
        (fun acc m => acc + (s17Choose k m : Int) * (3 : Int) ^ (n - m) * mahlerPsiScaled m) 0 := by
    have hsp : n + 1 = (k + 1) + (n - k) := by omega
    rw [hsp]
    induction (n - k) with
    | zero => simp
    | succ d ih =>
      have hsp' : k + 1 + (d + 1) = (k + 1 + d) + 1 := by omega
      rw [hsp', list_foldl_range_zero_add, ih]
      rw [s17Choose_gt (n := k) (k := k + 1 + d) (by omega)]
      simp
  rw [htrunc]
  -- Pad inner sum `mahlerPsiScaled m` to `k + 1` using `s17Choose m i = 0` for `i > m`:
  have hpad : ∀ m, m ≤ k →
      mahlerPsiScaled m = (List.range (k + 1)).foldl
        (fun acc i => acc + (-1 : Int) ^ (m - i) * (s17Choose m i : Int) *
          (3 : Int) ^ (m - popcountNat i) * psiPlusNum i) 0 := by
    intro m hm
    unfold mahlerPsiScaled
    have hsp : k + 1 = (m + 1) + (k - m) := by omega
    rw [hsp]
    induction (k - m) with
    | zero => simp
    | succ d ih =>
      have hsp' : m + 1 + (d + 1) = (m + 1 + d) + 1 := by omega
      conv => rhs; rw [hsp', list_foldl_range_zero_add]
      rw [← ih, s17Choose_gt (n := m) (k := m + 1 + d) (by omega)]
      simp
  have hL : (List.range (k + 1)).foldl
      (fun acc m => acc + (s17Choose k m : Int) * (3 : Int) ^ (n - m) * mahlerPsiScaled m) 0 =
      (List.range (k + 1)).foldl (fun acc m => acc + (List.range (k + 1)).foldl (fun acc2 i => acc2 +
        (if i ≤ m then
          (s17Choose k m : Int) * (3 : Int) ^ (n - m) * ((-1 : Int) ^ (m - i) * (s17Choose m i : Int) *
            (3 : Int) ^ (m - popcountNat i) * psiPlusNum i)
        else 0)) 0) 0 := by
    apply list_foldl_range_congr (k + 1)
    intro m hm
    rw [hpad m (by omega), ← list_foldl_range_smul]
    apply list_foldl_range_congr (k + 1)
    intro i _
    by_cases him : i ≤ m
    · simp [him]
    · simp only [him, ↓reduceIte]
      rw [s17Choose_gt (n := m) (k := i) (by omega)]
      simp
  rw [hL, list_foldl_range_comm]
  have hinner : ∀ i, i < k + 1 →
      (List.range (k + 1)).foldl (fun acc m => acc +
        (if i ≤ m then
          (s17Choose k m : Int) * (3 : Int) ^ (n - m) * ((-1 : Int) ^ (m - i) * (s17Choose m i : Int) *
            (3 : Int) ^ (m - popcountNat i) * psiPlusNum i)
        else 0)) 0 =
      (if i = k then (3 : Int) ^ (n - popcountNat k) * psiPlusNum k else 0) := by
    intro i hi
    have hpop_i : popcountNat i ≤ i := popcountNat_le_nat i
    have hterm : ∀ m, m < k + 1 →
        (if i ≤ m then
          (s17Choose k m : Int) * (3 : Int) ^ (n - m) * ((-1 : Int) ^ (m - i) * (s17Choose m i : Int) *
            (3 : Int) ^ (m - popcountNat i) * psiPlusNum i)
        else 0) =
        ((s17Choose k i : Int) * (3 : Int) ^ (n - popcountNat i) * psiPlusNum i) *
          (if i ≤ m then (-1 : Int) ^ (m - i) * (s17Choose (k - i) (m - i) : Int) else 0) := by
      intro m hm
      by_cases him : i ≤ m
      · simp only [him, ↓reduceIte]
        have hp3 : (3 : Int) ^ (n - m) * (3 : Int) ^ (m - popcountNat i) = (3 : Int) ^ (n - popcountNat i) := by
          rw [← s17_int_pow_add]
          have : (n - m) + (m - popcountNat i) = n - popcountNat i := by omega
          rw [this]
        have hch : (s17Choose k m : Int) * (s17Choose m i : Int) =
            (s17Choose k i : Int) * (s17Choose (k - i) (m - i) : Int) := by
          have hn := s17Choose_mul_assoc_le k m i him (by omega)
          have hcast : ((s17Choose k m * s17Choose m i : Nat) : Int) =
              ((s17Choose k i * s17Choose (k - i) (m - i) : Nat) : Int) := by rw [hn]
          simpa [Int.ofNat_mul] using hcast
        calc (s17Choose k m : Int) * (3 : Int) ^ (n - m) * ((-1 : Int) ^ (m - i) * (s17Choose m i : Int) *
              (3 : Int) ^ (m - popcountNat i) * psiPlusNum i)
            = ((s17Choose k m : Int) * (s17Choose m i : Int)) *
                ((3 : Int) ^ (n - m) * (3 : Int) ^ (m - popcountNat i)) *
                ((-1 : Int) ^ (m - i) * psiPlusNum i) := by ac_rfl
          _ = ((s17Choose k i : Int) * (s17Choose (k - i) (m - i) : Int)) *
                (3 : Int) ^ (n - popcountNat i) * ((-1 : Int) ^ (m - i) * psiPlusNum i) := by rw [hch, hp3]
          _ = ((s17Choose k i : Int) * (3 : Int) ^ (n - popcountNat i) * psiPlusNum i) *
                ((-1 : Int) ^ (m - i) * (s17Choose (k - i) (m - i) : Int)) := by ac_rfl
      · simp [him]
    rw [list_foldl_range_congr (k + 1) _ _ hterm, list_foldl_range_smul]
    -- Re-index `m = i + r` for `0 ≤ r ≤ k - i`:
    have hshift : (List.range (k + 1)).foldl
        (fun acc m => acc + if i ≤ m then (-1 : Int) ^ (m - i) * (s17Choose (k - i) (m - i) : Int) else 0) 0 =
        (List.range (k - i + 1)).foldl
          (fun acc r => acc + (-1 : Int) ^ r * (s17Choose (k - i) r : Int)) 0 := by
      have hsp : k + 1 = i + (k - i + 1) := by omega
      rw [hsp]
      clear hterm hpop_i hi hk
      induction i with
      | zero => simp
      | succ i ih_i =>
        -- Wait: better prove `∑_{m=0}^{i + D - 1} (if i ≤ m then F(m - i) else 0) = ∑_{r=0}^{D-1} F r`!
        have hgen : ∀ (a b : Nat) (G : Nat → Int),
            (List.range (a + b)).foldl (fun acc m => acc + if a ≤ m then G (m - a) else 0) 0 =
            (List.range b).foldl (fun acc r => acc + G r) 0 := by
          intro a b G
          induction b with
          | zero =>
            simp only [Nat.add_zero, List.range_zero, List.foldl_nil]
            have hc : (List.range a).foldl (fun acc m => acc + if a ≤ m then G (m - a) else 0) 0 =
                (List.range a).foldl (fun acc _ => acc + (0 : Int)) 0 :=
              list_foldl_range_congr a _ _ (fun m hm => by
                have : ¬ (a ≤ m) := by omega
                simp [this])
            rw [hc, list_foldl_range_zero_const]
          | succ b ih_b =>
            rw [Nat.add_succ, list_foldl_range_zero_add, list_foldl_range_zero_add, ih_b]
            have hle : a ≤ a + b := by omega
            have hsub : a + b - a = b := by omega
            simp [hle, hsub]
        exact hgen (i + 1) (k - (i + 1) + 1) (fun r => (-1 : Int) ^ r * (s17Choose (k - (i + 1)) r : Int))
    rw [hshift, s17_alt_choose_sum (k - i)]
    by_cases heq : i = k
    · subst heq
      simp [s17Choose_self]
    · have hne : k - i ≠ 0 := by omega
      simp [heq, hne]
  rw [list_foldl_range_congr (k + 1) _ _ hinner]
  have hsingle : ∀ K, K < k + 1 →
      (List.range (K + 1)).foldl (fun acc i => acc + if i = k then (3 : Int) ^ (n - popcountNat k) * psiPlusNum k else 0) 0 =
      if K = k then (3 : Int) ^ (n - popcountNat k) * psiPlusNum k else 0 := by
    intro K hK
    induction K with
    | zero =>
      simp only [List.range_succ, List.range_zero, List.foldl_nil, List.foldl_cons, Int.zero_add]
      split <;> simp [*]
    | succ K ihK =>
      rw [list_foldl_range_zero_add, ihK (by omega)]
      have hne : K ≠ k := by omega
      simp [hne]
  simpa using hsingle k (by omega)

private theorem s17_odd_alt_choose_sum : ∀ n : Nat, 1 ≤ n →
    (List.range (n + 1)).foldl
      (fun acc j => acc + (-1 : Int) ^ (n - j) * (s17Choose n j : Int) * (if j % 2 = 0 then 0 else 1)) 0 =
      (-1 : Int) ^ (n - 1) * (2 : Int) ^ (n - 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      have ih1 := ih (by omega)
      -- Split `j = 0` and `j = r + 1` up to `n + 2`:
      rw [list_foldl_range_shift]
      have h0 : (0 : Nat) % 2 = 0 := rfl
      simp only [h0, ↓reduceIte, Int.mul_zero, Int.zero_add]
      have hsplit : (List.range (n + 2)).foldl
          (fun acc r => acc + (-1 : Int) ^ (n + 2 - (r + 1)) * (s17Choose (n + 2) (r + 1) : Int) *
            (if (r + 1) % 2 = 0 then 0 else 1)) 0 =
          (List.range (n + 2)).foldl
            (fun acc r => acc + (-1 : Int) ^ (n + 1 - r) * (s17Choose (n + 1) r : Int) *
              (if (r + 1) % 2 = 0 then 0 else 1)) 0 +
          (List.range (n + 2)).foldl
            (fun acc r => acc + (-1 : Int) ^ (n + 1 - r) * (s17Choose (n + 1) (r + 1) : Int) *
              (if (r + 1) % 2 = 0 then 0 else 1)) 0 := by
        have hc : (List.range (n + 2)).foldl
            (fun acc r => acc + (-1 : Int) ^ (n + 2 - (r + 1)) * (s17Choose (n + 2) (r + 1) : Int) *
              (if (r + 1) % 2 = 0 then 0 else 1)) 0 =
            (List.range (n + 2)).foldl
              (fun acc r => acc + ((-1 : Int) ^ (n + 1 - r) * (s17Choose (n + 1) r : Int) *
                (if (r + 1) % 2 = 0 then 0 else 1) +
                (-1 : Int) ^ (n + 1 - r) * (s17Choose (n + 1) (r + 1) : Int) *
                (if (r + 1) % 2 = 0 then 0 else 1))) 0 :=
          list_foldl_range_congr (n + 2) _ _ (fun r _ => by
            have hsub : n + 2 - (r + 1) = n + 1 - r := by omega
            rw [hsub, s17Choose_succ_succ (n + 1) r]
            have hcast : ((s17Choose (n + 1) r + s17Choose (n + 1) (r + 1) : Nat) : Int) =
                (s17Choose (n + 1) r : Int) + (s17Choose (n + 1) (r + 1) : Int) := by
              simp [Int.ofNat_add]
            rw [hcast, Int.mul_add, Int.add_mul])
        rw [hc, list_foldl_range_add]
      -- First sum = `E(n+1) = -O(n+1)` using `∑_{r=0}^{n+1} (-1)^{n+1-r} C(n+1, r) = 0`:
      have htot0 : (List.range (n + 2)).foldl
          (fun acc r => acc + (-1 : Int) ^ (n + 1 - r) * (s17Choose (n + 1) r : Int)) 0 = 0 := by
        rw [list_foldl_range_rev (n + 1)]
        have hc : (List.range (n + 2)).foldl
            (fun acc i => acc + (-1 : Int) ^ (n + 1 - (n + 1 - i)) * (s17Choose (n + 1) (n + 1 - i) : Int)) 0 =
            (List.range (n + 2)).foldl (fun acc i => acc + (-1 : Int) ^ i * (s17Choose (n + 1) i : Int)) 0 :=
          list_foldl_range_congr (n + 2) _ _ (fun i hi => by
            have hsub : n + 1 - (n + 1 - i) = i := by omega
            have hsym : ∀ a b : Nat, b ≤ a → s17Choose a (a - b) = s17Choose a b := by
              intro a
              induction a with
              | zero => intro b hb; cases b with | zero => rfl | succ _ => omega
              | succ a ih_a =>
                intro b hb
                cases b with
                | zero => simp [s17Choose_zero_right, s17Choose_self]
                | succ b' =>
                  by_cases heq : b' = a
                  · subst heq; simp [s17Choose_zero_right, s17Choose_self]
                  · have hsub' : a + 1 - (b' + 1) = a - b' := by omega
                    have ha_eq : a - b' = (a - (b' + 1)) + 1 := by omega
                    rw [hsub', ha_eq, s17Choose_succ_succ a (a - (b' + 1)), s17Choose_succ_succ a b']
                    rw [ih_a (b' + 1) (by omega), ← ha_eq, ih_a b' (by omega), Nat.add_comm]
            rw [hsub, hsym (n + 1) i (by omega)])
        rw [hc, s17_alt_choose_sum (n + 1)]
        rfl
      have hsum_even : (List.range (n + 2)).foldl
          (fun acc r => acc + (-1 : Int) ^ (n + 1 - r) * (s17Choose (n + 1) r : Int) *
            (if (r + 1) % 2 = 0 then 0 else 1)) 0 = -((-1 : Int) ^ n * (2 : Int) ^ n) := by
        have hcomb : (List.range (n + 2)).foldl
            (fun acc r => acc + (-1 : Int) ^ (n + 1 - r) * (s17Choose (n + 1) r : Int) *
              (if (r + 1) % 2 = 0 then 0 else 1)) 0 +
            (List.range (n + 2)).foldl
              (fun acc r => acc + (-1 : Int) ^ (n + 1 - r) * (s17Choose (n + 1) r : Int) *
                (if r % 2 = 0 then 0 else 1)) 0 = 0 := by
          rw [← list_foldl_range_add]
          have hc : (List.range (n + 2)).foldl
              (fun acc r => acc + ((-1 : Int) ^ (n + 1 - r) * (s17Choose (n + 1) r : Int) *
                (if (r + 1) % 2 = 0 then 0 else 1) +
                (-1 : Int) ^ (n + 1 - r) * (s17Choose (n + 1) r : Int) *
                (if r % 2 = 0 then 0 else 1))) 0 =
              (List.range (n + 2)).foldl
                (fun acc r => acc + (-1 : Int) ^ (n + 1 - r) * (s17Choose (n + 1) r : Int)) 0 :=
            list_foldl_range_congr (n + 2) _ _ (fun r _ => by
              by_cases hr : r % 2 = 0
              · have h1 : (r + 1) % 2 ≠ 0 := by omega
                simp [hr, h1]
              · have h1 : (r + 1) % 2 = 0 := by omega
                simp [hr, h1])
          rw [hc, htot0]
        rw [ih1] at hcomb
        have : n + 1 - 1 = n := by omega
        rw [this] at hcomb
        omega
      have hsum_odd : (List.range (n + 2)).foldl
          (fun acc r => acc + (-1 : Int) ^ (n + 1 - r) * (s17Choose (n + 1) (r + 1) : Int) *
            (if (r + 1) % 2 = 0 then 0 else 1)) 0 = -((-1 : Int) ^ n * (2 : Int) ^ n) := by
        have hlast : (List.range (n + 2)).foldl
            (fun acc r => acc + (-1 : Int) ^ (n + 1 - r) * (s17Choose (n + 1) (r + 1) : Int) *
              (if (r + 1) % 2 = 0 then 0 else 1)) 0 =
            (List.range (n + 1)).foldl
              (fun acc r => acc + (-1 : Int) ^ (n + 1 - r) * (s17Choose (n + 1) (r + 1) : Int) *
                (if (r + 1) % 2 = 0 then 0 else 1)) 0 := by
          rw [list_foldl_range_zero_add, s17Choose_gt (n := n + 1) (k := n + 2) (by omega)]
          simp
        have hshift' : (List.range (n + 1)).foldl
            (fun acc r => acc + (-1 : Int) ^ (n + 1 - r) * (s17Choose (n + 1) (r + 1) : Int) *
              (if (r + 1) % 2 = 0 then 0 else 1)) 0 =
            -((List.range (n + 2)).foldl
              (fun acc j => acc + (-1 : Int) ^ (n + 1 - j) * (s17Choose (n + 1) j : Int) *
                (if j % 2 = 0 then 0 else 1)) 0) := by
          conv => rhs; rw [list_foldl_range_shift]
          have hz0 : (0 : Nat) % 2 = 0 := rfl
          simp only [hz0, ↓reduceIte, Int.mul_zero, Int.zero_add]
          have hneg1 : -(List.range (n + 1)).foldl
              (fun acc i => acc + (-1 : Int) ^ (n + 1 - (i + 1)) * (s17Choose (n + 1) (i + 1) : Int) *
                (if (i + 1) % 2 = 0 then 0 else 1)) 0 =
              (-1 : Int) * (List.range (n + 1)).foldl
                (fun acc i => acc + (-1 : Int) ^ (n + 1 - (i + 1)) * (s17Choose (n + 1) (i + 1) : Int) *
                  (if (i + 1) % 2 = 0 then 0 else 1)) 0 := by omega
          rw [hneg1, ← list_foldl_range_smul (n + 1) (-1)]
          apply list_foldl_range_congr (n + 1)
          intro r hr
          have he : n + 1 - r = (n + 1 - (r + 1)) + 1 := by omega
          rw [he, Int.pow_succ]
          generalize (-1 : Int) ^ (n + 1 - (r + 1)) = p
          generalize (s17Choose (n + 1) (r + 1) : Int) = c
          generalize (if (r + 1) % 2 = 0 then (0 : Int) else 1) = w
          have ha : p * (-1) * c * w = -1 * (p * c * w) := by ac_rfl
          exact ha
        rw [hlast, hshift', ih1]
        have : n + 1 - 1 = n := by omega
        rw [this]
      rw [hsplit, hsum_even, hsum_odd]
      have hn1 : n + 1 + 1 - 1 = n + 1 := by omega
      rw [hn1, Int.pow_succ, Int.pow_succ]
      generalize (-1 : Int) ^ n = p
      generalize (2 : Int) ^ n = t
      have ha : p * (-1) * (t * 2) = -2 * (p * t) := by ac_rfl
      have hb : -(p * t) + -(p * t) = -2 * (p * t) := by omega
      rw [ha, hb]

private theorem three_mahlerPsiScaled_expand (n : Nat) (hn : 1 ≤ n) :
    3 * mahlerPsiScaled n =
      -((3 : Int) ^ n * ((-1 : Int) ^ (n - 1) * (2 : Int) ^ (n - 1))) +
        (List.range (n + 1)).foldl
          (fun acc m => acc + fpsRowM m n * (3 : Int) ^ (n - m) * mahlerPsiScaled m) 0 := by
  unfold mahlerPsiScaled
  rw [← list_foldl_range_smul (n + 1) 3]
  have hstep : ∀ j, j < n + 1 →
      3 * ((-1 : Int) ^ (n - j) * (s17Choose n j : Int) * (3 : Int) ^ (n - popcountNat j) * psiPlusNum j) =
      (-1 : Int) ^ (n - j) * (s17Choose n j : Int) *
        ((if j % 2 = 0 then (6 : Int) else 2) * ((3 : Int) ^ (n - popcountNat (j / 2)) * psiPlusNum (j / 2))) +
      (-((3 : Int) ^ n) * ((-1 : Int) ^ (n - j) * (s17Choose n j : Int) * (if j % 2 = 0 then 0 else 1))) := by
    intro j hj
    have hrec := nogo20_conjugacy_and_psi_recurrence.2.2 (j / 2)
    have hpop_le : popcountNat (j / 2) ≤ j / 2 := popcountNat_le_nat (j / 2)
    by_cases hj2 : j % 2 = 0
    · have hj_eq : j = 2 * (j / 2) := by omega
      have hpsi : psiPlusNum j = 2 * psiPlusNum (j / 2) := by
        conv => lhs; rw [hj_eq]
        exact hrec.1
      have hpop : popcountNat j = popcountNat (j / 2) := by
        conv => lhs; rw [hj_eq]
        exact hrec.2.1
      simp only [hj2, ↓reduceIte, Int.mul_zero, Int.add_zero]
      rw [hpsi, hpop]
      have h23 : (2 : Int) * 3 = 6 := rfl
      calc 3 * ((-1 : Int) ^ (n - j) * (s17Choose n j : Int) * (3 : Int) ^ (n - popcountNat (j / 2)) *
            (2 * psiPlusNum (j / 2)))
          = (-1 : Int) ^ (n - j) * (s17Choose n j : Int) *
              (((2 : Int) * 3) * ((3 : Int) ^ (n - popcountNat (j / 2)) * psiPlusNum (j / 2))) := by ac_rfl
        _ = (-1 : Int) ^ (n - j) * (s17Choose n j : Int) *
              (6 * ((3 : Int) ^ (n - popcountNat (j / 2)) * psiPlusNum (j / 2))) := by rw [h23]
    · have hj_eq : j = 2 * (j / 2) + 1 := by omega
      have hpsi : psiPlusNum j = 2 * psiPlusNum (j / 2) - (3 : Int) ^ popcountNat (j / 2) := by
        conv => lhs; rw [hj_eq]
        exact hrec.2.2.1
      have hpop : popcountNat j = popcountNat (j / 2) + 1 := by
        conv => lhs; rw [hj_eq]
        exact hrec.2.2.2
      simp only [hj2, ↓reduceIte, Int.mul_one]
      have hpow_3 : 3 * (3 : Int) ^ (n - popcountNat j) = (3 : Int) ^ (n - popcountNat (j / 2)) := by
        have hsub : n - popcountNat (j / 2) = (n - popcountNat j) + 1 := by omega
        rw [hsub, Int.pow_succ, Int.mul_comm]
      have hpow_n : (3 : Int) ^ (n - popcountNat (j / 2)) * (3 : Int) ^ popcountNat (j / 2) = (3 : Int) ^ n := by
        rw [← s17_int_pow_add]
        have : n - popcountNat (j / 2) + popcountNat (j / 2) = n := by omega
        rw [this]
      calc 3 * ((-1 : Int) ^ (n - j) * (s17Choose n j : Int) * (3 : Int) ^ (n - popcountNat j) * psiPlusNum j)
          = (-1 : Int) ^ (n - j) * (s17Choose n j : Int) *
              ((3 * (3 : Int) ^ (n - popcountNat j)) * psiPlusNum j) := by ac_rfl
        _ = (-1 : Int) ^ (n - j) * (s17Choose n j : Int) *
              ((3 : Int) ^ (n - popcountNat (j / 2)) * (2 * psiPlusNum (j / 2) - (3 : Int) ^ popcountNat (j / 2))) := by
            rw [hpow_3, hpsi]
        _ = (-1 : Int) ^ (n - j) * (s17Choose n j : Int) *
              (2 * ((3 : Int) ^ (n - popcountNat (j / 2)) * psiPlusNum (j / 2)) - (3 : Int) ^ n) := by
            rw [Int.mul_sub, hpow_n]; congr 1; ac_rfl
        _ = (-1 : Int) ^ (n - j) * (s17Choose n j : Int) *
              (2 * ((3 : Int) ^ (n - popcountNat (j / 2)) * psiPlusNum (j / 2))) +
            (-((3 : Int) ^ n) * ((-1 : Int) ^ (n - j) * (s17Choose n j : Int))) := by
            rw [Int.mul_sub]; simp only [Int.sub_eq_add_neg]; congr 1
            rw [Int.mul_comm _ ((3 : Int) ^ n), ← Int.neg_mul]
  rw [list_foldl_range_congr (n + 1) _ _ hstep, list_foldl_range_add]
  have hodd : (List.range (n + 1)).foldl
      (fun acc j => acc + -((3 : Int) ^ n) * ((-1 : Int) ^ (n - j) * (s17Choose n j : Int) *
        (if j % 2 = 0 then 0 else 1))) 0 =
      -((3 : Int) ^ n * ((-1 : Int) ^ (n - 1) * (2 : Int) ^ (n - 1))) := by
    rw [list_foldl_range_smul, s17_odd_alt_choose_sum n hn]
    rw [Int.neg_mul]
  rw [hodd, Int.add_comm]
  congr 1
  have hinv : (List.range (n + 1)).foldl
      (fun acc j => acc + (-1 : Int) ^ (n - j) * (s17Choose n j : Int) *
        ((if j % 2 = 0 then (6 : Int) else 2) * ((3 : Int) ^ (n - popcountNat (j / 2)) * psiPlusNum (j / 2)))) 0 =
      (List.range (n + 1)).foldl (fun acc j => acc + (List.range (n + 1)).foldl (fun acc2 m => acc2 +
        ((-1 : Int) ^ (n - j) * (s17Choose n j : Int) * (if j % 2 = 0 then (6 : Int) else 2) *
          (s17Choose (j / 2) m : Int)) * ((3 : Int) ^ (n - m) * mahlerPsiScaled m)) 0) 0 := by
    apply list_foldl_range_congr (n + 1)
    intro j hj
    rw [← newton_binomial_inversion n (j / 2) (by omega)]
    have hsm2 : (-1 : Int) ^ (n - j) * (s17Choose n j : Int) *
        ((if j % 2 = 0 then (6 : Int) else 2) *
          (List.range (n + 1)).foldl (fun acc m => acc + (s17Choose (j / 2) m : Int) * (3 : Int) ^ (n - m) * mahlerPsiScaled m) 0) =
        ((-1 : Int) ^ (n - j) * (s17Choose n j : Int) * (if j % 2 = 0 then (6 : Int) else 2)) *
          (List.range (n + 1)).foldl (fun acc m => acc + (s17Choose (j / 2) m : Int) * (3 : Int) ^ (n - m) * mahlerPsiScaled m) 0 := by
      generalize (List.range (n + 1)).foldl (fun acc m => acc + (s17Choose (j / 2) m : Int) * (3 : Int) ^ (n - m) * mahlerPsiScaled m) 0 = S
      ac_rfl
    rw [hsm2, ← list_foldl_range_smul]
    apply list_foldl_range_congr (n + 1)
    intro m _
    generalize mahlerPsiScaled m = pm
    ac_rfl
  rw [hinv, list_foldl_range_comm]
  apply list_foldl_range_congr (n + 1)
  intro m hm
  have hrw : (List.range (n + 1)).foldl (fun acc2 j => acc2 +
      ((-1 : Int) ^ (n - j) * (s17Choose n j : Int) * (if j % 2 = 0 then (6 : Int) else 2) *
        (s17Choose (j / 2) m : Int)) * ((3 : Int) ^ (n - m) * mahlerPsiScaled m)) 0 =
      ((3 : Int) ^ (n - m) * mahlerPsiScaled m) * fpsRowM m n := by
    have hc : (List.range (n + 1)).foldl (fun acc2 j => acc2 +
        ((-1 : Int) ^ (n - j) * (s17Choose n j : Int) * (if j % 2 = 0 then (6 : Int) else 2) *
          (s17Choose (j / 2) m : Int)) * ((3 : Int) ^ (n - m) * mahlerPsiScaled m)) 0 =
        (List.range (n + 1)).foldl (fun acc2 j => acc2 +
          ((3 : Int) ^ (n - m) * mahlerPsiScaled m) *
            (fpsNegBinom j n * ((if j % 2 = 0 then (6 : Int) else 2) * (s17Choose (j / 2) m : Int)))) 0 :=
      list_foldl_range_congr (n + 1) _ _ (fun j hj => by
        have hj' : ¬ (n < j) := by omega
        simp only [fpsNegBinom, hj', ↓reduceIte]
        generalize mahlerPsiScaled m = pm
        ac_rfl)
    rw [hc, list_foldl_range_smul]
    rfl
  have hfin : (3 : Int) ^ (n - m) * mahlerPsiScaled m * fpsRowM m n =
      fpsRowM m n * (3 : Int) ^ (n - m) * mahlerPsiScaled m := by
    generalize mahlerPsiScaled m = pm
    ac_rfl
  rw [hrw, hfin]
  rfl

/-- **Track I (`No-Go #20`) Exact Mahler Generating Recurrence (`45I` §1.3)**:
    For every `n : Nat`, the scaled Mahler difference coefficient `3^n * a_n(Ψ_+)` equals the
    explicit generating-function recurrence sequence `aPsiGen n`. -/
theorem nogo20_mahler_generating_eq : ∀ n : Nat, mahlerPsiScaled n = aPsiGen n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => decide
    | succ n' =>
      cases n' with
      | zero => decide
      | succ n'' =>
        have hstep1 := three_mahlerPsiScaled_expand (n'' + 2) (by omega)
        have hstep2 := three_mahlerPsiScaled_expand (n'' + 1) (by omega)
        have hm0 : mahlerPsiScaled 0 = 0 := by decide
        have hcomb : 3 * mahlerPsiScaled (n'' + 2) + 18 * mahlerPsiScaled (n'' + 1) =
            (List.range (n'' + 3)).foldl
              (fun acc m => acc +
                (if m = 0 then 0 else mahlerPsiRecCoeff (n'' + 2) m * (3 : Int) ^ (n'' + 2 - m) * mahlerPsiScaled m))
              0 := by
          have h18 : 18 * mahlerPsiScaled (n'' + 1) = 6 * (3 * mahlerPsiScaled (n'' + 1)) := by omega
          rw [h18, hstep1, hstep2]
          have hodd_cancel : -((3 : Int) ^ (n'' + 2) * ((-1 : Int) ^ (n'' + 2 - 1) * (2 : Int) ^ (n'' + 2 - 1))) +
              6 * -((3 : Int) ^ (n'' + 1) * ((-1 : Int) ^ (n'' + 1 - 1) * (2 : Int) ^ (n'' + 1 - 1))) = 0 := by
            have he1 : n'' + 2 - 1 = n'' + 1 := by omega
            have he2 : n'' + 1 - 1 = n'' := by omega
            rw [he1, he2, Int.pow_succ (3 : Int) (n'' + 1), Int.pow_succ (-1 : Int) n'',
              Int.pow_succ (2 : Int) n'']
            generalize (3 : Int) ^ (n'' + 1) = p3
            generalize (-1 : Int) ^ n'' = p1
            generalize (2 : Int) ^ n'' = p2
            have ha : -(p3 * 3 * (p1 * (-1) * (p2 * 2))) = 6 * (p3 * p1 * p2) := by
              have h6 : (3 : Int) * (-1) * 2 = -6 := rfl
              calc -(p3 * 3 * (p1 * (-1) * (p2 * 2)))
                  = -(p3 * p1 * p2 * (3 * (-1) * 2)) := by ac_rfl
                _ = -(p3 * p1 * p2 * (-6)) := by rw [h6]
                _ = 6 * (p3 * p1 * p2) := by omega
            have hb : 6 * -(p3 * (p1 * p2)) = -6 * (p3 * p1 * p2) := by
              rw [Int.mul_assoc p3 p1 p2]; omega
            rw [ha, hb]; omega
          have hpad2 : (List.range (n'' + 2)).foldl
              (fun acc m => acc + fpsRowM m (n'' + 1) * (3 : Int) ^ (n'' + 1 - m) * mahlerPsiScaled m) 0 =
              (List.range (n'' + 3)).foldl
                (fun acc m => acc + fpsRowM m (n'' + 1) * (3 : Int) ^ (n'' + 1 - m) * mahlerPsiScaled m) 0 := by
            rw [list_foldl_range_zero_add (n'' + 2)]
            have hz : fpsRowM (n'' + 2) (n'' + 1) = 0 := by
              unfold fpsRowM
              have hc : (List.range (n'' + 2)).foldl (fun acc j => acc + fpsNegBinom j (n'' + 1) *
                  ((if j % 2 = 0 then (6 : Int) else 2) * (s17Choose (j / 2) (n'' + 2) : Int))) 0 =
                  (List.range (n'' + 2)).foldl (fun acc _ => acc + (0 : Int)) 0 :=
                list_foldl_range_congr (n'' + 2) _ _ (fun j hj => by
                  rw [s17Choose_gt (n := j / 2) (k := n'' + 2) (by omega)]
                  simp)
              rw [hc, list_foldl_range_zero_const]
            rw [hz]; simp
          rw [hpad2, Int.mul_add 6]
          have hrearr : ∀ a b c d : Int, a + b + (c + d) = (a + c) + (b + d) := fun a b c d => by omega
          rw [hrearr, hodd_cancel, Int.zero_add, ← list_foldl_range_smul (n'' + 3) 6,
            ← list_foldl_range_add]
          apply list_foldl_range_congr (n'' + 3)
          intro m hm
          by_cases hm0' : m = 0
          · subst hm0'; simp [hm0]
          · by_cases hm_big : n'' + 1 < m
            · have hm_eq : m = n'' + 2 := by omega
              subst hm_eq
              have hrow2 : fpsRowM (n'' + 2) (n'' + 2) = 0 := by
                unfold fpsRowM
                have hc : (List.range (n'' + 3)).foldl (fun acc j => acc + fpsNegBinom j (n'' + 2) *
                    ((if j % 2 = 0 then (6 : Int) else 2) * (s17Choose (j / 2) (n'' + 2) : Int))) 0 =
                    (List.range (n'' + 3)).foldl (fun acc _ => acc + (0 : Int)) 0 :=
                  list_foldl_range_congr (n'' + 3) _ _ (fun j hj => by
                    rw [s17Choose_gt (n := j / 2) (k := n'' + 2) (by omega)]
                    simp)
                rw [hc, list_foldl_range_zero_const]
              have hrow1 : fpsRowM (n'' + 2) (n'' + 1) = 0 := by
                unfold fpsRowM
                have hc : (List.range (n'' + 2)).foldl (fun acc j => acc + fpsNegBinom j (n'' + 1) *
                    ((if j % 2 = 0 then (6 : Int) else 2) * (s17Choose (j / 2) (n'' + 2) : Int))) 0 =
                    (List.range (n'' + 2)).foldl (fun acc _ => acc + (0 : Int)) 0 :=
                  list_foldl_range_congr (n'' + 2) _ _ (fun j hj => by
                    rw [s17Choose_gt (n := j / 2) (k := n'' + 2) (by omega)]
                    simp)
                rw [hc, list_foldl_range_zero_const]
              have hrec0 : mahlerPsiRecCoeff (n'' + 2) (n'' + 2) = 0 := by
                have hlt : n'' + 2 < 2 * (n'' + 2) := by omega
                simp [mahlerPsiRecCoeff, hlt]
              simp [hm0', hrow2, hrow1, hrec0]
            · simp only [hm0', ↓reduceIte]
              have hpow3 : 6 * (fpsRowM m (n'' + 1) * (3 : Int) ^ (n'' + 1 - m) * mahlerPsiScaled m) =
                  2 * fpsRowM m (n'' + 1) * (3 : Int) ^ (n'' + 2 - m) * mahlerPsiScaled m := by
                have he : n'' + 2 - m = (n'' + 1 - m) + 1 := by omega
                have h6 : (2 : Int) * 3 = 6 := rfl
                rw [he, Int.pow_succ]
                generalize mahlerPsiScaled m = pm
                calc 6 * (fpsRowM m (n'' + 1) * (3 : Int) ^ (n'' + 1 - m) * pm)
                    = ((2 : Int) * 3) * (fpsRowM m (n'' + 1) * (3 : Int) ^ (n'' + 1 - m) * pm) := by rw [h6]
                  _ = 2 * fpsRowM m (n'' + 1) * ((3 : Int) ^ (n'' + 1 - m) * 3) * pm := by ac_rfl
              rw [hpow3]
              have hfps12 : fpsRowM m (n'' + 2) + 2 * fpsRowM m (n'' + 1) = mahlerPsiRecCoeff (n'' + 2) m := by
                rw [mahlerPsiRecCoeff_eq_fps (n'' + 2) m (by omega), ← fps_rowM_generating_eq m (n'' + 2)]
                unfold fpsMul
                rw [list_foldl_range_shift, list_foldl_range_shift]
                have hrest : (List.range (n'' + 1)).foldl
                    (fun acc i => acc + fpsOnePlus2X (i + 1 + 1) * fpsRowM m (n'' + 2 - (i + 1 + 1))) 0 = 0 := by
                  have hc : (List.range (n'' + 1)).foldl
                      (fun acc i => acc + fpsOnePlus2X (i + 1 + 1) * fpsRowM m (n'' + 2 - (i + 1 + 1))) 0 =
                      (List.range (n'' + 1)).foldl (fun acc _ => acc + (0 : Int)) 0 :=
                    list_foldl_range_congr (n'' + 1) _ _ (fun i _ => by simp [fpsOnePlus2X])
                  rw [hc, list_foldl_range_zero_const]
                have h0 : fpsOnePlus2X 0 = 1 := rfl
                have h1 : fpsOnePlus2X (0 + 1) = 2 := rfl
                have hs0 : n'' + 2 - 0 = n'' + 2 := by omega
                have hs1 : n'' + 2 - (0 + 1) = n'' + 1 := by omega
                rw [hrest, h0, h1, hs0, hs1]
                omega
              have hfac : fpsRowM m (n'' + 2) * (3 : Int) ^ (n'' + 2 - m) * mahlerPsiScaled m +
                  2 * fpsRowM m (n'' + 1) * (3 : Int) ^ (n'' + 2 - m) * mahlerPsiScaled m =
                  (fpsRowM m (n'' + 2) + 2 * fpsRowM m (n'' + 1)) * (3 : Int) ^ (n'' + 2 - m) * mahlerPsiScaled m := by
                rw [Int.add_mul, Int.add_mul]
              rw [hfac, hfps12]
        -- Truncate sum to `(n'' / 2 + 2)` using `mahlerPsiRecCoeff (n'' + 2) m = 0` for `m ≥ n'' / 2 + 2`:
        have htrunc_rec : (List.range (n'' + 3)).foldl
            (fun acc m => acc +
              (if m = 0 then 0 else mahlerPsiRecCoeff (n'' + 2) m * (3 : Int) ^ (n'' + 2 - m) * mahlerPsiScaled m)) 0 =
            3 * (List.range (n'' / 2 + 2)).foldl
              (fun acc m => if m = 0 then acc else
                acc + (3 : Int) ^ (n'' + 1 - m) * mahlerPsiRecCoeff (n'' + 2) m * aPsiGen m) 0 := by
          have hsp : n'' + 3 = (n'' / 2 + 2) + (n'' + 1 - n'' / 2) := by omega
          rw [hsp]
          have htail : ∀ d : Nat,
              (List.range (n'' / 2 + 2 + d)).foldl
                (fun acc m => acc + (if m = 0 then 0 else mahlerPsiRecCoeff (n'' + 2) m *
                  (3 : Int) ^ (n'' + 2 - m) * mahlerPsiScaled m)) 0 =
              (List.range (n'' / 2 + 2)).foldl
                (fun acc m => acc + (if m = 0 then 0 else mahlerPsiRecCoeff (n'' + 2) m *
                  (3 : Int) ^ (n'' + 2 - m) * mahlerPsiScaled m)) 0 := by
            intro d
            induction d with
            | zero => rfl
            | succ d ih_d =>
              have hsp' : n'' / 2 + 2 + (d + 1) = (n'' / 2 + 2 + d) + 1 := by omega
              rw [hsp', list_foldl_range_zero_add, ih_d]
              have hlt' : n'' + 2 < 2 * (n'' / 2 + 2 + d) := by omega
              simp [mahlerPsiRecCoeff, hlt']
          rw [htail]
          have hcon_if : (List.range (n'' / 2 + 2)).foldl
              (fun acc m => if m = 0 then acc else
                acc + (3 : Int) ^ (n'' + 1 - m) * mahlerPsiRecCoeff (n'' + 2) m * aPsiGen m) 0 =
              (List.range (n'' / 2 + 2)).foldl
                (fun acc m => acc + if m = 0 then 0 else
                  (3 : Int) ^ (n'' + 1 - m) * mahlerPsiRecCoeff (n'' + 2) m * aPsiGen m) 0 := by
            clear hcomb htail
            induction (n'' / 2 + 2) with
            | zero => rfl
            | succ K ihK =>
              rw [List.range_succ, List.foldl_append, List.foldl_append, ihK]
              simp only [List.foldl_cons, List.foldl_nil]
              split <;> omega
          rw [hcon_if, ← list_foldl_range_smul]
          apply list_foldl_range_congr (n'' / 2 + 2)
          intro m hm
          by_cases hm0' : m = 0
          · simp [hm0']
          · simp only [hm0', ↓reduceIte]
            have hm_le : m < n'' + 2 := by omega
            have heq_ih : mahlerPsiScaled m = aPsiGen m := ih m hm_le
            have hp3 : n'' + 2 - m = (n'' + 1 - m) + 1 := by omega
            rw [heq_ih, hp3, Int.pow_succ]
            ac_rfl
        rw [htrunc_rec] at hcomb
        have hih1 : mahlerPsiScaled (n'' + 1) = aPsiGen (n'' + 1) := ih (n'' + 1) (by omega)
        rw [hih1] at hcomb
        have h2eq : n'' + 1 + 1 = n'' + 2 := rfl
        rw [h2eq, aPsiGen_unfold n'']
        omega

/-- Pure-`Init` floor base-2 logarithm `natLog2 n = ⌊log_2 n⌋` (`natLog2 0 = 0`). -/
def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 0
  | fuel + 1, n + 2 => natLog2Aux fuel ((n + 2) / 2) + 1

def natLog2 (n : Nat) : Nat := natLog2Aux (n + 1) n

private theorem natLog2Aux_fuel_eq : ∀ fuel₁ fuel₂ n : Nat,
    n < fuel₁ → n < fuel₂ → natLog2Aux fuel₁ n = natLog2Aux fuel₂ n
  | 0, _, _, h1, _ => by omega
  | _, 0, _, _, h2 => by omega
  | _ + 1, _ + 1, 0, _, _ => rfl
  | _ + 1, _ + 1, 1, _, _ => rfl
  | fuel₁ + 1, fuel₂ + 1, n + 2, h1, h2 => by
    simp only [natLog2Aux]
    rw [natLog2Aux_fuel_eq fuel₁ fuel₂ ((n + 2) / 2) (by omega) (by omega)]

private theorem natLog2_double {n : Nat} (hn : 1 ≤ n) : natLog2 (2 * n) = natLog2 n + 1 := by
  unfold natLog2
  have h2n : 2 * n = (2 * n - 2) + 2 := by omega
  have hstep : natLog2Aux (2 * n + 1) (2 * n) = natLog2Aux (2 * n) ((2 * n) / 2) + 1 := by
    conv => lhs; rw [h2n]; dsimp [natLog2Aux]
    rw [← h2n]
  have hdiv : (2 * n) / 2 = n := by omega
  rw [hstep, hdiv, natLog2Aux_fuel_eq (2 * n) (n + 1) n (by omega) (by omega)]

private theorem natLog2_bounds : ∀ n : Nat, 1 ≤ n →
    2 ^ natLog2 n ≤ n ∧ n < 2 ^ (natLog2 n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ n' =>
      cases n' with
      | zero => decide
      | succ n'' =>
        unfold natLog2
        simp only [natLog2Aux]
        rw [natLog2Aux_fuel_eq (n'' + 2) ((n'' + 2) / 2 + 1) ((n'' + 2) / 2) (by omega) (by omega)]
        have hih := ih ((n'' + 2) / 2) (by omega) (by omega)
        change 2 ^ (natLog2 ((n'' + 2) / 2) + 1) ≤ n'' + 2 ∧ n'' + 2 < 2 ^ (natLog2 ((n'' + 2) / 2) + 1 + 1)
        rw [Nat.pow_succ, Nat.pow_succ]
        omega

private theorem natLog2_le_of_lt {n k : Nat} (h : n < 2 ^ (k + 1)) : natLog2 n ≤ k := by
  cases n with
  | zero => exact Nat.zero_le k
  | succ n' =>
    have hb := (natLog2_bounds (n' + 1) (by omega)).1
    have hlt : 2 ^ natLog2 (n' + 1) < 2 ^ (k + 1) := Nat.lt_of_le_of_lt hb h
    by_cases hle : natLog2 (n' + 1) ≤ k
    · exact hle
    · have hk_le : k + 1 ≤ natLog2 (n' + 1) := by omega
      have hpow : 2 ^ (k + 1) ≤ 2 ^ natLog2 (n' + 1) :=
        Nat.pow_le_pow_right (by omega) hk_le
      omega

private theorem natLog2_mono {a b : Nat} (hab : a ≤ b) : natLog2 a ≤ natLog2 b := by
  cases b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ b' =>
    exact natLog2_le_of_lt (Nat.lt_of_le_of_lt hab (natLog2_bounds (b' + 1) (by omega)).2)

private theorem natLog2_add_shift {m r : Nat} (hm : 3 ≤ m) (hr : 1 ≤ r) :
    natLog2 (2 * m + r) ≤ natLog2 m + r := by
  apply natLog2_le_of_lt
  have hmb := (natLog2_bounds m (by omega)).2
  have hml : 1 ≤ natLog2 m := by
    have : 2 ≤ m := by omega
    exact Nat.le_trans (by decide : 1 ≤ natLog2 2) (natLog2_mono (by omega : 2 ≤ m))
  cases r with
  | zero => omega
  | succ r' =>
    cases r' with
    | zero =>
      -- `2 * m + 1 < 2 ^ (natLog2 m + 1 + 1)`
      have h2m : 2 * m + 1 < 2 * 2 ^ (natLog2 m + 1) := by omega
      rw [Nat.pow_succ (2 : Nat) (natLog2 m + 1)]
      omega
    | succ r'' =>
      have hpow_ge : ∀ d : Nat, d + 2 ≤ 2 ^ (d + 1) := by
        intro d
        induction d with
        | zero => decide
        | succ d ih =>
          rw [Nat.pow_succ]
          have : 1 ≤ 2 ^ (d + 1) := s17_nat_one_le_pow 2 (d + 1) (by omega)
          omega
      have h2m : 2 * m < 2 ^ (natLog2 m + r'' + 2) := by
        have hlt : 2 * m < 2 ^ (natLog2 m + 2) := by
          rw [Nat.pow_succ (2 : Nat) (natLog2 m + 1)]; omega
        have hle : 2 ^ (natLog2 m + 2) ≤ 2 ^ (natLog2 m + r'' + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hr_le : r'' + 2 ≤ 2 ^ (natLog2 m + r'' + 2) := by
        have h1 : r'' + 2 ≤ 2 ^ (r'' + 1) := hpow_ge r''
        have h2 : 2 ^ (r'' + 1) ≤ 2 ^ (natLog2 m + r'' + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hsum : 2 * m + (r'' + 2) < 2 ^ (natLog2 m + r'' + 2) + 2 ^ (natLog2 m + r'' + 2) := by omega
      have hpow_add1 : natLog2 m + (r'' + 1 + 1) + 1 = (natLog2 m + r'' + 2) + 1 := by omega
      rw [hpow_add1, Nat.pow_succ]
      omega

private theorem natLog2_plus3_le {n : Nat} (hn : 5 ≤ n) : natLog2 n + 3 ≤ n := by
  have hb : ∀ d : Nat, d + 5 < 2 ^ (d + 3) := by
    intro d
    induction d with
    | zero => decide
    | succ d ih =>
      rw [Nat.pow_succ]; omega
  have h1 := hb (n - 5)
  have h2 : n - 5 + 5 = n := by omega
  have h3 : n - 5 + 3 = n - 2 := by omega
  rw [h2, h3] at h1
  have hlog : natLog2 n ≤ n - 3 := by
    apply natLog2_le_of_lt
    have : n - 3 + 1 = n - 2 := by omega
    rw [this]; exact h1
  omega

private theorem twoPow_dvd_coeff (n m : Nat) (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    (2 : Int) ^ (n - 2 * m + 1) ∣ mahlerPsiRecCoeff n m := by
  have hm0 : m ≠ 0 := by omega
  have hnlt : ¬ (n < 2 * m) := by omega
  unfold mahlerPsiRecCoeff
  simp only [hm0, hnlt, or_self, ↓reduceIte]
  by_cases hm1 : m = 1
  · subst hm1
    by_cases hr0 : n - 2 * 1 = 0
    · simp only [hr0, ↓reduceIte]
      exact ⟨3, by decide⟩
    · simp only [hr0, ↓reduceIte]
      have hsign : ∀ r : Nat, (-2 : Int) ^ r = (-1 : Int) ^ r * (2 : Int) ^ r := by
        intro r
        induction r with
        | zero => rfl
        | succ r ih =>
          have h2 : (-2 : Int) = (-1 : Int) * 2 := rfl
          rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih, h2]; ac_rfl
      rw [hsign, Int.pow_succ (2 : Int) (n - 2 * 1)]
      exact ⟨(-1 : Int) ^ (n - 2 * 1), by ac_rfl⟩
  · simp only [hm1, ↓reduceIte]
    have hsign : ∀ r : Nat, (-2 : Int) ^ r = (-1 : Int) ^ r * (2 : Int) ^ r := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        have h2 : (-2 : Int) = (-1 : Int) * 2 := rfl
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih, h2]; ac_rfl
    rw [hsign, Int.pow_succ (2 : Int) (n - 2 * m)]
    refine ⟨(-1 : Int) ^ (n - 2 * m) * ((s17Choose (m + (n - 2 * m) - 1) (n - 2 * m) : Int) +
        2 * (s17Choose (m + (n - 2 * m) - 2) (n - 2 * m) : Int)), ?_⟩
    have h4 : (4 : Int) = 2 * 2 := rfl
    rw [h4]
    generalize (-1 : Int) ^ (n - 2 * m) = p
    generalize (2 : Int) ^ (n - 2 * m) = q
    generalize (s17Choose (m + (n - 2 * m) - 1) (n - 2 * m) : Int) = c1
    generalize (s17Choose (m + (n - 2 * m) - 2) (n - 2 * m) : Int) = c2
    rw [Int.mul_add (p * q), Int.mul_add p c1 (2 * c2), Int.mul_add (q * 2)]
    congr 1 <;> ac_rfl

private theorem twoPow_dvd_mono {a b : Nat} {x : Int} (hab : a ≤ b) (h : (2 : Int) ^ b ∣ x) :
    (2 : Int) ^ a ∣ x := by
  rcases h with ⟨q, rfl⟩
  have hpow : (2 : Int) ^ b = (2 : Int) ^ a * (2 : Int) ^ (b - a) := by
    rw [← s17_int_pow_add]
    have : a + (b - a) = b := by omega
    rw [this]
  rw [hpow, Int.mul_assoc]
  exact ⟨(2 : Int) ^ (b - a) * q, rfl⟩

private theorem twoPow_dvd_mul_left {a b : Nat} {x y : Int}
    (hx : (2 : Int) ^ a ∣ x) (hy : (2 : Int) ^ b ∣ y) :
    (2 : Int) ^ (a + b) ∣ x * y := by
  rcases hx with ⟨qx, rfl⟩
  rcases hy with ⟨qy, rfl⟩
  refine ⟨qx * qy, ?_⟩
  rw [s17_int_pow_add]; ac_rfl


private theorem aPsiGen_v2_bounds : ∀ n : Nat,
    (3 ≤ n → (2 : Int) ^ (natLog2 n + 1) ∣ aPsiGen n) ∧
    (5 ≤ n → n % 2 = 1 → (2 : Int) ^ (natLog2 n + 2) ∣ aPsiGen n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hsum_dvd : ∀ (K L : Nat) (hn : n ≥ 5) (hKL : K ≤ (n - 2) / 2 + 2)
        (hL : L ≤ natLog2 n + 2)
        (hterm : ∀ m, 1 ≤ m → m < K → (2 : Int) ^ L ∣ mahlerPsiRecCoeff n m * aPsiGen m),
        (2 : Int) ^ L ∣ (List.range K).foldl (fun acc m => if m = 0 then acc else
          acc + (3 : Int) ^ (n - 1 - m) * mahlerPsiRecCoeff n m * aPsiGen m) 0 := by
      intro K L hn hKL hL hterm
      induction K with
      | zero => exact ⟨0, by simp⟩
      | succ K ihK =>
        rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        by_cases hK0 : K = 0
        · simp only [hK0, ↓reduceIte]; exact ⟨0, by simp⟩
        · simp only [hK0, ↓reduceIte]
          have h1 := ihK (by omega) (fun m hm1 hm2 => hterm m hm1 (by omega))
          have h2 := hterm K (by omega) (by omega)
          rcases h1 with ⟨q1, hq1⟩
          rcases h2 with ⟨q2, hq2⟩
          refine ⟨q1 + (3 : Int) ^ (n - 1 - K) * q2, ?_⟩
          rw [hq1]
          have hmul : (3 : Int) ^ (n - 1 - K) * mahlerPsiRecCoeff n K * aPsiGen K =
              (3 : Int) ^ (n - 1 - K) * (mahlerPsiRecCoeff n K * aPsiGen K) := by ac_rfl
          rw [hmul, hq2, Int.mul_add]
          ac_rfl
    by_cases hn5 : n < 5
    · refine ⟨fun h3 => ?_, fun h5 => by omega⟩
      have h34 : n = 3 ∨ n = 4 := by omega
      rcases h34 with rfl | rfl
      · exact ⟨3, by decide⟩
      · exact ⟨-18, by decide⟩
    · have hn_ge5 : 5 ≤ n := by omega
      let n2 := n - 2
      have hn_eq : n = n2 + 2 := by dsimp [n2]; omega
      have hsub_eq : n - 1 = n2 + 1 := by dsimp [n2]; omega
      have hterms_ge : ∀ m, 1 ≤ m → m < n2 / 2 + 2 → 2 * m < n →
          (2 : Int) ^ (natLog2 n + 2) ∣ mahlerPsiRecCoeff n m * aPsiGen m := by
        intro m hm1 hm_lt h2m_lt
        have hc := twoPow_dvd_coeff n m hm1 (by omega)
        by_cases hm_lt3 : m < 3
        · have hm12 : m = 1 ∨ m = 2 := by omega
          rcases hm12 with rfl | rfl
          · have ha1 : aPsiGen 1 = -1 := rfl
            rw [ha1]
            have hc' : (2 : Int) ^ (n - 2 * 1 + 1) ∣ mahlerPsiRecCoeff n 1 * (-1) := by
              rcases hc with ⟨q, hq⟩
              refine ⟨-q, ?_⟩
              rw [hq, Int.mul_assoc]
              congr 1; omega
            exact twoPow_dvd_mono (by
              have hlog := natLog2_plus3_le hn_ge5
              omega) hc'
          · have ha2 : aPsiGen 2 = 0 := by decide
            rw [ha2, Int.mul_zero]
            exact ⟨0, by simp⟩
        · have hm3 : 3 ≤ m := by omega
          have hm_lt_n : m < n := by omega
          have ha_m := (ih m hm_lt_n).1 hm3
          have hmul := twoPow_dvd_mul_left hc ha_m
          have hlog : natLog2 n + 2 ≤ (n - 2 * m + 1) + (natLog2 m + 1) := by
            have hadd := natLog2_add_shift hm3 (r := n - 2 * m) (by omega)
            have heq : 2 * m + (n - 2 * m) = n := by omega
            rw [heq] at hadd
            omega
          exact twoPow_dvd_mono hlog hmul
      refine ⟨fun _ => ?_, fun _ hodd => ?_⟩
      · by_cases hpar : n % 2 = 1
        · have hdvd2 : (2 : Int) ^ (natLog2 n + 2) ∣ aPsiGen n := by
            have hprev := (ih (n - 1) (by omega)).1 (by omega)
            have hneg6 : (2 : Int) ^ (natLog2 (n - 1) + 2) ∣ -6 * aPsiGen (n - 1) := by
              rcases hprev with ⟨q, hq⟩
              refine ⟨-3 * q, ?_⟩
              have h6 : (-6 : Int) = 2 * (-3) := rfl
              rw [hq, Int.pow_succ (2 : Int) (natLog2 (n - 1) + 1), h6]
              ac_rfl
            have hlog_eq : natLog2 n = natLog2 (n - 1) := by
              have hb1 := natLog2_bounds n (by omega)
              have hb2 := natLog2_bounds (n - 1) (by omega)
              have hle1 : natLog2 (n - 1) ≤ natLog2 n := natLog2_mono (by omega)
              have hne : n ≠ 2 ^ natLog2 n := by
                have hlog_pos : 1 ≤ natLog2 n :=
                  Nat.le_trans (by decide : 1 ≤ natLog2 5) (natLog2_mono hn_ge5)
                intro heq
                have heven : (2 ^ natLog2 n) % 2 = 0 := by
                  have hsp : natLog2 n = (natLog2 n - 1) + 1 := by omega
                  rw [hsp, Nat.pow_succ]; omega
                omega
              have hge_le : 2 ^ natLog2 n ≤ n - 1 := by omega
              have hle2 : natLog2 n ≤ natLog2 (n - 1) := by
                have hlt' : 2 ^ natLog2 n < 2 ^ (natLog2 (n - 1) + 1) := Nat.lt_of_le_of_lt hge_le hb2.2
                by_cases hok : natLog2 n ≤ natLog2 (n - 1)
                · exact hok
                · have hge : natLog2 (n - 1) + 1 ≤ natLog2 n := by omega
                  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
                  omega
              omega
            have hneg6' : (2 : Int) ^ (natLog2 n + 2) ∣ -6 * aPsiGen (n - 1) := by
              rw [hlog_eq]; exact hneg6
            have hs := hsum_dvd (n2 / 2 + 2) (natLog2 n + 2) hn_ge5 (Nat.le_refl _) (Nat.le_refl _)
              (fun m hm1 hm_lt => hterms_ge m hm1 hm_lt (by omega))
            rw [hn_eq, aPsiGen_unfold n2, ← hn_eq, ← hsub_eq]
            rcases hneg6' with ⟨q1, hq1⟩
            rcases hs with ⟨q2, hq2⟩
            refine ⟨q1 + q2, ?_⟩
            rw [hq1, hq2, Int.mul_add]
          exact twoPow_dvd_mono (by omega) hdvd2
        · have hn6 : 6 ≤ n := by omega
          let k := n / 2
          have hk3 : 3 ≤ k := by dsimp [k]; omega
          have hn_2k : n = 2 * k := by dsimp [k]; omega
          have hprev := (ih (n - 1) (by omega)).2 (by omega) (by omega)
          have hneg6 : (2 : Int) ^ (natLog2 (n - 1) + 3) ∣ -6 * aPsiGen (n - 1) := by
            rcases hprev with ⟨q, hq⟩
            refine ⟨-3 * q, ?_⟩
            have h6 : (-6 : Int) = 2 * (-3) := rfl
            rw [hq, Int.pow_succ (2 : Int) (natLog2 (n - 1) + 2), h6]
            ac_rfl
          have hlog_prev : natLog2 n + 1 ≤ natLog2 (n - 1) + 2 := by
            have h2 : natLog2 n - 1 ≤ natLog2 (n - 1) := by
              have hb1 := (natLog2_bounds n (by omega)).1
              have hb2 := (natLog2_bounds (n - 1) (by omega)).2
              have : 2 ≤ natLog2 n := Nat.le_trans (by decide : 2 ≤ natLog2 6) (natLog2_mono hn6)
              have hsub : (natLog2 n - 1) + 1 = natLog2 n := by omega
              have hpow_half : 2 ^ (natLog2 n - 1) ≤ n - 1 := by
                have : 2 ^ natLog2 n = 2 ^ (natLog2 n - 1) * 2 := by
                  conv => lhs; rw [← hsub, Nat.pow_succ]
                omega
              have hlt' : 2 ^ (natLog2 n - 1) < 2 ^ (natLog2 (n - 1) + 1) := Nat.lt_of_le_of_lt hpow_half hb2
              by_cases hok : natLog2 n - 1 ≤ natLog2 (n - 1)
              · exact hok
              · have hge : natLog2 (n - 1) + 1 ≤ natLog2 n - 1 := by omega
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
                omega
            omega
          have hneg6' : (2 : Int) ^ (natLog2 n + 1) ∣ -6 * aPsiGen (n - 1) :=
            twoPow_dvd_mono (by omega) hneg6
          have hs := hsum_dvd (n2 / 2 + 2) (natLog2 n + 1) hn_ge5 (Nat.le_refl _) (by omega)
            (fun m hm1 hm_lt => by
              by_cases hm_k : m = k
              · subst hm_k
                have hk_lt : k < n := by omega
                have ha_k := (ih k hk_lt).1 hk3
                have hc := twoPow_dvd_coeff n k hm1 (by omega)
                have hmul := twoPow_dvd_mul_left hc ha_k
                have hlog_eq : natLog2 n = natLog2 k + 1 := by
                  rw [hn_2k, natLog2_double (by omega)]
                have heq : (n - 2 * k + 1) + (natLog2 k + 1) = natLog2 n + 1 := by omega
                rw [heq] at hmul
                exact hmul
              · exact twoPow_dvd_mono (by omega) (hterms_ge m hm1 hm_lt (by omega)))
          rw [hn_eq, aPsiGen_unfold n2, ← hn_eq, ← hsub_eq]
          rcases hneg6' with ⟨q1, hq1⟩
          rcases hs with ⟨q2, hq2⟩
          refine ⟨q1 + q2, ?_⟩
          rw [hq1, hq2, Int.mul_add]
      · have hprev := (ih (n - 1) (by omega)).1 (by omega)
        have hneg6 : (2 : Int) ^ (natLog2 (n - 1) + 2) ∣ -6 * aPsiGen (n - 1) := by
          rcases hprev with ⟨q, hq⟩
          refine ⟨-3 * q, ?_⟩
          have h6 : (-6 : Int) = 2 * (-3) := rfl
          rw [hq, Int.pow_succ (2 : Int) (natLog2 (n - 1) + 1), h6]
          ac_rfl
        have hlog_eq : natLog2 n = natLog2 (n - 1) := by
          have hb1 := natLog2_bounds n (by omega)
          have hb2 := natLog2_bounds (n - 1) (by omega)
          have hle1 : natLog2 (n - 1) ≤ natLog2 n := natLog2_mono (by omega)
          have hne : n ≠ 2 ^ natLog2 n := by
            have hlog_pos : 1 ≤ natLog2 n := Nat.le_trans (by decide : 1 ≤ natLog2 5) (natLog2_mono hn_ge5)
            intro heq
            have heven : (2 ^ natLog2 n) % 2 = 0 := by
              have hsp : natLog2 n = (natLog2 n - 1) + 1 := by omega
              rw [hsp, Nat.pow_succ]; omega
            omega
          have hge_le : 2 ^ natLog2 n ≤ n - 1 := by omega
          have hle2 : natLog2 n ≤ natLog2 (n - 1) := by
            have hlt' : 2 ^ natLog2 n < 2 ^ (natLog2 (n - 1) + 1) := Nat.lt_of_le_of_lt hge_le hb2.2
            by_cases hok : natLog2 n ≤ natLog2 (n - 1)
            · exact hok
            · have hge : natLog2 (n - 1) + 1 ≤ natLog2 n := by omega
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
              omega
          omega
        have hneg6' : (2 : Int) ^ (natLog2 n + 2) ∣ -6 * aPsiGen (n - 1) := by
          rw [hlog_eq]; exact hneg6
        have hs := hsum_dvd (n2 / 2 + 2) (natLog2 n + 2) hn_ge5 (Nat.le_refl _) (Nat.le_refl _)
          (fun m hm1 hm_lt => hterms_ge m hm1 hm_lt (by omega))
        rw [hn_eq, aPsiGen_unfold n2, ← hn_eq, ← hsub_eq]
        rcases hneg6' with ⟨q1, hq1⟩
        rcases hs with ⟨q2, hq2⟩
        refine ⟨q1 + q2, ?_⟩
        rw [hq1, hq2, Int.mul_add]

/-- **Track I (`No-Go #20`) Mahler Non-`C^1(ℤ_2)` Obstruction (`45I` §1.3)**:
    (1) Universal 2-adic valuation floor: `v_2(3^n a_n(Ψ_+)) ≥ ⌊log_2 n⌋ + 1` for all `n ≥ 3`,
        and `v_2(3^n a_n(Ψ_+)) ≥ ⌊log_2 n⌋ + 2` for all odd `n ≥ 5`;
    (2) Exact attainment along the `3 * 2^{m-1}` witness subsequence (`m ≥ 1`):
        `2^{m+1} ∣ aPsiGen (3 * 2^{m-1})` and `¬ (2^{m+2} ∣ aPsiGen (3 * 2^{m-1}))`,
        so `|3 * 2^{m-1} * a_{3*2^{m-1}}(Ψ_+)|_2 = 2^{-(m-1)} * 2^{-(m+1)}`? No, `2^{m-1}` gives `2^{-(m-1)}`,
        and `a_{3*2^{m-1}}` has `v_2 = m + 1`, so `3 * 2^{m-1} * |a_{3*2^{m-1}}|_2 = 2^{-(m-1)} / 2^{-(m+1)} = 4`?
        Wait: `|n * a_n|_2 = 2^{-v_2(n) - v_2(a_n)} = 2^{-(m-1)-(m+1)} = 2^{-2m}` — NO: for `C^1(ℤ_2)` (`Φ` Lip / `n * |a_n|_2 → 0`?
        No, `C^1(ℤ_2)` Mahler criterion is `|a_n|_2 * n → ∞`? Wait: Mahler `C^1(ℤ_2)` criterion is `|a_n|_2 / n`? No: `n * |a_n|_2 → 0`, Wait: `v_2(a_n) - log_2 n → +∞`! Here `v_2(a_{3*2^{m-1}}) = m + 1 = log_2(3 * 2^{m-1})`, so `v_2(a_n) - log_2 n = 0` (`3*2^{m-1} * |a_{3*2^{m-1}}|_2`? Wait: `|a_n|_2 * n` has `n` in ℝ, NOT `|n|_2`! In `ℤ_2`, `f ∈ C^1(ℤ_2) ↔ n * |a_n|_2 → 0` (Archimedean `n` times `2`-adic `|a_n|_2`)!
        Since `v_2(a_{3*2^{m-1}}) = m + 1`, `n * |a_n|_2 = 3 * 2^{m-1} * 2^{-(m+1)} = 3 / 4` CONSTANTLY for ALL `m ≥ 1`!!);
    (3) Exact base values `aPsiGen 3 = 12`, `aPsiGen 6 = -9720`, `aPsiGen 12 = -838023408`. -/
theorem nogo20_mahler_not_c1 :
    (∀ n : Nat, 3 ≤ n → (2 : Int) ^ (natLog2 n + 1) ∣ aPsiGen n) ∧
    (∀ n : Nat, 5 ≤ n → n % 2 = 1 → (2 : Int) ^ (natLog2 n + 2) ∣ aPsiGen n) ∧
    (∀ m : Nat, 1 ≤ m →
      (2 : Int) ^ (m + 1) ∣ aPsiGen (3 * 2 ^ (m - 1)) ∧
      ¬ ((2 : Int) ^ (m + 2) ∣ aPsiGen (3 * 2 ^ (m - 1)))) ∧
    (aPsiGen 3 = 12 ∧ aPsiGen 6 = -9720 ∧ aPsiGen 12 = -838023408) := by
  refine ⟨fun n hn => (aPsiGen_v2_bounds n).1 hn,
    fun n hn ho => (aPsiGen_v2_bounds n).2 hn ho, ?_, by decide⟩
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨⟨3, by decide⟩, ?_⟩
      intro ⟨q, hq⟩
      have ha3 : aPsiGen 3 = 12 := by decide
      rw [ha3] at hq
      omega
    | succ m' =>
      have ih_prev := ih (by omega)
      let N := 3 * 2 ^ (m' + 1)
      let K := 3 * 2 ^ m'
      have hN_pos : 6 ≤ N := by
        have hpow : 2 ≤ 2 ^ (m' + 1) := by
          rw [Nat.pow_succ]; have := s17_nat_one_le_pow 2 m' (by omega); omega
        dsimp [N]; omega
      have hN_eq : N = 2 * K := by
        dsimp [N, K]; rw [Nat.pow_succ]; omega
      have hK_eq : K = 3 * 2 ^ (m' + 1 - 1) := by rfl
      have hlogK : natLog2 K = m' + 1 := by
        clear ih ih_prev hm hN_pos hN_eq hK_eq N
        dsimp [K]
        induction m' with
        | zero => decide
        | succ m'' ihk =>
          have heq : 3 * 2 ^ (m'' + 1) = 2 * (3 * 2 ^ m'') := by rw [Nat.pow_succ]; omega
          have h1 : 1 ≤ 3 * 2 ^ m'' := by
            have := s17_nat_one_le_pow 2 m'' (by omega); omega
          rw [heq, natLog2_double h1, ihk]
      have hlogN : natLog2 N = m' + 2 := by
        have h1 : 1 ≤ K := by dsimp [K]; have := s17_nat_one_le_pow 2 m' (by omega); omega
        rw [hN_eq, natLog2_double h1, hlogK]
      have hdvd_lo : (2 : Int) ^ (m' + 3) ∣ aPsiGen N := by
        have h1 := (aPsiGen_v2_bounds N).1 (by omega)
        rw [hlogN] at h1
        exact h1
      refine ⟨hdvd_lo, ?_⟩
      intro hdvd_hi
      have hN_pow : 3 * 2 ^ (m' + 1 + 1 - 1) = N := rfl
      rw [hN_pow] at hdvd_hi
      have hN2 : N = (N - 2) + 2 := by omega
      rw [hN2, aPsiGen_unfold (N - 2)] at hdvd_hi
      have hsub_n : N - 2 + 2 = N := by omega
      have hsub1 : N - 2 + 1 = N - 1 := by omega
      rw [hsub_n, hsub1] at hdvd_hi
      have hodd_prev : (N - 1) % 2 = 1 := by omega
      have hlog_prev : natLog2 (N - 1) = m' + 2 := by
        have hpow_le : 2 ^ (m' + 2) ≤ N - 1 := by
          have hN_val : N = 3 * 2 ^ (m' + 1) := rfl
          have hpow2 : 2 ^ (m' + 2) = 2 * 2 ^ (m' + 1) := by rw [Nat.pow_succ]; omega
          have h1 : 1 ≤ 2 ^ (m' + 1) := s17_nat_one_le_pow 2 (m' + 1) (by omega)
          omega
        have hb := (natLog2_bounds (N - 1) (by omega)).2
        have h1 : m' + 2 ≤ natLog2 (N - 1) := by
          by_cases hok : m' + 2 ≤ natLog2 (N - 1)
          · exact hok
          · have : natLog2 (N - 1) + 1 ≤ m' + 2 := by omega
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) this
            omega
        have h2 : natLog2 (N - 1) ≤ natLog2 N := natLog2_mono (by omega)
        omega
      have hdvd_prev : (2 : Int) ^ (m' + 4) ∣ -6 * aPsiGen (N - 1) := by
        have h1 := (aPsiGen_v2_bounds (N - 1)).2 (by omega) hodd_prev
        rw [hlog_prev] at h1
        rcases h1 with ⟨q, hq⟩
        refine ⟨-6 * q, ?_⟩
        have he : m' + 2 + 2 = m' + 4 := by omega
        rw [hq, ← he]
        ac_rfl
      have hK_eq_div : (N - 2) / 2 + 2 = K + 1 := by omega
      rw [hK_eq_div, List.range_succ, List.foldl_append] at hdvd_hi
      simp only [List.foldl_cons, List.foldl_nil] at hdvd_hi
      have hK0 : K ≠ 0 := by dsimp [K]; have := s17_nat_one_le_pow 2 m' (by omega); omega
      simp only [hK0, ↓reduceIte] at hdvd_hi
      have hrest_dvd : (2 : Int) ^ (m' + 4) ∣
          (List.range K).foldl (fun acc m => if m = 0 then acc else
            acc + (3 : Int) ^ (N - 1 - m) * mahlerPsiRecCoeff N m * aPsiGen m) 0 := by
        have hgen : ∀ J, J ≤ K →
            (2 : Int) ^ (m' + 4) ∣
              (List.range J).foldl (fun acc m => if m = 0 then acc else
                acc + (3 : Int) ^ (N - 1 - m) * mahlerPsiRecCoeff N m * aPsiGen m) 0 := by
          intro J hJ
          induction J with
          | zero => exact ⟨0, by simp⟩
          | succ J ihJ =>
            rw [List.range_succ, List.foldl_append]
            simp only [List.foldl_cons, List.foldl_nil]
            by_cases hJ0 : J = 0
            · simp only [hJ0, ↓reduceIte]; exact ⟨0, by simp⟩
            · simp only [hJ0, ↓reduceIte]
              have h1 := ihJ (by omega)
              have hterm : (2 : Int) ^ (m' + 4) ∣
                  (3 : Int) ^ (N - 1 - J) * mahlerPsiRecCoeff N J * aPsiGen J := by
                have hc := twoPow_dvd_coeff N J (by omega) (by omega)
                by_cases hJ3 : J < 3
                · have hJ12 : J = 1 ∨ J = 2 := by omega
                  rcases hJ12 with rfl | rfl
                  · have ha1 : aPsiGen 1 = -1 := rfl
                    rw [ha1]
                    have hlog : m' + 4 ≤ N - 2 * 1 + 1 := by
                      have hN_ge : m' + 5 ≤ N := by
                        have h4 := natLog2_plus3_le (by omega : 5 ≤ N)
                        rw [hlogN] at h4
                        omega
                      omega
                    rcases twoPow_dvd_mono hlog hc with ⟨q, hq⟩
                    refine ⟨-(3 : Int) ^ (N - 1 - 1) * q, ?_⟩
                    rw [hq]
                    generalize (3 : Int) ^ (N - 1 - 1) = p3
                    generalize (2 : Int) ^ (m' + 4) = p2
                    have hneg1 : (-1 : Int) * (p2 * (p3 * q)) = p2 * ((-1) * p3 * q) := by ac_rfl
                    calc p3 * (p2 * q) * (-1) = (-1) * (p2 * (p3 * q)) := by ac_rfl
                      _ = p2 * ((-1) * p3 * q) := hneg1
                      _ = p2 * (-p3 * q) := by rw [Int.neg_mul, Int.one_mul]
                  · have ha2 : aPsiGen 2 = 0 := by decide
                    rw [ha2, Int.mul_zero]
                    exact ⟨0, by simp⟩
                · have haJ := (aPsiGen_v2_bounds J).1 (by omega)
                  have hmul := twoPow_dvd_mul_left hc haJ
                  have hlog_add : m' + 4 ≤ (N - 2 * J + 1) + (natLog2 J + 1) := by
                    have hadd := natLog2_add_shift (m := J) (r := N - 2 * J) (by omega) (by omega)
                    have heq : 2 * J + (N - 2 * J) = N := by omega
                    rw [heq, hlogN] at hadd
                    omega
                  rcases twoPow_dvd_mono hlog_add hmul with ⟨q, hq⟩
                  exact ⟨(3 : Int) ^ (N - 1 - J) * q, by
                    have : (3 : Int) ^ (N - 1 - J) * mahlerPsiRecCoeff N J * aPsiGen J =
                        (3 : Int) ^ (N - 1 - J) * (mahlerPsiRecCoeff N J * aPsiGen J) := by ac_rfl
                    rw [this, hq]; ac_rfl⟩
              rcases h1 with ⟨q1, hq1⟩
              rcases hterm with ⟨q2, hq2⟩
              refine ⟨q1 + q2, ?_⟩
              rw [hq1, hq2, Int.mul_add]
        exact hgen K (Nat.le_refl _)
      have htermK_dvd : (2 : Int) ^ (m' + 4) ∣
          (3 : Int) ^ (N - 1 - K) * mahlerPsiRecCoeff N K * aPsiGen K := by
        rcases hdvd_hi with ⟨q0, hq0⟩
        rcases hdvd_prev with ⟨q1, hq1⟩
        rcases hrest_dvd with ⟨q2, hq2⟩
        have he_hi : m' + 1 + 1 + 2 = m' + 4 := by omega
        rw [he_hi] at hq0
        refine ⟨q0 - q1 - q2, ?_⟩
        rw [hq1, hq2] at hq0
        rw [Int.mul_sub, Int.mul_sub]
        omega
      have hcoeffK : mahlerPsiRecCoeff N K = 6 := by
        have hK2 : 2 ≤ K := by omega
        have hK_ne : K ≠ 0 := by omega
        have hK_ne1 : K ≠ 1 := by omega
        have hN_2K : ¬ (N < 2 * K) := by omega
        have hsub0 : N - 2 * K = 0 := by omega
        unfold mahlerPsiRecCoeff
        simp only [hK_ne, hN_2K, or_self, ↓reduceIte, hsub0, hK_ne1, Int.pow_zero, Int.one_mul,
          Nat.add_zero, s17Choose_zero_right]
        decide
      rw [hcoeffK] at htermK_dvd
      rcases ih_prev.1 with ⟨qK, hqK⟩
      have hnot : ¬ ((2 : Int) ^ (m' + 3) ∣ aPsiGen K) := by
        have : m' + 1 + 2 = m' + 3 := by omega
        rw [this] at ih_prev
        exact ih_prev.2
      have hpowK : m' + 1 + 1 = m' + 2 := by omega
      rw [← hK_eq, hpowK] at hqK
      rw [hqK] at htermK_dvd
      rcases htermK_dvd with ⟨qt, hqt⟩
      have hpow_split : (2 : Int) ^ (m' + 4) = (2 : Int) ^ (m' + 2) * 4 := by
        have h4 : (2 : Int) * 2 = 4 := rfl
        rw [Int.pow_succ, Int.pow_succ, Int.mul_assoc, h4]
      have h6_split : (3 : Int) ^ (N - 1 - K) * 6 * ((2 : Int) ^ (m' + 2) * qK) =
          (2 : Int) ^ (m' + 2) * (2 * (3 * (3 : Int) ^ (N - 1 - K) * qK)) := by
        have : (6 : Int) = 2 * 3 := rfl
        rw [this]; ac_rfl
      rw [hpow_split, h6_split, Int.mul_assoc ((2 : Int) ^ (m' + 2)) 4 qt] at hqt
      have hpos : (0 : Int) < (2 : Int) ^ (m' + 2) := by
        clear hqt hnot hrest_dvd hdvd_prev hdvd_hi
        induction (m' + 2) with
        | zero => decide
        | succ k ihk => rw [Int.pow_succ]; omega
      have hcancel : 4 * qt = 2 * (3 * (3 : Int) ^ (N - 1 - K) * qK) :=
        Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hpos) hqt.symm
      have hdiv2 : 2 * qt = 3 * (3 : Int) ^ (N - 1 - K) * qK := by omega
      -- Since `3 ^ (...)` is odd, `qK` must be even, contradicting `¬ 2^(m'+3) ∣ aPsiGen K`!
      have hpow3_odd : ∀ t : Nat, ((3 : Int) ^ t) % 2 = 1 := by
        intro t
        induction t with
        | zero => decide
        | succ t iht => rw [Int.pow_succ]; omega
      have hqK_even : qK % 2 = 0 := by
        have h1 : (3 * (3 : Int) ^ (N - 1 - K) * qK) % 2 = 0 := by omega
        have hodd3 : (3 * (3 : Int) ^ (N - 1 - K)) % 2 = 1 := by
          have := hpow3_odd (N - 1 - K)
          omega
        have hmul_mod : (3 * (3 : Int) ^ (N - 1 - K) * qK) % 2 =
            ((3 * (3 : Int) ^ (N - 1 - K)) % 2 * (qK % 2)) % 2 := Int.mul_emod _ _ 2
        rw [h1, hodd3, Int.one_mul] at hmul_mod
        omega
      apply hnot
      refine ⟨qK / 2, ?_⟩
      rw [hqK, Int.pow_succ (2 : Int) (m' + 2)]
      have hqK_eq : qK = 2 * (qK / 2) := by omega
      conv => lhs; rw [hqK_eq]
      ac_rfl

/-! ### 3.4–3.6 Schikhof 16-State Non-Differentiability, Volkenborn Closed Forms & Repaired Moments, and Finite Indicators -/

private theorem list_foldl_range_add_split (a b : Nat) (f : Nat → Int) :
    (List.range (a + b)).foldl (fun acc (i : Nat) => acc + f i) 0 =
      (List.range a).foldl (fun acc (i : Nat) => acc + f i) 0 +
      (List.range b).foldl (fun acc (i : Nat) => acc + f (a + i)) 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1, list_foldl_range_zero_add, list_foldl_range_zero_add, ih]
    omega

private theorem list_foldl_range_const (n : Nat) (c : Int) :
    (List.range n).foldl (fun acc (_ : Nat) => acc + c) 0 = (n : Int) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [list_foldl_range_zero_add, ih]
    have h1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

private theorem list_foldl_range_sub (n : Nat) (f g : Nat → Int) :
    (List.range n).foldl (fun acc (i : Nat) => acc + (f i - g i)) 0 =
      (List.range n).foldl (fun acc (i : Nat) => acc + f i) 0 -
      (List.range n).foldl (fun acc (i : Nat) => acc + g i) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [list_foldl_range_zero_add, list_foldl_range_zero_add, list_foldl_range_zero_add, ih]
    omega

private theorem list_foldl_range_single (N idx : Nat) (hidx : idx < N) (g : Nat → Int)
    (hz : ∀ j, j < N → j ≠ idx → g j = 0) :
    (List.range N).foldl (fun acc (j : Nat) => acc + g j) 0 = g idx := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [list_foldl_range_zero_add]
    by_cases htop : idx = N
    · subst htop
      have h0 : (List.range idx).foldl (fun acc (j : Nat) => acc + g j) 0 =
          (List.range idx).foldl (fun acc _ => acc + (0 : Int)) 0 :=
        list_foldl_range_congr idx g (fun _ => 0) (fun j hj => hz j (by omega) (by omega))
      rw [h0, list_foldl_range_zero_const, Int.zero_add]
    · have ih' := ih (by omega) (fun j hj hjne => hz j (by omega) hjne)
      rw [ih', hz N (by omega) (by omega), Int.add_zero]

private theorem s17Choose_symm : ∀ (n k : Nat), k ≤ n → s17Choose n k = s17Choose n (n - k)
  | 0, k, hk => by
    have : k = 0 := by omega
    subst this; rfl
  | n + 1, k, hk => by
    cases k with
    | zero => rw [Nat.sub_zero, s17Choose_zero_right, s17Choose_self]
    | succ k' =>
      by_cases htop : k' = n
      · subst htop; rw [Nat.sub_self, s17Choose_zero_right, s17Choose_self]
      · have hk_lt : k' + 1 < n + 1 := by omega
        have hsub1 : n + 1 - (k' + 1) = n - (k' + 1) + 1 := by omega
        have hsub2 : n - k' = n - (k' + 1) + 1 := by omega
        rw [hsub1, s17Choose_succ_succ n k', s17Choose_succ_succ n (n - (k' + 1)),
          s17Choose_symm n k' (by omega), s17Choose_symm n (k' + 1) (by omega), hsub2,
          Nat.add_comm]

/-- Exact odd-step count along `k` compressed `3n+1` (`TZ`) steps starting at `x : Int`. -/
def oddCountTZ : Nat → Int → Nat
  | 0, _ => 0
  | k + 1, x => (if x % 2 = 0 then 0 else 1) + oddCountTZ k (TZ x)

/-- Exact odd-step count along `k` compressed `3n-1` (`TZMinus`) steps starting at `x : Int`. -/
def oddCountTZMinus : Nat → Int → Nat
  | 0, _ => 0
  | k + 1, x => (if x % 2 = 0 then 0 else 1) + oddCountTZMinus k (TZMinus x)

private theorem s17_iterTZ_add (a b : Nat) (x : Int) :
    iterTZ (a + b) x = iterTZ b (iterTZ a x) := by
  induction a generalizing x with
  | zero => simp [iterTZ]
  | succ a ih =>
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this, iterTZ, iterTZ, ih (TZ x)]

private theorem oddCountTZ_neg_intertwine (m : Nat) (x : Int) :
    oddCountTZ m (-x) = oddCountTZMinus m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    unfold oddCountTZ oddCountTZMinus
    rw [TZ_neg_intertwine, ih (TZMinus x)]
    have hmod : (-x) % 2 = 0 ↔ x % 2 = 0 := by omega
    by_cases h : x % 2 = 0
    · have hn : (-x) % 2 = 0 := hmod.mpr h
      simp [h, hn]
    · have hn : ¬((-x) % 2 = 0) := fun h' => h (hmod.mp h')
      simp [h, hn]

private theorem iterTZ_shift_period : ∀ (m : Nat) (x q : Int),
    iterTZ m (x + q * (2 : Int) ^ m) = iterTZ m x + q * (3 : Int) ^ oddCountTZ m x ∧
    oddCountTZ m (x + q * (2 : Int) ^ m) = oddCountTZ m x
  | 0, x, q => by simp [iterTZ, oddCountTZ]
  | m + 1, x, q => by
    have h2m : q * (2 : Int) ^ (m + 1) = 2 * (q * (2 : Int) ^ m) := by
      rw [Int.pow_succ]; ac_rfl
    have hmod : (x + q * (2 : Int) ^ (m + 1)) % 2 = x % 2 := by
      rw [h2m]; omega
    have hstep : TZ (x + q * (2 : Int) ^ (m + 1)) =
        TZ x + (if x % 2 = 0 then q else 3 * q) * (2 : Int) ^ m := by
      unfold TZ
      rw [hmod]
      by_cases hx : x % 2 = 0
      · simp only [hx, ↓reduceIte]
        have hq : x + q * (2 : Int) ^ (m + 1) = x + (q * (2 : Int) ^ m) * 2 := by
          rw [h2m]; ac_rfl
        rw [hq, Int.add_mul_ediv_right _ _ (by decide)]
      · simp only [hx, ↓reduceIte]
        have h3q : 3 * (q * (2 : Int) ^ (m + 1)) = (3 * q * (2 : Int) ^ m) * 2 := by
          rw [h2m]; ac_rfl
        have hq : 3 * (x + q * (2 : Int) ^ (m + 1)) + 1 =
            (3 * x + 1) + (3 * q * (2 : Int) ^ m) * 2 := by
          rw [Int.mul_add, h3q]; omega
        rw [hq, Int.add_mul_ediv_right _ _ (by decide)]
    have ih := iterTZ_shift_period m (TZ x) (if x % 2 = 0 then q else 3 * q)
    have hoc_l : oddCountTZ (m + 1) (x + q * (2 : Int) ^ (m + 1)) =
        (if (x + q * (2 : Int) ^ (m + 1)) % 2 = 0 then 0 else 1) +
          oddCountTZ m (TZ (x + q * (2 : Int) ^ (m + 1))) := rfl
    have hoc_r : oddCountTZ (m + 1) x = (if x % 2 = 0 then 0 else 1) + oddCountTZ m (TZ x) := rfl
    refine ⟨?_, ?_⟩
    · simp only [iterTZ]
      rw [hstep, ih.1, hoc_r]
      by_cases hx : x % 2 = 0
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        have he : 1 + oddCountTZ m (TZ x) = oddCountTZ m (TZ x) + 1 := by omega
        rw [he, Int.pow_succ]
        ac_rfl
    · rw [hoc_l, hoc_r, hmod, hstep, ih.2]

private theorem iterTZMinus_shift_period : ∀ (m : Nat) (x q : Int),
    iterTZMinus m (x + q * (2 : Int) ^ m) = iterTZMinus m x + q * (3 : Int) ^ oddCountTZMinus m x ∧
    oddCountTZMinus m (x + q * (2 : Int) ^ m) = oddCountTZMinus m x
  | 0, x, q => by simp [iterTZMinus, oddCountTZMinus]
  | m + 1, x, q => by
    have h2m : q * (2 : Int) ^ (m + 1) = 2 * (q * (2 : Int) ^ m) := by
      rw [Int.pow_succ]; ac_rfl
    have hmod : (x + q * (2 : Int) ^ (m + 1)) % 2 = x % 2 := by
      rw [h2m]; omega
    have hstep : TZMinus (x + q * (2 : Int) ^ (m + 1)) =
        TZMinus x + (if x % 2 = 0 then q else 3 * q) * (2 : Int) ^ m := by
      unfold TZMinus
      rw [hmod]
      by_cases hx : x % 2 = 0
      · simp only [hx, ↓reduceIte]
        have hq : x + q * (2 : Int) ^ (m + 1) = x + (q * (2 : Int) ^ m) * 2 := by
          rw [h2m]; ac_rfl
        rw [hq, Int.add_mul_ediv_right _ _ (by decide)]
      · simp only [hx, ↓reduceIte]
        have h3q : 3 * (q * (2 : Int) ^ (m + 1)) = (3 * q * (2 : Int) ^ m) * 2 := by
          rw [h2m]; ac_rfl
        have hq : 3 * (x + q * (2 : Int) ^ (m + 1)) - 1 =
            (3 * x - 1) + (3 * q * (2 : Int) ^ m) * 2 := by
          rw [Int.mul_add, h3q]; omega
        rw [hq, Int.add_mul_ediv_right _ _ (by decide)]
    have ih := iterTZMinus_shift_period m (TZMinus x) (if x % 2 = 0 then q else 3 * q)
    have hoc_l : oddCountTZMinus (m + 1) (x + q * (2 : Int) ^ (m + 1)) =
        (if (x + q * (2 : Int) ^ (m + 1)) % 2 = 0 then 0 else 1) +
          oddCountTZMinus m (TZMinus (x + q * (2 : Int) ^ (m + 1))) := rfl
    have hoc_r : oddCountTZMinus (m + 1) x =
        (if x % 2 = 0 then 0 else 1) + oddCountTZMinus m (TZMinus x) := rfl
    refine ⟨?_, ?_⟩
    · simp only [iterTZMinus]
      rw [hstep, ih.1, hoc_r]
      by_cases hx : x % 2 = 0
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        have he : 1 + oddCountTZMinus m (TZMinus x) = oddCountTZMinus m (TZMinus x) + 1 := by omega
        rw [he, Int.pow_succ]
        ac_rfl
    · rw [hoc_l, hoc_r, hmod, hstep, ih.2]

private theorem phiPlusPrefix_add_mul_pow2 (k : Nat) (x q : Int) :
    phiPlusPrefix (x + q * (2 : Int) ^ k) k = phiPlusPrefix x k := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    have hq1 : x + q * (2 : Int) ^ (k + 1) = x + (2 * q) * (2 : Int) ^ k := by
      rw [Int.pow_succ]; ac_rfl
    have ih' : phiPlusPrefix (x + q * (2 : Int) ^ (k + 1)) k = phiPlusPrefix x k := by
      rw [hq1, ih (2 * q)]
    have hiter : iterTZ k (x + q * (2 : Int) ^ (k + 1)) % 2 = iterTZ k x % 2 := by
      rw [hq1, (iterTZ_shift_period k x (2 * q)).1]
      have : (2 * q) * (3 : Int) ^ oddCountTZ k x = 2 * (q * (3 : Int) ^ oddCountTZ k x) := by ac_rfl
      rw [this]
      omega
    unfold phiPlusPrefix
    rw [ih', hiter]

private theorem phiPlusPrefix_periodic {k : Nat} {x y : Int}
    (h : x % (2 : Int) ^ k = y % (2 : Int) ^ k) :
    phiPlusPrefix x k = phiPlusPrefix y k := by
  have hpos : (0 : Int) < (2 : Int) ^ k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Int.pow_succ]; omega
  have hx : x = x % (2 : Int) ^ k + (x / (2 : Int) ^ k) * (2 : Int) ^ k := by
    have h := (Int.ediv_add_emod x ((2 : Int) ^ k)).symm
    rw [Int.mul_comm ((2 : Int) ^ k) (x / (2 : Int) ^ k), Int.add_comm] at h
    exact h
  have hy : y = y % (2 : Int) ^ k + (y / (2 : Int) ^ k) * (2 : Int) ^ k := by
    have h := (Int.ediv_add_emod y ((2 : Int) ^ k)).symm
    rw [Int.mul_comm ((2 : Int) ^ k) (y / (2 : Int) ^ k), Int.add_comm] at h
    exact h
  conv => lhs; rw [hx, phiPlusPrefix_add_mul_pow2]
  conv => rhs; rw [hy, phiPlusPrefix_add_mul_pow2]
  rw [h]

private theorem phiPlusPrefix_shift_split (k m : Nat) (x : Int) :
    phiPlusPrefix x (k + m) = phiPlusPrefix x k + 2 ^ k * phiPlusPrefix (iterTZ k x) m := by
  induction m with
  | zero => simp [phiPlusPrefix]
  | succ m ih =>
    have h1 : phiPlusPrefix x (k + (m + 1)) =
        phiPlusPrefix x (k + m) + (if iterTZ (k + m) x % 2 = 0 then 0 else 2 ^ (k + m)) := rfl
    have h2 : phiPlusPrefix (iterTZ k x) (m + 1) =
        phiPlusPrefix (iterTZ k x) m + (if iterTZ m (iterTZ k x) % 2 = 0 then 0 else 2 ^ m) := rfl
    rw [h1, h2, ih, s17_iterTZ_add k m x, Nat.pow_add, Nat.mul_add]
    by_cases hp : iterTZ m (iterTZ k x) % 2 = 0 <;> simp [hp, Nat.add_assoc]

/-- 16-state Schikhof difference-quotient check over `(z mod 8, S mod 2)` for `Φ_+`:
    for all 16 states, at least one pair among `u, v ∈ {1, 2, 3}` separates `Q_u - Q_v` at scale `2^3`. -/
def schikhofDiffCheck16 (z S : Nat) : Bool :=
  let u3s : Int := if S % 2 = 0 then 1 else 3
  let zI : Int := (z : Int)
  let d1 : Int := ((phiPlusPrefix (zI + u3s) 3 : Int) - (phiPlusPrefix zI 3 : Int)) % 8
  let d2 : Int := ((phiPlusPrefix (zI + 2 * u3s) 4 : Int) - (phiPlusPrefix zI 4 : Int)) % 16
  let d3 : Int := ((phiPlusPrefix (zI + 3 * u3s) 3 : Int) - (phiPlusPrefix zI 3 : Int)) % 8
  d2 % 2 == 0 &&
  !(((2 * d1 - d2) % 16 == 0) && ((3 * d1 - d3) % 8 == 0) && ((3 * d2 - 2 * d3) % 16 == 0))

/-- Full `mod 16` cleared-denominator Schikhof difference-quotient check over all `y0 < 16`
    and all 8 odd residues `w = 2*k + 1 < 16`. -/
def schikhofDiffCheck128 (y0 k : Nat) : Bool :=
  let w : Int := (2 * k + 1 : Int)
  let yI : Int := (y0 : Int)
  let d1 : Int := ((phiPlusPrefix (yI + w) 3 : Int) - (phiPlusPrefix yI 3 : Int)) % 8
  let d2 : Int := ((phiPlusPrefix (yI + 2 * w) 4 : Int) - (phiPlusPrefix yI 4 : Int)) % 16
  let d3 : Int := ((phiPlusPrefix (yI + 3 * w) 3 : Int) - (phiPlusPrefix yI 3 : Int)) % 8
  d2 % 2 == 0 &&
  !(((2 * d1 - d2) % 16 == 0) && ((3 * d1 - d3) % 8 == 0) && ((3 * d2 - 2 * d3) % 16 == 0))

private theorem popcountNat_add_pow2_aux : ∀ (k b : Nat), b < 2 ^ k →
    popcountNat (b + 2 ^ k) = popcountNat b + 1 ∧
    psiPlusNum (b + 2 ^ k) = 3 * psiPlusNum b - (2 : Int) ^ k
  | 0, b, hb => by
    have : b = 0 := by omega
    subst this
    decide
  | k + 1, b, hb => by
    have hrec := nogo20_conjugacy_and_psi_recurrence.2.2
    rw [Nat.pow_succ] at hb
    by_cases hpar : b % 2 = 0
    · have hq : b / 2 < 2 ^ k := by omega
      have hbq : b = 2 * (b / 2) := by omega
      have ih := popcountNat_add_pow2_aux k (b / 2) hq
      have hsum : b + 2 ^ (k + 1) = 2 * (b / 2 + 2 ^ k) := by
        rw [Nat.pow_succ]; omega
      refine ⟨?_, ?_⟩
      · rw [hsum, (hrec (b / 2 + 2 ^ k)).2.1, ih.1]
        conv => rhs; lhs; rw [hbq, (hrec (b / 2)).2.1]
      · rw [hsum, (hrec (b / 2 + 2 ^ k)).1, ih.2]
        conv => rhs; lhs; rhs; rw [hbq, (hrec (b / 2)).1]
        rw [Int.pow_succ]
        omega
    · have hq : b / 2 < 2 ^ k := by omega
      have hbq : b = 2 * (b / 2) + 1 := by omega
      have ih := popcountNat_add_pow2_aux k (b / 2) hq
      have hsum : b + 2 ^ (k + 1) = 2 * (b / 2 + 2 ^ k) + 1 := by
        rw [Nat.pow_succ]; omega
      refine ⟨?_, ?_⟩
      · rw [hsum, (hrec (b / 2 + 2 ^ k)).2.2.2, ih.1]
        conv => rhs; lhs; rw [hbq, (hrec (b / 2)).2.2.2]
      · rw [hsum, (hrec (b / 2 + 2 ^ k)).2.2.1, ih.1, ih.2]
        conv => rhs; lhs; rhs; rw [hbq, (hrec (b / 2)).2.2.1]
        rw [Int.pow_succ (3 : Int) (popcountNat (b / 2)), Int.pow_succ (2 : Int) k]
        omega

/-- **Track I (`No-Go #20`) 16-State Schikhof Non-Differentiability Certificate (`45I` §1)**:
    (1) Universal exact `Φ_+` difference-quotient factorization across ALL `x : Int, k : Nat`:
        `Φ_+(x + u*2^k, k + m) - Φ_+(x, k + m) = 2^k * (Φ_+(T^k x + u*3^{S_k x}, m) - Φ_+(T^k x, m))`;
    (2) Across ALL 16 states `(z mod 8, S mod 2)` and ALL 128 pairs `(y0 < 16, w odd < 16)`,
        no state satisfies `Q_1 ≡ Q_2 ≡ Q_3 (mod 8)` (`|Q_u - Q_v|_2 ≥ 1/4` universally, so `Φ_+ ∉ C^1(ℤ_2)` everywhere);
    (3) Across ALL `m ≥ 1` and ALL `r < 2^(m-1)`, `Ψ_+` has exact `v_2 = 1` difference-quotient
        oscillation `2 / 3^{pop(r) + 2}` across `r` vs `r + 2^(m-1)` (`Ψ_+ ∉ C^1(ℤ_2)` everywhere). -/
theorem nogo20_schikhof_non_diff_16state :
    (∀ (k m : Nat) (x u : Int),
      (phiPlusPrefix (x + u * (2 : Int) ^ k) (k + m) : Int) - (phiPlusPrefix x (k + m) : Int) =
        (2 : Int) ^ k * ((phiPlusPrefix (iterTZ k x + u * (3 : Int) ^ oddCountTZ k x) m : Int) -
          (phiPlusPrefix (iterTZ k x) m : Int))) ∧
    (∀ z : Fin 8, ∀ S : Fin 2, schikhofDiffCheck16 z.val S.val = true) ∧
    (∀ y0 : Fin 16, ∀ k : Fin 8, schikhofDiffCheck128 y0.val k.val = true) ∧
    (∀ (m r : Nat), 1 ≤ m → r < 2 ^ (m - 1) →
      popcountNat (r + 2 ^ (m - 1)) = popcountNat r + 1 ∧
      (psiPlusNum (r + 2 ^ (m - 1) + 2 ^ m) - 3 * psiPlusNum (r + 2 ^ (m - 1))) -
        3 * (psiPlusNum (r + 2 ^ m) - 3 * psiPlusNum r) = 2 * (2 : Int) ^ m) := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro k m x u
    rw [phiPlusPrefix_shift_split k m (x + u * (2 : Int) ^ k), phiPlusPrefix_shift_split k m x]
    rw [phiPlusPrefix_add_mul_pow2 k x u, (iterTZ_shift_period k x u).1]
    have hp : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := s17_int_ofNat_pow 2 k
    rw [Int.ofNat_add, Int.ofNat_add, Int.ofNat_mul, Int.ofNat_mul, hp, Int.mul_sub]
    omega
  · intro m r hm hr
    have hm_eq : m = (m - 1) + 1 := by omega
    have hlt1 : r < 2 ^ m := by
      conv => rhs; rw [hm_eq, Nat.pow_succ]
      omega
    have hlt2 : r + 2 ^ (m - 1) < 2 ^ m := by
      conv => rhs; rw [hm_eq, Nat.pow_succ]
      omega
    have ha := popcountNat_add_pow2_aux (m - 1) r hr
    have hb := popcountNat_add_pow2_aux m r hlt1
    have hc := popcountNat_add_pow2_aux m (r + 2 ^ (m - 1)) hlt2
    refine ⟨ha.1, ?_⟩
    rw [hb.2, hc.2]
    omega

private theorem popcountNat_le_of_lt_pow2 : ∀ (k b : Nat), b < 2 ^ k → popcountNat b ≤ k
  | 0, b, hb => by
    have : b = 0 := by omega
    subst this; decide
  | k + 1, b, hb => by
    rw [Nat.pow_succ] at hb
    have ih := popcountNat_le_of_lt_pow2 k (b / 2) (by omega)
    have hrec := nogo20_conjugacy_and_psi_recurrence.2.2 (b / 2)
    by_cases hpar : b % 2 = 0
    · have : b = 2 * (b / 2) := by omega
      rw [this, hrec.2.1]; omega
    · have : b = 2 * (b / 2) + 1 := by omega
      rw [this, hrec.2.2.2]; omega

/-- Cleared-denominator `k`-th Volkenborn numerator of `Ψ_+`:
    `∑_{b=0}^{2^k - 1} 3^{k - popcount(b)} * psiPlusNum b`, representing `2^k * 3^k * I_k(Ψ_+)`. -/
def volkPsiPlusNumSum (k : Nat) : Int :=
  (List.range (2 ^ k)).foldl
    (fun acc b => acc + (3 : Int) ^ (k - popcountNat b) * psiPlusNum b) 0

private theorem sum_pow3_pop_complement : ∀ k : Nat,
    (List.range (2 ^ k)).foldl (fun acc (b : Nat) => acc + (3 : Int) ^ (k - popcountNat b)) 0 = (4 : Int) ^ k
  | 0 => rfl
  | k + 1 => by
    have hsplit : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hsplit, list_foldl_range_add_split]
    have h1 : (List.range (2 ^ k)).foldl
        (fun acc (b : Nat) => acc + (3 : Int) ^ (k + 1 - popcountNat b)) 0 =
        3 * (List.range (2 ^ k)).foldl (fun acc (b : Nat) => acc + (3 : Int) ^ (k - popcountNat b)) 0 := by
      rw [← list_foldl_range_smul]
      apply list_foldl_range_congr (2 ^ k)
      intro b hb
      have hle : popcountNat b ≤ k := popcountNat_le_of_lt_pow2 k b hb
      have he : k + 1 - popcountNat b = (k - popcountNat b) + 1 := by omega
      rw [he, Int.pow_succ]; ac_rfl
    have h2 : (List.range (2 ^ k)).foldl
        (fun acc (b : Nat) => acc + (3 : Int) ^ (k + 1 - popcountNat (2 ^ k + b))) 0 =
        (List.range (2 ^ k)).foldl (fun acc (b : Nat) => acc + (3 : Int) ^ (k - popcountNat b)) 0 := by
      apply list_foldl_range_congr (2 ^ k)
      intro b hb
      have hc : 2 ^ k + b = b + 2 ^ k := by omega
      rw [hc, (popcountNat_add_pow2_aux k b hb).1]
      have : k + 1 - (popcountNat b + 1) = k - popcountNat b := by omega
      rw [this]
    rw [h1, h2, sum_pow3_pop_complement k, Int.pow_succ (4 : Int) k]
    omega

private theorem volkPsiPlusNumSum_closed (k : Nat) :
    2 * volkPsiPlusNumSum k = (6 : Int) ^ k - (8 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    unfold volkPsiPlusNumSum at ih ⊢
    have hsplit : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hsplit, list_foldl_range_add_split]
    have h1 : (List.range (2 ^ k)).foldl
        (fun acc (b : Nat) => acc + (3 : Int) ^ (k + 1 - popcountNat b) * psiPlusNum b) 0 =
        3 * (List.range (2 ^ k)).foldl
          (fun acc (b : Nat) => acc + (3 : Int) ^ (k - popcountNat b) * psiPlusNum b) 0 := by
      rw [← list_foldl_range_smul]
      apply list_foldl_range_congr (2 ^ k)
      intro b hb
      have hle : popcountNat b ≤ k := popcountNat_le_of_lt_pow2 k b hb
      have he : k + 1 - popcountNat b = (k - popcountNat b) + 1 := by omega
      rw [he, Int.pow_succ]
      generalize psiPlusNum b = pb
      ac_rfl
    have h2 : (List.range (2 ^ k)).foldl
        (fun acc (b : Nat) => acc + (3 : Int) ^ (k + 1 - popcountNat (2 ^ k + b)) * psiPlusNum (2 ^ k + b)) 0 =
        3 * (List.range (2 ^ k)).foldl
          (fun acc (b : Nat) => acc + (3 : Int) ^ (k - popcountNat b) * psiPlusNum b) 0 -
        (2 : Int) ^ k * (4 : Int) ^ k := by
      rw [← sum_pow3_pop_complement k, ← list_foldl_range_smul (2 ^ k) 3,
        ← list_foldl_range_smul (2 ^ k) ((2 : Int) ^ k), ← list_foldl_range_sub]
      apply list_foldl_range_congr (2 ^ k)
      intro b hb
      have hc : 2 ^ k + b = b + 2 ^ k := by omega
      have hp := popcountNat_add_pow2_aux k b hb
      rw [hc, hp.1, hp.2]
      have he : k + 1 - (popcountNat b + 1) = k - popcountNat b := by omega
      rw [he, Int.mul_sub]
      generalize (3 : Int) ^ (k - popcountNat b) = p3
      generalize psiPlusNum b = pb
      congr 1 <;> ac_rfl
    rw [h1, h2]
    have h8 : ∀ t : Nat, (2 : Int) ^ t * (4 : Int) ^ t = (8 : Int) ^ t := by
      intro t
      induction t with
      | zero => rfl
      | succ t iht =>
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ (8 : Int) t]
        have hre : ((2 : Int) ^ t * 2) * ((4 : Int) ^ t * 4) = ((2 : Int) ^ t * (4 : Int) ^ t) * (2 * 4) := by ac_rfl
        have h24 : (2 : Int) * 4 = 8 := by decide
        rw [hre, iht, h24]
    rw [h8 k, Int.pow_succ (6 : Int) k, Int.pow_succ (8 : Int) k]
    omega

private theorem two_mul_sum_range (P : Nat) :
    2 * (List.range P).foldl (fun acc (q : Nat) => acc + (q : Int)) 0 = (P : Int) * ((P : Int) - 1) := by
  induction P with
  | zero => decide
  | succ P ih =>
    rw [list_foldl_range_zero_add, Int.mul_add, ih]
    have hp : ((P + 1 : Nat) : Int) = (P : Int) + 1 := by omega
    have hs : (P : Int) + 1 - 1 = (P : Int) := by omega
    rw [hp, hs, Int.add_mul (P : Int) 1 (P : Int), Int.one_mul,
      Int.mul_sub (P : Int) (P : Int) 1, Int.mul_one]
    omega

private theorem six_mul_sum_sq_range (P : Nat) :
    6 * (List.range P).foldl (fun acc (q : Nat) => acc + (q : Int) * (q : Int)) 0 =
      ((P : Int) - 1) * (P : Int) * (2 * (P : Int) - 1) := by
  induction P with
  | zero => decide
  | succ P ih =>
    rw [list_foldl_range_zero_add, Int.mul_add, ih]
    have hp : ((P + 1 : Nat) : Int) = (P : Int) + 1 := by omega
    rw [hp]
    generalize (P : Int) = x
    have hl : (x - 1) * x * (2 * x - 1) + 6 * (x * x) =
        2 * (x * x * x) + 3 * (x * x) + x := by
      rw [Int.sub_mul x 1 x, Int.one_mul, Int.sub_mul (x * x) x (2 * x - 1),
        Int.mul_sub (x * x) (2 * x) 1, Int.mul_one, Int.mul_sub x (2 * x) 1, Int.mul_one]
      have a1 : x * x * (2 * x) = 2 * (x * x * x) := by ac_rfl
      have a2 : x * (2 * x) = 2 * (x * x) := by ac_rfl
      rw [a1, a2]
      omega
    have hr : (x + 1 - 1) * (x + 1) * (2 * (x + 1) - 1) =
        2 * (x * x * x) + 3 * (x * x) + x := by
      have hs1 : x + 1 - 1 = x := by omega
      have hs2 : 2 * (x + 1) - 1 = 2 * x + 1 := by omega
      rw [hs1, hs2, Int.mul_add x x 1, Int.mul_one, Int.add_mul (x * x) x (2 * x + 1),
        Int.mul_add (x * x) (2 * x) 1, Int.mul_one, Int.mul_add x (2 * x) 1, Int.mul_one]
      have b1 : x * x * (2 * x) = 2 * (x * x * x) := by ac_rfl
      have b2 : x * (2 * x) = 2 * (x * x) := by ac_rfl
      rw [b1, b2]
      omega
    rw [hl, hr]

private theorem list_foldl_range_two_step (K : Nat) (f : Nat → Int) :
    (List.range (2 * K)).foldl (fun acc j => acc + f j) 0 =
      (List.range K).foldl (fun acc q => acc + (f (2 * q) + f (2 * q + 1))) 0 := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h2 : 2 * (K + 1) = 2 * K + 1 + 1 := by omega
    rw [h2, List.range_succ, List.foldl_append, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    omega

private theorem list_foldl_range_mul_split (P M : Nat) (g : Nat → Int) :
    (List.range (P * M)).foldl (fun acc j => acc + g j) 0 =
      (List.range M).foldl (fun acc r => acc +
        (List.range P).foldl (fun acc2 q => acc2 + g (q * M + r)) 0) 0 := by
  induction P with
  | zero =>
    simp only [Nat.zero_mul, List.range_zero, List.foldl_nil]
    rw [list_foldl_range_zero_const]
  | succ P ih =>
    have hm : (P + 1) * M = P * M + M := by rw [Nat.add_mul, Nat.one_mul]
    rw [hm, list_foldl_range_add_split, ih]
    have hcon : (List.range M).foldl (fun acc r => acc +
        (List.range (P + 1)).foldl (fun acc2 q => acc2 + g (q * M + r)) 0) 0 =
        (List.range M).foldl (fun acc r => acc +
          ((List.range P).foldl (fun acc2 q => acc2 + g (q * M + r)) 0 + g (P * M + r))) 0 := by
      apply list_foldl_range_congr M
      intro r _
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
    rw [hcon, list_foldl_range_add]

private theorem list_foldl_range_rev_all (M : Nat) (h : Nat → Int) :
    (List.range M).foldl (fun acc (j : Nat) => acc + h j) 0 =
      (List.range M).foldl (fun acc (j : Nat) => acc + h (M - 1 - j)) 0 := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [list_foldl_range_zero_add, ih, list_foldl_range_shift (f := fun j => h (M + 1 - 1 - j))]
    have h0 : M + 1 - 1 - 0 = M := by omega
    rw [h0, Int.add_comm]
    congr 1
    apply list_foldl_range_congr M
    intro j _
    have hj : M + 1 - 1 - (j + 1) = M - 1 - j := by omega
    rw [hj]

private theorem list_foldl_range_rev_nonzero (N : Nat) (f : Nat → Int) (hf0 : f 0 = 0) :
    (List.range N).foldl (fun acc j => acc + f j) 0 =
      (List.range N).foldl (fun acc j => acc + if j = 0 then 0 else f (N - j)) 0 := by
  cases N with
  | zero => rfl
  | succ N' =>
    rw [list_foldl_range_shift, hf0, Int.zero_add,
      list_foldl_range_shift (f := fun j => if j = 0 then 0 else f (N' + 1 - j))]
    simp only [↓reduceIte, Int.zero_add]
    rw [list_foldl_range_rev_all N' (fun j => f (j + 1))]
    apply list_foldl_range_congr N'
    intro j hj
    have h1 : N' - 1 - j + 1 = N' - j := by omega
    have h2 : N' + 1 - (j + 1) = N' - j := by omega
    have hne : j + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, h1, h2]

private theorem sum_pow3_oddCountTZ_shifted : ∀ (m : Nat) (x a : Int), a % 2 = 1 →
    (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc + (3 : Int) ^ oddCountTZ m (x + a * (r : Int))) 0 =
      (4 : Int) ^ m
  | 0, _, _, _ => by rfl
  | m + 1, x, a, ha => by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, list_foldl_range_two_step]
    have hsplit : (List.range (2 ^ m)).foldl
        (fun acc (q : Nat) => acc + ((3 : Int) ^ oddCountTZ (m + 1) (x + a * ((2 * q : Nat) : Int)) +
          (3 : Int) ^ oddCountTZ (m + 1) (x + a * ((2 * q + 1 : Nat) : Int)))) 0 =
        (List.range (2 ^ m)).foldl
          (fun acc (q : Nat) => acc + (3 : Int) ^ oddCountTZ (m + 1) (x + a * ((2 * q : Nat) : Int))) 0 +
        (List.range (2 ^ m)).foldl
          (fun acc (q : Nat) => acc + (3 : Int) ^ oddCountTZ (m + 1) (x + a * ((2 * q + 1 : Nat) : Int))) 0 := by
      rw [list_foldl_range_add]
    rw [hsplit]
    by_cases hx : x % 2 = 0
    · have h0 : ∀ q : Nat,
          (3 : Int) ^ oddCountTZ (m + 1) (x + a * ((2 * q : Nat) : Int)) =
            (3 : Int) ^ oddCountTZ m (x / 2 + a * (q : Int)) := by
        intro q
        have h2q : ((2 * q : Nat) : Int) = 2 * (q : Int) := by omega
        have hpar : (x + a * ((2 * q : Nat) : Int)) % 2 = 0 := by
          rw [h2q]
          have h2 : a * (2 * (q : Int)) = 2 * (a * (q : Int)) := by ac_rfl
          rw [h2]; omega
        have htz : TZ (x + a * ((2 * q : Nat) : Int)) = x / 2 + a * (q : Int) := by
          unfold TZ
          simp only [hpar, ↓reduceIte]
          have harg : x + a * ((2 * q : Nat) : Int) = x + (a * (q : Int)) * 2 := by
            rw [h2q]; ac_rfl
          rw [harg, Int.add_mul_ediv_right _ _ (by decide)]
        have hoc : oddCountTZ (m + 1) (x + a * ((2 * q : Nat) : Int)) =
            (if (x + a * ((2 * q : Nat) : Int)) % 2 = 0 then 0 else 1) +
              oddCountTZ m (TZ (x + a * ((2 * q : Nat) : Int))) := rfl
        rw [hoc, hpar, htz]
        simp
      have h1 : ∀ q : Nat,
          (3 : Int) ^ oddCountTZ (m + 1) (x + a * ((2 * q + 1 : Nat) : Int)) =
            3 * (3 : Int) ^ oddCountTZ m ((3 * (x + a) + 1) / 2 + (3 * a) * (q : Int)) := by
        intro q
        have h2q1 : ((2 * q + 1 : Nat) : Int) = 2 * (q : Int) + 1 := by omega
        have hpar : ¬((x + a * ((2 * q + 1 : Nat) : Int)) % 2 = 0) := by
          rw [h2q1, Int.mul_add, Int.mul_one]
          have h2 : a * (2 * (q : Int)) = 2 * (a * (q : Int)) := by ac_rfl
          omega
        have htz : TZ (x + a * ((2 * q + 1 : Nat) : Int)) =
            (3 * (x + a) + 1) / 2 + (3 * a) * (q : Int) := by
          unfold TZ
          simp only [hpar, ↓reduceIte]
          have ha2 : 3 * (a * (2 * (q : Int))) = ((3 * a) * (q : Int)) * 2 := by ac_rfl
          have harg : 3 * (x + a * ((2 * q + 1 : Nat) : Int)) + 1 =
              (3 * (x + a) + 1) + ((3 * a) * (q : Int)) * 2 := by
            rw [h2q1, Int.mul_add a, Int.mul_one, Int.mul_add 3, Int.mul_add 3, ha2]
            omega
          rw [harg, Int.add_mul_ediv_right _ _ (by decide)]
        have hoc : oddCountTZ (m + 1) (x + a * ((2 * q + 1 : Nat) : Int)) =
            (if (x + a * ((2 * q + 1 : Nat) : Int)) % 2 = 0 then 0 else 1) +
              oddCountTZ m (TZ (x + a * ((2 * q + 1 : Nat) : Int))) := rfl
        rw [hoc]
        simp only [hpar, ↓reduceIte, htz]
        have he : 1 + oddCountTZ m ((3 * (x + a) + 1) / 2 + 3 * a * (q : Int)) =
            oddCountTZ m ((3 * (x + a) + 1) / 2 + 3 * a * (q : Int)) + 1 := by omega
        rw [he, Int.pow_succ]; ac_rfl
      rw [list_foldl_range_congr (2 ^ m) _ _ (fun q _ => h0 q),
        list_foldl_range_congr (2 ^ m) _ _ (fun q _ => h1 q),
        list_foldl_range_smul,
        sum_pow3_oddCountTZ_shifted m (x / 2) a ha,
        sum_pow3_oddCountTZ_shifted m ((3 * (x + a) + 1) / 2) (3 * a) (by omega),
        Int.pow_succ (4 : Int) m]
      omega
    · have h0 : ∀ q : Nat,
          (3 : Int) ^ oddCountTZ (m + 1) (x + a * ((2 * q : Nat) : Int)) =
            3 * (3 : Int) ^ oddCountTZ m ((3 * x + 1) / 2 + (3 * a) * (q : Int)) := by
        intro q
        have h2q : ((2 * q : Nat) : Int) = 2 * (q : Int) := by omega
        have hpar : ¬((x + a * ((2 * q : Nat) : Int)) % 2 = 0) := by
          rw [h2q]
          have h2 : a * (2 * (q : Int)) = 2 * (a * (q : Int)) := by ac_rfl
          rw [h2]; omega
        have htz : TZ (x + a * ((2 * q : Nat) : Int)) = (3 * x + 1) / 2 + (3 * a) * (q : Int) := by
          unfold TZ
          simp only [hpar, ↓reduceIte]
          have ha2 : 3 * (a * (2 * (q : Int))) = ((3 * a) * (q : Int)) * 2 := by ac_rfl
          have harg : 3 * (x + a * ((2 * q : Nat) : Int)) + 1 =
              (3 * x + 1) + ((3 * a) * (q : Int)) * 2 := by
            rw [h2q, Int.mul_add 3, ha2]; omega
          rw [harg, Int.add_mul_ediv_right _ _ (by decide)]
        have hoc : oddCountTZ (m + 1) (x + a * ((2 * q : Nat) : Int)) =
            (if (x + a * ((2 * q : Nat) : Int)) % 2 = 0 then 0 else 1) +
              oddCountTZ m (TZ (x + a * ((2 * q : Nat) : Int))) := rfl
        rw [hoc]
        simp only [hpar, ↓reduceIte, htz]
        have he : 1 + oddCountTZ m ((3 * x + 1) / 2 + 3 * a * (q : Int)) =
            oddCountTZ m ((3 * x + 1) / 2 + 3 * a * (q : Int)) + 1 := by omega
        rw [he, Int.pow_succ]; ac_rfl
      have h1 : ∀ q : Nat,
          (3 : Int) ^ oddCountTZ (m + 1) (x + a * ((2 * q + 1 : Nat) : Int)) =
            (3 : Int) ^ oddCountTZ m ((x + a) / 2 + a * (q : Int)) := by
        intro q
        have h2q1 : ((2 * q + 1 : Nat) : Int) = 2 * (q : Int) + 1 := by omega
        have hpar : (x + a * ((2 * q + 1 : Nat) : Int)) % 2 = 0 := by
          rw [h2q1, Int.mul_add, Int.mul_one]
          have h2 : a * (2 * (q : Int)) = 2 * (a * (q : Int)) := by ac_rfl
          omega
        have htz : TZ (x + a * ((2 * q + 1 : Nat) : Int)) = (x + a) / 2 + a * (q : Int) := by
          unfold TZ
          simp only [hpar, ↓reduceIte]
          have harg : x + a * ((2 * q + 1 : Nat) : Int) = (x + a) + (a * (q : Int)) * 2 := by
            rw [h2q1, Int.mul_add a, Int.mul_one]; ac_rfl
          rw [harg, Int.add_mul_ediv_right _ _ (by decide)]
        have hoc : oddCountTZ (m + 1) (x + a * ((2 * q + 1 : Nat) : Int)) =
            (if (x + a * ((2 * q + 1 : Nat) : Int)) % 2 = 0 then 0 else 1) +
              oddCountTZ m (TZ (x + a * ((2 * q + 1 : Nat) : Int))) := rfl
        rw [hoc]
        simp only [hpar, ↓reduceIte, htz]
        simp
      rw [list_foldl_range_congr (2 ^ m) _ _ (fun q _ => h0 q),
        list_foldl_range_congr (2 ^ m) _ _ (fun q _ => h1 q),
        list_foldl_range_smul,
        sum_pow3_oddCountTZ_shifted m ((3 * x + 1) / 2) (3 * a) (by omega),
        sum_pow3_oddCountTZ_shifted m ((x + a) / 2) a ha,
        Int.pow_succ (4 : Int) m]
      omega

private theorem sum_pow3_oddCountTZ_pow2 (m : Nat) :
    (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc + (3 : Int) ^ oddCountTZ m (r : Int)) 0 = (4 : Int) ^ m := by
  have h := sum_pow3_oddCountTZ_shifted m 0 1 (by decide)
  rw [← h]
  apply list_foldl_range_congr (2 ^ m)
  intro r _
  simp

private theorem iterTZ_zero_eq (m : Nat) : iterTZ m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h0 : TZ 0 = 0 := rfl
    rw [iterTZ, h0, ih]

private theorem iterTZMinus_zero_eq (m : Nat) : iterTZMinus m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h0 : TZMinus 0 = 0 := rfl
    rw [iterTZMinus, h0, ih]

private theorem oddCountTZ_zero (m : Nat) : oddCountTZ m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h0 : TZ 0 = 0 := rfl
    simp [oddCountTZ, h0, ih]

private theorem iterTZMinus_sub_pow2 (m k j : Nat) (hmk : m ≤ k) :
    iterTZMinus m ((2 ^ k : Nat) - (j : Int)) =
      -iterTZ m j + (2 : Int) ^ (k - m) * (3 : Int) ^ oddCountTZ m j := by
  have hk : k = (k - m) + m := by omega
  have h2k : ((2 ^ k : Nat) : Int) = (2 : Int) ^ (k - m) * (2 : Int) ^ m := by
    rw [s17_int_ofNat_pow 2 k]
    conv => lhs; rw [hk]
    exact s17_int_pow_add 2 (k - m) m
  have harg : ((2 ^ k : Nat) : Int) - (j : Int) =
      -(j : Int) + (2 : Int) ^ (k - m) * (2 : Int) ^ m := by omega
  have hneg := iterTZ_neg_intertwine m (-j)
  rw [Int.neg_neg] at hneg
  have hneg2 : iterTZMinus m (-j) = -iterTZ m j := by omega
  rw [harg, (iterTZMinus_shift_period m (-j) ((2 : Int) ^ (k - m))).1,
    ← oddCountTZ_neg_intertwine m (-j), Int.neg_neg, hneg2]

private theorem sum_iterTZMinus_add_iterTZ_exact (m k : Nat) (_hm : 1 ≤ m) (hmk : m ≤ k) :
    (2 : Int) ^ m * (List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc + (iterTZ m j + iterTZMinus m j)) 0 =
      (2 : Int) ^ (2 * k + m) - (2 : Int) ^ k := by
  rw [list_foldl_range_add]
  have hrev := list_foldl_range_rev_nonzero (2 ^ k) (fun j => iterTZMinus m j) (iterTZMinus_zero_eq m)
  rw [hrev, ← list_foldl_range_add]
  dsimp only
  have hstep : (List.range (2 ^ k)).foldl
      (fun acc (j : Nat) => acc + (iterTZ m j + if j = 0 then 0 else iterTZMinus m ((2 ^ k - j : Nat) : Int))) 0 =
      ((2 : Int) ^ (k - m) *
        ((List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc + (3 : Int) ^ oddCountTZ m j) 0 - 1)) := by
    have hcon : (List.range (2 ^ k)).foldl
        (fun acc (j : Nat) => acc + (iterTZ m j + if j = 0 then 0 else iterTZMinus m ((2 ^ k - j : Nat) : Int))) 0 =
        (List.range (2 ^ k)).foldl
          (fun acc (j : Nat) => acc + (2 : Int) ^ (k - m) *
            (if j = 0 then 0 else (3 : Int) ^ oddCountTZ m j)) 0 := by
      apply list_foldl_range_congr (2 ^ k)
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; simp [iterTZ_zero_eq m]
      · simp only [hj0, ↓reduceIte]
        have hsub : ((2 ^ k - j : Nat) : Int) = ((2 ^ k : Nat) : Int) - (j : Int) := by omega
        rw [hsub, iterTZMinus_sub_pow2 m k j hmk]
        omega
    rw [hcon, list_foldl_range_smul]
    congr 1
    have hsplit_one : (List.range (2 ^ k)).foldl
        (fun acc (j : Nat) => acc + (if j = 0 then (0 : Int) else (3 : Int) ^ oddCountTZ m j)) 0 =
        (List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc + (3 : Int) ^ oddCountTZ m j) 0 - 1 := by
      have h2pos : 1 ≤ 2 ^ k := s17_pow2_pos k
      have hk1 : 2 ^ k = (2 ^ k - 1) + 1 := by omega
      rw [hk1, list_foldl_range_shift, list_foldl_range_shift]
      simp [oddCountTZ_zero m]
      omega
    exact hsplit_one
  have hsum3 : (List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc + (3 : Int) ^ oddCountTZ m j) 0 =
      (2 : Int) ^ (k + m) := by
    have hmul : 2 ^ k = 2 ^ (k - m) * 2 ^ m := by
      rw [← Nat.pow_add]
      have : k - m + m = k := by omega
      rw [this]
    rw [hmul, list_foldl_range_mul_split (2 ^ (k - m)) (2 ^ m)]
    have hcon : (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc +
        (List.range (2 ^ (k - m))).foldl (fun acc2 (q : Nat) => acc2 +
          (3 : Int) ^ oddCountTZ m ((q * 2 ^ m + r : Nat) : Int)) 0) 0 =
        (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc +
          (2 : Int) ^ (k - m) * (3 : Int) ^ oddCountTZ m r) 0 := by
      apply list_foldl_range_congr (2 ^ m)
      intro r _
      have hc : (List.range (2 ^ (k - m))).foldl
          (fun acc2 (q : Nat) => acc2 + (3 : Int) ^ oddCountTZ m ((q * 2 ^ m + r : Nat) : Int)) 0 =
          (List.range (2 ^ (k - m))).foldl (fun acc2 (_ : Nat) => acc2 + (3 : Int) ^ oddCountTZ m r) 0 := by
        apply list_foldl_range_congr (2 ^ (k - m))
        intro q _
        have harg : ((q * 2 ^ m + r : Nat) : Int) = (r : Int) + (q : Int) * (2 : Int) ^ m := by
          have h2m : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := s17_int_ofNat_pow 2 m
          rw [Int.ofNat_add, Int.ofNat_mul, h2m]
          omega
        rw [harg, (iterTZ_shift_period m r q).2]
      have h2km : ((2 ^ (k - m) : Nat) : Int) = (2 : Int) ^ (k - m) := s17_int_ofNat_pow 2 (k - m)
      rw [hc, list_foldl_range_const, h2km]
    rw [hcon, list_foldl_range_smul, sum_pow3_oddCountTZ_pow2 m]
    have h4 : ∀ t : Nat, (4 : Int) ^ t = (2 : Int) ^ (2 * t) := by
      intro t
      induction t with
      | zero => rfl
      | succ t iht =>
        have he : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
        rw [he, Int.pow_succ (4 : Int) t, Int.pow_succ (2 : Int) (2 * t + 1),
          Int.pow_succ (2 : Int) (2 * t), iht]
        omega
    have hex : k - m + 2 * m = k + m := by omega
    conv => lhs; rw [h4 m, ← s17_int_pow_add, hex]
  rw [hstep, hsum3]
  rw [Int.mul_sub, Int.mul_sub, Int.mul_one]
  have hp1 : (2 : Int) ^ m * ((2 : Int) ^ (k - m) * (2 : Int) ^ (k + m)) = (2 : Int) ^ (2 * k + m) := by
    have hex : m + (k - m + (k + m)) = 2 * k + m := by omega
    conv => lhs; rw [← s17_int_pow_add, ← s17_int_pow_add, hex]
  have hp2 : (2 : Int) ^ m * (2 : Int) ^ (k - m) = (2 : Int) ^ k := by
    have hex : m + (k - m) = k := by omega
    conv => lhs; rw [← s17_int_pow_add, hex]
  rw [hp1, hp2]

/-- Folded `2^m`-term polynomial for `r = 2` moment discrepancy:
    `∑_{j < 2^k} ((T_-^m j)^2 - (T_+^m j)^2) = 2^{2(k - m)} * volkSquareFactor m`. -/
def volkSquareFactor (m : Nat) : Int :=
  (List.range (2 ^ m)).foldl (fun acc (r : Nat) =>
    let A : Int := (3 : Int) ^ oddCountTZ m r
    let B : Int := iterTZ m r
    acc + (A * A - 2 * A * B)) 0 - 1

private theorem sum_iterTZ_sq_diff_eq_folded (m k : Nat) (_hm : 1 ≤ m) (hmk : m ≤ k) :
    (List.range (2 ^ k)).foldl
        (fun acc (j : Nat) => acc + ((iterTZMinus m j) ^ 2 - (iterTZ m j) ^ 2)) 0 =
      (2 : Int) ^ (2 * (k - m)) * volkSquareFactor m := by
  have hk_pow : (2 : Int) ^ (2 * (k - m)) = (2 : Int) ^ (k - m) * (2 : Int) ^ (k - m) := by
    have : 2 * (k - m) = (k - m) + (k - m) := by omega
    rw [this, s17_int_pow_add]
  rw [list_foldl_range_sub]
  have hrev := list_foldl_range_rev_nonzero (2 ^ k) (fun j => (iterTZMinus m j) ^ 2) (by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, iterTZMinus_zero_eq m]; decide)
  rw [hrev, ← list_foldl_range_sub]
  dsimp only
  have hcon1 : (List.range (2 ^ k)).foldl
      (fun acc (j : Nat) => acc + ((if j = 0 then 0 else (iterTZMinus m ((2 ^ k - j : Nat) : Int)) ^ 2) - (iterTZ m j) ^ 2)) 0 =
      (List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc +
        (-2 * (2 : Int) ^ (k - m) * ((3 : Int) ^ oddCountTZ m j * iterTZ m j) +
          (2 : Int) ^ (2 * (k - m)) *
            (if j = 0 then 0 else (3 : Int) ^ (2 * oddCountTZ m j)))) 0 := by
    apply list_foldl_range_congr (2 ^ k)
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; simp [iterTZ_zero_eq m]
    · simp only [hj0, ↓reduceIte]
      have hsub : ((2 ^ k - j : Nat) : Int) = ((2 ^ k : Nat) : Int) - (j : Int) := by omega
      rw [hsub, iterTZMinus_sub_pow2 m k j hmk]
      have hp2 : ∀ z : Int, z ^ 2 = z * z := fun z => by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [hp2, hp2]
      rw [hk_pow]
      have h3sq : (3 : Int) ^ (2 * oddCountTZ m j) =
          (3 : Int) ^ oddCountTZ m j * (3 : Int) ^ oddCountTZ m j := by
        have he2 : 2 * oddCountTZ m j = oddCountTZ m j + oddCountTZ m j := by omega
        rw [he2, s17_int_pow_add]
      rw [h3sq]
      generalize (iterTZ m j) = b
      generalize ((2 : Int) ^ (k - m)) = p
      generalize ((3 : Int) ^ oddCountTZ m j) = a
      rw [Int.add_mul (-b) (p * a), Int.mul_add (-b), Int.mul_add (p * a)]
      have hh : (-b) * (-b) = b * b := Int.neg_mul_neg b b
      have hh2 : (-b) * (p * a) = -(p * (a * b)) := by rw [Int.neg_mul]; congr 1; ac_rfl
      have hh3 : (p * a) * (-b) = -(p * (a * b)) := by rw [Int.mul_neg]; congr 1; ac_rfl
      have hh4 : (p * a) * (p * a) = (p * p) * (a * a) := by ac_rfl
      have hh5 : -2 * p * (a * b) = -(p * (a * b)) + -(p * (a * b)) := by
        have hn2 : (-2 : Int) = -(1 : Int) + -(1 : Int) := rfl
        have hpa : -(p * (a * b)) = (-(1 : Int)) * p * (a * b) := by
          rw [Int.neg_mul, Int.one_mul, Int.neg_mul]
        rw [hn2, Int.add_mul, Int.add_mul, ← hpa]
      rw [hh, hh2, hh3, hh4, hh5]
      omega
  rw [hcon1, list_foldl_range_add, list_foldl_range_smul, list_foldl_range_smul]
  have hmul : 2 ^ k = 2 ^ (k - m) * 2 ^ m := by
    rw [← Nat.pow_add]
    have : k - m + m = k := by omega
    rw [this]
  have hAB2 : 2 * (List.range (2 ^ k)).foldl
      (fun acc (j : Nat) => acc + (3 : Int) ^ oddCountTZ m j * iterTZ m j) 0 =
      2 * (2 : Int) ^ (k - m) * (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc +
        ((3 : Int) ^ oddCountTZ m r * iterTZ m r)) 0 +
      ((2 : Int) ^ (k - m) * ((2 : Int) ^ (k - m) - 1)) *
        (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc +
          (3 : Int) ^ (2 * oddCountTZ m r)) 0 := by
    rw [hmul, list_foldl_range_mul_split (2 ^ (k - m)) (2 ^ m), ← list_foldl_range_smul]
    have hinner : ∀ r,
        2 * (List.range (2 ^ (k - m))).foldl (fun acc2 (q : Nat) => acc2 +
          (3 : Int) ^ oddCountTZ m ((q * 2 ^ m + r : Nat) : Int) * iterTZ m ((q * 2 ^ m + r : Nat) : Int)) 0 =
        2 * (2 : Int) ^ (k - m) * ((3 : Int) ^ oddCountTZ m r * iterTZ m r) +
        ((2 : Int) ^ (k - m) * ((2 : Int) ^ (k - m) - 1)) * (3 : Int) ^ (2 * oddCountTZ m r) := by
      intro r
      have hcon : (List.range (2 ^ (k - m))).foldl (fun acc2 (q : Nat) => acc2 +
          (3 : Int) ^ oddCountTZ m ((q * 2 ^ m + r : Nat) : Int) * iterTZ m ((q * 2 ^ m + r : Nat) : Int)) 0 =
          (List.range (2 ^ (k - m))).foldl (fun acc2 (q : Nat) => acc2 +
            ((3 : Int) ^ oddCountTZ m r * iterTZ m r +
              (3 : Int) ^ (2 * oddCountTZ m r) * (q : Int))) 0 := by
        apply list_foldl_range_congr (2 ^ (k - m))
        intro q _
        have harg : ((q * 2 ^ m + r : Nat) : Int) = (r : Int) + (q : Int) * (2 : Int) ^ m := by
          have h2m : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := by
            have h := s17_int_ofNat_pow 2 m
            have h2c : ((2 : Nat) : Int) = (2 : Int) := rfl
            rw [h2c] at h; exact h
          rw [Int.ofNat_add, Int.ofNat_mul, h2m]; omega
        have hsh := iterTZ_shift_period m r q
        rw [harg, hsh.1, hsh.2, Int.mul_add]
        have h3sq : (3 : Int) ^ (2 * oddCountTZ m r) =
            (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r := by
          have he2 : 2 * oddCountTZ m r = oddCountTZ m r + oddCountTZ m r := by omega
          rw [he2, s17_int_pow_add]
        rw [h3sq]; ac_rfl
      have h2km : ((2 ^ (k - m) : Nat) : Int) = (2 : Int) ^ (k - m) := by
        have h := s17_int_ofNat_pow 2 (k - m)
        have h2c : ((2 : Nat) : Int) = (2 : Int) := rfl
        rw [h2c] at h; exact h
      rw [hcon, list_foldl_range_add, list_foldl_range_const, h2km,
        list_foldl_range_smul, Int.mul_add]
      have h2S := two_mul_sum_range (2 ^ (k - m))
      rw [h2km] at h2S
      generalize (List.range (2 ^ (k - m))).foldl (fun acc2 (q : Nat) => acc2 + (q : Int)) 0 = SQ at h2S ⊢
      generalize (3 : Int) ^ (2 * oddCountTZ m r) = AA
      have h1 : 2 * (AA * SQ) = (2 * SQ) * AA := by ac_rfl
      rw [h1, h2S]
      ac_rfl
    rw [list_foldl_range_congr (2 ^ m) _ _ (fun r _ => hinner r), list_foldl_range_add,
      list_foldl_range_smul, list_foldl_range_smul]
  have hA2 : (List.range (2 ^ k)).foldl
      (fun acc (j : Nat) => acc + (if j = 0 then (0 : Int) else (3 : Int) ^ (2 * oddCountTZ m j))) 0 =
      (2 : Int) ^ (k - m) * (List.range (2 ^ m)).foldl
        (fun acc (r : Nat) => acc + (3 : Int) ^ (2 * oddCountTZ m r)) 0 - 1 := by
    have h2pos : 1 ≤ 2 ^ k := s17_pow2_pos k
    have hk1 : 2 ^ k = (2 ^ k - 1) + 1 := by omega
    have hdrop0 : (List.range (2 ^ k)).foldl
        (fun acc (j : Nat) => acc + (if j = 0 then (0 : Int) else (3 : Int) ^ (2 * oddCountTZ m j))) 0 =
        (List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc + (3 : Int) ^ (2 * oddCountTZ m j)) 0 - 1 := by
      rw [hk1, list_foldl_range_shift, list_foldl_range_shift]
      simp [oddCountTZ_zero m]
      omega
    rw [hdrop0, hmul, list_foldl_range_mul_split (2 ^ (k - m)) (2 ^ m)]
    congr 1
    have hcon : (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc +
        (List.range (2 ^ (k - m))).foldl (fun acc2 (q : Nat) => acc2 +
          (3 : Int) ^ (2 * oddCountTZ m ((q * 2 ^ m + r : Nat) : Int))) 0) 0 =
        (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc +
          (2 : Int) ^ (k - m) * (3 : Int) ^ (2 * oddCountTZ m r)) 0 := by
      apply list_foldl_range_congr (2 ^ m)
      intro r _
      have hc : (List.range (2 ^ (k - m))).foldl
          (fun acc2 (q : Nat) => acc2 + (3 : Int) ^ (2 * oddCountTZ m ((q * 2 ^ m + r : Nat) : Int))) 0 =
          (List.range (2 ^ (k - m))).foldl
            (fun acc2 (_ : Nat) => acc2 + (3 : Int) ^ (2 * oddCountTZ m r)) 0 := by
        apply list_foldl_range_congr (2 ^ (k - m))
        intro q _
        have harg : ((q * 2 ^ m + r : Nat) : Int) = (r : Int) + (q : Int) * (2 : Int) ^ m := by
          have h2m : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := s17_int_ofNat_pow 2 m
          rw [Int.ofNat_add, Int.ofNat_mul, h2m]; omega
        rw [harg, (iterTZ_shift_period m r q).2]
      have h2km : ((2 ^ (k - m) : Nat) : Int) = (2 : Int) ^ (k - m) := s17_int_ofNat_pow 2 (k - m)
      rw [hc, list_foldl_range_const, h2km]
    rw [hcon, list_foldl_range_smul]
  have hneg2 : -2 * (2 : Int) ^ (k - m) *
      (List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc + (3 : Int) ^ oddCountTZ m j * iterTZ m j) 0 =
      -((2 : Int) ^ (k - m) * (2 * (List.range (2 ^ k)).foldl
        (fun acc (j : Nat) => acc + (3 : Int) ^ oddCountTZ m j * iterTZ m j) 0)) := by
    generalize (List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc + (3 : Int) ^ oddCountTZ m j * iterTZ m j) 0 = S
    generalize (2 : Int) ^ (k - m) = P
    have h2 : (-2 : Int) * P * S = -((2 : Int) * P * S) := by
      have hn : (-2 : Int) = -(2 : Int) := rfl
      rw [hn, Int.neg_mul, Int.neg_mul]
    rw [h2]
    congr 1
    ac_rfl
  rw [hneg2, hAB2, hA2]
  unfold volkSquareFactor
  have hfold_sq : (List.range (2 ^ m)).foldl
      (fun acc (r : Nat) => acc + ((3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r -
        2 * (3 : Int) ^ oddCountTZ m r * iterTZ m r)) 0 =
      (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc + (3 : Int) ^ (2 * oddCountTZ m r)) 0 -
      2 * (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc + (3 : Int) ^ oddCountTZ m r * iterTZ m r) 0 := by
    rw [list_foldl_range_sub]
    congr 1
    · apply list_foldl_range_congr (2 ^ m)
      intro r _
      have he2 : 2 * oddCountTZ m r = oddCountTZ m r + oddCountTZ m r := by omega
      rw [he2, s17_int_pow_add]
    · rw [← list_foldl_range_smul]
      apply list_foldl_range_congr (2 ^ m)
      intro r _
      ac_rfl
  rw [hfold_sq, hk_pow]
  generalize (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc + (3 : Int) ^ (2 * oddCountTZ m r)) 0 = SA2
  generalize (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc + (3 : Int) ^ oddCountTZ m r * iterTZ m r) 0 = SAB
  generalize (2 : Int) ^ (k - m) = P
  have hP1 : P * (2 * P * SAB) = P * P * (2 * SAB) := by ac_rfl
  have hP2 : P * (P * (P - 1) * SA2) = P * P * (P * SA2) - P * P * SA2 := by
    rw [Int.mul_sub P P 1, Int.mul_one, Int.sub_mul (P * P) P SA2, Int.mul_sub P]
    have ha : P * (P * P * SA2) = P * P * (P * SA2) := by ac_rfl
    have hb : P * (P * SA2) = P * P * SA2 := by ac_rfl
    rw [ha, hb]
  rw [Int.mul_add P, hP1, hP2, Int.mul_sub (P * P) (SA2 - 2 * SAB) 1, Int.mul_one,
    Int.mul_sub (P * P) SA2 (2 * SAB), Int.mul_sub (P * P) (P * SA2) 1, Int.mul_one]
  omega

private theorem volkSquareFactor_odd (m : Nat) (hm : 1 ≤ m) :
    volkSquareFactor m % 2 = 1 := by
  unfold volkSquareFactor
  dsimp only
  have heven_pow : 2 ^ m % 2 = 0 := by
    have he : m = (m - 1) + 1 := by omega
    rw [he, Nat.pow_succ]; omega
  have hpow3_odd : ∀ t : Nat, ((3 : Int) ^ t) % 2 = 1 := by
    intro t; induction t with | zero => rfl | succ t iht => rw [Int.pow_succ]; omega
  have hsum_mod : ∀ K : Nat,
      (List.range K).foldl (fun acc (r : Nat) => acc +
        ((3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r -
          2 * (3 : Int) ^ oddCountTZ m r * iterTZ m r)) 0 % 2 = (K : Int) % 2 := by
    intro K
    induction K with
    | zero => rfl
    | succ K ih =>
      rw [list_foldl_range_zero_add]
      have ho := hpow3_odd (oddCountTZ m K)
      have hsq : ((3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K) % 2 = 1 := by
        have hm := Int.mul_emod ((3 : Int) ^ oddCountTZ m K) ((3 : Int) ^ oddCountTZ m K) 2
        rw [ho] at hm
        exact hm
      have h2x : (2 * (3 : Int) ^ oddCountTZ m K * iterTZ m K) % 2 = 0 := by
        have h : 2 * (3 : Int) ^ oddCountTZ m K * iterTZ m K =
            2 * ((3 : Int) ^ oddCountTZ m K * iterTZ m K) := by ac_rfl
        rw [h]; omega
      omega
  have hkm := hsum_mod (2 ^ m)
  have hkm_int : ((2 ^ m : Nat) : Int) % 2 = 0 := by
    have he : m = (m - 1) + 1 := by omega
    have hpowm : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv => lhs; rw [he, Nat.pow_succ]
      exact Nat.mul_comm _ 2
    rw [hpowm, Int.ofNat_mul]
    have h2c : ((2 : Nat) : Int) = 2 := rfl
    rw [h2c]; omega
  omega

/-- Folded `2^m`-term polynomial for `r = 3` moment discrepancy:
    `2 * ∑_{j < 2^k} ((T_-^m j)^3 + (T_+^m j)^3) = P^2 * volkCubeFactor m P - 2 * P^3`
    where `P = 2^(k - m)` and `volkCubeFactor m P` is always EVEN for `m ≥ 1`. -/
def volkCubeFactor (m : Nat) (P : Int) : Int :=
  (List.range (2 ^ m)).foldl (fun acc (r : Nat) =>
    let A : Int := (3 : Int) ^ oddCountTZ m r
    let B : Int := iterTZ m r
    acc + (6 * A * B * B - 6 * A * A * B + (P * P + 1) * A * A * A)) 0

private theorem volkCubeFactor_even (m : Nat) (hm : 1 ≤ m) (P : Int) :
    volkCubeFactor m P % 2 = 0 := by
  unfold volkCubeFactor
  dsimp only
  have heven_pow : 2 ^ m % 2 = 0 := by
    have he : m = (m - 1) + 1 := by omega
    rw [he, Nat.pow_succ]; omega
  by_cases hP : P % 2 = 0
  · have hpow3_odd : ∀ t : Nat, ((3 : Int) ^ t) % 2 = 1 := by
      intro t; induction t with | zero => rfl | succ t iht => rw [Int.pow_succ]; omega
    have hsum_mod : ∀ K : Nat,
        (List.range K).foldl (fun acc (r : Nat) => acc +
          (6 * (3 : Int) ^ oddCountTZ m r * iterTZ m r * iterTZ m r -
            6 * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r * iterTZ m r +
            (P * P + 1) * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r)) 0 % 2 =
          (K : Int) % 2 := by
      intro K
      induction K with
      | zero => rfl
      | succ K ih =>
        rw [list_foldl_range_zero_add]
        have ho := hpow3_odd (oddCountTZ m K)
        have hP2 : (P * P) % 2 = 0 := by
          have := Int.mul_emod P P 2
          rw [hP] at this
          exact this
        have hP2p : (P * P + 1) % 2 = 1 := by omega
        have ha3 : ((3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K) % 2 = 1 := by
          have hm1 := Int.mul_emod ((3 : Int) ^ oddCountTZ m K) ((3 : Int) ^ oddCountTZ m K) 2
          rw [ho] at hm1
          have hm2 := Int.mul_emod ((3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K) ((3 : Int) ^ oddCountTZ m K) 2
          rw [hm1, ho] at hm2
          exact hm2
        have hp1a3 : ((P * P + 1) * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K) % 2 = 1 := by
          have heq : (P * P + 1) * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K =
              (P * P + 1) * ((3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K) := by ac_rfl
          rw [heq]
          have hm3 := Int.mul_emod (P * P + 1)
            ((3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K) 2
          rw [ha3, hP2p] at hm3
          exact hm3
        have h6a : (6 * (3 : Int) ^ oddCountTZ m K * iterTZ m K * iterTZ m K) % 2 = 0 := by
          have h23 : (6 : Int) = 2 * 3 := rfl
          have heq : (2 * 3 : Int) * (3 : Int) ^ oddCountTZ m K * iterTZ m K * iterTZ m K =
              2 * (3 * (3 : Int) ^ oddCountTZ m K * iterTZ m K * iterTZ m K) := by ac_rfl
          rw [h23, heq]; omega
        have h6b : (6 * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K * iterTZ m K) % 2 = 0 := by
          have h23 : (6 : Int) = 2 * 3 := rfl
          have heq : (2 * 3 : Int) * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K * iterTZ m K =
              2 * (3 * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K * iterTZ m K) := by ac_rfl
          rw [h23, heq]; omega
        omega
    have hkm := hsum_mod (2 ^ m)
    have hkm_int : ((2 ^ m : Nat) : Int) % 2 = 0 := by
      have he : m = (m - 1) + 1 := by omega
      have hpowm : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv => lhs; rw [he, Nat.pow_succ]
        exact Nat.mul_comm _ 2
      rw [hpowm, Int.ofNat_mul]
      have h2c : ((2 : Nat) : Int) = 2 := rfl
      rw [h2c]; omega
    omega
  · have hP1 : P % 2 = 1 := by omega
    have hsum_even : ∀ K : Nat,
        (List.range K).foldl (fun acc (r : Nat) => acc +
          (6 * (3 : Int) ^ oddCountTZ m r * iterTZ m r * iterTZ m r -
            6 * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r * iterTZ m r +
            (P * P + 1) * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r)) 0 % 2 = 0 := by
      intro K
      induction K with
      | zero => rfl
      | succ K ih =>
        rw [list_foldl_range_zero_add]
        have hP2 : (P * P + 1) % 2 = 0 := by
          have hm0 := Int.mul_emod P P 2
          rw [hP1] at hm0
          omega
        have hm3 : ((P * P + 1) * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K) % 2 = 0 := by
          have h1 := Int.mul_emod (P * P + 1) ((3 : Int) ^ oddCountTZ m K) 2
          rw [hP2] at h1
          have h1' : ((P * P + 1) * (3 : Int) ^ oddCountTZ m K) % 2 = 0 := by omega
          have h2 := Int.mul_emod ((P * P + 1) * (3 : Int) ^ oddCountTZ m K) ((3 : Int) ^ oddCountTZ m K) 2
          rw [h1'] at h2
          have h2' : ((P * P + 1) * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K) % 2 = 0 := by omega
          have h3 := Int.mul_emod ((P * P + 1) * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K) ((3 : Int) ^ oddCountTZ m K) 2
          rw [h2'] at h3
          omega
        have h6a : (6 * (3 : Int) ^ oddCountTZ m K * iterTZ m K * iterTZ m K) % 2 = 0 := by
          have h23 : (6 : Int) = 2 * 3 := rfl
          have heq : (2 * 3 : Int) * (3 : Int) ^ oddCountTZ m K * iterTZ m K * iterTZ m K =
              2 * (3 * (3 : Int) ^ oddCountTZ m K * iterTZ m K * iterTZ m K) := by ac_rfl
          rw [h23, heq]; omega
        have h6b : (6 * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K * iterTZ m K) % 2 = 0 := by
          have h23 : (6 : Int) = 2 * 3 := rfl
          have heq : (2 * 3 : Int) * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K * iterTZ m K =
              2 * (3 * (3 : Int) ^ oddCountTZ m K * (3 : Int) ^ oddCountTZ m K * iterTZ m K) := by ac_rfl
          rw [h23, heq]; omega
        omega
    exact hsum_even (2 ^ m)

private theorem sum_iterTZ_cube_diff_eq_folded (m k : Nat) (_hm : 1 ≤ m) (hmk : m ≤ k) :
    2 * (List.range (2 ^ k)).foldl
        (fun acc (j : Nat) => acc + ((iterTZMinus m j) ^ 3 + (iterTZ m j) ^ 3)) 0 =
      (2 : Int) ^ (2 * (k - m)) * volkCubeFactor m ((2 : Int) ^ (k - m)) -
        2 * (2 : Int) ^ (3 * (k - m)) := by
  have hk2 : (2 : Int) ^ (2 * (k - m)) = (2 : Int) ^ (k - m) * (2 : Int) ^ (k - m) := by
    have : 2 * (k - m) = (k - m) + (k - m) := by omega
    rw [this, s17_int_pow_add]
  have hk3 : (2 : Int) ^ (3 * (k - m)) =
      (2 : Int) ^ (k - m) * (2 : Int) ^ (k - m) * (2 : Int) ^ (k - m) := by
    have : 3 * (k - m) = (k - m) + (k - m) + (k - m) := by omega
    rw [this, s17_int_pow_add, s17_int_pow_add]
  rw [list_foldl_range_add]
  have hrev := list_foldl_range_rev_nonzero (2 ^ k) (fun j => (iterTZMinus m j) ^ 3) (by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, iterTZMinus_zero_eq m]; decide)
  rw [hrev, ← list_foldl_range_add]
  dsimp only
  have hcub : ∀ z : Int, z ^ 3 = z * z * z := fun z => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hcon1 : (List.range (2 ^ k)).foldl
      (fun acc (j : Nat) => acc + ((if j = 0 then 0 else (iterTZMinus m ((2 ^ k - j : Nat) : Int)) ^ 3) + (iterTZ m j) ^ 3)) 0 =
      (List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc +
        (3 * (2 : Int) ^ (k - m) * (3 : Int) ^ oddCountTZ m j * iterTZ m j * iterTZ m j -
          3 * (2 : Int) ^ (2 * (k - m)) * (3 : Int) ^ (2 * oddCountTZ m j) * iterTZ m j)) 0 +
      (2 : Int) ^ (3 * (k - m)) *
        ((List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc + (3 : Int) ^ (3 * oddCountTZ m j)) 0 - 1) := by
    have h2pos : 1 ≤ 2 ^ k := s17_pow2_pos k
    have hk1 : 2 ^ k = (2 ^ k - 1) + 1 := by omega
    have hdrop0 : (List.range (2 ^ k)).foldl
        (fun acc (j : Nat) => acc + (if j = 0 then (0 : Int) else (3 : Int) ^ (3 * oddCountTZ m j))) 0 =
        (List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc + (3 : Int) ^ (3 * oddCountTZ m j)) 0 - 1 := by
      rw [hk1, list_foldl_range_shift, list_foldl_range_shift]
      simp [oddCountTZ_zero m]
      omega
    rw [← hdrop0, ← list_foldl_range_smul, ← list_foldl_range_add]
    apply list_foldl_range_congr (2 ^ k)
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; simp [iterTZ_zero_eq m]
    · simp only [hj0, ↓reduceIte]
      have hsub : ((2 ^ k - j : Nat) : Int) = ((2 ^ k : Nat) : Int) - (j : Int) := by omega
      rw [hsub, iterTZMinus_sub_pow2 m k j hmk, hcub, hcub]
      have h32 : (3 : Int) ^ (2 * oddCountTZ m j) =
          (3 : Int) ^ oddCountTZ m j * (3 : Int) ^ oddCountTZ m j := by
        have he2 : 2 * oddCountTZ m j = oddCountTZ m j + oddCountTZ m j := by omega
        rw [he2, s17_int_pow_add]
      have h33 : (3 : Int) ^ (3 * oddCountTZ m j) =
          (3 : Int) ^ oddCountTZ m j * (3 : Int) ^ oddCountTZ m j * (3 : Int) ^ oddCountTZ m j := by
        have he3 : 3 * oddCountTZ m j = oddCountTZ m j + oddCountTZ m j + oddCountTZ m j := by omega
        rw [he3, s17_int_pow_add, s17_int_pow_add]
      rw [hk2, hk3, h32, h33]
      generalize iterTZ m j = b
      generalize (2 : Int) ^ (k - m) = p
      generalize (3 : Int) ^ oddCountTZ m j = a
      have hsq : (-b + p * a) * (-b + p * a) = b * b - 2 * p * a * b + p * p * (a * a) := by
        rw [Int.add_mul (-b) (p * a), Int.mul_add (-b), Int.mul_add (p * a)]
        have q1 : (-b) * (-b) = b * b := Int.neg_mul_neg b b
        have q2 : (-b) * (p * a) = -(p * (a * b)) := by rw [Int.neg_mul]; congr 1; ac_rfl
        have q3 : (p * a) * (-b) = -(p * (a * b)) := by rw [Int.mul_neg]; congr 1; ac_rfl
        have q4 : (p * a) * (p * a) = p * p * (a * a) := by ac_rfl
        have q5 : 2 * p * a * b = (p * (a * b)) + (p * (a * b)) := by
          have h2 : (2 : Int) = 1 + 1 := rfl
          have h1 : 1 * p * a * b = p * (a * b) := by rw [Int.one_mul]; ac_rfl
          rw [h2, Int.add_mul, Int.add_mul, Int.add_mul, h1]
        rw [q1, q2, q3, q4, q5]
        omega
      rw [hsq, Int.mul_add (b * b - 2 * p * a * b + p * p * (a * a)) (-b) (p * a),
        Int.add_mul (b * b - 2 * p * a * b) (p * p * (a * a)) (-b),
        Int.sub_mul (b * b) (2 * p * a * b) (-b),
        Int.add_mul (b * b - 2 * p * a * b) (p * p * (a * a)) (p * a),
        Int.sub_mul (b * b) (2 * p * a * b) (p * a)]
      have t1 : (b * b) * (-b) = -(b * b * b) := Int.mul_neg (b * b) b
      have t2 : (2 * p * a * b) * (-b) = -(2 * (p * a * b * b)) := by
        rw [Int.mul_neg]; congr 1; ac_rfl
      have t3 : (p * p * (a * a)) * (-b) = -(p * p * (a * a) * b) := by rw [Int.mul_neg]
      have t4 : (b * b) * (p * a) = p * a * b * b := by ac_rfl
      have t5 : (2 * p * a * b) * (p * a) = 2 * (p * p * (a * a) * b) := by ac_rfl
      have t6 : (p * p * (a * a)) * (p * a) = p * p * p * (a * a * a) := by ac_rfl
      have h2t2 : 2 * (p * a * b * b) = p * a * b * b + p * a * b * b := by
        have h2 : (2 : Int) = 1 + 1 := rfl
        rw [h2, Int.add_mul, Int.one_mul]
      have h3t2 : 3 * p * a * b * b = p * a * b * b + p * a * b * b + p * a * b * b := by
        have h3 : (3 : Int) = 1 + 1 + 1 := rfl
        have h1 : 1 * p * a * b * b = p * a * b * b := by rw [Int.one_mul]
        rw [h3, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
          Int.add_mul, Int.add_mul, Int.add_mul, h1]
      have h2t5 : 2 * (p * p * (a * a) * b) = p * p * (a * a) * b + p * p * (a * a) * b := by
        have h2 : (2 : Int) = 1 + 1 := rfl
        rw [h2, Int.add_mul, Int.one_mul]
      have h3t5 : 3 * (p * p) * (a * a) * b = p * p * (a * a) * b + p * p * (a * a) * b + p * p * (a * a) * b := by
        have h3 : (3 : Int) = 1 + 1 + 1 := rfl
        have h1 : 1 * (p * p) * (a * a) * b = p * p * (a * a) * b := by rw [Int.one_mul]
        rw [h3, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, h1]
      rw [t1, t2, t3, t4, t5, t6, h2t2, h3t2, h2t5, h3t5]
      omega
  rw [hcon1, Int.mul_add]
  have hmul : 2 ^ k = 2 ^ (k - m) * 2 ^ m := by
    rw [← Nat.pow_add]
    have : k - m + m = k := by omega
    rw [this]
  have hA3 : (List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc + (3 : Int) ^ (3 * oddCountTZ m j)) 0 =
      (2 : Int) ^ (k - m) * (List.range (2 ^ m)).foldl
        (fun acc (r : Nat) => acc + (3 : Int) ^ (3 * oddCountTZ m r)) 0 := by
    rw [hmul, list_foldl_range_mul_split (2 ^ (k - m)) (2 ^ m)]
    have hcon : (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc +
        (List.range (2 ^ (k - m))).foldl (fun acc2 (q : Nat) => acc2 +
          (3 : Int) ^ (3 * oddCountTZ m ((q * 2 ^ m + r : Nat) : Int))) 0) 0 =
        (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc +
          (2 : Int) ^ (k - m) * (3 : Int) ^ (3 * oddCountTZ m r)) 0 := by
      apply list_foldl_range_congr (2 ^ m)
      intro r _
      have hc : (List.range (2 ^ (k - m))).foldl
          (fun acc2 (q : Nat) => acc2 + (3 : Int) ^ (3 * oddCountTZ m ((q * 2 ^ m + r : Nat) : Int))) 0 =
          (List.range (2 ^ (k - m))).foldl
            (fun acc2 (_ : Nat) => acc2 + (3 : Int) ^ (3 * oddCountTZ m r)) 0 := by
        apply list_foldl_range_congr (2 ^ (k - m))
        intro q _
        have harg : ((q * 2 ^ m + r : Nat) : Int) = (r : Int) + (q : Int) * (2 : Int) ^ m := by
          have h2m : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := s17_int_ofNat_pow 2 m
          rw [Int.ofNat_add, Int.ofNat_mul, h2m]; omega
        rw [harg, (iterTZ_shift_period m r q).2]
      have h2km : ((2 ^ (k - m) : Nat) : Int) = (2 : Int) ^ (k - m) := s17_int_ofNat_pow 2 (k - m)
      rw [hc, list_foldl_range_const, h2km]
    rw [hcon, list_foldl_range_smul]
  have hAB : 2 * (List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc +
      (3 * (2 : Int) ^ (k - m) * (3 : Int) ^ oddCountTZ m j * iterTZ m j * iterTZ m j -
        3 * (2 : Int) ^ (2 * (k - m)) * (3 : Int) ^ (2 * oddCountTZ m j) * iterTZ m j)) 0 =
      (2 : Int) ^ (2 * (k - m)) * (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc +
        (6 * (3 : Int) ^ oddCountTZ m r * iterTZ m r * iterTZ m r -
          6 * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r * iterTZ m r -
          ((2 : Int) ^ (k - m) * (2 : Int) ^ (k - m) - 1) *
            ((3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r))) 0 := by
    rw [hmul, list_foldl_range_mul_split (2 ^ (k - m)) (2 ^ m), ← list_foldl_range_smul]
    rw [← list_foldl_range_smul]
    apply list_foldl_range_congr (2 ^ m)
    intro r _
    have hcon : (List.range (2 ^ (k - m))).foldl (fun acc2 (q : Nat) => acc2 +
        (3 * (2 : Int) ^ (k - m) * (3 : Int) ^ oddCountTZ m ((q * 2 ^ m + r : Nat) : Int) *
            iterTZ m ((q * 2 ^ m + r : Nat) : Int) * iterTZ m ((q * 2 ^ m + r : Nat) : Int) -
          3 * (2 : Int) ^ (2 * (k - m)) * (3 : Int) ^ (2 * oddCountTZ m ((q * 2 ^ m + r : Nat) : Int)) *
            iterTZ m ((q * 2 ^ m + r : Nat) : Int))) 0 =
        (List.range (2 ^ (k - m))).foldl (fun acc2 (q : Nat) => acc2 +
          ((3 * (2 : Int) ^ (k - m) * (3 : Int) ^ oddCountTZ m r * (iterTZ m r * iterTZ m r) -
              3 * (2 : Int) ^ (2 * (k - m)) * ((3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r) * iterTZ m r) +
            (6 * (2 : Int) ^ (k - m) * ((3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r) * iterTZ m r -
              3 * (2 : Int) ^ (2 * (k - m)) * ((3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r)) * (q : Int) +
            (3 * (2 : Int) ^ (k - m) * ((3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r)) * ((q : Int) * (q : Int)))) 0 := by
      apply list_foldl_range_congr (2 ^ (k - m))
      intro q _
      have harg : ((q * 2 ^ m + r : Nat) : Int) = (r : Int) + (q : Int) * (2 : Int) ^ m := by
        have h2m : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := s17_int_ofNat_pow 2 m
        rw [Int.ofNat_add, Int.ofNat_mul, h2m]; omega
      have hsh := iterTZ_shift_period m r q
      have h32 : (3 : Int) ^ (2 * oddCountTZ m r) =
          (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r := by
        have he2 : 2 * oddCountTZ m r = oddCountTZ m r + oddCountTZ m r := by omega
        rw [he2, s17_int_pow_add]
      rw [harg, hsh.1, hsh.2, h32, hk2]
      generalize (2 : Int) ^ (k - m) = p
      generalize (3 : Int) ^ oddCountTZ m r = a
      generalize iterTZ m r = b
      generalize (q : Int) = qx
      have hba : (b + qx * a) * (b + qx * a) = b * b + 2 * qx * a * b + qx * qx * (a * a) := by
        rw [Int.add_mul b (qx * a), Int.mul_add b, Int.mul_add (qx * a)]
        have g1 : qx * a * b = qx * (a * b) := by ac_rfl
        have g2 : b * (qx * a) = qx * (a * b) := by ac_rfl
        have g3 : (qx * a) * (qx * a) = qx * qx * (a * a) := by ac_rfl
        have g4 : 2 * qx * a * b = qx * (a * b) + qx * (a * b) := by
          have h2 : (2 : Int) = 1 + 1 := rfl
          have h1 : 1 * qx * a * b = qx * (a * b) := by rw [Int.one_mul]; ac_rfl
          rw [h2, Int.add_mul, Int.add_mul, Int.add_mul, h1]
        rw [g1, g2, g3, g4]; omega
      rw [Int.mul_assoc (3 * p * a) (b + qx * a) (b + qx * a), hba,
        Int.mul_add (3 * p * a), Int.mul_add (3 * p * a),
        Int.mul_add (3 * (p * p) * (a * a)) b (qx * a)]
      have e2 : 3 * p * a * (2 * qx * a * b) = 6 * p * (a * a) * b * qx := by ac_rfl
      have e3 : 3 * p * a * (qx * qx * (a * a)) = 3 * p * (a * a * a) * (qx * qx) := by ac_rfl
      have e4 : 3 * (p * p) * (a * a) * (qx * a) = 3 * (p * p) * (a * a * a) * qx := by ac_rfl
      have e5 : (6 * p * (a * a) * b - 3 * (p * p) * (a * a * a)) * qx =
          6 * p * (a * a) * b * qx - 3 * (p * p) * (a * a * a) * qx := by rw [Int.sub_mul]
      rw [e2, e3, e4, e5]
      omega
    have h2km : ((2 ^ (k - m) : Nat) : Int) = (2 : Int) ^ (k - m) := s17_int_ofNat_pow 2 (k - m)
    rw [hcon, list_foldl_range_add, list_foldl_range_add, list_foldl_range_const,
      list_foldl_range_smul, list_foldl_range_smul, h2km, hk2, Int.mul_add, Int.mul_add]
    have h2S1 := two_mul_sum_range (2 ^ (k - m))
    have h6S2 := six_mul_sum_sq_range (2 ^ (k - m))
    rw [h2km] at h2S1 h6S2
    generalize (List.range (2 ^ (k - m))).foldl (fun acc2 (q : Nat) => acc2 + (q : Int)) 0 = S1 at h2S1 ⊢
    generalize (List.range (2 ^ (k - m))).foldl (fun acc2 (q : Nat) => acc2 + (q : Int) * (q : Int)) 0 = S2 at h6S2 ⊢
    generalize (2 : Int) ^ (k - m) = p at h2S1 h6S2 ⊢
    generalize (3 : Int) ^ oddCountTZ m r = a
    generalize iterTZ m r = b
    have m0 : 2 * (p * (3 * p * a * (b * b) - 3 * (p * p) * (a * a) * b)) =
        p * p * (6 * a * b * b - 6 * p * a * a * b) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have u1 : 2 * (p * (3 * p * a * (b * b))) = p * p * (6 * a * b * b) := by ac_rfl
      have u2 : 2 * (p * (3 * (p * p) * (a * a) * b)) = p * p * (6 * p * a * a * b) := by ac_rfl
      rw [u1, u2]
    have m1 : 2 * ((6 * p * (a * a) * b - 3 * (p * p) * (a * a * a)) * S1) =
        (6 * p * (a * a) * b - 3 * (p * p) * (a * a * a)) * (2 * S1) := by ac_rfl
    have m2 : 2 * (3 * p * (a * a * a) * S2) = p * (a * a * a) * (6 * S2) := by ac_rfl
    rw [m0, m1, m2, h2S1, h6S2]
    have m1' : (6 * p * (a * a) * b - 3 * (p * p) * (a * a * a)) * (p * (p - 1)) =
        p * p * (6 * (p - 1) * a * a * b - 3 * p * (p - 1) * (a * a * a)) := by
      rw [Int.sub_mul (6 * p * (a * a) * b) (3 * (p * p) * (a * a * a)) (p * (p - 1)),
        Int.mul_sub (p * p)]
      have u1 : 6 * p * (a * a) * b * (p * (p - 1)) = p * p * (6 * (p - 1) * a * a * b) := by ac_rfl
      have u2 : 3 * (p * p) * (a * a * a) * (p * (p - 1)) = p * p * (3 * p * (p - 1) * (a * a * a)) := by ac_rfl
      rw [u1, u2]
    have m2' : p * (a * a * a) * ((p - 1) * p * (2 * p - 1)) =
        p * p * ((p - 1) * (2 * p - 1) * (a * a * a)) := by ac_rfl
    rw [m1', m2', ← Int.mul_add (p * p), ← Int.mul_add (p * p)]
    congr 1
    have eq_ab : 6 * (p - 1) * a * a * b - 6 * p * a * a * b = - (6 * a * a * b) := by
      have h1 : 6 * (p - 1) * a * a * b = 6 * p * a * a * b - 6 * a * a * b := by
        rw [Int.mul_sub 6 p 1, Int.mul_one, Int.sub_mul (6 * p) 6 a,
          Int.sub_mul (6 * p * a) (6 * a) a, Int.sub_mul (6 * p * a * a) (6 * a * a) b]
      rw [h1]
      omega
    have eq_a3 : (p - 1) * (2 * p - 1) * (a * a * a) - 3 * p * (p - 1) * (a * a * a) =
        -(p * p - 1) * (a * a * a) := by
      have ha : (p - 1) * (2 * p - 1) - 3 * p * (p - 1) = -(p * p - 1) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one,
          Int.mul_sub (3 * p) p 1, Int.mul_one]
        have f1 : p * (2 * p) = 2 * (p * p) := by ac_rfl
        have f2 : 3 * p * p = 3 * (p * p) := by ac_rfl
        rw [f1, f2]; omega
      rw [← Int.sub_mul, ha]
    calc (6 * a * b * b - 6 * p * a * a * b) +
          (6 * (p - 1) * a * a * b - 3 * p * (p - 1) * (a * a * a)) +
          (p - 1) * (2 * p - 1) * (a * a * a)
        = 6 * a * b * b + (6 * (p - 1) * a * a * b - 6 * p * a * a * b) +
            ((p - 1) * (2 * p - 1) * (a * a * a) - 3 * p * (p - 1) * (a * a * a)) := by omega
      _ = 6 * a * b * b + -(6 * a * a * b) + -(p * p - 1) * (a * a * a) := by rw [eq_ab, eq_a3]
      _ = 6 * a * b * b - 6 * a * a * b - (p * p - 1) * (a * a * a) := by
          rw [Int.neg_mul]; omega
  rw [hAB, hA3]
  unfold volkCubeFactor
  have hcomb : (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc +
      (6 * (3 : Int) ^ oddCountTZ m r * iterTZ m r * iterTZ m r -
        6 * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r * iterTZ m r +
        ((2 : Int) ^ (k - m) * (2 : Int) ^ (k - m) + 1) *
          (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r)) 0 =
      (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc +
        (6 * (3 : Int) ^ oddCountTZ m r * iterTZ m r * iterTZ m r -
          6 * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r * iterTZ m r -
          ((2 : Int) ^ (k - m) * (2 : Int) ^ (k - m) - 1) *
            ((3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r))) 0 +
      2 * (2 : Int) ^ (k - m) * (2 : Int) ^ (k - m) *
        (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc + (3 : Int) ^ (3 * oddCountTZ m r)) 0 := by
    rw [← list_foldl_range_smul, ← list_foldl_range_add]
    apply list_foldl_range_congr (2 ^ m)
    intro r _
    have h33 : (3 : Int) ^ (3 * oddCountTZ m r) =
        (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r := by
      have he3 : 3 * oddCountTZ m r = oddCountTZ m r + oddCountTZ m r + oddCountTZ m r := by omega
      rw [he3, s17_int_pow_add, s17_int_pow_add]
    rw [h33]
    generalize (2 : Int) ^ (k - m) = p
    generalize (3 : Int) ^ oddCountTZ m r = a
    generalize iterTZ m r = b
    have h1 : (p * p + 1) * a * a * a = (p * p + 1) * (a * a * a) := by ac_rfl
    have h2 : 2 * p * p * (a * a * a) = p * p * (a * a * a) + p * p * (a * a * a) := by
      have h2d : (2 : Int) = 1 + 1 := rfl
      have h1d : 1 * p * p * (a * a * a) = p * p * (a * a * a) := by rw [Int.one_mul]
      rw [h2d, Int.add_mul, Int.add_mul, Int.add_mul, h1d]
    rw [h1, h2, Int.add_mul (p * p) 1, Int.one_mul, Int.sub_mul (p * p) 1, Int.one_mul]
    omega
  rw [hcomb, hk2, hk3]
  generalize (2 : Int) ^ (k - m) = p
  generalize (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc + (3 : Int) ^ (3 * oddCountTZ m r)) 0 = SA3
  generalize (List.range (2 ^ m)).foldl (fun acc (r : Nat) => acc +
    (6 * (3 : Int) ^ oddCountTZ m r * iterTZ m r * iterTZ m r -
      6 * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r * iterTZ m r -
      (p * p - 1) * ((3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r * (3 : Int) ^ oddCountTZ m r))) 0 = SC
  rw [Int.mul_add (p * p)]
  have h1 : 2 * (p * p * p * (p * SA3 - 1)) = p * p * (2 * p * p * SA3) - 2 * (p * p * p) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_one]
    have ha : 2 * (p * p * p * (p * SA3)) = p * p * (2 * p * p * SA3) := by ac_rfl
    have hb : 2 * (p * p * p) = 2 * (p * p * p) := rfl
    rw [ha, hb]
  rw [h1]
  omega

/-- Cleared-denominator `2`-adic Volkenborn check on `r = 3` at `(m, k)` using the
    exact folded `2^m`-term formula (`k ≥ m`). -/
def volkCubeDivCheck (m k : Nat) : Bool :=
  let P : Int := (2 : Int) ^ (k - m)
  let twoSum : Int := (2 : Int) ^ (2 * (k - m)) * volkCubeFactor m P - 2 * (2 : Int) ^ (3 * (k - m))
  twoSum % (2 : Int) ^ (k + 7) == 0

/-- **Track I (`No-Go #20`) Volkenborn Closed Forms, `No-Go #1` Reflection Law, and Repaired `k ≥ 2m + 6` Moments (`45I` §2 & `45RT_AUDIT_HIJ` Repair)**:
    (1) Exact `I_k(Ψ_+)` closed form `2 * volkPsiPlusNumSum k = 6^k - 8^k` and telescoping
        `2 * volkPsiPlusNumSum (k + 1) - 12 * volkPsiPlusNumSum k = -2 * 8^k`;
    (2) Exact `I_k(T_+^1) = 2^{k-1}` (`∑_{j < 2^k} iterTZ 1 j = 2^{2k-1}`) and `I_k(T_5) = 3 * 2^{k-2}` (`k ≥ 1`);
    (3) Exact `No-Go #1` reflection identity `2^m * ∑_{j < 2^k} (iterTZ m j + iterTZMinus m j) = 2^{2k+m} - 2^k`
        for ALL `m ≥ 1, k ≥ m` (giving `I(T_+^m) + I(T_-^m) = -2^{-m}`);
    (4) **REPAIRED** higher-moment truncation `k ≥ 2*m + 6` (replacing the falsified `k = m + 8`):
        for ALL `m ≥ 1` and ALL `k ≥ 2*m + 6`, `2^{k+6}` divides BOTH the `r = 2` moment discrepancy
        `∑_{j < 2^k} ((T_-^m j)^2 - (T_+^m j)^2)` AND the `r = 3` moment discrepancy
        `∑_{j < 2^k} ((T_-^m j)^3 + (T_+^m j)^3)`, plus explicit folded `r = 3` verification at `m = 1..4` (`k = 2m+6`);
    (5) Explicit falsification of the pre-repair `k = m + 8` bound at `(m = 3, k = 11)` and `(m = 4, k = 12)`
        for BOTH `r = 2` (`¬ 2^{k+6} ∣ s_2`) and `r = 3` (`¬ 2^{k+6} ∣ s_3`). -/
theorem nogo20_volkenborn_closed_forms_and_repaired_moments :
    (∀ k : Nat, 2 * volkPsiPlusNumSum k = (6 : Int) ^ k - (8 : Int) ^ k ∧
      2 * volkPsiPlusNumSum (k + 1) - 12 * volkPsiPlusNumSum k = -2 * (8 : Int) ^ k) ∧
    (∀ k : Nat, 1 ≤ k →
      (List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc + iterTZ 1 j) 0 = (2 : Int) ^ (2 * k - 1) ∧
      (List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc + (T5 j : Int)) 0 = 3 * (2 : Int) ^ (2 * k - 2)) ∧
    (∀ m k : Nat, 1 ≤ m → m ≤ k →
      (2 : Int) ^ m * (List.range (2 ^ k)).foldl (fun acc (j : Nat) => acc + (iterTZ m j + iterTZMinus m j)) 0 =
        (2 : Int) ^ (2 * k + m) - (2 : Int) ^ k) ∧
    (∀ m k : Nat, 1 ≤ m → 2 * m + 6 ≤ k →
      (2 : Int) ^ (k + 6) ∣ (List.range (2 ^ k)).foldl
        (fun acc (j : Nat) => acc + ((iterTZMinus m j) ^ 2 - (iterTZ m j) ^ 2)) 0 ∧
      (2 : Int) ^ (k + 6) ∣ (List.range (2 ^ k)).foldl
        (fun acc (j : Nat) => acc + ((iterTZMinus m j) ^ 3 + (iterTZ m j) ^ 3)) 0) ∧
    (volkCubeDivCheck 1 8 = true ∧ volkCubeDivCheck 2 10 = true ∧
      volkCubeDivCheck 3 12 = true ∧ volkCubeDivCheck 4 14 = true) ∧
    (¬ ((2 : Int) ^ (11 + 6) ∣ (List.range (2 ^ 11)).foldl
        (fun acc (j : Nat) => acc + ((iterTZMinus 3 j) ^ 2 - (iterTZ 3 j) ^ 2)) 0) ∧
      ¬ ((2 : Int) ^ (12 + 6) ∣ (List.range (2 ^ 12)).foldl
        (fun acc (j : Nat) => acc + ((iterTZMinus 4 j) ^ 2 - (iterTZ 4 j) ^ 2)) 0) ∧
      volkCubeDivCheck 3 11 = true ∧ volkCubeDivCheck 4 12 = false) := by
  refine ⟨?_, ?_, sum_iterTZMinus_add_iterTZ_exact, ?_, by decide, ?_⟩
  · intro k
    have hk := volkPsiPlusNumSum_closed k
    have hk1 := volkPsiPlusNumSum_closed (k + 1)
    refine ⟨hk, ?_⟩
    rw [Int.pow_succ (6 : Int) k, Int.pow_succ (8 : Int) k] at hk1
    omega
  · intro k hk
    have hk1 : k = (k - 1) + 1 := by omega
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv => lhs; rw [hk1, Nat.pow_succ]
      omega
    have h2 : 2 * k - 1 = (k - 1) + (k - 1) + 1 := by omega
    have h2' : 2 * k - 2 = (k - 1) + (k - 1) := by omega
    refine ⟨?_, ?_⟩
    · conv => lhs; arg 3; rw [hpow]
      rw [list_foldl_range_two_step]
      have hcon : (List.range (2 ^ (k - 1))).foldl
          (fun acc (q : Nat) => acc + (iterTZ 1 ((2 * q : Nat) : Int) + iterTZ 1 ((2 * q + 1 : Nat) : Int))) 0 =
          (List.range (2 ^ (k - 1))).foldl (fun acc (q : Nat) => acc + (4 * (q : Int) + 2)) 0 := by
        apply list_foldl_range_congr (2 ^ (k - 1))
        intro q _
        have he : iterTZ 1 ((2 * q : Nat) : Int) = (q : Int) := by
          have he1 : iterTZ 1 ((2 * q : Nat) : Int) = TZ ((2 * q : Nat) : Int) := rfl
          rw [he1]
          unfold TZ
          have hm : ((2 * q : Nat) : Int) % 2 = 0 := by omega
          simp only [hm, ↓reduceIte]
          omega
        have ho : iterTZ 1 ((2 * q + 1 : Nat) : Int) = 3 * (q : Int) + 2 := by
          have ho1 : iterTZ 1 ((2 * q + 1 : Nat) : Int) = TZ ((2 * q + 1 : Nat) : Int) := rfl
          rw [ho1]
          unfold TZ
          have hm : ¬(((2 * q + 1 : Nat) : Int) % 2 = 0) := by omega
          simp only [hm, ↓reduceIte]
          omega
        rw [he, ho]; omega
      rw [hcon, list_foldl_range_add, list_foldl_range_smul, list_foldl_range_const]
      have h2S := two_mul_sum_range (2 ^ (k - 1))
      rw [s17_int_ofNat_pow 2 (k - 1)] at h2S ⊢
      have hm4 : 4 * (List.range (2 ^ (k - 1))).foldl (fun acc (q : Nat) => acc + (q : Int)) 0 =
          2 * (2 * (List.range (2 ^ (k - 1))).foldl (fun acc (q : Nat) => acc + (q : Int)) 0) := by omega
      rw [hm4, h2S, h2, Int.pow_succ, s17_int_pow_add]
      generalize (2 : Int) ^ (k - 1) = p
      rw [Int.mul_sub p p 1, Int.mul_one]
      omega
    · conv => lhs; arg 3; rw [hpow]
      rw [list_foldl_range_two_step]
      have hcon : (List.range (2 ^ (k - 1))).foldl
          (fun acc (q : Nat) => acc + ((T5 (2 * q) : Int) + (T5 (2 * q + 1) : Int))) 0 =
          (List.range (2 ^ (k - 1))).foldl (fun acc (q : Nat) => acc + (6 * (q : Int) + 3)) 0 := by
        apply list_foldl_range_congr (2 ^ (k - 1))
        intro q _
        rw [s17_T5_even, s17_T5_odd]; omega
      rw [hcon, list_foldl_range_add, list_foldl_range_smul, list_foldl_range_const]
      have h2S := two_mul_sum_range (2 ^ (k - 1))
      rw [s17_int_ofNat_pow 2 (k - 1)] at h2S ⊢
      have hm6 : 6 * (List.range (2 ^ (k - 1))).foldl (fun acc (q : Nat) => acc + (q : Int)) 0 =
          3 * (2 * (List.range (2 ^ (k - 1))).foldl (fun acc (q : Nat) => acc + (q : Int)) 0) := by omega
      rw [hm6, h2S, h2', s17_int_pow_add]
      generalize (2 : Int) ^ (k - 1) = p
      rw [Int.mul_sub p p 1, Int.mul_one]
      omega
  · intro m k hm hmk
    have hle_exp : k + 6 ≤ 2 * (k - m) := by omega
    refine ⟨?_, ?_⟩
    · rw [sum_iterTZ_sq_diff_eq_folded m k hm (by omega)]
      exact twoPow_dvd_mono hle_exp ⟨volkSquareFactor m, rfl⟩
    · have hfold := sum_iterTZ_cube_diff_eq_folded m k hm (by omega)
      have heven := volkCubeFactor_even m hm ((2 : Int) ^ (k - m))
      have hq : volkCubeFactor m ((2 : Int) ^ (k - m)) =
          2 * (volkCubeFactor m ((2 : Int) ^ (k - m)) / 2) := by omega
      have hdiv2 : (List.range (2 ^ k)).foldl
          (fun acc (j : Nat) => acc + ((iterTZMinus m j) ^ 3 + (iterTZ m j) ^ 3)) 0 =
          (2 : Int) ^ (2 * (k - m)) *
            ((volkCubeFactor m ((2 : Int) ^ (k - m)) / 2) - (2 : Int) ^ (k - m)) := by
        have h3split : (2 : Int) ^ (3 * (k - m)) = (2 : Int) ^ (2 * (k - m)) * (2 : Int) ^ (k - m) := by
          have he3 : 3 * (k - m) = 2 * (k - m) + (k - m) := by omega
          rw [he3, s17_int_pow_add]
        rw [hq, h3split] at hfold
        have hl : (2 : Int) ^ (2 * (k - m)) * (2 * (volkCubeFactor m ((2 : Int) ^ (k - m)) / 2)) -
            2 * ((2 : Int) ^ (2 * (k - m)) * (2 : Int) ^ (k - m)) =
            2 * ((2 : Int) ^ (2 * (k - m)) *
              (volkCubeFactor m ((2 : Int) ^ (k - m)) / 2 - (2 : Int) ^ (k - m))) := by
          have a1 : (2 : Int) ^ (2 * (k - m)) * (2 * (volkCubeFactor m ((2 : Int) ^ (k - m)) / 2)) =
              2 * ((2 : Int) ^ (2 * (k - m)) * (volkCubeFactor m ((2 : Int) ^ (k - m)) / 2)) := by ac_rfl
          rw [a1, ← Int.mul_sub, ← Int.mul_sub]
        omega
      rw [hdiv2]
      exact twoPow_dvd_mono hle_exp ⟨_, rfl⟩
  · refine ⟨?_, ?_, by decide, by decide⟩
    · rw [sum_iterTZ_sq_diff_eq_folded 3 11 (by decide) (by decide)]
      have hodd := volkSquareFactor_odd 3 (by decide)
      rintro ⟨q, hq⟩
      have hpow : (2 : Int) ^ (11 + 6) = (2 : Int) ^ (2 * (11 - 3)) * 2 := by
        have h1 : 11 + 6 = 17 := rfl
        have h2 : 2 * (11 - 3) = 16 := rfl
        rw [h1, h2, Int.pow_succ]
      rw [hpow, Int.mul_assoc] at hq
      have hpos : (0 : Int) < (2 : Int) ^ (2 * (11 - 3)) := by decide
      have hcan := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hpos) hq
      omega
    · rw [sum_iterTZ_sq_diff_eq_folded 4 12 (by decide) (by decide)]
      have hodd := volkSquareFactor_odd 4 (by decide)
      rintro ⟨q, hq⟩
      have hpow : (2 : Int) ^ (12 + 6) = (2 : Int) ^ (2 * (12 - 4)) * 4 := by
        have h1 : 12 + 6 = 18 := rfl
        have h2 : 2 * (12 - 4) = 16 := rfl
        have h4 : (2 : Int) * 2 = 4 := rfl
        rw [h1, h2, Int.pow_succ, Int.pow_succ, Int.mul_assoc, h4]
      rw [hpow, Int.mul_assoc] at hq
      have hpos : (0 : Int) < (2 : Int) ^ (2 * (12 - 4)) := by decide
      have hcan := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hpos) hq
      omega

/-- Finite-horizon survival truncation `n ∈ E_K` iff `3^{S_j(n)} > 2^j` for all `1 ≤ j ≤ K`
    under `T_+ = TZ`. -/
def inEKPred (K n : Nat) : Bool :=
  let rec go (step : Nat) (cur : Int) (S : Nat) : Bool :=
    match step with
    | 0 => true
    | r + 1 =>
      let j := K - r
      let S' := S + (if cur % 2 = 0 then 0 else 1)
      let cur' := TZ cur
      if 3 ^ S' > 2 ^ j then go r cur' S' else false
  go K (n : Int) 0

def inEKPredNat (K n : Nat) : Bool :=
  let rec go (step cur S : Nat) : Bool :=
    match step with
    | 0 => true
    | r + 1 =>
      let j := K - r
      let S' := S + (cur % 2)
      let cur' := if cur % 2 = 0 then cur / 2 else (3 * cur + 1) / 2
      if 3 ^ S' > 2 ^ j then go r cur' S' else false
  go K n 0

private theorem inEKPred_eq_nat (K n : Nat) : inEKPred K n = inEKPredNat K n := by
  have hgo : ∀ (step cur S : Nat), inEKPred.go K step (cur : Int) S = inEKPredNat.go K step cur S := by
    intro step
    induction step with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro cur S
      unfold inEKPred.go inEKPredNat.go
      have htz : TZ (cur : Int) = ((if cur % 2 = 0 then cur / 2 else (3 * cur + 1) / 2 : Nat) : Int) := by
        unfold TZ
        have h2c : ((2 : Nat) : Int) = 2 := rfl
        have hdiv1 : (cur : Int) / 2 = ((cur / 2 : Nat) : Int) := by
          have h := (Int.ofNat_ediv cur 2).symm
          rw [h2c] at h; exact h
        have h3 : 3 * (cur : Int) + 1 = ((3 * cur + 1 : Nat) : Int) := by omega
        have hdiv2 : (3 * (cur : Int) + 1) / 2 = (((3 * cur + 1) / 2 : Nat) : Int) := by
          have h := (Int.ofNat_ediv (3 * cur + 1) 2).symm
          rw [h2c, ← h3] at h; exact h
        by_cases hp : cur % 2 = 0
        · have hpi : (cur : Int) % 2 = 0 := by omega
          simp only [hp, hpi, ↓reduceIte, hdiv1]
        · have hpi : ¬((cur : Int) % 2 = 0) := by omega
          simp only [hp, hpi, ↓reduceIte, hdiv2]
      have hS : S + (if (cur : Int) % 2 = 0 then 0 else 1) = S + cur % 2 := by
        have hmod : (cur : Int) % 2 = ((cur % 2 : Nat) : Int) := (Int.ofNat_emod cur 2).symm
        rw [hmod]
        by_cases hp : cur % 2 = 0
        · simp [hp]
        · have hm1 : cur % 2 = 1 := by omega
          simp [hm1]
      simp only [htz, hS]
      split
      · exact ih _ _
      · rfl
  exact hgo K n 0

def countEK (K : Nat) : Nat :=
  (List.range (2 ^ K)).foldl (fun acc j => acc + if inEKPred K j then 1 else 0) 0

def countEKGrid (K M1 M2 : Nat) : Nat :=
  (List.range M2).foldl (fun acc r => acc +
    (List.range M1).foldl (fun acc2 q => acc2 + if inEKPredNat K (q * M2 + r) then 1 else 0) 0) 0

private theorem countEK_eq_grid (K M1 M2 : Nat) (hpow : 2 ^ K = M1 * M2) :
    (countEK K : Int) = (countEKGrid K M1 M2 : Int) := by
  have htoInt1 : ∀ N (f : Nat → Nat),
      (((List.range N).foldl (fun (acc j : Nat) => acc + f j) (0 : Nat) : Nat) : Int) =
      (List.range N).foldl (fun acc (j : Nat) => acc + (f j : Int)) 0 := by
    intro N f
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Int.ofNat_add, ih]
  have htoInt2 :
      (countEKGrid K M1 M2 : Int) =
      (List.range M2).foldl (fun acc (r : Nat) => acc +
        (List.range M1).foldl (fun acc2 (q : Nat) => acc2 +
          (if inEKPred K (q * M2 + r) then (1 : Int) else 0)) 0) 0 := by
    unfold countEKGrid
    rw [htoInt1 M2]
    apply list_foldl_range_congr M2
    intro r _
    rw [htoInt1 M1]
    apply list_foldl_range_congr M1
    intro q _
    rw [inEKPred_eq_nat]
    split <;> rfl
  unfold countEK
  rw [hpow, htoInt1 (M1 * M2), list_foldl_range_mul_split M1 M2, htoInt2]
  apply list_foldl_range_congr M2
  intro r _
  apply list_foldl_range_congr M1
  intro q _
  split <;> rfl

/-- **Track I (`No-Go #20`) Finite-Indicator Mahler & Volkenborn Non-Decay (`45I` §3)**:
    (1) `v_2(a_{103}(1_{101 mod 128})) = 0` via `a_{103}(1_{101 mod 128}) = C(103, 101) = 5253` (odd);
    (2) Finite upward-tree `U_{101}(103)` indicator has minimum support `103` (`a_{103} = 1`, `v_2 = 0`);
    (3) Finite-horizon clopen survival sets `E_6, E_8` satisfy `|E_6|/64 = 8/64 = 1/8` (`8^{100} > 2^{23*6}`)
        and `|E_8|/256 = 19/256` (`19^{100} > 2^{23*8}`), degrading back to `No-Go #15` density lower bounds. -/
theorem nogo20_finite_indicator_non_decay :
    (s17Choose 103 101 = 5253 ∧ 5253 % 2 = 1) ∧
    (∀ f : Nat → Int, (∀ j, j ≤ 103 → f j = (if j % 128 = 101 then 1 else 0)) →
      (List.range 104).foldl (fun acc (j : Nat) => acc + (-1 : Int) ^ (103 - j) * (s17Choose 103 j : Int) * f j) 0 = 5253) ∧
    (countEK 6 = 8 ∧ 8 * 8 = 64 ∧ countEK 6 ^ 100 > 2 ^ (23 * 6)) ∧
    (countEK 8 = 19 ∧ countEK 8 ^ 100 > 2 ^ (23 * 8)) := by
  have hc103 : s17Choose 103 101 = 5253 := by
    rw [s17Choose_symm 103 101 (by decide)]
    decide
  refine ⟨⟨hc103, by decide⟩, ?_, ?_, ?_⟩
  · intro f hf
    have hsingle := list_foldl_range_single 104 101 (by decide)
      (fun j => (-1 : Int) ^ (103 - j) * (s17Choose 103 j : Int) * f j)
      (fun j hj hjne => by
        have hfj := hf j (by omega)
        have hmod : ¬(j % 128 = 101) := by omega
        simp [hfj, hmod])
    rw [hsingle]
    dsimp only
    rw [hf 101 (by decide), hc103]
    decide
  · have hg6 : countEK 6 = 8 := by
      have h := countEK_eq_grid 6 8 8 (by decide)
      have hv : countEKGrid 6 8 8 = 8 := by decide
      omega
    rw [hg6]
    decide
  · have hg8 : countEK 8 = 19 := by
      have h := countEK_eq_grid 8 16 16 (by decide)
      have hv : countEKGrid 8 16 16 = 19 := by decide
      omega
    rw [hg8]
    decide

/-! ## Section 4: `No-Go #21` (`45J` — Multi-Round Minimax, `81/256` Cascade, Dyadic Bracket & `3n-1` Mirror) -/

private def dyadicStepLo (b : Bool) (st : Nat × Nat) : Nat × Nat :=
  let m := st.1
  let s := st.2
  let m1 := (m * m) / 2 ^ 80
  let s1 := 2 * s
  let k1 := if m1 < 2 ^ 81 then 0 else if m1 < 2 ^ 82 then 1 else if m1 < 2 ^ 83 then 2 else 3
  let m2 := m1 / 2 ^ k1
  let s2 := s1 + k1
  if !b then (m2, s2)
  else
    let m3a := 3 * m2
    let k2 := if m3a < 2 ^ 81 then 0 else if m3a < 2 ^ 82 then 1 else 2
    (m3a / 2 ^ k2, s2 + k2)

private def dyadicStepHi (b : Bool) (st : Nat × Nat) : Nat × Nat :=
  let m := st.1
  let s := st.2
  let m1 := (m * m) / 2 ^ 80 + 1
  let s1 := 2 * s
  let k1 := if m1 < 2 ^ 81 then 0 else if m1 < 2 ^ 82 then 1 else if m1 < 2 ^ 83 then 2 else 3
  let m2 := m1 / 2 ^ k1 + 1
  let s2 := s1 + k1
  if !b then (m2, s2)
  else
    let m3a := 3 * m2
    let k2 := if m3a < 2 ^ 81 then 0 else if m3a < 2 ^ 82 then 1 else 2
    (m3a / 2 ^ k2 + 1, s2 + k2)

private def evalDyadicBits (bs : List Bool) : Nat :=
  bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

private theorem s17_nat_le_of_mul_right {a b c : Nat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b + 1 ≤ a := by omega
    have hmul := Nat.mul_le_mul_right c hlt
    have : b * c + c ≤ a * c := by
      calc b * c + c = (b + 1) * c := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ a * c := hmul
    omega

private theorem dyadicStepLo_spec (b : Bool) (st : Nat × Nat) (e : Nat)
    (hle : st.1 * 2 ^ st.2 ≤ 3 ^ e * 2 ^ 80) :
    (dyadicStepLo b st).1 * 2 ^ (dyadicStepLo b st).2 ≤
      3 ^ (2 * e + if b then 1 else 0) * 2 ^ 80 := by
  unfold dyadicStepLo
  have hsq : (st.1 * 2 ^ st.2) * (st.1 * 2 ^ st.2) ≤ (3 ^ e * 2 ^ 80) * (3 ^ e * 2 ^ 80) :=
    Nat.mul_le_mul hle hle
  have hl_re : (st.1 * 2 ^ st.2) * (st.1 * 2 ^ st.2) = (st.1 * st.1) * 2 ^ (2 * st.2) := by
    have h2s : 2 * st.2 = st.2 + st.2 := by omega
    rw [h2s, Nat.pow_add]; ac_rfl
  have hr_re : (3 ^ e * 2 ^ 80) * (3 ^ e * 2 ^ 80) = (3 ^ (2 * e) * 2 ^ 80) * 2 ^ 80 := by
    have h2n : 2 * e = e + e := by omega
    rw [h2n, Nat.pow_add]; ac_rfl
  rw [hl_re, hr_re] at hsq
  have hm1 : ((st.1 * st.1) / 2 ^ 80) * 2 ^ 80 ≤ st.1 * st.1 :=
    Nat.div_mul_le_self (st.1 * st.1) (2 ^ 80)
  have hstep1 : (((st.1 * st.1) / 2 ^ 80) * 2 ^ (2 * st.2)) * 2 ^ 80 ≤ (3 ^ (2 * e) * 2 ^ 80) * 2 ^ 80 := by
    calc (((st.1 * st.1) / 2 ^ 80) * 2 ^ (2 * st.2)) * 2 ^ 80
        = (((st.1 * st.1) / 2 ^ 80) * 2 ^ 80) * 2 ^ (2 * st.2) := by ac_rfl
      _ ≤ (st.1 * st.1) * 2 ^ (2 * st.2) := Nat.mul_le_mul_right _ hm1
      _ ≤ (3 ^ (2 * e) * 2 ^ 80) * 2 ^ 80 := hsq
  have hstep1' : ((st.1 * st.1) / 2 ^ 80) * 2 ^ (2 * st.2) ≤ 3 ^ (2 * e) * 2 ^ 80 :=
    s17_nat_le_of_mul_right (by decide) hstep1
  let m1 := (st.1 * st.1) / 2 ^ 80
  let k1 := if m1 < 2 ^ 81 then 0 else if m1 < 2 ^ 82 then 1 else if m1 < 2 ^ 83 then 2 else 3
  have hm2 : (m1 / 2 ^ k1) * 2 ^ k1 ≤ m1 := Nat.div_mul_le_self m1 (2 ^ k1)
  have hstep2 : (m1 / 2 ^ k1) * 2 ^ (2 * st.2 + k1) ≤ 3 ^ (2 * e) * 2 ^ 80 := by
    calc (m1 / 2 ^ k1) * 2 ^ (2 * st.2 + k1)
        = ((m1 / 2 ^ k1) * 2 ^ k1) * 2 ^ (2 * st.2) := by rw [Nat.pow_add 2 (2 * st.2) k1]; ac_rfl
      _ ≤ m1 * 2 ^ (2 * st.2) := Nat.mul_le_mul_right _ hm2
      _ ≤ 3 ^ (2 * e) * 2 ^ 80 := hstep1'
  cases b
  · simpa using hstep2
  · let m2 := m1 / 2 ^ k1
    let m3a := 3 * m2
    let k2 := if m3a < 2 ^ 81 then 0 else if m3a < 2 ^ 82 then 1 else 2
    have hm3 : (m3a / 2 ^ k2) * 2 ^ k2 ≤ m3a := Nat.div_mul_le_self m3a (2 ^ k2)
    have hstep3 : (m3a / 2 ^ k2) * 2 ^ (2 * st.2 + k1 + k2) ≤ 3 ^ (2 * e + 1) * 2 ^ 80 := by
      calc (m3a / 2 ^ k2) * 2 ^ (2 * st.2 + k1 + k2)
          = ((m3a / 2 ^ k2) * 2 ^ k2) * 2 ^ (2 * st.2 + k1) := by rw [Nat.pow_add 2 (2 * st.2 + k1) k2]; ac_rfl
        _ ≤ m3a * 2 ^ (2 * st.2 + k1) := Nat.mul_le_mul_right _ hm3
        _ = 3 * (m2 * 2 ^ (2 * st.2 + k1)) := by dsimp only [m3a]; ac_rfl
        _ ≤ 3 * (3 ^ (2 * e) * 2 ^ 80) := Nat.mul_le_mul_left 3 hstep2
        _ = 3 ^ (2 * e + 1) * 2 ^ 80 := by rw [Nat.pow_succ 3 (2 * e)]; ac_rfl
    simpa [m1, k1, m2, m3a, k2] using hstep3

private theorem dyadicStepHi_spec (b : Bool) (st : Nat × Nat) (e : Nat)
    (hle : 3 ^ e * 2 ^ 80 ≤ st.1 * 2 ^ st.2) :
    3 ^ (2 * e + if b then 1 else 0) * 2 ^ 80 ≤
      (dyadicStepHi b st).1 * 2 ^ (dyadicStepHi b st).2 := by
  have hceil : ∀ x d : Nat, 0 < d → x ≤ (x / d + 1) * d := by
    intro x d hd
    have hdiv := Nat.div_add_mod x d
    have hlt := Nat.mod_lt x hd
    have hmul : (x / d + 1) * d = d * (x / d) + d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  unfold dyadicStepHi
  have hsq : (3 ^ e * 2 ^ 80) * (3 ^ e * 2 ^ 80) ≤ (st.1 * 2 ^ st.2) * (st.1 * 2 ^ st.2) :=
    Nat.mul_le_mul hle hle
  have hl_re : (3 ^ e * 2 ^ 80) * (3 ^ e * 2 ^ 80) = (3 ^ (2 * e) * 2 ^ 80) * 2 ^ 80 := by
    have h2n : 2 * e = e + e := by omega
    rw [h2n, Nat.pow_add]; ac_rfl
  have hr_re : (st.1 * 2 ^ st.2) * (st.1 * 2 ^ st.2) = (st.1 * st.1) * 2 ^ (2 * st.2) := by
    have h2s : 2 * st.2 = st.2 + st.2 := by omega
    rw [h2s, Nat.pow_add]; ac_rfl
  rw [hl_re, hr_re] at hsq
  let m1 := (st.1 * st.1) / 2 ^ 80 + 1
  have hm1 : st.1 * st.1 ≤ m1 * 2 ^ 80 := hceil (st.1 * st.1) (2 ^ 80) (by decide)
  have hstep1 : (3 ^ (2 * e) * 2 ^ 80) * 2 ^ 80 ≤ (m1 * 2 ^ (2 * st.2)) * 2 ^ 80 := by
    calc (3 ^ (2 * e) * 2 ^ 80) * 2 ^ 80
        ≤ (st.1 * st.1) * 2 ^ (2 * st.2) := hsq
      _ ≤ (m1 * 2 ^ 80) * 2 ^ (2 * st.2) := Nat.mul_le_mul_right _ hm1
      _ = (m1 * 2 ^ (2 * st.2)) * 2 ^ 80 := by ac_rfl
  have hstep1' : 3 ^ (2 * e) * 2 ^ 80 ≤ m1 * 2 ^ (2 * st.2) :=
    s17_nat_le_of_mul_right (by decide) hstep1
  let k1 := if m1 < 2 ^ 81 then 0 else if m1 < 2 ^ 82 then 1 else if m1 < 2 ^ 83 then 2 else 3
  let m2 := m1 / 2 ^ k1 + 1
  have hm2 : m1 ≤ m2 * 2 ^ k1 := hceil m1 (2 ^ k1) (Nat.pow_pos (by decide))
  have hstep2 : 3 ^ (2 * e) * 2 ^ 80 ≤ m2 * 2 ^ (2 * st.2 + k1) := by
    calc 3 ^ (2 * e) * 2 ^ 80
        ≤ m1 * 2 ^ (2 * st.2) := hstep1'
      _ ≤ (m2 * 2 ^ k1) * 2 ^ (2 * st.2) := Nat.mul_le_mul_right _ hm2
      _ = m2 * 2 ^ (2 * st.2 + k1) := by rw [Nat.pow_add 2 (2 * st.2) k1]; ac_rfl
  cases b
  · simpa using hstep2
  · let m3a := 3 * m2
    let k2 := if m3a < 2 ^ 81 then 0 else if m3a < 2 ^ 82 then 1 else 2
    have hm3 : m3a ≤ (m3a / 2 ^ k2 + 1) * 2 ^ k2 := hceil m3a (2 ^ k2) (Nat.pow_pos (by decide))
    have hstep3 : 3 ^ (2 * e + 1) * 2 ^ 80 ≤ (m3a / 2 ^ k2 + 1) * 2 ^ (2 * st.2 + k1 + k2) := by
      calc 3 ^ (2 * e + 1) * 2 ^ 80
          = 3 * (3 ^ (2 * e) * 2 ^ 80) := by rw [Nat.pow_succ 3 (2 * e)]; ac_rfl
        _ ≤ 3 * (m2 * 2 ^ (2 * st.2 + k1)) := Nat.mul_le_mul_left 3 hstep2
        _ = m3a * 2 ^ (2 * st.2 + k1) := by dsimp only [m3a]; ac_rfl
        _ ≤ ((m3a / 2 ^ k2 + 1) * 2 ^ k2) * 2 ^ (2 * st.2 + k1) := Nat.mul_le_mul_right _ hm3
        _ = (m3a / 2 ^ k2 + 1) * 2 ^ (2 * st.2 + k1 + k2) := by
            rw [Nat.pow_add 2 (2 * st.2 + k1) k2]; ac_rfl
    simpa [m1, k1, m2, m3a, k2] using hstep3

private theorem dyadicFoldLo_spec (bs : List Bool) :
    let res := bs.foldl (fun st b => dyadicStepLo b st) (2 ^ 80, 0)
    res.1 * 2 ^ res.2 ≤ 3 ^ (evalDyadicBits bs) * 2 ^ 80 := by
  suffices h : ∀ (st : Nat × Nat) (e : Nat),
      st.1 * 2 ^ st.2 ≤ 3 ^ e * 2 ^ 80 →
      (bs.foldl (fun s b => dyadicStepLo b s) st).1 * 2 ^ (bs.foldl (fun s b => dyadicStepLo b s) st).2 ≤
        3 ^ (bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) e) * 2 ^ 80 from
    h (2 ^ 80, 0) 0 (by simp)
  induction bs with
  | nil => intro st e hle; exact hle
  | cons b bs ih =>
    intro st e hle
    exact ih (dyadicStepLo b st) (2 * e + if b then 1 else 0) (dyadicStepLo_spec b st e hle)

private theorem dyadicFoldHi_spec (bs : List Bool) :
    let res := bs.foldl (fun st b => dyadicStepHi b st) (2 ^ 80, 0)
    3 ^ (evalDyadicBits bs) * 2 ^ 80 ≤ res.1 * 2 ^ res.2 := by
  suffices h : ∀ (st : Nat × Nat) (e : Nat),
      3 ^ e * 2 ^ 80 ≤ st.1 * 2 ^ st.2 →
      3 ^ (bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) e) * 2 ^ 80 ≤
        (bs.foldl (fun s b => dyadicStepHi b s) st).1 * 2 ^ (bs.foldl (fun s b => dyadicStepHi b s) st).2 from
    h (2 ^ 80, 0) 0 (by simp)
  induction bs with
  | nil => intro st e hle; exact hle
  | cons b bs ih =>
    intro st e hle
    exact ih (dyadicStepHi b st) (2 * e + if b then 1 else 0) (dyadicStepHi_spec b st e hle)

private theorem dyadic_hi_witness (bs : List Bool) (N E : Nat)
    (hev : evalDyadicBits bs = N)
    (hle : (bs.foldl (fun st b => dyadicStepHi b st) (2 ^ 80, 0)).2 ≤ E)
    (hlt : (bs.foldl (fun st b => dyadicStepHi b st) (2 ^ 80, 0)).1 <
      2 ^ (80 + (E - (bs.foldl (fun st b => dyadicStepHi b st) (2 ^ 80, 0)).2))) :
    3 ^ N < 2 ^ E := by
  have hhi := dyadicFoldHi_spec bs
  rw [hev] at hhi
  let res := bs.foldl (fun st b => dyadicStepHi b st) (2 ^ 80, 0)
  have hle' : res.2 ≤ E := hle
  have hmul : 3 ^ N * 2 ^ 80 < 2 ^ E * 2 ^ 80 := by
    calc 3 ^ N * 2 ^ 80
        ≤ res.1 * 2 ^ res.2 := hhi
      _ < 2 ^ (80 + (E - res.2)) * 2 ^ res.2 :=
          Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))
      _ = 2 ^ (80 + (E - res.2) + res.2) := by rw [← Nat.pow_add]
      _ = 2 ^ (E + 80) := by
          have hex : 80 + (E - res.2) + res.2 = E + 80 := by omega
          rw [hex]
      _ = 2 ^ E * 2 ^ 80 := by rw [Nat.pow_add]
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem dyadic_lo_witness (bs : List Bool) (N E : Nat)
    (hev : evalDyadicBits bs = N)
    (hle : (bs.foldl (fun st b => dyadicStepLo b st) (2 ^ 80, 0)).2 ≤ E + 80)
    (hlt : 2 ^ (E + 80 - (bs.foldl (fun st b => dyadicStepLo b st) (2 ^ 80, 0)).2) <
      (bs.foldl (fun st b => dyadicStepLo b st) (2 ^ 80, 0)).1) :
    2 ^ E < 3 ^ N := by
  have hlo := dyadicFoldLo_spec bs
  rw [hev] at hlo
  let res := bs.foldl (fun st b => dyadicStepLo b st) (2 ^ 80, 0)
  have hle' : res.2 ≤ E + 80 := hle
  have hmul : 2 ^ E * 2 ^ 80 < 3 ^ N * 2 ^ 80 := by
    calc 2 ^ E * 2 ^ 80
        = 2 ^ (E + 80) := by rw [← Nat.pow_add]
      _ = 2 ^ (E + 80 - res.2 + res.2) := by
          have hex : E + 80 = E + 80 - res.2 + res.2 := by omega
          conv => lhs; rw [hex]
      _ = 2 ^ (E + 80 - res.2) * 2 ^ res.2 := by rw [Nat.pow_add]
      _ < res.1 * 2 ^ res.2 := Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))
      _ ≤ 3 ^ N * 2 ^ 80 := hlo
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- **Track J (`No-Go #21`) Multi-Round Scale-Transfer Minimax Barrier (`45J` §2, Repaired)**:
    For ALL rational `θ = p_th / q_th ∈ [0, 1]`, ALL `β_up = p_b / q_b ≤ 21/25` (covering KL `0.84`,
    CW `0.58`, Tier 1 `0.229022`), and ALL `δ_opt = p_d / q_d ≤ 129111/1000000` (repaired upper bound
    replacing the falsified `0.129110`):
    (1) `1 - θ * δ_opt > (1 - θ) * β_up` identically across `[0, 1]`;
    (2) For `θ ≤ 1/3`, `1 - θ * δ_opt ≥ 19/20` (cannot break `x^{0.95}`), with explicit schedule margins at
        `θ ∈ {0, 1/10, 1/4, 1/3}` (`1, 0.9870889, 0.96772225, 0.956963`). -/
theorem nogo21_minimax_scale_transfer :
    (∀ p_th q_th p_b q_b p_d q_d : Nat,
      0 < q_th → p_th ≤ q_th →
      0 < q_b → 25 * p_b ≤ 21 * q_b →
      0 < q_d → 1000000 * p_d ≤ 129111 * q_d →
      (q_th * q_d - p_th * p_d) * q_b > (q_th - p_th) * p_b * q_d) ∧
    (∀ p_th q_th p_d q_d : Nat,
      0 < q_th → 3 * p_th ≤ q_th →
      0 < q_d → 1000000 * p_d ≤ 129111 * q_d →
      20 * (q_th * q_d - p_th * p_d) ≥ 19 * q_th * q_d) ∧
    (1000000 * 10 - 1 * 129111 > 987088 * 10 ∧
      1000000 * 4 - 1 * 129111 > 967722 * 4 ∧
      1000000 * 3 - 1 * 129111 = 956963 * 3 ∧
      129111 > 129110) := by
  refine ⟨?_, ?_, by decide⟩
  · intro p_th q_th p_b q_b p_d q_d hqth hpth hqb hpb hqd hpd
    have hpd_lt : p_d < q_d := by omega
    have hmul_le : p_th * p_d ≤ q_th * q_d := Nat.mul_le_mul hpth (Nat.le_of_lt hpd_lt)
    have hcore : 25 * (q_th * q_d - p_th * p_d) > 21 * (q_th - p_th) * q_d := by
      have h1 : 25 * (q_th * q_d - p_th * p_d) + 25 * (p_th * p_d) = 25 * (q_th * q_d) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hmul_le]
      have h2 : 21 * (q_th - p_th) * q_d + 21 * (p_th * q_d) = 21 * (q_th * q_d) := by
        have ha : 21 * (q_th - p_th) * q_d = 21 * q_d * (q_th - p_th) := by ac_rfl
        have hb : 21 * (p_th * q_d) = 21 * q_d * p_th := by ac_rfl
        rw [ha, hb, ← Nat.mul_add, Nat.sub_add_cancel hpth]
        ac_rfl
      have hbound : 25 * (p_th * p_d) * 40000 < (4 * (q_th * q_d) + 21 * (p_th * q_d)) * 40000 := by
        have hs1 : 25 * (p_th * p_d) * 40000 = p_th * (1000000 * p_d) := by ac_rfl
        have hs2 : p_th * (1000000 * p_d) ≤ p_th * (129111 * q_d) := Nat.mul_le_mul_left _ hpd
        have hs3 : p_th * (129111 * q_d) ≤ q_th * (129111 * q_d) := Nat.mul_le_mul_right _ hpth
        have hpos : 0 < q_th * q_d := Nat.mul_pos hqth hqd
        have hs4 : q_th * (129111 * q_d) < q_th * (160000 * q_d) := by
          have : 129111 * (q_th * q_d) < 160000 * (q_th * q_d) := Nat.mul_lt_mul_of_pos_right (by decide) hpos
          calc q_th * (129111 * q_d) = 129111 * (q_th * q_d) := by ac_rfl
            _ < 160000 * (q_th * q_d) := this
            _ = q_th * (160000 * q_d) := by ac_rfl
        have hs5 : q_th * (160000 * q_d) = 4 * (q_th * q_d) * 40000 := by ac_rfl
        have hs6 : 4 * (q_th * q_d) * 40000 ≤ (4 * (q_th * q_d) + 21 * (p_th * q_d)) * 40000 :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        exact Nat.lt_of_le_of_lt (Nat.le_trans (by rw [hs1]; exact hs2) hs3)
          (Nat.lt_of_lt_of_le (by rw [hs5] at hs4; exact hs4) hs6)
      have hgap : 25 * (p_th * p_d) < 4 * (q_th * q_d) + 21 * (p_th * q_d) := by
        by_cases hlt : 25 * (p_th * p_d) < 4 * (q_th * q_d) + 21 * (p_th * q_d)
        · exact hlt
        · have hle : (4 * (q_th * q_d) + 21 * (p_th * q_d)) ≤ 25 * (p_th * p_d) := by omega
          have := Nat.mul_le_mul_right 40000 hle
          omega
      omega
    have hmul_b : (25 * (q_th * q_d - p_th * p_d)) * q_b > (21 * (q_th - p_th) * q_d) * q_b :=
      Nat.mul_lt_mul_of_pos_right hcore hqb
    have hbeta : 25 * ((q_th - p_th) * p_b * q_d) ≤ (21 * (q_th - p_th) * q_d) * q_b := by
      calc 25 * ((q_th - p_th) * p_b * q_d)
          = ((q_th - p_th) * q_d) * (25 * p_b) := by ac_rfl
        _ ≤ ((q_th - p_th) * q_d) * (21 * q_b) := Nat.mul_le_mul_left _ hpb
        _ = (21 * (q_th - p_th) * q_d) * q_b := by ac_rfl
    have hfinal : 25 * ((q_th - p_th) * p_b * q_d) < 25 * ((q_th * q_d - p_th * p_d) * q_b) := by
      calc 25 * ((q_th - p_th) * p_b * q_d)
          ≤ (21 * (q_th - p_th) * q_d) * q_b := hbeta
        _ < (25 * (q_th * q_d - p_th * p_d)) * q_b := hmul_b
        _ = 25 * ((q_th * q_d - p_th * p_d) * q_b) := by ac_rfl
    omega
  · intro p_th q_th p_d q_d _ hth _ hpd
    have h20 : 20 * (p_th * p_d) * 150000 ≤ q_th * q_d * 150000 := by
      have hs1 : 20 * (p_th * p_d) * 150000 = (3 * p_th) * (1000000 * p_d) := by ac_rfl
      have hs2 : (3 * p_th) * (1000000 * p_d) ≤ q_th * (129111 * q_d) :=
        Nat.mul_le_mul hth hpd
      have hs3 : q_th * (129111 * q_d) ≤ q_th * (150000 * q_d) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
      have hs4 : q_th * (150000 * q_d) = q_th * q_d * 150000 := by ac_rfl
      exact Nat.le_trans (by rw [hs1]; exact hs2) (Nat.le_trans hs3 (by rw [hs4]; exact Nat.le_refl _))
    have hle : 20 * (p_th * p_d) ≤ q_th * q_d := by
      by_cases hgt : 20 * (p_th * p_d) ≤ q_th * q_d
      · exact hgt
      · have hlt : q_th * q_d + 1 ≤ 20 * (p_th * p_d) := by omega
        have := Nat.mul_le_mul_right 150000 hlt
        omega
    have hpd_lt : p_d < q_d := by omega
    have hmul_le : p_th * p_d ≤ q_th * q_d := Nat.mul_le_mul (by omega) (Nat.le_of_lt hpd_lt)
    have hsub : 20 * (q_th * q_d - p_th * p_d) + 20 * (p_th * p_d) = 20 * (q_th * q_d) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hmul_le]
    have h19 : (19 * q_th) * q_d = 19 * (q_th * q_d) := Nat.mul_assoc 19 q_th q_d
    rw [h19]
    omega

/-- **Track J (`No-Go #21`) 8-Round Cascade, Million-Bit Dyadic Bracket & Critical Clock Identity (`45J` §2)**:
    (1) Concrete 8-round cascade (`2^{128} → 2^{16}`): Round 8 wrap-around equals `81/256` (`12^4 / 2^16`)
        and strictly exceeds Round 1 (`12^{31} / 2^{128} < 2^{-16}`);
    (2) Exact integer dyadic bracket `3^{630929} < 2^{1000000} < 3^{630930}`;
    (3) Exact algebraic identity `α₀ * (1 - 1 / c_crit) = 1 / 2` for `α₀ = L2 / L3` and
        `c_crit = 2*L2 / (2*L2 - L3)` across all `L2, L3 : Int`. -/
theorem nogo21_eight_round_and_bracket :
    (12 ^ 4 * 256 = 81 * 2 ^ 16 ∧ 12 ^ 31 * 65536 < 2 ^ 128 ∧ 81 * 65536 > 256) ∧
    (3 ^ 630929 < 2 ^ 1000000 ∧ 2 ^ 1000000 < 3 ^ 630930) ∧
    (∀ L2 L3 : Int, L3 ≤ 2 * L2 →
      2 * (L2 * (2 * L2 - (2 * L2 - L3))) = L3 * (2 * L2)) := by
  refine ⟨by decide, ⟨?_, ?_⟩, ?_⟩
  · exact dyadic_hi_witness
      [true, false, false, true, true, false, true, false, false, false,
       false, false, true, false, false, true, false, false, false, true]
      630929 1000000 (by decide) (by decide) (by decide)
  · exact dyadic_lo_witness
      [true, false, false, true, true, false, true, false, false, false,
       false, false, true, false, false, true, false, false, true, false]
      630930 1000000 (by decide) (by decide) (by decide)
  · intro L2 L3 _
    have hs : 2 * L2 - (2 * L2 - L3) = L3 := by omega
    rw [hs]
    ac_rfl

/-- Horner Syracuse `mod 3^m` transition step: `y ↦ u * (sgn + 3 * y) mod 3^m`
    (`sgn = 1` for `3n+1`, `sgn = -1` for `3n-1`). -/
def syracuseHornerMod (sgn : Int) (mod3 : Int) (us : List Int) (y0 : Int) : Int :=
  us.foldl (fun y u => (u * (sgn + 3 * y)) % mod3) y0

/-- Unreduced integer Horner step `y ↦ u * (sgn + 3 * y)` preserving `3^k` divisibility. -/
def syracuseHornerChain : List Int → Int → Int → Int
  | [], _, y => y
  | u :: us, sgn, y => syracuseHornerChain us sgn (u * (sgn + 3 * y))

private theorem syracuseHornerChain_mirror (us : List Int) (k : Nat) (yPlus yMinus : Int)
    (hmod : (yMinus + yPlus) % ((3 : Int) ^ k) = 0) :
    (syracuseHornerChain us (-1) yMinus + syracuseHornerChain us 1 yPlus) %
      ((3 : Int) ^ (k + us.length)) = 0 := by
  induction us generalizing k yPlus yMinus with
  | nil => simpa using hmod
  | cons u us ih =>
    simp only [syracuseHornerChain, List.length_cons]
    have hdiv := Int.ediv_add_emod (yMinus + yPlus) ((3 : Int) ^ k)
    rw [hmod, Int.add_zero] at hdiv
    have hstep : (u * (-1 + 3 * yMinus) + u * (1 + 3 * yPlus)) % ((3 : Int) ^ (k + 1)) = 0 := by
      have hid : u * (-1 + 3 * yMinus) + u * (1 + 3 * yPlus) = 3 * u * (yMinus + yPlus) := by
        rw [Int.mul_add u (-1) (3 * yMinus), Int.mul_add u 1 (3 * yPlus)]
        have hneg : u * (-1) + u * 1 = 0 := by rw [Int.mul_neg, Int.mul_one]; omega
        have h3 : u * (3 * yMinus) + u * (3 * yPlus) = 3 * u * (yMinus + yPlus) := by
          rw [Int.mul_add (3 * u) yMinus yPlus]; ac_rfl
        omega
      rw [hid, ← hdiv, Int.pow_succ]
      have hfac : 3 * u * ((3 : Int) ^ k * ((yMinus + yPlus) / (3 : Int) ^ k)) =
          (u * ((yMinus + yPlus) / (3 : Int) ^ k)) * ((3 : Int) ^ k * 3) := by ac_rfl
      rw [hfac, Int.mul_emod_left]
    have hres := ih (k + 1) (u * (1 + 3 * yPlus)) (u * (-1 + 3 * yMinus)) hstep
    have hlen : k + (us.length + 1) = (k + 1) + us.length := by omega
    rw [hlen]
    exact hres

private theorem syracuseHornerMod_mirror (mod3 : Int) (us : List Int) (yPlus yMinus : Int)
    (hmod : (yMinus + yPlus) % mod3 = 0) :
    (syracuseHornerMod (-1) mod3 us yMinus + syracuseHornerMod 1 mod3 us yPlus) % mod3 = 0 := by
  unfold syracuseHornerMod
  induction us generalizing yPlus yMinus with
  | nil => simpa using hmod
  | cons u us ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    have hid : u * (-1 + 3 * yMinus) + u * (1 + 3 * yPlus) = 3 * u * (yMinus + yPlus) := by
      rw [Int.mul_add u (-1) (3 * yMinus), Int.mul_add u 1 (3 * yPlus)]
      have hneg : u * (-1) + u * 1 = 0 := by rw [Int.mul_neg, Int.mul_one]; omega
      have h3 : u * (3 * yMinus) + u * (3 * yPlus) = 3 * u * (yMinus + yPlus) := by
        rw [Int.mul_add (3 * u) yMinus yPlus]; ac_rfl
      omega
    rw [hid, Int.mul_emod, hmod, Int.mul_zero, Int.zero_emod]

/-- **Track J (`No-Go #21`) Multi-Round `3n-1` Mirror Symmetry (`45J` §2–§3)**:
    (1) Exact multi-level Horner chain mirror `Z_m^- ≡ -Z_m^+ (mod 3^m)` starting from `(0, 0)` across
        ALL step lengths `m = us.length` and ALL `2^{-b_k}` modular inverse multipliers `us`;
    (2) Exact modular `mod 3^m` multi-round mirror invariance under `syracuseHornerMod`;
    (3) Exact signed Collatz mirror `T_-^m(-x) = -T_+^m(x)` (`Z_m^- = -Z_m^+` on trajectories). -/
theorem nogo21_mirror_mod_pow3 :
    (∀ us : List Int,
      (syracuseHornerChain us (-1) 0 + syracuseHornerChain us 1 0) % ((3 : Int) ^ us.length) = 0) ∧
    (∀ (m : Nat) (us : List Int) (yPlus yMinus : Int),
      (yMinus + yPlus) % ((3 : Int) ^ m) = 0 →
      (syracuseHornerMod (-1) ((3 : Int) ^ m) us yMinus +
        syracuseHornerMod 1 ((3 : Int) ^ m) us yPlus) % ((3 : Int) ^ m) = 0) ∧
    (∀ (m : Nat) (x : Int), iterTZMinus m (-x) + iterTZ m x = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro us
    have h := syracuseHornerChain_mirror us 0 0 0 (by decide)
    simpa using h
  · intro m us yPlus yMinus h
    exact syracuseHornerMod_mirror ((3 : Int) ^ m) us yPlus yMinus h
  · intro m x
    have h := iterTZ_neg_intertwine m (-x)
    rw [Int.neg_neg] at h
    omega

/-! ## Section 5: `No-Go #22` (`45K` Thm K.1 — Strict Zero-Leakage Strengthening of `No-Go #16a`) -/

private theorem s17_nodup_filter {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter p).Nodup := by
  intro l hl
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.Nodup, List.pairwise_cons] at hl
    have hsub := ih hl.2
    simp only [List.filter_cons]
    split
    · rw [List.Nodup, List.pairwise_cons]
      refine ⟨fun x hx heq => ?_, hsub⟩
      rw [List.mem_filter] at hx
      exact hl.1 x hx.1 heq
    · exact hsub

private theorem s17_flatMap_append {α β : Type} (f : α → List β) (xs ys : List α) :
    (xs ++ ys).flatMap f = xs.flatMap f ++ ys.flatMap f := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, ih, List.append_assoc]

private theorem s17_nodup_append {l₁ l₂ : List Nat}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hdisj : ∀ z ∈ l₁, z ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a l₁ ih =>
    rw [List.Nodup, List.pairwise_cons] at h₁
    have htail := ih h₁.2 (fun z hz => hdisj z (List.mem_cons_of_mem _ hz))
    rw [List.cons_append, List.Nodup, List.pairwise_cons]
    refine ⟨fun z hz heq => ?_, htail⟩
    rcases List.mem_append.mp hz with hz1 | hz2
    · exact h₁.1 z hz1 heq
    · subst heq; exact hdisj a (List.mem_cons_self _ _) hz2

private theorem s17_nodup_sublist_len_le : ∀ l₁ l₂ : List Nat,
    l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; simp
  | cons a rest ih =>
    intro l₂ hnd hsub
    rw [List.Nodup, List.pairwise_cons] at hnd
    have ha_mem : a ∈ l₂ := hsub a (List.mem_cons_self _ _)
    have hrest_sub : ∀ z ∈ rest, z ∈ l₂.erase a := fun z hz =>
      (List.mem_erase_of_ne (fun heq => hnd.1 z hz heq.symm)).mpr
        (hsub z (List.mem_cons_of_mem _ hz))
    have hle := ih (l₂.erase a) hnd.2 hrest_sub
    have hlen_erase : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha_mem
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha_mem
    simp only [List.length_cons]
    omega

private def s17ListMemB (xs : List Nat) (z : Nat) : Bool :=
  xs.any (fun y => decide (y = z))

private theorem s17ListMemB_iff (xs : List Nat) (z : Nat) :
    s17ListMemB xs z = true ↔ z ∈ xs := by
  unfold s17ListMemB
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, ih]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr h

private theorem s17_inSSyn_bounds_and_path {b Y x n : Nat} (h : InSSyn b Y x n) :
    Y ≤ n ∧ n ≤ x ∧ ∃ t : Nat, iterT t n = b ∧ ∀ s : Nat, s ≤ t → Y ≤ iterT s n ∧ iterT s n ≤ x := by
  induction h with
  | base hYb hbx =>
    refine ⟨hYb, hbx, 0, rfl, fun s hs => ?_⟩
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨hYb, hbx⟩
  | @double y _ h2y ih =>
    rcases ih with ⟨_, _, t, ht_eq, ht_ge⟩
    have hT2y : T (2 * y) = y := T_even y
    refine ⟨by omega, h2y, t + 1, ?_, fun s hs => ?_⟩
    · simp only [iterT, hT2y, ht_eq]
    · cases s with
      | zero => simp only [iterT]; exact ⟨by omega, h2y⟩
      | succ s' => simp only [iterT, hT2y]; exact ht_ge s' (by omega)
  | @predOdd y _ hymod hyceil ih =>
    rcases ih with ⟨_, hyx, t, ht_eq, ht_ge⟩
    let q := (2 * y - 1) / 3
    have h3q : 3 * q = 2 * y - 1 := by dsimp only [q]; omega
    have hq_odd : q % 2 = 1 := by omega
    have hTq : T q = y := by
      unfold T
      have hne : q % 2 ≠ 0 := by omega
      simp [hne]
      omega
    have hYq : Y ≤ q := by omega
    have hqx : q ≤ x := by omega
    refine ⟨hYq, hqx, t + 1, ?_, fun s hs => ?_⟩
    · simp only [iterT, hTq, ht_eq]
    · cases s with
      | zero => simp only [iterT]; exact ⟨hYq, hqx⟩
      | succ s' => simp only [iterT, hTq]; exact ht_ge s' (by omega)

/-- Constructive finite list closure for `S_lf(u, Y, X) = S_syn(u, Y, X)`. -/
private def s17SSynStep (Y x : Nat) (xs : List Nat) : List Nat :=
  let c1 := (xs.filter (fun y => decide (2 * y ≤ x))).map (2 * ·)
  let c2 := (xs.filter (fun y => decide (y % 3 = 2 ∧ (3 * Y + 2) / 2 ≤ y))).map (fun y => (2 * y - 1) / 3)
  (List.range (x + 1)).filter (fun z =>
    s17ListMemB xs z || s17ListMemB c1 z || s17ListMemB c2 z)

private def s17SSynListAux (Y x : Nat) : Nat → List Nat → List Nat
  | 0, xs => xs
  | k + 1, xs => s17SSynListAux Y x k (s17SSynStep Y x xs)

def s17SSynList (b Y x : Nat) : List Nat :=
  s17SSynListAux Y x (x - Y + 1) (if Y ≤ b ∧ b ≤ x then [b] else [])

private theorem s17SSynStep_props {b Y x : Nat} (_hYb : Y ≤ b) (_hbx : b ≤ x) (xs : List Nat)
    (hxs : ∀ y ∈ xs, InSSyn b Y x y) :
    (s17SSynStep Y x xs).Nodup ∧
    (∀ z ∈ xs, Y ≤ z → z ≤ x → z ∈ s17SSynStep Y x xs) ∧
    (∀ z ∈ s17SSynStep Y x xs, InSSyn b Y x z) ∧
    (∀ y ∈ xs, 2 * y ≤ x → 2 * y ∈ s17SSynStep Y x xs) ∧
    (∀ y ∈ xs, y % 3 = 2 → (3 * Y + 2) / 2 ≤ y → (2 * y - 1) / 3 ∈ s17SSynStep Y x xs) := by
  refine ⟨s17_nodup_filter _ _ (List.nodup_range _), ?_, ?_, ?_, ?_⟩
  · intro z hz hYz hzx
    unfold s17SSynStep
    rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    simp [(s17ListMemB_iff xs z).mpr hz]
  · intro z hz
    unfold s17SSynStep at hz
    rw [List.mem_filter, List.mem_range] at hz
    rcases hz with ⟨_, hcond⟩
    simp only [Bool.or_eq_true, s17ListMemB_iff] at hcond
    rcases hcond with (hz_xs | hz_c1) | hz_c2
    · exact hxs z hz_xs
    · rw [List.mem_map] at hz_c1
      rcases hz_c1 with ⟨y, hy_f, rfl⟩
      rw [List.mem_filter] at hy_f
      have h2y : 2 * y ≤ x := by simpa using hy_f.2
      exact InSSyn.double (hxs y hy_f.1) h2y
    · rw [List.mem_map] at hz_c2
      rcases hz_c2 with ⟨y, hy_f, rfl⟩
      rw [List.mem_filter] at hy_f
      have hcond2 : y % 3 = 2 ∧ (3 * Y + 2) / 2 ≤ y := by simpa using hy_f.2
      exact InSSyn.predOdd (hxs y hy_f.1) hcond2.1 hcond2.2
  · intro y hy h2y
    unfold s17SSynStep
    rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    simp only [Bool.or_eq_true, s17ListMemB_iff]
    left; right
    rw [List.mem_map]
    exact ⟨y, List.mem_filter.mpr ⟨hy, by simpa using h2y⟩, rfl⟩
  · intro y hy hymod hyceil
    unfold s17SSynStep
    rw [List.mem_filter, List.mem_range]
    have hq_le : (2 * y - 1) / 3 ≤ x := by
      have := (s17_inSSyn_bounds_and_path (hxs y hy)).2.1
      omega
    refine ⟨by omega, ?_⟩
    simp only [Bool.or_eq_true, s17ListMemB_iff]
    right
    rw [List.mem_map]
    exact ⟨y, List.mem_filter.mpr ⟨hy, by simpa using And.intro hymod hyceil⟩, rfl⟩

private theorem s17SSynListAux_sound {b Y x : Nat} (hYb : Y ≤ b) (hbx : b ≤ x) :
    ∀ k xs, (∀ y ∈ xs, InSSyn b Y x y) →
      (∀ z ∈ s17SSynListAux Y x k xs, InSSyn b Y x z) ∧
      (1 ≤ k → (s17SSynListAux Y x k xs).Nodup) := by
  intro k
  induction k with
  | zero => intro xs hxs; exact ⟨hxs, fun h => by omega⟩
  | succ k ih =>
    intro xs hxs
    obtain ⟨hnd, _, hsound, _, _⟩ := s17SSynStep_props hYb hbx xs hxs
    have hrec := ih (s17SSynStep Y x xs) hsound
    refine ⟨hrec.1, fun _ => ?_⟩
    cases k with
    | zero => exact hnd
    | succ k' => exact hrec.2 (by omega)

private theorem s17SSynList_spec {b Y x : Nat} (hYb : Y ≤ b) (hbx : b ≤ x) :
    (s17SSynList b Y x).Nodup ∧
    ∀ n : Nat, n ∈ s17SSynList b Y x ↔ InSSyn b Y x n := by
  have hinit : ∀ y ∈ (if Y ≤ b ∧ b ≤ x then [b] else []), InSSyn b Y x y := by
    intro y hy
    simp only [hYb, hbx, and_self, ↓reduceIte, List.mem_singleton] at hy
    subst hy
    exact InSSyn.base hYb hbx
  obtain ⟨hsound, hnd⟩ := s17SSynListAux_sound hYb hbx (x - Y + 1) _ hinit
  have hnd' : (s17SSynList b Y x).Nodup := hnd (by omega)
  let f : Nat → List Nat := fun k => s17SSynListAux Y x k (if Y ≤ b ∧ b ≤ x then [b] else [])
  have hshift : ∀ k xs, s17SSynListAux Y x (k + 1) xs = s17SSynStep Y x (s17SSynListAux Y x k xs) := by
    intro k
    induction k with
    | zero => intro xs; rfl
    | succ k ih =>
      intro xs
      change s17SSynListAux Y x (k + 1) (s17SSynStep Y x xs) =
        s17SSynStep Y x (s17SSynListAux Y x k (s17SSynStep Y x xs))
      exact ih (s17SSynStep Y x xs)
  have hsub_len : ∀ k : Nat, 1 ≤ k → (f k).length ≤ x - Y + 1 := by
    intro k hk
    have hnd_k := (s17SSynListAux_sound hYb hbx k _ hinit).2 hk
    have hsound_k := (s17SSynListAux_sound hYb hbx k _ hinit).1
    let box := (List.range (x - Y + 1)).map (fun i => Y + i)
    have hbox : ∀ z ∈ f k, z ∈ box := by
      intro z hz
      have hbounds := s17_inSSyn_bounds_and_path (hsound_k z hz)
      dsimp only [box]
      rw [List.mem_map]
      refine ⟨z - Y, List.mem_range.mpr (by omega), by omega⟩
    simpa [box, List.length_map, List.length_range] using
      s17_nodup_sublist_len_le (f k) box hnd_k hbox
  have hmono_sub : ∀ k : Nat, ∀ z ∈ f k, z ∈ f (k + 1) := by
    intro k z hz
    have hf : f (k + 1) = s17SSynStep Y x (f k) := hshift k _
    rw [hf]
    have hsound_k := (s17SSynListAux_sound hYb hbx k _ hinit).1
    have hbounds := s17_inSSyn_bounds_and_path (hsound_k z hz)
    exact (s17SSynStep_props hYb hbx (f k) hsound_k).2.1 z hz hbounds.1 hbounds.2.1
  have hmono_len : ∀ k : Nat, (f k).length ≤ (f (k + 1)).length := by
    intro k
    have hnd_k : (f k).Nodup := by
      cases k with
      | zero => simp [f, s17SSynListAux, hYb, hbx]
      | succ k' => exact (s17SSynListAux_sound hYb hbx (k' + 1) _ hinit).2 (by omega)
    exact s17_nodup_sublist_len_le (f k) (f (k + 1)) hnd_k (hmono_sub k)
  have hex_stab : ∃ k : Nat, k ≤ x - Y + 1 ∧ (f (k + 1)).length = (f k).length := by
    apply Classical.byContradiction
    intro hno
    have hstrict : ∀ k : Nat, k ≤ x - Y + 1 → (f k).length + 1 ≤ (f (k + 1)).length := by
      intro k hk
      have hne : (f (k + 1)).length ≠ (f k).length := fun heq => hno ⟨k, hk, heq⟩
      have hle := hmono_len k
      omega
    have hgrow : ∀ k : Nat, k ≤ x - Y + 2 → k ≤ (f k).length := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        have h1 := ihk (by omega)
        have h2 := hstrict k (by omega)
        omega
    have hge := hgrow (x - Y + 2) (Nat.le_refl _)
    have hle := hsub_len (x - Y + 2) (by omega)
    omega
  rcases hex_stab with ⟨k₀, _, hk₀_eq⟩
  have hcomplete_k0 : ∀ n : Nat, InSSyn b Y x n → n ∈ f k₀ := by
    have hclosed_k0 : ∀ z ∈ f (k₀ + 1), z ∈ f k₀ := by
      have hnd_k0 : (f k₀).Nodup := by
        cases k₀ with
        | zero => simp [f, s17SSynListAux, hYb, hbx]
        | succ k' => exact (s17SSynListAux_sound hYb hbx (k' + 1) _ hinit).2 (by omega)
      suffices hs : ∀ as bs : List Nat, as.Nodup → (∀ z ∈ as, z ∈ bs) → bs.length = as.length →
          ∀ z ∈ bs, z ∈ as from hs (f k₀) (f (k₀ + 1)) hnd_k0 (hmono_sub k₀) hk₀_eq
      intro as
      induction as with
      | nil =>
        intro bs _ _ hlen z hz
        cases bs with
        | nil => simp at hz
        | cons _ _ => simp at hlen
      | cons a rest iha =>
        intro bs hnd_a hsub_a hlen z hz
        rw [List.Nodup, List.pairwise_cons] at hnd_a
        have ha_bs : a ∈ bs := hsub_a a (List.mem_cons_self _ _)
        have hmem_erase : ∀ w ∈ rest, w ∈ bs.erase a := fun w hw =>
          (List.mem_erase_of_ne (fun heq => hnd_a.1 w hw heq.symm)).mpr
            (hsub_a w (List.mem_cons_of_mem _ hw))
        have hlen_erase : (bs.erase a).length = bs.length - 1 := List.length_erase_of_mem ha_bs
        have hbs_pos : 0 < bs.length := List.length_pos_of_mem ha_bs
        have hlen' : (bs.erase a).length = rest.length := by simp at hlen; omega
        by_cases hza : z = a
        · subst hza; exact List.mem_cons_self _ _
        · have hz_erase : z ∈ bs.erase a := (List.mem_erase_of_ne hza).mpr hz
          exact List.mem_cons_of_mem _ (iha (bs.erase a) hnd_a.2 hmem_erase hlen' z hz_erase)
    have hsound_k0 := (s17SSynListAux_sound hYb hbx k₀ _ hinit).1
    have hstep_k0 := s17SSynStep_props hYb hbx (f k₀) hsound_k0
    intro n hn
    induction hn with
    | base _ _ =>
      have hb_0 : b ∈ f 0 := by simp [f, s17SSynListAux, hYb, hbx]
      have hmono_iter : ∀ t : Nat, ∀ z ∈ f 0, z ∈ f t := by
        intro t
        induction t with
        | zero => intro z hz; exact hz
        | succ t iht => intro z hz; exact hmono_sub t z (iht z hz)
      exact hmono_iter k₀ b hb_0
    | @double y _ h2 ih =>
      have hmem1 : 2 * y ∈ f (k₀ + 1) := by
        dsimp only [f]
        rw [hshift k₀ _]
        exact hstep_k0.2.2.2.1 y ih h2
      exact hclosed_k0 _ hmem1
    | @predOdd y _ hm3 hceil ih =>
      have hmem1 : (2 * y - 1) / 3 ∈ f (k₀ + 1) := by
        dsimp only [f]
        rw [hshift k₀ _]
        exact hstep_k0.2.2.2.2 y ih hm3 hceil
      exact hclosed_k0 _ hmem1
  have hmono_diff : ∀ t : Nat, k₀ ≤ t → ∀ z ∈ f k₀, z ∈ f t := by
    intro t ht
    have hd_eq : t = k₀ + (t - k₀) := by omega
    rw [hd_eq]
    clear ht hd_eq
    induction (t - k₀) with
    | zero => intro z hz; exact hz
    | succ d ihd => intro z hz; exact hmono_sub (k₀ + d) z (ihd z hz)
  refine ⟨hnd', fun n => ⟨fun hn => hsound n hn, fun hn => ?_⟩⟩
  exact hmono_diff (x - Y + 1) (by omega) n (hcomplete_k0 n hn)

/-- Top-channel antichain `M_{M,K} = { m ∈ [M, ⌊(4M-4)/3⌋] | 2 ∤ m ∧ m ≡ c_K (mod 3) }`. -/
def topChannelAntichain (M K : Nat) : List Nat :=
  let cK := if K % 2 = 1 then 1 else 2
  (List.range ((4 * M - 4) / 3 + 1)).filter (fun m => decide (M ≤ m ∧ m % 2 = 1 ∧ m % 3 = cK))

private theorem mem_topChannelAntichain_iff {M K m : Nat} :
    m ∈ topChannelAntichain M K ↔
      M ≤ m ∧ m ≤ (4 * M - 4) / 3 ∧ m % 2 = 1 ∧ m % 3 = (if K % 2 = 1 then 1 else 2) := by
  unfold topChannelAntichain
  rw [List.mem_filter, List.mem_range]
  simp only [decide_eq_true_eq]
  omega

/-- Top-window odd exit set `W_top(X) = { u : ⌊(2X-1)/3⌋ < u ≤ X ∧ u % 2 = 1 }`. -/
def inWTop (X u : Nat) : Prop :=
  (2 * X - 1) / 3 < u ∧ u ≤ X ∧ u % 2 = 1

/-- Exit root `b_m = m * 2^K - 1`. -/
def exitStartMK (m K : Nat) : Nat := m * 2 ^ K - 1

/-- Unique index `j_m ∈ [0, K - 1]` before `T^{j_m + 1}(b_m) > X`. -/
def exitJMK (m M K : Nat) : Nat :=
  let X := M * 3 ^ K - 2
  (List.range K).foldl (fun best j => if m * 3 ^ j * 2 ^ (K - j) - 1 ≤ X then j else best) 0

/-- Unique top-window exit `u_m = T^{j_m}(b_m) ∈ W_top(X)`. -/
def exitRootMK (m M K : Nat) : Nat :=
  let j := exitJMK m M K
  m * 3 ^ j * 2 ^ (K - j) - 1

/-- Minimal leak-free finite-window closure `S_lf(m, M, K) := s17SSynList u_m Y X`. -/
def sLeakFree (m M K : Nat) : List Nat :=
  s17SSynList (exitRootMK m M K) (M * 2 ^ K - 1) (M * 3 ^ K - 2)

private theorem run1_iterT_eq (m K : Nat) (hm : 1 ≤ m) :
    ∀ j : Nat, j ≤ K → iterT j (m * 2 ^ K - 1) = m * 3 ^ j * 2 ^ (K - j) - 1 := by
  intro j
  induction j with
  | zero => intro _; simp [iterT]
  | succ j ih =>
    intro hjk
    have hj_eq := ih (by omega)
    have hsplit : j + 1 = 1 + j := by omega
    have hsub : K - j = (K - (j + 1)) + 1 := by omega
    have h2pos : 1 ≤ 2 ^ (K - (j + 1)) := Nat.pow_pos (by decide)
    have h3pos : 1 ≤ 3 ^ j := s17_pow3_pos j
    have hodd : (m * 3 ^ j * 2 ^ (K - j) - 1) % 2 = 1 := by
      rw [hsub, Nat.pow_succ]
      have hmul : m * 3 ^ j * (2 ^ (K - (j + 1)) * 2) = 2 * (m * 3 ^ j * 2 ^ (K - (j + 1))) := by ac_rfl
      have hge1 : 1 ≤ m * 3 ^ j * 2 ^ (K - (j + 1)) := Nat.mul_pos (Nat.mul_pos hm h3pos) h2pos
      omega
    have hT : T (m * 3 ^ j * 2 ^ (K - j) - 1) = m * 3 ^ (j + 1) * 2 ^ (K - (j + 1)) - 1 := by
      unfold T
      have hne : (m * 3 ^ j * 2 ^ (K - j) - 1) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      rw [hsub, Nat.pow_succ (2 : Nat) (K - (j + 1)), Nat.pow_succ (3 : Nat) j]
      have hge1 : 1 ≤ m * 3 ^ j * 2 ^ (K - (j + 1)) := Nat.mul_pos (Nat.mul_pos hm h3pos) h2pos
      have hm1 : 3 * (m * 3 ^ j * (2 ^ (K - (j + 1)) * 2) - 1) + 1 =
          2 * (3 * (m * 3 ^ j * 2 ^ (K - (j + 1))) - 1) := by
        have ha : m * 3 ^ j * (2 ^ (K - (j + 1)) * 2) = 2 * (m * 3 ^ j * 2 ^ (K - (j + 1))) := by ac_rfl
        rw [ha]; omega
      rw [hm1, Nat.mul_div_right _ (by decide)]
      ac_rfl
    have hstep : iterT (j + 1) (m * 2 ^ K - 1) = T (iterT j (m * 2 ^ K - 1)) := by
      clear hj_eq hodd hT
      have hsuc : ∀ t x : Nat, iterT (t + 1) x = T (iterT t x) := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t iht => intro x; exact iht (T x)
      exact hsuc j (m * 2 ^ K - 1)
    rw [hstep, hj_eq, hT]

private theorem pow_gap_K7 {K : Nat} (hK : 7 ≤ K) :
    4 * 2 ^ K + 6 ≤ 3 * 3 ^ K := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hK7 : K = 6
    · subst hK7; decide
    · have ih' := ih (by omega)
      rw [Nat.pow_succ 2 K, Nat.pow_succ 3 K]
      omega

private theorem exitJMK_spec {m M K : Nat} (hK : 7 ≤ K) (hM : 120 ≤ M)
    (hm : m ∈ topChannelAntichain M K) :
    let X := M * 3 ^ K - 2
    let j := exitJMK m M K
    j < K ∧ m * 3 ^ j * 2 ^ (K - j) - 1 ≤ X ∧
      X < m * 3 ^ (j + 1) * 2 ^ (K - (j + 1)) - 1 := by
  obtain ⟨hmM, hm_hi, hm_odd, _⟩ := mem_topChannelAntichain_iff.mp hm
  have h2K_pos : 1 ≤ 2 ^ K := Nat.pow_pos (by decide)
  have h3K_pos : 1 ≤ 3 ^ K := s17_pow3_pos K
  have hgap := pow_gap_K7 hK
  have h0_le : m * 3 ^ 0 * 2 ^ (K - 0) - 1 ≤ M * 3 ^ K - 2 := by
    have h3m : 3 * m ≤ 4 * M - 4 := by omega
    have hmul : 3 * (m * 2 ^ K) ≤ (4 * M - 4) * 2 ^ K := by
      calc 3 * (m * 2 ^ K) = (3 * m) * 2 ^ K := by ac_rfl
        _ ≤ (4 * M - 4) * 2 ^ K := Nat.mul_le_mul_right _ h3m
    have h4M : 4 * M * 2 ^ K + 6 * M ≤ 3 * M * 3 ^ K := by
      have ha : 4 * M * 2 ^ K + 6 * M = M * (4 * 2 ^ K + 6) := by
        rw [Nat.mul_add]; ac_rfl
      have hb : 3 * M * 3 ^ K = M * (3 * 3 ^ K) := by ac_rfl
      rw [ha, hb]
      exact Nat.mul_le_mul_left M hgap
    have hM2K : (4 * M - 4) * 2 ^ K ≤ 4 * M * 2 ^ K :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h3_le : 3 * (m * 2 ^ K) ≤ 3 * (M * 3 ^ K) - 6 * M := by
      calc 3 * (m * 2 ^ K)
          ≤ (4 * M - 4) * 2 ^ K := hmul
        _ ≤ 4 * M * 2 ^ K := hM2K
        _ ≤ 3 * M * 3 ^ K - 6 * M := by omega
        _ = 3 * (M * 3 ^ K) - 6 * M := by
            have : 3 * M * 3 ^ K = 3 * (M * 3 ^ K) := by ac_rfl
            rw [this]
    simp only [Nat.pow_zero, Nat.mul_one, Nat.sub_zero]
    have h1 : 1 ≤ m * 2 ^ K := Nat.mul_pos (by omega) h2K_pos
    have h2 : 2 ≤ M * 3 ^ K := by
      have : 1 ≤ 3 ^ K := h3K_pos
      omega
    omega
  have hmono : ∀ j : Nat, j < K →
      m * 3 ^ j * 2 ^ (K - j) - 1 < m * 3 ^ (j + 1) * 2 ^ (K - (j + 1)) - 1 := by
    intro j hj
    have hsub : K - j = (K - (j + 1)) + 1 := by omega
    rw [hsub, Nat.pow_succ 2 (K - (j + 1)), Nat.pow_succ 3 j]
    have hpos : 1 ≤ m * 3 ^ j * 2 ^ (K - (j + 1)) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (s17_pow3_pos j)) (Nat.pow_pos (by decide))
    have ha : m * 3 ^ j * (2 ^ (K - (j + 1)) * 2) = 2 * (m * 3 ^ j * 2 ^ (K - (j + 1))) := by ac_rfl
    have hb : m * (3 ^ j * 3) * 2 ^ (K - (j + 1)) = 3 * (m * 3 ^ j * 2 ^ (K - (j + 1))) := by ac_rfl
    rw [ha, hb]
    omega
  let X := M * 3 ^ K - 2
  let g : Nat → Nat := fun j => m * 3 ^ j * 2 ^ (K - j) - 1
  have hfold : ∀ t : Nat, t ≤ K →
      let b := (List.range t).foldl (fun best j => if g j ≤ X then j else best) 0
      b ≤ t ∧ (t = 0 → b = 0) ∧ (1 ≤ t → b < t) ∧ g b ≤ X ∧
      (∀ i, b < i → i < t → X < g i) := by
    intro t
    induction t with
    | zero => intro _; simpa [g] using h0_le
    | succ t iht =>
      intro htk
      have ht := iht (by omega)
      rcases ht with ⟨hb_le, _, _, hb_X, hb_gt⟩
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      let b := (List.range t).foldl (fun best j => if g j ≤ X then j else best) 0
      change (if g t ≤ X then t else b) ≤ t + 1 ∧
        (t + 1 = 0 → (if g t ≤ X then t else b) = 0) ∧
        (1 ≤ t + 1 → (if g t ≤ X then t else b) < t + 1) ∧
        g (if g t ≤ X then t else b) ≤ X ∧
        (∀ i, (if g t ≤ X then t else b) < i → i < t + 1 → X < g i)
      have hb_le' : b ≤ t := hb_le
      have hb_X' : g b ≤ X := hb_X
      have hb_gt' : ∀ i, b < i → i < t → X < g i := hb_gt
      by_cases hgt : g t ≤ X
      · simp only [if_pos hgt]
        refine ⟨Nat.le_succ t, fun h => by omega, fun _ => Nat.lt_succ_self t, hgt, fun i hi hit => by omega⟩
      · simp only [if_neg hgt]
        refine ⟨Nat.le_trans hb_le' (Nat.le_succ t), fun h => by omega, fun _ => by omega, hb_X', fun i hi hit => ?_⟩
        by_cases hit' : i < t
        · exact hb_gt' i hi hit'
        · have hieq : i = t := by omega
          subst hieq; omega
  obtain ⟨_, _, hb_lt, hb_X, hb_gt⟩ := hfold K (Nat.le_refl K)
  have hK_gt : X < g K := by
    dsimp only [g, X]
    simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
    have hle : M * 3 ^ K ≤ m * 3 ^ K := Nat.mul_le_mul_right _ hmM
    have hm_pos : 2 ≤ M * 3 ^ K := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right M h3K_pos)
    omega
  have hsucc : X < g ((List.range K).foldl (fun best j => if g j ≤ X then j else best) 0 + 1) := by
    let j := (List.range K).foldl (fun best j => if g j ≤ X then j else best) 0
    have hj_lt := hb_lt (by omega)
    change X < g (j + 1)
    by_cases hjK : j + 1 < K
    · exact hb_gt (j + 1) (Nat.lt_succ_self j) hjK
    · have : j + 1 = K := by omega
      rw [this]; exact hK_gt
  exact ⟨hb_lt (by omega), hb_X, hsucc⟩

private theorem twoPow_mul_odd_inj {a₁ b₁ a₂ b₂ : Nat}
    (ho₁ : b₁ % 2 = 1) (ho₂ : b₂ % 2 = 1)
    (heq : b₁ * 2 ^ a₁ = b₂ * 2 ^ a₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | zero =>
    cases a₂ with
    | zero => simp at heq; exact ⟨rfl, heq⟩
    | succ a₂ =>
      rw [Nat.pow_zero, Nat.mul_one, Nat.pow_succ] at heq
      have h1 : b₂ * (2 ^ a₂ * 2) = 2 * (b₂ * 2 ^ a₂) := by ac_rfl
      rw [h1] at heq
      omega
  | succ a₁ ih =>
    cases a₂ with
    | zero =>
      rw [Nat.pow_zero, Nat.mul_one, Nat.pow_succ] at heq
      have h1 : b₁ * (2 ^ a₁ * 2) = 2 * (b₁ * 2 ^ a₁) := by ac_rfl
      rw [h1] at heq
      omega
    | succ a₂ =>
      rw [Nat.pow_succ 2 a₁, Nat.pow_succ 2 a₂] at heq
      have heq' : b₁ * 2 ^ a₁ = b₂ * 2 ^ a₂ := by
        have h1 : b₁ * (2 ^ a₁ * 2) = (b₁ * 2 ^ a₁) * 2 := by ac_rfl
        have h2 : b₂ * (2 ^ a₂ * 2) = (b₂ * 2 ^ a₂) * 2 := by ac_rfl
        rw [h1, h2] at heq
        omega
      obtain ⟨ha, hb⟩ := ih heq'
      exact ⟨by omega, hb⟩

/-- **Track K (`No-Go #22` Part 1): Antichain Size `24*|M_{M,K}| ≥ M`, Start Roots & Distinct `W_top(X)` Exits**. -/
theorem nogo22_antichain_and_top_window {K M : Nat} (hK : 7 ≤ K) (hM : 120 ≤ M) :
    let Y := M * 2 ^ K - 1
    let X := M * 3 ^ K - 2
    (topChannelAntichain M K).Nodup ∧ M ≤ 24 * (topChannelAntichain M K).length ∧
    (∀ m ∈ topChannelAntichain M K,
      Y ≤ exitStartMK m K ∧ exitStartMK m K ≤ (4 * Y - 4) / 3 ∧
      exitStartMK m K % 4 = 3 ∧ exitStartMK m K % 3 ≠ 0 ∧
      inWTop X (exitRootMK m M K) ∧ X < T (exitRootMK m M K)) ∧
    (∀ m₁ ∈ topChannelAntichain M K, ∀ m₂ ∈ topChannelAntichain M K,
      exitRootMK m₁ M K = exitRootMK m₂ M K → m₁ = m₂) := by
  have hnd : (topChannelAntichain M K).Nodup := s17_nodup_filter _ _ (List.nodup_range _)
  let cK := if K % 2 = 1 then 1 else 2
  let rK := if K % 2 = 1 then 1 else 5
  have hrK_mod : rK % 2 = 1 ∧ rK % 3 = cK ∧ rK < 6 := by
    dsimp only [cK, rK]; by_cases h : K % 2 = 1 <;> simp [h]
  let q := (M - 1) / 18
  let pick (a : Nat) : Nat := a + (rK + 6 - a % 6) % 6
  have hpick : ∀ a : Nat, a + 5 ≤ (4 * M - 4) / 3 → M ≤ a →
      pick a ∈ topChannelAntichain M K ∧ a ≤ pick a ∧ pick a ≤ a + 5 := by
    intro a ha_hi ha_lo
    have hlt : (rK + 6 - a % 6) % 6 < 6 := Nat.mod_lt _ (by decide)
    have hmod6 : pick a % 6 = rK := by
      dsimp only [pick]
      have ha6 := Nat.mod_lt a (by decide : 0 < 6)
      omega
    have hm_mem : pick a ∈ topChannelAntichain M K :=
      mem_topChannelAntichain_iff.mpr ⟨by dsimp only [pick]; omega, by dsimp only [pick]; omega, by omega, by omega⟩
    exact ⟨hm_mem, by dsimp only [pick]; omega, by dsimp only [pick]; omega⟩
  let witnesses := (List.range q).map (fun i => pick (M + 6 * i))
  have hlen_w : witnesses.length = q := by simp [witnesses]
  have hsub_w : ∀ z ∈ witnesses, z ∈ topChannelAntichain M K := by
    intro z hz
    dsimp only [witnesses] at hz
    rw [List.mem_map] at hz
    rcases hz with ⟨i, hi_mem, rfl⟩
    have hi : i < q := List.mem_range.mp hi_mem
    have hhi : (M + 6 * i) + 5 ≤ (4 * M - 4) / 3 := by
      have : 18 * q ≤ M - 1 := by dsimp only [q]; omega
      omega
    exact (hpick (M + 6 * i) hhi (by omega)).1
  have hnd_w : witnesses.Nodup := by
    dsimp only [witnesses]
    suffices hs : ∀ t : Nat, ((List.range t).map (fun i => pick (M + 6 * i))).Nodup ∧
        ∀ z ∈ (List.range t).map (fun i => pick (M + 6 * i)), M ≤ z ∧ z < M + 6 * t from
      (hs q).1
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      rw [List.range_succ, List.map_append]
      have hsingle : [t].map (fun i => pick (M + 6 * i)) = [pick (M + 6 * t)] := rfl
      rw [hsingle]
      have hlt : (rK + 6 - (M + 6 * t) % 6) % 6 < 6 := Nat.mod_lt _ (by decide)
      have hb_lo : M + 6 * t ≤ pick (M + 6 * t) := by dsimp only [pick]; omega
      have hb_hi : pick (M + 6 * t) < M + 6 * (t + 1) := by dsimp only [pick]; omega
      refine ⟨s17_nodup_append iht.1 (by simp [List.Nodup]) fun z hz hmem => ?_, fun z hz => ?_⟩
      · have hz_lt := (iht.2 z hz).2
        simp only [List.mem_singleton] at hmem
        omega
      · rcases List.mem_append.mp hz with hz1 | hz2
        · have := iht.2 z hz1; omega
        · simp only [List.mem_singleton] at hz2; subst hz2; omega
  have hle_len := s17_nodup_sublist_len_le witnesses (topChannelAntichain M K) hnd_w hsub_w
  have h24 : M ≤ 24 * q := by dsimp only [q]; omega
  have hcard : M ≤ 24 * (topChannelAntichain M K).length :=
    Nat.le_trans h24 (Nat.mul_le_mul_left 24 (by rw [← hlen_w]; exact hle_len))
  refine ⟨hnd, hcard, ?_, ?_⟩
  · intro m hm
    obtain ⟨hmM, hm_hi, hm_odd, hm_mod3⟩ := mem_topChannelAntichain_iff.mp hm
    have h2K_ge : 128 ≤ 2 ^ K := by
      have hk : K = (K - 7) + 7 := by omega
      rw [hk, Nat.pow_add]
      have : 1 ≤ 2 ^ (K - 7) := Nat.pow_pos (by decide)
      have h27 : 2 ^ 7 = 128 := by decide
      rw [h27]; omega
    have h2K_4 : 2 ^ K % 4 = 0 := by
      have hk : K = (K - 2) + 2 := by omega
      rw [hk, Nat.pow_add]
      have h22 : 2 ^ 2 = 4 := by decide
      rw [h22]; omega
    have h2K_mod3 : (m * 2 ^ K) % 3 = 2 := by
      have hpow3 : ∀ t : Nat, 2 ^ t % 3 = if t % 2 = 0 then 1 else 2 := by
        intro t
        induction t with
        | zero => decide
        | succ t iht =>
          rw [Nat.pow_succ, Nat.mul_mod (2 ^ t) 2 3]
          by_cases hpar : t % 2 = 0
          · have hpar1 : (t + 1) % 2 ≠ 0 := by omega
            simp only [if_pos hpar, if_neg hpar1] at iht ⊢
            rw [iht]
          · have hpar1 : (t + 1) % 2 = 0 := by omega
            simp only [if_neg hpar, if_pos hpar1] at iht ⊢
            rw [iht]
      have h2m := hpow3 K
      have hm_eq := Nat.mul_mod m (2 ^ K) 3
      by_cases hkpar : K % 2 = 1
      · simp [hkpar] at hm_mod3 h2m
        rw [hm_mod3, h2m] at hm_eq
        exact hm_eq
      · have hk0 : K % 2 = 0 := by omega
        simp [hkpar, hk0] at hm_mod3 h2m
        rw [hm_mod3, h2m] at hm_eq
        exact hm_eq
    have hbm_lo : M * 2 ^ K - 1 ≤ exitStartMK m K := by
      unfold exitStartMK
      have : M * 2 ^ K ≤ m * 2 ^ K := Nat.mul_le_mul_right _ hmM
      omega
    have hbm_hi : exitStartMK m K ≤ (4 * (M * 2 ^ K - 1) - 4) / 3 := by
      unfold exitStartMK
      have h3m : 3 * m ≤ 4 * M - 4 := by omega
      have hmul : 3 * (m * 2 ^ K) ≤ (4 * M - 4) * 2 ^ K := by
        calc 3 * (m * 2 ^ K) = (3 * m) * 2 ^ K := by ac_rfl
          _ ≤ (4 * M - 4) * 2 ^ K := Nat.mul_le_mul_right _ h3m
      have h4M : (4 * M - 4) * 2 ^ K + 4 * 2 ^ K = 4 * M * 2 ^ K := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h4Ma : 4 * M * 2 ^ K = 4 * (M * 2 ^ K) := by ac_rfl
      rw [h4Ma] at h4M
      omega
    have hbm_4 : exitStartMK m K % 4 = 3 := by
      unfold exitStartMK
      have h1 : 1 ≤ m * 2 ^ K := Nat.mul_pos (by omega) (by omega)
      have h2 := Nat.mul_mod m (2 ^ K) 4
      rw [h2K_4, Nat.mul_zero] at h2
      omega
    have hbm_3 : exitStartMK m K % 3 ≠ 0 := by
      unfold exitStartMK
      have h1 : 1 ≤ m * 2 ^ K := Nat.mul_pos (by omega) (by omega)
      omega
    obtain ⟨hj_lt, hj_le, hj_gt⟩ := exitJMK_spec hK hM hm
    let j := exitJMK m M K
    let u := exitRootMK m M K
    have hu_eq : u = m * 3 ^ j * 2 ^ (K - j) - 1 := rfl
    have hsub_kj : K - j = (K - (j + 1)) + 1 := by omega
    have hu_odd : u % 2 = 1 := by
      rw [hu_eq, hsub_kj, Nat.pow_succ]
      have hpos : 1 ≤ m * 3 ^ j * 2 ^ (K - (j + 1)) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (s17_pow3_pos j)) (Nat.pow_pos (by decide))
      have ha : m * 3 ^ j * (2 ^ (K - (j + 1)) * 2) = 2 * (m * 3 ^ j * 2 ^ (K - (j + 1))) := by ac_rfl
      rw [ha]; omega
    have hTu_eq : T u = m * 3 ^ (j + 1) * 2 ^ (K - (j + 1)) - 1 := by
      have hi1 := run1_iterT_eq m K (by omega) j (by omega)
      have hi2 := run1_iterT_eq m K (by omega) (j + 1) (by omega)
      have hT : T (iterT j (m * 2 ^ K - 1)) = iterT (j + 1) (m * 2 ^ K - 1) := by
        clear hi1 hi2
        have hsuc : ∀ t x : Nat, iterT (t + 1) x = T (iterT t x) := by
          intro t; induction t with | zero => intro _; rfl | succ t iht => intro x; exact iht (T x)
        exact (hsuc j (m * 2 ^ K - 1)).symm
      rw [← hT, hi1] at hi2
      exact hi2
    have hTu_gt : M * 3 ^ K - 2 < T u := by rw [hTu_eq]; exact hj_gt
    have hu_Tu : T u = (3 * u + 1) / 2 := by
      unfold T
      have hne : u % 2 ≠ 0 := by omega
      simp only [if_neg hne]
    have hTu3 : M * 3 ^ K - 2 < (3 * u + 1) / 2 := by rw [← hu_Tu]; exact hTu_gt
    have hu_wtop : inWTop (M * 3 ^ K - 2) u := ⟨by omega, hj_le, hu_odd⟩
    exact ⟨hbm_lo, hbm_hi, hbm_4, hbm_3, hu_wtop, hTu_gt⟩
  · intro m₁ hm₁ m₂ hm₂ heq
    obtain ⟨hm₁_ge, _, hm₁_odd, _⟩ := mem_topChannelAntichain_iff.mp hm₁
    obtain ⟨hm₂_ge, _, hm₂_odd, _⟩ := mem_topChannelAntichain_iff.mp hm₂
    obtain ⟨hj₁_lt, _, _⟩ := exitJMK_spec hK hM hm₁
    obtain ⟨hj₂_lt, _, _⟩ := exitJMK_spec hK hM hm₂
    unfold exitRootMK at heq
    dsimp only at heq
    let j₁ := exitJMK m₁ M K
    let j₂ := exitJMK m₂ M K
    have hpos1 : 1 ≤ m₁ * 3 ^ j₁ * 2 ^ (K - j₁) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (s17_pow3_pos j₁)) (Nat.pow_pos (by decide))
    have hpos2 : 1 ≤ m₂ * 3 ^ j₂ * 2 ^ (K - j₂) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (s17_pow3_pos j₂)) (Nat.pow_pos (by decide))
    have heq_p1 : m₁ * 3 ^ j₁ * 2 ^ (K - j₁) = m₂ * 3 ^ j₂ * 2 ^ (K - j₂) := by
      dsimp only [j₁, j₂] at hpos1 hpos2 ⊢
      omega
    have ho1 : (m₁ * 3 ^ j₁) % 2 = 1 := by
      have := Nat.mul_mod m₁ (3 ^ j₁) 2
      rw [hm₁_odd, s17_pow3_odd j₁] at this
      exact this
    have ho2 : (m₂ * 3 ^ j₂) % 2 = 1 := by
      have := Nat.mul_mod m₂ (3 ^ j₂) 2
      rw [hm₂_odd, s17_pow3_odd j₂] at this
      exact this
    obtain ⟨hpow_eq, hmul_eq⟩ := twoPow_mul_odd_inj ho1 ho2 heq_p1
    have hj_eq : j₁ = j₂ := by omega
    rw [hj_eq] at hmul_eq
    have h3pos : 0 < 3 ^ j₂ := s17_pow3_pos j₂
    by_cases hm_eq : m₁ = m₂
    · exact hm_eq
    · by_cases hm_lt : m₁ < m₂
      · have := Nat.mul_lt_mul_of_pos_right hm_lt h3pos
        omega
      · have hm_gt : m₂ < m₁ := by omega
        have := Nat.mul_lt_mul_of_pos_right hm_gt h3pos
        omega

private theorem sLeakFree_basic {K M m : Nat} (hK : 7 ≤ K) (hM : 120 ≤ M)
    (hm : m ∈ topChannelAntichain M K) :
    let Y := M * 2 ^ K - 1
    let X := M * 3 ^ K - 2
    let u := exitRootMK m M K
    let b := exitStartMK m K
    let S := sLeakFree m M K
    Y ≤ u ∧ u ≤ X ∧ S.Nodup ∧ (∀ n, n ∈ S ↔ InSSyn u Y X n) ∧
    b ∈ S ∧ u ∈ S ∧ S ≠ [] ∧
    (∀ n ∈ S, Y ≤ n ∧ n ≤ X) ∧
    (∀ n ∈ S, T n ≤ X → T n ∈ S) ∧
    (∀ n ∈ S, inWTop X n ↔ n = u) ∧
    (∀ n ∈ S, 2 * n ≤ X → 2 * n ∈ S) ∧
    (∀ n ∈ S, n % 3 = 2 → (3 * Y + 2) / 2 ≤ n → (2 * n - 1) / 3 ∈ S) := by
  have hanti := nogo22_antichain_and_top_window hK hM
  obtain ⟨hbm_lo, _, _, _, ⟨hu_wtop_lo, hu_le, hu_odd⟩, hTu_gt⟩ := hanti.2.2.1 m hm
  obtain ⟨hmM, _, _, _⟩ := mem_topChannelAntichain_iff.mp hm
  obtain ⟨hj_lt, _, _⟩ := exitJMK_spec hK hM hm
  have h2K_ge : 128 ≤ 2 ^ K := by
    have hk : K = (K - 7) + 7 := by omega
    rw [hk, Nat.pow_add]
    have : 1 ≤ 2 ^ (K - 7) := Nat.pow_pos (by decide)
    have h27 : 2 ^ 7 = 128 := by decide
    rw [h27]; omega
  have hu_Y : M * 2 ^ K - 1 ≤ exitRootMK m M K := by
    unfold exitRootMK
    let j := exitJMK m M K
    have hrun := run1_iterT_eq m K (by omega) j (by omega)
    have hmono : ∀ t : Nat, t ≤ K → M * 2 ^ K - 1 ≤ m * 3 ^ t * 2 ^ (K - t) - 1 := by
      intro t
      induction t with
      | zero => intro _; simp; have := Nat.mul_le_mul_right (2 ^ K) hmM; omega
      | succ t iht =>
        intro htk
        have ih := iht (by omega)
        have hsub : K - t = (K - (t + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ 2 (K - (t + 1))] at ih
        rw [Nat.pow_succ 3 t]
        have hpos : 1 ≤ m * 3 ^ t * 2 ^ (K - (t + 1)) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (s17_pow3_pos t)) (Nat.pow_pos (by decide))
        have ha : m * 3 ^ t * (2 ^ (K - (t + 1)) * 2) = 2 * (m * 3 ^ t * 2 ^ (K - (t + 1))) := by ac_rfl
        have hb : m * (3 ^ t * 3) * 2 ^ (K - (t + 1)) = 3 * (m * 3 ^ t * 2 ^ (K - (t + 1))) := by ac_rfl
        rw [ha] at ih
        rw [hb]
        omega
    exact hmono j (by omega)
  obtain ⟨hS_nd, hS_iff⟩ := s17SSynList_spec hu_Y hu_le
  have hu_in : exitRootMK m M K ∈ sLeakFree m M K :=
    (hS_iff _).mpr (InSSyn.base hu_Y hu_le)
  have hS_ne : sLeakFree m M K ≠ [] := by
    intro hnil; rw [hnil] at hu_in; simp at hu_in
  have hb_syn : InSSyn (exitRootMK m M K) (M * 2 ^ K - 1) (M * 3 ^ K - 2) (exitStartMK m K) := by
    unfold exitStartMK exitRootMK
    let j := exitJMK m M K
    have hstep : ∀ t : Nat, t ≤ j →
        InSSyn (m * 3 ^ j * 2 ^ (K - j) - 1) (M * 2 ^ K - 1) (M * 3 ^ K - 2)
          (m * 3 ^ (j - t) * 2 ^ (K - (j - t)) - 1) := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [Nat.sub_zero]
        exact InSSyn.base hu_Y hu_le
      | succ t iht =>
        intro htj
        have ih := iht (by omega)
        let a := j - (t + 1)
        have ha_eq : j - t = a + 1 := by dsimp only [a]; omega
        rw [ha_eq] at ih
        let y := m * 3 ^ (a + 1) * 2 ^ (K - (a + 1)) - 1
        let q := m * 3 ^ a * 2 ^ (K - a) - 1
        have hsub : K - a = (K - (a + 1)) + 1 := by dsimp only [a]; omega
        have hpos : 1 ≤ m * 3 ^ a * 2 ^ (K - (a + 1)) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (s17_pow3_pos a)) (Nat.pow_pos (by decide))
        have h3a_3 : 3 ^ (a + 1) = 3 ^ a * 3 := Nat.pow_succ 3 a
        have h2a_2 : 2 ^ (K - a) = 2 ^ (K - (a + 1)) * 2 := by rw [hsub, Nat.pow_succ]
        have hy_def : y = 3 * (m * 3 ^ a * 2 ^ (K - (a + 1))) - 1 := by
          dsimp only [y]; rw [h3a_3]; ac_rfl
        have hq_def : q = 2 * (m * 3 ^ a * 2 ^ (K - (a + 1))) - 1 := by
          dsimp only [q]; rw [h2a_2]; ac_rfl
        have hymod : y % 3 = 2 := by rw [hy_def]; omega
        have hYq : M * 2 ^ K - 1 ≤ q := by
          dsimp only [q]
          have : m * 3 ^ a * 2 ^ (K - a) ≥ M * 2 ^ K := by
            have h1 : M * 2 ^ K ≤ m * 2 ^ K := Nat.mul_le_mul_right _ hmM
            have h2 : m * 2 ^ K ≤ m * 3 ^ a * 2 ^ (K - a) := by
              clear ih htj ha_eq y q hy_def hq_def hymod hsub h3a_3 h2a_2
              have haK : a ≤ K := by dsimp only [a]; omega
              clear hpos
              suffices hs : ∀ x : Nat, x ≤ K → m * 2 ^ K ≤ m * 3 ^ x * 2 ^ (K - x) from hs a haK
              intro x
              induction x with
              | zero => intro _; simp
              | succ x' ihx =>
                intro hxk
                have ihx' := ihx (by omega)
                have hs' : K - x' = (K - (x' + 1)) + 1 := by omega
                rw [hs', Nat.pow_succ 2 (K - (x' + 1))] at ihx'
                rw [Nat.pow_succ 3 x']
                have ha1 : m * 3 ^ x' * (2 ^ (K - (x' + 1)) * 2) = 2 * (m * 3 ^ x' * 2 ^ (K - (x' + 1))) := by ac_rfl
                have hb1 : m * (3 ^ x' * 3) * 2 ^ (K - (x' + 1)) = 3 * (m * 3 ^ x' * 2 ^ (K - (x' + 1))) := by ac_rfl
                rw [ha1] at ihx'
                rw [hb1]
                omega
            omega
          omega
        have hyceil : (3 * (M * 2 ^ K - 1) + 2) / 2 ≤ y := by
          rw [hy_def]; rw [hq_def] at hYq; omega
        have hq_eq : (2 * y - 1) / 3 = q := by rw [hy_def, hq_def]; omega
        have hres := InSSyn.predOdd ih hymod hyceil
        rw [hq_eq] at hres
        exact hres
    have hfin := hstep j (Nat.le_refl j)
    simpa [Nat.sub_self] using hfin
  have hb_in : exitStartMK m K ∈ sLeakFree m M K := (hS_iff _).mpr hb_syn
  refine ⟨hu_Y, hu_le, hS_nd, hS_iff, hb_in, hu_in, hS_ne, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hb := s17_inSSyn_bounds_and_path ((hS_iff n).mp hn)
    exact ⟨hb.1, hb.2.1⟩
  · intro n hn hTn
    have hsyn := (hS_iff n).mp hn
    cases hsyn with
    | base _ _ => exact absurd hTn (Nat.not_le_of_gt hTu_gt)
    | @double y hy _ => rw [T_even]; exact (hS_iff y).mpr hy
    | @predOdd y hy hymod _ =>
      let q := (2 * y - 1) / 3
      have h3q : 3 * q = 2 * y - 1 := by dsimp only [q]; omega
      have hq_odd : q % 2 = 1 := by omega
      have hTq : T q = y := by
        unfold T
        have hne : q % 2 ≠ 0 := by omega
        simp only [if_neg hne]
        omega
      rw [hTq]
      exact (hS_iff y).mpr hy
  · intro n hn
    constructor
    · intro ⟨hn_lo, hn_le, hn_odd⟩
      have hTn : M * 3 ^ K - 2 < T n := by
        unfold T
        have hne : n % 2 ≠ 0 := by omega
        simp only [if_neg hne]
        omega
      have hsyn := (hS_iff n).mp hn
      cases hsyn with
      | base _ _ => rfl
      | @double y hy h2y =>
        have hy_le := (s17_inSSyn_bounds_and_path hy).2.1
        rw [T_even] at hTn
        omega
      | @predOdd y hy hymod _ =>
        have hy_le := (s17_inSSyn_bounds_and_path hy).2.1
        let q := (2 * y - 1) / 3
        have h3q : 3 * q = 2 * y - 1 := by dsimp only [q]; omega
        have hq_odd : q % 2 = 1 := by omega
        have hTq : T q = y := by
          unfold T
          have hne : q % 2 ≠ 0 := by omega
          simp only [if_neg hne]
          omega
        rw [hTq] at hTn
        omega
    · intro hne
      subst hne
      exact ⟨hu_wtop_lo, hu_le, hu_odd⟩
  · intro n hn h2n
    exact (hS_iff (2 * n)).mpr (InSSyn.double ((hS_iff n).mp hn) h2n)
  · intro n hn hmod hceil
    exact (hS_iff ((2 * n - 1) / 3)).mpr (InSSyn.predOdd ((hS_iff n).mp hn) hmod hceil)

/-- **Track K (`No-Go #22` Part 2): Strict Zero-Leakage Forward Closure & Pairwise Disjointness**. -/
theorem nogo22_zero_leakage_and_disjoint {K M : Nat} (hK : 7 ≤ K) (hM : 120 ≤ M) :
    let Y := M * 2 ^ K - 1
    let X := M * 3 ^ K - 2
    (∀ m ∈ topChannelAntichain M K,
      (sLeakFree m M K).Nodup ∧ sLeakFree m M K ≠ [] ∧
      exitStartMK m K ∈ sLeakFree m M K ∧ exitRootMK m M K ∈ sLeakFree m M K ∧
      (∀ n ∈ sLeakFree m M K, Y ≤ n ∧ n ≤ X) ∧
      (∀ n ∈ sLeakFree m M K, T n ≤ X → T n ∈ sLeakFree m M K) ∧
      (∀ n ∈ sLeakFree m M K, inWTop X n ↔ n = exitRootMK m M K)) ∧
    (∀ m₁ ∈ topChannelAntichain M K, ∀ m₂ ∈ topChannelAntichain M K, ∀ n : Nat,
      n ∈ sLeakFree m₁ M K → n ∈ sLeakFree m₂ M K → m₁ = m₂) := by
  refine ⟨fun m hm => ?_, fun m₁ hm₁ m₂ hm₂ n hn₁ hn₂ => ?_⟩
  · have hb := sLeakFree_basic hK hM hm
    exact ⟨hb.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1⟩
  · have hb₁ := sLeakFree_basic hK hM hm₁
    have hb₂ := sLeakFree_basic hK hM hm₂
    have hanti := nogo22_antichain_and_top_window hK hM
    have hTu₁ := (hanti.2.2.1 m₁ hm₁).2.2.2.2.2
    have hTu₂ := (hanti.2.2.1 m₂ hm₂).2.2.2.2.2
    obtain ⟨_, _, t₁, ht₁_eq, ht₁_le⟩ := s17_inSSyn_bounds_and_path ((hb₁.2.2.2.1 n).mp hn₁)
    obtain ⟨_, _, t₂, ht₂_eq, ht₂_le⟩ := s17_inSSyn_bounds_and_path ((hb₂.2.2.2.1 n).mp hn₂)
    have hiter_succ : ∀ t x : Nat, iterT (t + 1) x = T (iterT t x) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t iht => intro x; exact iht (T x)
    have ht_eq : t₁ = t₂ := by
      by_cases hlt : t₁ < t₂
      · have hle := (ht₂_le (t₁ + 1) hlt).2
        rw [hiter_succ t₁ n, ht₁_eq] at hle
        omega
      · by_cases hgt : t₂ < t₁
        · have hle := (ht₁_le (t₂ + 1) hgt).2
          rw [hiter_succ t₂ n, ht₂_eq] at hle
          omega
        · omega
    have hu_eq : exitRootMK m₁ M K = exitRootMK m₂ M K := by
      rw [← ht₁_eq, ht_eq, ht₂_eq]
    exact hanti.2.2.2 m₁ hm₁ m₂ hm₂ hu_eq

private theorem upChild_in_inSSyn {u Y X m : Nat} (hm2 : 2 ≤ m) (hY : Y ≤ m) (hm3 : m % 3 ≠ 0)
    (hin : InSSyn u Y X m) (b : Bool)
    (hq_le : (if b then upChild0 m else upChild1 m) ≤ (2 * X - 1) / 3) :
    InSSyn u Y X (if b then upChild0 m else upChild1 m) := by
  let q := if b then upChild0 m else upChild1 m
  change InSSyn u Y X q
  have hinv := upChild_invariants hm2 hm3
  have hq_gt : m < q := by
    dsimp only [q]
    cases b
    · exact Nat.lt_trans hinv.1 hinv.2.1
    · exact hinv.1
  have hq_odd : q % 2 = 1 := by
    dsimp only [q]
    cases b
    · exact hinv.2.2.2.1
    · exact hinv.2.2.1
  obtain ⟨s, hs2, hiter, heven, _⟩ := upChild_forward_orbit hm2 hm3 b
  change iterT s q = m at hiter
  change ∀ j, 1 ≤ j → j < s → iterT j q % 2 = 0 at heven
  have hiter_succ : ∀ t x : Nat, iterT (t + 1) x = T (iterT t x) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t iht => intro x; exact iht (T x)
  have hT1_le : iterT 1 q ≤ X := by
    change T q ≤ X
    unfold T
    have hne : q % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    omega
  have hhalf : ∀ j : Nat, 1 ≤ j → j < s →
      iterT j q = 2 * iterT (j + 1) q ∧ iterT (j + 1) q ≤ iterT j q := by
    intro j hj1 hjs
    have hev := heven j hj1 hjs
    rw [hiter_succ]
    unfold T
    simp only [hev, ↓reduceIte]
    omega
  have hle_X : ∀ j : Nat, 1 ≤ j → j ≤ s → iterT j q ≤ X := by
    intro j hj1 hjs
    have hd_spec : ∀ d : Nat, 1 + d ≤ s → iterT (1 + d) q ≤ X := by
      intro d
      induction d with
      | zero => intro _; simpa using hT1_le
      | succ d ihd =>
        intro h1d
        have ih := ihd (by omega)
        have hstep := (hhalf (1 + d) (by omega) (by omega)).2
        have hadd : 1 + (d + 1) = (1 + d) + 1 := by omega
        rw [hadd]
        omega
    have hjeq : j = 1 + (j - 1) := by omega
    rw [hjeq]
    exact hd_spec (j - 1) (by omega)
  have hin_all : ∀ k : Nat, k < s → InSSyn u Y X (iterT (s - k) q) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hiter]
      exact hin
    | succ k ihk =>
      intro hks
      have ih := ihk (by omega)
      let j := s - (k + 1)
      have hj_succ : s - k = j + 1 := by dsimp only [j]; omega
      rw [hj_succ] at ih
      have hh := (hhalf j (by omega) (by omega)).1
      have h2_le : 2 * iterT (j + 1) q ≤ X := by
        rw [← hh]
        exact hle_X j (by omega) (by omega)
      rw [hh]
      exact InSSyn.double ih h2_le
  have hin1 : InSSyn u Y X (iterT 1 q) := by
    have hs1 : s - (s - 1) = 1 := by omega
    have h := hin_all (s - 1) (by omega)
    rw [hs1] at h
    exact h
  have hTq : iterT 1 q = (3 * q + 1) / 2 := by
    change T q = _
    unfold T
    have hne : q % 2 ≠ 0 := by omega
    simp [hne]
  have h2Tq : 2 * iterT 1 q = 3 * q + 1 := by rw [hTq]; omega
  have hmod3 : iterT 1 q % 3 = 2 := by omega
  have hceil : (3 * Y + 2) / 2 ≤ iterT 1 q := by omega
  have hpred : (2 * iterT 1 q - 1) / 3 = q := by omega
  have hres := InSSyn.predOdd hin1 hmod3 hceil
  rw [hpred] at hres
  exact hres

private theorem upBranchBudget_in_inSSyn {u Y X : Nat} (hY120 : 120 ≤ Y) :
    ∀ B m : Nat, 1 ≤ B → Y ≤ m → m % 2 = 1 → m % 3 ≠ 0 →
      InSSyn u Y X m → m * B ≤ (2 * X - 1) / 3 →
      ∀ z ∈ upBranchBudget m B, InSSyn u Y X z := by
  intro B
  induction B using Nat.strongRecOn with
  | ind B ih =>
    intro m hB hYm hmodd hm3 hin hmB z hz
    by_cases hB43 : B < 43
    · have hB0 : B ≠ 0 := by omega
      have hdef : upBranchBudget m B = [m] := by
        rw [upBranchBudget]; simp [hB0, hB43]
      rw [hdef, List.mem_singleton] at hz
      subst hz
      exact hin
    · have hB0 : B ≠ 0 := by omega
      have hdef : upBranchBudget m B =
          upBranchBudget (upChild0 m) (B / 11) ++ upBranchBudget (upChild1 m) (B / 43) := by
        rw [upBranchBudget]; simp [hB0, hB43]
      rw [hdef, List.mem_append] at hz
      have hm2 : 2 ≤ m := by omega
      have hinv := upChild_invariants hm2 hm3
      rcases hz with hz0 | hz1
      · have hlt : B / 11 < B := Nat.div_lt_self (by omega) (by decide)
        have hB1 : 1 ≤ B / 11 := by omega
        have hmB0 : upChild0 m * (B / 11) ≤ (2 * X - 1) / 3 := by
          calc upChild0 m * (B / 11)
              ≤ (11 * m) * (B / 11) := Nat.mul_le_mul_right _ hinv.2.2.2.2.2.2.1
            _ = m * (11 * (B / 11)) := by ac_rfl
            _ ≤ m * B := Nat.mul_le_mul_left m (Nat.mul_div_le B 11)
            _ ≤ (2 * X - 1) / 3 := hmB
        have hq0_le : upChild0 m ≤ (2 * X - 1) / 3 := by
          have : upChild0 m ≤ upChild0 m * (B / 11) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        exact ih (B / 11) hlt (upChild0 m) hB1 (by omega) hinv.2.2.1 hinv.2.2.2.2.1
          (upChild_in_inSSyn hm2 hYm hm3 hin true hq0_le) hmB0 z hz0
      · have hlt : B / 43 < B := Nat.div_lt_self (by omega) (by decide)
        have hB1 : 1 ≤ B / 43 := by omega
        have hmB1 : upChild1 m * (B / 43) ≤ (2 * X - 1) / 3 := by
          calc upChild1 m * (B / 43)
              ≤ (43 * m) * (B / 43) := Nat.mul_le_mul_right _ hinv.2.2.2.2.2.2.2.1
            _ = m * (43 * (B / 43)) := by ac_rfl
            _ ≤ m * B := Nat.mul_le_mul_left m (Nat.mul_div_le B 43)
            _ ≤ (2 * X - 1) / 3 := hmB
        have hq1_le : upChild1 m ≤ (2 * X - 1) / 3 := by
          have : upChild1 m ≤ upChild1 m * (B / 43) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        exact ih (B / 43) hlt (upChild1 m) hB1 (by omega) hinv.2.2.2.1 hinv.2.2.2.2.2.1
          (upChild_in_inSSyn hm2 hYm hm3 hin false hq1_le) hmB1 z hz1

/-- **Track K (`No-Go #22` Part 3): Minimal Zero-Leakage Witness `S^*_lf`, `upBranchBudget` Containment & `o(X)` Ceiling**. -/
theorem nogo22_sublinear_leakfree_witness {K M : Nat} (hK : 7 ≤ K) (hM : 120 ≤ M) :
    let Y := M * 2 ^ K - 1
    let X := M * 3 ^ K - 2
    ∃ mStar ∈ topChannelAntichain M K, ∃ SStar : List Nat,
      SStar = sLeakFree mStar M K ∧
      SStar.Nodup ∧ SStar ≠ [] ∧
      exitStartMK mStar K ∈ SStar ∧ exitRootMK mStar M K ∈ SStar ∧
      (∀ n ∈ SStar, Y ≤ n ∧ n ≤ X) ∧
      (∀ n ∈ SStar, T n ≤ X → T n ∈ SStar) ∧
      (∀ n ∈ SStar, inWTop X n ↔ n = exitRootMK mStar M K) ∧
      (∀ n ∈ SStar, 2 * n ≤ X → 2 * n ∈ SStar) ∧
      (∀ n ∈ SStar, n % 3 = 2 → (3 * Y + 2) / 2 ≤ n → (2 * n - 1) / 3 ∈ SStar) ∧
      (∀ z ∈ upBranchBudget (exitStartMK mStar K) ((2 * X - 1) / (3 * exitStartMK mStar K)), z ∈ SStar) ∧
      ((2 * X - 1) / (3 * exitStartMK mStar K) + 1) ^ 11 ≤ 43 ^ 11 * SStar.length ^ 49 ∧
      SStar.length * M ≤ 24 * X ∧
      (M = 3 ^ K → SStar.length ^ 2 < 576 * (X + 2)) := by
  obtain ⟨hM_nd, hM_card, hanti_m_all, _⟩ := nogo22_antichain_and_top_window hK hM
  have hM_ne : topChannelAntichain M K ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil, Nat.mul_zero] at hM_card
    omega
  have hex_min : ∀ ms : List Nat, ms ≠ [] →
      ∃ mStar ∈ ms, ∀ m ∈ ms, (sLeakFree mStar M K).length ≤ (sLeakFree m M K).length := by
    intro ms hne
    induction ms with
    | nil => exact absurd rfl hne
    | cons a rest ih =>
      cases rest with
      | nil => exact ⟨a, List.mem_cons_self _ _, fun m hm => by simp at hm; subst hm; exact Nat.le_refl _⟩
      | cons a' rest' =>
        obtain ⟨m', hm'_mem, hm'_min⟩ := ih (by simp)
        by_cases hle : (sLeakFree a M K).length ≤ (sLeakFree m' M K).length
        · refine ⟨a, List.mem_cons_self _ _, fun m hm => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hm_rest
          · exact Nat.le_refl _
          · exact Nat.le_trans hle (hm'_min m hm_rest)
        · refine ⟨m', List.mem_cons_of_mem _ hm'_mem, fun m hm => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hm_rest
          · omega
          · exact hm'_min m hm_rest
  obtain ⟨mStar, hmStar_mem, hmStar_min⟩ := hex_min (topChannelAntichain M K) hM_ne
  let Y := M * 2 ^ K - 1
  let X := M * 3 ^ K - 2
  let SStar := sLeakFree mStar M K
  have hY120 : 120 ≤ Y := by
    have h2K_ge : 128 ≤ 2 ^ K := by
      have hk : K = (K - 7) + 7 := by omega
      rw [hk, Nat.pow_add]
      have : 1 ≤ 2 ^ (K - 7) := Nat.pow_pos (by decide)
      have h27 : 2 ^ 7 = 128 := by decide
      rw [h27]; omega
    have hmul : 120 * 128 ≤ M * 2 ^ K := Nat.mul_le_mul hM h2K_ge
    dsimp only [Y]; omega
  have hsum_le : (topChannelAntichain M K).length * SStar.length ≤ X - Y + 1 := by
    have h1 : (topChannelAntichain M K).length * SStar.length ≤
        (topChannelAntichain M K).foldl (fun acc m => acc + (sLeakFree m M K).length) 0 := by
      suffices hs : ∀ ms : List Nat, (∀ m ∈ ms, SStar.length ≤ (sLeakFree m M K).length) →
          ms.length * SStar.length ≤ ms.foldl (fun acc m => acc + (sLeakFree m M K).length) 0 from
        hs (topChannelAntichain M K) (fun m hm => hmStar_min m hm)
      intro ms hms
      have hfold_shift : ∀ (xs : List Nat) (a : Nat),
          xs.foldl (fun acc m => acc + (sLeakFree m M K).length) a =
            a + xs.foldl (fun acc m => acc + (sLeakFree m M K).length) 0 := by
        intro xs a
        induction xs generalizing a with
        | nil => simp
        | cons m xs ihx => simp only [List.foldl_cons]; rw [ihx (a + _), ihx (0 + _)]; omega
      induction ms with
      | nil => simp
      | cons m ms ih =>
        simp only [List.length_cons, List.foldl_cons, Nat.zero_add, Nat.succ_mul]
        rw [hfold_shift ms _]
        have := hms m (List.mem_cons_self _ _)
        have := ih (fun z hz => hms z (List.mem_cons_of_mem _ hz))
        omega
    let unionList := (topChannelAntichain M K).flatMap (fun m => sLeakFree m M K)
    have hunion_len : unionList.length =
        (topChannelAntichain M K).foldl (fun acc m => acc + (sLeakFree m M K).length) 0 := by
      dsimp only [unionList]
      have hfold_shift : ∀ (xs : List Nat) (a : Nat),
          xs.foldl (fun acc m => acc + (sLeakFree m M K).length) a =
            a + xs.foldl (fun acc m => acc + (sLeakFree m M K).length) 0 := by
        intro xs a
        induction xs generalizing a with
        | nil => simp
        | cons m xs ihx => simp only [List.foldl_cons]; rw [ihx (a + _), ihx (0 + _)]; omega
      clear h1 hmStar_min hM_ne hM_card hmStar_mem
      induction (topChannelAntichain M K) with
      | nil => simp
      | cons m ms ih =>
        change (sLeakFree m M K ++ ms.flatMap (fun m => sLeakFree m M K)).length =
          (m :: ms).foldl (fun acc m => acc + (sLeakFree m M K).length) 0
        rw [List.length_append, ih, List.foldl_cons, Nat.zero_add,
          hfold_shift ms (sLeakFree m M K).length, Nat.add_comm]
    have hdisj_all := (nogo22_zero_leakage_and_disjoint hK hM).2
    have hunion_nd : unionList.Nodup := by
      dsimp only [unionList]
      clear h1 hunion_len hmStar_min hM_ne hM_card hmStar_mem
      suffices hs : ∀ ms : List Nat, ms.Nodup → (∀ m ∈ ms, m ∈ topChannelAntichain M K) →
          (ms.flatMap (fun m => sLeakFree m M K)).Nodup from
        hs (topChannelAntichain M K) hM_nd (fun _ h => h)
      intro ms hnd_m hsub_m
      induction ms with
      | nil => simp
      | cons m ms ih =>
        rw [List.Nodup, List.pairwise_cons] at hnd_m
        have hm_mem := hsub_m m (List.mem_cons_self _ _)
        have hnd_sm := (sLeakFree_basic hK hM hm_mem).2.2.1
        have hih := ih hnd_m.2 (fun z hz => hsub_m z (List.mem_cons_of_mem _ hz))
        change (sLeakFree m M K ++ ms.flatMap (fun m => sLeakFree m M K)).Nodup
        apply s17_nodup_append hnd_sm hih
        intro z hz_sm hz_rest
        rw [List.mem_flatMap] at hz_rest
        rcases hz_rest with ⟨m', hm'_mem, hz_sm'⟩
        have hm'_in := hsub_m m' (List.mem_cons_of_mem _ hm'_mem)
        have heq_mm' := hdisj_all m hm_mem m' hm'_in z hz_sm hz_sm'
        exact hnd_m.1 m' hm'_mem heq_mm'
    have hunion_sub : ∀ z ∈ unionList, z ∈ (List.range (X - Y + 1)).map (fun i => Y + i) := by
      intro z hz
      dsimp only [unionList] at hz
      rw [List.mem_flatMap] at hz
      rcases hz with ⟨m, hm, hz_m⟩
      have hb := (sLeakFree_basic hK hM hm).2.2.2.2.2.2.2.1 z hz_m
      rw [List.mem_map]
      exact ⟨z - Y, List.mem_range.mpr (by omega), by omega⟩
    have hunion_le : unionList.length ≤ X - Y + 1 := by
      let box := (List.range (X - Y + 1)).map (fun i => Y + i)
      have hle := s17_nodup_sublist_len_le unionList box hunion_nd hunion_sub
      simpa [box, List.length_map, List.length_range] using hle
    omega
  have hceil : SStar.length * M ≤ 24 * X := by
    have h23 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
    have hYX : Y ≤ X := by
      dsimp only [Y, X]
      have hgap := pow_gap_K7 hK
      have h23' : 2 ^ K + 1 ≤ 3 ^ K := by omega
      have h1 : M * (2 ^ K + 1) ≤ M * 3 ^ K := Nat.mul_le_mul_left M h23'
      rw [Nat.mul_add, Nat.mul_one] at h1
      have hpos : 1 ≤ M * 2 ^ K := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
      omega
    have h1 : SStar.length * M ≤ SStar.length * (24 * (topChannelAntichain M K).length) :=
      Nat.mul_le_mul_left _ hM_card
    have h2 : SStar.length * (24 * (topChannelAntichain M K).length) =
        24 * ((topChannelAntichain M K).length * SStar.length) := by ac_rfl
    have h3 : 24 * ((topChannelAntichain M K).length * SStar.length) ≤ 24 * (X - Y + 1) :=
      Nat.mul_le_mul_left 24 hsum_le
    omega
  have hb := sLeakFree_basic hK hM hmStar_mem
  have hanti_m := hanti_m_all mStar hmStar_mem
  let bStar := exitStartMK mStar K
  let Beff := (2 * X - 1) / (3 * bStar)
  have h3b_le_X : 3 * bStar ≤ 2 * X - 1 := by
    have h23_K : 4 * 2 ^ K ≤ 2 * 3 ^ K := by
      have haux : ∀ n : Nat, 7 ≤ n → 4 * 2 ^ n ≤ 2 * 3 ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ k ihk =>
          by_cases hk : 7 ≤ k
          · have hk1 := ihk hk
            have h2a : 4 * 2 ^ (k + 1) = 2 * (4 * 2 ^ k) := by rw [Nat.pow_succ 2 k]; ac_rfl
            have h3a : 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by rw [Nat.pow_succ 3 k]; ac_rfl
            rw [h2a, h3a]
            omega
          · have hk6 : k = 6 := by omega
            subst hk6; decide
      exact haux K hK
    have h4Y : 4 * Y ≤ 4 * M * 2 ^ K - 4 := by
      dsimp only [Y]
      let p := M * 2 ^ K
      have hpos : 1 ≤ p := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
      have ha : 4 * (p - 1) = 4 * p - 4 := by omega
      have hb' : 4 * p = 4 * M * 2 ^ K := by dsimp only [p]; ac_rfl
      omega
    have hM23 : 4 * M * 2 ^ K ≤ 2 * M * 3 ^ K := by
      have ha : 4 * M * 2 ^ K = M * (4 * 2 ^ K) := by ac_rfl
      have hb' : 2 * M * 3 ^ K = M * (2 * 3 ^ K) := by ac_rfl
      rw [ha, hb']
      exact Nat.mul_le_mul_left M h23_K
    have hX2 : 2 * X = 2 * M * 3 ^ K - 4 := by
      dsimp only [X]
      let q := M * 3 ^ K
      have hpos : 2 ≤ q := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right M (s17_pow3_pos K))
      have ha : 2 * (q - 2) = 2 * q - 4 := by omega
      have hb' : 2 * q = 2 * M * 3 ^ K := by dsimp only [q]; ac_rfl
      omega
    have h3b_4Y : 3 * bStar ≤ 4 * Y - 4 := by
      have h1 : 3 * bStar ≤ 3 * ((4 * Y - 4) / 3) := Nat.mul_le_mul_left 3 hanti_m.2.1
      have h2 : 3 * ((4 * Y - 4) / 3) ≤ 4 * Y - 4 := by omega
      omega
    omega
  have hBeff_pos : 1 ≤ Beff := by
    dsimp only [Beff]
    rw [Nat.le_div_iff_mul_le (by omega), Nat.one_mul]
    exact h3b_le_X
  have hBeff_mul : bStar * Beff ≤ (2 * X - 1) / 3 := by
    have h1 : 3 * (bStar * Beff) = Beff * (3 * bStar) := by ac_rfl
    have h2 : Beff * (3 * bStar) ≤ 2 * X - 1 := Nat.div_mul_le_self (2 * X - 1) (3 * bStar)
    omega
  have hbStar_syn : InSSyn (exitRootMK mStar M K) Y X bStar :=
    (hb.2.2.2.1 bStar).mp hb.2.2.2.2.1
  have hbStar_odd : bStar % 2 = 1 := by have := hanti_m.2.2.1; omega
  have hbStar_mod3 : bStar % 3 ≠ 0 := hanti_m.2.2.2.1
  have hup_syn : ∀ z ∈ upBranchBudget bStar Beff, InSSyn (exitRootMK mStar M K) Y X z :=
    upBranchBudget_in_inSSyn hY120 Beff bStar hBeff_pos hanti_m.1 hbStar_odd hbStar_mod3 hbStar_syn hBeff_mul
  have hup_sub : ∀ z ∈ upBranchBudget bStar Beff, z ∈ SStar := fun z hz =>
    (hb.2.2.2.1 z).mpr (hup_syn z hz)
  have hup_nd : (upBranchBudget bStar Beff).Nodup :=
    (upBranchBudget_props (Y := 0) Beff bStar hBeff_pos (by omega) hbStar_odd hbStar_mod3
      (fun _ => Nat.zero_le _)).1
  have hup_len_le : (upBranchBudget bStar Beff).length ≤ SStar.length :=
    s17_nodup_sublist_len_le (upBranchBudget bStar Beff) SStar hup_nd hup_sub
  have hmink := upBranchBudget_nat_bound bStar Beff hBeff_pos
  have hmink_S : (Beff + 1) ^ 11 ≤ 43 ^ 11 * SStar.length ^ 49 :=
    Nat.le_trans hmink (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hup_len_le 49))
  refine ⟨mStar, hmStar_mem, SStar, rfl, hb.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2, hup_sub, hmink_S, hceil, ?_⟩
  · intro hM3
    have hX2 : X + 2 = M * M := by
      dsimp only [X]
      have hpos : 1 ≤ M * 3 ^ K := Nat.mul_pos (by omega) (s17_pow3_pos K)
      have hm_eq : M * 3 ^ K = M * M := by conv => lhs; rhs; rw [← hM3]
      rw [hm_eq] at hpos ⊢
      omega
    have hlt : SStar.length * M < 24 * (M * M) := by omega
    have hlt1 : SStar.length < 24 * M := by
      by_cases h : SStar.length < 24 * M
      · exact h
      · have hge : 24 * M ≤ SStar.length := by omega
        have hm := Nat.mul_le_mul_right M hge
        have : 24 * (M * M) ≤ SStar.length * M := by
          calc 24 * (M * M) = (24 * M) * M := by ac_rfl
            _ ≤ SStar.length * M := hm
        omega
    have hsq : SStar.length * SStar.length < (24 * M) * (24 * M) := by
      have hpos_M : 0 < 24 * M := by omega
      by_cases h0 : SStar.length = 0
      · rw [h0, Nat.zero_mul]
        exact Nat.mul_pos hpos_M hpos_M
      · have hpos_S : 0 < SStar.length := Nat.pos_of_ne_zero h0
        have ha : SStar.length * SStar.length < SStar.length * (24 * M) :=
          Nat.mul_lt_mul_of_pos_left hlt1 hpos_S
        have hb' : SStar.length * (24 * M) < (24 * M) * (24 * M) :=
          Nat.mul_lt_mul_of_pos_right hlt1 hpos_M
        exact Nat.lt_trans ha hb'
    have hpow : SStar.length ^ 2 = SStar.length * SStar.length := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have hrhs : (24 * M) * (24 * M) = 576 * (M * M) := by ac_rfl
    change SStar.length ^ 2 < 576 * (X + 2)
    rw [hX2]
    rw [← hpow, hrhs] at hsq
    exact hsq

/-! ## Section 6: `No-Go #23` (`45L` — Positive-Entropy Finite-Prefix Realization & Scale Separation, REPAIRED) -/

private def nthBool : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => nthBool bs n

private theorem nthBool_append_left {u v : List Bool} {i : Nat} (hi : i < u.length) :
    nthBool (u ++ v) i = nthBool u i := by
  induction u generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (by simpa using Nat.lt_of_succ_lt_succ hi)

private theorem nthBool_append_right {u v : List Bool} {i : Nat} (hi : u.length ≤ i) :
    nthBool (u ++ v) i = nthBool v (i - u.length) := by
  induction u generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ k =>
      have hk : xs.length ≤ k := by simpa using Nat.le_of_succ_le_succ hi
      simpa [nthBool] using ih hk

private def countOnes : List Bool → Nat
  | [] => 0
  | true :: bs => countOnes bs + 1
  | false :: bs => countOnes bs

private theorem countOnes_append (u v : List Bool) :
    countOnes (u ++ v) = countOnes u + countOnes v := by
  induction u with
  | nil => simp [countOnes]
  | cons x xs ih => cases x <;> simp [countOnes, ih] <;> omega

private theorem s17_take_append (u v : List Bool) (t : Nat) :
    (u ++ v).take t = u.take t ++ v.take (t - u.length) := by
  induction u generalizing t with
  | nil => simp
  | cons x xs ih =>
    cases t with
    | zero => simp
    | succ k => simp [ih k, Nat.succ_sub_succ_eq_sub]

private theorem s17_take_add (w : List Bool) (a b : Nat) :
    w.take (a + b) = w.take a ++ (w.drop a).take b := by
  induction a generalizing w with
  | zero => simp
  | succ a ih =>
    cases w with
    | nil => simp
    | cons x xs => simp [Nat.succ_add, ih xs]

private theorem s17_take_take (w : List Bool) (a b : Nat) (hab : a ≤ b) :
    (w.take b).take a = w.take a := by
  induction a generalizing w b with
  | zero => simp
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases w with
      | nil => simp
      | cons x xs => simp [ih xs b (by omega)]

private theorem s17_take_succ (w : List Bool) (t : Nat) (ht : t < w.length) :
    w.take (t + 1) = w.take t ++ [nthBool w t] := by
  induction w generalizing t with
  | nil => simp at ht
  | cons x xs ih =>
    cases t with
    | zero => rfl
    | succ k =>
      have hk : k < xs.length := by simpa using Nat.lt_of_succ_lt_succ ht
      simpa [nthBool] using congrArg (List.cons x) (ih k hk)

private theorem s17_take_length (r : Nat) (w : List Bool) :
    (w.take r).length = min r w.length := by
  induction r generalizing w with
  | zero => simp
  | succ r ih =>
    cases w with
    | nil => simp
    | cons x xs => simp [ih xs, Nat.succ_min_succ]

private theorem s17_drop_length (r : Nat) (w : List Bool) :
    (w.drop r).length = w.length - r := by
  induction r generalizing w with
  | zero => simp
  | succ r ih =>
    cases w with
    | nil => simp
    | cons x xs => simp [ih xs, Nat.succ_sub_succ_eq_sub]

private theorem s17_take_drop_eq (r : Nat) (w : List Bool) :
    w.take r ++ w.drop r = w := by
  induction r generalizing w with
  | zero => simp
  | succ r ih =>
    cases w with
    | nil => simp
    | cons x xs => simp [ih xs]

private theorem s17_take_all (w : List Bool) (t : Nat) (ht : w.length ≤ t) :
    w.take t = w := by
  induction w generalizing t with
  | nil => simp
  | cons x xs ih =>
    cases t with
    | zero => simp at ht
    | succ k =>
      have hk : xs.length ≤ k := by simpa using Nat.le_of_succ_le_succ ht
      simp [ih k hk]

/-- Block expansion `{110, 1110}^*` (`false ↦ 110`, `true ↦ 1110`). -/
def expand110Blocks : List Bool → List Bool
  | [] => []
  | false :: bs => [true, true, false] ++ expand110Blocks bs
  | true :: bs => [true, true, true, false] ++ expand110Blocks bs

private theorem expand110Blocks_prefix_3S_ge_2t_aux (p bs : List Bool)
    (hp : 2 * p.length ≤ 3 * countOnes p) :
    2 * (p ++ expand110Blocks bs).length ≤ 3 * countOnes (p ++ expand110Blocks bs) ∧
    ∀ t : Nat, t ≤ (expand110Blocks bs).length →
      2 * (p.length + t) ≤ 3 * countOnes (p ++ (expand110Blocks bs).take t) := by
  induction bs generalizing p with
  | nil =>
    refine ⟨?_, fun t ht => ?_⟩
    · simp only [expand110Blocks, List.append_nil]; exact hp
    · have ht0 : t = 0 := by simpa [expand110Blocks] using ht
      rw [ht0, List.take_zero, List.append_nil]
      simpa using hp
  | cons b bs ih =>
    cases b
    · have hblk_def : expand110Blocks (false :: bs) = [true, true, false] ++ expand110Blocks bs := rfl
      have hp' : 2 * (p ++ [true, true, false]).length ≤ 3 * countOnes (p ++ [true, true, false]) := by
        rw [List.length_append, countOnes_append]
        have hbl : ([true, true, false] : List Bool).length = 3 := rfl
        have hbc : countOnes [true, true, false] = 2 := rfl
        rw [hbl, hbc]; omega
      have hih := ih (p ++ [true, true, false]) hp'
      refine ⟨?_, fun t ht => ?_⟩
      · rw [hblk_def, ← List.append_assoc]; exact hih.1
      · rw [hblk_def, s17_take_append]
        rw [hblk_def, List.length_append] at ht
        have hbl : ([true, true, false] : List Bool).length = 3 := rfl
        rw [hbl] at ht ⊢
        by_cases htb : t ≤ 3
        · have hsub0 : t - 3 = 0 := by omega
          rw [hsub0, List.take_zero, List.append_nil, countOnes_append]
          rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
          · have : countOnes ([true, true, false].take 0) = 0 := rfl; rw [this]; omega
          · have : countOnes ([true, true, false].take 1) = 1 := rfl; rw [this]; omega
          · have : countOnes ([true, true, false].take 2) = 2 := rfl; rw [this]; omega
          · have : countOnes ([true, true, false].take 3) = 2 := rfl; rw [this]; omega
        · have hbt : ([true, true, false] : List Bool).length ≤ t := by omega
          rw [s17_take_all _ t hbt, ← List.append_assoc]
          have hrem := hih.2 (t - 3) (by omega)
          rw [List.length_append, hbl] at hrem
          have hlen : p.length + t = p.length + 3 + (t - 3) := by omega
          rw [hlen]; exact hrem
    · have hblk_def : expand110Blocks (true :: bs) = [true, true, true, false] ++ expand110Blocks bs := rfl
      have hp' : 2 * (p ++ [true, true, true, false]).length ≤ 3 * countOnes (p ++ [true, true, true, false]) := by
        rw [List.length_append, countOnes_append]
        have hbl : ([true, true, true, false] : List Bool).length = 4 := rfl
        have hbc : countOnes [true, true, true, false] = 3 := rfl
        rw [hbl, hbc]; omega
      have hih := ih (p ++ [true, true, true, false]) hp'
      refine ⟨?_, fun t ht => ?_⟩
      · rw [hblk_def, ← List.append_assoc]; exact hih.1
      · rw [hblk_def, s17_take_append]
        rw [hblk_def, List.length_append] at ht
        have hbl : ([true, true, true, false] : List Bool).length = 4 := rfl
        rw [hbl] at ht ⊢
        by_cases htb : t ≤ 4
        · have hsub0 : t - 4 = 0 := by omega
          rw [hsub0, List.take_zero, List.append_nil, countOnes_append]
          rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with
            rfl | rfl | rfl | rfl | rfl
          · have : countOnes ([true, true, true, false].take 0) = 0 := rfl; rw [this]; omega
          · have : countOnes ([true, true, true, false].take 1) = 1 := rfl; rw [this]; omega
          · have : countOnes ([true, true, true, false].take 2) = 2 := rfl; rw [this]; omega
          · have : countOnes ([true, true, true, false].take 3) = 3 := rfl; rw [this]; omega
          · have : countOnes ([true, true, true, false].take 4) = 3 := rfl; rw [this]; omega
        · have hbt : ([true, true, true, false] : List Bool).length ≤ t := by omega
          rw [s17_take_all _ t hbt, ← List.append_assoc]
          have hrem := hih.2 (t - 4) (by omega)
          rw [List.length_append, hbl] at hrem
          have hlen : p.length + t = p.length + 4 + (t - 4) := by omega
          rw [hlen]; exact hrem

private theorem pow3_gt_pow2_of_3S_ge_2t {S t : Nat} (ht : 1 ≤ t) (h : 2 * t ≤ 3 * S) :
    2 ^ t < 3 ^ S := by
  have h89 : 8 ^ t < 9 ^ t := by
    clear h
    induction t with
    | zero => omega
    | succ k ihk =>
      by_cases hk : k = 0
      · subst hk; decide
      · have ih := ihk (by omega)
        have hp8 : 1 ≤ 8 ^ k := Nat.pow_pos (by decide)
        rw [Nat.pow_succ 8 k, Nat.pow_succ 9 k]
        omega
  have h23 : (2 ^ t) ^ 3 = 8 ^ t := by
    have h8 : (8 : Nat) = 2 ^ 3 := rfl
    rw [h8, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm t 3]
  have h32 : (3 ^ S) ^ 3 = 3 ^ (3 * S) := by
    rw [← Nat.pow_mul, Nat.mul_comm S 3]
  have h93 : 9 ^ t ≤ 3 ^ (3 * S) := by
    have h9 : (9 : Nat) = 3 ^ 2 := rfl
    rw [h9, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) h
  have hcube : (2 ^ t) ^ 3 < (3 ^ S) ^ 3 := by
    rw [h23, h32]; exact Nat.lt_of_lt_of_le h89 h93
  by_cases hlt : 2 ^ t < 3 ^ S
  · exact hlt
  · have hle : 3 ^ S ≤ 2 ^ t := by omega
    have hle2 : (3 ^ S) * (3 ^ S) ≤ (2 ^ t) * (2 ^ t) := Nat.mul_le_mul hle hle
    have hle3 : (3 ^ S) ^ 3 ≤ (2 ^ t) ^ 3 := by
      have ha : (3 ^ S) ^ 3 = (3 ^ S) * (3 ^ S) * (3 ^ S) := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have hb : (2 ^ t) ^ 3 = (2 ^ t) * (2 ^ t) * (2 ^ t) := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [ha, hb]
      exact Nat.mul_le_mul hle2 hle
    omega

private theorem expand110Blocks_no_1111 (bs : List Bool) (j : Nat)
    (hj : j + 3 < (expand110Blocks bs).length) :
    ¬ (nthBool (expand110Blocks bs) j = true ∧
       nthBool (expand110Blocks bs) (j + 1) = true ∧
       nthBool (expand110Blocks bs) (j + 2) = true ∧
       nthBool (expand110Blocks bs) (j + 3) = true) := by
  induction bs generalizing j with
  | nil => simp [expand110Blocks] at hj
  | cons b bs ih =>
    cases b
    · have hlen : ([true, true, false] : List Bool).length = 3 := rfl
      have heq : expand110Blocks (false :: bs) = [true, true, false] ++ expand110Blocks bs := rfl
      rw [heq]
      rw [heq, List.length_append, hlen] at hj
      by_cases hj3 : j < 3
      · intro ⟨h0, h1, h2, h3⟩
        have h2f : nthBool ([true, true, false] ++ expand110Blocks bs) 2 = false := rfl
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · have : nthBool ([true, true, false] ++ expand110Blocks bs) (0 + 2) = false := h2f; rw [this] at h2; cases h2
        · have : nthBool ([true, true, false] ++ expand110Blocks bs) (1 + 1) = false := h2f; rw [this] at h1; cases h1
        · rw [h2f] at h0; cases h0
      · have hjge : 3 ≤ j := by omega
        have ha0 := nthBool_append_right (u := [true, true, false]) (v := expand110Blocks bs) hjge
        have ha1 := nthBool_append_right (u := [true, true, false]) (v := expand110Blocks bs) (i := j + 1) (by omega)
        have ha2 := nthBool_append_right (u := [true, true, false]) (v := expand110Blocks bs) (i := j + 2) (by omega)
        have ha3 := nthBool_append_right (u := [true, true, false]) (v := expand110Blocks bs) (i := j + 3) (by omega)
        rw [hlen] at ha0 ha1 ha2 ha3
        have hs1 : j + 1 - 3 = (j - 3) + 1 := by omega
        have hs2 : j + 2 - 3 = (j - 3) + 2 := by omega
        have hs3 : j + 3 - 3 = (j - 3) + 3 := by omega
        rw [ha0, ha1, ha2, ha3, hs1, hs2, hs3]
        exact ih (j - 3) (by omega)
    · have hlen : ([true, true, true, false] : List Bool).length = 4 := rfl
      have heq : expand110Blocks (true :: bs) = [true, true, true, false] ++ expand110Blocks bs := rfl
      rw [heq]
      rw [heq, List.length_append, hlen] at hj
      by_cases hj4 : j < 4
      · intro ⟨h0, h1, h2, h3⟩
        have h3f : nthBool ([true, true, true, false] ++ expand110Blocks bs) 3 = false := rfl
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · have : nthBool ([true, true, true, false] ++ expand110Blocks bs) (0 + 3) = false := h3f; rw [this] at h3; cases h3
        · have : nthBool ([true, true, true, false] ++ expand110Blocks bs) (1 + 2) = false := h3f; rw [this] at h2; cases h2
        · have : nthBool ([true, true, true, false] ++ expand110Blocks bs) (2 + 1) = false := h3f; rw [this] at h1; cases h1
        · rw [h3f] at h0; cases h0
      · have hjge : 4 ≤ j := by omega
        have ha0 := nthBool_append_right (u := [true, true, true, false]) (v := expand110Blocks bs) hjge
        have ha1 := nthBool_append_right (u := [true, true, true, false]) (v := expand110Blocks bs) (i := j + 1) (by omega)
        have ha2 := nthBool_append_right (u := [true, true, true, false]) (v := expand110Blocks bs) (i := j + 2) (by omega)
        have ha3 := nthBool_append_right (u := [true, true, true, false]) (v := expand110Blocks bs) (i := j + 3) (by omega)
        rw [hlen] at ha0 ha1 ha2 ha3
        have hs1 : j + 1 - 4 = (j - 4) + 1 := by omega
        have hs2 : j + 2 - 4 = (j - 4) + 2 := by omega
        have hs3 : j + 3 - 4 = (j - 4) + 3 := by omega
        rw [ha0, ha1, ha2, ha3, hs1, hs2, hs3]
        exact ih (j - 4) (by omega)

private theorem iterT_four_ones_iff_mod16_clean (n : Nat) :
    n % 16 = 15 ↔ (iterT 0 n % 2 = 1 ∧ iterT 1 n % 2 = 1 ∧ iterT 2 n % 2 = 1 ∧ iterT 3 n % 2 = 1) := by
  have h0 : iterT 0 n = n := rfl
  have h1 : iterT 1 n = T n := rfl
  have h2 : iterT 2 n = T (T n) := rfl
  have h3 : iterT 3 n = T (T (T n)) := rfl
  rw [h0, h1, h2, h3]
  constructor
  · intro h15
    have hq : n = 16 * (n / 16) + 15 := by omega
    rw [hq]
    have ht1 : T (16 * (n / 16) + 15) = 24 * (n / 16) + 23 := by
      have ha : 16 * (n / 16) + 15 = 2 * (8 * (n / 16) + 7) + 1 := by omega
      rw [ha, T_odd]; omega
    have ht2 : T (24 * (n / 16) + 23) = 36 * (n / 16) + 35 := by
      have ha : 24 * (n / 16) + 23 = 2 * (12 * (n / 16) + 11) + 1 := by omega
      rw [ha, T_odd]; omega
    have ht3 : T (36 * (n / 16) + 35) = 54 * (n / 16) + 53 := by
      have ha : 36 * (n / 16) + 35 = 2 * (18 * (n / 16) + 17) + 1 := by omega
      rw [ha, T_odd]; omega
    rw [ht1, ht2, ht3]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro ⟨h0o, h1o, h2o, h3o⟩
    have hn0 : n = 2 * (n / 2) + 1 := by omega
    have ht1 : T n = 3 * (n / 2) + 2 := by rw [hn0, T_odd]; omega
    rw [ht1] at h1o h2o h3o
    have ha1 : (n / 2) % 2 = 1 := by omega
    have hq1 : n / 2 = 2 * ((n / 2) / 2) + 1 := by omega
    have ht2 : T (3 * (n / 2) + 2) = 9 * ((n / 2) / 2) + 8 := by
      have he : 3 * (n / 2) + 2 = 2 * (3 * ((n / 2) / 2) + 2) + 1 := by omega
      rw [he, T_odd]; omega
    rw [ht2] at h2o h3o
    have hb1 : ((n / 2) / 2) % 2 = 1 := by omega
    have hq2 : (n / 2) / 2 = 2 * (((n / 2) / 2) / 2) + 1 := by omega
    have ht3 : T (9 * ((n / 2) / 2) + 8) = 27 * (((n / 2) / 2) / 2) + 26 := by
      have he : 9 * ((n / 2) / 2) + 8 = 2 * (9 * (((n / 2) / 2) / 2) + 8) + 1 := by omega
      rw [he, T_odd]; omega
    rw [ht3] at h3o
    have hc1 : (((n / 2) / 2) / 2) % 2 = 1 := by omega
    omega

/-- **Track L (`No-Go #23` Part 1): `{110, 1110}^*` Block Invariant & Repaired `T_pert` Compatibility (`45L` §1–2)**:
    (1) Every prefix `1 ≤ t ≤ |w|` of `w = expand110Blocks bs` obeys `3*S_t ≥ 2*t` and `3^{S_t} > 2^t`;
    (2) `expand110Blocks bs` contains ZERO occurrences of `1111` (four consecutive odd steps);
    (3) `n % 16 = 15 ↔` four consecutive odd `T`-steps (`1111`);
    (4) Repaired `T_pert` coincidence: for ANY `P > 0` with `16 ∣ P` (e.g. `P = 48, 144`),
        `n % (2*P) = P - 1` forces `n % 16 = 15` (`1111`) and `TPert P n ≠ T n` (explicitly
        failing on `Ber(7/10)` prefixes containing `1111`), whereas any `T`-orbit realizing
        `w = expand110Blocks bs` obeys `iterTPert P t n₀ = iterT t n₀` for all `t + 3 ≤ |w|`. -/
theorem nogo23_parry_110_1110_and_tpert :
    (∀ (bs : List Bool) (t : Nat), 1 ≤ t → t ≤ (expand110Blocks bs).length →
      2 * t ≤ 3 * countOnes ((expand110Blocks bs).take t) ∧
      2 ^ t < 3 ^ countOnes ((expand110Blocks bs).take t)) ∧
    (∀ (bs : List Bool),
      2 * (expand110Blocks bs).length ≤ 3 * countOnes (expand110Blocks bs)) ∧
    (∀ (bs : List Bool) (j : Nat), j + 3 < (expand110Blocks bs).length →
      ¬ (nthBool (expand110Blocks bs) j = true ∧
         nthBool (expand110Blocks bs) (j + 1) = true ∧
         nthBool (expand110Blocks bs) (j + 2) = true ∧
         nthBool (expand110Blocks bs) (j + 3) = true)) ∧
    (∀ n : Nat, n % 16 = 15 ↔
      (iterT 0 n % 2 = 1 ∧ iterT 1 n % 2 = 1 ∧ iterT 2 n % 2 = 1 ∧ iterT 3 n % 2 = 1)) ∧
    (∀ P : Nat, 0 < P → 16 ∣ P →
      (∀ n : Nat, n % (2 * P) = P - 1 → n % 16 = 15 ∧ TPert P n ≠ T n) ∧
      (∀ (bs : List Bool) (n₀ : Nat),
        (∀ j : Nat, j < (expand110Blocks bs).length →
          (iterT j n₀ % 2 = 1 ↔ nthBool (expand110Blocks bs) j = true)) →
        ∀ t : Nat, t + 3 ≤ (expand110Blocks bs).length → iterTPert P t n₀ = iterT t n₀)) := by
  have hiter_succ : ∀ t x : Nat, iterT (t + 1) x = T (iterT t x) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t iht => intro x; exact iht (T x)
  have hiter_add : ∀ a b x : Nat, iterT (a + b) x = iterT b (iterT a x) := by
    intro a
    induction a with
    | zero => intro b x; simp [iterT]
    | succ a ih => intro b x; rw [Nat.succ_add, iterT, iterT, ih]
  refine ⟨?_, ?_, ?_, iterT_four_ones_iff_mod16_clean, ?_⟩
  · intro bs t ht1 htL
    have haux := (expand110Blocks_prefix_3S_ge_2t_aux [] bs (by simp [countOnes])).2 t htL
    simp only [List.length_nil, Nat.zero_add, List.nil_append] at haux
    exact ⟨haux, pow3_gt_pow2_of_3S_ge_2t ht1 haux⟩
  · intro bs
    have haux := (expand110Blocks_prefix_3S_ge_2t_aux [] bs (by simp [countOnes])).1
    simpa using haux
  · exact expand110Blocks_no_1111
  · intro P hPpos hP16
    rcases hP16 with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by omega
    refine ⟨?_, ?_⟩
    · intro n hn
      have hdiv : n = 2 * P * (n / (2 * P)) + (P - 1) := by
        have hm := (Nat.div_add_mod n (2 * P)).symm
        rw [hn] at hm; exact hm
      have h16 : n % 16 = 15 := by
        rw [hdiv, hk]
        have heq1 : 2 * (16 * k) * (n / (2 * (16 * k))) = 16 * (2 * k * (n / (2 * (16 * k)))) := by ac_rfl
        have heq2 : 16 * k - 1 = 16 * (k - 1) + 15 := by omega
        rw [heq1, heq2]
        have heq3 : 16 * (2 * k * (n / (2 * (16 * k)))) + (16 * (k - 1) + 15) =
            16 * (2 * k * (n / (2 * (16 * k))) + (k - 1)) + 15 := by rw [Nat.mul_add]; ac_rfl
        rw [heq3]; omega
      refine ⟨h16, ?_⟩
      unfold TPert T
      have hodd : n % 2 ≠ 0 := by omega
      simp only [if_pos hn, if_neg hodd]
      omega
    · intro bs n₀ hreal t ht
      induction t with
      | zero => rfl
      | succ t iht =>
        have hprev := iht (by omega)
        have hiter_pert_succ : ∀ s x : Nat, iterTPert P (s + 1) x = TPert P (iterTPert P s x) := by
          intro s
          induction s with
          | zero => intro _; rfl
          | succ s ihs => intro x; exact ihs (TPert P x)
        rw [hiter_pert_succ, hprev, hiter_succ]
        have hno15 : iterT t n₀ % 16 ≠ 15 := by
          intro h15
          have h4 := (iterT_four_ones_iff_mod16_clean (iterT t n₀)).mp h15
          have h1111 := expand110Blocks_no_1111 bs t (by omega)
          apply h1111
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [← hreal t (by omega)]; exact h4.1
          · have h1e : iterT (t + 1) n₀ = iterT 1 (iterT t n₀) := by rw [← hiter_add t 1 n₀]
            rw [← hreal (t + 1) (by omega), h1e]; exact h4.2.1
          · have h2e : iterT (t + 2) n₀ = iterT 2 (iterT t n₀) := by rw [← hiter_add t 2 n₀]
            rw [← hreal (t + 2) (by omega), h2e]; exact h4.2.2.1
          · have h3e : iterT (t + 3) n₀ = iterT 3 (iterT t n₀) := by rw [← hiter_add t 3 n₀]
            rw [← hreal (t + 3) (by omega), h3e]; exact h4.2.2.2
        have hne : iterT t n₀ % (2 * P) ≠ P - 1 := by
          intro heq
          have h15 : iterT t n₀ % 16 = 15 := by
            have hdiv : iterT t n₀ = 2 * P * (iterT t n₀ / (2 * P)) + (P - 1) := by
              have hm := (Nat.div_add_mod (iterT t n₀) (2 * P)).symm
              rw [heq] at hm; exact hm
            rw [hdiv, hk]
            have heq1 : 2 * (16 * k) * (iterT t n₀ / (2 * (16 * k))) =
                16 * (2 * k * (iterT t n₀ / (2 * (16 * k)))) := by ac_rfl
            have heq2 : 16 * k - 1 = 16 * (k - 1) + 15 := by omega
            rw [heq1, heq2]
            have heq3 : 16 * (2 * k * (iterT t n₀ / (2 * (16 * k)))) + (16 * (k - 1) + 15) =
                16 * (2 * k * (iterT t n₀ / (2 * (16 * k))) + (k - 1)) + 15 := by rw [Nat.mul_add]; ac_rfl
            rw [heq3]; omega
          exact hno15 h15
        unfold TPert T
        simp only [if_neg hne]

/-! ### `No-Go #23` Parts 2–3: Raney Cyclic Minimum-Shift, Unified Bernstein Realization, & SMB Scale Separation -/

private theorem pow2_1000_lt_pow3_631 : 2 ^ 1000 < 3 ^ 631 := by
  exact dyadic_lo_witness
    [true, false, false, true, true, true, false, true, true, true]
    631 1000 (by decide) (by decide) (by decide)

private theorem pow_lt_pow_of_base_lt {a b : Nat} (ha : 0 < a) (hab : a < b) :
    ∀ L : Nat, 1 ≤ L → a ^ L < b ^ L := by
  intro L hL
  induction L with
  | zero => omega
  | succ k ihk =>
    by_cases hk : k = 0
    · subst hk; simpa using hab
    · have ih := ihk (by omega)
      have ha_k : 0 < a ^ k := Nat.pow_pos ha
      have hb_k : 0 < b ^ k := Nat.pow_pos (Nat.lt_trans ha hab)
      have h1 : a ^ k * a < b ^ k * a := Nat.mul_lt_mul_of_pos_right ih ha
      have h2 : b ^ k * a < b ^ k * b := Nat.mul_lt_mul_of_pos_left hab hb_k
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.lt_trans h1 h2

private theorem s17_pow_lt_pow_right {a m n : Nat} (ha : 1 < a) (hmn : m < n) :
    a ^ m < a ^ n := by
  have hsub : n = m + (n - m) := by omega
  have hdiff : 1 ≤ n - m := by omega
  have hpow : 1 < a ^ (n - m) := by
    clear hmn hsub
    have hpow_ge1 : ∀ k : Nat, 1 ≤ a ^ k := fun k => Nat.pow_pos (by omega)
    have hlt_pow : ∀ k : Nat, 1 ≤ k → 1 < a ^ k := by
      intro k hk
      cases k with
      | zero => omega
      | succ k' =>
        have hk1 := hpow_ge1 k'
        rw [Nat.pow_succ]
        have h1 : a ≤ a ^ k' * a := by
          have := Nat.mul_le_mul_right a hk1
          simpa [Nat.one_mul] using this
        omega
    exact hlt_pow (n - m) hdiff
  rw [hsub, Nat.pow_add]
  have hpos : 0 < a ^ m := Nat.pow_pos (by omega)
  have := Nat.mul_lt_mul_of_pos_left hpow hpos
  simpa [Nat.mul_one] using this

private theorem pow3_gt_pow2_of_raney {S L : Nat} (hL : 1 ≤ L) (h : 631 * L < 1000 * S) :
    2 ^ L < 3 ^ S := by
  have h1 : (2 ^ L) ^ 1000 = (2 ^ 1000) ^ L := by
    rw [← Nat.pow_mul 2 L 1000, ← Nat.pow_mul 2 1000 L, Nat.mul_comm L 1000]
  have h2 : (2 ^ 1000) ^ L < (3 ^ 631) ^ L :=
    pow_lt_pow_of_base_lt (Nat.pow_pos (by decide : 0 < 2)) pow2_1000_lt_pow3_631 L hL
  have h3 : (3 ^ 631) ^ L < (3 ^ S) ^ 1000 := by
    rw [← Nat.pow_mul 3 631 L, ← Nat.pow_mul 3 S 1000, Nat.mul_comm S 1000]
    exact s17_pow_lt_pow_right (by decide) h
  have hlt : (2 ^ L) ^ 1000 < (3 ^ S) ^ 1000 := Nat.lt_trans (by rw [h1]; exact h2) h3
  by_cases hres : 2 ^ L < 3 ^ S
  · exact hres
  · have hle : 3 ^ S ≤ 2 ^ L := by omega
    have hpow : ∀ e : Nat, (3 ^ S) ^ e ≤ (2 ^ L) ^ e := by
      intro e
      induction e with
      | zero => simp
      | succ e ihe =>
        rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.mul_le_mul ihe hle
    have := hpow 1000
    omega

private def raneyX (w : List Bool) (t : Nat) : Int :=
  1000 * (countOnes (w.take t) : Int) - 631 * (t : Int)

private theorem raney_cyclic_shift (w : List Bool) (hL : 1 ≤ w.length)
    (hfreq : 631 * w.length < 1000 * countOnes w) :
    ∃ r : Nat, r < w.length ∧
      (w.drop r ++ w.take r).length = w.length ∧
      countOnes (w.drop r ++ w.take r) = countOnes w ∧
      ∀ t : Nat, 1 ≤ t → t ≤ w.length →
        631 * t < 1000 * countOnes ((w.drop r ++ w.take r).take t) ∧
        2 ^ t < 3 ^ countOnes ((w.drop r ++ w.take r).take t) := by
  let L := w.length
  let f := raneyX w
  have hfold : ∀ m : Nat, 1 ≤ m → m ≤ L →
      let r := (List.range m).foldl (fun best j => if f j ≤ f best then j else best) 0
      r < m ∧ (∀ i : Nat, i < m → f r ≤ f i) ∧ (∀ i : Nat, r < i → i < m → f r < f i) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ihk =>
      intro hkL
      by_cases hk0 : k = 0
      · subst hk0
        simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil]
        have h00 : f 0 ≤ f 0 := Int.le_refl _
        simp only [if_pos h00]
        refine ⟨Nat.zero_lt_one, fun i hi => ?_, fun i h0i hi => by omega⟩
        have hi0 : i = 0 := by omega
        subst hi0; exact Int.le_refl _
      · have ih := ihk (by omega) (by omega)
        rcases ih with ⟨hb_lt, hb_le, hb_gt⟩
        rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        let b := (List.range k).foldl (fun best j => if f j ≤ f best then j else best) 0
        change (if f k ≤ f b then k else b) < k + 1 ∧
          (∀ i, i < k + 1 → f (if f k ≤ f b then k else b) ≤ f i) ∧
          (∀ i, (if f k ≤ f b then k else b) < i → i < k + 1 →
            f (if f k ≤ f b then k else b) < f i)
        by_cases hle : f k ≤ f b
        · simp only [if_pos hle]
          refine ⟨Nat.lt_succ_self k, fun i hi => ?_, fun i hki hi => by omega⟩
          by_cases hik : i < k
          · exact Int.le_trans hle (hb_le i hik)
          · have : i = k := by omega
            subst this; exact Int.le_refl _
        · simp only [if_neg hle]
          refine ⟨Nat.lt_trans hb_lt (Nat.lt_succ_self k), fun i hi => ?_, fun i hbi hi => ?_⟩
          · by_cases hik : i < k
            · exact hb_le i hik
            · have hieq : i = k := by omega
              subst hieq; omega
          · by_cases hik : i < k
            · exact hb_gt i hbi hik
            · have hieq : i = k := by omega
              subst hieq; omega
  obtain ⟨hr_lt, hr_le, hr_gt⟩ := hfold L hL (Nat.le_refl L)
  let r := (List.range L).foldl (fun best j => if f j ≤ f best then j else best) 0
  have hr_le' : ∀ i : Nat, i < L → raneyX w r ≤ raneyX w i := hr_le
  have hr_gt' : ∀ i : Nat, r < i → i < L → raneyX w r < raneyX w i := hr_gt
  let wRot := w.drop r ++ w.take r
  have hlen : wRot.length = w.length := by
    dsimp only [wRot]
    rw [List.length_append, s17_drop_length, s17_take_length, Nat.min_eq_left (Nat.le_of_lt hr_lt)]
    omega
  have hones : countOnes wRot = countOnes w := by
    dsimp only [wRot]
    rw [countOnes_append, Nat.add_comm, ← countOnes_append, s17_take_drop_eq]
  have hX0 : raneyX w 0 = 0 := by simp [raneyX, countOnes]
  have hXL : 0 < raneyX w L := by
    dsimp only [raneyX]
    rw [s17_take_all w L (Nat.le_refl L)]
    omega
  have hXr : raneyX w r ≤ 0 := by
    have := hr_le' 0 hL
    rw [hX0] at this
    exact this
  refine ⟨r, hr_lt, hlen, hones, fun t ht1 htL => ?_⟩
  have hpos_raney : 0 < raneyX wRot t := by
    have hdrop_len : (w.drop r).length = L - r := s17_drop_length r w
    by_cases hcase : t ≤ L - r
    · have hw_take : w.take (r + t) = w.take r ++ wRot.take t := by
        dsimp only [wRot]
        rw [s17_take_append, hdrop_len]
        have hsub0 : t - (L - r) = 0 := by omega
        rw [hsub0, List.take_zero, List.append_nil, s17_take_add]
      have hcnt : countOnes (wRot.take t) + countOnes (w.take r) = countOnes (w.take (r + t)) := by
        rw [Nat.add_comm, ← countOnes_append, ← hw_take]
      have hX_eq : raneyX wRot t = raneyX w (r + t) - raneyX w r := by
        dsimp only [raneyX]
        omega
      rw [hX_eq]
      by_cases hrtL : r + t < L
      · have hgt_rt := hr_gt' (r + t) (by omega) hrtL
        omega
      · have hrt_eq : r + t = L := by omega
        rw [hrt_eq]
        omega
    · have hgt : L - r ≤ t := by omega
      let u := r + t - L
      have hu1 : 1 ≤ u := by dsimp only [u]; omega
      have hur : u ≤ r := by dsimp only [u]; omega
      have hsub_u : t - (L - r) = u := by dsimp only [u]; omega
      have htake_rot : wRot.take t = w.drop r ++ w.take u := by
        dsimp only [wRot]
        rw [s17_take_append, hdrop_len, hsub_u, s17_take_all (w.drop r) t (by rw [hdrop_len]; exact hgt)]
        rw [s17_take_take w u r hur]
      have hcnt : countOnes (wRot.take t) = (countOnes w - countOnes (w.take r)) + countOnes (w.take u) := by
        rw [htake_rot, countOnes_append]
        have hsum : countOnes (w.take r) + countOnes (w.drop r) = countOnes w := by
          rw [← countOnes_append, s17_take_drop_eq]
        omega
      have hcnt_le : countOnes (w.take r) ≤ countOnes w := by
        have hsum : countOnes (w.take r) + countOnes (w.drop r) = countOnes w := by
          rw [← countOnes_append, s17_take_drop_eq]
        omega
      have hX_eq : raneyX wRot t = (raneyX w L - raneyX w r) + raneyX w u := by
        dsimp only [raneyX]
        rw [s17_take_all w L (Nat.le_refl L)]
        have hu_int : (u : Int) = (r : Int) + (t : Int) - (L : Int) := by dsimp only [u]; omega
        rw [hcnt]
        omega
      have hu_lt : u < L := by omega
      have hXu := hr_le' u hu_lt
      rw [hX_eq]
      omega
  have hfreq_t : 631 * t < 1000 * countOnes (wRot.take t) := by
    dsimp only [raneyX] at hpos_raney
    omega
  exact ⟨hfreq_t, pow3_gt_pow2_of_raney ht1 hfreq_t⟩

private def iterGen (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | t + 1, n => f (iterGen f t n)

private theorem iterGen_succ_arg (f : Nat → Nat) (t n : Nat) :
    iterGen f (t + 1) n = iterGen f t (f n) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterGen, ih, iterGen]

private theorem iterGen_eq_iter {f : Nat → Nat} {it : Nat → Nat → Nat}
    (h0 : ∀ n, it 0 n = n) (hs : ∀ t n, it (t + 1) n = it t (f n)) (t n : Nat) :
    it t n = iterGen f t n := by
  induction t generalizing n with
  | zero => exact h0 n
  | succ t ih => rw [hs, ih (f n), ← iterGen_succ_arg]

private theorem invM_mod_pow2 {M : Nat} (hModd : M % 2 = 1) (k : Nat) :
    ∃ a : Nat, a < 2 ^ k ∧ (M * a) % 2 ^ k = 1 % 2 ^ k := by
  induction k with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ k ih =>
    rcases ih with ⟨a, ha_lt, ha_mod⟩
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨1, by decide, by simp [hModd]⟩
    · have h2k_pos : 1 < 2 ^ k := by
        have hk1 : 1 ≤ k := by omega
        clear ha_lt ha_mod
        induction k with
        | zero => omega
        | succ k' ih' =>
          by_cases hk'0 : k' = 0
          · subst hk'0; decide
          · have := ih' (by omega); rw [Nat.pow_succ]; omega
      have h1mod : 1 % 2 ^ k = 1 := Nat.mod_eq_of_lt h2k_pos
      rw [h1mod] at ha_mod
      let q := (M * a) / 2 ^ k
      have hdiv : M * a = 2 ^ k * q + 1 := by
        have hm := (Nat.div_add_mod (M * a) (2 ^ k)).symm
        rw [ha_mod] at hm; exact hm
      have h2k1 : 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      rw [Nat.mod_eq_of_lt h2k1]
      by_cases hq_even : q % 2 = 0
      · refine ⟨a, by rw [Nat.pow_succ]; omega, ?_⟩
        have hq2 : q = 2 * (q / 2) := by omega
        have hq_lhs : 2 ^ k * q = 2 ^ k * (2 * (q / 2)) := congrArg (2 ^ k * ·) hq2
        have heq : M * a = 2 ^ (k + 1) * (q / 2) + 1 := by
          rw [hdiv, hq_lhs, Nat.pow_succ]; ac_rfl
        rw [heq, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h2k1]
      · refine ⟨a + 2 ^ k, by rw [Nat.pow_succ]; omega, ?_⟩
        have hq2 : q + M = 2 * ((q + M) / 2) := by omega
        have hqmul : 2 ^ k * (q + M) = 2 ^ k * (2 * ((q + M) / 2)) := congrArg (2 ^ k * ·) hq2
        have heq : M * (a + 2 ^ k) = 2 ^ (k + 1) * ((q + M) / 2) + 1 := by
          calc M * (a + 2 ^ k) = M * a + M * 2 ^ k := by rw [Nat.mul_add]
            _ = (2 ^ k * q + 1) + M * 2 ^ k := by rw [hdiv]
            _ = 2 ^ k * (q + M) + 1 := by rw [Nat.mul_add]; ac_rfl
            _ = 2 ^ k * (2 * ((q + M) / 2)) + 1 := by rw [hqmul]
            _ = 2 ^ (k + 1) * ((q + M) / 2) + 1 := by rw [Nat.pow_succ]; ac_rfl
        rw [heq]
        have hmod1 : (2 ^ (k + 1) * ((q + M) / 2) + 1) % 2 ^ (k + 1) = 1 % 2 ^ (k + 1) := by
          rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
        rw [hmod1, Nat.mod_eq_of_lt h2k1]

private theorem s17_mod2_of_mod_pow2 (x t : Nat) :
    x % 2 = (x % 2 ^ (t + 1)) % 2 := by
  have h1 : x = x % 2 ^ (t + 1) + 2 ^ (t + 1) * (x / 2 ^ (t + 1)) := (Nat.mod_add_div x (2 ^ (t + 1))).symm
  have hp : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
  conv => lhs; rw [h1, hp, Nat.mul_assoc]
  rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, ← hp]

private theorem s17_div2_mod_pow2 (x k : Nat) :
    (x / 2) % 2 ^ k = (x % 2 ^ (k + 1)) / 2 := by
  have h1 : x = x % 2 ^ (k + 1) + 2 ^ (k + 1) * (x / 2 ^ (k + 1)) := (Nat.mod_add_div x (2 ^ (k + 1))).symm
  have h2 : x / 2 = (x % 2 ^ (k + 1)) / 2 + 2 ^ k * (x / 2 ^ (k + 1)) := by
    conv => lhs; rw [h1]
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
  rw [h2, Nat.add_mul_mod_self_left]
  have hlt : (x % 2 ^ (k + 1)) / 2 < 2 ^ k := by
    have hlt1 := Nat.mod_lt x (Nat.pow_pos (n := k + 1) (by decide : 0 < 2))
    rw [Nat.pow_succ] at hlt1
    omega
  exact Nat.mod_eq_of_lt hlt

private theorem gen_mod_pow2_parity (f : Nat → Nat) (M dNat : Nat)
    (heven : ∀ m : Nat, f (2 * m) = m)
    (hodd : ∀ m : Nat, f (2 * m + 1) = M * m + dNat) :
    ∀ t x y : Nat, x % 2 ^ t = y % 2 ^ t →
      ∀ j : Nat, j < t → iterGen f j x % 2 = iterGen f j y % 2 := by
  intro t
  induction t with
  | zero => intro x y _ j hj; omega
  | succ t iht =>
    intro x y hmod j hj
    cases j with
    | zero =>
      simp only [iterGen]
      rw [s17_mod2_of_mod_pow2 x t, s17_mod2_of_mod_pow2 y t, hmod]
    | succ j =>
      rw [iterGen_succ_arg, iterGen_succ_arg]
      have hdiv2 : (x / 2) % 2 ^ t = (y / 2) % 2 ^ t := by
        rw [s17_div2_mod_pow2, s17_div2_mod_pow2, hmod]
      have hx2 : x % 2 = y % 2 := by
        rw [s17_mod2_of_mod_pow2 x t, s17_mod2_of_mod_pow2 y t, hmod]
      have hfmod : f x % 2 ^ t = f y % 2 ^ t := by
        by_cases hpar : x % 2 = 0
        · have hx' : x = 2 * (x / 2) := by omega
          have hy' : y = 2 * (y / 2) := by omega
          rw [hx', hy', heven, heven]
          exact hdiv2
        · have hx' : x = 2 * (x / 2) + 1 := by omega
          have hy' : y = 2 * (y / 2) + 1 := by omega
          rw [hx', hy', hodd, hodd, Nat.add_mod (M * (x / 2)), Nat.add_mod (M * (y / 2)),
            Nat.mul_mod M (x / 2), Nat.mul_mod M (y / 2), hdiv2]
      exact iht (f x) (f y) hfmod j (by omega)

private theorem gen_realize_parity (f : Nat → Nat) (M dNat : Nat)
    (hModd : M % 2 = 1)
    (heven : ∀ m : Nat, f (2 * m) = m)
    (hodd : ∀ m : Nat, f (2 * m + 1) = M * m + dNat)
    (w : List Bool) :
    ∃ r₀ : Nat, r₀ < 2 ^ w.length ∧
      ∀ j : Nat, j < w.length → (iterGen f j r₀ % 2 = 1 ↔ nthBool w j = true) := by
  induction w with
  | nil => exact ⟨0, by decide, fun j hj => by simp at hj⟩
  | cons b bs ih =>
    rcases ih with ⟨r', hr'_lt, hr'_real⟩
    let k := bs.length
    cases b
    · refine ⟨2 * r', by simp [Nat.pow_succ]; omega, fun j hj => ?_⟩
      cases j with
      | zero => simp [iterGen, nthBool]
      | succ j =>
        rw [iterGen_succ_arg, heven]
        exact hr'_real j (by simpa using Nat.lt_of_succ_lt_succ hj)
    · obtain ⟨a, _, ha_mod⟩ := invM_mod_pow2 hModd k
      let dr := dNat % 2 ^ k
      have hdr_lt : dr ≤ 2 ^ k := Nat.le_of_lt (Nat.mod_lt dNat (Nat.pow_pos (by decide)))
      let delta := (r' + (2 ^ k - dr)) % 2 ^ k
      let m := (a * delta) % 2 ^ k
      have hm_lt : m < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hf_mod : f (2 * m + 1) % 2 ^ k = r' := by
        rw [hodd]
        have h1 : (M * m + dNat) % 2 ^ k = (M * (a * delta) + dr) % 2 ^ k := by
          rw [Nat.add_mod (M * m), Nat.mul_mod M m, Nat.mod_mod, ← Nat.mul_mod M (a * delta)]
          dsimp only [dr]
          rw [Nat.add_mod (M * (a * delta)), Nat.mod_mod, ← Nat.add_mod]
        have h2 : M * (a * delta) = (M * a) * delta := by ac_rfl
        rw [h1, h2, Nat.add_mod ((M * a) * delta), Nat.mul_mod (M * a) delta, ha_mod,
          ← Nat.mul_mod 1 delta, Nat.one_mul, ← Nat.add_mod]
        dsimp only [delta]
        rw [Nat.add_mod ((r' + (2 ^ k - dr)) % 2 ^ k), Nat.mod_mod, ← Nat.add_mod]
        have heq : r' + (2 ^ k - dr) + dr = r' + 2 ^ k := by omega
        rw [heq, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
        exact Nat.mod_eq_of_lt hr'_lt
      have hm_lt_pow : 2 * m + 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      refine ⟨2 * m + 1, hm_lt_pow, fun j hj => ?_⟩
      cases j with
      | zero => simp [iterGen, nthBool]; omega
      | succ j =>
        rw [iterGen_succ_arg]
        have hpar := gen_mod_pow2_parity f M dNat heven hodd k (f (2 * m + 1)) r'
          (by rw [hf_mod, Nat.mod_eq_of_lt hr'_lt]) j (by simpa using Nat.lt_of_succ_lt_succ hj)
        rw [hpar]
        exact hr'_real j (by simpa using Nat.lt_of_succ_lt_succ hj)

private theorem gen_bernstein_eq (f : Nat → Nat) (M : Nat) (c : Int)
    (hM3 : 3 ≤ M)
    (heven : ∀ m : Nat, f (2 * m) = m)
    (hodd_int : ∀ m : Nat, (2 * f (2 * m + 1) : Int) = (M : Int) * (2 * m + 1) + c)
    (w : List Bool) (n₀ : Nat)
    (hreal : ∀ j : Nat, j < w.length → (iterGen f j n₀ % 2 = 1 ↔ nthBool w j = true)) :
    ∀ t : Nat, t ≤ w.length →
      ∃ C : Nat, C < M ^ countOnes (w.take t) * 2 ^ t ∧
        (2 ^ t * iterGen f t n₀ : Int) = (M : Int) ^ countOnes (w.take t) * n₀ + c * (C : Int) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨0, Nat.mul_pos (Nat.pow_pos (by omega)) (by decide), ?_⟩
    simp [iterGen, countOnes, Int.pow_zero]
  | succ t iht =>
    obtain ⟨C, hC_lt, hC_eq⟩ := iht (by omega)
    have htake : w.take (t + 1) = w.take t ++ [nthBool w t] := s17_take_succ w t (by omega)
    rw [htake, countOnes_append]
    by_cases hodd_bit : nthBool w t = true
    · have hco1 : countOnes [nthBool w t] = 1 := by simp [hodd_bit, countOnes]
      have hy_odd : iterGen f t n₀ % 2 = 1 := (hreal t (by omega)).mpr hodd_bit
      have hy_eq : iterGen f t n₀ = 2 * (iterGen f t n₀ / 2) + 1 := by omega
      have hstep : (2 * iterGen f (t + 1) n₀ : Int) = (M : Int) * (iterGen f t n₀ : Int) + c := by
        have hfy : iterGen f (t + 1) n₀ = f (2 * (iterGen f t n₀ / 2) + 1) := by
          rw [iterGen, ← hy_eq]
        rw [hfy]
        have ho := hodd_int (iterGen f t n₀ / 2)
        have hhy : (M : Int) * (2 * ((iterGen f t n₀ / 2 : Nat) : Int) + 1) + c =
            (M : Int) * (iterGen f t n₀ : Int) + c := by
          have hne : 2 * ((iterGen f t n₀ / 2 : Nat) : Int) + 1 = (iterGen f t n₀ : Int) := by omega
          rw [hne]
        rw [← hhy]
        exact ho
      refine ⟨M * C + 2 ^ t, ?_, ?_⟩
      · have hMpos : 1 ≤ M ^ (countOnes (w.take t) + 1) := Nat.pow_pos (by omega)
        have hC1 : M * C + 2 ^ t < M * (M ^ countOnes (w.take t) * 2 ^ t) + 2 ^ t := by
          have := Nat.mul_lt_mul_of_pos_left hC_lt (by omega : 0 < M)
          omega
        have hC2 : M * (M ^ countOnes (w.take t) * 2 ^ t) =
            M ^ (countOnes (w.take t) + 1) * 2 ^ t := by
          rw [Nat.pow_succ]; ac_rfl
        rw [hC2] at hC1
        have hC3 : M ^ (countOnes (w.take t) + 1) * 2 ^ t + 2 ^ t ≤
            2 * (M ^ (countOnes (w.take t) + 1) * 2 ^ t) := by
          have hle1 := Nat.mul_le_mul_right (2 ^ t) hMpos
          rw [Nat.one_mul] at hle1
          omega
        have hC4 : M ^ (countOnes (w.take t) + 1) * 2 ^ (t + 1) =
            2 * (M ^ (countOnes (w.take t) + 1) * 2 ^ t) := by
          rw [Nat.pow_succ 2 t]; ac_rfl
        rw [hco1, hC4]
        omega
      · rw [hco1]
        have ha : (M : Int) * ((M : Int) ^ countOnes (w.take t) * (n₀ : Int) + c * (C : Int)) + c * (2 : Int) ^ t =
            (M : Int) ^ (countOnes (w.take t) + 1) * (n₀ : Int) + c * ((M : Int) * (C : Int) + (2 : Int) ^ t) := by
          rw [Int.mul_add, Int.pow_succ]
          have h1 : (M : Int) * ((M : Int) ^ countOnes (w.take t) * (n₀ : Int)) =
              (M : Int) ^ countOnes (w.take t) * (M : Int) * (n₀ : Int) := by ac_rfl
          have h2 : (M : Int) * (c * (C : Int)) = c * ((M : Int) * (C : Int)) := by ac_rfl
          have h3 : c * ((M : Int) * (C : Int) + (2 : Int) ^ t) =
              c * ((M : Int) * (C : Int)) + c * (2 : Int) ^ t := Int.mul_add _ _ _
          rw [h1, h2, h3]; omega
        calc ((2 : Int) ^ (t + 1) * (iterGen f (t + 1) n₀ : Int))
            = (2 : Int) ^ t * ((2 : Int) * (iterGen f (t + 1) n₀ : Int)) := by
                rw [Int.pow_succ]; ac_rfl
          _ = (2 : Int) ^ t * ((M : Int) * (iterGen f t n₀ : Int) + c) := by rw [hstep]
          _ = (M : Int) * ((2 : Int) ^ t * (iterGen f t n₀ : Int)) + c * (2 : Int) ^ t := by
                rw [Int.mul_add]; ac_rfl
          _ = (M : Int) * ((M : Int) ^ countOnes (w.take t) * n₀ + c * C) + c * (2 : Int) ^ t := by
                rw [hC_eq]
          _ = (M : Int) ^ (countOnes (w.take t) + 1) * n₀ + c * ((M * C + 2 ^ t : Nat) : Int) := by
                rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; exact ha
    · have hfb : nthBool w t = false := by cases h : nthBool w t <;> simp_all
      have hco0 : countOnes [nthBool w t] = 0 := by simp [hfb, countOnes]
      have hy_ev : iterGen f t n₀ % 2 = 0 := by
        by_cases h0 : iterGen f t n₀ % 2 = 0
        · exact h0
        · have h1 : iterGen f t n₀ % 2 = 1 := by omega
          have := (hreal t (by omega)).mp h1
          simp [hfb] at this
      have hy_eq : iterGen f t n₀ = 2 * (iterGen f t n₀ / 2) := by omega
      have hstep : iterGen f (t + 1) n₀ = iterGen f t n₀ / 2 := by
        rw [iterGen]; conv => lhs; rhs; rw [hy_eq]
        exact heven (iterGen f t n₀ / 2)
      refine ⟨C, ?_, ?_⟩
      · rw [hco0, Nat.add_zero]
        have hMpos : 1 ≤ M ^ countOnes (w.take t) := Nat.pow_pos (by omega)
        have h2pos : 1 ≤ 2 ^ t := Nat.pow_pos (by decide)
        have hlt1 : C < 2 * (M ^ countOnes (w.take t) * 2 ^ t) := by omega
        have h2a : M ^ countOnes (w.take t) * 2 ^ (t + 1) = 2 * (M ^ countOnes (w.take t) * 2 ^ t) := by
          rw [Nat.pow_succ 2 t]; ac_rfl
        rw [h2a]; exact hlt1
      · rw [hco0, Nat.add_zero]
        have h2y : 2 * iterGen f (t + 1) n₀ = iterGen f t n₀ := by rw [hstep]; omega
        have ha : (2 : Int) ^ (t + 1) * (iterGen f (t + 1) n₀ : Int) =
            (2 : Int) ^ t * ((2 * iterGen f (t + 1) n₀ : Nat) : Int) := by
          rw [Int.pow_succ, Int.natCast_mul]
          have : ((2 : Nat) : Int) = (2 : Int) := rfl
          rw [this]; ac_rfl
        calc ((2 : Int) ^ (t + 1) * (iterGen f (t + 1) n₀ : Int))
            = (2 : Int) ^ t * ((2 * iterGen f (t + 1) n₀ : Nat) : Int) := ha
          _ = (2 : Int) ^ t * (iterGen f t n₀ : Int) := by rw [h2y]
          _ = (M : Int) ^ countOnes (w.take t) * n₀ + c * C := hC_eq

private theorem s17_int_pow_eq (b e : Nat) : (b : Int) ^ e = ((b ^ e : Nat) : Int) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Int.pow_succ, ih, Nat.pow_succ, Int.natCast_mul]

/-- **Track L (`No-Go #23` Part 2): Raney Cyclic Minimum-Shift & Unified Bernstein Realizations (`45L` §2)**:
    (1) `2^{1000} < 3^{631}` (`dyadic_lo_witness`) and `631 * L < 1000 * S → 2^L < 3^S`;
    (2) Raney Cyclic Minimum-Shift Lemma: ANY word `w` with `1 ≤ |w|` and `1000 * S_{|w|}(w) > 631 * |w|`
        cyclically rotates to `w_rot = w.drop r ++ w.take r` satisfying `1000 * S_t(w_rot) > 631 * t`
        and `3^{S_t(w_rot)} > 2^t` for ALL `1 ≤ t ≤ |w|`;
    (3) Unified Bernstein Finite-Prefix Realization & Strict Growth across `3n+1`, `3n-1`, and `5n+1`:
        for ANY prefix `w` with `3^{S_t(w)} > 2^t` (`1 ≤ t ≤ |w|`), there exist explicit initial integers
        `n₀ ≥ 1` realizing `w` step-by-step with `f^t(n₀) > n₀` for ALL `1 ≤ t ≤ |w|`. -/
theorem nogo23_raney_cyclic_and_multimap :
    (2 ^ 1000 < 3 ^ 631 ∧ ∀ S L : Nat, 1 ≤ L → 631 * L < 1000 * S → 2 ^ L < 3 ^ S) ∧
    (∀ w : List Bool, 1 ≤ w.length → 631 * w.length < 1000 * countOnes w →
      ∃ r : Nat, r < w.length ∧
        (w.drop r ++ w.take r).length = w.length ∧
        countOnes (w.drop r ++ w.take r) = countOnes w ∧
        ∀ t : Nat, 1 ≤ t → t ≤ w.length →
          631 * t < 1000 * countOnes ((w.drop r ++ w.take r).take t) ∧
          2 ^ t < 3 ^ countOnes ((w.drop r ++ w.take r).take t)) ∧
    (∀ w : List Bool, (∀ t : Nat, 1 ≤ t → t ≤ w.length → 2 ^ t < 3 ^ countOnes (w.take t)) →
      (∃ n₀ : Nat, 1 ≤ n₀ ∧
        (∀ j : Nat, j < w.length → (iterT j n₀ % 2 = 1 ↔ nthBool w j = true)) ∧
        (∀ t : Nat, 1 ≤ t → t ≤ w.length → n₀ < iterT t n₀)) ∧
      (∃ n₀ : Nat, 1 ≤ n₀ ∧
        (∀ j : Nat, j < w.length → (iterTMinus j n₀ % 2 = 1 ↔ nthBool w j = true)) ∧
        (∀ t : Nat, 1 ≤ t → t ≤ w.length → n₀ < iterTMinus t n₀)) ∧
      (∃ n₀ : Nat, 1 ≤ n₀ ∧
        (∀ j : Nat, j < w.length → (iterT5 j n₀ % 2 = 1 ↔ nthBool w j = true)) ∧
        (∀ t : Nat, 1 ≤ t → t ≤ w.length → n₀ < iterT5 t n₀))) := by
  refine ⟨⟨pow2_1000_lt_pow3_631, fun S L hL h => pow3_gt_pow2_of_raney hL h⟩, raney_cyclic_shift, ?_⟩
  intro w hgrowth
  let L := w.length
  have hT_ev : ∀ m : Nat, T (2 * m) = m := T_even
  have hT_odd : ∀ m : Nat, T (2 * m + 1) = 3 * m + 2 := T_odd
  have hT_int : ∀ m : Nat, (2 * T (2 * m + 1) : Int) = (3 : Int) * (2 * m + 1) + 1 := by
    intro m; rw [T_odd]; omega
  have hT_it : ∀ t n : Nat, iterT t n = iterGen T t n :=
    iterGen_eq_iter (fun _ => rfl) (fun _ _ => rfl)
  have hTm_ev : ∀ m : Nat, TMinus (2 * m) = m := s17_TMinus_even
  have hTm_odd : ∀ m : Nat, TMinus (2 * m + 1) = 3 * m + 1 := s17_TMinus_odd
  have hTm_int : ∀ m : Nat, (2 * TMinus (2 * m + 1) : Int) = (3 : Int) * (2 * m + 1) + (-1) := by
    intro m; rw [s17_TMinus_odd]; omega
  have hTm_it : ∀ t n : Nat, iterTMinus t n = iterGen TMinus t n :=
    iterGen_eq_iter (fun _ => rfl) (fun _ _ => rfl)
  have hT5_ev : ∀ m : Nat, T5 (2 * m) = m := s17_T5_even
  have hT5_odd : ∀ m : Nat, T5 (2 * m + 1) = 5 * m + 3 := s17_T5_odd
  have hT5_int : ∀ m : Nat, (2 * T5 (2 * m + 1) : Int) = (5 : Int) * (2 * m + 1) + 1 := by
    intro m; rw [s17_T5_odd]; omega
  have hT5_it : ∀ t n : Nat, iterT5 t n = iterGen T5 t n :=
    iterGen_eq_iter (fun _ => rfl) (fun _ _ => rfl)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r₀, _, hr_real⟩ := gen_realize_parity T 3 2 (by decide) hT_ev hT_odd w
    let n₀ := r₀ + 2 ^ L
    have hn_pos : 1 ≤ n₀ := by have : 1 ≤ 2 ^ L := Nat.pow_pos (by decide : 0 < 2); omega
    have hmod_n : n₀ % 2 ^ L = r₀ % 2 ^ L := by
      dsimp only [n₀]; rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
    have hreal_n : ∀ j : Nat, j < L → (iterGen T j n₀ % 2 = 1 ↔ nthBool w j = true) := by
      intro j hj
      have hpar := gen_mod_pow2_parity T 3 2 hT_ev hT_odd L n₀ r₀ hmod_n j hj
      rw [hpar]; exact hr_real j hj
    refine ⟨n₀, hn_pos, fun j hj => by rw [hT_it]; exact hreal_n j hj, fun t ht1 htL => ?_⟩
    obtain ⟨C, _, hC_eq⟩ := gen_bernstein_eq T 3 1 (by decide) hT_ev hT_int w n₀ hreal_n t htL
    have hgt := hgrowth t ht1 htL
    rw [hT_it]
    have hmul : 2 ^ t * n₀ < 3 ^ countOnes (w.take t) * n₀ := Nat.mul_lt_mul_of_pos_right hgt hn_pos
    have hC_nat : 2 ^ t * iterGen T t n₀ = 3 ^ countOnes (w.take t) * n₀ + C := by
      have h2e : (2 : Int) ^ t = ((2 ^ t : Nat) : Int) := s17_int_pow_eq 2 t
      have h3e := s17_int_pow_eq 3 (countOnes (w.take t))
      rw [h2e, h3e, Int.one_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_add] at hC_eq
      exact Int.ofNat.inj hC_eq
    have hlt_nat : 2 ^ t * n₀ < 2 ^ t * iterGen T t n₀ := by omega
    by_cases hres : n₀ < iterGen T t n₀
    · exact hres
    · have hle : iterGen T t n₀ ≤ n₀ := by omega
      have := Nat.mul_le_mul_left (2 ^ t) hle
      omega
  · obtain ⟨r₀, _, hr_real⟩ := gen_realize_parity TMinus 3 1 (by decide) hTm_ev hTm_odd w
    let n₀ := r₀ + (3 ^ L + 1) * 2 ^ L
    have h3L_pos : 1 ≤ 3 ^ L := s17_pow3_pos L
    have h2L_pos : 1 ≤ 2 ^ L := Nat.pow_pos (by decide : 0 < 2)
    have hn_pos : 1 ≤ n₀ := by
      have hmul : 1 ≤ (3 ^ L + 1) * 2 ^ L := Nat.mul_pos (by omega) h2L_pos
      omega
    have hmod_n : n₀ % 2 ^ L = r₀ % 2 ^ L := by
      dsimp only [n₀]
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
    have hreal_n : ∀ j : Nat, j < L → (iterGen TMinus j n₀ % 2 = 1 ↔ nthBool w j = true) := by
      intro j hj
      have hpar := gen_mod_pow2_parity TMinus 3 1 hTm_ev hTm_odd L n₀ r₀ hmod_n j hj
      rw [hpar]; exact hr_real j hj
    refine ⟨n₀, hn_pos, fun j hj => by rw [hTm_it]; exact hreal_n j hj, fun t ht1 htL => ?_⟩
    obtain ⟨C, hC_lt, hC_eq⟩ := gen_bernstein_eq TMinus 3 (-1) (by decide) hTm_ev hTm_int w n₀ hreal_n t htL
    have hgt := hgrowth t ht1 htL
    rw [hTm_it]
    have hS_le : countOnes (w.take t) ≤ L := by
      clear hgrowth hreal_n hC_lt hC_eq hgt
      have hsum : countOnes (w.take t) + countOnes (w.drop t) = countOnes w := by
        rw [← countOnes_append, s17_take_drop_eq]
      have hco_le : ∀ u : List Bool, countOnes u ≤ u.length := by
        intro u; induction u with
        | nil => simp [countOnes]
        | cons x xs ih => cases x <;> simp [countOnes] <;> omega
      have := hco_le w
      omega
    have h3tL : 3 ^ countOnes (w.take t) ≤ 3 ^ L := Nat.pow_le_pow_right (by decide) hS_le
    have h2tL : 2 ^ t ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) htL
    have hC_bound : C < 3 ^ L * 2 ^ L := Nat.lt_of_lt_of_le hC_lt (Nat.mul_le_mul h3tL h2tL)
    have hn_gt_C : C < n₀ := by
      have h1 : 3 ^ L * 2 ^ L ≤ (3 ^ L + 1) * 2 ^ L := Nat.mul_le_mul_right (2 ^ L) (Nat.le_succ _)
      omega
    have hdiff_pos : 1 ≤ 3 ^ countOnes (w.take t) - 2 ^ t := by omega
    have hmul_diff : C < (3 ^ countOnes (w.take t) - 2 ^ t) * n₀ := by
      have h1 : n₀ ≤ (3 ^ countOnes (w.take t) - 2 ^ t) * n₀ := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right n₀ hdiff_pos
      omega
    have hC_nat : 2 ^ t * iterGen TMinus t n₀ + C = 3 ^ countOnes (w.take t) * n₀ := by
      have h2e : (2 : Int) ^ t = ((2 ^ t : Nat) : Int) := s17_int_pow_eq 2 t
      have h3e := s17_int_pow_eq 3 (countOnes (w.take t))
      rw [h2e, h3e, ← Int.natCast_mul, ← Int.natCast_mul] at hC_eq
      have hC_eq2 : ((2 ^ t * iterGen TMinus t n₀ : Nat) : Int) + (C : Int) =
          ((3 ^ countOnes (w.take t) * n₀ : Nat) : Int) := by omega
      rw [← Int.natCast_add] at hC_eq2
      exact Int.ofNat.inj hC_eq2
    have hmul_le : 2 ^ t * n₀ + C < 3 ^ countOnes (w.take t) * n₀ := by
      have h1 : 2 ^ t * n₀ + (3 ^ countOnes (w.take t) - 2 ^ t) * n₀ = 3 ^ countOnes (w.take t) * n₀ := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hgt)]
      omega
    have hlt_nat : 2 ^ t * n₀ < 2 ^ t * iterGen TMinus t n₀ := by omega
    by_cases hres : n₀ < iterGen TMinus t n₀
    · exact hres
    · have hle : iterGen TMinus t n₀ ≤ n₀ := by omega
      have := Nat.mul_le_mul_left (2 ^ t) hle
      omega
  · obtain ⟨r₀, _, hr_real⟩ := gen_realize_parity T5 5 3 (by decide) hT5_ev hT5_odd w
    let n₀ := r₀ + 2 ^ L
    have hn_pos : 1 ≤ n₀ := by have : 1 ≤ 2 ^ L := Nat.pow_pos (by decide : 0 < 2); omega
    have hmod_n : n₀ % 2 ^ L = r₀ % 2 ^ L := by
      dsimp only [n₀]; rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
    have hreal_n : ∀ j : Nat, j < L → (iterGen T5 j n₀ % 2 = 1 ↔ nthBool w j = true) := by
      intro j hj
      have hpar := gen_mod_pow2_parity T5 5 3 hT5_ev hT5_odd L n₀ r₀ hmod_n j hj
      rw [hpar]; exact hr_real j hj
    refine ⟨n₀, hn_pos, fun j hj => by rw [hT5_it]; exact hreal_n j hj, fun t ht1 htL => ?_⟩
    obtain ⟨C, _, hC_eq⟩ := gen_bernstein_eq T5 5 1 (by decide) hT5_ev hT5_int w n₀ hreal_n t htL
    have hgt3 := hgrowth t ht1 htL
    have h35 : 3 ^ countOnes (w.take t) ≤ 5 ^ countOnes (w.take t) :=
      Nat.pow_le_pow_left (by decide) _
    have hgt : 2 ^ t < 5 ^ countOnes (w.take t) := Nat.lt_of_lt_of_le hgt3 h35
    rw [hT5_it]
    have hmul : 2 ^ t * n₀ < 5 ^ countOnes (w.take t) * n₀ := Nat.mul_lt_mul_of_pos_right hgt hn_pos
    have hC_nat : 2 ^ t * iterGen T5 t n₀ = 5 ^ countOnes (w.take t) * n₀ + C := by
      have h2e : (2 : Int) ^ t = ((2 ^ t : Nat) : Int) := s17_int_pow_eq 2 t
      have h5e := s17_int_pow_eq 5 (countOnes (w.take t))
      rw [h2e, h5e, Int.one_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_add] at hC_eq
      exact Int.ofNat.inj hC_eq
    have hlt_nat : 2 ^ t * n₀ < 2 ^ t * iterGen T5 t n₀ := by omega
    by_cases hres : n₀ < iterGen T5 t n₀
    · exact hres
    · have hle : iterGen T5 t n₀ ≤ n₀ := by omega
      have := Nat.mul_le_mul_left (2 ^ t) hle
      omega

/-- **Track L (`No-Go #23` Part 3): SMB vs `bitPack` Scale Separation (`45L` §3)**:
    For ALL `P ≥ 1024`, `P^4 < 2^{P/20}`, yielding `L_SMB ≤ 4 * log2 P < P / 20 ≤ L_coll`
    whenever `80 * log2 P < P`, `L_SMB ≤ 4 * log2 P`, and `P ≤ 20 * L_coll`. -/
theorem nogo23_smb_bitpack_separation :
    (∀ P : Nat, 1024 ≤ P → P ^ 4 < 2 ^ (P / 20)) ∧
    (∀ P log2P L_smb L_coll : Nat,
      1024 ≤ P → 80 * log2P < P → L_smb ≤ 4 * log2P → P ≤ 20 * L_coll → L_smb < L_coll) := by
  constructor
  · have hq : ∀ q : Nat, 51 ≤ q → (20 * q + 19) ^ 4 < 2 ^ q := by
      intro q h51
      induction q with
      | zero => omega
      | succ k ihk =>
        by_cases hk : 51 ≤ k
        · have ih := ihk hk
          let x := 20 * k + 19
          have hx_ge : 1039 ≤ x := by dsimp only [x]; omega
          have h10 : 10 * (x + 20) ≤ 11 * x := by omega
          have h10_4 : (10 * (x + 20)) ^ 4 ≤ (11 * x) ^ 4 := by
            have h2 := Nat.mul_le_mul h10 h10
            have h4 := Nat.mul_le_mul h2 h2
            have ha : (10 * (x + 20)) ^ 4 = ((10 * (x + 20)) * (10 * (x + 20))) * ((10 * (x + 20)) * (10 * (x + 20))) := by
              rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
            have hb : (11 * x) ^ 4 = ((11 * x) * (11 * x)) * ((11 * x) * (11 * x)) := by
              rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
            rw [ha, hb]; exact h4
          have hx4_pos : 1 ≤ x ^ 4 := Nat.pow_pos (by omega)
          have hmul_10 : (10 * (x + 20)) ^ 4 = 10000 * (x + 20) ^ 4 := by rw [Nat.mul_pow]
          have hmul_11 : (11 * x) ^ 4 = 14641 * x ^ 4 := by rw [Nat.mul_pow]
          rw [hmul_10, hmul_11] at h10_4
          have hstep : (x + 20) ^ 4 < 2 * x ^ 4 := by omega
          have hx4 : x ^ 4 = (20 * k + 19) ^ 4 := rfl
          rw [hx4] at hstep
          have hnext : 20 * (k + 1) + 19 = x + 20 := by dsimp only [x]; omega
          rw [hnext, Nat.pow_succ 2 k, Nat.mul_comm (2 ^ k) 2]
          omega
        · have hk50 : k = 50 := by omega
          subst hk50
          decide
    intro P hP
    have hP51 : 51 ≤ P / 20 := by omega
    have hPle : P ≤ 20 * (P / 20) + 19 := by omega
    have hpow : P ^ 4 ≤ (20 * (P / 20) + 19) ^ 4 := Nat.pow_le_pow_left hPle 4
    exact Nat.lt_of_le_of_lt hpow (hq (P / 20) hP51)
  · intro P log2P L_smb L_coll _ hlog hs hcol
    omega

end CollatzResearch





