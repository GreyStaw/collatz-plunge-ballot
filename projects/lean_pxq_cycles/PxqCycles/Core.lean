/-!
# PxqCycles.Core: Pure-`Init` Generalized `(a, b, d)` Cycle Engine

Zero `Mathlib`, zero `sorry`, zero `axiom`, zero `native_decide`, **zero `Classical.choice`**
(axioms strictly inside `{propext, Quot.sound}`).

Provides the foundational definitions and constructive arithmetic/combinatorial identities
for periodic orbits of generalized `(a, b, d)` binary-branching maps (covering `3x+1`,
`5x+1`, `7x+1`, `3x+d`, `(3,5)`, and arbitrary coprime `2 ≤ a < b`, `d ≥ 1`), plus
signed-offset (`3x-1`, `5x-1`) control orbits.
-/

namespace PxqCycles

/-! ## Section 1: Basic Binary Word Primitives -/

/-- Number of `true` bits (Hamming weight) in a binary word. -/
def ones : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + ones bs

/-- Generalized `(a, b)` wave sum `C_{a,b}(W) = ∑_{m=0}^{r-1} a^{i_m} b^{r-1-m}`. -/
def wordCAb (a b : Nat) : List Bool → Nat
  | [] => 0
  | false :: bs => a * wordCAb a b bs
  | true :: bs => b ^ ones bs + a * wordCAb a b bs

/-- Left cyclic rotation by `s` positions. -/
def rotL (s : Nat) (w : List Bool) : List Bool :=
  match w with
  | [] => []
  | _ =>
    let k := s % w.length
    w.drop k ++ w.take k

/-- `q`-fold repetition of a binary word. -/
def repeatWord : Nat → List Bool → List Bool
  | 0, _ => []
  | q + 1, w => w ++ repeatWord q w

/-- Geometric sum `∑_{i=0}^{q-1} a^i b^{q-1-i}`. -/
def geomSum (a b : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => b ^ q + a * geomSum a b q

/-- Upper Christoffel word `dStar N r` of length `N` and weight `r`. -/
def dStar (N r : Nat) : List Bool :=
  (List.range N).map (fun j => decide ((j * r + N - 1) / N < ((j + 1) * r + N - 1) / N))

/-- Binary word morphism mapping `true ↦ u`, `false ↦ v`. -/
def applyMorph (u v : List Bool) : List Bool → List Bool
  | [] => []
  | true :: ws => u ++ applyMorph u v ws
  | false :: ws => v ++ applyMorph u v ws

/-- Hamming distance between two binary words. -/
def hammingDist : List Bool → List Bool → Nat
  | [], [] => 0
  | x :: xs, y :: ys => (if x == y then 0 else 1) + hammingDist xs ys
  | _, _ => 0

/-- Natural absolute difference `|x - y|`. -/
def natAbsDiff (x y : Nat) : Nat :=
  if x ≤ y then y - x else x - y

/-- Sorted list of `0`-based indices of `true` bits in a binary word. -/
def oneIndicesAux (idx : Nat) : List Bool → List Nat
  | [] => []
  | false :: bs => oneIndicesAux (idx + 1) bs
  | true :: bs => idx :: oneIndicesAux (idx + 1) bs

def oneIndices (w : List Bool) : List Nat :=
  oneIndicesAux 0 w

/-- `L^1` distance between two index lists of equal length. -/
def l1DistNat : List Nat → List Nat → Nat
  | [], [] => 0
  | x :: xs, y :: ys => natAbsDiff x y + l1DistNat xs ys
  | _, _ => 0

/-- Cyclic `L^1` swap distance `δ_cyc([W], [dStar N r])` minimized over all rotation pairs. -/
def deltaCyc (N r : Nat) (w : List Bool) : Nat :=
  let rotsW := (List.range N).map (fun s1 => oneIndices (rotL s1 w))
  let rotsS := (List.range N).map (fun s2 => oneIndices (rotL s2 (dStar N r)))
  rotsW.foldl (fun acc is1 =>
    rotsS.foldl (fun acc2 is2 => Nat.min acc2 (l1DistNat is1 is2)) acc) (N * r)

/-- Bitwise complement of a binary word. -/
def flipWord (w : List Bool) : List Bool :=
  w.map (fun b => !b)

/-- Binary bit-length `bitLen n`: `bitLen 0 = 0`, `bitLen n = ⌊log₂ n⌋ + 1` for `n ≥ 1`. -/
def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + bitLen ((n + 1) / 2)
termination_by n => n

/-- Exact integer square root `⌊√n⌋` via binary search. -/
def natSqrtAux (n lo hi : Nat) : Nat :=
  if h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    if mid * mid ≤ n then natSqrtAux n mid hi else natSqrtAux n lo mid
  else lo
termination_by hi - lo

def natSqrt (n : Nat) : Nat :=
  if n = 0 then 0 else natSqrtAux n 0 (n + 1)

/-- Exact integer cube root `⌊n^{1/3}⌋` via binary search. -/
def natCbrtAux (n lo hi : Nat) : Nat :=
  if h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    if mid * mid * mid ≤ n then natCbrtAux n mid hi else natCbrtAux n lo mid
  else lo
termination_by hi - lo

def natCbrt (n : Nat) : Nat :=
  if n = 0 then 0 else natCbrtAux n 0 (n + 1)

/-- Binomial coefficient `C(n, k)`. -/
def binCoeff : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binCoeff n k + binCoeff n (k + 1)

/-- Exhaustive list of all `2^N` binary words of length `N`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let rest := allBoolLists n
    rest.map (false :: ·) ++ rest.map (true :: ·)

/-- List of all binary words of length `N` and Hamming weight `r`. -/
def fixedWeightWords (N r : Nat) : List (List Bool) :=
  (allBoolLists N).filter (fun w => decide (ones w = r))

/-- Primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Strip all factors of a base `m ≥ 2` from `n`. -/
def stripBase (m : Nat) (n : Nat) : Nat :=
  if _h : m ≤ 1 ∨ n = 0 then n
  else if n % m = 0 then stripBase m (n / m)
  else n
termination_by n
decreasing_by
  have _hm : 2 ≤ m := by omega
  have hn : 0 < n := by omega
  exact Nat.div_lt_self hn (by omega)

/-- `{a, b}`-free core obtained by stripping all factors of `a` and `b` (for `a, b ≥ 2`). -/
def coreAb (a b n : Nat) : Nat :=
  stripBase b (stripBase a n)

/-! ## Section 2: Generalized `(a, b, d)` Periodic Orbit Formalism -/

/-- A periodic itinerary `(W, x)` of length `N ≥ 1` for the generalized `(a, b, d)`
    binary-branching system (`a ≥ 2, b ≥ 2, d ≥ 1`):
    - `W.length = N`,
    - `x` is `N`-periodic (`∀ t, x (t + N) = x t`) and positive (`∀ t, 1 ≤ x t`),
    - At every step `t`:
      if `W[t % N] = false`, `a * x (t + 1) = x t`;
      if `W[t % N] = true`,  `a * x (t + 1) = b * x t + d`. -/
structure IsAbCycle (a b d N : Nat) (W : List Bool) (x : Nat → Nat) : Prop where
  len_eq : W.length = N
  pos_len : 1 ≤ N
  periodic : ∀ t : Nat, x (t + N) = x t
  pos_val : ∀ t : Nat, 1 ≤ x t
  step : ∀ t : Nat,
    let idx := t % N
    have hidx : idx < W.length := by rw [len_eq]; exact Nat.mod_lt t pos_len
    if W[idx]'hidx then a * x (t + 1) = b * x t + d else a * x (t + 1) = x t

/-- Signed-offset `(a, b, -d)` periodic orbit (for `3x - 1`, `5x - 1` calibration). -/
structure IsNegAbCycle (a b d N : Nat) (W : List Bool) (x : Nat → Nat) : Prop where
  len_eq : W.length = N
  pos_len : 1 ≤ N
  periodic : ∀ t : Nat, x (t + N) = x t
  pos_val : ∀ t : Nat, 1 ≤ x t
  step : ∀ t : Nat,
    let idx := t % N
    have hidx : idx < W.length := by rw [len_eq]; exact Nat.mod_lt t pos_len
    if W[idx]'hidx then a * x (t + 1) + d = b * x t else a * x (t + 1) = x t

/-- Specialized total accelerated `px + q` map `T_{b,d}` for `a = 2` and odd `b, d`. -/
def stepPxq (b d n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (b * n + d) / 2

def iterPxq (b d : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterPxq b d k (stepPxq b d n)

def parityWordPxq (b d N x0 : Nat) : List Bool :=
  (List.range N).map (fun j => decide (iterPxq b d j x0 % 2 = 1))

theorem iterPxq_add (b d j k n : Nat) :
    iterPxq b d (j + k) n = iterPxq b d k (iterPxq b d j n) := by
  induction j generalizing n with
  | zero => simp [iterPxq]
  | succ j ih =>
    rw [Nat.succ_add]
    simp only [iterPxq]
    exact ih (stepPxq b d n)

theorem iterPxq_succ_right (b d k n : Nat) :
    iterPxq b d (k + 1) n = stepPxq b d (iterPxq b d k n) := by
  rw [iterPxq_add]; rfl

theorem iterPxq_periodic_of_cycle {b d N x0 : Nat} (hcyc : iterPxq b d N x0 = x0) :
    ∀ t : Nat, iterPxq b d (t + N) x0 = iterPxq b d t x0 := by
  intro t
  rw [Nat.add_comm, iterPxq_add, hcyc]

theorem iterPxq_mod_cycle {b d N x0 : Nat} (_hN : 1 ≤ N) (hcyc : iterPxq b d N x0 = x0) :
    ∀ t : Nat, iterPxq b d t x0 = iterPxq b d (t % N) x0 := by
  intro t
  have hmul : ∀ q : Nat, iterPxq b d (N * q) x0 = x0 := by
    intro q; induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, iterPxq_add, ih, hcyc]
  have hdiv := Nat.div_add_mod t N
  conv => lhs; rw [← hdiv, iterPxq_add, hmul (t / N)]

/-- Every positive periodic orbit of `iterPxq b d` (odd `b`, odd `d`) is an `IsAbCycle 2 b d`. -/
theorem iterPxq_isAbCycle {b d N x0 : Nat}
    (hb : b % 2 = 1) (hd : d % 2 = 1) (hN : 1 ≤ N)
    (hcyc : iterPxq b d N x0 = x0)
    (hpos : ∀ j < N, 1 ≤ iterPxq b d j x0) :
    IsAbCycle 2 b d N (parityWordPxq b d N x0) (fun t => iterPxq b d t x0) where
  len_eq := by simp [parityWordPxq]
  pos_len := hN
  periodic := iterPxq_periodic_of_cycle hcyc
  pos_val := fun t => by
    rw [iterPxq_mod_cycle hN hcyc t]
    exact hpos (t % N) (Nat.mod_lt t hN)
  step := fun t => by
    dsimp only
    have hmod_lt : t % N < N := Nat.mod_lt t hN
    have hget : (parityWordPxq b d N x0)[t % N]'(by simp [parityWordPxq]; exact hmod_lt) =
        decide (iterPxq b d (t % N) x0 % 2 = 1) := by
      simp [parityWordPxq]
    rw [hget, ← iterPxq_mod_cycle hN hcyc t, iterPxq_succ_right]
    unfold stepPxq
    by_cases hpar : iterPxq b d t x0 % 2 = 1
    · simp only [hpar, decide_True, ↓reduceIte]
      rw [if_neg (by decide : ¬ (1 = 0))]
      have heven : (b * iterPxq b d t x0 + d) % 2 = 0 := by
        have hm : (b * iterPxq b d t x0) % 2 = (b % 2) * (iterPxq b d t x0 % 2) % 2 := Nat.mul_mod _ _ _
        rw [hb, hpar] at hm
        omega
      omega
    · have hev : iterPxq b d t x0 % 2 = 0 := by omega
      simp only [hpar, decide_False, Bool.false_eq_true, ↓reduceIte, if_pos hev]
      omega

/-! ## Section 3: Core Word, Rotation, and Wave-Sum Identities -/

theorem ones_append (u v : List Bool) : ones (u ++ v) = ones u + ones v := by
  induction u with
  | nil => simp [ones]
  | cons x xs ih => simp [ones, ih]; omega

theorem ones_le_length (w : List Bool) : ones w ≤ w.length := by
  induction w with
  | nil => simp [ones]
  | cons x xs ih => cases x <;> simp [ones] <;> omega

theorem ones_replicate_true (k : Nat) : ones (List.replicate k true) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate, ones, ih]; omega

theorem ones_replicate_false (k : Nat) : ones (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate, ones, ih]

theorem rotL_nil (s : Nat) : rotL s [] = [] := rfl

theorem rotL_length (s : Nat) (w : List Bool) : (rotL s w).length = w.length := by
  cases w with
  | nil => rfl
  | cons x xs =>
    unfold rotL
    simp only [List.length_append, List.length_drop, List.length_take]
    have hlt : s % (x :: xs).length < (x :: xs).length := Nat.mod_lt s (by simp)
    omega

theorem ones_rotL (s : Nat) (w : List Bool) : ones (rotL s w) = ones w := by
  cases w with
  | nil => rfl
  | cons x xs =>
    unfold rotL
    rw [ones_append, Nat.add_comm, ← ones_append, List.take_append_drop]

theorem rotL_zero (w : List Bool) : rotL 0 w = w := by
  cases w with
  | nil => rfl
  | cons x xs => unfold rotL; simp

theorem rotL_mod (s : Nat) (w : List Bool) : rotL (s % w.length) w = rotL s w := by
  cases w with
  | nil => rfl
  | cons x xs => unfold rotL; simp [Nat.mod_mod]

theorem rotL_getElem (s : Nat) (w : List Bool) (j : Nat) (hj : j < (rotL s w).length) :
    (rotL s w)[j]'hj = w[(s + j) % w.length]'(by
      rw [rotL_length] at hj; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)) := by
  cases w with
  | nil => simp [rotL] at hj
  | cons x xs =>
    have hN : 0 < (x :: xs).length := by simp
    have hjN : j < (x :: xs).length := by rwa [rotL_length] at hj
    let k := s % (x :: xs).length
    have hk : k < (x :: xs).length := Nat.mod_lt s hN
    have hrot : rotL s (x :: xs) = (x :: xs).drop k ++ (x :: xs).take k := rfl
    have hlen_drop : ((x :: xs).drop k).length = (x :: xs).length - k := List.length_drop k (x :: xs)
    have hidx : ∀ (l1 l2 : List Bool) (h1 : l1 = l2) (i : Nat) (hi1 : i < l1.length),
        l1[i]'hi1 = l2[i]'(h1 ▸ hi1) := fun _ _ h _ _ => by subst h; rfl
    rw [hidx _ _ hrot j hj]
    by_cases hlt : j < (x :: xs).length - k
    · rw [List.getElem_append_left (by omega), List.getElem_drop]
      congr 1
      have hmod_eq : (s + j) % (x :: xs).length = k + j := by
        have h1 : (s + j) % (x :: xs).length = (s % (x :: xs).length + j % (x :: xs).length) % (x :: xs).length :=
          Nat.add_mod s j (x :: xs).length
        rw [h1, Nat.mod_eq_of_lt hjN]
        exact Nat.mod_eq_of_lt (by omega)
      exact hmod_eq.symm
    · rw [List.getElem_append_right (by omega), List.getElem_take]
      congr 1
      have hmod_eq : (s + j) % (x :: xs).length = j - ((x :: xs).length - k) := by
        have h1 : (s + j) % (x :: xs).length = (k + j) % (x :: xs).length := by
          dsimp [k]; rw [Nat.add_mod s j]
          have hj' : j % (xs.length + 1) = j := Nat.mod_eq_of_lt hjN
          rw [hj']
        rw [h1]
        have h2 : k + j = (j - ((x :: xs).length - k)) + 1 * (x :: xs).length := by omega
        rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hlen_drop]
      exact hmod_eq.symm

theorem rotL_add (s1 s2 : Nat) (w : List Bool) : rotL s2 (rotL s1 w) = rotL (s1 + s2) w := by
  cases w with
  | nil => rfl
  | cons x xs =>
    apply List.ext_getElem
    · simp [rotL_length]
    · intro j hj1 hj2
      rw [rotL_getElem s2 (rotL s1 (x :: xs)) j hj1, rotL_getElem s1 (x :: xs), rotL_getElem (s1 + s2) (x :: xs) j hj2]
      congr 1
      simp only [rotL_length]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem rotL_append_left (u v : List Bool) : rotL u.length (u ++ v) = v ++ u := by
  cases u with
  | nil => simp [rotL_zero]
  | cons x xs =>
    have hcons : (x :: xs) ++ v = x :: (xs ++ v) := rfl
    rw [hcons]
    change (x :: (xs ++ v)).drop ((x :: xs).length % (x :: (xs ++ v)).length) ++
      (x :: (xs ++ v)).take ((x :: xs).length % (x :: (xs ++ v)).length) = v ++ (x :: xs)
    rw [← hcons]
    by_cases hv : v.length = 0
    · have hvnil : v = [] := List.length_eq_zero.mp hv
      subst hvnil
      simp
    · have hlt' : (x :: xs).length < ((x :: xs) ++ v).length := by simp; omega
      rw [Nat.mod_eq_of_lt hlt',
          List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append,
          List.take_append_of_le_length (Nat.le_refl _), List.take_length]

theorem repeatWord_length (q : Nat) (w : List Bool) :
    (repeatWord q w).length = q * w.length := by
  induction q with
  | zero => simp [repeatWord]
  | succ q ih => simp [repeatWord, ih, Nat.succ_mul, Nat.add_comm]

theorem ones_repeatWord (q : Nat) (w : List Bool) :
    ones (repeatWord q w) = q * ones w := by
  induction q with
  | zero => simp [repeatWord, ones]
  | succ q ih => simp [repeatWord, ones_append, ih, Nat.succ_mul, Nat.add_comm]

theorem repeatWord_getElem (q : Nat) (w : List Bool) (j : Nat) (hj : j < (repeatWord q w).length) :
    (repeatWord q w)[j]'hj = w[j % w.length]'(by
      have hw : 0 < w.length := by
        rw [repeatWord_length] at hj
        cases h : w.length with
        | zero => rw [h, Nat.mul_zero] at hj; omega
        | succ _ => omega
      exact Nat.mod_lt j hw) := by
  induction q generalizing j with
  | zero => simp [repeatWord] at hj
  | succ q ih =>
    simp only [repeatWord]
    by_cases hlt : j < w.length
    · rw [List.getElem_append_left hlt]
      congr 1; exact (Nat.mod_eq_of_lt hlt).symm
    · rw [List.getElem_append_right (by omega)]
      have hj' : j - w.length < (repeatWord q w).length := by
        simp only [repeatWord, List.length_append] at hj; omega
      rw [ih (j - w.length) hj']
      congr 1
      have hw : 0 < w.length := by
        rw [repeatWord_length] at hj'
        cases h : w.length with
        | zero => rw [h, Nat.mul_zero] at hj'; omega
        | succ _ => omega
      have h1 : j = (j - w.length) + 1 * w.length := by omega
      conv => rhs; rw [h1, Nat.add_mul_mod_self_right]

theorem rotL_repeatWord (s q : Nat) (w : List Bool) :
    rotL s (repeatWord q w) = repeatWord q (rotL s w) := by
  cases q with
  | zero => simp [repeatWord, rotL]
  | succ q =>
    cases w with
    | nil =>
      have hnil : ∀ m : Nat, repeatWord m [] = [] := by
        intro m; induction m with | zero => rfl | succ m ih => simp [repeatWord, ih]
      rw [hnil (q + 1), rotL_nil, hnil (q + 1)]
    | cons x xs =>
      apply List.ext_getElem
      · simp [rotL_length, repeatWord_length]
      · intro j hj1 hj2
        rw [rotL_getElem s _ j hj1, repeatWord_getElem (q + 1) (x :: xs),
            repeatWord_getElem (q + 1) (rotL s (x :: xs)) j hj2, rotL_getElem s (x :: xs)]
        congr 1
        simp only [repeatWord_length, rotL_length]
        rw [Nat.mod_mul_left_mod]
        have hm1 : (s + j) % (x :: xs).length = (s % (x :: xs).length + j % (x :: xs).length) % (x :: xs).length :=
          Nat.add_mod _ _ _
        have hm2 : (s + j % (x :: xs).length) % (x :: xs).length =
            (s % (x :: xs).length + j % (x :: xs).length % (x :: xs).length) % (x :: xs).length :=
          Nat.add_mod _ _ _
        rw [hm1, hm2, Nat.mod_mod]

/-- Fundamental wave-sum concatenation identity:
    `C_{a,b}(u ++ v) = b^{ones v} * C_{a,b}(u) + a^{|u|} * C_{a,b}(v)`. -/
theorem wordCAb_append (a b : Nat) (u v : List Bool) :
    wordCAb a b (u ++ v) = b ^ ones v * wordCAb a b u + a ^ u.length * wordCAb a b v := by
  induction u with
  | nil => simp [wordCAb]
  | cons x xs ih =>
    cases x with
    | false =>
      change a * wordCAb a b (xs ++ v) =
        b ^ ones v * (a * wordCAb a b xs) + a ^ (xs.length + 1) * wordCAb a b v
      rw [ih, Nat.mul_add, Nat.pow_succ]; ac_rfl
    | true =>
      change b ^ ones (xs ++ v) + a * wordCAb a b (xs ++ v) =
        b ^ ones v * (b ^ ones xs + a * wordCAb a b xs) + a ^ (xs.length + 1) * wordCAb a b v
      rw [ones_append, Nat.pow_add, ih, Nat.mul_add, Nat.mul_add, Nat.pow_succ]; ac_rfl

theorem wordCAb_append_false (a b : Nat) (w : List Bool) :
    wordCAb a b (w ++ [false]) = wordCAb a b w := by
  rw [wordCAb_append]; simp [wordCAb, ones]

theorem wordCAb_replicate_false (a b k : Nat) :
    wordCAb a b (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate, wordCAb, ih]

theorem wordCAb_replicate_true_mul_sub (a b k : Nat) (hab : a ≤ b) :
    (b - a) * wordCAb a b (List.replicate k true) = b ^ k - a ^ k := by
  induction k with
  | zero => simp [List.replicate, wordCAb]
  | succ k ih =>
    simp only [List.replicate, wordCAb, ones_replicate_true]
    rw [Nat.mul_add, show (b - a) * (a * wordCAb a b (List.replicate k true)) =
        a * ((b - a) * wordCAb a b (List.replicate k true)) by ac_rfl, ih]
    have hpow : a ^ k ≤ b ^ k := Nat.pow_le_pow_left hab k
    have h1 : (b - a) * b ^ k = b ^ (k + 1) - a * b ^ k := by
      rw [Nat.mul_sub_right_distrib, Nat.pow_succ, Nat.mul_comm (b ^ k) b]
    have h2 : a * (b ^ k - a ^ k) = a * b ^ k - a ^ (k + 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.pow_succ, Nat.mul_comm (a ^ k) a]
    have h3 : a * b ^ k ≤ b ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (b ^ k) b]; exact Nat.mul_le_mul_right _ hab
    have h4 : a ^ (k + 1) ≤ a * b ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm (a ^ k) a]; exact Nat.mul_le_mul_left _ hpow
    rw [h1, h2]; omega

theorem geomSum_mul_sub (a b q : Nat) (hle : b ≤ a) :
    (a - b) * geomSum a b q = a ^ q - b ^ q := by
  induction q with
  | zero => simp [geomSum]
  | succ q ih =>
    simp only [geomSum]
    rw [Nat.mul_add, show (a - b) * (a * geomSum a b q) = a * ((a - b) * geomSum a b q) by ac_rfl, ih]
    have hpow : b ^ q ≤ a ^ q := Nat.pow_le_pow_left hle q
    have h1 : (a - b) * b ^ q = a * b ^ q - b ^ (q + 1) := by
      rw [Nat.mul_sub_right_distrib, Nat.pow_succ, Nat.mul_comm (b ^ q) b]
    have h2 : a * (a ^ q - b ^ q) = a ^ (q + 1) - a * b ^ q := by
      rw [Nat.mul_sub_left_distrib, Nat.pow_succ, Nat.mul_comm (a ^ q) a]
    have h3 : b ^ (q + 1) ≤ a * b ^ q := by
      rw [Nat.pow_succ, Nat.mul_comm (b ^ q) b]; exact Nat.mul_le_mul_right _ hle
    have h4 : a * b ^ q ≤ a ^ (q + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (a ^ q) a]; exact Nat.mul_le_mul_left _ hpow
    rw [h1, h2]; omega

theorem wordCAb_repeatWord (a b q : Nat) (w : List Bool) :
    wordCAb a b (repeatWord q w) = geomSum (a ^ w.length) (b ^ ones w) q * wordCAb a b w := by
  induction q with
  | zero => simp [repeatWord, wordCAb, geomSum]
  | succ q ih =>
    simp only [repeatWord, wordCAb_append, ones_repeatWord, geomSum, ih]
    rw [← Nat.pow_mul, Nat.mul_comm (ones w) q, Nat.pow_mul, Nat.add_mul, Nat.mul_assoc]

/-! ## Section 4: Generalized Böhm–Sontacchi Equation & Coprimality -/

theorem list_take_succ_append {α : Type} (l : List α) (k : Nat) (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]'hk] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (x :: ·) (ih k' (by simp at hk; omega))

theorem ab_cycle_prefix_eq {a b d N : Nat} {W : List Bool} {x : Nat → Nat}
    (hcyc : IsAbCycle a b d N W x) (s : Nat) :
    ∀ k : Nat, k ≤ N →
      a ^ k * x (s + k) = b ^ ones ((rotL s W).take k) * x s + d * wordCAb a b ((rotL s W).take k) := by
  intro k
  induction k with
  | zero => intro _; simp [wordCAb, ones]
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    have hlen_rot : (rotL s W).length = N := by rw [rotL_length, hcyc.len_eq]
    have hk_lt : k < (rotL s W).length := by omega
    have htake : (rotL s W).take (k + 1) = (rotL s W).take k ++ [(rotL s W)[k]'hk_lt] :=
      list_take_succ_append (rotL s W) k hk_lt
    have hbit_eq : (rotL s W)[k]'hk_lt = W[(s + k) % N]'(by rw [hcyc.len_eq]; exact Nat.mod_lt _ hcyc.pos_len) := by
      have hg := rotL_getElem s W k hk_lt
      simp only [hcyc.len_eq] at hg
      exact hg
    have hstep := hcyc.step (s + k)
    dsimp only at hstep
    rw [← hbit_eq] at hstep
    rw [htake, ones_append, wordCAb_append, List.length_take, hlen_rot, Nat.min_eq_left (by omega)]
    rw [Nat.pow_succ, Nat.mul_assoc (a ^ k) a, show s + (k + 1) = (s + k) + 1 by omega]
    cases hb : (rotL s W)[k]'hk_lt with
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hstep
      simp only [ones, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, wordCAb, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
      rw [hstep, hih]
    | true =>
      simp only [hb, ↓reduceIte] at hstep
      simp only [ones, ↓reduceIte, Nat.add_zero, wordCAb, Nat.pow_zero, Nat.mul_zero, Nat.add_zero]
      rw [hstep, Nat.mul_add, show a ^ k * (b * x (s + k)) = b * (a ^ k * x (s + k)) by ac_rfl,
          hih, Nat.mul_add, Nat.pow_add, Nat.pow_one]
      have h1 : b * (b ^ ones ((rotL s W).take k) * x s) = b ^ ones ((rotL s W).take k) * b * x s := by ac_rfl
      have h2 : b * (d * wordCAb a b ((rotL s W).take k)) + a ^ k * d =
          d * (b * wordCAb a b ((rotL s W).take k) + a ^ k) := by rw [Nat.mul_add]; ac_rfl
      rw [h1, Nat.add_assoc, h2, Nat.mul_one]

/-- **Generalized Böhm–Sontacchi Cycle Equation**:
    At every rotation `s`, `(a^N - b^r) * x s = d * C_{a,b}(rotL s W)`. -/
theorem ab_cycle_equation {a b d N : Nat} {W : List Bool} {x : Nat → Nat}
    (hcyc : IsAbCycle a b d N W x) (s : Nat) :
    (a ^ N - b ^ ones W) * x s = d * wordCAb a b (rotL s W) := by
  have h := ab_cycle_prefix_eq hcyc s N (Nat.le_refl N)
  have hlen : (rotL s W).length = N := by rw [rotL_length, hcyc.len_eq]
  rw [List.take_of_length_le (by omega), ones_rotL, hcyc.periodic s] at h
  rw [Nat.mul_sub_right_distrib]
  omega

/-- Every positive `(a, b, d)`-cycle with `d ≥ 1` and `ones W ≥ 1` satisfies `b^r < a^N`. -/
theorem ab_cycle_growth_bound {a b d N : Nat} {W : List Bool} {x : Nat → Nat}
    (hcyc : IsAbCycle a b d N W x) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (hr : 1 ≤ ones W) :
    b ^ ones W < a ^ N := by
  have h := ab_cycle_prefix_eq hcyc 0 N (Nat.le_refl N)
  have hlen : (rotL 0 W).length = N := by rw [rotL_length, hcyc.len_eq]
  rw [List.take_of_length_le (by omega), ones_rotL, rotL_zero, hcyc.periodic 0] at h
  have hC_pos : 0 < wordCAb a b W := by
    suffices ∀ u : List Bool, 1 ≤ ones u → 0 < wordCAb a b u from this W hr
    intro u
    induction u with
    | nil => intro h0; simp [ones] at h0
    | cons bit rest ih =>
      cases bit with
      | false =>
        intro ho; simp [ones] at ho
        simp only [wordCAb]; exact Nat.mul_pos ha (ih ho)
      | true =>
        intro _; simp only [wordCAb]
        have hp : 0 < b ^ ones rest := Nat.pow_pos hb
        omega
  have hx0 : 1 ≤ x 0 := hcyc.pos_val 0
  have hdC : 1 ≤ d * wordCAb a b W := Nat.mul_pos hd hC_pos
  have hlt : b ^ ones W * x 0 < a ^ N * x 0 := by omega
  match Nat.lt_or_ge (b ^ ones W) (a ^ N) with
  | Or.inl hlt' => exact hlt'
  | Or.inr hge => exact False.elim (by have := Nat.mul_le_mul_right (x 0) hge; omega)

/-- Signed-offset (`a^N < b^r`) cycle equation for `IsNegAbCycle`:
    `(b^r - a^N) * x s = d * C_{a,b}(rotL s W)`. -/
theorem neg_ab_cycle_prefix_eq {a b d N : Nat} {W : List Bool} {x : Nat → Nat}
    (hcyc : IsNegAbCycle a b d N W x) (s : Nat) :
    ∀ k : Nat, k ≤ N →
      a ^ k * x (s + k) + d * wordCAb a b ((rotL s W).take k) = b ^ ones ((rotL s W).take k) * x s := by
  intro k
  induction k with
  | zero => intro _; simp [wordCAb, ones]
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    have hlen_rot : (rotL s W).length = N := by rw [rotL_length, hcyc.len_eq]
    have hk_lt : k < (rotL s W).length := by omega
    have htake : (rotL s W).take (k + 1) = (rotL s W).take k ++ [(rotL s W)[k]'hk_lt] :=
      list_take_succ_append (rotL s W) k hk_lt
    have hbit_eq : (rotL s W)[k]'hk_lt = W[(s + k) % N]'(by rw [hcyc.len_eq]; exact Nat.mod_lt _ hcyc.pos_len) := by
      have hg := rotL_getElem s W k hk_lt
      simp only [hcyc.len_eq] at hg
      exact hg
    have hstep := hcyc.step (s + k)
    dsimp only at hstep
    rw [← hbit_eq] at hstep
    rw [htake, ones_append, wordCAb_append, List.length_take, hlen_rot, Nat.min_eq_left (by omega)]
    rw [Nat.pow_succ, Nat.mul_assoc (a ^ k) a, show s + (k + 1) = (s + k) + 1 by omega]
    cases hb : (rotL s W)[k]'hk_lt with
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hstep
      simp only [ones, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, wordCAb, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
      rw [hstep, hih]
    | true =>
      simp only [hb, ↓reduceIte] at hstep
      simp only [ones, ↓reduceIte, Nat.add_zero, wordCAb, Nat.pow_zero, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
      have hmul_step : a ^ k * (a * x (s + k + 1)) + a ^ k * d = b * (a ^ k * x (s + k)) := by
        rw [← Nat.mul_add, hstep]; ac_rfl
      have hmul_ih : b * (a ^ k * x (s + k)) + b * (d * wordCAb a b ((rotL s W).take k)) =
          b ^ (ones ((rotL s W).take k) + 1) * x s := by
        rw [← Nat.mul_add, hih, Nat.pow_succ]; ac_rfl
      rw [Nat.mul_add, Nat.pow_one]
      have hre : d * (b * wordCAb a b ((rotL s W).take k)) = b * (d * wordCAb a b ((rotL s W).take k)) := by ac_rfl
      have hre2 : d * a ^ k = a ^ k * d := by ac_rfl
      rw [hre, hre2]; omega

theorem neg_ab_cycle_equation {a b d N : Nat} {W : List Bool} {x : Nat → Nat}
    (hcyc : IsNegAbCycle a b d N W x) (s : Nat) :
    (b ^ ones W - a ^ N) * x s = d * wordCAb a b (rotL s W) := by
  have h := neg_ab_cycle_prefix_eq hcyc s N (Nat.le_refl N)
  have hlen : (rotL s W).length = N := by rw [rotL_length, hcyc.len_eq]
  rw [List.take_of_length_le (by omega), ones_rotL, hcyc.periodic s] at h
  rw [Nat.mul_sub_right_distrib]
  omega

/-! ## Section 5: GCD, Coprimality, Rotation Invariance & Fixed-Weight Injectivity -/

/-- Constructive Bézout identity on `Nat` (zero `Classical.choice`):
    `∃ u v : Int, u * a + v * b = gcd a b`. -/
theorem bezout_gcd (a b : Nat) : ∃ u v : Int, u * (a : Int) + v * (b : Int) = (Nat.gcd a b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    cases a with
    | zero => exact ⟨0, 1, by simp⟩
    | succ a' =>
      have hlt : b % (a' + 1) < a' + 1 := Nat.mod_lt b (Nat.succ_pos a')
      obtain ⟨u, v, huv⟩ := ih (b % (a' + 1)) hlt (a' + 1)
      have hgcd : Nat.gcd (a' + 1) b = Nat.gcd (b % (a' + 1)) (a' + 1) := by
        rw [Nat.gcd_rec]
      have hdiv : ((b % (a' + 1) : Nat) : Int) = (b : Int) - ((b / (a' + 1) : Nat) : Int) * ((a' + 1 : Nat) : Int) := by
        have h := Nat.div_add_mod b (a' + 1)
        have hI : ((a' + 1 : Nat) : Int) * ((b / (a' + 1) : Nat) : Int) + ((b % (a' + 1) : Nat) : Int) = (b : Int) := by
          exact_mod_cast h
        rw [Int.mul_comm] at hI; omega
      refine ⟨v - u * ((b / (a' + 1) : Nat) : Int), u, ?_⟩
      rw [hgcd, ← huv, hdiv]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc u]
      omega

theorem dvd_of_gcd_one_mul_left {d a b : Nat} (hcop : Nat.gcd d a = 1) (hdvd : d ∣ a * b) :
    d ∣ b := by
  obtain ⟨u, v, huv⟩ := bezout_gcd d a
  rw [hcop] at huv
  rcases hdvd with ⟨k, hk⟩
  have hI : (b : Int) = (d : Int) * (u * (b : Int) + v * (k : Int)) := by
    have hkI : (a : Int) * (b : Int) = (d : Int) * (k : Int) := by exact_mod_cast hk
    have h1 : (u * (d : Int) + v * (a : Int)) * (b : Int) = (b : Int) := by
      rw [huv]; exact Int.one_mul (b : Int)
    rw [Int.add_mul, Int.mul_assoc v, hkI] at h1
    rw [Int.mul_add]
    have t1 : (d : Int) * (u * (b : Int)) = u * (d : Int) * (b : Int) := by ac_rfl
    have t2 : (d : Int) * (v * (k : Int)) = v * ((d : Int) * (k : Int)) := by ac_rfl
    rw [t1, t2, h1]
  have hdvdI : (d : Int) ∣ (b : Int) := ⟨u * (b : Int) + v * (k : Int), hI⟩
  exact Int.ofNat_dvd.mp hdvdI

theorem gcd_mul_right_eq_one {m a b : Nat} (ha : Nat.gcd m a = 1) (hb : Nat.gcd m b = 1) :
    Nat.gcd m (a * b) = 1 := by
  let g := Nat.gcd m (a * b)
  have hgm : g ∣ m := Nat.gcd_dvd_left m (a * b)
  have hgab : g ∣ a * b := Nat.gcd_dvd_right m (a * b)
  have hga : Nat.gcd g a = 1 := by
    have h1 : Nat.gcd g a ∣ m := Nat.dvd_trans (Nat.gcd_dvd_left g a) hgm
    have h2 : Nat.gcd g a ∣ Nat.gcd m a := Nat.dvd_gcd h1 (Nat.gcd_dvd_right g a)
    rw [ha] at h2; exact Nat.eq_one_of_dvd_one h2
  have hgb : g ∣ b := dvd_of_gcd_one_mul_left hga hgab
  have hg1 : g ∣ Nat.gcd m b := Nat.dvd_gcd hgm hgb
  rw [hb] at hg1
  exact Nat.eq_one_of_dvd_one hg1

theorem gcd_pow_right_eq_one {m n : Nat} (h : Nat.gcd m n = 1) (k : Nat) :
    Nat.gcd m (n ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact gcd_mul_right_eq_one ih h

theorem gcd_pow_left_eq_one {m n : Nat} (h : Nat.gcd m n = 1) (k : Nat) :
    Nat.gcd (m ^ k) n = 1 := by
  rw [Nat.gcd_comm]
  exact gcd_pow_right_eq_one (by rwa [Nat.gcd_comm]) k

theorem gcd_pow_pow_eq_one {m n : Nat} (h : Nat.gcd m n = 1) (j k : Nat) :
    Nat.gcd (m ^ j) (n ^ k) = 1 :=
  gcd_pow_right_eq_one (gcd_pow_left_eq_one h j) k

theorem gcd_sub_right_eq_one {x y m : Nat} (hdiv : m ∣ x) (hcop : Nat.gcd y m = 1) (hle : y ≤ x) :
    Nat.gcd (x - y) m = 1 := by
  have hd : Nat.gcd (x - y) m ∣ y := by
    have h1 : Nat.gcd (x - y) m ∣ (x - y) := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (x - y) m ∣ m := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (x - y) m ∣ x := Nat.dvd_trans h2 hdiv
    rcases h1 with ⟨k1, hk1⟩
    rcases h3 with ⟨k3, hk3⟩
    refine ⟨k3 - k1, ?_⟩
    rw [Nat.mul_sub_left_distrib, ← hk3, ← hk1]
    omega
  have h2 : Nat.gcd (x - y) m ∣ m := Nat.gcd_dvd_right _ _
  have hg : Nat.gcd (x - y) m ∣ Nat.gcd y m := Nat.dvd_gcd hd h2
  rw [hcop] at hg
  exact Nat.eq_one_of_dvd_one hg

/-- Generalized denominator coprimality: for `gcd(a, b) = 1`, `N ≥ 1`, `r ≥ 1`, `b^r < a^N`,
    `D = a^N - b^r` satisfies `gcd(D, a) = 1` and `gcd(D, b) = 1`. -/
theorem ab_denom_coprime {a b N r : Nat} (hcop : Nat.gcd a b = 1)
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hlt : b ^ r < a ^ N) :
    Nat.gcd (a ^ N - b ^ r) a = 1 ∧ Nat.gcd (a ^ N - b ^ r) b = 1 := by
  constructor
  · have hda : a ∣ a ^ N := by
      rw [show N = (N - 1) + 1 by omega, Nat.pow_succ]; exact ⟨a ^ (N - 1), by ac_rfl⟩
    have hcb : Nat.gcd (b ^ r) a = 1 := gcd_pow_left_eq_one (by rwa [Nat.gcd_comm]) r
    exact gcd_sub_right_eq_one hda hcb (Nat.le_of_lt hlt)
  · have hdb : b ∣ b ^ r := by
      rw [show r = (r - 1) + 1 by omega, Nat.pow_succ]; exact ⟨b ^ (r - 1), by ac_rfl⟩
    have hca : Nat.gcd (a ^ N) b = 1 := gcd_pow_left_eq_one hcop N
    have hd : Nat.gcd (a ^ N - b ^ r) b ∣ a ^ N := by
      have h1 := Nat.gcd_dvd_left (a ^ N - b ^ r) b
      have h2 := Nat.dvd_trans (Nat.gcd_dvd_right (a ^ N - b ^ r) b) hdb
      have hadd := Nat.dvd_add h1 h2
      rwa [Nat.sub_add_cancel (Nat.le_of_lt hlt)] at hadd
    have hg := Nat.dvd_gcd hd (Nat.gcd_dvd_right (a ^ N - b ^ r) b)
    rw [hca] at hg
    exact Nat.eq_one_of_dvd_one hg

/-- Signed denominator coprimality: for `gcd(a, b) = 1`, `N ≥ 1`, `r ≥ 1`, `a^N < b^r`,
    `D^- = b^r - a^N` satisfies `gcd(D^-, a) = 1` and `gcd(D^-, b) = 1`. -/
theorem neg_ab_denom_coprime {a b N r : Nat} (hcop : Nat.gcd a b = 1)
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hlt : a ^ N < b ^ r) :
    Nat.gcd (b ^ r - a ^ N) a = 1 ∧ Nat.gcd (b ^ r - a ^ N) b = 1 := by
  have h := ab_denom_coprime (by rwa [Nat.gcd_comm]) hr hN hlt
  exact ⟨h.2, h.1⟩

/-- Generalized wave-sum rotation identity: for any split `w = u ++ v`,
    `a^{|u|} * C_{a,b}(v ++ u) + (a^{|w|} - b^{ones w}) * C_{a,b}(u) = ...`
    Specifically, `a^{|u|} * C_{a,b}(v ++ u) + b^{ones v} * ...`:
    in exact `Int` form, `a^{|u|} C_{a,b}(v ++ u) - b^{ones u} C_{a,b}(u ++ v) = (a^{|u|+|v|} - b^{ones u + ones v}) C_{a,b}(u)`?
    Let's verify:
    LHS = a^{|u|} (b^{ones u} C(v) + a^{|v|} C(u)) - b^{ones u} (b^{ones v} C(u) + a^{|u|} C(v))
        = (a^{|u|+|v|} - b^{ones u + ones v}) C(u). Exact! -/
theorem wordCAb_rot_identity (a b : Nat) (u v : List Bool) :
    ((a ^ u.length * wordCAb a b (v ++ u) : Nat) : Int) -
      ((b ^ ones u * wordCAb a b (u ++ v) : Nat) : Int) =
    (((a ^ (u ++ v).length : Nat) : Int) - ((b ^ ones (u ++ v) : Nat) : Int)) * (wordCAb a b u : Int) := by
  rw [wordCAb_append a b v u, wordCAb_append a b u v, List.length_append, ones_append,
      Nat.pow_add, Nat.pow_add]
  simp only [Int.ofNat_add, Int.ofNat_mul, Int.mul_add, Int.sub_mul]
  have t1 : ((a ^ u.length : Nat) : Int) * (((b ^ ones u : Nat) : Int) * (wordCAb a b v : Int)) =
      ((b ^ ones u : Nat) : Int) * (((a ^ u.length : Nat) : Int) * (wordCAb a b v : Int)) := by ac_rfl
  have t2 : ((a ^ u.length : Nat) : Int) * (((a ^ v.length : Nat) : Int) * (wordCAb a b u : Int)) =
      ((a ^ u.length : Nat) : Int) * ((a ^ v.length : Nat) : Int) * (wordCAb a b u : Int) := by ac_rfl
  have t3 : ((b ^ ones u : Nat) : Int) * (((b ^ ones v : Nat) : Int) * (wordCAb a b u : Int)) =
      ((b ^ ones u : Nat) : Int) * ((b ^ ones v : Nat) : Int) * (wordCAb a b u : Int) := by ac_rfl
  rw [t1, t2, t3]; omega

/-- Generalized fixed-weight injectivity of `wordCAb a b`:
    whenever `gcd(a, b) = 1`, `a ≥ 2`, two words of equal length and weight with equal
    `(a, b)` wave sums are identical. -/
theorem wordCAb_inj_fixed_weight {a b : Nat} (ha : 2 ≤ a) (hcop : Nat.gcd a b = 1) :
    ∀ (u v : List Bool), u.length = v.length → ones u = ones v → wordCAb a b u = wordCAb a b v → u = v := by
  intro u
  induction u with
  | nil =>
    intro v hlen _ _
    cases v with
    | nil => rfl
    | cons _ _ => exact False.elim (Nat.noConfusion hlen)
  | cons x xs ih =>
    intro v hlen hones hC
    cases v with
    | nil => exact False.elim (Nat.noConfusion hlen)
    | cons y ys =>
      have hlen' : xs.length = ys.length := Nat.succ.inj hlen
      cases x <;> cases y
      · have hones' : ones xs = ones ys := by simp [ones] at hones; exact hones
        simp only [wordCAb] at hC
        have hC' : wordCAb a b xs = wordCAb a b ys := Nat.eq_of_mul_eq_mul_left (by omega) hC
        exact congrArg (false :: ·) (ih ys hlen' hones' hC')
      · simp only [wordCAb] at hC
        have hdvd : a ∣ b ^ ones ys := by
          refine ⟨wordCAb a b xs - wordCAb a b ys, ?_⟩
          rw [Nat.mul_sub_left_distrib]; omega
        have hg : Nat.gcd a (b ^ ones ys) = 1 := gcd_pow_right_eq_one hcop (ones ys)
        have hda : a ∣ Nat.gcd a (b ^ ones ys) := Nat.dvd_gcd (Nat.dvd_refl a) hdvd
        rw [hg] at hda
        have := Nat.le_of_dvd (by decide) hda
        omega
      · simp only [wordCAb] at hC
        have hdvd : a ∣ b ^ ones xs := by
          refine ⟨wordCAb a b ys - wordCAb a b xs, ?_⟩
          rw [Nat.mul_sub_left_distrib]; omega
        have hg : Nat.gcd a (b ^ ones xs) = 1 := gcd_pow_right_eq_one hcop (ones xs)
        have hda : a ∣ Nat.gcd a (b ^ ones xs) := Nat.dvd_gcd (Nat.dvd_refl a) hdvd
        rw [hg] at hda
        have := Nat.le_of_dvd (by decide) hda
        omega
      · simp only [ones] at hones
        have hones' : ones xs = ones ys := by omega
        simp only [wordCAb, hones'] at hC
        have hC' : wordCAb a b xs = wordCAb a b ys :=
          Nat.eq_of_mul_eq_mul_left (by omega) (by omega : a * wordCAb a b xs = a * wordCAb a b ys)
        exact congrArg (true :: ·) (ih ys hlen' hones' hC')

/-- Generalized upper bound on `wordCAb` for fixed length and weight (`a < b`):
    `(b - a) * wordCAb a b u ≤ a^{|u| - ones u} * (b^{ones u} - a^{ones u})`,
    hence `wordCAb a b u ≤ a^{|u| - ones u} * b^{ones u}`. -/
theorem wordCAb_le_pow_ab {a b : Nat} (ha : 1 ≤ a) (hab : a < b) :
    ∀ u : List Bool, wordCAb a b u ≤ a ^ (u.length - ones u) * b ^ ones u := by
  have hstrong : ∀ u : List Bool, (b - a) * wordCAb a b u + a ^ u.length ≤ a ^ (u.length - ones u) * b ^ ones u := by
    intro u
    induction u with
    | nil => simp [wordCAb, ones]
    | cons bit rest ih =>
      have ho_le : ones rest ≤ rest.length := ones_le_length rest
      cases bit with
      | false =>
        have hones_f : ones (false :: rest) = ones rest := by simp [ones]
        rw [hones_f]
        simp only [wordCAb, List.length_cons]
        have hsub : rest.length + 1 - ones rest = (rest.length - ones rest) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.pow_succ,
            show (b - a) * (a * wordCAb a b rest) = a * ((b - a) * wordCAb a b rest) by ac_rfl,
            show a ^ rest.length * a = a * a ^ rest.length by ac_rfl,
            show a ^ (rest.length - ones rest) * a * b ^ ones rest =
              a * (a ^ (rest.length - ones rest) * b ^ ones rest) by ac_rfl,
            ← Nat.mul_add]
        exact Nat.mul_le_mul_left a ih
      | true =>
        have hones_t : ones (true :: rest) = ones rest + 1 := by simp [ones]; omega
        rw [hones_t]
        simp only [wordCAb, List.length_cons]
        have hsub : rest.length + 1 - (ones rest + 1) = rest.length - ones rest := by omega
        rw [hsub, Nat.pow_succ b (ones rest), Nat.pow_succ a rest.length,
            Nat.mul_add, show (b - a) * (a * wordCAb a b rest) = a * ((b - a) * wordCAb a b rest) by ac_rfl]
        have h1 : a * ((b - a) * wordCAb a b rest) + a ^ rest.length * a ≤
            a * (a ^ (rest.length - ones rest) * b ^ ones rest) := by
          rw [show a ^ rest.length * a = a * a ^ rest.length by ac_rfl, ← Nat.mul_add]
          exact Nat.mul_le_mul_left a ih
        have h2 : (b - a) * b ^ ones rest ≤ (b - a) * (a ^ (rest.length - ones rest) * b ^ ones rest) := by
          have ha1 : 1 ≤ a ^ (rest.length - ones rest) := Nat.pow_pos ha
          exact Nat.mul_le_mul_left (b - a) (Nat.le_mul_of_pos_left _ ha1)
        have h3 : (b - a) * (a ^ (rest.length - ones rest) * b ^ ones rest) +
            a * (a ^ (rest.length - ones rest) * b ^ ones rest) =
            a ^ (rest.length - ones rest) * (b ^ ones rest * b) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hab)]; ac_rfl
        omega
  intro u
  have hs := hstrong u
  have hba : 1 ≤ b - a := by omega
  have hle : wordCAb a b u ≤ (b - a) * wordCAb a b u := Nat.le_mul_of_pos_left _ hba
  omega

/-! ## Section 6: Strip-Base & `{a, b}`-Free Core Lemmas + Cyclotomic Repulsion -/

theorem stripBase_dvd (m n : Nat) : stripBase m n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold stripBase
    split
    · exact Nat.dvd_refl n
    · split
      · rename_i h1 h2
        have hlt : n / m < n := Nat.div_lt_self (by omega) (by omega)
        have hdiv_n : n / m ∣ n := ⟨m, by rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)).symm⟩
        exact Nat.dvd_trans (ih (n / m) hlt) hdiv_n
      · exact Nat.dvd_refl n

theorem dvd_stripBase_of_dvd {d m n : Nat} (hcop : Nat.gcd d m = 1) (hdvd : d ∣ n) :
    d ∣ stripBase m n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold stripBase
    split
    · exact hdvd
    · split
      · rename_i h1 h2
        have hlt : n / m < n := Nat.div_lt_self (by omega) (by omega)
        have hmul : m * (n / m) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)
        have hdvd' : d ∣ n / m := dvd_of_gcd_one_mul_left hcop (hmul.symm ▸ hdvd)
        exact ih (n / m) hlt hdvd'
      · exact hdvd

theorem coreAb_dvd (a b n : Nat) : coreAb a b n ∣ n :=
  Nat.dvd_trans (stripBase_dvd b (stripBase a n)) (stripBase_dvd a n)

theorem dvd_coreAb_of_dvd {d a b n : Nat} (ha : Nat.gcd d a = 1) (hb : Nat.gcd d b = 1)
    (hdvd : d ∣ n) : d ∣ coreAb a b n :=
  dvd_stripBase_of_dvd hb (dvd_stripBase_of_dvd ha hdvd)

/-- **Generalized Cyclotomic Repulsion (`geomSum_gcd_dvd_q`)**:
    For any `A, B, q`, `gcd(A - B, geomSum A B q) ∣ q` when `B ≤ A`. -/
theorem geomSum_mod_sub {A B : Nat} (hle : B ≤ A) (q : Nat) :
    ∀ d : Nat, d ∣ (A - B) → geomSum A B q % d = (q * B ^ (q - 1)) % d := by
  intro d hd
  have hmod_AB : A % d = B % d := by
    rcases hd with ⟨k, hk⟩
    have hA : A = B + d * k := by omega
    rw [hA, Nat.add_mul_mod_self_left]
  induction q with
  | zero => simp [geomSum]
  | succ q ih =>
    cases q with
    | zero => simp [geomSum]
    | succ q' =>
      change (B ^ (q' + 1) + A * geomSum A B (q' + 1)) % d = (q' + 2) * B ^ (q' + 1) % d
      rw [Nat.add_mod, Nat.mul_mod, hmod_AB, ih, Nat.add_sub_cancel, ← Nat.mul_mod, ← Nat.add_mod]
      have heq : B ^ (q' + 1) + B * ((q' + 1) * B ^ q') = (q' + 2) * B ^ (q' + 1) := by
        rw [Nat.pow_succ]
        have h1 : B * ((q' + 1) * B ^ q') = (q' + 1) * (B ^ q' * B) := by ac_rfl
        have h2 : B ^ q' * B + (q' + 1) * (B ^ q' * B) = (1 + (q' + 1)) * (B ^ q' * B) := by
          rw [Nat.add_mul 1 (q' + 1), Nat.one_mul]
        rw [h1, h2]
        congr 1; omega
      rw [heq]

theorem smooth_ab_cyclotomic_coprime {a b k0 r0 q d : Nat}
    (hcop : Nat.gcd a b = 1) (hk : 1 ≤ k0) (hr : 1 ≤ r0) (hlt : b ^ r0 < a ^ k0)
    (hd1 : d ∣ a ^ k0 - b ^ r0) (hd2 : d ∣ geomSum (a ^ k0) (b ^ r0) q) :
    d ∣ q := by
  have hcop_b : Nat.gcd (a ^ k0 - b ^ r0) b = 1 := (ab_denom_coprime hcop hk hr hlt).2
  have hd_cop_b : Nat.gcd d b = 1 := by
    rcases hd1 with ⟨t, ht⟩
    have h1 : Nat.gcd d b ∣ a ^ k0 - b ^ r0 := Nat.dvd_trans (Nat.gcd_dvd_left d b) ⟨t, ht⟩
    have hg := Nat.dvd_gcd h1 (Nat.gcd_dvd_right d b)
    rw [hcop_b] at hg
    exact Nat.eq_one_of_dvd_one hg
  have hmod := geomSum_mod_sub (Nat.le_of_lt hlt) q d hd1
  rw [Nat.mod_eq_zero_of_dvd hd2] at hmod
  have hdvd_mul : d ∣ q * (b ^ r0) ^ (q - 1) := Nat.dvd_of_mod_eq_zero hmod.symm
  rw [Nat.mul_comm] at hdvd_mul
  exact dvd_of_gcd_one_mul_left (gcd_pow_right_eq_one (gcd_pow_right_eq_one hd_cop_b r0) (q - 1)) hdvd_mul

/-! ## Section 7: Primitive Reduction of Repeated Parity Words -/

/-- If an `(a, b, d)`-cycle has repeated parity word `repeatWord q V` (`q ≥ 1, |V| ≥ 1`),
    then the same starting point `x 0` already closes a cycle of length `|V|` with word `V`. -/
theorem ab_cycle_repeatWord_reduce {a b d q : Nat} {V : List Bool} {x : Nat → Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (_hcop : Nat.gcd a b = 1)
    (hq : 1 ≤ q) (hV : 1 ≤ V.length) (hrV : 1 ≤ ones V)
    (hcyc : IsAbCycle a b d (q * V.length) (repeatWord q V) x) :
    IsAbCycle a b d V.length V x := by
  have hN_eq : (repeatWord q V).length = q * V.length := repeatWord_length q V
  have hlt_q : b ^ ones (repeatWord q V) < a ^ (q * V.length) := by
    have := ab_cycle_growth_bound hcyc ha hb hd (by rw [ones_repeatWord]; exact Nat.mul_pos hq hrV)
    exact this
  rw [ones_repeatWord] at hlt_q
  have hlt_V : b ^ ones V < a ^ V.length := by
    -- If a^|V| ≤ b^(ones V), then (a^|V|)^q ≤ (b^(ones V))^q
    cases Nat.lt_or_ge (b ^ ones V) (a ^ V.length) with
    | inl h => exact h
    | inr hge =>
      have hp := Nat.pow_le_pow_left hge q
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm V.length q, Nat.mul_comm (ones V) q] at hp
      omega
  -- Prove x is |V|-periodic using the exact Böhm–Sontacchi equation at t and t + |V|
  have hperV : ∀ t : Nat, x (t + V.length) = x t := by
    intro t
    have h1 := ab_cycle_equation hcyc t
    have h2 := ab_cycle_equation hcyc (t + V.length)
    have hrot_eq : rotL (t + V.length) (repeatWord q V) = rotL t (repeatWord q V) := by
      rw [rotL_repeatWord, rotL_repeatWord]
      congr 1
      rw [← rotL_mod (t + V.length) V, Nat.add_mod_right, rotL_mod]
    rw [hrot_eq] at h2
    have hD_pos : 0 < a ^ (q * V.length) - b ^ ones (repeatWord q V) := by
      rw [ones_repeatWord]; omega
    exact Nat.eq_of_mul_eq_mul_left hD_pos (h2.trans h1.symm)
  refine ⟨rfl, hV, hperV, hcyc.pos_val, fun t => ?_⟩
  dsimp only
  have hstep := hcyc.step t
  dsimp only at hstep
  have hget : (repeatWord q V)[t % (q * V.length)]'(by
      rw [repeatWord_length]; exact Nat.mod_lt t (Nat.mul_pos hq hV)) =
      V[t % V.length]'(Nat.mod_lt t hV) := by
    rw [repeatWord_getElem]
    congr 1
    exact Nat.mod_mul_left_mod t q V.length
  rw [hget] at hstep
  exact hstep

/-! ## Section 8: Constructive Specs for `bitLen`, `natSqrt`, `natCbrt`, `binCoeff`, `allBoolLists` -/

theorem bitLen_spec (n : Nat) :
    (n = 0 → bitLen n = 0) ∧ (1 ≤ n → 2 ^ (bitLen n - 1) ≤ n ∧ n < 2 ^ bitLen n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ⟨fun _ => by unfold bitLen; rfl, fun h => False.elim (Nat.not_succ_le_zero 0 h)⟩
    | succ m =>
      refine ⟨fun h => Nat.noConfusion h, fun _ => ?_⟩
      unfold bitLen
      cases m with
      | zero =>
        change 2 ^ (1 + bitLen 0 - 1) ≤ 1 ∧ 1 < 2 ^ (1 + bitLen 0)
        unfold bitLen; decide
      | succ m' =>
        have hhalf_pos : 1 ≤ (m' + 2) / 2 := by omega
        have hhalf_lt : (m' + 2) / 2 < m' + 2 := Nat.div_lt_self (by omega) (by decide)
        obtain ⟨hlo, hhi⟩ := (ih ((m' + 2) / 2) hhalf_lt).2 hhalf_pos
        have hbl_pos : 1 ≤ bitLen ((m' + 2) / 2) := by
          cases hb : bitLen ((m' + 2) / 2) with
          | zero => rw [hb] at hhi; exfalso; exact Nat.not_lt_of_ge hhalf_pos hhi
          | succ _ => exact Nat.succ_pos _
        have h1 : 1 + bitLen ((m' + 2) / 2) - 1 = (bitLen ((m' + 2) / 2) - 1) + 1 := by omega
        have h2 : 1 + bitLen ((m' + 2) / 2) = bitLen ((m' + 2) / 2) + 1 := by omega
        rw [h1, h2, Nat.pow_succ, Nat.pow_succ]
        exact ⟨by omega, by omega⟩

theorem bitLen_mono {x y : Nat} (h : x ≤ y) : bitLen x ≤ bitLen y := by
  cases x with
  | zero => simp [bitLen]
  | succ x' =>
    have hy : 1 ≤ y := by omega
    have hx_lo := ((bitLen_spec (x' + 1)).2 (by omega)).1
    have hy_hi := ((bitLen_spec y).2 hy).2
    by_cases hle : bitLen (x' + 1) ≤ bitLen y
    · exact hle
    · have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : bitLen y ≤ bitLen (x' + 1) - 1)
      omega

private theorem natSqrtAux_spec_aux (n : Nat) :
    ∀ d lo hi : Nat, hi - lo = d → lo * lo ≤ n → n < hi * hi → lo < hi →
    let r := natSqrtAux n lo hi
    r * r ≤ n ∧ n < (r + 1) * (r + 1) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hd hlo hhi hlh
    unfold natSqrtAux
    by_cases hgap : lo + 1 < hi
    · rw [dif_pos hgap]
      let mid := (lo + hi) / 2
      have hlt1 : lo < mid := by dsimp [mid]; omega
      have hlt2 : mid < hi := by dsimp [mid]; omega
      by_cases hmid : mid * mid ≤ n
      · change (if mid * mid ≤ n then natSqrtAux n mid hi else natSqrtAux n lo mid) * _ ≤ _ ∧ _
        rw [if_pos hmid]
        exact ih (hi - mid) (by omega) mid hi rfl hmid hhi hlt2
      · change (if mid * mid ≤ n then natSqrtAux n mid hi else natSqrtAux n lo mid) * _ ≤ _ ∧ _
        rw [if_neg hmid]
        exact ih (mid - lo) (by omega) lo mid rfl hlo (by omega) hlt1
    · rw [dif_neg hgap]
      have heq : hi = lo + 1 := by omega
      rw [heq] at hhi
      exact ⟨hlo, hhi⟩

private theorem natSqrtAux_spec (n lo hi : Nat) (hlo : lo * lo ≤ n) (hhi : n < hi * hi) (hlh : lo < hi) :
    let r := natSqrtAux n lo hi
    r * r ≤ n ∧ n < (r + 1) * (r + 1) :=
  natSqrtAux_spec_aux n (hi - lo) lo hi rfl hlo hhi hlh

theorem natSqrt_spec (n : Nat) : (natSqrt n) ^ 2 ≤ n ∧ n < (natSqrt n + 1) ^ 2 := by
  unfold natSqrt
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn]
    have h1 : n < (n + 1) * (n + 1) := by
      have : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hs := natSqrtAux_spec n 0 (n + 1) (by omega) h1 (by omega)
    simpa [Nat.pow_two] using hs

theorem le_natSqrt_iff {a n : Nat} : a ≤ natSqrt n ↔ a ^ 2 ≤ n := by
  obtain ⟨hlo, hhi⟩ := natSqrt_spec n
  constructor
  · intro h
    exact Nat.le_trans (Nat.pow_le_pow_left h 2) hlo
  · intro h
    by_cases hle : a ≤ natSqrt n
    · exact hle
    · have hp := Nat.pow_le_pow_left (by omega : natSqrt n + 1 ≤ a) 2
      omega

theorem natSqrt_mono {x y : Nat} (h : x ≤ y) : natSqrt x ≤ natSqrt y :=
  le_natSqrt_iff.mpr (Nat.le_trans (natSqrt_spec x).1 h)

private theorem natCbrtAux_spec_aux (n : Nat) :
    ∀ d lo hi : Nat, hi - lo = d → lo * lo * lo ≤ n → n < hi * hi * hi → lo < hi →
    let r := natCbrtAux n lo hi
    r * r * r ≤ n ∧ n < (r + 1) * (r + 1) * (r + 1) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hd hlo hhi hlh
    unfold natCbrtAux
    by_cases hgap : lo + 1 < hi
    · rw [dif_pos hgap]
      let mid := (lo + hi) / 2
      have hlt1 : lo < mid := by dsimp [mid]; omega
      have hlt2 : mid < hi := by dsimp [mid]; omega
      by_cases hmid : mid * mid * mid ≤ n
      · change (if mid * mid * mid ≤ n then natCbrtAux n mid hi else natCbrtAux n lo mid) * _ * _ ≤ _ ∧ _
        rw [if_pos hmid]
        exact ih (hi - mid) (by omega) mid hi rfl hmid hhi hlt2
      · change (if mid * mid * mid ≤ n then natCbrtAux n mid hi else natCbrtAux n lo mid) * _ * _ ≤ _ ∧ _
        rw [if_neg hmid]
        exact ih (mid - lo) (by omega) lo mid rfl hlo (by omega) hlt1
    · rw [dif_neg hgap]
      have heq : hi = lo + 1 := by omega
      rw [heq] at hhi
      exact ⟨hlo, hhi⟩

private theorem natCbrtAux_spec (n lo hi : Nat) (hlo : lo * lo * lo ≤ n) (hhi : n < hi * hi * hi) (hlh : lo < hi) :
    let r := natCbrtAux n lo hi
    r * r * r ≤ n ∧ n < (r + 1) * (r + 1) * (r + 1) :=
  natCbrtAux_spec_aux n (hi - lo) lo hi rfl hlo hhi hlh

theorem natCbrt_spec (n : Nat) : (natCbrt n) ^ 3 ≤ n ∧ n < (natCbrt n + 1) ^ 3 := by
  unfold natCbrt
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn]
    have h1 : n < (n + 1) * (n + 1) * (n + 1) := by
      have ha : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have hb : (n + 1) * (n + 1) ≤ (n + 1) * (n + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hs := natCbrtAux_spec n 0 (n + 1) (by omega) h1 (by omega)
    have hpow3 : ∀ x : Nat, x ^ 3 = x * x * x := fun x => by
      rw [Nat.pow_succ, Nat.pow_two]
    simpa [hpow3] using hs

theorem le_natCbrt_iff {a n : Nat} : a ≤ natCbrt n ↔ a ^ 3 ≤ n := by
  obtain ⟨hlo, hhi⟩ := natCbrt_spec n
  constructor
  · intro h
    exact Nat.le_trans (Nat.pow_le_pow_left h 3) hlo
  · intro h
    by_cases hle : a ≤ natCbrt n
    · exact hle
    · have hp := Nat.pow_le_pow_left (by omega : natCbrt n + 1 ≤ a) 3
      omega

theorem natCbrt_mono {x y : Nat} (h : x ≤ y) : natCbrt x ≤ natCbrt y :=
  le_natCbrt_iff.mpr (Nat.le_trans (natCbrt_spec x).1 h)

theorem allBoolLists_length (N : Nat) : (allBoolLists N).length = 2 ^ N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp [allBoolLists, ih, Nat.pow_succ, Nat.mul_two]

theorem allBoolLists_mem_iff (N : Nat) (w : List Bool) :
    w ∈ allBoolLists N ↔ w.length = N := by
  induction N generalizing w with
  | zero =>
    simp only [allBoolLists, List.mem_singleton]
    constructor
    · intro h; subst h; rfl
    · intro h; exact List.length_eq_zero.mp h
  | succ N ih =>
    simp only [allBoolLists, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
    · intro hlen
      cases w with
      | nil => exact False.elim (Nat.noConfusion hlen)
      | cons b bs =>
        have hblen : bs.length = N := Nat.succ.inj hlen
        cases b
        · exact Or.inl ⟨bs, (ih bs).mpr hblen, rfl⟩
        · exact Or.inr ⟨bs, (ih bs).mpr hblen, rfl⟩

private theorem nodup_append_of_disj {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ a ∈ l1, a ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons x xs ih =>
    simp only [List.cons_append, List.nodup_cons] at h1 ⊢
    refine ⟨fun hx => ?_, ih h1.2 (fun a ha => hdisj a (List.mem_cons_of_mem x ha))⟩
    rcases List.mem_append.mp hx with hxs | hl2
    · exact h1.1 hxs
    · exact hdisj x (List.mem_cons_self x xs) hl2

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    simp only [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih h.2⟩
    rcases List.mem_map.mp hmem with ⟨y, hy, hxy⟩
    exact h.1 ((hinj y x hxy) ▸ hy)

theorem allBoolLists_nodup (N : Nat) : (allBoolLists N).Nodup := by
  induction N with
  | zero => simp [allBoolLists]
  | succ N ih =>
    simp only [allBoolLists]
    apply nodup_append_of_disj
    · exact nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) ih
    · exact nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) ih
    · intro a ha hb
      rcases List.mem_map.mp ha with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨v, _, heq⟩
      exact Bool.noConfusion (List.cons.inj heq).1

theorem fixedWeightWords_mem_iff (N r : Nat) (w : List Bool) :
    w ∈ fixedWeightWords N r ↔ w.length = N ∧ ones w = r := by
  simp [fixedWeightWords, allBoolLists_mem_iff]

theorem fixedWeightWords_nodup (N r : Nat) : (fixedWeightWords N r).Nodup :=
  (allBoolLists_nodup N).filter _

theorem fixedWeightWords_length (N r : Nat) : (fixedWeightWords N r).length = binCoeff N r := by
  have hfilt_nil : ∀ (l : List (List Bool)) (p : List Bool → Bool),
      (∀ w, p w = false) → l.filter p = [] := by
    intro l p hp
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.filter_cons, hp x]; exact ih
  induction N generalizing r with
  | zero =>
    cases r with
    | zero => decide
    | succ r =>
      simp only [fixedWeightWords, allBoolLists, List.filter_cons, List.filter_nil, ones, binCoeff]
      have hne : ¬ (0 = r + 1) := Nat.zero_ne_add_one r
      rw [decide_eq_false hne]; rfl
  | succ N ih =>
    cases r with
    | zero =>
      simp only [fixedWeightWords, allBoolLists, List.filter_append, List.length_append,
        List.filter_map, List.length_map, binCoeff]
      have h0 : (allBoolLists N).filter ((fun w => decide (ones w = 0)) ∘ (false :: ·)) =
          fixedWeightWords N 0 := by
        unfold fixedWeightWords; congr 1; funext w
        simp only [Function.comp_def, ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have h1 : (allBoolLists N).filter ((fun w => decide (ones w = 0)) ∘ (true :: ·)) = [] := by
        apply hfilt_nil; intro w
        simp only [Function.comp_def, ones, ↓reduceIte]
        exact decide_eq_false (by rw [Nat.add_comm 1]; exact Nat.succ_ne_zero _)
      rw [h0, h1, ih 0, List.length_nil, Nat.add_zero]
      cases N <;> rfl
    | succ r =>
      simp only [fixedWeightWords, allBoolLists, List.filter_append, List.length_append,
        List.filter_map, List.length_map, binCoeff]
      have h0 : (allBoolLists N).filter ((fun w => decide (ones w = r + 1)) ∘ (false :: ·)) =
          fixedWeightWords N (r + 1) := by
        unfold fixedWeightWords; congr 1; funext w
        simp only [Function.comp_def, ones, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have h1 : (allBoolLists N).filter ((fun w => decide (ones w = r + 1)) ∘ (true :: ·)) =
          fixedWeightWords N r := by
        unfold fixedWeightWords; congr 1; funext w
        simp only [Function.comp_def, ones, ↓reduceIte]
        rw [Nat.add_comm 1 (ones w)]
        match Nat.decEq (ones w) r with
        | isTrue heq => rw [heq, decide_eq_true rfl, decide_eq_true rfl]
        | isFalse hne =>
          rw [decide_eq_false (fun h => hne (Nat.succ.inj h)), decide_eq_false hne]
      rw [h0, h1, ih (r + 1), ih r, Nat.add_comm]

theorem nat_div_mono {x y d : Nat} (h : x ≤ y) : x / d ≤ y / d := by
  by_cases hd : d = 0
  · subst hd; simp
  · exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_trans (Nat.div_mul_le_self x d) h)

theorem dStar_length (N r : Nat) : (dStar N r).length = N := by
  simp [dStar]

theorem dStar_ones (N r : Nat) (hN : 1 ≤ N) (hr : r ≤ N) : ones (dStar N r) = r := by
  unfold dStar
  suffices h : ∀ k ≤ N, ones ((List.range k).map (fun j => decide ((j * r + N - 1) / N < ((j + 1) * r + N - 1) / N))) =
      (k * r + N - 1) / N by
    have hN' := h N (Nat.le_refl N)
    rw [hN']
    have hmul : N * r + N - 1 = N * r + (N - 1) := by omega
    rw [hmul, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt (by omega : N - 1 < N), Nat.add_zero]
  intro k hk
  induction k with
  | zero =>
    simp [ones]
    exact (Nat.div_eq_of_lt (by omega : N - 1 < N)).symm
  | succ k ih =>
    rw [List.range_succ, List.map_append, ones_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, ones, Nat.add_zero]
    have hmono : (k * r + N - 1) / N ≤ ((k + 1) * r + N - 1) / N :=
      nat_div_mono (by rw [Nat.succ_mul]; omega)
    have hstep : ((k + 1) * r + N - 1) / N ≤ (k * r + N - 1) / N + 1 := by
      have hle : (k + 1) * r + N - 1 ≤ (k * r + N - 1) + N := by rw [Nat.succ_mul]; omega
      calc ((k + 1) * r + N - 1) / N
          ≤ (k * r + N - 1 + N) / N := nat_div_mono hle
        _ = (k * r + N - 1) / N + 1 := Nat.add_div_right _ (by omega)
    by_cases hlt : (k * r + N - 1) / N < ((k + 1) * r + N - 1) / N
    · simp only [hlt, decide_True, ↓reduceIte]; omega
    · simp only [hlt, decide_False, Bool.false_eq_true, ↓reduceIte]; omega

end PxqCycles
