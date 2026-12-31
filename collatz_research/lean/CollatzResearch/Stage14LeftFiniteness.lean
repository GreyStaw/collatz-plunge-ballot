import CollatzResearch.SRSCore
import CollatzResearch.MatrixInterpretation
import CollatzResearch.CollatzSRS
import CollatzResearch.Stage13Certificates

/-!
# Stage 14 Track D: Left-Finiteness, Left-Infinite Derivations, and `lmark`-Necessity

Pure-`Init` Lean `v4.14.0` formalization of Track D (R4):
1. Left-infinite configurations `LeftInfConfig Sym` (`left : Nat → Sym`, `right : List Sym`),
   periodic left-infinite words `PeriodicLeftInf Sym`, rewriting `LeftInfStep`,
   infinite derivations `LeftInfHasInfiniteSeq`, `LeftInfInfinitelyManyDT` (infinitely many
   steps using rules containing `.rmark`), and `LeftInfSN`.
2. Explicit infinite-derivation witnesses avoiding `B_rules` (`.` `lmark`-rules):
   - `-1` (`(.t)^∞ >`, `block := [.t], tail := [.rmark]`) in `T_rules \ B_rules` and
     `TOdd8_no1_rules \ B_rules`.
   - `1/5` (`(f f t t)^∞ f t >`, `block := [.f, .f, .t, .t], tail := [.f, .t, .rmark]`) in
     `TOdd8_no1_7_rules \ B_rules` and `T_rules \ B_rules`.
3. Non-vacuous `lmark`-necessity theorems (`lmark_necessity_of_left_inf`,
   `lmark_necessity_of_left_inf_matrix`, and `no_additive_1d_bweak_cert_TOdd8_no1_7`):
   - `A_rules` alone has no `.rmark` rules (`¬ LeftInfInfinitelyManyDT A_rules`), avoiding
     `A_rules` vacuity by requiring `LeftInfInfinitelyManyDT (srsDiff R B_rules)`.
   - Any system `R` with `LeftInfInfinitelyManyDT (srsDiff R B_rules)` is not `LeftInfSN`,
     so no termination criterion sound on `LeftInfConfig` certifies `R`.
   - On finite prefixes `[.lmark] ++ block^N ++ tail`, any `B_rules`-weak and
     shift-invariant `NatRuleCert` cannot certify `R`.
-/

namespace CollatzResearch

/-! ## 1. Auxiliary SRS Definitions & List Helpers -/

/-- Set difference `R \ B` of rule lists. -/
def srsDiff {Sym : Type} [DecidableEq Sym] (R B : SRS Sym) : SRS Sym :=
  R.filter (fun r => !decide (r ∈ B))

theorem srsDiff_sub {Sym : Type} [DecidableEq Sym] (R B : SRS Sym) :
    ∀ r ∈ srsDiff R B, r ∈ R := by
  intro r hr
  simp only [srsDiff, List.mem_filter] at hr
  exact hr.1

theorem mem_srsDiff {Sym : Type} [DecidableEq Sym] {R B : SRS Sym} {r : Rule Sym} :
    r ∈ srsDiff R B ↔ r ∈ R ∧ r ∉ B := by
  simp [srsDiff, Bool.and_eq_true, decide_eq_true_eq]

/-- `TOdd8_no1` (`TOdd8_rules` without the `1 mod 8` rule `f f t > → 0 t f >`). -/
def TOdd8_no1_rules : SRS Sym :=
  TOdd8_rules.filter (fun r =>
    !decide (r = { lhs := [.f, .f, .t, .rmark], rhs := [.d0, .t, .f, .rmark] }))

/-- Predicate testing whether a rule mentions the right delimiter `.rmark` (`DT` rule). -/
def hasRmark (r : Rule Sym) : Bool :=
  decide (.rmark ∈ r.lhs) || decide (.rmark ∈ r.rhs)

/-- All rules of `R` that mention `.rmark`. -/
def dtPart (R : SRS Sym) : SRS Sym :=
  R.filter hasRmark

theorem dtPart_sub (R : SRS Sym) : ∀ r ∈ dtPart R, r ∈ R := by
  intro r hr
  simp only [dtPart, List.mem_filter] at hr
  exact hr.1

/-- Repeat a list `block` `n` times: `block^n`. -/
def repeatBlock {Sym : Type} (block : List Sym) : Nat → List Sym
  | 0 => []
  | n + 1 => block ++ repeatBlock block n

theorem repeatBlock_succ_right {Sym : Type} (block : List Sym) (n : Nat) :
    repeatBlock block (n + 1) = repeatBlock block n ++ block := by
  induction n with
  | zero => simp [repeatBlock]
  | succ k ih =>
    change block ++ repeatBlock block (k + 1) = (block ++ repeatBlock block k) ++ block
    rw [ih, List.append_assoc]

/-! ## 2. Left-Infinite Configurations and Rewriting Semantics -/

/-- A left-infinite configuration over `Sym`:
    `left i` is the symbol at offset `i` leftward from the boundary with `right`,
    so the represented word is `... (left 2) (left 1) (left 0) ++ right`. -/
structure LeftInfConfig (Sym : Type) where
  left : Nat → Sym
  right : List Sym

/-- Specification of a periodic left-infinite word `block^∞ ++ tail`. -/
structure PeriodicLeftInf (Sym : Type) where
  block : List Sym
  tail : List Sym
  deriving DecidableEq, Repr

/-- Shift a left-infinite stream `k` positions leftward. -/
def shiftLeft {Sym : Type} (left : Nat → Sym) (k : Nat) : Nat → Sym :=
  fun i => left (i + k)

theorem shiftLeft_zero {Sym : Type} (left : Nat → Sym) :
    shiftLeft left 0 = left := by
  funext i
  simp [shiftLeft]

theorem shiftLeft_add {Sym : Type} (left : Nat → Sym) (a b : Nat) :
    shiftLeft (shiftLeft left a) b = shiftLeft left (a + b) := by
  funext i
  simp only [shiftLeft]
  congr 1
  omega

/-- Finite prefix of length `k` unfolded from `left` immediately left of `right`. -/
def unfoldPrefix {Sym : Type} (left : Nat → Sym) : Nat → List Sym
  | 0 => []
  | k + 1 => unfoldPrefix (shiftLeft left 1) k ++ [left 0]

theorem unfoldPrefix_add {Sym : Type} (left : Nat → Sym) (m k : Nat) :
    unfoldPrefix left (m + k) =
      unfoldPrefix (shiftLeft left k) m ++ unfoldPrefix left k := by
  induction k generalizing left m with
  | zero =>
    simp [unfoldPrefix, shiftLeft_zero]
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1]
    simp only [unfoldPrefix]
    have hsh : shiftLeft (shiftLeft left 1) k = shiftLeft left (k + 1) := by
      funext i; simp only [shiftLeft, Nat.add_assoc]
    rw [ih (shiftLeft left 1) m, hsh, List.append_assoc]

/-- Periodic stream `(block)^∞` indexed leftward (`left 0` = last symbol of `block`). -/
def periodicLeft {Sym : Type} (block : List Sym) (fallback : Sym) : Nat → Sym :=
  fun i =>
    if h : block.length = 0 then fallback
    else
      block.reverse[i % block.length]'(by
        rw [List.length_reverse]
        exact Nat.mod_lt i (Nat.pos_of_ne_zero h))

/-- Convert `PeriodicLeftInf` into a `LeftInfConfig` using `fallback` if `block = []`. -/
def PeriodicLeftInf.toConfigWith {Sym : Type} (p : PeriodicLeftInf Sym) (fallback : Sym) :
    LeftInfConfig Sym :=
  ⟨periodicLeft p.block fallback, p.tail⟩

/-- Default `Sym` inhabitant for convenience. -/
instance : Inhabited Sym where
  default := .f

/-- Convert `PeriodicLeftInf Sym` into `LeftInfConfig Sym`. -/
def PeriodicLeftInf.toConfig (p : PeriodicLeftInf Sym) : LeftInfConfig Sym :=
  p.toConfigWith .f

theorem shiftLeft_periodicLeft {Sym : Type} (block : List Sym) (fb : Sym) :
    shiftLeft (periodicLeft block fb) block.length = periodicLeft block fb := by
  funext i
  simp only [shiftLeft, periodicLeft]
  split
  · rfl
  · rename_i hne
    have hpos : 0 < block.length := Nat.pos_of_ne_zero hne
    have hmod : (i + block.length) % block.length = i % block.length := by
      simp [Nat.add_mod_right]
    simp [hmod]

private theorem unfoldPrefix_eq_of_rev_aux {Sym : Type} (rev l : List Sym)
    (hr : l.reverse = rev) (left : Nat → Sym)
    (h : ∀ i (hi : i < l.length),
      left i = l.reverse[i]'(by rw [List.length_reverse]; exact hi)) :
    unfoldPrefix left l.length = l := by
  induction rev generalizing l left with
  | nil =>
    have hl : l = [] := List.reverse_eq_nil_iff.mp hr
    subst hl
    simp [unfoldPrefix]
  | cons a rest ih =>
    have hl : l = rest.reverse ++ [a] := by
      have := congrArg List.reverse hr
      simpa using this
    have hlen : l.length = rest.length + 1 := by
      rw [hl, List.length_append, List.length_reverse]
      rfl
    have hrest_rev : rest.reverse.reverse = rest := List.reverse_reverse rest
    have ha : left 0 = a := by
      have h0 := h 0 (by rw [hlen]; omega)
      have hrev0 : l.reverse[0]'(by rw [List.length_reverse, hlen]; omega) = a := by
        simp [hr]
      simpa [hrev0] using h0
    have hrest : ∀ i (hi : i < rest.reverse.length),
        shiftLeft left 1 i =
          rest.reverse.reverse[i]'(by rw [List.length_reverse]; exact hi) := by
      intro i hi
      have hi' : i + 1 < l.length := by
        rw [hlen]
        rw [List.length_reverse] at hi
        omega
      have h1 := h (i + 1) hi'
      simp only [shiftLeft]
      have hrev1 : l.reverse[i + 1]'(by rw [List.length_reverse]; exact hi') =
          rest[i]'(by rw [List.length_reverse] at hi; exact hi) := by
        simp [hr]
      simpa [hrest_rev, hrev1] using h1
    rw [hlen]
    simp only [unfoldPrefix]
    have ih_res := ih rest.reverse hrest_rev (shiftLeft left 1) hrest
    rw [List.length_reverse] at ih_res
    rw [ih_res, ha]
    exact hl.symm

private theorem unfoldPrefix_eq_of_rev {Sym : Type} (l : List Sym) (left : Nat → Sym)
    (h : ∀ i (hi : i < l.length),
      left i = l.reverse[i]'(by rw [List.length_reverse]; exact hi)) :
    unfoldPrefix left l.length = l :=
  unfoldPrefix_eq_of_rev_aux l.reverse l rfl left h

theorem unfoldPrefix_periodicLeft_block {Sym : Type} (block : List Sym) (fb : Sym)
    (hne : block ≠ []) :
    unfoldPrefix (periodicLeft block fb) block.length = block := by
  apply unfoldPrefix_eq_of_rev
  intro i hi
  have hlen0 : block.length ≠ 0 := Nat.ne_of_gt (List.length_pos.mpr hne)
  simp only [periodicLeft, hlen0, ↓reduceDIte]
  have hmod : i % block.length = i := Nat.mod_eq_of_lt hi
  simp [hmod]

theorem unfoldPrefix_periodicLeft_mul {Sym : Type} (block : List Sym) (fb : Sym)
    (hne : block ≠ []) (n : Nat) :
    unfoldPrefix (periodicLeft block fb) (n * block.length) = repeatBlock block n := by
  induction n with
  | zero => simp [unfoldPrefix, repeatBlock]
  | succ k ih =>
    have hmul : (k + 1) * block.length = k * block.length + block.length := by
      rw [Nat.succ_mul]
    rw [hmul, unfoldPrefix_add, shiftLeft_periodicLeft, ih,
      unfoldPrefix_periodicLeft_block block fb hne, repeatBlock_succ_right]

/-- Single rewrite step on left-infinite configurations, unfolding `k` symbols
    from `left` into `right` and applying `r ∈ R`. -/
inductive LeftInfStep {Sym : Type} (R : SRS Sym) :
    LeftInfConfig Sym → LeftInfConfig Sym → Prop where
  | mk (k : Nat) (left : Nat → Sym) (right : List Sym) (p q : List Sym) (r : Rule Sym)
      (hr : r ∈ R)
      (hmatch : unfoldPrefix left k ++ right = p ++ r.lhs ++ q) :
      LeftInfStep R ⟨left, right⟩ ⟨shiftLeft left k, p ++ r.rhs ++ q⟩

theorem LeftInfStep.mono {Sym : Type} {R1 R2 : SRS Sym}
    (hsub : ∀ r ∈ R1, r ∈ R2) {c1 c2 : LeftInfConfig Sym}
    (h : LeftInfStep R1 c1 c2) : LeftInfStep R2 c1 c2 := by
  cases h with
  | mk k left right p q r hr hmatch =>
    exact LeftInfStep.mk k left right p q r (hsub r hr) hmatch

theorem LeftInfStep.of_step {Sym : Type} {R : SRS Sym} (left : Nat → Sym)
    {s t : List Sym} (h : Step R s t) :
    LeftInfStep R ⟨left, s⟩ ⟨left, t⟩ := by
  cases h with
  | mk p q r hr =>
    have hstep := LeftInfStep.mk 0 left (p ++ r.lhs ++ q) p q r hr (by simp [unfoldPrefix])
    simpa [shiftLeft_zero] using hstep

/-- Infinite derivation sequence on `LeftInfConfig` starting at `c0`. -/
def LeftInfHasInfiniteSeq {Sym : Type} (R : SRS Sym) (c0 : LeftInfConfig Sym) : Prop :=
  HasInfiniteSeq (LeftInfStep R) c0

/-- Strong normalization on left-infinite configurations. -/
def LeftInfSN {Sym : Type} (R : SRS Sym) : Prop :=
  ∀ c0 : LeftInfConfig Sym, ¬ LeftInfHasInfiniteSeq R c0

/-- Infinite derivation in `R` starting at `c0` with infinitely many `.rmark` (`DT`) steps. -/
def LeftInfInfinitelyManyDTAt (R : SRS Sym) (c0 : LeftInfConfig Sym) : Prop :=
  ∃ f : Nat → LeftInfConfig Sym, f 0 = c0 ∧
    (∀ i : Nat, LeftInfStep R (f i) (f (i + 1))) ∧
    (∀ m : Nat, ∃ i : Nat, m ≤ i ∧ LeftInfStep (dtPart R) (f i) (f (i + 1)))

/-- Existence of an infinite `R`-derivation with infinitely many `.rmark` (`DT`) steps. -/
def LeftInfInfinitelyManyDT (R : SRS Sym) : Prop :=
  ∃ c0 : LeftInfConfig Sym, LeftInfInfinitelyManyDTAt R c0

theorem LeftInfInfinitelyManyDTAt.to_hasInfiniteSeq {R : SRS Sym} {c0 : LeftInfConfig Sym}
    (h : LeftInfInfinitelyManyDTAt R c0) : LeftInfHasInfiniteSeq R c0 := by
  rcases h with ⟨f, hf0, hstep, _⟩
  exact ⟨f, hf0, hstep⟩

theorem LeftInfInfinitelyManyDT.not_leftInfSN {R : SRS Sym}
    (h : LeftInfInfinitelyManyDT R) : ¬ LeftInfSN R := by
  intro hsn
  rcases h with ⟨c0, hc0⟩
  exact hsn c0 hc0.to_hasInfiniteSeq

theorem LeftInfInfinitelyManyDTAt.mono {R1 R2 : SRS Sym}
    (hsub : ∀ r ∈ R1, r ∈ R2) {c0 : LeftInfConfig Sym}
    (h : LeftInfInfinitelyManyDTAt R1 c0) : LeftInfInfinitelyManyDTAt R2 c0 := by
  rcases h with ⟨f, hf0, hstep, hdt⟩
  refine ⟨f, hf0, (fun i => (hstep i).mono hsub), ?_⟩
  intro m
  obtain ⟨i, hmi, hi⟩ := hdt m
  refine ⟨i, hmi, hi.mono ?_⟩
  intro r hr
  simp only [dtPart, List.mem_filter] at hr ⊢
  exact ⟨hsub r hr.1, hr.2⟩

theorem LeftInfInfinitelyManyDT.mono {R1 R2 : SRS Sym}
    (hsub : ∀ r ∈ R1, r ∈ R2) (h : LeftInfInfinitelyManyDT R1) :
    LeftInfInfinitelyManyDT R2 := by
  rcases h with ⟨c0, hc0⟩
  exact ⟨c0, hc0.mono hsub⟩

/-! ## 3. Segment-Stitching Infrastructure for Infinite Derivations -/

/-- Finite non-empty or empty chain of `LeftInfStep R` steps tracking whether at least
    one step uses `dtR`. -/
inductive LeftInfReach0 (R dtR : SRS Sym) :
    Bool → LeftInfConfig Sym → LeftInfConfig Sym → Prop where
  | refl (c : LeftInfConfig Sym) : LeftInfReach0 R dtR false c c
  | step {c1 c2 : LeftInfConfig Sym} (h : LeftInfStep R c1 c2) :
      LeftInfReach0 R dtR false c1 c2
  | step_dt {c1 c2 : LeftInfConfig Sym} (h : LeftInfStep R c1 c2) (hdt : LeftInfStep dtR c1 c2) :
      LeftInfReach0 R dtR true c1 c2
  | trans {b1 b2 : Bool} {c1 c2 c3 : LeftInfConfig Sym}
      (h1 : LeftInfReach0 R dtR b1 c1 c2) (h2 : LeftInfReach0 R dtR b2 c2 c3) :
      LeftInfReach0 R dtR (b1 || b2) c1 c3

/-- Finite sequence of `Step R` steps tracking whether at least one step uses `dtR`. -/
inductive StepsPlusWithDT (R dtR : SRS Sym) :
    Bool → List Sym → List Sym → Prop where
  | single {s t : List Sym} (h : Step R s t) : StepsPlusWithDT R dtR false s t
  | single_dt {s t : List Sym} (h : Step R s t) (hdt : Step dtR s t) :
      StepsPlusWithDT R dtR true s t
  | tail {b : Bool} {s t u : List Sym}
      (h1 : StepsPlusWithDT R dtR b s t) (h2 : Step R t u) :
      StepsPlusWithDT R dtR b s u
  | tail_dt {b : Bool} {s t u : List Sym}
      (h1 : StepsPlusWithDT R dtR b s t) (h2 : Step R t u) (hdt : Step dtR t u) :
      StepsPlusWithDT R dtR true s u

theorem StepsPlusWithDT.context {R dtR : SRS Sym} (p q : List Sym) {b : Bool} {s t : List Sym}
    (h : StepsPlusWithDT R dtR b s t) :
    StepsPlusWithDT R dtR b (p ++ s ++ q) (p ++ t ++ q) := by
  induction h with
  | single hs => exact StepsPlusWithDT.single (hs.context p q)
  | single_dt hs hdt => exact StepsPlusWithDT.single_dt (hs.context p q) (hdt.context p q)
  | tail _ hstep ih => exact StepsPlusWithDT.tail ih (hstep.context p q)
  | tail_dt _ hstep hdt ih => exact StepsPlusWithDT.tail_dt ih (hstep.context p q) (hdt.context p q)

theorem StepsPlusWithDT.append_left {R dtR : SRS Sym} (p : List Sym) {b : Bool} {s t : List Sym}
    (h : StepsPlusWithDT R dtR b s t) : StepsPlusWithDT R dtR b (p ++ s) (p ++ t) := by
  simpa using h.context p []

theorem StepsPlusWithDT.append_right {R dtR : SRS Sym} (q : List Sym) {b : Bool} {s t : List Sym}
    (h : StepsPlusWithDT R dtR b s t) : StepsPlusWithDT R dtR b (s ++ q) (t ++ q) := by
  simpa using h.context [] q

theorem StepsPlusWithDT.trans_steps {R dtR : SRS Sym} {b : Bool} {s t u : List Sym}
    (h1 : StepsPlusWithDT R dtR b s t) (h2 : Steps R t u) :
    StepsPlusWithDT R dtR b s u := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact StepsPlusWithDT.tail ih hstep

theorem StepsPlusWithDT.head_step {R dtR : SRS Sym} {b : Bool} {s t u : List Sym}
    (h1 : Step R s t) (h2 : StepsPlusWithDT R dtR b t u) :
    StepsPlusWithDT R dtR b s u := by
  induction h2 generalizing s with
  | single hstep => exact StepsPlusWithDT.tail (StepsPlusWithDT.single h1) hstep
  | single_dt hstep hdt => exact StepsPlusWithDT.tail_dt (StepsPlusWithDT.single h1) hstep hdt
  | tail _ hstep ih => exact StepsPlusWithDT.tail (ih h1) hstep
  | tail_dt _ hstep hdt ih => exact StepsPlusWithDT.tail_dt (ih h1) hstep hdt

theorem StepsPlusWithDT.head_steps {R dtR : SRS Sym} {b : Bool} {s t u : List Sym}
    (h1 : Steps R s t) (h2 : StepsPlusWithDT R dtR b t u) :
    StepsPlusWithDT R dtR b s u := by
  induction h1 generalizing u with
  | refl => exact h2
  | tail _ hstep ih => exact ih (h2.head_step hstep)

theorem leftInfReach0_of_steps {R dtR : SRS Sym} (left : Nat → Sym) {s t : List Sym}
    (h : Steps R s t) : LeftInfReach0 R dtR false ⟨left, s⟩ ⟨left, t⟩ := by
  induction h with
  | refl => exact LeftInfReach0.refl _
  | tail _ hstep ih =>
    simpa using LeftInfReach0.trans ih (LeftInfReach0.step (LeftInfStep.of_step left hstep))

private theorem leftInfReach0_of_stepsPlusWithDT_aux {R dtR : SRS Sym} {b : Bool}
    {k : Nat} {left : Nat → Sym} {s u t : List Sym}
    (h : StepsPlusWithDT R dtR b u t) (hu : u = unfoldPrefix left k ++ s) :
    LeftInfReach0 R dtR b ⟨left, s⟩ ⟨shiftLeft left k, t⟩ := by
  induction h with
  | single hstep =>
    rcases step_iff.mp hstep with ⟨p, q, r, hr, hmatch, rfl⟩
    rw [hu] at hmatch
    exact LeftInfReach0.step (LeftInfStep.mk k left s p q r hr hmatch)
  | single_dt hstep hdt =>
    rcases step_iff.mp hstep with ⟨p, q, r, hr, hmatch, rfl⟩
    rcases step_iff.mp hdt with ⟨p', q', r', hr', hmatch', heq⟩
    rw [hu] at hmatch hmatch'
    have hstep1 := LeftInfStep.mk k left s p q r hr hmatch
    have hstep2 := LeftInfStep.mk k left s p' q' r' hr' hmatch'
    rw [← heq] at hstep2
    exact LeftInfReach0.step_dt hstep1 hstep2
  | tail _ hstep ih =>
    simpa using LeftInfReach0.trans (ih hu)
      (LeftInfReach0.step (LeftInfStep.of_step (shiftLeft left k) hstep))
  | tail_dt _ hstep hdt ih =>
    simpa using LeftInfReach0.trans (ih hu)
      (LeftInfReach0.step_dt (LeftInfStep.of_step (shiftLeft left k) hstep)
        (LeftInfStep.of_step (shiftLeft left k) hdt))

theorem leftInfReach0_of_stepsPlusWithDT {R dtR : SRS Sym} {b : Bool}
    {k : Nat} {left : Nat → Sym} {s t : List Sym}
    (h : StepsPlusWithDT R dtR b (unfoldPrefix left k ++ s) t) :
    LeftInfReach0 R dtR b ⟨left, s⟩ ⟨shiftLeft left k, t⟩ :=
  leftInfReach0_of_stepsPlusWithDT_aux h rfl

/-- Concrete list-of-states representation of a non-empty `LeftInfReach0` segment. -/
private def IsSeg (R dtR : SRS Sym) (b : Bool) (c1 c2 : LeftInfConfig Sym)
    (mid : List (LeftInfConfig Sym)) : Prop :=
  (mid = [] → b = false ∧ c1 = c2) ∧
  (∀ (h : mid ≠ []),
    mid[0]'(List.length_pos.mpr h) = c1 ∧
    (∀ j (hj : j + 1 < mid.length), LeftInfStep R mid[j] mid[j + 1]) ∧
    LeftInfStep R (mid.getLast h) c2 ∧
    (b = true →
      (∃ j, ∃ hj : j + 1 < mid.length, LeftInfStep dtR mid[j] mid[j + 1]) ∨
      LeftInfStep dtR (mid.getLast h) c2))

private theorem isSeg_of_reach0 {R dtR : SRS Sym} {b : Bool} {c1 c2 : LeftInfConfig Sym}
    (h : LeftInfReach0 R dtR b c1 c2) : ∃ mid, IsSeg R dtR b c1 c2 mid := by
  induction h with
  | refl c =>
    refine ⟨[], ?_, ?_⟩
    · intro _; exact ⟨rfl, rfl⟩
    · intro hne; exact False.elim (hne rfl)
  | @step c1 c2 hstep =>
    refine ⟨[c1], ?_, ?_⟩
    · intro hne; cases hne
    · intro _; exact ⟨rfl, fun j hj => by simp at hj, hstep, fun hb => by cases hb⟩
  | @step_dt c1 c2 hstep hdt =>
    refine ⟨[c1], ?_, ?_⟩
    · intro hne; cases hne
    · intro _; exact ⟨rfl, fun j hj => by simp at hj, hstep, fun _ => Or.inr hdt⟩
  | @trans b1 b2 c1 c2 c3 h1 h2 ih1 ih2 =>
    obtain ⟨m1, hm1_nil, hm1_ne⟩ := ih1
    obtain ⟨m2, hm2_nil, hm2_ne⟩ := ih2
    by_cases h1nil : m1 = []
    · subst h1nil
      obtain ⟨hb1, hc12⟩ := hm1_nil rfl
      subst hb1 hc12
      exact ⟨m2, by simpa using hm2_nil, by simpa using hm2_ne⟩
    · by_cases h2nil : m2 = []
      · subst h2nil
        obtain ⟨hb2, hc23⟩ := hm2_nil rfl
        subst hb2 hc23
        refine ⟨m1, fun h => False.elim (h1nil h), ?_⟩
        simpa using hm1_ne
      · refine ⟨m1 ++ m2, ?_, ?_⟩
        · intro h
          cases m1 with
          | nil => exact False.elim (h1nil rfl)
          | cons _ _ => simp at h
        · intro hne
          obtain ⟨h1_0, h1_adj, h1_last, h1_dt⟩ := hm1_ne h1nil
          obtain ⟨h2_0, h2_adj, h2_last, h2_dt⟩ := hm2_ne h2nil
          have h0 : (m1 ++ m2)[0]'(List.length_pos.mpr hne) = c1 := by
            rw [List.getElem_append_left (List.length_pos.mpr h1nil)]
            exact h1_0
          have hlast_eq : (m1 ++ m2).getLast hne = m2.getLast h2nil :=
            List.getLast_append_of_ne_nil h2nil
          have hlast : LeftInfStep R ((m1 ++ m2).getLast hne) c3 := by
            rw [hlast_eq]; exact h2_last
          have h1_last_alt : LeftInfStep R (m1[m1.length - 1]'(by
              have := List.length_pos.mpr h1nil; omega)) c2 := by
            rw [← List.getLast_eq_getElem m1 h1nil]; exact h1_last
          have hadj : ∀ j (hj : j + 1 < (m1 ++ m2).length),
              LeftInfStep R (m1 ++ m2)[j] (m1 ++ m2)[j + 1] := by
            intro j hj
            rw [List.length_append] at hj
            by_cases hj1 : j + 1 < m1.length
            · rw [List.getElem_append_left (Nat.lt_of_succ_lt hj1),
                  List.getElem_append_left hj1]
              exact h1_adj j hj1
            · by_cases hj_eq : j + 1 = m1.length
              · have hj_lt : j < m1.length := by omega
                have hj_last : j = m1.length - 1 := by omega
                rw [List.getElem_append_left hj_lt,
                    List.getElem_append_right (by omega)]
                have hzero : j + 1 - m1.length = 0 := by omega
                simp only [hzero]
                rw [h2_0]
                subst hj_last
                exact h1_last_alt
              · have hm1_le_j : m1.length ≤ j := by omega
                rw [List.getElem_append_right hm1_le_j,
                    List.getElem_append_right (Nat.le_trans hm1_le_j (Nat.le_succ j))]
                have hsub : j + 1 - m1.length = (j - m1.length) + 1 := by omega
                simp only [hsub]
                exact h2_adj (j - m1.length) (by omega)
          refine ⟨h0, hadj, hlast, ?_⟩
          intro hor
          rcases Bool.or_eq_true_iff.mp hor with hb1 | hb2
          · rcases h1_dt hb1 with ⟨j, hj, hdtj⟩ | hdt_last
            · left
              refine ⟨j, by rw [List.length_append]; omega, ?_⟩
              rw [List.getElem_append_left (Nat.lt_of_succ_lt hj),
                  List.getElem_append_left hj]
              exact hdtj
            · left
              have hm1pos : 0 < m1.length := List.length_pos.mpr h1nil
              refine ⟨m1.length - 1, by rw [List.length_append]; have := List.length_pos.mpr h2nil; omega, ?_⟩
              rw [List.getElem_append_left (by omega),
                  List.getElem_append_right (by omega)]
              have hzero : m1.length - 1 + 1 - m1.length = 0 := by omega
              simp only [hzero]
              rw [h2_0, ← List.getLast_eq_getElem m1 h1nil]
              exact hdt_last
          · rcases h2_dt hb2 with ⟨j, hj, hdtj⟩ | hdt_last
            · left
              refine ⟨m1.length + j, by rw [List.length_append]; omega, ?_⟩
              rw [List.getElem_append_right (Nat.le_add_right _ _),
                  List.getElem_append_right (by omega)]
              have hs1 : m1.length + j - m1.length = j := by omega
              have hs2 : m1.length + j + 1 - m1.length = j + 1 := by omega
              simp only [hs1, hs2]
              exact hdtj
            · right
              rw [hlast_eq]
              exact hdt_last

private def flattenIdx (len : Nat → Nat) (hlen : ∀ n, 0 < len n) : Nat → Nat × Nat
  | 0 => (0, 0)
  | i + 1 =>
    let (n, j) := flattenIdx len hlen i
    if j + 1 < len n then (n, j + 1) else (n + 1, 0)

private theorem flattenIdx_lt (len : Nat → Nat) (hlen : ∀ n, 0 < len n) (i : Nat) :
    (flattenIdx len hlen i).2 < len (flattenIdx len hlen i).1 := by
  induction i with
  | zero => exact hlen 0
  | succ k ih =>
    simp only [flattenIdx]
    split
    · assumption
    · exact hlen _

private def blockOffset (len : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => blockOffset len n + len n

private theorem blockOffset_ge (len : Nat → Nat) (hlen : ∀ n, 0 < len n) (n : Nat) :
    n ≤ blockOffset len n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have hk := hlen k
    simp only [blockOffset]
    omega

private theorem flattenIdx_blockOffset (len : Nat → Nat) (hlen : ∀ n, 0 < len n)
    (n j : Nat) (hj : j < len n) :
    flattenIdx len hlen (blockOffset len n + j) = (n, j) := by
  induction n generalizing j with
  | zero =>
    simp only [blockOffset, Nat.zero_add]
    induction j with
    | zero => rfl
    | succ j' ihj =>
      have hj' : j' < len 0 := Nat.lt_of_succ_lt hj
      simp only [flattenIdx, ihj hj']
      simp [hj]
  | succ k ih =>
    have hprev : flattenIdx len hlen (blockOffset len k + (len k - 1)) = (k, len k - 1) :=
      ih (len k - 1) (by have := hlen k; omega)
    have hstep0 : flattenIdx len hlen (blockOffset len (k + 1)) = (k + 1, 0) := by
      have hsum : blockOffset len (k + 1) = (blockOffset len k + (len k - 1)) + 1 := by
        have := hlen k
        simp only [blockOffset]
        omega
      rw [hsum, flattenIdx, hprev]
      have hfalse : ¬ (len k - 1 + 1 < len k) := by
        have := hlen k
        omega
      simp [hfalse]
    induction j with
    | zero => simpa using hstep0
    | succ j' ihj =>
      have hj' : j' < len (k + 1) := Nat.lt_of_succ_lt hj
      have hadd : blockOffset len (k + 1) + (j' + 1) = (blockOffset len (k + 1) + j') + 1 := by omega
      rw [hadd, flattenIdx, ihj hj']
      simp [hj]

theorem leftInfInfinitelyManyDTAt_of_chain {R : SRS Sym} (state : Nat → LeftInfConfig Sym)
    (hchain : ∀ n, LeftInfReach0 R (dtPart R) true (state n) (state (n + 1))) :
    LeftInfInfinitelyManyDTAt R (state 0) := by
  have hex : ∀ n, ∃ mid : List (LeftInfConfig Sym), IsSeg R (dtPart R) true (state n) (state (n + 1)) mid :=
    fun n => isSeg_of_reach0 (hchain n)
  let seg : Nat → List (LeftInfConfig Sym) := fun n => Classical.choose (hex n)
  have hseg : ∀ n, IsSeg R (dtPart R) true (state n) (state (n + 1)) (seg n) :=
    fun n => Classical.choose_spec (hex n)
  have hne : ∀ n, seg n ≠ [] := by
    intro n hnil
    have hb := ((hseg n).1 hnil).1
    cases hb
  have hlen : ∀ n, 0 < (seg n).length := fun n => List.length_pos.mpr (hne n)
  let f : Nat → LeftInfConfig Sym := fun i =>
    let idx := flattenIdx (fun n => (seg n).length) hlen i
    (seg idx.1)[idx.2]'(flattenIdx_lt _ hlen i)
  have hf0 : f 0 = state 0 := by
    change (seg 0)[0]'(hlen 0) = state 0
    exact ((hseg 0).2 (hne 0)).1
  have hfstep : ∀ i, LeftInfStep R (f i) (f (i + 1)) := by
    intro i
    let idx := flattenIdx (fun n => (seg n).length) hlen i
    have hidx : flattenIdx (fun n => (seg n).length) hlen i = (idx.1, idx.2) := rfl
    have hlt := flattenIdx_lt (fun n => (seg n).length) hlen i
    change LeftInfStep R ((seg idx.1)[idx.2]'hlt) _
    by_cases hsucc : idx.2 + 1 < (seg idx.1).length
    · have hnext : flattenIdx (fun n => (seg n).length) hlen (i + 1) = (idx.1, idx.2 + 1) := by
        simp [flattenIdx, ← hidx, hsucc]
      have hf1 : f (i + 1) = (seg idx.1)[idx.2 + 1]'hsucc := by
        simp [f, hnext]
      rw [hf1]
      exact ((hseg idx.1).2 (hne idx.1)).2.1 idx.2 hsucc
    · have hnext : flattenIdx (fun n => (seg n).length) hlen (i + 1) = (idx.1 + 1, 0) := by
        simp [flattenIdx, ← hidx, hsucc]
      have hf1 : f (i + 1) = (seg (idx.1 + 1))[0]'(hlen (idx.1 + 1)) := by
        simp [f, hnext]
      have hhead : (seg (idx.1 + 1))[0]'(hlen (idx.1 + 1)) = state (idx.1 + 1) :=
        ((hseg (idx.1 + 1)).2 (hne (idx.1 + 1))).1
      have hlt' : idx.2 < (seg idx.1).length := hlt
      have hlast_idx : idx.2 = (seg idx.1).length - 1 := by omega
      have hlast : (seg idx.1)[idx.2]'hlt = (seg idx.1).getLast (hne idx.1) := by
        rw [List.getLast_eq_getElem (seg idx.1) (hne idx.1)]
        congr 1
      rw [hf1, hhead, hlast]
      exact ((hseg idx.1).2 (hne idx.1)).2.2.1
  refine ⟨f, hf0, hfstep, ?_⟩
  intro m
  have hdt := ((hseg m).2 (hne m)).2.2.2 rfl
  rcases hdt with ⟨j, hj, hdtj⟩ | hdt_last
  · refine ⟨blockOffset (fun n => (seg n).length) m + j,
      Nat.le_trans (blockOffset_ge _ hlen m) (Nat.le_add_right _ _), ?_⟩
    have hidx0 : flattenIdx (fun n => (seg n).length) hlen (blockOffset (fun n => (seg n).length) m + j) = (m, j) :=
      flattenIdx_blockOffset _ hlen m j (Nat.lt_of_succ_lt hj)
    have hidx1 : flattenIdx (fun n => (seg n).length) hlen ((blockOffset (fun n => (seg n).length) m + j) + 1) = (m, j + 1) := by
      simp [flattenIdx, hidx0, hj]
    have hf_j : f (blockOffset (fun n => (seg n).length) m + j) = (seg m)[j]'(Nat.lt_of_succ_lt hj) := by
      simp [f, hidx0]
    have hf_j1 : f ((blockOffset (fun n => (seg n).length) m + j) + 1) = (seg m)[j + 1]'hj := by
      simp [f, hidx1]
    rw [hf_j, hf_j1]
    exact hdtj
  · let j := (seg m).length - 1
    have hj_lt : j < (seg m).length := by have := hlen m; omega
    have hnot : ¬ (j + 1 < (seg m).length) := by have := hlen m; omega
    refine ⟨blockOffset (fun n => (seg n).length) m + j,
      Nat.le_trans (blockOffset_ge _ hlen m) (Nat.le_add_right _ _), ?_⟩
    have hidx0 : flattenIdx (fun n => (seg n).length) hlen (blockOffset (fun n => (seg n).length) m + j) = (m, j) :=
      flattenIdx_blockOffset _ hlen m j hj_lt
    have hidx1 : flattenIdx (fun n => (seg n).length) hlen ((blockOffset (fun n => (seg n).length) m + j) + 1) = (m + 1, 0) := by
      simp [flattenIdx, hidx0, hnot]
    have hf_j : f (blockOffset (fun n => (seg n).length) m + j) = (seg m).getLast (hne m) := by
      simp only [f, hidx0, List.getLast_eq_getElem (seg m) (hne m), j]
    have hf_j1 : f ((blockOffset (fun n => (seg n).length) m + j) + 1) = state (m + 1) := by
      simp [f, hidx1, ((hseg (m + 1)).2 (hne (m + 1))).1]
    rw [hf_j, hf_j1]
    exact hdt_last

theorem leftInfInfinitelyManyDTAt_of_reach0_head {R : SRS Sym} {b : Bool}
    {c0 c1 : LeftInfConfig Sym}
    (hhead : LeftInfReach0 R (dtPart R) b c0 c1)
    (htail : LeftInfInfinitelyManyDTAt R c1) :
    LeftInfInfinitelyManyDTAt R c0 := by
  obtain ⟨mid, hnil, hne⟩ := isSeg_of_reach0 hhead
  by_cases hm : mid = []
  · obtain ⟨_, hceq⟩ := hnil hm
    rw [hceq]
    exact htail
  · rcases htail with ⟨f, hf0, hfstep, hdt⟩
    obtain ⟨h0, hadj, hlast, _⟩ := hne hm
    let L := mid.length
    have hL : 0 < L := List.length_pos.mpr hm
    let g : Nat → LeftInfConfig Sym := fun i =>
      if hi : i < L then mid[i]'hi else f (i - L)
    have hg0 : g 0 = c0 := by simp [g, hL, h0]
    have hgstep : ∀ i, LeftInfStep R (g i) (g (i + 1)) := by
      intro i
      by_cases hi : i + 1 < L
      · simp only [g, Nat.lt_of_succ_lt hi, ↓reduceDIte, hi]
        exact hadj i hi
      · by_cases hi_lt : i < L
        · have heq : i = L - 1 := by omega
          have hzero : i + 1 - L = 0 := by omega
          simp only [g, hi_lt, ↓reduceDIte, hi]
          rw [hzero, hf0]
          have hget : mid[i]'hi_lt = mid.getLast hm := by
            rw [List.getLast_eq_getElem mid hm]
            congr 1
          rw [hget]
          exact hlast
        · have h1 : ¬ (i + 1 < L) := by omega
          simp only [g, hi_lt, ↓reduceDIte, h1]
          have hsub : i + 1 - L = (i - L) + 1 := by omega
          rw [hsub]
          exact hfstep (i - L)
    refine ⟨g, hg0, hgstep, ?_⟩
    intro m
    obtain ⟨j, hmj, hdtj⟩ := hdt m
    refine ⟨L + j, by omega, ?_⟩
    have hnot1 : ¬ (L + j < L) := by omega
    have hnot2 : ¬ (L + j + 1 < L) := by omega
    simp only [g, hnot1, ↓reduceDIte, hnot2]
    have hs1 : L + j - L = j := by omega
    have hs2 : L + j + 1 - L = j + 1 := by omega
    rw [hs1, hs2]
    exact hdtj

/-! ## 4. Formal Infinite-Derivation Witnesses (`-1` and `1/5`) -/

private theorem replicate_succ_right {α : Type} (a : α) (n : Nat) :
    List.replicate (n + 1) a = List.replicate n a ++ [a] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc List.replicate (k + 1 + 1) a
        = a :: List.replicate (k + 1) a := List.replicate_succ _ _
      _ = a :: (List.replicate k a ++ [a]) := by rw [ih]
      _ = (a :: List.replicate k a) ++ [a] := rfl
      _ = List.replicate (k + 1) a ++ [a] := by rw [← List.replicate_succ]

private theorem mkStep {α : Type} {R : SRS α} {s t : List α} (p q : List α) (r : Rule α)
    (hr : r ∈ R) (hs : s = p ++ r.lhs ++ q) (ht : t = p ++ r.rhs ++ q) :
    Step R s t := by
  subst hs; subst ht; exact Step.mk p q r hr

private theorem steps_A_push_t_d2Rep (n : Nat) :
    Steps A_rules ([.t] ++ List.replicate n .d2) (List.replicate n .d2 ++ [.t]) := by
  induction n with
  | zero => exact Steps.refl _
  | succ k ih =>
    have s1 : Step A_rules ([.t, .d2] ++ List.replicate k .d2) ([.d2, .t] ++ List.replicate k .d2) :=
      mkStep [] (List.replicate k .d2) { lhs := [.t, .d2], rhs := [.d2, .t] } (by decide) rfl rfl
    have ih' := ih.append_left [.d2]
    simpa [List.replicate_succ, List.append_assoc] using Steps.head s1 ih'

/-! ### 4a. Witness `-1` (`(.t)^∞ >`, `block := [.t], tail := [.rmark]`) -/

/-- Periodic left-infinite configuration for `-1`: `(.t)^∞ ▷`. -/
def negOnePeriodic : PeriodicLeftInf Sym :=
  { block := [.t], tail := [.rmark] }

private def leftT : Nat → Sym := periodicLeft [.t] .f

private theorem leftT_eq : leftT = fun _ => .t := by
  funext i
  simp [leftT, periodicLeft]

private theorem unfoldPrefix_leftT (k : Nat) :
    unfoldPrefix leftT k = List.replicate k .t := by
  induction k with
  | zero => simp [unfoldPrefix]
  | succ k ih =>
    have hshift : shiftLeft leftT 1 = leftT := by
      funext i; simp [leftT_eq, shiftLeft]
    have h0 : leftT 0 = .t := by simp [leftT_eq]
    rw [unfoldPrefix, hshift, ih, h0, replicate_succ_right]

/-- `-1` (`negOnePeriodic`) induces an infinite derivation with infinitely many `DT` steps
    in `T_rules \ B_rules`. -/
theorem negOne_leftInf_T :
    LeftInfInfinitelyManyDTAt (srsDiff T_rules B_rules) negOnePeriodic.toConfig := by
  let state : Nat → LeftInfConfig Sym := fun n =>
    ⟨leftT, List.replicate n .d2 ++ [.rmark]⟩
  have hstate0 : state 0 = negOnePeriodic.toConfig := rfl
  have hAsub : ∀ r ∈ A_rules, r ∈ srsDiff T_rules B_rules := by decide
  have hchain : ∀ n, LeftInfReach0 (srsDiff T_rules B_rules)
      (dtPart (srsDiff T_rules B_rules)) true (state n) (state (n + 1)) := by
    intro n
    have hsh : shiftLeft leftT 1 = leftT := by funext i; simp [leftT_eq, shiftLeft]
    have hunf : unfoldPrefix leftT 1 = [.t] := by simp [unfoldPrefix_leftT]
    have hpush : Steps (srsDiff T_rules B_rules)
        (unfoldPrefix leftT 1 ++ (List.replicate n .d2 ++ [.rmark]))
        (List.replicate n .d2 ++ [.t, .rmark]) := by
      rw [hunf, ← List.append_assoc]
      simpa [List.append_assoc] using ((steps_A_push_t_d2Rep n).append_right [.rmark]).mono hAsub
    have hdt : Step (srsDiff T_rules B_rules)
        (List.replicate n .d2 ++ [.t, .rmark])
        (List.replicate (n + 1) .d2 ++ [.rmark]) := by
      have hr : ({ lhs := [.t, .rmark], rhs := [.d2, .rmark] } : Rule Sym) ∈ srsDiff T_rules B_rules := by
        decide
      exact mkStep (List.replicate n .d2) [] { lhs := [.t, .rmark], rhs := [.d2, .rmark] } hr
        (by simp) (by simp [replicate_succ_right, List.append_assoc])
    have hdt' : Step (dtPart (srsDiff T_rules B_rules))
        (List.replicate n .d2 ++ [.t, .rmark])
        (List.replicate (n + 1) .d2 ++ [.rmark]) := by
      have hr : ({ lhs := [.t, .rmark], rhs := [.d2, .rmark] } : Rule Sym) ∈ dtPart (srsDiff T_rules B_rules) := by
        decide
      exact mkStep (List.replicate n .d2) [] { lhs := [.t, .rmark], rhs := [.d2, .rmark] } hr
        (by simp) (by simp [replicate_succ_right, List.append_assoc])
    have hplus : StepsPlusWithDT (srsDiff T_rules B_rules) (dtPart (srsDiff T_rules B_rules)) true
        (unfoldPrefix leftT 1 ++ (List.replicate n .d2 ++ [.rmark]))
        (List.replicate (n + 1) .d2 ++ [.rmark]) :=
      StepsPlusWithDT.head_steps hpush (StepsPlusWithDT.single_dt hdt hdt')
    have hreach := leftInfReach0_of_stepsPlusWithDT hplus
    simpa [state, hsh] using hreach
  rw [← hstate0]
  exact leftInfInfinitelyManyDTAt_of_chain state hchain

/-- `-1` (`negOnePeriodic`) induces an infinite derivation with infinitely many `DT` steps
    in `TOdd8_no1_rules \ B_rules`. -/
theorem negOne_leftInf_TOdd8_no1 :
    LeftInfInfinitelyManyDTAt (srsDiff TOdd8_no1_rules B_rules) negOnePeriodic.toConfig := by
  let R := srsDiff TOdd8_no1_rules B_rules
  let dtR := dtPart R
  let state : Nat → LeftInfConfig Sym := fun n =>
    ⟨leftT, List.replicate n .d2 ++ [.t, .t, .rmark]⟩
  have hAsub : ∀ r ∈ A_rules, r ∈ R := by decide
  have hsh3 : shiftLeft leftT 3 = leftT := by funext i; simp [leftT_eq, shiftLeft]
  have hsh1 : shiftLeft leftT 1 = leftT := by funext i; simp [leftT_eq, shiftLeft]
  have hunf3 : unfoldPrefix leftT 3 = [.t, .t, .t] := by simp [unfoldPrefix_leftT]
  have hunf1 : unfoldPrefix leftT 1 = [.t] := by simp [unfoldPrefix_leftT]
  have hinit_step : Step R (unfoldPrefix leftT 3 ++ [.rmark]) [.d2, .t, .t, .rmark] := by
    rw [hunf3]
    exact mkStep [] [] { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] } (by decide) rfl rfl
  have hinit_dt : Step dtR (unfoldPrefix leftT 3 ++ [.rmark]) [.d2, .t, .t, .rmark] := by
    rw [hunf3]
    exact mkStep [] [] { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] } (by decide) rfl rfl
  have hinit_reach : LeftInfReach0 R dtR true negOnePeriodic.toConfig (state 1) := by
    have hr := leftInfReach0_of_stepsPlusWithDT (StepsPlusWithDT.single_dt hinit_step hinit_dt)
    change LeftInfReach0 R dtR true ⟨leftT, [.rmark]⟩ ⟨shiftLeft leftT 3, [.d2, .t, .t, .rmark]⟩ at hr
    rw [hsh3] at hr
    exact hr
  have hchain : ∀ n, LeftInfReach0 R dtR true (state n) (state (n + 1)) := by
    intro n
    have hpush : Steps R
        (unfoldPrefix leftT 1 ++ (List.replicate n .d2 ++ [.t, .t, .rmark]))
        (List.replicate n .d2 ++ [.t, .t, .t, .rmark]) := by
      rw [hunf1, ← List.append_assoc]
      simpa [List.append_assoc] using ((steps_A_push_t_d2Rep n).append_right [.t, .t, .rmark]).mono hAsub
    have hdt_step : Step R
        (List.replicate n .d2 ++ [.t, .t, .t, .rmark])
        (List.replicate (n + 1) .d2 ++ [.t, .t, .rmark]) := by
      exact mkStep (List.replicate n .d2) []
        { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] } (by decide) (by simp)
        (by simp [replicate_succ_right, List.append_assoc])
    have hdt_dt : Step dtR
        (List.replicate n .d2 ++ [.t, .t, .t, .rmark])
        (List.replicate (n + 1) .d2 ++ [.t, .t, .rmark]) := by
      exact mkStep (List.replicate n .d2) []
        { lhs := [.t, .t, .t, .rmark], rhs := [.d2, .t, .t, .rmark] } (by decide) (by simp)
        (by simp [replicate_succ_right, List.append_assoc])
    have hplus : StepsPlusWithDT R dtR true
        (unfoldPrefix leftT 1 ++ (List.replicate n .d2 ++ [.t, .t, .rmark]))
        (List.replicate (n + 1) .d2 ++ [.t, .t, .rmark]) :=
      StepsPlusWithDT.head_steps hpush (StepsPlusWithDT.single_dt hdt_step hdt_dt)
    have hr := leftInfReach0_of_stepsPlusWithDT hplus
    simpa [state, hsh1] using hr
  have hinf_s1 : LeftInfInfinitelyManyDTAt R (state 1) := by
    have h := leftInfInfinitelyManyDTAt_of_chain (fun n => state (n + 1)) (fun n => hchain (n + 1))
    exact h
  exact leftInfInfinitelyManyDTAt_of_reach0_head hinit_reach hinf_s1

theorem not_leftInfSN_T_negOne : ¬ LeftInfSN T_rules :=
  LeftInfInfinitelyManyDT.not_leftInfSN
    ⟨negOnePeriodic.toConfig, negOne_leftInf_T.mono (srsDiff_sub T_rules B_rules)⟩

theorem not_leftInfSN_TOdd8_no1 : ¬ LeftInfSN TOdd8_no1_rules :=
  LeftInfInfinitelyManyDT.not_leftInfSN
    ⟨negOnePeriodic.toConfig, negOne_leftInf_TOdd8_no1.mono (srsDiff_sub TOdd8_no1_rules B_rules)⟩

/-! ### 4b. Witness `1/5` (`(f f t t)^∞ f t >`, `block := [.f, .f, .t, .t], tail := [.f, .t, .rmark]`) -/

/-- Periodic left-infinite configuration for `1/5`: `(f f t t)^∞ f t ▷` (`205 ≡ 1/5 mod 256`,
    suffix `t f t ▷` ≡ `5 mod 8`). -/
def oneFifthPeriodic : PeriodicLeftInf Sym :=
  { block := [.f, .f, .t, .t], tail := [.f, .t, .rmark] }

private def blockB : List Sym := [.f, .f, .t, .t]
private def blockD : List Sym := [.d0, .d1, .d2, .d1]
private def left15 : Nat → Sym := periodicLeft blockB .f

private theorem unfoldPrefix_left15 : unfoldPrefix left15 4 = blockB :=
  unfoldPrefix_periodicLeft_block blockB .f (by decide)

private theorem shiftLeft_left15 : shiftLeft left15 4 = left15 :=
  shiftLeft_periodicLeft blockB .f

private theorem steps_A_B_D :
    Steps A_rules (blockB ++ blockD) (blockD ++ blockB) := by
  -- 16 explicit A_rules swaps pushing [f, f, t, t] rightward past [d0, d1, d2, d1]
  have h1 : Steps A_rules (blockB ++ [.d0]) ([.d0, .t, .f, .f, .t]) := by
    have s1 : Step A_rules [.f, .f, .t, .t, .d0] [.f, .f, .t, .d1, .t] :=
      mkStep [.f, .f, .t] [] { lhs := [.t, .d0], rhs := [.d1, .t] } (by decide) rfl rfl
    have s2 : Step A_rules [.f, .f, .t, .d1, .t] [.f, .f, .d2, .f, .t] :=
      mkStep [.f, .f] [.t] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) rfl rfl
    have s3 : Step A_rules [.f, .f, .d2, .f, .t] [.f, .d1, .f, .f, .t] :=
      mkStep [.f] [.f, .t] { lhs := [.f, .d2], rhs := [.d1, .f] } (by decide) rfl rfl
    have s4 : Step A_rules [.f, .d1, .f, .f, .t] [.d0, .t, .f, .f, .t] :=
      mkStep [] [.f, .f, .t] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
    exact (((Steps.refl _).tail s1).tail s2).tail s3 |>.tail s4
  have h2 : Steps A_rules [.t, .f, .f, .t, .d1] [.d1, .t, .t, .f, .f] := by
    have s1 : Step A_rules [.t, .f, .f, .t, .d1] [.t, .f, .f, .d2, .f] :=
      mkStep [.t, .f, .f] [] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) rfl rfl
    have s2 : Step A_rules [.t, .f, .f, .d2, .f] [.t, .f, .d1, .f, .f] :=
      mkStep [.t, .f] [.f] { lhs := [.f, .d2], rhs := [.d1, .f] } (by decide) rfl rfl
    have s3 : Step A_rules [.t, .f, .d1, .f, .f] [.t, .d0, .t, .f, .f] :=
      mkStep [.t] [.f, .f] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
    have s4 : Step A_rules [.t, .d0, .t, .f, .f] [.d1, .t, .t, .f, .f] :=
      mkStep [] [.t, .f, .f] { lhs := [.t, .d0], rhs := [.d1, .t] } (by decide) rfl rfl
    exact (((Steps.refl _).tail s1).tail s2).tail s3 |>.tail s4
  have h3 : Steps A_rules [.t, .t, .f, .f, .d2] [.d2, .f, .t, .t, .f] := by
    have s1 : Step A_rules [.t, .t, .f, .f, .d2] [.t, .t, .f, .d1, .f] :=
      mkStep [.t, .t, .f] [] { lhs := [.f, .d2], rhs := [.d1, .f] } (by decide) rfl rfl
    have s2 : Step A_rules [.t, .t, .f, .d1, .f] [.t, .t, .d0, .t, .f] :=
      mkStep [.t, .t] [.f] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
    have s3 : Step A_rules [.t, .t, .d0, .t, .f] [.t, .d1, .t, .t, .f] :=
      mkStep [.t] [.t, .f] { lhs := [.t, .d0], rhs := [.d1, .t] } (by decide) rfl rfl
    have s4 : Step A_rules [.t, .d1, .t, .t, .f] [.d2, .f, .t, .t, .f] :=
      mkStep [] [.t, .t, .f] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) rfl rfl
    exact (((Steps.refl _).tail s1).tail s2).tail s3 |>.tail s4
  have h4 : Steps A_rules [.f, .t, .t, .f, .d1] [.d1, .f, .f, .t, .t] := by
    have s1 : Step A_rules [.f, .t, .t, .f, .d1] [.f, .t, .t, .d0, .t] :=
      mkStep [.f, .t, .t] [] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
    have s2 : Step A_rules [.f, .t, .t, .d0, .t] [.f, .t, .d1, .t, .t] :=
      mkStep [.f, .t] [.t] { lhs := [.t, .d0], rhs := [.d1, .t] } (by decide) rfl rfl
    have s3 : Step A_rules [.f, .t, .d1, .t, .t] [.f, .d2, .f, .t, .t] :=
      mkStep [.f] [.t, .t] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) rfl rfl
    have s4 : Step A_rules [.f, .d2, .f, .t, .t] [.d1, .f, .f, .t, .t] :=
      mkStep [] [.f, .t, .t] { lhs := [.f, .d2], rhs := [.d1, .f] } (by decide) rfl rfl
    exact (((Steps.refl _).tail s1).tail s2).tail s3 |>.tail s4
  have p1 : Steps A_rules (blockB ++ blockD) ([.d0] ++ [.t, .f, .f, .t, .d1] ++ [.d2, .d1]) := by
    simpa [blockB, blockD, List.append_assoc] using h1.append_right [.d1, .d2, .d1]
  have p2 : Steps A_rules ([.d0] ++ [.t, .f, .f, .t, .d1] ++ [.d2, .d1])
      ([.d0, .d1] ++ [.t, .t, .f, .f, .d2] ++ [.d1]) := by
    simpa [List.append_assoc] using h2.context [.d0] [.d2, .d1]
  have p3 : Steps A_rules ([.d0, .d1] ++ [.t, .t, .f, .f, .d2] ++ [.d1])
      ([.d0, .d1, .d2] ++ [.f, .t, .t, .f, .d1]) := by
    simpa [List.append_assoc] using h3.context [.d0, .d1] [.d1]
  have p4 : Steps A_rules ([.d0, .d1, .d2] ++ [.f, .t, .t, .f, .d1]) (blockD ++ blockB) := by
    simpa [blockB, blockD, List.append_assoc] using h4.append_left [.d0, .d1, .d2]
  exact ((p1.trans p2).trans p3).trans p4

private theorem steps_A_B_Dn (n : Nat) :
    Steps A_rules (blockB ++ repeatBlock blockD n) (repeatBlock blockD n ++ blockB) := by
  induction n with
  | zero => simp [repeatBlock]; exact Steps.refl _
  | succ k ih =>
    have s1 : Steps A_rules (blockB ++ blockD ++ repeatBlock blockD k)
        (blockD ++ blockB ++ repeatBlock blockD k) :=
      steps_A_B_D.append_right (repeatBlock blockD k)
    have s2 : Steps A_rules (blockD ++ (blockB ++ repeatBlock blockD k))
        (blockD ++ (repeatBlock blockD k ++ blockB)) :=
      ih.append_left blockD
    simpa [repeatBlock, List.append_assoc] using s1.trans s2

private theorem steps_A_B_d0 :
    Steps A_rules (blockB ++ [.d0]) [.d0, .t, .f, .f, .t] := by
  have s1 : Step A_rules [.f, .f, .t, .t, .d0] [.f, .f, .t, .d1, .t] :=
    mkStep [.f, .f, .t] [] { lhs := [.t, .d0], rhs := [.d1, .t] } (by decide) rfl rfl
  have s2 : Step A_rules [.f, .f, .t, .d1, .t] [.f, .f, .d2, .f, .t] :=
    mkStep [.f, .f] [.t] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) rfl rfl
  have s3 : Step A_rules [.f, .f, .d2, .f, .t] [.f, .d1, .f, .f, .t] :=
    mkStep [.f] [.f, .t] { lhs := [.f, .d2], rhs := [.d1, .f] } (by decide) rfl rfl
  have s4 : Step A_rules [.f, .d1, .f, .f, .t] [.d0, .t, .f, .f, .t] :=
    mkStep [] [.f, .f, .t] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
  exact (((Steps.refl _).tail s1).tail s2).tail s3 |>.tail s4

private theorem steps_A_B_d01 :
    Steps A_rules (blockB ++ [.d0, .d1]) [.d0, .d1, .t, .t, .f, .f] := by
  have h1 := steps_A_B_d0.append_right [.d1]
  have s1 : Step A_rules [.d0, .t, .f, .f, .t, .d1] [.d0, .t, .f, .f, .d2, .f] :=
    mkStep [.d0, .t, .f, .f] [] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) rfl rfl
  have s2 : Step A_rules [.d0, .t, .f, .f, .d2, .f] [.d0, .t, .f, .d1, .f, .f] :=
    mkStep [.d0, .t, .f] [.f] { lhs := [.f, .d2], rhs := [.d1, .f] } (by decide) rfl rfl
  have s3 : Step A_rules [.d0, .t, .f, .d1, .f, .f] [.d0, .t, .d0, .t, .f, .f] :=
    mkStep [.d0, .t] [.f, .f] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
  have s4 : Step A_rules [.d0, .t, .d0, .t, .f, .f] [.d0, .d1, .t, .t, .f, .f] :=
    mkStep [.d0] [.t, .f, .f] { lhs := [.t, .d0], rhs := [.d1, .t] } (by decide) rfl rfl
  exact h1.trans ((((Steps.refl _).tail s1).tail s2).tail s3 |>.tail s4)

private theorem steps_A_B_d012 :
    Steps A_rules (blockB ++ [.d0, .d1, .d2]) [.d0, .d1, .d2, .f, .t, .t, .f] := by
  have h1 := steps_A_B_d01.append_right [.d2]
  have s1 : Step A_rules [.d0, .d1, .t, .t, .f, .f, .d2] [.d0, .d1, .t, .t, .f, .d1, .f] :=
    mkStep [.d0, .d1, .t, .t, .f] [] { lhs := [.f, .d2], rhs := [.d1, .f] } (by decide) rfl rfl
  have s2 : Step A_rules [.d0, .d1, .t, .t, .f, .d1, .f] [.d0, .d1, .t, .t, .d0, .t, .f] :=
    mkStep [.d0, .d1, .t, .t] [.f] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
  have s3 : Step A_rules [.d0, .d1, .t, .t, .d0, .t, .f] [.d0, .d1, .t, .d1, .t, .t, .f] :=
    mkStep [.d0, .d1, .t] [.t, .f] { lhs := [.t, .d0], rhs := [.d1, .t] } (by decide) rfl rfl
  have s4 : Step A_rules [.d0, .d1, .t, .d1, .t, .t, .f] [.d0, .d1, .d2, .f, .t, .t, .f] :=
    mkStep [.d0, .d1] [.t, .t, .f] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) rfl rfl
  exact h1.trans ((((Steps.refl _).tail s1).tail s2).tail s3 |>.tail s4)

private theorem steps_A_tt_d0 :
    Steps A_rules [.t, .t, .d0] [.d2, .f, .t] := by
  have s1 : Step A_rules [.t, .t, .d0] [.t, .d1, .t] :=
    mkStep [.t] [] { lhs := [.t, .d0], rhs := [.d1, .t] } (by decide) rfl rfl
  have s2 : Step A_rules [.t, .d1, .t] [.d2, .f, .t] :=
    mkStep [] [.t] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) rfl rfl
  exact ((Steps.refl _).tail s1).tail s2

private theorem steps_A_ftt_d0 :
    Steps A_rules [.f, .t, .t, .d0] [.d1, .f, .f, .t] := by
  have h1 := steps_A_tt_d0.append_left [.f]
  have s3 : Step A_rules [.f, .d2, .f, .t] [.d1, .f, .f, .t] :=
    mkStep [] [.f, .t] { lhs := [.f, .d2], rhs := [.d1, .f] } (by decide) rfl rfl
  exact h1.tail s3

private theorem round_TOdd8_no1_7 :
    StepsPlusWithDT (srsDiff TOdd8_no1_7_rules B_rules)
      (dtPart (srsDiff TOdd8_no1_7_rules B_rules)) true
      (blockB ++ [.f, .t, .rmark]) [.d0, .t, .f, .t, .rmark] := by
  let R := srsDiff TOdd8_no1_7_rules B_rules
  let dtR := dtPart R
  have s1 : Step R [.f, .f, .t, .t, .f, .t, .rmark] [.f, .f, .t, .d2, .f, .f, .rmark] :=
    mkStep [.f, .f, .t] [] { lhs := [.t, .f, .t, .rmark], rhs := [.d2, .f, .f, .rmark] }
      (by decide) rfl rfl
  have s1dt : Step dtR [.f, .f, .t, .t, .f, .t, .rmark] [.f, .f, .t, .d2, .f, .f, .rmark] :=
    mkStep [.f, .f, .t] [] { lhs := [.t, .f, .t, .rmark], rhs := [.d2, .f, .f, .rmark] }
      (by decide) rfl rfl
  have s2 : Step R [.f, .f, .t, .d2, .f, .f, .rmark] [.f, .f, .t, .d2, .f, .rmark] :=
    mkStep [.f, .f, .t, .d2, .f] [] { lhs := [.f, .rmark], rhs := [.rmark] } (by decide) rfl rfl
  have s3 : Step R [.f, .f, .t, .d2, .f, .rmark] [.f, .f, .t, .d2, .rmark] :=
    mkStep [.f, .f, .t, .d2] [] { lhs := [.f, .rmark], rhs := [.rmark] } (by decide) rfl rfl
  have s4 : Step R [.f, .f, .t, .d2, .rmark] [.f, .f, .d2, .t, .rmark] :=
    mkStep [.f, .f] [.rmark] { lhs := [.t, .d2], rhs := [.d2, .t] } (by decide) rfl rfl
  have s5 : Step R [.f, .f, .d2, .t, .rmark] [.f, .d1, .f, .t, .rmark] :=
    mkStep [.f] [.t, .rmark] { lhs := [.f, .d2], rhs := [.d1, .f] } (by decide) rfl rfl
  have s6 : Step R [.f, .d1, .f, .t, .rmark] [.d0, .t, .f, .t, .rmark] :=
    mkStep [] [.f, .t, .rmark] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
  exact (((((StepsPlusWithDT.single_dt s1 s1dt).tail s2).tail s3).tail s4).tail s5).tail s6

private theorem round_T :
    StepsPlusWithDT (srsDiff T_rules B_rules)
      (dtPart (srsDiff T_rules B_rules)) true
      (blockB ++ [.f, .t, .rmark]) [.d0, .t, .f, .t, .rmark] := by
  let R := srsDiff T_rules B_rules
  let dtR := dtPart R
  have s1a : Step R [.f, .f, .t, .t, .f, .t, .rmark] [.f, .f, .t, .t, .f, .d2, .rmark] :=
    mkStep [.f, .f, .t, .t, .f] [] { lhs := [.t, .rmark], rhs := [.d2, .rmark] } (by decide) rfl rfl
  have s1adt : Step dtR [.f, .f, .t, .t, .f, .t, .rmark] [.f, .f, .t, .t, .f, .d2, .rmark] :=
    mkStep [.f, .f, .t, .t, .f] [] { lhs := [.t, .rmark], rhs := [.d2, .rmark] } (by decide) rfl rfl
  have s1b : Step R [.f, .f, .t, .t, .f, .d2, .rmark] [.f, .f, .t, .t, .d1, .f, .rmark] :=
    mkStep [.f, .f, .t, .t] [.rmark] { lhs := [.f, .d2], rhs := [.d1, .f] } (by decide) rfl rfl
  have s1c : Step R [.f, .f, .t, .t, .d1, .f, .rmark] [.f, .f, .t, .d2, .f, .f, .rmark] :=
    mkStep [.f, .f, .t] [.f, .rmark] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) rfl rfl
  have s2 : Step R [.f, .f, .t, .d2, .f, .f, .rmark] [.f, .f, .t, .d2, .f, .rmark] :=
    mkStep [.f, .f, .t, .d2, .f] [] { lhs := [.f, .rmark], rhs := [.rmark] } (by decide) rfl rfl
  have s3 : Step R [.f, .f, .t, .d2, .f, .rmark] [.f, .f, .t, .d2, .rmark] :=
    mkStep [.f, .f, .t, .d2] [] { lhs := [.f, .rmark], rhs := [.rmark] } (by decide) rfl rfl
  have s4 : Step R [.f, .f, .t, .d2, .rmark] [.f, .f, .d2, .t, .rmark] :=
    mkStep [.f, .f] [.rmark] { lhs := [.t, .d2], rhs := [.d2, .t] } (by decide) rfl rfl
  have s5 : Step R [.f, .f, .d2, .t, .rmark] [.f, .d1, .f, .t, .rmark] :=
    mkStep [.f] [.t, .rmark] { lhs := [.f, .d2], rhs := [.d1, .f] } (by decide) rfl rfl
  have s6 : Step R [.f, .d1, .f, .t, .rmark] [.d0, .t, .f, .t, .rmark] :=
    mkStep [] [.f, .t, .rmark] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
  exact (((((((StepsPlusWithDT.single_dt s1a s1adt).tail s1b).tail s1c).tail s2).tail s3).tail s4).tail s5).tail s6

private theorem oneFifth_leftInf_of_round (R : SRS Sym)
    (hA : ∀ r ∈ A_rules, r ∈ srsDiff R B_rules)
    (hround : StepsPlusWithDT (srsDiff R B_rules) (dtPart (srsDiff R B_rules)) true
      (blockB ++ [.f, .t, .rmark]) [.d0, .t, .f, .t, .rmark]) :
    LeftInfInfinitelyManyDTAt (srsDiff R B_rules) oneFifthPeriodic.toConfig := by
  let R' := srsDiff R B_rules
  let dtR := dtPart R'
  let state : Nat → LeftInfConfig Sym := fun n =>
    ⟨left15, repeatBlock blockD n ++ [.d0, .t, .f, .t, .rmark]⟩
  have hinit : LeftInfReach0 R' dtR true oneFifthPeriodic.toConfig (state 0) := by
    have hplus : StepsPlusWithDT R' dtR true
        (unfoldPrefix left15 4 ++ [.f, .t, .rmark]) [.d0, .t, .f, .t, .rmark] := by
      rw [unfoldPrefix_left15]
      exact hround
    have hr := leftInfReach0_of_stepsPlusWithDT hplus
    change LeftInfReach0 R' dtR true ⟨left15, [.f, .t, .rmark]⟩
      ⟨shiftLeft left15 4, [.d0, .t, .f, .t, .rmark]⟩ at hr
    rw [shiftLeft_left15] at hr
    exact hr
  have hchain : ∀ n, LeftInfReach0 R' dtR true (state n) (state (n + 1)) := by
    intro n
    let Dn := repeatBlock blockD n
    -- Sub-round 2: Dn ++ [d0, t, f, t, >] -> Dn ++ [d0, d1, t, t, f, t, >]
    have sr2_push_Dn : Steps R' (unfoldPrefix left15 4 ++ (Dn ++ [.d0, .t, .f, .t, .rmark]))
        (Dn ++ blockB ++ [.d0, .t, .f, .t, .rmark]) := by
      rw [unfoldPrefix_left15, ← List.append_assoc]
      exact ((steps_A_B_Dn n).append_right [.d0, .t, .f, .t, .rmark]).mono hA
    have sr2_push_d0 : Steps R' (Dn ++ blockB ++ [.d0, .t, .f, .t, .rmark])
        (Dn ++ [.d0, .t] ++ blockB ++ [.f, .t, .rmark]) := by
      have h := (steps_A_B_d0.context Dn [.t, .f, .t, .rmark]).mono hA
      simpa [blockB, List.append_assoc] using h
    have sr2_round : StepsPlusWithDT R' dtR true
        (Dn ++ [.d0, .t] ++ blockB ++ [.f, .t, .rmark])
        (Dn ++ [.d0, .t, .d0, .t, .f, .t, .rmark]) := by
      have h := hround.append_left (Dn ++ [.d0, .t])
      simpa [R', dtR, List.append_assoc] using h
    have sr2_swap : Step R' (Dn ++ [.d0, .t, .d0, .t, .f, .t, .rmark])
        (Dn ++ [.d0, .d1, .t, .t, .f, .t, .rmark]) := by
      have hr : ({ lhs := [.t, .d0], rhs := [.d1, .t] } : Rule Sym) ∈ R' := hA _ (by decide)
      exact mkStep (Dn ++ [.d0]) [.t, .f, .t, .rmark] _ hr
        (by simp [List.append_assoc]) (by simp [List.append_assoc])
    have sr2_reach : LeftInfReach0 R' dtR true
        (state n) ⟨left15, Dn ++ [.d0, .d1, .t, .t, .f, .t, .rmark]⟩ := by
      have hp := (sr2_round.head_steps (sr2_push_Dn.trans sr2_push_d0)).tail sr2_swap
      have hr := leftInfReach0_of_stepsPlusWithDT hp
      simpa [state, Dn, shiftLeft_left15] using hr
    -- Sub-round 3: Dn ++ [d0, d1, t, t, f, t, >] -> Dn ++ [d0, d1, d2, f, t, t, f, t, >]
    have sr3_push_Dn : Steps R' (unfoldPrefix left15 4 ++ (Dn ++ [.d0, .d1, .t, .t, .f, .t, .rmark]))
        (Dn ++ blockB ++ [.d0, .d1, .t, .t, .f, .t, .rmark]) := by
      rw [unfoldPrefix_left15, ← List.append_assoc]
      exact ((steps_A_B_Dn n).append_right [.d0, .d1, .t, .t, .f, .t, .rmark]).mono hA
    have sr3_push_d01 : Steps R' (Dn ++ blockB ++ [.d0, .d1, .t, .t, .f, .t, .rmark])
        (Dn ++ [.d0, .d1, .t, .t] ++ blockB ++ [.f, .t, .rmark]) := by
      have h := (steps_A_B_d01.context Dn [.t, .t, .f, .t, .rmark]).mono hA
      simpa [blockB, List.append_assoc] using h
    have sr3_round : StepsPlusWithDT R' dtR true
        (Dn ++ [.d0, .d1, .t, .t] ++ blockB ++ [.f, .t, .rmark])
        (Dn ++ [.d0, .d1, .t, .t, .d0, .t, .f, .t, .rmark]) := by
      have h := hround.append_left (Dn ++ [.d0, .d1, .t, .t])
      simpa [R', dtR, List.append_assoc] using h
    have sr3_swap : Steps R' (Dn ++ [.d0, .d1, .t, .t, .d0, .t, .f, .t, .rmark])
        (Dn ++ [.d0, .d1, .d2, .f, .t, .t, .f, .t, .rmark]) := by
      have h := (steps_A_tt_d0.context (Dn ++ [.d0, .d1]) [.t, .f, .t, .rmark]).mono hA
      simpa [List.append_assoc] using h
    have sr3_reach : LeftInfReach0 R' dtR true
        ⟨left15, Dn ++ [.d0, .d1, .t, .t, .f, .t, .rmark]⟩
        ⟨left15, Dn ++ [.d0, .d1, .d2, .f, .t, .t, .f, .t, .rmark]⟩ := by
      have hp := (sr3_round.head_steps (sr3_push_Dn.trans sr3_push_d01)).trans_steps sr3_swap
      have hr := leftInfReach0_of_stepsPlusWithDT hp
      simpa [shiftLeft_left15] using hr
    -- Sub-round 4: Dn ++ [d0, d1, d2, f, t, t, f, t, >] -> Dn+1 ++ blockB ++ [f, t, >]
    have sr4_push_Dn : Steps R' (unfoldPrefix left15 4 ++ (Dn ++ [.d0, .d1, .d2, .f, .t, .t, .f, .t, .rmark]))
        (Dn ++ blockB ++ [.d0, .d1, .d2, .f, .t, .t, .f, .t, .rmark]) := by
      rw [unfoldPrefix_left15, ← List.append_assoc]
      exact ((steps_A_B_Dn n).append_right [.d0, .d1, .d2, .f, .t, .t, .f, .t, .rmark]).mono hA
    have sr4_push_d012 : Steps R' (Dn ++ blockB ++ [.d0, .d1, .d2, .f, .t, .t, .f, .t, .rmark])
        (Dn ++ [.d0, .d1, .d2, .f, .t, .t] ++ blockB ++ [.f, .t, .rmark]) := by
      have h := (steps_A_B_d012.context Dn [.f, .t, .t, .f, .t, .rmark]).mono hA
      simpa [blockB, List.append_assoc] using h
    have sr4_round : StepsPlusWithDT R' dtR true
        (Dn ++ [.d0, .d1, .d2, .f, .t, .t] ++ blockB ++ [.f, .t, .rmark])
        (Dn ++ [.d0, .d1, .d2, .f, .t, .t, .d0, .t, .f, .t, .rmark]) := by
      have h := hround.append_left (Dn ++ [.d0, .d1, .d2, .f, .t, .t])
      simpa [R', dtR, List.append_assoc] using h
    have sr4_swap : Steps R' (Dn ++ [.d0, .d1, .d2, .f, .t, .t, .d0, .t, .f, .t, .rmark])
        (repeatBlock blockD (n + 1) ++ blockB ++ [.f, .t, .rmark]) := by
      have h := (steps_A_ftt_d0.context (Dn ++ [.d0, .d1, .d2]) [.t, .f, .t, .rmark]).mono hA
      simpa [Dn, repeatBlock_succ_right, blockD, blockB, List.append_assoc] using h
    have sr4_reach : LeftInfReach0 R' dtR true
        ⟨left15, Dn ++ [.d0, .d1, .d2, .f, .t, .t, .f, .t, .rmark]⟩
        ⟨left15, repeatBlock blockD (n + 1) ++ blockB ++ [.f, .t, .rmark]⟩ := by
      have hp := (sr4_round.head_steps (sr4_push_Dn.trans sr4_push_d012)).trans_steps sr4_swap
      have hr := leftInfReach0_of_stepsPlusWithDT hp
      simpa [shiftLeft_left15] using hr
    -- Sub-round 1 (no unfold): Dn+1 ++ blockB ++ [f, t, >] -> Dn+1 ++ [d0, t, f, t, >] = state (n+1)
    have sr1_round : StepsPlusWithDT R' dtR true
        (unfoldPrefix left15 0 ++ (repeatBlock blockD (n + 1) ++ blockB ++ [.f, .t, .rmark]))
        (repeatBlock blockD (n + 1) ++ [.d0, .t, .f, .t, .rmark]) := by
      simpa [unfoldPrefix, List.append_assoc] using hround.append_left (repeatBlock blockD (n + 1))
    have sr1_reach : LeftInfReach0 R' dtR true
        ⟨left15, repeatBlock blockD (n + 1) ++ blockB ++ [.f, .t, .rmark]⟩
        (state (n + 1)) := by
      have hr := leftInfReach0_of_stepsPlusWithDT sr1_round
      simpa [state, shiftLeft_zero] using hr
    have hcomp := ((sr2_reach.trans sr3_reach).trans sr4_reach).trans sr1_reach
    simpa using hcomp
  exact leftInfInfinitelyManyDTAt_of_reach0_head hinit (leftInfInfinitelyManyDTAt_of_chain state hchain)

/-- `1/5` (`oneFifthPeriodic`) induces an infinite derivation with infinitely many `DT` steps
    in `TOdd8_no1_7_rules \ B_rules`. -/
theorem oneFifth_leftInf_TOdd8_no1_7 :
    LeftInfInfinitelyManyDTAt (srsDiff TOdd8_no1_7_rules B_rules) oneFifthPeriodic.toConfig :=
  oneFifth_leftInf_of_round TOdd8_no1_7_rules (by decide) round_TOdd8_no1_7

/-- `1/5` (`oneFifthPeriodic`) induces an infinite derivation with infinitely many `DT` steps
    in `T_rules \ B_rules`. -/
theorem oneFifth_leftInf_T :
    LeftInfInfinitelyManyDTAt (srsDiff T_rules B_rules) oneFifthPeriodic.toConfig :=
  oneFifth_leftInf_of_round T_rules (by decide) round_T

theorem not_leftInfSN_TOdd8_no1_7 : ¬ LeftInfSN TOdd8_no1_7_rules :=
  LeftInfInfinitelyManyDT.not_leftInfSN
    ⟨oneFifthPeriodic.toConfig, oneFifth_leftInf_TOdd8_no1_7.mono (srsDiff_sub TOdd8_no1_7_rules B_rules)⟩

/-! ## 5. Non-Vacuity on `A_rules` and Finite-Prefix Simulation -/

private theorem leftInfStep_elim {Sym : Type} {R : SRS Sym} {c1 c2 : LeftInfConfig Sym}
    (h : LeftInfStep R c1 c2) :
    ∃ k p_w q_w r, r ∈ R ∧
      unfoldPrefix c1.left k ++ c1.right = p_w ++ r.lhs ++ q_w ∧
      c2.left = shiftLeft c1.left k ∧
      c2.right = p_w ++ r.rhs ++ q_w := by
  cases h with
  | mk k left right p_w q_w r hr hmatch =>
    exact ⟨k, p_w, q_w, r, hr, hmatch, rfl, rfl⟩

/-- `A_rules` has no `.rmark` rules, so `LeftInfInfinitelyManyDT A_rules` is false.
    This demonstrates why `LeftInfInfinitelyManyDT (R \ B_rules)` is non-vacuous. -/
theorem not_leftInfInfinitelyManyDT_A_rules : ¬ LeftInfInfinitelyManyDT A_rules := by
  rintro ⟨c0, f, _, _, hdt⟩
  obtain ⟨i, _, hi⟩ := hdt 0
  obtain ⟨_, _, _, r, hr, _⟩ := leftInfStep_elim hi
  have hnil : dtPart A_rules = [] := by decide
  rw [hnil] at hr
  cases hr

/-- Finite derivation from `s0` to `s1` in `R` using `K` strict steps in `R_strict`. -/
inductive StepsCount {Sym : Type} (R_strict R : SRS Sym) : Nat → List Sym → List Sym → Prop where
  | refl (s : List Sym) : StepsCount R_strict R 0 s s
  | step_weak {K : Nat} {s t u : List Sym} :
      StepsCount R_strict R K s t → Step R t u → StepsCount R_strict R K s u
  | step_strict {K : Nat} {s t u : List Sym} :
      StepsCount R_strict R K s t → Step R t u → Step R_strict t u →
      StepsCount R_strict R (K + 1) s u

/-- Finite prefix `[.lmark] ++ block^N ++ tail` of a periodic left-infinite word. -/
def finitePrefix (p : PeriodicLeftInf Sym) (N : Nat) : List Sym :=
  [.lmark] ++ repeatBlock p.block N ++ p.tail

private def dtSeqOf (nextDT : Nat → Nat) : Nat → Nat
  | 0 => nextDT 0
  | j + 1 => nextDT (dtSeqOf nextDT j + 1)

private def endIdxOf (dtSeq : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => dtSeq m + 1

private def mOf (k_of : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => mOf k_of t + k_of t

private def countOfFn (isDT : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => countOfFn isDT t + if isDT t then 1 else 0

private theorem mOf_mono (k_of : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    mOf k_of a ≤ mOf k_of b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact Nat.le_refl _
    · have := ih (by omega); simp only [mOf]; omega

private theorem countOfFn_mono (isDT : Nat → Bool) {a b : Nat} (hab : a ≤ b) :
    countOfFn isDT a ≤ countOfFn isDT b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact Nat.le_refl _
    · have := ih (by omega)
      simp only [countOfFn]
      exact Nat.le_trans this (Nat.le_add_right _ _)

/-- Finite-prefix simulation: if `R'` admits a `LeftInfInfinitelyManyDTAt` derivation starting
    at `p.toConfigWith fb` (with `p.block ≠ []`), then for every `K : Nat` there exists `N`
    and a finite `R'`-derivation from `finitePrefix p N` using at least `K` steps of `dtPart R'`. -/
theorem finitePrefix_sim_of_leftInf {R' : SRS Sym} {p : PeriodicLeftInf Sym}
    (hblock : p.block ≠ []) (fb : Sym)
    (hinf : LeftInfInfinitelyManyDTAt R' (p.toConfigWith fb)) (K : Nat) :
    ∃ N : Nat, ∃ u : List Sym, ∃ count : Nat,
      K ≤ count ∧ StepsCount (dtPart R') R' count (finitePrefix p N) u := by
  rcases hinf with ⟨f, hf0, hfstep, hdt⟩
  let nextDT : Nat → Nat := fun m => Classical.choose (hdt m)
  have hnextDT_ge : ∀ m, m ≤ nextDT m := fun m => (Classical.choose_spec (hdt m)).1
  have hnextDT_step : ∀ m, LeftInfStep (dtPart R') (f (nextDT m)) (f (nextDT m + 1)) :=
    fun m => (Classical.choose_spec (hdt m)).2
  let dtSeq : Nat → Nat := dtSeqOf nextDT
  have hdtSeq_mono : ∀ j1 j2, j1 < j2 → dtSeq j1 < dtSeq j2 := by
    intro j1 j2 hlt
    induction j2 with
    | zero => omega
    | succ j2' ih =>
      have hle : dtSeq j2' < dtSeq (j2' + 1) := by
        have := hnextDT_ge (dtSeq j2' + 1)
        change dtSeq j2' < nextDT (dtSeq j2' + 1)
        omega
      by_cases heq : j1 = j2'
      · subst heq; exact hle
      · exact Nat.lt_trans (ih (by omega)) hle
  have hdtSeq_step : ∀ j, LeftInfStep (dtPart R') (f (dtSeq j)) (f (dtSeq j + 1)) := by
    intro j
    cases j with
    | zero => exact hnextDT_step 0
    | succ j' => exact hnextDT_step (dtSeq j' + 1)
  let T := endIdxOf dtSeq K
  let isDT : Nat → Bool := fun i =>
    (List.range K).any (fun j => decide (dtSeq j = i))
  have hisDT_iff : ∀ i, isDT i = true ↔ ∃ j < K, dtSeq j = i := by
    intro i
    simp [isDT, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  have hstep_all : ∀ i, ∃ k p_w q_w r, r ∈ R' ∧
      (isDT i = true → r ∈ dtPart R') ∧
      unfoldPrefix (f i).left k ++ (f i).right = p_w ++ r.lhs ++ q_w ∧
      (f (i + 1)).left = shiftLeft (f i).left k ∧
      (f (i + 1)).right = p_w ++ r.rhs ++ q_w := by
    intro i
    by_cases hdi : isDT i = true
    · obtain ⟨j, _, hjeq⟩ := (hisDT_iff i).mp hdi
      have hs := hdtSeq_step j
      rw [hjeq] at hs
      obtain ⟨k, p_w, q_w, r, hr, hmatch, hl, hrgt⟩ := leftInfStep_elim hs
      exact ⟨k, p_w, q_w, r, dtPart_sub R' r hr, (fun _ => hr), hmatch, hl, hrgt⟩
    · obtain ⟨k, p_w, q_w, r, hr, hmatch, hl, hrgt⟩ := leftInfStep_elim (hfstep i)
      exact ⟨k, p_w, q_w, r, hr, (fun htrue => False.elim (hdi htrue)), hmatch, hl, hrgt⟩
  let k_of : Nat → Nat := fun i => Classical.choose (hstep_all i)
  let M := mOf k_of T
  let N := M + 1
  have hLpos : 0 < p.block.length := List.length_pos.mpr hblock
  have hMN : M ≤ N * p.block.length := by
    have h1 : N ≤ N * p.block.length := Nat.le_mul_of_pos_right N hLpos
    omega
  let rem : Nat → Nat := fun t => N * p.block.length - mOf k_of t
  let s : Nat → List Sym := fun t =>
    [.lmark] ++ unfoldPrefix (f t).left (rem t) ++ (f t).right
  have hs0 : s 0 = finitePrefix p N := by
    have hm0 : mOf k_of 0 = 0 := rfl
    have hrem0 : rem 0 = N * p.block.length := by simp [rem, hm0]
    simp only [s, hrem0, hf0, PeriodicLeftInf.toConfigWith]
    rw [unfoldPrefix_periodicLeft_mul p.block fb hblock N]
    rfl
  have hsteps : ∀ t ≤ T, StepsCount (dtPart R') R' (countOfFn isDT t) (s 0) (s t) := by
    intro t ht
    induction t with
    | zero => exact StepsCount.refl (s 0)
    | succ t ih =>
      have ih_t := ih (Nat.le_of_succ_le ht)
      have hMt : mOf k_of (t + 1) ≤ N * p.block.length :=
        Nat.le_trans (mOf_mono k_of ht) hMN
      have hM_step : mOf k_of (t + 1) = mOf k_of t + k_of t := rfl
      have hrem_eq : rem t = rem (t + 1) + k_of t := by
        simp only [rem, hM_step] at hMt ⊢
        omega
      have hspec := Classical.choose_spec (hstep_all t)
      obtain ⟨p_w, q_w, r, hrR, hrDT, hmatch, hleft1, hright1⟩ := hspec
      have hs_t_eq : s t = ([.lmark] ++ unfoldPrefix (f (t + 1)).left (rem (t + 1)) ++ p_w) ++ r.lhs ++ q_w := by
        simp only [s]
        rw [hrem_eq, unfoldPrefix_add, ← hleft1]
        have hassoc1 : [Sym.lmark] ++ (unfoldPrefix (f (t + 1)).left (rem (t + 1)) ++ unfoldPrefix (f t).left (k_of t)) ++ (f t).right =
            [Sym.lmark] ++ unfoldPrefix (f (t + 1)).left (rem (t + 1)) ++ (unfoldPrefix (f t).left (k_of t) ++ (f t).right) := by
          simp [List.append_assoc]
        rw [hassoc1, hmatch]
        simp [List.append_assoc]
      have hs_t1_eq : s (t + 1) = ([.lmark] ++ unfoldPrefix (f (t + 1)).left (rem (t + 1)) ++ p_w) ++ r.rhs ++ q_w := by
        simp only [s, hright1, List.append_assoc]
      have hstepR : Step R' (s t) (s (t + 1)) := by
        rw [hs_t_eq, hs_t1_eq]
        exact Step.mk ([.lmark] ++ unfoldPrefix (f (t + 1)).left (rem (t + 1)) ++ p_w) q_w r hrR
      by_cases hdi : isDT t = true
      · have hstepDT : Step (dtPart R') (s t) (s (t + 1)) := by
          rw [hs_t_eq, hs_t1_eq]
          exact Step.mk ([.lmark] ++ unfoldPrefix (f (t + 1)).left (rem (t + 1)) ++ p_w) q_w r (hrDT hdi)
        have hc : countOfFn isDT (t + 1) = countOfFn isDT t + 1 := by simp [countOfFn, hdi]
        rw [hc]
        exact StepsCount.step_strict ih_t hstepR hstepDT
      · have hdi_false : isDT t = false := Bool.eq_false_iff.mpr hdi
        have hc : countOfFn isDT (t + 1) = countOfFn isDT t := by simp [countOfFn, hdi_false]
        rw [hc]
        exact StepsCount.step_weak ih_t hstepR
  have hcount_ge : ∀ m ≤ K, m ≤ countOfFn isDT (endIdxOf dtSeq m) := by
    intro m hm
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ihm =>
      have ihm' := ihm (Nat.le_of_succ_le hm)
      have hge_idx : endIdxOf dtSeq m ≤ dtSeq m := by
        cases m with
        | zero => simp [endIdxOf]
        | succ m' =>
          change dtSeq m' + 1 ≤ dtSeq (m' + 1)
          exact hdtSeq_mono m' (m' + 1) (Nat.lt_succ_self _)
      have hmono := countOfFn_mono isDT hge_idx
      have hdt_m : isDT (dtSeq m) = true := (hisDT_iff (dtSeq m)).mpr ⟨m, hm, rfl⟩
      have hstep_m : countOfFn isDT (endIdxOf dtSeq (m + 1)) = countOfFn isDT (dtSeq m) + 1 := by
        simp [endIdxOf, countOfFn, hdt_m]
      omega
  refine ⟨N, s T, countOfFn isDT T, hcount_ge K (Nat.le_refl K), ?_⟩
  rw [← hs0]
  exact hsteps T (Nat.le_refl T)

/-! ## 6. Matrix-Interpretation Drop Bounds & `lmark`-Necessity Theorems -/

private def ShapeNatL (d : Nat) (M : List (List Nat)) (v : List Nat) : Prop :=
  M.length = d ∧ (∀ r ∈ M, r.length = d) ∧ v.length = d

private theorem shapeNatL_of_check {d : Nat} {M : List (List Nat)} {v : List Nat}
    (h : checkShapeNat d M v = true) : ShapeNatL d M v := by
  unfold checkShapeNat at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun r hr => h.1.2 r hr, h.2⟩

private theorem vecAdd_len {u v : List Nat} {d : Nat}
    (hu : u.length = d) (hv : v.length = d) : (vecAdd u v).length = d := by
  induction u generalizing v d with
  | nil =>
    cases v with
    | nil => simpa [vecAdd] using hu
    | cons _ _ => simp at hu hv; omega
  | cons a as ih =>
    cases v with
    | nil => simp at hu hv; omega
    | cons b bs =>
      cases d with
      | zero => simp at hu
      | succ d' =>
        have hu' : as.length = d' := by simp at hu; omega
        have hv' : bs.length = d' := by simp at hv; omega
        simp [vecAdd, ih hu' hv']

private theorem zeroVec_len (d : Nat) : (zeroVec d).length = d := by
  simp [zeroVec]

private theorem rowMatMul_len (d : Nat) (r : List Nat) (B : List (List Nat))
    (hB : ∀ row ∈ B, row.length = d) : (rowMatMul d r B).length = d := by
  induction r generalizing B with
  | nil => simp [rowMatMul, zeroVec_len]
  | cons c cs ih =>
    cases B with
    | nil => simp [rowMatMul, zeroVec_len]
    | cons row rows =>
      simp only [rowMatMul]
      apply vecAdd_len
      · simp [scaleVec, hB row (by simp)]
      · exact ih rows (fun r' hr' => hB r' (by simp [hr']))

private theorem shapeNatL_idMat (d : Nat) : ShapeNatL d (idMat d) (zeroVec d) := by
  refine ⟨?_, ?_, zeroVec_len d⟩
  · induction d with
    | zero => simp [idMat]
    | succ d ih => simp [idMat, ih]
  · induction d with
    | zero => simp [idMat]
    | succ d ih =>
      intro r hr
      simp only [idMat, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨r', hr', rfl⟩
      · simp [zeroVec_len]
      · simp [ih r' hr']

private theorem shapeNatL_compose {d : Nat} {M1 M2 : List (List Nat)} {v1 v2 : List Nat}
    (h1 : ShapeNatL d M1 v1) (h2 : ShapeNatL d M2 v2) :
    ShapeNatL d (composeNatAffine d (M1, v1) (M2, v2)).1
                (composeNatAffine d (M1, v1) (M2, v2)).2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [composeNatAffine, matMul, h1.1]
  · intro r hr
    simp only [composeNatAffine, matMul, List.mem_map] at hr
    rcases hr with ⟨row, _, rfl⟩
    exact rowMatMul_len d row M2 h2.2.1
  · simp only [composeNatAffine]
    apply vecAdd_len
    · simp [matVecMul, h1.1]
    · exact h1.2.2

private theorem shapeNatL_evalNatAffine {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNatL cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) :
    ShapeNatL cert.dim (evalNatAffine cert s).1 (evalNatAffine cert s).2 := by
  match s with
  | [] => exact shapeNatL_idMat cert.dim
  | [σ] => exact hall σ
  | σ :: τ :: rest =>
    exact shapeNatL_compose (hall σ) (shapeNatL_evalNatAffine cert hall (τ :: rest))

private theorem dotProd_zeroVecL (d : Nat) (x : List Nat) : dotProd (zeroVec d) x = 0 := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    cases x with
    | nil => rfl
    | cons a as =>
      change 0 * a + dotProd (zeroVec d) as = 0
      rw [ih as]
      simp

private theorem vecAdd_zeroVecL (u : List Nat) : vecAdd u (zeroVec u.length) = u := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    change (a + 0) :: vecAdd as (zeroVec as.length) = a :: as
    rw [ih]
    simp

private theorem dotProd_vecAdd_leftL {u w x : List Nat} (huw : u.length = w.length) :
    dotProd (vecAdd u w) x = dotProd u x + dotProd w x := by
  induction u generalizing w x with
  | nil =>
    cases w with
    | nil => simp [vecAdd, dotProd]
    | cons _ _ => simp at huw
  | cons a as ih =>
    cases w with
    | nil => simp at huw
    | cons b bs =>
      cases x with
      | nil => simp [vecAdd, dotProd]
      | cons c cs =>
        have huw' : as.length = bs.length := by simp at huw; omega
        simp only [vecAdd, dotProd, ih huw']
        rw [Nat.add_mul]
        omega

private theorem dotProd_vecAdd_rightL {r u w : List Nat} (huw : u.length = w.length) :
    dotProd r (vecAdd u w) = dotProd r u + dotProd r w := by
  induction r generalizing u w with
  | nil => simp [dotProd]
  | cons a as ih =>
    cases u with
    | nil =>
      cases w with
      | nil => simp [vecAdd, dotProd]
      | cons _ _ => simp at huw
    | cons b bs =>
      cases w with
      | nil => simp at huw
      | cons c cs =>
        have huw' : bs.length = cs.length := by simp at huw; omega
        simp only [vecAdd, dotProd, ih huw']
        rw [Nat.mul_add]
        omega

private theorem dotProd_scaleVecL (c : Nat) (r x : List Nat) :
    dotProd (scaleVec c r) x = c * dotProd r x := by
  induction r generalizing x with
  | nil => simp [scaleVec, dotProd]
  | cons a as ih =>
    cases x with
    | nil => simp [scaleVec, dotProd]
    | cons b bs =>
      simp only [scaleVec, List.map_cons, dotProd]
      rw [← scaleVec, ih bs, Nat.mul_add, Nat.mul_assoc]

private theorem vecAdd_assocL (u v w : List Nat) :
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) := by
  induction u generalizing v w with
  | nil => simp [vecAdd]
  | cons a as ih =>
    cases v with
    | nil => simp [vecAdd]
    | cons b bs =>
      cases w with
      | nil => simp [vecAdd]
      | cons c cs => simp [vecAdd, Nat.add_assoc, ih bs cs]

private theorem matVecMul_idMatL (d : Nat) (x : List Nat) (hx : x.length = d) :
    matVecMul (idMat d) x = x := by
  induction d generalizing x with
  | zero =>
    cases x with
    | nil => rfl
    | cons _ _ => simp at hx
  | succ d ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
      have hx' : as.length = d := by simp at hx; omega
      simp only [idMat, matVecMul, List.map_cons, List.map_map, Function.comp_def]
      congr 1
      · simp [dotProd, dotProd_zeroVecL]
      · have : (List.map (fun x => dotProd (0 :: x) (a :: as)) (idMat d)) =
            matVecMul (idMat d) as := by
          simp [matVecMul, dotProd]
        rw [this]
        exact ih as hx'

private theorem matVecMul_vecAddL {M : List (List Nat)} {u w : List Nat}
    (huw : u.length = w.length) :
    matVecMul M (vecAdd u w) = vecAdd (matVecMul M u) (matVecMul M w) := by
  induction M with
  | nil => simp [matVecMul, vecAdd]
  | cons row rows ih =>
    change dotProd row (vecAdd u w) :: matVecMul rows (vecAdd u w) =
      (dotProd row u + dotProd row w) :: vecAdd (matVecMul rows u) (matVecMul rows w)
    rw [dotProd_vecAdd_rightL huw, ih]

private theorem dotProd_rowMatMulL (d : Nat) (r : List Nat) (B : List (List Nat))
    (x : List Nat) (hB : ∀ row ∈ B, row.length = d) :
    dotProd (rowMatMul d r B) x = dotProd r (matVecMul B x) := by
  induction r generalizing B with
  | nil => simp [rowMatMul, dotProd_zeroVecL, dotProd]
  | cons c cs ih =>
    cases B with
    | nil => simp [rowMatMul, dotProd_zeroVecL, matVecMul, dotProd]
    | cons row rows =>
      simp only [rowMatMul, matVecMul, List.map_cons, dotProd]
      have hlen : (scaleVec c row).length = (rowMatMul d cs rows).length := by
        simp [scaleVec, hB row (by simp), rowMatMul_len d cs rows (fun r' hr' => hB r' (by simp [hr']))]
      rw [dotProd_vecAdd_leftL hlen, dotProd_scaleVecL, ih rows (fun r' hr' => hB r' (by simp [hr']))]
      rfl

private theorem matVecMul_matMulL (d : Nat) (A B : List (List Nat)) (x : List Nat)
    (hB : ∀ row ∈ B, row.length = d) :
    matVecMul (matMul d A B) x = matVecMul A (matVecMul B x) := by
  induction A with
  | nil => simp [matMul, matVecMul]
  | cons row rows ih =>
    change dotProd (rowMatMul d row B) x :: matVecMul (matMul d rows B) x =
      dotProd row (matVecMul B x) :: matVecMul rows (matVecMul B x)
    rw [dotProd_rowMatMulL d row B x hB, ih]

private theorem applyNatAffine_composeL {d : Nat} {M1 M2 : List (List Nat)} {v1 v2 x : List Nat}
    (h2 : ShapeNatL d M2 v2) :
    applyNatAffine (composeNatAffine d (M1, v1) (M2, v2)) x =
      applyNatAffine (M1, v1) (applyNatAffine (M2, v2) x) := by
  simp only [applyNatAffine, composeNatAffine]
  rw [matVecMul_matMulL d M1 M2 x h2.2.1]
  have hlen : (matVecMul M2 x).length = v2.length := by
    simp [matVecMul, h2.1, h2.2.2]
  rw [matVecMul_vecAddL hlen, vecAdd_assocL]

private theorem evalNatStr_lengthL {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNatL cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) {x : List Nat} (hx : x.length = cert.dim) :
    (evalNatStr cert s x).length = cert.dim := by
  induction s with
  | nil => simpa [evalNatStr] using hx
  | cons σ rest _ =>
    simp only [evalNatStr, List.foldr_cons]
    apply vecAdd_len
    · simp [matVecMul, (hall σ).1]
    · exact (hall σ).2.2

private theorem applyNatAffine_evalNatAffineL {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNatL cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (s : List Sym) {x : List Nat} (hx : x.length = cert.dim) :
    applyNatAffine (evalNatAffine cert s) x = evalNatStr cert s x := by
  match s with
  | [] =>
    simp only [evalNatAffine, applyNatAffine, evalNatStr, List.foldr_nil]
    rw [matVecMul_idMatL cert.dim x hx, ← hx, vecAdd_zeroVecL]
  | [σ] => rfl
  | σ :: τ :: rest =>
    have h2 : ShapeNatL cert.dim (evalNatAffine cert (τ :: rest)).1
        (evalNatAffine cert (τ :: rest)).2 :=
      shapeNatL_evalNatAffine cert hall (τ :: rest)
    have ih := applyNatAffine_evalNatAffineL cert hall (τ :: rest) hx
    simp only [evalNatAffine]
    rw [applyNatAffine_composeL h2, ih]
    rfl

private theorem evalNatStr_appendL {Sym : Type} (cert : NatRuleCert Sym)
    (p q : List Sym) (x : List Nat) :
    evalNatStr cert (p ++ q) x = evalNatStr cert p (evalNatStr cert q x) := by
  simp [evalNatStr, List.foldr_append]

private theorem natVecLe_reflL (u : List Nat) : natVecLe u u = true := by
  induction u with
  | nil => rfl
  | cons a as ih => simp [natVecLe, ih]

private theorem dotProd_mono_leftL {r1 r2 : List Nat} (x : List Nat)
    (h : natVecLe r1 r2 = true) :
    dotProd r1 x ≤ dotProd r2 x := by
  induction r1 generalizing r2 x with
  | nil =>
    cases r2 with
    | nil => simp [dotProd]
    | cons _ _ => simp [natVecLe] at h
  | cons a as ih =>
    cases r2 with
    | nil => simp [natVecLe] at h
    | cons b bs =>
      simp only [natVecLe, Bool.and_eq_true, decide_eq_true_eq] at h
      cases x with
      | nil => simp [dotProd]
      | cons c cs =>
        simp only [dotProd]
        exact Nat.add_le_add (Nat.mul_le_mul_right c h.1) (ih cs h.2)

private theorem dotProd_mono_rightL {r u v : List Nat} (h : natVecLe u v = true) :
    dotProd r u ≤ dotProd r v := by
  induction r generalizing u v with
  | nil => simp [dotProd]
  | cons a as ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [dotProd]
      | cons _ _ => simp [natVecLe] at h
    | cons b bs =>
      cases v with
      | nil => simp [natVecLe] at h
      | cons c cs =>
        simp only [natVecLe, Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [dotProd]
        exact Nat.add_le_add (Nat.mul_le_mul_left a h.1) (ih h.2)

private theorem natVecLe_vecAddL {u1 u2 v1 v2 : List Nat}
    (hu : natVecLe u1 u2 = true) (hv : natVecLe v1 v2 = true) :
    natVecLe (vecAdd u1 v1) (vecAdd u2 v2) = true := by
  induction u1 generalizing u2 v1 v2 with
  | nil =>
    cases u2 with
    | nil => simp [vecAdd, natVecLe]
    | cons _ _ => simp [natVecLe] at hu
  | cons a as ih =>
    cases u2 with
    | nil => simp [natVecLe] at hu
    | cons b bs =>
      cases v1 with
      | nil =>
        cases v2 with
        | nil => simp [vecAdd, natVecLe]
        | cons _ _ => simp [natVecLe] at hv
      | cons c cs =>
        cases v2 with
        | nil => simp [natVecLe] at hv
        | cons d ds =>
          simp only [natVecLe, Bool.and_eq_true, decide_eq_true_eq] at hu hv
          simp only [vecAdd, natVecLe, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨Nat.add_le_add hu.1 hv.1, ih hu.2 hv.2⟩

private theorem natVecLe_matVecMul_leftL {M1 M2 : List (List Nat)} {x : List Nat}
    (hM : natMatLe M1 M2 = true) :
    natVecLe (matVecMul M1 x) (matVecMul M2 x) = true := by
  induction M1 generalizing M2 with
  | nil =>
    cases M2 with
    | nil => simp [matVecMul, natVecLe]
    | cons _ _ => simp [natMatLe] at hM
  | cons r1 rs1 ih =>
    cases M2 with
    | nil => simp [natMatLe] at hM
    | cons r2 rs2 =>
      simp only [natMatLe, Bool.and_eq_true] at hM
      simp only [matVecMul, List.map_cons, natVecLe, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨dotProd_mono_leftL x hM.1, ih hM.2⟩

private theorem natVecLe_matVecMul_rightL {M : List (List Nat)} {u v : List Nat}
    (huv : natVecLe u v = true) :
    natVecLe (matVecMul M u) (matVecMul M v) = true := by
  induction M with
  | nil => simp [matVecMul, natVecLe]
  | cons row rows ih =>
    simp only [matVecMul, List.map_cons, natVecLe, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨dotProd_mono_rightL huv, ih⟩

private theorem natVecLe_of_strictGtL {u v : List Nat} (h : natVecStrictGt u v = true) :
    natVecLe v u = true := by
  cases u with
  | nil => simp [natVecStrictGt] at h
  | cons a as =>
    cases v with
    | nil => simp [natVecStrictGt] at h
    | cons b bs =>
      simp only [natVecStrictGt, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [natVecLe, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.le_of_lt h.1, h.2⟩

private theorem natMatLe_lengthL {M1 M2 : List (List Nat)} (h : natMatLe M1 M2 = true) :
    M1.length = M2.length := by
  induction M1 generalizing M2 with
  | nil =>
    cases M2 with
    | nil => rfl
    | cons _ _ => simp [natMatLe] at h
  | cons r1 rs1 ih =>
    cases M2 with
    | nil => simp [natMatLe] at h
    | cons r2 rs2 =>
      simp only [natMatLe, Bool.and_eq_true] at h
      simp [ih h.2]

private theorem natVecStrictGt_add_leftL {u1 u2 v1 v2 : List Nat}
    (hu1 : u1 ≠ []) (hu : natVecLe u1 u2 = true) (hv : natVecStrictGt v2 v1 = true) :
    natVecStrictGt (vecAdd u2 v2) (vecAdd u1 v1) = true := by
  cases u1 with
  | nil => exact False.elim (hu1 rfl)
  | cons a1 as1 =>
    cases u2 with
    | nil => simp [natVecLe] at hu
    | cons a2 as2 =>
      cases v1 with
      | nil => simp [natVecStrictGt] at hv
      | cons b1 bs1 =>
        cases v2 with
        | nil => simp [natVecStrictGt] at hv
        | cons b2 bs2 =>
          simp only [natVecLe, Bool.and_eq_true, decide_eq_true_eq] at hu
          simp only [natVecStrictGt, Bool.and_eq_true, decide_eq_true_eq] at hv
          simp only [vecAdd, natVecStrictGt, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨Nat.add_lt_add_of_le_of_lt hu.1 hv.1, natVecLe_vecAddL hu.2 hv.2⟩

private theorem natVecStrictGt_add_rightL {u1 u2 v1 v2 : List Nat}
    (hv1 : v1 ≠ []) (hu : natVecStrictGt u2 u1 = true) (hv : natVecLe v1 v2 = true) :
    natVecStrictGt (vecAdd u2 v2) (vecAdd u1 v1) = true := by
  cases u1 with
  | nil => simp [natVecStrictGt] at hu
  | cons a1 as1 =>
    cases u2 with
    | nil => simp [natVecStrictGt] at hu
    | cons a2 as2 =>
      cases v1 with
      | nil => exact False.elim (hv1 rfl)
      | cons b1 bs1 =>
        cases v2 with
        | nil => simp [natVecLe] at hv
        | cons b2 bs2 =>
          simp only [natVecStrictGt, Bool.and_eq_true, decide_eq_true_eq] at hu
          simp only [natVecLe, Bool.and_eq_true, decide_eq_true_eq] at hv
          simp only [vecAdd, natVecStrictGt, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨Nat.add_lt_add_of_lt_of_le hu.1 hv.1, natVecLe_vecAddL hu.2 hv.2⟩

private theorem natVecStrictGt_matVecMulL {M : List (List Nat)} {u v : List Nat}
    (hm : natTopLeftGeOne M = true) (huv : natVecStrictGt u v = true) :
    natVecStrictGt (matVecMul M u) (matVecMul M v) = true := by
  cases M with
  | nil => simp [natTopLeftGeOne] at hm
  | cons r0 rs =>
    cases r0 with
    | nil => simp [natTopLeftGeOne] at hm
    | cons m00 m0s =>
      cases u with
      | nil => simp [natVecStrictGt] at huv
      | cons u0 us =>
        cases v with
        | nil => simp [natVecStrictGt] at huv
        | cons v0 vs =>
          simp only [natTopLeftGeOne, decide_eq_true_eq] at hm
          simp only [natVecStrictGt, Bool.and_eq_true, decide_eq_true_eq] at huv
          simp only [matVecMul, List.map_cons, dotProd]
          simp only [natVecStrictGt, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · have hmul : m00 * v0 < m00 * u0 := Nat.mul_lt_mul_of_pos_left huv.1 hm
            have htail : dotProd m0s vs ≤ dotProd m0s us := dotProd_mono_rightL huv.2
            omega
          · exact natVecLe_matVecMul_rightL (natVecLe_of_strictGtL (by
              simp [natVecStrictGt, huv.1, huv.2]))

private theorem evalNatStr_mono_weakL {Sym : Type} (cert : NatRuleCert Sym)
    (p : List Sym) {u v : List Nat} (huv : natVecLe u v = true) :
    natVecLe (evalNatStr cert p u) (evalNatStr cert p v) = true := by
  induction p with
  | nil => exact huv
  | cons σ rest ih =>
    simp only [evalNatStr, List.foldr_cons]
    exact natVecLe_vecAddL (natVecLe_matVecMul_rightL ih) (natVecLe_reflL _)

private theorem evalNatStr_mono_strictL {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNatL cert.dim (cert.interp σ).1 (cert.interp σ).2)
    (hmono : ∀ σ : Sym, natTopLeftGeOne (cert.interp σ).1 = true)
    (p : List Sym) {u v : List Nat} (huv : natVecStrictGt u v = true) :
    natVecStrictGt (evalNatStr cert p u) (evalNatStr cert p v) = true := by
  induction p with
  | nil => exact huv
  | cons σ rest ih =>
    simp only [evalNatStr, List.foldr_cons]
    have hvne : (cert.interp σ).2 ≠ [] := by
      have hm := hmono σ
      have hlen : (cert.interp σ).2.length = (cert.interp σ).1.length := by
        rw [(hall σ).2.2, (hall σ).1]
      cases hm_eq : (cert.interp σ).1 with
      | nil => rw [hm_eq] at hm; simp [natTopLeftGeOne] at hm
      | cons _ _ =>
        intro hnil
        rw [hnil, hm_eq] at hlen
        simp at hlen
    exact natVecStrictGt_add_rightL hvne (natVecStrictGt_matVecMulL (hmono σ) ih) (natVecLe_reflL _)

private theorem evalNatStr_rule_weakL {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNatL cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {r : Rule Sym} (hr : checkNatRuleWeak cert r = true)
    {x : List Nat} (hx : x.length = cert.dim) :
    natVecLe (evalNatStr cert r.rhs x) (evalNatStr cert r.lhs x) = true := by
  unfold checkNatRuleWeak at hr
  simp only [Bool.and_eq_true] at hr
  rw [← applyNatAffine_evalNatAffineL cert hall r.rhs hx,
      ← applyNatAffine_evalNatAffineL cert hall r.lhs hx]
  exact natVecLe_vecAddL (natVecLe_matVecMul_leftL hr.1) hr.2

private theorem evalNatStr_rule_strictL {Sym : Type} (cert : NatRuleCert Sym)
    (hall : ∀ σ : Sym, ShapeNatL cert.dim (cert.interp σ).1 (cert.interp σ).2)
    {r : Rule Sym} (hr : checkNatRuleStrict cert r = true)
    {x : List Nat} (hx : x.length = cert.dim) :
    natVecStrictGt (evalNatStr cert r.lhs x) (evalNatStr cert r.rhs x) = true := by
  unfold checkNatRuleStrict at hr
  simp only [Bool.and_eq_true] at hr
  rw [← applyNatAffine_evalNatAffineL cert hall r.lhs hx,
      ← applyNatAffine_evalNatAffineL cert hall r.rhs hx]
  have hmr_ne : matVecMul (evalNatAffine cert r.rhs).1 x ≠ [] := by
    have hml_len := (shapeNatL_evalNatAffine cert hall r.lhs).1
    have hvl_len := (shapeNatL_evalNatAffine cert hall r.lhs).2.2
    have hml_mr := natMatLe_lengthL hr.1
    have hvl_ne : (evalNatAffine cert r.lhs).2 ≠ [] := by
      cases hv_eq : (evalNatAffine cert r.lhs).2 with
      | nil => have hgt := hr.2; rw [hv_eq] at hgt; simp [natVecStrictGt] at hgt
      | cons _ _ => simp
    intro hnil
    have hmr_len : (evalNatAffine cert r.rhs).1.length = 0 := by
      have := congrArg List.length hnil
      simp only [matVecMul, List.length_map, List.length_nil] at this
      exact this
    rw [hml_mr, hml_len, ← hvl_len] at hmr_len
    exact hvl_ne (List.length_eq_zero.mp hmr_len)
  exact natVecStrictGt_add_leftL hmr_ne (natVecLe_matVecMul_leftL hr.1) hr.2

private theorem natVecLe_head_leL {u v : List Nat} (h : natVecLe u v = true) :
    u.head! ≤ v.head! := by
  cases u with
  | nil => cases v <;> simp [natVecLe] at h ⊢
  | cons a _ =>
    cases v with
    | nil => simp [natVecLe] at h
    | cons b _ =>
      simp only [natVecLe, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1

private theorem natVecStrictGt_head_ltL {u v : List Nat} (h : natVecStrictGt u v = true) :
    v.head! < u.head! := by
  cases u with
  | nil => simp [natVecStrictGt] at h
  | cons a _ =>
    cases v with
    | nil => simp [natVecStrictGt] at h
    | cons b _ =>
      simp only [natVecStrictGt, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1

theorem nat_rel_stepsCount_bound {Sym : Type} (cert : NatRuleCert Sym) (syms : List Sym)
    (R1 R2 R_all : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (hchk : checkNatRel cert syms R1 R2 = true)
    (hcov : ∀ r ∈ R_all, r ∈ R1 ∨ r ∈ R2)
    {K : Nat} {s0 s1 : List Sym}
    (hsteps : StepsCount R1 R_all K s0 s1) :
    K + (evalNatStr cert s1 (zeroVec cert.dim)).head! ≤
      (evalNatStr cert s0 (zeroVec cert.dim)).head! := by
  unfold checkNatRel natExtendedMonotone at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨⟨_, hsyms⟩, hR1⟩, hR2⟩ := hchk
  have hshape : ∀ σ : Sym, ShapeNatL cert.dim (cert.interp σ).1 (cert.interp σ).2 :=
    fun σ => shapeNatL_of_check (hsyms σ (h_all σ)).1
  have htl : ∀ σ : Sym, natTopLeftGeOne (cert.interp σ).1 = true :=
    fun σ => (hsyms σ (h_all σ)).2
  let x0 := zeroVec cert.dim
  have hx0 : x0.length = cert.dim := zeroVec_len cert.dim
  induction hsteps with
  | refl s => simp
  | @step_weak K' s t u _ htu ih =>
    rcases step_iff.mp htu with ⟨p, q, r, hr, rfl, rfl⟩
    have hy : (evalNatStr cert q x0).length = cert.dim := evalNatStr_lengthL cert hshape q hx0
    have hle : (evalNatStr cert (p ++ r.rhs ++ q) x0).head! ≤
        (evalNatStr cert (p ++ r.lhs ++ q) x0).head! := by
      rcases hcov r hr with hr1 | hr2
      · have hgt := evalNatStr_rule_strictL cert hshape (hR1 r hr1) hy
        have hgt' := evalNatStr_mono_strictL cert hshape htl p hgt
        simp only [List.append_assoc, evalNatStr_appendL]
        exact Nat.le_of_lt (natVecStrictGt_head_ltL hgt')
      · have hle_r := evalNatStr_rule_weakL cert hshape (hR2 r hr2) hy
        have hle_r' := evalNatStr_mono_weakL cert p hle_r
        simp only [List.append_assoc, evalNatStr_appendL]
        exact natVecLe_head_leL hle_r'
    dsimp only [x0] at hle
    omega
  | @step_strict K' s t u _ _ hstrict ih =>
    rcases step_iff.mp hstrict with ⟨p, q, r, hr1, rfl, rfl⟩
    have hy : (evalNatStr cert q x0).length = cert.dim := evalNatStr_lengthL cert hshape q hx0
    have hgt := evalNatStr_rule_strictL cert hshape (hR1 r hr1) hy
    have hgt' := evalNatStr_mono_strictL cert hshape htl p hgt
    have hlt : (evalNatStr cert (p ++ r.rhs ++ q) x0).head! <
        (evalNatStr cert (p ++ r.lhs ++ q) x0).head! := by
      simp only [List.append_assoc, evalNatStr_appendL]
      exact natVecStrictGt_head_ltL hgt'
    dsimp only [x0] at hlt
    omega

/-- Shift-invariance / non-increasing block drift condition on `cert` for `block`:
    either prepending `block` is weakly non-increasing (`A_block ≤ I ∧ b_block = 0`),
    or `[.lmark] ++ block` is weakly dominated by `[.lmark]` (`checkNatRuleWeak` on
    `[.lmark] → [.lmark] ++ block`). -/
def ShiftInvariantBlock (cert : NatRuleCert Sym) (block : List Sym) : Prop :=
  checkNatRuleWeak cert { lhs := [], rhs := block } = true ∨
  checkNatRuleWeak cert { lhs := [.lmark], rhs := [.lmark] ++ block } = true

/-- `B_rules`-weak & shift-invariant `NatRuleCert` relative termination certificate. -/
structure BWeakShiftInvariantCert (cert : NatRuleCert Sym) (R1 R2 : SRS Sym)
    (block : List Sym) : Prop where
  chk : checkNatRel cert allSyms R1 R2 = true
  b_weak : ∀ r ∈ B_rules, r ∉ R1
  shift_inv : ShiftInvariantBlock cert block

theorem shiftInvariantBlock_bounded (cert : NatRuleCert Sym) (p : PeriodicLeftInf Sym)
    (hchk : natExtendedMonotone cert allSyms = true)
    (hinv : ShiftInvariantBlock cert p.block) (N : Nat) :
    (evalNatStr cert (finitePrefix p N) (zeroVec cert.dim)).head! ≤
      (evalNatStr cert ([.lmark] ++ p.tail) (zeroVec cert.dim)).head! := by
  unfold natExtendedMonotone at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  have hshape : ∀ σ : Sym, ShapeNatL cert.dim (cert.interp σ).1 (cert.interp σ).2 :=
    fun σ => shapeNatL_of_check (hchk.2 σ (allSyms_complete σ)).1
  let x0 := zeroVec cert.dim
  have hx0 : x0.length = cert.dim := zeroVec_len cert.dim
  have hstepN : ∀ k, natVecLe
      (evalNatStr cert ([.lmark] ++ repeatBlock p.block (k + 1) ++ p.tail) x0)
      (evalNatStr cert ([.lmark] ++ repeatBlock p.block k ++ p.tail) x0) = true := by
    intro k
    have htail_len : (evalNatStr cert (repeatBlock p.block k ++ p.tail) x0).length = cert.dim :=
      evalNatStr_lengthL cert hshape _ hx0
    rcases hinv with h0 | hl
    · have hw := evalNatStr_rule_weakL cert hshape h0 htail_len
      have hw' := evalNatStr_mono_weakL cert [.lmark] hw
      simpa [repeatBlock, evalNatStr, evalNatStr_appendL, List.append_assoc] using hw'
    · have hw := evalNatStr_rule_weakL cert hshape hl htail_len
      change natVecLe
          (evalNatStr cert ([.lmark] ++ p.block) (evalNatStr cert (repeatBlock p.block k ++ p.tail) x0))
          (evalNatStr cert [.lmark] (evalNatStr cert (repeatBlock p.block k ++ p.tail) x0)) = true at hw
      rw [← evalNatStr_appendL, ← evalNatStr_appendL] at hw
      simpa [repeatBlock, List.append_assoc] using hw
  induction N with
  | zero =>
    simp [finitePrefix, repeatBlock]
  | succ k ih =>
    have hle := natVecLe_head_leL (hstepN k)
    exact Nat.le_trans hle ih

/-- Non-vacuous `lmark`-necessity theorem (Part a):
    Any system `R` admitting a left-infinite derivation with infinitely many `.rmark` (`DT`)
    steps avoiding `B_rules` (`LeftInfInfinitelyManyDT (srsDiff R B_rules)`) is NOT `LeftInfSN`
    (and `srsDiff R B_rules` is also not `LeftInfSN`), so no termination criterion sound on
    `LeftInfConfig` certifies `R`. -/
theorem lmark_necessity_of_left_inf (R : SRS Sym)
    (hinf : LeftInfInfinitelyManyDT (srsDiff R B_rules)) :
    ¬ LeftInfSN (srsDiff R B_rules) ∧ ¬ LeftInfSN R := by
  exact ⟨hinf.not_leftInfSN, (hinf.mono (srsDiff_sub R B_rules)).not_leftInfSN⟩

/-- Abstract soundness corollary: no certificate predicate `CertValid` sound for `LeftInfSN`
    can certify any `R` with `LeftInfInfinitelyManyDT (srsDiff R B_rules)`. -/
theorem no_leftInf_sound_cert_of_inf_dt {Cert : Type}
    (CertValid : Cert → SRS Sym → Prop)
    (hsound : ∀ c R, CertValid c R → LeftInfSN R)
    (R : SRS Sym) (hinf : LeftInfInfinitelyManyDT (srsDiff R B_rules))
    (c : Cert) : ¬ CertValid c R := by
  intro hvalid
  exact (lmark_necessity_of_left_inf R hinf).2 (hsound c R hvalid)

/-- Non-vacuous `lmark`-necessity theorem (Part b, finite-prefix matrix interpretations):
    If `R \ B_rules` admits a periodic left-infinite derivation with infinitely many `DT` steps
    from `p : PeriodicLeftInf Sym` (`p.block ≠ []`), then NO `B_rules`-weak, shift-invariant
    `NatRuleCert` `(R1, R2)` covering `R \ B_rules` with `dtPart (R \ B_rules) ⊆ R1` can
    certify `R`. -/
theorem lmark_necessity_of_left_inf_matrix (R : SRS Sym) (p : PeriodicLeftInf Sym)
    (hblock : p.block ≠ []) (fb : Sym)
    (hinf : LeftInfInfinitelyManyDTAt (srsDiff R B_rules) (p.toConfigWith fb))
    (cert : NatRuleCert Sym) (R1 R2 : SRS Sym)
    (hcert : BWeakShiftInvariantCert cert R1 R2 p.block)
    (hdt_strict : ∀ r ∈ dtPart (srsDiff R B_rules), r ∈ R1)
    (hcov : ∀ r ∈ srsDiff R B_rules, r ∈ R1 ∨ r ∈ R2) :
    False := by
  let C := (evalNatStr cert ([.lmark] ++ p.tail) (zeroVec cert.dim)).head!
  obtain ⟨N, u, count, hK, hsteps⟩ := finitePrefix_sim_of_leftInf hblock fb hinf (C + 1)
  have hsteps_mono : ∀ {c s0 s1},
      StepsCount (dtPart (srsDiff R B_rules)) (srsDiff R B_rules) c s0 s1 →
      StepsCount R1 (srsDiff R B_rules) c s0 s1 := by
    intro c s0 s1 hs
    induction hs with
    | refl s => exact StepsCount.refl s
    | step_weak _ hst ih => exact StepsCount.step_weak ih hst
    | step_strict _ hst hdt ih => exact StepsCount.step_strict ih hst (hdt.mono hdt_strict)
  have hsteps' := hsteps_mono hsteps
  have hbound := nat_rel_stepsCount_bound cert allSyms R1 R2 (srsDiff R B_rules)
    allSyms_complete hcert.chk hcov hsteps'
  have hmono_ext : natExtendedMonotone cert allSyms = true := by
    have hc := hcert.chk
    unfold checkNatRel at hc
    simp only [Bool.and_eq_true] at hc
    exact hc.1.1
  have hprefix_le := shiftInvariantBlock_bounded cert p hmono_ext hcert.shift_inv N
  omega

/-- Concrete consequence: no shift-invariant `NatRuleCert` certifies `T_rules`,
    `TOdd8_no1_rules`, or `TOdd8_no1_7_rules` when `B_rules` is weak. -/
theorem no_shift_invariant_nat_cert_T (cert : NatRuleCert Sym) (R1 R2 : SRS Sym)
    (hcert : BWeakShiftInvariantCert cert R1 R2 oneFifthPeriodic.block)
    (hdt_strict : ∀ r ∈ dtPart (srsDiff T_rules B_rules), r ∈ R1)
    (hcov : ∀ r ∈ srsDiff T_rules B_rules, r ∈ R1 ∨ r ∈ R2) : False :=
  lmark_necessity_of_left_inf_matrix T_rules oneFifthPeriodic (by decide) .f
    oneFifth_leftInf_T cert R1 R2 hcert hdt_strict hcov

theorem no_shift_invariant_nat_cert_TOdd8_no1 (cert : NatRuleCert Sym) (R1 R2 : SRS Sym)
    (hcert : BWeakShiftInvariantCert cert R1 R2 negOnePeriodic.block)
    (hdt_strict : ∀ r ∈ dtPart (srsDiff TOdd8_no1_rules B_rules), r ∈ R1)
    (hcov : ∀ r ∈ srsDiff TOdd8_no1_rules B_rules, r ∈ R1 ∨ r ∈ R2) : False :=
  lmark_necessity_of_left_inf_matrix TOdd8_no1_rules negOnePeriodic (by decide) .f
    negOne_leftInf_TOdd8_no1 cert R1 R2 hcert hdt_strict hcov

theorem no_shift_invariant_nat_cert_TOdd8_no1_7 (cert : NatRuleCert Sym) (R1 R2 : SRS Sym)
    (hcert : BWeakShiftInvariantCert cert R1 R2 oneFifthPeriodic.block)
    (hdt_strict : ∀ r ∈ dtPart (srsDiff TOdd8_no1_7_rules B_rules), r ∈ R1)
    (hcov : ∀ r ∈ srsDiff TOdd8_no1_7_rules B_rules, r ∈ R1 ∨ r ∈ R2) : False :=
  lmark_necessity_of_left_inf_matrix TOdd8_no1_7_rules oneFifthPeriodic (by decide) .f
    oneFifth_leftInf_TOdd8_no1_7 cert R1 R2 hcert hdt_strict hcov

/-- Even without `b_block = 0`, any 1D additive `NatRuleCert` (`M_σ = [[1]]` for all `σ`)
    with `B_rules` and `A_rules` weak cannot strictly orient the `1/5` rule `t f t > → d2 f f >`
    in `TOdd8_no1_7_rules`. -/
theorem no_additive_1d_bweak_cert_TOdd8_no1_7 (cert : NatRuleCert Sym)
    (hdim : cert.dim = 1)
    (hmat : ∀ σ : Sym, (cert.interp σ).1 = [[1]])
    (hvec : ∀ σ : Sym, (cert.interp σ).2.length = 1)
    (hB0 : checkNatRuleWeak cert { lhs := [.lmark, .d0], rhs := [.lmark, .t] } = true)
    (hA2 : checkNatRuleWeak cert { lhs := [.f, .d2], rhs := [.d1, .f] } = true)
    (hA1 : checkNatRuleWeak cert { lhs := [.f, .d1], rhs := [.d0, .t] } = true)
    (hDT : checkNatRuleStrict cert { lhs := [.t, .f, .t, .rmark], rhs := [.d2, .f, .f, .rmark] } = true) :
    False := by
  have h1d : ∀ σ : Sym, ∃ w : Nat, cert.interp σ = ([[1]], [w]) := by
    intro σ
    have hv := hvec σ
    cases hveq : (cert.interp σ).2 with
    | nil => simp [hveq] at hv
    | cons w rest =>
      cases rest with
      | nil => exact ⟨w, Prod.ext (hmat σ) hveq⟩
      | cons _ _ => simp [hveq] at hv
  rcases h1d .f with ⟨wf, hwf⟩
  rcases h1d .t with ⟨wt, hwt⟩
  rcases h1d .d0 with ⟨wd0, hwd0⟩
  rcases h1d .d1 with ⟨wd1, hwd1⟩
  rcases h1d .d2 with ⟨wd2, hwd2⟩
  rcases h1d .lmark with ⟨wl, hwl⟩
  rcases h1d .rmark with ⟨wr, hwr⟩
  unfold checkNatRuleWeak at hB0 hA2 hA1
  unfold checkNatRuleStrict at hDT
  simp only [evalNatAffine, composeNatAffine, hdim, matMul, rowMatMul, vecAdd, scaleVec,
    matVecMul, dotProd, zeroVec, hwf, hwt, hwd0, hwd1, hwd2, hwl, hwr,
    natMatLe, natVecLe, natVecStrictGt, Bool.and_eq_true, decide_eq_true_eq] at hB0 hA2 hA1 hDT
  omega

end CollatzResearch
