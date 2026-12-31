namespace CollatzResearch

/-- A string rewriting rule `lhs → rhs` over alphabet `Sym`. -/
structure Rule (Sym : Type) where
  lhs : List Sym
  rhs : List Sym
  deriving DecidableEq, Repr

/-- A string rewriting system (SRS) is a finite list of rules. -/
abbrev SRS (Sym : Type) := List (Rule Sym)

/-- Single-step rewrite relation `s →_R t` anywhere inside a string. -/
inductive Step {Sym : Type} (R : SRS Sym) : List Sym → List Sym → Prop where
  | mk (p q : List Sym) (r : Rule Sym) (hr : r ∈ R) :
      Step R (p ++ r.lhs ++ q) (p ++ r.rhs ++ q)

/-- Root/top rewrite step `s →_{R,top} t` anchored at index 0. -/
inductive TopStep {Sym : Type} (R : SRS Sym) : List Sym → List Sym → Prop where
  | mk (q : List Sym) (r : Rule Sym) (hr : r ∈ R) :
      TopStep R (r.lhs ++ q) (r.rhs ++ q)

/-- Reflexive-transitive closure of `Step R`. -/
inductive Steps {Sym : Type} (R : SRS Sym) : List Sym → List Sym → Prop where
  | refl (s : List Sym) : Steps R s s
  | tail {s t u : List Sym} : Steps R s t → Step R t u → Steps R s u

/-- Transitive closure of `Step R` (one or more steps). -/
inductive StepsPlus {Sym : Type} (R : SRS Sym) : List Sym → List Sym → Prop where
  | single {s t : List Sym} : Step R s t → StepsPlus R s t
  | tail {s t u : List Sym} : StepsPlus R s t → Step R t u → StepsPlus R s u

/-! ## Basic Structural Lemmas for Rewriting Relations -/

theorem step_iff {Sym : Type} {R : SRS Sym} {s t : List Sym} :
    Step R s t ↔ ∃ p q r, r ∈ R ∧ s = p ++ r.lhs ++ q ∧ t = p ++ r.rhs ++ q := by
  constructor
  · intro h
    cases h with
    | mk p q r hr => exact ⟨p, q, r, hr, rfl, rfl⟩
  · rintro ⟨p, q, r, hr, rfl, rfl⟩
    exact Step.mk p q r hr

theorem topStep_iff {Sym : Type} {R : SRS Sym} {s t : List Sym} :
    TopStep R s t ↔ ∃ q r, r ∈ R ∧ s = r.lhs ++ q ∧ t = r.rhs ++ q := by
  constructor
  · intro h
    cases h with
    | mk q r hr => exact ⟨q, r, hr, rfl, rfl⟩
  · rintro ⟨q, r, hr, rfl, rfl⟩
    exact TopStep.mk q r hr

theorem TopStep.toStep {Sym : Type} {R : SRS Sym} {s t : List Sym}
    (h : TopStep R s t) : Step R s t := by
  cases h with
  | mk q r hr =>
    simpa using Step.mk [] q r hr

theorem Step.context {Sym : Type} {R : SRS Sym} (p q : List Sym) {s t : List Sym}
    (h : Step R s t) : Step R (p ++ s ++ q) (p ++ t ++ q) := by
  cases h with
  | mk p' q' r hr =>
    have h1 : p ++ (p' ++ r.lhs ++ q') ++ q = (p ++ p') ++ r.lhs ++ (q' ++ q) := by
      simp [List.append_assoc]
    have h2 : p ++ (p' ++ r.rhs ++ q') ++ q = (p ++ p') ++ r.rhs ++ (q' ++ q) := by
      simp [List.append_assoc]
    rw [h1, h2]
    exact Step.mk (p ++ p') (q' ++ q) r hr

theorem Step.append_left {Sym : Type} {R : SRS Sym} (p : List Sym) {s t : List Sym}
    (h : Step R s t) : Step R (p ++ s) (p ++ t) := by
  simpa using Step.context p [] h

theorem Step.append_right {Sym : Type} {R : SRS Sym} (q : List Sym) {s t : List Sym}
    (h : Step R s t) : Step R (s ++ q) (t ++ q) := by
  simpa using Step.context [] q h

theorem Step.mono {Sym : Type} {R1 R2 : SRS Sym}
    (hsub : ∀ r ∈ R1, r ∈ R2) {s t : List Sym} (h : Step R1 s t) : Step R2 s t := by
  cases h with
  | mk p q r hr => exact Step.mk p q r (hsub r hr)

theorem TopStep.mono {Sym : Type} {R1 R2 : SRS Sym}
    (hsub : ∀ r ∈ R1, r ∈ R2) {s t : List Sym} (h : TopStep R1 s t) : TopStep R2 s t := by
  cases h with
  | mk q r hr => exact TopStep.mk q r (hsub r hr)

theorem step_append_iff {Sym : Type} {R1 R2 : SRS Sym} {s t : List Sym} :
    Step (R1 ++ R2) s t ↔ Step R1 s t ∨ Step R2 s t := by
  constructor
  · intro h
    cases h with
    | mk p q r hr =>
      rcases List.mem_append.mp hr with hr1 | hr2
      · exact Or.inl (Step.mk p q r hr1)
      · exact Or.inr (Step.mk p q r hr2)
  · intro h
    rcases h with h1 | h2
    · exact Step.mono (fun r hr => List.mem_append_left R2 hr) h1
    · exact Step.mono (fun r hr => List.mem_append_right R1 hr) h2

theorem topStep_append_iff {Sym : Type} {R1 R2 : SRS Sym} {s t : List Sym} :
    TopStep (R1 ++ R2) s t ↔ TopStep R1 s t ∨ TopStep R2 s t := by
  constructor
  · intro h
    cases h with
    | mk q r hr =>
      rcases List.mem_append.mp hr with hr1 | hr2
      · exact Or.inl (TopStep.mk q r hr1)
      · exact Or.inr (TopStep.mk q r hr2)
  · intro h
    rcases h with h1 | h2
    · exact TopStep.mono (fun r hr => List.mem_append_left R2 hr) h1
    · exact TopStep.mono (fun r hr => List.mem_append_right R1 hr) h2

theorem Step.toSteps {Sym : Type} {R : SRS Sym} {s t : List Sym}
    (h : Step R s t) : Steps R s t :=
  Steps.tail (Steps.refl s) h

theorem Steps.trans {Sym : Type} {R : SRS Sym} {s t u : List Sym}
    (h1 : Steps R s t) (h2 : Steps R t u) : Steps R s u := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact Steps.tail ih hstep

theorem Steps.head {Sym : Type} {R : SRS Sym} {s t u : List Sym}
    (h1 : Step R s t) (h2 : Steps R t u) : Steps R s u :=
  Steps.trans h1.toSteps h2

theorem Steps.mono {Sym : Type} {R1 R2 : SRS Sym}
    (hsub : ∀ r ∈ R1, r ∈ R2) {s t : List Sym} (h : Steps R1 s t) : Steps R2 s t := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hstep ih => exact Steps.tail ih (hstep.mono hsub)

theorem Steps.context {Sym : Type} {R : SRS Sym} (p q : List Sym) {s t : List Sym}
    (h : Steps R s t) : Steps R (p ++ s ++ q) (p ++ t ++ q) := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hstep ih => exact Steps.tail ih (hstep.context p q)

theorem Steps.append_left {Sym : Type} {R : SRS Sym} (p : List Sym) {s t : List Sym}
    (h : Steps R s t) : Steps R (p ++ s) (p ++ t) := by
  simpa using Steps.context p [] h

theorem Steps.append_right {Sym : Type} {R : SRS Sym} (q : List Sym) {s t : List Sym}
    (h : Steps R s t) : Steps R (s ++ q) (t ++ q) := by
  simpa using Steps.context [] q h

theorem Steps.tail_to_stepsPlus {Sym : Type} {R : SRS Sym} {s t u : List Sym}
    (h1 : Steps R s t) (h2 : Step R t u) : StepsPlus R s u := by
  induction h1 generalizing u with
  | refl => exact StepsPlus.single h2
  | tail _ hstep ih => exact StepsPlus.tail (ih hstep) h2

theorem StepsPlus.toSteps {Sym : Type} {R : SRS Sym} {s t : List Sym}
    (h : StepsPlus R s t) : Steps R s t := by
  induction h with
  | single hstep => exact hstep.toSteps
  | tail _ hstep ih => exact Steps.tail ih hstep

theorem StepsPlus.trans_steps {Sym : Type} {R : SRS Sym} {s t u : List Sym}
    (h1 : StepsPlus R s t) (h2 : Steps R t u) : StepsPlus R s u := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact StepsPlus.tail ih hstep

theorem StepsPlus.trans {Sym : Type} {R : SRS Sym} {s t u : List Sym}
    (h1 : StepsPlus R s t) (h2 : StepsPlus R t u) : StepsPlus R s u :=
  h1.trans_steps h2.toSteps

theorem Steps.trans_stepsPlus {Sym : Type} {R : SRS Sym} {s t u : List Sym}
    (h1 : Steps R s t) (h2 : StepsPlus R t u) : StepsPlus R s u := by
  induction h2 with
  | single hstep => exact h1.tail_to_stepsPlus hstep
  | tail _ hstep ih => exact StepsPlus.tail ih hstep

theorem StepsPlus.head {Sym : Type} {R : SRS Sym} {s t u : List Sym}
    (h1 : Step R s t) (h2 : StepsPlus R t u) : StepsPlus R s u :=
  h1.toSteps.trans_stepsPlus h2

theorem StepsPlus.context {Sym : Type} {R : SRS Sym} (p q : List Sym) {s t : List Sym}
    (h : StepsPlus R s t) : StepsPlus R (p ++ s ++ q) (p ++ t ++ q) := by
  induction h with
  | single hstep => exact StepsPlus.single (hstep.context p q)
  | tail _ hstep ih => exact StepsPlus.tail ih (hstep.context p q)

theorem StepsPlus.append_left {Sym : Type} {R : SRS Sym} (p : List Sym) {s t : List Sym}
    (h : StepsPlus R s t) : StepsPlus R (p ++ s) (p ++ t) := by
  simpa using StepsPlus.context p [] h

theorem StepsPlus.append_right {Sym : Type} {R : SRS Sym} (q : List Sym) {s t : List Sym}
    (h : StepsPlus R s t) : StepsPlus R (s ++ q) (t ++ q) := by
  simpa using StepsPlus.context [] q h

theorem step_map {Sym1 Sym2 : Type} (f : Sym1 → Sym2) {R : SRS Sym1} {s t : List Sym1}
    (h : Step R s t) :
    Step (R.map (fun r => { lhs := r.lhs.map f, rhs := r.rhs.map f })) (s.map f) (t.map f) := by
  cases h with
  | mk p q r hr =>
    simp only [List.map_append]
    exact Step.mk (p.map f) (q.map f) { lhs := r.lhs.map f, rhs := r.rhs.map f }
      (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-! ## Termination Predicates -/

/-- Infinite derivation sequence for an arbitrary relation `rel` starting at `s0`. -/
def HasInfiniteSeq {α : Type} (rel : α → α → Prop) (s0 : α) : Prop :=
  ∃ f : Nat → α, f 0 = s0 ∧ ∀ i : Nat, rel (f i) (f (i + 1))

/-- Strong normalization restricted to starting strings satisfying `P`. -/
def TerminatesOn {Sym : Type} (R : SRS Sym) (P : List Sym → Prop) : Prop :=
  ∀ s0 : List Sym, P s0 → ¬ HasInfiniteSeq (Step R) s0

/-- Global strong normalization of `R`. -/
def SN {Sym : Type} (R : SRS Sym) : Prop :=
  TerminatesOn R (fun _ => True)

/-- Top-level strong normalization of `R`. -/
def TopSN {Sym : Type} (R : SRS Sym) : Prop :=
  ∀ s0 : List Sym, ¬ HasInfiniteSeq (TopStep R) s0

/-- `RelSN R1 R2` means `SN(R1 / R2)`: every infinite `R1 ∪ R2` derivation
    uses `R1` at most finitely many times. -/
def RelSN {Sym : Type} (R1 R2 : SRS Sym) : Prop :=
  ∀ f : Nat → List Sym,
    (∀ i, Step R1 (f i) (f (i + 1)) ∨ Step R2 (f i) (f (i + 1))) →
    (∀ k, ∃ i, k ≤ i ∧ Step R1 (f i) (f (i + 1))) →
    False

/-- `RelTopSN R1 R2` means `SN(R1_top / R2)`. -/
def RelTopSN {Sym : Type} (R1 R2 : SRS Sym) : Prop :=
  ∀ f : Nat → List Sym,
    (∀ i, TopStep R1 (f i) (f (i + 1)) ∨ Step R2 (f i) (f (i + 1))) →
    (∀ k, ∃ i, k ≤ i ∧ TopStep R1 (f i) (f (i + 1))) →
    False

/-- `TerminatesOn_rel R1 R2 P` means no infinite `R1 ∪ R2` derivation starting
    from a string satisfying `P` uses `R1` infinitely often. -/
def TerminatesOn_rel {Sym : Type} (R1 R2 : SRS Sym) (P : List Sym → Prop) : Prop :=
  ∀ f : Nat → List Sym, P (f 0) →
    (∀ i, Step R1 (f i) (f (i + 1)) ∨ Step R2 (f i) (f (i + 1))) →
    (∀ k, ∃ i, k ≤ i ∧ Step R1 (f i) (f (i + 1))) →
    False

/-! ## Theorem 1: `terminatesOn_iff_wf` -/

private theorem hasInfiniteSeq_of_steps {Sym : Type} {R : SRS Sym} {s0 s : List Sym}
    (hsteps : Steps R s0 s) (hinf : HasInfiniteSeq (Step R) s) :
    HasInfiniteSeq (Step R) s0 := by
  induction hsteps with
  | refl => exact hinf
  | tail _ hstep ih =>
    apply ih
    obtain ⟨f, hf0, hfstep⟩ := hinf
    refine ⟨fun i => match i with | 0 => _ | j + 1 => f j, rfl, ?_⟩
    intro i
    cases i with
    | zero => simpa [hf0] using hstep
    | succ j => exact hfstep j

private theorem not_acc_hasInfiniteSeq {α : Type} (rel : α → α → Prop) (x : α)
    (hnot : ¬ Acc rel x) :
    ∃ f : Nat → α, f 0 = x ∧ ∀ i : Nat, rel (f (i + 1)) (f i) ∧ ¬ Acc rel (f i) := by
  have hnext : ∀ y : α, ¬ Acc rel y → ∃ z : α, rel z y ∧ ¬ Acc rel z := by
    intro y hy
    exact Classical.byContradiction fun hnone =>
      hy (Acc.intro y fun z hz => Classical.byContradiction fun hzacc => hnone ⟨z, hz, hzacc⟩)
  let stepChoice : {y : α // ¬ Acc rel y} → {z : α // ¬ Acc rel z} := fun ⟨y, hy⟩ =>
    let w := Classical.choose (hnext y hy)
    ⟨w, (Classical.choose_spec (hnext y hy)).2⟩
  let seq : Nat → {y : α // ¬ Acc rel y} := Nat.rec ⟨x, hnot⟩ (fun _ acc => stepChoice acc)
  refine ⟨fun i => (seq i).1, rfl, ?_⟩
  intro i
  refine ⟨?_, (seq i).2⟩
  exact (Classical.choose_spec (hnext (seq i).1 (seq i).2)).1

/-- `TerminatesOn R P` is equivalent to well-foundedness of single-step reachability
    starting from states satisfying `P`. -/
theorem terminatesOn_iff_wf {Sym : Type} (R : SRS Sym) (P : List Sym → Prop) :
    TerminatesOn R P ↔
      WellFounded (fun t s => ∃ s0, P s0 ∧ Steps R s0 s ∧ Step R s t) := by
  let rel : List Sym → List Sym → Prop :=
    fun t s => ∃ s0, P s0 ∧ Steps R s0 s ∧ Step R s t
  constructor
  · intro hterm
    refine WellFounded.intro (fun x => Classical.byContradiction fun hx => ?_)
    obtain ⟨f, hf0, hfstep⟩ := not_acc_hasInfiniteSeq rel x hx
    obtain ⟨s0, hs0P, hs0steps, _⟩ := (hfstep 0).1
    have hinf_x : HasInfiniteSeq (Step R) x := by
      refine ⟨f, hf0, fun i => ?_⟩
      obtain ⟨_, _, _, hst⟩ := (hfstep i).1
      exact hst
    have hinf_s0 : HasInfiniteSeq (Step R) s0 :=
      hasInfiniteSeq_of_steps (hf0 ▸ hs0steps) hinf_x
    exact hterm s0 hs0P hinf_s0
  · intro hwf s0 hs0P ⟨f, hf0, hfstep⟩
    have hsteps : ∀ i : Nat, Steps R s0 (f i) := by
      intro i
      induction i with
      | zero => simpa [hf0] using Steps.refl s0
      | succ j ih => exact Steps.tail ih (hfstep j)
    have hrel : ∀ i : Nat, rel (f (i + 1)) (f i) :=
      fun i => ⟨s0, hs0P, hsteps i, hfstep i⟩
    have hno : ∀ x : List Sym, Acc rel x → ∀ i : Nat, f i = x → False := by
      intro x hacc
      induction hacc with
      | intro y _ ih =>
        intro i hi
        exact ih (f (i + 1)) (hi ▸ hrel i) (i + 1) rfl
    exact hno (f 0) (hwf.apply (f 0)) 0 rfl

/-! ## Theorem 2 & 3: Monotonicity and Relative Rule Removal -/

theorem terminatesOn_imp {Sym : Type} {R : SRS Sym} {P Q : List Sym → Prop}
    (hPQ : ∀ s, P s → Q s) (hQ : TerminatesOn R Q) : TerminatesOn R P :=
  fun s0 hs0 => hQ s0 (hPQ s0 hs0)

theorem terminatesOn_of_sn {Sym : Type} {R : SRS Sym} {P : List Sym → Prop}
    (hsn : SN R) : TerminatesOn R P :=
  fun s0 _ => hsn s0 trivial

theorem terminatesOn_mono {Sym : Type} {R1 R2 : SRS Sym} {P : List Sym → Prop}
    (hsub : ∀ r ∈ R1, r ∈ R2) (hterm : TerminatesOn R2 P) : TerminatesOn R1 P := by
  intro s0 hs0 ⟨f, hf0, hfstep⟩
  exact hterm s0 hs0 ⟨f, hf0, fun i => (hfstep i).mono hsub⟩

theorem sn_mono {Sym : Type} {R1 R2 : SRS Sym}
    (hsub : ∀ r ∈ R1, r ∈ R2) (hsn : SN R2) : SN R1 :=
  terminatesOn_mono hsub hsn

theorem relSN_mono {Sym : Type} {R1 R1' R2 R2' : SRS Sym}
    (h1 : ∀ r ∈ R1, r ∈ R1') (h2 : ∀ r ∈ R2, r ∈ R2')
    (hrel : RelSN R1' R2') : RelSN R1 R2 := by
  intro f hstep hinf
  refine hrel f ?_ ?_
  · intro i
    rcases hstep i with hi1 | hi2
    · exact Or.inl (hi1.mono h1)
    · exact Or.inr (hi2.mono h2)
  · intro k
    obtain ⟨i, hki, hi1⟩ := hinf k
    exact ⟨i, hki, hi1.mono h1⟩

theorem relTopSN_mono {Sym : Type} {R1 R1' R2 R2' : SRS Sym}
    (h1 : ∀ r ∈ R1, r ∈ R1') (h2 : ∀ r ∈ R2, r ∈ R2')
    (hrel : RelTopSN R1' R2') : RelTopSN R1 R2 := by
  intro f hstep hinf
  refine hrel f ?_ ?_
  · intro i
    rcases hstep i with hi1 | hi2
    · exact Or.inl (hi1.mono h1)
    · exact Or.inr (hi2.mono h2)
  · intro k
    obtain ⟨i, hki, hi1⟩ := hinf k
    exact ⟨i, hki, hi1.mono h1⟩

theorem relSN_of_sn {Sym : Type} {R1 R2 : SRS Sym}
    (hsn : SN (R1 ++ R2)) : RelSN R1 R2 := by
  intro f hstep _
  refine hsn (f 0) trivial ⟨f, rfl, fun i => ?_⟩
  exact step_append_iff.mpr (hstep i)

theorem topSN_of_relTopSN_empty {Sym : Type} {R : SRS Sym}
    (h : RelTopSN R []) : TopSN R := by
  intro s0 ⟨f, _, hfstep⟩
  refine h f (fun i => Or.inl (hfstep i)) (fun k => ⟨k, Nat.le_refl k, hfstep k⟩)

/-- Fundamental relative rule removal theorem: if `RelSN T S` and `SN S`,
    and every rule of `R` belongs to `T` or `S`, then `SN R`. -/
theorem relSN_rule_removal {Sym : Type} {T S R : SRS Sym}
    (hrel : RelSN T S) (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S) (hsn : SN S) : SN R := by
  intro s0 _ ⟨f, _, hfstep⟩
  have hsplit : ∀ i, Step T (f i) (f (i + 1)) ∨ Step S (f i) (f (i + 1)) := by
    intro i
    obtain ⟨p, q, r, hr, hfi, hf1⟩ := step_iff.mp (hfstep i)
    rcases hcov r hr with hrT | hrS
    · exact Or.inl (step_iff.mpr ⟨p, q, r, hrT, hfi, hf1⟩)
    · exact Or.inr (step_iff.mpr ⟨p, q, r, hrS, hfi, hf1⟩)
  rcases Classical.em (∀ k, ∃ i, k ≤ i ∧ Step T (f i) (f (i + 1))) with hinfT | hnotInfT
  · exact hrel f hsplit hinfT
  · have hfinT : ∃ k, ∀ i, k ≤ i → ¬ Step T (f i) (f (i + 1)) :=
      Classical.byContradiction fun hnone =>
        hnotInfT fun k => Classical.byContradiction fun hno =>
          hnone ⟨k, fun i hki hT => hno ⟨i, hki, hT⟩⟩
    obtain ⟨k, hk⟩ := hfinT
    refine hsn (f k) trivial ⟨fun j => f (k + j), rfl, fun j => ?_⟩
    have hnotT := hk (k + j) (Nat.le_add_right k j)
    rcases hsplit (k + j) with hT | hS
    · exact False.elim (hnotT hT)
    · simpa [Nat.add_assoc] using hS

theorem relSN_append_sound {Sym : Type} {R1 R2 : SRS Sym}
    (hrel : RelSN R1 R2) (hsn : SN R2) : SN (R1 ++ R2) :=
  relSN_rule_removal hrel (fun _ hr => List.mem_append.mp hr) hsn

theorem relSN_filter_pred_sound {Sym : Type} (p : Rule Sym → Bool) {R : SRS Sym}
    (hrel : RelSN (R.filter p) (R.filter (fun r => !p r)))
    (hsn : SN (R.filter (fun r => !p r))) : SN R := by
  refine relSN_rule_removal hrel ?_ hsn
  intro r hr
  cases hp : p r with
  | true => exact Or.inl (List.mem_filter.mpr ⟨hr, hp⟩)
  | false => exact Or.inr (List.mem_filter.mpr ⟨hr, by simp [hp]⟩)

theorem relSN_filter_sound {Sym : Type} [DecidableEq Sym] {T R : SRS Sym}
    (hrel : RelSN T R) (hsn : SN (R.filter (fun r => !decide (r ∈ T)))) : SN R := by
  have hrel' : RelSN T (R.filter (fun r => !decide (r ∈ T))) :=
    relSN_mono (fun _ h => h) (fun r hr => (List.mem_filter.mp hr).1) hrel
  refine relSN_rule_removal hrel' ?_ hsn
  intro r hr
  by_cases hrT : r ∈ T
  · exact Or.inl hrT
  · exact Or.inr (List.mem_filter.mpr ⟨hr, by simp [hrT]⟩)

/-! ## Theorem 4: Reversal Symmetry -/

/-- Reverse a rule `lhs → rhs` to `lhs.reverse → rhs.reverse`. -/
def ruleRev {Sym : Type} (r : Rule Sym) : Rule Sym :=
  { lhs := r.lhs.reverse, rhs := r.rhs.reverse }

/-- Reverse every rule of an SRS. -/
def srsRev {Sym : Type} (R : SRS Sym) : SRS Sym :=
  R.map ruleRev

theorem ruleRev_involutive {Sym : Type} (r : Rule Sym) : ruleRev (ruleRev r) = r := by
  cases r
  simp [ruleRev]

theorem srsRev_involutive {Sym : Type} (R : SRS Sym) : srsRev (srsRev R) = R := by
  induction R with
  | nil => rfl
  | cons r rs ih =>
    change ruleRev (ruleRev r) :: srsRev (srsRev rs) = r :: rs
    rw [ruleRev_involutive, ih]

theorem step_rev_of_step {Sym : Type} {R : SRS Sym} {s t : List Sym}
    (h : Step R s t) : Step (srsRev R) s.reverse t.reverse := by
  cases h with
  | mk p q r hr =>
    have h1 : (p ++ r.lhs ++ q).reverse = q.reverse ++ (ruleRev r).lhs ++ p.reverse := by
      simp [ruleRev, List.reverse_append, List.append_assoc]
    have h2 : (p ++ r.rhs ++ q).reverse = q.reverse ++ (ruleRev r).rhs ++ p.reverse := by
      simp [ruleRev, List.reverse_append, List.append_assoc]
    rw [h1, h2]
    exact Step.mk q.reverse p.reverse (ruleRev r) (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem step_rev_iff {Sym : Type} {R : SRS Sym} {s t : List Sym} :
    Step (srsRev R) s.reverse t.reverse ↔ Step R s t := by
  constructor
  · intro h
    have h' := step_rev_of_step h
    simpa [srsRev_involutive] using h'
  · exact step_rev_of_step

theorem steps_rev_iff {Sym : Type} {R : SRS Sym} {s t : List Sym} :
    Steps (srsRev R) s.reverse t.reverse ↔ Steps R s t := by
  constructor
  · intro h
    have h' : ∀ a b, Steps (srsRev R) a b → Steps R a.reverse b.reverse := by
      intro a b hab
      induction hab with
      | refl => exact Steps.refl _
      | tail _ hstep ih =>
        refine Steps.tail ih ?_
        have h' := step_rev_of_step hstep
        rw [srsRev_involutive] at h'
        exact h'
    simpa using h' s.reverse t.reverse h
  · intro h
    induction h with
    | refl => exact Steps.refl _
    | tail _ hstep ih => exact Steps.tail ih (step_rev_of_step hstep)

theorem relSN_rev_iff {Sym : Type} {R1 R2 : SRS Sym} :
    RelSN (srsRev R1) (srsRev R2) ↔ RelSN R1 R2 := by
  constructor
  · intro hrev f hstep hinf
    refine hrev (fun i => (f i).reverse) ?_ ?_
    · intro i
      rcases hstep i with h1 | h2
      · exact Or.inl (step_rev_iff.mpr h1)
      · exact Or.inr (step_rev_iff.mpr h2)
    · intro k
      obtain ⟨i, hki, h1⟩ := hinf k
      exact ⟨i, hki, step_rev_iff.mpr h1⟩
  · intro h f hstep hinf
    refine h (fun i => (f i).reverse) ?_ ?_
    · intro i
      rcases hstep i with h1 | h2
      · exact Or.inl (step_rev_iff.mp (by simpa using h1))
      · exact Or.inr (step_rev_iff.mp (by simpa using h2))
    · intro k
      obtain ⟨i, hki, h1⟩ := hinf k
      exact ⟨i, hki, step_rev_iff.mp (by simpa using h1)⟩

theorem sn_rev_iff {Sym : Type} {R : SRS Sym} : SN (srsRev R) ↔ SN R := by
  constructor
  · intro hrev s0 _ ⟨f, hf0, hfstep⟩
    refine hrev s0.reverse trivial ⟨fun i => (f i).reverse, by simp [hf0], ?_⟩
    intro i
    exact step_rev_iff.mpr (hfstep i)
  · intro h s0 _ ⟨f, hf0, hfstep⟩
    refine h s0.reverse trivial ⟨fun i => (f i).reverse, by simp [hf0], ?_⟩
    intro i
    exact step_rev_iff.mp (by simpa using hfstep i)

/-! ## Theorem 5: Left-Anchor Top Reduction -/

/-- If `P` is invariant under `Step (Q ++ R)` and every `Q`-redex in a `P`-string
    must occur at the left end (`p = []`), then `RelTopSN Q R` implies `TerminatesOn_rel Q R P`. -/
theorem left_anchor_top_reduction_rel {Sym : Type} (Q R : SRS Sym) (P : List Sym → Prop)
    (hinv : ∀ s t, P s → Step (Q ++ R) s t → P t)
    (hanchor : ∀ p q r, r ∈ Q → P (p ++ r.lhs ++ q) → p = [])
    (htop : RelTopSN Q R) :
    TerminatesOn_rel Q R P := by
  intro f hf0 hstep hinfQ
  have hP : ∀ i : Nat, P (f i) := by
    intro i
    induction i with
    | zero => exact hf0
    | succ j ih => exact hinv (f j) (f (j + 1)) ih (step_append_iff.mpr (hstep j))
  have hQ_top : ∀ i : Nat, Step Q (f i) (f (i + 1)) → TopStep Q (f i) (f (i + 1)) := by
    intro i hQi
    obtain ⟨p, q, r, hr, hfi, hf1⟩ := step_iff.mp hQi
    have hp : p = [] := hanchor p q r hr (hfi ▸ hP i)
    subst hp
    exact topStep_iff.mpr ⟨q, r, hr, by simpa using hfi, by simpa using hf1⟩
  refine htop f ?_ ?_
  · intro i
    rcases hstep i with hQi | hRi
    · exact Or.inl (hQ_top i hQi)
    · exact Or.inr hRi
  · intro k
    obtain ⟨i, hki, hQi⟩ := hinfQ k
    exact ⟨i, hki, hQ_top i hQi⟩

/-- Left-anchor top reduction in `TerminatesOn` form:
    if `P` is invariant under `Step (Q ++ R)` and left-anchors `Q`, then
    `RelTopSN Q R` together with `TerminatesOn R P` implies `TerminatesOn (Q ++ R) P`. -/
theorem left_anchor_top_reduction {Sym : Type} (Q R : SRS Sym) (P : List Sym → Prop)
    (hinv : ∀ s t, P s → Step (Q ++ R) s t → P t)
    (hanchor : ∀ p q r, r ∈ Q → P (p ++ r.lhs ++ q) → p = [])
    (htop : RelTopSN Q R)
    (hR : TerminatesOn R P) :
    TerminatesOn (Q ++ R) P := by
  have hrel : TerminatesOn_rel Q R P :=
    left_anchor_top_reduction_rel Q R P hinv hanchor htop
  intro s0 hs0 ⟨f, hf0, hfstep⟩
  have hP : ∀ i : Nat, P (f i) := by
    intro i
    induction i with
    | zero => simpa [hf0] using hs0
    | succ j ih => exact hinv (f j) (f (j + 1)) ih (hfstep j)
  have hsplit : ∀ i, Step Q (f i) (f (i + 1)) ∨ Step R (f i) (f (i + 1)) :=
    fun i => step_append_iff.mp (hfstep i)
  rcases Classical.em (∀ k, ∃ i, k ≤ i ∧ Step Q (f i) (f (i + 1))) with hinfQ | hnotInfQ
  · exact hrel f (hf0 ▸ hs0) hsplit hinfQ
  · have hfinQ : ∃ k, ∀ i, k ≤ i → ¬ Step Q (f i) (f (i + 1)) :=
      Classical.byContradiction fun hnone =>
        hnotInfQ fun k => Classical.byContradiction fun hno =>
          hnone ⟨k, fun i hki hQ => hno ⟨i, hki, hQ⟩⟩
    obtain ⟨k, hk⟩ := hfinQ
    refine hR (f k) (hP k) ⟨fun j => f (k + j), rfl, fun j => ?_⟩
    have hnotQ := hk (k + j) (Nat.le_add_right k j)
    rcases hsplit (k + j) with hQ | hRstep
    · exact False.elim (hnotQ hQ)
    · simpa [Nat.add_assoc] using hRstep

/-! ## Dependency Pairs Definitions & Theorem 6: `dp_sound` -/

/-- Dependency-pair symbol: `(σ, false)` is unmarked, `(σ, true)` is marked `σ#`. -/
abbrev DPSym (Sym : Type) := Sym × Bool

/-- Map a rule to unmarked symbols `(σ, false)`. -/
def mapRuleUnmarked {Sym : Type} (r : Rule Sym) : Rule (DPSym Sym) :=
  { lhs := r.lhs.map (fun σ => (σ, false))
    rhs := r.rhs.map (fun σ => (σ, false)) }

/-- Unmarked copy of an SRS over `DPSym Sym`. -/
def mapUnmarked {Sym : Type} (R : SRS Sym) : SRS (DPSym Sym) :=
  R.map mapRuleUnmarked

/-- Decidable check for whether `b : Sym` is a defined symbol of `R`
    (i.e. appears as the head of some `r.lhs` with `r ∈ R`). -/
def isDefinedSym {Sym : Type} [DecidableEq Sym] (R : SRS Sym) (b : Sym) : Bool :=
  R.any (fun r => match r.lhs with | c :: _ => decide (c = b) | [] => false)

theorem isDefinedSym_iff {Sym : Type} [DecidableEq Sym] (R : SRS Sym) (b : Sym) :
    isDefinedSym R b = true ↔ ∃ r ∈ R, ∃ l, r.lhs = b :: l := by
  unfold isDefinedSym
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hmatch⟩
    cases hl : r.lhs with
    | nil => simp [hl] at hmatch
    | cons c l =>
      simp [hl] at hmatch
      subst hmatch
      exact ⟨r, hr, l, hl⟩
  · rintro ⟨r, hr, l, hl⟩
    exact ⟨r, hr, by simp [hl]⟩

/-- All non-empty suffixes of a list, in order from longest to shortest. -/
def nonEmptySuffixes {α : Type} : List α → List (List α)
  | [] => []
  | x :: xs => (x :: xs) :: nonEmptySuffixes xs

theorem mem_nonEmptySuffixes_iff {α : Type} {s xs : List α} :
    s ∈ nonEmptySuffixes xs ↔ s ≠ [] ∧ ∃ p, p ++ s = xs := by
  induction xs generalizing s with
  | nil =>
    simp [nonEmptySuffixes]
  | cons x xs ih =>
    simp only [nonEmptySuffixes, List.mem_cons]
    constructor
    · intro h
      rcases h with rfl | hmem
      · exact ⟨List.cons_ne_nil x xs, ⟨[], rfl⟩⟩
      · rcases (ih.mp hmem) with ⟨hne, p, hp⟩
        exact ⟨hne, ⟨x :: p, by simp [hp]⟩⟩
    · rintro ⟨hne, p, hp⟩
      cases p with
      | nil =>
        simp at hp
        exact Or.inl hp
      | cons y p' =>
        simp at hp
        exact Or.inr (ih.mpr ⟨hne, ⟨p', hp.2⟩⟩)

/-- Dependency pairs emitted for a single rule `r ∈ R`. -/
def dpRulesForRule {Sym : Type} [DecidableEq Sym] (R : SRS Sym) (r : Rule Sym) :
    SRS (DPSym Sym) :=
  match r.lhs with
  | [] => []
  | a :: l =>
    (nonEmptySuffixes r.rhs).filterMap fun suf =>
      match suf with
      | [] => none
      | b :: q =>
        if isDefinedSym R b then
          some { lhs := (a, true) :: l.map (fun σ => (σ, false))
                 rhs := (b, true) :: q.map (fun σ => (σ, false)) }
        else
          none

/-- Dependency pair system `DP(R)` over `DPSym Sym`. -/
def dpSRS {Sym : Type} [DecidableEq Sym] (R : SRS Sym) : SRS (DPSym Sym) :=
  R.flatMap (dpRulesForRule R)

theorem mem_dpSRS_of_parts {Sym : Type} [DecidableEq Sym] {R : SRS Sym}
    {r : Rule Sym} (hr : r ∈ R) {a b : Sym} {l p q : List Sym}
    (hlhs : r.lhs = a :: l) (hrhs : r.rhs = p ++ (b :: q))
    (hdef : ∃ r' ∈ R, ∃ l', r'.lhs = b :: l') :
    Rule.mk ((a, true) :: l.map (fun σ => (σ, false)))
            ((b, true) :: q.map (fun σ => (σ, false))) ∈ dpSRS R := by
  unfold dpSRS
  rw [List.mem_flatMap]
  refine ⟨r, hr, ?_⟩
  unfold dpRulesForRule
  rw [hlhs]
  simp only
  rw [List.mem_filterMap]
  refine ⟨b :: q, ?_, ?_⟩
  · exact mem_nonEmptySuffixes_iff.mpr ⟨List.cons_ne_nil b q, ⟨p, hrhs.symm⟩⟩
  · have hb : isDefinedSym R b = true := (isDefinedSym_iff R b).mpr hdef
    simp [hb]

private structure DPRound {α : Type} (rel1 rel2 : α → α → Prop) (Inv : α → Prop) (a : α) where
  len : Nat
  seq : Nat → α
  h0 : seq 0 = a
  h2 : ∀ i, i < len → rel2 (seq i) (seq (i + 1))
  next : α
  h1 : rel1 (seq len) next
  hinv : Inv next

private structure DPCursor {α : Type} (rel1 rel2 : α → α → Prop) (Inv : α → Prop) where
  curr : α
  round : DPRound rel1 rel2 Inv curr
  idx : Nat
  hle : idx ≤ round.len

private def DPCursor.val {α : Type} {rel1 rel2 : α → α → Prop} {Inv : α → Prop}
    (c : DPCursor rel1 rel2 Inv) : α :=
  c.round.seq c.idx

private noncomputable def DPRound.advance {α : Type} {rel1 rel2 : α → α → Prop} {Inv : α → Prop}
    (stepRound : ∀ a, Inv a → DPRound rel1 rel2 Inv a)
    (c : DPCursor rel1 rel2 Inv) : DPCursor rel1 rel2 Inv :=
  if h : c.idx < c.round.len then
    { curr := c.curr, round := c.round, idx := c.idx + 1, hle := h }
  else
    let r' := stepRound c.round.next c.round.hinv
    { curr := c.round.next, round := r', idx := 0, hle := Nat.zero_le _ }

private noncomputable def DPRound.advanceN {α : Type} {rel1 rel2 : α → α → Prop} {Inv : α → Prop}
    (stepRound : ∀ a, Inv a → DPRound rel1 rel2 Inv a)
    (c : DPCursor rel1 rel2 Inv) : Nat → DPCursor rel1 rel2 Inv
  | 0 => c
  | d + 1 => DPRound.advance stepRound (DPRound.advanceN stepRound c d)

private theorem DPRound.advance_lt {α : Type} {rel1 rel2 : α → α → Prop} {Inv : α → Prop}
    (stepRound : ∀ a, Inv a → DPRound rel1 rel2 Inv a)
    (c : DPCursor rel1 rel2 Inv) (h : c.idx < c.round.len) :
    DPRound.advance stepRound c =
      { curr := c.curr, round := c.round, idx := c.idx + 1, hle := h } := by
  unfold DPRound.advance
  exact dif_pos h

private theorem DPRound.advance_eq {α : Type} {rel1 rel2 : α → α → Prop} {Inv : α → Prop}
    (stepRound : ∀ a, Inv a → DPRound rel1 rel2 Inv a)
    (c : DPCursor rel1 rel2 Inv) (h : ¬ c.idx < c.round.len) :
    DPRound.advance stepRound c =
      { curr := c.round.next
        round := stepRound c.round.next c.round.hinv
        idx := 0
        hle := Nat.zero_le _ } := by
  unfold DPRound.advance
  exact dif_neg h

private theorem rel_infinite_of_rounds {α : Type} (rel1 rel2 : α → α → Prop) (Inv : α → Prop)
    (a0 : α) (ha0 : Inv a0)
    (stepRound : ∀ a, Inv a → DPRound rel1 rel2 Inv a) :
    ∃ f : Nat → α,
      (∀ i, rel1 (f i) (f (i + 1)) ∨ rel2 (f i) (f (i + 1))) ∧
      (∀ k, ∃ i, k ≤ i ∧ rel1 (f i) (f (i + 1))) := by
  let c0 : DPCursor rel1 rel2 Inv :=
    { curr := a0, round := stepRound a0 ha0, idx := 0, hle := Nat.zero_le _ }
  let run : Nat → DPCursor rel1 rel2 Inv := DPRound.advanceN stepRound c0
  let f : Nat → α := fun i => (run i).val
  refine ⟨f, ?_, ?_⟩
  · intro i
    dsimp [f]
    have hrun : run (i + 1) = DPRound.advance stepRound (run i) := rfl
    rw [hrun]
    by_cases hlt : (run i).idx < (run i).round.len
    · rw [DPRound.advance_lt stepRound (run i) hlt]
      exact Or.inr ((run i).round.h2 (run i).idx hlt)
    · rw [DPRound.advance_eq stepRound (run i) hlt]
      have heq : (run i).idx = (run i).round.len :=
        Nat.le_antisymm (run i).hle (Nat.not_lt.mp hlt)
      change rel1 ((run i).round.seq (run i).idx)
          ((stepRound (run i).round.next (run i).round.hinv).seq 0) ∨ _
      rw [(stepRound (run i).round.next (run i).round.hinv).h0, heq]
      exact Or.inl (run i).round.h1
  · intro k
    have hreach : ∀ d (c : DPCursor rel1 rel2 Inv) (hle : c.idx + d ≤ c.round.len),
        DPRound.advanceN stepRound c d =
          { curr := c.curr, round := c.round, idx := c.idx + d, hle := hle } := by
      intro d
      induction d with
      | zero =>
        intro c hle
        rfl
      | succ d ih =>
        intro c hle
        have hle' : c.idx + d ≤ c.round.len := Nat.le_trans (Nat.le_succ _) hle
        have hlt : c.idx + d < c.round.len := hle
        change DPRound.advance stepRound (DPRound.advanceN stepRound c d) = _
        rw [ih c hle']
        exact DPRound.advance_lt stepRound _ hlt
    have hrun_add : ∀ d, run (k + d) = DPRound.advanceN stepRound (run k) d := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        change DPRound.advance stepRound (run (k + d)) =
          DPRound.advance stepRound (DPRound.advanceN stepRound (run k) d)
        rw [ih]
    let d := (run k).round.len - (run k).idx
    have hle_kd : (run k).idx + d ≤ (run k).round.len := by
      have hle := (run k).hle
      omega
    have hkd_eq : run (k + d) =
        { curr := (run k).curr, round := (run k).round,
          idx := (run k).idx + d, hle := hle_kd } := by
      rw [hrun_add d]
      exact hreach d (run k) hle_kd
    have hidx_len : (run (k + d)).idx = (run (k + d)).round.len := by
      rw [hkd_eq]
      have hle := (run k).hle
      dsimp [d]
      omega
    refine ⟨k + d, Nat.le_add_right k d, ?_⟩
    dsimp [f]
    have hrun1 : run (k + d + 1) = DPRound.advance stepRound (run (k + d)) := rfl
    rw [hrun1]
    have hnot : ¬ (run (k + d)).idx < (run (k + d)).round.len := by
      rw [hidx_len]
      exact Nat.lt_irrefl _
    rw [DPRound.advance_eq stepRound (run (k + d)) hnot]
    change rel1 ((run (k + d)).round.seq (run (k + d)).idx)
        ((stepRound (run (k + d)).round.next (run (k + d)).round.hinv).seq 0)
    rw [(stepRound (run (k + d)).round.next (run (k + d)).round.hinv).h0, hidx_len]
    exact (run (k + d)).round.h1

private theorem not_step_nil {Sym : Type} {R : SRS Sym}
    (hne_lhs : ∀ r ∈ R, r.lhs ≠ []) (t : List Sym) : ¬ Step R [] t := by
  intro h
  obtain ⟨p, q, r, hr, heq, _⟩ := step_iff.mp h
  have hnil := congrArg List.length heq
  simp only [List.length_nil, List.length_append] at hnil
  have hlhs : r.lhs = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact hne_lhs r hr hlhs

private theorem not_hasInfiniteSeq_nil {Sym : Type} {R : SRS Sym}
    (hne_lhs : ∀ r ∈ R, r.lhs ≠ []) : ¬ HasInfiniteSeq (Step R) [] := by
  intro ⟨f, hf0, hfstep⟩
  exact not_step_nil hne_lhs (f 1) (hf0 ▸ hfstep 0)

private theorem exists_minimal_suffix_nonterm {Sym : Type} {R : SRS Sym}
    (u q : List Sym)
    (hu : HasInfiniteSeq (Step R) (u ++ q))
    (hq : ¬ HasInfiniteSeq (Step R) q) :
    ∃ b q' p, p ++ (b :: q') = u ∧
      HasInfiniteSeq (Step R) (b :: (q' ++ q)) ∧
      ¬ HasInfiniteSeq (Step R) (q' ++ q) := by
  induction u with
  | nil =>
    exact False.elim (hq (by simpa using hu))
  | cons b u' ih =>
    rcases Classical.em (HasInfiniteSeq (Step R) (u' ++ q)) with htail | hnot
    · obtain ⟨b', q'', p', hp', hnt, hterm⟩ := ih htail
      exact ⟨b', q'', b :: p', by simp [hp'], hnt, hterm⟩
    · exact ⟨b, u', [], rfl, hu, hnot⟩

private theorem step_cons_cases {Sym : Type} {R : SRS Sym}
    {x : Sym} {xs t : List Sym} (h : Step R (x :: xs) t) :
    TopStep R (x :: xs) t ∨ ∃ xs', t = x :: xs' ∧ Step R xs xs' := by
  obtain ⟨p, q, r, hr, h1, h2⟩ := step_iff.mp h
  cases p with
  | nil =>
    simp only [List.nil_append] at h1 h2
    exact Or.inl (topStep_iff.mpr ⟨q, r, hr, h1, h2⟩)
  | cons y p' =>
    simp only [List.cons_append] at h1 h2
    injection h1 with hy htail
    subst hy
    exact Or.inr ⟨p' ++ r.rhs ++ q, h2, step_iff.mpr ⟨p', q, r, hr, htail, rfl⟩⟩

private theorem first_topStep_of_nonterm_tail_term {Sym : Type} {R : SRS Sym}
    (hne_lhs : ∀ r ∈ R, r.lhs ≠ [])
    {x : Sym} {xs : List Sym}
    (hnt : HasInfiniteSeq (Step R) (x :: xs))
    (hterm : ¬ HasInfiniteSeq (Step R) xs) :
    ∃ (k : Nat) (seq : Nat → List Sym),
      seq 0 = xs ∧
      (∀ i, i < k → Step R (seq i) (seq (i + 1))) ∧
      ∃ (r : Rule Sym) (l q : List Sym),
        r ∈ R ∧ r.lhs = x :: l ∧ seq k = l ++ q ∧
        HasInfiniteSeq (Step R) (r.rhs ++ q) ∧
        ¬ HasInfiniteSeq (Step R) q := by
  obtain ⟨f, hf0, hfstep⟩ := hnt
  have hprefix : ∀ n : Nat,
      (∀ i, i < n → ¬ TopStep R (f i) (f (i + 1))) →
      ∃ g : Nat → List Sym, g 0 = xs ∧
        (∀ i, i ≤ n → f i = x :: g i) ∧
        (∀ i, i < n → Step R (g i) (g (i + 1))) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ => xs, rfl, fun i hi => ?_, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
      cases hi
      exact hf0
    | succ n ih =>
      intro hno
      obtain ⟨g, hg0, hfeq, hgstep⟩ := ih (fun i hi => hno i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      have hfstep_n : Step R (x :: g n) (f (n + 1)) := by
        rw [← hfeq n (Nat.le_refl n)]
        exact hfstep n
      have hnottop : ¬ TopStep R (x :: g n) (f (n + 1)) := by
        rw [← hfeq n (Nat.le_refl n)]
        exact hno n (Nat.lt_succ_self n)
      rcases step_cons_cases hfstep_n with htop | ⟨xs', hfn1, hstep_tail⟩
      · exact False.elim (hnottop htop)
      · let g' : Nat → List Sym := fun i => if i = n + 1 then xs' else g i
        refine ⟨g', by simp [g', hg0], ?_, ?_⟩
        · intro i hi
          by_cases heq : i = n + 1
          · subst heq
            simp [g', hfn1]
          · have hle : i ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hi heq)
            simp [g', heq, hfeq i hle]
        · intro i hi
          by_cases heq : i = n
          · subst heq
            simp [g', Nat.ne_of_lt (Nat.lt_succ_self i), hstep_tail]
          · have hlt : i < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) heq
            have hne1 : i ≠ n + 1 := Nat.ne_of_lt (Nat.lt_trans hlt (Nat.lt_succ_self n))
            have hne2 : i + 1 ≠ n + 1 := Nat.ne_of_lt (Nat.succ_lt_succ hlt)
            simp [g', hne1, hne2, hgstep i hlt]
  have hex_top : ∃ k : Nat, TopStep R (f k) (f (k + 1)) := by
    refine Classical.byContradiction fun hnone => ?_
    have hnot : ∀ i, ¬ TopStep R (f i) (f (i + 1)) := fun i hi => hnone ⟨i, hi⟩
    have hstep_tail : ∀ i : Nat, f i = x :: (f i).tail ∧ f (i + 1) = x :: (f (i + 1)).tail ∧
        Step R (f i).tail (f (i + 1)).tail := by
      intro i
      induction i with
      | zero =>
        have hf0' : f 0 = x :: (f 0).tail := by simp [hf0]
        have hs0 : Step R (x :: (f 0).tail) (f 1) := hf0' ▸ hfstep 0
        rcases step_cons_cases hs0 with htop | ⟨xs', hf1, hst⟩
        · exact False.elim (hnot 0 (hf0' ▸ htop))
        · exact ⟨hf0', by simp [hf1], by simpa [hf1] using hst⟩
      | succ j ih =>
        obtain ⟨_, hfj, _⟩ := ih
        have hsj : Step R (x :: (f (j + 1)).tail) (f (j + 2)) := hfj ▸ hfstep (j + 1)
        rcases step_cons_cases hsj with htop | ⟨xs', hfj2, hst⟩
        · exact False.elim (hnot (j + 1) (hfj ▸ htop))
        · exact ⟨hfj, by simp [hfj2], by simpa [hfj2] using hst⟩
    exact hterm ⟨fun i => (f i).tail, by simp [hf0], fun i => (hstep_tail i).2.2⟩
  have hex_min : ∃ k : Nat, TopStep R (f k) (f (k + 1)) ∧ ∀ i, i < k → ¬ TopStep R (f i) (f (i + 1)) := by
    obtain ⟨m, hm⟩ := hex_top
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases Classical.em (∃ i, i < m ∧ TopStep R (f i) (f (i + 1))) with ⟨i, him, hi⟩ | hno
      · exact ih i him hi
      · exact ⟨m, hm, fun i him hi => hno ⟨i, him, hi⟩⟩
  obtain ⟨k, htop_k, hno_lt⟩ := hex_min
  obtain ⟨g, hg0, hfeq, hgstep⟩ := hprefix k hno_lt
  have htop_k' : TopStep R (x :: g k) (f (k + 1)) := hfeq k (Nat.le_refl k) ▸ htop_k
  obtain ⟨q, r, hr, heq_lhs, heq_rhs⟩ := topStep_iff.mp htop_k'
  cases hl : r.lhs with
  | nil => exact False.elim (hne_lhs r hr hl)
  | cons a l =>
    rw [hl] at heq_lhs
    simp only [List.cons_append] at heq_lhs
    injection heq_lhs with ha hgk
    subst ha
    have hsteps_xs : Steps R xs (g k) := by
      have hgo : ∀ m, m ≤ k → Steps R (g 0) (g m) := by
        intro m
        induction m with
        | zero => intro _; exact Steps.refl _
        | succ m ihm =>
          intro hm
          exact Steps.tail (ihm (Nat.le_trans (Nat.le_succ m) hm)) (hgstep m hm)
      simpa [hg0] using hgo k (Nat.le_refl k)
    have hterm_gk : ¬ HasInfiniteSeq (Step R) (g k) :=
      fun hinf_gk => hterm (hasInfiniteSeq_of_steps hsteps_xs hinf_gk)
    have hterm_q : ¬ HasInfiniteSeq (Step R) q := by
      intro ⟨fq, hfq0, hfqstep⟩
      refine hterm_gk ⟨fun i => l ++ fq i, by simp [hgk, hfq0], fun i => ?_⟩
      exact (hfqstep i).append_left l
    have hnt_rhs : HasInfiniteSeq (Step R) (r.rhs ++ q) := by
      refine ⟨fun i => f (k + 1 + i), ?_, fun i => ?_⟩
      · simpa [Nat.add_assoc] using heq_rhs
      · simpa [Nat.add_assoc] using hfstep (k + 1 + i)
    exact ⟨k, g, hg0, hgstep, r, l, q, hr, hl, hgk, hnt_rhs, hterm_q⟩

/-- Dependency pair soundness: if no rule of `R` has an empty LHS and
    `RelTopSN (dpSRS R) (mapUnmarked R)`, then `SN R`. -/
theorem dp_sound {Sym : Type} [DecidableEq Sym] {R : SRS Sym}
    (hne_lhs : ∀ r ∈ R, r.lhs ≠ [])
    (hdp : RelTopSN (dpSRS R) (mapUnmarked R)) : SN R := by
  refine Classical.byContradiction fun hnotSN => ?_
  have hex : ∃ s0 : List Sym, HasInfiniteSeq (Step R) s0 :=
    Classical.byContradiction fun hnone =>
      hnotSN fun s0 _ hinf => hnone ⟨s0, hinf⟩
  obtain ⟨s0, hs0⟩ := hex
  have hnil : ¬ HasInfiniteSeq (Step R) ([] : List Sym) := not_hasInfiniteSeq_nil hne_lhs
  obtain ⟨x0, xs0, _, _, hx0_nt, hxs0_term⟩ :=
    exists_minimal_suffix_nonterm s0 [] (by simpa using hs0) (by simpa using hnil)
  simp only [List.append_nil] at hx0_nt hxs0_term
  let NonTermPair : List (DPSym Sym) → Prop := fun u =>
    ∃ x xs, u = (x, true) :: xs.map (fun σ => (σ, false)) ∧
      HasInfiniteSeq (Step R) (x :: xs) ∧ ¬ HasInfiniteSeq (Step R) xs
  have stepRound : ∀ u, NonTermPair u →
      DPRound (TopStep (dpSRS R)) (Step (mapUnmarked R)) NonTermPair u := by
    intro u hu
    let x := Classical.choose hu
    have hx_spec := Classical.choose_spec hu
    let xs := Classical.choose hx_spec
    have hxs_spec := Classical.choose_spec hx_spec
    have hu_eq : u = (x, true) :: xs.map (fun σ => (σ, false)) := hxs_spec.1
    have hnt : HasInfiniteSeq (Step R) (x :: xs) := hxs_spec.2.1
    have hterm : ¬ HasInfiniteSeq (Step R) xs := hxs_spec.2.2
    have hex_round := first_topStep_of_nonterm_tail_term hne_lhs hnt hterm
    let k := Classical.choose hex_round
    have hk_spec := Classical.choose_spec hex_round
    let seq := Classical.choose hk_spec
    have hseq_spec := Classical.choose_spec hk_spec
    have hseq0 : seq 0 = xs := hseq_spec.1
    have hseq_step : ∀ i, i < k → Step R (seq i) (seq (i + 1)) := hseq_spec.2.1
    have hrest := hseq_spec.2.2
    let r := Classical.choose hrest
    have hr_spec := Classical.choose_spec hrest
    let l := Classical.choose hr_spec
    have hl_spec := Classical.choose_spec hr_spec
    let q := Classical.choose hl_spec
    have hq_spec := Classical.choose_spec hl_spec
    have hr_mem : r ∈ R := hq_spec.1
    have hr_lhs : r.lhs = x :: l := hq_spec.2.1
    have hseq_k : seq k = l ++ q := hq_spec.2.2.1
    have hnt_rhs : HasInfiniteSeq (Step R) (r.rhs ++ q) := hq_spec.2.2.2.1
    have hterm_q : ¬ HasInfiniteSeq (Step R) q := hq_spec.2.2.2.2
    have hsuf := exists_minimal_suffix_nonterm r.rhs q hnt_rhs hterm_q
    let b := Classical.choose hsuf
    have hb_spec := Classical.choose_spec hsuf
    let q' := Classical.choose hb_spec
    have hq'_spec := Classical.choose_spec hb_spec
    let p := Classical.choose hq'_spec
    have hp_spec := Classical.choose_spec hq'_spec
    have hr_rhs : r.rhs = p ++ (b :: q') := hp_spec.1.symm
    have hnt_next : HasInfiniteSeq (Step R) (b :: (q' ++ q)) := hp_spec.2.1
    have hterm_next : ¬ HasInfiniteSeq (Step R) (q' ++ q) := hp_spec.2.2
    have hb_def : ∃ r' ∈ R, ∃ l', r'.lhs = b :: l' := by
      obtain ⟨_, _, _, _, r', l', _, hr'_mem, hr'_lhs, _, _, _⟩ :=
        first_topStep_of_nonterm_tail_term hne_lhs hnt_next hterm_next
      exact ⟨r', hr'_mem, l', hr'_lhs⟩
    let mkU : List Sym → List (DPSym Sym) := fun ys => (x, true) :: ys.map (fun σ => (σ, false))
    let r_dp : Rule (DPSym Sym) :=
      { lhs := (x, true) :: l.map (fun σ => (σ, false))
        rhs := (b, true) :: q'.map (fun σ => (σ, false)) }
    have hr_dp_mem : r_dp ∈ dpSRS R :=
      mem_dpSRS_of_parts hr_mem hr_lhs hr_rhs hb_def
    have htop_dp : TopStep (dpSRS R) (mkU (seq k))
        ((b, true) :: (q' ++ q).map (fun σ => (σ, false))) := by
      have h1 : mkU (seq k) = r_dp.lhs ++ q.map (fun σ => (σ, false)) := by
        simp [mkU, r_dp, hseq_k, List.map_append, List.cons_append]
      have h2 : (b, true) :: (q' ++ q).map (fun σ => (σ, false)) =
          r_dp.rhs ++ q.map (fun σ => (σ, false)) := by
        simp [r_dp, List.map_append, List.cons_append]
      rw [h1, h2]
      exact TopStep.mk (q.map (fun σ => (σ, false))) r_dp hr_dp_mem
    refine
      { len := k
        seq := fun i => mkU (seq i)
        h0 := by simp [mkU, hseq0, hu_eq]
        h2 := fun i hi => by
          have hst := step_map (fun σ : Sym => (σ, false)) (hseq_step i hi)
          exact hst.append_left [(x, true)]
        next := (b, true) :: (q' ++ q).map (fun σ => (σ, false))
        h1 := htop_dp
        hinv := ⟨b, q' ++ q, rfl, hnt_next, hterm_next⟩ }
  let u0 : List (DPSym Sym) := (x0, true) :: xs0.map (fun σ => (σ, false))
  obtain ⟨f, hfstep, hfinf⟩ :=
    rel_infinite_of_rounds (TopStep (dpSRS R)) (Step (mapUnmarked R)) NonTermPair u0
      ⟨x0, xs0, rfl, hx0_nt, hxs0_term⟩ stepRound
  exact hdp f hfstep hfinf

/-! ## Theorem 7: `infinite_derivation_of_cycle` -/

private theorem stepsPlus_to_finite_seq {Sym : Type} {R : SRS Sym} {s t : List Sym}
    (h : StepsPlus R s t) :
    ∃ n : Nat, ∃ seq : Nat → List Sym,
      seq 0 = s ∧ seq (n + 1) = t ∧ ∀ i, i ≤ n → Step R (seq i) (seq (i + 1)) := by
  induction h with
  | single hstep =>
    refine ⟨0, fun i => if i = 0 then _ else _, rfl, rfl, ?_⟩
    intro i hi
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simpa using hstep
  | @tail t' u' _ hstep ih =>
    obtain ⟨n, seq, h0, hlast, hsteps⟩ := ih
    let seq' : Nat → List Sym := fun i => if i ≤ n + 1 then seq i else u'
    refine ⟨n + 1, seq', by simp [seq', h0], by simp [seq', Nat.not_succ_le_self], ?_⟩
    intro i hi
    by_cases hle : i ≤ n
    · have hi1 : i ≤ n + 1 := Nat.le_trans hle (Nat.le_succ n)
      have hi2 : i + 1 ≤ n + 1 := Nat.succ_le_succ hle
      simp only [seq', hi1, hi2, ↓reduceIte]
      exact hsteps i hle
    · have hieq : i = n + 1 := Nat.le_antisymm hi (Nat.not_le.mp hle)
      subst hieq
      have hnot : ¬ n + 1 + 1 ≤ n + 1 := Nat.not_succ_le_self (n + 1)
      simp only [seq', Nat.le_refl, hnot, ↓reduceIte, hlast]
      exact hstep

/-- Any non-empty cycle `s →⁺_R s` yields an infinite periodic `Step R` derivation from `s`. -/
theorem infinite_derivation_of_cycle {Sym : Type} {R : SRS Sym} {s : List Sym}
    (hcycle : StepsPlus R s s) : HasInfiniteSeq (Step R) s := by
  obtain ⟨n, seq, h0, hlast, hsteps⟩ := stepsPlus_to_finite_seq hcycle
  let f : Nat → List Sym := fun k => seq (k % (n + 1))
  refine ⟨f, by simp [f, h0], ?_⟩
  intro k
  dsimp [f]
  have hmod_le : k % (n + 1) ≤ n := Nat.lt_succ_iff.mp (Nat.mod_lt k (Nat.succ_pos n))
  by_cases hlt : k % (n + 1) < n
  · have hsucc_mod : (k + 1) % (n + 1) = k % (n + 1) + 1 := by
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ hlt)
      | succ n' =>
        have h1mod : 1 % (n' + 2) = 1 := Nat.mod_eq_of_lt (by omega)
        rw [Nat.add_mod, h1mod, Nat.mod_eq_of_lt (by omega)]
    rw [hsucc_mod]
    exact hsteps (k % (n + 1)) hmod_le
  · have heq : k % (n + 1) = n := Nat.le_antisymm hmod_le (Nat.not_lt.mp hlt)
    have hsucc_mod : (k + 1) % (n + 1) = 0 := by
      cases n with
      | zero => exact Nat.mod_one (k + 1)
      | succ n' =>
        have h1mod : 1 % (n' + 2) = 1 := Nat.mod_eq_of_lt (by omega)
        rw [Nat.add_mod, heq, h1mod]
        simp
    rw [hsucc_mod, h0, heq, ← hlast]
    exact hsteps n (Nat.le_refl n)

/-- A non-empty cycle witnesses failure of `SN R`. -/
theorem not_sn_of_cycle {Sym : Type} {R : SRS Sym} {s : List Sym}
    (hcycle : StepsPlus R s s) : ¬ SN R :=
  fun hsn => hsn s trivial (infinite_derivation_of_cycle hcycle)

/-- A non-empty cycle on a `P`-string witnesses failure of `TerminatesOn R P`. -/
theorem not_terminatesOn_of_cycle {Sym : Type} {R : SRS Sym} {P : List Sym → Prop}
    {s : List Sym} (hs : P s) (hcycle : StepsPlus R s s) : ¬ TerminatesOn R P :=
  fun hterm => hterm s hs (infinite_derivation_of_cycle hcycle)

end CollatzResearch
