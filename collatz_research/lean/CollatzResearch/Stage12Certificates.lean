import CollatzResearch.Core
import CollatzResearch.SRSCore
import CollatzResearch.MatrixInterpretation
import CollatzResearch.CollatzSRS
import CollatzResearch.CarrySplittingAndMomentInvariants

/-!
# Stage 12 Certified Rewriting Proofs (`Stage12Certificates.lean`)

Pure-`Init` Lean `v4.14.0` end-to-end kernel-verified certificates and theorems for Stage 12:
1. Generic delimiter-lifting (`left_anchor_top_reduction`) & relative rule-removal infrastructure.
2. Track C: `W'`, `Farkas F` (5D arctic), all 11 `T \ {r}` subsystems + arithmetic bridges,
   `CEven/4`, `TOdd/4`, `CEven/8` (`2,4,6 mod 8`), and `TOdd/8` (`3 mod 8`, `{1,5}`).
3. Track D1: Exact mod-`M` `SemanticModel` (`collatzModAct`) for `M ∈ {3, 6, 9, 12}` on `T_rules`
   + orbit exit finiteness + `TMinus_SRS` control contrast (`not_3np1_specific`).
4. Track D2: `T_base6` (`Sym6`, simulation `collatz_of_sn_T_base6`, `RelSN` certificates) and
   `T_odd_mod16` (simulation `collatz_of_sn_T_odd_mod16`, `RelSN` certificate).
5. Track D3: Generalized Collatz family (`G_T_sc5_1` and `G_m4_1_6_1_5`) termination & convergence.
6. Track F (`No-Go #7`): `arctic_full_linear_derivational_bound` and
   `collatz_linear_stopping_of_arctic_full`.
-/

namespace CollatzResearch

/-! ## 0. Generic Infrastructure: Rule Removal, Delimiter Lifting, and `dpSyms` -/

theorem sn_empty {Sym : Type} : SN ([] : SRS Sym) := by
  intro s0 _ ⟨f, _, hf⟩
  obtain ⟨_, _, r, hr, _, _⟩ := step_iff.mp (hf 0)
  simp at hr

theorem relSN_empty_left {Sym : Type} (W : SRS Sym) : RelSN ([] : SRS Sym) W := by
  intro f _ hinf
  obtain ⟨i, _, hi⟩ := hinf 0
  obtain ⟨_, _, r, hr, _, _⟩ := step_iff.mp hi
  simp at hr

theorem relSN_step_removal {Sym : Type} {T S R W : SRS Sym}
    (hT : RelSN T (S ++ W)) (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S)
    (hSW : RelSN S W) : RelSN R W := by
  intro f hstep hinfR
  have hsplit : ∀ i, Step T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := by
    intro i
    rcases hstep i with hR | hW
    · obtain ⟨p, q, r, hr, hs, ht⟩ := step_iff.mp hR
      rcases hcov r hr with hrT | hrS
      · exact Or.inl (step_iff.mpr ⟨p, q, r, hrT, hs, ht⟩)
      · exact Or.inr (step_iff.mpr ⟨p, q, r, List.mem_append_left W hrS, hs, ht⟩)
    · exact Or.inr (hW.mono (fun _ hr => List.mem_append_right S hr))
  rcases Classical.em (∀ k, ∃ i, k ≤ i ∧ Step T (f i) (f (i + 1))) with hinfT | hnotInfT
  · exact hT f hsplit hinfT
  · have hfinT : ∃ k, ∀ i, k ≤ i → ¬ Step T (f i) (f (i + 1)) :=
      Classical.byContradiction fun hnone =>
        hnotInfT fun k => Classical.byContradiction fun hno =>
          hnone ⟨k, fun i hki hTi => hno ⟨i, hki, hTi⟩⟩
    obtain ⟨k, hk⟩ := hfinT
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · have hnotT := hk (k + j) (Nat.le_add_right k j)
      rcases hsplit (k + j) with hTi | hSWi
      · exact False.elim (hnotT hTi)
      · simpa [Nat.add_assoc] using step_append_iff.mp hSWi
    · obtain ⟨i, hki, hRi⟩ := hinfR (k + m)
      have hnotT := hk i (Nat.le_trans (Nat.le_add_right k m) hki)
      obtain ⟨p, q, r, hr, hs, ht⟩ := step_iff.mp hRi
      have hrS : r ∈ S := by
        rcases hcov r hr with hrT | hrS
        · exact False.elim (hnotT (step_iff.mpr ⟨p, q, r, hrT, hs, ht⟩))
        · exact hrS
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩
      have hidx : k + (m + d) = i := by omega
      have hidx1 : k + (m + d + 1) = i + 1 := by omega
      have hstS : Step S (f i) (f (i + 1)) := step_iff.mpr ⟨p, q, r, hrS, hs, ht⟩
      dsimp only
      rwa [hidx, hidx1]

def dpSyms : List (DPSym Sym) :=
  allSyms.flatMap (fun s => [(s, false), (s, true)])

theorem dpSyms_complete (σ : DPSym Sym) : σ ∈ dpSyms := by
  rcases σ with ⟨s, b⟩
  simp only [dpSyms, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨s, allSyms_complete s, ?_⟩
  cases b <;> simp

/-! ### Delimiter-Lifting Infrastructure (`SingleLeftDelim` + `left_anchor_top_reduction`) -/

def SingleLeftDelim {α : Type} (delim : α) (s : List α) : Prop :=
  ∃ mid : List α, delim ∉ mid ∧ s = delim :: mid

def isLeftDelimRule {α : Type} [DecidableEq α] (delim : α) (r : Rule α) : Bool :=
  match r.lhs, r.rhs with
  | a :: p, b :: q => decide (a = delim ∧ b = delim ∧ delim ∉ p ∧ delim ∉ q)
  | _, _ => false

def avoidsDelimRule {α : Type} [DecidableEq α] (delim : α) (r : Rule α) : Bool :=
  match r.lhs with
  | [] => false
  | _ :: _ => decide (delim ∉ r.lhs ∧ delim ∉ r.rhs)

def isLeftDelimSRS {α : Type} [DecidableEq α] (delim : α) (B R : SRS α) : Bool :=
  B.all (isLeftDelimRule delim) && R.all (avoidsDelimRule delim)

def isRightDelimRule {α : Type} [DecidableEq α] (delim : α) (r : Rule α) : Bool :=
  isLeftDelimRule delim (ruleRev r)

def isRightDelimSRS {α : Type} [DecidableEq α] (delim : α) (D R : SRS α) : Bool :=
  D.all (isRightDelimRule delim) && R.all (avoidsDelimRule delim)

private theorem isLeftDelimRule_spec {α : Type} [DecidableEq α] {delim : α} {r : Rule α}
    (h : isLeftDelimRule delim r = true) :
    ∃ pre post, r.lhs = delim :: pre ∧ r.rhs = delim :: post ∧ delim ∉ pre ∧ delim ∉ post := by
  cases hl : r.lhs with
  | nil => simp [isLeftDelimRule, hl] at h
  | cons a p =>
    cases hr : r.rhs with
    | nil => simp [isLeftDelimRule, hl, hr] at h
    | cons b q =>
      simp only [isLeftDelimRule, hl, hr, decide_eq_true_eq] at h
      rcases h with ⟨rfl, rfl, hp, hq⟩
      exact ⟨p, q, rfl, rfl, hp, hq⟩

private theorem avoidsDelimRule_spec {α : Type} [DecidableEq α] {delim : α} {r : Rule α}
    (h : avoidsDelimRule delim r = true) :
    r.lhs ≠ [] ∧ delim ∉ r.lhs ∧ delim ∉ r.rhs := by
  cases hl : r.lhs with
  | nil => simp [avoidsDelimRule, hl] at h
  | cons a l =>
    simp only [avoidsDelimRule, hl, decide_eq_true_eq] at h
    exact ⟨by simp, h.1, h.2⟩

private theorem isLeftDelimSRS_spec {α : Type} [DecidableEq α] {delim : α} {B R : SRS α}
    (h : isLeftDelimSRS delim B R = true) :
    (∀ r ∈ B, ∃ pre post, r.lhs = delim :: pre ∧ r.rhs = delim :: post ∧ delim ∉ pre ∧ delim ∉ post) ∧
    (∀ r ∈ R, r.lhs ≠ [] ∧ delim ∉ r.lhs ∧ delim ∉ r.rhs) := by
  unfold isLeftDelimSRS at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun r hr => isLeftDelimRule_spec (h.1 r hr), fun r hr => avoidsDelimRule_spec (h.2 r hr)⟩

private theorem isLeftDelimSRS_rev_of_right {α : Type} [DecidableEq α] {delim : α} {D R : SRS α}
    (h : isRightDelimSRS delim D R = true) :
    isLeftDelimSRS delim (srsRev D) (srsRev R) = true := by
  unfold isRightDelimSRS at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  unfold isLeftDelimSRS
  simp only [Bool.and_eq_true, List.all_eq_true, srsRev, List.mem_map]
  constructor
  · rintro _ ⟨r, hr, rfl⟩
    exact h.1 r hr
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨hne, hl, hr'⟩ := avoidsDelimRule_spec (h.2 r hr)
    cases hrev : r.lhs.reverse with
    | nil =>
      exfalso
      apply hne
      have := congrArg List.reverse hrev
      simpa using this
    | cons a l =>
      have hrev_no : delim ∉ r.lhs.reverse := by simpa [List.mem_reverse] using hl
      rw [hrev] at hrev_no
      simp only [avoidsDelimRule, ruleRev, hrev, decide_eq_true_eq]
      exact ⟨hrev_no, by simpa [List.mem_reverse] using hr'⟩

private theorem p_eq_nil_of_singleLeftDelim_mem {α : Type} {delim : α} {mid p q : List α}
    {lhs : List α} (hmid : delim ∉ mid) (hdelim : delim ∈ lhs)
    (heq : delim :: mid = p ++ lhs ++ q) : p = [] := by
  cases p with
  | nil => rfl
  | cons x p' =>
    exfalso
    simp only [List.cons_append] at heq
    injection heq with _ htail
    apply hmid
    rw [htail]
    simp [hdelim]

private theorem singleLeftDelim_inv_rule {α : Type} [DecidableEq α] {delim : α} {B R : SRS α}
    (hBR : isLeftDelimSRS delim B R = true)
    {s t : List α} (hs : SingleLeftDelim delim s) (hstep : Step (B ++ R) s t) :
    SingleLeftDelim delim t := by
  obtain ⟨hB, hR⟩ := isLeftDelimSRS_spec hBR
  rcases hs with ⟨mid, hmid, rfl⟩
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp hstep
  rcases List.mem_append.mp hr with hrB | hrR
  · obtain ⟨pre, post, hlhs, hrhs, _, hpost⟩ := hB r hrB
    have hdl : delim ∈ r.lhs := by rw [hlhs]; simp
    have hp : p = [] := p_eq_nil_of_singleLeftDelim_mem hmid hdl hs_eq
    subst hp
    rw [hlhs] at hs_eq
    simp only [List.nil_append, List.cons_append] at hs_eq
    injection hs_eq with _ hmid_eq
    have hq_no : delim ∉ q := fun hq => hmid (by rw [hmid_eq]; simp [hq])
    rw [ht_eq, hrhs]
    refine ⟨post ++ q, ?_, by simp [List.append_assoc]⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hpost h1
    · exact hq_no h2
  · obtain ⟨hne, hlhs_no, hrhs_no⟩ := hR r hrR
    cases hp : p with
    | nil =>
      exfalso
      rw [hp] at hs_eq
      simp only [List.nil_append] at hs_eq
      cases hl : r.lhs with
      | nil => exact hne hl
      | cons a rest =>
        rw [hl] at hs_eq
        simp only [List.cons_append] at hs_eq
        injection hs_eq with ha _
        apply hlhs_no
        rw [hl, ← ha]
        simp
    | cons x p' =>
      rw [hp] at hs_eq ht_eq
      simp only [List.cons_append] at hs_eq ht_eq
      injection hs_eq with hx hmid_eq
      subst hx
      have hp'_no : delim ∉ p' := fun h => hmid (by rw [hmid_eq]; simp [h])
      have hq_no : delim ∉ q := fun h => hmid (by rw [hmid_eq]; simp [h])
      refine ⟨p' ++ r.rhs ++ q, ?_, ht_eq⟩
      intro hmem
      simp only [List.mem_append] at hmem
      rcases hmem with (h1 | h2) | h3
      · exact hp'_no h1
      · exact hrhs_no h2
      · exact hq_no h3

theorem terminatesOn_left_delim_step {α : Type} [DecidableEq α] {delim : α}
    (B R Q R' : SRS α) (hBR : isLeftDelimSRS delim B R = true)
    (hQ : ∀ r ∈ Q, r ∈ B) (hR' : ∀ r ∈ R', r ∈ B ∨ r ∈ R)
    (htop : RelTopSN Q R') (hterm : TerminatesOn R' (SingleLeftDelim delim)) :
    TerminatesOn (Q ++ R') (SingleLeftDelim delim) := by
  obtain ⟨hB, _⟩ := isLeftDelimSRS_spec hBR
  refine left_anchor_top_reduction Q R' (SingleLeftDelim delim) ?_ ?_ htop hterm
  · intro s t hs hstep
    have hsub : ∀ r ∈ Q ++ R', r ∈ B ++ R := by
      intro r hr
      rcases List.mem_append.mp hr with hrQ | hrR'
      · exact List.mem_append_left R (hQ r hrQ)
      · exact List.mem_append.mpr (hR' r hrR')
    exact singleLeftDelim_inv_rule hBR hs (hstep.mono hsub)
  · intro p q r hrQ hs
    rcases hs with ⟨mid, hmid, h_eq⟩
    obtain ⟨pre, _, hlhs, _, _, _⟩ := hB r (hQ r hrQ)
    have hdl : delim ∈ r.lhs := by rw [hlhs]; simp
    exact p_eq_nil_of_singleLeftDelim_mem hmid hdl h_eq.symm

private theorem no_delim_step_R {α : Type} [DecidableEq α] {delim : α} {B R : SRS α}
    (hBR : isLeftDelimSRS delim B R = true)
    {s t : List α} (hno : delim ∉ s) (hstep : Step (B ++ R) s t) :
    Step R s t ∧ delim ∉ t := by
  obtain ⟨hB, hR⟩ := isLeftDelimSRS_spec hBR
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp hstep
  rcases List.mem_append.mp hr with hrB | hrR
  · exfalso
    obtain ⟨_, _, hlhs, _, _, _⟩ := hB r hrB
    apply hno
    rw [hs_eq, hlhs]
    simp
  · obtain ⟨_, hlhs_no, hrhs_no⟩ := hR r hrR
    have hp_no : delim ∉ p := fun h => hno (by rw [hs_eq]; simp [h])
    have hq_no : delim ∉ q := fun h => hno (by rw [hs_eq]; simp [h])
    refine ⟨step_iff.mpr ⟨p, q, r, hrR, hs_eq, ht_eq⟩, ?_⟩
    rw [ht_eq]
    intro hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (h1 | h2) | h3
    · exact hp_no h1
    · exact hrhs_no h2
    · exact hq_no h3

private theorem split_last_delim {α : Type} [DecidableEq α] (delim : α) (s : List α)
    (hs : delim ∈ s) :
    ∃ u v, delim ∉ v ∧ s = u ++ (delim :: v) := by
  have hrev_mem : delim ∈ s.reverse := List.mem_reverse.mpr hs
  have hsplit : ∀ l : List α, delim ∈ l → ∃ a b, delim ∉ a ∧ l = a ++ delim :: b := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro hx
      by_cases hxd : x = delim
      · subst hxd; exact ⟨[], xs, List.not_mem_nil _, rfl⟩
      · simp only [List.mem_cons] at hx
        obtain ⟨a, b, ha, h_eq⟩ := ih (hx.resolve_left (Ne.symm hxd))
        exact ⟨x :: a, b, by simp [Ne.symm hxd, ha], by rw [h_eq]; rfl⟩
  obtain ⟨a, b, ha, h_eq⟩ := hsplit s.reverse hrev_mem
  refine ⟨b.reverse, a.reverse, ?_, ?_⟩
  · simpa [List.mem_reverse] using ha
  · have := congrArg List.reverse h_eq
    simpa [List.reverse_append, List.append_assoc] using this

private theorem step_split_last_delim {α : Type} [DecidableEq α] {delim : α} {B R : SRS α}
    (hBR : isLeftDelimSRS delim B R = true)
    {u v w : List α} (hv : delim ∉ v) (hstep : Step (B ++ R) (u ++ (delim :: v)) w) :
    (∃ u', w = u' ++ (delim :: v) ∧ Step (B ++ R) u u') ∨
    (∃ v', delim ∉ v' ∧ w = u ++ (delim :: v') ∧ Step (B ++ R) (delim :: v) (delim :: v')) := by
  obtain ⟨hB, hR⟩ := isLeftDelimSRS_spec hBR
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp hstep
  have hlen_lt_or_ge : p.length < u.length ∨ u.length ≤ p.length := Nat.lt_or_ge p.length u.length
  rcases hlen_lt_or_ge with hlt | hge
  · -- `p.length < u.length`: redex must be strictly inside `u`, since no rule has `delim` in the tail of `lhs`
    have hle_end : p.length + r.lhs.length ≤ u.length := by
      apply Classical.byContradiction
      intro hnot
      have hgt_end : u.length < p.length + r.lhs.length := Nat.lt_of_not_le hnot
      have h_idx : u.length - p.length < r.lhs.length := by omega
      have h_pos : 0 < u.length - p.length := by omega
      have helem_s : (u ++ (delim :: v))[u.length]? = some delim := by
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp
      have helem_p : (p ++ r.lhs ++ q)[u.length]? = some r.lhs[u.length - p.length] := by
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_of_lt hlt)]
        rw [List.getElem?_append_left (by omega)]
        rw [List.getElem?_eq_getElem h_idx]
      have heq_opt : (u ++ (delim :: v))[u.length]? = (p ++ r.lhs ++ q)[u.length]? :=
        congrArg (fun l => l[u.length]?) hs_eq
      rw [helem_s, helem_p] at heq_opt
      injection heq_opt with hchar
      have hmem_tail : delim ∈ r.lhs.tail := by
        cases hl : r.lhs with
        | nil => simp [hl] at h_idx
        | cons a rest =>
          have h1 : u.length - p.length - 1 < rest.length := by
            rw [hl] at h_idx; simp at h_idx; omega
          have hidx_cons : u.length - p.length < (a :: rest).length := by
            rw [← hl]; exact h_idx
          have hget_gen : ∀ (k : Nat) (hk : k < (a :: rest).length) (hk1 : k - 1 < rest.length),
              0 < k → (a :: rest)[k]'hk = rest[k - 1]'hk1 := by
            intro k hk hk1 hpos'
            cases k with
            | zero => omega
            | succ m => rfl
          have hget := hget_gen (u.length - p.length) hidx_cons h1 h_pos
          have hchar' : delim = rest[u.length - p.length - 1]'h1 := by
            rw [← hget]
            simpa [hl] using hchar
          simp only [hl, List.tail_cons]
          rw [hchar']
          exact List.getElem_mem h1
      rcases List.mem_append.mp hr with hrB | hrR
      · obtain ⟨pre, _, hlhs, _, hpre, _⟩ := hB r hrB
        rw [hlhs] at hmem_tail
        exact hpre hmem_tail
      · obtain ⟨_, hlhs_no, _⟩ := hR r hrR
        apply hlhs_no
        cases hl : r.lhs with
        | nil => simp [hl] at hmem_tail
        | cons a rest =>
          rw [hl] at hmem_tail
          exact List.mem_cons_of_mem a hmem_tail
    left
    have hu_take : u = p ++ r.lhs ++ (u.drop (p.length + r.lhs.length)) := by
      have htake_p : u.take p.length = p := by
        have h := congrArg (List.take p.length) hs_eq
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at h
        rw [List.append_assoc, List.take_left' rfl] at h
        exact h
      have hdrop_p : (u ++ (delim :: v)).drop p.length = r.lhs ++ q := by
        have h := congrArg (List.drop p.length) hs_eq
        rw [List.append_assoc, List.drop_left' rfl] at h
        exact h
      have hdrop_u : u.drop p.length ++ (delim :: v) = r.lhs ++ q := by
        rwa [← List.drop_append_of_le_length (Nat.le_of_lt hlt)]
      have htake_lhs : (u.drop p.length).take r.lhs.length = r.lhs := by
        have h := congrArg (List.take r.lhs.length) hdrop_u
        have hlen_d : r.lhs.length ≤ (u.drop p.length).length := by simp; omega
        rw [List.take_append_of_le_length hlen_d, List.take_left' rfl] at h
        exact h
      calc u = u.take p.length ++ u.drop p.length := (List.take_append_drop p.length u).symm
        _ = p ++ ((u.drop p.length).take r.lhs.length ++ (u.drop p.length).drop r.lhs.length) := by
            rw [htake_p, List.take_append_drop]
        _ = p ++ r.lhs ++ u.drop (p.length + r.lhs.length) := by
            rw [htake_lhs, List.drop_drop, Nat.add_comm, List.append_assoc]
    let u'' := u.drop (p.length + r.lhs.length)
    have hq_eq : q = u'' ++ (delim :: v) := by
      have h1 : p ++ r.lhs ++ (u'' ++ (delim :: v)) = p ++ r.lhs ++ q := by
        calc p ++ r.lhs ++ (u'' ++ (delim :: v))
            = (p ++ r.lhs ++ u'') ++ (delim :: v) := by simp [List.append_assoc]
          _ = u ++ (delim :: v) := by rw [← hu_take]
          _ = p ++ r.lhs ++ q := hs_eq
      exact (List.append_cancel_left (by simpa [List.append_assoc] using h1 :
        (p ++ r.lhs) ++ (u'' ++ (delim :: v)) = (p ++ r.lhs) ++ q)).symm
    refine ⟨p ++ r.rhs ++ u'', ?_, ?_⟩
    · rw [ht_eq, hq_eq]; simp [List.append_assoc]
    · have hst : Step (B ++ R) (p ++ r.lhs ++ u'') (p ++ r.rhs ++ u'') := Step.mk p u'' r hr
      rwa [← hu_take] at hst
  · right
    have hp_split : p = u ++ p.drop u.length := by
      have h := congrArg (List.take u.length) hs_eq
      rw [List.take_left' rfl, List.append_assoc, List.take_append_of_le_length hge] at h
      calc p = p.take u.length ++ p.drop u.length := (List.take_append_drop u.length p).symm
        _ = u ++ p.drop u.length := by rw [← h]
    let p' := p.drop u.length
    have hv_eq : delim :: v = p' ++ r.lhs ++ q := by
      have h1 : u ++ (delim :: v) = u ++ (p' ++ r.lhs ++ q) := by
        calc u ++ (delim :: v) = p ++ r.lhs ++ q := hs_eq
          _ = (u ++ p') ++ r.lhs ++ q := by rw [← hp_split]
          _ = u ++ (p' ++ r.lhs ++ q) := by simp [List.append_assoc]
      exact List.append_cancel_left h1
    have hstep_v : Step (B ++ R) (delim :: v) (p' ++ r.rhs ++ q) := by
      rw [hv_eq]
      exact Step.mk p' q r hr
    obtain ⟨v', hv', hv'_eq⟩ := singleLeftDelim_inv_rule hBR ⟨v, hv, rfl⟩ hstep_v
    refine ⟨v', hv', ?_, hv'_eq ▸ hstep_v⟩
    calc w = p ++ r.rhs ++ q := ht_eq
      _ = (u ++ p') ++ r.rhs ++ q := by rw [← hp_split]
      _ = u ++ (p' ++ r.rhs ++ q) := by simp [List.append_assoc]
      _ = u ++ (delim :: v') := by rw [hv'_eq]

private theorem compress_stuttering_sn {α : Type} {R : SRS α}
    (a : Nat → List α)
    (hstep : ∀ i, a i = a (i + 1) ∨ Step R (a i) (a (i + 1)))
    (hinf : ∀ k, ∃ i, k ≤ i ∧ Step R (a i) (a (i + 1))) :
    HasInfiniteSeq (Step R) (a 0) := by
  classical
  have hmin : ∀ k, ∃ i, k ≤ i ∧ Step R (a i) (a (i + 1)) ∧
      ∀ m, k ≤ m → m < i → a m = a (m + 1) := by
    intro k
    obtain ⟨i0, hki0, hi0⟩ := hinf k
    have hex : ∀ m, k ≤ m → Step R (a m) (a (m + 1)) →
        ∃ i, k ≤ i ∧ Step R (a i) (a (i + 1)) ∧
          ∀ j, k ≤ j → j < i → a j = a (j + 1) := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hkm hm
        by_cases hlt : ∃ j, k ≤ j ∧ j < m ∧ Step R (a j) (a (j + 1))
        · obtain ⟨j, hkj, hjm, hj⟩ := hlt
          exact ih j hjm hkj hj
        · refine ⟨m, hkm, hm, fun j hkj hjm => ?_⟩
          rcases hstep j with heq | hst
          · exact heq
          · exact False.elim (hlt ⟨j, hkj, hjm, hst⟩)
    exact hex i0 hki0 hi0
  let nextIdx : Nat → Nat := fun k => Classical.choose (hmin k)
  have next_spec : ∀ k, k ≤ nextIdx k ∧ Step R (a (nextIdx k)) (a (nextIdx k + 1)) ∧
      ∀ m, k ≤ m → m < nextIdx k → a m = a (m + 1) :=
    fun k => Classical.choose_spec (hmin k)
  let idx : Nat → Nat := Nat.rec 0 (fun _ k => nextIdx k + 1)
  have ha_const : ∀ k m, k ≤ m → m ≤ nextIdx k → a k = a m := by
    intro k m hkm hm_le
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero => rfl
    | succ d ih =>
      have hk_d : k + d ≤ nextIdx k := by omega
      have hlt : k + d < nextIdx k := by omega
      rw [ih (Nat.le_add_right k d) hk_d]
      exact (next_spec k).2.2 (k + d) (Nat.le_add_right k d) hlt
  refine ⟨fun n => a (idx n), rfl, fun n => ?_⟩
  have hnext : a (idx n) = a (nextIdx (idx n)) :=
    ha_const (idx n) (nextIdx (idx n)) (next_spec (idx n)).1 (Nat.le_refl _)
  change Step R (a (idx n)) (a (nextIdx (idx n) + 1))
  rw [hnext]
  exact (next_spec (idx n)).2.1

theorem sn_of_left_delim_check {α : Type} [DecidableEq α] {delim : α}
    (B R : SRS α) (hBR : isLeftDelimSRS delim B R = true)
    (hterm : TerminatesOn (B ++ R) (SingleLeftDelim delim))
    (hR : SN R) : SN (B ++ R) := by
  have hmain : ∀ n (s0 : List α), (s0.filter (· == delim)).length = n →
      ¬ HasInfiniteSeq (Step (B ++ R)) s0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s0 hlen ⟨f, hf0, hfstep⟩
      by_cases hs : delim ∈ s0
      · obtain ⟨u0, v0, hv0_no, hs0_eq⟩ := split_last_delim delim s0 hs
        have hf0' : f 0 = u0 ++ (delim :: v0) := hf0.trans hs0_eq
        let stepInv : ∀ i (p : List α × List α),
            delim ∉ p.2 → f i = p.1 ++ (delim :: p.2) →
            ∃ p' : List α × List α, delim ∉ p'.2 ∧ f (i + 1) = p'.1 ++ (delim :: p'.2) ∧
              ((p'.2 = p.2 ∧ Step (B ++ R) p.1 p'.1) ∨
               (p'.1 = p.1 ∧ Step (B ++ R) (delim :: p.2) (delim :: p'.2))) := by
          intro i ⟨u, v⟩ hv hfi
          rcases step_split_last_delim hBR hv (hfi ▸ hfstep i) with
            ⟨u', hw, hst⟩ | ⟨v', hv', hw, hst⟩
          · exact ⟨⟨u', v⟩, hv, hw, Or.inl ⟨rfl, hst⟩⟩
          · exact ⟨⟨u, v'⟩, hv', hw, Or.inr ⟨rfl, hst⟩⟩
        let rawSeq : ∀ i, { p : List α × List α // delim ∉ p.2 ∧ f i = p.1 ++ (delim :: p.2) } :=
          Nat.rec ⟨⟨u0, v0⟩, hv0_no, hf0'⟩ (fun j st =>
            let ex := stepInv j st.1 st.2.1 st.2.2
            ⟨Classical.choose ex, (Classical.choose_spec ex).1, (Classical.choose_spec ex).2.1⟩)
        let uSeq : Nat → List α := fun i => (rawSeq i).1.1
        let vSeq : Nat → List α := fun i => delim :: (rawSeq i).1.2
        have stepSpec : ∀ i,
            (vSeq (i + 1) = vSeq i ∧ Step (B ++ R) (uSeq i) (uSeq (i + 1))) ∨
            (uSeq (i + 1) = uSeq i ∧ Step (B ++ R) (vSeq i) (vSeq (i + 1))) := by
          intro i
          have hsp := (Classical.choose_spec (stepInv i (rawSeq i).1 (rawSeq i).2.1 (rawSeq i).2.2)).2.2
          rcases hsp with ⟨hv, hst⟩ | ⟨hu, hst⟩
          · exact Or.inl ⟨congrArg (delim :: ·) hv, hst⟩
          · exact Or.inr ⟨hu, hst⟩
        have hu_step : ∀ i, uSeq i = uSeq (i + 1) ∨ Step (B ++ R) (uSeq i) (uSeq (i + 1)) := by
          intro i
          rcases stepSpec i with ⟨_, hst⟩ | ⟨heq, _⟩
          · exact Or.inr hst
          · exact Or.inl heq.symm
        by_cases hinfU : ∀ k, ∃ i, k ≤ i ∧ Step (B ++ R) (uSeq i) (uSeq (i + 1))
        · have hlt_len : (u0.filter (· == delim)).length < n := by
            rw [← hlen, hs0_eq, List.filter_append]
            simp [List.length_append]
          exact ih (u0.filter (· == delim)).length hlt_len u0 rfl
            (compress_stuttering_sn uSeq hu_step hinfU)
        · have hfinU : ∃ k0, ∀ i, k0 ≤ i → ¬ Step (B ++ R) (uSeq i) (uSeq (i + 1)) :=
            Classical.byContradiction fun hnone =>
              hinfU fun k => Classical.byContradiction fun hno =>
                hnone ⟨k, fun i hki hi => hno ⟨i, hki, hi⟩⟩
          obtain ⟨k0, hk0⟩ := hfinU
          have hv_single : SingleLeftDelim delim (vSeq k0) :=
            ⟨(rawSeq k0).1.2, (rawSeq k0).2.1, rfl⟩
          refine hterm (vSeq k0) hv_single ⟨fun j => vSeq (k0 + j), rfl, fun j => ?_⟩
          rcases stepSpec (k0 + j) with ⟨_, hstU⟩ | ⟨_, hstV⟩
          · exact False.elim (hk0 (k0 + j) (Nat.le_add_right k0 j) hstU)
          · simpa [Nat.add_assoc] using hstV
      · have hno_all : ∀ i, delim ∉ f i := by
          intro i
          induction i with
          | zero => simpa [hf0] using hs
          | succ j ihj => exact (no_delim_step_R hBR ihj (hfstep j)).2
        exact hR s0 trivial ⟨f, hf0, fun i => (no_delim_step_R hBR (hno_all i) (hfstep i)).1⟩
  intro s0 _ hinf
  exact hmain (s0.filter (· == delim)).length s0 rfl hinf

theorem sn_of_right_delim_check {α : Type} [DecidableEq α] {delim : α}
    (D R : SRS α) (hDR : isRightDelimSRS delim D R = true)
    (hterm : TerminatesOn (srsRev D ++ srsRev R) (SingleLeftDelim delim))
    (hR : SN R) : SN (D ++ R) := by
  have hrev_sn : SN (srsRev D ++ srsRev R) :=
    sn_of_left_delim_check (delim := delim) (srsRev D) (srsRev R) (isLeftDelimSRS_rev_of_right hDR) hterm
      (sn_rev_iff.mpr hR)
  have hsub : ∀ r ∈ srsRev (D ++ R), r ∈ srsRev D ++ srsRev R := by
    intro r hr
    simp only [srsRev, List.mem_map, List.mem_append] at hr ⊢
    rcases hr with ⟨r0, hrD | hrR, rfl⟩
    · exact Or.inl ⟨r0, hrD, rfl⟩
    · exact Or.inr ⟨r0, hrR, rfl⟩
  exact sn_rev_iff.mp (sn_mono hsub hrev_sn)

theorem sn_of_right_delim_relTopSN_1 {α : Type} [DecidableEq α] {delim : α}
    (D R : SRS α) (hDR : isRightDelimSRS delim D R = true)
    (htop : RelTopSN (srsRev D) (srsRev R))
    (hR : SN R) : SN (D ++ R) := by
  have hrev_BR := isLeftDelimSRS_rev_of_right hDR
  have htermR : TerminatesOn (srsRev R) (SingleLeftDelim delim) :=
    terminatesOn_of_sn (sn_rev_iff.mpr hR)
  have hterm : TerminatesOn (srsRev D ++ srsRev R) (SingleLeftDelim delim) :=
    terminatesOn_left_delim_step (srsRev D) (srsRev R) (srsRev D) (srsRev R)
      hrev_BR (fun _ h => h) (fun _ h => Or.inr h) htop htermR
  exact sn_of_right_delim_check (delim := delim) D R hDR hterm hR

/-! ## 1. Track C End-to-End Certificates (`W'`, `F`, `T \ {r}`, `CEven`, `TOdd`) -/


def trackc_zantema_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def trackc_zantema_cert_0 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[1, 0], [0, 1]], [1, 1])
      | Sym.t => ([[1, 0], [0, 0]], [1, 0])
      | Sym.d0 => ([[1, 0], [0, 1]], [2, 0])
      | Sym.d1 => ([[1, 0], [1, 0]], [2, 2])
      | Sym.d2 => ([[1, 0], [1, 0]], [2, 2])
      | Sym.lmark => ([[1, 0], [0, 0]], [0, 0])
      | Sym.rmark => ([[1, 2], [0, 0]], [0, 0])

def trackc_zantema_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def trackc_zantema_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_zantema_step_0_rel : RelSN trackc_zantema_T_0 trackc_zantema_R_1 := by
  apply relSN_rev_iff.mp
  exact natural_matrix_rel_sound trackc_zantema_cert_0 allSyms (srsRev trackc_zantema_T_0) (srsRev trackc_zantema_R_1) allSyms_complete (by decide)

def trackc_zantema_cert_1 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[1]], [0])
      | Sym.t => ([[1]], [0])
      | Sym.d0 => ([[1]], [1])
      | Sym.d1 => ([[1]], [1])
      | Sym.d2 => ([[1]], [1])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_zantema_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def trackc_zantema_R_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem trackc_zantema_step_1_rel : RelSN trackc_zantema_T_1 trackc_zantema_R_2 := by
  exact natural_matrix_rel_sound trackc_zantema_cert_1 allSyms trackc_zantema_T_1 trackc_zantema_R_2 allSyms_complete (by decide)

def trackc_zantema_cert_2 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[2]], [0])
      | Sym.t => ([[2]], [0])
      | Sym.d0 => ([[1]], [1])
      | Sym.d1 => ([[1]], [1])
      | Sym.d2 => ([[1]], [1])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_zantema_T_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def trackc_zantema_R_3 : SRS Sym := []

theorem trackc_zantema_step_2_rel : RelSN trackc_zantema_T_2 trackc_zantema_R_3 := by
  exact natural_matrix_rel_sound trackc_zantema_cert_2 allSyms trackc_zantema_T_2 trackc_zantema_R_3 allSyms_complete (by decide)

private theorem trackc_zantema_empty_sn : SN trackc_zantema_R_3 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step trackc_zantema_R_3 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [trackc_zantema_R_3] at hr
  exact hno _ _ (hf 0)

theorem trackc_zantema_sn_stage_2 : SN trackc_zantema_R_2 := by
  exact relSN_rule_removal trackc_zantema_step_2_rel (by decide) trackc_zantema_empty_sn

theorem trackc_zantema_sn_stage_1 : SN trackc_zantema_R_1 := by
  exact relSN_rule_removal trackc_zantema_step_1_rel (by decide) trackc_zantema_sn_stage_2

theorem trackc_zantema_sn : SN trackc_zantema_rules := by
  exact relSN_rule_removal trackc_zantema_step_0_rel (by decide) trackc_zantema_sn_stage_1


theorem sn_W'_certified : SN W'_rules :=
  sn_mono (by decide) trackc_zantema_sn

theorem w_convergent_certified : WConvergent :=
  w_convergent_of_sn_W' sn_W'_certified


def trackc_farkas_F_relDX_rules : SRS Sym := [
    { lhs := [Sym.d1, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.d0, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.d1, Sym.f, Sym.rmark], rhs := [Sym.d1, Sym.rmark] },
    { lhs := [Sym.d1, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.d2, Sym.rmark] },
    { lhs := [Sym.d2, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.d2, Sym.rmark] }
  ]

def trackc_farkas_F_relDX_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

private theorem trackc_farkas_F_relDX_rel_step {Sym : Type} {T S R W : SRS Sym}
    (hT : RelSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S)
    (hSW : RelSN S W) : RelSN R W := by
  intro f hstep hinfR
  have hsplitR : ∀ {a b}, Step R a b → Step T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with
    | mk p q r hr =>
      rcases hcov r hr with hrT | hrS
      · exact Or.inl (Step.mk p q r hrT)
      · exact Or.inr (Step.mk p q r (List.mem_append_left W hrS))
  have hsplit : ∀ i, Step T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := by
    intro i
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ Step T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfinT : ∃ k, ∀ i, k ≤ i → ¬ Step T (f i) (f (i + 1)) :=
      Classical.byContradiction fun hnone =>
        hinfT fun k => Classical.byContradiction fun hno => hnone ⟨k, fun i hki hTi => hno ⟨i, hki, hTi⟩⟩
    obtain ⟨k, hk⟩ := hfinT
    have hnotT_to_S : ∀ {a b}, Step R a b → ¬ Step T a b → Step S a b := by
      intro a b hab hnt
      cases hab with
      | mk p q r hr =>
        rcases hcov r hr with hrT | hrS
        · exact False.elim (hnt (Step.mk p q r hrT))
        · exact Step.mk p q r hrS
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · have hnotT := hk (k + j) (Nat.le_add_right k j)
      rcases hsplit (k + j) with hTi | hSWi
      · exact False.elim (hnotT hTi)
      · simpa [Nat.add_assoc] using step_append_iff.mp hSWi
    · obtain ⟨i, hki, hRi⟩ := hinfR (k + m)
      have hnotT := hk i (Nat.le_trans (Nat.le_add_right k m) hki)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩
      simpa [hd, Nat.add_assoc] using hnotT_to_S hRi hnotT

def trackc_farkas_F_relDX_cert_0 : ArcticRuleCert (Sym) where
  dim := 5
  interp :=
    fun
      | Sym.f => ([[none, none, none, none, none], [none, none, (some 0), none, none], [none, none, none, none, none], [none, (some 2), none, none, none], [(some 0), (some 2), (some 1), (some 0), (some 2)]], [(some 0), none, (some 1), (some 2), none])
      | Sym.t => ([[none, none, none, none, none], [(some 0), none, none, none, none], [none, none, none, none, none], [(some 1), none, none, (some 2), none], [none, (some 0), (some 1), (some 0), (some 2)]], [(some 0), none, none, (some 1), (some 0)])
      | Sym.d0 => ([[none, none, none, none, none], [(some 0), none, none, (some 1), (some 2)], [(some 1), none, none, (some 2), (some 3)], [none, (some 3), (some 2), none, (some 3)], [none, (some 1), (some 1), none, (some 4)]], [(some 0), none, (some 1), none, none])
      | Sym.d1 => ([[(some 2), none, none, none, (some 4)], [none, (some 1), none, none, none], [none, (some 2), none, none, none], [(some 1), none, none, none, (some 3)], [none, none, (some 3), (some 0), (some 4)]], [(some 1), (some 1), (some 2), none, none])
      | Sym.d2 => ([[(some 1), none, none, (some 2), none], [none, none, none, (some 0), none], [none, none, none, none, none], [(some 0), none, none, (some 1), none], [none, (some 0), (some 3), none, (some 4)]], [(some 1), (some 0), (some 1), none, none])
      | Sym.lmark => ([[none, none, none, none, none], [none, none, none, none, none], [none, none, none, none, none], [none, none, none, none, none], [none, none, none, none, none]], [(some 4), none, (some 3), none, none])
      | Sym.rmark => ([[none, (some 0), none, none, none], [none, none, none, none, none], [none, none, none, none, none], [none, none, none, none, none], [none, none, none, none, none]], [(some 0), none, none, none, none])

def trackc_farkas_F_relDX_T_0 : SRS Sym := [
    { lhs := [Sym.d1, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.d0, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.d1, Sym.f, Sym.rmark], rhs := [Sym.d1, Sym.rmark] },
    { lhs := [Sym.d1, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.d2, Sym.rmark] },
    { lhs := [Sym.d2, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.d2, Sym.rmark] }
  ]
def trackc_farkas_F_relDX_R_1 : SRS Sym := []

theorem trackc_farkas_F_relDX_step_0_rel : RelTopSN (srsRev trackc_farkas_F_relDX_T_0) (srsRev (trackc_farkas_F_relDX_R_1 ++ trackc_farkas_F_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_farkas_F_relDX_cert_0 allSyms (srsRev trackc_farkas_F_relDX_T_0) (srsRev (trackc_farkas_F_relDX_R_1 ++ trackc_farkas_F_relDX_weak)) allSyms_complete (by decide)

theorem relTopSN_DF_rev_over_X_rev : RelTopSN (srsRev DF_rules) (srsRev X_rules) :=
  arctic_matrix_rel_top_sound trackc_farkas_F_relDX_cert_0 allSyms
    (srsRev DF_rules) (srsRev X_rules) allSyms_complete (by decide)

theorem sn_F_certified : SN F_rules :=
  sn_of_right_delim_relTopSN_1 (delim := Sym.rmark) DF_rules X_rules (by decide)
    relTopSN_DF_rev_over_X_rev sn_T_minus_DT

theorem farkas_convergent_certified : FConvergent :=
  farkas_convergent_of_sn_F sn_F_certified


def trackc_T_without_0_rules : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def trackc_T_without_0_cert_0 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[1, 0], [0, 0]], [1, 0])
      | Sym.t => ([[1, 0], [0, 1]], [1, 1])
      | Sym.d0 => ([[1, 0], [1, 0]], [2, 2])
      | Sym.d1 => ([[1, 0], [1, 0]], [2, 2])
      | Sym.d2 => ([[1, 0], [0, 1]], [2, 0])
      | Sym.lmark => ([[1, 0], [0, 0]], [0, 1])
      | Sym.rmark => ([[1, 1], [0, 0]], [0, 0])

def trackc_T_without_0_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def trackc_T_without_0_R_1 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_T_without_0_step_0_rel : RelSN trackc_T_without_0_T_0 trackc_T_without_0_R_1 := by
  apply relSN_rev_iff.mp
  exact natural_matrix_rel_sound trackc_T_without_0_cert_0 allSyms (srsRev trackc_T_without_0_T_0) (srsRev trackc_T_without_0_R_1) allSyms_complete (by decide)

def trackc_T_without_0_cert_1 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[1, 0], [0, 0]], [0, 0])
      | Sym.t => ([[1, 0], [0, 0]], [0, 1])
      | Sym.d0 => ([[1, 0], [0, 0]], [0, 0])
      | Sym.d1 => ([[1, 0], [0, 0]], [0, 0])
      | Sym.d2 => ([[1, 0], [0, 0]], [0, 1])
      | Sym.lmark => ([[1, 1], [0, 0]], [0, 0])
      | Sym.rmark => ([[1, 0], [0, 0]], [0, 0])

def trackc_T_without_0_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def trackc_T_without_0_R_2 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem trackc_T_without_0_step_1_rel : RelSN trackc_T_without_0_T_1 trackc_T_without_0_R_2 := by
  exact natural_matrix_rel_sound trackc_T_without_0_cert_1 allSyms trackc_T_without_0_T_1 trackc_T_without_0_R_2 allSyms_complete (by decide)


def trackc_T_without_0_cert_2 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 1), none], [none, (some 0)]], [none, none])
      | (Sym.f, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.t, false) => ([[(some 1), none], [(some 2), none]], [none, none])
      | (Sym.t, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.d0, false) => ([[(some 1), none], [none, none]], [(some 0), none])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 1), (some 0)], [(some 1), (some 1)]], [(some 0), (some 0)])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[(some 1), (some 0)], [(some 2), (some 1)]], [(some 0), (some 0)])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.lmark, true) => ([[none, (some 1)], [none, none]], [(some 0), none])
      | (Sym.rmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem trackc_T_without_0_step_2_sn : SN trackc_T_without_0_R_2 := by
  apply dp_sound (by decide)
  exact arctic_matrix_rel_top_sound trackc_T_without_0_cert_2 dpSyms (dpSRS trackc_T_without_0_R_2) (mapUnmarked trackc_T_without_0_R_2) dpSyms_complete (by decide)

theorem trackc_T_without_0_sn_from_trackc_T_without_0_R_1 : SN trackc_T_without_0_R_1 := by
  exact relSN_rule_removal trackc_T_without_0_step_1_rel (by decide) trackc_T_without_0_step_2_sn

theorem trackc_T_without_0_sn_from_trackc_T_without_0_rules : SN trackc_T_without_0_rules := by
  exact relSN_rule_removal trackc_T_without_0_step_0_rel (by decide) trackc_T_without_0_sn_from_trackc_T_without_0_R_1

theorem trackc_T_without_0_sn : SN trackc_T_without_0_rules := trackc_T_without_0_sn_from_trackc_T_without_0_rules


theorem sn_T_without_0 : SN (TWithout { lhs := [.f, .rmark], rhs := [.rmark] }) :=
  sn_mono (by decide) trackc_T_without_0_sn


def trackc_T_without_1_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def trackc_T_without_1_cert_0 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[1]], [1])
      | Sym.t => ([[1]], [1])
      | Sym.d0 => ([[1]], [2])
      | Sym.d1 => ([[1]], [2])
      | Sym.d2 => ([[1]], [2])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_T_without_1_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def trackc_T_without_1_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_T_without_1_step_0_rel : RelSN trackc_T_without_1_T_0 trackc_T_without_1_R_1 := by
  exact natural_matrix_rel_sound trackc_T_without_1_cert_0 allSyms trackc_T_without_1_T_0 trackc_T_without_1_R_1 allSyms_complete (by decide)

def trackc_T_without_1_cert_1 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[1]], [0])
      | Sym.t => ([[1]], [0])
      | Sym.d0 => ([[1]], [1])
      | Sym.d1 => ([[1]], [1])
      | Sym.d2 => ([[1]], [1])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_T_without_1_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def trackc_T_without_1_R_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem trackc_T_without_1_step_1_rel : RelSN trackc_T_without_1_T_1 trackc_T_without_1_R_2 := by
  exact natural_matrix_rel_sound trackc_T_without_1_cert_1 allSyms trackc_T_without_1_T_1 trackc_T_without_1_R_2 allSyms_complete (by decide)

def trackc_T_without_1_cert_2 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[2]], [0])
      | Sym.t => ([[2]], [0])
      | Sym.d0 => ([[1]], [1])
      | Sym.d1 => ([[1]], [1])
      | Sym.d2 => ([[1]], [1])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_T_without_1_T_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def trackc_T_without_1_R_3 : SRS Sym := []

theorem trackc_T_without_1_step_2_rel : RelSN trackc_T_without_1_T_2 trackc_T_without_1_R_3 := by
  exact natural_matrix_rel_sound trackc_T_without_1_cert_2 allSyms trackc_T_without_1_T_2 trackc_T_without_1_R_3 allSyms_complete (by decide)

private theorem trackc_T_without_1_empty_sn : SN trackc_T_without_1_R_3 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step trackc_T_without_1_R_3 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [trackc_T_without_1_R_3] at hr
  exact hno _ _ (hf 0)

theorem trackc_T_without_1_sn_stage_2 : SN trackc_T_without_1_R_2 := by
  exact relSN_rule_removal trackc_T_without_1_step_2_rel (by decide) trackc_T_without_1_empty_sn

theorem trackc_T_without_1_sn_stage_1 : SN trackc_T_without_1_R_1 := by
  exact relSN_rule_removal trackc_T_without_1_step_1_rel (by decide) trackc_T_without_1_sn_stage_2

theorem trackc_T_without_1_sn : SN trackc_T_without_1_rules := by
  exact relSN_rule_removal trackc_T_without_1_step_0_rel (by decide) trackc_T_without_1_sn_stage_1


theorem sn_T_without_1 : SN (TWithout { lhs := [.t, .rmark], rhs := [.d2, .rmark] }) :=
  sn_mono (by decide) trackc_T_without_1_sn


def trackc_T_without_2_relB_rules : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def trackc_T_without_2_relB_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

private theorem trackc_T_without_2_relB_rel_step {Sym : Type} {T S R W : SRS Sym}
    (hT : RelSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S)
    (hSW : RelSN S W) : RelSN R W := by
  intro f hstep hinfR
  have hsplitR : ∀ {a b}, Step R a b → Step T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with
    | mk p q r hr =>
      rcases hcov r hr with hrT | hrS
      · exact Or.inl (Step.mk p q r hrT)
      · exact Or.inr (Step.mk p q r (List.mem_append_left W hrS))
  have hsplit : ∀ i, Step T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := by
    intro i
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ Step T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfinT : ∃ k, ∀ i, k ≤ i → ¬ Step T (f i) (f (i + 1)) :=
      Classical.byContradiction fun hnone =>
        hinfT fun k => Classical.byContradiction fun hno => hnone ⟨k, fun i hki hTi => hno ⟨i, hki, hTi⟩⟩
    obtain ⟨k, hk⟩ := hfinT
    have hnotT_to_S : ∀ {a b}, Step R a b → ¬ Step T a b → Step S a b := by
      intro a b hab hnt
      cases hab with
      | mk p q r hr =>
        rcases hcov r hr with hrT | hrS
        · exact False.elim (hnt (Step.mk p q r hrT))
        · exact Step.mk p q r hrS
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · have hnotT := hk (k + j) (Nat.le_add_right k j)
      rcases hsplit (k + j) with hTi | hSWi
      · exact False.elim (hnotT hTi)
      · simpa [Nat.add_assoc] using step_append_iff.mp hSWi
    · obtain ⟨i, hki, hRi⟩ := hinfR (k + m)
      have hnotT := hk i (Nat.le_trans (Nat.le_add_right k m) hki)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩
      simpa [hd, Nat.add_assoc] using hnotT_to_S hRi hnotT

def trackc_T_without_2_relB_cert_0 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[none, (some 0), none], [none, none, none], [(some 0), none, none]], [(some 0), none, none])
      | Sym.t => ([[none, none, none], [none, none, (some 1)], [none, none, none]], [(some 2), (some 2), (some 1)])
      | Sym.d0 => ([[none, none, none], [none, none, none], [none, none, (some 1)]], [(some 0), none, (some 2)])
      | Sym.d1 => ([[none, none, none], [none, (some 1), none], [none, none, none]], [(some 2), none, (some 1)])
      | Sym.d2 => ([[none, none, none], [none, none, none], [none, none, none]], [(some 1), (some 2), none])
      | Sym.lmark => ([[none, (some 0), (some 0)], [none, none, none], [none, none, none]], [(some 0), none, none])
      | Sym.rmark => ([[none, none, none], [none, none, none], [none, none, none]], [(some 0), none, none])

def trackc_T_without_2_relB_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]
def trackc_T_without_2_relB_R_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_T_without_2_relB_step_0_rel : RelTopSN trackc_T_without_2_relB_T_0 (trackc_T_without_2_relB_R_1 ++ trackc_T_without_2_relB_weak) := by
  exact arctic_matrix_rel_top_sound trackc_T_without_2_relB_cert_0 allSyms trackc_T_without_2_relB_T_0 (trackc_T_without_2_relB_R_1 ++ trackc_T_without_2_relB_weak) allSyms_complete (by decide)

def trackc_T_without_2_relB_cert_1 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[none, (some 0), none], [(some 0), none, (some 2)], [none, none, none]], [(some 0), none, (some 0)])
      | Sym.t => ([[none, none, (some 1)], [(some 1), none, (some 2)], [none, none, none]], [(some 0), none, none])
      | Sym.d0 => ([[none, none, none], [(some 1), none, (some 2)], [none, none, none]], [(some 0), none, (some 0)])
      | Sym.d1 => ([[none, none, none], [none, none, none], [none, none, (some 0)]], [(some 1), none, none])
      | Sym.d2 => ([[none, none, none], [none, none, (some 2)], [none, none, none]], [(some 0), (some 1), none])
      | Sym.lmark => ([[none, (some 0), none], [none, none, none], [none, none, none]], [(some 0), none, none])
      | Sym.rmark => ([[(some 0), none, none], [(some 0), none, none], [none, none, none]], [none, none, (some 0)])

def trackc_T_without_2_relB_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def trackc_T_without_2_relB_R_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]

theorem trackc_T_without_2_relB_step_1_rel : RelTopSN trackc_T_without_2_relB_T_1 (trackc_T_without_2_relB_R_2 ++ trackc_T_without_2_relB_weak) := by
  exact arctic_matrix_rel_top_sound trackc_T_without_2_relB_cert_1 allSyms trackc_T_without_2_relB_T_1 (trackc_T_without_2_relB_R_2 ++ trackc_T_without_2_relB_weak) allSyms_complete (by decide)

def trackc_T_without_2_relB_cert_2 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 0), none], [(some 0), none]], [none, none])
      | Sym.t => ([[(some 0), none], [none, none]], [none, none])
      | Sym.d0 => ([[(some 0), none], [(some 0), none]], [none, none])
      | Sym.d1 => ([[(some 0), none], [none, none]], [none, none])
      | Sym.d2 => ([[(some 0), none], [none, none]], [none, none])
      | Sym.lmark => ([[(some 0), (some 1)], [none, none]], [none, none])
      | Sym.rmark => ([[(some 0), none], [none, none]], [none, none])

def trackc_T_without_2_relB_T_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def trackc_T_without_2_relB_R_3 : SRS Sym := []

theorem trackc_T_without_2_relB_step_2_rel : RelTopSN trackc_T_without_2_relB_T_2 (trackc_T_without_2_relB_R_3 ++ trackc_T_without_2_relB_weak) := by
  exact arctic_matrix_rel_top_sound trackc_T_without_2_relB_cert_2 allSyms trackc_T_without_2_relB_T_2 (trackc_T_without_2_relB_R_3 ++ trackc_T_without_2_relB_weak) allSyms_complete (by decide)

def trackc_T_without_2_DA_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

def trackc_T_without_2_DA_cert_0 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[2]], [0])
      | Sym.t => ([[2]], [0])
      | Sym.d0 => ([[1]], [0])
      | Sym.d1 => ([[1]], [0])
      | Sym.d2 => ([[1]], [0])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [1])

def trackc_T_without_2_DA_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] }
  ]
def trackc_T_without_2_DA_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem trackc_T_without_2_DA_step_0_rel : RelSN trackc_T_without_2_DA_T_0 trackc_T_without_2_DA_R_1 := by
  exact natural_matrix_rel_sound trackc_T_without_2_DA_cert_0 allSyms trackc_T_without_2_DA_T_0 trackc_T_without_2_DA_R_1 allSyms_complete (by decide)

def trackc_T_without_2_DA_cert_1 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[2]], [0])
      | Sym.t => ([[2]], [0])
      | Sym.d0 => ([[1]], [1])
      | Sym.d1 => ([[1]], [1])
      | Sym.d2 => ([[1]], [1])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_T_without_2_DA_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def trackc_T_without_2_DA_R_2 : SRS Sym := []

theorem trackc_T_without_2_DA_step_1_rel : RelSN trackc_T_without_2_DA_T_1 trackc_T_without_2_DA_R_2 := by
  exact natural_matrix_rel_sound trackc_T_without_2_DA_cert_1 allSyms trackc_T_without_2_DA_T_1 trackc_T_without_2_DA_R_2 allSyms_complete (by decide)

private theorem trackc_T_without_2_DA_empty_sn : SN trackc_T_without_2_DA_R_2 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step trackc_T_without_2_DA_R_2 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [trackc_T_without_2_DA_R_2] at hr
  exact hno _ _ (hf 0)

theorem trackc_T_without_2_DA_sn_stage_1 : SN trackc_T_without_2_DA_R_1 := by
  exact relSN_rule_removal trackc_T_without_2_DA_step_1_rel (by decide) trackc_T_without_2_DA_empty_sn

theorem trackc_T_without_2_DA_sn : SN trackc_T_without_2_DA_rules := by
  exact relSN_rule_removal trackc_T_without_2_DA_step_0_rel (by decide) trackc_T_without_2_DA_sn_stage_1

private theorem trackc_T_without_2_relB_terminates_R3 : TerminatesOn (trackc_T_without_2_relB_R_3 ++ trackc_T_without_2_relB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_of_sn (sn_mono (by decide) trackc_T_without_2_DA_sn)
private theorem trackc_T_without_2_relB_terminates_stage_2 : TerminatesOn (trackc_T_without_2_relB_T_2 ++ (trackc_T_without_2_relB_R_3 ++ trackc_T_without_2_relB_weak)) (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step trackc_T_without_2_relB_rules trackc_T_without_2_relB_weak trackc_T_without_2_relB_T_2 (trackc_T_without_2_relB_R_3 ++ trackc_T_without_2_relB_weak)
    (by decide) (by decide) (by decide) trackc_T_without_2_relB_step_2_rel trackc_T_without_2_relB_terminates_R3
private theorem trackc_T_without_2_relB_terminates_R2 : TerminatesOn (trackc_T_without_2_relB_R_2 ++ trackc_T_without_2_relB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_mono (by decide) trackc_T_without_2_relB_terminates_stage_2
private theorem trackc_T_without_2_relB_terminates_stage_1 : TerminatesOn (trackc_T_without_2_relB_T_1 ++ (trackc_T_without_2_relB_R_2 ++ trackc_T_without_2_relB_weak)) (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step trackc_T_without_2_relB_rules trackc_T_without_2_relB_weak trackc_T_without_2_relB_T_1 (trackc_T_without_2_relB_R_2 ++ trackc_T_without_2_relB_weak)
    (by decide) (by decide) (by decide) trackc_T_without_2_relB_step_1_rel trackc_T_without_2_relB_terminates_R2
private theorem trackc_T_without_2_relB_terminates_R1 : TerminatesOn (trackc_T_without_2_relB_R_1 ++ trackc_T_without_2_relB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_mono (by decide) trackc_T_without_2_relB_terminates_stage_1
private theorem trackc_T_without_2_relB_terminates_stage_0 : TerminatesOn (trackc_T_without_2_relB_T_0 ++ (trackc_T_without_2_relB_R_1 ++ trackc_T_without_2_relB_weak)) (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step trackc_T_without_2_relB_rules trackc_T_without_2_relB_weak trackc_T_without_2_relB_T_0 (trackc_T_without_2_relB_R_1 ++ trackc_T_without_2_relB_weak)
    (by decide) (by decide) (by decide) trackc_T_without_2_relB_step_0_rel trackc_T_without_2_relB_terminates_R1
theorem trackc_T_without_2_relB_full_sn : SN (trackc_T_without_2_relB_rules ++ trackc_T_without_2_relB_weak) :=
  sn_of_left_delim_check (delim := Sym.lmark) trackc_T_without_2_relB_rules trackc_T_without_2_relB_weak (by decide)
    (terminatesOn_mono (by decide) trackc_T_without_2_relB_terminates_stage_0) trackc_T_without_2_DA_sn
theorem sn_T_without_2 : SN (TWithout { lhs := [.f, .d0], rhs := [.d0, .f] }) :=
  sn_mono (by decide) trackc_T_without_2_relB_full_sn

def trackc_T_without_3_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def trackc_T_without_3_cert_0 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[1]], [0])
      | Sym.t => ([[1]], [1])
      | Sym.d0 => ([[1]], [1])
      | Sym.d1 => ([[1]], [0])
      | Sym.d2 => ([[1]], [1])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_T_without_3_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] }
  ]
def trackc_T_without_3_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_T_without_3_step_0_rel : RelSN trackc_T_without_3_T_0 trackc_T_without_3_R_1 := by
  exact natural_matrix_rel_sound trackc_T_without_3_cert_0 allSyms trackc_T_without_3_T_0 trackc_T_without_3_R_1 allSyms_complete (by decide)

def trackc_T_without_3_cert_1 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[1]], [0])
      | Sym.t => ([[1]], [0])
      | Sym.d0 => ([[1]], [0])
      | Sym.d1 => ([[1]], [1])
      | Sym.d2 => ([[1]], [0])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_T_without_3_T_1 : SRS Sym := [
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]
def trackc_T_without_3_R_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_T_without_3_step_1_rel : RelSN trackc_T_without_3_T_1 trackc_T_without_3_R_2 := by
  exact natural_matrix_rel_sound trackc_T_without_3_cert_1 allSyms trackc_T_without_3_T_1 trackc_T_without_3_R_2 allSyms_complete (by decide)

def trackc_T_without_3_cert_2 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[1]], [0])
      | Sym.t => ([[1]], [0])
      | Sym.d0 => ([[1]], [1])
      | Sym.d1 => ([[1]], [0])
      | Sym.d2 => ([[1]], [0])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_T_without_3_T_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def trackc_T_without_3_R_3 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_T_without_3_step_2_rel : RelSN trackc_T_without_3_T_2 trackc_T_without_3_R_3 := by
  exact natural_matrix_rel_sound trackc_T_without_3_cert_2 allSyms trackc_T_without_3_T_2 trackc_T_without_3_R_3 allSyms_complete (by decide)


def trackc_T_without_3_cert_3 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.f, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.t, false) => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | (Sym.t, true) => ([[(some 0), (some 1)], [none, none]], [none, none])
      | (Sym.d0, false) => ([[(some 1), none], [none, none]], [none, none])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.lmark, true) => ([[(some 0), (some 1)], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem trackc_T_without_3_step_3_sn : SN trackc_T_without_3_R_3 := by
  apply dp_sound (by decide)
  exact arctic_matrix_rel_top_sound trackc_T_without_3_cert_3 dpSyms (dpSRS trackc_T_without_3_R_3) (mapUnmarked trackc_T_without_3_R_3) dpSyms_complete (by decide)

theorem trackc_T_without_3_sn_from_trackc_T_without_3_R_2 : SN trackc_T_without_3_R_2 := by
  exact relSN_rule_removal trackc_T_without_3_step_2_rel (by decide) trackc_T_without_3_step_3_sn

theorem trackc_T_without_3_sn_from_trackc_T_without_3_R_1 : SN trackc_T_without_3_R_1 := by
  exact relSN_rule_removal trackc_T_without_3_step_1_rel (by decide) trackc_T_without_3_sn_from_trackc_T_without_3_R_2

theorem trackc_T_without_3_sn_from_trackc_T_without_3_rules : SN trackc_T_without_3_rules := by
  exact relSN_rule_removal trackc_T_without_3_step_0_rel (by decide) trackc_T_without_3_sn_from_trackc_T_without_3_R_1

theorem trackc_T_without_3_sn : SN trackc_T_without_3_rules := trackc_T_without_3_sn_from_trackc_T_without_3_rules


theorem sn_T_without_3 : SN (TWithout { lhs := [.f, .d1], rhs := [.d0, .t] }) :=
  sn_mono (by decide) trackc_T_without_3_sn


def trackc_T_without_4_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def trackc_T_without_4_cert_0 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[1]], [0])
      | Sym.t => ([[1]], [0])
      | Sym.d0 => ([[1]], [1])
      | Sym.d1 => ([[1]], [1])
      | Sym.d2 => ([[1]], [0])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_T_without_4_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]
def trackc_T_without_4_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_T_without_4_step_0_rel : RelSN trackc_T_without_4_T_0 trackc_T_without_4_R_1 := by
  exact natural_matrix_rel_sound trackc_T_without_4_cert_0 allSyms trackc_T_without_4_T_0 trackc_T_without_4_R_1 allSyms_complete (by decide)

def trackc_T_without_4_cert_1 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[1]], [0])
      | Sym.t => ([[1]], [1])
      | Sym.d0 => ([[3]], [0])
      | Sym.d1 => ([[3]], [2])
      | Sym.d2 => ([[1]], [1])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_T_without_4_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] }
  ]
def trackc_T_without_4_R_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_T_without_4_step_1_rel : RelSN trackc_T_without_4_T_1 trackc_T_without_4_R_2 := by
  apply relSN_rev_iff.mp
  exact natural_matrix_rel_sound trackc_T_without_4_cert_1 allSyms (srsRev trackc_T_without_4_T_1) (srsRev trackc_T_without_4_R_2) allSyms_complete (by decide)

def trackc_T_without_4_cert_2 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[1]], [0])
      | Sym.t => ([[1]], [0])
      | Sym.d0 => ([[1]], [1])
      | Sym.d1 => ([[1]], [0])
      | Sym.d2 => ([[1]], [0])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_T_without_4_T_2 : SRS Sym := [
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] }
  ]
def trackc_T_without_4_R_3 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_T_without_4_step_2_rel : RelSN trackc_T_without_4_T_2 trackc_T_without_4_R_3 := by
  exact natural_matrix_rel_sound trackc_T_without_4_cert_2 allSyms trackc_T_without_4_T_2 trackc_T_without_4_R_3 allSyms_complete (by decide)


def trackc_T_without_4_cert_3 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.f, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.t, false) => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | (Sym.t, true) => ([[(some 0), (some 1)], [none, none]], [none, none])
      | (Sym.d0, false) => ([[(some 1), none], [none, none]], [none, none])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.lmark, true) => ([[(some 0), (some 1)], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem trackc_T_without_4_step_3_sn : SN trackc_T_without_4_R_3 := by
  apply dp_sound (by decide)
  exact arctic_matrix_rel_top_sound trackc_T_without_4_cert_3 dpSyms (dpSRS trackc_T_without_4_R_3) (mapUnmarked trackc_T_without_4_R_3) dpSyms_complete (by decide)

theorem trackc_T_without_4_sn_from_trackc_T_without_4_R_2 : SN trackc_T_without_4_R_2 := by
  exact relSN_rule_removal trackc_T_without_4_step_2_rel (by decide) trackc_T_without_4_step_3_sn

theorem trackc_T_without_4_sn_from_trackc_T_without_4_R_1 : SN trackc_T_without_4_R_1 := by
  exact relSN_rule_removal trackc_T_without_4_step_1_rel (by decide) trackc_T_without_4_sn_from_trackc_T_without_4_R_2

theorem trackc_T_without_4_sn_from_trackc_T_without_4_rules : SN trackc_T_without_4_rules := by
  exact relSN_rule_removal trackc_T_without_4_step_0_rel (by decide) trackc_T_without_4_sn_from_trackc_T_without_4_R_1

theorem trackc_T_without_4_sn : SN trackc_T_without_4_rules := trackc_T_without_4_sn_from_trackc_T_without_4_rules


theorem sn_T_without_4 : SN (TWithout { lhs := [.f, .d2], rhs := [.d1, .f] }) :=
  sn_mono (by decide) trackc_T_without_4_sn


def trackc_T_without_5_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def trackc_T_without_5_cert_0 : NatRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[1, 1, 0], [0, 0, 1], [0, 0, 0]], [0, 0, 0])
      | Sym.t => ([[1, 1, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 1])
      | Sym.d0 => ([[1, 1, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.d1 => ([[1, 1, 1], [0, 0, 0], [0, 0, 0]], [0, 1, 0])
      | Sym.d2 => ([[1, 1, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 1])
      | Sym.lmark => ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.rmark => ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 0])

def trackc_T_without_5_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] }
  ]
def trackc_T_without_5_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_T_without_5_step_0_rel : RelSN trackc_T_without_5_T_0 trackc_T_without_5_R_1 := by
  exact natural_matrix_rel_sound trackc_T_without_5_cert_0 allSyms trackc_T_without_5_T_0 trackc_T_without_5_R_1 allSyms_complete (by decide)

def trackc_T_without_5_cert_1 : NatRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[1, 1, 0], [0, 0, 1], [0, 1, 0]], [0, 0, 0])
      | Sym.t => ([[1, 0, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 1])
      | Sym.d0 => ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [1, 0, 0])
      | Sym.d1 => ([[1, 1, 0], [0, 0, 1], [0, 0, 2]], [0, 1, 0])
      | Sym.d2 => ([[1, 0, 1], [0, 2, 0], [0, 1, 0]], [0, 0, 1])
      | Sym.lmark => ([[1, 0, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.rmark => ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 0])

def trackc_T_without_5_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def trackc_T_without_5_R_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem trackc_T_without_5_step_1_rel : RelSN trackc_T_without_5_T_1 trackc_T_without_5_R_2 := by
  exact natural_matrix_rel_sound trackc_T_without_5_cert_1 allSyms trackc_T_without_5_T_1 trackc_T_without_5_R_2 allSyms_complete (by decide)


def trackc_T_without_5_cert_2 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 0), (some 1)], [(some 0), (some 0)]], [none, none])
      | (Sym.f, true) => ([[none, (some 0)], [none, none]], [(some 0), none])
      | (Sym.t, false) => ([[none, none], [none, (some 2)]], [(some 0), (some 1)])
      | (Sym.t, true) => ([[none, (some 0)], [none, none]], [(some 0), none])
      | (Sym.d0, false) => ([[(some 1), (some 1)], [none, (some 1)]], [(some 1), (some 1)])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 2), (some 3)], [none, (some 1)]], [(some 2), (some 1)])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[none, none], [(some 2), (some 2)]], [(some 0), (some 1)])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.lmark, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[(some 0), none], [(some 0), none]], [none, none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem trackc_T_without_5_step_2_sn : SN trackc_T_without_5_R_2 := by
  apply dp_sound (by decide)
  exact arctic_matrix_rel_top_sound trackc_T_without_5_cert_2 dpSyms (dpSRS trackc_T_without_5_R_2) (mapUnmarked trackc_T_without_5_R_2) dpSyms_complete (by decide)

theorem trackc_T_without_5_sn_from_trackc_T_without_5_R_1 : SN trackc_T_without_5_R_1 := by
  exact relSN_rule_removal trackc_T_without_5_step_1_rel (by decide) trackc_T_without_5_step_2_sn

theorem trackc_T_without_5_sn_from_trackc_T_without_5_rules : SN trackc_T_without_5_rules := by
  exact relSN_rule_removal trackc_T_without_5_step_0_rel (by decide) trackc_T_without_5_sn_from_trackc_T_without_5_R_1

theorem trackc_T_without_5_sn : SN trackc_T_without_5_rules := trackc_T_without_5_sn_from_trackc_T_without_5_rules


theorem sn_T_without_5 : SN (TWithout { lhs := [.t, .d0], rhs := [.d1, .t] }) :=
  sn_mono (by decide) trackc_T_without_5_sn


def trackc_T_without_6_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def trackc_T_without_6_cert_0 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[(some 0), none, (some 0)], [none, (some 0), (some 0)], [(some 0), (some 1), none]], [none, none, none])
      | Sym.t => ([[(some 0), (some 1), none], [none, none, none], [none, (some 1), none]], [none, none, none])
      | Sym.d0 => ([[(some 0), (some 1), none], [(some 0), (some 1), none], [none, none, (some 1)]], [none, none, none])
      | Sym.d1 => ([[(some 0), (some 1), (some 0)], [none, (some 1), none], [(some 0), none, none]], [none, none, none])
      | Sym.d2 => ([[(some 0), (some 1), (some 0)], [none, (some 1), none], [none, none, (some 1)]], [none, none, none])
      | Sym.lmark => ([[(some 0), none, none], [none, none, none], [none, none, none]], [none, none, none])
      | Sym.rmark => ([[(some 0), none, none], [none, none, none], [none, none, none]], [none, none, none])

def trackc_T_without_6_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] }
  ]
def trackc_T_without_6_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_T_without_6_step_0_rel : RelSN trackc_T_without_6_T_0 trackc_T_without_6_R_1 := by
  exact arctic_matrix_rel_sound trackc_T_without_6_cert_0 allSyms trackc_T_without_6_T_0 trackc_T_without_6_R_1 allSyms_complete (by decide)

def trackc_T_without_6_cert_1 : NatRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[1, 1, 0], [0, 0, 1], [0, 1, 0]], [0, 0, 0])
      | Sym.t => ([[1, 0, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 1])
      | Sym.d0 => ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [1, 0, 0])
      | Sym.d1 => ([[1, 1, 0], [0, 0, 1], [0, 0, 2]], [0, 1, 0])
      | Sym.d2 => ([[1, 0, 1], [0, 2, 0], [0, 1, 0]], [0, 0, 1])
      | Sym.lmark => ([[1, 0, 1], [0, 0, 0], [0, 0, 0]], [0, 0, 0])
      | Sym.rmark => ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], [0, 0, 0])

def trackc_T_without_6_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def trackc_T_without_6_R_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem trackc_T_without_6_step_1_rel : RelSN trackc_T_without_6_T_1 trackc_T_without_6_R_2 := by
  exact natural_matrix_rel_sound trackc_T_without_6_cert_1 allSyms trackc_T_without_6_T_1 trackc_T_without_6_R_2 allSyms_complete (by decide)


def trackc_T_without_6_cert_2 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 0), (some 1)], [(some 0), (some 0)]], [none, none])
      | (Sym.f, true) => ([[none, (some 0)], [none, none]], [(some 0), none])
      | (Sym.t, false) => ([[none, none], [none, (some 2)]], [(some 0), (some 1)])
      | (Sym.t, true) => ([[none, (some 0)], [none, none]], [(some 0), none])
      | (Sym.d0, false) => ([[(some 1), (some 1)], [none, (some 1)]], [(some 1), (some 1)])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 2), (some 3)], [none, (some 1)]], [(some 2), (some 1)])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[none, none], [(some 2), (some 2)]], [(some 0), (some 1)])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.lmark, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[(some 0), none], [(some 0), none]], [none, none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem trackc_T_without_6_step_2_sn : SN trackc_T_without_6_R_2 := by
  apply dp_sound (by decide)
  exact arctic_matrix_rel_top_sound trackc_T_without_6_cert_2 dpSyms (dpSRS trackc_T_without_6_R_2) (mapUnmarked trackc_T_without_6_R_2) dpSyms_complete (by decide)

theorem trackc_T_without_6_sn_from_trackc_T_without_6_R_1 : SN trackc_T_without_6_R_1 := by
  exact relSN_rule_removal trackc_T_without_6_step_1_rel (by decide) trackc_T_without_6_step_2_sn

theorem trackc_T_without_6_sn_from_trackc_T_without_6_rules : SN trackc_T_without_6_rules := by
  exact relSN_rule_removal trackc_T_without_6_step_0_rel (by decide) trackc_T_without_6_sn_from_trackc_T_without_6_R_1

theorem trackc_T_without_6_sn : SN trackc_T_without_6_rules := trackc_T_without_6_sn_from_trackc_T_without_6_rules


theorem sn_T_without_6 : SN (TWithout { lhs := [.t, .d1], rhs := [.d2, .f] }) :=
  sn_mono (by decide) trackc_T_without_6_sn


def trackc_T_without_7_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def trackc_T_without_7_cert_0 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 0), none], [none, (some 1)]], [none, none])
      | Sym.t => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | Sym.d0 => ([[(some 0), none], [(some 2), (some 2)]], [none, none])
      | Sym.d1 => ([[(some 0), none], [(some 1), (some 2)]], [none, none])
      | Sym.d2 => ([[(some 0), none], [(some 0), (some 2)]], [none, none])
      | Sym.lmark => ([[(some 1), (some 0)], [none, none]], [none, none])
      | Sym.rmark => ([[(some 0), none], [none, none]], [none, none])

def trackc_T_without_7_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def trackc_T_without_7_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_T_without_7_step_0_rel : RelSN trackc_T_without_7_T_0 trackc_T_without_7_R_1 := by
  exact arctic_matrix_rel_sound trackc_T_without_7_cert_0 allSyms trackc_T_without_7_T_0 trackc_T_without_7_R_1 allSyms_complete (by decide)

def trackc_T_without_7_cert_1 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[1, 0], [0, 0]], [0, 0])
      | Sym.t => ([[1, 0], [0, 0]], [0, 1])
      | Sym.d0 => ([[1, 0], [0, 0]], [0, 0])
      | Sym.d1 => ([[1, 0], [0, 0]], [0, 0])
      | Sym.d2 => ([[1, 0], [0, 0]], [0, 1])
      | Sym.lmark => ([[1, 1], [0, 0]], [0, 0])
      | Sym.rmark => ([[1, 0], [0, 0]], [0, 0])

def trackc_T_without_7_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def trackc_T_without_7_R_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem trackc_T_without_7_step_1_rel : RelSN trackc_T_without_7_T_1 trackc_T_without_7_R_2 := by
  exact natural_matrix_rel_sound trackc_T_without_7_cert_1 allSyms trackc_T_without_7_T_1 trackc_T_without_7_R_2 allSyms_complete (by decide)


def trackc_T_without_7_cert_2 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 0), none], [none, (some 1)]], [none, none])
      | (Sym.f, true) => ([[none, (some 0)], [none, none]], [(some 0), none])
      | (Sym.t, false) => ([[none, (some 0)], [none, (some 1)]], [(some 1), (some 1)])
      | (Sym.t, true) => ([[none, (some 0)], [none, none]], [(some 0), none])
      | (Sym.d0, false) => ([[none, none], [none, (some 2)]], [(some 0), (some 2)])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 1), (some 0)], [(some 1), (some 2)]], [(some 0), (some 2)])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[(some 1), (some 1)], [(some 0), (some 2)]], [(some 0), (some 1)])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.lmark, true) => ([[(some 2), none], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem trackc_T_without_7_step_2_sn : SN trackc_T_without_7_R_2 := by
  apply dp_sound (by decide)
  exact arctic_matrix_rel_top_sound trackc_T_without_7_cert_2 dpSyms (dpSRS trackc_T_without_7_R_2) (mapUnmarked trackc_T_without_7_R_2) dpSyms_complete (by decide)

theorem trackc_T_without_7_sn_from_trackc_T_without_7_R_1 : SN trackc_T_without_7_R_1 := by
  exact relSN_rule_removal trackc_T_without_7_step_1_rel (by decide) trackc_T_without_7_step_2_sn

theorem trackc_T_without_7_sn_from_trackc_T_without_7_rules : SN trackc_T_without_7_rules := by
  exact relSN_rule_removal trackc_T_without_7_step_0_rel (by decide) trackc_T_without_7_sn_from_trackc_T_without_7_R_1

theorem trackc_T_without_7_sn : SN trackc_T_without_7_rules := trackc_T_without_7_sn_from_trackc_T_without_7_rules


theorem sn_T_without_7 : SN (TWithout { lhs := [.t, .d2], rhs := [.d2, .t] }) :=
  sn_mono (by decide) trackc_T_without_7_sn


def trackc_T_without_8_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def trackc_T_without_8_cert_0 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[1, 0], [0, 0]], [0, 0])
      | Sym.t => ([[1, 0], [0, 0]], [0, 1])
      | Sym.d0 => ([[1, 0], [0, 0]], [0, 0])
      | Sym.d1 => ([[1, 0], [0, 0]], [0, 0])
      | Sym.d2 => ([[1, 0], [0, 0]], [0, 1])
      | Sym.lmark => ([[1, 1], [0, 0]], [0, 0])
      | Sym.rmark => ([[1, 0], [0, 0]], [0, 0])

def trackc_T_without_8_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def trackc_T_without_8_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem trackc_T_without_8_step_0_rel : RelSN trackc_T_without_8_T_0 trackc_T_without_8_R_1 := by
  exact natural_matrix_rel_sound trackc_T_without_8_cert_0 allSyms trackc_T_without_8_T_0 trackc_T_without_8_R_1 allSyms_complete (by decide)


def trackc_T_without_8_cert_1 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 1), none], [none, (some 0)]], [none, none])
      | (Sym.f, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.t, false) => ([[(some 1), none], [(some 2), none]], [none, none])
      | (Sym.t, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.d0, false) => ([[(some 1), none], [none, none]], [(some 0), none])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 1), (some 0)], [(some 1), (some 1)]], [(some 0), (some 0)])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[(some 1), (some 0)], [(some 2), (some 1)]], [(some 0), (some 0)])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.lmark, true) => ([[none, (some 1)], [none, none]], [(some 0), none])
      | (Sym.rmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem trackc_T_without_8_step_1_sn : SN trackc_T_without_8_R_1 := by
  apply dp_sound (by decide)
  exact arctic_matrix_rel_top_sound trackc_T_without_8_cert_1 dpSyms (dpSRS trackc_T_without_8_R_1) (mapUnmarked trackc_T_without_8_R_1) dpSyms_complete (by decide)

theorem trackc_T_without_8_sn_from_trackc_T_without_8_rules : SN trackc_T_without_8_rules := by
  exact relSN_rule_removal trackc_T_without_8_step_0_rel (by decide) trackc_T_without_8_step_1_sn

theorem trackc_T_without_8_sn : SN trackc_T_without_8_rules := trackc_T_without_8_sn_from_trackc_T_without_8_rules


theorem sn_T_without_8 : SN (TWithout { lhs := [.lmark, .d0], rhs := [.lmark, .t] }) :=
  sn_mono (by decide) trackc_T_without_8_sn


def trackc_T_without_9_relB_rules : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def trackc_T_without_9_relB_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

private theorem trackc_T_without_9_relB_rel_step {Sym : Type} {T S R W : SRS Sym}
    (hT : RelSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S)
    (hSW : RelSN S W) : RelSN R W := by
  intro f hstep hinfR
  have hsplitR : ∀ {a b}, Step R a b → Step T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with
    | mk p q r hr =>
      rcases hcov r hr with hrT | hrS
      · exact Or.inl (Step.mk p q r hrT)
      · exact Or.inr (Step.mk p q r (List.mem_append_left W hrS))
  have hsplit : ∀ i, Step T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := by
    intro i
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ Step T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfinT : ∃ k, ∀ i, k ≤ i → ¬ Step T (f i) (f (i + 1)) :=
      Classical.byContradiction fun hnone =>
        hinfT fun k => Classical.byContradiction fun hno => hnone ⟨k, fun i hki hTi => hno ⟨i, hki, hTi⟩⟩
    obtain ⟨k, hk⟩ := hfinT
    have hnotT_to_S : ∀ {a b}, Step R a b → ¬ Step T a b → Step S a b := by
      intro a b hab hnt
      cases hab with
      | mk p q r hr =>
        rcases hcov r hr with hrT | hrS
        · exact False.elim (hnt (Step.mk p q r hrT))
        · exact Step.mk p q r hrS
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · have hnotT := hk (k + j) (Nat.le_add_right k j)
      rcases hsplit (k + j) with hTi | hSWi
      · exact False.elim (hnotT hTi)
      · simpa [Nat.add_assoc] using step_append_iff.mp hSWi
    · obtain ⟨i, hki, hRi⟩ := hinfR (k + m)
      have hnotT := hk i (Nat.le_trans (Nat.le_add_right k m) hki)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩
      simpa [hd, Nat.add_assoc] using hnotT_to_S hRi hnotT

def trackc_T_without_9_relB_cert_0 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[none, (some 0), (some 1)], [none, none, none], [none, none, none]], [(some 0), (some 1), (some 1)])
      | Sym.t => ([[none, (some 0), none], [none, none, (some 0)], [none, none, none]], [(some 0), none, none])
      | Sym.d0 => ([[none, (some 1), none], [none, none, none], [none, none, none]], [(some 1), none, (some 1)])
      | Sym.d1 => ([[none, none, none], [none, none, none], [none, none, (some 0)]], [(some 0), (some 1), none])
      | Sym.d2 => ([[none, none, (some 0)], [none, none, none], [none, none, none]], [(some 0), none, none])
      | Sym.lmark => ([[(some 0), none, none], [none, none, none], [none, none, none]], [none, none, none])
      | Sym.rmark => ([[none, none, none], [none, none, none], [none, none, none]], [(some 0), none, none])

def trackc_T_without_9_relB_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def trackc_T_without_9_relB_R_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_T_without_9_relB_step_0_rel : RelTopSN trackc_T_without_9_relB_T_0 (trackc_T_without_9_relB_R_1 ++ trackc_T_without_9_relB_weak) := by
  exact arctic_matrix_rel_top_sound trackc_T_without_9_relB_cert_0 allSyms trackc_T_without_9_relB_T_0 (trackc_T_without_9_relB_R_1 ++ trackc_T_without_9_relB_weak) allSyms_complete (by decide)

def trackc_T_without_9_relB_cert_1 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 0), none], [none, none]], [none, none])
      | Sym.t => ([[(some 0), none], [(some 0), none]], [none, none])
      | Sym.d0 => ([[(some 0), none], [none, none]], [none, none])
      | Sym.d1 => ([[(some 0), none], [none, none]], [none, none])
      | Sym.d2 => ([[(some 0), none], [(some 0), none]], [none, none])
      | Sym.lmark => ([[(some 0), (some 1)], [none, none]], [none, none])
      | Sym.rmark => ([[(some 0), none], [none, none]], [none, none])

def trackc_T_without_9_relB_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def trackc_T_without_9_relB_R_2 : SRS Sym := []

theorem trackc_T_without_9_relB_step_1_rel : RelTopSN trackc_T_without_9_relB_T_1 (trackc_T_without_9_relB_R_2 ++ trackc_T_without_9_relB_weak) := by
  exact arctic_matrix_rel_top_sound trackc_T_without_9_relB_cert_1 allSyms trackc_T_without_9_relB_T_1 (trackc_T_without_9_relB_R_2 ++ trackc_T_without_9_relB_weak) allSyms_complete (by decide)

def trackc_T_without_9_DA_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

def trackc_T_without_9_DA_cert_0 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[2]], [0])
      | Sym.t => ([[2]], [0])
      | Sym.d0 => ([[1]], [0])
      | Sym.d1 => ([[1]], [0])
      | Sym.d2 => ([[1]], [0])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [1])

def trackc_T_without_9_DA_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] }
  ]
def trackc_T_without_9_DA_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem trackc_T_without_9_DA_step_0_rel : RelSN trackc_T_without_9_DA_T_0 trackc_T_without_9_DA_R_1 := by
  exact natural_matrix_rel_sound trackc_T_without_9_DA_cert_0 allSyms trackc_T_without_9_DA_T_0 trackc_T_without_9_DA_R_1 allSyms_complete (by decide)

def trackc_T_without_9_DA_cert_1 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[2]], [0])
      | Sym.t => ([[2]], [0])
      | Sym.d0 => ([[1]], [1])
      | Sym.d1 => ([[1]], [1])
      | Sym.d2 => ([[1]], [1])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_T_without_9_DA_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def trackc_T_without_9_DA_R_2 : SRS Sym := []

theorem trackc_T_without_9_DA_step_1_rel : RelSN trackc_T_without_9_DA_T_1 trackc_T_without_9_DA_R_2 := by
  exact natural_matrix_rel_sound trackc_T_without_9_DA_cert_1 allSyms trackc_T_without_9_DA_T_1 trackc_T_without_9_DA_R_2 allSyms_complete (by decide)

private theorem trackc_T_without_9_DA_empty_sn : SN trackc_T_without_9_DA_R_2 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step trackc_T_without_9_DA_R_2 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [trackc_T_without_9_DA_R_2] at hr
  exact hno _ _ (hf 0)

theorem trackc_T_without_9_DA_sn_stage_1 : SN trackc_T_without_9_DA_R_1 := by
  exact relSN_rule_removal trackc_T_without_9_DA_step_1_rel (by decide) trackc_T_without_9_DA_empty_sn

theorem trackc_T_without_9_DA_sn : SN trackc_T_without_9_DA_rules := by
  exact relSN_rule_removal trackc_T_without_9_DA_step_0_rel (by decide) trackc_T_without_9_DA_sn_stage_1

private theorem trackc_T_without_9_relB_terminates_R2 : TerminatesOn (trackc_T_without_9_relB_R_2 ++ trackc_T_without_9_relB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_of_sn (sn_mono (by decide) trackc_T_without_9_DA_sn)
private theorem trackc_T_without_9_relB_terminates_stage_1 : TerminatesOn (trackc_T_without_9_relB_T_1 ++ (trackc_T_without_9_relB_R_2 ++ trackc_T_without_9_relB_weak)) (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step trackc_T_without_9_relB_rules trackc_T_without_9_relB_weak trackc_T_without_9_relB_T_1 (trackc_T_without_9_relB_R_2 ++ trackc_T_without_9_relB_weak)
    (by decide) (by decide) (by decide) trackc_T_without_9_relB_step_1_rel trackc_T_without_9_relB_terminates_R2
private theorem trackc_T_without_9_relB_terminates_R1 : TerminatesOn (trackc_T_without_9_relB_R_1 ++ trackc_T_without_9_relB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_mono (by decide) trackc_T_without_9_relB_terminates_stage_1
private theorem trackc_T_without_9_relB_terminates_stage_0 : TerminatesOn (trackc_T_without_9_relB_T_0 ++ (trackc_T_without_9_relB_R_1 ++ trackc_T_without_9_relB_weak)) (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step trackc_T_without_9_relB_rules trackc_T_without_9_relB_weak trackc_T_without_9_relB_T_0 (trackc_T_without_9_relB_R_1 ++ trackc_T_without_9_relB_weak)
    (by decide) (by decide) (by decide) trackc_T_without_9_relB_step_0_rel trackc_T_without_9_relB_terminates_R1
theorem trackc_T_without_9_relB_full_sn : SN (trackc_T_without_9_relB_rules ++ trackc_T_without_9_relB_weak) :=
  sn_of_left_delim_check (delim := Sym.lmark) trackc_T_without_9_relB_rules trackc_T_without_9_relB_weak (by decide)
    (terminatesOn_mono (by decide) trackc_T_without_9_relB_terminates_stage_0) trackc_T_without_9_DA_sn
theorem sn_T_without_9 : SN (TWithout { lhs := [.lmark, .d1], rhs := [.lmark, .f, .f] }) :=
  sn_mono (by decide) trackc_T_without_9_relB_full_sn

def trackc_T_without_10_relB_rules : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

def trackc_T_without_10_relB_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

private theorem trackc_T_without_10_relB_rel_step {Sym : Type} {T S R W : SRS Sym}
    (hT : RelSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S)
    (hSW : RelSN S W) : RelSN R W := by
  intro f hstep hinfR
  have hsplitR : ∀ {a b}, Step R a b → Step T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with
    | mk p q r hr =>
      rcases hcov r hr with hrT | hrS
      · exact Or.inl (Step.mk p q r hrT)
      · exact Or.inr (Step.mk p q r (List.mem_append_left W hrS))
  have hsplit : ∀ i, Step T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := by
    intro i
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ Step T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfinT : ∃ k, ∀ i, k ≤ i → ¬ Step T (f i) (f (i + 1)) :=
      Classical.byContradiction fun hnone =>
        hinfT fun k => Classical.byContradiction fun hno => hnone ⟨k, fun i hki hTi => hno ⟨i, hki, hTi⟩⟩
    obtain ⟨k, hk⟩ := hfinT
    have hnotT_to_S : ∀ {a b}, Step R a b → ¬ Step T a b → Step S a b := by
      intro a b hab hnt
      cases hab with
      | mk p q r hr =>
        rcases hcov r hr with hrT | hrS
        · exact False.elim (hnt (Step.mk p q r hrT))
        · exact Step.mk p q r hrS
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · have hnotT := hk (k + j) (Nat.le_add_right k j)
      rcases hsplit (k + j) with hTi | hSWi
      · exact False.elim (hnotT hTi)
      · simpa [Nat.add_assoc] using step_append_iff.mp hSWi
    · obtain ⟨i, hki, hRi⟩ := hinfR (k + m)
      have hnotT := hk i (Nat.le_trans (Nat.le_add_right k m) hki)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩
      simpa [hd, Nat.add_assoc] using hnotT_to_S hRi hnotT

def trackc_T_without_10_relB_cert_0 : ArcticRuleCert (Sym) where
  dim := 4
  interp :=
    fun
      | Sym.f => ([[none, (some 1), (some 1), none], [(some 0), (some 0), none, (some 0)], [none, none, none, none], [(some 0), (some 1), (some 1), (some 1)]], [(some 1), (some 0), none, (some 1)])
      | Sym.t => ([[none, (some 0), none, none], [none, none, none, none], [(some 0), (some 1), (some 1), (some 1)], [none, (some 0), none, none]], [(some 0), none, (some 1), (some 0)])
      | Sym.d0 => ([[none, (some 1), none, none], [(some 0), (some 1), none, (some 0)], [none, none, none, none], [(some 1), (some 1), (some 1), (some 1)]], [(some 1), (some 1), none, (some 1)])
      | Sym.d1 => ([[(some 1), (some 2), none, (some 1)], [none, none, none, none], [none, none, (some 1), none], [(some 1), (some 1), none, (some 1)]], [(some 1), none, none, (some 1)])
      | Sym.d2 => ([[none, none, none, none], [none, none, none, none], [(some 1), (some 1), (some 1), (some 1)], [none, none, none, none]], [(some 0), none, (some 1), (some 0)])
      | Sym.lmark => ([[(some 0), none, none, none], [(some 0), none, none, none], [(some 0), none, none, none], [(some 0), none, none, none]], [(some 0), (some 0), (some 0), (some 0)])
      | Sym.rmark => ([[(some 1), (some 1), (some 1), (some 1)], [(some 1), (some 1), (some 1), (some 1)], [none, none, none, none], [(some 1), (some 1), (some 1), (some 1)]], [(some 1), (some 1), none, (some 1)])

def trackc_T_without_10_relB_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def trackc_T_without_10_relB_R_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem trackc_T_without_10_relB_step_0_rel : RelTopSN trackc_T_without_10_relB_T_0 (trackc_T_without_10_relB_R_1 ++ trackc_T_without_10_relB_weak) := by
  exact arctic_matrix_rel_top_sound trackc_T_without_10_relB_cert_0 allSyms trackc_T_without_10_relB_T_0 (trackc_T_without_10_relB_R_1 ++ trackc_T_without_10_relB_weak) allSyms_complete (by decide)

def trackc_T_without_10_relB_cert_1 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[none, none], [(some 0), none]], [(some 0), none])
      | Sym.t => ([[none, none], [none, (some 1)]], [(some 1), none])
      | Sym.d0 => ([[none, none], [none, none]], [(some 0), (some 0)])
      | Sym.d1 => ([[none, none], [none, none]], [(some 0), (some 1)])
      | Sym.d2 => ([[none, none], [none, none]], [(some 1), none])
      | Sym.lmark => ([[none, (some 0)], [none, none]], [(some 0), none])
      | Sym.rmark => ([[none, none], [none, none]], [(some 0), none])

def trackc_T_without_10_relB_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]
def trackc_T_without_10_relB_R_2 : SRS Sym := []

theorem trackc_T_without_10_relB_step_1_rel : RelTopSN trackc_T_without_10_relB_T_1 (trackc_T_without_10_relB_R_2 ++ trackc_T_without_10_relB_weak) := by
  exact arctic_matrix_rel_top_sound trackc_T_without_10_relB_cert_1 allSyms trackc_T_without_10_relB_T_1 (trackc_T_without_10_relB_R_2 ++ trackc_T_without_10_relB_weak) allSyms_complete (by decide)

def trackc_T_without_10_DA_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

def trackc_T_without_10_DA_cert_0 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[2]], [0])
      | Sym.t => ([[2]], [0])
      | Sym.d0 => ([[1]], [0])
      | Sym.d1 => ([[1]], [0])
      | Sym.d2 => ([[1]], [0])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [1])

def trackc_T_without_10_DA_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.rmark] }
  ]
def trackc_T_without_10_DA_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem trackc_T_without_10_DA_step_0_rel : RelSN trackc_T_without_10_DA_T_0 trackc_T_without_10_DA_R_1 := by
  exact natural_matrix_rel_sound trackc_T_without_10_DA_cert_0 allSyms trackc_T_without_10_DA_T_0 trackc_T_without_10_DA_R_1 allSyms_complete (by decide)

def trackc_T_without_10_DA_cert_1 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[2]], [0])
      | Sym.t => ([[2]], [0])
      | Sym.d0 => ([[1]], [1])
      | Sym.d1 => ([[1]], [1])
      | Sym.d2 => ([[1]], [1])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_T_without_10_DA_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def trackc_T_without_10_DA_R_2 : SRS Sym := []

theorem trackc_T_without_10_DA_step_1_rel : RelSN trackc_T_without_10_DA_T_1 trackc_T_without_10_DA_R_2 := by
  exact natural_matrix_rel_sound trackc_T_without_10_DA_cert_1 allSyms trackc_T_without_10_DA_T_1 trackc_T_without_10_DA_R_2 allSyms_complete (by decide)

private theorem trackc_T_without_10_DA_empty_sn : SN trackc_T_without_10_DA_R_2 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step trackc_T_without_10_DA_R_2 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [trackc_T_without_10_DA_R_2] at hr
  exact hno _ _ (hf 0)

theorem trackc_T_without_10_DA_sn_stage_1 : SN trackc_T_without_10_DA_R_1 := by
  exact relSN_rule_removal trackc_T_without_10_DA_step_1_rel (by decide) trackc_T_without_10_DA_empty_sn

theorem trackc_T_without_10_DA_sn : SN trackc_T_without_10_DA_rules := by
  exact relSN_rule_removal trackc_T_without_10_DA_step_0_rel (by decide) trackc_T_without_10_DA_sn_stage_1

private theorem trackc_T_without_10_relB_terminates_R2 : TerminatesOn (trackc_T_without_10_relB_R_2 ++ trackc_T_without_10_relB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_of_sn (sn_mono (by decide) trackc_T_without_10_DA_sn)
private theorem trackc_T_without_10_relB_terminates_stage_1 : TerminatesOn (trackc_T_without_10_relB_T_1 ++ (trackc_T_without_10_relB_R_2 ++ trackc_T_without_10_relB_weak)) (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step trackc_T_without_10_relB_rules trackc_T_without_10_relB_weak trackc_T_without_10_relB_T_1 (trackc_T_without_10_relB_R_2 ++ trackc_T_without_10_relB_weak)
    (by decide) (by decide) (by decide) trackc_T_without_10_relB_step_1_rel trackc_T_without_10_relB_terminates_R2
private theorem trackc_T_without_10_relB_terminates_R1 : TerminatesOn (trackc_T_without_10_relB_R_1 ++ trackc_T_without_10_relB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_mono (by decide) trackc_T_without_10_relB_terminates_stage_1
private theorem trackc_T_without_10_relB_terminates_stage_0 : TerminatesOn (trackc_T_without_10_relB_T_0 ++ (trackc_T_without_10_relB_R_1 ++ trackc_T_without_10_relB_weak)) (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step trackc_T_without_10_relB_rules trackc_T_without_10_relB_weak trackc_T_without_10_relB_T_0 (trackc_T_without_10_relB_R_1 ++ trackc_T_without_10_relB_weak)
    (by decide) (by decide) (by decide) trackc_T_without_10_relB_step_0_rel trackc_T_without_10_relB_terminates_R1
theorem trackc_T_without_10_relB_full_sn : SN (trackc_T_without_10_relB_rules ++ trackc_T_without_10_relB_weak) :=
  sn_of_left_delim_check (delim := Sym.lmark) trackc_T_without_10_relB_rules trackc_T_without_10_relB_weak (by decide)
    (terminatesOn_mono (by decide) trackc_T_without_10_relB_terminates_stage_0) trackc_T_without_10_DA_sn
theorem sn_T_without_10 : SN (TWithout { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] }) :=
  sn_mono (by decide) trackc_T_without_10_relB_full_sn


theorem even_trajectory_convergent_certified :
    ∀ n : Nat, 1 ≤ n → (∀ k : Nat, iterT k n ≠ 1 → iterT k n % 2 = 0) →
      ∃ k : Nat, iterT k n = 1 :=
  even_trajectory_convergent_of_sn_without_t_rmark sn_T_without_1

theorem odd_trajectory_convergent_certified :
    ∀ n : Nat, 1 ≤ n → (∀ k : Nat, iterT k n ≠ 1 → iterT k n % 2 = 1) →
      ∃ k : Nat, iterT k n = 1 :=
  odd_trajectory_convergent_of_sn_without_f_rmark sn_T_without_0

theorem avoiding_f1_convergent_certified (n : Nat) (hn : 1 ≤ n)
    (hsim : ∃ f : Nat → List Sym, Canonical (f 0) ∧ Val (f 0) = n ∧
      ∀ i, Val (f i) ≠ 1 →
        StepsPlus (TWithout { lhs := [.f, .d1], rhs := [.d0, .t] }) (f i) (f (i + 1)) ∧
        Val (f (i + 1)) = T (Val (f i))) :
    ∃ k : Nat, iterT k n = 1 :=
  avoiding_rule_convergent_of_sn { lhs := [.f, .d1], rhs := [.d0, .t] } sn_T_without_3 n hn hsim


def CEven4_no0_rules : SRS Sym := CEven4_rules.filter (fun r => !decide (r = { lhs := [.f, .f, .rmark], rhs := [.f, .rmark] }))

def trackc_CEven4_no0_relDX_rules : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.rmark] }
  ]

def trackc_CEven4_no0_relDX_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

private theorem trackc_CEven4_no0_relDX_rel_step {Sym : Type} {T S R W : SRS Sym}
    (hT : RelSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S)
    (hSW : RelSN S W) : RelSN R W := by
  intro f hstep hinfR
  have hsplitR : ∀ {a b}, Step R a b → Step T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with
    | mk p q r hr =>
      rcases hcov r hr with hrT | hrS
      · exact Or.inl (Step.mk p q r hrT)
      · exact Or.inr (Step.mk p q r (List.mem_append_left W hrS))
  have hsplit : ∀ i, Step T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := by
    intro i
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ Step T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfinT : ∃ k, ∀ i, k ≤ i → ¬ Step T (f i) (f (i + 1)) :=
      Classical.byContradiction fun hnone =>
        hinfT fun k => Classical.byContradiction fun hno => hnone ⟨k, fun i hki hTi => hno ⟨i, hki, hTi⟩⟩
    obtain ⟨k, hk⟩ := hfinT
    have hnotT_to_S : ∀ {a b}, Step R a b → ¬ Step T a b → Step S a b := by
      intro a b hab hnt
      cases hab with
      | mk p q r hr =>
        rcases hcov r hr with hrT | hrS
        · exact False.elim (hnt (Step.mk p q r hrT))
        · exact Step.mk p q r hrS
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · have hnotT := hk (k + j) (Nat.le_add_right k j)
      rcases hsplit (k + j) with hTi | hSWi
      · exact False.elim (hnotT hTi)
      · simpa [Nat.add_assoc] using step_append_iff.mp hSWi
    · obtain ⟨i, hki, hRi⟩ := hinfR (k + m)
      have hnotT := hk i (Nat.le_trans (Nat.le_add_right k m) hki)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩
      simpa [hd, Nat.add_assoc] using hnotT_to_S hRi hnotT

def trackc_CEven4_no0_relDX_cert_0 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[(some 1), (some 0), (some 1)], [none, none, (some 2)], [none, none, none]], [(some 1), (some 2), (some 0)])
      | Sym.t => ([[(some 1), (some 0), (some 1)], [none, none, (some 2)], [none, none, (some 1)]], [(some 1), (some 2), (some 1)])
      | Sym.d0 => ([[(some 2), (some 1), (some 2)], [(some 2), (some 1), (some 2)], [(some 1), (some 0), (some 1)]], [(some 2), (some 3), (some 1)])
      | Sym.d1 => ([[(some 2), (some 1), (some 2)], [(some 2), (some 1), (some 2)], [(some 1), (some 0), (some 1)]], [(some 2), (some 3), (some 1)])
      | Sym.d2 => ([[(some 2), (some 1), (some 2)], [(some 2), (some 1), (some 2)], [none, none, (some 0)]], [(some 2), (some 3), (some 0)])
      | Sym.lmark => ([[(some 1), (some 1), (some 1)], [(some 2), (some 2), (some 2)], [(some 1), (some 1), (some 1)]], [(some 1), (some 2), (some 1)])
      | Sym.rmark => ([[none, (some 0), (some 2)], [none, (some 0), (some 2)], [none, (some 0), (some 2)]], [(some 2), (some 2), (some 2)])

def trackc_CEven4_no0_relDX_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.rmark] }
  ]
def trackc_CEven4_no0_relDX_R_1 : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.rmark] }
  ]

theorem trackc_CEven4_no0_relDX_step_0_rel : RelTopSN (srsRev trackc_CEven4_no0_relDX_T_0) (srsRev (trackc_CEven4_no0_relDX_R_1 ++ trackc_CEven4_no0_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_CEven4_no0_relDX_cert_0 allSyms (srsRev trackc_CEven4_no0_relDX_T_0) (srsRev (trackc_CEven4_no0_relDX_R_1 ++ trackc_CEven4_no0_relDX_weak)) allSyms_complete (by decide)

def trackc_CEven4_no0_relDX_cert_1 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 0), (some 2)], [(some 0), (some 0)]], [(some 2), (some 0)])
      | Sym.t => ([[(some 0), (some 2)], [(some 0), (some 0)]], [(some 2), (some 0)])
      | Sym.d0 => ([[(some 1), (some 3)], [(some 1), (some 1)]], [(some 3), (some 1)])
      | Sym.d1 => ([[(some 1), (some 3)], [(some 1), (some 1)]], [(some 3), (some 1)])
      | Sym.d2 => ([[(some 1), (some 3)], [(some 1), (some 1)]], [(some 3), (some 1)])
      | Sym.lmark => ([[(some 1), (some 1)], [(some 0), (some 0)]], [(some 1), (some 0)])
      | Sym.rmark => ([[(some 0), (some 1)], [(some 0), (some 1)]], [(some 2), (some 2)])

def trackc_CEven4_no0_relDX_T_1 : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.rmark] }
  ]
def trackc_CEven4_no0_relDX_R_2 : SRS Sym := []

theorem trackc_CEven4_no0_relDX_step_1_rel : RelTopSN (srsRev trackc_CEven4_no0_relDX_T_1) (srsRev (trackc_CEven4_no0_relDX_R_2 ++ trackc_CEven4_no0_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_CEven4_no0_relDX_cert_1 allSyms (srsRev trackc_CEven4_no0_relDX_T_1) (srsRev (trackc_CEven4_no0_relDX_R_2 ++ trackc_CEven4_no0_relDX_weak)) allSyms_complete (by decide)

private theorem trackc_CEven4_no0_relDX_terminates_rev_R2 : TerminatesOn (srsRev (trackc_CEven4_no0_relDX_R_2 ++ trackc_CEven4_no0_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_of_sn (sn_rev_iff.mpr (sn_mono (by decide) sn_T_minus_DT))
private theorem trackc_CEven4_no0_relDX_terminates_rev_stage_1 : TerminatesOn (srsRev trackc_CEven4_no0_relDX_T_1 ++ srsRev (trackc_CEven4_no0_relDX_R_2 ++ trackc_CEven4_no0_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev trackc_CEven4_no0_relDX_rules) (srsRev trackc_CEven4_no0_relDX_weak) (srsRev trackc_CEven4_no0_relDX_T_1) (srsRev (trackc_CEven4_no0_relDX_R_2 ++ trackc_CEven4_no0_relDX_weak))
    (by decide) (by decide) (by decide) trackc_CEven4_no0_relDX_step_1_rel trackc_CEven4_no0_relDX_terminates_rev_R2
private theorem trackc_CEven4_no0_relDX_terminates_rev_R1 : TerminatesOn (srsRev (trackc_CEven4_no0_relDX_R_1 ++ trackc_CEven4_no0_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_mono (by decide) trackc_CEven4_no0_relDX_terminates_rev_stage_1
private theorem trackc_CEven4_no0_relDX_terminates_rev_stage_0 : TerminatesOn (srsRev trackc_CEven4_no0_relDX_T_0 ++ srsRev (trackc_CEven4_no0_relDX_R_1 ++ trackc_CEven4_no0_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev trackc_CEven4_no0_relDX_rules) (srsRev trackc_CEven4_no0_relDX_weak) (srsRev trackc_CEven4_no0_relDX_T_0) (srsRev (trackc_CEven4_no0_relDX_R_1 ++ trackc_CEven4_no0_relDX_weak))
    (by decide) (by decide) (by decide) trackc_CEven4_no0_relDX_step_0_rel trackc_CEven4_no0_relDX_terminates_rev_R1
theorem trackc_CEven4_no0_relDX_full_sn : SN (trackc_CEven4_no0_relDX_rules ++ trackc_CEven4_no0_relDX_weak) :=
  sn_of_right_delim_check (delim := Sym.rmark) trackc_CEven4_no0_relDX_rules trackc_CEven4_no0_relDX_weak (by decide)
    (terminatesOn_mono (by decide) trackc_CEven4_no0_relDX_terminates_rev_stage_0) (sn_mono (by decide) sn_T_minus_DT)
theorem sn_CEven4_no0 : SN CEven4_no0_rules :=
  sn_mono (by decide) trackc_CEven4_no0_relDX_full_sn

def CEven4_no2_rules : SRS Sym := CEven4_rules.filter (fun r => !decide (r = { lhs := [.t, .f, .rmark], rhs := [.t, .rmark] }))

def trackc_CEven4_no2_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]


def trackc_CEven4_no2_cert_0 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[none, (some 0)], [none, (some 0)]], [(some 0), (some 1)])
      | (Sym.f, true) => ([[none, (some 0)], [none, none]], [(some 0), none])
      | (Sym.t, false) => ([[(some 0), none], [(some 0), none]], [none, none])
      | (Sym.t, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.d0, false) => ([[(some 1), none], [none, (some 1)]], [(some 2), (some 2)])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[none, (some 1)], [(some 1), none]], [(some 2), (some 2)])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[(some 1), none], [none, (some 1)]], [(some 2), (some 2)])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.lmark, true) => ([[(some 0), none], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[none, none], [none, none]], [(some 2), none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem trackc_CEven4_no2_step_0_sn : SN trackc_CEven4_no2_rules := by
  apply dp_sound (by decide)
  exact arctic_matrix_rel_top_sound trackc_CEven4_no2_cert_0 dpSyms (dpSRS trackc_CEven4_no2_rules) (mapUnmarked trackc_CEven4_no2_rules) dpSyms_complete (by decide)

theorem trackc_CEven4_no2_sn : SN trackc_CEven4_no2_rules := trackc_CEven4_no2_step_0_sn

theorem sn_CEven4_no2 : SN CEven4_no2_rules := sn_mono (by decide) trackc_CEven4_no2_sn


def TOdd4_no1_rules : SRS Sym := TOdd4_rules.filter (fun r => !decide (r = { lhs := [.f, .t, .rmark], rhs := [.d1, .f, .rmark] }))

def trackc_TOdd4_no1_relDX_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.t, Sym.rmark] }
  ]

def trackc_TOdd4_no1_relDX_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

private theorem trackc_TOdd4_no1_relDX_rel_step {Sym : Type} {T S R W : SRS Sym}
    (hT : RelSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S)
    (hSW : RelSN S W) : RelSN R W := by
  intro f hstep hinfR
  have hsplitR : ∀ {a b}, Step R a b → Step T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with
    | mk p q r hr =>
      rcases hcov r hr with hrT | hrS
      · exact Or.inl (Step.mk p q r hrT)
      · exact Or.inr (Step.mk p q r (List.mem_append_left W hrS))
  have hsplit : ∀ i, Step T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := by
    intro i
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ Step T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfinT : ∃ k, ∀ i, k ≤ i → ¬ Step T (f i) (f (i + 1)) :=
      Classical.byContradiction fun hnone =>
        hinfT fun k => Classical.byContradiction fun hno => hnone ⟨k, fun i hki hTi => hno ⟨i, hki, hTi⟩⟩
    obtain ⟨k, hk⟩ := hfinT
    have hnotT_to_S : ∀ {a b}, Step R a b → ¬ Step T a b → Step S a b := by
      intro a b hab hnt
      cases hab with
      | mk p q r hr =>
        rcases hcov r hr with hrT | hrS
        · exact False.elim (hnt (Step.mk p q r hrT))
        · exact Step.mk p q r hrS
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · have hnotT := hk (k + j) (Nat.le_add_right k j)
      rcases hsplit (k + j) with hTi | hSWi
      · exact False.elim (hnotT hTi)
      · simpa [Nat.add_assoc] using step_append_iff.mp hSWi
    · obtain ⟨i, hki, hRi⟩ := hinfR (k + m)
      have hnotT := hk i (Nat.le_trans (Nat.le_add_right k m) hki)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩
      simpa [hd, Nat.add_assoc] using hnotT_to_S hRi hnotT

def trackc_TOdd4_no1_relDX_cert_0 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 1), (some 1)], [(some 1), (some 1)]], [(some 1), (some 1)])
      | Sym.t => ([[none, none], [(some 1), (some 1)]], [(some 1), (some 1)])
      | Sym.d0 => ([[(some 2), (some 2)], [(some 2), (some 2)]], [(some 2), (some 2)])
      | Sym.d1 => ([[(some 2), (some 2)], [(some 2), (some 2)]], [(some 2), (some 2)])
      | Sym.d2 => ([[(some 2), (some 2)], [(some 2), (some 2)]], [(some 2), (some 2)])
      | Sym.lmark => ([[(some 1), (some 1)], [(some 1), (some 1)]], [(some 1), (some 1)])
      | Sym.rmark => ([[(some 2), none], [(some 2), none]], [(some 2), (some 2)])

def trackc_TOdd4_no1_relDX_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] }
  ]
def trackc_TOdd4_no1_relDX_R_1 : SRS Sym := [
    { lhs := [Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.t, Sym.rmark] }
  ]

theorem trackc_TOdd4_no1_relDX_step_0_rel : RelTopSN (srsRev trackc_TOdd4_no1_relDX_T_0) (srsRev (trackc_TOdd4_no1_relDX_R_1 ++ trackc_TOdd4_no1_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_TOdd4_no1_relDX_cert_0 allSyms (srsRev trackc_TOdd4_no1_relDX_T_0) (srsRev (trackc_TOdd4_no1_relDX_R_1 ++ trackc_TOdd4_no1_relDX_weak)) allSyms_complete (by decide)

def trackc_TOdd4_no1_relDX_cert_1 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 1), (some 1)], [none, none]], [(some 1), (some 0)])
      | Sym.t => ([[(some 1), (some 1)], [none, (some 1)]], [(some 1), (some 1)])
      | Sym.d0 => ([[(some 2), (some 2)], [(some 2), (some 2)]], [(some 2), (some 2)])
      | Sym.d1 => ([[(some 2), (some 2)], [(some 2), (some 2)]], [(some 2), (some 2)])
      | Sym.d2 => ([[(some 2), (some 2)], [none, (some 0)]], [(some 2), (some 0)])
      | Sym.lmark => ([[(some 1), (some 1)], [(some 1), (some 1)]], [(some 1), (some 1)])
      | Sym.rmark => ([[none, (some 1)], [none, (some 1)]], [(some 2), (some 2)])

def trackc_TOdd4_no1_relDX_T_1 : SRS Sym := [
    { lhs := [Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.t, Sym.rmark] }
  ]
def trackc_TOdd4_no1_relDX_R_2 : SRS Sym := []

theorem trackc_TOdd4_no1_relDX_step_1_rel : RelTopSN (srsRev trackc_TOdd4_no1_relDX_T_1) (srsRev (trackc_TOdd4_no1_relDX_R_2 ++ trackc_TOdd4_no1_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_TOdd4_no1_relDX_cert_1 allSyms (srsRev trackc_TOdd4_no1_relDX_T_1) (srsRev (trackc_TOdd4_no1_relDX_R_2 ++ trackc_TOdd4_no1_relDX_weak)) allSyms_complete (by decide)

private theorem trackc_TOdd4_no1_relDX_terminates_rev_R2 : TerminatesOn (srsRev (trackc_TOdd4_no1_relDX_R_2 ++ trackc_TOdd4_no1_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_of_sn (sn_rev_iff.mpr (sn_mono (by decide) sn_T_minus_DT))
private theorem trackc_TOdd4_no1_relDX_terminates_rev_stage_1 : TerminatesOn (srsRev trackc_TOdd4_no1_relDX_T_1 ++ srsRev (trackc_TOdd4_no1_relDX_R_2 ++ trackc_TOdd4_no1_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev trackc_TOdd4_no1_relDX_rules) (srsRev trackc_TOdd4_no1_relDX_weak) (srsRev trackc_TOdd4_no1_relDX_T_1) (srsRev (trackc_TOdd4_no1_relDX_R_2 ++ trackc_TOdd4_no1_relDX_weak))
    (by decide) (by decide) (by decide) trackc_TOdd4_no1_relDX_step_1_rel trackc_TOdd4_no1_relDX_terminates_rev_R2
private theorem trackc_TOdd4_no1_relDX_terminates_rev_R1 : TerminatesOn (srsRev (trackc_TOdd4_no1_relDX_R_1 ++ trackc_TOdd4_no1_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_mono (by decide) trackc_TOdd4_no1_relDX_terminates_rev_stage_1
private theorem trackc_TOdd4_no1_relDX_terminates_rev_stage_0 : TerminatesOn (srsRev trackc_TOdd4_no1_relDX_T_0 ++ srsRev (trackc_TOdd4_no1_relDX_R_1 ++ trackc_TOdd4_no1_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev trackc_TOdd4_no1_relDX_rules) (srsRev trackc_TOdd4_no1_relDX_weak) (srsRev trackc_TOdd4_no1_relDX_T_0) (srsRev (trackc_TOdd4_no1_relDX_R_1 ++ trackc_TOdd4_no1_relDX_weak))
    (by decide) (by decide) (by decide) trackc_TOdd4_no1_relDX_step_0_rel trackc_TOdd4_no1_relDX_terminates_rev_R1
theorem trackc_TOdd4_no1_relDX_full_sn : SN (trackc_TOdd4_no1_relDX_rules ++ trackc_TOdd4_no1_relDX_weak) :=
  sn_of_right_delim_check (delim := Sym.rmark) trackc_TOdd4_no1_relDX_rules trackc_TOdd4_no1_relDX_weak (by decide)
    (terminatesOn_mono (by decide) trackc_TOdd4_no1_relDX_terminates_rev_stage_0) (sn_mono (by decide) sn_T_minus_DT)
theorem sn_TOdd4_no1 : SN TOdd4_no1_rules :=
  sn_mono (by decide) trackc_TOdd4_no1_relDX_full_sn

def TOdd4_no3_rules : SRS Sym := TOdd4_rules.filter (fun r => !decide (r = { lhs := [.t, .t, .rmark], rhs := [.d2, .t, .rmark] }))

def trackc_TOdd4_no3_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def trackc_TOdd4_no3_cert_0 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 0), none], [none, (some 1)]], [none, none])
      | Sym.t => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | Sym.d0 => ([[(some 0), none], [(some 1), (some 2)]], [none, none])
      | Sym.d1 => ([[(some 0), none], [(some 1), (some 2)]], [none, none])
      | Sym.d2 => ([[(some 0), none], [(some 1), (some 2)]], [none, none])
      | Sym.lmark => ([[(some 0), (some 0)], [none, none]], [none, none])
      | Sym.rmark => ([[(some 0), none], [none, none]], [none, none])

def trackc_TOdd4_no3_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def trackc_TOdd4_no3_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_TOdd4_no3_step_0_rel : RelSN trackc_TOdd4_no3_T_0 trackc_TOdd4_no3_R_1 := by
  exact arctic_matrix_rel_sound trackc_TOdd4_no3_cert_0 allSyms trackc_TOdd4_no3_T_0 trackc_TOdd4_no3_R_1 allSyms_complete (by decide)


def trackc_TOdd4_no3_cert_1 : ArcticRuleCert (DPSym Sym) where
  dim := 2
  interp :=
    fun
      | (Sym.f, false) => ([[(some 0), none], [none, (some 1)]], [none, none])
      | (Sym.f, true) => ([[none, (some 0)], [none, none]], [(some 0), none])
      | (Sym.t, false) => ([[none, (some 1)], [none, (some 1)]], [(some 1), (some 1)])
      | (Sym.t, true) => ([[none, (some 0)], [none, none]], [(some 0), none])
      | (Sym.d0, false) => ([[none, none], [none, (some 2)]], [(some 0), (some 2)])
      | (Sym.d0, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d1, false) => ([[(some 1), (some 1)], [(some 0), (some 2)]], [(some 0), (some 2)])
      | (Sym.d1, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.d2, false) => ([[(some 1), (some 2)], [(some 0), (some 2)]], [(some 2), (some 2)])
      | (Sym.d2, true) => ([[(some 0), none], [none, (some 0)]], [none, none])
      | (Sym.lmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.lmark, true) => ([[(some 1), none], [none, none]], [none, none])
      | (Sym.rmark, false) => ([[none, none], [none, none]], [(some 0), none])
      | (Sym.rmark, true) => ([[(some 0), none], [none, (some 0)]], [none, none])

theorem trackc_TOdd4_no3_step_1_sn : SN trackc_TOdd4_no3_R_1 := by
  apply dp_sound (by decide)
  exact arctic_matrix_rel_top_sound trackc_TOdd4_no3_cert_1 dpSyms (dpSRS trackc_TOdd4_no3_R_1) (mapUnmarked trackc_TOdd4_no3_R_1) dpSyms_complete (by decide)

theorem trackc_TOdd4_no3_sn_from_trackc_TOdd4_no3_rules : SN trackc_TOdd4_no3_rules := by
  exact relSN_rule_removal trackc_TOdd4_no3_step_0_rel (by decide) trackc_TOdd4_no3_step_1_sn

theorem trackc_TOdd4_no3_sn : SN trackc_TOdd4_no3_rules := trackc_TOdd4_no3_sn_from_trackc_TOdd4_no3_rules

theorem sn_TOdd4_no3 : SN TOdd4_no3_rules := sn_mono (by decide) trackc_TOdd4_no3_sn


def CEven8_no2_rules : SRS Sym := CEven8_rules.filter (fun r => !decide (r = { lhs := [.f, .t, .f, .rmark], rhs := [.f, .t, .rmark] }))

def trackc_CEven8_no2_relDX_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.t, Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.rmark] }
  ]

def trackc_CEven8_no2_relDX_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

private theorem trackc_CEven8_no2_relDX_rel_step {Sym : Type} {T S R W : SRS Sym}
    (hT : RelSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S)
    (hSW : RelSN S W) : RelSN R W := by
  intro f hstep hinfR
  have hsplitR : ∀ {a b}, Step R a b → Step T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with
    | mk p q r hr =>
      rcases hcov r hr with hrT | hrS
      · exact Or.inl (Step.mk p q r hrT)
      · exact Or.inr (Step.mk p q r (List.mem_append_left W hrS))
  have hsplit : ∀ i, Step T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := by
    intro i
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ Step T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfinT : ∃ k, ∀ i, k ≤ i → ¬ Step T (f i) (f (i + 1)) :=
      Classical.byContradiction fun hnone =>
        hinfT fun k => Classical.byContradiction fun hno => hnone ⟨k, fun i hki hTi => hno ⟨i, hki, hTi⟩⟩
    obtain ⟨k, hk⟩ := hfinT
    have hnotT_to_S : ∀ {a b}, Step R a b → ¬ Step T a b → Step S a b := by
      intro a b hab hnt
      cases hab with
      | mk p q r hr =>
        rcases hcov r hr with hrT | hrS
        · exact False.elim (hnt (Step.mk p q r hrT))
        · exact Step.mk p q r hrS
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · have hnotT := hk (k + j) (Nat.le_add_right k j)
      rcases hsplit (k + j) with hTi | hSWi
      · exact False.elim (hnotT hTi)
      · simpa [Nat.add_assoc] using step_append_iff.mp hSWi
    · obtain ⟨i, hki, hRi⟩ := hinfR (k + m)
      have hnotT := hk i (Nat.le_trans (Nat.le_add_right k m) hki)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩
      simpa [hd, Nat.add_assoc] using hnotT_to_S hRi hnotT

def trackc_CEven8_no2_relDX_cert_0 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[none, none], [(some 2), none]], [(some 1), (some 2)])
      | Sym.t => ([[none, none], [(some 2), none]], [(some 0), (some 2)])
      | Sym.d0 => ([[(some 1), none], [(some 2), (some 1)]], [(some 1), (some 3)])
      | Sym.d1 => ([[(some 1), none], [(some 2), (some 1)]], [(some 1), (some 3)])
      | Sym.d2 => ([[(some 0), none], [(some 2), (some 1)]], [(some 0), (some 3)])
      | Sym.lmark => ([[(some 1), (some 1)], [(some 2), (some 2)]], [(some 1), (some 2)])
      | Sym.rmark => ([[(some 1), (some 0)], [(some 1), (some 0)]], [(some 2), (some 2)])

def trackc_CEven8_no2_relDX_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.f, Sym.rmark] }
  ]
def trackc_CEven8_no2_relDX_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.t, Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.rmark] }
  ]

theorem trackc_CEven8_no2_relDX_step_0_rel : RelTopSN (srsRev trackc_CEven8_no2_relDX_T_0) (srsRev (trackc_CEven8_no2_relDX_R_1 ++ trackc_CEven8_no2_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_CEven8_no2_relDX_cert_0 allSyms (srsRev trackc_CEven8_no2_relDX_T_0) (srsRev (trackc_CEven8_no2_relDX_R_1 ++ trackc_CEven8_no2_relDX_weak)) allSyms_complete (by decide)

def trackc_CEven8_no2_relDX_cert_1 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[(some 1), (some 1), none], [none, none, none], [none, (some 1), none]], [(some 1), (some 0), (some 2)])
      | Sym.t => ([[(some 1), (some 1), (some 0)], [none, (some 1), none], [none, (some 2), none]], [(some 1), (some 1), (some 3)])
      | Sym.d0 => ([[(some 2), (some 2), none], [(some 1), (some 1), none], [(some 2), (some 2), none]], [(some 2), (some 1), (some 3)])
      | Sym.d1 => ([[(some 2), (some 2), none], [(some 1), (some 1), none], [(some 2), (some 2), (some 0)]], [(some 2), (some 1), (some 3)])
      | Sym.d2 => ([[(some 2), (some 2), (some 0)], [none, (some 0), none], [(some 2), (some 2), (some 0)]], [(some 2), (some 0), (some 3)])
      | Sym.lmark => ([[(some 1), (some 1), (some 1)], [(some 1), (some 1), (some 1)], [(some 3), (some 3), (some 3)]], [(some 1), (some 1), (some 3)])
      | Sym.rmark => ([[none, (some 1), (some 0)], [none, (some 1), (some 0)], [none, (some 1), (some 0)]], [(some 2), (some 2), (some 2)])

def trackc_CEven8_no2_relDX_T_1 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.rmark] }
  ]
def trackc_CEven8_no2_relDX_R_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.t, Sym.rmark] }
  ]

theorem trackc_CEven8_no2_relDX_step_1_rel : RelTopSN (srsRev trackc_CEven8_no2_relDX_T_1) (srsRev (trackc_CEven8_no2_relDX_R_2 ++ trackc_CEven8_no2_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_CEven8_no2_relDX_cert_1 allSyms (srsRev trackc_CEven8_no2_relDX_T_1) (srsRev (trackc_CEven8_no2_relDX_R_2 ++ trackc_CEven8_no2_relDX_weak)) allSyms_complete (by decide)

def trackc_CEven8_no2_relDX_cert_2 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 1), (some 1)], [(some 0), (some 1)]], [(some 2), (some 1)])
      | Sym.t => ([[(some 1), (some 1)], [(some 1), (some 1)]], [(some 1), (some 1)])
      | Sym.d0 => ([[(some 1), (some 2)], [(some 1), (some 2)]], [(some 2), (some 2)])
      | Sym.d1 => ([[(some 1), (some 2)], [(some 1), (some 2)]], [(some 2), (some 2)])
      | Sym.d2 => ([[(some 1), (some 2)], [(some 1), (some 2)]], [(some 2), (some 2)])
      | Sym.lmark => ([[(some 1), (some 1)], [(some 1), (some 1)]], [(some 1), (some 1)])
      | Sym.rmark => ([[none, (some 0)], [none, (some 0)]], [(some 2), (some 2)])

def trackc_CEven8_no2_relDX_T_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.t, Sym.rmark] }
  ]
def trackc_CEven8_no2_relDX_R_3 : SRS Sym := []

theorem trackc_CEven8_no2_relDX_step_2_rel : RelTopSN (srsRev trackc_CEven8_no2_relDX_T_2) (srsRev (trackc_CEven8_no2_relDX_R_3 ++ trackc_CEven8_no2_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_CEven8_no2_relDX_cert_2 allSyms (srsRev trackc_CEven8_no2_relDX_T_2) (srsRev (trackc_CEven8_no2_relDX_R_3 ++ trackc_CEven8_no2_relDX_weak)) allSyms_complete (by decide)

private theorem trackc_CEven8_no2_relDX_terminates_rev_R3 : TerminatesOn (srsRev (trackc_CEven8_no2_relDX_R_3 ++ trackc_CEven8_no2_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_of_sn (sn_rev_iff.mpr (sn_mono (by decide) sn_T_minus_DT))
private theorem trackc_CEven8_no2_relDX_terminates_rev_stage_2 : TerminatesOn (srsRev trackc_CEven8_no2_relDX_T_2 ++ srsRev (trackc_CEven8_no2_relDX_R_3 ++ trackc_CEven8_no2_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev trackc_CEven8_no2_relDX_rules) (srsRev trackc_CEven8_no2_relDX_weak) (srsRev trackc_CEven8_no2_relDX_T_2) (srsRev (trackc_CEven8_no2_relDX_R_3 ++ trackc_CEven8_no2_relDX_weak))
    (by decide) (by decide) (by decide) trackc_CEven8_no2_relDX_step_2_rel trackc_CEven8_no2_relDX_terminates_rev_R3
private theorem trackc_CEven8_no2_relDX_terminates_rev_R2 : TerminatesOn (srsRev (trackc_CEven8_no2_relDX_R_2 ++ trackc_CEven8_no2_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_mono (by decide) trackc_CEven8_no2_relDX_terminates_rev_stage_2
private theorem trackc_CEven8_no2_relDX_terminates_rev_stage_1 : TerminatesOn (srsRev trackc_CEven8_no2_relDX_T_1 ++ srsRev (trackc_CEven8_no2_relDX_R_2 ++ trackc_CEven8_no2_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev trackc_CEven8_no2_relDX_rules) (srsRev trackc_CEven8_no2_relDX_weak) (srsRev trackc_CEven8_no2_relDX_T_1) (srsRev (trackc_CEven8_no2_relDX_R_2 ++ trackc_CEven8_no2_relDX_weak))
    (by decide) (by decide) (by decide) trackc_CEven8_no2_relDX_step_1_rel trackc_CEven8_no2_relDX_terminates_rev_R2
private theorem trackc_CEven8_no2_relDX_terminates_rev_R1 : TerminatesOn (srsRev (trackc_CEven8_no2_relDX_R_1 ++ trackc_CEven8_no2_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_mono (by decide) trackc_CEven8_no2_relDX_terminates_rev_stage_1
private theorem trackc_CEven8_no2_relDX_terminates_rev_stage_0 : TerminatesOn (srsRev trackc_CEven8_no2_relDX_T_0 ++ srsRev (trackc_CEven8_no2_relDX_R_1 ++ trackc_CEven8_no2_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev trackc_CEven8_no2_relDX_rules) (srsRev trackc_CEven8_no2_relDX_weak) (srsRev trackc_CEven8_no2_relDX_T_0) (srsRev (trackc_CEven8_no2_relDX_R_1 ++ trackc_CEven8_no2_relDX_weak))
    (by decide) (by decide) (by decide) trackc_CEven8_no2_relDX_step_0_rel trackc_CEven8_no2_relDX_terminates_rev_R1
theorem trackc_CEven8_no2_relDX_full_sn : SN (trackc_CEven8_no2_relDX_rules ++ trackc_CEven8_no2_relDX_weak) :=
  sn_of_right_delim_check (delim := Sym.rmark) trackc_CEven8_no2_relDX_rules trackc_CEven8_no2_relDX_weak (by decide)
    (terminatesOn_mono (by decide) trackc_CEven8_no2_relDX_terminates_rev_stage_0) (sn_mono (by decide) sn_T_minus_DT)
theorem sn_CEven8_no2 : SN CEven8_no2_rules :=
  sn_mono (by decide) trackc_CEven8_no2_relDX_full_sn

def CEven8_no4_rules : SRS Sym := CEven8_rules.filter (fun r => !decide (r = { lhs := [.t, .f, .f, .rmark], rhs := [.t, .f, .rmark] }))

def trackc_CEven8_no4_relDX_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.t, Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.t, Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.rmark] }
  ]

def trackc_CEven8_no4_relDX_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

private theorem trackc_CEven8_no4_relDX_rel_step {Sym : Type} {T S R W : SRS Sym}
    (hT : RelSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S)
    (hSW : RelSN S W) : RelSN R W := by
  intro f hstep hinfR
  have hsplitR : ∀ {a b}, Step R a b → Step T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with
    | mk p q r hr =>
      rcases hcov r hr with hrT | hrS
      · exact Or.inl (Step.mk p q r hrT)
      · exact Or.inr (Step.mk p q r (List.mem_append_left W hrS))
  have hsplit : ∀ i, Step T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := by
    intro i
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ Step T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfinT : ∃ k, ∀ i, k ≤ i → ¬ Step T (f i) (f (i + 1)) :=
      Classical.byContradiction fun hnone =>
        hinfT fun k => Classical.byContradiction fun hno => hnone ⟨k, fun i hki hTi => hno ⟨i, hki, hTi⟩⟩
    obtain ⟨k, hk⟩ := hfinT
    have hnotT_to_S : ∀ {a b}, Step R a b → ¬ Step T a b → Step S a b := by
      intro a b hab hnt
      cases hab with
      | mk p q r hr =>
        rcases hcov r hr with hrT | hrS
        · exact False.elim (hnt (Step.mk p q r hrT))
        · exact Step.mk p q r hrS
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · have hnotT := hk (k + j) (Nat.le_add_right k j)
      rcases hsplit (k + j) with hTi | hSWi
      · exact False.elim (hnotT hTi)
      · simpa [Nat.add_assoc] using step_append_iff.mp hSWi
    · obtain ⟨i, hki, hRi⟩ := hinfR (k + m)
      have hnotT := hk i (Nat.le_trans (Nat.le_add_right k m) hki)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩
      simpa [hd, Nat.add_assoc] using hnotT_to_S hRi hnotT

def trackc_CEven8_no4_relDX_cert_0 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[none, (some 2)], [none, none]], [(some 1), none])
      | Sym.t => ([[none, (some 2)], [none, (some 0)]], [(some 1), (some 0)])
      | Sym.d0 => ([[(some 1), (some 3)], [none, none]], [(some 3), (some 1)])
      | Sym.d1 => ([[(some 1), (some 3)], [none, none]], [(some 3), (some 1)])
      | Sym.d2 => ([[(some 1), (some 3)], [none, (some 0)]], [(some 3), none])
      | Sym.lmark => ([[(some 2), (some 2)], [none, none]], [(some 2), (some 0)])
      | Sym.rmark => ([[(some 1), (some 2)], [(some 1), (some 2)]], [(some 2), (some 2)])

def trackc_CEven8_no4_relDX_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.t, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.t, Sym.rmark] }
  ]
def trackc_CEven8_no4_relDX_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.t, Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.rmark] }
  ]

theorem trackc_CEven8_no4_relDX_step_0_rel : RelTopSN (srsRev trackc_CEven8_no4_relDX_T_0) (srsRev (trackc_CEven8_no4_relDX_R_1 ++ trackc_CEven8_no4_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_CEven8_no4_relDX_cert_0 allSyms (srsRev trackc_CEven8_no4_relDX_T_0) (srsRev (trackc_CEven8_no4_relDX_R_1 ++ trackc_CEven8_no4_relDX_weak)) allSyms_complete (by decide)

def trackc_CEven8_no4_relDX_cert_1 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[(some 1), (some 1), none], [none, none, none], [none, (some 1), none]], [(some 1), (some 0), (some 2)])
      | Sym.t => ([[(some 1), (some 1), (some 0)], [none, (some 1), none], [none, (some 2), none]], [(some 1), (some 1), (some 3)])
      | Sym.d0 => ([[(some 2), (some 2), none], [(some 1), (some 1), none], [(some 2), (some 2), none]], [(some 2), (some 1), (some 3)])
      | Sym.d1 => ([[(some 2), (some 2), none], [(some 1), (some 1), none], [(some 2), (some 2), (some 0)]], [(some 2), (some 1), (some 3)])
      | Sym.d2 => ([[(some 2), (some 2), (some 0)], [none, (some 0), none], [(some 2), (some 2), (some 0)]], [(some 2), (some 0), (some 3)])
      | Sym.lmark => ([[(some 1), (some 1), (some 1)], [(some 1), (some 1), (some 1)], [(some 3), (some 3), (some 3)]], [(some 1), (some 1), (some 3)])
      | Sym.rmark => ([[none, (some 1), (some 0)], [none, (some 1), (some 0)], [none, (some 1), (some 0)]], [(some 2), (some 2), (some 2)])

def trackc_CEven8_no4_relDX_T_1 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.rmark] }
  ]
def trackc_CEven8_no4_relDX_R_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.t, Sym.rmark] }
  ]

theorem trackc_CEven8_no4_relDX_step_1_rel : RelTopSN (srsRev trackc_CEven8_no4_relDX_T_1) (srsRev (trackc_CEven8_no4_relDX_R_2 ++ trackc_CEven8_no4_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_CEven8_no4_relDX_cert_1 allSyms (srsRev trackc_CEven8_no4_relDX_T_1) (srsRev (trackc_CEven8_no4_relDX_R_2 ++ trackc_CEven8_no4_relDX_weak)) allSyms_complete (by decide)

def trackc_CEven8_no4_relDX_cert_2 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 1), (some 1)], [(some 0), (some 1)]], [(some 2), (some 1)])
      | Sym.t => ([[(some 1), (some 1)], [(some 1), (some 1)]], [(some 1), (some 1)])
      | Sym.d0 => ([[(some 1), (some 2)], [(some 1), (some 2)]], [(some 2), (some 2)])
      | Sym.d1 => ([[(some 1), (some 2)], [(some 1), (some 2)]], [(some 2), (some 2)])
      | Sym.d2 => ([[(some 1), (some 2)], [(some 1), (some 2)]], [(some 2), (some 2)])
      | Sym.lmark => ([[(some 1), (some 1)], [(some 1), (some 1)]], [(some 1), (some 1)])
      | Sym.rmark => ([[none, (some 0)], [none, (some 0)]], [(some 2), (some 2)])

def trackc_CEven8_no4_relDX_T_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.t, Sym.rmark] }
  ]
def trackc_CEven8_no4_relDX_R_3 : SRS Sym := []

theorem trackc_CEven8_no4_relDX_step_2_rel : RelTopSN (srsRev trackc_CEven8_no4_relDX_T_2) (srsRev (trackc_CEven8_no4_relDX_R_3 ++ trackc_CEven8_no4_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_CEven8_no4_relDX_cert_2 allSyms (srsRev trackc_CEven8_no4_relDX_T_2) (srsRev (trackc_CEven8_no4_relDX_R_3 ++ trackc_CEven8_no4_relDX_weak)) allSyms_complete (by decide)

private theorem trackc_CEven8_no4_relDX_terminates_rev_R3 : TerminatesOn (srsRev (trackc_CEven8_no4_relDX_R_3 ++ trackc_CEven8_no4_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_of_sn (sn_rev_iff.mpr (sn_mono (by decide) sn_T_minus_DT))
private theorem trackc_CEven8_no4_relDX_terminates_rev_stage_2 : TerminatesOn (srsRev trackc_CEven8_no4_relDX_T_2 ++ srsRev (trackc_CEven8_no4_relDX_R_3 ++ trackc_CEven8_no4_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev trackc_CEven8_no4_relDX_rules) (srsRev trackc_CEven8_no4_relDX_weak) (srsRev trackc_CEven8_no4_relDX_T_2) (srsRev (trackc_CEven8_no4_relDX_R_3 ++ trackc_CEven8_no4_relDX_weak))
    (by decide) (by decide) (by decide) trackc_CEven8_no4_relDX_step_2_rel trackc_CEven8_no4_relDX_terminates_rev_R3
private theorem trackc_CEven8_no4_relDX_terminates_rev_R2 : TerminatesOn (srsRev (trackc_CEven8_no4_relDX_R_2 ++ trackc_CEven8_no4_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_mono (by decide) trackc_CEven8_no4_relDX_terminates_rev_stage_2
private theorem trackc_CEven8_no4_relDX_terminates_rev_stage_1 : TerminatesOn (srsRev trackc_CEven8_no4_relDX_T_1 ++ srsRev (trackc_CEven8_no4_relDX_R_2 ++ trackc_CEven8_no4_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev trackc_CEven8_no4_relDX_rules) (srsRev trackc_CEven8_no4_relDX_weak) (srsRev trackc_CEven8_no4_relDX_T_1) (srsRev (trackc_CEven8_no4_relDX_R_2 ++ trackc_CEven8_no4_relDX_weak))
    (by decide) (by decide) (by decide) trackc_CEven8_no4_relDX_step_1_rel trackc_CEven8_no4_relDX_terminates_rev_R2
private theorem trackc_CEven8_no4_relDX_terminates_rev_R1 : TerminatesOn (srsRev (trackc_CEven8_no4_relDX_R_1 ++ trackc_CEven8_no4_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_mono (by decide) trackc_CEven8_no4_relDX_terminates_rev_stage_1
private theorem trackc_CEven8_no4_relDX_terminates_rev_stage_0 : TerminatesOn (srsRev trackc_CEven8_no4_relDX_T_0 ++ srsRev (trackc_CEven8_no4_relDX_R_1 ++ trackc_CEven8_no4_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev trackc_CEven8_no4_relDX_rules) (srsRev trackc_CEven8_no4_relDX_weak) (srsRev trackc_CEven8_no4_relDX_T_0) (srsRev (trackc_CEven8_no4_relDX_R_1 ++ trackc_CEven8_no4_relDX_weak))
    (by decide) (by decide) (by decide) trackc_CEven8_no4_relDX_step_0_rel trackc_CEven8_no4_relDX_terminates_rev_R1
theorem trackc_CEven8_no4_relDX_full_sn : SN (trackc_CEven8_no4_relDX_rules ++ trackc_CEven8_no4_relDX_weak) :=
  sn_of_right_delim_check (delim := Sym.rmark) trackc_CEven8_no4_relDX_rules trackc_CEven8_no4_relDX_weak (by decide)
    (terminatesOn_mono (by decide) trackc_CEven8_no4_relDX_terminates_rev_stage_0) (sn_mono (by decide) sn_T_minus_DT)
theorem sn_CEven8_no4 : SN CEven8_no4_rules :=
  sn_mono (by decide) trackc_CEven8_no4_relDX_full_sn

def CEven8_no6_rules : SRS Sym := CEven8_rules.filter (fun r => !decide (r = { lhs := [.t, .t, .f, .rmark], rhs := [.t, .t, .rmark] }))

def trackc_CEven8_no6_relB_rules : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def trackc_CEven8_no6_relB_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.t, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

private theorem trackc_CEven8_no6_relB_rel_step {Sym : Type} {T S R W : SRS Sym}
    (hT : RelSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S)
    (hSW : RelSN S W) : RelSN R W := by
  intro f hstep hinfR
  have hsplitR : ∀ {a b}, Step R a b → Step T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with
    | mk p q r hr =>
      rcases hcov r hr with hrT | hrS
      · exact Or.inl (Step.mk p q r hrT)
      · exact Or.inr (Step.mk p q r (List.mem_append_left W hrS))
  have hsplit : ∀ i, Step T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := by
    intro i
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ Step T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfinT : ∃ k, ∀ i, k ≤ i → ¬ Step T (f i) (f (i + 1)) :=
      Classical.byContradiction fun hnone =>
        hinfT fun k => Classical.byContradiction fun hno => hnone ⟨k, fun i hki hTi => hno ⟨i, hki, hTi⟩⟩
    obtain ⟨k, hk⟩ := hfinT
    have hnotT_to_S : ∀ {a b}, Step R a b → ¬ Step T a b → Step S a b := by
      intro a b hab hnt
      cases hab with
      | mk p q r hr =>
        rcases hcov r hr with hrT | hrS
        · exact False.elim (hnt (Step.mk p q r hrT))
        · exact Step.mk p q r hrS
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · have hnotT := hk (k + j) (Nat.le_add_right k j)
      rcases hsplit (k + j) with hTi | hSWi
      · exact False.elim (hnotT hTi)
      · simpa [Nat.add_assoc] using step_append_iff.mp hSWi
    · obtain ⟨i, hki, hRi⟩ := hinfR (k + m)
      have hnotT := hk i (Nat.le_trans (Nat.le_add_right k m) hki)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩
      simpa [hd, Nat.add_assoc] using hnotT_to_S hRi hnotT

def trackc_CEven8_no6_relB_cert_0 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[none, none, (some 0)], [none, none, (some 0)], [none, (some 0), (some 1)]], [(some 0), (some 1), none])
      | Sym.t => ([[(some 0), none, (some 0)], [(some 1), none, (some 0)], [(some 0), (some 1), (some 1)]], [none, none, none])
      | Sym.d0 => ([[(some 0), none, none], [(some 2), none, (some 1)], [none, (some 2), (some 2)]], [none, (some 1), (some 2)])
      | Sym.d1 => ([[none, none, none], [none, (some 0), (some 1)], [(some 2), (some 2), (some 2)]], [(some 2), (some 2), none])
      | Sym.d2 => ([[(some 2), (some 1), none], [(some 0), (some 2), (some 1)], [none, (some 1), (some 2)]], [none, (some 1), (some 2)])
      | Sym.lmark => ([[none, (some 0), none], [none, none, none], [none, none, none]], [(some 0), none, none])
      | Sym.rmark => ([[none, none, none], [none, none, none], [none, none, none]], [(some 2), none, none])

def trackc_CEven8_no6_relB_T_0 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def trackc_CEven8_no6_relB_R_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem trackc_CEven8_no6_relB_step_0_rel : RelTopSN trackc_CEven8_no6_relB_T_0 (trackc_CEven8_no6_relB_R_1 ++ trackc_CEven8_no6_relB_weak) := by
  exact arctic_matrix_rel_top_sound trackc_CEven8_no6_relB_cert_0 allSyms trackc_CEven8_no6_relB_T_0 (trackc_CEven8_no6_relB_R_1 ++ trackc_CEven8_no6_relB_weak) allSyms_complete (by decide)

def trackc_CEven8_no6_relB_cert_1 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[none, none], [none, none]], [(some 0), none])
      | Sym.t => ([[none, none], [none, none]], [(some 0), (some 1)])
      | Sym.d0 => ([[none, none], [none, none]], [(some 0), none])
      | Sym.d1 => ([[(some 0), none], [none, none]], [none, none])
      | Sym.d2 => ([[none, none], [none, none]], [(some 0), (some 1)])
      | Sym.lmark => ([[none, (some 0)], [none, none]], [(some 0), none])
      | Sym.rmark => ([[none, none], [none, none]], [(some 0), none])

def trackc_CEven8_no6_relB_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def trackc_CEven8_no6_relB_R_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem trackc_CEven8_no6_relB_step_1_rel : RelTopSN trackc_CEven8_no6_relB_T_1 (trackc_CEven8_no6_relB_R_2 ++ trackc_CEven8_no6_relB_weak) := by
  exact arctic_matrix_rel_top_sound trackc_CEven8_no6_relB_cert_1 allSyms trackc_CEven8_no6_relB_T_1 (trackc_CEven8_no6_relB_R_2 ++ trackc_CEven8_no6_relB_weak) allSyms_complete (by decide)

def trackc_CEven8_no6_relB_cert_2 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[none, none], [(some 0), none]], [(some 0), none])
      | Sym.t => ([[none, none], [(some 1), none]], [(some 1), none])
      | Sym.d0 => ([[none, none], [none, none]], [(some 0), none])
      | Sym.d1 => ([[none, none], [none, none]], [(some 0), (some 1)])
      | Sym.d2 => ([[none, none], [none, none]], [(some 1), none])
      | Sym.lmark => ([[none, (some 0)], [none, none]], [(some 0), none])
      | Sym.rmark => ([[(some 0), none], [none, none]], [none, none])

def trackc_CEven8_no6_relB_T_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]
def trackc_CEven8_no6_relB_R_3 : SRS Sym := []

theorem trackc_CEven8_no6_relB_step_2_rel : RelTopSN trackc_CEven8_no6_relB_T_2 (trackc_CEven8_no6_relB_R_3 ++ trackc_CEven8_no6_relB_weak) := by
  exact arctic_matrix_rel_top_sound trackc_CEven8_no6_relB_cert_2 allSyms trackc_CEven8_no6_relB_T_2 (trackc_CEven8_no6_relB_R_3 ++ trackc_CEven8_no6_relB_weak) allSyms_complete (by decide)

def trackc_CEven8_no6_DA_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.t, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

def trackc_CEven8_no6_DA_cert_0 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[1]], [1])
      | Sym.t => ([[1]], [1])
      | Sym.d0 => ([[1]], [0])
      | Sym.d1 => ([[1]], [0])
      | Sym.d2 => ([[1]], [0])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_CEven8_no6_DA_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.f, Sym.rmark], rhs := [Sym.f, Sym.t, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.f, Sym.rmark], rhs := [Sym.t, Sym.f, Sym.rmark] }
  ]
def trackc_CEven8_no6_DA_R_1 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem trackc_CEven8_no6_DA_step_0_rel : RelSN trackc_CEven8_no6_DA_T_0 trackc_CEven8_no6_DA_R_1 := by
  exact natural_matrix_rel_sound trackc_CEven8_no6_DA_cert_0 allSyms trackc_CEven8_no6_DA_T_0 trackc_CEven8_no6_DA_R_1 allSyms_complete (by decide)

def trackc_CEven8_no6_DA_cert_1 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[2]], [0])
      | Sym.t => ([[2]], [1])
      | Sym.d0 => ([[1]], [1])
      | Sym.d1 => ([[1]], [1])
      | Sym.d2 => ([[1]], [1])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_CEven8_no6_DA_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def trackc_CEven8_no6_DA_R_2 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.rmark] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] }
  ]

theorem trackc_CEven8_no6_DA_step_1_rel : RelSN trackc_CEven8_no6_DA_T_1 trackc_CEven8_no6_DA_R_2 := by
  exact natural_matrix_rel_sound trackc_CEven8_no6_DA_cert_1 allSyms trackc_CEven8_no6_DA_T_1 trackc_CEven8_no6_DA_R_2 allSyms_complete (by decide)

def trackc_CEven8_no6_DA_cert_2 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[1]], [0])
      | Sym.t => ([[2]], [0])
      | Sym.d0 => ([[1]], [0])
      | Sym.d1 => ([[2]], [0])
      | Sym.d2 => ([[1]], [0])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [1])

def trackc_CEven8_no6_DA_T_2 : SRS Sym := [
    { lhs := [Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.rmark] }
  ]
def trackc_CEven8_no6_DA_R_3 : SRS Sym := [
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] }
  ]

theorem trackc_CEven8_no6_DA_step_2_rel : RelSN trackc_CEven8_no6_DA_T_2 trackc_CEven8_no6_DA_R_3 := by
  exact natural_matrix_rel_sound trackc_CEven8_no6_DA_cert_2 allSyms trackc_CEven8_no6_DA_T_2 trackc_CEven8_no6_DA_R_3 allSyms_complete (by decide)

def trackc_CEven8_no6_DA_cert_3 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[1]], [1])
      | Sym.t => ([[1]], [0])
      | Sym.d0 => ([[1]], [0])
      | Sym.d1 => ([[1]], [0])
      | Sym.d2 => ([[1]], [0])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def trackc_CEven8_no6_DA_T_3 : SRS Sym := [
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] }
  ]
def trackc_CEven8_no6_DA_R_4 : SRS Sym := []

theorem trackc_CEven8_no6_DA_step_3_rel : RelSN trackc_CEven8_no6_DA_T_3 trackc_CEven8_no6_DA_R_4 := by
  exact natural_matrix_rel_sound trackc_CEven8_no6_DA_cert_3 allSyms trackc_CEven8_no6_DA_T_3 trackc_CEven8_no6_DA_R_4 allSyms_complete (by decide)

private theorem trackc_CEven8_no6_DA_empty_sn : SN trackc_CEven8_no6_DA_R_4 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step trackc_CEven8_no6_DA_R_4 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [trackc_CEven8_no6_DA_R_4] at hr
  exact hno _ _ (hf 0)

theorem trackc_CEven8_no6_DA_sn_stage_3 : SN trackc_CEven8_no6_DA_R_3 := by
  exact relSN_rule_removal trackc_CEven8_no6_DA_step_3_rel (by decide) trackc_CEven8_no6_DA_empty_sn

theorem trackc_CEven8_no6_DA_sn_stage_2 : SN trackc_CEven8_no6_DA_R_2 := by
  exact relSN_rule_removal trackc_CEven8_no6_DA_step_2_rel (by decide) trackc_CEven8_no6_DA_sn_stage_3

theorem trackc_CEven8_no6_DA_sn_stage_1 : SN trackc_CEven8_no6_DA_R_1 := by
  exact relSN_rule_removal trackc_CEven8_no6_DA_step_1_rel (by decide) trackc_CEven8_no6_DA_sn_stage_2

theorem trackc_CEven8_no6_DA_sn : SN trackc_CEven8_no6_DA_rules := by
  exact relSN_rule_removal trackc_CEven8_no6_DA_step_0_rel (by decide) trackc_CEven8_no6_DA_sn_stage_1

private theorem trackc_CEven8_no6_relB_terminates_R3 : TerminatesOn (trackc_CEven8_no6_relB_R_3 ++ trackc_CEven8_no6_relB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_of_sn (sn_mono (by decide) trackc_CEven8_no6_DA_sn)
private theorem trackc_CEven8_no6_relB_terminates_stage_2 : TerminatesOn (trackc_CEven8_no6_relB_T_2 ++ (trackc_CEven8_no6_relB_R_3 ++ trackc_CEven8_no6_relB_weak)) (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step trackc_CEven8_no6_relB_rules trackc_CEven8_no6_relB_weak trackc_CEven8_no6_relB_T_2 (trackc_CEven8_no6_relB_R_3 ++ trackc_CEven8_no6_relB_weak)
    (by decide) (by decide) (by decide) trackc_CEven8_no6_relB_step_2_rel trackc_CEven8_no6_relB_terminates_R3
private theorem trackc_CEven8_no6_relB_terminates_R2 : TerminatesOn (trackc_CEven8_no6_relB_R_2 ++ trackc_CEven8_no6_relB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_mono (by decide) trackc_CEven8_no6_relB_terminates_stage_2
private theorem trackc_CEven8_no6_relB_terminates_stage_1 : TerminatesOn (trackc_CEven8_no6_relB_T_1 ++ (trackc_CEven8_no6_relB_R_2 ++ trackc_CEven8_no6_relB_weak)) (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step trackc_CEven8_no6_relB_rules trackc_CEven8_no6_relB_weak trackc_CEven8_no6_relB_T_1 (trackc_CEven8_no6_relB_R_2 ++ trackc_CEven8_no6_relB_weak)
    (by decide) (by decide) (by decide) trackc_CEven8_no6_relB_step_1_rel trackc_CEven8_no6_relB_terminates_R2
private theorem trackc_CEven8_no6_relB_terminates_R1 : TerminatesOn (trackc_CEven8_no6_relB_R_1 ++ trackc_CEven8_no6_relB_weak) (SingleLeftDelim .lmark) :=
  terminatesOn_mono (by decide) trackc_CEven8_no6_relB_terminates_stage_1
private theorem trackc_CEven8_no6_relB_terminates_stage_0 : TerminatesOn (trackc_CEven8_no6_relB_T_0 ++ (trackc_CEven8_no6_relB_R_1 ++ trackc_CEven8_no6_relB_weak)) (SingleLeftDelim .lmark) :=
  terminatesOn_left_delim_step trackc_CEven8_no6_relB_rules trackc_CEven8_no6_relB_weak trackc_CEven8_no6_relB_T_0 (trackc_CEven8_no6_relB_R_1 ++ trackc_CEven8_no6_relB_weak)
    (by decide) (by decide) (by decide) trackc_CEven8_no6_relB_step_0_rel trackc_CEven8_no6_relB_terminates_R1
theorem trackc_CEven8_no6_relB_full_sn : SN (trackc_CEven8_no6_relB_rules ++ trackc_CEven8_no6_relB_weak) :=
  sn_of_left_delim_check (delim := Sym.lmark) trackc_CEven8_no6_relB_rules trackc_CEven8_no6_relB_weak (by decide)
    (terminatesOn_mono (by decide) trackc_CEven8_no6_relB_terminates_stage_0) trackc_CEven8_no6_DA_sn
theorem sn_CEven8_no6 : SN CEven8_no6_rules :=
  sn_mono (by decide) trackc_CEven8_no6_relB_full_sn

def TOdd8_no3_rules : SRS Sym := TOdd8_rules.filter (fun r => !decide (r = { lhs := [.f, .t, .t, .rmark], rhs := [.d1, .f, .t, .rmark] }))

def trackc_TOdd8_no3_relDX_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d0, Sym.t, Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.t, Sym.t, Sym.rmark] }
  ]

def trackc_TOdd8_no3_relDX_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

private theorem trackc_TOdd8_no3_relDX_rel_step {Sym : Type} {T S R W : SRS Sym}
    (hT : RelSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S)
    (hSW : RelSN S W) : RelSN R W := by
  intro f hstep hinfR
  have hsplitR : ∀ {a b}, Step R a b → Step T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with
    | mk p q r hr =>
      rcases hcov r hr with hrT | hrS
      · exact Or.inl (Step.mk p q r hrT)
      · exact Or.inr (Step.mk p q r (List.mem_append_left W hrS))
  have hsplit : ∀ i, Step T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := by
    intro i
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ Step T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfinT : ∃ k, ∀ i, k ≤ i → ¬ Step T (f i) (f (i + 1)) :=
      Classical.byContradiction fun hnone =>
        hinfT fun k => Classical.byContradiction fun hno => hnone ⟨k, fun i hki hTi => hno ⟨i, hki, hTi⟩⟩
    obtain ⟨k, hk⟩ := hfinT
    have hnotT_to_S : ∀ {a b}, Step R a b → ¬ Step T a b → Step S a b := by
      intro a b hab hnt
      cases hab with
      | mk p q r hr =>
        rcases hcov r hr with hrT | hrS
        · exact False.elim (hnt (Step.mk p q r hrT))
        · exact Step.mk p q r hrS
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · have hnotT := hk (k + j) (Nat.le_add_right k j)
      rcases hsplit (k + j) with hTi | hSWi
      · exact False.elim (hnotT hTi)
      · simpa [Nat.add_assoc] using step_append_iff.mp hSWi
    · obtain ⟨i, hki, hRi⟩ := hinfR (k + m)
      have hnotT := hk i (Nat.le_trans (Nat.le_add_right k m) hki)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩
      simpa [hd, Nat.add_assoc] using hnotT_to_S hRi hnotT

def trackc_TOdd8_no3_relDX_cert_0 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[(some 1), (some 1), (some 2)], [(some 1), (some 1), (some 1)], [none, none, (some 0)]], [(some 2), (some 1), (some 1)])
      | Sym.t => ([[none, none, none], [(some 1), (some 1), (some 1)], [(some 0), none, none]], [(some 2), (some 1), (some 1)])
      | Sym.d0 => ([[(some 1), (some 2), (some 2)], [(some 1), (some 2), (some 2)], [(some 1), (some 1), (some 1)]], [(some 2), (some 2), (some 1)])
      | Sym.d1 => ([[(some 1), (some 2), (some 2)], [(some 1), (some 2), (some 2)], [(some 1), (some 1), (some 1)]], [(some 2), (some 2), (some 1)])
      | Sym.d2 => ([[(some 1), (some 2), (some 2)], [(some 1), (some 2), (some 2)], [(some 1), (some 1), (some 1)]], [(some 2), (some 2), (some 1)])
      | Sym.lmark => ([[(some 1), (some 1), (some 1)], [(some 1), (some 1), (some 1)], [(some 0), (some 0), (some 0)]], [(some 1), (some 1), (some 0)])
      | Sym.rmark => ([[none, none, (some 0)], [none, none, (some 0)], [none, none, (some 0)]], [(some 2), (some 2), (some 2)])

def trackc_TOdd8_no3_relDX_T_0 : SRS Sym := [
    { lhs := [Sym.t, Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.f, Sym.f, Sym.rmark] }
  ]
def trackc_TOdd8_no3_relDX_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d0, Sym.t, Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.t, Sym.t, Sym.rmark] }
  ]

theorem trackc_TOdd8_no3_relDX_step_0_rel : RelTopSN (srsRev trackc_TOdd8_no3_relDX_T_0) (srsRev (trackc_TOdd8_no3_relDX_R_1 ++ trackc_TOdd8_no3_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_TOdd8_no3_relDX_cert_0 allSyms (srsRev trackc_TOdd8_no3_relDX_T_0) (srsRev (trackc_TOdd8_no3_relDX_R_1 ++ trackc_TOdd8_no3_relDX_weak)) allSyms_complete (by decide)

def trackc_TOdd8_no3_relDX_cert_1 : ArcticRuleCert (Sym) where
  dim := 3
  interp :=
    fun
      | Sym.f => ([[(some 1), (some 1), (some 1)], [none, (some 1), none], [none, (some 1), (some 1)]], [(some 1), (some 1), (some 2)])
      | Sym.t => ([[(some 1), (some 1), (some 1)], [none, none, none], [none, (some 1), none]], [(some 1), (some 0), (some 2)])
      | Sym.d0 => ([[(some 2), (some 2), (some 1)], [none, (some 1), none], [(some 2), (some 2), (some 1)]], [(some 2), (some 1), (some 2)])
      | Sym.d1 => ([[(some 2), (some 2), (some 1)], [(some 2), (some 2), (some 1)], [(some 2), (some 2), (some 1)]], [(some 2), (some 2), (some 2)])
      | Sym.d2 => ([[(some 2), (some 2), (some 1)], [(some 2), (some 2), (some 1)], [(some 2), (some 2), (some 1)]], [(some 2), (some 2), (some 2)])
      | Sym.lmark => ([[(some 1), (some 1), (some 1)], [(some 1), (some 1), (some 1)], [(some 1), (some 1), (some 1)]], [(some 1), (some 1), (some 1)])
      | Sym.rmark => ([[none, (some 2), (some 0)], [none, (some 2), (some 0)], [none, (some 2), (some 0)]], [(some 2), (some 2), (some 2)])

def trackc_TOdd8_no3_relDX_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] }
  ]
def trackc_TOdd8_no3_relDX_R_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d0, Sym.t, Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.t, Sym.t, Sym.rmark] }
  ]

theorem trackc_TOdd8_no3_relDX_step_1_rel : RelTopSN (srsRev trackc_TOdd8_no3_relDX_T_1) (srsRev (trackc_TOdd8_no3_relDX_R_2 ++ trackc_TOdd8_no3_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_TOdd8_no3_relDX_cert_1 allSyms (srsRev trackc_TOdd8_no3_relDX_T_1) (srsRev (trackc_TOdd8_no3_relDX_R_2 ++ trackc_TOdd8_no3_relDX_weak)) allSyms_complete (by decide)

def trackc_TOdd8_no3_relDX_cert_2 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 1), (some 1)], [none, none]], [(some 1), (some 0)])
      | Sym.t => ([[(some 1), (some 1)], [none, (some 1)]], [(some 1), (some 1)])
      | Sym.d0 => ([[(some 2), (some 2)], [(some 2), (some 2)]], [(some 2), (some 2)])
      | Sym.d1 => ([[(some 2), (some 2)], [(some 2), (some 2)]], [(some 2), (some 2)])
      | Sym.d2 => ([[(some 2), (some 2)], [none, (some 0)]], [(some 2), (some 0)])
      | Sym.lmark => ([[(some 1), (some 1)], [(some 1), (some 1)]], [(some 1), (some 1)])
      | Sym.rmark => ([[none, (some 0)], [none, (some 0)]], [(some 0), (some 0)])

def trackc_TOdd8_no3_relDX_T_2 : SRS Sym := [
    { lhs := [Sym.f, Sym.f, Sym.t, Sym.rmark], rhs := [Sym.d0, Sym.t, Sym.f, Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.t, Sym.t, Sym.rmark] }
  ]
def trackc_TOdd8_no3_relDX_R_3 : SRS Sym := []

theorem trackc_TOdd8_no3_relDX_step_2_rel : RelTopSN (srsRev trackc_TOdd8_no3_relDX_T_2) (srsRev (trackc_TOdd8_no3_relDX_R_3 ++ trackc_TOdd8_no3_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_TOdd8_no3_relDX_cert_2 allSyms (srsRev trackc_TOdd8_no3_relDX_T_2) (srsRev (trackc_TOdd8_no3_relDX_R_3 ++ trackc_TOdd8_no3_relDX_weak)) allSyms_complete (by decide)

private theorem trackc_TOdd8_no3_relDX_terminates_rev_R3 : TerminatesOn (srsRev (trackc_TOdd8_no3_relDX_R_3 ++ trackc_TOdd8_no3_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_of_sn (sn_rev_iff.mpr (sn_mono (by decide) sn_T_minus_DT))
private theorem trackc_TOdd8_no3_relDX_terminates_rev_stage_2 : TerminatesOn (srsRev trackc_TOdd8_no3_relDX_T_2 ++ srsRev (trackc_TOdd8_no3_relDX_R_3 ++ trackc_TOdd8_no3_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev trackc_TOdd8_no3_relDX_rules) (srsRev trackc_TOdd8_no3_relDX_weak) (srsRev trackc_TOdd8_no3_relDX_T_2) (srsRev (trackc_TOdd8_no3_relDX_R_3 ++ trackc_TOdd8_no3_relDX_weak))
    (by decide) (by decide) (by decide) trackc_TOdd8_no3_relDX_step_2_rel trackc_TOdd8_no3_relDX_terminates_rev_R3
private theorem trackc_TOdd8_no3_relDX_terminates_rev_R2 : TerminatesOn (srsRev (trackc_TOdd8_no3_relDX_R_2 ++ trackc_TOdd8_no3_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_mono (by decide) trackc_TOdd8_no3_relDX_terminates_rev_stage_2
private theorem trackc_TOdd8_no3_relDX_terminates_rev_stage_1 : TerminatesOn (srsRev trackc_TOdd8_no3_relDX_T_1 ++ srsRev (trackc_TOdd8_no3_relDX_R_2 ++ trackc_TOdd8_no3_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev trackc_TOdd8_no3_relDX_rules) (srsRev trackc_TOdd8_no3_relDX_weak) (srsRev trackc_TOdd8_no3_relDX_T_1) (srsRev (trackc_TOdd8_no3_relDX_R_2 ++ trackc_TOdd8_no3_relDX_weak))
    (by decide) (by decide) (by decide) trackc_TOdd8_no3_relDX_step_1_rel trackc_TOdd8_no3_relDX_terminates_rev_R2
private theorem trackc_TOdd8_no3_relDX_terminates_rev_R1 : TerminatesOn (srsRev (trackc_TOdd8_no3_relDX_R_1 ++ trackc_TOdd8_no3_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_mono (by decide) trackc_TOdd8_no3_relDX_terminates_rev_stage_1
private theorem trackc_TOdd8_no3_relDX_terminates_rev_stage_0 : TerminatesOn (srsRev trackc_TOdd8_no3_relDX_T_0 ++ srsRev (trackc_TOdd8_no3_relDX_R_1 ++ trackc_TOdd8_no3_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev trackc_TOdd8_no3_relDX_rules) (srsRev trackc_TOdd8_no3_relDX_weak) (srsRev trackc_TOdd8_no3_relDX_T_0) (srsRev (trackc_TOdd8_no3_relDX_R_1 ++ trackc_TOdd8_no3_relDX_weak))
    (by decide) (by decide) (by decide) trackc_TOdd8_no3_relDX_step_0_rel trackc_TOdd8_no3_relDX_terminates_rev_R1
theorem trackc_TOdd8_no3_relDX_full_sn : SN (trackc_TOdd8_no3_relDX_rules ++ trackc_TOdd8_no3_relDX_weak) :=
  sn_of_right_delim_check (delim := Sym.rmark) trackc_TOdd8_no3_relDX_rules trackc_TOdd8_no3_relDX_weak (by decide)
    (terminatesOn_mono (by decide) trackc_TOdd8_no3_relDX_terminates_rev_stage_0) (sn_mono (by decide) sn_T_minus_DT)
theorem sn_TOdd8_no3 : SN TOdd8_no3_rules :=
  sn_mono (by decide) trackc_TOdd8_no3_relDX_full_sn


def TOdd8_no1_5_rules : SRS Sym :=
  TOdd8_rules.filter (fun r =>
    !decide (r = { lhs := [.f, .f, .t, .rmark], rhs := [.d0, .t, .f, .rmark] }) &&
    !decide (r = { lhs := [.t, .f, .t, .rmark], rhs := [.d2, .f, .f, .rmark] }))


def trackc_TOdd8_no1_5_relDX_rules : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.f, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.t, Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.t, Sym.t, Sym.rmark] }
  ]

def trackc_TOdd8_no1_5_relDX_weak : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

private theorem trackc_TOdd8_no1_5_relDX_rel_step {Sym : Type} {T S R W : SRS Sym}
    (hT : RelSN T (S ++ W))
    (hcov : ∀ r ∈ R, r ∈ T ∨ r ∈ S)
    (hSW : RelSN S W) : RelSN R W := by
  intro f hstep hinfR
  have hsplitR : ∀ {a b}, Step R a b → Step T a b ∨ Step (S ++ W) a b := by
    intro a b hab
    cases hab with
    | mk p q r hr =>
      rcases hcov r hr with hrT | hrS
      · exact Or.inl (Step.mk p q r hrT)
      · exact Or.inr (Step.mk p q r (List.mem_append_left W hrS))
  have hsplit : ∀ i, Step T (f i) (f (i + 1)) ∨ Step (S ++ W) (f i) (f (i + 1)) := by
    intro i
    rcases hstep i with hR | hW
    · exact hsplitR hR
    · exact Or.inr (Step.mono (fun _ hr => List.mem_append_right S hr) hW)
  classical
  by_cases hinfT : ∀ k, ∃ i, k ≤ i ∧ Step T (f i) (f (i + 1))
  · exact hT f hsplit hinfT
  · have hfinT : ∃ k, ∀ i, k ≤ i → ¬ Step T (f i) (f (i + 1)) :=
      Classical.byContradiction fun hnone =>
        hinfT fun k => Classical.byContradiction fun hno => hnone ⟨k, fun i hki hTi => hno ⟨i, hki, hTi⟩⟩
    obtain ⟨k, hk⟩ := hfinT
    have hnotT_to_S : ∀ {a b}, Step R a b → ¬ Step T a b → Step S a b := by
      intro a b hab hnt
      cases hab with
      | mk p q r hr =>
        rcases hcov r hr with hrT | hrS
        · exact False.elim (hnt (Step.mk p q r hrT))
        · exact Step.mk p q r hrS
    refine hSW (fun j => f (k + j)) (fun j => ?_) (fun m => ?_)
    · have hnotT := hk (k + j) (Nat.le_add_right k j)
      rcases hsplit (k + j) with hTi | hSWi
      · exact False.elim (hnotT hTi)
      · simpa [Nat.add_assoc] using step_append_iff.mp hSWi
    · obtain ⟨i, hki, hRi⟩ := hinfR (k + m)
      have hnotT := hk i (Nat.le_trans (Nat.le_add_right k m) hki)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      refine ⟨m + d, Nat.le_add_right m d, ?_⟩
      simpa [hd, Nat.add_assoc] using hnotT_to_S hRi hnotT

def trackc_TOdd8_no1_5_relDX_cert_0 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 1), (some 1)], [(some 1), (some 1)]], [(some 1), (some 1)])
      | Sym.t => ([[none, none], [(some 1), (some 1)]], [(some 1), (some 1)])
      | Sym.d0 => ([[(some 2), (some 2)], [(some 2), (some 2)]], [(some 2), (some 2)])
      | Sym.d1 => ([[(some 2), (some 2)], [(some 2), (some 2)]], [(some 2), (some 2)])
      | Sym.d2 => ([[(some 2), (some 2)], [(some 2), (some 2)]], [(some 2), (some 2)])
      | Sym.lmark => ([[(some 1), (some 1)], [(some 1), (some 1)]], [(some 1), (some 1)])
      | Sym.rmark => ([[(some 2), none], [(some 2), none]], [(some 2), (some 2)])

def trackc_TOdd8_no1_5_relDX_T_0 : SRS Sym := [
    { lhs := [Sym.f, Sym.rmark], rhs := [Sym.rmark] }
  ]
def trackc_TOdd8_no1_5_relDX_R_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.t, Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.t, Sym.t, Sym.rmark] }
  ]

theorem trackc_TOdd8_no1_5_relDX_step_0_rel : RelTopSN (srsRev trackc_TOdd8_no1_5_relDX_T_0) (srsRev (trackc_TOdd8_no1_5_relDX_R_1 ++ trackc_TOdd8_no1_5_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_TOdd8_no1_5_relDX_cert_0 allSyms (srsRev trackc_TOdd8_no1_5_relDX_T_0) (srsRev (trackc_TOdd8_no1_5_relDX_R_1 ++ trackc_TOdd8_no1_5_relDX_weak)) allSyms_complete (by decide)

def trackc_TOdd8_no1_5_relDX_cert_1 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 1), (some 1)], [none, none]], [(some 1), (some 0)])
      | Sym.t => ([[(some 1), (some 1)], [none, (some 1)]], [(some 1), (some 1)])
      | Sym.d0 => ([[(some 2), (some 2)], [(some 2), (some 2)]], [(some 2), (some 2)])
      | Sym.d1 => ([[(some 2), (some 2)], [(some 2), (some 2)]], [(some 2), (some 2)])
      | Sym.d2 => ([[(some 2), (some 2)], [none, (some 0)]], [(some 2), (some 0)])
      | Sym.lmark => ([[(some 1), (some 1)], [(some 1), (some 1)]], [(some 1), (some 1)])
      | Sym.rmark => ([[none, (some 0)], [none, (some 0)]], [(some 1), (some 1)])

def trackc_TOdd8_no1_5_relDX_T_1 : SRS Sym := [
    { lhs := [Sym.f, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.f, Sym.t, Sym.rmark] },
    { lhs := [Sym.t, Sym.t, Sym.t, Sym.rmark], rhs := [Sym.d2, Sym.t, Sym.t, Sym.rmark] }
  ]
def trackc_TOdd8_no1_5_relDX_R_2 : SRS Sym := []

theorem trackc_TOdd8_no1_5_relDX_step_1_rel : RelTopSN (srsRev trackc_TOdd8_no1_5_relDX_T_1) (srsRev (trackc_TOdd8_no1_5_relDX_R_2 ++ trackc_TOdd8_no1_5_relDX_weak)) := by
  exact arctic_matrix_rel_top_sound trackc_TOdd8_no1_5_relDX_cert_1 allSyms (srsRev trackc_TOdd8_no1_5_relDX_T_1) (srsRev (trackc_TOdd8_no1_5_relDX_R_2 ++ trackc_TOdd8_no1_5_relDX_weak)) allSyms_complete (by decide)

private theorem trackc_TOdd8_no1_5_relDX_terminates_rev_R2 : TerminatesOn (srsRev (trackc_TOdd8_no1_5_relDX_R_2 ++ trackc_TOdd8_no1_5_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_of_sn (sn_rev_iff.mpr (sn_mono (by decide) sn_T_minus_DT))
private theorem trackc_TOdd8_no1_5_relDX_terminates_rev_stage_1 : TerminatesOn (srsRev trackc_TOdd8_no1_5_relDX_T_1 ++ srsRev (trackc_TOdd8_no1_5_relDX_R_2 ++ trackc_TOdd8_no1_5_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev trackc_TOdd8_no1_5_relDX_rules) (srsRev trackc_TOdd8_no1_5_relDX_weak) (srsRev trackc_TOdd8_no1_5_relDX_T_1) (srsRev (trackc_TOdd8_no1_5_relDX_R_2 ++ trackc_TOdd8_no1_5_relDX_weak))
    (by decide) (by decide) (by decide) trackc_TOdd8_no1_5_relDX_step_1_rel trackc_TOdd8_no1_5_relDX_terminates_rev_R2
private theorem trackc_TOdd8_no1_5_relDX_terminates_rev_R1 : TerminatesOn (srsRev (trackc_TOdd8_no1_5_relDX_R_1 ++ trackc_TOdd8_no1_5_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_mono (by decide) trackc_TOdd8_no1_5_relDX_terminates_rev_stage_1
private theorem trackc_TOdd8_no1_5_relDX_terminates_rev_stage_0 : TerminatesOn (srsRev trackc_TOdd8_no1_5_relDX_T_0 ++ srsRev (trackc_TOdd8_no1_5_relDX_R_1 ++ trackc_TOdd8_no1_5_relDX_weak)) (SingleLeftDelim .rmark) :=
  terminatesOn_left_delim_step (srsRev trackc_TOdd8_no1_5_relDX_rules) (srsRev trackc_TOdd8_no1_5_relDX_weak) (srsRev trackc_TOdd8_no1_5_relDX_T_0) (srsRev (trackc_TOdd8_no1_5_relDX_R_1 ++ trackc_TOdd8_no1_5_relDX_weak))
    (by decide) (by decide) (by decide) trackc_TOdd8_no1_5_relDX_step_0_rel trackc_TOdd8_no1_5_relDX_terminates_rev_R1
theorem trackc_TOdd8_no1_5_relDX_full_sn : SN (trackc_TOdd8_no1_5_relDX_rules ++ trackc_TOdd8_no1_5_relDX_weak) :=
  sn_of_right_delim_check (delim := Sym.rmark) trackc_TOdd8_no1_5_relDX_rules trackc_TOdd8_no1_5_relDX_weak (by decide)
    (terminatesOn_mono (by decide) trackc_TOdd8_no1_5_relDX_terminates_rev_stage_0) (sn_mono (by decide) sn_T_minus_DT)
theorem sn_TOdd8_no1_5 : SN TOdd8_no1_5_rules :=
  sn_mono (by decide) trackc_TOdd8_no1_5_relDX_full_sn

/-! ## 2. Track D1 End-to-End Certificates (Mod-`M` Semantic Labelling + Control) -/

def finListAux (M : Nat) : (k : Nat) → k ≤ M → List (Fin M)
  | 0, _ => []
  | k + 1, hk => finListAux M k (Nat.le_trans (Nat.le_succ k) hk) ++ [⟨k, hk⟩]

def finList (M : Nat) : List (Fin M) :=
  finListAux M M (Nat.le_refl M)

private theorem mem_finListAux (M : Nat) (k : Nat) (hk : k ≤ M) (q : Fin M)
    (hq : q.val < k) : q ∈ finListAux M k hk := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [finListAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hlt : q.val < k
    · exact Or.inl (ih (Nat.le_trans (Nat.le_succ k) hk) hlt)
    · have heq : q.val = k := by omega
      exact Or.inr (Fin.ext heq)

theorem mem_finList (M : Nat) (q : Fin M) : q ∈ finList M :=
  mem_finListAux M M (Nat.le_refl M) q q.isLt

theorem finList_ne_nil {M : Nat} (hM : 0 < M) : finList M ≠ [] := by
  intro h
  have hmem : (⟨0, hM⟩ : Fin M) ∈ finList M := mem_finList M ⟨0, hM⟩
  rw [h] at hmem
  cases hmem

/-- Exact mod-`M` semantic model action for Collatz SRS `T_rules` (and `TMinus_SRS`). -/
def collatzModAct (M : Nat) (hM : 0 < M) : Sym → Fin M → Fin M
  | .lmark, _ => ⟨1 % M, Nat.mod_lt _ hM⟩
  | .rmark, _ => ⟨0, hM⟩
  | .f, q => ⟨(2 * q.val) % M, Nat.mod_lt _ hM⟩
  | .t, q => ⟨(2 * q.val + 1) % M, Nat.mod_lt _ hM⟩
  | .d0, q => ⟨(3 * q.val) % M, Nat.mod_lt _ hM⟩
  | .d1, q => ⟨(3 * q.val + 1) % M, Nat.mod_lt _ hM⟩
  | .d2, q => ⟨(3 * q.val + 2) % M, Nat.mod_lt _ hM⟩

def allLabelSyms (M : Nat) : List (Sym × Fin M) :=
  allSyms.flatMap (fun σ => (finList M).map (fun q => (σ, q)))

theorem allLabelSyms_complete (M : Nat) : ∀ x : Sym × Fin M, x ∈ allLabelSyms M := by
  intro ⟨σ, q⟩
  simp only [allLabelSyms, List.mem_flatMap, List.mem_map]
  exact ⟨σ, allSyms_complete σ, q, mem_finList M q, rfl⟩

private theorem d1_mod_linear (a b c M : Nat) : (a * (b % M) + c) % M = (a * b + c) % M := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

private theorem d1_mod_mul (a b M : Nat) : (a * (b % M)) % M = (a * b) % M := by
  simpa using d1_mod_linear a b 0 M

theorem collatzModModel_sound_T (M : Nat) (hM : 0 < M) :
    checkSemanticModel (collatzModAct M hM) (finList M) T_rules = true := by
  unfold checkSemanticModel
  rw [List.all_eq_true]
  intro r hr
  rw [List.all_eq_true]
  intro q _
  rw [decide_eq_true_eq]
  simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl))
  all_goals
    simp only [evalState, List.foldl_cons, List.foldl_nil, collatzModAct]
    try apply Fin.ext
    try simp only [d1_mod_linear, d1_mod_mul]
    try (congr 1; omega)

theorem collatzModModel_sound_TMinus (M : Nat) (hM : 0 < M) :
    checkSemanticModel (collatzModAct M hM) (finList M) TMinus_SRS = true := by
  unfold checkSemanticModel
  rw [List.all_eq_true]
  intro r hr
  rw [List.all_eq_true]
  intro q _
  rw [decide_eq_true_eq]
  simp only [TMinus_SRS, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl))
  all_goals
    simp only [evalState, List.foldl_cons, List.foldl_nil, collatzModAct]
    try apply Fin.ext
    try simp only [d1_mod_linear, d1_mod_mul]
    try (congr 1; omega)

/-- 1D weight certificate on `(Sym × Fin M)` assigning weight `1` to `(.rmark, q)` when `hit q = true`. -/
def rmarkWeightCert (M : Nat) (hit : Fin M → Bool) : NatRuleCert (Sym × Fin M) where
  dim := 1
  interp := fun
    | (.rmark, q) => ([[1]], [if hit q then 1 else 0])
    | (_, _) => ([[1]], [0])

def labelledT (M : Nat) (hM : 0 < M) : SRS (Sym × Fin M) :=
  labelSRS (collatzModAct M hM) (finList M) T_rules

def labelledComplement {α : Type} [DecidableEq α] (R Q : SRS α) : SRS α :=
  R.filter (fun r => !decide (r ∈ Q))

/-! ### D1 Unlabelled Relative Termination Theorems -/

theorem d1_X_relSN_A_over_B : RelSN A_rules B_rules :=
  relSN_of_sn sn_T_minus_DT

theorem d1_T_minus_tgt_relSN_fgt :
    RelSN [{ lhs := [.f, .rmark], rhs := [.rmark] }] X_rules :=
  relSN_of_sn (sn_mono (by decide) sn_T_without_1)

/-! ### D1 Mod-3 (`T_mod3_strict_4`) + `T_rules` Exit Finiteness + `TMinus_mod3` Control -/

def Q_T_mod3_4 : SRS (Sym × Fin 3) :=
  [{ lhs := [(.t, 1), (.rmark, 0)], rhs := [(.d2, 1), (.rmark, 2)] }]

theorem t_mod3_strict_4_relSN :
    RelSN Q_T_mod3_4 (labelledComplement (labelledT 3 (by decide)) Q_T_mod3_4) :=
  natural_matrix_rel_sound (rmarkWeightCert 3 (fun q => q == 0)) (allLabelSyms 3)
    Q_T_mod3_4 (labelledComplement (labelledT 3 (by decide)) Q_T_mod3_4)
    (allLabelSyms_complete 3) (by decide)

theorem tminus_mod3_semantic_ok :
    checkSemanticModel (collatzModAct 3 (by decide)) (finList 3) TMinus_SRS = true :=
  collatzModModel_sound_TMinus 3 (by decide)

def Q_TMinus_mod3_4 : SRS (Sym × Fin 3) :=
  [{ lhs := [(.t, 1), (.rmark, 0)], rhs := [(.d1, 1), (.rmark, 1)] }]

theorem tminus_mod3_strict_4_relSN :
    RelSN Q_TMinus_mod3_4
      (labelledComplement (labelSRS (collatzModAct 3 (by decide)) (finList 3) TMinus_SRS) Q_TMinus_mod3_4) :=
  natural_matrix_rel_sound (rmarkWeightCert 3 (fun q => q == 0)) (allLabelSyms 3)
    Q_TMinus_mod3_4
    (labelledComplement (labelSRS (collatzModAct 3 (by decide)) (finList 3) TMinus_SRS) Q_TMinus_mod3_4)
    (allLabelSyms_complete 3) (by decide)

private theorem d1_labelStr_append {Sym Lab : Type} (act : Sym → Lab → Lab)
    (q : Lab) (p t : List Sym) :
    labelStr act q (p ++ t) = labelStr act q p ++ labelStr act (evalState act p q) t := by
  induction p generalizing q with
  | nil => rfl
  | cons σ rest ih => simp [labelStr, evalState, ih (act σ q)]

private theorem d1_evalState_collatzModAct (M : Nat) (hM : 0 < M)
    (p : List Sym) (q : Fin M) (hl : .lmark ∈ p) (hrm : .rmark ∉ p) :
    evalState (collatzModAct M hM) p q = ⟨evalFrom p 1 % M, Nat.mod_lt _ hM⟩ := by
  induction p generalizing q with
  | nil => cases hl
  | cons σ rest ih =>
    have hrm_rest : .rmark ∉ rest := fun h => hrm (List.mem_cons_of_mem σ h)
    simp only [List.mem_cons] at hl
    by_cases hmem : .lmark ∈ rest
    · have hih := ih (collatzModAct M hM σ q) hmem hrm_rest
      have h_eq : evalFrom (σ :: rest) 1 % M = evalFrom rest 1 % M := by
        clear hih
        have hstep_l : ∀ (u : List Sym) (a b : Nat), .lmark ∈ u → evalFrom u a = evalFrom u b := by
          intro u a b hu
          induction u generalizing a b with
          | nil => cases hu
          | cons x xs ihu =>
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hxs
            · rfl
            · exact ihu (evalSym x a) (evalSym x b) hxs
        simp only [evalFrom_cons]
        rw [hstep_l rest (evalSym σ 1) 1 hmem]
      simpa [evalState, List.foldl_cons, h_eq] using hih
    · have hσ : σ = .lmark := (hl.resolve_right hmem).symm
      subst hσ
      clear ih
      have hrest : ∀ (u : List Sym) (x : Nat), .rmark ∉ u →
          evalState (collatzModAct M hM) u ⟨x % M, Nat.mod_lt _ hM⟩ =
            ⟨evalFrom u x % M, Nat.mod_lt _ hM⟩ := by
        intro u
        induction u with
        | nil => intro x _; rfl
        | cons a as iha =>
          intro x hu_rm
          have has_rm : .rmark ∉ as := fun h => hu_rm (List.mem_cons_of_mem a h)
          simp only [evalState, List.foldl_cons, evalFrom_cons]
          have hact : collatzModAct M hM a ⟨x % M, Nat.mod_lt _ hM⟩ =
              ⟨evalSym a x % M, Nat.mod_lt _ hM⟩ := by
            cases a with
            | f => simp [collatzModAct, evalSym, d1_mod_mul]
            | t => simp [collatzModAct, evalSym, d1_mod_linear]
            | d0 => simp [collatzModAct, evalSym, d1_mod_mul]
            | d1 => simp [collatzModAct, evalSym, d1_mod_linear]
            | d2 => simp [collatzModAct, evalSym, d1_mod_linear]
            | lmark => simp [collatzModAct, evalSym]
            | rmark => exact False.elim (hu_rm (by simp))
          rw [hact]
          exact iha (evalSym a x) has_rm
      simpa [evalState, List.foldl_cons, collatzModAct, evalFrom_cons, evalSym] using
        hrest rest 1 hrm_rest

private theorem d1_step_split_relSN {M : Nat} (hM : 0 < M) (Q : SRS (Sym × Fin M))
    (hrel : RelSN Q (labelledComplement (labelledT M hM) Q))
    (f : Nat → List Sym) (hf : ∀ i, Step T_rules (f i) (f (i + 1))) (q0 : Fin M) :
    ∃ K : Nat, ∀ i, K ≤ i →
      ¬ Step Q (labelStr (collatzModAct M hM) q0 (f i))
               (labelStr (collatzModAct M hM) q0 (f (i + 1))) := by
  apply Classical.byContradiction
  intro hnot
  have hinf : ∀ k, ∃ i, k ≤ i ∧
      Step Q (labelStr (collatzModAct M hM) q0 (f i))
             (labelStr (collatzModAct M hM) q0 (f (i + 1))) := by
    intro k
    apply Classical.byContradiction
    intro hno
    exact hnot ⟨k, fun i hki hQ => hno ⟨i, hki, hQ⟩⟩
  have hchk := collatzModModel_sound_T M hM
  unfold checkSemanticModel at hchk
  simp only [List.all_eq_true, decide_eq_true_eq] at hchk
  have hstep_lab : ∀ i,
      Step Q (labelStr (collatzModAct M hM) q0 (f i))
             (labelStr (collatzModAct M hM) q0 (f (i + 1))) ∨
      Step (labelledComplement (labelledT M hM) Q)
             (labelStr (collatzModAct M hM) q0 (f i))
             (labelStr (collatzModAct M hM) q0 (f (i + 1))) := by
    intro i
    obtain ⟨p, q, r, hr, hfi, hfi1⟩ := step_iff.mp (hf i)
    let q1 := evalState (collatzModAct M hM) p q0
    have hq_eq : evalState (collatzModAct M hM) r.lhs q1 =
        evalState (collatzModAct M hM) r.rhs q1 := hchk r hr q1 (mem_finList M q1)
    let r_lab : Rule (Sym × Fin M) :=
      { lhs := labelStr (collatzModAct M hM) q1 r.lhs
        rhs := labelStr (collatzModAct M hM) q1 r.rhs }
    have hmem_T : r_lab ∈ labelledT M hM := by
      simp only [labelledT, labelSRS, List.mem_flatMap, List.mem_map]
      exact ⟨r, hr, q1, mem_finList M q1, rfl⟩
    have hstep_r : Step [r_lab]
        (labelStr (collatzModAct M hM) q0 (f i))
        (labelStr (collatzModAct M hM) q0 (f (i + 1))) := by
      rw [hfi, hfi1, List.append_assoc, d1_labelStr_append, d1_labelStr_append,
        List.append_assoc, d1_labelStr_append, d1_labelStr_append,
        ← List.append_assoc, ← List.append_assoc, hq_eq]
      exact Step.mk (labelStr (collatzModAct M hM) q0 p)
        (labelStr (collatzModAct M hM) (evalState (collatzModAct M hM) r.rhs q1) q)
        r_lab (by simp)
    by_cases hrQ : r_lab ∈ Q
    · exact Or.inl (hstep_r.mono (fun _ hx => by simp at hx; subst hx; exact hrQ))
    · exact Or.inr (hstep_r.mono (fun _ hx => by
        simp at hx; subst hx
        exact List.mem_filter.mpr ⟨hmem_T, by simp [hrQ]⟩))
  exact hrel (fun i => labelStr (collatzModAct M hM) q0 (f i)) hstep_lab hinf

private theorem d1_dt_decomp {s t : List Sym} (hc : Canonical s) (hdt : Step DT_rules s t) :
    ∃ p : List Sym, .lmark ∈ p ∧ .rmark ∉ p ∧
      ((s = p ++ [.f, .rmark] ∧ t = p ++ [.rmark] ∧ Val s = 2 * evalFrom p 1) ∨
       (s = p ++ [.t, .rmark] ∧ t = p ++ [.d2, .rmark] ∧ Val s = 2 * evalFrom p 1 + 1)) := by
  rcases hc with ⟨mid, hmid, hs_can⟩
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp hdt
  have h_eq : Sym.lmark :: mid ++ [Sym.rmark] = p ++ r.lhs ++ q := hs_can.symm.trans hs_eq
  have hrm_notin : Sym.rmark ∉ Sym.lmark :: mid := by
    intro hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with hlm | hm
    · cases hlm
    · exact (hmid .rmark hm).2 rfl
  have hq_nil : q = [] := by
    cases hq : q with
    | nil => rfl
    | cons a q' =>
      exfalso
      subst hq
      have heq_rev := congrArg List.reverse h_eq
      have hrm_lhs : Sym.rmark ∈ r.lhs := by
        simp only [DT_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp
      have h1 : (a :: q').reverse ≠ [] := by simp
      obtain ⟨c, cr, hcr⟩ : ∃ c cr, (a :: q').reverse = c :: cr := by
        cases hrev : (a :: q').reverse with
        | nil => exact False.elim (h1 hrev)
        | cons c cr => exact ⟨c, cr, rfl⟩
      have hmem_mid : Sym.rmark ∈ (p ++ r.lhs ++ (a :: q')).reverse.tail := by
        rw [List.reverse_append, List.reverse_append, hcr]
        simp [List.mem_reverse, hrm_lhs]
      rw [← heq_rev] at hmem_mid
      simp only [List.append_assoc, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.tail_cons, List.mem_append,
        List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hmem_mid
      rcases hmem_mid with h | h
      · exact hrm_notin (List.mem_cons_of_mem _ h)
      · cases h
  subst hq_nil
  have hlmark_p : .lmark ∈ p := by
    cases p with
    | nil =>
      exfalso
      simp only [List.nil_append, List.append_nil] at h_eq
      simp only [DT_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp at h_eq
    | cons x _ =>
      simp only [List.cons_append] at h_eq
      injection h_eq with hx _
      rw [← hx]
      simp
  have hrm_p : .rmark ∉ p := by
    intro hmem
    have hfront : Sym.lmark :: mid = p ++ r.lhs.dropLast := by
      simp only [DT_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have h1 : (Sym.lmark :: mid) ++ [Sym.rmark] = (p ++ [.f]) ++ [.rmark] := by
          simpa [List.append_assoc] using h_eq
        have hrev := congrArg List.reverse h1
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append] at hrev
        injection hrev with _ htl
        have h2 := congrArg List.reverse htl
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.reverse_reverse, List.singleton_append] at h2
        simpa [List.append_assoc] using h2
      · have h1 : (Sym.lmark :: mid) ++ [Sym.rmark] = (p ++ [.t]) ++ [.rmark] := by
          simpa [List.append_assoc] using h_eq
        have hrev := congrArg List.reverse h1
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append] at hrev
        injection hrev with _ htl
        have h2 := congrArg List.reverse htl
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.reverse_reverse, List.singleton_append] at h2
        simpa [List.append_assoc] using h2
    apply hrm_notin
    rw [hfront]
    exact List.mem_append_left _ hmem
  refine ⟨p, hlmark_p, hrm_p, ?_⟩
  simp only [DT_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · left
    refine ⟨by simpa using hs_eq, by simpa using ht_eq, ?_⟩
    rw [hs_eq]
    simp [Val, evalFrom_append, evalFrom, evalSym]
  · right
    refine ⟨by simpa using hs_eq, by simpa using ht_eq, ?_⟩
    rw [hs_eq]
    simp [Val, evalFrom_append, evalFrom, evalSym]

theorem t_mod3_exit_finitely_often (f : Nat → List Sym)
    (hc0 : Canonical (f 0)) (hf : ∀ i, Step T_rules (f i) (f (i + 1))) :
    ∃ K : Nat, ∀ i, K ≤ i → ¬ (Step DT_rules (f i) (f (i + 1)) ∧ Val (f i) % 6 = 3) := by
  have hci_all : ∀ j, Canonical (f j) := by
    intro j
    induction j with
    | zero => exact hc0
    | succ j ih => exact canonical_step_T ih (hf j)
  obtain ⟨K, hK⟩ := d1_step_split_relSN (by decide) Q_T_mod3_4 t_mod3_strict_4_relSN f hf 0
  refine ⟨K, fun i hki ⟨hdt, hmod⟩ => ?_⟩
  obtain ⟨p, hlp, hrmp, ⟨hs, _, hval⟩ | ⟨hs, ht, hval⟩⟩ := d1_dt_decomp (hci_all i) hdt
  · omega
  · have hp_mod : evalFrom p 1 % 3 = 1 := by omega
    have hq1 : evalState (collatzModAct 3 (by decide)) p 0 = (1 : Fin 3) := by
      rw [d1_evalState_collatzModAct 3 (by decide) p 0 hlp hrmp]
      apply Fin.ext
      exact hp_mod
    apply hK i hki
    rw [hs, ht, d1_labelStr_append, d1_labelStr_append, hq1]
    simpa [labelStr, collatzModAct] using
      @Step.mk _ Q_T_mod3_4 (labelStr (collatzModAct 3 (by decide)) 0 p) []
        { lhs := [(.t, 1), (.rmark, 0)], rhs := [(.d2, 1), (.rmark, 2)] } (by decide)

/-! ### D1 Mod-6, Mod-9, Mod-12 Certificates -/

def Q_T_mod6_3 : SRS (Sym × Fin 6) :=
  [{ lhs := [(.f, 3), (.rmark, 0)], rhs := [(.rmark, 3)] }]

def Q_T_mod6_7 : SRS (Sym × Fin 6) :=
  [{ lhs := [(.t, 1), (.rmark, 3)], rhs := [(.d2, 1), (.rmark, 5)] }]

def Q_T_mod6_10 : SRS (Sym × Fin 6) :=
  [{ lhs := [(.t, 4), (.rmark, 3)], rhs := [(.d2, 4), (.rmark, 2)] }]

def Q_T_mod6_exit : SRS (Sym × Fin 6) :=
  Q_T_mod6_3 ++ Q_T_mod6_7 ++ Q_T_mod6_10

theorem t_mod6_strict_3_relSN :
    RelSN Q_T_mod6_3 (labelledComplement (labelledT 6 (by decide)) Q_T_mod6_3) :=
  natural_matrix_rel_sound (rmarkWeightCert 6 (fun q => q == 0)) (allLabelSyms 6)
    Q_T_mod6_3 (labelledComplement (labelledT 6 (by decide)) Q_T_mod6_3)
    (allLabelSyms_complete 6) (by decide)

theorem t_mod6_strict_7_relSN :
    RelSN Q_T_mod6_7 (labelledComplement (labelledT 6 (by decide)) Q_T_mod6_7) :=
  natural_matrix_rel_sound (rmarkWeightCert 6 (fun q => q == 0 || q == 3)) (allLabelSyms 6)
    Q_T_mod6_7 (labelledComplement (labelledT 6 (by decide)) Q_T_mod6_7)
    (allLabelSyms_complete 6) (by decide)

theorem t_mod6_strict_10_relSN :
    RelSN Q_T_mod6_10 (labelledComplement (labelledT 6 (by decide)) Q_T_mod6_10) :=
  natural_matrix_rel_sound (rmarkWeightCert 6 (fun q => q == 0 || q == 3)) (allLabelSyms 6)
    Q_T_mod6_10 (labelledComplement (labelledT 6 (by decide)) Q_T_mod6_10)
    (allLabelSyms_complete 6) (by decide)

private theorem t_mod6_exit_stage_1 :
    RelSN (Q_T_mod6_7 ++ Q_T_mod6_10)
      (labelledComplement (labelledT 6 (by decide)) Q_T_mod6_exit) :=
  natural_matrix_rel_sound (rmarkWeightCert 6 (fun q => q == 3)) (allLabelSyms 6)
    (Q_T_mod6_7 ++ Q_T_mod6_10)
    (labelledComplement (labelledT 6 (by decide)) Q_T_mod6_exit)
    (allLabelSyms_complete 6) (by decide)

private theorem t_mod6_exit_stage_0 :
    RelSN Q_T_mod6_3
      ((Q_T_mod6_7 ++ Q_T_mod6_10) ++
        labelledComplement (labelledT 6 (by decide)) Q_T_mod6_exit) :=
  natural_matrix_rel_sound (rmarkWeightCert 6 (fun q => q == 0)) (allLabelSyms 6)
    Q_T_mod6_3
    ((Q_T_mod6_7 ++ Q_T_mod6_10) ++
      labelledComplement (labelledT 6 (by decide)) Q_T_mod6_exit)
    (allLabelSyms_complete 6) (by decide)

theorem t_mod6_combined_exit_relSN :
    RelSN Q_T_mod6_exit (labelledComplement (labelledT 6 (by decide)) Q_T_mod6_exit) :=
  relSN_step_removal t_mod6_exit_stage_0 (by decide) t_mod6_exit_stage_1

theorem t_mod6_combined_exit_finitely_often (f : Nat → List Sym)
    (hc0 : Canonical (f 0)) (hf : ∀ i, Step T_rules (f i) (f (i + 1))) :
    ∃ K : Nat, ∀ i, K ≤ i →
      ¬ (Step DT_rules (f i) (f (i + 1)) ∧
          (Val (f i) % 12 = 3 ∨ Val (f i) % 12 = 6 ∨ Val (f i) % 12 = 9)) := by
  have hci_all : ∀ j, Canonical (f j) := by
    intro j
    induction j with
    | zero => exact hc0
    | succ j ih => exact canonical_step_T ih (hf j)
  obtain ⟨K, hK⟩ := d1_step_split_relSN (by decide) Q_T_mod6_exit t_mod6_combined_exit_relSN f hf 0
  refine ⟨K, fun i hki ⟨hdt, hmod⟩ => ?_⟩
  obtain ⟨p, hlp, hrmp, ⟨hs, ht, hval⟩ | ⟨hs, ht, hval⟩⟩ := d1_dt_decomp (hci_all i) hdt
  · have hp_mod : evalFrom p 1 % 6 = 3 := by omega
    have hq1 : evalState (collatzModAct 6 (by decide)) p 0 = (3 : Fin 6) := by
      rw [d1_evalState_collatzModAct 6 (by decide) p 0 hlp hrmp]; apply Fin.ext; exact hp_mod
    apply hK i hki
    rw [hs, ht, d1_labelStr_append, d1_labelStr_append, hq1]
    simpa [labelStr, collatzModAct] using
      @Step.mk _ Q_T_mod6_exit (labelStr (collatzModAct 6 (by decide)) 0 p) []
        { lhs := [(.f, 3), (.rmark, 0)], rhs := [(.rmark, 3)] } (by decide)
  · rcases hmod with h3 | h6 | h9
    · have hp_mod : evalFrom p 1 % 6 = 1 := by omega
      have hq1 : evalState (collatzModAct 6 (by decide)) p 0 = (1 : Fin 6) := by
        rw [d1_evalState_collatzModAct 6 (by decide) p 0 hlp hrmp]; apply Fin.ext; exact hp_mod
      apply hK i hki
      rw [hs, ht, d1_labelStr_append, d1_labelStr_append, hq1]
      simpa [labelStr, collatzModAct] using
        @Step.mk _ Q_T_mod6_exit (labelStr (collatzModAct 6 (by decide)) 0 p) []
          { lhs := [(.t, 1), (.rmark, 3)], rhs := [(.d2, 1), (.rmark, 5)] } (by decide)
    · omega
    · have hp_mod : evalFrom p 1 % 6 = 4 := by omega
      have hq1 : evalState (collatzModAct 6 (by decide)) p 0 = (4 : Fin 6) := by
        rw [d1_evalState_collatzModAct 6 (by decide) p 0 hlp hrmp]; apply Fin.ext; exact hp_mod
      apply hK i hki
      rw [hs, ht, d1_labelStr_append, d1_labelStr_append, hq1]
      simpa [labelStr, collatzModAct] using
        @Step.mk _ Q_T_mod6_exit (labelStr (collatzModAct 6 (by decide)) 0 p) []
          { lhs := [(.t, 4), (.rmark, 3)], rhs := [(.d2, 4), (.rmark, 2)] } (by decide)

/-! ### D1 Mod-9 Certificates -/

def Q_T_mod9_10 : SRS (Sym × Fin 9) :=
  [{ lhs := [(.t, 1), (.rmark, 3)], rhs := [(.d2, 1), (.rmark, 5)] }]

def Q_T_mod9_13 : SRS (Sym × Fin 9) :=
  [{ lhs := [(.t, 4), (.rmark, 0)], rhs := [(.d2, 4), (.rmark, 5)] }]

def Q_T_mod9_16 : SRS (Sym × Fin 9) :=
  [{ lhs := [(.t, 7), (.rmark, 6)], rhs := [(.d2, 7), (.rmark, 5)] }]

def Q_T_mod9_exit : SRS (Sym × Fin 9) :=
  Q_T_mod9_10 ++ Q_T_mod9_13 ++ Q_T_mod9_16

theorem t_mod9_strict_10_relSN :
    RelSN Q_T_mod9_10 (labelledComplement (labelledT 9 (by decide)) Q_T_mod9_10) :=
  natural_matrix_rel_sound (rmarkWeightCert 9 (fun q => q == 3 || q == 6)) (allLabelSyms 9)
    Q_T_mod9_10 (labelledComplement (labelledT 9 (by decide)) Q_T_mod9_10)
    (allLabelSyms_complete 9) (by decide)

theorem t_mod9_strict_13_relSN :
    RelSN Q_T_mod9_13 (labelledComplement (labelledT 9 (by decide)) Q_T_mod9_13) :=
  natural_matrix_rel_sound (rmarkWeightCert 9 (fun q => q == 0)) (allLabelSyms 9)
    Q_T_mod9_13 (labelledComplement (labelledT 9 (by decide)) Q_T_mod9_13)
    (allLabelSyms_complete 9) (by decide)

theorem t_mod9_strict_16_relSN :
    RelSN Q_T_mod9_16 (labelledComplement (labelledT 9 (by decide)) Q_T_mod9_16) :=
  natural_matrix_rel_sound (rmarkWeightCert 9 (fun q => q == 3 || q == 6)) (allLabelSyms 9)
    Q_T_mod9_16 (labelledComplement (labelledT 9 (by decide)) Q_T_mod9_16)
    (allLabelSyms_complete 9) (by decide)

private theorem t_mod9_exit_stage_1 :
    RelSN Q_T_mod9_13 (labelledComplement (labelledT 9 (by decide)) Q_T_mod9_exit) :=
  natural_matrix_rel_sound (rmarkWeightCert 9 (fun q => q == 0)) (allLabelSyms 9)
    Q_T_mod9_13 (labelledComplement (labelledT 9 (by decide)) Q_T_mod9_exit)
    (allLabelSyms_complete 9) (by decide)

private theorem t_mod9_exit_stage_0 :
    RelSN (Q_T_mod9_10 ++ Q_T_mod9_16)
      (Q_T_mod9_13 ++ labelledComplement (labelledT 9 (by decide)) Q_T_mod9_exit) :=
  natural_matrix_rel_sound (rmarkWeightCert 9 (fun q => q == 3 || q == 6)) (allLabelSyms 9)
    (Q_T_mod9_10 ++ Q_T_mod9_16)
    (Q_T_mod9_13 ++ labelledComplement (labelledT 9 (by decide)) Q_T_mod9_exit)
    (allLabelSyms_complete 9) (by decide)

theorem t_mod9_combined_exit_relSN :
    RelSN Q_T_mod9_exit (labelledComplement (labelledT 9 (by decide)) Q_T_mod9_exit) :=
  relSN_step_removal t_mod9_exit_stage_0 (by decide) t_mod9_exit_stage_1

theorem t_mod9_combined_exit_finitely_often (f : Nat → List Sym)
    (hc0 : Canonical (f 0)) (hf : ∀ i, Step T_rules (f i) (f (i + 1))) :
    ∃ K : Nat, ∀ i, K ≤ i →
      ¬ (Step DT_rules (f i) (f (i + 1)) ∧ Val (f i) % 6 = 3) := by
  have hci_all : ∀ j, Canonical (f j) := by
    intro j
    induction j with
    | zero => exact hc0
    | succ j ih => exact canonical_step_T ih (hf j)
  obtain ⟨K, hK⟩ := d1_step_split_relSN (by decide) Q_T_mod9_exit t_mod9_combined_exit_relSN f hf 0
  refine ⟨K, fun i hki ⟨hdt, hmod⟩ => ?_⟩
  obtain ⟨p, hlp, hrmp, ⟨hs, _, hval⟩ | ⟨hs, ht, hval⟩⟩ := d1_dt_decomp (hci_all i) hdt
  · omega
  · have hm : evalFrom p 1 % 9 = 1 ∨ evalFrom p 1 % 9 = 4 ∨ evalFrom p 1 % 9 = 7 := by omega
    rcases hm with hp1 | hp4 | hp7
    · have hq1 : evalState (collatzModAct 9 (by decide)) p 0 = (1 : Fin 9) := by
        rw [d1_evalState_collatzModAct 9 (by decide) p 0 hlp hrmp]; apply Fin.ext; exact hp1
      apply hK i hki
      rw [hs, ht, d1_labelStr_append, d1_labelStr_append, hq1]
      simpa [labelStr, collatzModAct] using
        @Step.mk _ Q_T_mod9_exit (labelStr (collatzModAct 9 (by decide)) 0 p) []
          { lhs := [(.t, 1), (.rmark, 3)], rhs := [(.d2, 1), (.rmark, 5)] } (by decide)
    · have hq1 : evalState (collatzModAct 9 (by decide)) p 0 = (4 : Fin 9) := by
        rw [d1_evalState_collatzModAct 9 (by decide) p 0 hlp hrmp]; apply Fin.ext; exact hp4
      apply hK i hki
      rw [hs, ht, d1_labelStr_append, d1_labelStr_append, hq1]
      simpa [labelStr, collatzModAct] using
        @Step.mk _ Q_T_mod9_exit (labelStr (collatzModAct 9 (by decide)) 0 p) []
          { lhs := [(.t, 4), (.rmark, 0)], rhs := [(.d2, 4), (.rmark, 5)] } (by decide)
    · have hq1 : evalState (collatzModAct 9 (by decide)) p 0 = (7 : Fin 9) := by
        rw [d1_evalState_collatzModAct 9 (by decide) p 0 hlp hrmp]; apply Fin.ext; exact hp7
      apply hK i hki
      rw [hs, ht, d1_labelStr_append, d1_labelStr_append, hq1]
      simpa [labelStr, collatzModAct] using
        @Step.mk _ Q_T_mod9_exit (labelStr (collatzModAct 9 (by decide)) 0 p) []
          { lhs := [(.t, 7), (.rmark, 6)], rhs := [(.d2, 7), (.rmark, 5)] } (by decide)

/-! ### D1 Mod-12 Certificates -/

def Q_T_mod12_3 : SRS (Sym × Fin 12) :=
  [{ lhs := [(.f, 3), (.rmark, 6)], rhs := [(.rmark, 3)] }]

def Q_T_mod12_6 : SRS (Sym × Fin 12) :=
  [{ lhs := [(.f, 6), (.rmark, 0)], rhs := [(.rmark, 6)] }]

def Q_T_mod12_9 : SRS (Sym × Fin 12) :=
  [{ lhs := [(.f, 9), (.rmark, 6)], rhs := [(.rmark, 9)] }]

def Q_T_mod12_13 : SRS (Sym × Fin 12) :=
  [{ lhs := [(.t, 1), (.rmark, 3)], rhs := [(.d2, 1), (.rmark, 5)] }]

def Q_T_mod12_16 : SRS (Sym × Fin 12) :=
  [{ lhs := [(.t, 4), (.rmark, 9)], rhs := [(.d2, 4), (.rmark, 2)] }]

def Q_T_mod12_19 : SRS (Sym × Fin 12) :=
  [{ lhs := [(.t, 7), (.rmark, 3)], rhs := [(.d2, 7), (.rmark, 11)] }]

def Q_T_mod12_22 : SRS (Sym × Fin 12) :=
  [{ lhs := [(.t, 10), (.rmark, 9)], rhs := [(.d2, 10), (.rmark, 8)] }]

def Q_T_mod12_exit : SRS (Sym × Fin 12) :=
  Q_T_mod12_3 ++ Q_T_mod12_6 ++ Q_T_mod12_9 ++
    Q_T_mod12_13 ++ Q_T_mod12_16 ++ Q_T_mod12_19 ++ Q_T_mod12_22

theorem t_mod12_strict_3_relSN :
    RelSN Q_T_mod12_3 (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_3) :=
  natural_matrix_rel_sound (rmarkWeightCert 12 (fun q => q == 0 || q == 6)) (allLabelSyms 12)
    Q_T_mod12_3 (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_3)
    (allLabelSyms_complete 12) (by decide)

theorem t_mod12_strict_6_relSN :
    RelSN Q_T_mod12_6 (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_6) :=
  natural_matrix_rel_sound (rmarkWeightCert 12 (fun q => q == 0)) (allLabelSyms 12)
    Q_T_mod12_6 (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_6)
    (allLabelSyms_complete 12) (by decide)

theorem t_mod12_strict_9_relSN :
    RelSN Q_T_mod12_9 (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_9) :=
  natural_matrix_rel_sound (rmarkWeightCert 12 (fun q => q == 0 || q == 6)) (allLabelSyms 12)
    Q_T_mod12_9 (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_9)
    (allLabelSyms_complete 12) (by decide)

theorem t_mod12_strict_13_relSN :
    RelSN Q_T_mod12_13 (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_13) :=
  natural_matrix_rel_sound (rmarkWeightCert 12 (fun q => q == 0 || q == 3 || q == 6)) (allLabelSyms 12)
    Q_T_mod12_13 (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_13)
    (allLabelSyms_complete 12) (by decide)

theorem t_mod12_strict_16_relSN :
    RelSN Q_T_mod12_16 (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_16) :=
  natural_matrix_rel_sound (rmarkWeightCert 12 (fun q => q == 0 || q == 6 || q == 9)) (allLabelSyms 12)
    Q_T_mod12_16 (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_16)
    (allLabelSyms_complete 12) (by decide)

theorem t_mod12_strict_19_relSN :
    RelSN Q_T_mod12_19 (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_19) :=
  natural_matrix_rel_sound (rmarkWeightCert 12 (fun q => q == 0 || q == 3 || q == 6)) (allLabelSyms 12)
    Q_T_mod12_19 (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_19)
    (allLabelSyms_complete 12) (by decide)

theorem t_mod12_strict_22_relSN :
    RelSN Q_T_mod12_22 (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_22) :=
  natural_matrix_rel_sound (rmarkWeightCert 12 (fun q => q == 0 || q == 6 || q == 9)) (allLabelSyms 12)
    Q_T_mod12_22 (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_22)
    (allLabelSyms_complete 12) (by decide)

private theorem t_mod12_exit_stage_3 :
    RelSN (Q_T_mod12_16 ++ Q_T_mod12_22)
      (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_exit) :=
  natural_matrix_rel_sound (rmarkWeightCert 12 (fun q => q == 9)) (allLabelSyms 12)
    (Q_T_mod12_16 ++ Q_T_mod12_22)
    (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_exit)
    (allLabelSyms_complete 12) (by decide)

private theorem t_mod12_exit_stage_2 :
    RelSN (Q_T_mod12_13 ++ Q_T_mod12_19)
      ((Q_T_mod12_16 ++ Q_T_mod12_22) ++
        labelledComplement (labelledT 12 (by decide)) Q_T_mod12_exit) :=
  natural_matrix_rel_sound (rmarkWeightCert 12 (fun q => q == 3)) (allLabelSyms 12)
    (Q_T_mod12_13 ++ Q_T_mod12_19)
    ((Q_T_mod12_16 ++ Q_T_mod12_22) ++
      labelledComplement (labelledT 12 (by decide)) Q_T_mod12_exit)
    (allLabelSyms_complete 12) (by decide)

private theorem t_mod12_exit_stage_1 :
    RelSN Q_T_mod12_6
      ((Q_T_mod12_13 ++ Q_T_mod12_19 ++ Q_T_mod12_16 ++ Q_T_mod12_22) ++
        labelledComplement (labelledT 12 (by decide)) Q_T_mod12_exit) :=
  natural_matrix_rel_sound (rmarkWeightCert 12 (fun q => q == 0)) (allLabelSyms 12)
    Q_T_mod12_6
    ((Q_T_mod12_13 ++ Q_T_mod12_19 ++ Q_T_mod12_16 ++ Q_T_mod12_22) ++
      labelledComplement (labelledT 12 (by decide)) Q_T_mod12_exit)
    (allLabelSyms_complete 12) (by decide)

private theorem t_mod12_exit_stage_0 :
    RelSN (Q_T_mod12_3 ++ Q_T_mod12_9)
      ((Q_T_mod12_6 ++ Q_T_mod12_13 ++ Q_T_mod12_19 ++ Q_T_mod12_16 ++ Q_T_mod12_22) ++
        labelledComplement (labelledT 12 (by decide)) Q_T_mod12_exit) :=
  natural_matrix_rel_sound (rmarkWeightCert 12 (fun q => q == 0 || q == 6)) (allLabelSyms 12)
    (Q_T_mod12_3 ++ Q_T_mod12_9)
    ((Q_T_mod12_6 ++ Q_T_mod12_13 ++ Q_T_mod12_19 ++ Q_T_mod12_16 ++ Q_T_mod12_22) ++
      labelledComplement (labelledT 12 (by decide)) Q_T_mod12_exit)
    (allLabelSyms_complete 12) (by decide)

theorem t_mod12_combined_exit_relSN :
    RelSN Q_T_mod12_exit (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_exit) := by
  have h23 : RelSN (Q_T_mod12_13 ++ Q_T_mod12_19 ++ Q_T_mod12_16 ++ Q_T_mod12_22)
      (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_exit) :=
    relSN_step_removal t_mod12_exit_stage_2 (by decide) t_mod12_exit_stage_3
  have h123 : RelSN (Q_T_mod12_6 ++ Q_T_mod12_13 ++ Q_T_mod12_19 ++ Q_T_mod12_16 ++ Q_T_mod12_22)
      (labelledComplement (labelledT 12 (by decide)) Q_T_mod12_exit) :=
    relSN_step_removal t_mod12_exit_stage_1 (by decide) h23
  exact relSN_step_removal t_mod12_exit_stage_0 (by decide) h123

theorem t_mod12_combined_exit_finitely_often (f : Nat → List Sym)
    (hc0 : Canonical (f 0)) (hf : ∀ i, Step T_rules (f i) (f (i + 1))) :
    ∃ K : Nat, ∀ i, K ≤ i →
      ¬ (Step DT_rules (f i) (f (i + 1)) ∧
        (Val (f i) % 6 = 3 ∨ Val (f i) % 24 = 6 ∨ Val (f i) % 24 = 12 ∨ Val (f i) % 24 = 18)) := by
  have hci_all : ∀ j, Canonical (f j) := by
    intro j
    induction j with
    | zero => exact hc0
    | succ j ih => exact canonical_step_T ih (hf j)
  obtain ⟨K, hK⟩ := d1_step_split_relSN (by decide) Q_T_mod12_exit t_mod12_combined_exit_relSN f hf 0
  refine ⟨K, fun i hki ⟨hdt, hmod⟩ => ?_⟩
  obtain ⟨p, hlp, hrmp, ⟨hs, ht, hval⟩ | ⟨hs, ht, hval⟩⟩ := d1_dt_decomp (hci_all i) hdt
  · rcases hmod with h3 | h6 | h12 | h18
    · omega
    · have hp3 : evalFrom p 1 % 12 = 3 := by omega
      have hq1 : evalState (collatzModAct 12 (by decide)) p 0 = (3 : Fin 12) := by
        rw [d1_evalState_collatzModAct 12 (by decide) p 0 hlp hrmp]; apply Fin.ext; exact hp3
      apply hK i hki
      rw [hs, ht, d1_labelStr_append, d1_labelStr_append, hq1]
      simpa [labelStr, collatzModAct] using
        @Step.mk _ Q_T_mod12_exit (labelStr (collatzModAct 12 (by decide)) 0 p) []
          { lhs := [(.f, 3), (.rmark, 6)], rhs := [(.rmark, 3)] } (by decide)
    · have hp6 : evalFrom p 1 % 12 = 6 := by omega
      have hq1 : evalState (collatzModAct 12 (by decide)) p 0 = (6 : Fin 12) := by
        rw [d1_evalState_collatzModAct 12 (by decide) p 0 hlp hrmp]; apply Fin.ext; exact hp6
      apply hK i hki
      rw [hs, ht, d1_labelStr_append, d1_labelStr_append, hq1]
      simpa [labelStr, collatzModAct] using
        @Step.mk _ Q_T_mod12_exit (labelStr (collatzModAct 12 (by decide)) 0 p) []
          { lhs := [(.f, 6), (.rmark, 0)], rhs := [(.rmark, 6)] } (by decide)
    · have hp9 : evalFrom p 1 % 12 = 9 := by omega
      have hq1 : evalState (collatzModAct 12 (by decide)) p 0 = (9 : Fin 12) := by
        rw [d1_evalState_collatzModAct 12 (by decide) p 0 hlp hrmp]; apply Fin.ext; exact hp9
      apply hK i hki
      rw [hs, ht, d1_labelStr_append, d1_labelStr_append, hq1]
      simpa [labelStr, collatzModAct] using
        @Step.mk _ Q_T_mod12_exit (labelStr (collatzModAct 12 (by decide)) 0 p) []
          { lhs := [(.f, 9), (.rmark, 6)], rhs := [(.rmark, 9)] } (by decide)
  · rcases hmod with h3 | h6 | h12 | h18
    · have hm : evalFrom p 1 % 12 = 1 ∨ evalFrom p 1 % 12 = 4 ∨
          evalFrom p 1 % 12 = 7 ∨ evalFrom p 1 % 12 = 10 := by omega
      rcases hm with hp1 | hp4 | hp7 | hp10
      · have hq1 : evalState (collatzModAct 12 (by decide)) p 0 = (1 : Fin 12) := by
          rw [d1_evalState_collatzModAct 12 (by decide) p 0 hlp hrmp]; apply Fin.ext; exact hp1
        apply hK i hki
        rw [hs, ht, d1_labelStr_append, d1_labelStr_append, hq1]
        simpa [labelStr, collatzModAct] using
          @Step.mk _ Q_T_mod12_exit (labelStr (collatzModAct 12 (by decide)) 0 p) []
            { lhs := [(.t, 1), (.rmark, 3)], rhs := [(.d2, 1), (.rmark, 5)] } (by decide)
      · have hq1 : evalState (collatzModAct 12 (by decide)) p 0 = (4 : Fin 12) := by
          rw [d1_evalState_collatzModAct 12 (by decide) p 0 hlp hrmp]; apply Fin.ext; exact hp4
        apply hK i hki
        rw [hs, ht, d1_labelStr_append, d1_labelStr_append, hq1]
        simpa [labelStr, collatzModAct] using
          @Step.mk _ Q_T_mod12_exit (labelStr (collatzModAct 12 (by decide)) 0 p) []
            { lhs := [(.t, 4), (.rmark, 9)], rhs := [(.d2, 4), (.rmark, 2)] } (by decide)
      · have hq1 : evalState (collatzModAct 12 (by decide)) p 0 = (7 : Fin 12) := by
          rw [d1_evalState_collatzModAct 12 (by decide) p 0 hlp hrmp]; apply Fin.ext; exact hp7
        apply hK i hki
        rw [hs, ht, d1_labelStr_append, d1_labelStr_append, hq1]
        simpa [labelStr, collatzModAct] using
          @Step.mk _ Q_T_mod12_exit (labelStr (collatzModAct 12 (by decide)) 0 p) []
            { lhs := [(.t, 7), (.rmark, 3)], rhs := [(.d2, 7), (.rmark, 11)] } (by decide)
      · have hq1 : evalState (collatzModAct 12 (by decide)) p 0 = (10 : Fin 12) := by
          rw [d1_evalState_collatzModAct 12 (by decide) p 0 hlp hrmp]; apply Fin.ext; exact hp10
        apply hK i hki
        rw [hs, ht, d1_labelStr_append, d1_labelStr_append, hq1]
        simpa [labelStr, collatzModAct] using
          @Step.mk _ Q_T_mod12_exit (labelStr (collatzModAct 12 (by decide)) 0 p) []
            { lhs := [(.t, 10), (.rmark, 9)], rhs := [(.d2, 10), (.rmark, 8)] } (by decide)
    · omega
    · omega
    · omega

private theorem d2_exists_snoc {α : Type} : ∀ {l : List α}, l ≠ [] → ∃ p x, l = p ++ [x]
  | [], h => False.elim (h rfl)
  | [x], _ => ⟨[], x, rfl⟩
  | a :: b :: t, _ => by
    obtain ⟨p, x, hp⟩ := d2_exists_snoc (List.cons_ne_nil b t)
    exact ⟨a :: p, x, by simp [hp]⟩

private theorem d2_append_singleton_inj {α : Type} {a b : List α} {x y : α}
    (h : a ++ [x] = b ++ [y]) : a = b ∧ x = y := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append] at hr
  injection hr with hxy hrev
  exact ⟨List.reverse_inj.mp hrev, hxy⟩

private theorem d2_T_even_mod {n : Nat} (h : n % 2 = 0) : T n = n / 2 := by
  have heq : n = 2 * (n / 2) := by omega
  have h2 := T_even (n / 2)
  rwa [← heq] at h2

private theorem d2_T_odd_mod {n : Nat} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  have heq : n = 2 * (n / 2) + 1 := by omega
  have h2 := T_odd (n / 2)
  rw [← heq] at h2
  omega

private theorem d2_iterT_add (a b n : Nat) : iterT (a + b) n = iterT b (iterT a n) := by
  induction b with
  | zero => simp [iterT]
  | succ b ih =>
    rw [← Nat.add_assoc, iterT_succ_right, iterT_succ_right, ih]

/-! ## 3. Track D2 Alternative Encodings (`T_base6` and `T_odd_mod16`) -/

/-! ### D2-1: `T_base6` (Base-6 Digit Encoding + Ternary Carries) -/

inductive Sym6 : Type where
  | d0
  | d1
  | d2
  | d3
  | d4
  | d5
  | m0
  | m1
  | m2
  | lmark
  | rmark
  deriving DecidableEq, Repr

def allSyms6 : List Sym6 :=
  [.d0, .d1, .d2, .d3, .d4, .d5, .m0, .m1, .m2, .lmark, .rmark]

theorem allSyms6_complete : ∀ σ : Sym6, σ ∈ allSyms6 := by
  intro σ
  cases σ <;> simp [allSyms6]

def T_base6_dyn_rules : SRS Sym6 := [
  { lhs := [.d0, .rmark], rhs := [.m0, .rmark] },
  { lhs := [.d2, .rmark], rhs := [.m1, .rmark] },
  { lhs := [.d4, .rmark], rhs := [.m2, .rmark] },
  { lhs := [.d3, .rmark], rhs := [.m1, .m2, .rmark] },
  { lhs := [.d5, .rmark], rhs := [.m2, .m2, .rmark] },
  { lhs := [.d0, .d1, .rmark], rhs := [.m0, .m0, .d2, .rmark] },
  { lhs := [.d1, .d1, .rmark], rhs := [.m0, .m1, .d5, .rmark] },
  { lhs := [.d2, .d1, .rmark], rhs := [.m1, .m0, .d2, .rmark] },
  { lhs := [.d3, .d1, .rmark], rhs := [.m1, .m1, .d5, .rmark] },
  { lhs := [.d4, .d1, .rmark], rhs := [.m2, .m0, .d2, .rmark] },
  { lhs := [.d5, .d1, .rmark], rhs := [.m2, .m1, .d5, .rmark] }
]

def T_base6_swap_rules : SRS Sym6 := [
  { lhs := [.d0, .m0], rhs := [.m0, .d0] },
  { lhs := [.d0, .m1], rhs := [.m0, .d1] },
  { lhs := [.d0, .m2], rhs := [.m0, .d2] },
  { lhs := [.d1, .m0], rhs := [.m0, .d3] },
  { lhs := [.d1, .m1], rhs := [.m0, .d4] },
  { lhs := [.d1, .m2], rhs := [.m0, .d5] },
  { lhs := [.d2, .m0], rhs := [.m1, .d0] },
  { lhs := [.d2, .m1], rhs := [.m1, .d1] },
  { lhs := [.d2, .m2], rhs := [.m1, .d2] },
  { lhs := [.d3, .m0], rhs := [.m1, .d3] },
  { lhs := [.d3, .m1], rhs := [.m1, .d4] },
  { lhs := [.d3, .m2], rhs := [.m1, .d5] },
  { lhs := [.d4, .m0], rhs := [.m2, .d0] },
  { lhs := [.d4, .m1], rhs := [.m2, .d1] },
  { lhs := [.d4, .m2], rhs := [.m2, .d2] },
  { lhs := [.d5, .m0], rhs := [.m2, .d3] },
  { lhs := [.d5, .m1], rhs := [.m2, .d4] },
  { lhs := [.d5, .m2], rhs := [.m2, .d5] }
]

def T_base6_boundary_rules : SRS Sym6 := [
  { lhs := [.lmark, .d0], rhs := [.lmark] },
  { lhs := [.lmark, .m0], rhs := [.lmark] },
  { lhs := [.lmark, .m1], rhs := [.lmark, .d1] },
  { lhs := [.lmark, .m2], rhs := [.lmark, .d2] }
]

def T_base6_aux_rules : SRS Sym6 :=
  T_base6_swap_rules ++ T_base6_boundary_rules

def T_base6_rules : SRS Sym6 :=
  T_base6_dyn_rules ++ T_base6_aux_rules

def T_base6_exit3 : SRS Sym6 :=
  [{ lhs := [.d3, .rmark], rhs := [.m1, .m2, .rmark] }]

def T_base6_weak3 : SRS Sym6 :=
  T_base6_rules.filter (fun r => !decide (r ∈ T_base6_exit3))

def T_base6_exit0 : SRS Sym6 :=
  [{ lhs := [.lmark, .d0], rhs := [.lmark] }]

def T_base6_weak0 : SRS Sym6 :=
  T_base6_rules.filter (fun r => !decide (r ∈ T_base6_exit0))

def cert_T_base6_3 : NatRuleCert Sym6 where
  dim := 2
  interp := fun
    | .d0 => ([[1, 1], [0, 0]], [0, 0])
    | .d1 => ([[1, 0], [0, 0]], [0, 0])
    | .d2 => ([[1, 0], [0, 0]], [0, 0])
    | .d3 => ([[1, 1], [0, 0]], [0, 0])
    | .d4 => ([[1, 0], [0, 0]], [0, 0])
    | .d5 => ([[1, 0], [0, 0]], [0, 0])
    | .m0 => ([[1, 1], [0, 0]], [0, 0])
    | .m1 => ([[1, 0], [0, 0]], [0, 0])
    | .m2 => ([[1, 0], [0, 0]], [0, 0])
    | .lmark => ([[1, 0], [0, 0]], [0, 0])
    | .rmark => ([[1, 0], [0, 0]], [0, 1])

def cert_T_base6_0 : NatRuleCert Sym6 where
  dim := 2
  interp := fun
    | .d0 => ([[1, 0], [0, 1]], [0, 1])
    | .d1 => ([[1, 0], [0, 0]], [0, 0])
    | .d2 => ([[1, 0], [0, 0]], [0, 0])
    | .d3 => ([[1, 0], [0, 0]], [0, 0])
    | .d4 => ([[1, 0], [0, 0]], [0, 0])
    | .d5 => ([[1, 0], [0, 0]], [0, 0])
    | .m0 => ([[1, 0], [0, 1]], [0, 0])
    | .m1 => ([[1, 0], [0, 0]], [0, 0])
    | .m2 => ([[1, 0], [0, 0]], [0, 0])
    | .lmark => ([[1, 1], [0, 0]], [0, 0])
    | .rmark => ([[1, 0], [0, 0]], [0, 0])

theorem t_base6_relSN_3 : RelSN T_base6_exit3 T_base6_weak3 :=
  natural_matrix_rel_sound cert_T_base6_3 allSyms6 T_base6_exit3 T_base6_weak3
    allSyms6_complete (by decide)

theorem t_base6_relSN_29 : RelSN T_base6_exit0 T_base6_weak0 :=
  natural_matrix_rel_sound cert_T_base6_0 allSyms6 T_base6_exit0 T_base6_weak0
    allSyms6_complete (by decide)

theorem t_base6_exit3_finitely_often (f : Nat → List Sym6)
    (hf : ∀ i, Step T_base6_rules (f i) (f (i + 1))) :
    ∃ K : Nat, ∀ i, K ≤ i → ¬ Step T_base6_exit3 (f i) (f (i + 1)) := by
  apply Classical.byContradiction
  intro hnot
  have hinf : ∀ k, ∃ i, k ≤ i ∧ Step T_base6_exit3 (f i) (f (i + 1)) := by
    intro k
    apply Classical.byContradiction
    intro hno
    exact hnot ⟨k, fun i hki hi => hno ⟨i, hki, hi⟩⟩
  refine t_base6_relSN_3 f (fun i => ?_) hinf
  obtain ⟨p, q, r, hr, h1, h2⟩ := step_iff.mp (hf i)
  by_cases hre : r ∈ T_base6_exit3
  · exact Or.inl (by rw [h1, h2]; exact Step.mk p q r hre)
  · exact Or.inr (by
      rw [h1, h2]
      exact Step.mk p q r (List.mem_filter.mpr ⟨hr, by simp [hre]⟩))

/-! #### `T_base6` Semantics and Simulation of `CollatzResearch.T` -/

def evalSym6 : Sym6 → Nat → Nat
  | .d0, x => 6 * x
  | .d1, x => 6 * x + 1
  | .d2, x => 6 * x + 2
  | .d3, x => 6 * x + 3
  | .d4, x => 6 * x + 4
  | .d5, x => 6 * x + 5
  | .m0, x => 3 * x
  | .m1, x => 3 * x + 1
  | .m2, x => 3 * x + 2
  | .lmark, _ => 0
  | .rmark, x => x

def evalFrom6 : List Sym6 → Nat → Nat
  | [], x => x
  | σ :: rest, x => evalFrom6 rest (evalSym6 σ x)

def Val6 (s : List Sym6) : Nat :=
  evalFrom6 s 0

def Canonical6 (s : List Sym6) : Prop :=
  ∃ mid : List Sym6, (∀ σ ∈ mid, σ ≠ .lmark ∧ σ ≠ .rmark) ∧ s = [.lmark] ++ mid ++ [.rmark]

private theorem evalFrom6_append (a b : List Sym6) (x : Nat) :
    evalFrom6 (a ++ b) x = evalFrom6 b (evalFrom6 a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons σ as ih => exact ih (evalSym6 σ x)

private theorem evalFrom6_rule_aux {r : Rule Sym6} (hr : r ∈ T_base6_aux_rules) (x : Nat) :
    evalFrom6 r.lhs x = evalFrom6 r.rhs x := by
  simp only [T_base6_aux_rules, T_base6_swap_rules, T_base6_boundary_rules,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl) <;>
    simp [evalFrom6, evalSym6] <;> omega

private theorem val6_step_aux {s t : List Sym6} (h : Step T_base6_aux_rules s t) :
    Val6 t = Val6 s := by
  obtain ⟨p, q, r, hr, rfl, rfl⟩ := step_iff.mp h
  simp only [Val6, evalFrom6_append]
  rw [evalFrom6_rule_aux hr]

private theorem canonical6_suffix_eq_nil {mid p pre q : List Sym6}
    (hmid : ∀ z ∈ mid, z ≠ .lmark ∧ z ≠ .rmark)
    (heq : Sym6.lmark :: mid ++ [Sym6.rmark] = p ++ (pre ++ [Sym6.rmark]) ++ q) : q = [] := by
  cases q with
  | nil => rfl
  | cons a q' =>
    exfalso
    obtain ⟨q'', c, hqc⟩ := d2_exists_snoc (List.cons_ne_nil a q')
    have heq' : (Sym6.lmark :: mid) ++ [Sym6.rmark] =
        (p ++ pre ++ [Sym6.rmark] ++ q'') ++ [c] := by
      simpa [List.append_assoc, hqc] using heq
    have hfront := (d2_append_singleton_inj heq').1
    have hmem : Sym6.rmark ∈ Sym6.lmark :: mid := by rw [hfront]; simp
    simp only [List.mem_cons] at hmem
    rcases hmem with hlm | hrm
    · cases hlm
    · exact (hmid .rmark hrm).2 rfl

private theorem val6_step_dyn {s t : List Sym6} (hc : Canonical6 s) (h : Step T_base6_dyn_rules s t) :
    Val6 t = T (Val6 s) := by
  rcases hc with ⟨mid, hmid, hs⟩
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp h
  have h_eq : Sym6.lmark :: mid ++ [Sym6.rmark] = p ++ r.lhs ++ q := hs.symm.trans hs_eq
  simp only [T_base6_dyn_rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hq : q = [] := canonical6_suffix_eq_nil (pre := [.d0]) hmid h_eq
    subst hq; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val6, evalFrom6_append, evalFrom6, evalSym6]
    rw [d2_T_even_mod (by omega)]; omega
  · have hq : q = [] := canonical6_suffix_eq_nil (pre := [.d2]) hmid h_eq
    subst hq; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val6, evalFrom6_append, evalFrom6, evalSym6]
    rw [d2_T_even_mod (by omega)]; omega
  · have hq : q = [] := canonical6_suffix_eq_nil (pre := [.d4]) hmid h_eq
    subst hq; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val6, evalFrom6_append, evalFrom6, evalSym6]
    rw [d2_T_even_mod (by omega)]; omega
  · have hq : q = [] := canonical6_suffix_eq_nil (pre := [.d3]) hmid h_eq
    subst hq; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val6, evalFrom6_append, evalFrom6, evalSym6]
    rw [d2_T_odd_mod (by omega)]; omega
  · have hq : q = [] := canonical6_suffix_eq_nil (pre := [.d5]) hmid h_eq
    subst hq; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val6, evalFrom6_append, evalFrom6, evalSym6]
    rw [d2_T_odd_mod (by omega)]; omega
  · have hq : q = [] := canonical6_suffix_eq_nil (pre := [.d0, .d1]) hmid h_eq
    subst hq; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val6, evalFrom6_append, evalFrom6, evalSym6]
    rw [d2_T_odd_mod (by omega)]; omega
  · have hq : q = [] := canonical6_suffix_eq_nil (pre := [.d1, .d1]) hmid h_eq
    subst hq; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val6, evalFrom6_append, evalFrom6, evalSym6]
    rw [d2_T_odd_mod (by omega)]; omega
  · have hq : q = [] := canonical6_suffix_eq_nil (pre := [.d2, .d1]) hmid h_eq
    subst hq; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val6, evalFrom6_append, evalFrom6, evalSym6]
    rw [d2_T_odd_mod (by omega)]; omega
  · have hq : q = [] := canonical6_suffix_eq_nil (pre := [.d3, .d1]) hmid h_eq
    subst hq; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val6, evalFrom6_append, evalFrom6, evalSym6]
    rw [d2_T_odd_mod (by omega)]; omega
  · have hq : q = [] := canonical6_suffix_eq_nil (pre := [.d4, .d1]) hmid h_eq
    subst hq; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val6, evalFrom6_append, evalFrom6, evalSym6]
    rw [d2_T_odd_mod (by omega)]; omega
  · have hq : q = [] := canonical6_suffix_eq_nil (pre := [.d5, .d1]) hmid h_eq
    subst hq; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val6, evalFrom6_append, evalFrom6, evalSym6]
    rw [d2_T_odd_mod (by omega)]; omega

private def digit6 (d : Nat) : Sym6 :=
  match d with
  | 0 => .d0
  | 1 => .d1
  | 2 => .d2
  | 3 => .d3
  | 4 => .d4
  | _ => .d5

private theorem digit6_props (d : Nat) (hd : d < 6) :
    digit6 d ≠ .lmark ∧ digit6 d ≠ .rmark ∧ ∀ x, evalSym6 (digit6 d) x = 6 * x + d := by
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, fun x => by simp [digit6, evalSym6]⟩

def toBase6Mid : Nat → List Sym6
  | 0 => []
  | m + 1 => toBase6Mid ((m + 1) / 6) ++ [digit6 ((m + 1) % 6)]
decreasing_by exact Nat.div_lt_self (Nat.succ_pos m) (by decide)

def toBase6 (n : Nat) : List Sym6 :=
  [.lmark] ++ toBase6Mid n ++ [.rmark]

private theorem toBase6Mid_mid (n : Nat) :
    ∀ σ ∈ toBase6Mid n, σ ≠ .lmark ∧ σ ≠ .rmark := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => intro _ hm; simp [toBase6Mid] at hm
    | succ m =>
      have hdiv : (m + 1) / 6 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      intro σ hσ
      rw [toBase6Mid] at hσ
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with h1 | rfl
      · exact ih ((m + 1) / 6) hdiv σ h1
      · have hp := digit6_props ((m + 1) % 6) (Nat.mod_lt (m + 1) (by decide))
        exact ⟨hp.1, hp.2.1⟩

private theorem evalFrom6_toBase6Mid (n x : Nat) :
    evalFrom6 (toBase6Mid n) x = 6 ^ (toBase6Mid n).length * x + n := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    cases n with
    | zero => simp [toBase6Mid, evalFrom6]
    | succ m =>
      have hdiv : (m + 1) / 6 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hih := ih ((m + 1) / 6) hdiv x
      have hp := (digit6_props ((m + 1) % 6) (Nat.mod_lt (m + 1) (by decide))).2.2
      rw [toBase6Mid]
      simp only [evalFrom6_append, evalFrom6, List.length_append, List.length_cons, List.length_nil]
      rw [hih, hp]
      have hm := Nat.div_add_mod (m + 1) 6
      rw [Nat.pow_add, Nat.pow_one, Nat.mul_comm (6 ^ (toBase6Mid ((m + 1) / 6)).length) 6, Nat.mul_assoc]
      omega

theorem canonical6_toBase6 (n : Nat) : Canonical6 (toBase6 n) :=
  ⟨toBase6Mid n, toBase6Mid_mid n, rfl⟩

theorem val6_toBase6 (n : Nat) : Val6 (toBase6 n) = n := by
  rw [toBase6, Val6, evalFrom6_append, evalFrom6_append]
  simp only [evalFrom6, evalSym6, evalFrom6_toBase6Mid, Nat.mul_zero, Nat.zero_add]

private theorem canonical6_step_T_base6 {s t : List Sym6} (hc : Canonical6 s)
    (h : Step T_base6_rules s t) : Canonical6 t := by
  rcases hc with ⟨mid, hmid, hs⟩
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp h
  have h_eq : Sym6.lmark :: mid ++ [Sym6.rmark] = p ++ r.lhs ++ q := hs.symm.trans hs_eq
  have hr_mem : r ∈ T_base6_dyn_rules ∨ r ∈ T_base6_swap_rules ∨ r ∈ T_base6_boundary_rules := by
    simp only [T_base6_rules, T_base6_aux_rules, List.mem_append] at hr
    rcases hr with hrd | (hrs | hrb)
    · exact Or.inl hrd
    · exact Or.inr (Or.inl hrs)
    · exact Or.inr (Or.inr hrb)
  rcases hr_mem with hrd | hrs | hrb
  · have hshape : (∃ pre, r.lhs = pre ++ [.rmark] ∧ ∀ z ∈ pre, z ≠ .lmark ∧ z ≠ .rmark) ∧
        (∃ pre', r.rhs = pre' ++ [.rmark] ∧ ∀ z ∈ pre', z ≠ .lmark ∧ z ≠ .rmark) := by
      simp only [T_base6_dyn_rules, List.mem_cons, List.not_mem_nil, or_false] at hrd
      rcases hrd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨[.d0], rfl, fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩⟩,
               ⟨[.m0], rfl, fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩⟩⟩
      · exact ⟨⟨[.d2], rfl, fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩⟩,
               ⟨[.m1], rfl, fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩⟩⟩
      · exact ⟨⟨[.d4], rfl, fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩⟩,
               ⟨[.m2], rfl, fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩⟩⟩
      · exact ⟨⟨[.d3], rfl, fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩⟩,
               ⟨[.m1, .m2], rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩⟩
      · exact ⟨⟨[.d5], rfl, fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩⟩,
               ⟨[.m2, .m2], rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩⟩
      · exact ⟨⟨[.d0, .d1], rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩,
               ⟨[.m0, .m0, .d2], rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩⟩⟩
      · exact ⟨⟨[.d1, .d1], rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩,
               ⟨[.m0, .m1, .d5], rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩⟩⟩
      · exact ⟨⟨[.d2, .d1], rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩,
               ⟨[.m1, .m0, .d2], rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩⟩⟩
      · exact ⟨⟨[.d3, .d1], rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩,
               ⟨[.m1, .m1, .d5], rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩⟩⟩
      · exact ⟨⟨[.d4, .d1], rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩,
               ⟨[.m2, .m0, .d2], rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩⟩⟩
      · exact ⟨⟨[.d5, .d1], rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩,
               ⟨[.m2, .m1, .d5], rfl, fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩⟩⟩
    obtain ⟨⟨pre, hlhs, hpre_ok⟩, ⟨pre', hrhs, hpre'⟩⟩ := hshape
    rw [hlhs] at h_eq
    have hq0 : q = [] := canonical6_suffix_eq_nil hmid h_eq
    subst hq0
    have hp_ne : p ≠ [] := by
      intro hp0; subst hp0
      have hmem : Sym6.lmark ∈ pre ++ [Sym6.rmark] := by
        rw [← (by simpa [List.append_assoc] using h_eq : Sym6.lmark :: (mid ++ [Sym6.rmark]) = pre ++ [Sym6.rmark])]
        simp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hlm | hrm
      · exact (hpre_ok .lmark hlm).1 rfl
      · cases hrm
    obtain ⟨p', rfl⟩ : ∃ p', p = .lmark :: p' := by
      cases p with
      | nil => exact False.elim (hp_ne rfl)
      | cons x p' =>
        simp at h_eq
        exact ⟨p', by rw [h_eq.1]⟩
    have hfront : mid = p' ++ pre := by
      have h_eq' : (Sym6.lmark :: mid) ++ [Sym6.rmark] = (Sym6.lmark :: (p' ++ pre)) ++ [Sym6.rmark] := by
        simpa [List.append_assoc] using h_eq
      have h1 := (d2_append_singleton_inj h_eq').1
      injection h1
    refine ⟨p' ++ pre', fun z hz => ?_, ?_⟩
    · simp only [List.mem_append] at hz
      rcases hz with hz1 | hz2
      · exact hmid z (by rw [hfront]; simp [hz1])
      · exact hpre' z hz2
    · rw [ht_eq, hrhs]; simp [List.append_assoc]
  · have hshape : (∃ a b, r.lhs = [a, b] ∧ a ≠ .lmark ∧ b ≠ .rmark) ∧
        (∀ z ∈ r.rhs, z ≠ .lmark ∧ z ≠ .rmark) := by
      simp only [T_base6_swap_rules, List.mem_cons, List.not_mem_nil, or_false] at hrs
      rcases hrs with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨⟨_, _, rfl, by decide, by decide⟩,
          fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩
    obtain ⟨⟨a, b, hlhs, ha, hb⟩, hrhs⟩ := hshape
    rw [hlhs] at h_eq
    obtain ⟨p', rfl⟩ : ∃ p', p = .lmark :: p' := by
      cases p with
      | nil => simp at h_eq; exact False.elim (ha h_eq.1.symm)
      | cons x p' => simp at h_eq; exact ⟨p', by rw [h_eq.1]⟩
    have hq_ne : q ≠ [] := by
      intro hq0; subst hq0
      have h_eq' : (Sym6.lmark :: mid) ++ [Sym6.rmark] = (Sym6.lmark :: p' ++ [a]) ++ [b] := by
        simpa [List.append_assoc] using h_eq
      exact hb (d2_append_singleton_inj h_eq').2.symm
    obtain ⟨q', c, hq⟩ := d2_exists_snoc hq_ne
    subst hq
    have h_eq' : (Sym6.lmark :: mid) ++ [Sym6.rmark] =
        (Sym6.lmark :: (p' ++ [a, b] ++ q')) ++ [c] := by
      simpa [List.append_assoc] using h_eq
    obtain ⟨hfront, hc⟩ := d2_append_singleton_inj h_eq'
    subst hc
    have hmid_eq : mid = p' ++ [a, b] ++ q' := by injection hfront
    refine ⟨p' ++ r.rhs ++ q', fun z hz => ?_, ?_⟩
    · simp only [List.mem_append] at hz
      rcases hz with (hz1 | hz2) | hz3
      · exact hmid z (by rw [hmid_eq]; simp [hz1])
      · exact hrhs z hz2
      · exact hmid z (by rw [hmid_eq]; simp [hz3])
    · rw [ht_eq]; simp [List.append_assoc]
  · have hshape : (∃ d, r.lhs = [.lmark, d] ∧ d ≠ .rmark) ∧
        (∃ rest, r.rhs = .lmark :: rest ∧ ∀ z ∈ rest, z ≠ .lmark ∧ z ≠ .rmark) := by
      simp only [T_base6_boundary_rules, List.mem_cons, List.not_mem_nil, or_false] at hrb
      rcases hrb with rfl | rfl | rfl | rfl
      · exact ⟨⟨.d0, rfl, by decide⟩, ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil _ h)⟩⟩
      · exact ⟨⟨.m0, rfl, by decide⟩, ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil _ h)⟩⟩
      · exact ⟨⟨.m1, rfl, by decide⟩, ⟨[.d1], rfl, fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩⟩⟩
      · exact ⟨⟨.m2, rfl, by decide⟩, ⟨[.d2], rfl, fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩⟩⟩
    obtain ⟨⟨d, hlhs, hd⟩, ⟨rest, hrhs, hrest⟩⟩ := hshape
    rw [hlhs] at h_eq
    have hp0 : p = [] := by
      cases p with
      | nil => rfl
      | cons x p' =>
        exfalso
        simp only [List.cons_append] at h_eq
        injection h_eq with _ htail
        have hmem : Sym6.lmark ∈ mid ++ [Sym6.rmark] := by rw [htail]; simp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hm | hrm
        · exact (hmid .lmark hm).1 rfl
        · cases hrm
    subst hp0
    simp only [List.nil_append, List.cons_append] at h_eq
    injection h_eq with _ htail
    have hq_ne : q ≠ [] := by
      intro hq0; subst hq0
      have h_eq' : mid ++ [Sym6.rmark] = [] ++ [d] := by simpa using htail
      exact hd (d2_append_singleton_inj h_eq').2.symm
    obtain ⟨q', c, hq⟩ := d2_exists_snoc hq_ne
    subst hq
    have htail' : mid ++ [Sym6.rmark] = (d :: q') ++ [c] := by
      simpa [List.append_assoc] using htail
    obtain ⟨hfront, hc⟩ := d2_append_singleton_inj htail'
    subst hc
    refine ⟨rest ++ q', fun z hz => ?_, ?_⟩
    · simp only [List.mem_append] at hz
      rcases hz with hz1 | hz2
      · exact hrest z hz1
      · exact hmid z (by rw [hfront]; simp [hz2])
    · rw [ht_eq, hrhs]; simp [List.append_assoc]

private def isM6 (σ : Sym6) : Bool :=
  match σ with
  | .m0 | .m1 | .m2 => true
  | _ => false

private def isD6 (σ : Sym6) : Bool :=
  match σ with
  | .d0 | .d1 | .d2 | .d3 | .d4 | .d5 => true
  | _ => false

private theorem split_first_m6 (mid : List Sym6)
    (hmid : ∀ σ ∈ mid, σ ≠ .lmark ∧ σ ≠ .rmark) :
    (∀ σ ∈ mid, isD6 σ = true) ∨
    ∃ (pre suf : List Sym6) (mk : Sym6),
      isM6 mk = true ∧ (∀ σ ∈ pre, isD6 σ = true) ∧ mid = pre ++ [mk] ++ suf := by
  induction mid with
  | nil => exact Or.inl (fun _ h => False.elim (List.not_mem_nil _ h))
  | cons a rest ih =>
    have ha := hmid a (by simp)
    have hrest : ∀ σ ∈ rest, σ ≠ .lmark ∧ σ ≠ .rmark := fun σ hσ => hmid σ (by simp [hσ])
    by_cases ham : isM6 a = true
    · exact Or.inr ⟨[], rest, a, ham, fun _ h => False.elim (List.not_mem_nil _ h), rfl⟩
    · have had : isD6 a = true := by
        cases a <;> simp_all [isM6, isD6]
      rcases ih hrest with hD | ⟨pre, suf, mk, hmk, hpre, rfl⟩
      · refine Or.inl (fun σ hσ => ?_)
        simp only [List.mem_cons] at hσ
        rcases hσ with rfl | hs
        · exact had
        · exact hD σ hs
      · refine Or.inr ⟨a :: pre, suf, mk, hmk, fun σ hσ => ?_, by simp [List.append_assoc]⟩
        simp only [List.mem_cons] at hσ
        rcases hσ with rfl | hs
        · exact had
        · exact hpre σ hs

private theorem canonical6_progress {s : List Sym6} (hc : Canonical6 s) (hgt : 1 < Val6 s) :
    ∃ t, Step T_base6_rules s t := by
  rcases hc with ⟨mid, hmid, rfl⟩
  rcases split_first_m6 mid hmid with hD | ⟨pre, suf, mk, hmk, hpre, rfl⟩
  · cases mid with
    | nil =>
      simp [Val6, evalFrom6, evalSym6] at hgt
    | cons a rest =>
      obtain ⟨mid', last, hlast⟩ := d2_exists_snoc (List.cons_ne_nil a rest)
      have hlastD : isD6 last = true := hD last (by rw [hlast]; simp)
      cases last with
      | d0 => exact ⟨_, by simpa [hlast, List.append_assoc] using @Step.mk _ T_base6_rules ([.lmark] ++ mid') [] { lhs := [.d0, .rmark], rhs := [.m0, .rmark] } (by decide)⟩
      | d2 => exact ⟨_, by simpa [hlast, List.append_assoc] using @Step.mk _ T_base6_rules ([.lmark] ++ mid') [] { lhs := [.d2, .rmark], rhs := [.m1, .rmark] } (by decide)⟩
      | d4 => exact ⟨_, by simpa [hlast, List.append_assoc] using @Step.mk _ T_base6_rules ([.lmark] ++ mid') [] { lhs := [.d4, .rmark], rhs := [.m2, .rmark] } (by decide)⟩
      | d3 => exact ⟨_, by simpa [hlast, List.append_assoc] using @Step.mk _ T_base6_rules ([.lmark] ++ mid') [] { lhs := [.d3, .rmark], rhs := [.m1, .m2, .rmark] } (by decide)⟩
      | d5 => exact ⟨_, by simpa [hlast, List.append_assoc] using @Step.mk _ T_base6_rules ([.lmark] ++ mid') [] { lhs := [.d5, .rmark], rhs := [.m2, .m2, .rmark] } (by decide)⟩
      | d1 =>
        cases mid' with
        | nil =>
          exfalso
          simp only [List.nil_append] at hlast
          rw [hlast] at hgt
          simp [Val6, evalFrom6, evalSym6] at hgt
        | cons x xs =>
          obtain ⟨pre', p, hp⟩ := d2_exists_snoc (List.cons_ne_nil x xs)
          have hpD : isD6 p = true := hD p (by rw [hlast, hp]; simp)
          cases p with
          | d0 => exact ⟨_, by simpa [hlast, hp, List.append_assoc] using @Step.mk _ T_base6_rules ([.lmark] ++ pre') [] _ (by decide : { lhs := [.d0, .d1, .rmark], rhs := [.m0, .m0, .d2, .rmark] } ∈ T_base6_rules)⟩
          | d1 => exact ⟨_, by simpa [hlast, hp, List.append_assoc] using @Step.mk _ T_base6_rules ([.lmark] ++ pre') [] _ (by decide : { lhs := [.d1, .d1, .rmark], rhs := [.m0, .m1, .d5, .rmark] } ∈ T_base6_rules)⟩
          | d2 => exact ⟨_, by simpa [hlast, hp, List.append_assoc] using @Step.mk _ T_base6_rules ([.lmark] ++ pre') [] _ (by decide : { lhs := [.d2, .d1, .rmark], rhs := [.m1, .m0, .d2, .rmark] } ∈ T_base6_rules)⟩
          | d3 => exact ⟨_, by simpa [hlast, hp, List.append_assoc] using @Step.mk _ T_base6_rules ([.lmark] ++ pre') [] _ (by decide : { lhs := [.d3, .d1, .rmark], rhs := [.m1, .m1, .d5, .rmark] } ∈ T_base6_rules)⟩
          | d4 => exact ⟨_, by simpa [hlast, hp, List.append_assoc] using @Step.mk _ T_base6_rules ([.lmark] ++ pre') [] _ (by decide : { lhs := [.d4, .d1, .rmark], rhs := [.m2, .m0, .d2, .rmark] } ∈ T_base6_rules)⟩
          | d5 => exact ⟨_, by simpa [hlast, hp, List.append_assoc] using @Step.mk _ T_base6_rules ([.lmark] ++ pre') [] _ (by decide : { lhs := [.d5, .d1, .rmark], rhs := [.m2, .m1, .d5, .rmark] } ∈ T_base6_rules)⟩
          | _ => simp [isD6] at hpD
      | _ => simp [isD6] at hlastD
  · cases pre with
    | nil =>
      cases mk with
      | m0 => exact ⟨_, by simpa [List.append_assoc] using @Step.mk _ T_base6_rules [] (suf ++ [.rmark]) _ (by decide : { lhs := [.lmark, .m0], rhs := [.lmark] } ∈ T_base6_rules)⟩
      | m1 => exact ⟨_, by simpa [List.append_assoc] using @Step.mk _ T_base6_rules [] (suf ++ [.rmark]) _ (by decide : { lhs := [.lmark, .m1], rhs := [.lmark, .d1] } ∈ T_base6_rules)⟩
      | m2 => exact ⟨_, by simpa [List.append_assoc] using @Step.mk _ T_base6_rules [] (suf ++ [.rmark]) _ (by decide : { lhs := [.lmark, .m2], rhs := [.lmark, .d2] } ∈ T_base6_rules)⟩
      | _ => simp [isM6] at hmk
    | cons y ys =>
      obtain ⟨pre', d, hd⟩ := d2_exists_snoc (List.cons_ne_nil y ys)
      have hdD : isD6 d = true := hpre d (by rw [hd]; simp)
      let swapRhs : Sym6 → Sym6 → List Sym6
        | .d0, .m0 => [.m0, .d0] | .d0, .m1 => [.m0, .d1] | .d0, .m2 => [.m0, .d2]
        | .d1, .m0 => [.m0, .d3] | .d1, .m1 => [.m0, .d4] | .d1, .m2 => [.m0, .d5]
        | .d2, .m0 => [.m1, .d0] | .d2, .m1 => [.m1, .d1] | .d2, .m2 => [.m1, .d2]
        | .d3, .m0 => [.m1, .d3] | .d3, .m1 => [.m1, .d4] | .d3, .m2 => [.m1, .d5]
        | .d4, .m0 => [.m2, .d0] | .d4, .m1 => [.m2, .d1] | .d4, .m2 => [.m2, .d2]
        | .d5, .m0 => [.m2, .d3] | .d5, .m1 => [.m2, .d4] | .d5, .m2 => [.m2, .d5]
        | _, _ => []
      have hsw : ({ lhs := [d, mk], rhs := swapRhs d mk } : Rule Sym6) ∈ T_base6_rules := by
        cases d <;> cases mk <;> simp [isD6, isM6] at hdD hmk <;> decide
      exact ⟨_, by simpa [hd, List.append_assoc] using @Step.mk _ T_base6_rules ([.lmark] ++ pre') (suf ++ [.rmark]) { lhs := [d, mk], rhs := swapRhs d mk } hsw⟩

theorem collatz_of_sn_T_base6 (hsn : SN T_base6_rules) : CollatzConjecture := by
  have hwf := (terminatesOn_iff_wf T_base6_rules Canonical6).mp (terminatesOn_of_sn hsn)
  intro n hn
  let s0 := toBase6 n
  have hc0 : Canonical6 s0 := canonical6_toBase6 n
  have hv0 : 1 ≤ Val6 s0 := by rw [val6_toBase6]; exact hn
  have hacc0 : Acc (fun t s => ∃ r0, Canonical6 r0 ∧ Steps T_base6_rules r0 s ∧ Step T_base6_rules s t) s0 :=
    hwf.apply s0
  have hrec : ∀ s, Acc (fun t s => ∃ r0, Canonical6 r0 ∧ Steps T_base6_rules r0 s ∧ Step T_base6_rules s t) s →
      Canonical6 s → Steps T_base6_rules s0 s → 1 ≤ Val6 s → ∃ k : Nat, iterT k (Val6 s) = 1 := by
    intro s hacc
    induction hacc with
    | intro s _ ih =>
      intro hc hs hpos
      by_cases hv1 : Val6 s = 1
      · exact ⟨0, by simp [iterT, hv1]⟩
      · have hgt : 1 < Val6 s := by omega
        obtain ⟨t, ht⟩ := canonical6_progress hc hgt
        have hc' := canonical6_step_T_base6 hc ht
        have ht_or : Val6 t = Val6 s ∨ Val6 t = T (Val6 s) := by
          obtain ⟨p, q, r, hr, h1, h2⟩ := step_iff.mp ht
          simp only [T_base6_rules, List.mem_append] at hr
          rcases hr with hrd | hra
          · exact Or.inr (val6_step_dyn hc (by rw [h1, h2]; exact Step.mk p q r hrd))
          · exact Or.inl (val6_step_aux (by rw [h1, h2]; exact Step.mk p q r hra))
        have hpos' : 1 ≤ Val6 t := by
          rcases ht_or with hsame | hnext
          · omega
          · rw [hnext]; exact T_pos hpos
        obtain ⟨k', hk'⟩ := ih t ⟨s0, hc0, hs, ht⟩ hc' (Steps.tail hs ht) hpos'
        rcases ht_or with hsame | hnext
        · exact ⟨k', by rwa [← hsame]⟩
        · exact ⟨k' + 1, by simp [iterT, ← hnext, hk']⟩
  have hres := hrec s0 hacc0 hc0 (Steps.refl s0) hv0
  rwa [val6_toBase6] at hres

/-! ### D2-4: `T_odd_mod16` (Mod-16 Odd-Accelerated Syracuse SRS) -/

def T_odd_mod16_exit6_rules : SRS Sym :=
  [{ lhs := [.lmark, .t, .f, .rmark], rhs := [.lmark, .f, .rmark] }]

def D16_rest_rules : SRS Sym := [
  { lhs := [.f, .f, .f, .rmark], rhs := [.d0, .f, .rmark] },
  { lhs := [.t, .f, .f, .rmark], rhs := [.d1, .t, .rmark] },
  { lhs := [.f, .t, .f, .rmark], rhs := [.f, .rmark] },
  { lhs := [.t, .t, .f, .rmark], rhs := [.d2, .rmark] },
  { lhs := [.t, .rmark], rhs := [.d2, .rmark] },
  { lhs := [.lmark, .f, .f, .rmark], rhs := [.lmark, .d0, .rmark] }
]

def D16_rules : SRS Sym :=
  D16_rest_rules ++ T_odd_mod16_exit6_rules

def T_odd_mod16_weak_rules : SRS Sym :=
  D16_rest_rules ++ X_rules

def T_odd_mod16_rules : SRS Sym :=
  T_odd_mod16_exit6_rules ++ T_odd_mod16_weak_rules

def cert_T_odd_mod16_6 : ArcticRuleCert Sym where
  dim := 2
  interp := fun
    | .f => ([[(some 0), (some 0)], [(some 0), none]], [none, none])
    | .t => ([[(some 0), (some 0)], [(some 0), (some 0)]], [none, none])
    | .d0 => ([[(some 0), (some 0)], [(some 0), (some 0)]], [none, none])
    | .d1 => ([[(some 0), (some 0)], [(some 0), (some 0)]], [none, none])
    | .d2 => ([[(some 0), (some 0)], [(some 0), (some 0)]], [none, none])
    | .lmark => ([[(some 0), (some 1)], [none, none]], [none, none])
    | .rmark => ([[(some 0), none], [(some 1), none]], [none, none])

theorem t_odd_mod16_relSN_6 :
    RelSN T_odd_mod16_exit6_rules T_odd_mod16_weak_rules :=
  arctic_matrix_rel_sound cert_T_odd_mod16_6 allSyms T_odd_mod16_exit6_rules
    T_odd_mod16_weak_rules allSyms_complete (by decide)

theorem t_odd_mod16_exit6_finitely_often (f : Nat → List Sym)
    (hf : ∀ i, Step T_odd_mod16_rules (f i) (f (i + 1))) :
    ∃ K : Nat, ∀ i, K ≤ i → ¬ Step T_odd_mod16_exit6_rules (f i) (f (i + 1)) := by
  apply Classical.byContradiction
  intro hnot
  have hinf : ∀ k, ∃ i, k ≤ i ∧ Step T_odd_mod16_exit6_rules (f i) (f (i + 1)) := by
    intro k
    apply Classical.byContradiction
    intro hno
    exact hnot ⟨k, fun i hki hi => hno ⟨i, hki, hi⟩⟩
  refine t_odd_mod16_relSN_6 f (fun i => ?_) hinf
  obtain ⟨p, q, r, hr, h1, h2⟩ := step_iff.mp (hf i)
  simp only [T_odd_mod16_rules, List.mem_append] at hr
  rcases hr with hr1 | hr2
  · exact Or.inl (by rw [h1, h2]; exact Step.mk p q r hr1)
  · exact Or.inr (by rw [h1, h2]; exact Step.mk p q r hr2)

/-! #### `T_odd_mod16` Semantics (`>(x) = 2x + 1`) and Simulation of `S16_step` / `CollatzResearch.T` -/

def evalSym16 : Sym → Nat → Nat
  | .rmark, x => 2 * x + 1
  | σ, x => evalSym σ x

def evalFrom16 : List Sym → Nat → Nat
  | [], x => x
  | σ :: rest, x => evalFrom16 rest (evalSym16 σ x)

def Val16 (s : List Sym) : Nat :=
  evalFrom16 s 1

def S16_step (n : Nat) : Nat :=
  if n = 1 ∨ n = 3 ∨ n = 5 then n
  else if n % 16 = 1 ∨ n % 16 = 9 then (3 * n + 1) / 4
  else if n % 16 = 5 then (n - 1) / 4
  else if n % 16 = 13 then (3 * n + 1) / 8
  else (3 * n + 1) / 2

private theorem evalFrom16_append (a b : List Sym) (x : Nat) :
    evalFrom16 (a ++ b) x = evalFrom16 b (evalFrom16 a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons σ as ih => exact ih (evalSym16 σ x)

private theorem evalFrom16_eq_evalFrom_of_no_rmark (u : List Sym)
    (hu : ∀ σ ∈ u, σ ≠ .rmark) (x : Nat) :
    evalFrom16 u x = evalFrom u x := by
  induction u generalizing x with
  | nil => rfl
  | cons σ rest ih =>
    have hσ : σ ≠ .rmark := hu σ (by simp)
    have hrest : ∀ y ∈ rest, y ≠ .rmark := fun y hy => hu y (by simp [hy])
    have heq : evalSym16 σ x = evalSym σ x := by
      cases σ <;> simp_all [evalSym16]
    simp only [evalFrom16, evalFrom_cons, heq]
    exact ih hrest (evalSym σ x)

private theorem evalFrom16_ge_one (u : List Sym) {x : Nat} (hx : 1 ≤ x) :
    1 ≤ evalFrom16 u x := by
  induction u generalizing x with
  | nil => exact hx
  | cons σ rest ih =>
    apply ih
    cases σ <;> simp [evalSym16, evalSym] <;> omega

private theorem rmark16_suffix_eq_nil {mid p pre q : List Sym}
    (hmid : ∀ z ∈ mid, z ≠ .lmark ∧ z ≠ .rmark)
    (heq : Sym.lmark :: mid ++ [Sym.rmark] = p ++ (pre ++ [Sym.rmark]) ++ q) : q = [] := by
  cases q with
  | nil => rfl
  | cons a q' =>
    exfalso
    obtain ⟨q'', c, hqc⟩ := d2_exists_snoc (List.cons_ne_nil a q')
    have heq' : (Sym.lmark :: mid) ++ [Sym.rmark] =
        (p ++ pre ++ [Sym.rmark] ++ q'') ++ [c] := by
      simpa [List.append_assoc, hqc] using heq
    have hfront := (d2_append_singleton_inj heq').1
    have hmem : Sym.rmark ∈ Sym.lmark :: mid := by rw [hfront]; simp
    simp only [List.mem_cons] at hmem
    rcases hmem with hlm | hrm
    · cases hlm
    · exact (hmid .rmark hrm).2 rfl

private theorem val16_toCanonical (m : Nat) (hm : 1 ≤ m) :
    Val16 (toCanonical m) = 2 * m + 1 := by
  rcases canonical_toCanonical m with ⟨mid, hmid, hcan⟩
  have hv : Val (toCanonical m) = m := val_toCanonical hm
  rw [hcan] at hv ⊢
  simp only [Val16, Val, evalFrom16_append, evalFrom_append, evalFrom16, evalFrom_cons,
    evalSym16, evalSym] at hv ⊢
  have hmid_rm : ∀ σ ∈ mid, σ ≠ .rmark := fun σ hσ => (hmid σ hσ).2
  change evalFrom mid 1 = m at hv
  change evalFrom16 (mid ++ [Sym.rmark]) 1 = 2 * m + 1
  rw [evalFrom16_append, evalFrom16_eq_evalFrom_of_no_rmark mid hmid_rm 1, hv]
  simp [evalFrom16, evalSym16]

private theorem val16_step_X {s t : List Sym} (h : Step X_rules s t) : Val16 t = Val16 s := by
  obtain ⟨p, q, r, hr, rfl, rfl⟩ := step_iff.mp h
  simp only [Val16, evalFrom16_append]
  have hrx : ∀ x, evalFrom16 r.lhs x = evalFrom16 r.rhs x := by
    intro x
    simp only [X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
      simp [evalFrom16, evalSym16, evalSym] <;> omega
  rw [hrx]

private theorem canonical_step_T_odd_mod16 {s t : List Sym} (hc : Canonical s)
    (h : Step T_odd_mod16_rules s t) : Canonical t := by
  rcases hc with ⟨mid, hmid, hs⟩
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp h
  have h_eq : Sym.lmark :: mid ++ [Sym.rmark] = p ++ r.lhs ++ q := hs.symm.trans hs_eq
  have hsplit : r ∈ T_odd_mod16_exit6_rules ∨ r ∈ D16_rest_rules ∨ r ∈ A_rules ∨ r ∈ B_rules := by
    simp only [T_odd_mod16_rules, T_odd_mod16_weak_rules, X_rules, List.mem_append] at hr
    rcases hr with hr6 | (hrd | (hra | hrb))
    · exact Or.inl hr6
    · exact Or.inr (Or.inl hrd)
    · exact Or.inr (Or.inr (Or.inl hra))
    · exact Or.inr (Or.inr (Or.inr hrb))
  rcases hsplit with hr6 | hrd | hra | hrb
  · simp only [T_odd_mod16_exit6_rules, List.mem_cons, List.not_mem_nil, or_false] at hr6
    subst hr6
    have hp0 : p = [] := by
      cases p with
      | nil => rfl
      | cons x p' =>
        exfalso
        simp only [List.cons_append] at h_eq
        injection h_eq with _ htail
        have hmem : Sym.lmark ∈ mid ++ [Sym.rmark] := by rw [htail]; simp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hm | hrm
        · exact (hmid .lmark hm).1 rfl
        · cases hrm
    have hq0 : q = [] := by
      rw [hp0, List.nil_append] at h_eq
      exact rmark16_suffix_eq_nil (p := []) (pre := [.lmark, .t, .f]) hmid
        (by simpa [List.append_assoc] using h_eq)
    subst hp0; subst hq0
    rw [ht_eq]
    refine ⟨[.f], fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩, rfl⟩
  · have hrm_rule : (r = { lhs := [.lmark, .f, .f, .rmark], rhs := [.lmark, .d0, .rmark] }) ∨
        (∃ pre pre', r.lhs = pre ++ [.rmark] ∧ r.rhs = pre' ++ [.rmark] ∧
          (∀ z ∈ pre, z ≠ .lmark ∧ z ≠ .rmark) ∧ pre ≠ [] ∧
          (∀ z ∈ pre', z ≠ .lmark ∧ z ≠ .rmark)) := by
      simp only [D16_rest_rules, List.mem_cons, List.not_mem_nil, or_false] at hrd
      rcases hrd with rfl | rfl | rfl | rfl | rfl | rfl
      · right; exact ⟨[.f, .f, .f], [.d0, .f], rfl, rfl,
          fun z hz => by simp at hz; rcases hz with rfl; exact ⟨by decide, by decide⟩,
          by decide,
          fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩
      · right; exact ⟨[.t, .f, .f], [.d1, .t], rfl, rfl,
          fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩,
          by decide,
          fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩
      · right; exact ⟨[.f, .t, .f], [.f], rfl, rfl,
          fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩,
          by decide,
          fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩⟩
      · right; exact ⟨[.t, .t, .f], [.d2], rfl, rfl,
          fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩,
          by decide,
          fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩⟩
      · right; exact ⟨[.t], [.d2], rfl, rfl,
          fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩,
          by decide,
          fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩⟩
      · left; rfl
    rcases hrm_rule with rfl | ⟨pre, pre', hlhs, hrhs, hpre_ok, hpre_ne, hpre'_ok⟩
    · have hp0 : p = [] := by
        cases p with
        | nil => rfl
        | cons x p' =>
          exfalso; simp only [List.cons_append] at h_eq
          injection h_eq with _ htail
          have hmem : Sym.lmark ∈ mid ++ [Sym.rmark] := by rw [htail]; simp
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with hm | hrm
          · exact (hmid .lmark hm).1 rfl
          · cases hrm
      subst hp0; rw [ht_eq]
      -- q must also be [] since r.lhs ends in rmark
      have hq0 : q = [] := by
        cases q with
        | nil => rfl
        | cons a q' =>
          exfalso
          obtain ⟨q'', c, hqc⟩ := d2_exists_snoc (List.cons_ne_nil a q')
          have heq' : (Sym.lmark :: mid) ++ [Sym.rmark] =
              ([.lmark, .f, .f, .rmark] ++ q'') ++ [c] := by simpa [List.append_assoc, hqc] using h_eq
          have hfront := (d2_append_singleton_inj heq').1
          have hmem : Sym.rmark ∈ Sym.lmark :: mid := by rw [hfront]; simp
          simp only [List.mem_cons] at hmem
          rcases hmem with hlm | hrm
          · cases hlm
          · exact (hmid .rmark hrm).2 rfl
      subst hq0
      exact ⟨[.d0], fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩, rfl⟩
    · rw [hlhs] at h_eq
      have hq0 : q = [] := by
        cases q with
        | nil => rfl
        | cons a q' =>
          exfalso
          obtain ⟨q'', c, hqc⟩ := d2_exists_snoc (List.cons_ne_nil a q')
          have heq' : (Sym.lmark :: mid) ++ [Sym.rmark] =
              (p ++ pre ++ [Sym.rmark] ++ q'') ++ [c] := by simpa [List.append_assoc, hqc] using h_eq
          have hfront := (d2_append_singleton_inj heq').1
          have hmem : Sym.rmark ∈ Sym.lmark :: mid := by rw [hfront]; simp
          simp only [List.mem_cons] at hmem
          rcases hmem with hlm | hrm
          · cases hlm
          · exact (hmid .rmark hrm).2 rfl
      subst hq0
      obtain ⟨p', rfl⟩ : ∃ p', p = .lmark :: p' := by
        cases p with
        | nil =>
          exfalso
          cases pre with
          | nil => exact hpre_ne rfl
          | cons a _ => simp at h_eq; exact (hpre_ok a (by simp)).1 h_eq.1.symm
        | cons x p' => simp at h_eq; exact ⟨p', by rw [h_eq.1]⟩
      have hfront : mid = p' ++ pre := by
        have heq' : (Sym.lmark :: mid) ++ [Sym.rmark] = (Sym.lmark :: (p' ++ pre)) ++ [Sym.rmark] := by
          simpa [List.append_assoc] using h_eq
        injection (d2_append_singleton_inj heq').1
      refine ⟨p' ++ pre', fun z hz => ?_, ?_⟩
      · simp only [List.mem_append] at hz
        rcases hz with hz1 | hz2
        · exact hmid z (by rw [hfront]; simp [hz1])
        · exact hpre'_ok z hz2
      · rw [ht_eq, hrhs]; simp [List.append_assoc]
  · -- A_rules step
    exact canonical_step_T (⟨mid, hmid, hs⟩) (by rw [hs_eq, ht_eq]; exact Step.mk p q r (by simp [T_rules, X_rules, hra]))
  · -- B_rules step
    exact canonical_step_T (⟨mid, hmid, hs⟩) (by rw [hs_eq, ht_eq]; exact Step.mk p q r (by simp [T_rules, X_rules, hrb]))

private theorem reachOne_of_iterT {a u v : Nat} (h : iterT a u = v) (hv : ∃ k, iterT k v = 1) :
    ∃ k, iterT k u = 1 := by
  obtain ⟨k, hk⟩ := hv
  exact ⟨a + k, by rw [d2_iterT_add, h, hk]⟩

private theorem val16_step_D16 {s t : List Sym} (hc : Canonical s) (h : Step D16_rules s t) :
    Val16 t = S16_step (Val16 s) ∧
      ((∃ k : Nat, iterT k (Val16 t) = 1) → ∃ k : Nat, iterT k (Val16 s) = 1) := by
  rcases hc with ⟨mid, hmid, hs⟩
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp h
  have h_eq : Sym.lmark :: mid ++ [Sym.rmark] = p ++ r.lhs ++ q := hs.symm.trans hs_eq
  have hxp : 1 ≤ evalFrom16 p 1 := evalFrom16_ge_one p (by decide)
  simp only [D16_rules, D16_rest_rules, T_odd_mod16_exit6_rules,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl
  · -- f f f > -> 0 f > : 16x+1 -> 12x+1
    have hq0 : q = [] := rmark16_suffix_eq_nil (pre := [.f, .f, .f]) hmid
      (by simpa [List.append_assoc] using h_eq)
    subst hq0; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val16, evalFrom16_append, evalFrom16, evalSym16, evalSym]
    revert hxp; generalize evalFrom16 p 1 = x; intro hxp
    have hvs : 2 * (2 * (2 * (2 * x))) + 1 = 16 * x + 1 := by omega
    have hvt : 2 * (2 * (3 * x)) + 1 = 12 * x + 1 := by omega
    rw [hvs, hvt]
    refine ⟨?_, fun hv => ?_⟩
    · unfold S16_step
      have hne : ¬ (16 * x + 1 = 1 ∨ 16 * x + 1 = 3 ∨ 16 * x + 1 = 5) := by omega
      have hmod : (16 * x + 1) % 16 = 1 := by omega
      rw [if_neg hne, if_pos (Or.inl hmod)]; omega
    · refine reachOne_of_iterT (a := 2) ?_ hv
      simp only [iterT]
      have h1 : T (16 * x + 1) = 24 * x + 2 := by rw [d2_T_odd_mod (by omega)]; omega
      have h2 : T (24 * x + 2) = 12 * x + 1 := by rw [d2_T_even_mod (by omega)]; omega
      rw [h1, h2]
  · -- t f f > -> 1 t > : 16x+9 -> 12x+7
    have hq0 : q = [] := rmark16_suffix_eq_nil (pre := [.t, .f, .f]) hmid
      (by simpa [List.append_assoc] using h_eq)
    subst hq0; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val16, evalFrom16_append, evalFrom16, evalSym16, evalSym]
    revert hxp; generalize evalFrom16 p 1 = x; intro hxp
    have hvs : 2 * (2 * (2 * (2 * x + 1))) + 1 = 16 * x + 9 := by omega
    have hvt : 2 * (2 * (3 * x + 1) + 1) + 1 = 12 * x + 7 := by omega
    rw [hvs, hvt]
    refine ⟨?_, fun hv => ?_⟩
    · unfold S16_step
      have hne : ¬ (16 * x + 9 = 1 ∨ 16 * x + 9 = 3 ∨ 16 * x + 9 = 5) := by omega
      have hmod : (16 * x + 9) % 16 = 9 := by omega
      rw [if_neg hne, if_pos (Or.inr hmod)]; omega
    · refine reachOne_of_iterT (a := 2) ?_ hv
      simp only [iterT]
      have h1 : T (16 * x + 9) = 24 * x + 14 := by rw [d2_T_odd_mod (by omega)]; omega
      have h2 : T (24 * x + 14) = 12 * x + 7 := by rw [d2_T_even_mod (by omega)]; omega
      rw [h1, h2]
  · -- f t f > -> f > : 16x+5 -> 4x+1
    have hq0 : q = [] := rmark16_suffix_eq_nil (pre := [.f, .t, .f]) hmid
      (by simpa [List.append_assoc] using h_eq)
    subst hq0; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val16, evalFrom16_append, evalFrom16, evalSym16, evalSym]
    revert hxp; generalize evalFrom16 p 1 = x; intro hxp
    have hvs : 2 * (2 * (2 * (2 * x) + 1)) + 1 = 16 * x + 5 := by omega
    have hvt : 2 * (2 * x) + 1 = 4 * x + 1 := by omega
    rw [hvs, hvt]
    refine ⟨?_, fun hv => ?_⟩
    · unfold S16_step
      have hne : ¬ (16 * x + 5 = 1 ∨ 16 * x + 5 = 3 ∨ 16 * x + 5 = 5) := by omega
      have hm19 : ¬ ((16 * x + 5) % 16 = 1 ∨ (16 * x + 5) % 16 = 9) := by omega
      have hm5 : (16 * x + 5) % 16 = 5 := by omega
      rw [if_neg hne, if_neg hm19, if_pos hm5]; omega
    · obtain ⟨k, hk⟩ := hv
      have hk2 : 2 ≤ k := by
        cases k with
        | zero => simp [iterT] at hk; omega
        | succ k1 =>
          cases k1 with
          | zero =>
            simp only [iterT] at hk
            have ht1 : T (4 * x + 1) = 6 * x + 2 := by
              rw [d2_T_odd_mod (by omega)]; omega
            rw [ht1] at hk; omega
          | succ k2 => omega
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk2
      have hm1 : iterT 4 (16 * x + 5) = 3 * x + 1 := by
        simp only [iterT]
        have s1 : T (16 * x + 5) = 24 * x + 8 := by rw [d2_T_odd_mod (by omega)]; omega
        have s2 : T (24 * x + 8) = 12 * x + 4 := by rw [d2_T_even_mod (by omega)]; omega
        have s3 : T (12 * x + 4) = 6 * x + 2 := by rw [d2_T_even_mod (by omega)]; omega
        have s4 : T (6 * x + 2) = 3 * x + 1 := by rw [d2_T_even_mod (by omega)]; omega
        rw [s1, s2, s3, s4]
      have hm2 : iterT 2 (4 * x + 1) = 3 * x + 1 := by
        simp only [iterT]
        have s1 : T (4 * x + 1) = 6 * x + 2 := by rw [d2_T_odd_mod (by omega)]; omega
        have s2 : T (6 * x + 2) = 3 * x + 1 := by rw [d2_T_even_mod (by omega)]; omega
        rw [s1, s2]
      refine ⟨4 + k', ?_⟩
      rw [d2_iterT_add, hm1, ← hm2, ← d2_iterT_add]
      exact hk
  · -- t t f > -> 2 > : 16x+13 -> 6x+5
    have hq0 : q = [] := rmark16_suffix_eq_nil (pre := [.t, .t, .f]) hmid
      (by simpa [List.append_assoc] using h_eq)
    subst hq0; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val16, evalFrom16_append, evalFrom16, evalSym16, evalSym]
    revert hxp; generalize evalFrom16 p 1 = x; intro hxp
    have hvs : 2 * (2 * (2 * (2 * x + 1) + 1)) + 1 = 16 * x + 13 := by omega
    have hvt : 2 * (3 * x + 2) + 1 = 6 * x + 5 := by omega
    rw [hvs, hvt]
    refine ⟨?_, fun hv => ?_⟩
    · unfold S16_step
      have hne : ¬ (16 * x + 13 = 1 ∨ 16 * x + 13 = 3 ∨ 16 * x + 13 = 5) := by omega
      have hm19 : ¬ ((16 * x + 13) % 16 = 1 ∨ (16 * x + 13) % 16 = 9) := by omega
      have hm5 : (16 * x + 13) % 16 ≠ 5 := by omega
      have hm13 : (16 * x + 13) % 16 = 13 := by omega
      rw [if_neg hne, if_neg hm19, if_neg hm5, if_pos hm13]; omega
    · refine reachOne_of_iterT (a := 3) ?_ hv
      simp only [iterT]
      have s1 : T (16 * x + 13) = 24 * x + 20 := by rw [d2_T_odd_mod (by omega)]; omega
      have s2 : T (24 * x + 20) = 12 * x + 10 := by rw [d2_T_even_mod (by omega)]; omega
      have s3 : T (12 * x + 10) = 6 * x + 5 := by rw [d2_T_even_mod (by omega)]; omega
      rw [s1, s2, s3]
  · -- t > -> 2 > : 4x+3 -> 6x+5
    have hq0 : q = [] := rmark16_suffix_eq_nil (pre := [.t]) hmid
      (by simpa [List.append_assoc] using h_eq)
    subst hq0; rw [ht_eq, hs_eq]
    simp only [List.append_nil, Val16, evalFrom16_append, evalFrom16, evalSym16, evalSym]
    revert hxp; generalize evalFrom16 p 1 = x; intro hxp
    have hvs : 2 * (2 * x + 1) + 1 = 4 * x + 3 := by omega
    have hvt : 2 * (3 * x + 2) + 1 = 6 * x + 5 := by omega
    rw [hvs, hvt]
    refine ⟨?_, fun hv => ?_⟩
    · unfold S16_step
      have hne : ¬ (4 * x + 3 = 1 ∨ 4 * x + 3 = 3 ∨ 4 * x + 3 = 5) := by omega
      have hm19 : ¬ ((4 * x + 3) % 16 = 1 ∨ (4 * x + 3) % 16 = 9) := by omega
      have hm5 : (4 * x + 3) % 16 ≠ 5 := by omega
      have hm13 : (4 * x + 3) % 16 ≠ 13 := by omega
      rw [if_neg hne, if_neg hm19, if_neg hm5, if_neg hm13]; omega
    · refine reachOne_of_iterT (a := 1) ?_ hv
      simp only [iterT]
      rw [d2_T_odd_mod (by omega)]; omega
  · -- < f f > -> < 0 > : 9 -> 7
    have hp0 : p = [] := by
      cases p with
      | nil => rfl
      | cons x p' =>
        exfalso; simp only [List.cons_append] at h_eq
        injection h_eq with _ htail
        have hmem : Sym.lmark ∈ mid ++ [Sym.rmark] := by rw [htail]; simp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hm | hrm
        · exact (hmid .lmark hm).1 rfl
        · cases hrm
    subst hp0
    have hq0 : q = [] := rmark16_suffix_eq_nil (p := []) (pre := [.lmark, .f, .f]) hmid
      (by simpa [List.append_assoc] using h_eq)
    subst hq0; rw [ht_eq, hs_eq]
    simp only [List.nil_append, List.append_nil, Val16, evalFrom16, evalSym16, evalSym]
    refine ⟨by decide, fun hv => reachOne_of_iterT (a := 2) (by decide) hv⟩
  · -- < t f > -> < f > : 13 -> 5
    have hp0 : p = [] := by
      cases p with
      | nil => rfl
      | cons x p' =>
        exfalso; simp only [List.cons_append] at h_eq
        injection h_eq with _ htail
        have hmem : Sym.lmark ∈ mid ++ [Sym.rmark] := by rw [htail]; simp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hm | hrm
        · exact (hmid .lmark hm).1 rfl
        · cases hrm
    subst hp0
    have hq0 : q = [] := rmark16_suffix_eq_nil (p := []) (pre := [.lmark, .t, .f]) hmid
      (by simpa [List.append_assoc] using h_eq)
    subst hq0; rw [ht_eq, hs_eq]
    simp only [List.nil_append, List.append_nil, Val16, evalFrom16, evalSym16, evalSym]
    refine ⟨by decide, fun hv => reachOne_of_iterT (a := 3) (by decide) hv⟩

private theorem split_first_ternary (mid : List Sym)
    (hmid : ∀ σ ∈ mid, σ ≠ .lmark ∧ σ ≠ .rmark) :
    (∀ σ ∈ mid, σ = .f ∨ σ = .t) ∨
    ∃ (pre suf : List Sym) (d : Sym),
      (d = .d0 ∨ d = .d1 ∨ d = .d2) ∧
      (∀ σ ∈ pre, σ = .f ∨ σ = .t) ∧
      mid = pre ++ [d] ++ suf := by
  induction mid with
  | nil => exact Or.inl (fun _ h => False.elim (List.not_mem_nil _ h))
  | cons a rest ih =>
    have ha := hmid a (by simp)
    have hrest : ∀ σ ∈ rest, σ ≠ .lmark ∧ σ ≠ .rmark := fun σ hσ => hmid σ (by simp [hσ])
    by_cases had : a = .d0 ∨ a = .d1 ∨ a = .d2
    · exact Or.inr ⟨[], rest, a, had, fun _ h => False.elim (List.not_mem_nil _ h), rfl⟩
    · have hab : a = .f ∨ a = .t := by
        cases a <;> simp_all
      rcases ih hrest with hbin | ⟨pre, suf, d, hd, hpre, rfl⟩
      · refine Or.inl (fun σ hσ => ?_)
        simp only [List.mem_cons] at hσ
        rcases hσ with rfl | hs
        · exact hab
        · exact hbin σ hs
      · refine Or.inr ⟨a :: pre, suf, d, hd, fun σ hσ => ?_, by simp [List.append_assoc]⟩
        simp only [List.mem_cons] at hσ
        rcases hσ with rfl | hs
        · exact hab
        · exact hpre σ hs

private theorem canonical_progress_T_odd_mod16 {s : List Sym} (hc : Canonical s) (hgt : 5 < Val16 s) :
    ∃ t, Step T_odd_mod16_rules s t := by
  rcases hc with ⟨mid, hmid, rfl⟩
  rcases split_first_ternary mid hmid with hbin | ⟨pre, suf, d, hd, hpre, rfl⟩
  · cases mid with
    | nil =>
      simp [Val16, evalFrom16, evalSym16, evalSym] at hgt
    | cons a rest =>
      obtain ⟨front, last, hlast⟩ := d2_exists_snoc (List.cons_ne_nil a rest)
      have hlastb : last = .f ∨ last = .t := hbin last (by rw [hlast]; simp)
      rcases hlastb with rfl | rfl
      · cases front with
        | nil =>
          simp only [List.nil_append] at hlast
          rw [hlast] at hgt
          simp [Val16, evalFrom16, evalSym16, evalSym] at hgt
        | cons b bs =>
          cases bs with
          | nil =>
            have hb : b = .f ∨ b = .t := hbin b (by rw [hlast]; simp)
            rcases hb with rfl | rfl
            · exact ⟨_, by simpa [hlast] using @Step.mk _ T_odd_mod16_rules [] [] _ (by decide : { lhs := [.lmark, .f, .f, .rmark], rhs := [.lmark, .d0, .rmark] } ∈ T_odd_mod16_rules)⟩
            · exact ⟨_, by simpa [hlast] using @Step.mk _ T_odd_mod16_rules [] [] _ (by decide : { lhs := [.lmark, .t, .f, .rmark], rhs := [.lmark, .f, .rmark] } ∈ T_odd_mod16_rules)⟩
          | cons c cs =>
            obtain ⟨f1, y, hy⟩ := d2_exists_snoc (List.cons_ne_nil c cs)
            obtain ⟨f0, x, hx⟩ := d2_exists_snoc (List.cons_ne_nil b f1)
            have hfront : b :: c :: cs = f0 ++ [x, y] := by
              calc b :: c :: cs = b :: (f1 ++ [y]) := by rw [hy]
                _ = (b :: f1) ++ [y] := rfl
                _ = (f0 ++ [x]) ++ [y] := by rw [hx]
                _ = f0 ++ [x, y] := by simp [List.append_assoc]
            have hxb : x = .f ∨ x = .t := hbin x (by rw [hlast, hfront]; simp)
            have hyb : y = .f ∨ y = .t := hbin y (by rw [hlast, hfront]; simp)
            rcases hxb with rfl | rfl <;> rcases hyb with rfl | rfl
            · exact ⟨_, by simpa [hlast, hfront, List.append_assoc] using @Step.mk _ T_odd_mod16_rules ([.lmark] ++ f0) [] _ (by decide : { lhs := [.f, .f, .f, .rmark], rhs := [.d0, .f, .rmark] } ∈ T_odd_mod16_rules)⟩
            · exact ⟨_, by simpa [hlast, hfront, List.append_assoc] using @Step.mk _ T_odd_mod16_rules ([.lmark] ++ f0) [] _ (by decide : { lhs := [.f, .t, .f, .rmark], rhs := [.f, .rmark] } ∈ T_odd_mod16_rules)⟩
            · exact ⟨_, by simpa [hlast, hfront, List.append_assoc] using @Step.mk _ T_odd_mod16_rules ([.lmark] ++ f0) [] _ (by decide : { lhs := [.t, .f, .f, .rmark], rhs := [.d1, .t, .rmark] } ∈ T_odd_mod16_rules)⟩
            · exact ⟨_, by simpa [hlast, hfront, List.append_assoc] using @Step.mk _ T_odd_mod16_rules ([.lmark] ++ f0) [] _ (by decide : { lhs := [.t, .t, .f, .rmark], rhs := [.d2, .rmark] } ∈ T_odd_mod16_rules)⟩
      · exact ⟨_, by simpa [hlast, List.append_assoc] using @Step.mk _ T_odd_mod16_rules ([.lmark] ++ front) [] _ (by decide : { lhs := [.t, .rmark], rhs := [.d2, .rmark] } ∈ T_odd_mod16_rules)⟩
  · cases pre with
    | nil =>
      rcases hd with rfl | rfl | rfl
      · exact ⟨_, by simpa [List.append_assoc] using @Step.mk _ T_odd_mod16_rules [] (suf ++ [.rmark]) _ (by decide : { lhs := [.lmark, .d0], rhs := [.lmark, .t] } ∈ T_odd_mod16_rules)⟩
      · exact ⟨_, by simpa [List.append_assoc] using @Step.mk _ T_odd_mod16_rules [] (suf ++ [.rmark]) _ (by decide : { lhs := [.lmark, .d1], rhs := [.lmark, .f, .f] } ∈ T_odd_mod16_rules)⟩
      · exact ⟨_, by simpa [List.append_assoc] using @Step.mk _ T_odd_mod16_rules [] (suf ++ [.rmark]) _ (by decide : { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } ∈ T_odd_mod16_rules)⟩
    | cons z zs =>
      obtain ⟨pre', b, hb⟩ := d2_exists_snoc (List.cons_ne_nil z zs)
      have hbb : b = .f ∨ b = .t := hpre b (by rw [hb]; simp)
      rcases hbb with rfl | rfl <;> rcases hd with rfl | rfl | rfl
      · exact ⟨_, by simpa [hb, List.append_assoc] using @Step.mk _ T_odd_mod16_rules ([.lmark] ++ pre') (suf ++ [.rmark]) _ (by decide : { lhs := [.f, .d0], rhs := [.d0, .f] } ∈ T_odd_mod16_rules)⟩
      · exact ⟨_, by simpa [hb, List.append_assoc] using @Step.mk _ T_odd_mod16_rules ([.lmark] ++ pre') (suf ++ [.rmark]) _ (by decide : { lhs := [.f, .d1], rhs := [.d0, .t] } ∈ T_odd_mod16_rules)⟩
      · exact ⟨_, by simpa [hb, List.append_assoc] using @Step.mk _ T_odd_mod16_rules ([.lmark] ++ pre') (suf ++ [.rmark]) _ (by decide : { lhs := [.f, .d2], rhs := [.d1, .f] } ∈ T_odd_mod16_rules)⟩
      · exact ⟨_, by simpa [hb, List.append_assoc] using @Step.mk _ T_odd_mod16_rules ([.lmark] ++ pre') (suf ++ [.rmark]) _ (by decide : { lhs := [.t, .d0], rhs := [.d1, .t] } ∈ T_odd_mod16_rules)⟩
      · exact ⟨_, by simpa [hb, List.append_assoc] using @Step.mk _ T_odd_mod16_rules ([.lmark] ++ pre') (suf ++ [.rmark]) _ (by decide : { lhs := [.t, .d1], rhs := [.d2, .f] } ∈ T_odd_mod16_rules)⟩
      · exact ⟨_, by simpa [hb, List.append_assoc] using @Step.mk _ T_odd_mod16_rules ([.lmark] ++ pre') (suf ++ [.rmark]) _ (by decide : { lhs := [.t, .d2], rhs := [.d2, .t] } ∈ T_odd_mod16_rules)⟩

private theorem odd_core_of_pos (n : Nat) (hn : 1 ≤ n) :
    ∃ k m : Nat, iterT k n = 2 * m + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n / 2, by simp [iterT]; omega⟩
    · have hdiv : n / 2 < n := Nat.div_lt_self hn (by decide)
      have hpos : 1 ≤ n / 2 := by omega
      obtain ⟨k, m, hk⟩ := ih (n / 2) hdiv hpos
      have ht : T n = n / 2 := d2_T_even_mod (by omega)
      exact ⟨1 + k, m, by rw [d2_iterT_add, show iterT 1 n = n / 2 by simp [iterT, ht], hk]⟩

theorem collatz_of_sn_T_odd_mod16 (hsn : SN T_odd_mod16_rules) : CollatzConjecture := by
  have hwf := (terminatesOn_iff_wf T_odd_mod16_rules Canonical).mp (terminatesOn_of_sn hsn)
  have hodd_reach : ∀ m : Nat, 1 ≤ m → ∃ k : Nat, iterT k (2 * m + 1) = 1 := by
    intro m hm
    let s0 := toCanonical m
    have hc0 : Canonical s0 := canonical_toCanonical m
    have hacc0 : Acc (fun t s => ∃ r0, Canonical r0 ∧ Steps T_odd_mod16_rules r0 s ∧ Step T_odd_mod16_rules s t) s0 :=
      hwf.apply s0
    have hrec : ∀ s, Acc (fun t s => ∃ r0, Canonical r0 ∧ Steps T_odd_mod16_rules r0 s ∧ Step T_odd_mod16_rules s t) s →
        Canonical s → Steps T_odd_mod16_rules s0 s → ∃ k : Nat, iterT k (Val16 s) = 1 := by
      intro s hacc
      induction hacc with
      | intro s _ ih =>
        intro hc hs
        by_cases hle : Val16 s ≤ 5
        · -- Since s is canonical, Val16 s is odd and >= 3, so Val16 s = 3 or Val16 s = 5
          rcases hc with ⟨mid, hmid, hs_eq⟩
          have h35 : Val16 s = 3 ∨ Val16 s = 5 := by
            rw [hs_eq] at hle ⊢
            have hval_mid : evalFrom16 (Sym.lmark :: mid ++ [Sym.rmark]) 1 = 2 * evalFrom16 mid 1 + 1 := by
              change evalFrom16 (([Sym.lmark] ++ mid) ++ [Sym.rmark]) 1 = 2 * evalFrom16 mid 1 + 1
              rw [evalFrom16_append, evalFrom16_append]
              simp [evalFrom16, evalSym16, evalSym]
            change evalFrom16 (Sym.lmark :: mid ++ [Sym.rmark]) 1 ≤ 5 at hle
            change evalFrom16 (Sym.lmark :: mid ++ [Sym.rmark]) 1 = 3 ∨
                   evalFrom16 (Sym.lmark :: mid ++ [Sym.rmark]) 1 = 5
            rw [hval_mid] at hle ⊢
            have hv := evalFrom16_ge_one mid (x := 1) (by decide)
            omega
          rcases h35 with h3 | h5
          · rw [h3]; exact ⟨5, by decide⟩
          · rw [h5]; exact ⟨4, by decide⟩
        · have hgt : 5 < Val16 s := by omega
          obtain ⟨t, ht⟩ := canonical_progress_T_odd_mod16 hc hgt
          have hc' := canonical_step_T_odd_mod16 hc ht
          obtain ⟨k', hk'⟩ := ih t ⟨s0, hc0, hs, ht⟩ hc' (Steps.tail hs ht)
          obtain ⟨p, q, r, hr, h1, h2⟩ := step_iff.mp ht
          simp only [T_odd_mod16_rules, T_odd_mod16_weak_rules, List.mem_append] at hr
          rcases hr with hr6 | (hrd | hrx)
          · have hd : Step D16_rules s t := by
              rw [h1, h2]
              exact Step.mk p q r (by simp [D16_rules, hr6])
            exact (val16_step_D16 hc hd).2 ⟨k', hk'⟩
          · have hd : Step D16_rules s t := by
              rw [h1, h2]
              exact Step.mk p q r (by simp [D16_rules, hrd])
            exact (val16_step_D16 hc hd).2 ⟨k', hk'⟩
          · have hx : Step X_rules s t := by rw [h1, h2]; exact Step.mk p q r hrx
            rw [val16_step_X hx] at hk'
            exact ⟨k', hk'⟩
    have hres := hrec s0 hacc0 hc0 (Steps.refl s0)
    rwa [val16_toCanonical m hm] at hres
  intro n hn
  obtain ⟨k0, m, hk0⟩ := odd_core_of_pos n hn
  cases m with
  | zero => exact ⟨k0, by simpa using hk0⟩
  | succ m' =>
    obtain ⟨k1, hk1⟩ := hodd_reach (m' + 1) (Nat.succ_pos m')
    exact ⟨k0 + k1, by rw [d2_iterT_add, hk0, hk1]⟩

/-! ## 4. Track D3 Generalized Family Certificates -/



def D3_G_T_sc3_2_rules : SRS Sym := [
    { lhs := [Sym.d2, Sym.rmark], rhs := [Sym.rmark] },
    { lhs := [Sym.d0, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.d2, Sym.f, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.d0, Sym.t, Sym.rmark], rhs := [Sym.d0, Sym.d2, Sym.rmark] },
    { lhs := [Sym.d1, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

def D3_G_T_sc3_2_cert_0 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | Sym.t => ([[(some 1), none], [(some 0), (some 1)]], [none, none])
      | Sym.d0 => ([[(some 0), (some 1)], [none, (some 2)]], [none, none])
      | Sym.d1 => ([[(some 0), (some 1)], [none, (some 2)]], [none, none])
      | Sym.d2 => ([[(some 1), (some 0)], [none, (some 2)]], [none, none])
      | Sym.lmark => ([[(some 0), none], [(some 0), none]], [none, none])
      | Sym.rmark => ([[(some 0), none], [none, none]], [none, none])

def D3_G_T_sc3_2_T_0 : SRS Sym := [
    { lhs := [Sym.d2, Sym.rmark], rhs := [Sym.rmark] }
  ]
def D3_G_T_sc3_2_R_1 : SRS Sym := [
    { lhs := [Sym.d0, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.d2, Sym.f, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.d0, Sym.t, Sym.rmark], rhs := [Sym.d0, Sym.d2, Sym.rmark] },
    { lhs := [Sym.d1, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem D3_G_T_sc3_2_step_0_rel : RelSN D3_G_T_sc3_2_T_0 D3_G_T_sc3_2_R_1 := by
  apply relSN_rev_iff.mp
  exact arctic_matrix_rel_sound D3_G_T_sc3_2_cert_0 allSyms (srsRev D3_G_T_sc3_2_T_0) (srsRev D3_G_T_sc3_2_R_1) allSyms_complete (by decide)

def D3_G_T_sc3_2_cert_1 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 0), none], [(some 0), (some 1)]], [none, none])
      | Sym.t => ([[(some 1), none], [none, (some 1)]], [none, none])
      | Sym.d0 => ([[(some 0), (some 1)], [(some 0), (some 2)]], [none, none])
      | Sym.d1 => ([[(some 0), (some 1)], [(some 0), (some 2)]], [none, none])
      | Sym.d2 => ([[(some 0), (some 0)], [none, (some 2)]], [none, none])
      | Sym.lmark => ([[(some 0), none], [(some 1), none]], [none, none])
      | Sym.rmark => ([[(some 0), none], [none, none]], [none, none])

def D3_G_T_sc3_2_T_1 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d0], rhs := [Sym.lmark, Sym.t] }
  ]
def D3_G_T_sc3_2_R_2 : SRS Sym := [
    { lhs := [Sym.d0, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.d2, Sym.f, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.d0, Sym.t, Sym.rmark], rhs := [Sym.d0, Sym.d2, Sym.rmark] },
    { lhs := [Sym.d1, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] },
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]

theorem D3_G_T_sc3_2_step_1_rel : RelSN D3_G_T_sc3_2_T_1 D3_G_T_sc3_2_R_2 := by
  apply relSN_rev_iff.mp
  exact arctic_matrix_rel_sound D3_G_T_sc3_2_cert_1 allSyms (srsRev D3_G_T_sc3_2_T_1) (srsRev D3_G_T_sc3_2_R_2) allSyms_complete (by decide)

def D3_G_T_sc3_2_cert_2 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[1, 0], [0, 0]], [0, 0])
      | Sym.t => ([[1, 0], [0, 0]], [0, 1])
      | Sym.d0 => ([[1, 0], [0, 0]], [0, 0])
      | Sym.d1 => ([[1, 0], [0, 0]], [0, 0])
      | Sym.d2 => ([[1, 0], [0, 0]], [0, 1])
      | Sym.lmark => ([[1, 1], [0, 0]], [0, 0])
      | Sym.rmark => ([[1, 0], [0, 0]], [0, 0])

def D3_G_T_sc3_2_T_2 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d2], rhs := [Sym.lmark, Sym.f, Sym.t] }
  ]
def D3_G_T_sc3_2_R_3 : SRS Sym := [
    { lhs := [Sym.d0, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.d2, Sym.f, Sym.rmark], rhs := [Sym.d2, Sym.rmark] },
    { lhs := [Sym.d0, Sym.t, Sym.rmark], rhs := [Sym.d0, Sym.d2, Sym.rmark] },
    { lhs := [Sym.d1, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem D3_G_T_sc3_2_step_2_rel : RelSN D3_G_T_sc3_2_T_2 D3_G_T_sc3_2_R_3 := by
  exact natural_matrix_rel_sound D3_G_T_sc3_2_cert_2 allSyms D3_G_T_sc3_2_T_2 D3_G_T_sc3_2_R_3 allSyms_complete (by decide)

def D3_G_T_sc3_2_cert_3 : ArcticRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[(some 1), none], [none, (some 0)]], [none, none])
      | Sym.t => ([[(some 1), none], [(some 1), none]], [none, none])
      | Sym.d0 => ([[(some 1), none], [none, none]], [none, none])
      | Sym.d1 => ([[(some 1), (some 0)], [(some 0), (some 0)]], [none, none])
      | Sym.d2 => ([[(some 1), (some 0)], [(some 1), (some 0)]], [none, none])
      | Sym.lmark => ([[(some 0), (some 2)], [none, none]], [none, none])
      | Sym.rmark => ([[(some 0), none], [none, none]], [none, none])

def D3_G_T_sc3_2_T_3 : SRS Sym := [
    { lhs := [Sym.d0, Sym.f, Sym.rmark], rhs := [Sym.d0, Sym.rmark] },
    { lhs := [Sym.d2, Sym.f, Sym.rmark], rhs := [Sym.d2, Sym.rmark] }
  ]
def D3_G_T_sc3_2_R_4 : SRS Sym := [
    { lhs := [Sym.d0, Sym.t, Sym.rmark], rhs := [Sym.d0, Sym.d2, Sym.rmark] },
    { lhs := [Sym.d1, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.d2, Sym.rmark] },
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem D3_G_T_sc3_2_step_3_rel : RelSN D3_G_T_sc3_2_T_3 D3_G_T_sc3_2_R_4 := by
  exact arctic_matrix_rel_sound D3_G_T_sc3_2_cert_3 allSyms D3_G_T_sc3_2_T_3 D3_G_T_sc3_2_R_4 allSyms_complete (by decide)

def D3_G_T_sc3_2_cert_4 : NatRuleCert (Sym) where
  dim := 2
  interp :=
    fun
      | Sym.f => ([[1, 0], [0, 0]], [0, 0])
      | Sym.t => ([[1, 0], [0, 1]], [0, 0])
      | Sym.d0 => ([[1, 1], [0, 0]], [0, 0])
      | Sym.d1 => ([[1, 1], [0, 0]], [0, 0])
      | Sym.d2 => ([[1, 0], [0, 0]], [0, 0])
      | Sym.lmark => ([[1, 0], [0, 0]], [0, 0])
      | Sym.rmark => ([[1, 0], [0, 0]], [0, 1])

def D3_G_T_sc3_2_T_4 : SRS Sym := [
    { lhs := [Sym.d0, Sym.t, Sym.rmark], rhs := [Sym.d0, Sym.d2, Sym.rmark] },
    { lhs := [Sym.d1, Sym.t, Sym.rmark], rhs := [Sym.d1, Sym.d2, Sym.rmark] }
  ]
def D3_G_T_sc3_2_R_5 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] },
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]

theorem D3_G_T_sc3_2_step_4_rel : RelSN D3_G_T_sc3_2_T_4 D3_G_T_sc3_2_R_5 := by
  exact natural_matrix_rel_sound D3_G_T_sc3_2_cert_4 allSyms D3_G_T_sc3_2_T_4 D3_G_T_sc3_2_R_5 allSyms_complete (by decide)

def D3_G_T_sc3_2_cert_5 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[1]], [0])
      | Sym.t => ([[1]], [0])
      | Sym.d0 => ([[1]], [1])
      | Sym.d1 => ([[1]], [1])
      | Sym.d2 => ([[1]], [1])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def D3_G_T_sc3_2_T_5 : SRS Sym := [
    { lhs := [Sym.lmark, Sym.d1], rhs := [Sym.lmark, Sym.f, Sym.f] }
  ]
def D3_G_T_sc3_2_R_6 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]

theorem D3_G_T_sc3_2_step_5_rel : RelSN D3_G_T_sc3_2_T_5 D3_G_T_sc3_2_R_6 := by
  exact natural_matrix_rel_sound D3_G_T_sc3_2_cert_5 allSyms D3_G_T_sc3_2_T_5 D3_G_T_sc3_2_R_6 allSyms_complete (by decide)

def D3_G_T_sc3_2_cert_6 : NatRuleCert (Sym) where
  dim := 1
  interp :=
    fun
      | Sym.f => ([[2]], [0])
      | Sym.t => ([[2]], [0])
      | Sym.d0 => ([[1]], [1])
      | Sym.d1 => ([[1]], [1])
      | Sym.d2 => ([[1]], [1])
      | Sym.lmark => ([[1]], [0])
      | Sym.rmark => ([[1]], [0])

def D3_G_T_sc3_2_T_6 : SRS Sym := [
    { lhs := [Sym.f, Sym.d0], rhs := [Sym.d0, Sym.f] },
    { lhs := [Sym.f, Sym.d1], rhs := [Sym.d0, Sym.t] },
    { lhs := [Sym.f, Sym.d2], rhs := [Sym.d1, Sym.f] },
    { lhs := [Sym.t, Sym.d0], rhs := [Sym.d1, Sym.t] },
    { lhs := [Sym.t, Sym.d1], rhs := [Sym.d2, Sym.f] },
    { lhs := [Sym.t, Sym.d2], rhs := [Sym.d2, Sym.t] }
  ]
def D3_G_T_sc3_2_R_7 : SRS Sym := []

theorem D3_G_T_sc3_2_step_6_rel : RelSN D3_G_T_sc3_2_T_6 D3_G_T_sc3_2_R_7 := by
  exact natural_matrix_rel_sound D3_G_T_sc3_2_cert_6 allSyms D3_G_T_sc3_2_T_6 D3_G_T_sc3_2_R_7 allSyms_complete (by decide)

private theorem D3_G_T_sc3_2_empty_sn : SN D3_G_T_sc3_2_R_7 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step D3_G_T_sc3_2_R_7 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [D3_G_T_sc3_2_R_7] at hr
  exact hno _ _ (hf 0)

theorem D3_G_T_sc3_2_sn_stage_6 : SN D3_G_T_sc3_2_R_6 := by
  exact relSN_rule_removal D3_G_T_sc3_2_step_6_rel (by decide) D3_G_T_sc3_2_empty_sn

theorem D3_G_T_sc3_2_sn_stage_5 : SN D3_G_T_sc3_2_R_5 := by
  exact relSN_rule_removal D3_G_T_sc3_2_step_5_rel (by decide) D3_G_T_sc3_2_sn_stage_6

theorem D3_G_T_sc3_2_sn_stage_4 : SN D3_G_T_sc3_2_R_4 := by
  exact relSN_rule_removal D3_G_T_sc3_2_step_4_rel (by decide) D3_G_T_sc3_2_sn_stage_5

theorem D3_G_T_sc3_2_sn_stage_3 : SN D3_G_T_sc3_2_R_3 := by
  exact relSN_rule_removal D3_G_T_sc3_2_step_3_rel (by decide) D3_G_T_sc3_2_sn_stage_4

theorem D3_G_T_sc3_2_sn_stage_2 : SN D3_G_T_sc3_2_R_2 := by
  exact relSN_rule_removal D3_G_T_sc3_2_step_2_rel (by decide) D3_G_T_sc3_2_sn_stage_3

theorem D3_G_T_sc3_2_sn_stage_1 : SN D3_G_T_sc3_2_R_1 := by
  exact relSN_rule_removal D3_G_T_sc3_2_step_1_rel (by decide) D3_G_T_sc3_2_sn_stage_2

theorem D3_G_T_sc3_2_sn : SN D3_G_T_sc3_2_rules := by
  exact relSN_rule_removal D3_G_T_sc3_2_step_0_rel (by decide) D3_G_T_sc3_2_sn_stage_1





inductive D3_G_T_sc5_1Sym : Type where
  | sym_f
  | sym_t
  | sym_0
  | sym_1
  | sym_2
  | sym_a5_0
  | sym_a5_1
  | sym_a5_2
  | sym_a5_3
  | sym_a5_4
  | sym__
  | sym___11
  deriving DecidableEq, Repr

def D3_G_T_sc5_1_allSyms : List D3_G_T_sc5_1Sym := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_0, D3_G_T_sc5_1Sym.sym_1, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym___11]

theorem D3_G_T_sc5_1_allSyms_complete : ∀ σ : D3_G_T_sc5_1Sym, σ ∈ D3_G_T_sc5_1_allSyms := by
  intro σ
  cases σ <;> simp [D3_G_T_sc5_1_allSyms]

def D3_G_T_sc5_1_rules : SRS D3_G_T_sc5_1Sym := [
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym_0, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym_0, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym_1, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym_1, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_t] }
  ]

def D3_G_T_sc5_1_cert_0 : NatRuleCert (D3_G_T_sc5_1Sym) where
  dim := 1
  interp :=
    fun
      | D3_G_T_sc5_1Sym.sym_f => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_t => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_0 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_1 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_2 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_a5_0 => ([[2]], [0])
      | D3_G_T_sc5_1Sym.sym_a5_1 => ([[2]], [0])
      | D3_G_T_sc5_1Sym.sym_a5_2 => ([[2]], [0])
      | D3_G_T_sc5_1Sym.sym_a5_3 => ([[2]], [0])
      | D3_G_T_sc5_1Sym.sym_a5_4 => ([[2]], [0])
      | D3_G_T_sc5_1Sym.sym__ => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym___11 => ([[1]], [1])

def D3_G_T_sc5_1_T_0 : SRS D3_G_T_sc5_1Sym := [
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym___11] }
  ]
def D3_G_T_sc5_1_R_1 : SRS D3_G_T_sc5_1Sym := [
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym_0, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym_0, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym_1, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym_1, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_t] }
  ]

theorem D3_G_T_sc5_1_step_0_rel : RelSN D3_G_T_sc5_1_T_0 D3_G_T_sc5_1_R_1 := by
  exact natural_matrix_rel_sound D3_G_T_sc5_1_cert_0 D3_G_T_sc5_1_allSyms D3_G_T_sc5_1_T_0 D3_G_T_sc5_1_R_1 D3_G_T_sc5_1_allSyms_complete (by decide)

def D3_G_T_sc5_1_cert_1 : NatRuleCert (D3_G_T_sc5_1Sym) where
  dim := 1
  interp :=
    fun
      | D3_G_T_sc5_1Sym.sym_f => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_t => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_0 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_1 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_2 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_a5_0 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym_a5_1 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym_a5_2 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym_a5_3 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym_a5_4 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym__ => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym___11 => ([[1]], [0])

def D3_G_T_sc5_1_T_1 : SRS D3_G_T_sc5_1Sym := [
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_t] }
  ]
def D3_G_T_sc5_1_R_2 : SRS D3_G_T_sc5_1Sym := [
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym_0, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym_0, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym_1, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym_1, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_t] }
  ]

theorem D3_G_T_sc5_1_step_1_rel : RelSN D3_G_T_sc5_1_T_1 D3_G_T_sc5_1_R_2 := by
  exact natural_matrix_rel_sound D3_G_T_sc5_1_cert_1 D3_G_T_sc5_1_allSyms D3_G_T_sc5_1_T_1 D3_G_T_sc5_1_R_2 D3_G_T_sc5_1_allSyms_complete (by decide)

def D3_G_T_sc5_1_cert_2 : NatRuleCert (D3_G_T_sc5_1Sym) where
  dim := 2
  interp :=
    fun
      | D3_G_T_sc5_1Sym.sym_f => ([[1, 0], [0, 1]], [1, 0])
      | D3_G_T_sc5_1Sym.sym_t => ([[1, 0], [0, 1]], [1, 0])
      | D3_G_T_sc5_1Sym.sym_0 => ([[1, 0], [0, 1]], [0, 2])
      | D3_G_T_sc5_1Sym.sym_1 => ([[1, 0], [0, 1]], [0, 2])
      | D3_G_T_sc5_1Sym.sym_2 => ([[1, 0], [0, 1]], [0, 2])
      | D3_G_T_sc5_1Sym.sym_a5_0 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_T_sc5_1Sym.sym_a5_1 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_T_sc5_1Sym.sym_a5_2 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_T_sc5_1Sym.sym_a5_3 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_T_sc5_1Sym.sym_a5_4 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_T_sc5_1Sym.sym__ => ([[1, 1], [0, 0]], [0, 0])
      | D3_G_T_sc5_1Sym.sym___11 => ([[1, 0], [0, 0]], [0, 0])

def D3_G_T_sc5_1_T_2 : SRS D3_G_T_sc5_1Sym := [
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym___11], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym___11] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_t] }
  ]
def D3_G_T_sc5_1_R_3 : SRS D3_G_T_sc5_1Sym := [
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym_0, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym_0, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym_1, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym_1, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_t] }
  ]

theorem D3_G_T_sc5_1_step_2_rel : RelSN D3_G_T_sc5_1_T_2 D3_G_T_sc5_1_R_3 := by
  exact natural_matrix_rel_sound D3_G_T_sc5_1_cert_2 D3_G_T_sc5_1_allSyms D3_G_T_sc5_1_T_2 D3_G_T_sc5_1_R_3 D3_G_T_sc5_1_allSyms_complete (by decide)

def D3_G_T_sc5_1_cert_3 : NatRuleCert (D3_G_T_sc5_1Sym) where
  dim := 1
  interp :=
    fun
      | D3_G_T_sc5_1Sym.sym_f => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_t => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_0 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym_1 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym_2 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym_a5_0 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_a5_1 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_a5_2 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_a5_3 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_a5_4 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym__ => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym___11 => ([[1]], [0])

def D3_G_T_sc5_1_T_3 : SRS D3_G_T_sc5_1Sym := [
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym__, D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_t] }
  ]
def D3_G_T_sc5_1_R_4 : SRS D3_G_T_sc5_1Sym := [
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym_0, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym_0, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym_1, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym_1, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_t] }
  ]

theorem D3_G_T_sc5_1_step_3_rel : RelSN D3_G_T_sc5_1_T_3 D3_G_T_sc5_1_R_4 := by
  exact natural_matrix_rel_sound D3_G_T_sc5_1_cert_3 D3_G_T_sc5_1_allSyms D3_G_T_sc5_1_T_3 D3_G_T_sc5_1_R_4 D3_G_T_sc5_1_allSyms_complete (by decide)

def D3_G_T_sc5_1_cert_4 : NatRuleCert (D3_G_T_sc5_1Sym) where
  dim := 1
  interp :=
    fun
      | D3_G_T_sc5_1Sym.sym_f => ([[2]], [0])
      | D3_G_T_sc5_1Sym.sym_t => ([[2]], [0])
      | D3_G_T_sc5_1Sym.sym_0 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym_1 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym_2 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym_a5_0 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_a5_1 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_a5_2 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_a5_3 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_a5_4 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym__ => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym___11 => ([[1]], [0])

def D3_G_T_sc5_1_T_4 : SRS D3_G_T_sc5_1Sym := [
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym_0, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym_0, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym_1, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_0], rhs := [D3_G_T_sc5_1Sym.sym_1, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_1], rhs := [D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_2], rhs := [D3_G_T_sc5_1Sym.sym_2, D3_G_T_sc5_1Sym.sym_t] }
  ]
def D3_G_T_sc5_1_R_5 : SRS D3_G_T_sc5_1Sym := [
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_t] }
  ]

theorem D3_G_T_sc5_1_step_4_rel : RelSN D3_G_T_sc5_1_T_4 D3_G_T_sc5_1_R_5 := by
  exact natural_matrix_rel_sound D3_G_T_sc5_1_cert_4 D3_G_T_sc5_1_allSyms D3_G_T_sc5_1_T_4 D3_G_T_sc5_1_R_5 D3_G_T_sc5_1_allSyms_complete (by decide)

def D3_G_T_sc5_1_cert_5 : NatRuleCert (D3_G_T_sc5_1Sym) where
  dim := 1
  interp :=
    fun
      | D3_G_T_sc5_1Sym.sym_f => ([[2]], [0])
      | D3_G_T_sc5_1Sym.sym_t => ([[2]], [0])
      | D3_G_T_sc5_1Sym.sym_0 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_1 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_2 => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym_a5_0 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym_a5_1 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym_a5_2 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym_a5_3 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym_a5_4 => ([[1]], [1])
      | D3_G_T_sc5_1Sym.sym__ => ([[1]], [0])
      | D3_G_T_sc5_1Sym.sym___11 => ([[1]], [0])

def D3_G_T_sc5_1_T_5 : SRS D3_G_T_sc5_1Sym := [
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym_a5_0, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym_a5_1, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_f, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_0], rhs := [D3_G_T_sc5_1Sym.sym_a5_2, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_1], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_2], rhs := [D3_G_T_sc5_1Sym.sym_a5_3, D3_G_T_sc5_1Sym.sym_t] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_3], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_f] },
    { lhs := [D3_G_T_sc5_1Sym.sym_t, D3_G_T_sc5_1Sym.sym_a5_4], rhs := [D3_G_T_sc5_1Sym.sym_a5_4, D3_G_T_sc5_1Sym.sym_t] }
  ]
def D3_G_T_sc5_1_R_6 : SRS D3_G_T_sc5_1Sym := []

theorem D3_G_T_sc5_1_step_5_rel : RelSN D3_G_T_sc5_1_T_5 D3_G_T_sc5_1_R_6 := by
  exact natural_matrix_rel_sound D3_G_T_sc5_1_cert_5 D3_G_T_sc5_1_allSyms D3_G_T_sc5_1_T_5 D3_G_T_sc5_1_R_6 D3_G_T_sc5_1_allSyms_complete (by decide)

private theorem D3_G_T_sc5_1_empty_sn : SN D3_G_T_sc5_1_R_6 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step D3_G_T_sc5_1_R_6 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [D3_G_T_sc5_1_R_6] at hr
  exact hno _ _ (hf 0)

theorem D3_G_T_sc5_1_sn_stage_5 : SN D3_G_T_sc5_1_R_5 := by
  exact relSN_rule_removal D3_G_T_sc5_1_step_5_rel (by decide) D3_G_T_sc5_1_empty_sn

theorem D3_G_T_sc5_1_sn_stage_4 : SN D3_G_T_sc5_1_R_4 := by
  exact relSN_rule_removal D3_G_T_sc5_1_step_4_rel (by decide) D3_G_T_sc5_1_sn_stage_5

theorem D3_G_T_sc5_1_sn_stage_3 : SN D3_G_T_sc5_1_R_3 := by
  exact relSN_rule_removal D3_G_T_sc5_1_step_3_rel (by decide) D3_G_T_sc5_1_sn_stage_4

theorem D3_G_T_sc5_1_sn_stage_2 : SN D3_G_T_sc5_1_R_2 := by
  exact relSN_rule_removal D3_G_T_sc5_1_step_2_rel (by decide) D3_G_T_sc5_1_sn_stage_3

theorem D3_G_T_sc5_1_sn_stage_1 : SN D3_G_T_sc5_1_R_1 := by
  exact relSN_rule_removal D3_G_T_sc5_1_step_1_rel (by decide) D3_G_T_sc5_1_sn_stage_2

theorem D3_G_T_sc5_1_sn : SN D3_G_T_sc5_1_rules := by
  exact relSN_rule_removal D3_G_T_sc5_1_step_0_rel (by decide) D3_G_T_sc5_1_sn_stage_1





inductive D3_G_m4_1_6_1_5Sym : Type where
  | sym_b4_0
  | sym_b4_1
  | sym_b4_2
  | sym_b4_3
  | sym_a6_0
  | sym_a6_1
  | sym_a6_2
  | sym_a6_3
  | sym_a6_4
  | sym_a6_5
  | sym_a5_0
  | sym_a5_1
  | sym_a5_2
  | sym_a5_3
  | sym_a5_4
  | sym__
  | sym___16
  | sym_i
  deriving DecidableEq, Repr

def D3_G_m4_1_6_1_5_allSyms : List D3_G_m4_1_6_1_5Sym := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym___16, D3_G_m4_1_6_1_5Sym.sym_i]

theorem D3_G_m4_1_6_1_5_allSyms_complete : ∀ σ : D3_G_m4_1_6_1_5Sym, σ ∈ D3_G_m4_1_6_1_5_allSyms := by
  intro σ
  cases σ <;> simp [D3_G_m4_1_6_1_5_allSyms]

def D3_G_m4_1_6_1_5_rules : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym___16], rhs := [D3_G_m4_1_6_1_5Sym.sym___16] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym___16], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym___16] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym___16], rhs := [D3_G_m4_1_6_1_5Sym.sym___16] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym___16], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym___16] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_1] }
  ]

def D3_G_m4_1_6_1_5_cert_0 : NatRuleCert (D3_G_m4_1_6_1_5Sym) where
  dim := 1
  interp :=
    fun
      | D3_G_m4_1_6_1_5Sym.sym_b4_0 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_b4_1 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_b4_2 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_b4_3 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a6_0 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a6_1 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a6_2 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a6_3 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a6_4 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a6_5 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_0 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_1 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_2 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_3 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_4 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym__ => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym___16 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_i => ([[1]], [0])

def D3_G_m4_1_6_1_5_T_0 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym___16], rhs := [D3_G_m4_1_6_1_5Sym.sym___16] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym___16], rhs := [D3_G_m4_1_6_1_5Sym.sym___16] }
  ]
def D3_G_m4_1_6_1_5_R_1 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym___16], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym___16] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym___16], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym___16] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_1] }
  ]

theorem D3_G_m4_1_6_1_5_step_0_rel : RelSN D3_G_m4_1_6_1_5_T_0 D3_G_m4_1_6_1_5_R_1 := by
  exact natural_matrix_rel_sound D3_G_m4_1_6_1_5_cert_0 D3_G_m4_1_6_1_5_allSyms D3_G_m4_1_6_1_5_T_0 D3_G_m4_1_6_1_5_R_1 D3_G_m4_1_6_1_5_allSyms_complete (by decide)

def D3_G_m4_1_6_1_5_cert_1 : NatRuleCert (D3_G_m4_1_6_1_5Sym) where
  dim := 2
  interp :=
    fun
      | D3_G_m4_1_6_1_5Sym.sym_b4_0 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_1 => ([[1, 1], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_2 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_3 => ([[1, 1], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_0 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_1 => ([[1, 1], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_2 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_3 => ([[1, 1], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_4 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_5 => ([[1, 1], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_0 => ([[1, 1], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_1 => ([[1, 1], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_2 => ([[1, 0], [0, 1]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_3 => ([[1, 1], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_4 => ([[1, 1], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym__ => ([[1, 1], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym___16 => ([[1, 0], [0, 0]], [0, 1])
      | D3_G_m4_1_6_1_5Sym.sym_i => ([[1, 0], [0, 0]], [0, 0])

def D3_G_m4_1_6_1_5_T_1 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym___16], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym___16] }
  ]
def D3_G_m4_1_6_1_5_R_2 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym___16], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym___16] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_1] }
  ]

theorem D3_G_m4_1_6_1_5_step_1_rel : RelSN D3_G_m4_1_6_1_5_T_1 D3_G_m4_1_6_1_5_R_2 := by
  exact natural_matrix_rel_sound D3_G_m4_1_6_1_5_cert_1 D3_G_m4_1_6_1_5_allSyms D3_G_m4_1_6_1_5_T_1 D3_G_m4_1_6_1_5_R_2 D3_G_m4_1_6_1_5_allSyms_complete (by decide)

def D3_G_m4_1_6_1_5_cert_2 : NatRuleCert (D3_G_m4_1_6_1_5Sym) where
  dim := 1
  interp :=
    fun
      | D3_G_m4_1_6_1_5Sym.sym_b4_0 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_1 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_2 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_3 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_0 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a6_1 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a6_2 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a6_3 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a6_4 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a6_5 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_0 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_1 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_2 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_3 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_4 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym__ => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym___16 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_i => ([[1]], [0])

def D3_G_m4_1_6_1_5_T_2 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_3] }
  ]
def D3_G_m4_1_6_1_5_R_3 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym___16], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym___16] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_1] }
  ]

theorem D3_G_m4_1_6_1_5_step_2_rel : RelSN D3_G_m4_1_6_1_5_T_2 D3_G_m4_1_6_1_5_R_3 := by
  exact natural_matrix_rel_sound D3_G_m4_1_6_1_5_cert_2 D3_G_m4_1_6_1_5_allSyms D3_G_m4_1_6_1_5_T_2 D3_G_m4_1_6_1_5_R_3 D3_G_m4_1_6_1_5_allSyms_complete (by decide)

def D3_G_m4_1_6_1_5_cert_3 : NatRuleCert (D3_G_m4_1_6_1_5Sym) where
  dim := 1
  interp :=
    fun
      | D3_G_m4_1_6_1_5Sym.sym_b4_0 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_b4_1 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_b4_2 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_b4_3 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a6_0 => ([[2]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_1 => ([[2]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_2 => ([[2]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_3 => ([[2]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_4 => ([[2]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_5 => ([[2]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_0 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_1 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_2 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_3 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_4 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym__ => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym___16 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_i => ([[1]], [0])

def D3_G_m4_1_6_1_5_T_3 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_0, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_1, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_2, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_3, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_4, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a6_5], rhs := [D3_G_m4_1_6_1_5Sym.sym_a6_5, D3_G_m4_1_6_1_5Sym.sym_b4_3] }
  ]
def D3_G_m4_1_6_1_5_R_4 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym___16], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym___16] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_1] }
  ]

theorem D3_G_m4_1_6_1_5_step_3_rel : RelSN D3_G_m4_1_6_1_5_T_3 D3_G_m4_1_6_1_5_R_4 := by
  apply relSN_rev_iff.mp
  exact natural_matrix_rel_sound D3_G_m4_1_6_1_5_cert_3 D3_G_m4_1_6_1_5_allSyms (srsRev D3_G_m4_1_6_1_5_T_3) (srsRev D3_G_m4_1_6_1_5_R_4) D3_G_m4_1_6_1_5_allSyms_complete (by decide)

def D3_G_m4_1_6_1_5_cert_4 : NatRuleCert (D3_G_m4_1_6_1_5Sym) where
  dim := 2
  interp :=
    fun
      | D3_G_m4_1_6_1_5Sym.sym_b4_0 => ([[1, 0], [0, 0]], [0, 1])
      | D3_G_m4_1_6_1_5Sym.sym_b4_1 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_2 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_3 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_0 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_1 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_2 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_3 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_4 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_5 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_0 => ([[1, 0], [0, 0]], [0, 1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_1 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_2 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_3 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_4 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym__ => ([[1, 1], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym___16 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_i => ([[1, 0], [0, 0]], [0, 0])

def D3_G_m4_1_6_1_5_T_4 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_1] }
  ]
def D3_G_m4_1_6_1_5_R_5 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym___16], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym___16] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_1] }
  ]

theorem D3_G_m4_1_6_1_5_step_4_rel : RelSN D3_G_m4_1_6_1_5_T_4 D3_G_m4_1_6_1_5_R_5 := by
  exact natural_matrix_rel_sound D3_G_m4_1_6_1_5_cert_4 D3_G_m4_1_6_1_5_allSyms D3_G_m4_1_6_1_5_T_4 D3_G_m4_1_6_1_5_R_5 D3_G_m4_1_6_1_5_allSyms_complete (by decide)

def D3_G_m4_1_6_1_5_cert_5 : NatRuleCert (D3_G_m4_1_6_1_5Sym) where
  dim := 2
  interp :=
    fun
      | D3_G_m4_1_6_1_5Sym.sym_b4_0 => ([[1, 0], [0, 0]], [0, 1])
      | D3_G_m4_1_6_1_5Sym.sym_b4_1 => ([[1, 0], [0, 0]], [0, 1])
      | D3_G_m4_1_6_1_5Sym.sym_b4_2 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_3 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_0 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_1 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_2 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_3 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_4 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_5 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_0 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_1 => ([[1, 0], [0, 0]], [0, 1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_2 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_3 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_4 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym__ => ([[1, 1], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym___16 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_i => ([[1, 0], [0, 0]], [0, 0])

def D3_G_m4_1_6_1_5_T_5 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_2] }
  ]
def D3_G_m4_1_6_1_5_R_6 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym___16], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym___16] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_1] }
  ]

theorem D3_G_m4_1_6_1_5_step_5_rel : RelSN D3_G_m4_1_6_1_5_T_5 D3_G_m4_1_6_1_5_R_6 := by
  exact natural_matrix_rel_sound D3_G_m4_1_6_1_5_cert_5 D3_G_m4_1_6_1_5_allSyms D3_G_m4_1_6_1_5_T_5 D3_G_m4_1_6_1_5_R_6 D3_G_m4_1_6_1_5_allSyms_complete (by decide)

def D3_G_m4_1_6_1_5_cert_6 : NatRuleCert (D3_G_m4_1_6_1_5Sym) where
  dim := 2
  interp :=
    fun
      | D3_G_m4_1_6_1_5Sym.sym_b4_0 => ([[1, 0], [0, 0]], [1, 0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_1 => ([[1, 0], [0, 0]], [1, 2])
      | D3_G_m4_1_6_1_5Sym.sym_b4_2 => ([[1, 0], [0, 0]], [1, 2])
      | D3_G_m4_1_6_1_5Sym.sym_b4_3 => ([[1, 0], [0, 0]], [1, 1])
      | D3_G_m4_1_6_1_5Sym.sym_a6_0 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_1 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_2 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_3 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_4 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_5 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_0 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_1 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_2 => ([[1, 0], [0, 0]], [0, 2])
      | D3_G_m4_1_6_1_5Sym.sym_a5_3 => ([[1, 0], [0, 0]], [0, 1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_4 => ([[1, 0], [0, 0]], [0, 1])
      | D3_G_m4_1_6_1_5Sym.sym__ => ([[1, 1], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym___16 => ([[1, 0], [0, 0]], [0, 0])
      | D3_G_m4_1_6_1_5Sym.sym_i => ([[1, 0], [0, 0]], [0, 0])

def D3_G_m4_1_6_1_5_T_6 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym___16], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym___16] }
  ]
def D3_G_m4_1_6_1_5_R_7 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_1] }
  ]

theorem D3_G_m4_1_6_1_5_step_6_rel : RelSN D3_G_m4_1_6_1_5_T_6 D3_G_m4_1_6_1_5_R_7 := by
  exact natural_matrix_rel_sound D3_G_m4_1_6_1_5_cert_6 D3_G_m4_1_6_1_5_allSyms D3_G_m4_1_6_1_5_T_6 D3_G_m4_1_6_1_5_R_7 D3_G_m4_1_6_1_5_allSyms_complete (by decide)

def D3_G_m4_1_6_1_5_cert_7 : NatRuleCert (D3_G_m4_1_6_1_5Sym) where
  dim := 1
  interp :=
    fun
      | D3_G_m4_1_6_1_5Sym.sym_b4_0 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_1 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_2 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_3 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_0 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_1 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_2 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_3 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_4 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_5 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_0 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_1 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_2 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_3 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_4 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym__ => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym___16 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_i => ([[1]], [0])

def D3_G_m4_1_6_1_5_T_7 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym__, D3_G_m4_1_6_1_5Sym.sym_i, D3_G_m4_1_6_1_5Sym.sym_b4_1] }
  ]
def D3_G_m4_1_6_1_5_R_8 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_3] }
  ]

theorem D3_G_m4_1_6_1_5_step_7_rel : RelSN D3_G_m4_1_6_1_5_T_7 D3_G_m4_1_6_1_5_R_8 := by
  exact natural_matrix_rel_sound D3_G_m4_1_6_1_5_cert_7 D3_G_m4_1_6_1_5_allSyms D3_G_m4_1_6_1_5_T_7 D3_G_m4_1_6_1_5_R_8 D3_G_m4_1_6_1_5_allSyms_complete (by decide)

def D3_G_m4_1_6_1_5_cert_8 : NatRuleCert (D3_G_m4_1_6_1_5Sym) where
  dim := 1
  interp :=
    fun
      | D3_G_m4_1_6_1_5Sym.sym_b4_0 => ([[2]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_1 => ([[2]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_2 => ([[2]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_b4_3 => ([[2]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_0 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_1 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_2 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_3 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_4 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a6_5 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_a5_0 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_1 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_2 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_3 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym_a5_4 => ([[1]], [1])
      | D3_G_m4_1_6_1_5Sym.sym__ => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym___16 => ([[1]], [0])
      | D3_G_m4_1_6_1_5Sym.sym_i => ([[1]], [0])

def D3_G_m4_1_6_1_5_T_8 : SRS D3_G_m4_1_6_1_5Sym := [
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_0, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_0, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_1, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_1, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_2, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_2, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_0], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_3, D3_G_m4_1_6_1_5Sym.sym_b4_3] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_1], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_0] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_2], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_1] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_3], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_2] },
    { lhs := [D3_G_m4_1_6_1_5Sym.sym_b4_3, D3_G_m4_1_6_1_5Sym.sym_a5_4], rhs := [D3_G_m4_1_6_1_5Sym.sym_a5_4, D3_G_m4_1_6_1_5Sym.sym_b4_3] }
  ]
def D3_G_m4_1_6_1_5_R_9 : SRS D3_G_m4_1_6_1_5Sym := []

theorem D3_G_m4_1_6_1_5_step_8_rel : RelSN D3_G_m4_1_6_1_5_T_8 D3_G_m4_1_6_1_5_R_9 := by
  exact natural_matrix_rel_sound D3_G_m4_1_6_1_5_cert_8 D3_G_m4_1_6_1_5_allSyms D3_G_m4_1_6_1_5_T_8 D3_G_m4_1_6_1_5_R_9 D3_G_m4_1_6_1_5_allSyms_complete (by decide)

private theorem D3_G_m4_1_6_1_5_empty_sn : SN D3_G_m4_1_6_1_5_R_9 := by
  intro s0 _ ⟨f, _, hf⟩
  have hno : ∀ a b, Step D3_G_m4_1_6_1_5_R_9 a b → False := fun _ _ ⟨_, _, _, hr⟩ => by simp [D3_G_m4_1_6_1_5_R_9] at hr
  exact hno _ _ (hf 0)

theorem D3_G_m4_1_6_1_5_sn_stage_8 : SN D3_G_m4_1_6_1_5_R_8 := by
  exact relSN_rule_removal D3_G_m4_1_6_1_5_step_8_rel (by decide) D3_G_m4_1_6_1_5_empty_sn

theorem D3_G_m4_1_6_1_5_sn_stage_7 : SN D3_G_m4_1_6_1_5_R_7 := by
  exact relSN_rule_removal D3_G_m4_1_6_1_5_step_7_rel (by decide) D3_G_m4_1_6_1_5_sn_stage_8

theorem D3_G_m4_1_6_1_5_sn_stage_6 : SN D3_G_m4_1_6_1_5_R_6 := by
  exact relSN_rule_removal D3_G_m4_1_6_1_5_step_6_rel (by decide) D3_G_m4_1_6_1_5_sn_stage_7

theorem D3_G_m4_1_6_1_5_sn_stage_5 : SN D3_G_m4_1_6_1_5_R_5 := by
  exact relSN_rule_removal D3_G_m4_1_6_1_5_step_5_rel (by decide) D3_G_m4_1_6_1_5_sn_stage_6

theorem D3_G_m4_1_6_1_5_sn_stage_4 : SN D3_G_m4_1_6_1_5_R_4 := by
  exact relSN_rule_removal D3_G_m4_1_6_1_5_step_4_rel (by decide) D3_G_m4_1_6_1_5_sn_stage_5

theorem D3_G_m4_1_6_1_5_sn_stage_3 : SN D3_G_m4_1_6_1_5_R_3 := by
  exact relSN_rule_removal D3_G_m4_1_6_1_5_step_3_rel (by decide) D3_G_m4_1_6_1_5_sn_stage_4

theorem D3_G_m4_1_6_1_5_sn_stage_2 : SN D3_G_m4_1_6_1_5_R_2 := by
  exact relSN_rule_removal D3_G_m4_1_6_1_5_step_2_rel (by decide) D3_G_m4_1_6_1_5_sn_stage_3

theorem D3_G_m4_1_6_1_5_sn_stage_1 : SN D3_G_m4_1_6_1_5_R_1 := by
  exact relSN_rule_removal D3_G_m4_1_6_1_5_step_1_rel (by decide) D3_G_m4_1_6_1_5_sn_stage_2

theorem D3_G_m4_1_6_1_5_sn : SN D3_G_m4_1_6_1_5_rules := by
  exact relSN_rule_removal D3_G_m4_1_6_1_5_step_0_rel (by decide) D3_G_m4_1_6_1_5_sn_stage_1

/-! ### D3 Clean Aliases & `G_T_sc3_2` Arithmetic Convergence -/

theorem sn_G_T_sc3_2 : SN D3_G_T_sc3_2_rules := D3_G_T_sc3_2_sn
theorem sn_G_T_sc5_1 : SN D3_G_T_sc5_1_rules := D3_G_T_sc5_1_sn
theorem sn_G_m4_1_6_1_5 : SN D3_G_m4_1_6_1_5_rules := D3_G_m4_1_6_1_5_sn

def G_sc3_2_step (n : Nat) : Nat :=
  if n % 3 = 2 then n / 3 else T n

def iterG_sc3_2 : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => G_sc3_2_step (iterG_sc3_2 k n)

def GSc3_2Convergent : Prop :=
  ∀ n : Nat, 1 ≤ n → ∃ k : Nat, iterG_sc3_2 k n ≤ 1

def G_sc5_1_step (n : Nat) : Nat :=
  if n % 5 = 1 then n / 5 else T n

def G_m4_1_6_1_5_step (n : Nat) : Nat :=
  match n % 4 with
  | 0 => n / 4
  | 1 => 6 * (n / 4) + 2
  | 2 => n / 4
  | _ => 5 * (n / 4) + 4

private theorem d3_exists_snoc {α : Type} : ∀ {l : List α}, l ≠ [] → ∃ p x, l = p ++ [x]
  | [], h => False.elim (h rfl)
  | [x], _ => ⟨[], x, rfl⟩
  | a :: b :: t, _ => by
    obtain ⟨p, x, hp⟩ := d3_exists_snoc (List.cons_ne_nil b t)
    exact ⟨a :: p, x, by simp [hp]⟩

private theorem d3_append_singleton_inj {α : Type} {a b : List α} {x y : α}
    (h : a ++ [x] = b ++ [y]) : a = b ∧ x = y := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append] at hr
  injection hr with hxy hrev
  exact ⟨List.reverse_inj.mp hrev, hxy⟩

private def D3IsTernary (x : Sym) : Prop :=
  x = .d0 ∨ x = .d1 ∨ x = .d2

private def D3Good (s : List Sym) : Prop :=
  ∃ (hasF : Bool) (terns : List Sym),
    (∀ x ∈ terns, D3IsTernary x) ∧
    s = .lmark :: (if hasF then [.f] else []) ++ terns ++ [.rmark]

private theorem d3good_canonical {s : List Sym} (hg : D3Good s) : Canonical s := by
  rcases hg with ⟨hasF, terns, hterns, rfl⟩
  refine ⟨(if hasF then [.f] else []) ++ terns, ?_, by simp [List.append_assoc]⟩
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with hf | ht
  · cases hasF <;> simp at hf
    subst hf; exact ⟨by decide, by decide⟩
  · rcases hterns x ht with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem toTernaryAux_d3good (n : Nat) :
    D3Good (.lmark :: toTernaryAux n ++ [.rmark]) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold toTernaryAux
    split
    · exact ⟨false, [], fun _ h => False.elim (List.not_mem_nil _ h), rfl⟩
    · split
      · exact ⟨true, [], fun _ h => False.elim (List.not_mem_nil _ h), rfl⟩
      · obtain ⟨hasF, terns, hterns, h_eq⟩ := ih (n / 3) (by omega)
        have h_eq' : (Sym.lmark :: toTernaryAux (n / 3)) ++ [Sym.rmark] =
            (Sym.lmark :: ((if hasF then [.f] else []) ++ terns)) ++ [Sym.rmark] := by
          simpa [List.append_assoc] using h_eq
        have hfront := (d3_append_singleton_inj h_eq').1
        have h_mid : toTernaryAux (n / 3) = (if hasF then [.f] else []) ++ terns := by
          injection hfront
        let d := match n % 3 with | 0 => Sym.d0 | 1 => Sym.d1 | _ => Sym.d2
        have hd : D3IsTernary d := by
          dsimp [d]
          cases n % 3 with
          | zero => exact Or.inl rfl
          | succ m =>
            cases m with
            | zero => exact Or.inr (Or.inl rfl)
            | succ _ => exact Or.inr (Or.inr rfl)
        refine ⟨hasF, terns ++ [d], ?_, ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with ht | rfl
          · exact hterns x ht
          · exact hd
        · rw [h_mid]
          simp [d, List.append_assoc]
          rfl

private theorem val_toTernaryAux_d3 {n : Nat} (hn : 1 ≤ n) :
    Val (.lmark :: toTernaryAux n ++ [.rmark]) = n := by
  have haux : ∀ m, 1 ≤ m → evalFrom (toTernaryAux m) 1 = m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      unfold toTernaryAux
      split
      · simp [evalFrom]; omega
      · split
        · subst_vars; simp [evalFrom, evalSym]
        · have hm3 : 1 ≤ m / 3 := by omega
          rw [evalFrom_append, ih (m / 3) (by omega) hm3]
          have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2
          · simp [h0, evalFrom, evalSym]; omega
          · simp [h1, evalFrom, evalSym]; omega
          · simp [h2, evalFrom, evalSym]; omega
  simp only [Val, evalFrom_cons, evalSym, evalFrom_append]
  exact haux n hn

private theorem iterG_sc3_2_small {n : Nat} (hn5 : n ≤ 5) :
    ∃ k : Nat, iterG_sc3_2 k n ≤ 1 := by
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩

private theorem d3_val_steps_X {s t : List Sym} (h : Steps X_rules s t) : Val t = Val s := by
  induction h with
  | refl => rfl
  | tail _ hst ih => rw [val_step_X hst, ih]

private theorem d3_push_binary_across_tern_open (pre tern suf : List Sym) (b : Sym)
    (hb : b = .f ∨ b = .t)
    (htern : ∀ x ∈ tern, D3IsTernary x) :
    ∃ (tern' : List Sym) (b' : Sym),
      (b' = .f ∨ b' = .t) ∧
      (∀ x ∈ tern', D3IsTernary x) ∧
      Steps A_rules (.lmark :: pre ++ [b] ++ tern ++ suf)
        (.lmark :: pre ++ tern' ++ [b'] ++ suf) := by
  induction tern generalizing pre b with
  | nil =>
    exact ⟨[], b, hb, fun _ h => False.elim (List.not_mem_nil _ h),
      by simpa [List.append_assoc] using Steps.refl (.lmark :: pre ++ [b] ++ suf)⟩
  | cons d ds ih =>
    have hd := htern d (by simp)
    have hds : ∀ x ∈ ds, D3IsTernary x := fun x hx => htern x (by simp [hx])
    have hswap : ∃ d' b', D3IsTernary d' ∧ (b' = .f ∨ b' = .t) ∧
        ({ lhs := [b, d], rhs := [d', b'] } : Rule Sym) ∈ A_rules := by
      rcases hb with rfl | rfl <;> rcases hd with rfl | rfl | rfl
      · exact ⟨.d0, .f, Or.inl rfl, Or.inl rfl, by decide⟩
      · exact ⟨.d0, .t, Or.inl rfl, Or.inr rfl, by decide⟩
      · exact ⟨.d1, .f, Or.inr (Or.inl rfl), Or.inl rfl, by decide⟩
      · exact ⟨.d1, .t, Or.inr (Or.inl rfl), Or.inr rfl, by decide⟩
      · exact ⟨.d2, .f, Or.inr (Or.inr rfl), Or.inl rfl, by decide⟩
      · exact ⟨.d2, .t, Or.inr (Or.inr rfl), Or.inr rfl, by decide⟩
    rcases hswap with ⟨d', b', hd', hb', hmem⟩
    have hstep1 : Step A_rules
        (.lmark :: pre ++ [b] ++ (d :: ds) ++ suf)
        (.lmark :: (pre ++ [d']) ++ [b'] ++ ds ++ suf) := by
      have h1 : .lmark :: pre ++ [b] ++ (d :: ds) ++ suf =
          (.lmark :: pre) ++ [b, d] ++ (ds ++ suf) := by simp [List.append_assoc]
      have h2 : .lmark :: (pre ++ [d']) ++ [b'] ++ ds ++ suf =
          (.lmark :: pre) ++ [d', b'] ++ (ds ++ suf) := by simp [List.append_assoc]
      rw [h1, h2]
      exact Step.mk (.lmark :: pre) (ds ++ suf) { lhs := [b, d], rhs := [d', b'] } hmem
    obtain ⟨tern', b'', hb'', htern', hrest⟩ := ih (pre ++ [d']) b' hb' hds
    refine ⟨d' :: tern', b'', hb'', ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hd'
      · exact htern' x hx'
    · have hrest' : Steps A_rules
          (.lmark :: (pre ++ [d']) ++ [b'] ++ ds ++ suf)
          (.lmark :: pre ++ (d' :: tern') ++ [b''] ++ suf) := by
        simpa [List.append_assoc] using hrest
      exact Steps.head hstep1 hrest'

private theorem d3_push_binary_prefix (hasF : Bool) (terns : List Sym)
    (htern : ∀ x ∈ terns, D3IsTernary x)
    {x : Sym} (hx_tern : D3IsTernary x)
    (hge : 6 ≤ Val (.lmark :: (if hasF then [.f] else []) ++ terns ++ [x, .rmark])) :
    ∃ (hasF' : Bool) (pre' : List Sym) (b' : Sym),
      (b' = .f ∨ b' = .t) ∧ (∀ z ∈ pre', D3IsTernary z) ∧
      Steps X_rules (.lmark :: (if hasF then [.f] else []) ++ terns ++ [x, .rmark])
        (.lmark :: (if hasF' then [.f] else []) ++ pre' ++ [b', x, .rmark]) := by
  cases hasF
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hge ⊢
    have hne : terns ≠ [] := by
      intro hnil; subst hnil
      rcases hx_tern with rfl | rfl | rfl <;> simp [Val, evalFrom, evalSym] at hge
    cases terns with
    | nil => exact False.elim (hne rfl)
    | cons d ds =>
      have hd := htern d (by simp)
      have hds : ∀ z ∈ ds, D3IsTernary z := fun z hz => htern z (by simp [hz])
      have hexp : ∃ (hasF' : Bool) (b0 : Sym), (b0 = .f ∨ b0 = .t) ∧
          Step B_rules (.lmark :: (d :: ds) ++ [x, .rmark])
            (.lmark :: (if hasF' then [.f] else []) ++ [b0] ++ ds ++ [x, .rmark]) := by
        rcases hd with rfl | rfl | rfl
        · refine ⟨false, .t, Or.inr rfl, ?_⟩
          exact @Step.mk _ B_rules [] (ds ++ [x, .rmark]) { lhs := [.lmark, .d0], rhs := [.lmark, .t] } (by decide)
        · refine ⟨true, .f, Or.inl rfl, ?_⟩
          exact @Step.mk _ B_rules [] (ds ++ [x, .rmark]) { lhs := [.lmark, .d1], rhs := [.lmark, .f, .f] } (by decide)
        · refine ⟨true, .t, Or.inr rfl, ?_⟩
          exact @Step.mk _ B_rules [] (ds ++ [x, .rmark]) { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } (by decide)
      rcases hexp with ⟨hasF', b0, hb0, hstepB⟩
      have hstepX : Step X_rules (.lmark :: (d :: ds) ++ [x, .rmark])
          (.lmark :: (if hasF' then [.f] else []) ++ [b0] ++ ds ++ [x, .rmark]) :=
        Step.mono (fun r hr => List.mem_append_right A_rules hr) hstepB
      obtain ⟨pre', b', hb', hpre', hpushA⟩ :=
        d3_push_binary_across_tern_open (if hasF' then [.f] else []) ds [x, .rmark] b0 hb0 hds
      have hpushA' : Steps A_rules
          (.lmark :: (if hasF' then [.f] else []) ++ [b0] ++ ds ++ [x, .rmark])
          (.lmark :: (if hasF' then [.f] else []) ++ pre' ++ [b', x, .rmark]) := by
        simpa [List.append_assoc] using hpushA
      exact ⟨hasF', pre', b', hb', hpre', Steps.head hstepX
        (Steps.mono (fun r hr => List.mem_append_left B_rules hr) hpushA')⟩
  · simp only [↓reduceIte] at hge ⊢
    obtain ⟨pre', b', hb', hpre', hpushA⟩ :=
      d3_push_binary_across_tern_open [] terns [x, .rmark] .f (Or.inl rfl) htern
    have hpushA' : Steps A_rules
        (.lmark :: [.f] ++ terns ++ [x, .rmark])
        (.lmark :: (if false then [.f] else []) ++ pre' ++ [b', x, .rmark]) := by
      simpa [List.append_assoc] using hpushA
    exact ⟨false, pre', b', hb', hpre', Steps.mono (fun r hr => List.mem_append_left B_rules hr) hpushA'⟩

private theorem d3_X_sub_G : ∀ r ∈ X_rules, r ∈ D3_G_T_sc3_2_rules := by
  intro r hr
  simp only [X_rules, A_rules, B_rules, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide

private theorem exists_step_G_sc3_2_of_ge_six {s : List Sym} (hg : D3Good s) (hv : 6 ≤ Val s) :
    ∃ s', StepsPlus D3_G_T_sc3_2_rules s s' ∧ D3Good s' ∧ Val s' = G_sc3_2_step (Val s) := by
  rcases hg with ⟨hasF, terns, hterns, rfl⟩
  have hne : terns ≠ [] := by
    intro hnil; subst hnil
    cases hasF <;> simp [Val, evalFrom, evalSym] at hv
  obtain ⟨pre, last, hterns_eq⟩ := d3_exists_snoc hne
  have hpre : ∀ z ∈ pre, D3IsTernary z := fun z hz =>
    hterns z (by rw [hterns_eq]; exact List.mem_append_left [last] hz)
  have hlast : D3IsTernary last := hterns last (by rw [hterns_eq]; simp)
  rw [hterns_eq] at hv ⊢
  have hs_assoc : .lmark :: (if hasF then [.f] else []) ++ (pre ++ [last]) ++ [.rmark] =
      .lmark :: (if hasF then [.f] else []) ++ pre ++ [last, .rmark] := by
    simp [List.append_assoc]
  rw [hs_assoc] at hv ⊢
  rcases hlast with rfl | rfl | rfl
  · -- `last = .d0`
    obtain ⟨hasF', pre', b', hb', hpre', hpushX⟩ :=
      d3_push_binary_prefix hasF pre hpre (Or.inl rfl) hv
    have hv_eq := d3_val_steps_X hpushX
    let p_base := .lmark :: (if hasF' then [.f] else []) ++ pre'
    let x := evalFrom p_base 1
    have hG_push : Steps D3_G_T_sc3_2_rules
        (.lmark :: (if hasF then [.f] else []) ++ pre ++ [.d0, .rmark])
        (p_base ++ [b', .d0, .rmark]) := by
      simpa [p_base, List.append_assoc] using Steps.mono d3_X_sub_G hpushX
    have hv_base : Val (p_base ++ [b', .d0, .rmark]) =
        Val (.lmark :: (if hasF then [.f] else []) ++ pre ++ [.d0, .rmark]) := by
      simpa [p_base, List.append_assoc] using hv_eq
    rcases hb' with rfl | rfl
    · have hA : Step D3_G_T_sc3_2_rules (p_base ++ [.f, .d0, .rmark]) (p_base ++ [.d0, .f, .rmark]) := by
        simpa [List.append_assoc] using @Step.mk _ D3_G_T_sc3_2_rules p_base [.rmark] { lhs := [.f, .d0], rhs := [.d0, .f] } (by decide)
      have hDG : Step D3_G_T_sc3_2_rules (p_base ++ [.d0, .f, .rmark]) (p_base ++ [.d0, .rmark]) := by
        simpa [List.append_assoc] using @Step.mk _ D3_G_T_sc3_2_rules p_base [] { lhs := [.d0, .f, .rmark], rhs := [.d0, .rmark] } (by decide)
      refine ⟨p_base ++ [.d0, .rmark], (hG_push.tail hA).tail_to_stepsPlus hDG,
        ⟨hasF', pre' ++ [.d0], fun z hz => ?_, by simp [p_base, List.append_assoc]⟩, ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hp | rfl
        · exact hpre' z hp
        · exact Or.inl rfl
      · have hv1 : Val (p_base ++ [.f, .d0, .rmark]) = 6 * x := by
          simp [Val, evalFrom_append, evalFrom, evalSym, x]; omega
        have hv2 : Val (p_base ++ [.d0, .rmark]) = 3 * x := by
          simp [Val, evalFrom_append, evalFrom, evalSym, x]
        rw [hv2, ← hv_base, hv1]
        unfold G_sc3_2_step
        rw [if_neg (by omega), show 6 * x = 2 * (3 * x) by omega, T_even]
    · have hA : Step D3_G_T_sc3_2_rules (p_base ++ [.t, .d0, .rmark]) (p_base ++ [.d1, .t, .rmark]) := by
        simpa [List.append_assoc] using @Step.mk _ D3_G_T_sc3_2_rules p_base [.rmark] { lhs := [.t, .d0], rhs := [.d1, .t] } (by decide)
      have hDG : Step D3_G_T_sc3_2_rules (p_base ++ [.d1, .t, .rmark]) (p_base ++ [.d1, .d2, .rmark]) := by
        simpa [List.append_assoc] using @Step.mk _ D3_G_T_sc3_2_rules p_base [] { lhs := [.d1, .t, .rmark], rhs := [.d1, .d2, .rmark] } (by decide)
      refine ⟨p_base ++ [.d1, .d2, .rmark], (hG_push.tail hA).tail_to_stepsPlus hDG,
        ⟨hasF', pre' ++ [.d1, .d2], fun z hz => ?_, by simp [p_base, List.append_assoc]⟩, ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hp | rfl | rfl
        · exact hpre' z hp
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · have hv1 : Val (p_base ++ [.t, .d0, .rmark]) = 6 * x + 3 := by
          simp [Val, evalFrom_append, evalFrom, evalSym, x]; omega
        have hv2 : Val (p_base ++ [.d1, .d2, .rmark]) = 9 * x + 5 := by
          simp [Val, evalFrom_append, evalFrom, evalSym, x]; omega
        rw [hv2, ← hv_base, hv1]
        unfold G_sc3_2_step
        rw [if_neg (by omega), show 6 * x + 3 = 2 * (3 * x + 1) + 1 by omega, T_odd]
        omega
  · -- `last = .d1`
    obtain ⟨hasF', pre', b', hb', hpre', hpushX⟩ :=
      d3_push_binary_prefix hasF pre hpre (Or.inr (Or.inl rfl)) hv
    have hv_eq := d3_val_steps_X hpushX
    let p_base := .lmark :: (if hasF' then [.f] else []) ++ pre'
    let x := evalFrom p_base 1
    have hG_push : Steps D3_G_T_sc3_2_rules
        (.lmark :: (if hasF then [.f] else []) ++ pre ++ [.d1, .rmark])
        (p_base ++ [b', .d1, .rmark]) := by
      simpa [p_base, List.append_assoc] using Steps.mono d3_X_sub_G hpushX
    have hv_base : Val (p_base ++ [b', .d1, .rmark]) =
        Val (.lmark :: (if hasF then [.f] else []) ++ pre ++ [.d1, .rmark]) := by
      simpa [p_base, List.append_assoc] using hv_eq
    rcases hb' with rfl | rfl
    · have hA : Step D3_G_T_sc3_2_rules (p_base ++ [.f, .d1, .rmark]) (p_base ++ [.d0, .t, .rmark]) := by
        simpa [List.append_assoc] using @Step.mk _ D3_G_T_sc3_2_rules p_base [.rmark] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide)
      have hDG : Step D3_G_T_sc3_2_rules (p_base ++ [.d0, .t, .rmark]) (p_base ++ [.d0, .d2, .rmark]) := by
        simpa [List.append_assoc] using @Step.mk _ D3_G_T_sc3_2_rules p_base [] { lhs := [.d0, .t, .rmark], rhs := [.d0, .d2, .rmark] } (by decide)
      refine ⟨p_base ++ [.d0, .d2, .rmark], (hG_push.tail hA).tail_to_stepsPlus hDG,
        ⟨hasF', pre' ++ [.d0, .d2], fun z hz => ?_, by simp [p_base, List.append_assoc]⟩, ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hp | rfl | rfl
        · exact hpre' z hp
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      · have hv1 : Val (p_base ++ [.f, .d1, .rmark]) = 6 * x + 1 := by
          simp [Val, evalFrom_append, evalFrom, evalSym, x]; omega
        have hv2 : Val (p_base ++ [.d0, .d2, .rmark]) = 9 * x + 2 := by
          simp [Val, evalFrom_append, evalFrom, evalSym, x]; omega
        rw [hv2, ← hv_base, hv1]
        unfold G_sc3_2_step
        rw [if_neg (by omega), show 6 * x + 1 = 2 * (3 * x) + 1 by omega, T_odd]
        omega
    · have hA : Step D3_G_T_sc3_2_rules (p_base ++ [.t, .d1, .rmark]) (p_base ++ [.d2, .f, .rmark]) := by
        simpa [List.append_assoc] using @Step.mk _ D3_G_T_sc3_2_rules p_base [.rmark] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide)
      have hDG : Step D3_G_T_sc3_2_rules (p_base ++ [.d2, .f, .rmark]) (p_base ++ [.d2, .rmark]) := by
        simpa [List.append_assoc] using @Step.mk _ D3_G_T_sc3_2_rules p_base [] { lhs := [.d2, .f, .rmark], rhs := [.d2, .rmark] } (by decide)
      refine ⟨p_base ++ [.d2, .rmark], (hG_push.tail hA).tail_to_stepsPlus hDG,
        ⟨hasF', pre' ++ [.d2], fun z hz => ?_, by simp [p_base, List.append_assoc]⟩, ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hp | rfl
        · exact hpre' z hp
        · exact Or.inr (Or.inr rfl)
      · have hv1 : Val (p_base ++ [.t, .d1, .rmark]) = 6 * x + 4 := by
          simp [Val, evalFrom_append, evalFrom, evalSym, x]; omega
        have hv2 : Val (p_base ++ [.d2, .rmark]) = 3 * x + 2 := by
          simp [Val, evalFrom_append, evalFrom, evalSym, x]
        rw [hv2, ← hv_base, hv1]
        unfold G_sc3_2_step
        rw [if_neg (by omega), show 6 * x + 4 = 2 * (3 * x + 2) by omega, T_even]
  · -- `last = .d2`
    let p_base := .lmark :: (if hasF then [.f] else []) ++ pre
    let x := evalFrom p_base 1
    have hDG : Step D3_G_T_sc3_2_rules (p_base ++ [.d2, .rmark]) (p_base ++ [.rmark]) := by
      simpa [List.append_assoc] using @Step.mk _ D3_G_T_sc3_2_rules p_base [] { lhs := [.d2, .rmark], rhs := [.rmark] } (by decide)
    refine ⟨p_base ++ [.rmark], StepsPlus.single (by simpa [p_base, List.append_assoc] using hDG),
      ⟨hasF, pre, hpre, by simp [p_base, List.append_assoc]⟩, ?_⟩
    have hv1 : Val (p_base ++ [.d2, .rmark]) = 3 * x + 2 := by
      simp [Val, evalFrom_append, evalFrom, evalSym, x]
    have hv2 : Val (p_base ++ [.rmark]) = x := by
      simp [Val, evalFrom_append, evalFrom, evalSym, x]
    have h_eq : .lmark :: (if hasF then [.f] else []) ++ pre ++ [.d2, .rmark] = p_base ++ [.d2, .rmark] := by
      simp [p_base, List.append_assoc]
    rw [hv2, h_eq, hv1]
    unfold G_sc3_2_step
    rw [if_pos (by omega)]
    omega

private inductive D3StepsPlusFrom {α : Type} (R : SRS α) (s0 : List α) :
    List α → List α → Prop where
  | single {a b : List α} : Steps R s0 a → Step R a b → D3StepsPlusFrom R s0 b a
  | tail {a b c : List α} : D3StepsPlusFrom R s0 b a → Steps R s0 b → Step R b c →
      D3StepsPlusFrom R s0 c a

private theorem d3_stepsPlusFrom_of_stepsPlus {α : Type} {R : SRS α} {s0 a b : List α}
    (hsteps : Steps R s0 a) (hplus : StepsPlus R a b) : D3StepsPlusFrom R s0 b a := by
  induction hplus with
  | single hst => exact D3StepsPlusFrom.single hsteps hst
  | tail h1 hst ih => exact D3StepsPlusFrom.tail ih (hsteps.trans h1.toSteps) hst

private theorem d3_acc_stepsPlusFrom_aux {α : Type} {R : SRS α} {P : List α → Prop}
    {s0 x y : List α} (hs0 : P s0)
    (ih : ∀ z, (∃ r0, P r0 ∧ Steps R r0 x ∧ Step R x z) → Acc (D3StepsPlusFrom R s0) z)
    (hy : D3StepsPlusFrom R s0 y x) :
    Acc (D3StepsPlusFrom R s0) y := by
  induction hy with
  | single hsx hxy => exact ih _ ⟨s0, hs0, hsx, hxy⟩
  | tail _ hsb hby ih_b =>
    cases ih_b ih with
    | intro _ ih' => exact ih' _ (D3StepsPlusFrom.single hsb hby)

private theorem d3_acc_stepsPlusFrom {α : Type} {R : SRS α} {P : List α → Prop}
    {s0 a : List α} (hs0 : P s0)
    (hacc : Acc (fun y x => ∃ r0, P r0 ∧ Steps R r0 x ∧ Step R x y) a) :
    Acc (D3StepsPlusFrom R s0) a := by
  induction hacc with
  | intro x _ ih =>
    exact Acc.intro x (fun y hy => d3_acc_stepsPlusFrom_aux hs0 ih hy)

private theorem d3_steps_of_stepsPlusFrom {α : Type} {R : SRS α} {s0 a b : List α}
    (h : D3StepsPlusFrom R s0 b a) : Steps R s0 b := by
  cases h with
  | single hsx hxy => exact Steps.tail hsx hxy
  | tail _ hsb hby => exact Steps.tail hsb hby

private theorem iterG_sc3_2_succ_right (k n : Nat) :
    iterG_sc3_2 (k + 1) n = iterG_sc3_2 k (G_sc3_2_step n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change G_sc3_2_step (iterG_sc3_2 (k + 1) n) = iterG_sc3_2 (k + 1) (G_sc3_2_step n)
    rw [ih]
    rfl

theorem g_T_sc3_2_convergent_of_sn (hsn : SN D3_G_T_sc3_2_rules) : GSc3_2Convergent := by
  have hwf := (terminatesOn_iff_wf D3_G_T_sc3_2_rules D3Good).mp (terminatesOn_of_sn hsn)
  intro n _hn
  by_cases hn5 : n ≤ 5
  · exact iterG_sc3_2_small hn5
  · let s0 := .lmark :: toTernaryAux n ++ [.rmark]
    have hg0 : D3Good s0 := toTernaryAux_d3good n
    have hacc0 : Acc (D3StepsPlusFrom D3_G_T_sc3_2_rules s0) s0 :=
      d3_acc_stepsPlusFrom hg0 (hwf.apply s0)
    have hrec : ∀ s, Acc (D3StepsPlusFrom D3_G_T_sc3_2_rules s0) s →
        D3Good s → Steps D3_G_T_sc3_2_rules s0 s → ∃ k : Nat, iterG_sc3_2 k (Val s) ≤ 1 := by
      intro s hacc
      induction hacc with
      | intro s _ ih =>
        intro hg hs
        by_cases hs5 : Val s ≤ 5
        · exact iterG_sc3_2_small hs5
        · have hge6 : 6 ≤ Val s := by omega
          obtain ⟨s', hplus, hg', hv'⟩ := exists_step_G_sc3_2_of_ge_six hg hge6
          have hspf : D3StepsPlusFrom D3_G_T_sc3_2_rules s0 s' s :=
            d3_stepsPlusFrom_of_stepsPlus hs hplus
          obtain ⟨k', hk'⟩ := ih s' hspf hg' (d3_steps_of_stepsPlusFrom hspf)
          exact ⟨k' + 1, by rw [iterG_sc3_2_succ_right, ← hv']; exact hk'⟩
    have hres := hrec s0 hacc0 hg0 (Steps.refl s0)
    have hn1 : 1 ≤ n := by omega
    rwa [val_toTernaryAux_d3 hn1] at hres

theorem g_T_sc3_2_convergent : GSc3_2Convergent :=
  g_T_sc3_2_convergent_of_sn D3_G_T_sc3_2_sn

/-! ## 6. Track F Theorem-Level Obstruction (`No-Go #7`) -/

def maxEntryList : List AN → Nat
  | [] => 0
  | none :: xs => maxEntryList xs
  | some k :: xs => max k (maxEntryList xs)

def maxEntryMat : List (List AN) → Nat
  | [] => 0
  | row :: rows => max (maxEntryList row) (maxEntryMat rows)

def maxEntry {Sym : Type} (cert : ArcticRuleCert Sym) (syms : List Sym) : Nat :=
  syms.foldl (fun acc σ => max acc (maxEntryMat (cert.interp σ).1)) 0

private theorem maxEntryList_bound {xs : List AN} {k : Nat} (hk : some k ∈ xs) :
    k ≤ maxEntryList xs := by
  induction xs with
  | nil => cases hk
  | cons x xs ih =>
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hmem
    · simp only [maxEntryList]
      exact Nat.le_max_left _ _
    · cases x with
      | none => exact ih hmem
      | some m =>
        simp only [maxEntryList]
        exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

private theorem maxEntryMat_bound {M : List (List AN)} {row : List AN} {k : Nat}
    (hrow : row ∈ M) (hk : some k ∈ row) :
    k ≤ maxEntryMat M := by
  induction M with
  | nil => cases hrow
  | cons r rs ih =>
    simp only [List.mem_cons] at hrow
    rcases hrow with rfl | hmem
    · exact Nat.le_trans (maxEntryList_bound hk) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

private theorem foldl_max_ge_init {α : Type} (f : α → Nat) (xs : List α) (acc : Nat) :
    acc ≤ xs.foldl (fun a x => max a (f x)) acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left acc (f x)) (ih (max acc (f x)))

private theorem foldl_max_bound {α : Type} (f : α → Nat) {xs : List α} {x : α} (hx : x ∈ xs)
    (acc : Nat) : f x ≤ xs.foldl (fun a y => max a (f y)) acc := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldl_cons]
    rcases hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right acc (f x)) (foldl_max_ge_init f ys _)
    · exact ih hmem (max acc (f y))

private theorem maxEntry_bound {Sym : Type} (cert : ArcticRuleCert Sym) {syms : List Sym}
    {σ : Sym} (hσ : σ ∈ syms) {row : List AN} {k : Nat}
    (hrow : row ∈ (cert.interp σ).1) (hk : some k ∈ row) :
    k ≤ maxEntry cert syms :=
  Nat.le_trans (maxEntryMat_bound hrow hk) (foldl_max_bound (fun s => maxEntryMat (cert.interp s).1) hσ 0)

private theorem aDotProd_bound (M B : Nat) (r y : List AN)
    (hr : ∀ k, some k ∈ r → k ≤ M) (hy : ∀ k, some k ∈ y → k ≤ B) :
    ∀ k, aDotProd r y = some k → k ≤ M + B := by
  induction r generalizing y with
  | nil => simp [aDotProd]
  | cons a as ih =>
    cases y with
    | nil => simp [aDotProd]
    | cons b bs =>
      intro k hk
      simp only [aDotProd] at hk
      have has : ∀ k', some k' ∈ as → k' ≤ M := fun k' h => hr k' (by simp [h])
      have hbs : ∀ k', some k' ∈ bs → k' ≤ B := fun k' h => hy k' (by simp [h])
      have ih_bs := ih bs has hbs
      cases h1 : aMul a b with
      | none =>
        rw [h1] at hk
        cases h2 : aDotProd as bs with
        | none => rw [h2] at hk; simp [aAdd] at hk
        | some v =>
          rw [h2] at hk
          simp only [aAdd, Option.some.injEq] at hk
          subst hk
          exact Nat.le_trans (ih_bs v h2) (by omega)
      | some u =>
        have hu_le : u ≤ M + B := by
          cases a with
          | none => simp [aMul] at h1
          | some av =>
            cases b with
            | none => simp [aMul] at h1
            | some bv =>
              simp only [aMul, Option.some.injEq] at h1
              subst h1
              exact Nat.add_le_add (hr av (by simp)) (hy bv (by simp))
        rw [h1] at hk
        cases h2 : aDotProd as bs with
        | none =>
          rw [h2] at hk
          simp only [aAdd, Option.some.injEq] at hk
          subst hk
          exact hu_le
        | some v =>
          rw [h2] at hk
          simp only [aAdd, Option.some.injEq] at hk
          subst hk
          exact Nat.max_le.mpr ⟨hu_le, ih_bs v h2⟩

private theorem aMatVecMul_bound (M B : Nat) (mat : List (List AN)) (y : List AN)
    (hmat : ∀ row ∈ mat, ∀ k, some k ∈ row → k ≤ M)
    (hy : ∀ k, some k ∈ y → k ≤ B) :
    ∀ k, some k ∈ aMatVecMul mat y → k ≤ M + B := by
  intro k hk
  simp only [aMatVecMul, List.mem_map] at hk
  obtain ⟨row, hrow, hdot⟩ := hk
  exact aDotProd_bound M B row y (hmat row hrow) hy k hdot

private theorem evalArcticStr_entry_bound {Sym : Type} (cert : ArcticRuleCert Sym) (syms : List Sym)
    (h_all : ∀ σ : Sym, σ ∈ syms)
    (hnone : ∀ σ : Sym, ∀ x ∈ (cert.interp σ).2, x.isNone = true)
    (hlen_eq : ∀ σ : Sym, (cert.interp σ).1.length = (cert.interp σ).2.length)
    (s : List Sym) :
    ∀ k, some k ∈ evalArcticStr cert s (arcticStartVec cert.dim) →
      k ≤ maxEntry cert syms * s.length := by
  induction s with
  | nil =>
    intro k hk
    simp only [evalArcticStr, List.foldr_nil, arcticStartVec, aZeroVec, List.mem_cons,
      List.mem_replicate] at hk
    rcases hk with h0 | ⟨_, hnone_eq⟩
    · injection h0 with hk0
      simp [hk0]
    · cases hnone_eq
  | cons σ rest ih =>
    intro k hk
    simp only [evalArcticStr, List.foldr_cons, applyArcticAffine] at hk
    have hadd_none : ∀ u v : List AN, (∀ x ∈ v, x.isNone = true) → u.length = v.length →
        aVecAdd u v = u := by
      intro u v hv huv
      induction u generalizing v with
      | nil => rfl
      | cons a as iha =>
        cases v with
        | nil => simp at huv
        | cons b bs =>
          have hb : b = none := by
            cases b with
            | none => rfl
            | some z =>
              have hf := hv (some z) (by simp)
              simp at hf
          subst hb
          have huv' : as.length = bs.length := by simp at huv; omega
          cases a <;> simp [aVecAdd, aAdd, iha bs (fun x hx => hv x (by simp [hx])) huv']
    have hlen_mul : (aMatVecMul (cert.interp σ).1
        (List.foldr (fun s acc => aVecAdd (aMatVecMul (cert.interp s).1 acc) (cert.interp s).2)
          (arcticStartVec cert.dim) rest)).length =
        (cert.interp σ).2.length := by
      simp [aMatVecMul, hlen_eq σ]
    rw [hadd_none _ _ (hnone σ) hlen_mul] at hk
    have hmat : ∀ row ∈ (cert.interp σ).1, ∀ m, some m ∈ row → m ≤ maxEntry cert syms :=
      fun row hrow m hm => maxEntry_bound cert (h_all σ) hrow hm
    have hk_le := aMatVecMul_bound (maxEntry cert syms) (maxEntry cert syms * rest.length)
      (cert.interp σ).1 (evalArcticStr cert rest (arcticStartVec cert.dim)) hmat ih k hk
    simpa [List.length_cons, Nat.mul_succ, Nat.add_comm] using hk_le

private theorem evalArcticStr_headRank_bound {Sym : Type} (cert : ArcticRuleCert Sym) (syms : List Sym)
    (h_all : ∀ σ : Sym, σ ∈ syms)
    (hnone : ∀ σ : Sym, ∀ x ∈ (cert.interp σ).2, x.isNone = true)
    (hlen_eq : ∀ σ : Sym, (cert.interp σ).1.length = (cert.interp σ).2.length)
    (s : List Sym) :
    aHeadRank (evalArcticStr cert s (arcticStartVec cert.dim)) ≤ maxEntry cert syms * s.length + 1 := by
  cases h : evalArcticStr cert s (arcticStartVec cert.dim) with
  | nil => simp [aHeadRank]
  | cons a rest =>
    cases a with
    | none => simp [aHeadRank, anRank]
    | some k =>
      have hk := evalArcticStr_entry_bound cert syms h_all hnone hlen_eq s k (by rw [h]; simp)
      simp only [aHeadRank, anRank]
      omega

-- Local arithmetic helpers for `Step R s t → aHeadRank (eval s') < aHeadRank (eval s)`
private theorem f_aAdd_assoc (a b c : AN) : aAdd (aAdd a b) c = aAdd a (aAdd b c) := by
  cases a <;> cases b <;> cases c <;> simp [aAdd, Nat.max_assoc]

private theorem f_aAdd_comm (a b : AN) : aAdd a b = aAdd b a := by
  cases a <;> cases b <;> simp [aAdd, Nat.max_comm]

private theorem f_aMul_add_distrib_left (a b c : AN) :
    aMul a (aAdd b c) = aAdd (aMul a b) (aMul a c) := by
  cases a <;> cases b <;> cases c <;> simp [aMul, aAdd] <;> omega

private theorem f_aMul_add_distrib_right (a b c : AN) :
    aMul (aAdd a b) c = aAdd (aMul a c) (aMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [aMul, aAdd] <;> omega

private theorem f_aMul_assoc (a b c : AN) : aMul (aMul a b) c = aMul a (aMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [aMul, Nat.add_assoc]

private theorem f_aVecAdd_length {u v : List AN} {d : Nat}
    (hu : u.length = d) (hv : v.length = d) : (aVecAdd u v).length = d := by
  induction u generalizing v d with
  | nil =>
    cases v with
    | nil => simpa [aVecAdd] using hu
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
        simp [aVecAdd, ih hu' hv']

private theorem f_aRowMatMul_length (d : Nat) (r : List AN) (B : List (List AN))
    (hB : ∀ row ∈ B, row.length = d) : (aRowMatMul d r B).length = d := by
  induction r generalizing B with
  | nil => simp [aRowMatMul, aZeroVec]
  | cons c cs ih =>
    cases B with
    | nil => simp [aRowMatMul, aZeroVec]
    | cons row rows =>
      simp only [aRowMatMul]
      apply f_aVecAdd_length
      · simp [aScaleVec]; exact hB row (by simp)
      · exact ih rows (fun r' hr' => hB r' (by simp [hr']))

private theorem f_aDotProd_aVecAdd_left {u w x : List AN} (huw : u.length = w.length) :
    aDotProd (aVecAdd u w) x = aAdd (aDotProd u x) (aDotProd w x) := by
  induction u generalizing w x with
  | nil =>
    cases w with
    | nil => simp [aVecAdd, aDotProd, aAdd]
    | cons _ _ => simp at huw
  | cons a as ih =>
    cases w with
    | nil => simp at huw
    | cons b bs =>
      cases x with
      | nil => simp [aVecAdd, aDotProd, aAdd]
      | cons c cs =>
        have huw' : as.length = bs.length := by simp at huw; omega
        simp only [aVecAdd, aDotProd, ih huw', f_aMul_add_distrib_right]
        rw [f_aAdd_assoc, f_aAdd_assoc]
        congr 1
        rw [← f_aAdd_assoc, f_aAdd_comm (aMul b c), f_aAdd_assoc]

private theorem f_aDotProd_aVecAdd_right {r u w : List AN} (huw : u.length = w.length) :
    aDotProd r (aVecAdd u w) = aAdd (aDotProd r u) (aDotProd r w) := by
  induction r generalizing u w with
  | nil => simp [aDotProd, aAdd]
  | cons a as ih =>
    cases u with
    | nil =>
      cases w with
      | nil => simp [aVecAdd, aDotProd, aAdd]
      | cons _ _ => simp at huw
    | cons b bs =>
      cases w with
      | nil => simp at huw
      | cons c cs =>
        have huw' : bs.length = cs.length := by simp at huw; omega
        simp only [aVecAdd, aDotProd, ih huw', f_aMul_add_distrib_left]
        rw [f_aAdd_assoc, f_aAdd_assoc]
        congr 1
        rw [← f_aAdd_assoc, f_aAdd_comm (aMul a c), f_aAdd_assoc]

private theorem f_aDotProd_aScaleVec (c : AN) (r x : List AN) :
    aDotProd (aScaleVec c r) x = aMul c (aDotProd r x) := by
  induction r generalizing x with
  | nil => simp [aScaleVec, aDotProd, aMul]
  | cons a as ih =>
    cases x with
    | nil => simp [aScaleVec, aDotProd, aMul]
    | cons b bs =>
      simp only [aScaleVec, List.map_cons, aDotProd]
      rw [← aScaleVec, ih bs, f_aMul_add_distrib_left, f_aMul_assoc]

private theorem f_aVecAdd_assoc (u v w : List AN) :
    aVecAdd (aVecAdd u v) w = aVecAdd u (aVecAdd v w) := by
  induction u generalizing v w with
  | nil => simp [aVecAdd]
  | cons a as ih =>
    cases v with
    | nil => simp [aVecAdd]
    | cons b bs =>
      cases w with
      | nil => simp [aVecAdd]
      | cons c cs => simp [aVecAdd, f_aAdd_assoc, ih bs cs]

private theorem f_aMatVecMul_vecAdd {M : List (List AN)} {u w : List AN}
    (huw : u.length = w.length) :
    aMatVecMul M (aVecAdd u w) = aVecAdd (aMatVecMul M u) (aMatVecMul M w) := by
  induction M with
  | nil => simp [aMatVecMul, aVecAdd]
  | cons row rows ih =>
    change aDotProd row (aVecAdd u w) :: aMatVecMul rows (aVecAdd u w) =
      aAdd (aDotProd row u) (aDotProd row w) :: aVecAdd (aMatVecMul rows u) (aMatVecMul rows w)
    rw [f_aDotProd_aVecAdd_right huw, ih]

private theorem f_aDotProd_zeroVec (d : Nat) (x : List AN) : aDotProd (aZeroVec d) x = none := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    cases x with
    | nil => rfl
    | cons _ as =>
      change aAdd (aMul none _) (aDotProd (aZeroVec d) as) = none
      rw [ih as]; simp [aMul, aAdd]

private theorem f_aDotProd_rowMatMul (d : Nat) (row : List AN) (B : List (List AN)) (x : List AN)
    (hB : ∀ r ∈ B, r.length = d) :
    aDotProd (aRowMatMul d row B) x = aDotProd row (aMatVecMul B x) := by
  induction row generalizing B with
  | nil => simp [aRowMatMul, f_aDotProd_zeroVec, aDotProd]
  | cons c cs ihc =>
    cases B with
    | nil => simp [aRowMatMul, f_aDotProd_zeroVec, aMatVecMul, aDotProd]
    | cons r0 rs =>
      simp only [aRowMatMul, aMatVecMul, List.map_cons, aDotProd]
      have hlen : (aScaleVec c r0).length = (aRowMatMul d cs rs).length := by
        simp [aScaleVec, hB r0 (by simp), f_aRowMatMul_length d cs rs (fun r' hr' => hB r' (by simp [hr']))]
      rw [f_aDotProd_aVecAdd_left hlen, f_aDotProd_aScaleVec, ihc rs (fun r' hr' => hB r' (by simp [hr']))]
      rfl

private theorem f_aMatVecMul_matMul (d : Nat) (A B : List (List AN)) (x : List AN)
    (hB : ∀ row ∈ B, row.length = d) :
    aMatVecMul (aMatMul d A B) x = aMatVecMul A (aMatVecMul B x) := by
  induction A with
  | nil => simp [aMatMul, aMatVecMul]
  | cons row rows ih =>
    change aDotProd (aRowMatMul d row B) x :: aMatVecMul (aMatMul d rows B) x =
      aDotProd row (aMatVecMul B x) :: aMatVecMul rows (aMatVecMul B x)
    rw [f_aDotProd_rowMatMul d row B x hB, ih]

private theorem f_aMatVecMul_idMat (d : Nat) (x : List AN) (hx : x.length = d) :
    aMatVecMul (aIdMat d) x = x := by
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
      simp only [aIdMat, aMatVecMul, List.map_cons, List.map_map, Function.comp_def]
      congr 1
      · simp only [aDotProd, f_aDotProd_zeroVec]
        cases a <;> simp [aMul, aAdd]
      · have : (List.map (fun x => aDotProd (none :: x) (a :: as)) (aIdMat d)) =
            aMatVecMul (aIdMat d) as := by
          simp [aMatVecMul, aDotProd, aMul, aAdd]
        rw [this]
        exact ih as hx'

private theorem f_aVecAdd_zeroVec_right (u : List AN) : aVecAdd u (aZeroVec u.length) = u := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    change aVecAdd (a :: as) (none :: aZeroVec as.length) = a :: as
    simp only [aVecAdd, ih]
    cases a <;> simp [aAdd]

private theorem f_shapeArctic_eval {Sym : Type} (cert : ArcticRuleCert Sym)
    (hshape : ∀ σ : Sym, checkShapeArctic cert.dim (cert.interp σ).1 (cert.interp σ).2 = true)
    (s : List Sym) :
    checkShapeArctic cert.dim (evalArcticAffine cert s).1 (evalArcticAffine cert s).2 = true := by
  have hshape_prop : ∀ d M v, checkShapeArctic d M v = true ↔
      M.length = d ∧ (∀ r ∈ M, r.length = d) ∧ v.length = d := by
    intro d M v
    unfold checkShapeArctic
    simp [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, and_assoc]
  match s with
  | [] =>
    rw [hshape_prop]
    simp only [evalArcticAffine, aZeroVec, List.length_replicate, and_true]
    clear hshape
    induction cert.dim with
    | zero => simp [aIdMat]
    | succ d ih =>
      refine ⟨by simp [aIdMat, ih.1], fun r hr => ?_⟩
      simp only [aIdMat, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨r', hr', rfl⟩
      · simp [aZeroVec]
      · simp [ih.2 r' hr']
  | [σ] => exact hshape σ
  | σ :: τ :: rest =>
    have h1 := (hshape_prop _ _ _).mp (hshape σ)
    have h2 := (hshape_prop _ _ _).mp (f_shapeArctic_eval cert hshape (τ :: rest))
    rw [hshape_prop]
    simp only [evalArcticAffine, composeArcticAffine]
    refine ⟨by simp [aMatMul, h1.1], fun r hr => ?_, ?_⟩
    · simp only [aMatMul, List.mem_map] at hr
      rcases hr with ⟨row, _, rfl⟩
      exact f_aRowMatMul_length cert.dim row _ h2.2.1
    · exact f_aVecAdd_length (by simp [aMatVecMul, h1.1]) h1.2.2

private theorem f_applyArcticAffine_eval {Sym : Type} (cert : ArcticRuleCert Sym)
    (hshape : ∀ σ : Sym, checkShapeArctic cert.dim (cert.interp σ).1 (cert.interp σ).2 = true)
    (s : List Sym) {x : List AN} (hx : x.length = cert.dim) :
    applyArcticAffine (evalArcticAffine cert s) x = evalArcticStr cert s x := by
  match s with
  | [] =>
    simp only [evalArcticAffine, applyArcticAffine, evalArcticStr, List.foldr_nil]
    rw [f_aMatVecMul_idMat cert.dim x hx, ← hx, f_aVecAdd_zeroVec_right]
  | [σ] => rfl
  | σ :: τ :: rest =>
    have hsh := f_shapeArctic_eval cert hshape (τ :: rest)
    unfold checkShapeArctic at hsh
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsh
    have ih := f_applyArcticAffine_eval cert hshape (τ :: rest) hx
    have hcomp : applyArcticAffine (composeArcticAffine cert.dim (cert.interp σ) (evalArcticAffine cert (τ :: rest))) x =
        applyArcticAffine (cert.interp σ) (applyArcticAffine (evalArcticAffine cert (τ :: rest)) x) := by
      simp only [applyArcticAffine, composeArcticAffine]
      rw [f_aMatVecMul_matMul cert.dim _ _ x hsh.1.2]
      have hlen : (aMatVecMul (evalArcticAffine cert (τ :: rest)).1 x).length =
          (evalArcticAffine cert (τ :: rest)).2.length := by
        simp [aMatVecMul, hsh.1.1, hsh.2]
      rw [f_aMatVecMul_vecAdd hlen, f_aVecAdd_assoc]
    change applyArcticAffine (composeArcticAffine cert.dim (cert.interp σ) (evalArcticAffine cert (τ :: rest))) x =
      applyArcticAffine (cert.interp σ) (evalArcticStr cert (τ :: rest) x)
    rw [hcomp, ih]

private theorem f_aAdd_mono_gtgt {a1 a2 b1 b2 : AN}
    (ha : aGtGt a1 a2 = true) (hb : aGtGt b1 b2 = true) :
    aGtGt (aAdd a1 b1) (aAdd a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [aGtGt, aAdd] at ha hb ⊢ <;> omega

private theorem f_aMul_mono_gtgt_left {a1 a2 c : AN} (ha : aGtGt a1 a2 = true) :
    aGtGt (aMul a1 c) (aMul a2 c) = true := by
  cases a1 <;> cases a2 <;> cases c <;> simp [aGtGt, aMul] at ha ⊢ <;> omega

private theorem f_aMul_mono_gtgt_right {a c1 c2 : AN} (hc : aGtGt c1 c2 = true) :
    aGtGt (aMul a c1) (aMul a c2) = true := by
  cases a <;> cases c1 <;> cases c2 <;> simp [aGtGt, aMul] at hc ⊢ <;> omega

private theorem f_aVecGtGt_matVecMul_left {M1 M2 : List (List AN)} {x : List AN}
    (hM : aMatGtGt M1 M2 = true) :
    aVecGtGt (aMatVecMul M1 x) (aMatVecMul M2 x) = true := by
  induction M1 generalizing M2 with
  | nil => cases M2 with | nil => simp [aMatVecMul, aVecGtGt] | cons _ _ => simp [aMatGtGt] at hM
  | cons r1 rs1 ih =>
    cases M2 with
    | nil => simp [aMatGtGt] at hM
    | cons r2 rs2 =>
      simp only [aMatGtGt, Bool.and_eq_true] at hM
      simp only [aMatVecMul, List.map_cons, aVecGtGt, Bool.and_eq_true]
      refine ⟨?_, ih hM.2⟩
      have hr := hM.1
      clear ih hM rs1 rs2
      induction r1 generalizing r2 x with
      | nil => cases r2 with | nil => simp [aDotProd, aGtGt] | cons _ _ => simp [aVecGtGt] at hr
      | cons a as iha =>
        cases r2 with
        | nil => simp [aVecGtGt] at hr
        | cons b bs =>
          simp only [aVecGtGt, Bool.and_eq_true] at hr
          cases x with
          | nil => simp [aDotProd, aGtGt]
          | cons c cs =>
            simp only [aDotProd]
            exact f_aAdd_mono_gtgt (f_aMul_mono_gtgt_left hr.1) (iha (r2 := bs) (x := cs) hr.2)

private theorem f_aVecGtGt_matVecMul_right {M : List (List AN)} {u v : List AN}
    (huv : aVecGtGt u v = true) :
    aVecGtGt (aMatVecMul M u) (aMatVecMul M v) = true := by
  induction M with
  | nil => simp [aMatVecMul, aVecGtGt]
  | cons row rows ih =>
    simp only [aMatVecMul, List.map_cons, aVecGtGt, Bool.and_eq_true]
    refine ⟨?_, ih⟩
    clear ih
    induction row generalizing u v with
    | nil => simp [aDotProd, aGtGt]
    | cons a as iha =>
      cases u with
      | nil => cases v with | nil => simp [aDotProd, aGtGt] | cons _ _ => simp [aVecGtGt] at huv
      | cons b bs =>
        cases v with
        | nil => simp [aVecGtGt] at huv
        | cons c cs =>
          simp only [aVecGtGt, Bool.and_eq_true] at huv
          simp only [aDotProd]
          exact f_aAdd_mono_gtgt (f_aMul_mono_gtgt_right huv.1) (iha huv.2)

private theorem f_aVecGtGt_vecAdd {u1 u2 v1 v2 : List AN}
    (hu : aVecGtGt u1 u2 = true) (hv : aVecGtGt v1 v2 = true) :
    aVecGtGt (aVecAdd u1 v1) (aVecAdd u2 v2) = true := by
  induction u1 generalizing u2 v1 v2 with
  | nil => cases u2 with | nil => simp [aVecAdd, aVecGtGt] | cons _ _ => simp [aVecGtGt] at hu
  | cons a as ih =>
    cases u2 with
    | nil => simp [aVecGtGt] at hu
    | cons b bs =>
      cases v1 with
      | nil => cases v2 with | nil => simp [aVecAdd, aVecGtGt] | cons _ _ => simp [aVecGtGt] at hv
      | cons c cs =>
        cases v2 with
        | nil => simp [aVecGtGt] at hv
        | cons d ds =>
          simp only [aVecGtGt, Bool.and_eq_true] at hu hv ⊢
          exact ⟨f_aAdd_mono_gtgt hu.1 hv.1, ih hu.2 hv.2⟩

private theorem f_evalArcticStr_head_isSome {Sym : Type} (cert : ArcticRuleCert Sym)
    (hdim : 1 ≤ cert.dim)
    (hshape : ∀ σ : Sym, checkShapeArctic cert.dim (cert.interp σ).1 (cert.interp σ).2 = true)
    (htl : ∀ σ : Sym, arcticTopLeftIsSome (cert.interp σ).1 = true)
    (s : List Sym) {x : List AN} (hx : arcticHeadIsSome x = true) :
    arcticHeadIsSome (evalArcticStr cert s x) = true := by
  induction s with
  | nil => simpa [evalArcticStr] using hx
  | cons σ rest ih =>
    simp only [evalArcticStr, List.foldr_cons, applyArcticAffine]
    have hsh := hshape σ
    unfold checkShapeArctic at hsh
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsh
    cases hm_eq : (cert.interp σ).1 with
    | nil => rw [hm_eq] at hsh; simp at hsh; omega
    | cons r0 rs =>
      cases hv_eq : (cert.interp σ).2 with
      | nil => rw [hv_eq] at hsh; simp at hsh; omega
      | cons v0 vs =>
        have htlσ := htl σ
        rw [hm_eq] at htlσ
        cases r0 with
        | nil => simp [arcticTopLeftIsSome] at htlσ
        | cons m00 m0s =>
          simp only [arcticTopLeftIsSome] at htlσ
          cases hy_eq : evalArcticStr cert rest x with
          | nil => rw [hy_eq] at ih; simp [arcticHeadIsSome] at ih
          | cons y0 ys =>
            rw [hy_eq] at ih
            simp only [arcticHeadIsSome] at ih
            have hadd_some : ∀ a b : AN, a.isSome = true → (aAdd a b).isSome = true := by
              intro a b ha; cases a <;> cases b <;> simp [aAdd] at ha ⊢
            change Option.isSome (aAdd (aDotProd (m00 :: m0s) (evalArcticStr cert rest x)) v0) = true
            rw [hy_eq]
            apply hadd_some
            simp only [aDotProd]
            apply hadd_some
            cases m00 <;> cases y0 <;> simp [aMul] at htlσ ih ⊢

private theorem f_step_strict_headRank {Sym : Type} (cert : ArcticRuleCert Sym) (syms : List Sym)
    (R : SRS Sym) (h_all : ∀ σ : Sym, σ ∈ syms)
    (hchk : checkArcticFull cert syms R = true)
    {s t : List Sym} (hst : Step R s t) :
    aHeadRank (evalArcticStr cert t (arcticStartVec cert.dim)) <
      aHeadRank (evalArcticStr cert s (arcticStartVec cert.dim)) := by
  unfold checkArcticFull checkArcticRel arcticExtendedMonotone at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨hdim, hsyms⟩, hR⟩, _⟩ := hchk
  have hshape : ∀ σ : Sym, checkShapeArctic cert.dim (cert.interp σ).1 (cert.interp σ).2 = true :=
    fun σ => (hsyms σ (h_all σ)).1.1
  have hnone : ∀ σ : Sym, ∀ x ∈ (cert.interp σ).2, x.isNone = true :=
    fun σ => (hsyms σ (h_all σ)).1.2
  have htl : ∀ σ : Sym, arcticTopLeftIsSome (cert.interp σ).1 = true :=
    fun σ => (hsyms σ (h_all σ)).2
  let x0 := arcticStartVec cert.dim
  have hx0 : x0.length = cert.dim := by simp [x0, arcticStartVec, aZeroVec]; omega
  have hlen_s : ∀ u : List Sym, (evalArcticStr cert u x0).length = cert.dim := by
    intro u
    induction u with
    | nil => simpa [evalArcticStr] using hx0
    | cons σ rest _ =>
      have hsh := hshape σ
      unfold checkShapeArctic at hsh
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsh
      simp only [evalArcticStr, List.foldr_cons, applyArcticAffine]
      exact f_aVecAdd_length (by simp [aMatVecMul, hsh.1.1]) hsh.2
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp hst
  have hr_strict := hR r hr
  unfold checkArcticRuleStrict at hr_strict
  simp only [Bool.and_eq_true] at hr_strict
  have hy_len : (evalArcticStr cert q x0).length = cert.dim := hlen_s q
  have hrule : aVecGtGt (evalArcticStr cert r.lhs (evalArcticStr cert q x0))
      (evalArcticStr cert r.rhs (evalArcticStr cert q x0)) = true := by
    rw [← f_applyArcticAffine_eval cert hshape r.lhs hy_len,
        ← f_applyArcticAffine_eval cert hshape r.rhs hy_len]
    exact f_aVecGtGt_vecAdd (f_aVecGtGt_matVecMul_left hr_strict.1) hr_strict.2
  have hp_mono : ∀ u v : List AN, aVecGtGt u v = true →
      aVecGtGt (evalArcticStr cert p u) (evalArcticStr cert p v) = true := by
    clear hs_eq ht_eq hst hr hr_strict hy_len hrule
    intro u v huv
    induction p with
    | nil => exact huv
    | cons σ rest ih =>
      simp only [evalArcticStr, List.foldr_cons, applyArcticAffine]
      have hsh := hshape σ
      unfold checkShapeArctic at hsh
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsh
      have hadd_none : ∀ w1 w2 : List AN, (∀ x ∈ w2, x.isNone = true) → w1.length = w2.length →
          aVecAdd w1 w2 = w1 := by
        intro w1 w2 hw2 hw12
        induction w1 generalizing w2 with
        | nil => rfl
        | cons a as iha =>
          cases w2 with
          | nil => simp at hw12
          | cons b bs =>
            have hb : b = none := by
              cases b with | none => rfl | some z => have := hw2 (some z) (by simp); simp at this
            subst hb
            have hw12' : as.length = bs.length := by simp at hw12; omega
            cases a <;> simp [aVecAdd, aAdd, iha bs (fun x hx => hw2 x (by simp [hx])) hw12']
      rw [hadd_none _ _ (hnone σ) (by simp [aMatVecMul, hsh.1.1, hsh.2]),
          hadd_none _ _ (hnone σ) (by simp [aMatVecMul, hsh.1.1, hsh.2])]
      exact f_aVecGtGt_matVecMul_right ih
  have hgt_all : aVecGtGt (evalArcticStr cert s x0) (evalArcticStr cert t x0) = true := by
    rw [hs_eq, ht_eq]
    simp only [List.append_assoc, evalArcticStr, List.foldr_append]
    exact hp_mono _ _ hrule
  have hsome : arcticHeadIsSome (evalArcticStr cert s x0) = true := by
    have hx0_some : arcticHeadIsSome x0 = true := by
      cases hd : cert.dim with
      | zero => omega
      | succ _ => simp [x0, arcticStartVec, hd, arcticHeadIsSome]
    exact f_evalArcticStr_head_isSome cert hdim hshape htl s hx0_some
  cases hs_v : evalArcticStr cert s x0 with
  | nil => rw [hs_v] at hsome; simp [arcticHeadIsSome] at hsome
  | cons a _ =>
    cases ht_v : evalArcticStr cert t x0 with
    | nil => rw [hs_v, ht_v] at hgt_all; simp [aVecGtGt] at hgt_all
    | cons b _ =>
      rw [hs_v] at hsome
      rw [hs_v, ht_v] at hgt_all
      simp only [arcticHeadIsSome] at hsome
      simp only [aVecGtGt, Bool.and_eq_true] at hgt_all
      cases a <;> cases b <;> simp [aGtGt, aHeadRank, anRank] at hsome hgt_all ⊢ <;> omega

/-- **Track F (`No-Go #7` Theorem-Level Obstruction)**:
    Any full arctic matrix certificate `cert` (`checkArcticFull cert syms R = true`)
    enforces a **linear derivational complexity bound** `L ≤ (maxEntry cert syms + 1) * s.length`
    on every finite `R`-derivation starting from `s`. -/
theorem arctic_full_linear_derivational_bound {Sym : Type}
    (cert : ArcticRuleCert Sym) (syms : List Sym) (R : SRS Sym)
    (h_all : ∀ σ : Sym, σ ∈ syms) (hchk : checkArcticFull cert syms R = true) :
    ∃ C : Nat, C = maxEntry cert syms + 1 ∧
      ∀ (s : List Sym) (L : Nat) (f : Nat → List Sym),
        f 0 = s → (∀ i, i < L → Step R (f i) (f (i + 1))) → L ≤ C * s.length := by
  refine ⟨maxEntry cert syms + 1, rfl, fun s L f hf0 hfstep => ?_⟩
  have hchk' := hchk
  unfold checkArcticFull checkArcticRel arcticExtendedMonotone at hchk'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk'
  obtain ⟨⟨⟨_, hsyms⟩, _⟩, _⟩ := hchk'
  have hnone : ∀ σ : Sym, ∀ x ∈ (cert.interp σ).2, x.isNone = true :=
    fun σ => (hsyms σ (h_all σ)).1.2
  have hlen_eq : ∀ σ : Sym, (cert.interp σ).1.length = (cert.interp σ).2.length := by
    intro σ
    have hsh := (hsyms σ (h_all σ)).1.1
    unfold checkShapeArctic at hsh
    simp only [Bool.and_eq_true, beq_iff_eq] at hsh
    exact hsh.1.1.trans hsh.2.symm
  let φ : Nat → Nat := fun i => aHeadRank (evalArcticStr cert (f i) (arcticStartVec cert.dim))
  have hdec : ∀ k, k ≤ L → φ k + k ≤ φ 0 := by
    intro k hk
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have hk1 : k < L := by omega
      have hlt : φ (k + 1) < φ k := f_step_strict_headRank cert syms R h_all hchk (hfstep k hk1)
      have ih' := ih (Nat.le_of_lt hk1)
      omega
  have hL_le_phi0 : L ≤ φ 0 := by
    have h := hdec L (Nat.le_refl L)
    omega
  have hphi0_le : φ 0 ≤ maxEntry cert syms * s.length + 1 := by
    dsimp [φ]
    rw [hf0]
    exact evalArcticStr_headRank_bound cert syms h_all hnone hlen_eq s
  cases hs_len : s.length with
  | zero =>
    have hs_nil : s = [] := List.eq_nil_of_length_eq_zero hs_len
    cases L with
    | zero => simp
    | succ L' =>
      exfalso
      have h0 : Step R (f 0) (f 1) := hfstep 0 (Nat.zero_lt_succ L')
      have hlt : φ 1 < φ 0 := f_step_strict_headRank cert syms R h_all hchk h0
      have hφ0_1 : φ 0 ≤ 1 := by simpa [hs_len] using hphi0_le
      have hφ1_pos : 1 ≤ φ 1 := by
        -- since `f 1` evaluates with `arcticHeadIsSome = true`
        have hchk'' := hchk
        unfold checkArcticFull checkArcticRel arcticExtendedMonotone at hchk''
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk''
        have hdim' := hchk''.1.1.1
        have hsh' : ∀ σ, checkShapeArctic cert.dim (cert.interp σ).1 (cert.interp σ).2 = true :=
          fun σ => (hchk''.1.1.2 σ (h_all σ)).1.1
        have htl' : ∀ σ, arcticTopLeftIsSome (cert.interp σ).1 = true :=
          fun σ => (hchk''.1.1.2 σ (h_all σ)).2
        have hx0_some : arcticHeadIsSome (arcticStartVec cert.dim) = true := by
          cases hd : cert.dim with
          | zero => omega
          | succ _ => simp [arcticStartVec, hd, arcticHeadIsSome]
        have hsome := f_evalArcticStr_head_isSome cert hdim' hsh' htl' (f 1) hx0_some
        cases hv : evalArcticStr cert (f 1) (arcticStartVec cert.dim) with
        | nil => rw [hv] at hsome; simp [arcticHeadIsSome] at hsome
        | cons a _ =>
          rw [hv] at hsome
          cases a with
          | none => simp [arcticHeadIsSome] at hsome
          | some m => simp [φ, hv, aHeadRank, anRank]
      omega
  | succ m =>
    have h1 : L ≤ maxEntry cert syms * (m + 1) + 1 := by simpa [hs_len] using Nat.le_trans hL_le_phi0 hphi0_le
    have h2 : maxEntry cert syms * (m + 1) + 1 ≤ (maxEntry cert syms + 1) * (m + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega

private theorem binMid_length_le_len2 {n : Nat} (hn : 1 ≤ n) :
    (binMid n).length ≤ len2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold binMid
    split
    · have : n = 1 := by omega
      subst this
      rw [len2]
      simp [len2]
    · have hn2 : 1 ≤ n / 2 := by omega
      have hih := ih (n / 2) (by omega) hn2
      have hlen : len2 n = 1 + len2 (n / 2) := by
        cases n with
        | zero => omega
        | succ m => rw [len2]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

private theorem toCanonical_length_le (n : Nat) (hn : 1 ≤ n) :
    (toCanonical n).length ≤ len2 n + 2 := by
  have h := binMid_length_le_len2 hn
  simp only [toCanonical, List.length_cons, List.length_append, List.length_nil]
  omega

private theorem stepsPlus_to_finite {Sym : Type} {R : SRS Sym} {a b : List Sym}
    (hab : StepsPlus R a b) :
    ∃ d : Nat, ∃ h : Nat → List Sym,
      1 ≤ d ∧ h 0 = a ∧ h d = b ∧ ∀ i, i < d → Step R (h i) (h (i + 1)) := by
  induction hab with
  | single hst =>
    refine ⟨1, fun i => if i = 0 then _ else _, Nat.le_refl 1, rfl, rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    simp [hi0]
    exact hst
  | @tail y z _ htu ih2 =>
    obtain ⟨d, h, hd, hh0, hhd, hhstep⟩ := ih2
    refine ⟨d + 1, fun i => if i ≤ d then h i else z, by omega, by simp [hh0],
      by simp [Nat.not_succ_le_self], fun i hi => ?_⟩
    by_cases hlt : i < d
    · have hi1 : i ≤ d := Nat.le_of_lt hlt
      have hi2 : i + 1 ≤ d := hlt
      simp only [hi1, hi2, ↓reduceIte]
      exact hhstep i hlt
    · have hieq : i = d := by omega
      have hnot : ¬ i + 1 ≤ d := by omega
      have hle : i ≤ d := by omega
      have hf_i : (if i ≤ d then h i else z) = y := by simp [hle, hieq, hhd]
      have hf_i1 : (if i + 1 ≤ d then h (i + 1) else z) = z := by simp [hnot]
      dsimp only
      rw [hf_i, hf_i1]
      exact htu

private theorem stepsPlus_concat_chain {Sym : Type} {R : SRS Sym} (s0 : List Sym) :
    ∀ (k : Nat) (g : Nat → List Sym),
      g 0 = s0 → (∀ i, i < k → StepsPlus R (g i) (g (i + 1))) →
      ∃ (L : Nat) (f : Nat → List Sym), k ≤ L ∧ f 0 = s0 ∧ f L = g k ∧
        ∀ i, i < L → Step R (f i) (f (i + 1)) := by
  intro k
  induction k with
  | zero =>
    intro g hg0 _
    exact ⟨0, fun _ => s0, Nat.le_refl 0, rfl, hg0.symm, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ k ih =>
    intro g hg0 hsteps
    obtain ⟨L1, f1, hkL1, hf1_0, hf1_end, hf1_step⟩ :=
      ih g hg0 (fun i hi => hsteps i (Nat.lt_trans hi (Nat.lt_succ_self k)))
    have hplus : StepsPlus R (g k) (g (k + 1)) := hsteps k (Nat.lt_succ_self k)
    obtain ⟨d, h2, hd1, hh2_0, hh2_end, hh2_step⟩ := stepsPlus_to_finite hplus
    let f : Nat → List Sym := fun i => if i ≤ L1 then f1 i else h2 (i - L1)
    refine ⟨L1 + d, f, by omega, ?_, ?_, ?_⟩
    · simp [f, hf1_0]
    · have hnot : ¬ L1 + d ≤ L1 := by omega
      have hsub : L1 + d - L1 = d := by omega
      simp [f, hnot, hsub, hh2_end]
    · intro i hi
      by_cases hil : i < L1
      · have hi0 : i ≤ L1 := Nat.le_of_lt hil
        have hi1 : i + 1 ≤ L1 := hil
        simp only [f, hi0, hi1, ↓reduceIte]
        exact hf1_step i hil
      · have hige : L1 ≤ i := Nat.not_lt.mp hil
        have hnot1 : ¬ i + 1 ≤ L1 := by omega
        by_cases hieq : i = L1
        · have hle : i ≤ L1 := by omega
          have hf_i : f i = h2 0 := by simp [f, hle, hieq, hf1_end, hh2_0]
          have hsub : i + 1 - L1 = 1 := by omega
          have hf_i1 : f (i + 1) = h2 1 := by simp [f, hnot1, hsub]
          rw [hf_i, hf_i1]
          exact hh2_step 0 (by omega)
        · have hnot0 : ¬ i ≤ L1 := by omega
          simp only [f, hnot0, hnot1, ↓reduceIte]
          have hsub : i + 1 - L1 = (i - L1) + 1 := by omega
          rw [hsub]
          exact hh2_step (i - L1) (by omega)

/-- **Track F (`No-Go #7` Collatz Corollary)**:
    Any full arctic matrix certificate `checkArcticFull cert allSyms T_rules = true`
    would force a linear-in-bitlength Collatz stopping time `k ≤ C * (len2 n + 2)`
    for every `n ≥ 1`. -/
theorem collatz_linear_stopping_of_arctic_full
    (cert : ArcticRuleCert Sym) (hchk : checkArcticFull cert allSyms T_rules = true) :
    ∃ C : Nat, C = maxEntry cert allSyms + 1 ∧
      ∀ n : Nat, 1 ≤ n → ∃ k : Nat, k ≤ C * (len2 n + 2) ∧ iterT k n = 1 := by
  obtain ⟨C, hC, hbound⟩ :=
    arctic_full_linear_derivational_bound cert allSyms T_rules allSyms_complete hchk
  refine ⟨C, hC, fun n hn => ?_⟩
  let s0 := toCanonical n
  let M := C * s0.length
  have hex : ∃ k, k ≤ M ∧ iterT k n = 1 := by
    apply Classical.byContradiction
    intro hnone
    have hnot : ∀ k, k ≤ M → iterT k n ≠ 1 := fun k hk heq => hnone ⟨k, hk, heq⟩
    have hstep_seq : ∀ k, k ≤ M →
        ∃ (g : Nat → List Sym), g 0 = s0 ∧ Canonical (g k) ∧ Val (g k) = iterT k n ∧
          ∀ i, i < k → StepsPlus T_rules (g i) (g (i + 1)) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨fun _ => s0, rfl, canonical_toCanonical n, val_toCanonical hn,
          fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
      | succ k ih =>
        intro hk
        obtain ⟨g, hg0, hck, hvk, hgstep⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
        have hpos : 1 ≤ Val (g k) := by rw [hvk]; exact iterT_pos k hn
        have hne1 : Val (g k) ≠ 1 := by rw [hvk]; exact hnot k (Nat.le_trans (Nat.le_succ k) hk)
        obtain ⟨s', hplus, hcs', hvs'⟩ := exists_step_of_gt_one hck (by omega)
        refine ⟨fun i => if i ≤ k then g i else s', by simp [hg0],
          by simp [Nat.not_succ_le_self, hcs'], ?_, ?_⟩
        · simp only [Nat.not_succ_le_self, ↓reduceIte]
          rw [hvs', hvk, ← iterT_succ_right]
        · intro i hi
          by_cases hik : i < k
          · have hi0 : i ≤ k := Nat.le_of_lt hik
            have hi1 : i + 1 ≤ k := hik
            simp only [hi0, hi1, ↓reduceIte]
            exact hgstep i hik
          · have hieq : i = k := by omega
            have hnot1 : ¬ i + 1 ≤ k := by omega
            have hle1 : i ≤ k := by omega
            simp only [hle1, hnot1, ↓reduceIte]
            simpa [hieq] using hplus
    obtain ⟨g, hg0, hcm, hvm, hgstep⟩ := hstep_seq M (Nat.le_refl M)
    have hposM : 1 ≤ Val (g M) := by rw [hvm]; exact iterT_pos M hn
    have hne1M : Val (g M) ≠ 1 := by rw [hvm]; exact hnot M (Nat.le_refl M)
    obtain ⟨s', hplusM, _, _⟩ := exists_step_of_gt_one hcm (by omega)
    let g' : Nat → List Sym := fun i => if i ≤ M then g i else s'
    have hg'step : ∀ i, i < M + 1 → StepsPlus T_rules (g' i) (g' (i + 1)) := by
      intro i hi
      by_cases him : i < M
      · have hi0 : i ≤ M := Nat.le_of_lt him
        have hi1 : i + 1 ≤ M := him
        simp only [g', hi0, hi1, ↓reduceIte]
        exact hgstep i him
      · have hieq : i = M := by omega
        have hleM : i ≤ M := by omega
        have hnot1 : ¬ i + 1 ≤ M := by omega
        simp only [g', hleM, hnot1, ↓reduceIte]
        simpa [hieq] using hplusM
    obtain ⟨L, f, hML, hf0, _, hfstep⟩ :=
      stepsPlus_concat_chain s0 (M + 1) g' (by simp [g', hg0]) hg'step
    have hL_le := hbound s0 L f hf0 hfstep
    omega
  obtain ⟨k, hkM, hk1⟩ := hex
  have hlen_le := toCanonical_length_le n hn
  exact ⟨k, Nat.le_trans hkM (Nat.mul_le_mul_left C hlen_le), hk1⟩

end CollatzResearch
