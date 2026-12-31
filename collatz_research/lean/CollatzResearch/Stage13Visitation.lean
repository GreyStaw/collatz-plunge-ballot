import CollatzResearch.Core
import CollatzResearch.SRSCore
import CollatzResearch.MatrixInterpretation
import CollatzResearch.CollatzSRS
import CollatzResearch.Stage12Certificates

/-!
# Stage 13 Visitation Equivalence & Control Avoidance (`Stage13Visitation.lean`)

Pure-`Init` Lean `v4.14.0` formalization of:
1. Generic semantic-labelling visitation equivalence (`sn_label_diff_iff_vt`).
2. `T_rules` step-uniqueness & disjointness (`labelledT_step_disjoint`), `2M`-rule split
   (`labelledT_split`, `labelledComplement_dt_eq`), and integer-orbit specialization
   (`sn_labelledT_diff_iff_orbit_vt`).
3. Exact control cycles (`tminus_cycle_17`), `5n + 1` semantic model (`fiveN1ModAct`,
   `fiveN1ModModel_sound`), and generic control-avoidance non-termination theorems
   (`not_sn_TMinus_lab_diff`, `not_sn_FiveNPlus1_lab_diff`).
-/

namespace CollatzResearch

/-! ## 1. Generic Semantic-Labelling Helpers & Boundary Splitting -/

section GenericLabelling

theorem labelStr_append {Sym Lab : Type} (act : Sym → Lab → Lab)
    (q : Lab) (p t : List Sym) :
    labelStr act q (p ++ t) = labelStr act q p ++ labelStr act (evalState act p q) t := by
  induction p generalizing q with
  | nil => rfl
  | cons σ rest ih => simp [labelStr, evalState, ih (act σ q)]

theorem labelStr_length {Sym Lab : Type} (act : Sym → Lab → Lab)
    (q : Lab) (s : List Sym) : (labelStr act q s).length = s.length := by
  induction s generalizing q with
  | nil => rfl
  | cons σ rest ih => simp [labelStr, ih (act σ q)]

theorem labelStr_map_fst {Sym Lab : Type} (act : Sym → Lab → Lab)
    (q : Lab) (s : List Sym) : (labelStr act q s).map Prod.fst = s := by
  induction s generalizing q with
  | nil => rfl
  | cons σ rest ih => simp [labelStr, ih (act σ q)]

theorem evalState_append {Sym Lab : Type} (act : Sym → Lab → Lab)
    (p t : List Sym) (q : Lab) :
    evalState act (p ++ t) q = evalState act t (evalState act p q) := by
  simp [evalState, List.foldl_append]

private theorem labelSRS_append {Sym Lab : Type} (act : Sym → Lab → Lab)
    (qs : List Lab) (R1 R2 : SRS Sym) :
    labelSRS act qs (R1 ++ R2) = labelSRS act qs R1 ++ labelSRS act qs R2 := by
  simp [labelSRS, List.flatMap_append]

private theorem list_filter_append {α : Type} (p : α → Bool) (l1 l2 : List α) :
    (l1 ++ l2).filter p = l1.filter p ++ l2.filter p := by
  induction l1 with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, List.filter]
    cases p a <;> simp [ih]

private theorem list_filter_eq_self {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = true) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha : p a = true := h a (by simp)
    have has : as.filter p = as := ih (fun x hx => h x (by simp [hx]))
    simp [List.filter, ha, has]

theorem step_labelStr_pub {Sym Lab : Type} (act : Sym → Lab → Lab) (qs : List Lab)
    (R : SRS Sym) (hcov : ∀ q : Lab, q ∈ qs)
    (hmodel : ∀ r ∈ R, ∀ q : Lab, evalState act r.lhs q = evalState act r.rhs q)
    (q0 : Lab) {s t : List Sym} (hs : Step R s t) :
    Step (labelSRS act qs R) (labelStr act q0 s) (labelStr act q0 t) := by
  cases hs with
  | mk p q r hr =>
    let q1 := evalState act p q0
    have hq_eq : evalState act r.lhs q1 = evalState act r.rhs q1 := hmodel r hr q1
    have hmem : { lhs := labelStr act q1 r.lhs, rhs := labelStr act q1 r.rhs } ∈
        labelSRS act qs R := by
      simp only [labelSRS, List.mem_flatMap, List.mem_map]
      exact ⟨r, hr, q1, hcov q1, rfl⟩
    rw [List.append_assoc, labelStr_append, labelStr_append]
    rw [List.append_assoc, labelStr_append, labelStr_append]
    rw [← List.append_assoc, ← List.append_assoc]
    change Step (labelSRS act qs R)
      (labelStr act q0 p ++ labelStr act q1 r.lhs ++ labelStr act (evalState act r.lhs q1) q)
      (labelStr act q0 p ++ labelStr act q1 r.rhs ++ labelStr act (evalState act r.rhs q1) q)
    rw [hq_eq]
    exact Step.mk (labelStr act q0 p) (labelStr act (evalState act r.rhs q1) q)
      { lhs := labelStr act q1 r.lhs, rhs := labelStr act q1 r.rhs } hmem

private theorem list_eq_of_append_eq_length {α : Type} {a1 b1 a2 b2 : List α}
    (heq : a1 ++ b1 = a2 ++ b2) (hlen : a1.length = a2.length) :
    a1 = a2 ∧ b1 = b2 := by
  have h1 := congrArg (List.take a1.length) heq
  rw [List.take_left' rfl, hlen, List.take_left' rfl] at h1
  refine ⟨h1, ?_⟩
  rw [h1] at heq
  exact List.append_cancel_left heq

private theorem labelStr_head_label {Sym Lab : Type} (act : Sym → Lab → Lab)
    (q1 q2 : Lab) {s : List Sym} (hne : s ≠ [])
    (heq : labelStr act q1 s = labelStr act q2 s) : q1 = q2 := by
  cases s with
  | nil => exact False.elim (hne rfl)
  | cons σ rest =>
    simp only [labelStr] at heq
    injection heq with hhead _
    injection hhead

private theorem step_labelSRS_consistent {Sym Lab : Type} (act : Sym → Lab → Lab)
    (qs : List Lab) (R : SRS Sym)
    (hne_lhs : ∀ r ∈ R, r.lhs ≠ [])
    (hmodel : ∀ r ∈ R, ∀ q : Lab, evalState act r.lhs q = evalState act r.rhs q)
    {q0 : Lab} {s : List Sym} {w : List (Sym × Lab)}
    (hstep : Step (labelSRS act qs R) (labelStr act q0 s) w) :
    w = labelStr act q0 (w.map Prod.fst) ∧ Step R s (w.map Prod.fst) := by
  obtain ⟨p, q, r_lab, hr_lab, hs_eq, hw_eq⟩ := step_iff.mp hstep
  simp only [labelSRS, List.mem_flatMap, List.mem_map] at hr_lab
  obtain ⟨r, hr, q1, _, rfl⟩ := hr_lab
  let sp := p.map Prod.fst
  let sq := q.map Prod.fst
  have hs_map : s = sp ++ r.lhs ++ sq := by
    have h := congrArg (List.map Prod.fst) hs_eq
    simpa [labelStr_map_fst, sp, sq, List.map_append] using h
  have hs_lab : labelStr act q0 s =
      labelStr act q0 sp ++
        (labelStr act (evalState act sp q0) r.lhs ++
          labelStr act (evalState act r.lhs (evalState act sp q0)) sq) := by
    rw [hs_map, List.append_assoc, labelStr_append, labelStr_append]
  have hs_eq' : labelStr act q0 sp ++
      (labelStr act (evalState act sp q0) r.lhs ++
        labelStr act (evalState act r.lhs (evalState act sp q0)) sq) =
      p ++ (labelStr act q1 r.lhs ++ q) := by
    rw [← hs_lab, hs_eq, List.append_assoc]
  obtain ⟨hp_eq, hrest_eq⟩ := list_eq_of_append_eq_length hs_eq'
    (by simp [sp, labelStr_length])
  obtain ⟨hlhs_eq, hq_eq⟩ := list_eq_of_append_eq_length hrest_eq
    (by simp [labelStr_length])
  have hq1 : evalState act sp q0 = q1 :=
    labelStr_head_label act (evalState act sp q0) q1 (hne_lhs r hr) hlhs_eq
  have hmod : evalState act r.lhs q1 = evalState act r.rhs q1 := hmodel r hr q1
  have hw_map : w.map Prod.fst = sp ++ r.rhs ++ sq := by
    rw [hw_eq]
    simp [sp, sq, List.map_append, labelStr_map_fst]
  have hw_lab : w = labelStr act q0 (sp ++ r.rhs ++ sq) := by
    rw [hw_eq, ← hp_eq, ← hq_eq, List.append_assoc, labelStr_append, labelStr_append, hq1,
      ← List.append_assoc]
    simp [evalState_append, hmod, hq1]
  exact ⟨hw_map ▸ hw_lab, hw_map ▸ (hs_map ▸ Step.mk sp sq r hr)⟩

private theorem step_labelSRS_split_step {Sym Lab : Type} (act : Sym → Lab → Lab)
    (qs : List Lab) (R : SRS Sym)
    (hne_lhs : ∀ r ∈ R, r.lhs ≠ [])
    (hmodel : ∀ r ∈ R, ∀ q : Lab, evalState act r.lhs q = evalState act r.rhs q)
    {q0 : Lab} {s : List Sym} {w : List (Sym × Lab)}
    (hstep : Step (labelSRS act qs R) (labelStr act q0 s) w) :
    ∃ r ∈ R, ∃ sp sq,
      s = sp ++ r.lhs ++ sq ∧
      w = labelStr act q0 (sp ++ r.rhs ++ sq) ∧
      Step [{ lhs := labelStr act (evalState act sp q0) r.lhs,
              rhs := labelStr act (evalState act sp q0) r.rhs }]
        (labelStr act q0 s) w := by
  obtain ⟨p, q, r_lab, hr_lab, hs_eq, hw_eq⟩ := step_iff.mp hstep
  simp only [labelSRS, List.mem_flatMap, List.mem_map] at hr_lab
  obtain ⟨r, hr, q1, _, rfl⟩ := hr_lab
  let sp := p.map Prod.fst
  let sq := q.map Prod.fst
  have hs_map : s = sp ++ r.lhs ++ sq := by
    have h := congrArg (List.map Prod.fst) hs_eq
    simpa [labelStr_map_fst, sp, sq, List.map_append] using h
  have hs_lab : labelStr act q0 s =
      labelStr act q0 sp ++
        (labelStr act (evalState act sp q0) r.lhs ++
          labelStr act (evalState act r.lhs (evalState act sp q0)) sq) := by
    rw [hs_map, List.append_assoc, labelStr_append, labelStr_append]
  have hs_eq' : labelStr act q0 sp ++
      (labelStr act (evalState act sp q0) r.lhs ++
        labelStr act (evalState act r.lhs (evalState act sp q0)) sq) =
      p ++ (labelStr act q1 r.lhs ++ q) := by
    rw [← hs_lab, hs_eq, List.append_assoc]
  obtain ⟨hp_eq, hrest_eq⟩ := list_eq_of_append_eq_length hs_eq'
    (by simp [sp, labelStr_length])
  obtain ⟨hlhs_eq, hq_eq⟩ := list_eq_of_append_eq_length hrest_eq
    (by simp [labelStr_length])
  have hq1 : evalState act sp q0 = q1 :=
    labelStr_head_label act (evalState act sp q0) q1 (hne_lhs r hr) hlhs_eq
  have hmod : evalState act r.lhs q1 = evalState act r.rhs q1 := hmodel r hr q1
  have hw_lab : w = labelStr act q0 (sp ++ r.rhs ++ sq) := by
    rw [hw_eq, ← hp_eq, ← hq_eq, List.append_assoc, labelStr_append, labelStr_append, hq1,
      ← List.append_assoc]
    simp [evalState_append, hmod, hq1]
  refine ⟨r, hr, sp, sq, hs_map, hw_lab, ?_⟩
  rw [hq1, hs_eq, hw_eq]
  exact Step.mk p q { lhs := labelStr act q1 r.lhs, rhs := labelStr act q1 r.rhs } (by simp)

/-- Count of inconsistent adjacent label boundaries in a labelled word. -/
private def inconsistentBoundaries {Sym Lab : Type} [DecidableEq Lab]
    (act : Sym → Lab → Lab) : List (Sym × Lab) → Nat
  | [] => 0
  | [_] => 0
  | (σ, q) :: (τ, q') :: rest =>
      (if q' = act σ q then 0 else 1) + inconsistentBoundaries act ((τ, q') :: rest)

private theorem inconsistentBoundaries_zero_iff {Sym Lab : Type} [DecidableEq Lab]
    (act : Sym → Lab → Lab) (w : List (Sym × Lab)) :
    inconsistentBoundaries act w = 0 ↔
      w = [] ∨ ∃ q0 : Lab, w = labelStr act q0 (w.map Prod.fst) := by
  induction w with
  | nil => simp [inconsistentBoundaries]
  | cons a rest ih =>
    rcases a with ⟨σ, q⟩
    cases rest with
    | nil =>
      refine ⟨fun _ => Or.inr ⟨q, by simp [labelStr]⟩, fun _ => rfl⟩
    | cons b tail =>
      rcases b with ⟨τ, q'⟩
      simp only [inconsistentBoundaries]
      constructor
      · intro h0
        have hq' : q' = act σ q := by
          by_cases h : q' = act σ q
          · exact h
          · simp [h] at h0
        have htail0 : inconsistentBoundaries act ((τ, q') :: tail) = 0 := by
          by_cases h : q' = act σ q <;> simp [h] at h0 ⊢ <;> exact h0
        rcases (ih.mp htail0) with hnil | ⟨q1, hrest⟩
        · cases hnil
        · have hq1 : q' = q1 := by
            have := congrArg List.head? hrest
            simp [labelStr] at this
            exact this
          subst hq1
          refine Or.inr ⟨q, ?_⟩
          simp only [List.map_cons, labelStr]
          congr 1
          rw [← hq']
          exact hrest
      · intro h
        rcases h with hnil | ⟨q0, hlab⟩
        · cases hnil
        · simp only [List.map_cons, labelStr] at hlab
          injection hlab with ha hrest
          injection ha with _ hq0
          subst hq0
          have hq' : q' = act σ q := by
            have := congrArg List.head? hrest
            simp [labelStr] at this
            exact this
          have htail0 : inconsistentBoundaries act ((τ, q') :: tail) = 0 := by
            apply ih.mpr
            refine Or.inr ⟨act σ q, ?_⟩
            simp only [List.map_cons, labelStr]
            rw [← hq'] at hrest ⊢
            exact hrest
          have h0 : inconsistentBoundaries act ((σ, q) :: (τ, q') :: tail) =
              (if q' = act σ q then 0 else 1) + inconsistentBoundaries act ((τ, q') :: tail) := rfl
          change (if q' = act σ q then 0 else 1) + inconsistentBoundaries act ((τ, q') :: tail) = 0
          rw [if_pos hq', Nat.zero_add]
          exact htail0

private theorem inconsistentBoundaries_labelStr {Sym Lab : Type} [DecidableEq Lab]
    (act : Sym → Lab → Lab) (q0 : Lab) (s : List Sym) :
    inconsistentBoundaries act (labelStr act q0 s) = 0 :=
  (inconsistentBoundaries_zero_iff act (labelStr act q0 s)).mpr
    (Or.inr ⟨q0, by simp [labelStr_map_fst]⟩)

private theorem inconsistentBoundaries_append_le {Sym Lab : Type} [DecidableEq Lab]
    (act : Sym → Lab → Lab) (u v : List (Sym × Lab)) :
    inconsistentBoundaries act u + inconsistentBoundaries act v ≤
      inconsistentBoundaries act (u ++ v) ∧
    inconsistentBoundaries act (u ++ v) ≤
      inconsistentBoundaries act u + inconsistentBoundaries act v + 1 := by
  induction u with
  | nil => simp [inconsistentBoundaries]
  | cons a u' ih =>
    rcases a with ⟨σ, q⟩
    cases u' with
    | nil =>
      cases v with
      | nil => simp [inconsistentBoundaries]
      | cons b v' =>
        rcases b with ⟨τ, q'⟩
        simp only [List.singleton_append, inconsistentBoundaries]
        by_cases h : q' = act σ q <;> simp [h] <;> omega
    | cons b u'' =>
      rcases b with ⟨τ, q'⟩
      have h_app : ((σ, q) :: (τ, q') :: u'') ++ v = (σ, q) :: (((τ, q') :: u'') ++ v) := rfl
      have h_ib1 : inconsistentBoundaries act ((σ, q) :: (((τ, q') :: u'') ++ v)) =
          (if q' = act σ q then 0 else 1) + inconsistentBoundaries act (((τ, q') :: u'') ++ v) := by
        cases u'' <;> cases v <;> rfl
      have h_ib2 : inconsistentBoundaries act ((σ, q) :: (τ, q') :: u'') =
          (if q' = act σ q then 0 else 1) + inconsistentBoundaries act ((τ, q') :: u'') := rfl
      rw [h_app, h_ib1, h_ib2]
      omega

private theorem inconsistentBoundaries_append_inconsistent {Sym Lab : Type} [DecidableEq Lab]
    (act : Sym → Lab → Lab) (u_pre : List (Sym × Lab)) (σ : Sym) (q : Lab)
    (τ : Sym) (q' : Lab) (v_rest : List (Sym × Lab)) (hne : q' ≠ act σ q) :
    inconsistentBoundaries act ((u_pre ++ [(σ, q)]) ++ (τ, q') :: v_rest) =
      inconsistentBoundaries act (u_pre ++ [(σ, q)]) + 1 +
        inconsistentBoundaries act ((τ, q') :: v_rest) := by
  induction u_pre with
  | nil =>
    simp [inconsistentBoundaries, hne]
  | cons a rest ih =>
    rcases a with ⟨σ0, q0⟩
    cases rest with
    | nil =>
      simp only [List.nil_append, List.singleton_append, List.cons_append, inconsistentBoundaries]
      simp [hne]
      omega
    | cons b rest' =>
      rcases b with ⟨σ1, q1⟩
      have h_app : (((σ0, q0) :: (σ1, q1) :: rest') ++ [(σ, q)]) ++ (τ, q') :: v_rest =
          (σ0, q0) :: (((σ1, q1) :: rest' ++ [(σ, q)]) ++ (τ, q') :: v_rest) := by
        simp [List.append_assoc]
      have h_ib1 : inconsistentBoundaries act ((σ0, q0) :: (((σ1, q1) :: rest' ++ [(σ, q)]) ++ (τ, q') :: v_rest)) =
          (if q1 = act σ0 q0 then 0 else 1) +
            inconsistentBoundaries act (((σ1, q1) :: rest' ++ [(σ, q)]) ++ (τ, q') :: v_rest) := rfl
      have h_ib2 : inconsistentBoundaries act (((σ0, q0) :: (σ1, q1) :: rest') ++ [(σ, q)]) =
          (if q1 = act σ0 q0 then 0 else 1) + inconsistentBoundaries act ((σ1, q1) :: rest' ++ [(σ, q)]) := rfl
      have h_res : inconsistentBoundaries act ((((σ0, q0) :: (σ1, q1) :: rest') ++ [(σ, q)]) ++ (τ, q') :: v_rest) =
          inconsistentBoundaries act (((σ0, q0) :: (σ1, q1) :: rest') ++ [(σ, q)]) +
          1 + inconsistentBoundaries act ((τ, q') :: v_rest) := by
        rw [h_app, h_ib1, h_ib2, ih]
        omega
      simpa [List.append_assoc] using h_res

private theorem split_at_first_inconsistency {Sym Lab : Type} [DecidableEq Lab]
    (act : Sym → Lab → Lab) (w : List (Sym × Lab))
    (hpos : 0 < inconsistentBoundaries act w) :
    ∃ (u_pre : List (Sym × Lab)) (σ : Sym) (q : Lab) (τ : Sym) (q' : Lab)
      (v_rest : List (Sym × Lab)) (q0 : Lab),
      w = (u_pre ++ [(σ, q)]) ++ ((τ, q') :: v_rest) ∧
      q' ≠ act σ q ∧
      u_pre ++ [(σ, q)] = labelStr act q0 ((u_pre ++ [(σ, q)]).map Prod.fst) ∧
      inconsistentBoundaries act ((τ, q') :: v_rest) < inconsistentBoundaries act w := by
  induction w with
  | nil => simp [inconsistentBoundaries] at hpos
  | cons a rest ih =>
    rcases a with ⟨σ, q⟩
    cases rest with
    | nil => simp [inconsistentBoundaries] at hpos
    | cons b tail =>
      rcases b with ⟨τ, q'⟩
      by_cases hq' : q' = act σ q
      · have htail_pos : 0 < inconsistentBoundaries act ((τ, q') :: tail) := by
          have h0 := hpos
          simp only [inconsistentBoundaries] at h0
          rw [if_pos hq', Nat.zero_add] at h0
          exact h0
        obtain ⟨u_pre, σ1, q1, τ1, q1', v_rest, q0, hsplit, hne, hlab, hlt⟩ := ih htail_pos
        have hq0_eq : q' = q0 := by
          cases u_pre with
          | nil =>
            simp only [List.nil_append, List.cons_append] at hsplit hlab
            injection hsplit with hhd _
            injection hhd with _ hq1'
            simp only [List.map_cons, List.map_nil, labelStr] at hlab
            injection hlab with hhd2 _
            injection hhd2 with _ hq0'
            exact hq1'.trans hq0'
          | cons x xs =>
            rcases x with ⟨σx, qx⟩
            simp only [List.cons_append, List.map_cons, labelStr] at hsplit hlab
            injection hsplit with hx1 _
            injection hlab with hx2 _
            injection hx1 with _ hqx1
            injection hx2 with _ hqx2
            exact hqx1.trans hqx2
        refine ⟨(σ, q) :: u_pre, σ1, q1, τ1, q1', v_rest, q, ?_, hne, ?_, ?_⟩
        · simpa [List.cons_append] using congrArg ((σ, q) :: ·) hsplit
        · simp only [List.cons_append, List.map_cons, labelStr]
          congr 1
          rw [← hq', hq0_eq]
          exact hlab
        · have h0 : inconsistentBoundaries act ((σ, q) :: (τ, q') :: tail) =
              (if q' = act σ q then 0 else 1) + inconsistentBoundaries act ((τ, q') :: tail) := rfl
          rw [h0, if_pos hq', Nat.zero_add]
          exact hlt
      · refine ⟨[], σ, q, τ, q', tail, q, rfl, hq', by simp [labelStr], ?_⟩
        simp only [inconsistentBoundaries, hq', ↓reduceIte]
        omega

private theorem step_labelSRS_inconsistent_le {Sym Lab : Type} [DecidableEq Lab]
    (act : Sym → Lab → Lab) (qs : List Lab) (R : SRS Sym)
    (hne_lhs : ∀ r ∈ R, r.lhs ≠ [])
    (hmodel : ∀ r ∈ R, ∀ q : Lab, evalState act r.lhs q = evalState act r.rhs q)
    {w w' : List (Sym × Lab)}
    (hstep : Step (labelSRS act qs R) w w') :
    inconsistentBoundaries act w' ≤ inconsistentBoundaries act w := by
  obtain ⟨p, q, r_lab, hr_lab, hw, hw'⟩ := step_iff.mp hstep
  simp only [labelSRS, List.mem_flatMap, List.mem_map] at hr_lab
  obtain ⟨r, hr, q1, _, rfl⟩ := hr_lab
  subst hw hw'
  have hl_ne : r.lhs ≠ [] := hne_lhs r hr
  have hmod : evalState act r.lhs q1 = evalState act r.rhs q1 := hmodel r hr q1
  -- Decompose boundaries around `labelStr act q1 s`
  have h_cons_split : ∀ (u v : List (Sym × Lab)) (s : List Sym) (qs0 : Lab),
      s ≠ [] →
      inconsistentBoundaries act (u ++ labelStr act qs0 s ++ v) =
        inconsistentBoundaries act u +
        (match u.getLast? with | none => 0 | some (σp, qp) => if qs0 = act σp qp then 0 else 1) +
        (match v.head? with | none => 0 | some (_, qv) => if qv = evalState act s qs0 then 0 else 1) +
        inconsistentBoundaries act v := by
    intro u v s qs0 hsne
    have hs_lab_ne : labelStr act qs0 s ≠ [] := by
      intro hnil
      apply hsne
      have := congrArg List.length hnil
      rw [labelStr_length] at this
      exact List.eq_nil_of_length_eq_zero this
    have h_mid : ∀ (x : List Sym) (qx : Lab) (v0 : List (Sym × Lab)), x ≠ [] →
        inconsistentBoundaries act (labelStr act qx x ++ v0) =
          (match v0.head? with | none => 0 | some (_, qv) => if qv = evalState act x qx then 0 else 1) +
          inconsistentBoundaries act v0 := by
      intro x
      induction x with
      | nil => intro _ _ h; exact False.elim (h rfl)
      | cons a xs ihx =>
        intro qx v0 _
        cases xs with
        | nil =>
          cases v0 with
          | nil => simp [labelStr, evalState, inconsistentBoundaries]
          | cons b bs =>
            rcases b with ⟨τ, qv⟩
            simp [labelStr, evalState, inconsistentBoundaries]
        | cons c cs =>
          have ihx' := ihx (act a qx) v0 (List.cons_ne_nil c cs)
          have h_ib : inconsistentBoundaries act (labelStr act qx (a :: c :: cs) ++ v0) =
              inconsistentBoundaries act (labelStr act (act a qx) (c :: cs) ++ v0) := by
            simp only [labelStr, List.cons_append, inconsistentBoundaries, eq_self, ↓reduceIte, Nat.zero_add]
            rfl
          have h_ev : evalState act (a :: c :: cs) qx = evalState act (c :: cs) (act a qx) := rfl
          rw [h_ib, ihx', h_ev]
    have h_left : ∀ (u0 v0 : List (Sym × Lab)), v0 ≠ [] →
        (∀ x ∈ v0.head?, True) →
        inconsistentBoundaries act (u0 ++ v0) =
          inconsistentBoundaries act u0 +
          (match u0.getLast?, v0.head? with
           | some (σp, qp), some (_, q1') => if q1' = act σp qp then 0 else 1
           | _, _ => 0) +
          inconsistentBoundaries act v0 := by
      intro u0
      induction u0 with
      | nil => intro v0 _ _; simp [inconsistentBoundaries]
      | cons a us ihu =>
        intro v0 hv0 _
        rcases a with ⟨σ, qa⟩
        cases us with
        | nil =>
          cases v0 with
          | nil => exact False.elim (hv0 rfl)
          | cons b bs =>
            rcases b with ⟨τ, qb⟩
            simp [inconsistentBoundaries]
        | cons c cs =>
          have ihu' := ihu v0 hv0 (fun _ _ => trivial)
          rcases c with ⟨σc, qc⟩
          have h_app : ((σ, qa) :: (σc, qc) :: cs) ++ v0 = (σ, qa) :: (((σc, qc) :: cs) ++ v0) := rfl
          have h_ib1 : inconsistentBoundaries act ((σ, qa) :: (((σc, qc) :: cs) ++ v0)) =
              (if qc = act σ qa then 0 else 1) +
                inconsistentBoundaries act (((σc, qc) :: cs) ++ v0) := rfl
          have h_ib2 : inconsistentBoundaries act ((σ, qa) :: (σc, qc) :: cs) =
              (if qc = act σ qa then 0 else 1) + inconsistentBoundaries act ((σc, qc) :: cs) := rfl
          have hlast : ((σ, qa) :: (σc, qc) :: cs).getLast? = ((σc, qc) :: cs).getLast? := rfl
          rw [h_app, h_ib1, h_ib2, hlast, ihu']
          omega
    have hhead_lab : (labelStr act qs0 s).head? = some (s.head hsne, qs0) := by
      cases s with
      | nil => exact False.elim (hsne rfl)
      | cons σ rest => simp [labelStr]
    rw [List.append_assoc, h_left u (labelStr act qs0 s ++ v)
      (List.append_ne_nil_of_left_ne_nil hs_lab_ne v) (fun _ _ => trivial)]
    have hhead_app : (labelStr act qs0 s ++ v).head? = (labelStr act qs0 s).head? := by
      cases h : labelStr act qs0 s with
      | nil => exact False.elim (hs_lab_ne h)
      | cons _ _ => rfl
    rw [hhead_app, hhead_lab, h_mid s qs0 v hsne]
    cases u.getLast? with
    | none => simp; omega
    | some p0 => rcases p0 with ⟨σp, qp⟩; simp; omega
  rw [h_cons_split p q r.lhs q1 hl_ne]
  by_cases hrhs : r.rhs = []
  · rw [hrhs]
    simp only [labelStr, List.append_nil]
    have hq1_eq : evalState act r.lhs q1 = q1 := by rw [hmod, hrhs]; rfl
    rw [hq1_eq]
    cases p with
    | nil =>
      simp only [List.nil_append, List.getLast?_nil, inconsistentBoundaries, Nat.add_zero, Nat.zero_add]
      omega
    | cons a ps =>
      cases q with
      | nil =>
        simp only [List.append_nil, List.head?_nil, inconsistentBoundaries, Nat.add_zero]
        omega
      | cons b qs' =>
        have h_pq : ∀ (u0 : List (Sym × Lab)) (τ : Sym) (qv : Lab) (bs : List (Sym × Lab)),
            u0 ≠ [] →
            inconsistentBoundaries act (u0 ++ (τ, qv) :: bs) =
              inconsistentBoundaries act u0 +
              (match u0.getLast? with | none => 0 | some (σp, qp) => if qv = act σp qp then 0 else 1) +
              inconsistentBoundaries act ((τ, qv) :: bs) := by
          intro u0 τ qv bs hu0
          induction u0 with
          | nil => exact False.elim (hu0 rfl)
          | cons x xs ihx =>
            rcases x with ⟨σx, qx⟩
            cases xs with
            | nil => simp [inconsistentBoundaries]
            | cons y ys =>
              have ihx' := ihx (List.cons_ne_nil y ys)
              rcases y with ⟨σy, qy⟩
              have h_app : ((σx, qx) :: (σy, qy) :: ys) ++ ((τ, qv) :: bs) =
                  (σx, qx) :: (((σy, qy) :: ys) ++ ((τ, qv) :: bs)) := rfl
              have h_ib1 : inconsistentBoundaries act ((σx, qx) :: (((σy, qy) :: ys) ++ ((τ, qv) :: bs))) =
                  (if qy = act σx qx then 0 else 1) +
                    inconsistentBoundaries act (((σy, qy) :: ys) ++ ((τ, qv) :: bs)) := rfl
              have h_ib2 : inconsistentBoundaries act ((σx, qx) :: (σy, qy) :: ys) =
                  (if qy = act σx qx then 0 else 1) + inconsistentBoundaries act ((σy, qy) :: ys) := rfl
              have hlast : ((σx, qx) :: (σy, qy) :: ys).getLast? = ((σy, qy) :: ys).getLast? := rfl
              rw [h_app, h_ib1, h_ib2, hlast, ihx']
              omega
        rcases b with ⟨τ, qv⟩
        rw [h_pq (a :: ps) τ qv qs' (List.cons_ne_nil a ps)]
        simp only [List.head?_cons]
        cases hlast : (a :: ps).getLast? with
        | none => simp [List.getLast?_eq_none_iff] at hlast
        | some p0 =>
          rcases p0 with ⟨σp, qp⟩
          by_cases h1 : q1 = act σp qp <;> by_cases h2 : qv = q1 <;> by_cases h3 : qv = act σp qp
          all_goals simp [h1, h2, h3] at * <;> omega
  · rw [h_cons_split p q r.rhs q1 hrhs, hmod]
    exact Nat.le_refl _

/-- Splitting a single step across an inconsistent boundary `(u ++ [(σ, q)]) ++ ((τ, q') :: v_rest)`. -/
private theorem step_split_inconsistent_boundary {Sym Lab : Type} [DecidableEq Lab]
    (act : Sym → Lab → Lab) (qs : List Lab) (R : SRS Sym)
    (hne_lhs : ∀ r ∈ R, r.lhs ≠ [])
    (_hmodel : ∀ r ∈ R, ∀ q : Lab, evalState act r.lhs q = evalState act r.rhs q)
    {R_sub : SRS (Sym × Lab)} (hsub : ∀ r ∈ R_sub, r ∈ labelSRS act qs R)
    {u v w : List (Sym × Lab)} {σ τ : Sym} {q q' : Lab}
    (hu_last : u.getLast? = some (σ, q))
    (hv_head : v.head? = some (τ, q'))
    (hne : q' ≠ act σ q)
    (hstep : Step R_sub (u ++ v) w) :
    (∃ u', w = u' ++ v ∧ Step R_sub u u') ∨
    (∃ v', w = u ++ v' ∧ Step R_sub v v') := by
  obtain ⟨p, suf, r_lab, hr_sub, huv_eq, hw_eq⟩ := step_iff.mp hstep
  have hr_mem := hsub r_lab hr_sub
  simp only [labelSRS, List.mem_flatMap, List.mem_map] at hr_mem
  obtain ⟨r, hr, q1, _, hr_eq⟩ := hr_mem
  have hlhs_ne : r_lab.lhs ≠ [] := by
    rw [← hr_eq]
    intro hnil
    have := congrArg List.length hnil
    rw [labelStr_length] at this
    exact hne_lhs r hr (List.eq_nil_of_length_eq_zero this)
  by_cases hle : u.length ≤ p.length
  · right
    have hp_eq : p = u ++ p.drop u.length := by
      have ht := congrArg (List.take u.length) huv_eq
      rw [List.take_left' rfl, List.append_assoc, List.take_append_of_le_length hle] at ht
      calc p = p.take u.length ++ p.drop u.length := (List.take_append_drop u.length p).symm
        _ = u ++ p.drop u.length := by rw [← ht]
    have hv_eq : v = p.drop u.length ++ r_lab.lhs ++ suf := by
      have h1 : u ++ v = u ++ (p.drop u.length ++ r_lab.lhs ++ suf) := by
        calc u ++ v = p ++ r_lab.lhs ++ suf := huv_eq
          _ = (u ++ p.drop u.length) ++ r_lab.lhs ++ suf := by rw [← hp_eq]
          _ = u ++ (p.drop u.length ++ r_lab.lhs ++ suf) := by simp [List.append_assoc]
      exact List.append_cancel_left h1
    refine ⟨p.drop u.length ++ r_lab.rhs ++ suf, ?_, ?_⟩
    · rw [hw_eq, hp_eq]
      simp [List.append_assoc]
    · rw [hv_eq]
      exact Step.mk (p.drop u.length) suf r_lab hr_sub
  · have hlt : p.length < u.length := Nat.lt_of_not_le hle
    by_cases hcross : u.length < p.length + r_lab.lhs.length
    · exfalso
      -- Index `u.length - 1` and `u.length` both lie inside `r_lab.lhs`
      let k := u.length - 1 - p.length
      have hu_pos : 0 < u.length := by
        cases u with
        | nil => simp at hu_last
        | cons _ _ => simp
      have hk_lt : k + 1 < r_lab.lhs.length := by omega
      have hk_u : p.length + k = u.length - 1 := by omega
      have hk1_u : p.length + (k + 1) = u.length := by omega
      have get_u_last : (u ++ v)[u.length - 1]? = some (σ, q) := by
        rw [List.getElem?_append_left (by omega)]
        cases hrev : u.reverse with
        | nil =>
          have : u = [] := by simpa using congrArg List.reverse hrev
          subst this; simp at hu_last
        | cons x xs =>
          have hu_eq : u = xs.reverse ++ [x] := by
            have := congrArg List.reverse hrev
            simpa using this
          have hx : x = (σ, q) := by
            rw [hu_eq, List.getLast?_append] at hu_last
            simp at hu_last
            exact hu_last
          subst hx
          rw [hu_eq, List.length_append]
          simp
      have get_v_head : (u ++ v)[u.length]? = some (τ, q') := by
        rw [List.getElem?_append_right (Nat.le_refl _)]
        cases v with
        | nil => simp at hv_head
        | cons y ys =>
          simp at hv_head
          subst hv_head
          simp
      have get_lhs_k : (p ++ r_lab.lhs ++ suf)[u.length - 1]? = r_lab.lhs[k]? := by
        rw [List.append_assoc, List.getElem?_append_right (by omega)]
        rw [List.getElem?_append_left (by omega)]
      have get_lhs_k1 : (p ++ r_lab.lhs ++ suf)[u.length]? = r_lab.lhs[k + 1]? := by
        rw [List.append_assoc, List.getElem?_append_right (by omega)]
        rw [List.getElem?_append_left (by omega)]
        congr 1
        omega
      have h_k : r_lab.lhs[k]? = some (σ, q) := by
        rw [← get_lhs_k, ← huv_eq, get_u_last]
      have h_k1 : r_lab.lhs[k + 1]? = some (τ, q') := by
        rw [← get_lhs_k1, ← huv_eq, get_v_head]
      have hadj : ∀ (s : List Sym) (qs0 : Lab) (j : Nat) (a b : Sym) (qa qb : Lab),
          (labelStr act qs0 s)[j]? = some (a, qa) →
          (labelStr act qs0 s)[j + 1]? = some (b, qb) →
          qb = act a qa := by
        intro s
        induction s with
        | nil => intro qs0 j a b qa qb h0 _; simp [labelStr] at h0
        | cons x xs ihs =>
          intro qs0 j a b qa qb h0 h1
          cases j with
          | zero =>
            simp only [labelStr, List.getElem?_cons_zero] at h0
            injection h0 with h0'
            injection h0' with hxa hqa
            subst hxa hqa
            cases xs with
            | nil => simp [labelStr] at h1
            | cons y ys =>
              simp only [labelStr, List.getElem?_cons_succ, List.getElem?_cons_zero] at h1
              injection h1 with h1'
              injection h1' with _ hqb
              exact hqb.symm
          | succ j' =>
            simp only [labelStr, List.getElem?_cons_succ] at h0 h1
            exact ihs (act x qs0) j' a b qa qb h0 h1
      rw [← hr_eq] at h_k h_k1
      exact hne (hadj r.lhs q1 k σ τ q q' h_k h_k1)
    · have hle_u : p.length + r_lab.lhs.length ≤ u.length := Nat.le_of_not_lt hcross
      left
      let u' := u.drop (p.length + r_lab.lhs.length)
      have htp : u.take p.length = p := by
        have ht := congrArg (List.take p.length) huv_eq
        rw [List.take_append_of_le_length (by omega), List.append_assoc, List.take_left' rfl] at ht
        exact ht
      have hu_drop : u.drop p.length = r_lab.lhs ++ u' := by
        have hd := congrArg (List.drop p.length) huv_eq
        rw [List.drop_append_of_le_length (by omega), List.append_assoc,
          List.drop_left' rfl] at hd
        have hlen_d : r_lab.lhs.length ≤ (u.drop p.length).length := by simp; omega
        have ht2 := congrArg (List.take r_lab.lhs.length) hd
        rw [List.take_append_of_le_length hlen_d, List.take_left' rfl] at ht2
        calc u.drop p.length
            = (u.drop p.length).take r_lab.lhs.length ++
              (u.drop p.length).drop r_lab.lhs.length :=
                (List.take_append_drop r_lab.lhs.length (u.drop p.length)).symm
          _ = r_lab.lhs ++ u' := by rw [ht2, List.drop_drop]
      have hu_eq : u = p ++ r_lab.lhs ++ u' := by
        calc u = u.take p.length ++ u.drop p.length := (List.take_append_drop p.length u).symm
          _ = p ++ (r_lab.lhs ++ u') := by rw [htp, hu_drop]
          _ = p ++ r_lab.lhs ++ u' := by simp [List.append_assoc]
      have hsuf_eq : suf = u' ++ v := by
        have hc : p ++ r_lab.lhs ++ (u' ++ v) = p ++ r_lab.lhs ++ suf := by
          calc p ++ r_lab.lhs ++ (u' ++ v)
              = (p ++ r_lab.lhs ++ u') ++ v := by simp [List.append_assoc]
            _ = u ++ v := by rw [← hu_eq]
            _ = p ++ r_lab.lhs ++ suf := huv_eq
        exact (List.append_cancel_left
          (by simpa [List.append_assoc] using hc : (p ++ r_lab.lhs) ++ (u' ++ v) = (p ++ r_lab.lhs) ++ suf)).symm
      refine ⟨p ++ r_lab.rhs ++ u', ?_, ?_⟩
      · rw [hw_eq, hsuf_eq]
        simp [List.append_assoc]
      · rw [hu_eq]
        exact Step.mk p u' r_lab hr_sub

private theorem compress_stuttering_step {α : Type} {R : SRS α}
    (a : Nat → List α) (P_hit : Nat → Prop)
    (hstep : ∀ i, (P_hit i ∧ Step R (a i) (a (i + 1))) ∨ (¬ P_hit i ∧ a (i + 1) = a i))
    (hinf : ∀ k, ∃ i, k ≤ i ∧ P_hit i) :
    ∃ g : Nat → List α, g 0 = a 0 ∧ ∀ i, Step R (g i) (g (i + 1)) := by
  classical
  have hmin : ∀ k, ∃ i, k ≤ i ∧ P_hit i ∧ ∀ m, k ≤ m → m < i → ¬ P_hit m := by
    intro k
    obtain ⟨i0, hki0, hi0⟩ := hinf k
    induction i0 using Nat.strongRecOn generalizing k with
    | ind m ih =>
      by_cases hlt : ∃ j, k ≤ j ∧ j < m ∧ P_hit j
      · obtain ⟨j, hkj, hjm, hj⟩ := hlt
        exact ih j hjm k hkj hj
      · exact ⟨m, hki0, hi0, fun j hkj hjm hpj => hlt ⟨j, hkj, hjm, hpj⟩⟩
  let nextIdx : Nat → Nat := fun k => Classical.choose (hmin k)
  have next_spec : ∀ k, k ≤ nextIdx k ∧ P_hit (nextIdx k) ∧
      ∀ m, k ≤ m → m < nextIdx k → ¬ P_hit m :=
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
      have hnot : ¬ P_hit (k + d) := (next_spec k).2.2 (k + d) (Nat.le_add_right k d) hlt
      have heq_step : a (k + d + 1) = a (k + d) := by
        rcases hstep (k + d) with ⟨hp, _⟩ | ⟨_, heq⟩
        · exact False.elim (hnot hp)
        · exact heq
      rw [← Nat.add_assoc, heq_step]
      exact ih (Nat.le_add_right k d) hk_d
  refine ⟨fun n => a (idx n), rfl, fun n => ?_⟩
  have hnext : a (idx n) = a (nextIdx (idx n)) :=
    ha_const (idx n) (nextIdx (idx n)) (next_spec (idx n)).1 (Nat.le_refl _)
  change Step R (a (idx n)) (a (nextIdx (idx n) + 1))
  rw [hnext]
  rcases hstep (nextIdx (idx n)) with ⟨_, hst⟩ | ⟨hnot, _⟩
  · exact hst
  · exact False.elim (hnot (next_spec (idx n)).2.1)

/-- **Theorem 1 (`sn_label_diff_iff_vt`)**: Generic visitation equivalence over any finite
    SRS `R` with non-empty rule LHSs and valid finite semantic model `(act, qs)`,
    under step-disjointness `hdisj` between `R \ X` and `X` on consistently labelled strings. -/
theorem sn_label_diff_iff_vt {Sym Lab : Type} [DecidableEq Sym] [DecidableEq Lab]
    (act : Sym → Lab → Lab) (qs : List Lab) (R : SRS Sym) (X : SRS (Sym × Lab))
    (hne : qs ≠ []) (hcov : ∀ q : Lab, q ∈ qs)
    (hne_lhs : ∀ r ∈ R, r.lhs ≠ [])
    (hchk : checkSemanticModel act qs R = true)
    (hdisj : ∀ q0 s t, Step (labelledComplement (labelSRS act qs R) X)
      (labelStr act q0 s) (labelStr act q0 t) →
      ¬ Step X (labelStr act q0 s) (labelStr act q0 t)) :
    SN (labelledComplement (labelSRS act qs R) X) ↔
      ∀ (q0 : Lab) (s0 : List Sym) (f : Nat → List Sym),
        f 0 = s0 → (∀ i, Step R (f i) (f (i + 1))) →
        ∀ k : Nat, ∃ i, k ≤ i ∧
          Step X (labelStr act q0 (f i)) (labelStr act q0 (f (i + 1))) := by
  let _ := hne
  have hmodel : ∀ r ∈ R, ∀ q : Lab, evalState act r.lhs q = evalState act r.rhs q := by
    unfold checkSemanticModel at hchk
    simp only [List.all_eq_true, decide_eq_true_eq] at hchk
    exact fun r hr q => hchk r hr q (hcov q)
  let R_avoid := labelledComplement (labelSRS act qs R) X
  have hsub_T : ∀ r ∈ R_avoid, r ∈ labelSRS act qs R :=
    fun r hr => (List.mem_filter.mp hr).1
  have hne_avoid : ∀ r ∈ R_avoid, r.lhs ≠ [] := by
    intro r hr
    have hmem := hsub_T r hr
    simp only [labelSRS, List.mem_flatMap, List.mem_map] at hmem
    obtain ⟨r0, hr0, q1, _, rfl⟩ := hmem
    intro hnil
    have := congrArg List.length hnil
    rw [labelStr_length] at this
    exact hne_lhs r0 hr0 (List.eq_nil_of_length_eq_zero this)
  constructor
  · intro hsn q0 s0 f hf0 hfstep k
    apply Classical.byContradiction
    intro hno
    have havoid : ∀ i, k ≤ i → ¬ Step X (labelStr act q0 (f i)) (labelStr act q0 (f (i + 1))) :=
      fun i hki hX => hno ⟨i, hki, hX⟩
    have hg_step : ∀ j, Step R_avoid (labelStr act q0 (f (k + j))) (labelStr act q0 (f (k + j + 1))) := by
      intro j
      have hstep_T := step_labelStr_pub act qs R hcov hmodel q0 (hfstep (k + j))
      obtain ⟨r, hr, sp, sq, hs_eq, hw_eq, hstep_one⟩ :=
        step_labelSRS_split_step act qs R hne_lhs hmodel hstep_T
      let r_lab : Rule (Sym × Lab) :=
        { lhs := labelStr act (evalState act sp q0) r.lhs
          rhs := labelStr act (evalState act sp q0) r.rhs }
      have hr_T : r_lab ∈ labelSRS act qs R := by
        simp only [labelSRS, List.mem_flatMap, List.mem_map]
        exact ⟨r, hr, evalState act sp q0, hcov _, rfl⟩
      have hr_notX : r_lab ∉ X := by
        intro hrX
        apply havoid (k + j) (Nat.le_add_right k j)
        simpa [Nat.add_assoc] using hstep_one.mono (fun x hx => by simp at hx; subst hx; exact hrX)
      have hr_av : r_lab ∈ R_avoid := List.mem_filter.mpr ⟨hr_T, by simp [hr_notX]⟩
      simpa [Nat.add_assoc] using hstep_one.mono (fun x hx => by simp at hx; subst hx; exact hr_av)
    exact hsn (labelStr act q0 (f k)) trivial ⟨fun j => labelStr act q0 (f (k + j)), rfl, hg_step⟩
  · intro hvt
    have hbound : ∀ n (f : Nat → List (Sym × Lab)),
        inconsistentBoundaries act (f 0) = n →
        (∀ i, Step R_avoid (f i) (f (i + 1))) → False := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro f hlen hfstep
        cases n with
        | zero =>
          rcases (inconsistentBoundaries_zero_iff act (f 0)).mp hlen with hnil | ⟨q0, hlab0⟩
          · obtain ⟨p, q, r, hr, h0, _⟩ := step_iff.mp (hfstep 0)
            rw [hnil] at h0
            have h0len := congrArg List.length h0
            simp only [List.length_nil, List.length_append] at h0len
            exact hne_avoid r hr (List.eq_nil_of_length_eq_zero (by omega))
          · have hcons : ∀ i, f i = labelStr act q0 ((f i).map Prod.fst) ∧
                Step R ((f i).map Prod.fst) ((f (i + 1)).map Prod.fst) := by
              intro i
              induction i with
              | zero =>
                have hst0 := step_labelSRS_consistent act qs R hne_lhs hmodel
                  (hlab0 ▸ (hfstep 0).mono hsub_T)
                exact ⟨hlab0, by simpa [labelStr_map_fst] using hst0.2⟩
              | succ j ihj =>
                have hfj : f (j + 1) = labelStr act q0 ((f (j + 1)).map Prod.fst) := by
                  have hstj := step_labelSRS_consistent act qs R hne_lhs hmodel
                    (ihj.1 ▸ (hfstep j).mono hsub_T)
                  exact hstj.1
                have hst_next := step_labelSRS_consistent act qs R hne_lhs hmodel
                  (hfj ▸ (hfstep (j + 1)).mono hsub_T)
                exact ⟨hfj, hst_next.2⟩
            obtain ⟨i, _, hXi⟩ := hvt q0 ((f 0).map Prod.fst) (fun j => (f j).map Prod.fst)
              rfl (fun j => (hcons j).2) 0
            have hfi := (hcons i).1
            have hfi1 := (hcons (i + 1)).1
            exact hdisj q0 ((f i).map Prod.fst) ((f (i + 1)).map Prod.fst)
              (hfi ▸ hfi1 ▸ hfstep i) hXi
        | succ m =>
          have hpos : 0 < inconsistentBoundaries act (f 0) := by omega
          obtain ⟨u_pre, σ, q, τ, q', v_rest, q0, hf0_eq, hne_b, hu_lab, hv_lt⟩ :=
            split_at_first_inconsistency act (f 0) hpos
          let u0 := u_pre ++ [(σ, q)]
          let v0 := (τ, q') :: v_rest
          have hv0_lt : inconsistentBoundaries act v0 < m + 1 := by
            simpa [v0, hlen] using hv_lt
          have hu0_last : u0.getLast? = some (σ, q) := by simp [u0]
          have hv0_head : v0.head? = some (τ, q') := rfl
          let SplitState (i : Nat) : Prop :=
            ∃ u v : List (Sym × Lab), ∃ σi τi qi qi',
              f i = u ++ v ∧ u.getLast? = some (σi, qi) ∧ v.head? = some (τi, qi') ∧
              qi' ≠ act σi qi ∧
              inconsistentBoundaries act u = 0 ∧
              inconsistentBoundaries act v ≤ inconsistentBoundaries act v0
          have hu0_ib : inconsistentBoundaries act u0 = 0 := by
            dsimp only [u0]
            rw [hu_lab]
            exact inconsistentBoundaries_labelStr act q0 _
          have hSS0 : SplitState 0 :=
            ⟨u0, v0, σ, τ, q, q', hf0_eq, hu0_last, hv0_head, hne_b, hu0_ib, Nat.le_refl _⟩
          by_cases hall : ∀ i, SplitState i
          · classical
            let stepPair : ∀ i, (u : List (Sym × Lab)) → (v : List (Sym × Lab)) →
                f i = u ++ v →
                (∃ σi τi qi qi', u.getLast? = some (σi, qi) ∧ v.head? = some (τi, qi') ∧
                  qi' ≠ act σi qi ∧ inconsistentBoundaries act u = 0 ∧
                  inconsistentBoundaries act v ≤ inconsistentBoundaries act v0) →
                ∃ p' : (List (Sym × Lab) × List (Sym × Lab)) × Bool,
                  f (i + 1) = p'.1.1 ++ p'.1.2 ∧
                  (if p'.2 then p'.1.2 = v ∧ Step R_avoid u p'.1.1
                   else p'.1.1 = u ∧ Step R_avoid v p'.1.2) ∧
                  (∃ σ' τ' q1' q2', p'.1.1.getLast? = some (σ', q1') ∧
                    p'.1.2.head? = some (τ', q2') ∧ q2' ≠ act σ' q1' ∧
                    inconsistentBoundaries act p'.1.1 = 0 ∧
                    inconsistentBoundaries act p'.1.2 ≤ inconsistentBoundaries act v0) := by
              intro i u v hfi ⟨σi, τi, qi, qi', hul, hvh, hnei, hu0z, hvle⟩
              have hst_i : Step R_avoid (u ++ v) (f (i + 1)) := hfi ▸ hfstep i
              rcases step_split_inconsistent_boundary act qs R hne_lhs hmodel hsub_T hul hvh hnei hst_i with
                ⟨u', hfi1, hstu⟩ | ⟨v', hfi1, hstv⟩
              · by_cases hu'nil : u' = []
                · exfalso
                  rw [hu'nil, List.nil_append] at hfi1
                  have hlt_n : inconsistentBoundaries act (f (i + 1)) < m + 1 := by
                    rw [hfi1, ← hlen]
                    exact Nat.lt_of_le_of_lt hvle hv_lt
                  exact ih (inconsistentBoundaries act (f (i + 1))) hlt_n
                    (fun k => f (i + 1 + k)) rfl (fun k => by simpa [Nat.add_assoc] using hfstep (i + 1 + k))
                · have hlast_u' : ∃ σ' q1', u'.getLast? = some (σ', q1') := by
                    cases hrev : u'.reverse with
                    | nil =>
                      exfalso; apply hu'nil
                      simpa using congrArg List.reverse hrev
                    | cons x xs =>
                      rcases x with ⟨σ', q1'⟩
                      have hu'_eq : u' = xs.reverse ++ [(σ', q1')] := by
                        simpa using congrArg List.reverse hrev
                      exact ⟨σ', q1', by rw [hu'_eq, List.getLast?_append]; simp⟩
                  obtain ⟨σ', q1', hul'⟩ := hlast_u'
                  obtain ⟨q0u, hu_lab_u⟩ := ((inconsistentBoundaries_zero_iff act u).mp hu0z).resolve_left
                    (by intro hnil; rw [hnil] at hul; simp at hul)
                  have hstu_cons := step_labelSRS_consistent act qs R hne_lhs hmodel
                    (hu_lab_u ▸ hstu.mono hsub_T)
                  have hu'z : inconsistentBoundaries act u' = 0 := by
                    rw [hstu_cons.1]
                    exact inconsistentBoundaries_labelStr act q0u _
                  have h_out_eq : ∀ (s : List Sym) (qs0 : Lab) (σx : Sym) (qx : Lab),
                      (labelStr act qs0 s).getLast? = some (σx, qx) →
                      evalState act s qs0 = act σx qx := by
                    intro s
                    induction s with
                    | nil => intro qs0 σx qx h; simp [labelStr] at h
                    | cons a xs ihs =>
                      intro qs0 σx qx h
                      cases xs with
                      | nil =>
                        simp only [labelStr, List.getLast?_singleton] at h
                        injection h with h1
                        injection h1 with ha hq
                        subst ha hq; rfl
                      | cons b bs =>
                        have hlast_c : ((a, qs0) :: labelStr act (act a qs0) (b :: bs)).getLast? =
                            (labelStr act (act a qs0) (b :: bs)).getLast? := by
                          cases h_l : labelStr act (act a qs0) (b :: bs) with
                          | nil =>
                            have := congrArg List.length h_l
                            simp [labelStr_length] at this
                          | cons y ys => rfl
                        change ((a, qs0) :: labelStr act (act a qs0) (b :: bs)).getLast? = some (σx, qx) at h
                        rw [hlast_c] at h
                        exact ihs (act a qs0) σx qx h
                  have hq1_eq : act σ' q1' = act σi qi := by
                    have h1 := h_out_eq (u'.map Prod.fst) q0u σ' q1' (by rw [← hstu_cons.1]; exact hul')
                    have h2 := h_out_eq (u.map Prod.fst) q0u σi qi (by rw [← hu_lab_u]; exact hul)
                    have hstep_r := hstu_cons.2
                    obtain ⟨pu, qu, ru, hru, hu_map, hu'_map⟩ := step_iff.mp hstep_r
                    rw [← h1, ← h2, hu_map, hu'_map]
                    simp only [evalState_append]
                    rw [hmodel ru hru (evalState act pu q0u)]
                  refine ⟨((u', v), true), hfi1, ⟨rfl, hstu⟩,
                    σ', τi, q1', qi', hul', hvh, by rw [hq1_eq]; exact hnei, hu'z, hvle⟩
              · have hv'le : inconsistentBoundaries act v' ≤ inconsistentBoundaries act v0 :=
                  Nat.le_trans (step_labelSRS_inconsistent_le act qs R hne_lhs hmodel (hstv.mono hsub_T)) hvle
                by_cases hv'nil : v' = []
                · exfalso
                  rw [hv'nil, List.append_nil] at hfi1
                  have hlt_n : inconsistentBoundaries act (f (i + 1)) < m + 1 := by
                    rw [hfi1, hu0z]
                    omega
                  exact ih (inconsistentBoundaries act (f (i + 1))) hlt_n
                    (fun k => f (i + 1 + k)) rfl (fun k => by simpa [Nat.add_assoc] using hfstep (i + 1 + k))
                · have hhead_v' : ∃ τ' q2', v'.head? = some (τ', q2') := by
                    cases v' with
                    | nil => exact False.elim (hv'nil rfl)
                    | cons y _ => exact ⟨y.1, y.2, rfl⟩
                  obtain ⟨τ', q2', hvh'⟩ := hhead_v'
                  by_cases hnei' : q2' = act σi qi
                  · exfalso
                    obtain ⟨pv, sufv, rv_lab, hrv_sub, hv_eq, hv'_eq⟩ := step_iff.mp hstv
                    have hrv_mem := hsub_T rv_lab hrv_sub
                    simp only [labelSRS, List.mem_flatMap, List.mem_map] at hrv_mem
                    obtain ⟨rv, hrv, qv1, _, hr_eq⟩ := hrv_mem
                    have hmodv := hmodel rv hrv qv1
                    have hlhs_ne_v : rv.lhs ≠ [] := hne_lhs rv hrv
                    have hv'_lt : inconsistentBoundaries act v' < inconsistentBoundaries act v := by
                      cases pv with
                      | nil =>
                        simp only [List.nil_append] at hv_eq hv'_eq
                        have hqv1_eq : qv1 = qi' := by
                          rw [← hr_eq] at hv_eq
                          cases hrl : rv.lhs with
                          | nil => exact False.elim (hlhs_ne_v hrl)
                          | cons σr rrest =>
                            rw [hrl] at hv_eq
                            simp only [labelStr, List.cons_append] at hv_eq
                            rw [hv_eq] at hvh
                            simp at hvh
                            exact hvh.2
                        by_cases hrhs_v : rv.rhs = []
                        · rw [← hr_eq, hrhs_v] at hv'_eq
                          simp only [labelStr, List.nil_append] at hv'_eq
                          have heval_v : evalState act rv.lhs qv1 = qv1 := by rw [hmodv, hrhs_v]; rfl
                          have hq2_ne : q2' ≠ evalState act rv.lhs qv1 := by
                            rw [heval_v, hqv1_eq, hnei']
                            exact hnei.symm
                          rw [← hr_eq] at hv_eq
                          have h_drop_lt : ∀ (s : List Sym) (qs0 : Lab) (bs : List (Sym × Lab))
                              (τ0 : Sym) (q0' : Lab),
                              s ≠ [] → bs.head? = some (τ0, q0') → q0' ≠ evalState act s qs0 →
                              inconsistentBoundaries act bs <
                                inconsistentBoundaries act (labelStr act qs0 s ++ bs) := by
                            intro s qs0 bs τ0 q0' hsne hbs hne_s
                            cases bs with
                            | nil => simp at hbs
                            | cons b0 bs0 =>
                              rcases b0 with ⟨τb, qb⟩
                              simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hbs
                              obtain ⟨rfl, rfl⟩ := hbs
                              clear hv_eq hv'_eq hfi1 hfi
                              induction s generalizing qs0 with
                              | nil => exact False.elim (hsne rfl)
                              | cons a xs ihs =>
                                cases xs with
                                | nil =>
                                  simp [labelStr, evalState, inconsistentBoundaries] at hne_s ⊢
                                  simp [hne_s]
                                | cons c cs =>
                                  have h_ev : evalState act (a :: c :: cs) qs0 = evalState act (c :: cs) (act a qs0) := rfl
                                  have h_ib : inconsistentBoundaries act (labelStr act qs0 (a :: c :: cs) ++ (τb, qb) :: bs0) =
                                      inconsistentBoundaries act (labelStr act (act a qs0) (c :: cs) ++ (τb, qb) :: bs0) := by
                                    simp only [labelStr, List.cons_append, inconsistentBoundaries, eq_self, ↓reduceIte, Nat.zero_add]
                                    rfl
                                  rw [h_ib]
                                  exact ihs (act a qs0) (List.cons_ne_nil c cs) (h_ev ▸ hne_s)
                          rw [hv'_eq, hv_eq]
                          exact h_drop_lt rv.lhs qv1 sufv τ' q2' hlhs_ne_v (hv'_eq ▸ hvh') hq2_ne
                        · exfalso
                          rw [← hr_eq] at hv'_eq
                          cases hrr : rv.rhs with
                          | nil => exact hrhs_v hrr
                          | cons σr rrest =>
                            rw [hrr] at hv'_eq
                            simp only [labelStr, List.cons_append] at hv'_eq
                            rw [hv'_eq] at hvh'
                            simp at hvh'
                            exact hnei (hqv1_eq.symm.trans (hvh'.2.trans hnei'))
                      | cons a ps =>
                        exfalso
                        rw [hv_eq] at hvh
                        rw [hv'_eq] at hvh'
                        simp only [List.cons_append, List.head?_cons] at hvh hvh'
                        rw [hvh] at hvh'
                        injection hvh' with ha
                        have : qi' = q2' := by injection ha
                        exact hnei (this.trans hnei')
                    have hlt_n : inconsistentBoundaries act (f (i + 1)) < m + 1 := by
                      rw [hfi1]
                      have h_le_app := (inconsistentBoundaries_append_le act u v').2
                      rw [hu0z] at h_le_app
                      omega
                    exact ih (inconsistentBoundaries act (f (i + 1))) hlt_n
                      (fun k => f (i + 1 + k)) rfl (fun k => by simpa [Nat.add_assoc] using hfstep (i + 1 + k))
                  · refine ⟨((u, v'), false), hfi1, ⟨rfl, hstv⟩,
                      σi, τ', qi, q2', hul, hvh', hnei', hu0z, hv'le⟩
            let hinv_seq : ∀ i, { p : (List (Sym × Lab) × List (Sym × Lab)) × Bool //
                f i = p.1.1 ++ p.1.2 ∧
                ∃ σi τi qi qi', p.1.1.getLast? = some (σi, qi) ∧ p.1.2.head? = some (τi, qi') ∧
                  qi' ≠ act σi qi ∧ inconsistentBoundaries act p.1.1 = 0 ∧
                  inconsistentBoundaries act p.1.2 ≤ inconsistentBoundaries act v0 } :=
              Nat.rec ⟨((u0, v0), true), hf0_eq, σ, τ, q, q', hu0_last, hv0_head, hne_b,
                hu0_ib, Nat.le_refl _⟩
                fun i st =>
                  let ex := stepPair i st.1.1.1 st.1.1.2 st.2.1 st.2.2
                  ⟨Classical.choose ex, (Classical.choose_spec ex).1, (Classical.choose_spec ex).2.2⟩
            let uSeq : Nat → List (Sym × Lab) := fun i => (hinv_seq i).1.1.1
            let vSeq : Nat → List (Sym × Lab) := fun i => (hinv_seq i).1.1.2
            let isLeft : Nat → Prop := fun i =>
              (Classical.choose (stepPair i (hinv_seq i).1.1.1 (hinv_seq i).1.1.2
                (hinv_seq i).2.1 (hinv_seq i).2.2)).2 = true
            have hstep_uv : ∀ i,
                (isLeft i ∧ Step R_avoid (uSeq i) (uSeq (i + 1)) ∧ vSeq (i + 1) = vSeq i) ∨
                (¬ isLeft i ∧ Step R_avoid (vSeq i) (vSeq (i + 1)) ∧ uSeq (i + 1) = uSeq i) := by
              intro i
              have hsp := (Classical.choose_spec (stepPair i (hinv_seq i).1.1.1 (hinv_seq i).1.1.2
                (hinv_seq i).2.1 (hinv_seq i).2.2)).2.1
              by_cases hb : isLeft i
              · left
                refine ⟨hb, ?_⟩
                change (Classical.choose (stepPair i (hinv_seq i).1.1.1 (hinv_seq i).1.1.2
                  (hinv_seq i).2.1 (hinv_seq i).2.2)).2 = true at hb
                rw [if_pos hb] at hsp
                dsimp only [uSeq, vSeq]
                exact ⟨hsp.2, hsp.1⟩
              · right
                refine ⟨hb, ?_⟩
                have hfb : (Classical.choose (stepPair i (hinv_seq i).1.1.1 (hinv_seq i).1.1.2
                    (hinv_seq i).2.1 (hinv_seq i).2.2)).2 = false := by
                  cases hb' : (Classical.choose (stepPair i (hinv_seq i).1.1.1 (hinv_seq i).1.1.2
                      (hinv_seq i).2.1 (hinv_seq i).2.2)).2
                  · rfl
                  · exact False.elim (hb hb')
                rw [hfb] at hsp
                dsimp only [uSeq, vSeq]
                exact ⟨hsp.2, hsp.1⟩
            by_cases hinfL : ∀ k, ∃ i, k ≤ i ∧ isLeft i
            · obtain ⟨g, hg0, hgstep⟩ := compress_stuttering_step uSeq isLeft
                (fun i => by
                  rcases hstep_uv i with ⟨hl, hst, _⟩ | ⟨hn, _, heq⟩
                  · exact Or.inl ⟨hl, hst⟩
                  · exact Or.inr ⟨hn, heq⟩)
                hinfL
              have hg0_ib : inconsistentBoundaries act (g 0) = 0 := by
                rw [hg0]
                exact hu0_ib
              exact ih 0 (Nat.zero_lt_succ m) g hg0_ib hgstep
            · have hfinL : ∃ k, ∀ i, k ≤ i → ¬ isLeft i :=
                Classical.byContradiction fun hnone => hinfL fun k =>
                  Classical.byContradiction fun hno => hnone ⟨k, fun i hki hli => hno ⟨i, hki, hli⟩⟩
              obtain ⟨k, hk⟩ := hfinL
              have hinfR : ∀ m', ∃ i, m' ≤ i ∧ ¬ isLeft i :=
                fun m' => ⟨max m' k, Nat.le_max_left m' k, hk (max m' k) (Nat.le_max_right m' k)⟩
              obtain ⟨g, hg0, hgstep⟩ := compress_stuttering_step vSeq (fun i => ¬ isLeft i)
                (fun i => by
                  rcases hstep_uv i with ⟨hl, _, heq⟩ | ⟨hn, hst, _⟩
                  · exact Or.inr ⟨fun h => h hl, heq⟩
                  · exact Or.inl ⟨hn, hst⟩)
                hinfR
              have hlt_v0 : inconsistentBoundaries act (g 0) < m + 1 := by
                rw [hg0]
                exact hv0_lt
              exact ih (inconsistentBoundaries act (g 0)) hlt_v0 g rfl hgstep
          · have hex_fail : ∃ i, ¬ SplitState i :=
              Classical.byContradiction fun hno => hall fun i =>
                Classical.byContradiction fun hni => hno ⟨i, hni⟩
            obtain ⟨i0, hi0⟩ := hex_fail
            have hmin_fail : ∃ i, SplitState i ∧ ¬ SplitState (i + 1) := by
              induction i0 with
              | zero => exact False.elim (hi0 hSS0)
              | succ j ihj =>
                by_cases hssj : SplitState j
                · exact ⟨j, hssj, hi0⟩
                · exact ihj hssj
            obtain ⟨i, ⟨u, v, σi, τi, qi, qi', hfi, hul, hvh, hnei, hu0z, hvle⟩, hfail⟩ := hmin_fail
            have hst_i : Step R_avoid (u ++ v) (f (i + 1)) := hfi ▸ hfstep i
            rcases step_split_inconsistent_boundary act qs R hne_lhs hmodel hsub_T hul hvh hnei hst_i with
              ⟨u', hfi1, hstu⟩ | ⟨v', hfi1, hstv⟩
            · by_cases hu'nil : u' = []
              · rw [hu'nil, List.nil_append] at hfi1
                have hlt_n : inconsistentBoundaries act (f (i + 1)) < m + 1 := by
                  rw [hfi1, ← hlen]
                  exact Nat.lt_of_le_of_lt hvle hv_lt
                exact ih (inconsistentBoundaries act (f (i + 1))) hlt_n
                  (fun k => f (i + 1 + k)) rfl (fun k => by simpa [Nat.add_assoc] using hfstep (i + 1 + k))
              · apply hfail
                have hlast_u' : ∃ σ' q1', u'.getLast? = some (σ', q1') := by
                  cases hrev : u'.reverse with
                  | nil =>
                    exfalso; apply hu'nil
                    simpa using congrArg List.reverse hrev
                  | cons x xs =>
                    rcases x with ⟨σ', q1'⟩
                    have hu'_eq : u' = xs.reverse ++ [(σ', q1')] := by
                      simpa using congrArg List.reverse hrev
                    exact ⟨σ', q1', by rw [hu'_eq, List.getLast?_append]; simp⟩
                obtain ⟨σ', q1', hul'⟩ := hlast_u'
                obtain ⟨q0u, hu_lab_u⟩ := ((inconsistentBoundaries_zero_iff act u).mp hu0z).resolve_left
                  (by intro hnil; rw [hnil] at hul; simp at hul)
                have hstu_cons := step_labelSRS_consistent act qs R hne_lhs hmodel
                  (hu_lab_u ▸ hstu.mono hsub_T)
                have hu'z : inconsistentBoundaries act u' = 0 := by
                  rw [hstu_cons.1]
                  exact inconsistentBoundaries_labelStr act q0u _
                have h_out_eq : ∀ (s : List Sym) (qs0 : Lab) (σx : Sym) (qx : Lab),
                    (labelStr act qs0 s).getLast? = some (σx, qx) →
                    evalState act s qs0 = act σx qx := by
                  intro s
                  induction s with
                  | nil => intro qs0 σx qx h; simp [labelStr] at h
                  | cons a xs ihs =>
                    intro qs0 σx qx h
                    cases xs with
                    | nil =>
                      simp only [labelStr, List.getLast?_singleton] at h
                      injection h with h1
                      injection h1 with ha hq
                      subst ha hq; rfl
                    | cons b bs =>
                      have hlast_c : ((a, qs0) :: labelStr act (act a qs0) (b :: bs)).getLast? =
                          (labelStr act (act a qs0) (b :: bs)).getLast? := by
                        cases h_l : labelStr act (act a qs0) (b :: bs) with
                        | nil =>
                          have := congrArg List.length h_l
                          simp [labelStr_length] at this
                        | cons y ys => rfl
                      change ((a, qs0) :: labelStr act (act a qs0) (b :: bs)).getLast? = some (σx, qx) at h
                      rw [hlast_c] at h
                      exact ihs (act a qs0) σx qx h
                have hq1_eq : act σ' q1' = act σi qi := by
                  have h1 := h_out_eq (u'.map Prod.fst) q0u σ' q1' (by rw [← hstu_cons.1]; exact hul')
                  have h2 := h_out_eq (u.map Prod.fst) q0u σi qi (by rw [← hu_lab_u]; exact hul)
                  have hstep_r := hstu_cons.2
                  obtain ⟨pu, qu, ru, hru, hu_map, hu'_map⟩ := step_iff.mp hstep_r
                  rw [← h1, ← h2, hu_map, hu'_map]
                  simp only [evalState_append]
                  rw [hmodel ru hru (evalState act pu q0u)]
                exact ⟨u', v, σ', τi, q1', qi', hfi1, hul', hvh, by rw [hq1_eq]; exact hnei, hu'z, hvle⟩
            · have hv'le : inconsistentBoundaries act v' ≤ inconsistentBoundaries act v0 :=
                Nat.le_trans (step_labelSRS_inconsistent_le act qs R hne_lhs hmodel (hstv.mono hsub_T)) hvle
              by_cases hv'nil : v' = []
              · rw [hv'nil, List.append_nil] at hfi1
                have hlt_n : inconsistentBoundaries act (f (i + 1)) < m + 1 := by
                  rw [hfi1, hu0z]
                  omega
                exact ih (inconsistentBoundaries act (f (i + 1))) hlt_n
                  (fun k => f (i + 1 + k)) rfl (fun k => by simpa [Nat.add_assoc] using hfstep (i + 1 + k))
              · have hhead_v' : ∃ τ' q2', v'.head? = some (τ', q2') := by
                  cases v' with
                  | nil => exact False.elim (hv'nil rfl)
                  | cons y _ => exact ⟨y.1, y.2, rfl⟩
                obtain ⟨τ', q2', hvh'⟩ := hhead_v'
                by_cases hnei' : q2' = act σi qi
                · obtain ⟨pv, sufv, rv_lab, hrv_sub, hv_eq, hv'_eq⟩ := step_iff.mp hstv
                  have hrv_mem := hsub_T rv_lab hrv_sub
                  simp only [labelSRS, List.mem_flatMap, List.mem_map] at hrv_mem
                  obtain ⟨rv, hrv, qv1, _, hr_eq⟩ := hrv_mem
                  have hmodv := hmodel rv hrv qv1
                  have hlhs_ne_v : rv.lhs ≠ [] := hne_lhs rv hrv
                  have hv'_lt : inconsistentBoundaries act v' < inconsistentBoundaries act v := by
                    cases pv with
                    | nil =>
                      simp only [List.nil_append] at hv_eq hv'_eq
                      have hqv1_eq : qv1 = qi' := by
                        rw [← hr_eq] at hv_eq
                        cases hrl : rv.lhs with
                        | nil => exact False.elim (hlhs_ne_v hrl)
                        | cons σr rrest =>
                          rw [hrl] at hv_eq
                          simp only [labelStr, List.cons_append] at hv_eq
                          rw [hv_eq] at hvh
                          simp at hvh
                          exact hvh.2
                      by_cases hrhs_v : rv.rhs = []
                      · rw [← hr_eq, hrhs_v] at hv'_eq
                        simp only [labelStr, List.nil_append] at hv'_eq
                        have heval_v : evalState act rv.lhs qv1 = qv1 := by rw [hmodv, hrhs_v]; rfl
                        have hq2_ne : q2' ≠ evalState act rv.lhs qv1 := by
                          rw [heval_v, hqv1_eq, hnei']
                          exact hnei.symm
                        rw [← hr_eq] at hv_eq
                        have h_drop_lt : ∀ (s : List Sym) (qs0 : Lab) (bs : List (Sym × Lab))
                            (τ0 : Sym) (q0' : Lab),
                            s ≠ [] → bs.head? = some (τ0, q0') → q0' ≠ evalState act s qs0 →
                            inconsistentBoundaries act bs <
                              inconsistentBoundaries act (labelStr act qs0 s ++ bs) := by
                          intro s qs0 bs τ0 q0' hsne hbs hne_s
                          cases bs with
                          | nil => simp at hbs
                          | cons b0 bs0 =>
                            rcases b0 with ⟨τb, qb⟩
                            simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hbs
                            obtain ⟨rfl, rfl⟩ := hbs
                            clear hv_eq hv'_eq hfi1 hfi
                            induction s generalizing qs0 with
                            | nil => exact False.elim (hsne rfl)
                            | cons a xs ihs =>
                              cases xs with
                              | nil =>
                                simp [labelStr, evalState, inconsistentBoundaries] at hne_s ⊢
                                simp [hne_s]
                              | cons c cs =>
                                have h_ev : evalState act (a :: c :: cs) qs0 = evalState act (c :: cs) (act a qs0) := rfl
                                have h_ib : inconsistentBoundaries act (labelStr act qs0 (a :: c :: cs) ++ (τb, qb) :: bs0) =
                                    inconsistentBoundaries act (labelStr act (act a qs0) (c :: cs) ++ (τb, qb) :: bs0) := by
                                  simp only [labelStr, List.cons_append, inconsistentBoundaries, eq_self, ↓reduceIte, Nat.zero_add]
                                  rfl
                                rw [h_ib]
                                exact ihs (act a qs0) (List.cons_ne_nil c cs) (h_ev ▸ hne_s)
                        rw [hv'_eq, hv_eq]
                        exact h_drop_lt rv.lhs qv1 sufv τ' q2' hlhs_ne_v (hv'_eq ▸ hvh') hq2_ne
                      · exfalso
                        rw [← hr_eq] at hv'_eq
                        cases hrr : rv.rhs with
                        | nil => exact hrhs_v hrr
                        | cons σr rrest =>
                          rw [hrr] at hv'_eq
                          simp only [labelStr, List.cons_append] at hv'_eq
                          rw [hv'_eq] at hvh'
                          simp at hvh'
                          exact hnei (hqv1_eq.symm.trans (hvh'.2.trans hnei'))
                    | cons a ps =>
                      exfalso
                      rw [hv_eq] at hvh
                      rw [hv'_eq] at hvh'
                      simp only [List.cons_append, List.head?_cons] at hvh hvh'
                      rw [hvh] at hvh'
                      injection hvh' with ha
                      have : qi' = q2' := by injection ha
                      exact hnei (this.trans hnei')
                  have hlt_n : inconsistentBoundaries act (f (i + 1)) < m + 1 := by
                    rw [hfi1]
                    have h_le_app := (inconsistentBoundaries_append_le act u v').2
                    rw [hu0z] at h_le_app
                    omega
                  exact ih (inconsistentBoundaries act (f (i + 1))) hlt_n
                    (fun k => f (i + 1 + k)) rfl (fun k => by simpa [Nat.add_assoc] using hfstep (i + 1 + k))
                · exact False.elim (hfail ⟨u, v', σi, τ', qi, q2', hfi1, hul, hvh', hnei', hu0z, hv'le⟩)
    intro w0 _ ⟨f, _, hfstep⟩
    exact hbound (inconsistentBoundaries act (f 0)) f rfl hfstep

end GenericLabelling

/-! ## 2. `T_rules` Step-Uniqueness, `2M`-Rule Split, and Orbit Equivalence -/

section TLabOrbit

/-- Labelled `DT` rules whose residue `2q` or `2q+1` satisfies `resPred`. -/
def dtRulesForResidues (M : Nat) (hM : 0 < M) (resPred : Nat → Bool) : SRS (Sym × Fin M) :=
  (finList M).flatMap fun q =>
    (if resPred (2 * q.val) then
      [{ lhs := [(.f, q), (.rmark, ⟨(2 * q.val) % M, Nat.mod_lt _ hM⟩)],
         rhs := [(.rmark, q)] }]
     else []) ++
    (if resPred (2 * q.val + 1) then
      [{ lhs := [(.t, q), (.rmark, ⟨(2 * q.val + 1) % M, Nat.mod_lt _ hM⟩)],
         rhs := [(.d2, q), (.rmark, ⟨(3 * q.val + 2) % M, Nat.mod_lt _ hM⟩)] }]
     else [])

def labelledDT (M : Nat) (hM : 0 < M) : SRS (Sym × Fin M) :=
  labelSRS (collatzModAct M hM) (finList M) DT_rules

def labelledX (M : Nat) (hM : 0 < M) : SRS (Sym × Fin M) :=
  labelSRS (collatzModAct M hM) (finList M) X_rules

theorem labelledT_split (M : Nat) (hM : 0 < M) :
    labelledT M hM = labelledDT M hM ++ labelledX M hM := by
  simp [labelledT, T_rules, labelledDT, labelledX, labelSRS_append]

theorem mem_dtRulesForResidues_iff (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (r_lab : Rule (Sym × Fin M)) :
    r_lab ∈ dtRulesForResidues M hM resPred ↔
      ∃ q : Fin M,
        (resPred (2 * q.val) = true ∧
          r_lab = { lhs := [(.f, q), (.rmark, ⟨(2 * q.val) % M, Nat.mod_lt _ hM⟩)],
                    rhs := [(.rmark, q)] }) ∨
        (resPred (2 * q.val + 1) = true ∧
          r_lab = { lhs := [(.t, q), (.rmark, ⟨(2 * q.val + 1) % M, Nat.mod_lt _ hM⟩)],
                    rhs := [(.d2, q), (.rmark, ⟨(3 * q.val + 2) % M, Nat.mod_lt _ hM⟩)] }) := by
  unfold dtRulesForResidues
  simp only [List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨q, _, hq⟩
    refine ⟨q, ?_⟩
    rcases hq with h1 | h2
    · left
      by_cases hp : resPred (2 * q.val) = true
      · simp [hp] at h1; exact ⟨hp, h1⟩
      · simp [hp] at h1
    · right
      by_cases hp : resPred (2 * q.val + 1) = true
      · simp [hp] at h2; exact ⟨hp, h2⟩
      · simp [hp] at h2
  · rintro ⟨q, ⟨hp, rfl⟩ | ⟨hp, rfl⟩⟩
    · exact ⟨q, mem_finList M q, Or.inl (by simp [hp])⟩
    · exact ⟨q, mem_finList M q, Or.inr (by simp [hp])⟩

theorem dtRulesForResidues_subset_labelledDT (M : Nat) (hM : 0 < M) (resPred : Nat → Bool) :
    ∀ r ∈ dtRulesForResidues M hM resPred, r ∈ labelledDT M hM := by
  intro r hr
  obtain ⟨q, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := (mem_dtRulesForResidues_iff M hM resPred r).mp hr
  · simp only [labelledDT, labelSRS, DT_rules, List.mem_flatMap, List.mem_map]
    refine ⟨{ lhs := [.f, .rmark], rhs := [.rmark] }, by decide, q, mem_finList M q, ?_⟩
    simp [labelStr, collatzModAct]
  · simp only [labelledDT, labelSRS, DT_rules, List.mem_flatMap, List.mem_map]
    refine ⟨{ lhs := [.t, .rmark], rhs := [.d2, .rmark] }, by decide, q, mem_finList M q, ?_⟩
    simp [labelStr, collatzModAct]

theorem dtRulesForResidues_subset_labelledT (M : Nat) (hM : 0 < M) (resPred : Nat → Bool) :
    ∀ r ∈ dtRulesForResidues M hM resPred, r ∈ labelledT M hM := by
  intro r hr
  rw [labelledT_split M hM]
  exact List.mem_append_left _ (dtRulesForResidues_subset_labelledDT M hM resPred r hr)

private theorem not_mem_dtRulesForResidues_of_labelledX (M : Nat) (hM : 0 < M)
    (resPred : Nat → Bool) {r : Rule (Sym × Fin M)} (hr : r ∈ labelledX M hM) :
    r ∉ dtRulesForResidues M hM resPred := by
  intro hdt
  obtain ⟨q, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := (mem_dtRulesForResidues_iff M hM resPred r).mp hdt
  all_goals
    simp only [labelledX, labelSRS, X_rules, A_rules, B_rules, List.mem_append, List.mem_flatMap,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain ⟨r0, hr0, q0, _, heq⟩ := hr
    rcases hr0 with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)
    all_goals simp [labelStr] at heq

/-- Filtering `labelledT` by `dtRulesForResidues` only filters the `2M` `DT` rules. -/
theorem labelledComplement_dt_eq (M : Nat) (hM : 0 < M) (resPred : Nat → Bool) :
    labelledComplement (labelledT M hM) (dtRulesForResidues M hM resPred) =
      labelledComplement (labelledDT M hM) (dtRulesForResidues M hM resPred) ++ labelledX M hM := by
  unfold labelledComplement
  rw [labelledT_split M hM, list_filter_append]
  congr 1
  apply list_filter_eq_self
  intro r hr
  simp [not_mem_dtRulesForResidues_of_labelledX M hM resPred hr]

private theorem T_rules_lhs_inj {r1 r2 : Rule Sym}
    (hr1 : r1 ∈ T_rules) (hr2 : r2 ∈ T_rules) (hlhs : r1.lhs = r2.lhs) : r1 = r2 := by
  simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr1 hr2
  rcases hr1 with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;>
    rcases hr2 with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;>
    simp_all

private theorem T_rules_step_pos_eq {r1 r2 : Rule Sym} (hr1 : r1 ∈ T_rules) (hr2 : r2 ∈ T_rules)
    {s t p1 q1 p2 q2 : List Sym}
    (hs1 : s = p1 ++ r1.lhs ++ q1) (ht1 : t = p1 ++ r1.rhs ++ q1)
    (hs2 : s = p2 ++ r2.lhs ++ q2) (ht2 : t = p2 ++ r2.rhs ++ q2) :
    p1.length = p2.length := by
  have hno_cross : ∀ (ra rb : Rule Sym) (pa qa pb qb : List Sym),
      ra ∈ T_rules → rb ∈ T_rules →
      s = pa ++ ra.lhs ++ qa → t = pa ++ ra.rhs ++ qa →
      s = pb ++ rb.lhs ++ qb → t = pb ++ rb.rhs ++ qb →
      pa.length < pb.length → False := by
    intro ra rb pa qa pb qb hra hrb hsa hta hsb htb hlt
    have hs_at : ∀ i, i < pb.length → s[i]? = t[i]? := by
      intro i hi
      rw [hsb, htb, List.append_assoc, List.append_assoc,
        List.getElem?_append_left hi, List.getElem?_append_left hi]
    have h0 : s[pa.length]? = t[pa.length]? := hs_at pa.length hlt
    -- Actually easier by casing on `ra ∈ T_rules`!
    simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hra
    have hrb_head : rb.lhs[0]? = some .f ∨ rb.lhs[0]? = some .t ∨ rb.lhs[0]? = some .lmark := by
      simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hrb
      rcases hrb with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
    have hs_pa : (pa ++ ra.lhs ++ qa)[pa.length]? = ra.lhs[0]? := by
      have hlen : 0 < ra.lhs.length := by
        rcases hra with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_append_left hlen]
    have ht_pa : (pa ++ ra.rhs ++ qa)[pa.length]? = ra.rhs[0]? := by
      have hlen : 0 < ra.rhs.length := by
        rcases hra with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_append_left hlen]
    rw [hsa, hta] at h0
    rw [hs_pa, ht_pa] at h0
    rcases hra with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl))
    -- First 8 cases (`DT` and `A`): `lhs[0] ≠ rhs[0]`, immediate!
    · simp at h0
    · simp at h0
    · simp at h0
    · simp at h0
    · simp at h0
    · simp at h0
    · simp at h0
    · simp at h0
    -- Last 3 cases (`B_rules`): `lhs[0] = rhs[0] = .lmark`, `lhs[1] ∈ {d0, d1, d2}`, `rhs[1] ∈ {f, t}`!
    all_goals
      have hlt2 : pa.length + 1 < pb.length ∨ pa.length + 1 = pb.length := by omega
      rcases hlt2 with hlt2 | heq2
      · have h1 := hs_at (pa.length + 1) hlt2
        rw [hsa, hta] at h1
        simp only [List.append_assoc] at h1
        rw [List.getElem?_append_right (Nat.le_succ pa.length),
          List.getElem?_append_right (Nat.le_succ pa.length)] at h1
        have hsub : pa.length + 1 - pa.length = 1 := by omega
        rw [hsub, List.getElem?_append_left (by simp), List.getElem?_append_left (by simp)] at h1
        cases h1
      · have hs_pb1 : s[pb.length]? = rb.lhs[0]? := by
          rw [hsb, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_append_left (by
              simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
                List.not_mem_nil, or_false] at hrb
              rcases hrb with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp)]
        have hs_pb2 : s[pa.length + 1]? = some .d0 ∨ s[pa.length + 1]? = some .d1 ∨ s[pa.length + 1]? = some .d2 := by
          rw [hsa, List.append_assoc, List.getElem?_append_right (Nat.le_succ pa.length)]
          have hsub : pa.length + 1 - pa.length = 1 := by omega
          rw [hsub, List.getElem?_append_left (by simp)]
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
        rw [← heq2] at hs_pb1
        rcases hs_pb2 with hd | hd | hd <;> rcases hrb_head with h | h | h <;>
          rw [hd, h] at hs_pb1 <;> cases hs_pb1
  by_cases h1 : p1.length < p2.length
  · exact False.elim (hno_cross r1 r2 p1 q1 p2 q2 hr1 hr2 hs1 ht1 hs2 ht2 h1)
  · by_cases h2 : p2.length < p1.length
    · exact False.elim (hno_cross r2 r1 p2 q2 p1 q1 hr2 hr1 hs2 ht2 hs1 ht1 h2)
    · omega

theorem labelledT_step_unique (M : Nat) (hM : 0 < M) {r1 r2 : Rule (Sym × Fin M)}
    (hr1 : r1 ∈ labelledT M hM) (hr2 : r2 ∈ labelledT M hM)
    {w1 w2 : List (Sym × Fin M)} (h1 : Step [r1] w1 w2) (h2 : Step [r2] w1 w2) :
    r1 = r2 := by
  obtain ⟨p1, q1, r1', hr1', hw1_1, hw2_1⟩ := step_iff.mp h1
  obtain ⟨p2, q2, r2', hr2', hw1_2, hw2_2⟩ := step_iff.mp h2
  simp at hr1' hr2'; subst hr1' hr2'
  simp only [labelledT, labelSRS, List.mem_flatMap, List.mem_map] at hr1 hr2
  obtain ⟨rb1, hrb1, qb1, _, rfl⟩ := hr1
  obtain ⟨rb2, hrb2, qb2, _, rfl⟩ := hr2
  have hlen1 : rb1.lhs.length = 2 := by
    simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hrb1
    rcases hrb1 with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> rfl
  have hlen2 : rb2.lhs.length = 2 := by
    simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hrb2
    rcases hrb2 with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> rfl
  have hs1 : w1.map Prod.fst = p1.map Prod.fst ++ rb1.lhs ++ q1.map Prod.fst := by
    have := congrArg (List.map Prod.fst) hw1_1
    simpa [List.map_append, labelStr_map_fst] using this
  have ht1 : w2.map Prod.fst = p1.map Prod.fst ++ rb1.rhs ++ q1.map Prod.fst := by
    have := congrArg (List.map Prod.fst) hw2_1
    simpa [List.map_append, labelStr_map_fst] using this
  have hs2 : w1.map Prod.fst = p2.map Prod.fst ++ rb2.lhs ++ q2.map Prod.fst := by
    have := congrArg (List.map Prod.fst) hw1_2
    simpa [List.map_append, labelStr_map_fst] using this
  have ht2 : w2.map Prod.fst = p2.map Prod.fst ++ rb2.rhs ++ q2.map Prod.fst := by
    have := congrArg (List.map Prod.fst) hw2_2
    simpa [List.map_append, labelStr_map_fst] using this
  have hpos := T_rules_step_pos_eq hrb1 hrb2 hs1 ht1 hs2 ht2
  simp only [List.length_map] at hpos
  have hw_eq : p1 ++ (labelStr (collatzModAct M hM) qb1 rb1.lhs ++ q1) =
      p2 ++ (labelStr (collatzModAct M hM) qb2 rb2.lhs ++ q2) := by
    rw [← List.append_assoc, ← List.append_assoc, ← hw1_1, hw1_2]
  obtain ⟨_, hrest⟩ := list_eq_of_append_eq_length hw_eq hpos
  obtain ⟨hlhs_lab_eq, _⟩ := list_eq_of_append_eq_length hrest (by simp [labelStr_length, hlen1, hlen2])
  have hlhs_eq : rb1.lhs = rb2.lhs := by
    have := congrArg (List.map Prod.fst) hlhs_lab_eq
    simpa [labelStr_map_fst] using this
  have hrb_eq : rb1 = rb2 := T_rules_lhs_inj hrb1 hrb2 hlhs_eq
  subst hrb_eq
  have hqb_eq : qb1 = qb2 :=
    labelStr_head_label (collatzModAct M hM) qb1 qb2
      (by intro hnil; rw [hnil] at hlen1; cases hlen1) hlhs_lab_eq
  subst hqb_eq
  rfl

/-- Step-disjointness for `labelledT M hM` against any sub-SRS `X ⊆ labelledT M hM`. -/
theorem labelledT_step_disjoint (M : Nat) (hM : 0 < M) (X : SRS (Sym × Fin M))
    (hX : ∀ r ∈ X, r ∈ labelledT M hM)
    (q0 : Fin M) (s t : List Sym)
    (h : Step (labelledComplement (labelledT M hM) X)
      (labelStr (collatzModAct M hM) q0 s) (labelStr (collatzModAct M hM) q0 t)) :
    ¬ Step X (labelStr (collatzModAct M hM) q0 s) (labelStr (collatzModAct M hM) q0 t) := by
  intro hXstep
  obtain ⟨p1, q1, r1, hr1, hs1, ht1⟩ := step_iff.mp h
  obtain ⟨p2, q2, r2, hr2, hs2, ht2⟩ := step_iff.mp hXstep
  have hr1_T : r1 ∈ labelledT M hM := (List.mem_filter.mp hr1).1
  have hr1_notX : r1 ∉ X := by
    have hf := (List.mem_filter.mp hr1).2
    simpa using hf
  have h1 : Step [r1] (labelStr (collatzModAct M hM) q0 s) (labelStr (collatzModAct M hM) q0 t) := by
    rw [hs1, ht1]; exact Step.mk p1 q1 r1 (by simp)
  have h2 : Step [r2] (labelStr (collatzModAct M hM) q0 s) (labelStr (collatzModAct M hM) q0 t) := by
    rw [hs2, ht2]; exact Step.mk p2 q2 r2 (by simp)
  have heq := labelledT_step_unique M hM hr1_T (hX r2 hr2) h1 h2
  subst heq
  exact hr1_notX hr2

/-! ### Block-splitting for `T_rules` avoiding `dtRulesForResidues` -/

private theorem T_rules_shape_pub {r : Rule Sym} (hr : r ∈ T_rules) :
    ∃ a b, r.lhs = [a, b] ∧ b ≠ .lmark ∧ a ≠ .rmark ∧ r.lhs ≠ r.rhs := by
  simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;>
    exact ⟨_, _, rfl, by decide, by decide, by decide⟩

private def delimsPub (s : List Sym) : List Sym :=
  s.filter (fun σ => decide (σ = .lmark ∨ σ = .rmark))

private theorem delimsPub_append (s t : List Sym) :
    delimsPub (s ++ t) = delimsPub s ++ delimsPub t :=
  list_filter_append _ s t

private theorem mem_delimsPub_lmark (s : List Sym) : .lmark ∈ delimsPub s ↔ .lmark ∈ s := by
  simp [delimsPub, List.mem_filter]

private theorem mem_delimsPub_rmark (s : List Sym) : .rmark ∈ delimsPub s ↔ .rmark ∈ s := by
  simp [delimsPub, List.mem_filter]

private theorem delimsPub_step_T {s t : List Sym} (h : Step T_rules s t) :
    delimsPub t = delimsPub s := by
  obtain ⟨p, q, r, hr, rfl, rfl⟩ := step_iff.mp h
  simp only [delimsPub_append]
  have hr_d : delimsPub r.rhs = delimsPub r.lhs := by
    simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> rfl
  rw [hr_d]

private theorem no_rmark_terminates_pub {s0 : List Sym} (hno : .rmark ∉ s0) :
    ¬ HasInfiniteSeq (Step T_rules) s0 := by
  rintro ⟨f, hf0, hfstep⟩
  have hno_all : ∀ i, .rmark ∉ f i := by
    intro i
    induction i with
    | zero => simpa [hf0] using hno
    | succ j ih =>
      rw [← mem_delimsPub_rmark, delimsPub_step_T (hfstep j), mem_delimsPub_rmark]
      exact ih
  refine sn_T_minus_DT s0 trivial ⟨f, hf0, fun i => ?_⟩
  obtain ⟨p, q, r, hr, hfi, hfi1⟩ := step_iff.mp (hfstep i)
  simp only [T_rules, List.mem_append] at hr
  rcases hr with hrDT | hrX
  · exfalso
    apply hno_all i
    rw [hfi]
    simp only [DT_rules, List.mem_cons, List.not_mem_nil, or_false] at hrDT
    rcases hrDT with rfl | rfl <;> simp
  · rw [hfi, hfi1]; exact Step.mk p q r hrX

private theorem no_lmark_terminates_pub {s0 : List Sym} (hno : .lmark ∉ s0) :
    ¬ HasInfiniteSeq (Step T_rules) s0 := by
  rintro ⟨f, hf0, hfstep⟩
  have hno_all : ∀ i, .lmark ∉ f i := by
    intro i
    induction i with
    | zero => simpa [hf0] using hno
    | succ j ih =>
      rw [← mem_delimsPub_lmark, delimsPub_step_T (hfstep j), mem_delimsPub_lmark]
      exact ih
  refine sn_T_minus_B s0 trivial ⟨f, hf0, fun i => ?_⟩
  obtain ⟨p, q, r, hr, hfi, hfi1⟩ := step_iff.mp (hfstep i)
  simp only [T_rules, X_rules, List.mem_append] at hr
  rcases hr with hrDT | (hrA | hrB)
  · rw [hfi, hfi1]; exact Step.mk p q r (List.mem_append_left A_rules hrDT)
  · rw [hfi, hfi1]; exact Step.mk p q r (List.mem_append_right DT_rules hrA)
  · exfalso
    apply hno_all i
    rw [hfi]
    simp only [B_rules, List.mem_cons, List.not_mem_nil, or_false] at hrB
    rcases hrB with rfl | rfl | rfl <;> simp

private theorem split_at_sym_pub (x : Sym) (s : List Sym) (hx : x ∈ s) :
    ∃ u v, x ∉ u ∧ s = u ++ x :: v := by
  induction s with
  | nil => cases hx
  | cons a s ih =>
    by_cases hax : a = x
    · subst hax; exact ⟨[], s, List.not_mem_nil _, rfl⟩
    · have hxs : x ∈ s := by
        simp only [List.mem_cons] at hx
        exact hx.resolve_left (fun h => hax h.symm)
      obtain ⟨u, v, hu, rfl⟩ := ih hxs
      exact ⟨a :: u, v, fun h => by simp [Ne.symm hax, hu] at h, rfl⟩

private theorem dt_step_no_lmark_start (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (q1 q2 : Fin M) (s t : List Sym)
    (h : Step (dtRulesForResidues M hM resPred)
      (labelStr (collatzModAct M hM) q1 (.lmark :: s))
      (labelStr (collatzModAct M hM) q1 (.lmark :: t))) :
    Step (dtRulesForResidues M hM resPred)
      (labelStr (collatzModAct M hM) q2 (.lmark :: s))
      (labelStr (collatzModAct M hM) q2 (.lmark :: t)) := by
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp h
  have hr_head : ∃ b qh, r.lhs.head? = some (b, qh) ∧ b ≠ .lmark := by
    obtain ⟨q0, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := (mem_dtRulesForResidues_iff M hM resPred r).mp hr
    · exact ⟨.f, q0, rfl, by decide⟩
    · exact ⟨.t, q0, rfl, by decide⟩
  cases p with
  | nil =>
    exfalso
    simp only [List.nil_append, labelStr] at hs_eq
    obtain ⟨q0, ⟨_, hreq⟩ | ⟨_, hreq⟩⟩ := (mem_dtRulesForResidues_iff M hM resPred r).mp hr <;>
      rw [hreq] at hs_eq <;> simp at hs_eq
  | cons a ps =>
    simp only [List.cons_append, labelStr] at hs_eq ht_eq
    injection hs_eq with _ hs_tail
    injection ht_eq with _ ht_tail
    have hact_eq : collatzModAct M hM .lmark q1 = collatzModAct M hM .lmark q2 := rfl
    rw [hact_eq] at hs_tail ht_tail
    have : Step (dtRulesForResidues M hM resPred)
        ((.lmark, q2) :: labelStr (collatzModAct M hM) (collatzModAct M hM .lmark q2) s)
        ((.lmark, q2) :: labelStr (collatzModAct M hM) (collatzModAct M hM .lmark q2) t) := by
      rw [hs_tail, ht_tail]
      exact Step.mk ((.lmark, q2) :: ps) q r hr
    simpa [labelStr] using this

private theorem step_split_lmark_T {u v w : List Sym} (h : Step T_rules (u ++ .lmark :: v) w) :
    (∃ u', w = u' ++ .lmark :: v ∧ Step T_rules u u') ∨
    (∃ v', w = u ++ .lmark :: v' ∧ Step T_rules (.lmark :: v) (.lmark :: v')) := by
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp h
  obtain ⟨a, b, hlhs, hb, _, _⟩ := T_rules_shape_pub hr
  by_cases hle : u.length ≤ p.length
  · have hp_eq : p = u ++ p.drop u.length := by
      have ht := congrArg (List.take u.length) hs_eq
      rw [List.take_left' rfl, List.append_assoc, List.take_append_of_le_length hle] at ht
      calc p = p.take u.length ++ p.drop u.length := (List.take_append_drop u.length p).symm
        _ = u ++ p.drop u.length := by rw [← ht]
    have hv_eq : .lmark :: v = p.drop u.length ++ r.lhs ++ q := by
      have h1 : u ++ (.lmark :: v) = u ++ (p.drop u.length ++ r.lhs ++ q) := by
        calc u ++ (.lmark :: v) = p ++ r.lhs ++ q := hs_eq
          _ = (u ++ p.drop u.length) ++ r.lhs ++ q := by rw [← hp_eq]
          _ = u ++ (p.drop u.length ++ r.lhs ++ q) := by simp [List.append_assoc]
      exact List.append_cancel_left h1
    have hhead : ∃ v', p.drop u.length ++ r.rhs ++ q = .lmark :: v' := by
      cases hp' : p.drop u.length with
      | nil =>
        rw [hp'] at hv_eq; simp only [List.nil_append] at hv_eq ⊢
        have ha : a = .lmark := by
          rw [hlhs] at hv_eq; simp at hv_eq; exact hv_eq.1.symm
        subst ha
        simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        rcases hr with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl))
        all_goals try cases hlhs
        · exact ⟨.t :: q, rfl⟩
        · exact ⟨.f :: .f :: q, rfl⟩
        · exact ⟨.f :: .t :: q, rfl⟩
      | cons y py =>
        rw [hp'] at hv_eq; simp only [List.cons_append] at hv_eq ⊢
        injection hv_eq with hy _
        subst hy
        exact ⟨py ++ r.rhs ++ q, rfl⟩
    obtain ⟨v', hv'⟩ := hhead
    right
    refine ⟨v', ?_, ?_⟩
    · rw [ht_eq, hp_eq]; simp only [List.append_assoc] at hv' ⊢; rw [hv']
    · rw [hv_eq, ← hv']; exact Step.mk (p.drop u.length) q r hr
  · have hlt : p.length < u.length := Nat.lt_of_not_le hle
    have hne1 : p.length + 1 ≠ u.length := by
      intro heq1
      have h_eq' := congrArg (fun l : List Sym => l[u.length]?) hs_eq
      have h_l : (u ++ .lmark :: v)[u.length]? = some .lmark := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      have h_r : (p ++ r.lhs ++ q)[u.length]? = some b := by
        rw [List.append_assoc, List.getElem?_append_right (by omega), ← heq1]
        have hsub : p.length + 1 - p.length = 1 := by omega
        rw [hsub, hlhs, List.getElem?_append_left (by simp)]; rfl
      dsimp only at h_eq'
      rw [h_l, h_r] at h_eq'
      injection h_eq' with hlb
      exact hb hlb.symm
    have hle2 : p.length + 2 ≤ u.length := by omega
    have htp : u.take p.length = p := by
      have ht := congrArg (List.take p.length) hs_eq
      rw [List.take_append_of_le_length (by omega), List.append_assoc, List.take_left' rfl] at ht
      exact ht
    let u' := u.drop (p.length + 2)
    have hdrop : u.drop p.length = r.lhs ++ u' := by
      have hd := congrArg (List.drop p.length) hs_eq
      rw [List.drop_append_of_le_length (by omega), List.append_assoc, List.drop_left' rfl] at hd
      have hlen_d : 2 ≤ (u.drop p.length).length := by simp; omega
      have ht2 := congrArg (List.take 2) hd
      rw [List.take_append_of_le_length hlen_d, hlhs] at ht2
      have hqt : ([a, b] ++ q).take 2 = [a, b] := by simp
      rw [hqt, ← hlhs] at ht2
      calc u.drop p.length
          = (u.drop p.length).take 2 ++ (u.drop p.length).drop 2 :=
              (List.take_append_drop 2 (u.drop p.length)).symm
        _ = r.lhs ++ u' := by rw [ht2, List.drop_drop]
    have hu_eq : u = p ++ r.lhs ++ u' := by
      calc u = u.take p.length ++ u.drop p.length := (List.take_append_drop p.length u).symm
        _ = p ++ (r.lhs ++ u') := by rw [htp, hdrop]
        _ = p ++ r.lhs ++ u' := by simp [List.append_assoc]
    have hq_eq : q = u' ++ .lmark :: v := by
      have hc : p ++ r.lhs ++ (u' ++ .lmark :: v) = p ++ r.lhs ++ q := by
        calc p ++ r.lhs ++ (u' ++ .lmark :: v) = (p ++ r.lhs ++ u') ++ .lmark :: v := by simp [List.append_assoc]
          _ = u ++ .lmark :: v := by rw [← hu_eq]
          _ = p ++ r.lhs ++ q := hs_eq
      exact (List.append_cancel_left
        (by simpa [List.append_assoc] using hc : (p ++ r.lhs) ++ (u' ++ .lmark :: v) = (p ++ r.lhs) ++ q)).symm
    left
    refine ⟨p ++ r.rhs ++ u', ?_, ?_⟩
    · rw [ht_eq, hq_eq]; simp [List.append_assoc]
    · rw [hu_eq]; exact Step.mk p u' r hr

private theorem step_split_rmark_T {u v w : List Sym} (h : Step T_rules ((u ++ [.rmark]) ++ v) w) :
    (∃ u', w = (u' ++ [.rmark]) ++ v ∧ Step T_rules (u ++ [.rmark]) (u' ++ [.rmark])) ∨
    (∃ v', w = (u ++ [.rmark]) ++ v' ∧ Step T_rules v v') := by
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp h
  obtain ⟨a, b, hlhs, _, ha, _⟩ := T_rules_shape_pub hr
  by_cases hle : u.length + 1 ≤ p.length
  · right
    have hlen_ux : (u ++ [Sym.rmark]).length = u.length + 1 := by simp
    have hp_eq : p = (u ++ [Sym.rmark]) ++ p.drop (u.length + 1) := by
      have ht := congrArg (List.take (u.length + 1)) hs_eq
      have htake_l : List.take (u.length + 1) ((u ++ [Sym.rmark]) ++ v) = u ++ [Sym.rmark] := by
        rw [← hlen_ux]; exact List.take_left' rfl
      have htake_r : List.take (u.length + 1) (p ++ r.lhs ++ q) = p.take (u.length + 1) := by
        rw [List.append_assoc]; exact List.take_append_of_le_length hle
      rw [htake_l, htake_r] at ht
      calc p = p.take (u.length + 1) ++ p.drop (u.length + 1) :=
              (List.take_append_drop (u.length + 1) p).symm
        _ = (u ++ [Sym.rmark]) ++ p.drop (u.length + 1) := by rw [← ht]
    have hv_eq : v = p.drop (u.length + 1) ++ r.lhs ++ q := by
      have h1 : (u ++ [.rmark]) ++ v = (u ++ [.rmark]) ++ (p.drop (u.length + 1) ++ r.lhs ++ q) := by
        calc (u ++ [.rmark]) ++ v = p ++ r.lhs ++ q := hs_eq
          _ = ((u ++ [.rmark]) ++ p.drop (u.length + 1)) ++ r.lhs ++ q := by rw [← hp_eq]
          _ = (u ++ [.rmark]) ++ (p.drop (u.length + 1) ++ r.lhs ++ q) := by simp [List.append_assoc]
      exact List.append_cancel_left h1
    refine ⟨p.drop (u.length + 1) ++ r.rhs ++ q, ?_, ?_⟩
    · rw [ht_eq, hp_eq]; simp [List.append_assoc]
    · rw [hv_eq]; exact Step.mk (p.drop (u.length + 1)) q r hr
  · have hlt : p.length < u.length + 1 := Nat.lt_of_not_le hle
    have hne1 : p.length ≠ u.length := by
      intro heq1
      have h_eq' := congrArg (fun l : List Sym => l[u.length]?) hs_eq
      have h_at1 : ((u ++ [Sym.rmark]) ++ v)[u.length]? = some Sym.rmark := by
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
      have h_at2 : (p ++ r.lhs ++ q)[u.length]? = some a := by
        rw [List.append_assoc, List.getElem?_append_right (by omega), heq1, Nat.sub_self,
          hlhs, List.getElem?_append_left (by simp)]; rfl
      dsimp only at h_eq'
      rw [h_at1, h_at2] at h_eq'
      injection h_eq' with hra
      exact ha hra.symm
    have hle2 : p.length + 2 ≤ u.length + 1 := by omega
    let ux := u ++ [Sym.rmark]
    have hux_len : ux.length = u.length + 1 := by simp [ux]
    have htp : ux.take p.length = p := by
      have ht := congrArg (List.take p.length) hs_eq
      have htake_l : List.take p.length ((u ++ [Sym.rmark]) ++ v) = ux.take p.length :=
        List.take_append_of_le_length (by simp; omega)
      have htake_r : List.take p.length (p ++ r.lhs ++ q) = p := by
        rw [List.append_assoc, List.take_left' rfl]
      rw [htake_l, htake_r] at ht
      exact ht
    let u' := ux.drop (p.length + 2)
    have hdrop : ux.drop p.length = r.lhs ++ u' := by
      have hd := congrArg (List.drop p.length) hs_eq
      have hdrop_l : List.drop p.length ((u ++ [Sym.rmark]) ++ v) = ux.drop p.length ++ v :=
        List.drop_append_of_le_length (by simp; omega)
      have hdrop_r : List.drop p.length (p ++ r.lhs ++ q) = r.lhs ++ q := by
        rw [List.append_assoc, List.drop_left' rfl]
      rw [hdrop_l, hdrop_r] at hd
      have hlen_d : 2 ≤ (ux.drop p.length).length := by simp [hux_len]; omega
      have ht2 := congrArg (List.take 2) hd
      rw [List.take_append_of_le_length hlen_d, hlhs] at ht2
      have hqt : ([a, b] ++ q).take 2 = [a, b] := by simp
      rw [hqt, ← hlhs] at ht2
      calc ux.drop p.length
          = (ux.drop p.length).take 2 ++ (ux.drop p.length).drop 2 :=
              (List.take_append_drop 2 (ux.drop p.length)).symm
        _ = r.lhs ++ u' := by rw [ht2, List.drop_drop]
    have hux_eq : ux = p ++ r.lhs ++ u' := by
      calc ux = ux.take p.length ++ ux.drop p.length := (List.take_append_drop p.length ux).symm
        _ = p ++ (r.lhs ++ u') := by rw [htp, hdrop]
        _ = p ++ r.lhs ++ u' := by simp [List.append_assoc]
    have hq_eq : q = u' ++ v := by
      have hc : p ++ r.lhs ++ (u' ++ v) = p ++ r.lhs ++ q := by
        calc p ++ r.lhs ++ (u' ++ v) = (p ++ r.lhs ++ u') ++ v := by simp [List.append_assoc]
          _ = ux ++ v := by rw [← hux_eq]
          _ = p ++ r.lhs ++ q := hs_eq
      exact (List.append_cancel_left
        (by simpa [List.append_assoc] using hc : (p ++ r.lhs) ++ (u' ++ v) = (p ++ r.lhs) ++ q)).symm
    have htail : ∃ u'', p ++ r.rhs ++ u' = u'' ++ [.rmark] := by
      cases hu' : u' with
      | nil =>
        rw [hu', List.append_nil] at hux_eq
        have hb : b = .rmark := by
          have := congrArg List.reverse hux_eq
          rw [hlhs] at this
          simp [ux, List.append_assoc] at this
          exact this.1.symm
        subst hb
        simp only [T_rules, DT_rules, X_rules, A_rules, B_rules, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        rcases hr with (rfl | rfl) | ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl))
        all_goals try cases hlhs
        · exact ⟨p, by simp⟩
        · exact ⟨p ++ [.d2], by simp [List.append_assoc]⟩
      | cons y u't =>
        have hne_u' : u' ≠ [] := by rw [hu']; exact List.cons_ne_nil y u't
        cases hrev : u'.reverse with
        | nil =>
          exfalso; apply hne_u'
          simpa using congrArg List.reverse hrev
        | cons c u'fr =>
          have hu'c : u' = u'fr.reverse ++ [c] := by
            simpa using congrArg List.reverse hrev
          have hc : c = .rmark := by
            have := congrArg List.reverse hux_eq
            simp [ux, hu'c, List.append_assoc] at this
            exact this.1.symm
          subst hc
          exact ⟨p ++ r.rhs ++ u'fr.reverse, by rw [← hu', hu'c]; simp [List.append_assoc]⟩
    obtain ⟨u'', hu''⟩ := htail
    left
    refine ⟨u'', ?_, ?_⟩
    · rw [ht_eq, hq_eq, ← List.append_assoc, hu'']
    · have hu_rm : u ++ [.rmark] = ux := rfl
      rw [hu_rm, hux_eq, ← hu'']; exact Step.mk p u' r hr

private theorem T_rules_avoid_canonical (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (q0 : Fin M) (f : Nat → List Sym)
    (hfstep : ∀ i, Step T_rules (f i) (f (i + 1)))
    (havoid : ∀ i, ¬ Step (dtRulesForResidues M hM resPred)
      (labelStr (collatzModAct M hM) q0 (f i)) (labelStr (collatzModAct M hM) q0 (f (i + 1)))) :
    ∃ g : Nat → List Sym, Canonical (g 0) ∧
      (∀ i, Step T_rules (g i) (g (i + 1))) ∧
      (∀ i, ¬ Step (dtRulesForResidues M hM resPred)
        (labelStr (collatzModAct M hM) ⟨0, hM⟩ (g i)) (labelStr (collatzModAct M hM) ⟨0, hM⟩ (g (i + 1)))) := by
  classical
  let act := collatzModAct M hM
  let X := dtRulesForResidues M hM resPred
  let qz : Fin M := ⟨0, hM⟩
  have hmain : ∀ n (q0 : Fin M) (f : Nat → List Sym), (delimsPub (f 0)).length = n →
      (∀ i, Step T_rules (f i) (f (i + 1))) →
      (∀ i, ¬ Step X (labelStr act q0 (f i)) (labelStr act q0 (f (i + 1)))) →
      ∃ g : Nat → List Sym, Canonical (g 0) ∧
        (∀ i, Step T_rules (g i) (g (i + 1))) ∧
        (∀ i, ¬ Step X (labelStr act qz (g i)) (labelStr act qz (g (i + 1)))) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro q0 f hlen hfstep havoid
      have split_lmark_avoid : ∀ {u0 v0 : List Sym} (q0' : Fin M) (f0 : Nat → List Sym),
          f0 0 = u0 ++ .lmark :: v0 →
          (∀ i, Step T_rules (f0 i) (f0 (i + 1))) →
          (∀ i, ¬ Step X (labelStr act q0' (f0 i)) (labelStr act q0' (f0 (i + 1)))) →
          (∃ g : Nat → List Sym, g 0 = u0 ∧ (∀ i, Step T_rules (g i) (g (i + 1))) ∧
            (∀ i, ¬ Step X (labelStr act q0' (g i)) (labelStr act q0' (g (i + 1))))) ∨
          (∃ g : Nat → List Sym, g 0 = .lmark :: v0 ∧ (∀ i, Step T_rules (g i) (g (i + 1))) ∧
            (∀ i, ¬ Step X (labelStr act qz (g i)) (labelStr act qz (g (i + 1))))) := by
        intro u0 v0 q0' f0 hf0' hfstep' havoid'
        let stepInv : ∀ i (p : List Sym × List Sym), f0 i = p.1 ++ .lmark :: p.2 →
            ∃ p' : (List Sym × List Sym) × Bool,
              f0 (i + 1) = p'.1.1 ++ .lmark :: p'.1.2 ∧
              (if p'.2 then p'.1.2 = p.2 ∧ Step T_rules p.1 p'.1.1 ∧
                  ¬ Step X (labelStr act q0' p.1) (labelStr act q0' p'.1.1)
               else p'.1.1 = p.1 ∧ Step T_rules (.lmark :: p.2) (.lmark :: p'.1.2) ∧
                  ¬ Step X (labelStr act qz (.lmark :: p.2)) (labelStr act qz (.lmark :: p'.1.2))) := by
          intro i p hfi
          rcases p with ⟨u, v⟩
          have hTi : Step T_rules (u ++ .lmark :: v) (f0 (i + 1)) := hfi ▸ hfstep' i
          rcases step_split_lmark_T hTi with ⟨u', hw, hst⟩ | ⟨v', hw, hst⟩
          · refine ⟨((u', v), true), hw, rfl, hst, fun hX => havoid' i ?_⟩
            rw [hfi, hw, labelStr_append, labelStr_append]
            have heval : evalState act u' q0' = evalState act u q0' := by
              obtain ⟨pu, qu, ru, hru, hu_eq, hu'_eq⟩ := step_iff.mp hst
              rw [hu_eq, hu'_eq]; simp only [evalState_append]
              have hchk := collatzModModel_sound_T M hM
              unfold checkSemanticModel at hchk
              simp only [List.all_eq_true, decide_eq_true_eq] at hchk
              rw [hchk ru hru (evalState act pu q0') (mem_finList M _)]
            rw [heval]
            exact hX.append_right _
          · refine ⟨((u, v'), false), hw, rfl, hst, fun hX => havoid' i ?_⟩
            rw [hfi, hw, labelStr_append, labelStr_append]
            have hX' := dt_step_no_lmark_start M hM resPred qz (evalState act u q0') v v' hX
            exact hX'.append_left _
        let rawSeq : ∀ i, { p : (List Sym × List Sym) × Bool // f0 i = p.1.1 ++ .lmark :: p.1.2 } :=
          Nat.rec ⟨((u0, v0), true), hf0'⟩ (fun j st =>
            let ex := stepInv j st.1.1 st.2
            ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩)
        let uSeq : Nat → List Sym := fun i => (rawSeq i).1.1.1
        let vSeq : Nat → List Sym := fun i => .lmark :: (rawSeq i).1.1.2
        let isLeft : Nat → Prop := fun i =>
          (Classical.choose (stepInv i (rawSeq i).1.1 (rawSeq i).2)).2 = true
        have hstep_uv : ∀ i,
            (isLeft i ∧ Step T_rules (uSeq i) (uSeq (i + 1)) ∧
              ¬ Step X (labelStr act q0' (uSeq i)) (labelStr act q0' (uSeq (i + 1))) ∧
              vSeq (i + 1) = vSeq i) ∨
            (¬ isLeft i ∧ Step T_rules (vSeq i) (vSeq (i + 1)) ∧
              ¬ Step X (labelStr act qz (vSeq i)) (labelStr act qz (vSeq (i + 1))) ∧
              uSeq (i + 1) = uSeq i) := by
          intro i
          have hsp := (Classical.choose_spec (stepInv i (rawSeq i).1.1 (rawSeq i).2)).2
          by_cases hb : isLeft i
          · left
            change (Classical.choose (stepInv i (rawSeq i).1.1 (rawSeq i).2)).2 = true at hb
            rw [if_pos hb] at hsp
            exact ⟨hb, hsp.2.1, hsp.2.2, congrArg (.lmark :: ·) hsp.1⟩
          · right
            have hfb : (Classical.choose (stepInv i (rawSeq i).1.1 (rawSeq i).2)).2 = false := by
              cases hb' : (Classical.choose (stepInv i (rawSeq i).1.1 (rawSeq i).2)).2
              · rfl
              · exact False.elim (hb hb')
            rw [hfb] at hsp
            exact ⟨hb, hsp.2.1, hsp.2.2, hsp.1⟩
        by_cases hinfL : ∀ k, ∃ i, k ≤ i ∧ isLeft i
        · left
          have hmin : ∀ k, ∃ i, k ≤ i ∧ isLeft i ∧ ∀ m, k ≤ m → m < i → ¬ isLeft m := by
            intro k
            obtain ⟨i0, hki0, hi0⟩ := hinfL k
            induction i0 using Nat.strongRecOn generalizing k with
            | ind m ih_m =>
              by_cases hlt : ∃ j, k ≤ j ∧ j < m ∧ isLeft j
              · obtain ⟨j, hkj, hjm, hj⟩ := hlt; exact ih_m j hjm k hkj hj
              · exact ⟨m, hki0, hi0, fun j hkj hjm hpj => hlt ⟨j, hkj, hjm, hpj⟩⟩
          let nextIdx : Nat → Nat := fun k => Classical.choose (hmin k)
          have next_spec : ∀ k, k ≤ nextIdx k ∧ isLeft (nextIdx k) ∧
              ∀ m, k ≤ m → m < nextIdx k → ¬ isLeft m :=
            fun k => Classical.choose_spec (hmin k)
          let idx : Nat → Nat := Nat.rec 0 (fun _ k => nextIdx k + 1)
          have hu_const : ∀ k m, k ≤ m → m ≤ nextIdx k → uSeq k = uSeq m := by
            intro k m hkm hm_le
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
            induction d with
            | zero => rfl
            | succ d ih_d =>
              have hk_d : k + d ≤ nextIdx k := by omega
              have hlt : k + d < nextIdx k := by omega
              have hnot := (next_spec k).2.2 (k + d) (Nat.le_add_right k d) hlt
              rcases hstep_uv (k + d) with ⟨hl, _, _, _⟩ | ⟨_, _, _, heq⟩
              · exact False.elim (hnot hl)
              · rw [← Nat.add_assoc, heq]; exact ih_d (Nat.le_add_right k d) hk_d
          refine ⟨fun i => uSeq (idx i), rfl, ?_, ?_⟩
          · intro i
            dsimp only
            rw [hu_const (idx i) (nextIdx (idx i)) (next_spec (idx i)).1 (Nat.le_refl _)]
            rcases hstep_uv (nextIdx (idx i)) with ⟨_, hst, _, _⟩ | ⟨hn, _, _, _⟩
            · exact hst
            · exact False.elim (hn (next_spec (idx i)).2.1)
          · intro i
            dsimp only
            rw [hu_const (idx i) (nextIdx (idx i)) (next_spec (idx i)).1 (Nat.le_refl _)]
            rcases hstep_uv (nextIdx (idx i)) with ⟨_, _, hnoX, _⟩ | ⟨hn, _, _, _⟩
            · exact hnoX
            · exact False.elim (hn (next_spec (idx i)).2.1)
        · right
          have hfinL : ∃ k, ∀ i, k ≤ i → ¬ isLeft i :=
            Classical.byContradiction fun hnone => hinfL fun k =>
              Classical.byContradiction fun hno => hnone ⟨k, fun i hki hli => hno ⟨i, hki, hli⟩⟩
          obtain ⟨k, hk⟩ := hfinL
          have hinfR : ∀ m', ∃ i, m' ≤ i ∧ ¬ isLeft i :=
            fun m' => ⟨max m' k, Nat.le_max_left m' k, hk (max m' k) (Nat.le_max_right m' k)⟩
          have hmin : ∀ k0, ∃ i, k0 ≤ i ∧ ¬ isLeft i ∧ ∀ m, k0 ≤ m → m < i → isLeft m := by
            intro k0
            obtain ⟨i0, hki0, hi0⟩ := hinfR k0
            induction i0 using Nat.strongRecOn generalizing k0 with
            | ind m ih_m =>
              by_cases hlt : ∃ j, k0 ≤ j ∧ j < m ∧ ¬ isLeft j
              · obtain ⟨j, hkj, hjm, hj⟩ := hlt; exact ih_m j hjm k0 hkj hj
              · exact ⟨m, hki0, hi0, fun j hkj hjm => Classical.byContradiction fun hpj => hlt ⟨j, hkj, hjm, hpj⟩⟩
          let nextIdx : Nat → Nat := fun k0 => Classical.choose (hmin k0)
          have next_spec : ∀ k0, k0 ≤ nextIdx k0 ∧ ¬ isLeft (nextIdx k0) ∧
              ∀ m, k0 ≤ m → m < nextIdx k0 → isLeft m :=
            fun k0 => Classical.choose_spec (hmin k0)
          let idx : Nat → Nat := Nat.rec 0 (fun _ k0 => nextIdx k0 + 1)
          have hv_const : ∀ k0 m, k0 ≤ m → m ≤ nextIdx k0 → vSeq k0 = vSeq m := by
            intro k0 m hkm hm_le
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
            induction d with
            | zero => rfl
            | succ d ih_d =>
              have hk_d : k0 + d ≤ nextIdx k0 := by omega
              have hlt : k0 + d < nextIdx k0 := by omega
              have hL := (next_spec k0).2.2 (k0 + d) (Nat.le_add_right k0 d) hlt
              rcases hstep_uv (k0 + d) with ⟨_, _, _, heq⟩ | ⟨hn, _, _, _⟩
              · rw [← Nat.add_assoc, heq]; exact ih_d (Nat.le_add_right k0 d) hk_d
              · exact False.elim (hn hL)
          refine ⟨fun i => vSeq (idx i), rfl, ?_, ?_⟩
          · intro i
            dsimp only
            rw [hv_const (idx i) (nextIdx (idx i)) (next_spec (idx i)).1 (Nat.le_refl _)]
            rcases hstep_uv (nextIdx (idx i)) with ⟨hl, _, _, _⟩ | ⟨_, hst, _, _⟩
            · exact False.elim ((next_spec (idx i)).2.1 hl)
            · exact hst
          · intro i
            dsimp only
            rw [hv_const (idx i) (nextIdx (idx i)) (next_spec (idx i)).1 (Nat.le_refl _)]
            rcases hstep_uv (nextIdx (idx i)) with ⟨hl, _, _, _⟩ | ⟨_, _, hnoX, _⟩
            · exact False.elim ((next_spec (idx i)).2.1 hl)
            · exact hnoX
      have split_rmark_avoid : ∀ {u0 v0 : List Sym} (q0' : Fin M) (f0 : Nat → List Sym),
          f0 0 = (u0 ++ [.rmark]) ++ v0 →
          (∀ i, Step T_rules (f0 i) (f0 (i + 1))) →
          (∀ i, ¬ Step X (labelStr act q0' (f0 i)) (labelStr act q0' (f0 (i + 1)))) →
          (∃ g : Nat → List Sym, g 0 = u0 ++ [.rmark] ∧ (∀ i, Step T_rules (g i) (g (i + 1))) ∧
            (∀ i, ¬ Step X (labelStr act q0' (g i)) (labelStr act q0' (g (i + 1))))) ∨
          (∃ g : Nat → List Sym, g 0 = v0 ∧ (∀ i, Step T_rules (g i) (g (i + 1))) ∧
            (∀ i, ¬ Step X (labelStr act qz (g i)) (labelStr act qz (g (i + 1))))) := by
        intro u0 v0 q0' f0 hf0' hfstep' havoid'
        let stepInv : ∀ i (p : List Sym × List Sym), f0 i = (p.1 ++ [.rmark]) ++ p.2 →
            ∃ p' : (List Sym × List Sym) × Bool,
              f0 (i + 1) = (p'.1.1 ++ [.rmark]) ++ p'.1.2 ∧
              (if p'.2 then p'.1.2 = p.2 ∧ Step T_rules (p.1 ++ [.rmark]) (p'.1.1 ++ [.rmark]) ∧
                  ¬ Step X (labelStr act q0' (p.1 ++ [.rmark])) (labelStr act q0' (p'.1.1 ++ [.rmark]))
               else p'.1.1 = p.1 ∧ Step T_rules p.2 p'.1.2 ∧
                  ¬ Step X (labelStr act qz p.2) (labelStr act qz p'.1.2)) := by
          intro i p hfi
          rcases p with ⟨u, v⟩
          have hTi : Step T_rules ((u ++ [.rmark]) ++ v) (f0 (i + 1)) := hfi ▸ hfstep' i
          rcases step_split_rmark_T hTi with ⟨u', hw, hst⟩ | ⟨v', hw, hst⟩
          · refine ⟨((u', v), true), hw, rfl, hst, fun hX => havoid' i ?_⟩
            have heval : ∀ w, evalState act (w ++ [Sym.rmark]) q0' = qz := by
              intro w; dsimp only [act]
              simp [evalState_append, evalState, List.foldl_cons, List.foldl_nil, collatzModAct, qz]
            have hl1 : labelStr act q0' ((u ++ [Sym.rmark]) ++ v) =
                labelStr act q0' (u ++ [Sym.rmark]) ++ labelStr act qz v := by
              rw [labelStr_append, heval]
            have hl2 : labelStr act q0' ((u' ++ [Sym.rmark]) ++ v) =
                labelStr act q0' (u' ++ [Sym.rmark]) ++ labelStr act qz v := by
              rw [labelStr_append, heval]
            dsimp only at hfi
            rw [hfi, hw, hl1, hl2]
            exact hX.append_right _
          · refine ⟨((u, v'), false), hw, rfl, hst, fun hX => havoid' i ?_⟩
            have heval : ∀ w, evalState act (w ++ [Sym.rmark]) q0' = qz := by
              intro w; dsimp only [act]
              simp [evalState_append, evalState, List.foldl_cons, List.foldl_nil, collatzModAct, qz]
            have hl1 : labelStr act q0' ((u ++ [Sym.rmark]) ++ v) =
                labelStr act q0' (u ++ [Sym.rmark]) ++ labelStr act qz v := by
              rw [labelStr_append, heval]
            have hl2 : labelStr act q0' ((u ++ [Sym.rmark]) ++ v') =
                labelStr act q0' (u ++ [Sym.rmark]) ++ labelStr act qz v' := by
              rw [labelStr_append, heval]
            dsimp only at hfi
            rw [hfi, hw, hl1, hl2]
            exact hX.append_left _
        let rawSeq : ∀ i, { p : (List Sym × List Sym) × Bool // f0 i = (p.1.1 ++ [.rmark]) ++ p.1.2 } :=
          Nat.rec ⟨((u0, v0), true), hf0'⟩ (fun j st =>
            let ex := stepInv j st.1.1 st.2
            ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩)
        let uSeq : Nat → List Sym := fun i => (rawSeq i).1.1.1 ++ [.rmark]
        let vSeq : Nat → List Sym := fun i => (rawSeq i).1.1.2
        let isLeft : Nat → Prop := fun i =>
          (Classical.choose (stepInv i (rawSeq i).1.1 (rawSeq i).2)).2 = true
        have hstep_uv : ∀ i,
            (isLeft i ∧ Step T_rules (uSeq i) (uSeq (i + 1)) ∧
              ¬ Step X (labelStr act q0' (uSeq i)) (labelStr act q0' (uSeq (i + 1))) ∧
              vSeq (i + 1) = vSeq i) ∨
            (¬ isLeft i ∧ Step T_rules (vSeq i) (vSeq (i + 1)) ∧
              ¬ Step X (labelStr act qz (vSeq i)) (labelStr act qz (vSeq (i + 1))) ∧
              uSeq (i + 1) = uSeq i) := by
          intro i
          have hsp := (Classical.choose_spec (stepInv i (rawSeq i).1.1 (rawSeq i).2)).2
          by_cases hb : isLeft i
          · left
            change (Classical.choose (stepInv i (rawSeq i).1.1 (rawSeq i).2)).2 = true at hb
            rw [if_pos hb] at hsp
            exact ⟨hb, hsp.2.1, hsp.2.2, hsp.1⟩
          · right
            have hfb : (Classical.choose (stepInv i (rawSeq i).1.1 (rawSeq i).2)).2 = false := by
              cases hb' : (Classical.choose (stepInv i (rawSeq i).1.1 (rawSeq i).2)).2
              · rfl
              · exact False.elim (hb hb')
            rw [hfb] at hsp
            exact ⟨hb, hsp.2.1, hsp.2.2, congrArg (· ++ [.rmark]) hsp.1⟩
        by_cases hinfL : ∀ k, ∃ i, k ≤ i ∧ isLeft i
        · left
          have hmin : ∀ k, ∃ i, k ≤ i ∧ isLeft i ∧ ∀ m, k ≤ m → m < i → ¬ isLeft m := by
            intro k
            obtain ⟨i0, hki0, hi0⟩ := hinfL k
            induction i0 using Nat.strongRecOn generalizing k with
            | ind m ih_m =>
              by_cases hlt : ∃ j, k ≤ j ∧ j < m ∧ isLeft j
              · obtain ⟨j, hkj, hjm, hj⟩ := hlt; exact ih_m j hjm k hkj hj
              · exact ⟨m, hki0, hi0, fun j hkj hjm hpj => hlt ⟨j, hkj, hjm, hpj⟩⟩
          let nextIdx : Nat → Nat := fun k => Classical.choose (hmin k)
          have next_spec : ∀ k, k ≤ nextIdx k ∧ isLeft (nextIdx k) ∧
              ∀ m, k ≤ m → m < nextIdx k → ¬ isLeft m :=
            fun k => Classical.choose_spec (hmin k)
          let idx : Nat → Nat := Nat.rec 0 (fun _ k => nextIdx k + 1)
          have hu_const : ∀ k m, k ≤ m → m ≤ nextIdx k → uSeq k = uSeq m := by
            intro k m hkm hm_le
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
            induction d with
            | zero => rfl
            | succ d ih_d =>
              have hk_d : k + d ≤ nextIdx k := by omega
              have hlt : k + d < nextIdx k := by omega
              have hnot := (next_spec k).2.2 (k + d) (Nat.le_add_right k d) hlt
              rcases hstep_uv (k + d) with ⟨hl, _, _, _⟩ | ⟨_, _, _, heq⟩
              · exact False.elim (hnot hl)
              · rw [← Nat.add_assoc, heq]; exact ih_d (Nat.le_add_right k d) hk_d
          refine ⟨fun i => uSeq (idx i), rfl, ?_, ?_⟩
          · intro i
            dsimp only
            rw [hu_const (idx i) (nextIdx (idx i)) (next_spec (idx i)).1 (Nat.le_refl _)]
            rcases hstep_uv (nextIdx (idx i)) with ⟨_, hst, _, _⟩ | ⟨hn, _, _, _⟩
            · exact hst
            · exact False.elim (hn (next_spec (idx i)).2.1)
          · intro i
            dsimp only
            rw [hu_const (idx i) (nextIdx (idx i)) (next_spec (idx i)).1 (Nat.le_refl _)]
            rcases hstep_uv (nextIdx (idx i)) with ⟨_, _, hnoX, _⟩ | ⟨hn, _, _, _⟩
            · exact hnoX
            · exact False.elim (hn (next_spec (idx i)).2.1)
        · right
          have hfinL : ∃ k, ∀ i, k ≤ i → ¬ isLeft i :=
            Classical.byContradiction fun hnone => hinfL fun k =>
              Classical.byContradiction fun hno => hnone ⟨k, fun i hki hli => hno ⟨i, hki, hli⟩⟩
          obtain ⟨k, hk⟩ := hfinL
          have hinfR : ∀ m', ∃ i, m' ≤ i ∧ ¬ isLeft i :=
            fun m' => ⟨max m' k, Nat.le_max_left m' k, hk (max m' k) (Nat.le_max_right m' k)⟩
          have hmin : ∀ k0, ∃ i, k0 ≤ i ∧ ¬ isLeft i ∧ ∀ m, k0 ≤ m → m < i → isLeft m := by
            intro k0
            obtain ⟨i0, hki0, hi0⟩ := hinfR k0
            induction i0 using Nat.strongRecOn generalizing k0 with
            | ind m ih_m =>
              by_cases hlt : ∃ j, k0 ≤ j ∧ j < m ∧ ¬ isLeft j
              · obtain ⟨j, hkj, hjm, hj⟩ := hlt; exact ih_m j hjm k0 hkj hj
              · exact ⟨m, hki0, hi0, fun j hkj hjm => Classical.byContradiction fun hpj => hlt ⟨j, hkj, hjm, hpj⟩⟩
          let nextIdx : Nat → Nat := fun k0 => Classical.choose (hmin k0)
          have next_spec : ∀ k0, k0 ≤ nextIdx k0 ∧ ¬ isLeft (nextIdx k0) ∧
              ∀ m, k0 ≤ m → m < nextIdx k0 → isLeft m :=
            fun k0 => Classical.choose_spec (hmin k0)
          let idx : Nat → Nat := Nat.rec 0 (fun _ k0 => nextIdx k0 + 1)
          have hv_const : ∀ k0 m, k0 ≤ m → m ≤ nextIdx k0 → vSeq k0 = vSeq m := by
            intro k0 m hkm hm_le
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
            induction d with
            | zero => rfl
            | succ d ih_d =>
              have hk_d : k0 + d ≤ nextIdx k0 := by omega
              have hlt : k0 + d < nextIdx k0 := by omega
              have hL := (next_spec k0).2.2 (k0 + d) (Nat.le_add_right k0 d) hlt
              rcases hstep_uv (k0 + d) with ⟨_, _, _, heq⟩ | ⟨hn, _, _, _⟩
              · rw [← Nat.add_assoc, heq]; exact ih_d (Nat.le_add_right k0 d) hk_d
              · exact False.elim (hn hL)
          refine ⟨fun i => vSeq (idx i), rfl, ?_, ?_⟩
          · intro i
            dsimp only
            rw [hv_const (idx i) (nextIdx (idx i)) (next_spec (idx i)).1 (Nat.le_refl _)]
            rcases hstep_uv (nextIdx (idx i)) with ⟨hl, _, _, _⟩ | ⟨_, hst, _, _⟩
            · exact False.elim ((next_spec (idx i)).2.1 hl)
            · exact hst
          · intro i
            dsimp only
            rw [hv_const (idx i) (nextIdx (idx i)) (next_spec (idx i)).1 (Nat.le_refl _)]
            rcases hstep_uv (nextIdx (idx i)) with ⟨hl, _, _, _⟩ | ⟨_, _, hnoX, _⟩
            · exact False.elim ((next_spec (idx i)).2.1 hl)
            · exact hnoX
      -- Main delimiter-count induction body
      by_cases hrm : .rmark ∈ f 0
      · by_cases hlm : .lmark ∈ f 0
        · obtain ⟨u, v, hu_no_l, hf0_eq⟩ := split_at_sym_pub .lmark (f 0) hlm
          by_cases hu_rm : .rmark ∈ u
          · have hdu : 1 ≤ (delimsPub u).length :=
              List.length_pos_of_mem ((mem_delimsPub_rmark u).mpr hu_rm)
            have hdlv : 1 ≤ (delimsPub (.lmark :: v)).length :=
              List.length_pos_of_mem ((mem_delimsPub_lmark (.lmark :: v)).mpr (by simp))
            have hsum : (delimsPub u).length + (delimsPub (.lmark :: v)).length = n := by
              rw [← hlen, hf0_eq, delimsPub_append, List.length_append]
            rcases split_lmark_avoid q0 f hf0_eq hfstep havoid with
              ⟨g, hg0, hgstep, hgav⟩ | ⟨g, hg0, hgstep, hgav⟩
            · exact ih (delimsPub u).length (by omega) q0 g (by rw [hg0]) hgstep hgav
            · exact ih (delimsPub (.lmark :: v)).length (by omega) qz g (by rw [hg0]) hgstep hgav
          · have hpeel : ∃ f1 : Nat → List Sym, f1 0 = .lmark :: v ∧
                (∀ i, Step T_rules (f1 i) (f1 (i + 1))) ∧
                (∀ i, ¬ Step X (labelStr act qz (f1 i)) (labelStr act qz (f1 (i + 1)))) := by
              rcases split_lmark_avoid q0 f hf0_eq hfstep havoid with
                ⟨g, hg0, hgstep, _⟩ | ⟨g, hg0, hgstep, hgav⟩
              · exact False.elim (no_rmark_terminates_pub hu_rm ⟨g, hg0, hgstep⟩)
              · exact ⟨g, hg0, hgstep, hgav⟩
            obtain ⟨f1, hf1_0, hf1_step, hf1_av⟩ := hpeel
            have hn_eq : (delimsPub (.lmark :: v)).length = n := by
              have hdu0 : delimsPub u = [] := by
                rw [List.eq_nil_iff_forall_not_mem]
                intro x hx
                simp only [delimsPub, List.mem_filter, decide_eq_true_eq] at hx
                rcases hx.2 with rfl | rfl
                · exact hu_no_l hx.1
                · exact hu_rm hx.1
              rw [← hlen, hf0_eq, delimsPub_append, hdu0, List.nil_append]
            by_cases hlv : .lmark ∈ v
            · obtain ⟨m1, m2, _, hv_eq⟩ := split_at_sym_pub .lmark v hlv
              have h1 : .lmark :: v = (.lmark :: m1) ++ (.lmark :: m2) := by rw [hv_eq]; rfl
              have hd1 : 1 ≤ (delimsPub (.lmark :: m1)).length :=
                List.length_pos_of_mem ((mem_delimsPub_lmark _).mpr (by simp))
              have hd2 : 1 ≤ (delimsPub (.lmark :: m2)).length :=
                List.length_pos_of_mem ((mem_delimsPub_lmark _).mpr (by simp))
              have hsum : (delimsPub (.lmark :: m1)).length + (delimsPub (.lmark :: m2)).length = n := by
                rw [← hn_eq, h1, delimsPub_append, List.length_append]
              rcases split_lmark_avoid qz f1 (hf1_0.trans h1) hf1_step hf1_av with
                ⟨g, hg0, hgstep, hgav⟩ | ⟨g, hg0, hgstep, hgav⟩
              · exact ih (delimsPub (.lmark :: m1)).length (by omega) qz g (by rw [hg0]) hgstep hgav
              · exact ih (delimsPub (.lmark :: m2)).length (by omega) qz g (by rw [hg0]) hgstep hgav
            · have hrm_v : .rmark ∈ v := by
                have hmem : .rmark ∈ u ++ .lmark :: v := hf0_eq ▸ hrm
                simp only [List.mem_append, List.mem_cons] at hmem
                exact (hmem.resolve_left hu_rm).resolve_left (by decide)
              obtain ⟨mid, w, hmid_no_r, hv_eq⟩ := split_at_sym_pub .rmark v hrm_v
              have h1 : .lmark :: v = ((.lmark :: mid) ++ [.rmark]) ++ w := by
                rw [hv_eq]; simp [List.append_assoc]
              by_cases hwr : .rmark ∈ w
              · have hd1 : 1 ≤ (delimsPub ((.lmark :: mid) ++ [.rmark])).length :=
                  List.length_pos_of_mem ((mem_delimsPub_lmark _).mpr (by simp))
                have hd2 : 1 ≤ (delimsPub w).length :=
                  List.length_pos_of_mem ((mem_delimsPub_rmark _).mpr hwr)
                have hsum : (delimsPub ((.lmark :: mid) ++ [.rmark])).length + (delimsPub w).length = n := by
                  calc (delimsPub ((.lmark :: mid) ++ [.rmark])).length + (delimsPub w).length
                      = (delimsPub (((.lmark :: mid) ++ [.rmark]) ++ w)).length := by
                          simp only [delimsPub_append, List.length_append]
                    _ = (delimsPub (.lmark :: v)).length := by rw [← h1]
                    _ = n := hn_eq
                rcases split_rmark_avoid qz f1 (hf1_0.trans h1) hf1_step hf1_av with
                  ⟨g, hg0, hgstep, hgav⟩ | ⟨g, hg0, hgstep, hgav⟩
                · exact ih (delimsPub ((.lmark :: mid) ++ [.rmark])).length (by omega) qz g (by rw [hg0]) hgstep hgav
                · exact ih (delimsPub w).length (by omega) qz g (by rw [hg0]) hgstep hgav
              · rcases split_rmark_avoid qz f1 (hf1_0.trans h1) hf1_step hf1_av with
                  ⟨g, hg0, hgstep, hgav⟩ | ⟨g, hg0, hgstep, _⟩
                · refine ⟨g, ?_, hgstep, hgav⟩
                  rw [hg0]
                  refine ⟨mid, fun z hz => ⟨fun hzl => hlv ?_, fun hzr => hmid_no_r ?_⟩, rfl⟩
                  · rw [hv_eq, ← hzl]; simp [hz]
                  · rw [← hzr]; exact hz
                · exact False.elim (no_rmark_terminates_pub hwr ⟨g, hg0, hgstep⟩)
        · exact False.elim (no_lmark_terminates_pub hlm ⟨f, rfl, hfstep⟩)
      · exact False.elim (no_rmark_terminates_pub hrm ⟨f, rfl, hfstep⟩)
  exact hmain (delimsPub (f 0)).length q0 f rfl hfstep havoid

private theorem evalState_collatzModAct_pub (M : Nat) (hM : 0 < M)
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
            have hlin : ∀ a0 b0 c0 : Nat, (a0 * (b0 % M) + c0) % M = (a0 * b0 + c0) % M := by
              intro a0 b0 c0
              rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
            cases a with
            | f => simpa [collatzModAct, evalSym] using hlin 2 x 0
            | t => simp [collatzModAct, evalSym, hlin 2 x 1]
            | d0 => simpa [collatzModAct, evalSym] using hlin 3 x 0
            | d1 => simp [collatzModAct, evalSym, hlin 3 x 1]
            | d2 => simp [collatzModAct, evalSym, hlin 3 x 2]
            | lmark => simp [collatzModAct, evalSym]
            | rmark => exact False.elim (hu_rm (by simp))
          rw [hact]
          exact iha (evalSym a x) has_rm
      simpa [evalState, List.foldl_cons, collatzModAct, evalFrom_cons, evalSym] using
        hrest rest 1 hrm_rest

private theorem dt_decomp_pub {s t : List Sym} (hc : Canonical s) (hdt : Step DT_rules s t) :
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
      rw [← hx]; simp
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
  · left; refine ⟨by simpa using hs_eq, by simpa using ht_eq, ?_⟩
    rw [hs_eq]; simp [Val, evalFrom_append, evalFrom, evalSym]
  · right; refine ⟨by simpa using hs_eq, by simpa using ht_eq, ?_⟩
    rw [hs_eq]; simp [Val, evalFrom_append, evalFrom, evalSym]

private theorem resPred_mod_eq {M : Nat} (hM : 0 < M) {resPred : Nat → Bool}
    (hper : ∀ n, resPred (n + 2 * M) = resPred n) (n : Nat) :
    resPred (n % (2 * M)) = resPred n := by
  have h2M : 0 < 2 * M := by omega
  have hdiv : ∀ k, resPred (n % (2 * M) + 2 * M * k) = resPred (n % (2 * M)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  have h := hdiv (n / (2 * M))
  have heq : n % (2 * M) + 2 * M * (n / (2 * M)) = n := by
    rw [Nat.add_comm, Nat.div_add_mod]
  rw [heq] at h
  exact h.symm

private theorem two_mul_mod_eq {M : Nat} (_hM : 0 < M) (x : Nat) :
    2 * (x % M) = (2 * x) % (2 * M) :=
  (Nat.mul_mod_mul_left 2 x M).symm

private theorem two_mul_mod_add_one_eq {M : Nat} (hM : 0 < M) (x : Nat) :
    2 * (x % M) + 1 = (2 * x + 1) % (2 * M) := by
  have hdm : 2 * (M * (x / M)) + 2 * (x % M) = 2 * x := by
    have h := congrArg (2 * ·) (Nat.div_add_mod x M)
    simpa [Nat.mul_add] using h
  have h1 : 2 * x + 1 = 2 * (x % M) + 1 + 2 * M * (x / M) := by
    rw [Nat.mul_assoc]; omega
  symm
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have := Nat.mod_lt x hM
  omega

private theorem dt_step_in_X_iff_resPred (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (hper : ∀ n, resPred (n + 2 * M) = resPred n)
    {s t : List Sym} (hc : Canonical s) (hdt : Step DT_rules s t) :
    Step (dtRulesForResidues M hM resPred)
      (labelStr (collatzModAct M hM) ⟨0, hM⟩ s) (labelStr (collatzModAct M hM) ⟨0, hM⟩ t) ↔
    resPred (Val s) = true := by
  obtain ⟨p, hlp, hrmp, ⟨hs, ht, hval⟩ | ⟨hs, ht, hval⟩⟩ := dt_decomp_pub hc hdt
  · let q1 : Fin M := ⟨evalFrom p 1 % M, Nat.mod_lt _ hM⟩
    have hq1 : evalState (collatzModAct M hM) p ⟨0, hM⟩ = q1 :=
      evalState_collatzModAct_pub M hM p ⟨0, hM⟩ hlp hrmp
    have hmod_eq : 2 * q1.val = Val s % (2 * M) := by
      dsimp [q1]
      rw [hval]
      exact two_mul_mod_eq hM _
    have hres_eq : resPred (2 * q1.val) = resPred (Val s) := by
      rw [hmod_eq, resPred_mod_eq hM hper]
    constructor
    · intro hX
      obtain ⟨p1, s1, r_lab, hr_lab, hs1, ht1⟩ := step_iff.mp hX
      have hr_T : r_lab ∈ labelledT M hM := dtRulesForResidues_subset_labelledT M hM resPred r_lab hr_lab
      let r_dt : Rule Sym := { lhs := [.f, .rmark], rhs := [.rmark] }
      let r_dt_lab : Rule (Sym × Fin M) :=
        { lhs := labelStr (collatzModAct M hM) q1 r_dt.lhs
          rhs := labelStr (collatzModAct M hM) q1 r_dt.rhs }
      have hr_dt_T : r_dt_lab ∈ labelledT M hM := by
        simp only [labelledT, labelSRS, T_rules, DT_rules, List.mem_flatMap, List.mem_map]
        exact ⟨r_dt, by decide, q1, mem_finList M q1, rfl⟩
      have h1 : Step [r_lab] (labelStr (collatzModAct M hM) ⟨0, hM⟩ s) (labelStr (collatzModAct M hM) ⟨0, hM⟩ t) := by
        rw [hs1, ht1]; exact Step.mk p1 s1 r_lab (by simp)
      have h2 : Step [r_dt_lab] (labelStr (collatzModAct M hM) ⟨0, hM⟩ s) (labelStr (collatzModAct M hM) ⟨0, hM⟩ t) := by
        rw [hs, ht, labelStr_append, labelStr_append, hq1]
        simpa [r_dt_lab, r_dt] using
          Step.mk (labelStr (collatzModAct M hM) ⟨0, hM⟩ p) [] r_dt_lab (List.Mem.head [])
      have heq := labelledT_step_unique M hM hr_T hr_dt_T h1 h2
      rw [heq] at hr_lab
      obtain ⟨q', ⟨hp', hreq⟩ | ⟨hp', hreq⟩⟩ := (mem_dtRulesForResidues_iff M hM resPred r_dt_lab).mp hr_lab
      · have hq' : q' = q1 := by
          simp only [r_dt_lab, labelStr, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
          exact hreq.1.1.2.symm
        subst hq'
        rwa [← hres_eq]
      · simp only [r_dt_lab, labelStr, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
        cases hreq.1.1.1
    · intro htrue
      rw [← hres_eq] at htrue
      have hr_mem : { lhs := [(.f, q1), (.rmark, ⟨(2 * q1.val) % M, Nat.mod_lt _ hM⟩)],
                      rhs := [(.rmark, q1)] } ∈ dtRulesForResidues M hM resPred :=
        (mem_dtRulesForResidues_iff M hM resPred _).mpr ⟨q1, Or.inl ⟨htrue, rfl⟩⟩
      rw [hs, ht, labelStr_append, labelStr_append, hq1]
      simpa [labelStr, collatzModAct] using
        @Step.mk _ (dtRulesForResidues M hM resPred)
          (labelStr (collatzModAct M hM) ⟨0, hM⟩ p) [] _ hr_mem
  · let q1 : Fin M := ⟨evalFrom p 1 % M, Nat.mod_lt _ hM⟩
    have hq1 : evalState (collatzModAct M hM) p ⟨0, hM⟩ = q1 :=
      evalState_collatzModAct_pub M hM p ⟨0, hM⟩ hlp hrmp
    have hmod_eq : 2 * q1.val + 1 = Val s % (2 * M) := by
      dsimp [q1]
      rw [hval]
      exact two_mul_mod_add_one_eq hM _
    have hres_eq : resPred (2 * q1.val + 1) = resPred (Val s) := by
      rw [hmod_eq, resPred_mod_eq hM hper]
    constructor
    · intro hX
      obtain ⟨p1, s1, r_lab, hr_lab, hs1, ht1⟩ := step_iff.mp hX
      have hr_T : r_lab ∈ labelledT M hM := dtRulesForResidues_subset_labelledT M hM resPred r_lab hr_lab
      let r_dt : Rule Sym := { lhs := [.t, .rmark], rhs := [.d2, .rmark] }
      let r_dt_lab : Rule (Sym × Fin M) :=
        { lhs := labelStr (collatzModAct M hM) q1 r_dt.lhs
          rhs := labelStr (collatzModAct M hM) q1 r_dt.rhs }
      have hr_dt_T : r_dt_lab ∈ labelledT M hM := by
        simp only [labelledT, labelSRS, T_rules, DT_rules, List.mem_flatMap, List.mem_map]
        exact ⟨r_dt, by decide, q1, mem_finList M q1, rfl⟩
      have h1 : Step [r_lab] (labelStr (collatzModAct M hM) ⟨0, hM⟩ s) (labelStr (collatzModAct M hM) ⟨0, hM⟩ t) := by
        rw [hs1, ht1]; exact Step.mk p1 s1 r_lab (by simp)
      have h2 : Step [r_dt_lab] (labelStr (collatzModAct M hM) ⟨0, hM⟩ s) (labelStr (collatzModAct M hM) ⟨0, hM⟩ t) := by
        rw [hs, ht, labelStr_append, labelStr_append, hq1]
        simpa [r_dt_lab, r_dt] using
          Step.mk (labelStr (collatzModAct M hM) ⟨0, hM⟩ p) [] r_dt_lab (List.Mem.head [])
      have heq := labelledT_step_unique M hM hr_T hr_dt_T h1 h2
      rw [heq] at hr_lab
      obtain ⟨q', ⟨hp', hreq⟩ | ⟨hp', hreq⟩⟩ := (mem_dtRulesForResidues_iff M hM resPred r_dt_lab).mp hr_lab
      · simp only [r_dt_lab, labelStr, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
        cases hreq.1.1.1
      · have hq' : q' = q1 := by
          simp only [r_dt_lab, labelStr, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
          exact hreq.1.1.2.symm
        subst hq'
        rwa [← hres_eq]
    · intro htrue
      rw [← hres_eq] at htrue
      have hr_mem : { lhs := [(.t, q1), (.rmark, ⟨(2 * q1.val + 1) % M, Nat.mod_lt _ hM⟩)],
                      rhs := [(.d2, q1), (.rmark, ⟨(3 * q1.val + 2) % M, Nat.mod_lt _ hM⟩)] } ∈
                      dtRulesForResidues M hM resPred :=
        (mem_dtRulesForResidues_iff M hM resPred _).mpr ⟨q1, Or.inr ⟨htrue, rfl⟩⟩
      rw [hs, ht, labelStr_append, labelStr_append, hq1]
      simpa [labelStr, collatzModAct] using
        @Step.mk _ (dtRulesForResidues M hM resPred)
          (labelStr (collatzModAct M hM) ⟨0, hM⟩ p) [] _ hr_mem

private theorem step_X_not_dt (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (q0 : Fin M) {s t : List Sym} (hx : Step X_rules s t) :
    ¬ Step (dtRulesForResidues M hM resPred)
      (labelStr (collatzModAct M hM) q0 s) (labelStr (collatzModAct M hM) q0 t) := by
  intro hdt
  obtain ⟨p1, q1, r1, hr1, hs1, ht1⟩ := step_iff.mp hdt
  have hr1_T : r1 ∈ labelledT M hM := dtRulesForResidues_subset_labelledT M hM resPred r1 hr1
  have hx_T : Step T_rules s t := Step.mono (fun r hr => List.mem_append_right DT_rules hr) hx
  have hT_lab := step_labelStr_pub (collatzModAct M hM) (finList M) T_rules (mem_finList M)
    (by
      have hchk := collatzModModel_sound_T M hM
      unfold checkSemanticModel at hchk
      simp only [List.all_eq_true, decide_eq_true_eq] at hchk
      exact fun r hr q => hchk r hr q (mem_finList M q))
    q0 hx_T
  obtain ⟨r, hr, sp, sq, hs_eq, hw_eq, hstep_one⟩ := step_labelSRS_split_step
    (collatzModAct M hM) (finList M) T_rules
    (fun r hr => by obtain ⟨_, _, hl, _, _, _⟩ := T_rules_shape_pub hr; rw [hl]; simp)
    (by
      have hchk := collatzModModel_sound_T M hM
      unfold checkSemanticModel at hchk
      simp only [List.all_eq_true, decide_eq_true_eq] at hchk
      exact fun r hr q => hchk r hr q (mem_finList M q))
    hT_lab
  let r2 : Rule (Sym × Fin M) :=
    { lhs := labelStr (collatzModAct M hM) (evalState (collatzModAct M hM) sp q0) r.lhs
      rhs := labelStr (collatzModAct M hM) (evalState (collatzModAct M hM) sp q0) r.rhs }
  have hr2_T : r2 ∈ labelledT M hM := by
    simp only [labelledT, labelSRS, List.mem_flatMap, List.mem_map]
    exact ⟨r, hr, evalState (collatzModAct M hM) sp q0, mem_finList M _, rfl⟩
  have h1 : Step [r1] (labelStr (collatzModAct M hM) q0 s) (labelStr (collatzModAct M hM) q0 t) := by
    rw [hs1, ht1]; exact Step.mk p1 q1 r1 (by simp)
  have heq := labelledT_step_unique M hM hr1_T hr2_T h1 hstep_one
  rw [heq] at hr1
  have hr_X : r ∈ X_rules := by
    obtain ⟨px, qx, rx, hrx, hsx, htx⟩ := step_iff.mp hx
    have ht_eq : t = sp ++ r.rhs ++ sq := by
      have h := congrArg (List.map Prod.fst) hw_eq
      simpa [labelStr_map_fst, List.map_append] using h
    have hpos := T_rules_step_pos_eq hr (List.mem_append_right DT_rules hrx) hs_eq ht_eq hsx htx
    have hsp_eq : sp = px := (list_eq_of_append_eq_length
      (by simpa [List.append_assoc] using hs_eq.symm.trans hsx) hpos).1
    have hlen_r : r.lhs.length = 2 := by
      obtain ⟨_, _, hl, _, _, _⟩ := T_rules_shape_pub hr; rw [hl]; rfl
    have hlen_rx : rx.lhs.length = 2 := by
      obtain ⟨_, _, hl, _, _, _⟩ := T_rules_shape_pub (List.mem_append_right DT_rules hrx); rw [hl]; rfl
    have hrest := (list_eq_of_append_eq_length
      (by simpa [List.append_assoc] using hs_eq.symm.trans hsx) hpos).2
    have hlhs_eq : r.lhs = rx.lhs := (list_eq_of_append_eq_length hrest (by omega)).1
    have heq_r := T_rules_lhs_inj hr (List.mem_append_right DT_rules hrx) hlhs_eq
    rwa [heq_r]
  have hr2_X : r2 ∈ labelledX M hM := by
    simp only [labelledX, labelSRS, List.mem_flatMap, List.mem_map]
    exact ⟨r, hr_X, evalState (collatzModAct M hM) sp q0, mem_finList M _, rfl⟩
  exact not_mem_dtRulesForResidues_of_labelledX M hM resPred hr2_X hr1

private theorem exists_first_DT_step_pub (f : Nat → List Sym)
    (hf : ∀ i, Step T_rules (f i) (f (i + 1))) (i : Nat) :
    ∃ j, i ≤ j ∧ Step DT_rules (f j) (f (j + 1)) ∧
      ∀ m, i ≤ m → m < j → Step X_rules (f m) (f (m + 1)) := by
  classical
  have hex : ∃ j, i ≤ j ∧ Step DT_rules (f j) (f (j + 1)) := by
    apply Classical.byContradiction
    intro hnone
    have hX : ∀ k, Step X_rules (f (i + k)) (f (i + k + 1)) := by
      intro k
      rcases step_append_iff.mp (hf (i + k)) with hDT | hXk
      · exact False.elim (hnone ⟨i + k, Nat.le_add_right i k, hDT⟩)
      · exact hXk
    exact sn_T_minus_DT (f i) trivial ⟨fun k => f (i + k), rfl, fun k => by simpa [Nat.add_assoc] using hX k⟩
  obtain ⟨j0, hij0, hj0⟩ := hex
  have hmin : ∀ m, i ≤ m → Step DT_rules (f m) (f (m + 1)) →
      ∃ j, i ≤ j ∧ Step DT_rules (f j) (f (j + 1)) ∧
        ∀ m', i ≤ m' → m' < j → Step X_rules (f m') (f (m' + 1)) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro him hm
      by_cases hlt : ∃ m', i ≤ m' ∧ m' < m ∧ Step DT_rules (f m') (f (m' + 1))
      · obtain ⟨m', him', hm'm, hm'⟩ := hlt
        exact ih m' hm'm him' hm'
      · refine ⟨m, him, hm, fun m' him' hm'm => ?_⟩
        rcases step_append_iff.mp (hf m') with hDT | hX
        · exact False.elim (hlt ⟨m', him', hm'm, hDT⟩)
        · exact hX
  exact hmin j0 hij0 hj0

private theorem steps_to_finite_seq {α : Type} {R : SRS α} {a b : List α}
    (h : Steps R a b) :
    ∃ (len : Nat) (seq : Nat → List α), seq 0 = a ∧ seq len = b ∧
      ∀ j, j < len → Step R (seq j) (seq (j + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | @tail t' u' _ hstep ih =>
    obtain ⟨n, seq, h0, hlast, hsteps⟩ := ih
    let seq' : Nat → List α := fun j => if j ≤ n then seq j else u'
    refine ⟨n + 1, seq', by simp [seq', h0], by simp [seq', Nat.not_succ_le_self], ?_⟩
    intro j hj
    by_cases hle : j < n
    · have hj1 : j ≤ n := Nat.le_of_lt hle
      have hj2 : j + 1 ≤ n := hle
      simp only [seq', hj1, hj2, ↓reduceIte]
      exact hsteps j hle
    · have hjn : j = n := by omega
      subst hjn
      simp only [seq', Nat.le_refl, Nat.not_succ_le_self, ↓reduceIte, hlast]
      exact hstep

private structure RoundStepData (M : Nat) (hM : 0 < M) (resPred : Nat → Bool) (n k : Nat) where
  s : List Sym
  len : Nat
  seq : Nat → List Sym
  hc : Canonical s
  hv : Val s = iterT k n
  hlen : 0 < len
  h0 : seq 0 = s
  hclast : Canonical (seq len)
  hvlast : Val (seq len) = iterT (k + 1) n
  hsteps : ∀ j, j < len → Canonical (seq j) ∧ Val (seq j) = iterT k n ∧
    Step T_rules (seq j) (seq (j + 1)) ∧
    (resPred (iterT k n) = false →
      ¬ Step (dtRulesForResidues M hM resPred)
        (labelStr (collatzModAct M hM) ⟨0, hM⟩ (seq j))
        (labelStr (collatzModAct M hM) ⟨0, hM⟩ (seq (j + 1))))

/-- **Theorem 2 (`sn_labelledT_diff_iff_orbit_vt`)**: `SN(T_lab \ X)` holds for
    `X = dtRulesForResidues M hM resPred` (periodic mod `2*M`) iff every positive-integer
    `T`-orbit that avoids `{n : resPred n = true}` from some index onwards reaches `1`. -/
theorem sn_labelledT_diff_iff_orbit_vt (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (hper : ∀ n, resPred (n + 2 * M) = resPred n) :
    SN (labelledComplement (labelledT M hM) (dtRulesForResidues M hM resPred)) ↔
      ∀ n : Nat, 1 ≤ n →
        (∃ K : Nat, ∀ k, K ≤ k → iterT k n ≠ 1 → resPred (iterT k n) = false) →
        ∃ k : Nat, iterT k n = 1 := by
  let act := collatzModAct M hM
  let X := dtRulesForResidues M hM resPred
  have hne_lhs : ∀ r ∈ T_rules, r.lhs ≠ [] := by
    intro r hr; obtain ⟨_, _, hl, _, _, _⟩ := T_rules_shape_pub hr; rw [hl]; simp
  have hequiv := sn_label_diff_iff_vt act (finList M) T_rules X
    (finList_ne_nil hM) (mem_finList M) hne_lhs (collatzModModel_sound_T M hM)
    (labelledT_step_disjoint M hM X (dtRulesForResidues_subset_labelledT M hM resPred))
  change SN (labelledComplement (labelSRS act (finList M) T_rules) X) ↔ _
  rw [hequiv]
  let qz : Fin M := ⟨0, hM⟩
  constructor
  · intro hvt n hn ⟨K, hK⟩
    apply Classical.byContradiction
    intro hnever
    have hne1 : ∀ k, iterT k n ≠ 1 := fun k hk => hnever ⟨k, hk⟩
    have hgt1 : ∀ k, 1 < iterT k n := by
      intro k
      have hpos := iterT_pos k hn
      have hne := hne1 k
      omega
    have hround : ∀ (s : List Sym), Canonical s → 1 < Val s →
        ∃ (len : Nat) (seq : Nat → List Sym),
          0 < len ∧ seq 0 = s ∧ Canonical (seq len) ∧ Val (seq len) = T (Val s) ∧
          (∀ j, j < len → Canonical (seq j) ∧ Val (seq j) = Val s ∧
            Step T_rules (seq j) (seq (j + 1)) ∧
            (resPred (Val s) = false → ¬ Step X (labelStr act qz (seq j)) (labelStr act qz (seq (j + 1))))) := by
      intro s hc hv
      obtain ⟨s', s'', hX, hDT, hc'', hv''⟩ := exists_dt_step_of_gt_one hc hv
      obtain ⟨lenX, seqX, hX0, hXlast, hXsteps⟩ := steps_to_finite_seq hX
      let seq : Nat → List Sym := fun j => if j ≤ lenX then seqX j else s''
      refine ⟨lenX + 1, seq, Nat.zero_lt_succ lenX, by simp [seq, hX0],
        by simp [seq, Nat.not_succ_le_self, hc''],
        by simp [seq, Nat.not_succ_le_self, hv''], ?_⟩
      intro j hj
      have hcanon_X : ∀ m, m ≤ lenX → Canonical (seqX m) ∧ Val (seqX m) = Val s := by
        intro m hm
        induction m with
        | zero => simp [hX0, hc]
        | succ m' ihm =>
          have hm' : m' < lenX := by omega
          obtain ⟨hcm', hvm'⟩ := ihm (Nat.le_of_lt hm')
          exact ⟨canonical_step_T hcm' (Step.mono (fun _ h => List.mem_append_right DT_rules h) (hXsteps m' hm')),
            by rw [val_step_X (hXsteps m' hm'), hvm']⟩
      by_cases hltX : j < lenX
      · have hj1 : j ≤ lenX := Nat.le_of_lt hltX
        have hj2 : j + 1 ≤ lenX := hltX
        obtain ⟨hcj, hvj⟩ := hcanon_X j hj1
        have hstX := hXsteps j hltX
        refine ⟨by simpa [seq, hj1] using hcj, by simpa [seq, hj1] using hvj, ?_, fun _ => ?_⟩
        · simpa [seq, hj1, hj2] using Step.mono (fun _ h => List.mem_append_right DT_rules h) hstX
        · simpa [seq, hj1, hj2] using step_X_not_dt M hM resPred qz hstX
      · have hj_eq : j = lenX := by omega
        rw [hj_eq]
        obtain ⟨hcs', hvs'⟩ := hcanon_X lenX (Nat.le_refl _)
        have hstDT : Step DT_rules (seqX lenX) s'' := hXlast ▸ hDT
        refine ⟨by simpa [seq] using hcs', by simpa [seq] using hvs', ?_, fun hfalse hXstep => ?_⟩
        · simp only [seq, Nat.le_refl, Nat.not_succ_le_self, ↓reduceIte]
          exact Step.mono (fun _ h => List.mem_append_left X_rules h) hstDT
        · simp only [seq, Nat.le_refl, Nat.not_succ_le_self, ↓reduceIte] at hXstep
          have htrue := (dt_step_in_X_iff_resPred M hM resPred hper hcs' hstDT).mp hXstep
          rw [hvs', hfalse] at htrue
          cases htrue
    let stepNext : ∀ k, RoundStepData M hM resPred n k → RoundStepData M hM resPred n (k + 1) :=
      fun k prev =>
        let hex := hround (prev.seq prev.len) prev.hclast (prev.hvlast.symm ▸ hgt1 (k + 1))
        let len := Classical.choose hex
        let hex1 := Classical.choose_spec hex
        let seq := Classical.choose hex1
        let hsp := Classical.choose_spec hex1
        ⟨prev.seq prev.len, len, seq, prev.hclast, prev.hvlast, hsp.1, hsp.2.1, hsp.2.2.1,
          by
            show Val (seq len) = iterT (k + 1 + 1) n
            rw [hsp.2.2.2.1, prev.hvlast]
            exact (iterT_succ_right (k + 1) n).symm,
          fun j hj => by
            obtain ⟨h1, h2, h3, h4⟩ := hsp.2.2.2.2 j hj
            exact ⟨h1, h2.trans prev.hvlast, h3, fun hf => h4 (by rwa [prev.hvlast])⟩⟩
    let roundStep : ∀ (k : Nat), RoundStepData M hM resPred n k :=
      Nat.rec (
        let hex := hround (toCanonical n) (canonical_toCanonical n)
          ((val_toCanonical hn).symm ▸ hgt1 0)
        let len := Classical.choose hex
        let hex1 := Classical.choose_spec hex
        let seq := Classical.choose hex1
        let hsp := Classical.choose_spec hex1
        ⟨toCanonical n, len, seq, canonical_toCanonical n, val_toCanonical hn,
          hsp.1, hsp.2.1, hsp.2.2.1,
          by
            show Val (seq len) = iterT (0 + 1) n
            rw [hsp.2.2.2.1, val_toCanonical hn, iterT_succ_right]
            rfl,
          fun j hj => by
            obtain ⟨h1, h2, h3, h4⟩ := hsp.2.2.2.2 j hj
            exact ⟨h1, h2.trans (val_toCanonical hn), h3, fun hf => h4 (by rwa [val_toCanonical hn])⟩⟩)
        stepNext
    let posAt : Nat → Nat × Nat :=
      Nat.rec (0, 0) fun _ ⟨k, j⟩ =>
        if j + 1 < (roundStep k).len then (k, j + 1) else (k + 1, 0)
    have hpos_valid : ∀ i, (posAt i).2 < (roundStep (posAt i).1).len := by
      intro i
      induction i with
      | zero => exact (roundStep 0).hlen
      | succ i _ =>
        by_cases hj : (posAt i).2 + 1 < (roundStep (posAt i).1).len
        · have hi1 : posAt (i + 1) = ((posAt i).1, (posAt i).2 + 1) := by
            change (if (posAt i).2 + 1 < (roundStep (posAt i).1).len
              then ((posAt i).1, (posAt i).2 + 1) else ((posAt i).1 + 1, 0)) = _
            rw [if_pos hj]
          rw [hi1]; exact hj
        · have hi1 : posAt (i + 1) = ((posAt i).1 + 1, 0) := by
            change (if (posAt i).2 + 1 < (roundStep (posAt i).1).len
              then ((posAt i).1, (posAt i).2 + 1) else ((posAt i).1 + 1, 0)) = _
            rw [if_neg hj]
          rw [hi1]; exact (roundStep ((posAt i).1 + 1)).hlen
    have hpos_k_le : ∀ i, (posAt i).1 ≤ (posAt (i + 1)).1 := by
      intro i
      change _ ≤ (if (posAt i).2 + 1 < (roundStep (posAt i).1).len then ((posAt i).1, (posAt i).2 + 1)
        else ((posAt i).1 + 1, 0)).1
      split <;> omega
    have hpos_k_unbounded : ∀ k : Nat, ∃ i, k ≤ (posAt i).1 := by
      intro k
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨i, hi⟩ := ih
        by_cases hgt : k + 1 ≤ (posAt i).1
        · exact ⟨i, hgt⟩
        · have heq : (posAt i).1 = k := by omega
          have hstep_up : ∀ d i0, (posAt i0).1 = k →
              (posAt i0).2 + d = (roundStep k).len →
              k + 1 ≤ (posAt (i0 + d)).1 := by
            intro d
            induction d with
            | zero =>
              intro i0 hk hd
              have := hpos_valid i0
              rw [hk] at this
              omega
            | succ d ihd =>
              intro i0 hk hd
              by_cases hj : (posAt i0).2 + 1 < (roundStep k).len
              · have hi1 : posAt (i0 + 1) = (k, (posAt i0).2 + 1) := by
                  change (if (posAt i0).2 + 1 < (roundStep (posAt i0).1).len then ((posAt i0).1, (posAt i0).2 + 1)
                    else ((posAt i0).1 + 1, 0)) = _
                  rw [hk, if_pos hj]
                have hres := ihd (i0 + 1) (by rw [hi1]) (by rw [hi1]; simp; omega)
                simpa [Nat.add_assoc, Nat.add_comm 1 d] using hres
              · have hi1 : posAt (i0 + 1) = (k + 1, 0) := by
                  change (if (posAt i0).2 + 1 < (roundStep (posAt i0).1).len then ((posAt i0).1, (posAt i0).2 + 1)
                    else ((posAt i0).1 + 1, 0)) = _
                  rw [hk, if_neg hj]
                have hmono : ∀ m, (posAt (i0 + 1)).1 ≤ (posAt (i0 + 1 + m)).1 := by
                  intro m
                  induction m with
                  | zero => exact Nat.le_refl _
                  | succ m ihm => exact Nat.le_trans ihm (hpos_k_le (i0 + 1 + m))
                have := hmono d
                rw [hi1] at this
                simpa [Nat.add_assoc, Nat.add_comm 1 d] using this
          have hlt := hpos_valid i
          rw [heq] at hlt
          exact ⟨i + ((roundStep k).len - (posAt i).2),
            hstep_up ((roundStep k).len - (posAt i).2) i heq (by omega)⟩
    let f : Nat → List Sym := fun i => (roundStep (posAt i).1).seq (posAt i).2
    have hf_step : ∀ i, Step T_rules (f i) (f (i + 1)) := by
      intro i
      let k := (posAt i).1
      let j := (posAt i).2
      have hj_lt : j < (roundStep k).len := hpos_valid i
      have hsp := (roundStep k).hsteps j hj_lt
      by_cases hj : j + 1 < (roundStep k).len
      · have hi1 : posAt (i + 1) = (k, j + 1) := by
          change (if j + 1 < (roundStep k).len then (k, j + 1) else (k + 1, 0)) = _
          rw [if_pos hj]
        change Step T_rules ((roundStep k).seq j) ((roundStep (posAt (i + 1)).1).seq (posAt (i + 1)).2)
        rw [hi1]
        exact hsp.2.2.1
      · have hj_eq : j + 1 = (roundStep k).len := by omega
        have hi1 : posAt (i + 1) = (k + 1, 0) := by
          change (if j + 1 < (roundStep k).len then (k, j + 1) else (k + 1, 0)) = _
          rw [if_neg hj]
        change Step T_rules ((roundStep k).seq j) ((roundStep (posAt (i + 1)).1).seq (posAt (i + 1)).2)
        rw [hi1]
        have h0_eq : (roundStep (k + 1)).seq 0 = (roundStep k).seq (roundStep k).len := by
          rw [(roundStep (k + 1)).h0]
        rw [h0_eq, ← hj_eq]
        exact hsp.2.2.1
    obtain ⟨iK, hiK⟩ := hpos_k_unbounded K
    obtain ⟨i, hki, hXi⟩ := hvt qz (f 0) f rfl hf_step iK
    have hik : K ≤ (posAt i).1 := by
      have hmono : ∀ m, (posAt iK).1 ≤ (posAt (iK + m)).1 := by
        intro m
        induction m with
        | zero => exact Nat.le_refl _
        | succ m ihm => exact Nat.le_trans ihm (hpos_k_le (iK + m))
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hki
      exact Nat.le_trans hiK (hmono d)
    have hfalse : resPred (iterT (posAt i).1 n) = false := hK (posAt i).1 hik (hne1 _)
    let k := (posAt i).1
    let j := (posAt i).2
    have hj_lt : j < (roundStep k).len := hpos_valid i
    have hnoX := ((roundStep k).hsteps j hj_lt).2.2.2 hfalse
    by_cases hj : j + 1 < (roundStep k).len
    · have hi1 : posAt (i + 1) = (k, j + 1) := by
        change (if j + 1 < (roundStep k).len then (k, j + 1) else (k + 1, 0)) = _
        rw [if_pos hj]
      apply hnoX
      change Step X (labelStr act qz ((roundStep k).seq j))
        (labelStr act qz ((roundStep (posAt (i + 1)).1).seq (posAt (i + 1)).2)) at hXi
      rwa [hi1] at hXi
    · have hj_eq : j + 1 = (roundStep k).len := by omega
      have hi1 : posAt (i + 1) = (k + 1, 0) := by
        change (if j + 1 < (roundStep k).len then (k, j + 1) else (k + 1, 0)) = _
        rw [if_neg hj]
      apply hnoX
      change Step X (labelStr act qz ((roundStep k).seq j))
        (labelStr act qz ((roundStep (posAt (i + 1)).1).seq (posAt (i + 1)).2)) at hXi
      have h0_eq : (roundStep (k + 1)).seq 0 = (roundStep k).seq (roundStep k).len := by
        rw [(roundStep (k + 1)).h0]
      rw [hi1, h0_eq, ← hj_eq] at hXi
      exact hXi
  · intro horbit q0 s0 f hf0 hfstep k0
    apply Classical.byContradiction
    intro hno
    have havoid : ∀ i, ¬ Step X (labelStr act q0 (f (k0 + i))) (labelStr act q0 (f (k0 + i + 1))) := by
      intro i hX
      apply hno ⟨k0 + i, Nat.le_add_right k0 i, ?_⟩
      simpa [Nat.add_assoc] using hX
    obtain ⟨g, hc0, hgstep, hgav⟩ :=
      T_rules_avoid_canonical M hM resPred q0 (fun i => f (k0 + i))
        (fun i => by simpa [Nat.add_assoc] using hfstep (k0 + i)) havoid
    have hc_all : ∀ i, Canonical (g i) := by
      intro i
      induction i with
      | zero => exact hc0
      | succ j ih => exact canonical_step_T ih (hgstep j)
    have hne1_g : ∀ i, Val (g i) ≠ 1 := by
      intro i hv1
      have ⟨_, hnf⟩ := val_eq_one_nf (hc_all i) hv1
      exact hnf (g (i + 1)) (hgstep i)
    have hreach : ∀ m i, ∃ j, i ≤ j ∧ Val (g j) = iterT m (Val (g i)) := by
      intro m
      induction m with
      | zero => intro i; exact ⟨i, Nat.le_refl i, rfl⟩
      | succ m ih =>
        intro i
        obtain ⟨j0, hij0, hj0_DT, hj0_X⟩ := exists_first_DT_step_pub g hgstep i
        have hv_j0 : Val (g j0) = Val (g i) := by
          have hwalk : ∀ d, i + d ≤ j0 → Val (g (i + d)) = Val (g i) := by
            intro d
            induction d with
            | zero => intro _; rfl
            | succ d ihd =>
              intro hle
              have hlt : i + d < j0 := by omega
              have hstep := hj0_X (i + d) (Nat.le_add_right i d) hlt
              have hv1 : Val (g (i + d + 1)) = Val (g (i + d)) := val_step_X hstep
              have hv2 : Val (g (i + d)) = Val (g i) := ihd (by omega)
              simpa [Nat.add_assoc] using hv1.trans hv2
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij0
          exact hwalk d (Nat.le_refl _)
        have hv_succ : Val (g (j0 + 1)) = T (Val (g i)) := by
          rw [val_step_DT (hc_all j0) hj0_DT, hv_j0]
        obtain ⟨j1, hj01, hj1⟩ := ih (j0 + 1)
        refine ⟨j1, Nat.le_trans hij0 (Nat.le_trans (Nat.le_succ j0) hj01), ?_⟩
        rw [hj1, hv_succ]; rfl
    let n := Val (g 0)
    have hn : 1 ≤ n := val_canonical_pos hc0
    have hfalse_all : ∀ m, resPred (iterT m n) = false := by
      intro m
      obtain ⟨j, _, hj⟩ := hreach m 0
      obtain ⟨j0, hj0_le, hj0_DT, hj0_X⟩ := exists_first_DT_step_pub g hgstep j
      have hv_j0 : Val (g j0) = Val (g j) := by
        have hwalk : ∀ d, j + d ≤ j0 → Val (g (j + d)) = Val (g j) := by
          intro d
          induction d with
          | zero => intro _; rfl
          | succ d ihd =>
            intro hle
            have hlt : j + d < j0 := by omega
            have hstep := hj0_X (j + d) (Nat.le_add_right j d) hlt
            have hv1 : Val (g (j + d + 1)) = Val (g (j + d)) := val_step_X hstep
            have hv2 : Val (g (j + d)) = Val (g j) := ihd (by omega)
            simpa [Nat.add_assoc] using hv1.trans hv2
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj0_le
        exact hwalk d (Nat.le_refl _)
      cases hres : resPred (iterT m n) with
      | false => rfl
      | true =>
        exfalso
        apply hgav j0
        apply (dt_step_in_X_iff_resPred M hM resPred hper (hc_all j0) hj0_DT).mpr
        rw [hv_j0, hj]
        exact hres
    obtain ⟨m, hm⟩ := horbit n hn ⟨0, fun m _ _ => hfalse_all m⟩
    obtain ⟨j, _, hj⟩ := hreach m 0
    exact hne1_g j (hj.trans hm)

end TLabOrbit

/-! ## 3. Exact Control Cycles, `5n + 1` Semantic Model & Control Avoidance -/

section ControlSystems

private theorem mkStep13 {α : Type} {R : SRS α} {s t : List α} (p q : List α) (r : Rule α)
    (hr : r ∈ R) (hs : s = p ++ r.lhs ++ q) (ht : t = p ++ r.rhs ++ q) :
    Step R s t := by
  subst hs; subst ht; exact Step.mk p q r hr

/-- Exact 45-step (11-round) cycle at `Val = 17` in `TMinus_SRS`:
    `17 → 25 → 37 → 55 → 82 → 41 → 61 → 91 → 136 → 68 → 34 → 17`. -/
theorem tminus_cycle_17 :
    StepsPlus TMinus_SRS (toCanonical 17) (toCanonical 17) := by
  have h17 : toCanonical 17 = [.lmark, .f, .f, .f, .t, .rmark] := by
    unfold toCanonical
    rw [binMid]; simp
    rw [binMid]; simp
    rw [binMid]; simp
    rw [binMid]; simp
    rw [binMid]; simp
  rw [h17]
  have s1  : Step TMinus_SRS [.lmark, .f, .f, .f, .t, .rmark] [.lmark, .f, .f, .f, .d1, .rmark] :=
    mkStep13 [.lmark, .f, .f, .f] [] { lhs := [.t, .rmark], rhs := [.d1, .rmark] } (by decide) rfl rfl
  have s2  : Step TMinus_SRS [.lmark, .f, .f, .f, .d1, .rmark] [.lmark, .f, .f, .d0, .t, .rmark] :=
    mkStep13 [.lmark, .f, .f] [.rmark] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
  have s3  : Step TMinus_SRS [.lmark, .f, .f, .d0, .t, .rmark] [.lmark, .f, .d0, .f, .t, .rmark] :=
    mkStep13 [.lmark, .f] [.t, .rmark] { lhs := [.f, .d0], rhs := [.d0, .f] } (by decide) rfl rfl
  have s4  : Step TMinus_SRS [.lmark, .f, .d0, .f, .t, .rmark] [.lmark, .d0, .f, .f, .t, .rmark] :=
    mkStep13 [.lmark] [.f, .t, .rmark] { lhs := [.f, .d0], rhs := [.d0, .f] } (by decide) rfl rfl
  have s5  : Step TMinus_SRS [.lmark, .d0, .f, .f, .t, .rmark] [.lmark, .t, .f, .f, .t, .rmark] :=
    mkStep13 [] [.f, .f, .t, .rmark] { lhs := [.lmark, .d0], rhs := [.lmark, .t] } (by decide) rfl rfl
  have s6  : Step TMinus_SRS [.lmark, .t, .f, .f, .t, .rmark] [.lmark, .t, .f, .f, .d1, .rmark] :=
    mkStep13 [.lmark, .t, .f, .f] [] { lhs := [.t, .rmark], rhs := [.d1, .rmark] } (by decide) rfl rfl
  have s7  : Step TMinus_SRS [.lmark, .t, .f, .f, .d1, .rmark] [.lmark, .t, .f, .d0, .t, .rmark] :=
    mkStep13 [.lmark, .t, .f] [.rmark] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
  have s8  : Step TMinus_SRS [.lmark, .t, .f, .d0, .t, .rmark] [.lmark, .t, .d0, .f, .t, .rmark] :=
    mkStep13 [.lmark, .t] [.t, .rmark] { lhs := [.f, .d0], rhs := [.d0, .f] } (by decide) rfl rfl
  have s9  : Step TMinus_SRS [.lmark, .t, .d0, .f, .t, .rmark] [.lmark, .d1, .t, .f, .t, .rmark] :=
    mkStep13 [.lmark] [.f, .t, .rmark] { lhs := [.t, .d0], rhs := [.d1, .t] } (by decide) rfl rfl
  have s10 : Step TMinus_SRS [.lmark, .d1, .t, .f, .t, .rmark] [.lmark, .f, .f, .t, .f, .t, .rmark] :=
    mkStep13 [] [.t, .f, .t, .rmark] { lhs := [.lmark, .d1], rhs := [.lmark, .f, .f] } (by decide) rfl rfl
  have s11 : Step TMinus_SRS [.lmark, .f, .f, .t, .f, .t, .rmark] [.lmark, .f, .f, .t, .f, .d1, .rmark] :=
    mkStep13 [.lmark, .f, .f, .t, .f] [] { lhs := [.t, .rmark], rhs := [.d1, .rmark] } (by decide) rfl rfl
  have s12 : Step TMinus_SRS [.lmark, .f, .f, .t, .f, .d1, .rmark] [.lmark, .f, .f, .t, .d0, .t, .rmark] :=
    mkStep13 [.lmark, .f, .f, .t] [.rmark] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
  have s13 : Step TMinus_SRS [.lmark, .f, .f, .t, .d0, .t, .rmark] [.lmark, .f, .f, .d1, .t, .t, .rmark] :=
    mkStep13 [.lmark, .f, .f] [.t, .rmark] { lhs := [.t, .d0], rhs := [.d1, .t] } (by decide) rfl rfl
  have s14 : Step TMinus_SRS [.lmark, .f, .f, .d1, .t, .t, .rmark] [.lmark, .f, .d0, .t, .t, .t, .rmark] :=
    mkStep13 [.lmark, .f] [.t, .t, .rmark] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
  have s15 : Step TMinus_SRS [.lmark, .f, .d0, .t, .t, .t, .rmark] [.lmark, .d0, .f, .t, .t, .t, .rmark] :=
    mkStep13 [.lmark] [.t, .t, .t, .rmark] { lhs := [.f, .d0], rhs := [.d0, .f] } (by decide) rfl rfl
  have s16 : Step TMinus_SRS [.lmark, .d0, .f, .t, .t, .t, .rmark] [.lmark, .t, .f, .t, .t, .t, .rmark] :=
    mkStep13 [] [.f, .t, .t, .t, .rmark] { lhs := [.lmark, .d0], rhs := [.lmark, .t] } (by decide) rfl rfl
  have s17 : Step TMinus_SRS [.lmark, .t, .f, .t, .t, .t, .rmark] [.lmark, .t, .f, .t, .t, .d1, .rmark] :=
    mkStep13 [.lmark, .t, .f, .t, .t] [] { lhs := [.t, .rmark], rhs := [.d1, .rmark] } (by decide) rfl rfl
  have s18 : Step TMinus_SRS [.lmark, .t, .f, .t, .t, .d1, .rmark] [.lmark, .t, .f, .t, .d2, .f, .rmark] :=
    mkStep13 [.lmark, .t, .f, .t] [.rmark] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) rfl rfl
  have s19 : Step TMinus_SRS [.lmark, .t, .f, .t, .d2, .f, .rmark] [.lmark, .t, .f, .d2, .t, .f, .rmark] :=
    mkStep13 [.lmark, .t, .f] [.f, .rmark] { lhs := [.t, .d2], rhs := [.d2, .t] } (by decide) rfl rfl
  have s20 : Step TMinus_SRS [.lmark, .t, .f, .d2, .t, .f, .rmark] [.lmark, .t, .d1, .f, .t, .f, .rmark] :=
    mkStep13 [.lmark, .t] [.t, .f, .rmark] { lhs := [.f, .d2], rhs := [.d1, .f] } (by decide) rfl rfl
  have s21 : Step TMinus_SRS [.lmark, .t, .d1, .f, .t, .f, .rmark] [.lmark, .d2, .f, .f, .t, .f, .rmark] :=
    mkStep13 [.lmark] [.f, .t, .f, .rmark] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) rfl rfl
  have s22 : Step TMinus_SRS [.lmark, .d2, .f, .f, .t, .f, .rmark] [.lmark, .f, .t, .f, .f, .t, .f, .rmark] :=
    mkStep13 [] [.f, .f, .t, .f, .rmark] { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } (by decide) rfl rfl
  have s23 : Step TMinus_SRS [.lmark, .f, .t, .f, .f, .t, .f, .rmark] [.lmark, .f, .t, .f, .f, .t, .rmark] :=
    mkStep13 [.lmark, .f, .t, .f, .f, .t] [] { lhs := [.f, .rmark], rhs := [.rmark] } (by decide) rfl rfl
  have s24 : Step TMinus_SRS [.lmark, .f, .t, .f, .f, .t, .rmark] [.lmark, .f, .t, .f, .f, .d1, .rmark] :=
    mkStep13 [.lmark, .f, .t, .f, .f] [] { lhs := [.t, .rmark], rhs := [.d1, .rmark] } (by decide) rfl rfl
  have s25 : Step TMinus_SRS [.lmark, .f, .t, .f, .f, .d1, .rmark] [.lmark, .f, .t, .f, .d0, .t, .rmark] :=
    mkStep13 [.lmark, .f, .t, .f] [.rmark] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
  have s26 : Step TMinus_SRS [.lmark, .f, .t, .f, .d0, .t, .rmark] [.lmark, .f, .t, .d0, .f, .t, .rmark] :=
    mkStep13 [.lmark, .f, .t] [.t, .rmark] { lhs := [.f, .d0], rhs := [.d0, .f] } (by decide) rfl rfl
  have s27 : Step TMinus_SRS [.lmark, .f, .t, .d0, .f, .t, .rmark] [.lmark, .f, .d1, .t, .f, .t, .rmark] :=
    mkStep13 [.lmark, .f] [.f, .t, .rmark] { lhs := [.t, .d0], rhs := [.d1, .t] } (by decide) rfl rfl
  have s28 : Step TMinus_SRS [.lmark, .f, .d1, .t, .f, .t, .rmark] [.lmark, .d0, .t, .t, .f, .t, .rmark] :=
    mkStep13 [.lmark] [.t, .f, .t, .rmark] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
  have s29 : Step TMinus_SRS [.lmark, .d0, .t, .t, .f, .t, .rmark] [.lmark, .t, .t, .t, .f, .t, .rmark] :=
    mkStep13 [] [.t, .t, .f, .t, .rmark] { lhs := [.lmark, .d0], rhs := [.lmark, .t] } (by decide) rfl rfl
  have s30 : Step TMinus_SRS [.lmark, .t, .t, .t, .f, .t, .rmark] [.lmark, .t, .t, .t, .f, .d1, .rmark] :=
    mkStep13 [.lmark, .t, .t, .t, .f] [] { lhs := [.t, .rmark], rhs := [.d1, .rmark] } (by decide) rfl rfl
  have s31 : Step TMinus_SRS [.lmark, .t, .t, .t, .f, .d1, .rmark] [.lmark, .t, .t, .t, .d0, .t, .rmark] :=
    mkStep13 [.lmark, .t, .t, .t] [.rmark] { lhs := [.f, .d1], rhs := [.d0, .t] } (by decide) rfl rfl
  have s32 : Step TMinus_SRS [.lmark, .t, .t, .t, .d0, .t, .rmark] [.lmark, .t, .t, .d1, .t, .t, .rmark] :=
    mkStep13 [.lmark, .t, .t] [.t, .rmark] { lhs := [.t, .d0], rhs := [.d1, .t] } (by decide) rfl rfl
  have s33 : Step TMinus_SRS [.lmark, .t, .t, .d1, .t, .t, .rmark] [.lmark, .t, .d2, .f, .t, .t, .rmark] :=
    mkStep13 [.lmark, .t] [.t, .t, .rmark] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) rfl rfl
  have s34 : Step TMinus_SRS [.lmark, .t, .d2, .f, .t, .t, .rmark] [.lmark, .d2, .t, .f, .t, .t, .rmark] :=
    mkStep13 [.lmark] [.f, .t, .t, .rmark] { lhs := [.t, .d2], rhs := [.d2, .t] } (by decide) rfl rfl
  have s35 : Step TMinus_SRS [.lmark, .d2, .t, .f, .t, .t, .rmark] [.lmark, .f, .t, .t, .f, .t, .t, .rmark] :=
    mkStep13 [] [.t, .f, .t, .t, .rmark] { lhs := [.lmark, .d2], rhs := [.lmark, .f, .t] } (by decide) rfl rfl
  have s36 : Step TMinus_SRS [.lmark, .f, .t, .t, .f, .t, .t, .rmark] [.lmark, .f, .t, .t, .f, .t, .d1, .rmark] :=
    mkStep13 [.lmark, .f, .t, .t, .f, .t] [] { lhs := [.t, .rmark], rhs := [.d1, .rmark] } (by decide) rfl rfl
  have s37 : Step TMinus_SRS [.lmark, .f, .t, .t, .f, .t, .d1, .rmark] [.lmark, .f, .t, .t, .f, .d2, .f, .rmark] :=
    mkStep13 [.lmark, .f, .t, .t, .f] [.rmark] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) rfl rfl
  have s38 : Step TMinus_SRS [.lmark, .f, .t, .t, .f, .d2, .f, .rmark] [.lmark, .f, .t, .t, .d1, .f, .f, .rmark] :=
    mkStep13 [.lmark, .f, .t, .t] [.f, .rmark] { lhs := [.f, .d2], rhs := [.d1, .f] } (by decide) rfl rfl
  have s39 : Step TMinus_SRS [.lmark, .f, .t, .t, .d1, .f, .f, .rmark] [.lmark, .f, .t, .d2, .f, .f, .f, .rmark] :=
    mkStep13 [.lmark, .f, .t] [.f, .f, .rmark] { lhs := [.t, .d1], rhs := [.d2, .f] } (by decide) rfl rfl
  have s40 : Step TMinus_SRS [.lmark, .f, .t, .d2, .f, .f, .f, .rmark] [.lmark, .f, .d2, .t, .f, .f, .f, .rmark] :=
    mkStep13 [.lmark, .f] [.f, .f, .f, .rmark] { lhs := [.t, .d2], rhs := [.d2, .t] } (by decide) rfl rfl
  have s41 : Step TMinus_SRS [.lmark, .f, .d2, .t, .f, .f, .f, .rmark] [.lmark, .d1, .f, .t, .f, .f, .f, .rmark] :=
    mkStep13 [.lmark] [.t, .f, .f, .f, .rmark] { lhs := [.f, .d2], rhs := [.d1, .f] } (by decide) rfl rfl
  have s42 : Step TMinus_SRS [.lmark, .d1, .f, .t, .f, .f, .f, .rmark] [.lmark, .f, .f, .f, .t, .f, .f, .f, .rmark] :=
    mkStep13 [] [.f, .t, .f, .f, .f, .rmark] { lhs := [.lmark, .d1], rhs := [.lmark, .f, .f] } (by decide) rfl rfl
  have s43 : Step TMinus_SRS [.lmark, .f, .f, .f, .t, .f, .f, .f, .rmark] [.lmark, .f, .f, .f, .t, .f, .f, .rmark] :=
    mkStep13 [.lmark, .f, .f, .f, .t, .f, .f] [] { lhs := [.f, .rmark], rhs := [.rmark] } (by decide) rfl rfl
  have s44 : Step TMinus_SRS [.lmark, .f, .f, .f, .t, .f, .f, .rmark] [.lmark, .f, .f, .f, .t, .f, .rmark] :=
    mkStep13 [.lmark, .f, .f, .f, .t, .f] [] { lhs := [.f, .rmark], rhs := [.rmark] } (by decide) rfl rfl
  have s45 : Step TMinus_SRS [.lmark, .f, .f, .f, .t, .f, .rmark] [.lmark, .f, .f, .f, .t, .rmark] :=
    mkStep13 [.lmark, .f, .f, .f, .t] [] { lhs := [.f, .rmark], rhs := [.rmark] } (by decide) rfl rfl
  exact ((((((((((((((((((((((((((((((((((((((((((((StepsPlus.single s1).tail s2).tail s3).tail s4).tail s5).tail s6).tail s7).tail s8).tail s9).tail s10).tail s11).tail s12).tail s13).tail s14).tail s15).tail s16).tail s17).tail s18).tail s19).tail s20).tail s21).tail s22).tail s23).tail s24).tail s25).tail s26).tail s27).tail s28).tail s29).tail s30).tail s31).tail s32).tail s33).tail s34).tail s35).tail s36).tail s37).tail s38).tail s39).tail s40).tail s41).tail s42).tail s43).tail s44).tail s45

/-- Mod-`M` semantic model action for `FiveNPlus1_SRS` (`Sym5`). -/
def fiveN1ModAct (M : Nat) (hM : 0 < M) : Sym5 → Fin M → Fin M
  | .lmark, _ => ⟨1 % M, Nat.mod_lt _ hM⟩
  | .rmark, _ => ⟨0, hM⟩
  | .f, q => ⟨(2 * q.val) % M, Nat.mod_lt _ hM⟩
  | .t, q => ⟨(2 * q.val + 1) % M, Nat.mod_lt _ hM⟩
  | .q0, q => ⟨(5 * q.val) % M, Nat.mod_lt _ hM⟩
  | .q1, q => ⟨(5 * q.val + 1) % M, Nat.mod_lt _ hM⟩
  | .q2, q => ⟨(5 * q.val + 2) % M, Nat.mod_lt _ hM⟩
  | .q3, q => ⟨(5 * q.val + 3) % M, Nat.mod_lt _ hM⟩
  | .q4, q => ⟨(5 * q.val + 4) % M, Nat.mod_lt _ hM⟩

private theorem mod_linear_pub (a b c M : Nat) : (a * (b % M) + c) % M = (a * b + c) % M := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

private theorem mod_mul_pub (a b M : Nat) : (a * (b % M)) % M = (a * b) % M := by
  simpa using mod_linear_pub a b 0 M

theorem fiveN1ModModel_sound (M : Nat) (hM : 0 < M) :
    checkSemanticModel (fiveN1ModAct M hM) (finList M) FiveNPlus1_SRS = true := by
  unfold checkSemanticModel
  rw [List.all_eq_true]
  intro r hr
  rw [List.all_eq_true]
  intro q _
  rw [decide_eq_true_eq]
  simp only [FiveNPlus1_SRS, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [evalState, List.foldl_cons, List.foldl_nil, fiveN1ModAct]
    try apply Fin.ext
    try simp only [mod_linear_pub, mod_mul_pub]
    try (congr 1; omega)

/-- Labelled dynamic rules of `TMinus_SRS` matching `resPred` mod `2*M`. -/
def X_minus (M : Nat) (hM : 0 < M) (resPred : Nat → Bool) : SRS (Sym × Fin M) :=
  (finList M).flatMap fun q =>
    (if resPred (2 * q.val) then
      [{ lhs := [(.f, q), (.rmark, ⟨(2 * q.val) % M, Nat.mod_lt _ hM⟩)],
         rhs := [(.rmark, q)] }]
     else []) ++
    (if resPred (2 * q.val + 1) then
      [{ lhs := [(.t, q), (.rmark, ⟨(2 * q.val + 1) % M, Nat.mod_lt _ hM⟩)],
         rhs := [(.d1, q), (.rmark, ⟨(3 * q.val + 1) % M, Nat.mod_lt _ hM⟩)] }]
     else [])

/-- Labelled dynamic rules of `FiveNPlus1_SRS` matching `resPred` mod `2*M`. -/
def X_5n1 (M : Nat) (hM : 0 < M) (resPred : Nat → Bool) : SRS (Sym5 × Fin M) :=
  (finList M).flatMap fun q =>
    (if resPred (2 * q.val) then
      [{ lhs := [(.f, q), (.rmark, ⟨(2 * q.val) % M, Nat.mod_lt _ hM⟩)],
         rhs := [(.rmark, q)] }]
     else []) ++
    (if resPred (2 * q.val + 1) then
      [{ lhs := [(.t, q), (.rmark, ⟨(2 * q.val + 1) % M, Nat.mod_lt _ hM⟩)],
         rhs := [(.q3, q), (.rmark, ⟨(5 * q.val + 3) % M, Nat.mod_lt _ hM⟩)] }]
     else [])

def tminus5Residues : List Nat := [5, 7, 10]
def tminus17Residues : List Nat := [17, 25, 34, 37, 41, 55, 61, 68, 82, 91, 136]
def fiveN1Residues : List Nat := [13, 26, 33, 52, 83, 104, 208]
def ctrlResidues : List Nat := tminus5Residues ++ tminus17Residues ++ fiveN1Residues

def TMinusNat (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * (n / 2) + 1

def FiveN1Nat (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 5 * (n / 2) + 3

/-! ### Control Avoidance Proofs -/

private theorem mem_X_minus_iff (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (r_lab : Rule (Sym × Fin M)) :
    r_lab ∈ X_minus M hM resPred ↔
      ∃ q : Fin M,
        (resPred (2 * q.val) = true ∧
          r_lab = { lhs := [(.f, q), (.rmark, ⟨(2 * q.val) % M, Nat.mod_lt _ hM⟩)],
                    rhs := [(.rmark, q)] }) ∨
        (resPred (2 * q.val + 1) = true ∧
          r_lab = { lhs := [(.t, q), (.rmark, ⟨(2 * q.val + 1) % M, Nat.mod_lt _ hM⟩)],
                    rhs := [(.d1, q), (.rmark, ⟨(3 * q.val + 1) % M, Nat.mod_lt _ hM⟩)] }) := by
  unfold X_minus
  simp only [List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨q, _, hq⟩
    refine ⟨q, ?_⟩
    rcases hq with h1 | h2
    · left; by_cases hp : resPred (2 * q.val) = true <;> simp [hp] at h1; exact ⟨hp, h1⟩
    · right; by_cases hp : resPred (2 * q.val + 1) = true <;> simp [hp] at h2; exact ⟨hp, h2⟩
  · rintro ⟨q, ⟨hp, rfl⟩ | ⟨hp, rfl⟩⟩
    · exact ⟨q, mem_finList M q, Or.inl (by simp [hp])⟩
    · exact ⟨q, mem_finList M q, Or.inr (by simp [hp])⟩

private theorem mem_X_5n1_iff (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (r_lab : Rule (Sym5 × Fin M)) :
    r_lab ∈ X_5n1 M hM resPred ↔
      ∃ q : Fin M,
        (resPred (2 * q.val) = true ∧
          r_lab = { lhs := [(.f, q), (.rmark, ⟨(2 * q.val) % M, Nat.mod_lt _ hM⟩)],
                    rhs := [(.rmark, q)] }) ∨
        (resPred (2 * q.val + 1) = true ∧
          r_lab = { lhs := [(.t, q), (.rmark, ⟨(2 * q.val + 1) % M, Nat.mod_lt _ hM⟩)],
                    rhs := [(.q3, q), (.rmark, ⟨(5 * q.val + 3) % M, Nat.mod_lt _ hM⟩)] }) := by
  unfold X_5n1
  simp only [List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨q, _, hq⟩
    refine ⟨q, ?_⟩
    rcases hq with h1 | h2
    · left; by_cases hp : resPred (2 * q.val) = true <;> simp [hp] at h1; exact ⟨hp, h1⟩
    · right; by_cases hp : resPred (2 * q.val + 1) = true <;> simp [hp] at h2; exact ⟨hp, h2⟩
  · rintro ⟨q, ⟨hp, rfl⟩ | ⟨hp, rfl⟩⟩
    · exact ⟨q, mem_finList M q, Or.inl (by simp [hp])⟩
    · exact ⟨q, mem_finList M q, Or.inr (by simp [hp])⟩

private theorem TMinus_step_canonical_val_and_lift (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    {s t : List Sym} (hc : Canonical s) (hstep : Step TMinus_SRS s t)
    (hav : resPred (Val s % (2 * M)) = false) :
    Canonical t ∧ (Val t = Val s ∨ Val t = TMinusNat (Val s)) ∧
    Step (labelledComplement (labelSRS (collatzModAct M hM) (finList M) TMinus_SRS) (X_minus M hM resPred))
      (labelStr (collatzModAct M hM) ⟨0, hM⟩ s) (labelStr (collatzModAct M hM) ⟨0, hM⟩ t) := by
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp hstep
  have hchk := collatzModModel_sound_TMinus M hM
  unfold checkSemanticModel at hchk
  simp only [List.all_eq_true, decide_eq_true_eq] at hchk
  have hmod : ∀ r0 ∈ TMinus_SRS, ∀ q0 : Fin M,
      evalState (collatzModAct M hM) r0.lhs q0 = evalState (collatzModAct M hM) r0.rhs q0 :=
    fun r0 hr0 q0 => hchk r0 hr0 q0 (mem_finList M q0)
  let qz : Fin M := ⟨0, hM⟩
  let q1 := evalState (collatzModAct M hM) p qz
  let r_lab : Rule (Sym × Fin M) :=
    { lhs := labelStr (collatzModAct M hM) q1 r.lhs
      rhs := labelStr (collatzModAct M hM) q1 r.rhs }
  have hr_mem : r_lab ∈ labelSRS (collatzModAct M hM) (finList M) TMinus_SRS := by
    simp only [labelSRS, List.mem_flatMap, List.mem_map]
    exact ⟨r, hr, q1, mem_finList M q1, rfl⟩
  have hstep_lab : Step [r_lab] (labelStr (collatzModAct M hM) qz s)
      (labelStr (collatzModAct M hM) qz t) := by
    rw [hs_eq, ht_eq, List.append_assoc, labelStr_append, labelStr_append,
      List.append_assoc, labelStr_append, labelStr_append, ← List.append_assoc, ← List.append_assoc]
    change Step [r_lab]
      (labelStr (collatzModAct M hM) qz p ++ labelStr (collatzModAct M hM) q1 r.lhs ++
        labelStr (collatzModAct M hM) (evalState (collatzModAct M hM) r.lhs q1) q)
      (labelStr (collatzModAct M hM) qz p ++ labelStr (collatzModAct M hM) q1 r.rhs ++
        labelStr (collatzModAct M hM) (evalState (collatzModAct M hM) r.rhs q1) q)
    rw [hmod r hr q1]
    exact Step.mk (labelStr (collatzModAct M hM) qz p)
      (labelStr (collatzModAct M hM) (evalState (collatzModAct M hM) r.rhs q1) q) r_lab (by simp)
  simp only [TMinus_SRS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | hrX
  · -- Rule `[.f, .rmark] -> [.rmark]`
    rcases hc with ⟨mid, hmid, hs_can⟩
    have h_eq : Sym.lmark :: mid ++ [Sym.rmark] = p ++ [.f, .rmark] ++ q := hs_can.symm.trans hs_eq
    have hq_nil : q = [] := by
      cases hq : q with
      | nil => rfl
      | cons a q' =>
        exfalso; subst hq
        have heq_rev := congrArg List.reverse h_eq
        cases hrev : (a :: q').reverse with
        | nil => simp at hrev
        | cons c cr =>
          have hmem : Sym.rmark ∈ (Sym.lmark :: mid ++ [Sym.rmark]).reverse.tail := by
            rw [heq_rev, List.reverse_append, List.reverse_append, hrev]
            simp
          simp only [List.append_assoc, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.singleton_append, List.tail_cons, List.mem_append,
            List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h
          · exact (hmid .rmark h).2 rfl
          · cases h
    subst hq_nil
    have hlp : .lmark ∈ p := by
      cases p with
      | nil => simp at h_eq
      | cons x _ => simp only [List.cons_append] at h_eq; injection h_eq with hx _; rw [← hx]; simp
    have hrmp : .rmark ∉ p := by
      intro hmem
      have h1 : (Sym.lmark :: mid) ++ [Sym.rmark] = (p ++ [.f]) ++ [.rmark] := by
        simpa [List.append_assoc] using h_eq
      have hrev := congrArg List.reverse h1
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at hrev
      injection hrev with _ htl
      have h2 := congrArg List.reverse htl
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.reverse_reverse, List.singleton_append] at h2
      have hrm_notin : Sym.rmark ∉ Sym.lmark :: mid := by
        intro hm; simp only [List.mem_cons] at hm
        rcases hm with hc | hm
        · cases hc
        · exact (hmid .rmark hm).2 rfl
      apply hrm_notin; rw [h2]; exact List.mem_append_left _ hmem
    have hcan_t : Canonical t := by
      cases p with
      | nil => simp at h_eq
      | cons x p' =>
        simp only [List.cons_append] at h_eq
        injection h_eq with hx htail
        subst hx
        have h1 : (mid ++ [Sym.rmark]) = (p' ++ [.f]) ++ [Sym.rmark] := by
          simpa [List.append_assoc] using htail
        have hrev := congrArg List.reverse h1
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append] at hrev
        injection hrev with _ htl
        have hmid_eq : mid = p' ++ [.f] := by
          have := congrArg List.reverse htl
          simpa using this
        refine ⟨p', fun z hz => hmid z (by rw [hmid_eq]; simp [hz]), ?_⟩
        rw [ht_eq]; simp [List.append_assoc]
    have hval_s : Val s = 2 * evalFrom p 1 := by
      rw [hs_eq]; simp [Val, evalFrom_append, evalFrom, evalSym]
    have hval_t : Val t = evalFrom p 1 := by
      rw [ht_eq]; simp [Val, evalFrom_append, evalFrom, evalSym]
    have hval_tm : Val t = TMinusNat (Val s) := by
      rw [hval_s, hval_t]; unfold TMinusNat; simp
    have hq1_val : q1 = ⟨evalFrom p 1 % M, Nat.mod_lt _ hM⟩ :=
      evalState_collatzModAct_pub M hM p qz hlp hrmp
    have hr_notX : r_lab ∉ X_minus M hM resPred := by
      intro hX
      obtain ⟨q', ⟨hp', hreq⟩ | ⟨hp', hreq⟩⟩ := (mem_X_minus_iff M hM resPred r_lab).mp hX
      · have hq' : q' = q1 := by
          simp only [r_lab, labelStr, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
          exact hreq.1.1.2.symm
        subst hq'
        have hmod2 : 2 * q1.val = Val s % (2 * M) := by
          rw [hq1_val, hval_s]; exact two_mul_mod_eq hM _
        rw [hmod2, hav] at hp'; cases hp'
      · simp only [r_lab, labelStr, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
        cases hreq.1.1.1
    exact ⟨hcan_t, Or.inr hval_tm, hstep_lab.mono (fun _ hx => by
      simp at hx; subst hx; exact List.mem_filter.mpr ⟨hr_mem, by simp [hr_notX]⟩)⟩
  · -- Rule `[.t, .rmark] -> [.d1, .rmark]`
    rcases hc with ⟨mid, hmid, hs_can⟩
    have h_eq : Sym.lmark :: mid ++ [Sym.rmark] = p ++ [.t, .rmark] ++ q := hs_can.symm.trans hs_eq
    have hq_nil : q = [] := by
      cases hq : q with
      | nil => rfl
      | cons a q' =>
        exfalso; subst hq
        have heq_rev := congrArg List.reverse h_eq
        cases hrev : (a :: q').reverse with
        | nil => simp at hrev
        | cons c cr =>
          have hmem : Sym.rmark ∈ (Sym.lmark :: mid ++ [Sym.rmark]).reverse.tail := by
            rw [heq_rev, List.reverse_append, List.reverse_append, hrev]
            simp
          simp only [List.append_assoc, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.singleton_append, List.tail_cons, List.mem_append,
            List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h
          · exact (hmid .rmark h).2 rfl
          · cases h
    subst hq_nil
    have hlp : .lmark ∈ p := by
      cases p with
      | nil => simp at h_eq
      | cons x _ => simp only [List.cons_append] at h_eq; injection h_eq with hx _; rw [← hx]; simp
    have hrmp : .rmark ∉ p := by
      intro hmem
      have h1 : (Sym.lmark :: mid) ++ [Sym.rmark] = (p ++ [.t]) ++ [.rmark] := by
        simpa [List.append_assoc] using h_eq
      have hrev := congrArg List.reverse h1
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at hrev
      injection hrev with _ htl
      have h2 := congrArg List.reverse htl
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.reverse_reverse, List.singleton_append] at h2
      have hrm_notin : Sym.rmark ∉ Sym.lmark :: mid := by
        intro hm; simp only [List.mem_cons] at hm
        rcases hm with hc | hm
        · cases hc
        · exact (hmid .rmark hm).2 rfl
      apply hrm_notin; rw [h2]; exact List.mem_append_left _ hmem
    have hcan_t : Canonical t := by
      cases p with
      | nil => simp at h_eq
      | cons x p' =>
        simp only [List.cons_append] at h_eq
        injection h_eq with hx htail
        subst hx
        have h1 : (mid ++ [Sym.rmark]) = (p' ++ [.t]) ++ [Sym.rmark] := by
          simpa [List.append_assoc] using htail
        have hrev := congrArg List.reverse h1
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append] at hrev
        injection hrev with _ htl
        have hmid_eq : mid = p' ++ [.t] := by
          have := congrArg List.reverse htl
          simpa using this
        refine ⟨p' ++ [.d1], fun z hz => ?_, ?_⟩
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with hp | rfl
          · exact hmid z (by rw [hmid_eq]; simp [hp])
          · exact ⟨by decide, by decide⟩
        · rw [ht_eq]; simp [List.append_assoc]
    have hval_s : Val s = 2 * evalFrom p 1 + 1 := by
      rw [hs_eq]; simp [Val, evalFrom_append, evalFrom, evalSym]
    have hval_t : Val t = 3 * evalFrom p 1 + 1 := by
      rw [ht_eq]; simp [Val, evalFrom_append, evalFrom, evalSym]
    have hval_tm : Val t = TMinusNat (Val s) := by
      rw [hval_s, hval_t]; unfold TMinusNat
      have hodd : (2 * evalFrom p 1 + 1) % 2 ≠ 0 := by omega
      simp [hodd]; omega
    have hq1_val : q1 = ⟨evalFrom p 1 % M, Nat.mod_lt _ hM⟩ :=
      evalState_collatzModAct_pub M hM p qz hlp hrmp
    have hr_notX : r_lab ∉ X_minus M hM resPred := by
      intro hX
      obtain ⟨q', ⟨hp', hreq⟩ | ⟨hp', hreq⟩⟩ := (mem_X_minus_iff M hM resPred r_lab).mp hX
      · simp only [r_lab, labelStr, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
        cases hreq.1.1.1
      · have hq' : q' = q1 := by
          simp only [r_lab, labelStr, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
          exact hreq.1.1.2.symm
        subst hq'
        have hmod2 : 2 * q1.val + 1 = Val s % (2 * M) := by
          rw [hq1_val, hval_s]; exact two_mul_mod_add_one_eq hM _
        rw [hmod2, hav] at hp'; cases hp'
    exact ⟨hcan_t, Or.inr hval_tm, hstep_lab.mono (fun _ hx => by
      simp at hx; subst hx; exact List.mem_filter.mpr ⟨hr_mem, by simp [hr_notX]⟩)⟩
  · -- `X_rules`: preserves `Canonical`, preserves `Val`, and never in `X_minus`!
    have hstX : Step X_rules s t := hs_eq ▸ ht_eq ▸ Step.mk p q r hrX
    have hstT : Step T_rules s t := Step.mono (fun _ h => List.mem_append_right DT_rules h) hstX
    have hcan_t : Canonical t := canonical_step_T hc hstT
    have hval_t : Val t = Val s := val_step_X hstX
    have hr_notX : r_lab ∉ X_minus M hM resPred := by
      intro hX
      obtain ⟨q', ⟨_, hreq⟩ | ⟨_, hreq⟩⟩ := (mem_X_minus_iff M hM resPred r_lab).mp hX
      all_goals
        simp only [X_rules, A_rules, B_rules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrX
        rcases hrX with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)
        all_goals simp [r_lab, labelStr] at hreq
    exact ⟨hcan_t, Or.inl hval_t, hstep_lab.mono (fun _ hx => by
      simp at hx; subst hx; exact List.mem_filter.mpr ⟨hr_mem, by simp [hr_notX]⟩)⟩

private theorem stepsPlus_TMinus_lift_of_closed (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (Inv : Nat → Prop)
    (hInv_step : ∀ v, Inv v → Inv (TMinusNat v))
    (hInv_av : ∀ v, Inv v → resPred (v % (2 * M)) = false)
    {s t : List Sym} (hc : Canonical s) (hinv : Inv (Val s))
    (hplus : StepsPlus TMinus_SRS s t) :
    StepsPlus (labelledComplement (labelSRS (collatzModAct M hM) (finList M) TMinus_SRS) (X_minus M hM resPred))
      (labelStr (collatzModAct M hM) ⟨0, hM⟩ s) (labelStr (collatzModAct M hM) ⟨0, hM⟩ t) := by
  have hrec : ∀ {u}, StepsPlus TMinus_SRS s u →
      Canonical u ∧ Inv (Val u) ∧
      StepsPlus (labelledComplement (labelSRS (collatzModAct M hM) (finList M) TMinus_SRS) (X_minus M hM resPred))
        (labelStr (collatzModAct M hM) ⟨0, hM⟩ s) (labelStr (collatzModAct M hM) ⟨0, hM⟩ u) := by
    intro u hu
    induction hu with
    | single hst =>
      obtain ⟨hc', hv', hlab⟩ := TMinus_step_canonical_val_and_lift M hM resPred hc hst (hInv_av _ hinv)
      refine ⟨hc', ?_, StepsPlus.single hlab⟩
      rcases hv' with heq | heq
      · rw [heq]; exact hinv
      · rw [heq]; exact hInv_step _ hinv
    | tail _ hst ih =>
      obtain ⟨hcm, hinvm, hplus_m⟩ := ih
      obtain ⟨hc', hv', hlab⟩ := TMinus_step_canonical_val_and_lift M hM resPred hcm hst (hInv_av _ hinvm)
      refine ⟨hc', ?_, StepsPlus.tail hplus_m hlab⟩
      rcases hv' with heq | heq
      · rw [heq]; exact hinvm
      · rw [heq]; exact hInv_step _ hinvm
  exact (hrec hplus).2.2

theorem not_sn_TMinus_lab_diff_5 (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (hav : ∀ n ∈ tminus5Residues, resPred (n % (2 * M)) = false) :
    ¬ SN (labelledComplement (labelSRS (collatzModAct M hM) (finList M) TMinus_SRS)
      (X_minus M hM resPred)) := by
  apply not_sn_of_cycle (s := labelStr (collatzModAct M hM) ⟨0, hM⟩ [.lmark, .f, .t, .rmark])
  have hc5 : Canonical [.lmark, .f, .t, .rmark] :=
    ⟨[.f, .t], fun x hx => by simp at hx; rcases hx with rfl | rfl <;> exact ⟨by decide, by decide⟩, rfl⟩
  have hv5 : Val [.lmark, .f, .t, .rmark] = 5 := by decide
  refine stepsPlus_TMinus_lift_of_closed M hM resPred (fun v => v ∈ tminus5Residues)
    (fun v hv => by
      simp only [tminus5Residues, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
      rcases hv with rfl | rfl | rfl <;> decide)
    hav hc5 (by rw [hv5]; decide) tminus_cycle_5

theorem not_sn_TMinus_lab_diff_17 (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (hav : ∀ n ∈ tminus17Residues, resPred (n % (2 * M)) = false) :
    ¬ SN (labelledComplement (labelSRS (collatzModAct M hM) (finList M) TMinus_SRS)
      (X_minus M hM resPred)) := by
  apply not_sn_of_cycle (s := labelStr (collatzModAct M hM) ⟨0, hM⟩ (toCanonical 17))
  refine stepsPlus_TMinus_lift_of_closed M hM resPred (fun v => v ∈ tminus17Residues)
    (fun v hv => by
      simp only [tminus17Residues, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    hav (canonical_toCanonical 17) (by rw [val_toCanonical (by decide)]; decide) tminus_cycle_17

/-- Generic control avoidance theorem for `TMinus_SRS` under `C_ctrl(M)` avoidance. -/
theorem not_sn_TMinus_lab_diff (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (hav : ∀ n ∈ ctrlResidues, resPred (n % (2 * M)) = false) :
    ¬ SN (labelledComplement (labelSRS (collatzModAct M hM) (finList M) TMinus_SRS)
      (X_minus M hM resPred)) :=
  not_sn_TMinus_lab_diff_5 M hM resPred
    (fun n hn => hav n (by simp [ctrlResidues, List.mem_append, hn]))

/-! ### `FiveNPlus1_SRS` Control Avoidance (`13`-cycle) -/

private def Canonical5 (s : List Sym5) : Prop :=
  ∃ mid : List Sym5, (∀ x ∈ mid, x ≠ .lmark ∧ x ≠ .rmark) ∧ s = .lmark :: mid ++ [.rmark]

private theorem evalFrom5_append (p q : List Sym5) (x : Nat) :
    evalFrom5 (p ++ q) x = evalFrom5 q (evalFrom5 p x) := by
  simp [evalFrom5, List.foldl_append]

private theorem evalState_fiveN1ModAct (M : Nat) (hM : 0 < M)
    (p : List Sym5) (q : Fin M) (hl : .lmark ∈ p) (hrm : .rmark ∉ p) :
    evalState (fiveN1ModAct M hM) p q = ⟨evalFrom5 p 1 % M, Nat.mod_lt _ hM⟩ := by
  induction p generalizing q with
  | nil => cases hl
  | cons σ rest ih =>
    have hrm_rest : .rmark ∉ rest := fun h => hrm (List.mem_cons_of_mem σ h)
    simp only [List.mem_cons] at hl
    by_cases hmem : .lmark ∈ rest
    · have hih := ih (fiveN1ModAct M hM σ q) hmem hrm_rest
      have h_eq : evalFrom5 (σ :: rest) 1 % M = evalFrom5 rest 1 % M := by
        clear hih
        have hstep_l : ∀ (u : List Sym5) (a b : Nat), .lmark ∈ u → evalFrom5 u a = evalFrom5 u b := by
          intro u a b hu
          induction u generalizing a b with
          | nil => cases hu
          | cons x xs ihu =>
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hxs
            · rfl
            · exact ihu (evalSym5 x a) (evalSym5 x b) hxs
        change evalFrom5 rest (evalSym5 σ 1) % M = evalFrom5 rest 1 % M
        rw [hstep_l rest (evalSym5 σ 1) 1 hmem]
      simpa [evalState, List.foldl_cons, h_eq] using hih
    · have hσ : σ = .lmark := (hl.resolve_right hmem).symm
      subst hσ
      clear ih
      have hrest : ∀ (u : List Sym5) (x : Nat), .rmark ∉ u →
          evalState (fiveN1ModAct M hM) u ⟨x % M, Nat.mod_lt _ hM⟩ =
            ⟨evalFrom5 u x % M, Nat.mod_lt _ hM⟩ := by
        intro u
        induction u with
        | nil => intro x _; rfl
        | cons a as iha =>
          intro x hu_rm
          have has_rm : .rmark ∉ as := fun h => hu_rm (List.mem_cons_of_mem a h)
          simp only [evalState, List.foldl_cons]
          have hact : fiveN1ModAct M hM a ⟨x % M, Nat.mod_lt _ hM⟩ =
              ⟨evalSym5 a x % M, Nat.mod_lt _ hM⟩ := by
            cases a with
            | f => simpa [fiveN1ModAct, evalSym5] using mod_mul_pub 2 x M
            | t => simp [fiveN1ModAct, evalSym5, mod_linear_pub 2 x 1 M]
            | q0 => simpa [fiveN1ModAct, evalSym5] using mod_mul_pub 5 x M
            | q1 => simp [fiveN1ModAct, evalSym5, mod_linear_pub 5 x 1 M]
            | q2 => simp [fiveN1ModAct, evalSym5, mod_linear_pub 5 x 2 M]
            | q3 => simp [fiveN1ModAct, evalSym5, mod_linear_pub 5 x 3 M]
            | q4 => simp [fiveN1ModAct, evalSym5, mod_linear_pub 5 x 4 M]
            | lmark => simp [fiveN1ModAct, evalSym5]
            | rmark => exact False.elim (hu_rm (by simp))
          rw [hact]
          exact iha (evalSym5 a x) has_rm
      simpa [evalState, List.foldl_cons, fiveN1ModAct, evalFrom5, evalSym5] using
        hrest rest 1 hrm_rest

private theorem FiveNPlus1_step_canonical_val_and_lift (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    {s t : List Sym5} (hc : Canonical5 s) (hstep : Step FiveNPlus1_SRS s t)
    (hav : resPred (Val5 s % (2 * M)) = false) :
    Canonical5 t ∧ (Val5 t = Val5 s ∨ Val5 t = FiveN1Nat (Val5 s)) ∧
    Step (labelledComplement (labelSRS (fiveN1ModAct M hM) (finList M) FiveNPlus1_SRS) (X_5n1 M hM resPred))
      (labelStr (fiveN1ModAct M hM) ⟨0, hM⟩ s) (labelStr (fiveN1ModAct M hM) ⟨0, hM⟩ t) := by
  obtain ⟨p, q, r, hr, hs_eq, ht_eq⟩ := step_iff.mp hstep
  have hchk := fiveN1ModModel_sound M hM
  unfold checkSemanticModel at hchk
  simp only [List.all_eq_true, decide_eq_true_eq] at hchk
  have hmod : ∀ r0 ∈ FiveNPlus1_SRS, ∀ q0 : Fin M,
      evalState (fiveN1ModAct M hM) r0.lhs q0 = evalState (fiveN1ModAct M hM) r0.rhs q0 :=
    fun r0 hr0 q0 => hchk r0 hr0 q0 (mem_finList M q0)
  let qz : Fin M := ⟨0, hM⟩
  let q1 := evalState (fiveN1ModAct M hM) p qz
  let r_lab : Rule (Sym5 × Fin M) :=
    { lhs := labelStr (fiveN1ModAct M hM) q1 r.lhs
      rhs := labelStr (fiveN1ModAct M hM) q1 r.rhs }
  have hr_mem : r_lab ∈ labelSRS (fiveN1ModAct M hM) (finList M) FiveNPlus1_SRS := by
    simp only [labelSRS, List.mem_flatMap, List.mem_map]
    exact ⟨r, hr, q1, mem_finList M q1, rfl⟩
  have hstep_lab : Step [r_lab] (labelStr (fiveN1ModAct M hM) qz s)
      (labelStr (fiveN1ModAct M hM) qz t) := by
    rw [hs_eq, ht_eq, List.append_assoc, labelStr_append, labelStr_append,
      List.append_assoc, labelStr_append, labelStr_append, ← List.append_assoc, ← List.append_assoc]
    change Step [r_lab]
      (labelStr (fiveN1ModAct M hM) qz p ++ labelStr (fiveN1ModAct M hM) q1 r.lhs ++
        labelStr (fiveN1ModAct M hM) (evalState (fiveN1ModAct M hM) r.lhs q1) q)
      (labelStr (fiveN1ModAct M hM) qz p ++ labelStr (fiveN1ModAct M hM) q1 r.rhs ++
        labelStr (fiveN1ModAct M hM) (evalState (fiveN1ModAct M hM) r.rhs q1) q)
    rw [hmod r hr q1]
    exact Step.mk (labelStr (fiveN1ModAct M hM) qz p)
      (labelStr (fiveN1ModAct M hM) (evalState (fiveN1ModAct M hM) r.rhs q1) q) r_lab (by simp)
  simp only [FiveNPlus1_SRS, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hc with ⟨mid, hmid, hs_can⟩
  have h_eq : Sym5.lmark :: mid ++ [Sym5.rmark] = p ++ r.lhs ++ q := hs_can.symm.trans hs_eq
  have hrm_notin : Sym5.rmark ∉ Sym5.lmark :: mid := by
    intro hm; simp only [List.mem_cons] at hm
    rcases hm with h | h
    · cases h
    · exact (hmid .rmark h).2 rfl
  rcases hr with rfl | rfl | hr_aux
  · -- `[.f, .rmark] -> [.rmark]`
    have hq_nil : q = [] := by
      cases hq : q with
      | nil => rfl
      | cons a q' =>
        exfalso; subst hq
        cases hrev : (a :: q').reverse with
        | nil => simp at hrev
        | cons c cr =>
          have hmem : Sym5.rmark ∈ (Sym5.lmark :: mid ++ [Sym5.rmark]).reverse.tail := by
            rw [congrArg List.reverse h_eq, List.reverse_append, List.reverse_append, hrev]; simp
          simp only [List.append_assoc, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.singleton_append, List.tail_cons, List.mem_append,
            List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h
          · exact (hmid .rmark h).2 rfl
          · cases h
    subst hq_nil
    have hlp : .lmark ∈ p := by
      cases p with | nil => simp at h_eq | cons x _ => simp at h_eq; rw [← h_eq.1]; simp
    have hrmp : .rmark ∉ p := by
      intro hmem
      have h1 : (Sym5.lmark :: mid) ++ [Sym5.rmark] = (p ++ [.f]) ++ [.rmark] := by
        simpa [List.append_assoc] using h_eq
      have hrev := congrArg List.reverse h1
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at hrev
      injection hrev with _ htl
      have h2 := congrArg List.reverse htl
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.reverse_reverse, List.singleton_append] at h2
      apply hrm_notin; rw [h2]; exact List.mem_append_left _ hmem
    have hcan_t : Canonical5 t := by
      cases p with
      | nil => simp at h_eq
      | cons x p' =>
        simp only [List.cons_append] at h_eq
        injection h_eq with hx htail; subst hx
        have h1 : (mid ++ [Sym5.rmark]) = (p' ++ [.f]) ++ [Sym5.rmark] := by
          simpa [List.append_assoc] using htail
        have hrev := congrArg List.reverse h1
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append] at hrev
        injection hrev with _ htl
        have hmid_eq : mid = p' ++ [.f] := by simpa using congrArg List.reverse htl
        refine ⟨p', fun z hz => hmid z (by rw [hmid_eq]; simp [hz]), ?_⟩
        rw [ht_eq]; simp [List.append_assoc]
    have hval_s : Val5 s = 2 * evalFrom5 p 1 := by
      rw [hs_eq]; simp [Val5, evalFrom5_append, evalFrom5, evalSym5]
    have hval_t : Val5 t = evalFrom5 p 1 := by
      rw [ht_eq]; simp [Val5, evalFrom5_append, evalFrom5, evalSym5]
    have hval_5 : Val5 t = FiveN1Nat (Val5 s) := by
      rw [hval_s, hval_t]; unfold FiveN1Nat; simp
    have hq1_val : q1 = ⟨evalFrom5 p 1 % M, Nat.mod_lt _ hM⟩ :=
      evalState_fiveN1ModAct M hM p qz hlp hrmp
    have hr_notX : r_lab ∉ X_5n1 M hM resPred := by
      intro hX
      obtain ⟨q', ⟨hp', hreq⟩ | ⟨hp', hreq⟩⟩ := (mem_X_5n1_iff M hM resPred r_lab).mp hX
      · have hq' : q' = q1 := by
          simp only [r_lab, labelStr, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
          exact hreq.1.1.2.symm
        subst hq'
        have hmod2 : 2 * q1.val = Val5 s % (2 * M) := by
          rw [hq1_val, hval_s]; exact two_mul_mod_eq hM _
        rw [hmod2, hav] at hp'; cases hp'
      · simp only [r_lab, labelStr, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
        cases hreq.1.1.1
    exact ⟨hcan_t, Or.inr hval_5, hstep_lab.mono (fun _ hx => by
      simp at hx; subst hx; exact List.mem_filter.mpr ⟨hr_mem, by simp [hr_notX]⟩)⟩
  · -- `[.t, .rmark] -> [.q3, .rmark]`
    have hq_nil : q = [] := by
      cases hq : q with
      | nil => rfl
      | cons a q' =>
        exfalso; subst hq
        cases hrev : (a :: q').reverse with
        | nil => simp at hrev
        | cons c cr =>
          have hmem : Sym5.rmark ∈ (Sym5.lmark :: mid ++ [Sym5.rmark]).reverse.tail := by
            rw [congrArg List.reverse h_eq, List.reverse_append, List.reverse_append, hrev]; simp
          simp only [List.append_assoc, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.singleton_append, List.tail_cons, List.mem_append,
            List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h
          · exact (hmid .rmark h).2 rfl
          · cases h
    subst hq_nil
    have hlp : .lmark ∈ p := by
      cases p with | nil => simp at h_eq | cons x _ => simp at h_eq; rw [← h_eq.1]; simp
    have hrmp : .rmark ∉ p := by
      intro hmem
      have h1 : (Sym5.lmark :: mid) ++ [Sym5.rmark] = (p ++ [.t]) ++ [.rmark] := by
        simpa [List.append_assoc] using h_eq
      have hrev := congrArg List.reverse h1
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at hrev
      injection hrev with _ htl
      have h2 := congrArg List.reverse htl
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.reverse_reverse, List.singleton_append] at h2
      apply hrm_notin; rw [h2]; exact List.mem_append_left _ hmem
    have hcan_t : Canonical5 t := by
      cases p with
      | nil => simp at h_eq
      | cons x p' =>
        simp only [List.cons_append] at h_eq
        injection h_eq with hx htail; subst hx
        have h1 : (mid ++ [Sym5.rmark]) = (p' ++ [.t]) ++ [Sym5.rmark] := by
          simpa [List.append_assoc] using htail
        have hrev := congrArg List.reverse h1
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append] at hrev
        injection hrev with _ htl
        have hmid_eq : mid = p' ++ [.t] := by simpa using congrArg List.reverse htl
        refine ⟨p' ++ [.q3], fun z hz => ?_, ?_⟩
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with hp | rfl
          · exact hmid z (by rw [hmid_eq]; simp [hp])
          · exact ⟨by decide, by decide⟩
        · rw [ht_eq]; simp [List.append_assoc]
    have hval_s : Val5 s = 2 * evalFrom5 p 1 + 1 := by
      rw [hs_eq]; simp [Val5, evalFrom5_append, evalFrom5, evalSym5]
    have hval_t : Val5 t = 5 * evalFrom5 p 1 + 3 := by
      rw [ht_eq]; simp [Val5, evalFrom5_append, evalFrom5, evalSym5]
    have hval_5 : Val5 t = FiveN1Nat (Val5 s) := by
      rw [hval_s, hval_t]; unfold FiveN1Nat
      have hodd : (2 * evalFrom5 p 1 + 1) % 2 ≠ 0 := by omega
      simp [hodd]; omega
    have hq1_val : q1 = ⟨evalFrom5 p 1 % M, Nat.mod_lt _ hM⟩ :=
      evalState_fiveN1ModAct M hM p qz hlp hrmp
    have hr_notX : r_lab ∉ X_5n1 M hM resPred := by
      intro hX
      obtain ⟨q', ⟨hp', hreq⟩ | ⟨hp', hreq⟩⟩ := (mem_X_5n1_iff M hM resPred r_lab).mp hX
      · simp only [r_lab, labelStr, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
        cases hreq.1.1.1
      · have hq' : q' = q1 := by
          simp only [r_lab, labelStr, Rule.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hreq
          exact hreq.1.1.2.symm
        subst hq'
        have hmod2 : 2 * q1.val + 1 = Val5 s % (2 * M) := by
          rw [hq1_val, hval_s]; exact two_mul_mod_add_one_eq hM _
        rw [hmod2, hav] at hp'; cases hp'
    exact ⟨hcan_t, Or.inr hval_5, hstep_lab.mono (fun _ hx => by
      simp at hx; subst hx; exact List.mem_filter.mpr ⟨hr_mem, by simp [hr_notX]⟩)⟩
  · -- Remaining 15 auxiliary rules preserve `Canonical5`, preserve `Val5`, and are never in `X_5n1`
    have hval_eq : ∀ x, evalFrom5 r.rhs x = evalFrom5 r.lhs x := by
      intro x
      rcases hr_aux with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [evalFrom5, evalSym5] <;> omega
    have hval_t : Val5 t = Val5 s := by
      rw [hs_eq, ht_eq]
      simp only [Val5, evalFrom5_append]
      rw [hval_eq]
    have hr_notX : r_lab ∉ X_5n1 M hM resPred := by
      intro hX
      obtain ⟨q', ⟨_, hreq⟩ | ⟨_, hreq⟩⟩ := (mem_X_5n1_iff M hM resPred r_lab).mp hX
      all_goals
        rcases hr_aux with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals simp [r_lab, labelStr] at hreq
    have hcan_t : Canonical5 t := by
      have hex_snoc : ∀ {l : List Sym5}, l ≠ [] → ∃ l' c, l = l' ++ [c] := by
        intro l hl
        cases hrev : l.reverse with
        | nil => exact False.elim (hl (by simpa using congrArg List.reverse hrev))
        | cons c cr => exact ⟨cr.reverse, c, by simpa using congrArg List.reverse hrev⟩
      have h_app_inj : ∀ {xs ys : List Sym5} {a b : Sym5}, xs ++ [a] = ys ++ [b] → xs = ys ∧ a = b := by
        intro xs ys a b heq
        have hrev := congrArg List.reverse heq
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append] at hrev
        injection hrev with hab hxy
        exact ⟨List.reverse_inj.mp hxy, hab⟩
      have h_two_any : ∀ {a b c d : Sym5},
          a ≠ .lmark → b ≠ .rmark → (c ≠ .lmark ∧ c ≠ .rmark) → (d ≠ .lmark ∧ d ≠ .rmark) →
          Sym5.lmark :: mid ++ [Sym5.rmark] = p ++ [a, b] ++ q →
          t = p ++ [c, d] ++ q →
          Canonical5 t := by
        intro a b c d ha hb hc hd hpq ht_eq'
        cases p with
        | nil =>
          simp only [List.nil_append, List.cons_append] at hpq
          injection hpq with h1 _
          exact False.elim (ha h1.symm)
        | cons x p' =>
          simp only [List.cons_append] at hpq
          injection hpq with hx htail; subst hx
          have hq_ne : q ≠ [] := by
            intro hq0; subst hq0
            have h1 : mid ++ [Sym5.rmark] = (p' ++ [a]) ++ [b] := by
              simpa [List.append_assoc] using htail
            exact hb (h_app_inj h1).2.symm
          obtain ⟨q', e, hq⟩ := hex_snoc hq_ne; subst hq
          have h1 : mid ++ [Sym5.rmark] = (p' ++ [a, b] ++ q') ++ [e] := by
            simpa [List.append_assoc] using htail
          obtain ⟨hmid_eq, he_eq⟩ := h_app_inj h1; subst he_eq
          refine ⟨p' ++ [c, d] ++ q', fun z hz => ?_, by rw [ht_eq']; simp [List.append_assoc]⟩
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with (hp | (rfl | rfl)) | hq'
          · exact hmid z (by rw [hmid_eq]; simp [hp])
          · exact hc
          · exact hd
          · exact hmid z (by rw [hmid_eq]; simp [hq'])
      have h_lmark_any : ∀ {qk : Sym5} {rest : List Sym5},
          qk ≠ .rmark →
          (∀ z ∈ rest, z ≠ .lmark ∧ z ≠ .rmark) →
          Sym5.lmark :: mid ++ [Sym5.rmark] = p ++ [.lmark, qk] ++ q →
          t = p ++ (.lmark :: rest) ++ q →
          Canonical5 t := by
        intro qk rest hqk hrest hpq ht_eq'
        have hp0 : p = [] := by
          cases p with
          | nil => rfl
          | cons x p' =>
            exfalso
            simp only [List.cons_append] at hpq
            injection hpq with _ htail
            have hmem : Sym5.lmark ∈ mid ++ [Sym5.rmark] := by rw [htail]; simp
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with hm | hrm
            · exact (hmid .lmark hm).1 rfl
            · cases hrm
        subst hp0
        simp only [List.nil_append, List.cons_append] at hpq
        injection hpq with _ htail
        have hq_ne : q ≠ [] := by
          intro hq0; subst hq0
          have h1 : mid ++ [Sym5.rmark] = [qk] := by simpa using htail
          have hmem : Sym5.rmark ∈ [qk] := by rw [← h1]; simp
          simp at hmem
          exact hqk hmem.symm
        obtain ⟨q', e, hq⟩ := hex_snoc hq_ne; subst hq
        have h1 : mid ++ [Sym5.rmark] = (qk :: q') ++ [e] := by
          simpa [List.append_assoc] using htail
        obtain ⟨hmid_eq, he_eq⟩ := h_app_inj h1; subst he_eq
        refine ⟨rest ++ q', fun z hz => ?_, by rw [ht_eq']; simp [List.append_assoc]⟩
        simp only [List.mem_append] at hz
        rcases hz with hr' | hq'
        · exact hrest z hr'
        · exact hmid z (by rw [hmid_eq]; simp [hq'])
      rcases hr_aux with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact h_two_any (by decide) (by decide) (by decide) (by decide) h_eq ht_eq
        | exact h_lmark_any (by decide) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact ⟨by decide, by decide⟩) h_eq ht_eq
        | exact h_lmark_any (by decide) (fun z hz => by simp at hz; rcases hz with rfl | (rfl | rfl) <;> exact ⟨by decide, by decide⟩) h_eq ht_eq
        | exact h_lmark_any (by decide) (fun z hz => by simp at hz; subst hz; exact ⟨by decide, by decide⟩) h_eq ht_eq
        | exact h_lmark_any (by decide) (fun z hz => by simp at hz) h_eq ht_eq
    exact ⟨hcan_t, Or.inl hval_t, hstep_lab.mono (fun _ hx => by
      simp at hx; subst hx; exact List.mem_filter.mpr ⟨hr_mem, by simp [hr_notX]⟩)⟩

theorem not_sn_FiveNPlus1_lab_diff_13 (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (hav : ∀ n ∈ fiveN1Residues, resPred (n % (2 * M)) = false) :
    ¬ SN (labelledComplement (labelSRS (fiveN1ModAct M hM) (finList M) FiveNPlus1_SRS)
      (X_5n1 M hM resPred)) := by
  apply not_sn_of_cycle (s := labelStr (fiveN1ModAct M hM) ⟨0, hM⟩ [.lmark, .t, .f, .t, .rmark])
  have hc13 : Canonical5 [.lmark, .t, .f, .t, .rmark] :=
    ⟨[.t, .f, .t], fun x hx => by
      simp at hx; rcases hx with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩, rfl⟩
  have hv13 : Val5 [.lmark, .t, .f, .t, .rmark] = 13 := by decide
  have hInv_step : ∀ v, v ∈ fiveN1Residues → FiveN1Nat v ∈ fiveN1Residues := by
    intro v hv
    simp only [fiveN1Residues, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrec : ∀ {u}, StepsPlus FiveNPlus1_SRS [.lmark, .t, .f, .t, .rmark] u →
      Canonical5 u ∧ Val5 u ∈ fiveN1Residues ∧
      StepsPlus (labelledComplement (labelSRS (fiveN1ModAct M hM) (finList M) FiveNPlus1_SRS)
        (X_5n1 M hM resPred))
        (labelStr (fiveN1ModAct M hM) ⟨0, hM⟩ [.lmark, .t, .f, .t, .rmark])
        (labelStr (fiveN1ModAct M hM) ⟨0, hM⟩ u) := by
    intro u hu
    induction hu with
    | single hst =>
      obtain ⟨hc', hv', hlab⟩ := FiveNPlus1_step_canonical_val_and_lift M hM resPred hc13 hst
        (hav _ (by rw [hv13]; decide))
      refine ⟨hc', ?_, StepsPlus.single hlab⟩
      rcases hv' with heq | heq
      · rw [heq, hv13]; decide
      · rw [heq]; exact hInv_step _ (by rw [hv13]; decide)
    | tail _ hst ih =>
      obtain ⟨hcm, hinvm, hplus_m⟩ := ih
      obtain ⟨hc', hv', hlab⟩ := FiveNPlus1_step_canonical_val_and_lift M hM resPred hcm hst
        (hav _ hinvm)
      refine ⟨hc', ?_, StepsPlus.tail hplus_m hlab⟩
      rcases hv' with heq | heq
      · rw [heq]; exact hinvm
      · rw [heq]; exact hInv_step _ hinvm
  exact (hrec fiveNPlus1_cycle_13).2.2

/-- Generic control avoidance theorem for `FiveNPlus1_SRS` under `C_ctrl(M)` avoidance. -/
theorem not_sn_FiveNPlus1_lab_diff (M : Nat) (hM : 0 < M) (resPred : Nat → Bool)
    (hav : ∀ n ∈ ctrlResidues, resPred (n % (2 * M)) = false) :
    ¬ SN (labelledComplement (labelSRS (fiveN1ModAct M hM) (finList M) FiveNPlus1_SRS)
      (X_5n1 M hM resPred)) :=
  not_sn_FiveNPlus1_lab_diff_13 M hM resPred
    (fun n hn => hav n (by simp [ctrlResidues, List.mem_append, hn]))

end ControlSystems

end CollatzResearch
